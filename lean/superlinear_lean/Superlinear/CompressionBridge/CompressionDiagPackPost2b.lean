-- Copyright 2026 Google LLC
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

module

public import Superlinear.CompressionBridge.CompressionDiagPackPost2a

/-!
# Compression-to-Diag RAM Builders for `canonPack` Moves 8 and 9 (Part B: Rank Table & Pure)

Builds `packPost2HBuildCand` (keep-last deduplication of `canonRoleCandX`),
`packPost2HBuildRankTbl` (per-key ranks inside `canonRoleKeys` for each of the three role
kinds), and the combined `packPost2HBuildRoleRank` allocator/driver shared by
`hBuildPackSt8Params` and `hBuildPackSt9Params`, together with the shared
surviving-type/slot-numbering formulas, full-word `packPost2HDivMod`, and the
Move 9 `MemStmt` definitions, syntactic lemmas, and raw arithmetic step specs.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Candidate-Vertex Builder (`packPost2HBuildCand`) -/

section PackPost2Cand

private lemma pp2_rawCandX_of_segs {G : LaneBaseGraph} {nX : ℕ} (eX : Fin nX ≃ G.X)
    (wm : ℕ → ℕ) (rawP : ℕ) (x : G.X)
    (h0 : wm rawP = (eX.symm x).val)
    (h1 : ∀ h : Fin G.d, wm (rawP + (h.val + 1)) = (eX.symm (G.inBase x h).1).val)
    (h2 : ∀ h : Fin G.d, wm (rawP + (h.val + (1 + G.d))) = (eX.symm (G.dst (x, h))).val)
    (h3 : ∀ a b : Fin G.d, wm (rawP + (a.val * G.d + (1 + 2 * G.d) + b.val)) =
      (eX.symm (G.inBase (G.inBase x a).1 b).1).val) :
    let rawL := (packPost2RawCandX x).map (fun z => (eX.symm z).val)
    ∀ (k : ℕ) (hk : k < rawL.length), wm (rawP + k) = rawL[k]'hk := by
  intro rawL k hk
  let s1 := (List.finRange G.d).map (fun h => (G.inBase x h).1)
  let s2 := (List.finRange G.d).map (fun h => G.dst (x, h))
  let s3 := (List.finRange G.d).flatMap (fun a =>
    (List.finRange G.d).map fun b => (G.inBase (G.inBase x a).1 b).1)
  have hl1 : s1.length = G.d := by simp [s1]
  have hl2 : s2.length = G.d := by simp [s2]
  have hl3 : s3.length = G.d * G.d := by
    rw [packPost2_flatMap_const_length _ G.d (fun _ => by simp), List.length_finRange]
  have hk' : k < (packPost2RawCandX x).length := by simpa [rawL] using hk
  rw [List.getElem_map]
  have hraw : packPost2RawCandX x = [x] ++ (s1 ++ (s2 ++ s3)) := by
    dsimp only [packPost2RawCandX, s1, s2, s3]; simp only [List.append_assoc]
  have hget : (packPost2RawCandX x)[k]'hk' =
      ([x] ++ (s1 ++ (s2 ++ s3)))[k]'(hraw ▸ hk') := by congr 1
  rw [hget]
  by_cases c0 : k = 0
  · subst c0; simpa using h0
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_singleton]
    by_cases c1 : k - 1 < G.d
    · rw [List.getElem_append_left (by omega)]
      simp only [s1, List.getElem_map, List.getElem_finRange]
      have := h1 ⟨k - 1, c1⟩
      rwa [show k - 1 + 1 = k by omega] at this
    · rw [List.getElem_append_right (by omega)]
      by_cases c2 : k - 1 - G.d < G.d
      · rw [List.getElem_append_left (by omega)]
        simp only [s2, hl1, List.getElem_map, List.getElem_finRange]
        have := h2 ⟨k - 1 - G.d, c2⟩
        rwa [show k - 1 - G.d + (1 + G.d) = k by omega] at this
      · rw [List.getElem_append_right (by omega)]
        have hlen : k < 1 + G.d + G.d + G.d * G.d := by
          have := hraw ▸ hk'; simp only [List.length_append, List.length_singleton,
            hl1, hl2, hl3] at this; omega
        set r := k - 1 - G.d - G.d
        have hr : r < G.d * G.d := by omega
        have hdp : 0 < G.d := by by_contra hz; simp [Nat.eq_zero_of_not_pos hz] at hr
        have ha : r / G.d < G.d := Nat.div_lt_of_lt_mul hr
        have hb : r % G.d < G.d := Nat.mod_lt r hdp
        have hreq : r = (r / G.d) * G.d + r % G.d := (Nat.div_add_mod' r G.d).symm
        have hg := packPost2_flatMap_const_getElem
          (fun a : Fin G.d => (List.finRange G.d).map fun b => (G.inBase (G.inBase x a).1 b).1)
          G.d (fun _ => by simp) (List.finRange G.d) (r / G.d) (by simpa using ha) (r % G.d) hb
        have hidx : k - 1 - s1.length - s2.length = (r / G.d) * G.d + r % G.d := by
          simp only [hl1, hl2]; exact hreq
        simp only [hidx]
        rw [hg]; simp only [List.getElem_map, List.getElem_finRange]
        have := h3 ⟨r / G.d, ha⟩ ⟨r % G.d, hb⟩
        have heq : r / G.d * G.d + (1 + 2 * G.d) + r % G.d = k := by omega
        rwa [heq] at this

private lemma pp2_raw_bounds {d j q : ℕ} (hj : j < d) (hq : q < d) :
    j + 1 < 1 + 2 * d + d * d ∧ j + (1 + d) < 1 + 2 * d + d * d ∧
    j * d + (1 + 2 * d) + q < 1 + 2 * d + d * d := by
  have := packPost2_mul_add_lt hj hq; omega

private lemma pp2_raw_ne_prev {p d h j : ℕ} (hh : h < j) (hj : j < d) :
    let b := j * d + (1 + 2 * d)
    (p + (h + 1) ≠ p + (j + 1) ∧ p + (h + 1) ≠ p + (j + (1 + d)) ∧ p + (h + 1) < p + b) ∧
    (p + (h + (1 + d)) ≠ p + (j + 1) ∧ p + (h + (1 + d)) ≠ p + (j + (1 + d)) ∧
      p + (h + (1 + d)) < p + b) ∧
    (∀ q < d, p + (h * d + (1 + 2 * d) + q) ≠ p + (j + 1) ∧
      p + (h * d + (1 + 2 * d) + q) ≠ p + (j + (1 + d)) ∧
      p + (h * d + (1 + 2 * d) + q) < p + b) := by
  refine ⟨by omega, by omega, fun q hq => ?_⟩
  have := packPost2_mul_add_lt hh hq; omega

private lemma pp2_raw_ne_zero {p d j : ℕ} :
    p ≠ p + (j + 1) ∧ p ≠ p + (j + (1 + d)) ∧ p < p + (j * d + (1 + 2 * d)) := by omega

private lemma pp2_raw_ne_self {p d j : ℕ} (hj : j < d) :
    p + (j + 1) ≠ p + (j + (1 + d)) ∧
    p + (j + 1) < p + (j * d + (1 + 2 * d)) ∧
    p + (j + (1 + d)) < p + (j * d + (1 + 2 * d)) := by omega

lemma packPost2_ne_of_rg {x lo hi a : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (h : x < lo ∨ hi ≤ x) : x ≠ a := by omega

/-- Fills `rawBuf[0..M)` (at `dvCopPtr`) with `(packPost2RawCandX (eX dvI)).map (eX.symm ·).val`. -/
def packPost2HBuildRawCand (m : ℕ) : MemStmt :=
  mSeqList
    [ hStore (eV dvCopPtr) (eV dvI),
      hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
        (mSeqList
          [ packPost2HSetEntry dvCurGraph m dvTmp1 dvI dvJ,
            hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC 3))),
            hAssign dvTmp3 (eLoad (eV dvTmp1)),
            hAssign dvTmp4 (eAdd (eV dvJ) (eC 1)),
            hStore (eAdd (eV dvCopPtr) (eV dvTmp4)) (eV dvTmp2),
            hAssign dvTmp4 (eAdd (eV dvJ) (eC (1 + 2 ^ m))),
            hStore (eAdd (eV dvCopPtr) (eV dvTmp4)) (eV dvTmp3),
            hAssign dvTmp3 (eShl (eV dvJ) (eC m)),
            hAssign dvTmp3 (eAdd (eV dvTmp3) (eC (1 + 2 * 2 ^ m))),
            hForRange dvQ dvQBnd (eC 0) (eC (2 ^ m))
              (mSeqList
                [ packPost2HSetEntry dvCurGraph m dvTmp1 dvTmp2 dvQ,
                  hAssign dvTmp1 (eLoad (eAdd (eV dvTmp1) (eC 3))),
                  hAssign dvTmp4 (eAdd (eV dvTmp3) (eV dvQ)),
                  hStore (eAdd (eV dvCopPtr) (eV dvTmp4)) (eV dvTmp1) ]) ]) ]

/-- Keep-last deduplication of `rawBuf[0..M)` into `candBuf[0..dvAcc1)` (at `dvCopLen`). -/
def packPost2HDedupCand (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvAcc1 (eC 0),
      hForRange dvJ dvJBnd (eC 0) (eC (packPost2CandLen m))
        (mSeqList
          [ hAssign dvTmp1 (eLoad (eAdd (eV dvCopPtr) (eV dvJ))),
            hAssign dvTmp2 (eC 0),
            hForRange dvQ dvQBnd (eAdd (eV dvJ) (eC 1)) (eC (packPost2CandLen m))
              (mSeqList
                [ hAssign dvTmp3 (eLoad (eAdd (eV dvCopPtr) (eV dvQ))),
                  hIfZero (eXor (eV dvTmp3) (eV dvTmp1)) (hAssign dvTmp2 (eC 1)) .nop ]),
            hIfZero (eV dvTmp2)
              (mSeqList
                [ hStore (eAdd (eV dvCopLen) (eV dvAcc1)) (eV dvTmp1),
                  hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ])
              .nop ]) ]

/-- Populates `candBuf[0..dvAcc1)` with `canonRoleCandX (eX dvI)` indices. -/
def packPost2HBuildCand (m : ℕ) : MemStmt :=
  mSeqList [packPost2HBuildRawCand m, packPost2HDedupCand m]

private lemma pp2_hBuildCand_wf {Bnd m : ℕ} (hDp : lanePackDPrime m < Bnd) :
    packPost2WF Bnd (packPost2HBuildCand m) := by
  have h3968 := (packPost2_param_bounds m).1
  have hd := (packPost2_param_bounds m).2.1
  have hM := (packPost2_param_bounds m).2.2.2.2.2.2.1
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have hM_eq : packPost2CandLen m = 1 + 2 * 2 ^ m + 2 ^ m * 2 ^ m := rfl
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have hIn : packPost2WF Bnd (mSeqList
      [ packPost2HSetEntry dvCurGraph m dvTmp1 dvTmp2 dvQ,
        hAssign dvTmp1 (eLoad (eAdd (eV dvTmp1) (eC 3))),
        hAssign dvTmp4 (eAdd (eV dvTmp3) (eV dvQ)),
        hStore (eAdd (eV dvCopPtr) (eV dvTmp4)) (eV dvTmp1) ]) :=
    packPost2WF_seq (packPost2HSetEntry_wf (by decide) (by decide) (by decide) (by decide)
      h2 (by omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
      (packPost2WF_store rfl rfl rfl rfl (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega))))
  have hRaw : packPost2WF Bnd (packPost2HBuildRawCand m) :=
    packPost2WF_seq (packPost2WF_store rfl rfl rfl rfl (by simp [HExpr.maxConst]; omega)
      (by simp [HExpr.maxConst]; omega))
    (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (packPost2WF_seq (packPost2HSetEntry_wf (by decide) (by decide) (by decide) (by decide)
        h2 (by omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_store rfl rfl rfl rfl (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_store rfl rfl rfl rfl (by simp [HExpr.maxConst]; omega)
        (by simp [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
        (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega) hIn)))))))))))
  have hDed : packPost2WF Bnd (packPost2HDedupCand m) :=
    packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
    (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
        (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
        (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
          (packPost2WF_if0 rfl rfl (by simp [HExpr.maxConst]; omega)
            (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega))
            (packPost2WF_nop (by omega)))))
        (packPost2WF_if0 rfl rfl (by simp [HExpr.maxConst]; omega)
          (packPost2WF_seq (packPost2WF_store rfl rfl rfl rfl (by simp [HExpr.maxConst]; omega)
            (by simp [HExpr.maxConst]; omega))
            (packPost2WF_assign (by decide) rfl rfl (by simp [HExpr.maxConst]; omega)))
          (packPost2WF_nop (by omega)))))))
  exact packPost2WF_seq hRaw hDed

private def pp2_rawClobs : List ℕ :=
  [dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4]

private def pp2_candClobs : List ℕ := dvAcc1 :: pp2_rawClobs

private def pp2_rawCost (m : ℕ) : ℕ :=
  100 + (150 + 2 ^ m * (1700 + (150 + 2 ^ m * (1000 + 200)) + 200))

private def pp2_dedupCost (m : ℕ) : ℕ :=
  60 + (150 + packPost2CandLen m * (870 + packPost2CandLen m * 560 + 200))

private def pp2_candCost (m : ℕ) : ℕ := pp2_rawCost m + pp2_dedupCost m

private lemma pp2_hBuildRawCand_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m : ℕ} (hd : cf.G.d = 2 ^ m) {graphP rawP : ℕ}
    (hGp300 : 300 ≤ graphP) (hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ rawP)
    (hRaw_w : rawP + packPost2CandLen m < 2 ^ w) (hm_w : m < w)
    (iw : Fin cf.nX) {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf)
    (hrG : wm dvCurGraph = graphP) (hrR : wm dvCopPtr = rawP) (hrI : wm dvI = iw.val) :
    let rawL := (packPost2RawCandX (cf.eX iw)).map (fun z => (cf.eX.symm z).val)
    packPost2Spec w R A u Dc (packPost2HBuildRawCand m) (pp2_rawCost m) wm
      (fun w' => (∀ (k : ℕ) (hk : k < rawL.length), w' (rawP + k) = rawL[k]'hk) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_rawClobs →
          (x < rawP ∨ rawP + packPost2CandLen m ≤ x) → w' x = wm x) := by
  intro rawL
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  set M := packPost2CandLen m
  have hM_d : M = 1 + 2 * cf.G.d + cf.G.d * cf.G.d := by
    dsimp only [M, packPost2CandLen]; rw [hd]
  have hR300 : 300 ≤ rawP := le_trans hGp300 (packPost2_le_of_add_le hGpEnd)
  have hR_w : rawP < 2 ^ w := packPost2_lt_of_add_lt hRaw_w
  have hM_w : M < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left M rawP) hRaw_w
  have hdw : 2 ^ m < 2 ^ w := by
    have : 2 ^ m < M := by dsimp only [M, packPost2CandLen]; omega
    exact lt_trans this hM_w
  have hM_pos : 0 < M := by dsimp only [M, packPost2CandLen]; omega
  refine packPost2_spec_seq hw1 hwm
    (packPost2_sVV hw dvCopPtr dvI (by decide) (by decide) hwm hrR hrI) ?_
  intro w0 hw0 ⟨s0, f0⟩
  let RowOK : (ℕ → ℕ) → Fin cf.G.d → Prop := fun wj h =>
    wj (rawP + (h.val + 1)) = (cf.eX.symm (cf.G.inBase (cf.eX iw) h).1).val ∧
    wj (rawP + (h.val + (1 + cf.G.d))) = (cf.eX.symm (cf.G.dst (cf.eX iw, h))).val ∧
    ∀ b : Fin cf.G.d, wj (rawP + (h.val * cf.G.d + (1 + 2 * cf.G.d) + b.val)) =
      (cf.eX.symm (cf.G.inBase (cf.G.inBase (cf.eX iw) h).1 b).1).val
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun j wj =>
    wj rawP = iw.val ∧ (∀ h : Fin cf.G.d, h.val < j → RowOK wj h) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_rawClobs → (x < rawP ∨ rawP + M ≤ x) → wj x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_c hw dvJ dvJBnd (2 ^ m) (by decide) (by decide) (by decide)
      (stepC := 1700 + (150 + 2 ^ m * (1000 + 200))) hw0 hdw Inv ?_ ?_ ?_) ?_
  · intro j a b hf ⟨a0, a1, a2⟩
    have hh : ∀ x, rawP ≤ x → b x = a x := fun _ hx =>
      packPost2_fr2_heap hf (by decide) (by decide) (le_trans hR300 hx)
    refine ⟨(hh rawP le_rfl).trans a0, fun h hlt => ?_,
      fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn hrg)⟩
    obtain ⟨r1, r2, r3⟩ := a1 h hlt
    exact ⟨(hh _ (Nat.le_add_right _ _)).trans r1, (hh _ (Nat.le_add_right _ _)).trans r2,
      fun b' => (hh _ (Nat.le_add_right _ _)).trans (r3 b')⟩
  · exact ⟨s0, fun _ h => absurd h (Nat.not_lt_zero _),
      fun x hx _ hrg => f0 x hx (packPost2_ne_of_rg le_rfl (Nat.lt_add_of_pos_right hM_pos) hrg)⟩
  · intro j hj wj hwj hxj hbj ⟨j0, jrows, jfr⟩
    have hj' : j < cf.G.d := hd ▸ hj
    let hf' : Fin cf.G.d := ⟨j, hj'⟩
    have hdp : 0 < cf.G.d := Nat.lt_of_le_of_lt (Nat.zero_le j) hj'
    obtain ⟨hb1, hb2, hb3_0⟩ := pp2_raw_bounds hj' hdp
    rw [← hM_d] at hb1 hb2 hb3_0
    have hidx := packPost2_mul_add_lt iw.isLt hj'
    have hent_le : graphP + 6 * (iw.val * cf.G.d + j) + 6 ≤ rawP :=
      packPost2_stride_le hidx hGpEnd
    have hent_eq : graphP + 6 * (iw.val * 2 ^ m + j) = graphP + 6 * (iw.val * cf.G.d + j) :=
      congrArg (fun d => graphP + 6 * (iw.val * d + j)) hd.symm
    set ent := graphP + 6 * (iw.val * cf.G.d + j)
    have hent300 : 300 ≤ ent := packPost2_ge_add hGp300 _
    have hent0_r : ent < rawP := Nat.add_zero ent ▸ packPost2_off_lt (by decide) hent_le
    have hent3_r : ent + 3 < rawP := packPost2_off_lt (by decide) hent_le
    obtain ⟨hg0, _, _, hg3, _, _⟩ := hG iw hf'
    set inX := cf.eX.symm (cf.G.inBase (cf.eX iw) hf').1
    set dstX := cf.eX.symm (cf.G.dst (cf.eX iw, hf'))
    have hjr : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_rawClobs → wj s = wm s :=
      fun _ hs hn => packPost2_fr_cl_reg jfr hR300 hs hn
    have hstepC : 550 + (150 + (100 + (150 + (150 + (150 + (150 + (150 + (150 +
        (150 + 2 ^ m * (1000 + 200)))))))))) ≤ 1700 + (150 + 2 ^ m * (1000 + 200)) :=
      le_of_eq (by ring)
    refine packPost2_spec_seq_le hw1 hstepC hwj
      (packPost2HSetEntry_spec hw dvCurGraph m dvTmp1 dvI dvJ (by decide) (by decide)
        (by decide) (by decide) (by decide) hwj
        ((hjr dvCurGraph (by decide) (by decide)).trans hrG)
        ((hjr dvI (by decide) (by decide)).trans hrI) hxj hm_w
        (hent_eq.symm ▸ lt_trans hent0_r hR_w)) ?_
    intro w1 hw1' ⟨v1, f1⟩; rw [hent_eq] at v1
    refine packPost2_spec_seq hw1 hw1'
      (packPost2_aLoadAddC hw dvTmp2 dvTmp1 3 (by decide) hw1' v1 (packPost2_ge32 hent300)
        (lt_trans hent3_r hR_w)
        ((packPost2_fr_heap f1 (by decide) (packPost2_ge_add hent300 3)).trans
          ((packPost2_fr_cl_rg_heap jfr (by decide) (packPost2_ge_add hent300 3)
            (Or.inl hent3_r)).trans hg3))) ?_
    intro w2 hw2' ⟨v2, f2⟩
    refine packPost2_spec_seq hw1 hw2'
      (packPost2_aLoadV hw dvTmp3 dvTmp1 (by decide) hw2'
        ((f2 dvTmp1 (by decide) (by decide)).trans v1) (packPost2_ge32 hent300)
        ((packPost2_fr_heap f2 (by decide) hent300).trans
          ((packPost2_fr_heap f1 (by decide) hent300).trans
            ((packPost2_fr_cl_rg_heap jfr (by decide) hent300 (Or.inl hent0_r)).trans hg0)))) ?_
    intro w3 hw3' ⟨v3, f3⟩
    have hfr3 : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2, dvTmp3] : List ℕ) → w3 x = wj x :=
      fun x hx hn => (f3 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          (f1 x hx (packPost2_ne_of_notMem (by decide) hn)))
    have hR_j : wj dvCopPtr = rawP := (hjr dvCopPtr (by decide) (by decide)).trans hrR
    refine packPost2_spec_seq hw1 hw3'
      (packPost2_aAddC hw dvTmp4 dvJ 1 (by decide) hw3'
        ((hfr3 dvJ (by decide) (by decide)).trans hxj) (lt_trans hb1 hM_w)) ?_
    intro w4 hw4' ⟨v4, f4⟩
    have ha1_w : rawP + (j + 1) < 2 ^ w := packPost2_off_lt_w hb1 le_rfl hRaw_w
    refine packPost2_spec_seq hw1 hw4'
      (packPost2_sAddVV hw dvCopPtr dvTmp4 dvTmp2 (by decide) (by decide) (by decide) hw4'
        ((f4 dvCopPtr (by decide) (by decide)).trans
          ((hfr3 dvCopPtr (by decide) (by decide)).trans hR_j)) v4 ha1_w
        ((f4 dvTmp2 (by decide) (by decide)).trans
          ((f3 dvTmp2 (by decide) (by decide)).trans v2))) ?_
    intro w5 hw5' ⟨s1, f5⟩
    have ha1_300 : 300 ≤ rawP + (j + 1) := packPost2_ge_add hR300 _
    have h1d_eq : j + (1 + 2 ^ m) = j + (1 + cf.G.d) :=
      congrArg (fun d => j + (1 + d)) hd.symm
    refine packPost2_spec_seq hw1 hw5'
      (packPost2_aAddC hw dvTmp4 dvJ (1 + 2 ^ m) (by decide) hw5'
        ((packPost2_fr_reg f5 ha1_300 (by decide)).trans
          ((f4 dvJ (by decide) (by decide)).trans ((hfr3 dvJ (by decide) (by decide)).trans hxj)))
        (h1d_eq.symm ▸ lt_trans hb2 hM_w)) ?_
    intro w6 hw6' ⟨v6, f6⟩; rw [h1d_eq] at v6
    have ha2_w : rawP + (j + (1 + cf.G.d)) < 2 ^ w := packPost2_off_lt_w hb2 le_rfl hRaw_w
    have h63 : ∀ s, 32 ≤ s ∧ s < 300 → s ≠ dvTmp4 → w6 s = w3 s := fun s hs hn =>
      (f6 s hs.1 hn).trans ((packPost2_fr_reg f5 ha1_300 hs).trans (f4 s hs.1 hn))
    refine packPost2_spec_seq hw1 hw6'
      (packPost2_sAddVV hw dvCopPtr dvTmp4 dvTmp3 (by decide) (by decide) (by decide) hw6'
        ((h63 dvCopPtr (by decide) (by decide)).trans
          ((hfr3 dvCopPtr (by decide) (by decide)).trans hR_j)) v6 ha2_w
        ((h63 dvTmp3 (by decide) (by decide)).trans v3)) ?_
    intro w7 hw7' ⟨s2, f7⟩
    have ha2_300 : 300 ≤ rawP + (j + (1 + cf.G.d)) := packPost2_ge_add hR300 _
    have hjd_eq : j * 2 ^ m = j * cf.G.d := congrArg (j * ·) hd.symm
    set bOff := j * cf.G.d + (1 + 2 * cf.G.d)
    have hbOff_lt : bOff < M := Nat.add_zero bOff ▸ hb3_0
    have hjd_w : j * cf.G.d < 2 ^ w :=
      lt_trans (packPost2_lt_of_add_lt hbOff_lt) hM_w
    refine packPost2_spec_seq hw1 hw7'
      (packPost2_aShlC hw dvTmp3 dvJ m (by decide) hw7'
        ((packPost2_fr_reg f7 ha2_300 (by decide)).trans
          ((h63 dvJ (by decide) (by decide)).trans
            ((hfr3 dvJ (by decide) (by decide)).trans hxj))) hm_w (hjd_eq.symm ▸ hjd_w)) ?_
    intro w8 hw8' ⟨v8, f8⟩; rw [hjd_eq] at v8
    have hb_eq : j * cf.G.d + (1 + 2 * 2 ^ m) = bOff :=
      congrArg (fun d => j * cf.G.d + (1 + 2 * d)) hd.symm
    refine packPost2_spec_seq hw1 hw8'
      (packPost2_aAddC hw dvTmp3 dvTmp3 (1 + 2 * 2 ^ m) (by decide) hw8' v8
        (hb_eq.symm ▸ lt_trans hbOff_lt hM_w)) ?_
    intro w9 hw9' ⟨v9, f9⟩; rw [hb_eq] at v9
    have h9_j : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2, dvTmp3, dvTmp4] : List ℕ) →
        x ≠ rawP + (j + 1) → x ≠ rawP + (j + (1 + cf.G.d)) → w9 x = wj x :=
      fun x hx hn hn1 hn2 =>
        (f9 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((f8 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            ((f7 x hx hn2).trans ((f6 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
              ((f5 x hx hn1).trans ((f4 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
                (hfr3 x hx (packPost2_notMem_sub (by decide) hn)))))))
    have h9_inX : w9 dvTmp2 = inX.val :=
      (f9 dvTmp2 (by decide) (by decide)).trans ((f8 dvTmp2 (by decide) (by decide)).trans
        ((packPost2_fr_reg f7 ha2_300 (by decide)).trans
          ((h63 dvTmp2 (by decide) (by decide)).trans
            ((f3 dvTmp2 (by decide) (by decide)).trans v2))))
    let inCl : List ℕ := [dvQ, dvQBnd, dvTmp1, dvTmp4]
    have hbLo300 : 300 ≤ rawP + bOff := packPost2_ge_add hR300 _
    have hbHi_le : rawP + bOff + cf.G.d ≤ rawP + M := by
      have h1 : (j + 1) * cf.G.d ≤ cf.G.d * cf.G.d := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, Nat.one_mul] at h1
      have : bOff + cf.G.d ≤ M := by
        rw [hM_d]; dsimp only [bOff]
        have : j * cf.G.d + (1 + 2 * cf.G.d) + cf.G.d =
            1 + 2 * cf.G.d + (j * cf.G.d + cf.G.d) := by ring
        rw [this]; exact Nat.add_le_add_left h1 _
      rw [Nat.add_assoc]; exact Nat.add_le_add_left this rawP
    let InvQ : ℕ → (ℕ → ℕ) → Prop := fun qi wq =>
      (∀ b : Fin cf.G.d, b.val < qi →
        wq (rawP + (bOff + b.val)) =
          (cf.eX.symm (cf.G.inBase (cf.G.inBase (cf.eX iw) hf').1 b).1).val) ∧
      ∀ x, 32 ≤ x → x ∉ inCl → (x < rawP + bOff ∨ rawP + bOff + cf.G.d ≤ x) → wq x = w9 x
    refine packPost2_spec_mono le_rfl
      (packPost2_spec_for0_c hw dvQ dvQBnd (2 ^ m) (by decide) (by decide) (by decide)
        (stepC := 1000) hw9' hdw InvQ ?_ ?_ ?_) ?_
    · intro qi a b hf ⟨a1, a2⟩
      exact ⟨fun b' hb' => (packPost2_fr2_heap hf (by decide) (by decide)
          (packPost2_ge_add hR300 _)).trans (a1 b' hb'),
        fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
          (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn hrg)⟩
    · exact ⟨fun _ hb => absurd hb (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    · intro qi hqi wq hwq hxq hbq ⟨qrows, qfr⟩
      have hqi' : qi < cf.G.d := hd ▸ hqi
      let bf : Fin cf.G.d := ⟨qi, hqi'⟩
      have hidx2 := packPost2_mul_add_lt inX.isLt hqi'
      have he2_le : graphP + 6 * (inX.val * cf.G.d + qi) + 6 ≤ rawP :=
        packPost2_stride_le hidx2 hGpEnd
      have he2_eq : graphP + 6 * (inX.val * 2 ^ m + qi) = graphP + 6 * (inX.val * cf.G.d + qi) :=
        congrArg (fun d => graphP + 6 * (inX.val * d + qi)) hd.symm
      set e2 := graphP + 6 * (inX.val * cf.G.d + qi)
      have he2_300 : 300 ≤ e2 := packPost2_ge_add hGp300 _
      have he2_3r : e2 + 3 < rawP := packPost2_off_lt (by decide) he2_le
      obtain ⟨_, _, _, hg3', _, _⟩ := hG inX bf
      have hinX_eq : cf.eX inX = (cf.G.inBase (cf.eX iw) hf').1 := cf.eX.apply_symm_apply _
      have hqr : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ inCl → wq s = w9 s :=
        fun _ hs hn => packPost2_fr_cl_reg qfr hbLo300 hs hn
      have h9r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ ([dvTmp1, dvTmp2, dvTmp3, dvTmp4] : List ℕ) →
          w9 s = wj s := fun s hs hn =>
        h9_j s hs.1 hn (packPost2_ne300 hs.2 ha1_300).symm (packPost2_ne300 hs.2 ha2_300).symm
      have hbq_w : rawP + (bOff + qi) < 2 ^ w := by
        rw [← Nat.add_assoc]; exact packPost2_off_lt_w hqi' hbHi_le hRaw_w
      refine packPost2_spec_seq_le hw1 (show 550 + (150 + (150 + 150)) ≤ 1000 by decide) hwq
        (packPost2HSetEntry_spec hw dvCurGraph m dvTmp1 dvTmp2 dvQ (by decide) (by decide)
          (by decide) (by decide) (by decide) hwq
          ((hqr dvCurGraph (by decide) (by decide)).trans
            ((h9r dvCurGraph (by decide) (by decide)).trans
              ((hjr dvCurGraph (by decide) (by decide)).trans hrG)))
          ((hqr dvTmp2 (by decide) (by decide)).trans h9_inX) hxq hm_w
          (he2_eq.symm ▸ lt_trans (packPost2_lt_of_add_lt he2_3r) hR_w)) ?_
      intro wa hwa ⟨va, fa⟩; rw [he2_eq] at va
      have he2_3_9 : w9 (e2 + 3) = wj (e2 + 3) :=
        h9_j (e2 + 3) (packPost2_ge32 (packPost2_ge_add he2_300 3))
          (packPost2_notMem_300 (by decide) (packPost2_ge_add he2_300 3))
          (Nat.ne_of_lt (lt_of_lt_of_le he2_3r (Nat.le_add_right _ _)))
          (Nat.ne_of_lt (lt_of_lt_of_le he2_3r (Nat.le_add_right _ _)))
      refine packPost2_spec_seq hw1 hwa
        (packPost2_aLoadAddC hw dvTmp1 dvTmp1 3 (by decide) hwa va (packPost2_ge32 he2_300)
          (lt_trans he2_3r hR_w)
          ((packPost2_fr_heap fa (by decide) (packPost2_ge_add he2_300 3)).trans
            ((packPost2_fr_cl_rg_heap qfr (by decide) (packPost2_ge_add he2_300 3)
              (Or.inl (lt_of_lt_of_le he2_3r (Nat.le_add_right _ _)))).trans
              (he2_3_9.trans ((packPost2_fr_cl_rg_heap jfr (by decide)
                (packPost2_ge_add he2_300 3) (Or.inl he2_3r)).trans hg3'))))) ?_
      intro wb hwb ⟨vb, fb⟩
      have hba : ∀ s, 32 ≤ s → s ≠ dvTmp1 → wb s = wq s :=
        fun s hs h => (fb s hs h).trans (fa s hs h)
      refine packPost2_spec_seq hw1 hwb
        (packPost2_aAddV hw dvTmp4 dvTmp3 dvQ (by decide) (by decide) hwb
          ((hba dvTmp3 (by decide) (by decide)).trans ((hqr dvTmp3 (by decide) (by decide)).trans
            v9))
          ((hba dvQ (by decide) (by decide)).trans hxq)
          (lt_of_le_of_lt (Nat.le_add_left _ rawP) hbq_w)) ?_
      intro wc hwc ⟨vc, fc⟩
      refine packPost2_spec_mono le_rfl
        (packPost2_sAddVV hw dvCopPtr dvTmp4 dvTmp1 (by decide) (by decide) (by decide) hwc
          ((fc dvCopPtr (by decide) (by decide)).trans ((hba dvCopPtr (by decide) (by decide)).trans
            ((hqr dvCopPtr (by decide) (by decide)).trans
              ((h9r dvCopPtr (by decide) (by decide)).trans hR_j))))
          vc hbq_w ((fc dvTmp1 (by decide) (by decide)).trans vb)) ?_
      intro wd ⟨sd, fd⟩
      have hdst300 : 300 ≤ rawP + (bOff + qi) := packPost2_ge_add hR300 _
      refine ⟨(packPost2_fr_reg fd hdst300 (by decide)).trans
          ((fc dvQ (by decide) (by decide)).trans ((hba dvQ (by decide) (by decide)).trans hxq)),
        (packPost2_fr_reg fd hdst300 (by decide)).trans
          ((fc dvQBnd (by decide) (by decide)).trans
            ((hba dvQBnd (by decide) (by decide)).trans hbq)),
        fun b' hb' => ?_, fun x hx hn hrg => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | heq
        · have hne : rawP + (bOff + b'.val) ≠ rawP + (bOff + qi) :=
            fun h => Nat.ne_of_lt hlt (Nat.add_left_cancel (Nat.add_left_cancel h))
          have hz300 : 300 ≤ rawP + (bOff + b'.val) := packPost2_ge_add hR300 _
          exact (fd _ (packPost2_ge32 hz300) hne).trans
            ((packPost2_fr_heap fc (by decide) hz300).trans
              ((packPost2_fr_heap hba (by decide) hz300).trans (qrows b' hlt)))
        · have : b' = bf := Fin.ext heq
          rw [this]; exact sd.trans (congrArg (fun z => (cf.eX.symm (cf.G.inBase z bf).1).val)
            hinX_eq)
      · have hne : x ≠ rawP + (bOff + qi) := by
          rw [← Nat.add_assoc]
          exact packPost2_ne_of_rg (Nat.le_add_right _ qi) (Nat.add_lt_add_left hqi' _) hrg
        exact (fd x hx hne).trans ((fc x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((hba x hx (packPost2_ne_of_notMem (by decide) hn)).trans (qfr x hx hn hrg)))
    · intro w10 ⟨qrows, qfr⟩
      have h9r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ ([dvTmp1, dvTmp2, dvTmp3, dvTmp4] : List ℕ) →
          w9 s = wj s := fun s hs hn =>
        h9_j s hs.1 hn (packPost2_ne300 hs.2 ha1_300).symm (packPost2_ne300 hs.2 ha2_300).symm
      have hkeep : ∀ x, 300 ≤ x → x ≠ rawP + (j + 1) → x ≠ rawP + (j + (1 + cf.G.d)) →
          x < rawP + bOff → w10 x = wj x := fun x hx h1 h2 h3 =>
        (packPost2_fr_cl_rg_heap qfr (by decide) hx (Or.inl h3)).trans
          (h9_j x (packPost2_ge32 hx) (packPost2_notMem_300 (by decide) hx) h1 h2)
      obtain ⟨hz1, hz2, hz3⟩ := pp2_raw_ne_zero (p := rawP) (d := cf.G.d) (j := j)
      refine ⟨(packPost2_fr_cl_reg qfr hbLo300 (by decide) (by decide)).trans
          ((h9r dvJ (by decide) (by decide)).trans hxj),
        (packPost2_fr_cl_reg qfr hbLo300 (by decide) (by decide)).trans
          ((h9r dvJBnd (by decide) (by decide)).trans hbj),
        (hkeep rawP hR300 hz1 hz2 hz3).trans j0, fun h hh => ?_, fun x hx hn hrg => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | heq
        · obtain ⟨⟨u1, u2, u3⟩, ⟨v1', v2', v3'⟩, hu⟩ :=
            pp2_raw_ne_prev (p := rawP) hlt hj'
          obtain ⟨r1, r2, r3⟩ := jrows h hlt
          exact ⟨(hkeep _ (packPost2_ge_add hR300 _) u1 u2 u3).trans r1,
            (hkeep _ (packPost2_ge_add hR300 _) v1' v2' v3').trans r2,
            fun b => let ⟨t1, t2, t3⟩ := hu b.val b.isLt
              (hkeep _ (packPost2_ge_add hR300 _) t1 t2 t3).trans (r3 b)⟩
        · have : h = hf' := Fin.ext heq; rw [this]
          obtain ⟨hs12, hs1b, hs2b⟩ := pp2_raw_ne_self (p := rawP) hj'
          have k1 : w10 (rawP + (j + 1)) = inX.val :=
            (packPost2_fr_cl_rg_heap qfr (by decide) ha1_300 (Or.inl hs1b)).trans
              ((packPost2_fr_heap f9 (by decide) ha1_300).trans
                ((packPost2_fr_heap f8 (by decide) ha1_300).trans
                  ((f7 _ (packPost2_ge32 ha1_300) hs12).trans
                    ((packPost2_fr_heap f6 (by decide) ha1_300).trans s1))))
          have k2 : w10 (rawP + (j + (1 + cf.G.d))) = dstX.val :=
            (packPost2_fr_cl_rg_heap qfr (by decide) ha2_300 (Or.inl hs2b)).trans
              ((packPost2_fr_heap f9 (by decide) ha2_300).trans
                ((packPost2_fr_heap f8 (by decide) ha2_300).trans s2))
          exact ⟨k1, k2, fun b => qrows b (hd ▸ b.isLt)⟩
      · exact (qfr x hx (packPost2_notMem_sub (by decide) hn)
          (packPost2_rg_sub (Nat.le_add_right _ _) hbHi_le hrg)).trans
          ((h9_j x hx (packPost2_notMem_sub (by decide) hn)
            (packPost2_ne_of_rg (Nat.le_add_right _ _) (Nat.add_lt_add_left hb1 rawP) hrg)
            (packPost2_ne_of_rg (Nat.le_add_right _ _) (Nat.add_lt_add_left hb2 rawP) hrg)).trans
            (jfr x hx hn hrg))
  · intro w' ⟨h0, hrows, hfr⟩
    have h0' : w' rawP = (cf.eX.symm (cf.eX iw)).val := by rw [cf.eX.symm_apply_apply]; exact h0
    exact ⟨pp2_rawCandX_of_segs cf.eX w' rawP (cf.eX iw) h0'
      (fun h => (hrows h (hd ▸ h.isLt)).1) (fun h => (hrows h (hd ▸ h.isLt)).2.1)
      (fun a b => (hrows a (hd ▸ a.isLt)).2.2 b), hfr⟩

private lemma pp2_hDedupCand_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {rawP candP : ℕ} (rawL : List ℕ) (hlen : rawL.length = packPost2CandLen m)
    (hR300 : 300 ≤ rawP) (hREnd : rawP + packPost2CandLen m ≤ candP)
    (hC_w : candP + packPost2CandLen m < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hRaw : ∀ (k : ℕ) (hk : k < rawL.length), wm (rawP + k) = rawL[k]'hk)
    (hrR : wm dvCopPtr = rawP) (hrC : wm dvCopLen = candP) :
    packPost2Spec w R A u Dc (packPost2HDedupCand m) (pp2_dedupCost m) wm
      (fun w' => w' dvAcc1 = rawL.dedup.length ∧
        (∀ (k : ℕ) (hk : k < rawL.dedup.length), w' (candP + k) = rawL.dedup[k]'hk) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_candClobs →
          (x < candP ∨ candP + packPost2CandLen m ≤ x) → w' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  set M := packPost2CandLen m
  have hC300 : 300 ≤ candP := le_trans hR300 (packPost2_le_of_add_le hREnd)
  have hC_lt_w : candP < 2 ^ w := packPost2_lt_of_add_lt hC_w
  have hM_w : M < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left M candP) hC_w
  have hded_le : rawL.dedup.length ≤ M :=
    (List.dedup_sublist rawL).length_le.trans_eq hlen
  refine packPost2_spec_seq hw1 hwm (packPost2_aC hw dvAcc1 0 hwm (Nat.two_pow_pos w)) ?_
  intro w0 hw0 ⟨v0, f0⟩
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun i wi =>
    (∃ out : List ℕ, wi dvAcc1 = out.length ∧ out ++ (rawL.drop i).dedup = rawL.dedup ∧
      ∀ (k : ℕ) (hk : k < out.length), wi (candP + k) = out[k]'hk) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_candClobs → (x < candP ∨ candP + M ≤ x) → wi x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_c hw dvJ dvJBnd M (by decide) (by decide) (by decide)
      (stepC := 870 + M * 560) hw0 hM_w Inv ?_ ?_ ?_) ?_
  · intro i a b hf ⟨⟨out, ho1, ho2, ho3⟩, hfr⟩
    exact ⟨⟨out, (hf dvAcc1 (by decide) (by decide) (by decide)).trans ho1, ho2,
        fun k hk => (packPost2_fr2_heap hf (by decide) (by decide)
          (packPost2_ge_add hC300 k)).trans (ho3 k hk)⟩,
      fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (hfr x hx hn hrg)⟩
  · exact ⟨⟨[], v0, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
      fun x hx hn _ => f0 x hx (packPost2_ne_of_notMem (by decide) hn)⟩
  · intro i hi wi hwi hxi hbi ⟨⟨out, hcnt, hcat, hout⟩, ifr⟩
    have hi' : i < rawL.length := hlen.symm ▸ hi
    set val := rawL[i]'hi'
    have hri_c : rawP + i < candP := packPost2_off_lt hi hREnd
    have hR_i : wi dvCopPtr = rawP :=
      (packPost2_fr_cl_reg ifr hC300 (by decide) (by decide)).trans hrR
    have hstepC : 150 + (60 + ((300 + M * 560) + (60 + 300))) ≤ 870 + M * 560 :=
      le_of_eq (by ring)
    refine packPost2_spec_seq_le hw1 hstepC hwi
      (packPost2_aLoadAddV hw dvTmp1 dvCopPtr dvJ (by decide) (by decide) hwi hR_i hxi
        (packPost2_ge32 hR300) (lt_trans hri_c hC_lt_w)
        ((packPost2_fr_cl_rg_heap ifr (by decide) (packPost2_ge_add hR300 i)
          (Or.inl hri_c)).trans (hRaw i hi'))) ?_
    intro w1 hw1' ⟨v1, f1⟩
    refine packPost2_spec_seq hw1 hw1' (packPost2_aC hw dvTmp2 0 hw1' (Nat.two_pow_pos w)) ?_
    intro w2 hw2' ⟨v2, f2⟩
    have hJ2 : w2 dvJ = i :=
      (f2 dvJ (by decide) (by decide)).trans ((f1 dvJ (by decide) (by decide)).trans hxi)
    have h1w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) h512
    have hlo_e : evalHExpr w R A Dc w2 (eAdd (eV dvJ) (eC 1)) = some (i + 1) :=
      evalHExpr_add (packPost2_evV hJ2) (evalHExpr_const h1w) (lt_of_le_of_lt hi hM_w)
    let inCl : List ℕ := [dvQ, dvQBnd, dvTmp2, dvTmp3]
    let InvQ : ℕ → (ℕ → ℕ) → Prop := fun q wq =>
      (wq dvTmp2 = 0 ↔ ¬ ∃ k, i + 1 ≤ k ∧ k < q ∧ ∃ hk : k < rawL.length, rawL[k]'hk = val) ∧
      ∀ x, 32 ≤ x → x ∉ inCl → wq x = w2 x
    have hsubC : 300 + (M - (i + 1)) * (360 + 200) ≤ 300 + M * 560 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right 560 (Nat.sub_le _ _)) 300
    refine packPost2_spec_seq hw1 hw2'
      (packPost2_spec_cost hsubC
        (packPost2_spec_for hw dvQ dvQBnd (by decide) (by decide) (by decide)
          (loE := eAdd (eV dvJ) (eC 1)) (hiE := eC M) (cInit := 300) (stepC := 360)
          hw2' (by simp [HExpr.depth]) (by simp [HExpr.depth])
          ⟨⟨by decide, lt_of_lt_of_le (by decide) h512⟩, trivial⟩ trivial ⟨trivial, trivial⟩
          hlo_e (fun _ _ => ⟨trivial, evalHExpr_const hM_w⟩) hi hM_w
          (by dsimp only [hExprCost]; omega) InvQ ?_ ?_ ?_)) ?_
    · intro q a b hf ⟨a1, a2⟩
      exact ⟨by rw [hf dvTmp2 (by decide) (by decide) (by decide)]; exact a1,
        fun x hx hn => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
          (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn)⟩
    · exact ⟨⟨fun _ ⟨k, h1, h2, _⟩ => Nat.not_lt_of_ge h1 h2, fun _ => v2⟩, fun _ _ _ => rfl⟩
    · intro q hlo hq wq hwq hxq hbq ⟨qiff, qfr⟩
      have hq' : q < rawL.length := hlen.symm ▸ hq
      have hrq_c : rawP + q < candP := packPost2_off_lt hq hREnd
      have hR_q : wq dvCopPtr = rawP :=
        (qfr dvCopPtr (by decide) (by decide)).trans ((f2 dvCopPtr (by decide) (by decide)).trans
          ((f1 dvCopPtr (by decide) (by decide)).trans hR_i))
      have hrq_m : wq (rawP + q) = rawL[q]'hq' :=
        (packPost2_fr_cl_heap qfr (by decide) (packPost2_ge_add hR300 q)).trans
          ((packPost2_fr_heap f2 (by decide) (packPost2_ge_add hR300 q)).trans
            ((packPost2_fr_heap f1 (by decide) (packPost2_ge_add hR300 q)).trans
              ((packPost2_fr_cl_rg_heap ifr (by decide) (packPost2_ge_add hR300 q)
                (Or.inl hrq_c)).trans (hRaw q hq'))))
      refine packPost2_spec_seq_le hw1 (show 150 + (150 + 60) ≤ 360 by decide) hwq
        (packPost2_aLoadAddV hw dvTmp3 dvCopPtr dvQ (by decide) (by decide) hwq hR_q hxq
          (packPost2_ge32 hR300) (lt_trans hrq_c hC_lt_w) hrq_m) ?_
      intro wa hwa ⟨va, fa⟩
      have hv1_a : wa dvTmp1 = val :=
        (fa dvTmp1 (by decide) (by decide)).trans ((qfr dvTmp1 (by decide) (by decide)).trans
          ((f2 dvTmp1 (by decide) (by decide)).trans v1))
      refine packPost2_spec_ifEq_v hw dvTmp3 dvTmp1 (by decide) (by decide) hwa va hv1_a ?_ ?_
      · intro heq wb hwb hfb
        refine packPost2_spec_mono le_rfl (packPost2_aC hw dvTmp2 1 hwb h1w) ?_
        intro wc ⟨vc, fc⟩
        refine ⟨(fc dvQ (by decide) (by decide)).trans ((hfb dvQ (by decide)).trans
            ((fa dvQ (by decide) (by decide)).trans hxq)),
          (fc dvQBnd (by decide) (by decide)).trans ((hfb dvQBnd (by decide)).trans
            ((fa dvQBnd (by decide) (by decide)).trans hbq)),
          ⟨fun hz => absurd (vc.symm.trans hz) Nat.one_ne_zero,
           fun hn => absurd ⟨q, hlo, Nat.lt_succ_self q, hq', heq⟩ hn⟩,
          fun x hx hn => (fc x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            ((hfb x hx).trans ((fa x hx (packPost2_ne_of_notMem (by decide) hn)).trans
              (qfr x hx hn)))⟩
      · intro hne wb hwb hfb
        have ht2 : wb dvTmp2 = wq dvTmp2 :=
          (hfb dvTmp2 (by decide)).trans (fa dvTmp2 (by decide) (by decide))
        refine packPost2_spec_nop hwb
          ⟨(hfb dvQ (by decide)).trans ((fa dvQ (by decide) (by decide)).trans hxq),
           (hfb dvQBnd (by decide)).trans ((fa dvQBnd (by decide) (by decide)).trans hbq),
           ?_, fun x hx hn => (hfb x hx).trans
             ((fa x hx (packPost2_ne_of_notMem (by decide) hn)).trans (qfr x hx hn))⟩
        rw [ht2, qiff]
        exact ⟨fun hn ⟨k, hk1, hk2, hk3, hke⟩ =>
            (Nat.lt_succ_iff_lt_or_eq.mp hk2).elim
              (fun hlt => hn ⟨k, hk1, hlt, hk3, hke⟩)
              (fun he => hne (by subst he; exact hke)),
          fun hn ⟨k, hk1, hk2, hk3, hke⟩ => hn ⟨k, hk1, Nat.lt_succ_of_lt hk2, hk3, hke⟩⟩
    · intro w3 hw3' ⟨hiff, f3⟩
      have h3_i : ∀ x, 32 ≤ x → x ∉ ([dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3] : List ℕ) →
          w3 x = wi x := fun x hx hn =>
        (f3 x hx (packPost2_notMem_sub (by decide) hn)).trans
          ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            (f1 x hx (packPost2_ne_of_notMem (by decide) hn)))
      have hmem_iff : w3 dvTmp2 = 0 ↔ val ∉ rawL.drop (i + 1) := by
        rw [hiff, packPost2_mem_drop_iff]
        exact ⟨fun hn ⟨k, h1, h2, h3⟩ => hn ⟨k, h1, hlen ▸ h2, h2, h3⟩,
          fun hn ⟨k, h1, _, h2, h3⟩ => hn ⟨k, h1, h2, h3⟩⟩
      have hdrop : rawL.drop i = val :: rawL.drop (i + 1) := List.drop_eq_getElem_cons hi'
      refine packPost2_spec_if0_v hw dvTmp2 (by decide) hw3' rfl ?_ ?_
      · intro hz wa hwa hfa
        have hnm : val ∉ rawL.drop (i + 1) := hmem_iff.mp hz
        have hcat' : (out ++ [val]) ++ (rawL.drop (i + 1)).dedup = rawL.dedup := by
          rw [List.append_assoc, List.singleton_append, ← List.dedup_cons_of_notMem hnm,
            ← hdrop, hcat]
        have hout_lt : out.length < M := by
          have hl := congrArg List.length hcat'
          rw [List.length_append, List.length_append, List.length_singleton] at hl
          exact lt_of_lt_of_le (Nat.lt_of_succ_le (packPost2_le_of_add_le (le_of_eq hl))) hded_le
        have hC_a : wa dvCopLen = candP :=
          (hfa dvCopLen (by decide)).trans ((h3_i dvCopLen (by decide) (by decide)).trans
            ((packPost2_fr_cl_reg ifr hC300 (by decide) (by decide)).trans hrC))
        have hcnt_a : wa dvAcc1 = out.length :=
          (hfa dvAcc1 (by decide)).trans ((h3_i dvAcc1 (by decide) (by decide)).trans hcnt)
        have hv1_a : wa dvTmp1 = val :=
          (hfa dvTmp1 (by decide)).trans ((f3 dvTmp1 (by decide) (by decide)).trans
            ((f2 dvTmp1 (by decide) (by decide)).trans v1))
        refine packPost2_spec_seq_le hw1 (show 150 + 150 ≤ 300 by decide) hwa
          (packPost2_sAddVV hw dvCopLen dvAcc1 dvTmp1 (by decide) (by decide) (by decide) hwa
            hC_a hcnt_a (packPost2_off_lt_w hout_lt le_rfl hC_w) hv1_a) ?_
        intro wb hwb ⟨sb, fb⟩
        have hco300 : 300 ≤ candP + out.length := packPost2_ge_add hC300 _
        refine packPost2_spec_mono le_rfl
          (packPost2_aAddC hw dvAcc1 dvAcc1 1 (by decide) hwb
            ((packPost2_fr_reg fb hco300 (by decide)).trans hcnt_a)
            (lt_of_le_of_lt hout_lt hM_w)) ?_
        intro wc ⟨vc, fc⟩
        refine ⟨(fc dvJ (by decide) (by decide)).trans
            ((packPost2_fr_reg fb hco300 (by decide)).trans
              ((hfa dvJ (by decide)).trans ((h3_i dvJ (by decide) (by decide)).trans hxi))),
          (fc dvJBnd (by decide) (by decide)).trans
            ((packPost2_fr_reg fb hco300 (by decide)).trans
              ((hfa dvJBnd (by decide)).trans ((h3_i dvJBnd (by decide) (by decide)).trans hbi))),
          ⟨out ++ [val], by rw [List.length_append, List.length_singleton]; exact vc, hcat',
            fun k hk => ?_⟩,
          fun x hx hn hrg => (fc x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            ((fb x hx (packPost2_ne_of_rg (Nat.le_add_right _ _)
              (Nat.add_lt_add_left hout_lt candP) hrg)).trans
              ((hfa x hx).trans ((h3_i x hx (packPost2_notMem_sub (by decide) hn)).trans
                (ifr x hx hn hrg))))⟩
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · rw [List.getElem_append_left hlt]
          have hk300 : 300 ≤ candP + k := packPost2_ge_add hC300 k
          exact (packPost2_fr_heap fc (by decide) hk300).trans
            ((fb _ (packPost2_ge32 hk300) (Nat.ne_of_lt (Nat.add_lt_add_left hlt candP))).trans
              ((hfa _ (packPost2_ge32 hk300)).trans
                ((packPost2_fr_cl_heap h3_i (by decide) hk300).trans (hout k hlt))))
        · subst heq
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          exact (packPost2_fr_heap fc (by decide) hco300).trans sb
      · intro hnz wa hwa hfa
        have hm : val ∈ rawL.drop (i + 1) :=
          Classical.byContradiction fun h => hnz (hmem_iff.mpr h)
        have hcat' : out ++ (rawL.drop (i + 1)).dedup = rawL.dedup := by
          rw [← List.dedup_cons_of_mem hm, ← hdrop, hcat]
        exact packPost2_spec_nop hwa
          ⟨(hfa dvJ (by decide)).trans ((h3_i dvJ (by decide) (by decide)).trans hxi),
           (hfa dvJBnd (by decide)).trans ((h3_i dvJBnd (by decide) (by decide)).trans hbi),
           ⟨out, (hfa dvAcc1 (by decide)).trans ((h3_i dvAcc1 (by decide) (by decide)).trans hcnt),
            hcat', fun k hk => (hfa _ (packPost2_ge32 (packPost2_ge_add hC300 k))).trans
              ((packPost2_fr_cl_heap h3_i (by decide) (packPost2_ge_add hC300 k)).trans
                (hout k hk))⟩,
           fun x hx hn hrg => (hfa x hx).trans
             ((h3_i x hx (packPost2_notMem_sub (by decide) hn)).trans (ifr x hx hn hrg))⟩
  · intro w' ⟨⟨out, ho1, ho2, ho3⟩, hfr⟩
    have hdM : rawL.drop M = [] := List.drop_eq_nil_of_le (le_of_eq hlen)
    rw [hdM, List.dedup_nil, List.append_nil] at ho2
    subst ho2; exact ⟨ho1, ho3, hfr⟩

private lemma pp2_hBuildCand_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m : ℕ} (hd : cf.G.d = 2 ^ m) {graphP rawP candP : ℕ}
    (hGp300 : 300 ≤ graphP) (hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ rawP)
    (hREnd : rawP + packPost2CandLen m ≤ candP) (hC_w : candP + packPost2CandLen m < 2 ^ w)
    (hm_w : m < w) (iw : Fin cf.nX) {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf)
    (hrG : wm dvCurGraph = graphP) (hrR : wm dvCopPtr = rawP)
    (hrC : wm dvCopLen = candP) (hrI : wm dvI = iw.val) :
    let cL := canonRoleCandX (cf.eX iw)
    packPost2Spec w R A u Dc (packPost2HBuildCand m) (pp2_candCost m) wm
      (fun w' => w' dvAcc1 = cL.length ∧ cL.length ≤ packPost2CandLen m ∧
        (∀ (k : ℕ) (hk : k < cL.length), w' (candP + k) = (cf.eX.symm (cL[k]'hk)).val) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_candClobs →
          (x < rawP ∨ candP + packPost2CandLen m ≤ x) → w' x = wm x) := by
  intro cL
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hR300 : 300 ≤ rawP := le_trans hGp300 (packPost2_le_of_add_le hGpEnd)
  have hR_le_C : rawP ≤ candP := packPost2_le_of_add_le hREnd
  have hRaw_w : rawP + packPost2CandLen m < 2 ^ w :=
    lt_of_le_of_lt hREnd (packPost2_lt_of_add_lt hC_w)
  let rawL := (packPost2RawCandX (cf.eX iw)).map (fun z => (cf.eX.symm z).val)
  have hlen : rawL.length = packPost2CandLen m := by
    rw [List.length_map, packPost2_rawCandX_length hd]
  refine packPost2_spec_seq hw1 hwm
    (pp2_hBuildRawCand_spec hw hd hGp300 hGpEnd hRaw_w hm_w iw hwm hG hrG hrR hrI) ?_
  intro w1 hw1' ⟨hRaw, f1⟩
  refine packPost2_spec_mono le_rfl
    (pp2_hDedupCand_spec hw m rawL hlen hR300 hREnd hC_w hw1' hRaw
      ((packPost2_fr_cl_reg f1 hR300 (by decide) (by decide)).trans hrR)
      ((packPost2_fr_cl_reg f1 hR300 (by decide) (by decide)).trans hrC)) ?_
  intro w2 ⟨hc, hget, f2⟩
  have hmap : cL.map (fun x => (cf.eX.symm x).val) = rawL.dedup :=
    packPost2_canonRoleCandX_map cf.eX (cf.eX iw)
  have hcl_eq : cL.length = rawL.dedup.length := by
    rw [← hmap, List.length_map]
  refine ⟨hc.trans hcl_eq.symm,
    hcl_eq.le.trans ((List.dedup_sublist rawL).length_le.trans_eq hlen),
    fun k hk => ?_, fun x hx hn hrg => ?_⟩
  · have hg := hget k (hcl_eq ▸ hk)
    refine hg.trans ?_
    have hm : rawL.dedup[k]'(hcl_eq ▸ hk) =
        (cL.map (fun x => (cf.eX.symm x).val))[k]'(by rw [List.length_map]; exact hk) := by
      simp only [hmap]
    exact hm.trans (List.getElem_map _)
  · exact (f2 x hx hn (packPost2_rg_sub hR_le_C le_rfl hrg)).trans
      (f1 x hx (packPost2_notMem_sub (by decide) hn)
        (packPost2_rg_sub le_rfl (le_trans hREnd (Nat.le_add_right _ _)) hrg))

end PackPost2Cand

/-! ### §2: Rank-Table Builder and Combined `packPost2HBuildRoleRank` -/

section PackPost2Rank

private lemma pp2_stride3_inj {p a b r1 r2 : ℕ} (h1 : r1 < 3) (h2 : r2 < 3)
    (heq : p + 3 * a + r1 = p + 3 * b + r2) : a = b ∧ r1 = r2 := by omega

lemma packPost2_and_J_sub_one (m x : ℕ) :
    x &&& (lanePackJ (2 ^ m) - 1) = x % lanePackJ (2 ^ m) := by
  rw [← packPost2_two_pow_jlog m, Nat.and_two_pow_sub_one_eq_mod]

lemma packPost2_shr_jlog (m x : ℕ) :
    x >>> packPost2JLog m = x / lanePackJ (2 ^ m) := by
  rw [Nat.shiftRight_eq_div_pow, packPost2_two_pow_jlog]

private lemma pp2_flatMap_take_prefix {α β : Type*} (l : List α) (f : α → List β)
    (j : ℕ) (hj : j < l.length) (s : ℕ) :
    (l.take j).flatMap f ++ (f (l[j]'hj)).take s <+: l.flatMap f := by
  refine ⟨(f (l[j]'hj)).drop s ++ (l.drop (j + 1)).flatMap f, ?_⟩
  have hl : l = l.take j ++ (l[j]'hj :: l.drop (j + 1)) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  conv_rhs => rw [hl, List.flatMap_append, List.flatMap_cons]
  rw [List.append_assoc, ← List.append_assoc ((f _).take s), List.take_append_drop]

private lemma pp2_take_succ_eq {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

lemma packPost2_geom_shift_bounds {w m L'' hpLo hp0 : ℕ} {wm : ℕ → ℕ} {cf : CanonCfg}
    {b : cf.G.Arc → ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (hnX : 0 < cf.nX) (hS : SymGraphGeomMem wm cf b hpLo hp0)
    (hhp_w : hp0 < 2 ^ w) (hDp_w : lanePackDPrime m < 2 ^ w) :
    cf.G.L < w ∧ lanePackBits m < w ∧ L'' < w ∧ packPost2DpLog m < w := by
  have hwe := hS.2.2.2.2.2.2.1
  have hdp : 0 < cf.G.d := by rw [hd]; exact Nat.two_pow_pos m
  have h1 : 2 ^ cf.G.L ≤ cf.nX * 2 ^ cf.G.L := Nat.le_mul_of_pos_left _ hnX
  have h2 : cf.nX * 2 ^ cf.G.L ≤ cf.nX * 2 ^ cf.G.L * cf.G.d := Nat.le_mul_of_pos_right _ hdp
  have h2L : 2 ^ cf.G.L < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_trans h1 h2) (le_trans (Nat.le_add_left _ _) hwe)) hhp_w
  have hLw : cf.G.L < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2L
  have hdl : packPost2DpLog m < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((packPost2_two_pow_dplog m).symm ▸ hDp_w)
  exact ⟨hLw, by omega, by omega, hdl⟩

private def pp2_rankSafe (rankP cntP : ℕ) {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (ℓ : Bool) (iw : Fin nX) (rk : Fin 3) (x : ℕ) : Prop :=
  let numKeys := nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))
  ((x < rankP ∨ rankP + 3 * numKeys ≤ x) ∨
    ∃ (k' : P.Key) (rk' : Fin 3),
      x = rankP + 3 * packPost2KeyIdx P eX k' + rk'.val ∧
      (rk' ≠ rk ∨ (packPost2KindHost P ℓ rk' k').1.1 ≠ eX iw)) ∧
  (x < cntP ∨ cntP + lanePackJ (2 ^ P.m) ≤ x)

private def pp2_rankInv (wm : ℕ → ℕ) (rankP cntP : ℕ) {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (ℓ : Bool) (iw : Fin nX) (rk : Fin 3)
    (seen : List P.Key) : Prop :=
  (∀ j : Fin (lanePackJ (2 ^ P.m)),
    wm (cntP + j.val) =
      (packPost2KindFilter P ℓ rk (eX iw, canonTagEquiv P.m j) seen).length) ∧
  (∀ k ∈ seen, (packPost2KindHost P ℓ rk k).1.1 = eX iw →
    wm (rankP + 3 * packPost2KeyIdx P eX k + rk.val) = packPost2KindRank P ℓ rk k)

private lemma pp2_rankInv_frame_heap {w1 w2 : ℕ → ℕ} {rankP cntP : ℕ} {G : LaneBaseGraph}
    {P : LanePackSetup G} {nX : ℕ} {eX : Fin nX ≃ G.X} {ℓ : Bool} {iw : Fin nX} {rk : Fin 3}
    {seen : List P.Key} (hRk300 : 300 ≤ rankP) (hCt300 : 300 ≤ cntP)
    (h : pp2_rankInv w1 rankP cntP P eX ℓ iw rk seen)
    (hfr : ∀ x, 300 ≤ x → w2 x = w1 x) :
    pp2_rankInv w2 rankP cntP P eX ℓ iw rk seen :=
  ⟨fun j => (hfr _ (packPost2_ge_add hCt300 _)).trans (h.1 j),
   fun k hk hh => (hfr _ (packPost2_ge_add (packPost2_ge_add hRk300 _) _)).trans (h.2 k hk hh)⟩

private lemma pp2_rankSafe_reg {rankP cntP s : ℕ} {G : LaneBaseGraph} {P : LanePackSetup G}
    {nX : ℕ} {eX : Fin nX ≃ G.X} {ℓ : Bool} {iw : Fin nX} {rk : Fin 3}
    (hRk300 : 300 ≤ rankP) (hCt300 : 300 ≤ cntP) (hs : s < 300) :
    pp2_rankSafe rankP cntP P eX ℓ iw rk s :=
  ⟨Or.inl (Or.inl (packPost2_lt300 hs hRk300)), Or.inl (packPost2_lt300 hs hCt300)⟩

private lemma pp2_rankSafe_out {rankP cntP x : ℕ} {G : LaneBaseGraph} {P : LanePackSetup G}
    {nX : ℕ} {eX : Fin nX ≃ G.X} {ℓ : Bool} {iw : Fin nX} {rk : Fin 3}
    (hRkCt : rankP + 3 * (nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))) ≤ cntP)
    (h : x < rankP ∨ cntP + lanePackJ (2 ^ P.m) ≤ x) :
    pp2_rankSafe rankP cntP P eX ℓ iw rk x :=
  h.elim
    (fun h1 => ⟨Or.inl (Or.inl h1), Or.inl (lt_of_lt_of_le h1 (packPost2_le_of_add_le hRkCt))⟩)
    (fun h2 => ⟨Or.inl (Or.inr (le_trans hRkCt (le_trans (Nat.le_add_right _ _) h2))), Or.inr h2⟩)

/-- Processes one flattened sub-key `dvQ = (h₀, j₀, q)` at `dvTmp8 = ix` for `(dvI = iw, rk)`. -/
def packPost2HFillRankSub (m : ℕ) (rk : Fin 3) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eMod (eV dvQ) (eC (lanePackQ (2 ^ m)))),
      hAssign dvTmp2 (eDiv (eV dvQ) (eC (lanePackQ (2 ^ m)))),
      hAssign dvTmp3 (eAnd (eV dvTmp2) (eC (lanePackJ (2 ^ m) - 1))),
      hAssign dvTmp2 (eShr (eV dvTmp2) (eC (packPost2JLog m))),
      hAssign dvTmp2 (eAdd (eShl (eV dvTmp8) (eC m)) (eV dvTmp2)),
      hAssign dvTmp2 (eAdd (eV dvTmp1) (eMul (eV dvTmp2) (eC (lanePackQ (2 ^ m))))),
      hAssign dvTmp4 (eAdd (eV dvChildV) (eMul (eV dvTmp2) (eC 9))),
      hAssign dvTmp4 (eAdd (eV dvTmp4) (eC (3 * rk.val))),
      hAssign dvTmp1 (eLoad (eV dvTmp4)),
      hIfZero (eXor (eV dvTmp1) (eV dvI))
        (mSeqList
          [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp4) (eC 1))),
            hAssign dvTmp3 (eXor (eV dvTmp3) (eV dvTmp1)),
            hAssign dvTmp1 (eLoad (eAdd (eV dvChCnt) (eV dvTmp3))),
            hAssign dvTmp2 (eMul (eV dvTmp8) (eV dvChArrPtr)),
            hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvQ)),
            hAssign dvTmp4 (eAdd (eV dvChildBase) (eMul (eV dvTmp2) (eC 3))),
            hStore (eAdd (eV dvTmp4) (eC rk.val)) (eV dvTmp1),
            hAssign dvTmp1 (eAdd (eV dvTmp1) (eC 1)),
            hStore (eAdd (eV dvChCnt) (eV dvTmp3)) (eV dvTmp1) ])
        .nop ]

/-- Fills `rankTbl` entries of role kind `rk` for all keys hosted at base vertex `eX dvI`. -/
def packPost2HFillRankKind (m : ℕ) (rk : Fin 3) : MemStmt :=
  mSeqList
    [ hForRange dvJ dvJBnd (eC 0) (eC (lanePackJ (2 ^ m)))
        (hStore (eAdd (eV dvChCnt) (eV dvJ)) (eC 0)),
      hForRange dvJ dvJBnd (eC 0) (eV dvAcc1)
        (mSeqList
          [ hAssign dvTmp8 (eLoad (eAdd (eV dvCopLen) (eV dvJ))),
            hForRange dvQ dvQBnd (eC 0) (eV dvChArrPtr)
              (packPost2HFillRankSub m rk) ]) ]

/-- Builds `rankTbl` (`3 * nX * d * J * Q` words at `dvChildBase`) from `roleTbl` and `graphP`. -/
def packPost2HBuildRankTbl (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurNX)
    (mSeqList
      [ packPost2HBuildCand m,
        packPost2HFillRankKind m 0,
        packPost2HFillRankKind m 1,
        packPost2HFillRankKind m 2 ])

/-- Allocates and fills `roleTbl` and `rankTbl` starting at `dvHeap` (requires `0 < dvCurNX`). -/
def packPost2HBuildRoleRank (m : ℕ) (ℓ : Bool) : MemStmt :=
  mSeqList
    [ hAssign dvChArrPtr (eC (2 ^ m * lanePackQ (2 ^ m))),
      hAssign dvChArrPtr (eShl (eV dvChArrPtr) (eC (packPost2JLog m))),
      hAssign dvRunPref (eMul (eV dvCurNX) (eV dvChArrPtr)),
      hAssign dvHidSum (eShl (eV dvCurNX) (eC (packPost2JLog m))),
      hAssign dvChildV (eV dvHeap),
      hAssign dvTmp1 (eMul (eV dvCurNX) (eC (2 ^ m * lanePackQ (2 ^ m)))),
      hAssign dvChildBase (eAdd (eV dvChildV) (eMul (eV dvTmp1) (eC 9))),
      hAssign dvOpsDst (eAdd (eV dvChildBase) (eMul (eV dvRunPref) (eC 3))),
      hAssign dvCopPtr (eAdd (eV dvOpsDst) (eC (2 * lanePackQ (2 ^ m)))),
      hAssign dvCopLen (eAdd (eV dvCopPtr) (eC (packPost2CandLen m))),
      hAssign dvChCnt (eAdd (eV dvCopLen) (eC (packPost2CandLen m))),
      hAssign dvTermBase (eAdd (eV dvChCnt) (eC (lanePackJ (2 ^ m)))),
      packPost2HBuildRoleTbl m ℓ,
      packPost2HBuildRankTbl m ]

private lemma pp2_hFillRankKind_wf {Bnd m : ℕ} (rk : Fin 3) (hDp : lanePackDPrime m < Bnd) :
    packPost2WF Bnd (packPost2HFillRankKind m rk) := by
  have h3968 := (packPost2_param_bounds m).1
  have hd := (packPost2_param_bounds m).2.1
  have hJ := (packPost2_param_bounds m).2.2.2.1
  have hQ := (packPost2_param_bounds m).2.2.2.2.1
  have hjl := (packPost2_param_bounds m).2.2.2.2.2.2.2.2.2.1
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have hrk := rk.isLt
  have h1 : 1 < Bnd := by omega
  have hHit : packPost2WF Bnd (mSeqList
      [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp4) (eC 1))),
        hAssign dvTmp3 (eXor (eV dvTmp3) (eV dvTmp1)),
        hAssign dvTmp1 (eLoad (eAdd (eV dvChCnt) (eV dvTmp3))),
        hAssign dvTmp2 (eMul (eV dvTmp8) (eV dvChArrPtr)),
        hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvQ)),
        hAssign dvTmp4 (eAdd (eV dvChildBase) (eMul (eV dvTmp2) (eC 3))),
        hStore (eAdd (eV dvTmp4) (eC rk.val)) (eV dvTmp1),
        hAssign dvTmp1 (eAdd (eV dvTmp1) (eC 1)),
        hStore (eAdd (eV dvChCnt) (eV dvTmp3)) (eV dvTmp1) ]) := by
    dsimp only [mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals first
      | exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
      | exact packPost2WF_store rfl rfl rfl rfl (by simp only [HExpr.maxConst]; omega)
          (by simp only [HExpr.maxConst]; omega)
  have hSub : packPost2WF Bnd (packPost2HFillRankSub m rk) := by
    dsimp only [packPost2HFillRankSub, mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals first
      | exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
      | exact packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega) hHit
          (packPost2WF_nop (by omega))
  exact packPost2WF_seq
    (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
      (packPost2WF_store rfl rfl rfl rfl (by simp only [HExpr.maxConst]; omega)
        (by simp only [HExpr.maxConst]; omega)))
    (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
      (packPost2WF_seq
        (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
        (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
          (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega) hSub)))

lemma packPost2HBuildRoleRank_wf {Bnd m : ℕ} (ℓ : Bool) (hDp : lanePackDPrime m < Bnd) :
    packPost2WF Bnd (packPost2HBuildRoleRank m ℓ) := by
  have h3968 := (packPost2_param_bounds m).1
  have hJ := (packPost2_param_bounds m).2.2.2.1
  have hdQ := (packPost2_param_bounds m).2.2.2.2.2.1
  have hM := (packPost2_param_bounds m).2.2.2.2.2.2.1
  have hjl := (packPost2_param_bounds m).2.2.2.2.2.2.2.2.2.1
  have h2Q := (packPost2_param_bounds m).2.2.2.2.2.2.2.2.2.2.1
  have hRk : packPost2WF Bnd (packPost2HBuildRankTbl m) :=
    packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl (by omega)
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
      (packPost2WF_seq (pp2_hBuildCand_wf hDp)
        (packPost2WF_seq (pp2_hFillRankKind_wf 0 hDp)
          (packPost2WF_seq (pp2_hFillRankKind_wf 1 hDp) (pp2_hFillRankKind_wf 2 hDp))))
  dsimp only [packPost2HBuildRoleRank, mSeqList]
  repeat' with_reducible apply packPost2WF_seq
  all_goals first
    | exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
    | exact packPost2HBuildRoleTbl_wf ℓ hDp
    | exact hRk

private def pp2_rankSubClobs : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4]
private def pp2_rankKindClobs : List ℕ :=
  [dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp8]
private def pp2_rankTblClobs : List ℕ :=
  [dvI, dvIBnd, dvAcc1] ++ pp2_rankKindClobs
private def pp2_allocRRClobs : List ℕ :=
  [dvChildV, dvChildBase, dvOpsDst, dvCopPtr, dvCopLen, dvChCnt, dvChArrPtr,
   dvRunPref, dvHidSum, dvTermBase, dvTmp1]

/-- Register slots clobbered by `packPost2HBuildRoleRank`. -/
def packPost2RoleRankClobs : List ℕ :=
  [dvChildV, dvChildBase, dvOpsDst, dvCopPtr, dvCopLen, dvChCnt, dvChArrPtr,
   dvRunPref, dvHidSum, dvTermBase] ++ packPost2RoleTblClobs

/-- Exact heap words allocated by `packPost2HBuildRoleRank`. -/
def packPost2BaseSz (m nX : ℕ) : ℕ :=
  9 * (nX * (2 ^ m * lanePackQ (2 ^ m))) +
    3 * (nX * (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))) +
    (2 * lanePackQ (2 ^ m) + 2 * packPost2CandLen m + lanePackJ (2 ^ m))

private def pp2_rankKindCost (m w : ℕ) : ℕ :=
  (150 + lanePackJ (2 ^ m) * 350) +
    (150 + packPost2CandLen m * (150 +
      (150 + 2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) * (600 * w + 3450 + 200)) + 200))

private def pp2_rankTblCost (m nX w : ℕ) : ℕ :=
  150 + nX * (pp2_candCost m + 3 * pp2_rankKindCost m w + 200)

/-- Fuel bound for `packPost2HBuildRoleRank` (for `0 < nX`). -/
def packPost2RoleRankCost (m nX w : ℕ) : ℕ :=
  25000 * (nX * lanePackJ (2 ^ m) * lanePackDPrime m * lanePackDPrime m) * (w + 1)

private lemma pp2_roleRank_cost_le (m nX w : ℕ) (hnX : 0 < nX) :
    400 * w + 2020 + (packPost2RoleTblCost m nX w + pp2_rankTblCost m nX w) ≤
      packPost2RoleRankCost m nX w := by
  set d := 2 ^ m; set J := lanePackJ d; set Q := lanePackQ d
  set M := packPost2CandLen m; set dp := lanePackDPrime m
  have hdp1 : 3968 ≤ dp := (packPost2_param_bounds m).1
  have hd_dp : d ≤ dp := le_of_lt (packPost2_param_bounds m).2.1
  have hdQ_dp : d * Q ≤ dp := le_of_lt (packPost2_param_bounds m).2.2.2.2.2.1
  have hM_dp : M ≤ dp := le_of_lt (packPost2_param_bounds m).2.2.2.2.2.2.1
  have hJ1 : 1 ≤ J := le_of_lt (lt_trans (by decide : 1 < 12) (packColor_twelve_lt_lanePackJ m))
  have hdp2 : dp ≤ dp * dp := Nat.le_mul_of_pos_right _ (by omega)
  have hJdp2 : dp * dp ≤ J * dp * dp := by
    have := Nat.mul_le_mul_right (dp * dp) hJ1; nlinarith
  have hcand : pp2_candCost m ≤ 2000 * (dp * dp) := by
    dsimp only [pp2_candCost, pp2_rawCost, pp2_dedupCost]
    have h1 : d * (1700 + (150 + d * (1000 + 200)) + 200) ≤ 3250 * (d * d) := by
      have : 1 ≤ d := Nat.one_le_two_pow; nlinarith
    have hdd : d * d ≤ dp := by
      have : 1 ≤ d := Nat.one_le_two_pow
      have hdp3 : 3968 * d ^ 3 ≤ dp := packPost2_dp_ge m
      have : d * d ≤ d ^ 3 := by nlinarith
      nlinarith
    have hMM : M * M ≤ dp * dp := Nat.mul_le_mul hM_dp hM_dp
    have h2 : M * (870 + M * 560 + 200) ≤ 1630 * (dp * dp) := by nlinarith
    change 100 + (150 + d * (1700 + (150 + d * (1000 + 200)) + 200)) +
      (60 + (150 + M * (870 + M * 560 + 200))) ≤ _
    nlinarith
  have hrk : pp2_rankKindCost m w ≤ 5000 * (J * dp * dp) * (w + 1) := by
    dsimp only [pp2_rankKindCost]
    have hMdQ : M * (d * J * Q) ≤ J * dp * dp := by
      have e : M * (d * J * Q) = J * (M * (d * Q)) := by ring
      rw [e]; have := Nat.mul_le_mul_left J (Nat.mul_le_mul hM_dp hdQ_dp); nlinarith
    have hsub : 600 * w + 3450 + 200 ≤ 3650 * (w + 1) := by omega
    have hm1 : M * (d * J * Q * (600 * w + 3450 + 200)) ≤
        3650 * (J * dp * dp) * (w + 1) := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul hMdQ hsub).trans_eq (by ring)
    have hM500 : M * 500 ≤ 500 * (J * dp * dp) := by nlinarith
    have hJ350 : 300 + J * 350 ≤ 650 * (J * dp * dp) := by nlinarith
    have hbase : 1150 * (J * dp * dp) ≤ 1150 * (J * dp * dp) * (w + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hexp : M * (150 + (150 + d * J * Q * (600 * w + 3450 + 200)) + 200) =
        M * 500 + M * (d * J * Q * (600 * w + 3450 + 200)) := by ring
    change (150 + J * 350) +
      (150 + M * (150 + (150 + d * J * Q * (600 * w + 3450 + 200)) + 200)) ≤ _
    rw [hexp]; nlinarith
  have hper : pp2_candCost m + 3 * pp2_rankKindCost m w + 200 ≤
      18000 * (J * dp * dp) * (w + 1) := by
    have hc' : pp2_candCost m + 200 ≤ 2200 * (J * dp * dp) * (w + 1) :=
      le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ (by omega))
    nlinarith
  set T := nX * J * dp * dp
  have hT1 : 1 ≤ T := by
    have : 1 ≤ J * dp * dp := by nlinarith
    have := Nat.mul_le_mul hnX this; nlinarith [show nX * (J * dp * dp) = T by ring]
  have hrt : nX * (pp2_candCost m + 3 * pp2_rankKindCost m w + 200) ≤ 18000 * T * (w + 1) :=
    (Nat.mul_le_mul_left nX hper).trans_eq (by dsimp only [T]; ring)
  have hrl : 100 * nX * dp * (w + 1) ≤ 100 * T * (w + 1) := by
    have : nX * dp ≤ T := by
      have := Nat.mul_le_mul_left nX (le_trans hdp2 hJdp2)
      rwa [show nX * (J * dp * dp) = T by ring] at this
    nlinarith
  have hfix : 400 * w + 2020 + 150 + 150 ≤ 3000 * T * (w + 1) := by nlinarith
  dsimp only [packPost2RoleTblCost, pp2_rankTblCost, packPost2RoleRankCost]
  change 400 * w + 2020 + (150 + 100 * nX * dp * (w + 1) +
    (150 + nX * (pp2_candCost m + 3 * pp2_rankKindCost m w + 200))) ≤ 25000 * T * (w + 1)
  nlinarith

private lemma pp2_hFillRankSub_hit_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {G : LaneBaseGraph} (P : LanePackSetup G) {nX m : ℕ} (eX : Fin nX ≃ G.X)
    (hm_eq : P.m = m) (hc : P.RoleCounts) (ℓ : Bool) (rk : Fin 3)
    {rankP cntP rBase : ℕ} (hrB300 : 300 ≤ rBase) (hrB1_w : rBase + 1 < 2 ^ w)
    (hRk300 : 300 ≤ rankP)
    (hRkEnd : rankP + 3 * (nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))) ≤ cntP)
    (hCt_w : cntP + lanePackJ (2 ^ P.m) < 2 ^ w)
    (hdJQ_h : G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m) < 2 ^ (w - 1))
    (hdQ_w : G.d * lanePackQ (2 ^ P.m) < 2 ^ w)
    (iw ix : Fin nX) (sub ij0 rT : ℕ) (seen : List P.Key) (k : P.Key)
    (hij0 : ij0 < lanePackJ (2 ^ P.m)) (hrT : rT < lanePackJ (2 ^ P.m))
    (hsub : sub < G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))
    (hkIdx : ix.val * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)) + sub =
      packPost2KeyIdx P eX k)
    (hpre : seen ++ [k] <+: canonKeyCand P (eX iw))
    (hkh : (packPost2KindHost P ℓ rk k).1 =
      (eX iw, canonTagEquiv P.m ⟨ij0 ^^^ rT, packPost2_xor_lt_J hij0 hrT⟩))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hInv : pp2_rankInv wm rankP cntP P eX ℓ iw rk seen)
    (hmT : wm (rBase + 1) = rT)
    (hr4 : wm dvTmp4 = rBase) (hr3 : wm dvTmp3 = ij0) (hr8 : wm dvTmp8 = ix.val)
    (hrQ : wm dvQ = sub)
    (hrDJQ : wm dvChArrPtr = G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))
    (hrRk : wm dvChildBase = rankP) (hrCt : wm dvChCnt = cntP) :
    packPost2Spec w R A u Dc
      (mSeqList
        [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp4) (eC 1))),
          hAssign dvTmp3 (eXor (eV dvTmp3) (eV dvTmp1)),
          hAssign dvTmp1 (eLoad (eAdd (eV dvChCnt) (eV dvTmp3))),
          hAssign dvTmp2 (eMul (eV dvTmp8) (eV dvChArrPtr)),
          hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvQ)),
          hAssign dvTmp4 (eAdd (eV dvChildBase) (eMul (eV dvTmp2) (eC 3))),
          hStore (eAdd (eV dvTmp4) (eC rk.val)) (eV dvTmp1),
          hAssign dvTmp1 (eAdd (eV dvTmp1) (eC 1)),
          hStore (eAdd (eV dvChCnt) (eV dvTmp3)) (eV dvTmp1) ])
      (200 * w + 1550) wm
      (fun w' => pp2_rankInv w' rankP cntP P eX ℓ iw rk (seen ++ [k]) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_rankSubClobs →
          pp2_rankSafe rankP cntP P eX ℓ iw rk x → w' x = wm x) := by
  have _ := hm_eq
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have h3h : 3 < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  set dJQ := G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)
  set jv := ij0 ^^^ rT
  have hjv : jv < lanePackJ (2 ^ P.m) := packPost2_xor_lt_J hij0 hrT
  let jf : Fin (lanePackJ (2 ^ P.m)) := ⟨jv, hjv⟩
  let v : P.NewBase := (eX iw, canonTagEquiv P.m jf)
  obtain ⟨hrk_eq, hc_lt⟩ := packPost2_kindRank_eq_of_prefix P ℓ rk v seen k hpre hkh
  set c := (packPost2KindFilter P ℓ rk v seen).length
  have hc1_w : c + 1 < 2 ^ w :=
    lt_of_le_of_lt (hc_lt.trans_eq (packPost2_kindKeys_length P hc ℓ rk v)) hdQ_w
  have hCt300 : 300 ≤ cntP := le_trans hRk300 (packPost2_le_of_add_le hRkEnd)
  have hCt_lt_w : cntP < 2 ^ w := packPost2_lt_of_add_lt hCt_w
  have hki_lt : packPost2KeyIdx P eX k < nX * dJQ :=
    hkIdx ▸ packPost2_mul_add_lt ix.isLt hsub
  have hra_le : rankP + 3 * packPost2KeyIdx P eX k + 3 ≤ cntP :=
    packPost2_stride_le hki_lt hRkEnd
  set ra := rankP + 3 * packPost2KeyIdx P eX k + rk.val
  have hra_ct : ra < cntP := packPost2_off_lt rk.isLt hra_le
  have hra_w : ra < 2 ^ w := lt_trans hra_ct hCt_lt_w
  have hra300 : 300 ≤ ra := packPost2_ge_add (packPost2_ge_add hRk300 _) _
  have hki_w : packPost2KeyIdx P eX k < 2 ^ w := by
    have : packPost2KeyIdx P eX k ≤ 3 * packPost2KeyIdx P eX k :=
      Nat.le_mul_of_pos_left _ (by decide)
    exact lt_of_le_of_lt (le_trans this (Nat.le_add_left _ rankP))
      (packPost2_lt_of_add_lt hra_w)
  have hca_w : cntP + jv < 2 ^ w := packPost2_off_lt_w hjv le_rfl hCt_w
  have hca300 : 300 ≤ cntP + jv := packPost2_ge_add hCt300 jv
  have hcost : 150 + (150 + (150 + ((100 * w + 200) + (150 + ((100 * w + 300) +
      (150 + (150 + 150))))))) ≤ 200 * w + 1550 := le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aLoadAddC hw dvTmp1 dvTmp4 1 (by decide) hwm hr4 (packPost2_ge32 hrB300)
      hrB1_w hmT) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aXorV hw dvTmp3 dvTmp3 dvTmp1 (by decide) (by decide) hw1'
      ((f1 dvTmp3 (by decide) (by decide)).trans hr3) v1) ?_
  intro w2 hw2' ⟨v2, f2⟩
  have h2 : ∀ x, 32 ≤ x → x ∉ pp2_rankSubClobs → w2 x = wm x := fun x hx hn =>
    (f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      (f1 x hx (packPost2_ne_of_notMem (by decide) hn))
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aLoadAddV hw dvTmp1 dvChCnt dvTmp3 (by decide) (by decide) hw2'
      ((h2 dvChCnt (by decide) (by decide)).trans hrCt) v2 (packPost2_ge32 hCt300) hca_w
      ((packPost2_fr_cl_heap h2 (by decide) hca300).trans (hInv.1 jf))) ?_
  intro w3 hw3' ⟨v3, f3⟩
  have h3 := packPost2_fr_step h2 f3 (by decide)
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aMulV hw dvTmp2 dvTmp8 dvChArrPtr (by decide) (by decide) hw3'
      ((h3 dvTmp8 (by decide) (by decide)).trans hr8)
      ((h3 dvChArrPtr (by decide) (by decide)).trans hrDJQ) hdJQ_h
      (packPost2_lt_of_add_lt (hkIdx.symm ▸ hki_w))) ?_
  intro w4 hw4' ⟨v4, f4⟩
  have h4 := packPost2_fr_step h3 f4 (by decide)
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aAddV hw dvTmp2 dvTmp2 dvQ (by decide) (by decide) hw4' v4
      ((h4 dvQ (by decide) (by decide)).trans hrQ) (hkIdx.symm ▸ hki_w)) ?_
  intro w5 hw5' ⟨v5, f5⟩; rw [hkIdx] at v5
  have h5 := packPost2_fr_step h4 f5 (by decide)
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aAddMulC hw dvTmp4 dvChildBase dvTmp2 3 (by decide) (by decide) hw5'
      ((h5 dvChildBase (by decide) (by decide)).trans hrRk) v5 h3h
      (packPost2_lt_of_add_lt hra_w)) ?_
  intro w6 hw6' ⟨v6, f6⟩
  have h6 := packPost2_fr_step h5 f6 (by decide)
  have hc6 : w6 dvTmp1 = c :=
    (f6 dvTmp1 (by decide) (by decide)).trans ((f5 dvTmp1 (by decide) (by decide)).trans
      ((f4 dvTmp1 (by decide) (by decide)).trans v3))
  have hj6 : w6 dvTmp3 = jv :=
    (f6 dvTmp3 (by decide) (by decide)).trans ((f5 dvTmp3 (by decide) (by decide)).trans
      ((f4 dvTmp3 (by decide) (by decide)).trans ((f3 dvTmp3 (by decide) (by decide)).trans v2)))
  refine packPost2_spec_seq hw1 hw6'
    (packPost2_sAddCV hw dvTmp4 rk.val dvTmp1 (by decide) (by decide) hw6' v6 hra_w hc6) ?_
  intro w7 hw7' ⟨s7, f7⟩
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_aAddC hw dvTmp1 dvTmp1 1 (by decide) hw7'
      ((packPost2_fr_reg f7 hra300 (by decide)).trans hc6) hc1_w) ?_
  intro w8 hw8' ⟨v8, f8⟩
  refine packPost2_spec_mono le_rfl
    (packPost2_sAddVV hw dvChCnt dvTmp3 dvTmp1 (by decide) (by decide) (by decide) hw8'
      ((f8 dvChCnt (by decide) (by decide)).trans ((packPost2_fr_reg f7 hra300 (by decide)).trans
        ((h6 dvChCnt (by decide) (by decide)).trans hrCt)))
      ((f8 dvTmp3 (by decide) (by decide)).trans
        ((packPost2_fr_reg f7 hra300 (by decide)).trans hj6)) hca_w v8) ?_
  intro w9 ⟨s9, f9⟩
  have hkeep : ∀ x, 300 ≤ x → x ≠ ra → x ≠ cntP + jv → w9 x = wm x := fun x hx h1' h2' =>
    (f9 x (packPost2_ge32 hx) h2').trans ((packPost2_fr_heap f8 (by decide) hx).trans
      ((f7 x (packPost2_ge32 hx) h1').trans (packPost2_fr_cl_heap h6 (by decide) hx)))
  have hra_ne_ca : ra ≠ cntP + jv := Nat.ne_of_lt (lt_of_lt_of_le hra_ct (Nat.le_add_right _ _))
  have hs_ra : w9 ra = packPost2KindRank P ℓ rk k :=
    (f9 ra (packPost2_ge32 hra300) hra_ne_ca).trans
      ((packPost2_fr_heap f8 (by decide) hra300).trans (s7.trans hrk_eq.symm))
  refine ⟨⟨fun j' => ?_, fun k' hk' hh' => ?_⟩, fun x hx hn ⟨hs1, hs2⟩ => ?_⟩
  · rw [packPost2_kindFilter_append]
    by_cases hje : j' = jf
    · subst hje
      rw [packPost2_kindFilter_singleton_pos P ℓ rk v k hkh, List.length_append,
        List.length_singleton]
      exact s9
    · have hvne : (packPost2KindHost P ℓ rk k).1 ≠ (eX iw, canonTagEquiv P.m j') := by
        rw [hkh]; intro he
        exact hje ((canonTagEquiv P.m).injective (congrArg Prod.snd he)).symm
      rw [packPost2_kindFilter_singleton_neg P ℓ rk _ k hvne, List.append_nil]
      have hne_c : cntP + j'.val ≠ cntP + jv := fun h => hje (Fin.ext (Nat.add_left_cancel h))
      have hne_r : cntP + j'.val ≠ ra :=
        Nat.ne_of_gt (lt_of_lt_of_le hra_ct (Nat.le_add_right _ _))
      exact (hkeep _ (packPost2_ge_add hCt300 _) hne_r hne_c).trans (hInv.1 j')
  · rcases List.mem_append.mp hk' with hm | hm
    · by_cases hke : k' = k
      · exact hke ▸ hs_ra
      · have hne_r : rankP + 3 * packPost2KeyIdx P eX k' + rk.val ≠ ra := fun h =>
          hke (packPost2_keyIdx_inj P eX (pp2_stride3_inj rk.isLt rk.isLt h).1)
        have hk'_lt : packPost2KeyIdx P eX k' < nX * dJQ :=
          (packPost2_keyIdx_lt P eX k').trans_eq (by dsimp only [dJQ]; ring)
        have hne_c : rankP + 3 * packPost2KeyIdx P eX k' + rk.val ≠ cntP + jv :=
          Nat.ne_of_lt (lt_of_lt_of_le
            (packPost2_off_lt rk.isLt (packPost2_stride_le hk'_lt hRkEnd))
            (Nat.le_add_right _ _))
        exact (hkeep _ (packPost2_ge_add (packPost2_ge_add hRk300 _) _) hne_r hne_c).trans
          (hInv.2 k' hm hh')
    · exact (List.mem_singleton.mp hm) ▸ hs_ra
  · have hne_r : x ≠ ra := by
      rcases hs1 with hrg | ⟨k', rk', rfl, hdisj⟩
      · exact packPost2_ne_of_rg (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          (packPost2_off_lt rk.isLt (packPost2_stride_le hki_lt le_rfl)) hrg
      · intro he
        obtain ⟨hki, hrk'⟩ := pp2_stride3_inj rk'.isLt rk.isLt he
        have hk' := packPost2_keyIdx_inj P eX hki
        have hr' : rk' = rk := Fin.ext hrk'
        subst hk'; subst hr'
        exact hdisj.elim (fun h => h rfl) (fun h => h (congrArg Prod.fst hkh))
    have hne_c : x ≠ cntP + jv :=
      packPost2_ne_of_rg (Nat.le_add_right _ _) (Nat.add_lt_add_left hjv cntP) hs2
    exact (f9 x hx hne_c).trans ((f8 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f7 x hx hne_r).trans (h6 x hx hn)))

private lemma pp2_hFillRankSub_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (ℓ : Bool) (rk : Fin 3) {roleP rankP cntP : ℕ}
    (hRp300 : 300 ≤ roleP)
    (hRpEnd : roleP + 9 * (cf.nX * (cf.G.d * lanePackQ (2 ^ m))) ≤ rankP)
    (hRkEnd : rankP + 3 * (cf.nX * (cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))) ≤ cntP)
    (hCt_w : cntP + lanePackJ (2 ^ m) < 2 ^ w)
    (hdJQ_h : cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) < 2 ^ (w - 1))
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    (iw ix : Fin cf.nX) (sub : ℕ)
    (hsub : sub < cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))
    (seen : List (canonPackSetup cf.G hd hL cf.eX).Key)
    (hpre : let P := canonPackSetup cf.G hd hL cf.eX
      seen ++ [(packPost2SubKeyList P (cf.eX ix))[sub]'(by
        rw [packPost2_subKeyList_length]; exact hsub)] <+: canonKeyCand P (cf.eX iw))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hRole : packPost2RoleTblMem wm roleP (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ)
    (hInv : pp2_rankInv wm rankP cntP (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ iw rk seen)
    (hrI : wm dvI = iw.val) (hr8 : wm dvTmp8 = ix.val) (hrQ : wm dvQ = sub)
    (hrDJQ : wm dvChArrPtr = cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))
    (hrRp : wm dvChildV = roleP) (hrRk : wm dvChildBase = rankP) (hrCt : wm dvChCnt = cntP) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let k := (packPost2SubKeyList P (cf.eX ix))[sub]'(by
      rw [packPost2_subKeyList_length]; exact hsub)
    packPost2Spec w R A u Dc (packPost2HFillRankSub m rk) (600 * w + 3450) wm
      (fun w' => pp2_rankInv w' rankP cntP P cf.eX ℓ iw rk (seen ++ [k]) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_rankSubClobs →
          pp2_rankSafe rankP cntP P cf.eX ℓ iw rk x → w' x = wm x) := by
  intro P k
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  obtain ⟨hm_w, _, _, hjl_w⟩ := packPost2_bits_lt_w hbits_w
  set J := lanePackJ (2 ^ m); set Q := lanePackQ (2 ^ m)
  have hQp : 0 < Q := P.lanePackQ_pos
  have hJp : 0 < J := packJ_pos P
  have h2Q_w : 2 * Q < 2 ^ w :=
    lt_trans (packPost2_param_bounds m).2.2.2.2.2.2.2.2.2.2.1 hDp_w
  have hQh : Q < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 h2Q_w
  have hJw : J < 2 ^ w := lt_trans (packPost2_param_bounds m).2.2.2.1 hDp_w
  have hdQ_w : cf.G.d * Q < 2 ^ w :=
    hd.symm ▸ lt_trans (packPost2_param_bounds m).2.2.2.2.2.1 hDp_w
  have h9h : 9 < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  have hRk300 : 300 ≤ rankP := le_trans hRp300 (packPost2_le_of_add_le hRpEnd)
  have hCt300 : 300 ≤ cntP := le_trans hRk300 (packPost2_le_of_add_le hRkEnd)
  have hRk_w : rankP < 2 ^ w :=
    lt_of_le_of_lt (packPost2_le_of_add_le hRkEnd) (packPost2_lt_of_add_lt hCt_w)
  have hsq : sub / Q < cf.G.d * J := Nat.div_lt_of_lt_mul (hsub.trans_eq (Nat.mul_comm _ _))
  have hh0 : (sub / Q) / J < cf.G.d := Nat.div_lt_of_lt_mul (hsq.trans_eq (Nat.mul_comm _ _))
  let h0f : Fin cf.G.d := ⟨(sub / Q) / J, hh0⟩
  let qf : Fin Q := ⟨sub % Q, Nat.mod_lt _ hQp⟩
  set ij0 := (sub / Q) % J
  have hij0 : ij0 < J := Nat.mod_lt _ hJp
  have hk_eq : k = (cf.eX ix, h0f, canonTagEquiv P.m ⟨ij0, hij0⟩, qf) :=
    packPost2_subKeyList_getElem P (cf.eX ix) sub hsub
  have hxh_eq : ix.val * 2 ^ m + h0f.val = ix.val * cf.G.d + h0f.val :=
    congrArg (fun d => ix.val * d + h0f.val) hd.symm
  set rIdx := (ix.val * cf.G.d + h0f.val) * Q + qf.val
  have hrIdx_eq : qf.val + Q * (ix.val * cf.G.d + h0f.val) = rIdx := by
    dsimp only [rIdx]; ring
  have hrIdx_lt : rIdx < cf.nX * (cf.G.d * Q) := by
    have h := packPost2_mul_add_lt (packPost2_mul_add_lt ix.isLt hh0) qf.isLt
    rwa [Nat.mul_assoc] at h
  have hrow_le : roleP + 9 * rIdx + 9 ≤ rankP := packPost2_stride_le hrIdx_lt hRpEnd
  set rBase := roleP + 9 * rIdx + 3 * rk.val
  have hrB300 : 300 ≤ rBase := packPost2_ge_add (packPost2_ge_add hRp300 _) _
  have hrB1_w : rBase + 1 < 2 ^ w := by
    have h3 : 3 * rk.val + 1 < 9 := by have := rk.isLt; omega
    rw [show rBase + 1 = roleP + 9 * rIdx + (3 * rk.val + 1) from Nat.add_assoc _ _ _]
    exact packPost2_off_lt_w h3 hrow_le hRk_w
  have hrB_w : rBase < 2 ^ w := packPost2_lt_of_add_lt hrB1_w
  have hr0_w : roleP + 9 * rIdx < 2 ^ w := packPost2_lt_of_add_lt hrB_w
  have hrIdx_w : rIdx < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 9))
      (Nat.le_add_left _ roleP)) hr0_w
  have hxh_w : ix.val * cf.G.d + h0f.val < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hQp) (packPost2_lt_of_add_lt hrIdx_w)
  obtain ⟨hrY, hrT, _⟩ := hRole ix h0f qf rk
  have hcost : (100 * w + 200) + ((100 * w + 200) + (150 + (150 + (200 + ((100 * w + 300) +
      ((100 * w + 300) + (150 + (100 + (150 + (200 * w + 1550)))))))))) ≤ 600 * w + 3450 :=
    le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aModC hw dvTmp1 dvQ Q (by decide) hwm hrQ (lt_trans hsub hdJQ_h) hQp
      (le_of_lt h2Q_w)) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aDivC hw dvTmp2 dvQ Q (by decide) hw1'
      ((f1 dvQ (by decide) (by decide)).trans hrQ) (lt_trans hsub hdJQ_h) hQp
      (le_of_lt h2Q_w)) ?_
  intro w2 hw2' ⟨v2, f2⟩
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aAndC hw dvTmp3 dvTmp2 (J - 1) (by decide) hw2' v2 (packPost2_sub_lt hJw 1)) ?_
  intro w3 hw3' ⟨v3, f3⟩; rw [packPost2_and_J_sub_one] at v3
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aShrC hw dvTmp2 dvTmp2 (packPost2JLog m) (by decide) hw3'
      ((f3 dvTmp2 (by decide) (by decide)).trans v2) hjl_w) ?_
  intro w4 hw4' ⟨v4, f4⟩; rw [packPost2_shr_jlog] at v4
  have h4 : ∀ x, 32 ≤ x → x ∉ pp2_rankSubClobs → w4 x = wm x := fun x hx hn =>
    (f4 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f3 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          (f1 x hx (packPost2_ne_of_notMem (by decide) hn))))
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aShlAdd hw dvTmp2 dvTmp8 m dvTmp2 (by decide) (by decide) hw4'
      ((h4 dvTmp8 (by decide) (by decide)).trans hr8) v4 hm_w (hxh_eq.symm ▸ hxh_w)) ?_
  intro w5 hw5' ⟨v5, f5⟩; rw [hxh_eq] at v5
  have hq5 : w5 dvTmp1 = qf.val :=
    (f5 dvTmp1 (by decide) (by decide)).trans ((f4 dvTmp1 (by decide) (by decide)).trans
      ((f3 dvTmp1 (by decide) (by decide)).trans ((f2 dvTmp1 (by decide) (by decide)).trans v1)))
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aAddMulC hw dvTmp2 dvTmp1 dvTmp2 Q (by decide) (by decide) hw5' hq5 v5 hQh
      (hrIdx_eq.symm ▸ hrIdx_w)) ?_
  intro w6 hw6' ⟨v6, f6⟩; rw [hrIdx_eq] at v6
  have h6 := packPost2_fr_step (packPost2_fr_step h4 f5 (by decide)) f6 (by decide)
  refine packPost2_spec_seq hw1 hw6'
    (packPost2_aAddMulC hw dvTmp4 dvChildV dvTmp2 9 (by decide) (by decide) hw6'
      ((h6 dvChildV (by decide) (by decide)).trans hrRp) v6 h9h hr0_w) ?_
  intro w7 hw7' ⟨v7, f7⟩
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_aAddC hw dvTmp4 dvTmp4 (3 * rk.val) (by decide) hw7' v7 hrB_w) ?_
  intro w8 hw8' ⟨v8, f8⟩
  have h8 := packPost2_fr_step (packPost2_fr_step h6 f7 (by decide)) f8 (by decide)
  refine packPost2_spec_seq hw1 hw8'
    (packPost2_aLoadV hw dvTmp1 dvTmp4 (by decide) hw8' v8 (packPost2_ge32 hrB300)
      ((packPost2_fr_cl_heap h8 (by decide) hrB300).trans hrY)) ?_
  intro w9 hw9' ⟨v9, f9⟩
  have h9 := packPost2_fr_step h8 f9 (by decide)
  obtain ⟨hcX, hcT, _⟩ := packPost2_kindHost_coords P cf.eX ℓ rk k
  have hcX' : (cf.eX.symm (packPost2KindHost P ℓ rk k).1.1).val =
      (packPost2RoleTriple P cf.eX ℓ rk (cf.eX ix) h0f qf).1 := by
    rw [hk_eq] at hcX ⊢; exact hcX
  refine packPost2_spec_ifEq_v hw dvTmp1 dvI (by decide) (by decide) hw9' v9
    ((h9 dvI (by decide) (by decide)).trans hrI) ?_ ?_
  · intro heq wa hwa hfa
    have ha : ∀ x, 32 ≤ x → x ∉ pp2_rankSubClobs → wa x = wm x :=
      fun x hx hn => (hfa x hx).trans (h9 x hx hn)
    have hrT_lt : (packPost2RoleTriple P cf.eX ℓ rk (cf.eX ix) h0f qf).2.1 <
        lanePackJ (2 ^ P.m) := (packPost2_roleTriple_lt P cf.eX ℓ rk (cf.eX ix) h0f qf).2.1
    have hkh : (packPost2KindHost P ℓ rk k).1 =
        (cf.eX iw, canonTagEquiv P.m ⟨ij0 ^^^ _, packPost2_xor_lt_J hij0 hrT_lt⟩) := by
      refine Prod.ext ?_ ?_
      · exact cf.eX.symm.injective (Fin.ext ((hcX'.trans heq).trans
          (congrArg Fin.val (cf.eX.symm_apply_apply iw)).symm))
      · apply (canonTagEquiv P.m).symm.injective
        rw [Equiv.symm_apply_apply]
        apply Fin.ext
        have ht : ((canonTagEquiv P.m).symm (packPost2KindHost P ℓ rk k).1.2).val =
            ij0 ^^^ (packPost2RoleTriple P cf.eX ℓ rk (cf.eX ix) h0f qf).2.1 := by
          rw [hk_eq] at hcT ⊢
          simpa only [Equiv.symm_apply_apply] using hcT
        exact ht
    have hkIdx : ix.val * (cf.G.d * J * Q) + sub = packPost2KeyIdx P cf.eX k := by
      rw [hk_eq]; dsimp only [packPost2KeyIdx, h0f, qf, ij0]
      rw [cf.eX.symm_apply_apply, Equiv.symm_apply_apply]
      have e1 : sub / Q * Q + sub % Q = sub := Nat.div_add_mod' sub Q
      have e2 : sub / Q / J * J + sub / Q % J = sub / Q := Nat.div_add_mod' (sub / Q) J
      change ix.val * (cf.G.d * J * Q) + sub =
        ((ix.val * cf.G.d + sub / Q / J) * J + sub / Q % J) * Q + sub % Q
      calc ix.val * (cf.G.d * J * Q) + sub
          = ix.val * (cf.G.d * J * Q) + ((sub / Q / J * J + sub / Q % J) * Q + sub % Q) := by
            rw [e2, e1]
        _ = _ := by ring
    have hj_a : wa dvTmp3 = ij0 :=
      (hfa dvTmp3 (by decide)).trans ((f9 dvTmp3 (by decide) (by decide)).trans
        ((f8 dvTmp3 (by decide) (by decide)).trans ((f7 dvTmp3 (by decide) (by decide)).trans
          ((f6 dvTmp3 (by decide) (by decide)).trans ((f5 dvTmp3 (by decide) (by decide)).trans
            ((f4 dvTmp3 (by decide) (by decide)).trans v3))))))
    have hInva := pp2_rankInv_frame_heap hRk300 hCt300 hInv
      (fun _ hx => packPost2_fr_cl_heap ha (by decide) hx)
    refine packPost2_spec_mono le_rfl
      (pp2_hFillRankSub_hit_spec hw P cf.eX rfl P.roleCounts ℓ rk hrB300 hrB1_w hRk300 hRkEnd
        hCt_w hdJQ_h hdQ_w iw ix sub ij0 _ seen k hij0 hrT_lt hsub hkIdx hpre hkh hwa hInva
        ((packPost2_fr_cl_heap ha (by decide) (packPost2_ge_add hrB300 1)).trans hrT)
        ((hfa dvTmp4 (by decide)).trans ((f9 dvTmp4 (by decide) (by decide)).trans v8))
        hj_a ((ha dvTmp8 (by decide) (by decide)).trans hr8)
        ((ha dvQ (by decide) (by decide)).trans hrQ)
        ((ha dvChArrPtr (by decide) (by decide)).trans hrDJQ)
        ((ha dvChildBase (by decide) (by decide)).trans hrRk)
        ((ha dvChCnt (by decide) (by decide)).trans hrCt)) ?_
    intro wb ⟨hInvb, fb⟩
    exact ⟨hInvb, fun x hx hn hs => (fb x hx hn hs).trans (ha x hx hn)⟩
  · intro hne wa hwa hfa
    have ha : ∀ x, 32 ≤ x → x ∉ pp2_rankSubClobs → wa x = wm x :=
      fun x hx hn => (hfa x hx).trans (h9 x hx hn)
    have hxne : (packPost2KindHost P ℓ rk k).1.1 ≠ cf.eX iw := fun h =>
      hne (hcX'.symm.trans (by rw [h, cf.eX.symm_apply_apply]))
    have hInva := pp2_rankInv_frame_heap hRk300 hCt300 hInv
      (fun _ hx => packPost2_fr_cl_heap ha (by decide) hx)
    refine packPost2_spec_nop hwa ⟨⟨fun j' => ?_, fun k' hk' hh' => ?_⟩,
      fun x hx hn _ => ha x hx hn⟩
    · rw [packPost2_kindFilter_append,
        packPost2_kindFilter_singleton_neg P ℓ rk _ k (fun h => hxne (congrArg Prod.fst h)),
        List.append_nil]
      exact hInva.1 j'
    · rcases List.mem_append.mp hk' with hm | hm
      · exact hInva.2 k' hm hh'
      · exact absurd ((List.mem_singleton.mp hm) ▸ hh') hxne

private lemma pp2_hFillRankKind_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (ℓ : Bool) (rk : Fin 3) {roleP rankP candP cntP : ℕ}
    (hRp300 : 300 ≤ roleP)
    (hRpEnd : roleP + 9 * (cf.nX * (cf.G.d * lanePackQ (2 ^ m))) ≤ rankP)
    (hRkCand : rankP + 3 * (cf.nX * (cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))) ≤ candP)
    (hCandCnt : candP + packPost2CandLen m ≤ cntP)
    (hCt_w : cntP + lanePackJ (2 ^ m) < 2 ^ w)
    (hdJQ_h : cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) < 2 ^ (w - 1))
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    (iw : Fin cf.nX) {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hRole : packPost2RoleTblMem wm roleP (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ)
    (hcLen : (canonRoleCandX (cf.eX iw)).length ≤ packPost2CandLen m)
    (hCand : ∀ (k : ℕ) (hk : k < (canonRoleCandX (cf.eX iw)).length),
      wm (candP + k) = (cf.eX.symm ((canonRoleCandX (cf.eX iw))[k]'hk)).val)
    (hrI : wm dvI = iw.val) (hrAcc : wm dvAcc1 = (canonRoleCandX (cf.eX iw)).length)
    (hrDJQ : wm dvChArrPtr = cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))
    (hrRp : wm dvChildV = roleP) (hrRk : wm dvChildBase = rankP)
    (hrCd : wm dvCopLen = candP) (hrCt : wm dvChCnt = cntP) :
    let P := canonPackSetup cf.G hd hL cf.eX
    packPost2Spec w R A u Dc (packPost2HFillRankKind m rk) (pp2_rankKindCost m w) wm
      (fun w' => (∀ k : P.Key, (packPost2KindHost P ℓ rk k).1.1 = cf.eX iw →
          w' (rankP + 3 * packPost2KeyIdx P cf.eX k + rk.val) = packPost2KindRank P ℓ rk k) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_rankKindClobs →
          pp2_rankSafe rankP cntP P cf.eX ℓ iw rk x → w' x = wm x) := by
  intro P
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  set J := lanePackJ (2 ^ m); set Q := lanePackQ (2 ^ m)
  set dJQ := cf.G.d * J * Q
  let cL := canonRoleCandX (cf.eX iw)
  have hJw : J < 2 ^ w := lt_trans (packPost2_param_bounds m).2.2.2.1 hDp_w
  have hRk300 : 300 ≤ rankP := le_trans hRp300 (packPost2_le_of_add_le hRpEnd)
  have hCd300 : 300 ≤ candP := le_trans hRk300 (packPost2_le_of_add_le hRkCand)
  have hCt300 : 300 ≤ cntP := le_trans hCd300 (packPost2_le_of_add_le hCandCnt)
  have hRkEnd : rankP + 3 * (cf.nX * dJQ) ≤ cntP :=
    le_trans hRkCand (packPost2_le_of_add_le hCandCnt)
  have hCt_lt_w : cntP < 2 ^ w := packPost2_lt_of_add_lt hCt_w
  let InvZ : ℕ → (ℕ → ℕ) → Prop := fun j wz =>
    (∀ i, i < j → wz (cntP + i) = 0) ∧
    ∀ x, 32 ≤ x → x ∉ ([dvJ, dvJBnd] : List ℕ) → (x < cntP ∨ cntP + J ≤ x) → wz x = wm x
  refine packPost2_spec_seq hw1 hwm
    (packPost2_spec_for0_c hw dvJ dvJBnd J (by decide) (by decide) (by decide)
      (stepC := 150) hwm hJw InvZ ?_ ?_ ?_) ?_
  · intro j a b hf ⟨a1, a2⟩
    exact ⟨fun i hi => (packPost2_fr2_heap hf (by decide) (by decide)
        (packPost2_ge_add hCt300 i)).trans (a1 i hi),
      fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn hrg)⟩
  · exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro j hj wz hwz hxz hbz ⟨hz, zfr⟩
    refine packPost2_spec_mono le_rfl
      (packPost2_sAddVC hw dvChCnt dvJ 0 (by decide) (by decide) hwz
        ((packPost2_fr_cl_reg zfr hCt300 (by decide) (by decide)).trans hrCt) hxz
        (packPost2_off_lt_w hj le_rfl hCt_w) (Nat.two_pow_pos w)) ?_
    intro wz' ⟨sz, fz⟩
    have hcj300 : 300 ≤ cntP + j := packPost2_ge_add hCt300 j
    refine ⟨(packPost2_fr_reg fz hcj300 (by decide)).trans hxz,
      (packPost2_fr_reg fz hcj300 (by decide)).trans hbz, fun i hi => ?_,
      fun x hx hn hrg => (fz x hx (packPost2_ne_of_rg (Nat.le_add_right _ _)
        (Nat.add_lt_add_left hj cntP) hrg)).trans (zfr x hx hn hrg)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact (fz _ (packPost2_ge32 (packPost2_ge_add hCt300 i))
        (Nat.ne_of_lt (Nat.add_lt_add_left hlt cntP))).trans (hz i hlt)
    · exact heq ▸ sz
  · intro w0 hw0 ⟨hz0, f0⟩
    have hdJQ_eq : dJQ = 2 ^ m * J * Q := congrArg (fun d => d * J * Q) hd
    let stepJ := 150 + (150 + dJQ * (600 * w + 3450 + 200))
    have hloopC : 150 + cL.length * (stepJ + 200) ≤
        150 + packPost2CandLen m * (150 + (150 + 2 ^ m * J * Q * (600 * w + 3450 + 200)) + 200) :=
      by rw [← hdJQ_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcLen) 150
    let Seen : ℕ → List P.Key := fun j => (cL.take j).flatMap (packPost2SubKeyList P)
    let InvJ : ℕ → (ℕ → ℕ) → Prop := fun j wj =>
      pp2_rankInv wj rankP cntP P cf.eX ℓ iw rk (Seen j) ∧
      ∀ x, 32 ≤ x → x ∉ pp2_rankKindClobs →
        pp2_rankSafe rankP cntP P cf.eX ℓ iw rk x → wj x = wm x
    refine packPost2_spec_mono hloopC
      (packPost2_spec_for0_v hw dvJ dvJBnd dvAcc1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (stepC := stepJ) hw0
        ((packPost2_fr_cl_reg f0 hCt300 (by decide) (by decide)).trans hrAcc) InvJ ?_ ?_ ?_) ?_
    · intro j a b hf ⟨a1, a2⟩
      exact ⟨pp2_rankInv_frame_heap hRk300 hCt300 a1
          (fun _ hx => packPost2_fr2_heap hf (by decide) (by decide) hx),
        fun x hx hn hs => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
          (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn hs)⟩
    · exact ⟨⟨fun j => hz0 j.val j.isLt, fun _ hk => absurd hk List.not_mem_nil⟩,
        fun x hx hn hs => f0 x hx (packPost2_notMem_sub (by decide) hn) hs.2⟩
    · intro j hj wj hwj hxj hbj ⟨jInv, jfr⟩
      set ix := cf.eX.symm (cL[j]'hj)
      have hix_eq : cf.eX ix = cL[j]'hj := cf.eX.apply_symm_apply _
      have hcj_ct : candP + j < cntP := packPost2_off_lt (lt_of_lt_of_le hj hcLen) hCandCnt
      have hcj_safe : pp2_rankSafe rankP cntP P cf.eX ℓ iw rk (candP + j) :=
        ⟨Or.inl (Or.inr (le_trans hRkCand (Nat.le_add_right _ _))), Or.inl hcj_ct⟩
      have hCd_j : wj dvCopLen = candP :=
        (jfr dvCopLen (by decide) (by decide)
          (pp2_rankSafe_reg hRk300 hCt300 (by decide))).trans hrCd
      refine packPost2_spec_seq hw1 hwj
        (packPost2_aLoadAddV hw dvTmp8 dvCopLen dvJ (by decide) (by decide) hwj hCd_j hxj
          (packPost2_ge32 hCd300) (lt_trans hcj_ct hCt_lt_w)
          ((packPost2_fr_cl_rg_heap jfr (by decide) (packPost2_ge_add hCd300 j)
            hcj_safe).trans (hCand j hj))) ?_
      intro w1 hw1' ⟨v1, f1⟩
      let inCl : List ℕ := [dvQ, dvQBnd] ++ pp2_rankSubClobs
      let SeenQ : ℕ → List P.Key := fun s =>
        Seen j ++ (packPost2SubKeyList P (cf.eX ix)).take s
      let InvQ : ℕ → (ℕ → ℕ) → Prop := fun s wq =>
        pp2_rankInv wq rankP cntP P cf.eX ℓ iw rk (SeenQ s) ∧
        ∀ x, 32 ≤ x → x ∉ inCl →
          pp2_rankSafe rankP cntP P cf.eX ℓ iw rk x → wq x = w1 x
      have hDJQ_1 : w1 dvChArrPtr = dJQ :=
        (f1 dvChArrPtr (by decide) (by decide)).trans
          ((jfr dvChArrPtr (by decide) (by decide)
            (pp2_rankSafe_reg hRk300 hCt300 (by decide))).trans hrDJQ)
      refine packPost2_spec_mono le_rfl
        (packPost2_spec_for0_v hw dvQ dvQBnd dvChArrPtr (by decide) (by decide) (by decide)
          (by decide) (by decide) (stepC := 600 * w + 3450) hw1' hDJQ_1 InvQ ?_ ?_ ?_) ?_
      · intro s a b hf ⟨a1, a2⟩
        exact ⟨pp2_rankInv_frame_heap hRk300 hCt300 a1
            (fun _ hx => packPost2_fr2_heap hf (by decide) (by decide) hx),
          fun x hx hn hs => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
            (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn hs)⟩
      · refine ⟨?_, fun _ _ _ _ => rfl⟩
        simpa [SeenQ] using pp2_rankInv_frame_heap hRk300 hCt300 jInv
          (fun _ hx => packPost2_fr_heap f1 (by decide) hx)
      · intro s hs wq hwq hxq hbq ⟨qInv, qfr⟩
        have hq_wm : ∀ x, 32 ≤ x → x ∉ pp2_rankKindClobs →
            pp2_rankSafe rankP cntP P cf.eX ℓ iw rk x → wq x = wm x := fun x hx hn hsf =>
          (qfr x hx (packPost2_notMem_sub (by decide) hn) hsf).trans
            ((f1 x hx (packPost2_ne_of_notMem (by decide) hn)).trans (jfr x hx hn hsf))
        have hRole_q : packPost2RoleTblMem wq roleP P cf.eX ℓ :=
          packPost2RoleTblMem_frame hRole fun x hx1 hx2 =>
            packPost2_fr_cl_rg_heap hq_wm (by decide) (le_trans hRp300 hx1)
              (pp2_rankSafe_out hRkEnd (Or.inl (lt_of_lt_of_le hx2 hRpEnd)))
        have hsl : s < (packPost2SubKeyList P (cf.eX ix)).length := by
          rw [packPost2_subKeyList_length]; exact hs
        have hsnoc : SeenQ (s + 1) =
            SeenQ s ++ [(packPost2SubKeyList P (cf.eX ix))[s]'hsl] := by
          dsimp only [SeenQ]; rw [pp2_take_succ_eq _ s hsl, List.append_assoc]
        have hpre : SeenQ s ++ [(packPost2SubKeyList P (cf.eX ix))[s]'hsl] <+:
            canonKeyCand P (cf.eX iw) := by
          rw [← hsnoc]; dsimp only [SeenQ, Seen]; rw [hix_eq]
          exact pp2_flatMap_take_prefix cL (packPost2SubKeyList P) j hj (s + 1)
        have hqr : ∀ r, 32 ≤ r ∧ r < 300 → r ∉ pp2_rankKindClobs → wq r = wm r :=
          fun r hr hn => hq_wm r hr.1 hn (pp2_rankSafe_reg hRk300 hCt300 hr.2)
        refine packPost2_spec_mono le_rfl
          (pp2_hFillRankSub_spec hw hd hL ℓ rk hRp300 hRpEnd hRkEnd hCt_w hdJQ_h hDp_w hbits_w
            iw ix s hs (SeenQ s) hpre hwq hRole_q qInv
            ((hqr dvI (by decide) (by decide)).trans hrI)
            ((qfr dvTmp8 (by decide) (by decide)
              (pp2_rankSafe_reg hRk300 hCt300 (by decide))).trans v1)
            hxq ((hqr dvChArrPtr (by decide) (by decide)).trans hrDJQ)
            ((hqr dvChildV (by decide) (by decide)).trans hrRp)
            ((hqr dvChildBase (by decide) (by decide)).trans hrRk)
            ((hqr dvChCnt (by decide) (by decide)).trans hrCt)) ?_
        intro wq' ⟨hInv', fq'⟩
        exact ⟨(fq' dvQ (by decide) (by decide)
            (pp2_rankSafe_reg hRk300 hCt300 (by decide))).trans hxq,
          (fq' dvQBnd (by decide) (by decide)
            (pp2_rankSafe_reg hRk300 hCt300 (by decide))).trans hbq,
          hsnoc.symm ▸ hInv',
          fun x hx hn hsf => (fq' x hx (packPost2_notMem_sub (by decide) hn) hsf).trans
            (qfr x hx hn hsf)⟩
      · intro w2 ⟨qInv, qfr⟩
        have hfull : SeenQ dJQ = Seen (j + 1) := by
          have htk : (packPost2SubKeyList P (cf.eX ix)).take dJQ =
              packPost2SubKeyList P (cf.eX ix) :=
            List.take_of_length_le (by rw [packPost2_subKeyList_length]; exact le_rfl)
          dsimp only [SeenQ, Seen]
          rw [htk, hix_eq, pp2_take_succ_eq cL j hj, List.flatMap_append, List.flatMap_singleton]
        exact ⟨(qfr dvJ (by decide) (by decide)
            (pp2_rankSafe_reg hRk300 hCt300 (by decide))).trans
            ((f1 dvJ (by decide) (by decide)).trans hxj),
          (qfr dvJBnd (by decide) (by decide)
            (pp2_rankSafe_reg hRk300 hCt300 (by decide))).trans
            ((f1 dvJBnd (by decide) (by decide)).trans hbj),
          hfull ▸ qInv,
          fun x hx hn hsf => (qfr x hx (packPost2_notMem_sub (by decide) hn) hsf).trans
            ((f1 x hx (packPost2_ne_of_notMem (by decide) hn)).trans (jfr x hx hn hsf))⟩
    · intro w' ⟨hInv, hfr⟩
      have hfull : Seen cL.length = canonKeyCand P (cf.eX iw) := by
        dsimp only [Seen]; rw [List.take_of_length_le le_rfl]; rfl
      rw [hfull] at hInv
      exact ⟨fun k hk => hInv.2 k (hk ▸ packPost2_mem_canonKeyCand_of_kind P ℓ rk k) hk, hfr⟩

private lemma pp2_hBuildRankTbl_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (ℓ : Bool) {graphP roleP rankP rawP candP cntP : ℕ}
    (hGp300 : 300 ≤ graphP) (hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ roleP)
    (hRpEnd : roleP + 9 * (cf.nX * (cf.G.d * lanePackQ (2 ^ m))) ≤ rankP)
    (hRkRaw : rankP + 3 * (cf.nX * (cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))) ≤ rawP)
    (hRawCand : rawP + packPost2CandLen m ≤ candP)
    (hCandCnt : candP + packPost2CandLen m ≤ cntP)
    (hCt_w : cntP + lanePackJ (2 ^ m) < 2 ^ w)
    (hdJQ_h : cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) < 2 ^ (w - 1))
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf)
    (hRole : packPost2RoleTblMem wm roleP (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ)
    (hrNX : wm dvCurNX = cf.nX) (hrG : wm dvCurGraph = graphP)
    (hrDJQ : wm dvChArrPtr = cf.G.d * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))
    (hrRp : wm dvChildV = roleP) (hrRk : wm dvChildBase = rankP)
    (hrRaw : wm dvCopPtr = rawP) (hrCd : wm dvCopLen = candP) (hrCt : wm dvChCnt = cntP) :
    packPost2Spec w R A u Dc (packPost2HBuildRankTbl m) (pp2_rankTblCost m cf.nX w) wm
      (fun w' => packPost2RankTblMem w' rankP (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ ∧
        ∀ x, 32 ≤ x → x ∉ pp2_rankTblClobs →
          (x < rankP ∨ cntP + lanePackJ (2 ^ m) ≤ x) → w' x = wm x) := by
  let P := canonPackSetup cf.G hd hL cf.eX
  set J := lanePackJ (2 ^ m); set Q := lanePackQ (2 ^ m); set M := packPost2CandLen m
  set dJQ := cf.G.d * J * Q
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hm_w : m < w := (packPost2_bits_lt_w hbits_w).1
  have hRp300 : 300 ≤ roleP := le_trans hGp300 (packPost2_le_of_add_le hGpEnd)
  have hRk300 : 300 ≤ rankP := le_trans hRp300 (packPost2_le_of_add_le hRpEnd)
  have hRaw300 : 300 ≤ rawP := le_trans hRk300 (packPost2_le_of_add_le hRkRaw)
  have hCd300 : 300 ≤ candP := le_trans hRaw300 (packPost2_le_of_add_le hRawCand)
  have hCt300 : 300 ≤ cntP := le_trans hCd300 (packPost2_le_of_add_le hCandCnt)
  have hRkCand : rankP + 3 * (cf.nX * dJQ) ≤ candP :=
    le_trans hRkRaw (packPost2_le_of_add_le hRawCand)
  have hRkEnd : rankP + 3 * (cf.nX * dJQ) ≤ cntP :=
    le_trans hRkCand (packPost2_le_of_add_le hCandCnt)
  have hGpRaw : graphP + 6 * (cf.nX * cf.G.d) ≤ rawP :=
    le_trans hGpEnd (le_trans (packPost2_le_of_add_le hRpEnd) (packPost2_le_of_add_le hRkRaw))
  have hC_w : candP + M < 2 ^ w := lt_of_le_of_lt hCandCnt (packPost2_lt_of_add_lt hCt_w)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun i wi =>
    (∀ (k : P.Key) (rk : Fin 3),
      (cf.eX.symm (packPost2KindHost P ℓ rk k).1.1).val < i →
      wi (rankP + 3 * packPost2KeyIdx P cf.eX k + rk.val) = packPost2KindRank P ℓ rk k) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_rankTblClobs → (x < rankP ∨ cntP + J ≤ x) → wi x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_v hw dvI dvIBnd dvCurNX (by decide) (by decide) (by decide)
      (by decide) (by decide) (stepC := pp2_candCost m + 3 * pp2_rankKindCost m w)
      hwm hrNX Inv ?_ ?_ ?_) ?_
  · intro i a b hf ⟨a1, a2⟩
    exact ⟨fun k rk hk => (packPost2_fr2_heap hf (by decide) (by decide)
        (packPost2_ge_add (packPost2_ge_add hRk300 _) _)).trans (a1 k rk hk),
      fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn hrg)⟩
  · exact ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro i hi wi hwi hxi hbi ⟨iok, ifr⟩
    let iw : Fin cf.nX := ⟨i, hi⟩
    have hGi : PackGraphTblMem wi graphP cf :=
      packGraphTblMem_frame hG fun x hx1 hx2 =>
        packPost2_fr_cl_rg_heap ifr (by decide) (le_trans hGp300 hx1)
          (Or.inl (lt_of_lt_of_le hx2 (le_trans hGpEnd (packPost2_le_of_add_le hRpEnd))))
    have hir : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_rankTblClobs → wi s = wm s :=
      fun _ hs hn => packPost2_fr_cl_reg ifr hRk300 hs hn
    have hstepC : pp2_candCost m + (pp2_rankKindCost m w +
        (pp2_rankKindCost m w + pp2_rankKindCost m w)) ≤
        pp2_candCost m + 3 * pp2_rankKindCost m w := le_of_eq (by ring)
    refine packPost2_spec_seq_le hw1 hstepC hwi
      (pp2_hBuildCand_spec hw hd hGp300 hGpRaw hRawCand hC_w hm_w iw hwi hGi
        ((hir dvCurGraph (by decide) (by decide)).trans hrG)
        ((hir dvCopPtr (by decide) (by decide)).trans hrRaw)
        ((hir dvCopLen (by decide) (by decide)).trans hrCd) hxi) ?_
    intro w0 hw0 ⟨hacc0, hclen, hcand0, f0⟩
    have hrun : ∀ (rk : Fin 3) (wa : ℕ → ℕ), (∀ x, wa x < 2 ^ w) →
        (∀ x, 32 ≤ x → x ∉ pp2_rankKindClobs →
          (x < rankP ∨ rankP + 3 * (cf.nX * dJQ) ≤ x) → (x < cntP ∨ cntP + J ≤ x) →
          wa x = w0 x) →
        packPost2Spec w R A u Dc (packPost2HFillRankKind m rk) (pp2_rankKindCost m w) wa
          (fun wb => (∀ k : P.Key, (packPost2KindHost P ℓ rk k).1.1 = cf.eX iw →
              wb (rankP + 3 * packPost2KeyIdx P cf.eX k + rk.val) = packPost2KindRank P ℓ rk k) ∧
            ∀ x, 32 ≤ x → x ∉ pp2_rankKindClobs →
              pp2_rankSafe rankP cntP P cf.eX ℓ iw rk x → wb x = wa x) := by
      intro rk wa hwa hfa
      have hRole_a : packPost2RoleTblMem wa roleP P cf.eX ℓ :=
        packPost2RoleTblMem_frame hRole fun x hx1 hx2 =>
          have hx300 := le_trans hRp300 hx1
          have hxr := lt_of_lt_of_le hx2 hRpEnd
          (hfa x (packPost2_ge32 hx300) (packPost2_notMem_300 (by decide) hx300) (Or.inl hxr)
            (Or.inl (lt_of_lt_of_le hxr (packPost2_le_of_add_le hRkEnd)))).trans
            ((packPost2_fr_cl_rg_heap f0 (by decide) hx300
              (Or.inl (lt_of_lt_of_le hxr (packPost2_le_of_add_le hRkRaw)))).trans
              (packPost2_fr_cl_rg_heap ifr (by decide) hx300 (Or.inl hxr)))
      have hCand_a : ∀ k (hk : k < (canonRoleCandX (cf.eX iw)).length),
          wa (candP + k) = (cf.eX.symm ((canonRoleCandX (cf.eX iw))[k]'hk)).val := fun k hk =>
        have hk300 := packPost2_ge_add hCd300 k
        (hfa _ (packPost2_ge32 hk300) (packPost2_notMem_300 (by decide) hk300)
          (Or.inr (le_trans hRkCand (Nat.le_add_right _ _)))
          (Or.inl (packPost2_off_lt (lt_of_lt_of_le hk hclen) hCandCnt))).trans (hcand0 k hk)
      have har0 : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_rankKindClobs → wa s = w0 s := fun s hs hn =>
        hfa s hs.1 hn (Or.inl (packPost2_lt300 hs.2 hRk300)) (Or.inl (packPost2_lt300 hs.2 hCt300))
      have harm : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_rankTblClobs → wa s = wm s := fun s hs hn =>
        (har0 s hs (packPost2_notMem_sub (by decide) hn)).trans
          ((packPost2_fr_cl_reg f0 hRaw300 hs (packPost2_notMem_sub (by decide) hn)).trans
            (hir s hs hn))
      exact pp2_hFillRankKind_spec hw hd hL ℓ rk hRp300 hRpEnd hRkCand hCandCnt hCt_w hdJQ_h
        hDp_w hbits_w iw hwa hRole_a hclen hCand_a
        ((har0 dvI (by decide) (by decide)).trans
          ((packPost2_fr_cl_reg f0 hRaw300 (by decide) (by decide)).trans hxi))
        ((har0 dvAcc1 (by decide) (by decide)).trans hacc0)
        ((harm dvChArrPtr (by decide) (by decide)).trans hrDJQ)
        ((harm dvChildV (by decide) (by decide)).trans hrRp)
        ((harm dvChildBase (by decide) (by decide)).trans hrRk)
        ((harm dvCopLen (by decide) (by decide)).trans hrCd)
        ((harm dvChCnt (by decide) (by decide)).trans hrCt)
    refine packPost2_spec_seq hw1 hw0 (hrun 0 w0 hw0 fun _ _ _ _ _ => rfl) ?_
    intro w1 hw1' ⟨ok0, f1⟩
    refine packPost2_spec_seq hw1 hw1'
      (hrun 1 w1 hw1' fun x hx hn h1 h2 => f1 x hx hn ⟨Or.inl h1, h2⟩) ?_
    intro w2 hw2' ⟨ok1, f2⟩
    refine packPost2_spec_mono le_rfl
      (hrun 2 w2 hw2' fun x hx hn h1 h2 =>
        (f2 x hx hn ⟨Or.inl h1, h2⟩).trans (f1 x hx hn ⟨Or.inl h1, h2⟩)) ?_
    intro w3 ⟨ok2, f3⟩
    have hcell_ct : ∀ (k : P.Key) (rk : Fin 3),
        rankP + 3 * packPost2KeyIdx P cf.eX k + rk.val < rawP := fun k rk =>
      have hk : packPost2KeyIdx P cf.eX k < cf.nX * dJQ :=
        (packPost2_keyIdx_lt P cf.eX k).trans_eq
          (by change cf.nX * cf.G.d * J * Q = cf.nX * (cf.G.d * J * Q); ring)
      packPost2_off_lt rk.isLt (packPost2_stride_le hk hRkRaw)
    have hraw_ct : rawP ≤ cntP :=
      le_trans (packPost2_le_of_add_le hRawCand) (packPost2_le_of_add_le hCandCnt)
    have hks : ∀ (k : P.Key) (rk rk0 : Fin 3),
        (rk ≠ rk0 ∨ (packPost2KindHost P ℓ rk k).1.1 ≠ cf.eX iw) →
        pp2_rankSafe rankP cntP P cf.eX ℓ iw rk0
          (rankP + 3 * packPost2KeyIdx P cf.eX k + rk.val) := fun k rk _ hd' =>
      ⟨Or.inr ⟨k, rk, rfl, hd'⟩, Or.inl (lt_of_lt_of_le (hcell_ct k rk) hraw_ct)⟩
    have hreg3 : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_rankKindClobs → s ∉ pp2_candClobs →
        w3 s = wi s := fun s hs hn1 hn2 =>
      (f3 s hs.1 hn1 (pp2_rankSafe_reg hRk300 hCt300 hs.2)).trans
        ((f2 s hs.1 hn1 (pp2_rankSafe_reg hRk300 hCt300 hs.2)).trans
          ((f1 s hs.1 hn1 (pp2_rankSafe_reg hRk300 hCt300 hs.2)).trans
            (packPost2_fr_cl_reg f0 hRaw300 hs hn2)))
    refine ⟨(hreg3 dvI (by decide) (by decide) (by decide)).trans hxi,
      (hreg3 dvIBnd (by decide) (by decide) (by decide)).trans hbi,
      fun k rk hk => ?_, fun x hx hn hrg => ?_⟩
    · have ha300 : 300 ≤ rankP + 3 * packPost2KeyIdx P cf.eX k + rk.val :=
        packPost2_ge_add (packPost2_ge_add hRk300 _) _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · have hne : (packPost2KindHost P ℓ rk k).1.1 ≠ cf.eX iw := fun h => by
          rw [h, cf.eX.symm_apply_apply] at hlt; exact Nat.lt_irrefl i hlt
        exact (packPost2_fr_cl_rg_heap f3 (by decide) ha300 (hks k rk 2 (Or.inr hne))).trans
          ((packPost2_fr_cl_rg_heap f2 (by decide) ha300 (hks k rk 1 (Or.inr hne))).trans
            ((packPost2_fr_cl_rg_heap f1 (by decide) ha300 (hks k rk 0 (Or.inr hne))).trans
              ((packPost2_fr_cl_rg_heap f0 (by decide) ha300 (Or.inl (hcell_ct k rk))).trans
                (iok k rk hlt))))
      · have hke : (packPost2KindHost P ℓ rk k).1.1 = cf.eX iw :=
          cf.eX.symm.injective (Fin.ext (heq.trans
            (congrArg Fin.val (cf.eX.symm_apply_apply iw)).symm))
        fin_cases rk
        · exact (packPost2_fr_cl_rg_heap f3 (by decide) ha300
            (hks k 0 2 (Or.inl (by decide)))).trans
            ((packPost2_fr_cl_rg_heap f2 (by decide) ha300
              (hks k 0 1 (Or.inl (by decide)))).trans (ok0 k hke))
        · exact (packPost2_fr_cl_rg_heap f3 (by decide) ha300
            (hks k 1 2 (Or.inl (by decide)))).trans (ok1 k hke)
        · exact ok2 k hke
    · have hnk := packPost2_notMem_sub (l1 := pp2_rankKindClobs) (by decide) hn
      exact (f3 x hx hnk (pp2_rankSafe_out hRkEnd hrg)).trans
        ((f2 x hx hnk (pp2_rankSafe_out hRkEnd hrg)).trans
          ((f1 x hx hnk (pp2_rankSafe_out hRkEnd hrg)).trans
            ((f0 x hx (packPost2_notMem_sub (by decide) hn)
              (packPost2_rg_sub (packPost2_le_of_add_le hRkRaw)
                (le_trans hCandCnt (Nat.le_add_right _ _)) hrg)).trans (ifr x hx hn hrg))))
  · intro w' ⟨hok, hfr⟩
    exact ⟨fun k rk => hok k rk (Fin.isLt _), hfr⟩

lemma packPost2HBuildRoleRank_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) (ℓ : Bool) {hpLo hp0 colP phiP : ℕ}
    (hnX : 0 < cf.nX) (h300 : 300 ≤ hpLo)
    (hCpLo : hpLo ≤ colP) (hCpHi : colP + cf.nX ≤ hp0)
    (hPpLo : hpLo ≤ phiP) (hPpHi : phiP + cf.nX ≤ hp0)
    (hBase_w : hp0 + cf.nX * lanePackJ (2 ^ m) * lanePackDPrime m < 2 ^ w)
    (hDp_w : lanePackDPrime m < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS : SymGraphGeomMem wm cf b hpLo hp0) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hrC : wm dvColArrPtr = colP) (hrP : wm dvPhiArrPtr = phiP) (hrHp : wm dvHeap = hp0) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let d := 2 ^ m; let J := lanePackJ d; let Q := lanePackQ d
    let rankP := hp0 + 9 * (cf.nX * (d * Q))
    let baseEnd := hp0 + packPost2BaseSz m cf.nX
    packPost2Spec w R A u Dc (packPost2HBuildRoleRank m ℓ) (packPost2RoleRankCost m cf.nX w) wm
      (fun w' => w' dvChildV = hp0 ∧ w' dvChildBase = rankP ∧
        w' dvRunPref = cf.nX * (d * J * Q) ∧ w' dvHidSum = cf.nX * J ∧
        w' dvTermBase = baseEnd ∧
        packPost2RoleTblMem w' hp0 P cf.eX ℓ ∧ packPost2RankTblMem w' rankP P cf.eX ℓ ∧
        ∀ x, 32 ≤ x → x ∉ packPost2RoleRankClobs → (x < hp0 ∨ baseEnd ≤ x) → w' x = wm x) := by
  intro P d J Q rankP baseEnd
  set M := packPost2CandLen m
  set dJQ := d * J * Q
  set cdP := rankP + 3 * (cf.nX * dJQ)
  set rawP := cdP + 2 * Q
  set candP := rawP + M
  set cntP := candP + M
  have hbe_eq : cntP + J = baseEnd := by
    dsimp only [cntP, candP, rawP, cdP, rankP, baseEnd, packPost2BaseSz, dJQ, d, J, Q, M]; ring
  have hbsz_le : packPost2BaseSz m cf.nX ≤ cf.nX * J * lanePackDPrime m :=
    packPost2_base_sz_le m cf.nX hnX
  have hbe_w : baseEnd < 2 ^ w := lt_of_le_of_lt (Nat.add_le_add_left hbsz_le hp0) hBase_w
  have hCt_w : cntP + J < 2 ^ w := hbe_eq.symm ▸ hbe_w
  have hhp_w : hp0 < 2 ^ w := packPost2_lt_of_add_lt hbe_w
  obtain ⟨_, hbits_w, _, _⟩ := packPost2_geom_shift_bounds hd hL hnX hS hhp_w hDp_w
  have hjl_w : packPost2JLog m < w := (packPost2_bits_lt_w hbits_w).2.2.2
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have h3h : 3 < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  have h9h : 9 < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  have hdQ_w : d * Q < 2 ^ w := lt_trans (packPost2_param_bounds m).2.2.2.2.2.1 hDp_w
  have hdQ_h : d * Q < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1
      (lt_trans (packPost2_param_bounds m).2.2.2.2.2.2.2.2.2.2.2.1 hDp_w)
  have hcd_w : cdP < 2 ^ w :=
    packPost2_lt_of_add_lt (packPost2_lt_of_add_lt (packPost2_lt_of_add_lt
      (packPost2_lt_of_add_lt hCt_w)))
  have h3nk_w : 3 * (cf.nX * dJQ) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ rankP) hcd_w
  have hnk_w : cf.nX * dJQ < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) h3nk_w
  have hdJQ_h : dJQ < 2 ^ (w - 1) := by
    refine packPost2_half_of_two_mul hw1 (lt_of_le_of_lt ?_ h3nk_w)
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hnX))
      (Nat.mul_le_mul_right _ (by decide))
  have hdJQ_w : dJQ < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hnX) hnk_w
  have hdJQ_sh : d * Q * 2 ^ packPost2JLog m = dJQ := by
    rw [packPost2_two_pow_jlog]; dsimp only [dJQ, d, J, Q]; ring
  have hnX'_w : cf.nX * J < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right _ (packDPrime_pos m))
      (Nat.le_add_left _ hp0)) hBase_w
  have hrk_w : rankP < 2 ^ w := packPost2_lt_of_add_lt hcd_w
  have hndQ_w : cf.nX * (d * Q) < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 9))
      (Nat.le_add_left _ hp0)) hrk_w
  have hraw_w : rawP < 2 ^ w :=
    packPost2_lt_of_add_lt (packPost2_lt_of_add_lt (packPost2_lt_of_add_lt hCt_w))
  have hcand_w : candP < 2 ^ w := packPost2_lt_of_add_lt (packPost2_lt_of_add_lt hCt_w)
  have hcnt_w : cntP < 2 ^ w := packPost2_lt_of_add_lt hCt_w
  rcases hS with ⟨hrNX, _, _, _, hGpLo, hGpW, hWEnd, hG, _⟩
  set graphP := wm dvCurGraph
  have hGp300 : 300 ≤ graphP := le_trans h300 hGpLo
  have hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ hp0 :=
    le_trans hGpW (packPost2_le_of_add_le hWEnd)
  have hhp300 : 300 ≤ hp0 := le_trans hGp300 (packPost2_le_of_add_le hGpEnd)
  have hrk300 : 300 ≤ rankP := packPost2_ge_add hhp300 _
  have hcost : 60 + (150 + ((100 * w + 200) + (150 + (60 + ((100 * w + 200) +
      ((100 * w + 300) + ((100 * w + 300) + (150 + (150 + (150 + (150 +
        (packPost2RoleTblCost m cf.nX w + pp2_rankTblCost m cf.nX w)))))))))))) ≤
      packPost2RoleRankCost m cf.nX w :=
    le_trans (le_of_eq (by ring)) (pp2_roleRank_cost_le m cf.nX w hnX)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aC hw dvChArrPtr (d * Q) hwm hdQ_w) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aShlC hw dvChArrPtr dvChArrPtr (packPost2JLog m) (by decide) hw1' v1 hjl_w
      (hdJQ_sh.symm ▸ hdJQ_w)) ?_
  intro w2 hw2' ⟨v2, f2⟩; rw [hdJQ_sh] at v2
  have h2 : ∀ x, 32 ≤ x → x ∉ pp2_allocRRClobs → w2 x = wm x := fun x hx hn =>
    (f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      (f1 x hx (packPost2_ne_of_notMem (by decide) hn))
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aMulV hw dvRunPref dvCurNX dvChArrPtr (by decide) (by decide) hw2'
      ((h2 dvCurNX (by decide) (by decide)).trans hrNX) v2 hdJQ_h hnk_w) ?_
  intro w3 hw3' ⟨v3, f3⟩; have h3 := packPost2_fr_step h2 f3 (by decide)
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aShlC hw dvHidSum dvCurNX (packPost2JLog m) (by decide) hw3'
      ((h3 dvCurNX (by decide) (by decide)).trans hrNX) hjl_w
      (by rw [packPost2_two_pow_jlog]; exact hnX'_w)) ?_
  intro w4 hw4' ⟨v4, f4⟩; rw [packPost2_two_pow_jlog] at v4
  have h4 := packPost2_fr_step h3 f4 (by decide)
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aV hw dvChildV dvHeap (by decide) hw4'
      ((h4 dvHeap (by decide) (by decide)).trans hrHp)) ?_
  intro w5 hw5' ⟨v5, f5⟩; have h5 := packPost2_fr_step h4 f5 (by decide)
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aMulC hw dvTmp1 dvCurNX (d * Q) (by decide) hw5'
      ((h5 dvCurNX (by decide) (by decide)).trans hrNX) hdQ_h hndQ_w) ?_
  intro w6 hw6' ⟨v6, f6⟩; have h6 := packPost2_fr_step h5 f6 (by decide)
  refine packPost2_spec_seq hw1 hw6'
    (packPost2_aAddMulC hw dvChildBase dvChildV dvTmp1 9 (by decide) (by decide) hw6'
      ((f6 dvChildV (by decide) (by decide)).trans v5) v6 h9h hrk_w) ?_
  intro w7 hw7' ⟨v7, f7⟩; have h7 := packPost2_fr_step h6 f7 (by decide)
  have hnk7 : w7 dvRunPref = cf.nX * dJQ :=
    (f7 dvRunPref (by decide) (by decide)).trans ((f6 dvRunPref (by decide) (by decide)).trans
      ((f5 dvRunPref (by decide) (by decide)).trans ((f4 dvRunPref (by decide) (by decide)).trans
        v3)))
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_aAddMulC hw dvOpsDst dvChildBase dvRunPref 3 (by decide) (by decide) hw7'
      v7 hnk7 h3h hcd_w) ?_
  intro w8 hw8' ⟨v8, f8⟩; have h8 := packPost2_fr_step h7 f8 (by decide)
  refine packPost2_spec_seq hw1 hw8'
    (packPost2_aAddC hw dvCopPtr dvOpsDst (2 * Q) (by decide) hw8' v8 hraw_w) ?_
  intro w9 hw9' ⟨v9, f9⟩; have h9 := packPost2_fr_step h8 f9 (by decide)
  refine packPost2_spec_seq hw1 hw9'
    (packPost2_aAddC hw dvCopLen dvCopPtr M (by decide) hw9' v9 hcand_w) ?_
  intro w10 hw10' ⟨v10, f10⟩; have h10 := packPost2_fr_step h9 f10 (by decide)
  refine packPost2_spec_seq hw1 hw10'
    (packPost2_aAddC hw dvChCnt dvCopLen M (by decide) hw10' v10 hcnt_w) ?_
  intro w11 hw11' ⟨v11, f11⟩; have h11 := packPost2_fr_step h10 f11 (by decide)
  refine packPost2_spec_seq hw1 hw11'
    (packPost2_aAddC hw dvTermBase dvChCnt J (by decide) hw11' v11 hCt_w) ?_
  intro w12 hw12' ⟨v12, f12⟩; rw [hbe_eq] at v12
  have h12 := packPost2_fr_step h11 f12 (by decide)
  have h12_8 : ∀ s, 32 ≤ s → s ∉ ([dvCopPtr, dvCopLen, dvChCnt, dvTermBase] : List ℕ) →
      w12 s = w8 s := fun s hs hn =>
    (f12 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f11 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f10 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
          (f9 s hs (packPost2_ne_of_notMem (by decide) hn))))
  have h12_5 : ∀ s, 32 ≤ s →
      s ∉ ([dvTmp1, dvChildBase, dvOpsDst, dvCopPtr, dvCopLen, dvChCnt, dvTermBase] : List ℕ) →
      w12 s = w5 s := fun s hs hn =>
    (h12_8 s hs (packPost2_notMem_sub (by decide) hn)).trans
      ((f8 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f7 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
          (f6 s hs (packPost2_ne_of_notMem (by decide) hn))))
  have rRp12 : w12 dvChildV = hp0 := (h12_5 dvChildV (by decide) (by decide)).trans v5
  have rRk12 : w12 dvChildBase = rankP :=
    (h12_8 dvChildBase (by decide) (by decide)).trans
      ((f8 dvChildBase (by decide) (by decide)).trans v7)
  have rCd12 : w12 dvOpsDst = cdP := (h12_8 dvOpsDst (by decide) (by decide)).trans v8
  have rRaw12 : w12 dvCopPtr = rawP :=
    (f12 dvCopPtr (by decide) (by decide)).trans ((f11 dvCopPtr (by decide) (by decide)).trans
      ((f10 dvCopPtr (by decide) (by decide)).trans v9))
  have rCnd12 : w12 dvCopLen = candP :=
    (f12 dvCopLen (by decide) (by decide)).trans ((f11 dvCopLen (by decide) (by decide)).trans v10)
  have rCt12 : w12 dvChCnt = cntP := (f12 dvChCnt (by decide) (by decide)).trans v11
  have rDJQ12 : w12 dvChArrPtr = dJQ :=
    (h12_5 dvChArrPtr (by decide) (by decide)).trans ((f5 dvChArrPtr (by decide) (by decide)).trans
      ((f4 dvChArrPtr (by decide) (by decide)).trans ((f3 dvChArrPtr (by decide) (by decide)).trans
        v2)))
  have rNk12 : w12 dvRunPref = cf.nX * dJQ :=
    (h12_8 dvRunPref (by decide) (by decide)).trans
      ((f8 dvRunPref (by decide) (by decide)).trans hnk7)
  have rNX'12 : w12 dvHidSum = cf.nX * J :=
    (h12_5 dvHidSum (by decide) (by decide)).trans ((f5 dvHidSum (by decide) (by decide)).trans v4)
  have hG12 : PackGraphTblMem w12 graphP cf :=
    packGraphTblMem_frame hG fun _ hx _ =>
      packPost2_fr_cl_heap h12 (by decide) (le_trans hGp300 hx)
  have hPC12 : PackColorMem w12 colP phiP cf hd hL :=
    packColorMem_frame hPC
      (fun _ hx _ => packPost2_fr_cl_heap h12 (by decide) (le_trans (le_trans h300 hCpLo) hx))
      (fun _ hx _ => packPost2_fr_cl_heap h12 (by decide) (le_trans (le_trans h300 hPpLo) hx))
  have hRpEnd_rk : hp0 + 9 * (cf.nX * (cf.G.d * Q)) ≤ rankP :=
    le_of_eq (congrArg (fun x => hp0 + 9 * (cf.nX * (x * Q))) hd)
  have hRkRaw : rankP + 3 * (cf.nX * (cf.G.d * J * Q)) ≤ rawP := by
    rw [hd]; exact Nat.le_add_right _ _
  have hdJQ_eq : cf.G.d * J * Q = dJQ := congrArg (fun x => x * J * Q) hd
  refine packPost2_spec_seq hw1 hw12'
    (packPost2HBuildRoleTbl_spec hw hd hL ℓ hGp300 hGpEnd (le_trans h300 hCpLo) hCpHi
      (le_trans h300 hPpLo) hPpHi (le_trans hRpEnd_rk (Nat.le_add_right _ _)) hraw_w hDp_w hbits_w
      hw12' hG12 hPC12
      ((h12 dvCurNX (by decide) (by decide)).trans hrNX)
      (h12 dvCurGraph (by decide) (by decide))
      ((h12 dvColArrPtr (by decide) (by decide)).trans hrC)
      ((h12 dvPhiArrPtr (by decide) (by decide)).trans hrP) rRp12 rCd12) ?_
  intro w13 hw13' ⟨hRole13, f13⟩
  have hG13 : PackGraphTblMem w13 graphP cf :=
    packGraphTblMem_frame hG12 fun _ hx1 hx2 =>
      packPost2_fr_cl_rg_heap f13 (by decide) (le_trans hGp300 hx1)
        (Or.inl (lt_of_lt_of_le hx2 hGpEnd))
  have h13r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ packPost2RoleTblClobs → w13 s = w12 s :=
    fun _ hs hn => packPost2_fr_cl_reg f13 hhp300 hs hn
  refine packPost2_spec_mono le_rfl
    (pp2_hBuildRankTbl_spec hw hd hL ℓ hGp300 hGpEnd hRpEnd_rk hRkRaw le_rfl le_rfl hCt_w
      (hdJQ_eq.symm ▸ hdJQ_h) hDp_w hbits_w hw13' hG13 hRole13
      ((h13r dvCurNX (by decide) (by decide)).trans
        ((h12 dvCurNX (by decide) (by decide)).trans hrNX))
      ((h13r dvCurGraph (by decide) (by decide)).trans (h12 dvCurGraph (by decide) (by decide)))
      ((h13r dvChArrPtr (by decide) (by decide)).trans (rDJQ12.trans hdJQ_eq.symm))
      ((h13r dvChildV (by decide) (by decide)).trans rRp12)
      ((h13r dvChildBase (by decide) (by decide)).trans rRk12)
      ((h13r dvCopPtr (by decide) (by decide)).trans rRaw12)
      ((h13r dvCopLen (by decide) (by decide)).trans rCnd12)
      ((h13r dvChCnt (by decide) (by decide)).trans rCt12)) ?_
  intro w14 ⟨hRank14, f14⟩
  have h14r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ packPost2RoleTblClobs → w14 s = w12 s :=
    fun s hs hn => (packPost2_fr_cl_reg f14 hrk300 hs
      (packPost2_notMem_sub (by decide) hn)).trans (h13r s hs hn)
  have hRole14 : packPost2RoleTblMem w14 hp0 P cf.eX ℓ :=
    packPost2RoleTblMem_frame hRole13 fun _ hx1 hx2 =>
      packPost2_fr_cl_rg_heap f14 (by decide) (le_trans hhp300 hx1)
        (Or.inl (lt_of_lt_of_le hx2 hRpEnd_rk))
  exact ⟨(h14r dvChildV (by decide) (by decide)).trans rRp12,
    (h14r dvChildBase (by decide) (by decide)).trans rRk12,
    (h14r dvRunPref (by decide) (by decide)).trans rNk12,
    (h14r dvHidSum (by decide) (by decide)).trans rNX'12,
    (h14r dvTermBase (by decide) (by decide)).trans v12,
    hRole14, hRank14,
    fun x hx hn hrg =>
      (f14 x hx (packPost2_notMem_sub (by decide) hn)
        (packPost2_rg_sub (Nat.le_add_right _ _) (le_of_eq hbe_eq) hrg)).trans
        ((f13 x hx (packPost2_notMem_sub (by decide) hn)
          (packPost2_rg_sub le_rfl (le_trans (le_trans (Nat.le_add_right rawP M)
            (Nat.le_add_right candP M)) (le_trans (Nat.le_add_right cntP J)
              (le_of_eq hbe_eq))) hrg)).trans
          (h12 x hx (packPost2_notMem_sub (by decide) hn)))⟩

end PackPost2Rank

/-! ### §3: Surviving-Type Offsets, `canonPack{Out,In}Num`, and `cA6`/`St8`/`St9` Formulas -/

section PackPost2PureB

/-- The `p`-th surviving supply type in `canonSurvTypesList ℓ` order. -/
def packPost2CanonSurv (ℓ : Bool) : Fin 4 → Fin 8 :=
  if ℓ then ![0, 2, 4, 7] else ![1, 3, 5, 6]

/-- Index of a surviving supply type `t` inside `canonSurvTypesList ℓ` (default `0`). -/
def packPost2CanonSurvIdx (ℓ : Bool) (t : Fin 8) : Fin 4 :=
  if ℓ then
    if t = 0 then 0 else if t = 2 then 1 else if t = 4 then 2 else 3
  else
    if t = 1 then 0 else if t = 3 then 1 else if t = 5 then 2 else 3

/-- Sum of `lPar m` over the first `p` entries of `canonSurvTypesList ℓ`. -/
noncomputable def packPost2LParPref (m : ℕ) (ℓ : Bool) : ℕ → ℕ
  | 0 => 0
  | p + 1 =>
    if h : p < 4 then packPost2LParPref m ℓ p + lPar m (packPost2CanonSurv ℓ ⟨p, h⟩)
    else packPost2LParPref m ℓ p

/-- Starting slot offset of the `p`-th surviving type block in `canonPack{SrcOut,DstIn}List`. -/
noncomputable def packPost2TypeOff (m : ℕ) (ℓ : Bool) (p : Fin 4) : ℕ :=
  2 ^ m * lanePackQ (2 ^ m) * packPost2LParPref m ℓ p.val

/-- Starting slot offset of the padding block in `canonPack{SrcOut,DstIn}List`. -/
noncomputable def packPost2PadOff (m : ℕ) (ℓ : Bool) : ℕ :=
  2 ^ m * lanePackQ (2 ^ m) * packPost2LParPref m ℓ 4

/-- Compile-time `P.padCount ℓ` depending only on `m` and `ℓ`. -/
noncomputable def packPost2PadCount (m : ℕ) (ℓ : Bool) : ℕ :=
  lanePackDPrime m - packPost2PadOff m ℓ

/-- Surviving supply types of layout `ℓ` sorted by increasing `eIdx six_site_net`. -/
noncomputable def packPost2SurvEList (ℓ : Bool) : List (Fin 8) :=
  (List.finRange (Fintype.card six_site_net.E)).filterMap fun e =>
    let t : Fin 8 := (eIdx six_site_net).symm e
    if t ∈ survSet ℓ then some t else none

private lemma pp2_nodup_filterMap {α β : Type*} (f : α → Option β)
    (hinj : ∀ a b x, f a = some x → f b = some x → a = b) :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hnd => by
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa]
      exact pp2_nodup_filterMap f hinj hxs
    | some x =>
      simp only [List.filterMap_cons, hfa, List.nodup_cons, List.mem_filterMap]
      refine ⟨?_, pp2_nodup_filterMap f hinj hxs⟩
      rintro ⟨b, hb, hfb⟩
      exact ha (hinj a b x hfa hfb ▸ hb)

private lemma pp2_survEList_nodup (ℓ : Bool) : (packPost2SurvEList ℓ).Nodup := by
  refine pp2_nodup_filterMap _ (fun a b x ha hb => ?_) (List.nodup_finRange _)
  dsimp only at ha hb
  split_ifs at ha
  split_ifs at hb
  exact (eIdx six_site_net).symm.injective ((Option.some.inj ha).trans (Option.some.inj hb).symm)

private lemma pp2_survEList_mem_iff (ℓ : Bool) (t : Fin 8) :
    t ∈ packPost2SurvEList ℓ ↔ t ∈ survSet ℓ := by
  simp only [packPost2SurvEList, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, he⟩
    split_ifs at he with ht
    exact (Option.some.inj he) ▸ ht
  · intro ht
    refine ⟨eIdx six_site_net t, ?_⟩
    have hinv : (eIdx six_site_net).symm (eIdx six_site_net t) = t :=
      (eIdx six_site_net).symm_apply_apply t
    rw [hinv, if_pos ht]

/-- `packPost2SurvEList ℓ` always has length `4`. -/
lemma packPost2SurvEList_length (ℓ : Bool) : (packPost2SurvEList ℓ).length = 4 := by
  have htf : (packPost2SurvEList ℓ).toFinset = survSet ℓ := by
    ext t
    rw [List.mem_toFinset, pp2_survEList_mem_iff]
  have hc := List.toFinset_card_of_nodup (pp2_survEList_nodup ℓ)
  rw [htf] at hc
  rw [← hc]
  cases ℓ <;> decide

/-- The `u`-th surviving supply type in `eIdx six_site_net` order. -/
noncomputable def packPost2SurvAt (ℓ : Bool) (u : Fin 4) : Fin 8 :=
  (packPost2SurvEList ℓ)[u.val]'(by rw [packPost2SurvEList_length]; exact u.isLt)

/-- Prefix sum of `lPar m` over the first `u` entries of `packPost2SurvEList ℓ`. -/
noncomputable def packPost2SurvEOff (m : ℕ) (ℓ : Bool) : ℕ → ℕ
  | 0 => 0
  | u + 1 =>
    if h : u < 4 then packPost2SurvEOff m ℓ u + lPar m (packPost2SurvAt ℓ ⟨u, h⟩)
    else packPost2SurvEOff m ℓ u

lemma packPost2_canonSurv_mem (ℓ : Bool) (p : Fin 4) :
    packPost2CanonSurv ℓ p ∈ survSet ℓ := by
  cases ℓ <;> fin_cases p <;> decide

lemma packPost2_canonSurv_idx (ℓ : Bool) (t : Fin 8) (ht : t ∈ survSet ℓ) :
    packPost2CanonSurv ℓ (packPost2CanonSurvIdx ℓ t) = t := by
  cases ℓ <;> fin_cases t <;> simp_all [survSet, packPost2CanonSurv, packPost2CanonSurvIdx]

private lemma pp2_canonSurvTypesList_eq (ℓ : Bool) :
    canonSurvTypesList ℓ =
      [⟨packPost2CanonSurv ℓ 0, packPost2_canonSurv_mem ℓ 0⟩,
       ⟨packPost2CanonSurv ℓ 1, packPost2_canonSurv_mem ℓ 1⟩,
       ⟨packPost2CanonSurv ℓ 2, packPost2_canonSurv_mem ℓ 2⟩,
       ⟨packPost2CanonSurv ℓ 3, packPost2_canonSurv_mem ℓ 3⟩] := by
  cases ℓ <;> decide

lemma packPost2_lParPref_four (m : ℕ) (ℓ : Bool) :
    packPost2LParPref m ℓ 4 = ∑ e ∈ survSet ℓ, lPar m e := by
  cases ℓ <;>
    simp [packPost2LParPref, packPost2CanonSurv, survSet, add_assoc]

lemma packPost2_lParPref_mono (m : ℕ) (ℓ : Bool) {a b : ℕ} (h : a ≤ b) :
    packPost2LParPref m ℓ a ≤ packPost2LParPref m ℓ b := by
  induction h with
  | refl => exact le_rfl
  | @step c _ ih =>
    refine ih.trans ?_
    dsimp only [packPost2LParPref]
    split_ifs <;> omega

lemma packPost2_padOff_le (m : ℕ) (ℓ : Bool) :
    packPost2PadOff m ℓ ≤ lanePackDPrime m := by
  rw [packPost2PadOff, packPost2_lParPref_four]
  exact sum_lPar_le m ℓ

lemma packPost2_padOff_add_padCount (m : ℕ) (ℓ : Bool) :
    packPost2PadOff m ℓ + packPost2PadCount m ℓ = lanePackDPrime m :=
  Nat.add_sub_of_le (packPost2_padOff_le m ℓ)

lemma packPost2_padCount_eq {G : LaneBaseGraph} (P : LanePackSetup G) (ℓ : Bool) :
    P.padCount ℓ = packPost2PadCount P.m ℓ := by
  unfold LanePackSetup.padCount packPost2PadCount packPost2PadOff
  rw [P.hd, packPost2_lParPref_four]

lemma packPost2_typeOff_add_lt (m : ℕ) (ℓ : Bool) (p : Fin 4) {r j : ℕ}
    (hr : r < 2 ^ m * lanePackQ (2 ^ m)) (hj : j < lPar m (packPost2CanonSurv ℓ p)) :
    packPost2TypeOff m ℓ p + r * lPar m (packPost2CanonSurv ℓ p) + j <
      packPost2PadOff m ℓ := by
  set dQ := 2 ^ m * lanePackQ (2 ^ m)
  set l := lPar m (packPost2CanonSurv ℓ p)
  have h1 : r * l + j < dQ * l := by
    have : (r + 1) * l ≤ dQ * l := Nat.mul_le_mul_right l hr
    nlinarith
  have h2 : packPost2LParPref m ℓ p.val + l = packPost2LParPref m ℓ (p.val + 1) := by
    simp [packPost2LParPref, p.isLt, l]
  have h3 : packPost2LParPref m ℓ (p.val + 1) ≤ packPost2LParPref m ℓ 4 :=
    packPost2_lParPref_mono m ℓ p.isLt
  have h4 : dQ * packPost2LParPref m ℓ p.val + dQ * l ≤ dQ * packPost2LParPref m ℓ 4 := by
    rw [← Nat.mul_add, h2]
    exact Nat.mul_le_mul_left dQ h3
  change dQ * packPost2LParPref m ℓ p.val + r * l + j < dQ * packPost2LParPref m ℓ 4
  omega

lemma packPost2_typeOff_le_dp (m : ℕ) (ℓ : Bool) (p : Fin 4) :
    packPost2TypeOff m ℓ p ≤ lanePackDPrime m :=
  (Nat.mul_le_mul_left _ (packPost2_lParPref_mono m ℓ (Nat.le_of_lt p.isLt))).trans
    (packPost2_padOff_le m ℓ)

lemma packPost2_lPar_two_mul_lt_dp (m : ℕ) (t : Fin 8) :
    2 * lPar m t < lanePackDPrime m := by
  have hex : ∃ ℓ : Bool, t ∈ survSet ℓ := by
    fin_cases t <;> first | exact ⟨true, by decide⟩ | exact ⟨false, by decide⟩
  obtain ⟨ℓ, ht⟩ := hex
  have hle : lPar m t ≤ ∑ e ∈ survSet ℓ, lPar m e :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
  have hs := sum_lPar_le m ℓ
  have hdQ : 3 ≤ 2 ^ m * lanePackQ (2 ^ m) := by
    rw [lanePackQ_eq]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    nlinarith
  have hpos := lPar_pos m t
  nlinarith

lemma packPost2_survAt_mem (ℓ : Bool) (u : Fin 4) :
    packPost2SurvAt ℓ u ∈ survSet ℓ :=
  (pp2_survEList_mem_iff ℓ _).mp (List.getElem_mem _)

private lemma pp2_survAt_inj (ℓ : Bool) : Function.Injective (packPost2SurvAt ℓ) := by
  intro u1 u2 h
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff (pp2_survEList_nodup ℓ)).mp h

private lemma pp2_survAt_surj (ℓ : Bool) (t : Fin 8) (ht : t ∈ survSet ℓ) :
    ∃ u : Fin 4, packPost2SurvAt ℓ u = t := by
  have hm := (pp2_survEList_mem_iff ℓ t).mpr ht
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
  exact ⟨⟨i, by rwa [packPost2SurvEList_length] at hi⟩, hget⟩

lemma packPost2_survEOff_four (m : ℕ) (ℓ : Bool) :
    packPost2SurvEOff m ℓ 4 = packPost2LParPref m ℓ 4 := by
  rw [packPost2_lParPref_four]
  have hsum : packPost2SurvEOff m ℓ 4 = ∑ u : Fin 4, lPar m (packPost2SurvAt ℓ u) := by
    rw [Fin.sum_univ_four]
    simp [packPost2SurvEOff, add_assoc]
  rw [hsum]
  let e : Fin 4 ≃ {t : Fin 8 // t ∈ survSet ℓ} :=
    Equiv.ofBijective (fun u => ⟨packPost2SurvAt ℓ u, packPost2_survAt_mem ℓ u⟩)
      ⟨fun a b h => pp2_survAt_inj ℓ (congrArg Subtype.val h),
       fun ⟨t, ht⟩ => let ⟨u, hu⟩ := pp2_survAt_surj ℓ t ht; ⟨u, Subtype.ext hu⟩⟩
  rw [← Finset.sum_coe_sort (survSet ℓ) (lPar m)]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma packPost2_survEOff_succ (m : ℕ) (ℓ : Bool) (u : Fin 4) :
    packPost2SurvEOff m ℓ (u.val + 1) =
      packPost2SurvEOff m ℓ u.val + lPar m (packPost2SurvAt ℓ u) := by
  simp [packPost2SurvEOff, u.isLt]

lemma packPost2_survEOff_mono (m : ℕ) (ℓ : Bool) {a b : ℕ} (h : a ≤ b) :
    packPost2SurvEOff m ℓ a ≤ packPost2SurvEOff m ℓ b := by
  induction h with
  | refl => exact le_rfl
  | @step c _ ih =>
    refine ih.trans ?_
    dsimp only [packPost2SurvEOff]
    split_ifs <;> omega

lemma packPost2_survEOff_le_dp (m : ℕ) (ℓ : Bool) (u : ℕ) (hu : u ≤ 4) :
    2 * packPost2SurvEOff m ℓ u < lanePackDPrime m := by
  have h1 : packPost2SurvEOff m ℓ u ≤ packPost2LParPref m ℓ 4 :=
    (packPost2_survEOff_mono m ℓ hu).trans_eq (packPost2_survEOff_four m ℓ)
  have hs := packPost2_padOff_le m ℓ
  dsimp only [packPost2PadOff] at hs
  have hdQ : 3 ≤ 2 ^ m * lanePackQ (2 ^ m) := by
    rw [lanePackQ_eq]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; nlinarith
  have hpos : 1 ≤ packPost2LParPref m ℓ 4 := by
    have := lPar_pos m (packPost2CanonSurv ℓ 0)
    have h0 : lPar m (packPost2CanonSurv ℓ 0) ≤ packPost2LParPref m ℓ 4 := by
      have := packPost2_lParPref_mono m ℓ (show 1 ≤ 4 by decide)
      simpa [packPost2LParPref] using this
    omega
  nlinarith

lemma packPost2_four_le_lParPref (m : ℕ) (ℓ : Bool) :
    4 ≤ packPost2LParPref m ℓ 4 := by
  have h0 := lPar_pos m (packPost2CanonSurv ℓ 0)
  have h1 := lPar_pos m (packPost2CanonSurv ℓ 1)
  have h2 := lPar_pos m (packPost2CanonSurv ℓ 2)
  have h3 := lPar_pos m (packPost2CanonSurv ℓ 3)
  simp only [packPost2LParPref, show 3 < 4 by decide, show 2 < 4 by decide,
    show 1 < 4 by decide, show 0 < 4 by decide, ↓reduceDIte]
  change 4 ≤ 0 + lPar m (packPost2CanonSurv ℓ 0) + lPar m (packPost2CanonSurv ℓ 1) +
    lPar m (packPost2CanonSurv ℓ 2) + lPar m (packPost2CanonSurv ℓ 3)
  omega

lemma packPost2_vecToNat_sub {L : ℕ} (a b : Fin L → ZMod 2) :
    vecToNat (a - b) = vecToNat a ^^^ vecToNat b := by
  have heq : a - b = a + b := by
    funext i
    have hz : ∀ x y : ZMod 2, x - y = x + y := by decide
    exact hz (a i) (b i)
  rw [heq]; exact finVecEquiv_add a b

private lemma pp2_xor_one_even_add {a b : ℕ} (hb : b < 2) :
    (2 * a + b) ^^^ 1 = 2 * a + (b ^^^ 1) := by
  have hb' : b = 0 ∨ b = 1 := by omega
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    rcases hb' with rfl | rfl <;> simp [Nat.add_mod]
  | succ k' =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rcases hb' with rfl | rfl <;>
      simp [show (2 * a + 1) / 2 = a by omega]

private lemma pp2_xor_one_mul_J (m ix jv : ℕ) :
    (ix * lanePackJ (2 ^ m) + jv) ^^^ 1 = ix * lanePackJ (2 ^ m) + (jv ^^^ 1) := by
  have hpos := packPost2_jlog_pos m
  have hJ : lanePackJ (2 ^ m) = 2 * 2 ^ (packPost2JLog m - 1) := by
    rw [← packPost2_two_pow_jlog m, ← pow_succ']
    congr 1; omega
  have hmul : ix * lanePackJ (2 ^ m) = 2 * (ix * 2 ^ (packPost2JLog m - 1)) := by
    rw [hJ]; ring
  have h1 : ix * lanePackJ (2 ^ m) + jv =
      2 * (ix * 2 ^ (packPost2JLog m - 1) + jv / 2) + jv % 2 := by
    rw [hmul]; omega
  have h2 : jv = 2 * (jv / 2) + jv % 2 := by omega
  rw [h1, pp2_xor_one_even_add (Nat.mod_lt jv (by decide))]
  conv_rhs => rw [h2, pp2_xor_one_even_add (Nat.mod_lt jv (by decide))]
  rw [hmul]; omega

lemma packPost2_xor_one_lt_mul_J (m nX iv : ℕ) (hiv : iv < nX * lanePackJ (2 ^ m)) :
    iv ^^^ 1 < nX * lanePackJ (2 ^ m) := by
  have hJp : 0 < lanePackJ (2 ^ m) := by have := packColor_twelve_lt_lanePackJ m; omega
  have h1J : 1 < lanePackJ (2 ^ m) := by have := packColor_twelve_lt_lanePackJ m; omega
  have hdiv : iv / lanePackJ (2 ^ m) < nX :=
    Nat.div_lt_of_lt_mul (hiv.trans_eq (Nat.mul_comm _ _))
  have hmod : iv % lanePackJ (2 ^ m) < lanePackJ (2 ^ m) := Nat.mod_lt _ hJp
  have heq : iv = (iv / lanePackJ (2 ^ m)) * lanePackJ (2 ^ m) + iv % lanePackJ (2 ^ m) :=
    (Nat.div_add_mod' iv _).symm
  rw [heq, pp2_xor_one_mul_J m _ _]
  have hx := packPost2_xor_lt_J hmod h1J
  have hm : (iv / lanePackJ (2 ^ m) + 1) * lanePackJ (2 ^ m) ≤ nX * lanePackJ (2 ^ m) :=
    Nat.mul_le_mul_right _ hdiv
  nlinarith

lemma packPost2_tagShift_idx_xor {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (v : P.NewBase) :
    ((canonPackedNewBaseEquiv P eX).symm (canonTagShift P v)).val =
      ((canonPackedNewBaseEquiv P eX).symm v).val ^^^ 1 := by
  rw [canonTagShift_newBase_idx, canonPackedNewBaseEquiv_symm_val,
    pp2_xor_one_mul_J P.m _ _]

/-- Inverse of `packPost2KeyIdx`. -/
def packPost2KeyOfIdx {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ki : ℕ)
    (hki : ki < nX * G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)) : P.Key :=
  let J := lanePackJ (2 ^ P.m)
  let Q := lanePackQ (2 ^ P.m)
  have h1 : ki / Q < nX * G.d * J := Nat.div_lt_of_lt_mul (hki.trans_eq (Nat.mul_comm _ _))
  have h2 : (ki / Q) / J < nX * G.d := Nat.div_lt_of_lt_mul (h1.trans_eq (Nat.mul_comm _ _))
  have h3 : ((ki / Q) / J) / G.d < nX := Nat.div_lt_of_lt_mul (h2.trans_eq (Nat.mul_comm _ _))
  (eX ⟨((ki / Q) / J) / G.d, h3⟩,
   ⟨((ki / Q) / J) % G.d, Nat.mod_lt _ (packD_pos P)⟩,
   canonTagEquiv P.m ⟨(ki / Q) % J, Nat.mod_lt _ (packJ_pos P)⟩,
   ⟨ki % Q, Nat.mod_lt _ P.lanePackQ_pos⟩)

lemma packPost2_keyIdx_keyOfIdx {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ki : ℕ)
    (hki : ki < nX * G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)) :
    packPost2KeyIdx P eX (packPost2KeyOfIdx P eX ki hki) = ki := by
  dsimp only [packPost2KeyIdx, packPost2KeyOfIdx]
  simp only [Equiv.symm_apply_apply]
  rw [Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod']

lemma packPost2_keyOfIdx_keyIdx {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (k : P.Key) :
    packPost2KeyOfIdx P eX (packPost2KeyIdx P eX k) (packPost2_keyIdx_lt P eX k) = k :=
  packPost2_keyIdx_inj P eX (packPost2_keyIdx_keyOfIdx P eX _ _)

lemma packPost2_keyIdx_of_piece {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (γ : P.Piece) :
    let iγ := ((packPieceEquiv P eX).symm γ).val
    let Q := lanePackQ (2 ^ P.m)
    ((iγ / Q) >>> P.L') * Q + iγ % Q = packPost2KeyIdx P eX (P.keyOf γ) := by
  rcases γ with ⟨⟨x, h₀, j₀, g⟩, q⟩
  dsimp only [LanePackSetup.keyOf, packPost2KeyIdx]
  rw [packPieceEquiv_symm_val, packBundleEquiv_symm_val, Nat.shiftRight_eq_div_pow]
  have hQp : 0 < lanePackQ (2 ^ P.m) := P.lanePackQ_pos
  have h2L : 0 < 2 ^ P.L' := Nat.two_pow_pos _
  have hmod : (((((eX.symm x).val * G.d + h₀.val) * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm j₀).val) * 2 ^ P.L' + (finVecEquiv P.L' g).val) *
      lanePackQ (2 ^ P.m) + q.val) % lanePackQ (2 ^ P.m) = q.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.isLt]
  have hdiv1 : (((((eX.symm x).val * G.d + h₀.val) * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm j₀).val) * 2 ^ P.L' + (finVecEquiv P.L' g).val) *
      lanePackQ (2 ^ P.m) + q.val) / lanePackQ (2 ^ P.m) =
      (((eX.symm x).val * G.d + h₀.val) * lanePackJ (2 ^ P.m) +
        ((canonTagEquiv P.m).symm j₀).val) * 2 ^ P.L' + (finVecEquiv P.L' g).val := by
    rw [Nat.mul_comm _ (lanePackQ _), Nat.mul_add_div hQp, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
  have hdiv2 : ((((eX.symm x).val * G.d + h₀.val) * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm j₀).val) * 2 ^ P.L' + (finVecEquiv P.L' g).val) / 2 ^ P.L' =
      ((eX.symm x).val * G.d + h₀.val) * lanePackJ (2 ^ P.m) +
        ((canonTagEquiv P.m).symm j₀).val := by
    rw [Nat.mul_comm _ (2 ^ P.L'), Nat.mul_add_div h2L,
      Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero]
  rw [hmod, hdiv1, hdiv2]

private lemma pp2_survBlocks_getElem {α : Type*} (m : ℕ) (ℓ : Bool) (dQ : ℕ)
    (hdQ : dQ = 2 ^ m * lanePackQ (2 ^ m))
    (blk : LanePackSetup.SurvType ℓ → List α)
    (hbl : ∀ t, (blk t).length = dQ * lPar m t.1)
    (tail : List α) :
    (∀ (p : Fin 4) (off : ℕ) (hoff : off < dQ * lPar m (packPost2CanonSurv ℓ p)),
      ∃ hlt : packPost2TypeOff m ℓ p + off <
          ((canonSurvTypesList ℓ).flatMap blk ++ tail).length,
        ((canonSurvTypesList ℓ).flatMap blk ++ tail)[packPost2TypeOff m ℓ p + off]'hlt =
          (blk ⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩)[off]'(by
            rw [hbl]; exact hoff)) ∧
    (∀ (n : ℕ) (hn : n < tail.length),
      ∃ hlt : packPost2PadOff m ℓ + n < ((canonSurvTypesList ℓ).flatMap blk ++ tail).length,
        ((canonSurvTypesList ℓ).flatMap blk ++ tail)[packPost2PadOff m ℓ + n]'hlt =
          tail[n]'hn) := by
  let b0 := blk ⟨packPost2CanonSurv ℓ 0, packPost2_canonSurv_mem ℓ 0⟩
  let b1 := blk ⟨packPost2CanonSurv ℓ 1, packPost2_canonSurv_mem ℓ 1⟩
  let b2 := blk ⟨packPost2CanonSurv ℓ 2, packPost2_canonSurv_mem ℓ 2⟩
  let b3 := blk ⟨packPost2CanonSurv ℓ 3, packPost2_canonSurv_mem ℓ 3⟩
  have hl0 : b0.length = dQ * lPar m (packPost2CanonSurv ℓ 0) := hbl _
  have hl1 : b1.length = dQ * lPar m (packPost2CanonSurv ℓ 1) := hbl _
  have hl2 : b2.length = dQ * lPar m (packPost2CanonSurv ℓ 2) := hbl _
  have hl3 : b3.length = dQ * lPar m (packPost2CanonSurv ℓ 3) := hbl _
  have hfm : (canonSurvTypesList ℓ).flatMap blk = b0 ++ b1 ++ b2 ++ b3 := by
    rw [pp2_canonSurvTypesList_eq]
    simp [b0, b1, b2, b3, List.append_assoc]
  have mid : ∀ (pre cur suf : List α) (o i : ℕ), pre.length = o → ∀ (hi : i < cur.length),
      ∃ hlt : o + i < (pre ++ cur ++ suf).length,
        (pre ++ cur ++ suf)[o + i]'hlt = cur[i]'hi := by
    intro pre cur suf o i ho hi
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rw [List.getElem_append_left (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    congr 1; omega
  have hto0 : packPost2TypeOff m ℓ 0 = 0 := by simp [packPost2TypeOff, packPost2LParPref]
  have hto1 : packPost2TypeOff m ℓ 1 = b0.length := by
    simp [packPost2TypeOff, packPost2LParPref, ← hdQ, hl0]
  have hto2 : packPost2TypeOff m ℓ 2 = b0.length + b1.length := by
    simp [packPost2TypeOff, packPost2LParPref, ← hdQ, hl0, hl1, Nat.mul_add]
  have hto3 : packPost2TypeOff m ℓ 3 = b0.length + b1.length + b2.length := by
    simp [packPost2TypeOff, packPost2LParPref, ← hdQ, hl0, hl1, hl2, Nat.mul_add, add_assoc]
  have hpo : packPost2PadOff m ℓ = b0.length + b1.length + b2.length + b3.length := by
    simp [packPost2PadOff, packPost2LParPref, ← hdQ, hl0, hl1, hl2, hl3, Nat.mul_add, add_assoc]
  constructor
  · intro p off hoff
    fin_cases p
    · obtain ⟨hlt, hg⟩ := mid [] b0 (b1 ++ b2 ++ b3 ++ tail) _ off hto0.symm (hl0.symm ▸ hoff)
      have heq : (canonSurvTypesList ℓ).flatMap blk ++ tail =
          [] ++ b0 ++ (b1 ++ b2 ++ b3 ++ tail) := by rw [hfm]; simp [List.append_assoc]
      exact ⟨heq ▸ hlt, by simpa [heq] using hg⟩
    · obtain ⟨hlt, hg⟩ := mid b0 b1 (b2 ++ b3 ++ tail) _ off hto1.symm (hl1.symm ▸ hoff)
      have heq : (canonSurvTypesList ℓ).flatMap blk ++ tail =
          b0 ++ b1 ++ (b2 ++ b3 ++ tail) := by rw [hfm]; simp [List.append_assoc]
      exact ⟨heq ▸ hlt, by simpa [heq] using hg⟩
    · obtain ⟨hlt, hg⟩ := mid (b0 ++ b1) b2 (b3 ++ tail) (packPost2TypeOff m ℓ 2) off
        (by rw [List.length_append, hto2]) (hl2.symm ▸ hoff)
      have heq : (canonSurvTypesList ℓ).flatMap blk ++ tail =
          (b0 ++ b1) ++ b2 ++ (b3 ++ tail) := by rw [hfm]; simp [List.append_assoc]
      exact ⟨heq ▸ hlt, by simpa [heq] using hg⟩
    · obtain ⟨hlt, hg⟩ := mid (b0 ++ b1 ++ b2) b3 tail (packPost2TypeOff m ℓ 3) off
        (by simp only [List.length_append, hto3]) (hl3.symm ▸ hoff)
      have heq : (canonSurvTypesList ℓ).flatMap blk ++ tail =
          (b0 ++ b1 ++ b2) ++ b3 ++ tail := by rw [hfm]
      exact ⟨heq ▸ hlt, by simpa [heq] using hg⟩
  · intro n hn
    obtain ⟨hlt, hg⟩ := mid (b0 ++ b1 ++ b2 ++ b3) tail [] (packPost2PadOff m ℓ) n
      (by simp only [List.length_append, hpo]) hn
    have heq : (canonSurvTypesList ℓ).flatMap blk ++ tail =
        (b0 ++ b1 ++ b2 ++ b3) ++ tail ++ [] := by rw [hfm, List.append_nil]
    exact ⟨heq ▸ hlt, by simpa [heq] using hg⟩

private lemma pp2_outNum_of_getElem {G : LaneBaseGraph} (P : LanePackSetup G)
    (hc : P.RoleCounts) (ℓ : Bool) (v : P.NewBase)
    (a : {a : P.PackBaseArc ℓ // canonPackSrc P ℓ a = v})
    (idx : ℕ) (hidx : idx < (canonPackSrcOutList P ℓ v).length)
    (hget : (canonPackSrcOutList P ℓ v)[idx]'hidx = a) :
    (canonPackOutNum P hc ℓ v a).val = idx := by
  have hlen : (canonPackSrcOutList P ℓ v).length = lanePackDPrime P.m := by
    let _ : DecidableEq {a : P.PackBaseArc ℓ // canonPackSrc P ℓ a = v} := Classical.decEq _
    have he := listMemEquiv (canonPackSrcOutList P ℓ v)
      (canonPackSrcOutList_nodup P ℓ v) (canonPackSrcOutList_mem P ℓ v)
    have hc' := (Fintype.card_congr he).trans (card_canonPackSrc P hc ℓ v)
    rwa [Fintype.card_fin] at hc'
  have hsymm : (canonPackOutNum P hc ℓ v).symm ⟨idx, hidx.trans_eq hlen⟩ = a := by
    change (canonPackSrcOutList P ℓ v)[idx]'hidx = a
    exact hget
  have h := congrArg (fun x => (canonPackOutNum P hc ℓ v x).val) hsymm
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private lemma pp2_inNum_of_getElem {G : LaneBaseGraph} (P : LanePackSetup G)
    (hc : P.RoleCounts) (ℓ : Bool) (v : P.NewBase)
    (a : {a : P.PackBaseArc ℓ // canonPackDst P ℓ a = v})
    (idx : ℕ) (hidx : idx < (canonPackDstInList P ℓ v).length)
    (hget : (canonPackDstInList P ℓ v)[idx]'hidx = a) :
    (canonPackInNum P hc ℓ v a).val = idx := by
  have hlen : (canonPackDstInList P ℓ v).length = lanePackDPrime P.m := by
    let _ : DecidableEq {a : P.PackBaseArc ℓ // canonPackDst P ℓ a = v} := Classical.decEq _
    have he := listMemEquiv (canonPackDstInList P ℓ v)
      (canonPackDstInList_nodup P ℓ v) (canonPackDstInList_mem P ℓ v)
    have hc' := (Fintype.card_congr he).trans (card_canonPackDst P hc ℓ v)
    rwa [Fintype.card_fin] at hc'
  have hsymm : (canonPackInNum P hc ℓ v).symm ⟨idx, hidx.trans_eq hlen⟩ = a := by
    change (canonPackDstInList P ℓ v)[idx]'hidx = a
    exact hget
  have h := congrArg (fun x => (canonPackInNum P hc ℓ v x).val) hsymm
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

lemma packPost2_outNum_inl {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    (ℓ : Bool) (k : P.Key) (p : Fin 4) (j : Fin (lPar P.m (packPost2CanonSurv ℓ p))) :
    let t : LanePackSetup.SurvType ℓ := ⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩
    let a : P.PackBaseArc ℓ := Sum.inl (k, ⟨t, j⟩)
    let rk := packPost2RoleKind ℓ (LanePackSetup.sSrc t.1)
    (canonPackOutNum P hc ℓ (canonPackSrc P ℓ a) ⟨a, rfl⟩).val =
      packPost2TypeOff P.m ℓ p + packPost2KindRank P ℓ rk k * lPar P.m t.1 + j.val := by
  intro t a rk
  let v := canonPackSrc P ℓ a
  let blk : LanePackSetup.SurvType ℓ → List {x : P.PackBaseArc ℓ // canonPackSrc P ℓ x = v} :=
    fun t' => (canonRoleKeys P ℓ (LanePackSetup.sSrc t'.1) v).flatMap fun k' =>
      (List.finRange (lPar P.m t'.1)).map fun j' => ⟨Sum.inl (k'.1, ⟨t', j'⟩), k'.2⟩
  have hbl : ∀ t', (blk t').length = G.d * lanePackQ (2 ^ P.m) * lPar P.m t'.1 := fun t' => by
    rw [packPost2_flatMap_const_length _ (lPar P.m t'.1) (fun _ => by simp),
      canonRoleKeys_length P hc ℓ _ v]
  obtain ⟨hr_lt, hr_get⟩ := packPost2_canonRoleKeys_getElem_rank P ℓ (LanePackSetup.sSrc t.1) k
  have hr_dQ : packPost2KindRank P ℓ rk k < G.d * lanePackQ (2 ^ P.m) :=
    hr_lt.trans_eq (canonRoleKeys_length P hc ℓ _ v)
  have hoff : packPost2KindRank P ℓ rk k * lPar P.m t.1 + j.val <
      G.d * lanePackQ (2 ^ P.m) * lPar P.m t.1 := by
    have := Nat.mul_le_mul_right (lPar P.m t.1) hr_dQ; nlinarith [j.isLt]
  obtain ⟨hlt, hg⟩ := (pp2_survBlocks_getElem P.m ℓ (G.d * lanePackQ (2 ^ P.m))
    (by rw [P.hd]) blk hbl
    ((List.finRange (P.padCount ℓ)).map fun n => ⟨Sum.inr (v, n), rfl⟩)).1 p _ hoff
  have hbg := packPost2_flatMap_const_getElem
    (fun k' : {k' : P.Key // canonRoleBase P ℓ k' (LanePackSetup.sSrc t.1) = v} =>
      (List.finRange (lPar P.m t.1)).map fun j' =>
        (⟨Sum.inl (k'.1, ⟨t, j'⟩), k'.2⟩ : {x // canonPackSrc P ℓ x = v}))
    (lPar P.m t.1) (fun _ => by simp)
    (canonRoleKeys P ℓ (LanePackSetup.sSrc t.1) v) (packPost2KindRank P ℓ rk k) hr_lt j.val j.isLt
  rw [Nat.add_assoc]
  refine pp2_outNum_of_getElem P hc ℓ v ⟨a, rfl⟩ _ hlt (hg.trans (hbg.trans ?_))
  simp only [List.getElem_map, List.getElem_finRange]
  exact Subtype.ext (congrArg (fun k' => (Sum.inl (k', ⟨t, j⟩) : P.PackBaseArc ℓ))
    (congrArg Subtype.val hr_get))

lemma packPost2_inNum_inl {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    (ℓ : Bool) (k : P.Key) (p : Fin 4) (j : Fin (lPar P.m (packPost2CanonSurv ℓ p))) :
    let t : LanePackSetup.SurvType ℓ := ⟨packPost2CanonSurv ℓ p, packPost2_canonSurv_mem ℓ p⟩
    let a : P.PackBaseArc ℓ := Sum.inl (k, ⟨t, j⟩)
    let rk := packPost2RoleKind ℓ (LanePackSetup.sDst t.1)
    (canonPackInNum P hc ℓ (canonPackDst P ℓ a) ⟨a, rfl⟩).val =
      packPost2TypeOff P.m ℓ p + packPost2KindRank P ℓ rk k * lPar P.m t.1 + j.val := by
  intro t a rk
  let v := canonPackDst P ℓ a
  let blk : LanePackSetup.SurvType ℓ → List {x : P.PackBaseArc ℓ // canonPackDst P ℓ x = v} :=
    fun t' => (canonRoleKeys P ℓ (LanePackSetup.sDst t'.1) v).flatMap fun k' =>
      (List.finRange (lPar P.m t'.1)).map fun j' => ⟨Sum.inl (k'.1, ⟨t', j'⟩), k'.2⟩
  have hbl : ∀ t', (blk t').length = G.d * lanePackQ (2 ^ P.m) * lPar P.m t'.1 := fun t' => by
    rw [packPost2_flatMap_const_length _ (lPar P.m t'.1) (fun _ => by simp),
      canonRoleKeys_length P hc ℓ _ v]
  obtain ⟨hr_lt, hr_get⟩ := packPost2_canonRoleKeys_getElem_rank P ℓ (LanePackSetup.sDst t.1) k
  have hr_dQ : packPost2KindRank P ℓ rk k < G.d * lanePackQ (2 ^ P.m) :=
    hr_lt.trans_eq (canonRoleKeys_length P hc ℓ _ v)
  have hoff : packPost2KindRank P ℓ rk k * lPar P.m t.1 + j.val <
      G.d * lanePackQ (2 ^ P.m) * lPar P.m t.1 := by
    have := Nat.mul_le_mul_right (lPar P.m t.1) hr_dQ; nlinarith [j.isLt]
  obtain ⟨hlt, hg⟩ := (pp2_survBlocks_getElem P.m ℓ (G.d * lanePackQ (2 ^ P.m))
    (by rw [P.hd]) blk hbl
    ((List.finRange (P.padCount ℓ)).map fun n =>
      ⟨Sum.inr ((canonTagShift P).symm v, n), (canonTagShift P).apply_symm_apply v⟩)).1 p _ hoff
  have hbg := packPost2_flatMap_const_getElem
    (fun k' : {k' : P.Key // canonRoleBase P ℓ k' (LanePackSetup.sDst t.1) = v} =>
      (List.finRange (lPar P.m t.1)).map fun j' =>
        (⟨Sum.inl (k'.1, ⟨t, j'⟩), k'.2⟩ : {x // canonPackDst P ℓ x = v}))
    (lPar P.m t.1) (fun _ => by simp)
    (canonRoleKeys P ℓ (LanePackSetup.sDst t.1) v) (packPost2KindRank P ℓ rk k) hr_lt j.val j.isLt
  rw [Nat.add_assoc]
  refine pp2_inNum_of_getElem P hc ℓ v ⟨a, rfl⟩ _ hlt (hg.trans (hbg.trans ?_))
  simp only [List.getElem_map, List.getElem_finRange]
  exact Subtype.ext (congrArg (fun k' => (Sum.inl (k', ⟨t, j⟩) : P.PackBaseArc ℓ))
    (congrArg Subtype.val hr_get))

lemma packPost2_outNum_inr {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    (ℓ : Bool) (v : P.NewBase) (n : Fin (P.padCount ℓ)) :
    (canonPackOutNum P hc ℓ v ⟨Sum.inr (v, n), rfl⟩).val = packPost2PadOff P.m ℓ + n.val := by
  let blk : LanePackSetup.SurvType ℓ → List {x : P.PackBaseArc ℓ // canonPackSrc P ℓ x = v} :=
    fun t' => (canonRoleKeys P ℓ (LanePackSetup.sSrc t'.1) v).flatMap fun k' =>
      (List.finRange (lPar P.m t'.1)).map fun j' => ⟨Sum.inl (k'.1, ⟨t', j'⟩), k'.2⟩
  have hbl : ∀ t', (blk t').length = G.d * lanePackQ (2 ^ P.m) * lPar P.m t'.1 := fun t' => by
    rw [packPost2_flatMap_const_length _ (lPar P.m t'.1) (fun _ => by simp),
      canonRoleKeys_length P hc ℓ _ v]
  obtain ⟨hlt, hg⟩ := (pp2_survBlocks_getElem P.m ℓ (G.d * lanePackQ (2 ^ P.m))
    (by rw [P.hd]) blk hbl
    ((List.finRange (P.padCount ℓ)).map fun n' => ⟨Sum.inr (v, n'), rfl⟩)).2 n.val (by simp)
  refine pp2_outNum_of_getElem P hc ℓ v ⟨Sum.inr (v, n), rfl⟩ _ hlt (hg.trans ?_)
  simp

lemma packPost2_inNum_inr {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    (ℓ : Bool) (v : P.NewBase) (n : Fin (P.padCount ℓ)) :
    (canonPackInNum P hc ℓ (canonTagShift P v) ⟨Sum.inr (v, n), rfl⟩).val =
      packPost2PadOff P.m ℓ + n.val := by
  let v' := canonTagShift P v
  let blk : LanePackSetup.SurvType ℓ → List {x : P.PackBaseArc ℓ // canonPackDst P ℓ x = v'} :=
    fun t' => (canonRoleKeys P ℓ (LanePackSetup.sDst t'.1) v').flatMap fun k' =>
      (List.finRange (lPar P.m t'.1)).map fun j' => ⟨Sum.inl (k'.1, ⟨t', j'⟩), k'.2⟩
  have hbl : ∀ t', (blk t').length = G.d * lanePackQ (2 ^ P.m) * lPar P.m t'.1 := fun t' => by
    rw [packPost2_flatMap_const_length _ (lPar P.m t'.1) (fun _ => by simp),
      canonRoleKeys_length P hc ℓ _ v']
  obtain ⟨hlt, hg⟩ := (pp2_survBlocks_getElem P.m ℓ (G.d * lanePackQ (2 ^ P.m))
    (by rw [P.hd]) blk hbl
    ((List.finRange (P.padCount ℓ)).map fun n' =>
      ⟨Sum.inr ((canonTagShift P).symm v', n'), (canonTagShift P).apply_symm_apply v'⟩)).2 n.val
    (by simp)
  refine pp2_inNum_of_getElem P hc ℓ v' ⟨Sum.inr (v, n), rfl⟩ _ hlt (hg.trans ?_)
  simp [v']

/-! #### §3.4: Exact `cA6`, `cA7`, `cA8`, `cV6`, and `St8`/`St9` Equivalences -/

/-- `packNewPosEquiv` is definitionally equal to `canonPosEquiv` on `canonPackCfg`. -/
lemma packPost2_newPosEquiv_eq_canonPos {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    packNewPosEquiv P eX = canonPosEquiv (canonPackCfg P eX hφ hc ℓ) := rfl

/-- `packPackedArcEquiv` is definitionally equal to `canonArcEquiv` on `canonPackCfg`. -/
lemma packPost2_packedArcEquiv_eq_canonArc {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    packPackedArcEquiv P eX hφ hc ℓ =
      canonArcEquiv (canonPackCfg P eX hφ hc ℓ) (packDPrime_pos P.m) := rfl

private lemma pp2_mergeExtArcList_eq {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    {nX : ℕ} (eX : Fin nX ≃ G.X) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool) :
    let cΓ := packPieceEquiv P eX
    let cND := packNonDemEquiv P Rz S
    let cA5 : Fin (0 + (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)) *
        Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
      substArcEquiv (N := six_site_net) cND cΓ
    let cV6 := packNewPosEquiv P eX
    let sh5 := (canonPhase3 P Rz S ι).shape
    let ps := fun e => (cV6.symm (canonLayoutHost P S ℓ (sh5.src (cA5 e)))).val
    let pd := fun e => (cV6.symm (canonLayoutHost P S ℓ (sh5.dst (cA5 e)))).val
    let numΓ := nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    mergeExtArcList ps pd (0 + numΓ * Fintype.card six_site_net.E) =
      (List.finRange numΓ).flatMap fun iγ =>
        (packPost2SurvEList ℓ).map fun t => cA5.symm (canonSupArc P Rz S ι (cΓ iγ) t) := by
  intro cΓ cND cA5 cV6 sh5 ps pd numΓ
  let nE := Fintype.card six_site_net.E
  have hblk : ∀ (iγ : Fin numΓ) (e : ℕ) (he : e ≤ nE),
      mergeExtArcList ps pd (iγ.val * nE + e) =
        mergeExtArcList ps pd (iγ.val * nE) ++
          ((List.finRange nE).take e).filterMap fun ef =>
            let t : Fin 8 := (eIdx six_site_net).symm ef
            if t ∈ survSet ℓ then some (cA5.symm (canonSupArc P Rz S ι (cΓ iγ) t)) else none := by
    intro iγ e
    induction e with
    | zero => intro _; simp
    | succ e ih =>
      intro he
      have helt : e < nE := he
      have hlt : iγ.val * nE + e < 0 + numΓ * nE := by
        rw [Nat.zero_add]
        have := Nat.mul_le_mul_right nE iγ.isLt; nlinarith
      let ef : Fin nE := ⟨e, helt⟩
      let t : Fin 8 := (eIdx six_site_net).symm ef
      have hfin : (⟨iγ.val * nE + e, hlt⟩ : Fin (0 + numΓ * nE)) =
          cA5.symm (canonSupArc P Rz S ι (cΓ iγ) t) := by
        apply Fin.ext
        have hs := substArcEquiv_symm_inr (N := six_site_net) cND cΓ (cΓ iγ) t
        have hval : (cA5.symm (canonSupArc P Rz S ι (cΓ iγ) t)).val =
            0 + (cΓ.symm (cΓ iγ)).val * nE + (eIdx six_site_net t).val := hs
        dsimp only
        rw [hval, Equiv.symm_apply_apply, Nat.zero_add]
        have ht : eIdx six_site_net t = ef := (eIdx six_site_net).apply_symm_apply ef
        rw [ht]
      have hne_iff : ps ⟨iγ.val * nE + e, hlt⟩ ≠ pd ⟨iγ.val * nE + e, hlt⟩ ↔ t ∈ survSet ℓ := by
        have hap : cA5 ⟨iγ.val * nE + e, hlt⟩ = canonSupArc P Rz S ι (cΓ iγ) t := by
          rw [hfin]; exact cA5.apply_symm_apply _
        dsimp only [ps, pd]
        rw [hap]
        have hinj : (cV6.symm (canonLayoutHost P S ℓ
              (sh5.src (canonSupArc P Rz S ι (cΓ iγ) t)))).val ≠
            (cV6.symm (canonLayoutHost P S ℓ
              (sh5.dst (canonSupArc P Rz S ι (cΓ iγ) t)))).val ↔
            canonLayoutHost P S ℓ (sh5.src (canonSupArc P Rz S ι (cΓ iγ) t)) ≠
            canonLayoutHost P S ℓ (sh5.dst (canonSupArc P Rz S ι (cΓ iγ) t)) :=
          ⟨fun h heq => h (by rw [heq]), fun h heq => h (cV6.symm.injective (Fin.ext heq))⟩
        exact hinj.trans (canonPhase3_ext_iff P Rz hφ S ι ℓ (cΓ iγ) t)
      have htake : (List.finRange nE).take (e + 1) = (List.finRange nE).take e ++ [ef] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using helt)]
        simp [ef]
      rw [← Nat.add_assoc, mergeExtArcList, dif_pos hlt, ih (Nat.le_of_lt helt), htake,
        List.filterMap_append, List.append_assoc]
      by_cases ht : t ∈ survSet ℓ
      · rw [if_pos (hne_iff.mpr ht), hfin]
        simp [List.filterMap, t, ht]
      · rw [if_neg (mt hne_iff.mp ht)]
        simp [List.filterMap, t, ht]
  have houter : ∀ (k : ℕ) (hk : k ≤ numΓ),
      mergeExtArcList ps pd (k * nE) =
        ((List.finRange numΓ).take k).flatMap fun iγ =>
          (packPost2SurvEList ℓ).map fun t => cA5.symm (canonSupArc P Rz S ι (cΓ iγ) t) := by
    intro k
    induction k with
    | zero => intro _; simp [mergeExtArcList]
    | succ k ih =>
      intro hk
      have hklt : k < numΓ := hk
      have h1 : (k + 1) * nE = k * nE + nE := by ring
      rw [h1, hblk ⟨k, hklt⟩ nE le_rfl, ih (Nat.le_of_lt hklt)]
      have htake : (List.finRange numΓ).take (k + 1) =
          (List.finRange numΓ).take k ++ [⟨k, hklt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hklt)]
        simp
      have htakeE : (List.finRange nE).take nE = List.finRange nE :=
        List.take_of_length_le (by rw [List.length_finRange])
      rw [htake, List.flatMap_append, List.flatMap_singleton, htakeE]
      congr 1
      let fn : Fin 8 → Fin (0 + numΓ * nE) :=
        fun t => cA5.symm (canonSupArc P Rz S ι (cΓ ⟨k, hklt⟩) t)
      let fm : Fin nE → Option (Fin 8) := fun ef =>
        let t : Fin 8 := (eIdx six_site_net).symm ef
        if t ∈ survSet ℓ then some t else none
      have hmf : ((List.finRange nE).filterMap fm).map fn =
          (List.finRange nE).filterMap (Option.map fn ∘ fm) :=
        List.map_filterMap
      change _ = ((List.finRange nE).filterMap fm).map fn
      rw [hmf]
      refine List.filterMap_congr fun ef _ => ?_
      dsimp only [Function.comp_apply, fm, fn]
      split_ifs <;> rfl
  have h0 : mergeExtArcList ps pd (0 + numΓ * nE) = mergeExtArcList ps pd (numΓ * nE) :=
    congrArg (mergeExtArcList ps pd) (Nat.zero_add _)
  have htakeG : (List.finRange numΓ).take numΓ = List.finRange numΓ :=
    List.take_of_length_le (by rw [List.length_finRange])
  exact h0.trans ((houter numΓ le_rfl).trans (by rw [htakeG]))

/-- Exact length `4 * numΓ` of `mergeExtArcList` for `canonPack` Move 6. -/
lemma packPost2_cA6_length {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    {nX : ℕ} (eX : Fin nX ≃ G.X) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool) :
    let numΓ := nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let cA5 : Fin (0 + numΓ * Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
      substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P eX)
    let cV6 := packNewPosEquiv P eX
    let sh5 := (canonPhase3 P Rz S ι).shape
    (mergeExtArcList
      (fun e => (cV6.symm (canonLayoutHost P S ℓ (sh5.src (cA5 e)))).val)
      (fun e => (cV6.symm (canonLayoutHost P S ℓ (sh5.dst (cA5 e)))).val)
      (0 + numΓ * Fintype.card six_site_net.E)).length = numΓ * 4 := by
  dsimp only
  rw [pp2_mergeExtArcList_eq P hφ eX Rz S ι ℓ,
    packPost2_flatMap_const_length _ 4
      (fun _ => (List.length_map _).trans (packPost2SurvEList_length ℓ)),
    List.length_finRange]

lemma packPost2_cA6_apply {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    {nX : ℕ} (eX : Fin nX ≃ G.X) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool)
    (iγ : Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)))
    (u : Fin 4) :
    let numΓ := nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let cA5 : Fin (0 + numΓ * Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
      substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P eX)
    let cV6 := packNewPosEquiv P eX
    let cA6 := mergeExtArcEquiv (sh := (canonPhase3 P Rz S ι).shape) cA5 cV6
      (canonLayoutHost P S ℓ)
    have hlt : iγ.val * 4 + u.val <
        (mergeExtArcList
          (fun e => (cV6.symm (canonLayoutHost P S ℓ
            ((canonPhase3 P Rz S ι).shape.src (cA5 e)))).val)
          (fun e => (cV6.symm (canonLayoutHost P S ℓ
            ((canonPhase3 P Rz S ι).shape.dst (cA5 e)))).val)
          (0 + numΓ * Fintype.card six_site_net.E)).length := by
      rw [packPost2_cA6_length P hφ eX Rz S ι ℓ]
      have := iγ.isLt; have := u.isLt; omega
    (cA6 ⟨iγ.val * 4 + u.val, hlt⟩).1 =
      canonSupArc P Rz S ι (packPieceEquiv P eX iγ) (packPost2SurvAt ℓ u) := by
  intro numΓ cA5 cV6 cA6 hlt
  rw [← mergeExtArcEquiv_apply_symm (sh := (canonPhase3 P Rz S ι).shape) cA5 cV6
    (canonLayoutHost P S ℓ) ⟨iγ.val * 4 + u.val, hlt⟩]
  let g : Fin numΓ → List (Fin (0 + numΓ * Fintype.card six_site_net.E)) :=
    fun i => (packPost2SurvEList ℓ).map fun t =>
      cA5.symm (canonSupArc P Rz S ι (packPieceEquiv P eX i) t)
  have hgl : ∀ i, (g i).length = 4 :=
    fun _ => (List.length_map _).trans (packPost2SurvEList_length ℓ)
  have heq : mergeExtArcList
      (fun e => (cV6.symm (canonLayoutHost P S ℓ
        ((canonPhase3 P Rz S ι).shape.src (cA5 e)))).val)
      (fun e => (cV6.symm (canonLayoutHost P S ℓ
        ((canonPhase3 P Rz S ι).shape.dst (cA5 e)))).val)
      (0 + numΓ * Fintype.card six_site_net.E) = (List.finRange numΓ).flatMap g :=
    pp2_mergeExtArcList_eq P hφ eX Rz S ι ℓ
  have hlt2 : iγ.val * 4 + u.val < ((List.finRange numΓ).flatMap g).length :=
    hlt.trans_eq (congrArg List.length heq)
  have hg := packPost2_flatMap_const_getElem g 4 hgl (List.finRange numΓ) iγ.val
    (by rw [List.length_finRange]; exact iγ.isLt) u.val u.isLt
  have hget : (mergeExtArcList
      (fun e => (cV6.symm (canonLayoutHost P S ℓ
        ((canonPhase3 P Rz S ι).shape.src (cA5 e)))).val)
      (fun e => (cV6.symm (canonLayoutHost P S ℓ
        ((canonPhase3 P Rz S ι).shape.dst (cA5 e)))).val)
      (0 + numΓ * Fintype.card six_site_net.E))[iγ.val * 4 + u.val]'hlt =
      cA5.symm (canonSupArc P Rz S ι (packPieceEquiv P eX iγ) (packPost2SurvAt ℓ u)) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlt, heq, List.getElem?_eq_getElem hlt2]
    congr 1
    refine hg.trans ?_
    simp only [g, List.getElem_finRange, List.getElem_map, packPost2SurvAt]
    rfl
  change cA5 ((mergeExtArcList _ _ _)[iγ.val * 4 + u.val]'hlt) = _
  rw [hget]
  exact cA5.apply_symm_apply _

private lemma pp2_cA8_packedArcEquiv_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool)
    (a : P.PackBaseArc ℓ) (g : Fin P.L' → ZMod 2) :
    ((packPackedArcEquiv P eX hφ hc ℓ).symm (canonPackedArcEquiv P hφ hc ℓ (a, g))).val =
      ((packNewPosEquiv P eX).symm (canonPackSrc P ℓ a, g)).val * lanePackDPrime P.m +
        (canonPackOutNum P hc ℓ (canonPackSrc P ℓ a) ⟨a, rfl⟩).val :=
  rfl

lemma packPost2_st8_fine_surv_entry {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P Rz S) (ℓ : Bool)
    (γ : P.Piece) (t : Fin 8)
    (he : canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).src (canonSupArc P Rz S ι γ t)) ≠
      canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).dst (canonSupArc P Rz S ι γ t)))
    (j : Fin (lPar P.m t)) :
    let c := canonSupPadArc P Rz S ι ℓ γ t he
    let cV6 := packNewPosEquiv P eX
    let cA8 := packPackedArcEquiv P eX hφ hc ℓ
    let p := packPost2CanonSurvIdx ℓ t
    let rk := packPost2RoleKind ℓ (LanePackSetup.sSrc t)
    ∃ hj : j.val < (canonPhase5Fine P Rz hφ hc S ι ℓ c).length,
      let f := ((canonPhase5Fine P Rz hφ hc S ι ℓ c)[j.val]'hj).1
      (cA8.symm f).val =
        (cV6.symm ((canonPhase4Pad P Rz S ι ℓ).src c)).val * lanePackDPrime P.m +
          (packPost2TypeOff P.m ℓ p + packPost2KindRank P ℓ rk (P.keyOf γ) * lPar P.m t + j.val) ∧
      canonPackWidth P Rz hφ hc S ι ℓ f =
        Compression.nearlyEqualSplit ((canonPhase4Pad P Rz S ι ℓ).b c) (lPar P.m t) j := by
  intro c cV6 cA8 p rk
  have ht : t ∈ survSet ℓ := (canonPhase3_ext_iff P Rz hφ S ι ℓ γ t).mp he
  have hj : j.val < (canonPhase5Fine P Rz hφ hc S ι ℓ c).length := by
    simp only [c, canonPhase5Fine, canonSupPadArc, canonSupArc, canonExtractSup,
      List.length_map, List.length_finRange]
    exact j.isLt
  have hf : ((canonPhase5Fine P Rz hφ hc S ι ℓ c)[j.val]'hj).1 =
      canonPackedArcEquiv P hφ hc ℓ
        (P.partArc ℓ (P.keyOf γ) t ht j,
          γ.1.2.2.2 + canonRoleOff P ℓ (P.keyOf γ) (LanePackSetup.sSrc t)) := by
    simp only [c, canonPhase5Fine, canonSupPadArc, canonSupArc, canonExtractSup,
      List.getElem_map, List.getElem_finRange]
    rfl
  refine ⟨hj, ?_, ?_⟩
  · rw [hf, pp2_cA8_packedArcEquiv_val]
    have hsrc : (canonPackSrc P ℓ (P.partArc ℓ (P.keyOf γ) t ht j),
        γ.1.2.2.2 + canonRoleOff P ℓ (P.keyOf γ) (LanePackSetup.sSrc t)) =
        (canonPhase4Pad P Rz S ι ℓ).src c := by
      change (canonRoleBase P ℓ (P.keyOf γ) (LanePackSetup.sSrc t),
          γ.1.2.2.2 + canonRoleOff P ℓ (P.keyOf γ) (LanePackSetup.sSrc t)) =
        canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).src (canonSupArc P Rz S ι γ t))
      rw [canonPhase3_host_src, LanePackSetup.six_supSrc]
      conv_rhs => rw [← P.pieceOf_keyOf γ]
      rw [canonRoleHost_eq_pieceOf, add_comm]
    rw [hsrc]
    congr 1
    have hpt : packPost2CanonSurv ℓ p = t := packPost2_canonSurv_idx ℓ t ht
    have hout := packPost2_outNum_inl P hc ℓ (P.keyOf γ) p ⟨j.val, by rw [hpt]; exact j.isLt⟩
    have aux : ∀ (t' : Fin 8) (ht' : t' ∈ survSet ℓ) (heq : t' = t)
        (j' : Fin (lPar P.m t')) (hj' : j'.val = j.val),
        (canonPackOutNum P hc ℓ (canonPackSrc P ℓ (P.partArc ℓ (P.keyOf γ) t ht j))
          ⟨P.partArc ℓ (P.keyOf γ) t ht j, rfl⟩).val =
        (canonPackOutNum P hc ℓ (canonPackSrc P ℓ (Sum.inl (P.keyOf γ, ⟨⟨t', ht'⟩, j'⟩)))
          ⟨Sum.inl (P.keyOf γ, ⟨⟨t', ht'⟩, j'⟩), rfl⟩).val := by
      intro t' ht' heq j' hj'
      subst heq
      have : j' = j := Fin.ext hj'
      subst this
      rfl
    rw [aux (packPost2CanonSurv ℓ p) (packPost2_canonSurv_mem ℓ p) hpt
      ⟨j.val, by rw [hpt]; exact j.isLt⟩ rfl]
    refine hout.trans ?_
    simp only [hpt, rk]
  · rw [hf]
    unfold canonPackWidth
    rw [Equiv.symm_apply_apply]
    change Compression.nearlyEqualSplit
      ((canonPhase3 P Rz S ι).b (canonSupArc P Rz S ι
        (canonPartPiece P ℓ (P.keyOf γ, ⟨⟨t, ht⟩, j⟩)
          (γ.1.2.2.2 + canonRoleOff P ℓ (P.keyOf γ) (LanePackSetup.sSrc t))) t))
      (lPar P.m t) j = _
    rw [canonPartPiece_keyOf P ℓ γ ⟨t, ht⟩ j]
    rfl

lemma packPost2_st8_fine_pad_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) (z : P.PadZ ℓ) :
    ((packPackedArcEquiv P eX hφ hc ℓ).symm
      (canonPackedArcEquiv P hφ hc ℓ (Sum.inr z.1, z.2))).val =
      ((packNewPosEquiv P eX).symm (z.1.1, z.2)).val * lanePackDPrime P.m +
        (packPost2PadOff P.m ℓ + z.1.2.val) := by
  rw [pp2_cA8_packedArcEquiv_val]
  exact congrArg _ (packPost2_outNum_inr P hc ℓ z.1.1 z.1.2)

lemma packPost2_padZ_n_eq {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (z : P.PadZ ℓ) :
    (((packPadZEquiv P eX ℓ).symm z).val >>> P.L') % P.padCount ℓ = z.1.2.val := by
  rw [packPadZEquiv_symm_val, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm _ (2 ^ P.L'), Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.1.2.isLt]

private lemma pp2_divmod_half {bw l : ℕ} (hl : 0 < l) :
    let q0 := (bw >>> 1) / l
    let r0 := (bw >>> 1) % l
    let r1 := r0 + r0 + (bw &&& 1)
    let q1 := q0 + q0
    (if r1 < l then q1 else q1 + 1) = bw / l ∧
    (if r1 < l then r1 else r1 - l) = bw % l ∧
    r1 < 2 * l ∧ q1 ≤ bw := by
  intro q0 r0 r1 q1
  have hsh : bw >>> 1 = bw / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hand : bw &&& 1 = bw % 2 := by
    change bw &&& (2 ^ 1 - 1) = bw % 2 ^ 1
    exact Nat.and_two_pow_sub_one_eq_mod bw 1
  have hr0 : r0 < l := Nat.mod_lt _ hl
  have hdm : l * q0 + r0 = bw / 2 := by
    dsimp only [q0, r0]; rw [hsh]; exact Nat.div_add_mod (bw / 2) l
  have hbw : bw = l * q1 + r1 := by
    dsimp only [q1, r1]; rw [hand]
    have := Nat.div_add_mod bw 2
    nlinarith
  have hr1_lt : r1 < 2 * l := by
    dsimp only [r1]; rw [hand]; have := Nat.mod_lt bw (by decide : 0 < 2); omega
  have hq1_le : q1 ≤ bw := by nlinarith
  by_cases h : r1 < l
  · rw [if_pos h, if_pos h]
    refine ⟨?_, ?_, hr1_lt, hq1_le⟩
    · rw [hbw, Nat.mul_add_div hl, Nat.div_eq_of_lt h, Nat.add_zero]
    · rw [hbw, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · rw [if_neg h, if_neg h]
    have hbw' : bw = l * (q1 + 1) + (r1 - l) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hr' : r1 - l < l := by omega
    refine ⟨?_, ?_, hr1_lt, hq1_le⟩
    · rw [hbw', Nat.mul_add_div hl, Nat.div_eq_of_lt hr', Nat.add_zero]
    · rw [hbw', Nat.mul_add_mod, Nat.mod_eq_of_lt hr']

lemma packPost2_packedGraph_of_arc {G : LaneBaseGraph} (P : LanePackSetup G)
    (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) (a : P.PackBaseArc ℓ) :
    let G' := canonPackedGraph P hφ hc ℓ
    let u := canonPackSrc P ℓ a
    let os := canonPackOutNum P hc ℓ u ⟨a, rfl⟩
    let v := canonPackDst P ℓ a
    let is := canonPackInNum P hc ℓ v ⟨a, rfl⟩
    G'.dst (u, os) = v ∧ G'.inSlot (u, os) = is ∧ G'.displ (u, os) = canonPackDispl P ℓ a ∧
    G'.inBase v is = (u, os) := by
  intro G' u os v is
  have hinv : (arcSlotEquiv (canonPackSrc P ℓ) (canonPackOutNum P hc ℓ)).symm (u, os) = a :=
    (arcSlotEquiv (canonPackSrc P ℓ) (canonPackOutNum P hc ℓ)).symm_apply_apply a
  have hinv2 : (arcSlotEquiv (canonPackDst P ℓ) (canonPackInNum P hc ℓ)).symm (v, is) = a :=
    (arcSlotEquiv (canonPackDst P ℓ) (canonPackInNum P hc ℓ)).symm_apply_apply a
  refine ⟨?_, ?_, ?_, ?_⟩
  · change canonPackDst P ℓ ((arcSlotEquiv _ _).symm (u, os)) = v; rw [hinv]
  · change (arcSlotEquiv (canonPackDst P ℓ) (canonPackInNum P hc ℓ)
      ((arcSlotEquiv _ _).symm (u, os))).2 = is
    rw [hinv]; rfl
  · change canonPackDispl P ℓ ((arcSlotEquiv _ _).symm (u, os)) = _; rw [hinv]
  · exact (ofArcsWith_inBase (canonPackSrc P ℓ) (canonPackDst P ℓ) (lanePackDPrime P.m) P.L'
      (canonPackDispl P ℓ) (canonPackOutNum P hc ℓ) (canonPackInNum P hc ℓ)
      (fun x => (canonPackDst_ne_packSrc P hφ ℓ x).symm) v is).trans (by rw [hinv2]; rfl)

end PackPost2PureB

section PackPost2DivMod

/-- Full-word `qS := bwS / l; rS := bwS % l` for any `bw < 2 ^ w` and `0 < l`, `2 * l ≤ 2 ^ w`. -/
def packPost2HDivMod (l bwS qS rS : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvScore0 (eShr (eV bwS) (eC 1)),
      hAssign dvScore1 (eAnd (eV bwS) (eC 1)),
      hAssign qS (eDiv (eV dvScore0) (eC l)),
      hAssign rS (eMod (eV dvScore0) (eC l)),
      hAssign qS (eAdd (eV qS) (eV qS)),
      hAssign rS (eAdd (eV rS) (eV rS)),
      hAssign rS (eAdd (eV rS) (eV dvScore1)),
      hIfZero (eUlt (eV rS) (eC l))
        (mSeqList [hAssign qS (eAdd (eV qS) (eC 1)), hAssign rS (eSub (eV rS) (eC l))])
        .nop ]

lemma packPost2HDivMod_wf {Bnd l bwS qS rS : ℕ}
    (hb : 32 ≤ bwS ∧ bwS < 300) (hq : 32 ≤ qS ∧ qS < 300) (hr : 32 ≤ rS ∧ rS < 300)
    (h1 : 1 < Bnd) (hl : l < Bnd) : packPost2WF Bnd (packPost2HDivMod l bwS qS rS) :=
  packPost2WF_seq
    (packPost2WF_assign (by decide) rfl (by simp [packPost2VarsIn300, hb])
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq
      (packPost2WF_assign (by decide) rfl (by simp [packPost2VarsIn300, hb])
        (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_seq
        (packPost2WF_assign hq.2 rfl rfl (by simp only [HExpr.maxConst]; omega))
        (packPost2WF_seq
          (packPost2WF_assign hr.2 rfl rfl (by simp only [HExpr.maxConst]; omega))
          (packPost2WF_seq
            (packPost2WF_assign hq.2 rfl (by simp [packPost2VarsIn300, hq])
              (by simp only [HExpr.maxConst]; omega))
            (packPost2WF_seq
              (packPost2WF_assign hr.2 rfl (by simp [packPost2VarsIn300, hr])
                (by simp only [HExpr.maxConst]; omega))
              (packPost2WF_seq
                (packPost2WF_assign hr.2 rfl
                  (by simp [packPost2VarsIn300, hr, dvScore1])
                  (by simp only [HExpr.maxConst]; omega))
                (packPost2WF_if0 rfl (by simp [packPost2VarsIn300, hr])
                  (by simp only [HExpr.maxConst]; omega)
                  (packPost2WF_seq
                    (packPost2WF_assign hq.2 rfl (by simp [packPost2VarsIn300, hq])
                      (by simp only [HExpr.maxConst]; omega))
                    (packPost2WF_assign hr.2 rfl (by simp [packPost2VarsIn300, hr])
                      (by simp only [HExpr.maxConst]; omega)))
                  (packPost2WF_nop (by omega)))))))))

lemma packPost2HDivMod_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (l bwS qS rS : ℕ) (hb : 32 ≤ bwS ∧ bwS < 300) (hq : 32 ≤ qS ∧ qS < 300)
    (hr : 32 ≤ rS ∧ rS < 300) (hb0 : bwS ≠ dvScore0)
    (hqr : qS ≠ rS) (hq0 : qS ≠ dvScore0) (hq1 : qS ≠ dvScore1) (hr1 : rS ≠ dvScore1)
    {wm : ℕ → ℕ} {bw : ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hbw : wm bwS = bw)
    (hl0 : 0 < l) (hl2 : 2 * l ≤ 2 ^ w) :
    packPost2Spec w R A u Dc (packPost2HDivMod l bwS qS rS) (200 * w + 1600) wm
      (fun w' => w' qS = bw / l ∧ w' rS = bw % l ∧
        ∀ x, 32 ≤ x → x ∉ ([qS, rS, dvScore0, dvScore1] : List ℕ) → w' x = wm x) := by
  have h512 := packPost2_512 hw
  have hbww : bw < 2 ^ w := hbw ▸ hwm bwS
  have hhalf : bw >>> 1 < 2 ^ (w - 1) := by
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    have := packPost2_pow_split (by omega : 1 ≤ w); omega
  obtain ⟨hdq, hdr, hr1_lt, hq1_le⟩ := pp2_divmod_half (bw := bw) hl0
  let cl : List ℕ := [qS, rS, dvScore0, dvScore1]
  have hcost : 150 + (150 + ((100 * w + 200) + ((100 * w + 200) +
      (150 + (150 + (150 + (150 + 300))))))) ≤ 200 * w + 1600 := le_of_eq (by ring)
  refine packPost2_spec_seq_le (by omega) hcost hwm
    (packPost2_aShrC hw dvScore0 bwS 1 hb hwm hbw (by omega)) ?_
  intro w1 hw1 ⟨v1, f1⟩
  refine packPost2_spec_seq (by omega) hw1
    (packPost2_aAndC hw dvScore1 bwS 1 hb hw1 ((f1 bwS hb.1 hb0).trans hbw) (by omega)) ?_
  intro w2 hw2 ⟨v2, f2⟩
  have s0_2 : w2 dvScore0 = bw >>> 1 := (f2 dvScore0 (by decide) (by decide)).trans v1
  refine packPost2_spec_seq (by omega) hw2
    (packPost2_aDivC hw qS dvScore0 l (by decide) hw2 s0_2 hhalf hl0 hl2) ?_
  intro w3 hw3 ⟨v3, f3⟩
  have s0_3 : w3 dvScore0 = bw >>> 1 := (f3 dvScore0 (by decide) hq0.symm).trans s0_2
  refine packPost2_spec_seq (by omega) hw3
    (packPost2_aModC hw rS dvScore0 l (by decide) hw3 s0_3 hhalf hl0 hl2) ?_
  intro w4 hw4 ⟨v4, f4⟩
  have q_4 : w4 qS = (bw >>> 1) / l := (f4 qS hq.1 hqr).trans v3
  refine packPost2_spec_seq (by omega) hw4
    (packPost2_aAddV hw qS qS qS hq hq hw4 q_4 q_4 (by omega)) ?_
  intro w5 hw5 ⟨v5, f5⟩
  have r_5 : w5 rS = (bw >>> 1) % l := (f5 rS hr.1 hqr.symm).trans v4
  refine packPost2_spec_seq (by omega) hw5
    (packPost2_aAddV hw rS rS rS hr hr hw5 r_5 r_5 (by omega)) ?_
  intro w6 hw6 ⟨v6, f6⟩
  have s1_6 : w6 dvScore1 = bw &&& 1 :=
    (f6 dvScore1 (by decide) hr1.symm).trans ((f5 dvScore1 (by decide) hq1.symm).trans
      ((f4 dvScore1 (by decide) hr1.symm).trans ((f3 dvScore1 (by decide) hq1.symm).trans v2)))
  refine packPost2_spec_seq (by omega) hw6
    (packPost2_aAddV hw rS rS dvScore1 hr (by decide) hw6 v6 s1_6 (by omega)) ?_
  intro w7 hw7 ⟨v7, f7⟩
  have q_7 : w7 qS = (bw >>> 1) / l + (bw >>> 1) / l :=
    (f7 qS hq.1 hqr).trans ((f6 qS hq.1 hqr).trans v5)
  have hfr7 : ∀ x, 32 ≤ x → x ∉ cl → w7 x = wm x := fun x hx hn =>
    (f7 x hx (fun h => hn (by simp [cl, h]))).trans
      ((f6 x hx (fun h => hn (by simp [cl, h]))).trans
        ((f5 x hx (fun h => hn (by simp [cl, h]))).trans
          ((f4 x hx (fun h => hn (by simp [cl, h]))).trans
            ((f3 x hx (fun h => hn (by simp [cl, h]))).trans
              ((f2 x hx (fun h => hn (by simp [cl, h]))).trans
                (f1 x hx (fun h => hn (by simp [cl, h]))))))))
  set r1 := (bw >>> 1) % l + (bw >>> 1) % l + (bw &&& 1)
  have heu := evalHExpr_ult (R := R) (A := A) (Dc := Dc)
    (packPost2_evV v7) (evalHExpr_const (show l < 2 ^ w by omega))
  refine packPost2_spec_if0 hw hw7 (by simp [HExpr.depth]) ⟨⟨hr.1, by omega⟩, trivial⟩
    ⟨trivial, trivial⟩ heu (by dsimp only [hExprCost]; omega) ?_ ?_
  · intro hz wa hwa hfa
    have hnl : ¬ r1 < l := by intro hlt; rw [if_pos hlt] at hz; omega
    rw [if_neg hnl] at hdq hdr
    have hq1_lt : (bw >>> 1) / l + (bw >>> 1) / l + 1 < 2 ^ w := by
      rw [hdq]; exact lt_of_le_of_lt (Nat.div_le_self bw l) hbww
    refine packPost2_spec_seq_le (le_trans (by decide) hw)
      (show 150 + 150 ≤ 300 by decide) hwa
      (packPost2_aAddC hw qS qS 1 hq hwa ((hfa qS hq.1).trans q_7) hq1_lt) ?_
    intro wb hwb ⟨vb, fb⟩
    refine packPost2_spec_mono le_rfl
      (packPost2_aSubC hw rS rS l hr hwb
        ((fb rS hr.1 hqr.symm).trans ((hfa rS hr.1).trans v7)) (Nat.le_of_not_lt hnl)) ?_
    intro wc ⟨vc, fc⟩
    exact ⟨((fc qS hq.1 hqr).trans vb).trans hdq, vc.trans hdr,
      fun x hx hn => (fc x hx (fun h => hn (by simp [h]))).trans
        ((fb x hx (fun h => hn (by simp [h]))).trans ((hfa x hx).trans (hfr7 x hx hn)))⟩
  · intro hnz wa hwa hfa
    have hlt : r1 < l := by by_contra hnl; rw [if_neg hnl] at hnz; exact hnz rfl
    rw [if_pos hlt] at hdq hdr
    exact packPost2_spec_nop hwa ⟨((hfa qS hq.1).trans q_7).trans hdq,
      ((hfa rS hr.1).trans v7).trans hdr,
      fun x hx hn => (hfa x hx).trans (hfr7 x hx hn)⟩

end PackPost2DivMod

/-! ### §4: Move 9 Definitions, Syntactic Lemmas, and Raw Step Specs -/

section PackPost2St9Defs

/-- Writes both the outgoing half `(v, is, disp)` at `(u, os)` and the incoming half
`(u, os, disp)` at `(v, is)` of `graphP'` (`dvOpCkt`), clobbering only `dvTmp1`. -/
def packSt9HWriteArc (m uS osS vS isS dS : ℕ) : MemStmt :=
  mSeqList
    [ packPost2HSetEntry dvOpCkt (packPost2DpLog m) dvTmp1 uS osS,
      packPost2HStore3Off dvTmp1 0 vS isS dS,
      packPost2HSetEntry dvOpCkt (packPost2DpLog m) dvTmp1 vS isS,
      packPost2HStore3Off dvTmp1 3 uS osS dS ]

/-- Loads role kind `rk` from `roleTbl` row `dvTmp4` with base tag `dvTmp3 = ij0`, setting
`yS := rY * J + (ij0 ^^^ rT)` and `gS := rG` (scratch `dvTmp1, dvTmp2`). -/
def packSt9HLoadRole (m : ℕ) (rk : Fin 3) (yS gS : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp4) (eC (3 * rk.val)))),
      hAssign dvTmp2 (eLoad (eAdd (eV dvTmp4) (eC (3 * rk.val + 1)))),
      hAssign dvTmp2 (eXor (eV dvTmp3) (eV dvTmp2)),
      hAssign yS (eAdd (eShl (eV dvTmp1) (eC (packPost2JLog m))) (eV dvTmp2)),
      hAssign gS (eLoad (eAdd (eV dvTmp4) (eC (3 * rk.val + 2)))) ]

/-- Decodes key index `dvI` for surviving type `p`, storing `(u, v, disp, os0, is0)` in
`(dvTmp5, dvTmp6, dvTmp7, dvAux0, dvAux1)`. -/
noncomputable def packSt9HLoadKey (m : ℕ) (ℓ : Bool) (p : Fin 4) : MemStmt :=
  let t := packPost2CanonSurv ℓ p
  let rkS := packPost2RoleKind ℓ (LanePackSetup.sSrc t)
  let rkD := packPost2RoleKind ℓ (LanePackSetup.sDst t)
  let l := lPar m t
  let tOff := packPost2TypeOff m ℓ p
  let J := lanePackJ (2 ^ m)
  let Q := lanePackQ (2 ^ m)
  mSeqList
    [ hAssign dvTmp1 (eMod (eV dvI) (eC Q)),
      hAssign dvTmp2 (eDiv (eV dvI) (eC Q)),
      hAssign dvTmp3 (eAnd (eV dvTmp2) (eC (J - 1))),
      hAssign dvTmp2 (eShr (eV dvTmp2) (eC (packPost2JLog m))),
      hAssign dvTmp1 (eAdd (eV dvTmp1) (eMul (eV dvTmp2) (eC Q))),
      hAssign dvTmp4 (eAdd (eV dvChildV) (eMul (eV dvTmp1) (eC 9))),
      packSt9HLoadRole m rkS dvTmp5 dvTmp8,
      packSt9HLoadRole m rkD dvTmp6 dvTmp7,
      hAssign dvTmp7 (eXor (eV dvTmp7) (eV dvTmp8)),
      hAssign dvTmp4 (eAdd (eV dvChildBase) (eMul (eV dvI) (eC 3))),
      hAssign dvAux0 (eLoad (eAdd (eV dvTmp4) (eC rkS.val))),
      hAssign dvAux0 (eMul (eV dvAux0) (eC l)),
      hAssign dvAux0 (eAdd (eV dvAux0) (eC tOff)),
      hAssign dvAux1 (eLoad (eAdd (eV dvTmp4) (eC rkD.val))),
      hAssign dvAux1 (eMul (eV dvAux1) (eC l)),
      hAssign dvAux1 (eAdd (eV dvAux1) (eC tOff)) ]

/-- Fills `graphP'` entries for all surviving packed base arcs of canonical type index `p`. -/
noncomputable def packSt9HFillGraphType (m : ℕ) (ℓ : Bool) (p : Fin 4) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvRunPref)
    (mSeqList
      [ packSt9HLoadKey m ℓ p,
        hForRange dvJ dvJBnd (eC 0) (eC (lPar m (packPost2CanonSurv ℓ p)))
          (mSeqList
            [ hAssign dvTmp2 (eAdd (eV dvAux0) (eV dvJ)),
              hAssign dvTmp3 (eAdd (eV dvAux1) (eV dvJ)),
              packSt9HWriteArc m dvTmp5 dvTmp2 dvTmp6 dvTmp3 dvTmp7 ]) ])

/-- Fills `graphP'` entries for all padding packed base arcs. -/
noncomputable def packSt9HFillGraphPad (m : ℕ) (ℓ : Bool) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvHidSum)
    (mSeqList
      [ hAssign dvTmp6 (eXor (eV dvI) (eC 1)),
        hAssign dvTmp7 (eC 0),
        hForRange dvJ dvJBnd (eC 0) (eC (packPost2PadCount m ℓ))
          (mSeqList
            [ hAssign dvTmp2 (eAdd (eV dvJ) (eC (packPost2PadOff m ℓ))),
              packSt9HWriteArc m dvI dvTmp2 dvTmp6 dvTmp2 dvTmp7 ]) ])

/-- Fills `widthsP'` (`dvOpNArgs`) and `arcToLanePtr` (`dvNewArgs`) from `S8`'s `FGMem` arc table
(`dvNewOpPtr`) and the already-populated `graphP'` (`dvOpCkt`). -/
def packSt9HFillArcs (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvOpX)
    (mSeqList
      [ hAssign dvTmp2 (eShr (eV dvI) (eC (packPost2DpLog m))),
        hAssign dvTmp3 (eAnd (eV dvI) (eC (lanePackDPrime m - 1))),
        hAssign dvTmp4 (eShr (eV dvTmp2) (eV dvOpPtr)),
        hAssign dvTmp1 (eAdd (eV dvNewOpPtr) (eMul (eV dvI) (eC 3))),
        hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hAssign dvTmp6 (eLoad (eAdd (eV dvTmp1) (eC 2))),
        packPost2HSetEntry dvOpCkt (packPost2DpLog m) dvTmp1 dvTmp4 dvTmp3,
        hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 1))),
        hStore (eAdd (eV dvOpNArgs) (eV dvI)) (eV dvTmp6),
        hAssign dvTmp1 (eAdd (eShl (eV dvI) (eC 2)) (eV dvNewArgs)),
        packPost2HStore3Off dvTmp1 0 dvTmp2 dvTmp3 dvTmp5,
        hStore (eAdd (eV dvTmp1) (eC 3)) (eV dvTmp4) ])

/-- Computes `L''`, `numV`, `numA8`, `aTbl8`, and allocates `graphP'`, `widthsP'`, `oldVPtr`, and
`arcToLanePtr` starting at `dvTermBase`. -/
def packSt9HSetup (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvOpPtr (eSub (eV dvCurL) (eC (lanePackBits m))),
      hAssign dvOpCnt (eShl (eV dvHidSum) (eV dvOpPtr)),
      hAssign dvOpX (eShl (eV dvOpCnt) (eC (packPost2DpLog m))),
      hAssign dvNewOpPtr (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign dvOpCkt (eV dvTermBase),
      hAssign dvTmp1 (eShl (eV dvHidSum) (eC (packPost2DpLog m))),
      hAssign dvOpNArgs (eAdd (eV dvOpCkt) (eMul (eV dvTmp1) (eC 6))),
      hAssign dvOpArgs (eAdd (eV dvOpNArgs) (eV dvOpX)),
      hAssign dvNewArgs (eAdd (eV dvOpArgs) (eV dvOpCnt)) ]

/-- Publishes `cf'` geometry slots (`54..59`), `dvWorkA = oldVPtr`, `dvWorkB = arcToLanePtr`, and
advances `dvHeap` past `arcToLanePtr + 4 * numA8`. -/
def packSt9HEpilogue (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvCurNX (eV dvHidSum),
      hAssign dvCurD (eC (lanePackDPrime m)),
      hAssign dvCurL (eV dvOpPtr),
      hAssign dvCurNumPos (eV dvOpCnt),
      hAssign dvCurGraph (eV dvOpCkt),
      hAssign dvCurWidths (eV dvOpNArgs),
      hAssign dvWorkA (eV dvOpArgs),
      hAssign dvWorkB (eV dvNewArgs),
      hAssign dvHeap (eAdd (eShl (eV dvOpX) (eC 2)) (eV dvNewArgs)) ]

/-- Nonempty-graph body of `hBuildPackSt9Params` for a fixed layout bit `ℓ`. -/
noncomputable def packSt9HBody (m : ℕ) (ℓ : Bool) : MemStmt :=
  mSeqList
    [ packPost2HBuildRoleRank m ℓ,
      packSt9HSetup m,
      packSt9HFillGraphType m ℓ 0,
      packSt9HFillGraphType m ℓ 1,
      packSt9HFillGraphType m ℓ 2,
      packSt9HFillGraphType m ℓ 3,
      packSt9HFillGraphPad m ℓ,
      packSt9HFillArcs m,
      hForRange dvI dvIBnd (eC 0) (eV dvOpCnt)
        (hStore (eAdd (eV dvOpArgs) (eV dvI)) (eV dvI)),
      packSt9HEpilogue m ]

/-- Builds `cf'` geometry (`dvCurNX..dvCurWidths`), `oldVPtr` (`dvWorkA`), and `arcToLanePtr`
(`dvWorkB`) for `canonPackSt9` (`hBuildToLane`), advancing `dvHeap`. -/
noncomputable def hBuildPackSt9Params (m : ℕ) : MemStmt :=
  hIfZero (eV dvCurNX)
    (mSeqList
      [ hAssign dvCurNX (eC 0),
        hAssign dvCurD (eC (lanePackDPrime m)),
        hAssign dvCurL (eSub (eV dvCurL) (eC (lanePackBits m))),
        hAssign dvCurNumPos (eC 0),
        hAssign dvCurGraph (eV dvHeap),
        hAssign dvCurWidths (eV dvHeap),
        hAssign dvWorkA (eV dvHeap),
        hAssign dvWorkB (eV dvHeap) ])
    (hIfZero (eV dvLayoutL) (packSt9HBody m false) (packSt9HBody m true))

/-- Heap-word upper bound for `hBuildPackSt9Params` (independent of `ℓ`, `ι`, and widths). -/
def packSt9HeapSz (m nX L'' : ℕ) : ℕ :=
  13 * (nX * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackDPrime m)

/-- Fuel upper bound for `hBuildPackSt9Params` (independent of `ℓ`, `ι`, and widths). -/
def packSt9Cost (m nX L'' w : ℕ) : ℕ :=
  80000 * (nX * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackDPrime m * lanePackDPrime m) * (w + 1) +
    2000

/-- Scratch slots clobbered by `packSt9HLoadKey`. -/
def packSt9LoadClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8, dvAux0, dvAux1]
/-- Scratch slots clobbered by `packSt9HSetup`. -/
def packSt9SetupClobs : List ℕ :=
  [dvOpPtr, dvOpCnt, dvOpX, dvNewOpPtr, dvOpCkt, dvTmp1, dvOpNArgs, dvOpArgs, dvNewArgs]
/-- Output slots written by `packSt9HEpilogue`. -/
def packSt9EpiClobs : List ℕ :=
  [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths, dvWorkA, dvWorkB, dvHeap]

/-- Register slots clobbered by `hBuildPackSt9Params`. -/
def packSt9Clobs : List ℕ :=
  [dvHeap, dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths,
   dvOpPtr, dvOpCnt, dvOpX, dvOpCkt, dvOpNArgs, dvOpArgs, dvNewArgs, dvNewOpPtr,
   dvWorkA, dvWorkB] ++ packPost2RoleRankClobs

lemma packSt9Clobs_bounds : ∀ x ∈ packSt9Clobs, 32 ≤ x ∧ x < 300 := by decide

lemma packSt9Clobs_disjoint :
    ∀ x ∈ packSt9Clobs,
      ¬ (32 ≤ x ∧ x ≤ 48) ∧ ¬ (50 ≤ x ∧ x ≤ 53) ∧ ¬ (60 ≤ x ∧ x ≤ 62) ∧
      ¬ (63 ≤ x ∧ x ≤ 75) ∧ x ≠ 164 ∧ ¬ (200 ≤ x ∧ x ≤ 211) ∧ x ≠ 218 ∧ x ≠ 219 ∧
      x ≠ 265 ∧ ¬ (270 ≤ x ∧ x ≤ 276) ∧ x ≠ 281 := by decide

private lemma pp2_st9WriteArc_wf {Bnd m uS osS vS isS dS : ℕ}
    (hu : 32 ≤ uS ∧ uS < 300) (hos : 32 ≤ osS ∧ osS < 300)
    (hv : 32 ≤ vS ∧ vS < 300) (his : 32 ≤ isS ∧ isS < 300) (hd : 32 ≤ dS ∧ dS < 300)
    (h5 : 5 < Bnd) (hdl : packPost2DpLog m < Bnd) :
    packPost2WF Bnd (packSt9HWriteArc m uS osS vS isS dS) :=
  packPost2WF_seq
    (packPost2HSetEntry_wf (by decide) (by decide) hu hos (by omega) hdl)
    (packPost2WF_seq
      (packPost2HStore3Off_wf (by decide) hv his hd (by omega))
      (packPost2WF_seq
        (packPost2HSetEntry_wf (by decide) (by decide) hv his (by omega) hdl)
        (packPost2HStore3Off_wf (by decide) hu hos hd (by omega))))

private lemma pp2_st9LoadRole_wf {Bnd m yS gS : ℕ} (rk : Fin 3)
    (hy : 32 ≤ yS ∧ yS < 300) (hg : 32 ≤ gS ∧ gS < 300)
    (h8 : 8 < Bnd) (hjl : packPost2JLog m < Bnd) :
    packPost2WF Bnd (packSt9HLoadRole m rk yS gS) := by
  have hrk := rk.isLt
  exact packPost2WF_seq
    (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq
      (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_seq
        (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
        (packPost2WF_seq
          (packPost2WF_assign hy.2 rfl rfl (by simp only [HExpr.maxConst]; omega))
          (packPost2WF_assign hg.2 rfl rfl (by simp only [HExpr.maxConst]; omega)))))

private lemma pp2_st9FillGraphType_wf {Bnd m : ℕ} (ℓ : Bool) (p : Fin 4)
    (hDp : lanePackDPrime m < Bnd) : packPost2WF Bnd (packSt9HFillGraphType m ℓ p) := by
  have h3968 := (packPost2_param_bounds m).1
  have hJ := (packPost2_param_bounds m).2.2.2.1
  have hQ := (packPost2_param_bounds m).2.2.2.2.1
  have hdl := (packPost2_param_bounds m).2.2.2.2.2.2.2.2.1
  have hjl := (packPost2_param_bounds m).2.2.2.2.2.2.2.2.2.1
  have hl := packPost2_lPar_two_mul_lt_dp m (packPost2CanonSurv ℓ p)
  have hto := packPost2_typeOff_le_dp m ℓ p
  have hrS := (packPost2RoleKind ℓ (LanePackSetup.sSrc (packPost2CanonSurv ℓ p))).isLt
  have hrD := (packPost2RoleKind ℓ (LanePackSetup.sDst (packPost2CanonSurv ℓ p))).isLt
  have h1 : 1 < Bnd := by omega
  have hLd : packPost2WF Bnd (packSt9HLoadKey m ℓ p) := by
    dsimp only [packSt9HLoadKey, mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals first
      | exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
      | exact pp2_st9LoadRole_wf _ (by decide) (by decide) (by omega) (by omega)
  refine packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
    (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
    (packPost2WF_seq hLd ?_)
  refine packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
    (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega) ?_
  exact packPost2WF_seq
    (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq
      (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
      (pp2_st9WriteArc_wf (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega)))

private lemma pp2_st9Body_wf {Bnd m : ℕ} (ℓ : Bool) (hDp : lanePackDPrime m < Bnd) :
    packPost2WF Bnd (packSt9HBody m ℓ) := by
  have h3968 := (packPost2_param_bounds m).1
  have hbits := (packPost2_param_bounds m).2.2.2.2.2.2.2.1
  have hdl := (packPost2_param_bounds m).2.2.2.2.2.2.2.2.1
  have hpo := packPost2_padOff_le m ℓ
  have hpc : packPost2PadCount m ℓ ≤ lanePackDPrime m := Nat.sub_le _ _
  have h1 : 1 < Bnd := by omega
  have hSet : packPost2WF Bnd (packSt9HSetup m) := by
    dsimp only [packSt9HSetup, mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
  have hPad : packPost2WF Bnd (packSt9HFillGraphPad m ℓ) :=
    packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
      (packPost2WF_seq
        (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
        (packPost2WF_seq
          (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
          (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
            (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
            (packPost2WF_seq
              (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
              (pp2_st9WriteArc_wf (by decide) (by decide) (by decide) (by decide) (by decide)
                (by omega) (by omega))))))
  have hArcs : packPost2WF Bnd (packSt9HFillArcs m) := by
    refine packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega) ?_
    dsimp only [mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals first
      | exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
      | exact packPost2WF_store rfl rfl rfl rfl (by simp only [HExpr.maxConst]; omega)
          (by simp only [HExpr.maxConst]; omega)
      | exact packPost2HSetEntry_wf (by decide) (by decide) (by decide) (by decide)
          (by omega) (by omega)
      | exact packPost2HStore3Off_wf (by decide) (by decide) (by decide) (by decide) (by omega)
  have hOv : packPost2WF Bnd (hForRange dvI dvIBnd (eC 0) (eV dvOpCnt)
      (hStore (eAdd (eV dvOpArgs) (eV dvI)) (eV dvI))) :=
    packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
      (packPost2WF_store rfl rfl rfl rfl (by simp only [HExpr.maxConst]; omega)
        (by simp only [HExpr.maxConst]; omega))
  have hEpi : packPost2WF Bnd (packSt9HEpilogue m) := by
    dsimp only [packSt9HEpilogue, mSeqList]
    repeat' with_reducible apply packPost2WF_seq
    all_goals exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)
  exact packPost2WF_seq (packPost2HBuildRoleRank_wf ℓ hDp)
    (packPost2WF_seq hSet
      (packPost2WF_seq (pp2_st9FillGraphType_wf ℓ 0 hDp)
        (packPost2WF_seq (pp2_st9FillGraphType_wf ℓ 1 hDp)
          (packPost2WF_seq (pp2_st9FillGraphType_wf ℓ 2 hDp)
            (packPost2WF_seq (pp2_st9FillGraphType_wf ℓ 3 hDp)
              (packPost2WF_seq hPad
                (packPost2WF_seq hArcs (packPost2WF_seq hOv hEpi))))))))

private lemma pp2_hBuildPackSt9Params_wf {Bnd m : ℕ} (hDp : lanePackDPrime m < Bnd) :
    packPost2WF Bnd (hBuildPackSt9Params m) := by
  have hbits := (packPost2_param_bounds m).2.2.2.2.2.2.2.1
  refine packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega) ?_
    (packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega)
      (pp2_st9Body_wf false hDp) (pp2_st9Body_wf true hDp))
  dsimp only [mSeqList]
  repeat' with_reducible apply packPost2WF_seq
  all_goals exact packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)

lemma hBuildPackSt9Params_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) (m : ℕ) :
    (hBuildPackSt9Params m).AllSlotsLt (2 ^ w) :=
  (pp2_hBuildPackSt9Params_wf (Nat.lt_succ_self _)).1 w h32 h300

lemma hBuildPackSt9Params_maxConst {Bnd : ℕ} (m : ℕ) (hDp : lanePackDPrime m < Bnd) :
    (hBuildPackSt9Params m).maxConst < Bnd :=
  (pp2_hBuildPackSt9Params_wf hDp).2.1

lemma hBuildPackSt9Params_noStoreOut (m : ℕ) :
    (hBuildPackSt9Params m).NoStoreOut = true :=
  (pp2_hBuildPackSt9Params_wf (Nat.lt_succ_self _)).2.2

private lemma pp2_st9_loadRole_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) (rk : Fin 3) (yS gS : ℕ)
    (hy : 32 ≤ yS ∧ yS < 300) (hy4 : yS ≠ dvTmp4) (hyg : yS ≠ gS)
    {rRow ij0 rY rT rG : ℕ} (hr300 : 300 ≤ rRow) (hr_w : rRow + 9 < 2 ^ w)
    (hjl_w : packPost2JLog m < w) (hy_w : rY * lanePackJ (2 ^ m) + (ij0 ^^^ rT) < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hr4 : wm dvTmp4 = rRow) (hr3 : wm dvTmp3 = ij0)
    (hm0 : wm (rRow + 3 * rk.val) = rY)
    (hm1 : wm (rRow + 3 * rk.val + 1) = rT)
    (hm2 : wm (rRow + 3 * rk.val + 2) = rG) :
    packPost2Spec w R A u Dc (packSt9HLoadRole m rk yS gS) 800 wm
      (fun w' => w' yS = rY * lanePackJ (2 ^ m) + (ij0 ^^^ rT) ∧ w' gS = rG ∧
        ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2, yS, gS] : List ℕ) → w' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hrk := rk.isLt
  have h0_lt : 3 * rk.val < 9 := by omega
  have h1_lt : 3 * rk.val + 1 < 9 := by omega
  have h2_lt : 3 * rk.val + 2 < 9 := by omega
  have ha0_w : rRow + 3 * rk.val < 2 ^ w := packPost2_off_lt_w h0_lt le_rfl hr_w
  have ha1_w : rRow + (3 * rk.val + 1) < 2 ^ w := packPost2_off_lt_w h1_lt le_rfl hr_w
  have ha2_w : rRow + (3 * rk.val + 2) < 2 ^ w := packPost2_off_lt_w h2_lt le_rfl hr_w
  have hsh : rY * 2 ^ packPost2JLog m + (ij0 ^^^ rT) =
      rY * lanePackJ (2 ^ m) + (ij0 ^^^ rT) := by rw [packPost2_two_pow_jlog]
  refine packPost2_spec_seq_le hw1 (show 150 + (150 + (150 + (200 + 150))) ≤ 800 by decide) hwm
    (packPost2_aLoadAddC hw dvTmp1 dvTmp4 (3 * rk.val) (by decide) hwm hr4
      (packPost2_ge32 hr300) ha0_w hm0) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aLoadAddC hw dvTmp2 dvTmp4 (3 * rk.val + 1) (by decide) hw1'
      ((f1 dvTmp4 (by decide) (by decide)).trans hr4) (packPost2_ge32 hr300) ha1_w
      ((packPost2_fr_heap f1 (by decide) (packPost2_ge_add hr300 _)).trans
        ((congrArg wm (Nat.add_assoc _ _ _).symm).trans hm1))) ?_
  intro w2 hw2' ⟨v2, f2⟩
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aXorV hw dvTmp2 dvTmp3 dvTmp2 (by decide) (by decide) hw2'
      ((f2 dvTmp3 (by decide) (by decide)).trans ((f1 dvTmp3 (by decide) (by decide)).trans hr3))
      v2) ?_
  intro w3 hw3' ⟨v3, f3⟩
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aShlAdd hw yS dvTmp1 (packPost2JLog m) dvTmp2 (by decide) (by decide) hw3'
      ((f3 dvTmp1 (by decide) (by decide)).trans ((f2 dvTmp1 (by decide) (by decide)).trans v1))
      v3 hjl_w (lt_of_eq_of_lt hsh hy_w)) ?_
  intro w4 hw4' ⟨v4, f4⟩; rw [hsh] at v4
  have hr4_4 : w4 dvTmp4 = rRow :=
    (f4 dvTmp4 (by decide) hy4.symm).trans ((f3 dvTmp4 (by decide) (by decide)).trans
      ((f2 dvTmp4 (by decide) (by decide)).trans ((f1 dvTmp4 (by decide) (by decide)).trans hr4)))
  have ha2_300 : 300 ≤ rRow + (3 * rk.val + 2) := packPost2_ge_add hr300 _
  have hm2_4 : w4 (rRow + (3 * rk.val + 2)) = rG :=
    (packPost2_fr_heap f4 hy.2 ha2_300).trans ((packPost2_fr_heap f3 (by decide) ha2_300).trans
      ((packPost2_fr_heap f2 (by decide) ha2_300).trans
        ((packPost2_fr_heap f1 (by decide) ha2_300).trans
          ((congrArg wm (Nat.add_assoc _ _ _).symm).trans hm2))))
  refine packPost2_spec_mono le_rfl
    (packPost2_aLoadAddC hw gS dvTmp4 (3 * rk.val + 2) (by decide) hw4' hr4_4
      (packPost2_ge32 hr300) ha2_w hm2_4) ?_
  intro w5 ⟨v5, f5⟩
  exact ⟨(f5 yS hy.1 hyg).trans v4, v5, fun x hx hn =>
    (f5 x hx (fun h => hn (by simp [h]))).trans
      ((f4 x hx (fun h => hn (by simp [h]))).trans
        ((f3 x hx (fun h => hn (by simp [h]))).trans
          ((f2 x hx (fun h => hn (by simp [h]))).trans
            (f1 x hx (fun h => hn (by simp [h]))))))⟩

lemma packSt9_loadKey_raw {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) (ℓ : Bool) (p : Fin 4)
    {roleP rankP ki rIdx yS tS gS yD tD gD rS rD : ℕ}
    (hRp300 : 300 ≤ roleP) (hRk300 : 300 ≤ rankP)
    (hDp_w : lanePackDPrime m < 2 ^ w) (hjl_w : packPost2JLog m < w)
    (hQp : 0 < lanePackQ (2 ^ m)) (hki_h : ki < 2 ^ (w - 1))
    (hrIdx : ki % lanePackQ (2 ^ m) +
      lanePackQ (2 ^ m) * ((ki / lanePackQ (2 ^ m)) / lanePackJ (2 ^ m)) = rIdx)
    (hrRow_w : roleP + 9 * rIdx + 9 < 2 ^ w)
    (hrkRow_w : rankP + 3 * ki + 3 < 2 ^ w)
    (hu_w : yS * lanePackJ (2 ^ m) + (((ki / lanePackQ (2 ^ m)) % lanePackJ (2 ^ m)) ^^^ tS) <
      2 ^ w)
    (hv_w : yD * lanePackJ (2 ^ m) + (((ki / lanePackQ (2 ^ m)) % lanePackJ (2 ^ m)) ^^^ tD) <
      2 ^ w)
    (hos_w : packPost2TypeOff m ℓ p + rS * lPar m (packPost2CanonSurv ℓ p) < 2 ^ w)
    (his_w : packPost2TypeOff m ℓ p + rD * lPar m (packPost2CanonSurv ℓ p) < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrI : wm dvI = ki) (hrRp : wm dvChildV = roleP) (hrRk : wm dvChildBase = rankP)
    (hmS : let rkS := packPost2RoleKind ℓ (LanePackSetup.sSrc (packPost2CanonSurv ℓ p))
      let b := roleP + 9 * rIdx + 3 * rkS.val
      wm b = yS ∧ wm (b + 1) = tS ∧ wm (b + 2) = gS)
    (hmD : let rkD := packPost2RoleKind ℓ (LanePackSetup.sDst (packPost2CanonSurv ℓ p))
      let b := roleP + 9 * rIdx + 3 * rkD.val
      wm b = yD ∧ wm (b + 1) = tD ∧ wm (b + 2) = gD)
    (hmrS : wm (rankP + 3 * ki +
      (packPost2RoleKind ℓ (LanePackSetup.sSrc (packPost2CanonSurv ℓ p))).val) = rS)
    (hmrD : wm (rankP + 3 * ki +
      (packPost2RoleKind ℓ (LanePackSetup.sDst (packPost2CanonSurv ℓ p))).val) = rD) :
    let t := packPost2CanonSurv ℓ p; let l := lPar m t; let tOff := packPost2TypeOff m ℓ p
    let J := lanePackJ (2 ^ m); let ij0 := (ki / lanePackQ (2 ^ m)) % J
    packPost2Spec w R A u Dc (packSt9HLoadKey m ℓ p) (700 * w + 4350) wm
      (fun w' =>
        w' dvTmp5 = yS * J + (ij0 ^^^ tS) ∧ w' dvTmp6 = yD * J + (ij0 ^^^ tD) ∧
        w' dvTmp7 = gD ^^^ gS ∧ w' dvAux0 = tOff + rS * l ∧ w' dvAux1 = tOff + rD * l ∧
        ∀ x, 32 ≤ x → x ∉ packSt9LoadClobs → w' x = wm x) := by
  intro t l tOff J ij0
  let Q := lanePackQ (2 ^ m)
  let rkS := packPost2RoleKind ℓ (LanePackSetup.sSrc t)
  let rkD := packPost2RoleKind ℓ (LanePackSetup.sDst t)
  let rRow := roleP + 9 * rIdx; let rkRow := rankP + 3 * ki
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have h3h : 3 < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  have h9h : 9 < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  have h2Q_w : 2 * Q < 2 ^ w :=
    lt_trans (packPost2_param_bounds m).2.2.2.2.2.2.2.2.2.2.1 hDp_w
  have hQh : Q < 2 ^ (w - 1) := packPost2_half_of_two_mul hw1 h2Q_w
  have hJm1_w : J - 1 < 2 ^ w :=
    lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans (packPost2_param_bounds m).2.2.2.1 hDp_w)
  have hlh : l < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1 (lt_trans (packPost2_lPar_two_mul_lt_dp m t) hDp_w)
  have hrRow0_w : rRow < 2 ^ w := packPost2_lt_of_add_lt hrRow_w
  have hrIdx_w : rIdx < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 9))
      (Nat.le_add_left _ roleP)) hrRow0_w
  have hrRow300 : 300 ≤ rRow := packPost2_ge_add hRp300 _
  have hrkRow300 : 300 ≤ rkRow := packPost2_ge_add hRk300 _
  have hrkRow0_w : rkRow < 2 ^ w := packPost2_lt_of_add_lt hrkRow_w
  have hcost : (100 * w + 200) + ((100 * w + 200) + (150 + (150 + ((100 * w + 300) +
      ((100 * w + 300) + (800 + (800 + (150 + ((100 * w + 300) +
        (150 + ((100 * w + 200) + (150 + (150 + ((100 * w + 200) + 150)))))))))))))) ≤
      700 * w + 4350 := le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aModC hw dvTmp1 dvI Q (by decide) hwm hrI hki_h hQp (le_of_lt h2Q_w)) ?_
  intro w1 hw1' ⟨v1, f1⟩
  have h1 : ∀ x, 32 ≤ x → x ∉ packSt9LoadClobs → w1 x = wm x :=
    fun x hx hn => f1 x hx (packPost2_ne_of_notMem (by decide) hn)
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aDivC hw dvTmp2 dvI Q (by decide) hw1'
      ((h1 dvI (by decide) (by decide)).trans hrI) hki_h hQp (le_of_lt h2Q_w)) ?_
  intro w2 hw2' ⟨v2, f2⟩; have h2 := packPost2_fr_step h1 f2 (by decide)
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aAndC hw dvTmp3 dvTmp2 (J - 1) (by decide) hw2' v2 hJm1_w) ?_
  intro w3 hw3' ⟨v3, f3⟩; rw [packPost2_and_J_sub_one] at v3
  have h3 := packPost2_fr_step h2 f3 (by decide)
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aShrC hw dvTmp2 dvTmp2 (packPost2JLog m) (by decide) hw3'
      ((f3 dvTmp2 (by decide) (by decide)).trans v2) hjl_w) ?_
  intro w4 hw4' ⟨v4, f4⟩; rw [packPost2_shr_jlog] at v4
  have h4 := packPost2_fr_step h3 f4 (by decide)
  have ht1_4 : w4 dvTmp1 = ki % Q :=
    (f4 dvTmp1 (by decide) (by decide)).trans ((f3 dvTmp1 (by decide) (by decide)).trans
      ((f2 dvTmp1 (by decide) (by decide)).trans v1))
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aAddMulC hw dvTmp1 dvTmp1 dvTmp2 Q (by decide) (by decide) hw4'
      ht1_4 v4 hQh (lt_of_eq_of_lt hrIdx hrIdx_w)) ?_
  intro w5 hw5' ⟨v5, f5⟩; rw [hrIdx] at v5
  have h5 := packPost2_fr_step h4 f5 (by decide)
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aAddMulC hw dvTmp4 dvChildV dvTmp1 9 (by decide) (by decide) hw5'
      ((h5 dvChildV (by decide) (by decide)).trans hrRp) v5 h9h hrRow0_w) ?_
  intro w6 hw6' ⟨v6, f6⟩; have h6 := packPost2_fr_step h5 f6 (by decide)
  have ht3_6 : w6 dvTmp3 = ij0 :=
    (f6 dvTmp3 (by decide) (by decide)).trans ((f5 dvTmp3 (by decide) (by decide)).trans
      ((f4 dvTmp3 (by decide) (by decide)).trans v3))
  have hbS300 : 300 ≤ rRow + 3 * rkS.val := packPost2_ge_add hrRow300 _
  refine packPost2_spec_seq hw1 hw6'
    (pp2_st9_loadRole_spec hw m rkS dvTmp5 dvTmp8 (by decide) (by decide) (by decide)
      hrRow300 hrRow_w hjl_w hu_w hw6' v6 ht3_6
      ((packPost2_fr_cl_heap h6 (by decide) hbS300).trans hmS.1)
      ((packPost2_fr_cl_heap h6 (by decide) (packPost2_ge_add hbS300 1)).trans hmS.2.1)
      ((packPost2_fr_cl_heap h6 (by decide) (packPost2_ge_add hbS300 2)).trans hmS.2.2)) ?_
  intro w7 hw7' ⟨vu, vgS, f7⟩
  have h7 : ∀ x, 32 ≤ x → x ∉ packSt9LoadClobs → w7 x = wm x := fun x hx hn =>
    (f7 x hx (packPost2_notMem_sub (by decide) hn)).trans (h6 x hx hn)
  have hbD300 : 300 ≤ rRow + 3 * rkD.val := packPost2_ge_add hrRow300 _
  refine packPost2_spec_seq hw1 hw7'
    (pp2_st9_loadRole_spec hw m rkD dvTmp6 dvTmp7 (by decide) (by decide) (by decide)
      hrRow300 hrRow_w hjl_w hv_w hw7'
      ((f7 dvTmp4 (by decide) (by decide)).trans v6)
      ((f7 dvTmp3 (by decide) (by decide)).trans ht3_6)
      ((packPost2_fr_cl_heap h7 (by decide) hbD300).trans hmD.1)
      ((packPost2_fr_cl_heap h7 (by decide) (packPost2_ge_add hbD300 1)).trans hmD.2.1)
      ((packPost2_fr_cl_heap h7 (by decide) (packPost2_ge_add hbD300 2)).trans hmD.2.2)) ?_
  intro w8 hw8' ⟨vv, vgD, f8⟩
  have h8 : ∀ x, 32 ≤ x → x ∉ packSt9LoadClobs → w8 x = wm x := fun x hx hn =>
    (f8 x hx (packPost2_notMem_sub (by decide) hn)).trans (h7 x hx hn)
  refine packPost2_spec_seq hw1 hw8'
    (packPost2_aXorV hw dvTmp7 dvTmp7 dvTmp8 (by decide) (by decide) hw8' vgD
      ((f8 dvTmp8 (by decide) (by decide)).trans vgS)) ?_
  intro w9 hw9' ⟨vd, f9⟩; have h9 := packPost2_fr_step h8 f9 (by decide)
  refine packPost2_spec_seq hw1 hw9'
    (packPost2_aAddMulC hw dvTmp4 dvChildBase dvI 3 (by decide) (by decide) hw9'
      ((h9 dvChildBase (by decide) (by decide)).trans hrRk)
      ((h9 dvI (by decide) (by decide)).trans hrI) h3h hrkRow0_w) ?_
  intro w10 hw10' ⟨v10, f10⟩; have h10 := packPost2_fr_step h9 f10 (by decide)
  refine packPost2_spec_seq hw1 hw10'
    (packPost2_aLoadAddC hw dvAux0 dvTmp4 rkS.val (by decide) hw10' v10
      (packPost2_ge32 hrkRow300) (packPost2_off_lt_w rkS.isLt le_rfl hrkRow_w)
      ((packPost2_fr_cl_heap h10 (by decide) (packPost2_ge_add hrkRow300 _)).trans hmrS)) ?_
  intro w11 hw11' ⟨v11, f11⟩; have h11 := packPost2_fr_step h10 f11 (by decide)
  refine packPost2_spec_seq hw1 hw11'
    (packPost2_aMulC hw dvAux0 dvAux0 l (by decide) hw11' v11 hlh
      (lt_of_le_of_lt (Nat.le_add_left _ tOff) hos_w)) ?_
  intro w12 hw12' ⟨v12, f12⟩; have h12 := packPost2_fr_step h11 f12 (by decide)
  refine packPost2_spec_seq hw1 hw12'
    (packPost2_aAddC hw dvAux0 dvAux0 tOff (by decide) hw12' v12
      (lt_of_eq_of_lt (Nat.add_comm _ _) hos_w)) ?_
  intro w13 hw13' ⟨v13, f13⟩; rw [Nat.add_comm] at v13
  have h13 := packPost2_fr_step h12 f13 (by decide)
  have h13_10 : ∀ s, 32 ≤ s → s ≠ dvAux0 → w13 s = w10 s := fun s hs hn =>
    (f13 s hs hn).trans ((f12 s hs hn).trans (f11 s hs hn))
  refine packPost2_spec_seq hw1 hw13'
    (packPost2_aLoadAddC hw dvAux1 dvTmp4 rkD.val (by decide) hw13'
      ((h13_10 dvTmp4 (by decide) (by decide)).trans v10)
      (packPost2_ge32 hrkRow300) (packPost2_off_lt_w rkD.isLt le_rfl hrkRow_w)
      ((packPost2_fr_cl_heap h13 (by decide) (packPost2_ge_add hrkRow300 _)).trans hmrD)) ?_
  intro w14 hw14' ⟨v14, f14⟩; have h14 := packPost2_fr_step h13 f14 (by decide)
  refine packPost2_spec_seq hw1 hw14'
    (packPost2_aMulC hw dvAux1 dvAux1 l (by decide) hw14' v14 hlh
      (lt_of_le_of_lt (Nat.le_add_left _ tOff) his_w)) ?_
  intro w15 hw15' ⟨v15, f15⟩; have h15 := packPost2_fr_step h14 f15 (by decide)
  refine packPost2_spec_mono le_rfl
    (packPost2_aAddC hw dvAux1 dvAux1 tOff (by decide) hw15' v15
      (lt_of_eq_of_lt (Nat.add_comm _ _) his_w)) ?_
  intro w16 ⟨v16, f16⟩; rw [Nat.add_comm] at v16
  have h16_13 : ∀ s, 32 ≤ s → s ≠ dvAux1 → w16 s = w13 s := fun s hs hn =>
    (f16 s hs hn).trans ((f15 s hs hn).trans (f14 s hs hn))
  have h16_9 : ∀ s, 32 ≤ s → s ∉ ([dvTmp4, dvAux0, dvAux1] : List ℕ) → w16 s = w9 s :=
    fun s hs hn => (h16_13 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      ((h13_10 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        (f10 s hs (packPost2_ne_of_notMem (by decide) hn)))
  exact ⟨(h16_9 dvTmp5 (by decide) (by decide)).trans
      ((f9 dvTmp5 (by decide) (by decide)).trans ((f8 dvTmp5 (by decide) (by decide)).trans vu)),
    (h16_9 dvTmp6 (by decide) (by decide)).trans ((f9 dvTmp6 (by decide) (by decide)).trans vv),
    (h16_9 dvTmp7 (by decide) (by decide)).trans vd,
    (h16_13 dvAux0 (by decide) (by decide)).trans v13, v16,
    packPost2_fr_step h15 f16 (by decide)⟩

lemma packSt9_oldV_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {ovP numV : ℕ} (hov300 : 300 ≤ ovP) (hov_w : ovP + numV < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrV : wm dvOpCnt = numV) (hrOv : wm dvOpArgs = ovP) :
    packPost2Spec w R A u Dc
      (hForRange dvI dvIBnd (eC 0) (eV dvOpCnt) (hStore (eAdd (eV dvOpArgs) (eV dvI)) (eV dvI)))
      (150 + numV * (150 + 200)) wm
      (fun w' => (∀ k : Fin numV, w' (ovP + k.val) = k.val) ∧
        ∀ x, 32 ≤ x → x ∉ ([dvI, dvIBnd] : List ℕ) →
          (x < ovP ∨ ovP + numV ≤ x) → w' x = wm x) := by
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wn =>
    (∀ k : Fin numV, k.val < n → wn (ovP + k.val) = k.val) ∧
    ∀ x, 32 ≤ x → x ∉ ([dvI, dvIBnd] : List ℕ) → (x < ovP ∨ ovP + numV ≤ x) → wn x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_v hw dvI dvIBnd dvOpCnt (by decide) (by decide) (by decide)
      (by decide) (by decide) (stepC := 150) hwm hrV Inv ?_ ?_ ?_) ?_
  · intro n a b hf ⟨hok, hfr⟩
    exact ⟨fun k hk => (packPost2_fr2_heap hf (by decide) (by decide)
        (packPost2_ge_add hov300 _)).trans (hok k hk),
      fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (hfr x hx hn hrg)⟩
  · exact ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro i hi wi hwi hxi hbi ⟨iok, ifr⟩
    have hpi300 : 300 ≤ ovP + i := packPost2_ge_add hov300 i
    refine packPost2_spec_mono le_rfl
      (packPost2_sAddVV hw dvOpArgs dvI dvI (by decide) (by decide) (by decide) hwi
        ((packPost2_fr_cl_reg ifr hov300 (by decide) (by decide)).trans hrOv)
        hxi (packPost2_off_lt_w hi le_rfl hov_w) hxi) ?_
    intro wi' ⟨sv, fi'⟩
    refine ⟨(packPost2_fr_reg fi' hpi300 (by decide)).trans hxi,
      (packPost2_fr_reg fi' hpi300 (by decide)).trans hbi,
      fun k hk => ?_, fun x hx hn hrg =>
        (fi' x hx (packPost2_ne_of_rg (Nat.le_add_right _ i)
          (Nat.add_lt_add_left hi ovP) hrg)).trans (ifr x hx hn hrg)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact (fi' _ (packPost2_ge32 (packPost2_ge_add hov300 _))
        (Nat.ne_of_lt (Nat.add_lt_add_left hlt ovP))).trans (iok k hlt)
    · rw [heq]; exact sv
  · intro w' ⟨hok, hfr⟩; exact ⟨fun k => hok k k.isLt, hfr⟩

lemma packSt9_setup_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m L'' nX' : ℕ) {oldFg aTbl gP : ℕ}
    (hFg300 : 300 ≤ oldFg) (hFg3_w : oldFg + 3 < 2 ^ w)
    (hL'_w : L'' < w) (hdl_w : packPost2DpLog m < w)
    (hatl_w : gP + 6 * (nX' * lanePackDPrime m) + nX' * 2 ^ L'' * lanePackDPrime m +
      nX' * 2 ^ L'' < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrL : wm dvCurL = lanePackBits m + L'') (hrNX' : wm dvHidSum = nX')
    (hrFg : wm dvCurFg = oldFg) (hmAt : wm (oldFg + 3) = aTbl) (hrBe : wm dvTermBase = gP) :
    let dp := lanePackDPrime m; let numV := nX' * 2 ^ L''; let numA8 := numV * dp
    let wP := gP + 6 * (nX' * dp); let ovP := wP + numA8; let atlP := ovP + numV
    packPost2Spec w R A u Dc (packSt9HSetup m) (100 * w + 1410) wm
      (fun w' =>
        w' dvOpPtr = L'' ∧ w' dvOpCnt = numV ∧ w' dvOpX = numA8 ∧ w' dvNewOpPtr = aTbl ∧
        w' dvOpCkt = gP ∧ w' dvOpNArgs = wP ∧ w' dvOpArgs = ovP ∧ w' dvNewArgs = atlP ∧
        ∀ x, 32 ≤ x → x ∉ packSt9SetupClobs → w' x = wm x) := by
  intro dp numV numA8 wP ovP atlP
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h6h : 6 < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) (packPost2_512 hw))
  have hov_w : ovP < 2 ^ w := packPost2_lt_of_add_lt hatl_w
  have hwP_w : wP < 2 ^ w := packPost2_lt_of_add_lt hov_w
  have hV_w : numV < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ ovP) hatl_w
  have hA8_w : numA8 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ wP) hov_w
  have hnX'dp_w : nX' * dp < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))
      (Nat.le_add_left _ gP)) hwP_w
  have hdp := packPost2_two_pow_dplog m
  have hcost : 150 + (150 + (150 + (150 + (60 + (150 + ((100 * w + 300) + (150 + 150))))))) ≤
      100 * w + 1410 := le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aSubC hw dvOpPtr dvCurL (lanePackBits m) (by decide) hwm hrL
      (Nat.le_add_right _ _)) ?_
  intro w1 hw1' ⟨v1, f1⟩; rw [Nat.add_sub_cancel_left] at v1
  have h1 : ∀ x, 32 ≤ x → x ∉ packSt9SetupClobs → w1 x = wm x :=
    fun x hx hn => f1 x hx (packPost2_ne_of_notMem (by decide) hn)
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aShlV hw dvOpCnt dvHidSum dvOpPtr (by decide) (by decide) hw1'
      ((h1 dvHidSum (by decide) (by decide)).trans hrNX') v1 hL'_w hV_w) ?_
  intro w2 hw2' ⟨v2, f2⟩; have h2 := packPost2_fr_step h1 f2 (by decide)
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aShlC hw dvOpX dvOpCnt (packPost2DpLog m) (by decide) hw2' v2 hdl_w
      (by rw [hdp]; exact hA8_w)) ?_
  intro w3 hw3' ⟨v3, f3⟩; rw [hdp] at v3; have h3 := packPost2_fr_step h2 f3 (by decide)
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aLoadAddC hw dvNewOpPtr dvCurFg 3 (by decide) hw3'
      ((h3 dvCurFg (by decide) (by decide)).trans hrFg) (packPost2_ge32 hFg300) hFg3_w
      ((packPost2_fr_cl_heap h3 (by decide) (packPost2_ge_add hFg300 3)).trans hmAt)) ?_
  intro w4 hw4' ⟨v4, f4⟩; have h4 := packPost2_fr_step h3 f4 (by decide)
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aV hw dvOpCkt dvTermBase (by decide) hw4'
      ((h4 dvTermBase (by decide) (by decide)).trans hrBe)) ?_
  intro w5 hw5' ⟨v5, f5⟩; have h5 := packPost2_fr_step h4 f5 (by decide)
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aShlC hw dvTmp1 dvHidSum (packPost2DpLog m) (by decide) hw5'
      ((h5 dvHidSum (by decide) (by decide)).trans hrNX') hdl_w (by rw [hdp]; exact hnX'dp_w)) ?_
  intro w6 hw6' ⟨v6, f6⟩; rw [hdp] at v6; have h6 := packPost2_fr_step h5 f6 (by decide)
  refine packPost2_spec_seq hw1 hw6'
    (packPost2_aAddMulC hw dvOpNArgs dvOpCkt dvTmp1 6 (by decide) (by decide) hw6'
      ((f6 dvOpCkt (by decide) (by decide)).trans v5) v6 h6h hwP_w) ?_
  intro w7 hw7' ⟨v7, f7⟩; have h7 := packPost2_fr_step h6 f7 (by decide)
  have h7_3 : ∀ s, 32 ≤ s → s ∉ ([dvNewOpPtr, dvOpCkt, dvTmp1, dvOpNArgs] : List ℕ) →
      w7 s = w3 s := fun s hs hn =>
    (f7 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f6 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f5 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
          (f4 s hs (packPost2_ne_of_notMem (by decide) hn))))
  have hA8_7 : w7 dvOpX = numA8 := (h7_3 dvOpX (by decide) (by decide)).trans v3
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_aAddV hw dvOpArgs dvOpNArgs dvOpX (by decide) (by decide) hw7' v7 hA8_7 hov_w) ?_
  intro w8 hw8' ⟨v8, f8⟩; have h8 := packPost2_fr_step h7 f8 (by decide)
  have hV_7 : w7 dvOpCnt = numV :=
    (h7_3 dvOpCnt (by decide) (by decide)).trans ((f3 dvOpCnt (by decide) (by decide)).trans v2)
  refine packPost2_spec_mono le_rfl
    (packPost2_aAddV hw dvNewArgs dvOpArgs dvOpCnt (by decide) (by decide) hw8' v8
      ((f8 dvOpCnt (by decide) (by decide)).trans hV_7) hatl_w) ?_
  intro w9 ⟨v9, f9⟩
  have h9_7 : ∀ s, 32 ≤ s → s ≠ dvOpArgs → s ≠ dvNewArgs → w9 s = w7 s :=
    fun s hs a b => (f9 s hs b).trans (f8 s hs a)
  exact ⟨(h9_7 dvOpPtr (by decide) (by decide) (by decide)).trans
      ((h7_3 dvOpPtr (by decide) (by decide)).trans ((f3 dvOpPtr (by decide) (by decide)).trans
        ((f2 dvOpPtr (by decide) (by decide)).trans v1))),
    (h9_7 dvOpCnt (by decide) (by decide) (by decide)).trans hV_7,
    (h9_7 dvOpX (by decide) (by decide) (by decide)).trans hA8_7,
    (h9_7 dvNewOpPtr (by decide) (by decide) (by decide)).trans
      ((f7 dvNewOpPtr (by decide) (by decide)).trans ((f6 dvNewOpPtr (by decide) (by decide)).trans
        ((f5 dvNewOpPtr (by decide) (by decide)).trans v4))),
    (h9_7 dvOpCkt (by decide) (by decide) (by decide)).trans
      ((f7 dvOpCkt (by decide) (by decide)).trans ((f6 dvOpCkt (by decide) (by decide)).trans v5)),
    (h9_7 dvOpNArgs (by decide) (by decide) (by decide)).trans v7,
    (f9 dvOpArgs (by decide) (by decide)).trans v8, v9,
    packPost2_fr_step h8 f9 (by decide)⟩

lemma packSt9_epi_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX' L'' numV numA8 gP wP ovP atlP : ℕ}
    (hDp_w : lanePackDPrime m < 2 ^ w) (hend_w : atlP + 4 * numA8 < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrNX' : wm dvHidSum = nX') (hrL : wm dvOpPtr = L'') (hrV : wm dvOpCnt = numV)
    (hrA8 : wm dvOpX = numA8) (hrG : wm dvOpCkt = gP) (hrW : wm dvOpNArgs = wP)
    (hrOv : wm dvOpArgs = ovP) (hrAtl : wm dvNewArgs = atlP) :
    packPost2Spec w R A u Dc (packSt9HEpilogue m) 680 wm
      (fun w' =>
        w' dvCurNX = nX' ∧ w' dvCurD = lanePackDPrime m ∧ w' dvCurL = L'' ∧
        w' dvCurNumPos = numV ∧ w' dvCurGraph = gP ∧ w' dvCurWidths = wP ∧
        w' dvWorkA = ovP ∧ w' dvWorkB = atlP ∧ w' dvHeap = atlP + 4 * numA8 ∧
        ∀ x, 32 ≤ x → x ∉ packSt9EpiClobs → w' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hsh : numA8 * 2 ^ 2 + atlP = atlP + 4 * numA8 := by
    rw [show (2 : ℕ) ^ 2 = 4 by rfl]; ring
  have hcost : 60 + (60 + (60 + (60 + (60 + (60 + (60 + (60 + 200))))))) ≤ 680 := by decide
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aV hw dvCurNX dvHidSum (by decide) hwm hrNX') ?_
  intro w1 hw1' ⟨v1, f1⟩
  have h1 : ∀ x, 32 ≤ x → x ∉ packSt9EpiClobs → w1 x = wm x :=
    fun x hx hn => f1 x hx (packPost2_ne_of_notMem (by decide) hn)
  refine packPost2_spec_seq hw1 hw1' (packPost2_aC hw dvCurD (lanePackDPrime m) hw1' hDp_w) ?_
  intro w2 hw2' ⟨v2, f2⟩; have h2 := packPost2_fr_step h1 f2 (by decide)
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aV hw dvCurL dvOpPtr (by decide) hw2'
      ((h2 dvOpPtr (by decide) (by decide)).trans hrL)) ?_
  intro w3 hw3' ⟨v3, f3⟩; have h3 := packPost2_fr_step h2 f3 (by decide)
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aV hw dvCurNumPos dvOpCnt (by decide) hw3'
      ((h3 dvOpCnt (by decide) (by decide)).trans hrV)) ?_
  intro w4 hw4' ⟨v4, f4⟩; have h4 := packPost2_fr_step h3 f4 (by decide)
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aV hw dvCurGraph dvOpCkt (by decide) hw4'
      ((h4 dvOpCkt (by decide) (by decide)).trans hrG)) ?_
  intro w5 hw5' ⟨v5, f5⟩; have h5 := packPost2_fr_step h4 f5 (by decide)
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aV hw dvCurWidths dvOpNArgs (by decide) hw5'
      ((h5 dvOpNArgs (by decide) (by decide)).trans hrW)) ?_
  intro w6 hw6' ⟨v6, f6⟩; have h6 := packPost2_fr_step h5 f6 (by decide)
  refine packPost2_spec_seq hw1 hw6'
    (packPost2_aV hw dvWorkA dvOpArgs (by decide) hw6'
      ((h6 dvOpArgs (by decide) (by decide)).trans hrOv)) ?_
  intro w7 hw7' ⟨v7, f7⟩; have h7 := packPost2_fr_step h6 f7 (by decide)
  refine packPost2_spec_seq hw1 hw7'
    (packPost2_aV hw dvWorkB dvNewArgs (by decide) hw7'
      ((h7 dvNewArgs (by decide) (by decide)).trans hrAtl)) ?_
  intro w8 hw8' ⟨v8, f8⟩; have h8 := packPost2_fr_step h7 f8 (by decide)
  refine packPost2_spec_mono le_rfl
    (packPost2_aShlAdd hw dvHeap dvOpX 2 dvNewArgs (by decide) (by decide) hw8'
      ((h8 dvOpX (by decide) (by decide)).trans hrA8)
      ((h8 dvNewArgs (by decide) (by decide)).trans hrAtl)
      (lt_of_lt_of_le (by decide) hw) (lt_of_eq_of_lt hsh hend_w)) ?_
  intro w9 ⟨v9, f9⟩; rw [hsh] at v9
  have h9_5 : ∀ s, 32 ≤ s → s ∉ ([dvCurWidths, dvWorkA, dvWorkB, dvHeap] : List ℕ) →
      w9 s = w5 s := fun s hs hn =>
    (f9 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f8 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f7 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
          (f6 s hs (packPost2_ne_of_notMem (by decide) hn))))
  exact ⟨(h9_5 dvCurNX (by decide) (by decide)).trans
      ((f5 dvCurNX (by decide) (by decide)).trans ((f4 dvCurNX (by decide) (by decide)).trans
        ((f3 dvCurNX (by decide) (by decide)).trans ((f2 dvCurNX (by decide) (by decide)).trans
          v1)))),
    (h9_5 dvCurD (by decide) (by decide)).trans ((f5 dvCurD (by decide) (by decide)).trans
      ((f4 dvCurD (by decide) (by decide)).trans ((f3 dvCurD (by decide) (by decide)).trans v2))),
    (h9_5 dvCurL (by decide) (by decide)).trans
      ((f5 dvCurL (by decide) (by decide)).trans ((f4 dvCurL (by decide) (by decide)).trans v3)),
    (h9_5 dvCurNumPos (by decide) (by decide)).trans
      ((f5 dvCurNumPos (by decide) (by decide)).trans v4),
    (h9_5 dvCurGraph (by decide) (by decide)).trans v5,
    (f9 dvCurWidths (by decide) (by decide)).trans ((f8 dvCurWidths (by decide) (by decide)).trans
      ((f7 dvCurWidths (by decide) (by decide)).trans v6)),
    (f9 dvWorkA (by decide) (by decide)).trans ((f8 dvWorkA (by decide) (by decide)).trans v7),
    (f9 dvWorkB (by decide) (by decide)).trans v8, v9,
    packPost2_fr_step h8 f9 (by decide)⟩

lemma packSt9_zero_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m L'' hp0 : ℕ) (hDp_w : lanePackDPrime m < 2 ^ w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrL : wm dvCurL = lanePackBits m + L'') (hrHp : wm dvHeap = hp0) :
    packPost2Spec w R A u Dc
      (mSeqList
        [ hAssign dvCurNX (eC 0),
          hAssign dvCurD (eC (lanePackDPrime m)),
          hAssign dvCurL (eSub (eV dvCurL) (eC (lanePackBits m))),
          hAssign dvCurNumPos (eC 0),
          hAssign dvCurGraph (eV dvHeap),
          hAssign dvCurWidths (eV dvHeap),
          hAssign dvWorkA (eV dvHeap),
          hAssign dvWorkB (eV dvHeap) ]) 570 wm
      (fun w' =>
        w' dvCurNX = 0 ∧ w' dvCurD = lanePackDPrime m ∧ w' dvCurL = L'' ∧
        w' dvCurNumPos = 0 ∧ w' dvCurGraph = hp0 ∧ w' dvCurWidths = hp0 ∧
        w' dvWorkA = hp0 ∧ w' dvWorkB = hp0 ∧ w' dvHeap = hp0 ∧
        ∀ x, 32 ≤ x → x ∉ packSt9EpiClobs → w' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hcost : 60 + (60 + (150 + (60 + (60 + (60 + (60 + 60)))))) ≤ 570 := by decide
  refine packPost2_spec_seq_le hw1 hcost hwm (packPost2_aC hw dvCurNX 0 hwm (Nat.two_pow_pos w)) ?_
  intro w1 hw1' ⟨v1, f1⟩
  have h1 : ∀ x, 32 ≤ x → x ∉ packSt9EpiClobs → w1 x = wm x :=
    fun x hx hn => f1 x hx (packPost2_ne_of_notMem (by decide) hn)
  refine packPost2_spec_seq hw1 hw1' (packPost2_aC hw dvCurD (lanePackDPrime m) hw1' hDp_w) ?_
  intro w2 hw2' ⟨v2, f2⟩; have h2 := packPost2_fr_step h1 f2 (by decide)
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aSubC hw dvCurL dvCurL (lanePackBits m) (by decide) hw2'
      ((f2 dvCurL (by decide) (by decide)).trans ((f1 dvCurL (by decide) (by decide)).trans hrL))
      (Nat.le_add_right _ _)) ?_
  intro w3 hw3' ⟨v3, f3⟩; rw [Nat.add_sub_cancel_left] at v3
  have h3 := packPost2_fr_step h2 f3 (by decide)
  refine packPost2_spec_seq hw1 hw3' (packPost2_aC hw dvCurNumPos 0 hw3' (Nat.two_pow_pos w)) ?_
  intro w4 hw4' ⟨v4, f4⟩; have h4 := packPost2_fr_step h3 f4 (by decide)
  have hhp4 : w4 dvHeap = hp0 :=
    (f4 dvHeap (by decide) (by decide)).trans ((f3 dvHeap (by decide) (by decide)).trans
      ((f2 dvHeap (by decide) (by decide)).trans ((f1 dvHeap (by decide) (by decide)).trans hrHp)))
  refine packPost2_spec_seq hw1 hw4' (packPost2_aV hw dvCurGraph dvHeap (by decide) hw4' hhp4) ?_
  intro w5 hw5' ⟨v5, f5⟩; have h5 := packPost2_fr_step h4 f5 (by decide)
  have hhp5 : w5 dvHeap = hp0 := (f5 dvHeap (by decide) (by decide)).trans hhp4
  refine packPost2_spec_seq hw1 hw5' (packPost2_aV hw dvCurWidths dvHeap (by decide) hw5' hhp5) ?_
  intro w6 hw6' ⟨v6, f6⟩; have h6 := packPost2_fr_step h5 f6 (by decide)
  have hhp6 : w6 dvHeap = hp0 := (f6 dvHeap (by decide) (by decide)).trans hhp5
  refine packPost2_spec_seq hw1 hw6' (packPost2_aV hw dvWorkA dvHeap (by decide) hw6' hhp6) ?_
  intro w7 hw7' ⟨v7, f7⟩; have h7 := packPost2_fr_step h6 f7 (by decide)
  have hhp7 : w7 dvHeap = hp0 := (f7 dvHeap (by decide) (by decide)).trans hhp6
  refine packPost2_spec_mono le_rfl (packPost2_aV hw dvWorkB dvHeap (by decide) hw7' hhp7) ?_
  intro w8 ⟨v8, f8⟩
  have h8_4 : ∀ s, 32 ≤ s → s ∉ ([dvCurGraph, dvCurWidths, dvWorkA, dvWorkB] : List ℕ) →
      w8 s = w4 s := fun s hs hn =>
    (f8 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f7 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f6 s hs (packPost2_ne_of_notMem (by decide) hn)).trans
          (f5 s hs (packPost2_ne_of_notMem (by decide) hn))))
  exact ⟨(h8_4 dvCurNX (by decide) (by decide)).trans ((f4 dvCurNX (by decide) (by decide)).trans
      ((f3 dvCurNX (by decide) (by decide)).trans ((f2 dvCurNX (by decide) (by decide)).trans v1))),
    (h8_4 dvCurD (by decide) (by decide)).trans
      ((f4 dvCurD (by decide) (by decide)).trans ((f3 dvCurD (by decide) (by decide)).trans v2)),
    (h8_4 dvCurL (by decide) (by decide)).trans ((f4 dvCurL (by decide) (by decide)).trans v3),
    (h8_4 dvCurNumPos (by decide) (by decide)).trans v4,
    (f8 dvCurGraph (by decide) (by decide)).trans ((f7 dvCurGraph (by decide) (by decide)).trans
      ((f6 dvCurGraph (by decide) (by decide)).trans v5)),
    (f8 dvCurWidths (by decide) (by decide)).trans
      ((f7 dvCurWidths (by decide) (by decide)).trans v6),
    (f8 dvWorkA (by decide) (by decide)).trans v7, v8,
    (f8 dvHeap (by decide) (by decide)).trans hhp7,
    packPost2_fr_step h7 f8 (by decide)⟩

end PackPost2St9Defs

end Superlinear.CompressionBridge
