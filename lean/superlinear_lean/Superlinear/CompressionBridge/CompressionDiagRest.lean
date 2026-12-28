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

public import Superlinear.CompressionBridge.CompressionDiagRestPre
public import Superlinear.CompressionBridge.CompressionDiagRestParams
public import Superlinear.CompressionBridge.CompressionDiagMerge

/-!
# Compression-to-Diag RAM (Random-Access Machine) Driver for `canonRest`

Composes `hRunCanonRestPre` (Moves 1-2: `hBuildTie`, `hBuildRestPlan`, `hBuildSubst`) with
Moves 3-5 (`hBuildRestMergeParams` + `hBuildMerge`, `hBuildRestPadParams` + `hBuildPadZero`,
`hBuildRestToLaneParams` + `hBuildToLane`) into `hRunCanonRest`, executing
`canonRestCompilePtw` at `libEq = 2` (both accepting `evalMemStmt` and rejecting `evalRStmt`).

As in `CompressionDiagRaise`, Moves 3-5 load `dvWorkD := eC (min hpLo 300)` (equal to `300`
whenever `300 ≤ hpLo`) because `evalMemStmt_hBuild{Subst,Merge,PadZero}` export
`300 ≤ wm' dvCurOpsPtr`, and `hpLo ≤ wm' dvCurGraph` is restored in the final `SymGraphMem`
from `hBuildRestToLaneParams`'s `wm' dvCurGraph = hp4 ≥ hpLo`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Program, clobbers, and closed-form constants -/

def hRunCanonRestSt3 (hpLo : ℕ) : MemStmt :=
  mSeqList [hBuildRestMergeParams, hAssign dvWorkD (eC (min hpLo 300)), hBuildMerge]

def hRunCanonRestSt4 (EB : ExplicitLaneSymBlockParams) (hpLo : ℕ) : MemStmt :=
  mSeqList [hBuildRestPadParams EB, hAssign dvWorkD (eC (min hpLo 300)), hBuildPadZero]

def hRunCanonRestSt5 (EB : ExplicitLaneSymBlockParams) (hpLo : ℕ) : MemStmt :=
  mSeqList [hBuildRestToLaneParams EB, hAssign dvWorkD (eC (min hpLo 300)), hBuildToLane]

def hRunCanonRestPost (EB : ExplicitLaneSymBlockParams) (hpLo : ℕ) : MemStmt :=
  mSeqList [hRunCanonRestSt3 hpLo, hRunCanonRestSt4 EB hpLo, hRunCanonRestSt5 EB hpLo]

/-- Full RAM (Random-Access Machine) driver executing `canonRestCompilePtw` at `libEq = 2`. -/
noncomputable def hRunCanonRest (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxArgs hpLo : ℕ) : MemStmt :=
  .seq (hRunCanonRestPre EB bBitsS bBitsE maxArgs) (hRunCanonRestPost EB hpLo)

def runCanonRestSt3Clobs : List ℕ :=
  restMergeParamsClobs ++ [dvWorkD] ++ buildMergeClobs

def runCanonRestSt4Clobs : List ℕ :=
  restPadParamsClobs ++ [dvWorkD] ++ buildPadZeroClobs

def runCanonRestSt5Clobs : List ℕ :=
  restToLaneParamsClobs ++ [dvWorkD] ++ buildToLaneClobs

def runCanonRestPostClobs : List ℕ :=
  runCanonRestSt3Clobs ++ runCanonRestSt4Clobs ++ runCanonRestSt5Clobs

def runCanonRestClobs : List ℕ :=
  runCanonRestPreClobs ++ runCanonRestPostClobs

/-- Outer-loop persistent slots preserved by `hRunCanonRest` (matches `wiringKeepSlots`). -/
def runCanonRestKeepList : List ℕ :=
  [46, 164, 265, 52, 53, 202, 203, 201, 276, 205, 73, 74]

def runCanonRestSt3HeapConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  let O := canonRestOpos EB.kD EB.ED.Csym
  113 + 12 * (1 + 10 * D) + (7 + 2 * maxArgs) * (O + 1)

def runCanonRestSt4HeapConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  let O := canonRestOpos EB.kD EB.ED.Csym
  1249 + 6 * (1 + 10 * D) + (7 + 2 * maxArgs) * (O + 1)

def runCanonRestSt5HeapConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  let O := canonRestOpos EB.kD EB.ED.Csym
  1828 + 4 * D + (7 + 2 * maxArgs) * (O + 1)

noncomputable def runCanonRestHeapConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  runCanonRestPreHeapConst EB maxArgs +
    (runCanonRestSt3HeapConst EB maxArgs +
      (runCanonRestSt4HeapConst EB maxArgs + runCanonRestSt5HeapConst EB maxArgs))

def runCanonRestSt3CostConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  let deg2 := 1 + 10 * D
  let O := canonRestOpos EB.kD EB.ED.Csym
  1700 + costBdMergeConst 1 deg2 deg2 maxArgs * (22 + O)

noncomputable def runCanonRestSt4CostConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  let deg2 := 1 + 10 * D
  let padM := (refRestData EB.kD (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg).padM
  let O := canonRestOpos EB.kD EB.ED.Csym
  229900 + 2200 * padM + costBdPadZeroConst deg2 (63 * D) maxArgs * (67 + O)

def runCanonRestSt5CostConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  let O := canonRestOpos EB.kD EB.ED.Csym
  677500 + 4000 * D + costBdToLaneConst 64 64 maxArgs * (68 + O)

noncomputable def runCanonRestCostConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  runCanonRestPreCostConst EB maxArgs +
    (runCanonRestSt3CostConst EB maxArgs +
      (runCanonRestSt4CostConst EB maxArgs + runCanonRestSt5CostConst EB maxArgs))

noncomputable def runCanonRestHeapSz (EB : ExplicitLaneSymBlockParams)
    (numPos sumOps maxArgs : ℕ) : ℕ :=
  runCanonRestHeapConst EB maxArgs * (numPos + sumOps + 1)

noncomputable def runCanonRestCost (EB : ExplicitLaneSymBlockParams)
    (numPos sumOps maxArgs w : ℕ) : ℕ :=
  runCanonRestCostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2

/-! ### Syntactic and instruction-count lemmas -/

private lemma rst_mSeq3_slt {bd : ℕ} {s1 s2 s3 : MemStmt}
    (h1 : s1.AllSlotsLt bd) (h2 : s2.AllSlotsLt bd) (h3 : s3.AllSlotsLt bd) :
    (mSeqList [s1, s2, s3]).AllSlotsLt bd := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

private lemma rst_mSeq3_mc {Bnd : ℕ} {s1 s2 s3 : MemStmt} (h0 : 0 < Bnd)
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) (h3 : s3.maxConst < Bnd) :
    (mSeqList [s1, s2, s3]).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ h0 fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

lemma hRunCanonRest_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (bBitsS bBitsE maxArgs hpLo : ℕ) :
    (hRunCanonRest EB bBitsS bBitsE maxArgs hpLo).AllSlotsLt (2 ^ w) := by
  have h294 : 294 ≤ 2 ^ w := Nat.le_trans (by decide) h300
  have hwd : (hAssign dvWorkD (eC (min hpLo 300))).AllSlotsLt (2 ^ w) :=
    hAssign_allSlotsLt w dvWorkD _
      (Nat.lt_of_lt_of_le (by decide : dvWorkD < 300) h300) h32
      (by simp [HExpr.depth]) trivial
  refine ⟨hRunCanonRestPre_allSlotsLt w h32 h300 EB bBitsS bBitsE maxArgs, ?_⟩
  exact rst_mSeq3_slt
    (rst_mSeq3_slt (hBuildRestMergeParams_allSlotsLt w h32 h300) hwd
      (hBuildMerge_allSlotsLt w h32 h294))
    (rst_mSeq3_slt (hBuildRestPadParams_allSlotsLt EB w h32 h300) hwd
      (hBuildPadZero_allSlotsLt w h32 h294))
    (rst_mSeq3_slt (hBuildRestToLaneParams_allSlotsLt EB w h32 h300) hwd
      (hBuildToLane_allSlotsLt w h32 h294))

lemma hRunCanonRest_maxConst {Bnd : ℕ} (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxArgs hpLo : ℕ)
    (h64 : 64 < Bnd)
    (hs1 : s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P < Bnd)
    (hdeg : 1 + 10 * 2 ^ EB.kD < Bnd)
    (hbS : bBitsS < Bnd) (hbE : bBitsE < Bnd) (hmA : maxArgs < Bnd) (hhpLo : hpLo < Bnd) :
    (hRunCanonRest EB bBitsS bBitsE maxArgs hpLo).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h8 : 8 ≤ Bnd := by omega
  have hkD : EB.kD < Bnd := by
    have : EB.kD < 2 ^ EB.kD := Nat.lt_two_pow_self; omega
  have hwd : (hAssign dvWorkD (eC (min hpLo 300))).maxConst < Bnd := by
    rw [hAssign_maxConst]; exact Nat.lt_of_le_of_lt (Nat.min_le_left hpLo 300) hhpLo
  dsimp only [hRunCanonRest, MemStmt.maxConst]
  refine max_lt
    (hRunCanonRestPre_maxConst EB bBitsS bBitsE maxArgs (by omega) hs1 hdeg hbS hbE hmA) ?_
  exact rst_mSeq3_mc h0
    (rst_mSeq3_mc h0 (hBuildRestMergeParams_maxConst (by omega)) hwd (hBuildMerge_maxConst h8))
    (rst_mSeq3_mc h0 (hBuildRestPadParams_maxConst EB h64 hkD) hwd (hBuildPadZero_maxConst h8))
    (rst_mSeq3_mc h0 (hBuildRestToLaneParams_maxConst EB h64 hkD) hwd (hBuildToLane_maxConst h8))

private lemma rst_mSeq3_wd_ic (s1 s3 : MemStmt) (a b : ℕ) :
    (compileMemStmt 0 (mSeqList [s1, hAssign dvWorkD (eC a), s3])).instrCount =
      (compileMemStmt 0 (mSeqList [s1, hAssign dvWorkD (eC b), s3])).instrCount := by
  rw [wiring_mSeqList_instrCount, wiring_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [wiring_hAssign_const_instrCount 0 dvWorkD a b]

private lemma rst_mSeq3_ic {a1 a2 a3 b1 b2 b3 : MemStmt}
    (h1 : (compileMemStmt 0 a1).instrCount = (compileMemStmt 0 b1).instrCount)
    (h2 : (compileMemStmt 0 a2).instrCount = (compileMemStmt 0 b2).instrCount)
    (h3 : (compileMemStmt 0 a3).instrCount = (compileMemStmt 0 b3).instrCount) :
    (compileMemStmt 0 (mSeqList [a1, a2, a3])).instrCount =
      (compileMemStmt 0 (mSeqList [b1, b2, b3])).instrCount := by
  rw [wiring_mSeqList_instrCount, wiring_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2, h3]

private lemma rst_seq_ic {a1 a2 b1 b2 : MemStmt}
    (h1 : (compileMemStmt 0 a1).instrCount = (compileMemStmt 0 b1).instrCount)
    (h2 : (compileMemStmt 0 a2).instrCount = (compileMemStmt 0 b2).instrCount) :
    (compileMemStmt 0 (.seq a1 a2)).instrCount =
      (compileMemStmt 0 (.seq b1 b2)).instrCount := by
  dsimp only [compileMemStmt, RStmt.instrCount]; rw [h1, h2]

lemma hRunCanonRest_instrCount (w : ℕ) (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxArgs hpLo : ℕ) :
    (compileMemStmt w (hRunCanonRest EB bBitsS bBitsE maxArgs hpLo)).instrCount =
      (compileMemStmt 0 (hRunCanonRest EB 0 0 0 0)).instrCount := by
  rw [wiring_compileMemStmt_instrCount_w w 0]
  exact rst_seq_ic (hRunCanonRestPre_instrCount 0 EB bBitsS bBitsE maxArgs)
    (rst_mSeq3_ic (rst_mSeq3_wd_ic _ _ _ _) (rst_mSeq3_wd_ic _ _ _ _) (rst_mSeq3_wd_ic _ _ _ _))

/-! ### Clobber safety and micro-helpers -/

private def rstMidKeep : List ℕ := runCanonRestPreKeepList ++ [dvChoicePtr, dvNextFg]
private def rstEndKeep : List ℕ := runCanonRestKeepList ++ [dvChoicePtr]

private lemma rst_st3_clobs_all :
    runCanonRestSt3Clobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ rstMidKeep)) = true := by decide

private lemma rst_st4_clobs_all :
    runCanonRestSt4Clobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ rstMidKeep)) = true := by decide

private lemma rst_st5_clobs_all :
    runCanonRestSt5Clobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ rstEndKeep)) = true := by decide

private lemma rst_btl_keep_graph : dvCurGraph ∉ buildToLaneClobs := by decide
private lemma rst_rtl_keep_fg : dvCurFg ∉ restToLaneParamsClobs := by decide
private lemma rst_rtl_keep_ops : dvCurOpsPtr ∉ restToLaneParamsClobs := by decide

private lemma rst_st3_ok : ∀ x ∈ runCanonRestSt3Clobs, 32 ≤ x ∧ x < 300 ∧ x ∉ rstMidKeep := by
  intro x hx
  have h := List.all_eq_true.mp rst_st3_clobs_all x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma rst_st4_ok : ∀ x ∈ runCanonRestSt4Clobs, 32 ≤ x ∧ x < 300 ∧ x ∉ rstMidKeep := by
  intro x hx
  have h := List.all_eq_true.mp rst_st4_clobs_all x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma rst_st5_ok : ∀ x ∈ runCanonRestSt5Clobs, 32 ≤ x ∧ x < 300 ∧ x ∉ rstEndKeep := by
  intro x hx
  have h := List.all_eq_true.mp rst_st5_clobs_all x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma rst_keep_sub_pre : ∀ x ∈ runCanonRestKeepList, x ∈ runCanonRestPreKeepList := by
  decide

private lemma rst_keep_sub_mid : ∀ x ∈ runCanonRestKeepList, x ∈ rstMidKeep := by decide
private lemma rst_keep_sub_end : ∀ x ∈ runCanonRestKeepList, x ∈ rstEndKeep := by decide

lemma runCanonRestClobs_ok :
    ∀ x ∈ runCanonRestClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ runCanonRestKeepList := by
  intro x hx
  rcases List.mem_append.mp hx with hpre | hpost
  · obtain ⟨a, b, c⟩ := runCanonRestPreClobs_ok x hpre
    exact ⟨a, b, fun hk => c (rst_keep_sub_pre x hk)⟩
  · rcases List.mem_append.mp hpost with h34 | h5
    · rcases List.mem_append.mp h34 with h3 | h4
      · obtain ⟨a, b, c⟩ := rst_st3_ok x h3
        exact ⟨a, b, fun hk => c (rst_keep_sub_mid x hk)⟩
      · obtain ⟨a, b, c⟩ := rst_st4_ok x h4
        exact ⟨a, b, fun hk => c (rst_keep_sub_mid x hk)⟩
    · obtain ⟨a, b, c⟩ := rst_st5_ok x h5
      exact ⟨a, b, fun hk => c (rst_keep_sub_end x hk)⟩

private lemma rst_notMem_ge300 {xs : List ℕ} {x : ℕ}
    (hxs : ∀ y ∈ xs, y < 300) (hx : 300 ≤ x) : x ∉ xs :=
  fun hm => Nat.not_lt_of_ge hx (hxs x hm)

private lemma rst_rg_widen {x a1 a2 b1 b2 : ℕ} (h : x < a1 ∨ b2 ≤ x)
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) : x < a2 ∨ b1 ≤ x :=
  h.imp (fun h1 => Nat.lt_of_lt_of_le h1 ha) (fun h2 => Nat.le_trans hb h2)

private lemma rst_rem_step {rem rem1 c1 c2 cTot : ℕ}
    (hsum : c1 + c2 ≤ cTot) (hrem : cTot ≤ rem) (hr1 : rem - c1 ≤ rem1) : c2 ≤ rem1 := by omega

private lemma rst_rem_fin3 {rem r1 r2 r3 c1 c2 c3 cTot : ℕ}
    (hsum : c1 + c2 + c3 ≤ cTot) (h1 : rem - c1 ≤ r1) (h2 : r1 - c2 ≤ r2)
    (h3 : r2 - c3 ≤ r3) : rem - cTot ≤ r3 := by omega

private lemma rst_rem_fin4 {rem r1 r2 r3 r4 c1 c2 c3 c4 cTot : ℕ}
    (hsum : c1 + (c2 + (c3 + c4)) ≤ cTot) (h1 : rem - c1 ≤ r1) (h2 : r1 - c2 ≤ r2)
    (h3 : r2 - c3 ≤ r3) (h4 : r3 - c4 ≤ r4) : rem - cTot ≤ r4 := by omega

private lemma rst_w_le_sq (c w : ℕ) : c * (w + 1) ≤ c * (w + 1) ^ 2 := by
  rw [sq, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)

private lemma rst_half_lt {w x : ℕ} (hx : x < 2 ^ (w - 1)) : x < 2 ^ w :=
  Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1))

private lemma rst_300_lt {w : ℕ} (hw : 9 ≤ w) : 300 < 2 ^ w :=
  Nat.lt_of_lt_of_le (by decide : 300 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma rst_64_half {w : ℕ} (hw : 9 ≤ w) : 64 < 2 ^ (w - 1) :=
  Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma rst_ob_le {O np sOps : ℕ} :
    O * np + sOps ≤ (O + 1) * (np + sOps + 1) := by
  have h1 : O * np ≤ O * (np + sOps + 1) := Nat.mul_le_mul_left O (by omega)
  have h2 : sOps ≤ np + sOps + 1 := by omega
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

private lemma rst_sum_const_le {n K : ℕ} (f : Fin n → ℕ) (hf : ∀ k, f k ≤ K) :
    ∑ k : Fin n, f k ≤ n * K :=
  (Finset.sum_le_sum fun k _ => hf k).trans_eq (by simp)

private lemma rst_atl_frame {wm1 wm2 : ℕ → ℕ} {cf' : CanonCfg} {α : Type} {numA p : ℕ}
    (cA : Fin numA ≃ α) (eArc : α ≃ cf'.G.Arc) (hp : 300 ≤ p)
    (hmem : ∀ x, 300 ≤ x → wm2 x = wm1 x)
    (h : ∀ e : Fin numA, let f := eArc (cA e)
      wm1 (p + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
      wm1 (p + 4 * e.val + 1) = f.1.2.val ∧
      wm1 (p + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
      wm1 (p + 4 * e.val + 3) = (cf'.G.inSlot f.1).val) :
    ∀ e : Fin numA, let f := eArc (cA e)
      wm2 (p + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
      wm2 (p + 4 * e.val + 1) = f.1.2.val ∧
      wm2 (p + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
      wm2 (p + 4 * e.val + 3) = (cf'.G.inSlot f.1).val := fun e => by
  obtain ⟨a, b, c, d⟩ := h e
  exact ⟨(hmem _ (by omega)).trans a, (hmem _ (by omega)).trans b,
    (hmem _ (by omega)).trans c, (hmem _ (by omega)).trans d⟩

private lemma rst_zlist_frame {wm1 wm2 : ℕ → ℕ} {α : Type} {numV numZ hdr hp : ℕ}
    (ptrs : Fin numV → ℕ) (len : Fin numV → ℕ) (val : (k : Fin numV) → Fin (len k) → ℕ)
    (hhdr : 300 ≤ hdr) (hmem : ∀ x, 300 ≤ x → wm2 x = wm1 x)
    (hH : ∀ k : Fin numV, wm1 (hdr + 2 * k.val) = ptrs k ∧ wm1 (hdr + 2 * k.val + 1) = len k)
    (hL : ∀ k : Fin numV, 0 < len k → 300 ≤ ptrs k ∧ ptrs k + len k ≤ hp ∧
      ∀ j : Fin (len k), wm1 (ptrs k + j.val) = val k j) (_ : α → ℕ := fun _ => numZ) :
    (∀ k : Fin numV, wm2 (hdr + 2 * k.val) = ptrs k ∧ wm2 (hdr + 2 * k.val + 1) = len k) ∧
    (∀ k : Fin numV, 0 < len k → 300 ≤ ptrs k ∧ ptrs k + len k ≤ hp ∧
      ∀ j : Fin (len k), wm2 (ptrs k + j.val) = val k j) :=
  ⟨fun k => ⟨(hmem _ (by omega)).trans (hH k).1, (hmem _ (by omega)).trans (hH k).2⟩,
   fun k hk => by
     obtain ⟨a, b, c⟩ := hL k hk
     exact ⟨a, b, fun j => (hmem _ (by omega)).trans (c j)⟩⟩

private lemma rst_pc_left {w pc : ℕ} {s1 s2 : MemStmt}
    (hpc : pc + 5 * (compileMemStmt w (.seq s1 s2)).instrCount < 2 ^ w) :
    pc + 5 * (compileMemStmt w s1).instrCount < 2 ^ w := by
  dsimp only [compileMemStmt, RStmt.instrCount] at hpc; omega

private lemma rst_lin_w {a b : ℕ} (h : a ≤ b) (w : ℕ) : a * w + b ≤ b * (w + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right w h) b

private lemma rst_add5_le {a b c d e t : ℕ} (h : b + (c + d + e) ≤ t) :
    a + b + c + d + e ≤ a + t := by omega

private lemma rst_add6_le {a b c d e f t : ℕ} (h : b + (c + d + e + f) ≤ t) :
    a + b + c + d + e + f ≤ a + t := by omega

private lemma rst_add3_assoc_le {a b c d t : ℕ} (h1 : a ≤ b) (h2 : b + (c + d) ≤ t) :
    a + c + d ≤ t := by omega

/-! ### Closed-form heap and cost arithmetic for Moves 3-5 -/

private lemma rst_st3_heap_arith {numV numA2 numA3 deg2 aK O np sOps sD3 sD2 sW : ℕ}
    (hV : numV ≤ np) (hA2 : numA2 ≤ 9 * numV) (hA3 : numA3 ≤ numA2)
    (hD3 : sD3 ≤ numV * (2 * deg2)) (hD2 : sD2 ≤ numV * (3 + 6 * deg2))
    (hW : sW ≤ aK * (O * np + sOps)) :
    3 * numV + ((numA2 + 3 * numA3 + 5 * numV + sD3) +
      (4 + 5 * numV + 3 * numA3 + numV + 2 * numA3 + 2 * sD3) +
      (7 * numV + sD2) + (4 * numV + sW)) ≤
      (113 + 12 * deg2 + aK * (O + 1)) * (np + sOps + 1) := by
  let S := np + sOps + 1
  have hVS : numV ≤ S := by dsimp only [S]; omega
  have b0 : 3 * numV + numA2 + 8 * numA3 + 22 * numV + 4 + 3 * numV ≤ 113 * S := by
    dsimp only [S]; omega
  have b1 : 3 * sD3 + sD2 ≤ 3 * numV + 12 * deg2 * S := by
    have h1 : 12 * deg2 * numV ≤ 12 * deg2 * S := Nat.mul_le_mul_left _ hVS
    calc 3 * sD3 + sD2 ≤ 3 * (numV * (2 * deg2)) + numV * (3 + 6 * deg2) :=
          Nat.add_le_add (Nat.mul_le_mul_left 3 hD3) hD2
      _ = 3 * numV + 12 * deg2 * numV := by ring
      _ ≤ 3 * numV + 12 * deg2 * S := Nat.add_le_add_left h1 _
  have b2 : sW ≤ aK * (O + 1) * S :=
    (hW.trans (Nat.mul_le_mul_left aK rst_ob_le)).trans_eq (by ring)
  calc 3 * numV + ((numA2 + 3 * numA3 + 5 * numV + sD3) +
        (4 + 5 * numV + 3 * numA3 + numV + 2 * numA3 + 2 * sD3) +
        (7 * numV + sD2) + (4 * numV + sW))
      = (3 * numV + numA2 + 8 * numA3 + 22 * numV + 4) + (3 * sD3 + sD2) + sW := by ring
    _ ≤ (3 * numV + numA2 + 8 * numA3 + 22 * numV + 4) + (3 * numV + 12 * deg2 * S) +
          aK * (O + 1) * S := Nat.add_le_add (Nat.add_le_add_left b1 _) b2
    _ = (3 * numV + numA2 + 8 * numA3 + 22 * numV + 4 + 3 * numV) +
          12 * deg2 * S + aK * (O + 1) * S := by ring
    _ ≤ 113 * S + 12 * deg2 * S + aK * (O + 1) * S :=
        Nat.add_le_add_right (Nat.add_le_add_right b0 _) _
    _ = _ := by ring

private lemma rst_st3_cost_arith {numV numA2 numA3 deg2 O np sOps sOps3 maxArgs w : ℕ}
    (hV : numV ≤ np) (hA2 : numA2 ≤ 9 * numV) (hA3 : numA3 ≤ numA2)
    (hO3 : sOps3 ≤ O * np + sOps) :
    restMergeParamsCost numV w + 100 +
      buildMergeCost numA2 numA3 numV 1 deg2 deg2 numV sOps3 maxArgs w ≤
      (1700 + costBdMergeConst 1 deg2 deg2 maxArgs * (22 + O)) *
        (np + sOps + 1) * (w + 1) ^ 2 := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hVS : numV ≤ S := by dsimp only [S]; omega
  have h1 : restMergeParamsCost numV w + 100 ≤ 1700 * S * (w + 1) := by
    dsimp only [restMergeParamsCost]
    have a : 100 * w + 800 ≤ 800 * (w + 1) := by omega
    have b : 100 * w + 900 ≤ 900 * (w + 1) := by omega
    calc 100 * w + 700 + numV * (100 * w + 900) + 100
        = (100 * w + 800) + numV * (100 * w + 900) := by ring
      _ ≤ 800 * (w + 1) * S + S * (900 * (w + 1)) :=
          Nat.add_le_add (a.trans (Nat.le_mul_of_pos_right _ hS1)) (Nat.mul_le_mul hVS b)
      _ = 1700 * S * (w + 1) := by ring
  have hsz : numA2 + numA3 + numV + numV + sOps3 + 1 ≤ (22 + O) * S := by
    have a : numA2 + numA3 + numV + numV + 1 ≤ 21 * S := by dsimp only [S]; omega
    have b : sOps3 ≤ (O + 1) * S := hO3.trans rst_ob_le
    calc numA2 + numA3 + numV + numV + sOps3 + 1
        = (numA2 + numA3 + numV + numV + 1) + sOps3 := by ring
      _ ≤ 21 * S + (O + 1) * S := Nat.add_le_add a b
      _ = (22 + O) * S := by ring
  have h2 : buildMergeCost numA2 numA3 numV 1 deg2 deg2 numV sOps3 maxArgs w ≤
      costBdMergeConst 1 deg2 deg2 maxArgs * (22 + O) * S * (w + 1) :=
    (costBd_buildMergeCost_le _ _ _ _ _ _ _ _ _ _).trans
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hsz).trans_eq (by ring)))
  exact ((Nat.add_le_add h1 h2).trans_eq (by ring)).trans (rst_w_le_sq _ w)

private lemma rst_st4_heap_arith {numV numA3 numZ deg2 aK O np sOps sD3 sW : ℕ}
    (hV : numV ≤ np) (hA4 : numA3 + numZ = numV * 64)
    (hD3 : sD3 ≤ numV * (6 * deg2 + 3)) (hW : sW ≤ aK * (O * np + sOps)) :
    restPadParamsHeapSz numV numZ +
      ((11 * numV + 14 * (numA3 + numZ) + 4) + (7 * numV + sD3) + (4 * numV + sW)) ≤
      (1249 + 6 * deg2 + aK * (O + 1)) * (np + sOps + 1) := by
  dsimp only [restPadParamsHeapSz]
  let S := np + sOps + 1
  have hVS : numV ≤ S := by dsimp only [S]; omega
  have b0 : 132 * numV + 3 * numZ + 11 * numV + 14 * (numA3 + numZ) + 4 +
      7 * numV + 3 * numV + 4 * numV ≤ 1249 * S := by dsimp only [S]; omega
  have b1 : sD3 ≤ 3 * numV + 6 * deg2 * S := by
    have h1 : 6 * deg2 * numV ≤ 6 * deg2 * S := Nat.mul_le_mul_left _ hVS
    exact (hD3.trans_eq (by ring)).trans (Nat.add_le_add_left h1 _)
  have b2 : sW ≤ aK * (O + 1) * S :=
    (hW.trans (Nat.mul_le_mul_left aK rst_ob_le)).trans_eq (by ring)
  calc 132 * numV + 3 * numZ +
        ((11 * numV + 14 * (numA3 + numZ) + 4) + (7 * numV + sD3) + (4 * numV + sW))
      = (132 * numV + 3 * numZ + 11 * numV + 14 * (numA3 + numZ) + 4 + 7 * numV + 4 * numV) +
          sD3 + sW := by ring
    _ ≤ (132 * numV + 3 * numZ + 11 * numV + 14 * (numA3 + numZ) + 4 + 7 * numV + 4 * numV) +
          (3 * numV + 6 * deg2 * S) + aK * (O + 1) * S :=
        Nat.add_le_add (Nat.add_le_add_left b1 _) b2
    _ = (132 * numV + 3 * numZ + 11 * numV + 14 * (numA3 + numZ) + 4 +
          7 * numV + 3 * numV + 4 * numV) + 6 * deg2 * S + aK * (O + 1) * S := by ring
    _ ≤ 1249 * S + 6 * deg2 * S + aK * (O + 1) * S :=
        Nat.add_le_add_right (Nat.add_le_add_right b0 _) _
    _ = _ := by ring

private lemma rst_st4_cost_arith {numV numA3 numZ padM deg2 degZ O np sOps sOps4 maxArgs w : ℕ}
    (hV : numV ≤ np) (hA4 : numA3 + numZ = numV * 64) (hO4 : sOps4 ≤ O * np + sOps) :
    restPadParamsCost numV numZ padM w + 100 +
      buildPadZeroCost numV numA3 numZ deg2 degZ sOps4 maxArgs w ≤
      (229900 + 2200 * padM + costBdPadZeroConst deg2 degZ maxArgs * (67 + O)) *
        (np + sOps + 1) * (w + 1) ^ 2 := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hVS : numV ≤ S := by dsimp only [S]; omega
  have hZS : numZ ≤ 64 * S := by dsimp only [S]; omega
  have h1 : restPadParamsCost numV numZ padM w + 100 ≤
      (229900 + 2200 * padM) * S * (w + 1) := by
    dsimp only [restPadParamsCost]
    have a : 700 * w + 3100 ≤ 3100 * (w + 1) := by omega
    have b : 900 * w + 3500 ≤ 3500 * (w + 1) := by omega
    have c : 800 * w + 2800 ≤ 2800 * (w + 1) := by omega
    have d : 150 * w + 2200 ≤ 2200 * (w + 1) := by omega
    have hv : 800 * w + 2800 + padM * (150 * w + 2200) ≤ (2800 + 2200 * padM) * (w + 1) :=
      (Nat.add_le_add c (Nat.mul_le_mul_left padM d)).trans_eq (by ring)
    calc 700 * w + 3000 + numZ * (900 * w + 3500) +
          numV * (800 * w + 2800 + padM * (150 * w + 2200)) + 100
        = (700 * w + 3100) + numZ * (900 * w + 3500) +
            numV * (800 * w + 2800 + padM * (150 * w + 2200)) := by ring
      _ ≤ 3100 * (w + 1) * S + (64 * S) * (3500 * (w + 1)) +
            S * ((2800 + 2200 * padM) * (w + 1)) :=
          Nat.add_le_add (Nat.add_le_add (a.trans (Nat.le_mul_of_pos_right _ hS1))
            (Nat.mul_le_mul hZS b)) (Nat.mul_le_mul hVS hv)
      _ = (229900 + 2200 * padM) * S * (w + 1) := by ring
  have hsz : numV + numA3 + numZ + sOps4 + 1 ≤ (67 + O) * S := by
    have a : numV + (numA3 + numZ) + 1 ≤ 66 * S := by dsimp only [S]; omega
    have b : sOps4 ≤ (O + 1) * S := hO4.trans rst_ob_le
    calc numV + numA3 + numZ + sOps4 + 1 = (numV + (numA3 + numZ) + 1) + sOps4 := by ring
      _ ≤ 66 * S + (O + 1) * S := Nat.add_le_add a b
      _ = (67 + O) * S := by ring
  have h2 : buildPadZeroCost numV numA3 numZ deg2 degZ sOps4 maxArgs w ≤
      costBdPadZeroConst deg2 degZ maxArgs * (67 + O) * S * (w + 1) :=
    (costBd_buildPadZeroCost_le _ _ _ _ _ _ _ _).trans
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hsz).trans_eq (by ring)))
  exact ((Nat.add_le_add h1 h2).trans_eq (by ring)).trans (rst_w_le_sq _ w)

private lemma rst_st5_heap_arith {nX' numV numA2 numA4 nE D aK O np sOps sD4 sW : ℕ}
    (hV : numV ≤ np) (hX : nX' ≤ numV) (hA2 : numA2 ≤ 9 * numV) (hA4 : numA4 = numV * 64)
    (hnE : nE = 4 * D) (hD4 : sD4 ≤ numV * 387) (hW : sW ≤ aK * (O * np + sOps)) :
    restToLaneParamsHeapSz nX' numV numA2 numA4 nE +
      ((fgFromSymGraphHeapSz numV 64 + numV + 2 * numA4) + (7 * numV + sD4) + (4 * numV + sW)) ≤
      (1828 + 4 * D + aK * (O + 1)) * (np + sOps + 1) := by
  dsimp only [restToLaneParamsHeapSz, fgFromSymGraphHeapSz]
  let S := np + sOps + 1
  have b0 : 514 * nX' + 65 * numV + 4 * numA4 + numA2 +
      (4 + 5 * numV + 7 * (numV * 64) + numV + 2 * numA4) +
      (7 * numV + sD4) + 4 * numV ≤ 1828 * S := by dsimp only [S]; omega
  have b1 : nE ≤ 4 * D * S := by rw [hnE]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have b2 : sW ≤ aK * (O + 1) * S :=
    (hW.trans (Nat.mul_le_mul_left aK rst_ob_le)).trans_eq (by ring)
  calc 514 * nX' + 65 * numV + 4 * numA4 + nE + numA2 +
        ((4 + 5 * numV + 7 * (numV * 64) + numV + 2 * numA4) +
          (7 * numV + sD4) + (4 * numV + sW))
      = (514 * nX' + 65 * numV + 4 * numA4 + numA2 +
          (4 + 5 * numV + 7 * (numV * 64) + numV + 2 * numA4) +
          (7 * numV + sD4) + 4 * numV) + nE + sW := by ring
    _ ≤ 1828 * S + 4 * D * S + aK * (O + 1) * S := Nat.add_le_add (Nat.add_le_add b0 b1) b2
    _ = _ := by ring

private lemma rst_st5_cost_arith {nX' numV numA2 numA4 nE D O np sOps sOps5 maxArgs w : ℕ}
    (hV : numV ≤ np) (hX : nX' ≤ numV) (hA2 : numA2 ≤ 9 * numV) (hA4 : numA4 = numV * 64)
    (hnE : nE = 4 * D) (hO5 : sOps5 ≤ O * np + sOps) :
    restToLaneParamsCost nX' numV numA2 numA4 nE w + 100 +
      buildToLaneCost numA4 nX' numV 64 64 sOps5 maxArgs w ≤
      (677500 + 4000 * D + costBdToLaneConst 64 64 maxArgs * (68 + O)) *
        (np + sOps + 1) * (w + 1) ^ 2 := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hVS : numV ≤ S := by dsimp only [S]; omega
  have hXS : nX' ≤ S := hX.trans hVS
  have hA2S : numA2 ≤ 9 * S := hA2.trans (Nat.mul_le_mul_left 9 hVS)
  have hA4S : numA4 ≤ 64 * S := by rw [hA4, Nat.mul_comm]; exact Nat.mul_le_mul_left 64 hVS
  have h1 : restToLaneParamsCost nX' numV numA2 numA4 nE w + 100 ≤
      (677500 + 4000 * D) * S * (w + 1) := by
    dsimp only [restToLaneParamsCost]
    have a0 : 700 * w + 6600 ≤ 6600 * (w + 1) := rst_lin_w (by decide) w
    have a1 : 500 + 64 * (800 * w + 5500) ≤ 352500 * (w + 1) := by
      have he : 500 + 64 * (800 * w + 5500) = 51200 * w + 352500 := by ring
      rw [he]; exact rst_lin_w (by decide) w
    have a2 : 100 * w + 1200 ≤ 1200 * (w + 1) := rst_lin_w (by decide) w
    have a3 : 900 * w + 4800 ≤ 4800 * (w + 1) := rst_lin_w (by decide) w
    have tE : nE * 1000 ≤ 4000 * D * S * (w + 1) := by
      rw [hnE]
      have he : 4 * D * 1000 = 4000 * D := by ring
      rw [he]
      exact (Nat.le_mul_of_pos_right _ hS1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
    have tV : numV * 400 ≤ 400 * S * (w + 1) := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left 400 hVS).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
    calc 700 * w + 6500 + nX' * (500 + 64 * (800 * w + 5500)) +
          nE * 1000 + numA2 * (100 * w + 1200) + numV * 400 +
          numA4 * (900 * w + 4800) + 100
        = (700 * w + 6600) + nX' * (500 + 64 * (800 * w + 5500)) +
            nE * 1000 + numA2 * (100 * w + 1200) + numV * 400 +
            numA4 * (900 * w + 4800) := by ring
      _ ≤ 6600 * (w + 1) * S + S * (352500 * (w + 1)) + 4000 * D * S * (w + 1) +
            (9 * S) * (1200 * (w + 1)) + 400 * S * (w + 1) + (64 * S) * (4800 * (w + 1)) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (a0.trans (Nat.le_mul_of_pos_right _ hS1)) (Nat.mul_le_mul hXS a1)) tE)
            (Nat.mul_le_mul hA2S a2)) tV) (Nat.mul_le_mul hA4S a3)
      _ = (677500 + 4000 * D) * S * (w + 1) := by ring
  have hsz : numA4 + nX' + numV + sOps5 + 1 ≤ (68 + O) * S := by
    have a : numA4 + nX' + numV + 1 ≤ 67 * S := by dsimp only [S]; omega
    have b : sOps5 ≤ (O + 1) * S := hO5.trans rst_ob_le
    calc numA4 + nX' + numV + sOps5 + 1 = (numA4 + nX' + numV + 1) + sOps5 := by ring
      _ ≤ 67 * S + (O + 1) * S := Nat.add_le_add a b
      _ = (68 + O) * S := by ring
  have h2 : buildToLaneCost numA4 nX' numV 64 64 sOps5 maxArgs w ≤
      costBdToLaneConst 64 64 maxArgs * (68 + O) * S * (w + 1) :=
    (costBd_buildToLaneCost_le _ _ _ _ _ _ _ _).trans
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hsz).trans_eq (by ring)))
  exact ((Nat.add_le_add h1 h2).trans_eq (by ring)).trans (rst_w_le_sq _ w)

/-! ### Stage runners for Moves 3, 4, and 5 -/

private lemma rst_run_st3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams)
    {sh : FGShape} (S2 : CanonSlots sh)
    (ch : ∀ p : sh.Pos, List {v : sh.Pos // _root_.id v = p})
    (hch : ∀ p, ch p = [⟨p, rfl⟩])
    (hnd : ∀ p, (ch p).Nodup) (hcomp : ∀ p v, v ∈ ch p)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F2 : sh.Factors} (C2 : CanonSymFactors S2 F2 lib)
    {numV numA2 : ℕ} (cV : Fin numV ≃ sh.Pos) (cA2 : Fin numA2 ≃ sh.Arc)
    {hpLo hp0 numPos sumOps maxArgs : ℕ} {wm om : ℕ → ℕ} (hwm : ∀ z, wm z < 2 ^ w)
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hV : numV ≤ numPos) (hA2 : numA2 ≤ 9 * numV)
    (hArgs2 : 2 ≤ maxArgs) (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hArgsC2 : ∀ v, ∀ op ∈ (C2.p v).ops, op.argsLen ≤ maxArgs)
    (hDeg2 : ∀ v, S2.outDeg v ≤ 1 + 10 * 2 ^ EB.kD ∧ S2.inDeg v ≤ 1 + 10 * 2 ^ EB.kD)
    (hDeg3 : ∀ v, (S2.merge _root_.id ch hnd hcomp).outDeg v ≤ 1 + 10 * 2 ^ EB.kD ∧
      (S2.merge _root_.id ch hnd hcomp).inDeg v ≤ 1 + 10 * 2 ^ EB.kD)
    (hdeg_half : 1 + 10 * 2 ^ EB.kD < 2 ^ (w - 1))
    (hNTau : ∀ v, (S2.merge _root_.id ch hnd hcomp).nBits v +
      (flatStep_merge S2 _root_.id ch hnd hcomp lib 2 hLibOK).τ v < 2 ^ w)
    (hWires : ∀ v,
      ((applyFlatStep (flatStep_merge S2 _root_.id ch hnd hcomp lib 2 hLibOK)
        heqLib hLibOK C2).p v).numIn +
      ((applyFlatStep (flatStep_merge S2 _root_.id ch hnd hcomp lib 2 hLibOK)
        heqLib hLibOK C2).p v).numHid < 2 ^ w)
    (hOps3_le : ∑ v : sh.Pos,
      ((applyFlatStep (flatStep_merge S2 _root_.id ch hnd hcomp lib 2 hLibOK)
        heqLib hLibOK C2).p v).ops.length ≤
      canonRestOpos EB.kD EB.ED.Csym * numPos + sumOps)
    (hArgsC3 : ∀ v, ∀ op ∈
      ((applyFlatStep (flatStep_merge S2 _root_.id ch hnd hcomp lib 2 hLibOK)
        heqLib hLibOK C2).p v).ops, op.argsLen ≤ maxArgs)
    (hFG : FGMem wm (wm dvCurFg) S2 cV cA2 300 hp0)
    (hO300 : 300 ≤ wm dvCurOpsPtr) (hOEnd : wm dvCurOpsPtr + 4 * numV ≤ hp0)
    (hOps : OpsArrMem wm (wm dvCurOpsPtr) numV cV C2 300 hp0)
    (hHp : wm dvHeap = hp0)
    (hEnd : hp0 + runCanonRestSt3HeapConst EB maxArgs * (numPos + sumOps + 1) < 2 ^ (w - 1))
    {rem : ℕ}
    (hrem : runCanonRestSt3CostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2 ≤ rem) :
    let S3 := S2.merge _root_.id ch hnd hcomp
    let C3 := applyFlatStep (flatStep_merge S2 _root_.id ch hnd hcomp lib 2 hLibOK)
      heqLib hLibOK C2
    let cA3 := mergeExtArcEquiv cA2 cV _root_.id
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hRunCanonRestSt3 hpLo) wm om rem = some (wm', om, rem') ∧
      rem - runCanonRestSt3CostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2 ≤ rem' ∧
      (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + runCanonRestSt3HeapConst EB maxArgs * (numPos + sumOps + 1) ∧
      FGMem wm' (wm' dvCurFg) S3 cV cA3 300 (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numV ≤ wm' dvHeap ∧
      OpsArrMem (sh := sh.mergeShape _root_.id) wm' (wm' dvCurOpsPtr) numV cV C3
        300 (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ runCanonRestSt3Clobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro S3 C3 cA3
  have _ := hArgs2
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hEnd_w := rst_half_lt hEnd
  let deg2 := 1 + 10 * 2 ^ EB.kD
  let numA3 := (mergeExtArcList
    (fun e : Fin numA2 => (cV.symm (_root_.id (sh.src (cA2 e)))).val)
    (fun e : Fin numA2 => (cV.symm (_root_.id (sh.dst (cA2 e)))).val) numA2).length
  have hA3 : numA3 ≤ numA2 := mergeExtArcList_length_le _ _ numA2
  have hsD3 : ∑ k : Fin numV, (S3.outDeg (cV k) + S3.inDeg (cV k)) ≤ numV * (2 * deg2) :=
    rst_sum_const_le _ fun k => by
      have := hDeg3 (cV k); exact (Nat.add_le_add this.1 this.2).trans_eq (by ring)
  have hsD3_2 : ∑ k : Fin numV, 2 * (S3.outDeg (cV k) + S3.inDeg (cV k)) =
      2 * ∑ k : Fin numV, (S3.outDeg (cV k) + S3.inDeg (cV k)) := (Finset.mul_sum _ _ _).symm
  have hsD2 : ∑ k : Fin numV, (3 * (ch (cV k)).length +
      ∑ i : Fin (ch (cV k)).length,
        3 * (S2.outDeg ((ch (cV k))[i.val]'i.isLt).1 +
          S2.inDeg ((ch (cV k))[i.val]'i.isLt).1)) ≤ numV * (3 + 6 * deg2) :=
    rst_sum_const_le _ fun k => by
      have hl : (ch (cV k)).length = 1 := by rw [hch]; rfl
      have hi : ∑ i : Fin (ch (cV k)).length,
          3 * (S2.outDeg ((ch (cV k))[i.val]'i.isLt).1 +
            S2.inDeg ((ch (cV k))[i.val]'i.isLt).1) ≤ (ch (cV k)).length * (6 * deg2) :=
        rst_sum_const_le _ fun i => by
          have := hDeg2 ((ch (cV k))[i.val]'i.isLt).1
          exact (Nat.mul_le_mul_left 3 (Nat.add_le_add this.1 this.2)).trans_eq (by ring)
      exact (Nat.add_le_add_left hi _).trans_eq (by rw [hl]; ring)
  have hsCh : ∑ k : Fin numV, (ch (cV k)).length = numV := by
    have : ∀ k : Fin numV, (ch (cV k)).length = 1 := fun k => by rw [hch]; rfl
    simp [this]
  have hsO3 : ∑ k : Fin numV, (C3.p (cV k)).ops.length ≤
      canonRestOpos EB.kD EB.ED.Csym * numPos + sumOps :=
    (Fintype.sum_equiv cV (fun k => (C3.p (cV k)).ops.length)
      (fun v => (C3.p v).ops.length) (fun _ => rfl)).trans_le hOps3_le
  have hsW := (costBd_sum_op_words_le (fun k => C3.p (cV k)) (fun k => hArgsC3 (cV k))).trans
    (Nat.mul_le_mul_left _ hsO3)
  have hHtot := rst_st3_heap_arith hV hA2 hA3 hsD3 hsD2 hsW
  have hCtot : restMergeParamsCost numV w + 100 +
      buildMergeCost numA2 numA3 numV 1 deg2 deg2
        (∑ k : Fin numV, (ch (cV k)).length)
        (∑ k : Fin numV, (C3.p (cV k)).ops.length) maxArgs w ≤
      runCanonRestSt3CostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2 := by
    rw [hsCh]; exact rst_st3_cost_arith hV hA2 hA3 hsO3
  have h1_end : hp0 + restMergeParamsHeapSz numV < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.le_trans (Nat.le_add_right (3 * numV) _) hHtot) hp0) hEnd_w
  let oldFg := wm dvCurFg; let oldOps := wm dvCurOpsPtr
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h1_p2, _, _, h1_hp, h1_wa3, h1_wae, h1_wb3, h1_wbe,
      h1_pi, h1_ch, hf1⟩ :=
    evalMemStmt_hBuildRestMergeParams (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cV ch hch hwm oldFg hp0 (Nat.le_trans (by decide) hFG.2.2.1) h0_300 rfl hFG.1 hHp
      h1_end (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_trans hCtot hrem))
  let hp1 := w1 dvHeap
  have h01 : hp0 ≤ hp1 := by dsimp only [hp1]; rw [h1_hp]; exact Nat.le_add_right _ _
  have hmin : min hpLo 300 = 300 := Nat.min_eq_right h300
  have hr1_ok := rst_rem_step (by rw [← Nat.add_assoc]; exact hCtot) hrem hr1
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    runCanonRest_eval_assign_const (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvWorkD (min hpLo 300) (hmin.symm ▸ rst_300_lt hw) hw1_lt
      (Nat.le_trans (Nat.le_add_right _ _) hr1_ok)
  have h2_mem : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx =>
    hf2 x (by omega) (by dsimp only [dvWorkD]; omega)
  have h20_mem : ∀ x, 300 ≤ x → x < hp0 → w2 x = wm x := fun x hx1 hx2 =>
    (h2_mem x hx1).trans (hf1 x (by omega) (rst_notMem_ge300 restMergeParamsClobs_lt hx1)
      (Or.inl hx2))
  have h2_hp : w2 dvHeap = hp1 := hf2 _ (by decide) (by decide)
  have h2_fg : w2 dvCurFg = oldFg :=
    (hf2 _ (by decide) (by decide)).trans
      (hf1 _ (by decide) (by decide) (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
  have h2_ops : w2 dvCurOpsPtr = oldOps :=
    (hf2 _ (by decide) (by decide)).trans
      (hf1 _ (by decide) (by decide) (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
  have h2_pi : ∀ vIdx : Fin numV, w2 (w1 dvWorkA + vIdx.val) =
      (cV.symm (_root_.id (cV vIdx))).val := fun v =>
    (h2_mem _ (Nat.le_trans h1_wa3 (Nat.le_add_right _ _))).trans (h1_pi v)
  have h2_ch : ∀ wIdx : Fin numV,
      let l := ch (cV wIdx); let chP := w2 (w1 dvWorkB + 2 * wIdx.val)
      w2 (w1 dvWorkB + 2 * wIdx.val + 1) = l.length ∧
      (0 < l.length → 300 ≤ chP ∧ chP + l.length ≤ hp1) ∧
      ∀ i : Fin l.length, w2 (chP + i.val) = (cV.symm (l[i.val]'i.isLt).1).val := fun k => by
    obtain ⟨a, b, c⟩ := h1_ch k
    have hp_eq : w2 (w1 dvWorkB + 2 * k.val) = w1 (w1 dvWorkB + 2 * k.val) :=
      h2_mem _ (Nat.le_trans h1_wb3 (Nat.le_add_right _ _))
    dsimp only; rw [hp_eq]
    refine ⟨(h2_mem _ (by omega)).trans a, b, fun i => ?_⟩
    have hpos : 0 < (ch (cV k)).length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact (h2_mem _ (Nat.le_trans (b hpos).1 (Nat.le_add_right _ _))).trans (c i)
  have h3_hp_le :
      hp1 + (numA2 + 3 * numA3 + 5 * numV +
        ∑ k : Fin numV, (S3.outDeg (cV k) + S3.inDeg (cV k))) +
        (4 + 5 * numV + 3 * numA3 + numV + 2 * numA3 +
          ∑ k : Fin numV, 2 * (S3.outDeg (cV k) + S3.inDeg (cV k))) +
        (7 * numV + ∑ k : Fin numV, (3 * (ch (cV k)).length +
          ∑ i : Fin (ch (cV k)).length,
            3 * (S2.outDeg ((ch (cV k))[i.val]'i.isLt).1 +
              S2.inDeg ((ch (cV k))[i.val]'i.isLt).1))) +
        (4 * numV + ∑ k : Fin numV,
          (7 * (C3.p (cV k)).ops.length + 2 * ((C3.p (cV k)).ops.map (·.argsLen)).sum)) ≤
      hp0 + runCanonRestSt3HeapConst EB maxArgs * (numPos + sumOps + 1) := by
    dsimp only [hp1]; rw [h1_hp, restMergeParamsHeapSz, hsD3_2]
    exact rst_add6_le hHtot
  have h27_half : 27 * numV < 2 ^ (w - 1) := by
    have hc : 27 ≤ runCanonRestSt3HeapConst EB maxArgs := by
      dsimp only [runCanonRestSt3HeapConst]; omega
    exact Nat.lt_of_le_of_lt ((Nat.mul_le_mul hc (by omega : numV ≤ numPos + sumOps + 1)).trans
      (Nat.le_add_left _ hp0)) hEnd
  have hr2_ok := rst_rem_step le_rfl hr1_ok hr2
  obtain ⟨w3, r3, ev3, hr3, hFG3, hO3_3, hO3_e, hOps3, h13, h3_hi, _, hf3⟩ :=
    evalMemStmt_hBuildMerge (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S2 _root_.id ch hnd hcomp heqLib hLibOK C2 cV cA2 cV hw2_lt
      oldFg oldOps (w1 dvWorkA) (w1 dvWorkB) 300 hp0 hp1 1 deg2 deg2 maxArgs
      hArgsC2 hArgs_half le_rfl h0_300 h01 hO300 hOEnd
      (fun _ => h1_wa3) h1_wae (fun _ => h1_wb3) h1_wbe
      (fgMem_frame hFG h20_mem)
      (opsArrMem_frame cV hOps
        (fun x hx1 hx2 => h20_mem x (Nat.le_trans hO300 hx1) (Nat.lt_of_lt_of_le hx2 hOEnd))
        h20_mem)
      h2_pi h2_ch (fun p => by rw [hch]; rfl) hDeg2 hDeg3
      (Nat.lt_of_le_of_lt (by decide : 1 ≤ 64) (rst_64_half hw)) hdeg_half hdeg_half
      (by omega) (by omega) (by omega) (by omega)
      hNTau hWires (Nat.lt_of_le_of_lt h3_hp_le hEnd_w)
      h2_fg h2_ops ((hf2 _ (by decide) (by decide)).trans h1_p2)
      (hf2 _ (by decide) (by decide)) (hf2 _ (by decide) (by decide))
      (h2_wd.trans hmin) h2_hp hr2_ok
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  refine ⟨w3, r3,
    hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2 ev3),
    rst_rem_fin3 hCtot hr1 hr2 hr3, hw3_lt, Nat.le_trans h01 h13,
    Nat.le_trans h3_hi h3_hp_le, hFG3, hO3_3, hO3_e,
    opsArrMem_mono (sh := sh.mergeShape _root_.id) cV
      (Nat.le_trans hO3_3 (Nat.le_add_right _ _)) le_rfl hOps3,
    fun x hx hnot hrg => ?_⟩
  exact (hf3 x hx (fun hm => hnot (List.mem_append_right _ hm))
      (rst_rg_widen hrg h01 le_rfl)).trans
    ((hf2 x hx (fun hm => hnot (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton.mpr hm))))).trans
      (hf1 x hx (fun hm => hnot (List.mem_append_left _ (List.mem_append_left _ hm)))
        (rst_rg_widen hrg le_rfl h13)))

private lemma rst_run_st4 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (cfR : CanonCfg) (L' : ℕ)
    (hd : cfR.G.d = 2 ^ EB.kD) (hL : cfR.G.L = EB.kD + L')
    (bR : cfR.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net
        (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G ⟨hd, hL⟩).Dg
        (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G
          ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization
        (deg4_matrix_net
          (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G ⟨hd, hL⟩).Dg
          (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G
            ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G
      ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ bR) Rz') :
    let hn := le_trans (two_le_degExp EB.s₀) EB.hkD
    let Rd := restData EB.kD L' hn EB.Dg cfR.G ⟨hd, hL⟩
    let sh3 := Rd.shMerge bR Rz' ι
    let Z := CanonRestPadArc cfR EB.kD L' hn EB.Dg
    let zs := canonRestPadSrc cfR EB.kD L' hn EB.Dg hd hL
    let zd := canonRestPadDst cfR EB.kD L' hn EB.Dg hd hL
    let zO := canonRestPadOutList cfR EB.kD L' hn EB.Dg hd hL
    let zI := canonRestPadInList cfR EB.kD L' hn EB.Dg hd hL
    let numV := cfR.nX * Rd.G.d * 2 ^ L'
    let cV : Fin numV ≃ Rd.NPos := restNPosEquiv Rd cfR.eX
    let cZ := restPadArcEquiv cfR EB.kD L' hn EB.Dg
    ∀ (S3 : CanonSlots sh3) {lib : List TermCircuit}
      (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
      (hLibOK : LibTrieOK lib []) {F3 : sh3.Factors} (C3 : CanonSymFactors S3 F3 lib)
      {numA3 : ℕ} (cA3 : Fin numA3 ≃ sh3.Arc)
      {hpLo hp0 deg4P numPos sumOps maxArgs : ℕ} {wm om : ℕ → ℕ} (_hwm : ∀ z, wm z < 2 ^ w)
      (_h300 : 300 ≤ hpLo) (_hHp0 : hpLo ≤ hp0) (_hV : numV ≤ numPos)
      (_h300_deg4 : 300 ≤ deg4P)
      (_hDeg4_le : deg4P + (deg4RefWords EB.kD hn EB.Dg deg4P).length ≤ hp0)
      (_hDeg4 : ∀ i : Fin (deg4RefWords EB.kD hn EB.Dg deg4P).length,
        wm (deg4P + i.val) = (deg4RefWords EB.kD hn EB.Dg deg4P)[i.val]'i.isLt)
      (_h2L'_half : 2 ^ L' < 2 ^ (w - 1))
      (_hArgs_half : maxArgs < 2 ^ (w - 1))
      (_hArgsC3 : ∀ v, ∀ op ∈ (C3.p v).ops, op.argsLen ≤ maxArgs)
      (_hDeg3 : ∀ v, S3.outDeg v ≤ 1 + 10 * 2 ^ EB.kD ∧ S3.inDeg v ≤ 1 + 10 * 2 ^ EB.kD)
      (_hdeg4_half : 1 + 73 * 2 ^ EB.kD < 2 ^ (w - 1))
      (_hNB : ∀ v, (S3.padZero Z zs zd zO (canonRestPadOutList_nodup cfR EB.kD L' hn EB.Dg hd hL)
        (canonRestPadOutList_mem cfR EB.kD L' hn EB.Dg hd hL)
        zI (canonRestPadInList_nodup cfR EB.kD L' hn EB.Dg hd hL)
        (canonRestPadInList_mem cfR EB.kD L' hn EB.Dg hd hL)).nBits v < 2 ^ w)
      (_hWires : ∀ v,
        ((applyFlatStep (flatStep_padZero S3 Z zs zd
          zO (canonRestPadOutList_nodup cfR EB.kD L' hn EB.Dg hd hL)
          (canonRestPadOutList_mem cfR EB.kD L' hn EB.Dg hd hL)
          zI (canonRestPadInList_nodup cfR EB.kD L' hn EB.Dg hd hL)
          (canonRestPadInList_mem cfR EB.kD L' hn EB.Dg hd hL) lib 2 hLibOK)
          heqLib hLibOK C3).p v).numIn +
        ((applyFlatStep (flatStep_padZero S3 Z zs zd
          zO (canonRestPadOutList_nodup cfR EB.kD L' hn EB.Dg hd hL)
          (canonRestPadOutList_mem cfR EB.kD L' hn EB.Dg hd hL)
          zI (canonRestPadInList_nodup cfR EB.kD L' hn EB.Dg hd hL)
          (canonRestPadInList_mem cfR EB.kD L' hn EB.Dg hd hL) lib 2 hLibOK)
          heqLib hLibOK C3).p v).numHid < 2 ^ w)
      (_hOps4_le : ∑ v : Rd.NPos,
        ((applyFlatStep (flatStep_padZero S3 Z zs zd
          zO (canonRestPadOutList_nodup cfR EB.kD L' hn EB.Dg hd hL)
          (canonRestPadOutList_mem cfR EB.kD L' hn EB.Dg hd hL)
          zI (canonRestPadInList_nodup cfR EB.kD L' hn EB.Dg hd hL)
          (canonRestPadInList_mem cfR EB.kD L' hn EB.Dg hd hL) lib 2 hLibOK)
          heqLib hLibOK C3).p v).ops.length ≤
        canonRestOpos EB.kD EB.ED.Csym * numPos + sumOps)
      (_hArgsC4 : ∀ v, ∀ op ∈
        ((applyFlatStep (flatStep_padZero S3 Z zs zd
          zO (canonRestPadOutList_nodup cfR EB.kD L' hn EB.Dg hd hL)
          (canonRestPadOutList_mem cfR EB.kD L' hn EB.Dg hd hL)
          zI (canonRestPadInList_nodup cfR EB.kD L' hn EB.Dg hd hL)
          (canonRestPadInList_mem cfR EB.kD L' hn EB.Dg hd hL) lib 2 hLibOK)
          heqLib hLibOK C3).p v).ops, op.argsLen ≤ maxArgs)
      (_hFG : FGMem wm (wm dvCurFg) S3 cV cA3 300 hp0)
      (_hO300 : 300 ≤ wm dvCurOpsPtr) (_hOEnd : wm dvCurOpsPtr + 4 * numV ≤ hp0)
      (_hOps : OpsArrMem (sh := sh3) wm (wm dvCurOpsPtr) numV cV C3 300 hp0)
      (_hNX : wm dvCurNX = cfR.nX) (_hCurL : wm dvCurL = cfR.G.L)
      (_hDeg4Ptr : wm dvDeg4Ptr = deg4P) (_hHp : wm dvHeap = hp0)
      (_hEnd : hp0 + runCanonRestSt4HeapConst EB maxArgs * (numPos + sumOps + 1) < 2 ^ (w - 1))
      {rem : ℕ}
      (_hrem : runCanonRestSt4CostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2 ≤ rem),
      let S4 := S3.padZero Z zs zd zO (canonRestPadOutList_nodup cfR EB.kD L' hn EB.Dg hd hL)
        (canonRestPadOutList_mem cfR EB.kD L' hn EB.Dg hd hL)
        zI (canonRestPadInList_nodup cfR EB.kD L' hn EB.Dg hd hL)
        (canonRestPadInList_mem cfR EB.kD L' hn EB.Dg hd hL)
      let C4 := applyFlatStep (flatStep_padZero S3 Z zs zd
        zO (canonRestPadOutList_nodup cfR EB.kD L' hn EB.Dg hd hL)
        (canonRestPadOutList_mem cfR EB.kD L' hn EB.Dg hd hL)
        zI (canonRestPadInList_nodup cfR EB.kD L' hn EB.Dg hd hL)
        (canonRestPadInList_mem cfR EB.kD L' hn EB.Dg hd hL) lib 2 hLibOK)
        heqLib hLibOK C3
      ∃ wm' rem',
        evalMemStmt w R A u Dc (hRunCanonRestSt4 EB hpLo) wm om rem = some (wm', om, rem') ∧
        rem - runCanonRestSt4CostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2 ≤ rem' ∧
        (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧
        wm' dvHeap ≤ hp0 + runCanonRestSt4HeapConst EB maxArgs * (numPos + sumOps + 1) ∧
        FGMem wm' (wm' dvCurFg) S4 cV (padZeroArcEquiv cA3 cZ) 300 (wm' dvHeap) ∧
        300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numV ≤ wm' dvHeap ∧
        OpsArrMem (sh := sh3.padZeroShape Z zs zd) wm' (wm' dvCurOpsPtr) numV cV C4
          300 (wm' dvHeap) ∧
        (∀ x, 32 ≤ x → x ∉ runCanonRestSt4Clobs →
          (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro hn Rd sh3 Z zs zd zO zI numV cV cZ S3 lib heqLib hLibOK F3 C3 numA3 cA3
    hpLo hp0 deg4P numPos sumOps maxArgs wm om hwm h300 hHp0 hV h300_deg4 hDeg4_le hDeg4
    h2L'_half hArgs_half hArgsC3 hDeg3 hdeg4_half hNB hWires hOps4_le hArgsC4
    hFG hO300 hOEnd hOps hNX hCurL hDeg4Ptr hHp hEnd rem hrem S4 C4
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hEnd_w := rst_half_lt hEnd
  let padM := (refRestData EB.kD hn EB.Dg).padM
  let numZ := cfR.nX * padM * 2 * 2 ^ L'
  let deg2 := 1 + 10 * 2 ^ EB.kD
  let degZ := 63 * 2 ^ EB.kD
  have hA4_eq : numA3 + numZ = numV * 64 := by
    have h := restToLane_numA4_eq cfR EB.kD L' hn EB.Dg hd hL bR Rz' ι (padZeroArcEquiv cA3 cZ)
    rw [h]; dsimp only [numV]; change _ = cfR.nX * cfR.G.d * 2 ^ L' * 64; rw [hd]
  have hsD3 : ∑ k : Fin numV, (3 * (S3.outDeg (cV k) + S3.inDeg (cV k)) + 3) ≤
      numV * (6 * deg2 + 3) :=
    rst_sum_const_le _ fun k => by
      have := hDeg3 (cV k)
      exact (Nat.add_le_add_right
        (Nat.mul_le_mul_left 3 (Nat.add_le_add this.1 this.2)) 3).trans_eq (by ring)
  have hsO4 : ∑ k : Fin numV, (C4.p (cV k)).ops.length ≤
      canonRestOpos EB.kD EB.ED.Csym * numPos + sumOps :=
    (Fintype.sum_equiv cV (fun k => (C4.p (cV k)).ops.length)
      (fun v => (C4.p v).ops.length) (fun _ => rfl)).trans_le hOps4_le
  have hsW := (costBd_sum_op_words_le (fun k => C4.p (cV k)) (fun k => hArgsC4 (cV k))).trans
    (Nat.mul_le_mul_left _ hsO4)
  have hHtot := rst_st4_heap_arith hV hA4_eq hsD3 hsW
  have hCtot : restPadParamsCost numV numZ padM w + 100 +
      buildPadZeroCost numV numA3 numZ deg2 degZ
        (∑ k : Fin numV, (C4.p (cV k)).ops.length) maxArgs w ≤
      runCanonRestSt4CostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2 :=
    rst_st4_cost_arith hV hA4_eq hsO4
  let oldFg := wm dvCurFg; let oldOps := wm dvCurOpsPtr
  obtain ⟨w1, r1, zOP, zIP, ev1, hr1, hw1_lt, h1_p2, h1_td, h1_hp,
      h1_wa3, h1_wae, h1_wb3, h1_wbe, h1_wc3, h1_wce,
      h1_zoh, h1_zol, h1_zih, h1_zil, h1_za, hf1⟩ :=
    evalMemStmt_hBuildRestPadParams (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB cfR L' hd hL hwm deg4P hp0 h300_deg4 hDeg4_le hDeg4 h2L'_half
      hNX hCurL hDeg4Ptr hHp
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_add_right _ _) hHtot) hp0) hEnd_w)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_trans hCtot hrem))
  let hp1 := w1 dvHeap
  have h01 : hp0 ≤ hp1 := by dsimp only [hp1]; rw [h1_hp]; exact Nat.le_add_right _ _
  have hmin : min hpLo 300 = 300 := Nat.min_eq_right h300
  have hr1_ok := rst_rem_step (by rw [← Nat.add_assoc]; exact hCtot) hrem hr1
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    runCanonRest_eval_assign_const (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvWorkD (min hpLo 300) (hmin.symm ▸ rst_300_lt hw) hw1_lt
      (Nat.le_trans (Nat.le_add_right _ _) hr1_ok)
  have h2_mem : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx =>
    hf2 x (by omega) (by dsimp only [dvWorkD]; omega)
  have h20_mem : ∀ x, 300 ≤ x → x < hp0 → w2 x = wm x := fun x hx1 hx2 =>
    (h2_mem x hx1).trans (hf1 x (by omega) (rst_notMem_ge300 restPadParamsClobs_lt hx1)
      (Or.inl hx2))
  obtain ⟨h2_zoh, h2_zol⟩ := rst_zlist_frame (α := Unit) (numZ := numZ) zOP
    (fun k => (zO (cV k)).length)
    (fun k j => (cZ.symm ((zO (cV k))[j.val]'j.isLt).1).val) h1_wa3 h2_mem h1_zoh h1_zol
  obtain ⟨h2_zih, h2_zil⟩ := rst_zlist_frame (α := Unit) (numZ := numZ) zIP
    (fun k => (zI (cV k)).length)
    (fun k j => (cZ.symm ((zI (cV k))[j.val]'j.isLt).1).val) h1_wb3 h2_mem h1_zih h1_zil
  have h2_za : ∀ z : Fin numZ,
      w2 (w1 dvWorkC + 3 * z.val) = (cV.symm (zs (cZ z))).val ∧
      w2 (w1 dvWorkC + 3 * z.val + 1) = (cV.symm (zd (cZ z))).val ∧
      w2 (w1 dvWorkC + 3 * z.val + 2) = 0 := fun z => by
    obtain ⟨a, b, c⟩ := h1_za z
    exact ⟨(h2_mem _ (by omega)).trans a, (h2_mem _ (by omega)).trans b,
      (h2_mem _ (by omega)).trans c⟩
  have h3_hp_le :
      hp1 + (11 * numV + 14 * (numA3 + numZ) + 4) +
        (7 * numV + ∑ k : Fin numV, (3 * (S3.outDeg (cV k) + S3.inDeg (cV k)) + 3)) +
        (4 * numV + ∑ k : Fin numV,
          (7 * (C4.p (cV k)).ops.length + 2 * ((C4.p (cV k)).ops.map (·.argsLen)).sum)) ≤
      hp0 + runCanonRestSt4HeapConst EB maxArgs * (numPos + sumOps + 1) := by
    dsimp only [hp1]; rw [h1_hp]
    exact rst_add5_le hHtot
  have h192_half : 192 * numV < 2 ^ (w - 1) := by
    have hc : 192 ≤ runCanonRestSt4HeapConst EB maxArgs := by
      dsimp only [runCanonRestSt4HeapConst]; omega
    exact Nat.lt_of_le_of_lt ((Nat.mul_le_mul hc (by omega : numV ≤ numPos + sumOps + 1)).trans
      (Nat.le_add_left _ hp0)) hEnd
  have hdeg_sum : deg2 + degZ < 2 ^ (w - 1) := by
    have he : deg2 + degZ = 1 + 73 * 2 ^ EB.kD := by dsimp only [deg2, degZ]; ring
    exact he.symm ▸ hdeg4_half
  obtain ⟨w3, r3, ev3, hr3, hFG3, hO3_3, hO3_e, hOps3, h13, h3_hi, hf3⟩ :=
    evalMemStmt_hBuildPadZero (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S3 zs zd zO (canonRestPadOutList_nodup cfR EB.kD L' hn EB.Dg hd hL)
      (canonRestPadOutList_mem cfR EB.kD L' hn EB.Dg hd hL)
      zI (canonRestPadInList_nodup cfR EB.kD L' hn EB.Dg hd hL)
      (canonRestPadInList_mem cfR EB.kD L' hn EB.Dg hd hL)
      heqLib hLibOK C3 cV cA3 cZ hw2_lt
      oldFg oldOps (w1 dvWorkA) (w1 dvWorkB) (w1 dvWorkC) 300 hp0 hp1 deg2 degZ maxArgs
      zOP zIP hArgsC3 hArgs_half le_rfl h0_300 h01 hO300 hOEnd
      h1_wa3 h1_wae h1_wb3 h1_wbe (fun _ => h1_wc3) h1_wce
      (fgMem_frame hFG h20_mem)
      (opsArrMem_frame (sh := sh3) cV hOps
        (fun x hx1 hx2 => h20_mem x (Nat.le_trans hO300 hx1) (Nat.lt_of_lt_of_le hx2 hOEnd))
        h20_mem)
      h2_zoh h2_zol h2_zih h2_zil h2_za hDeg3
      (fun v => ⟨canonRestPadOutList_length_le cfR EB.kD L' hn EB.Dg hd hL v,
        canonRestPadInList_length_le cfR EB.kD L' hn EB.Dg hd hL v⟩)
      hdeg_sum (by omega) (by rw [hA4_eq]; omega)
      (fun k => hNB (cV k)) hWires (Nat.lt_of_le_of_lt h3_hp_le hEnd_w)
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) (by decide) (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300))))
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) (by decide) (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300))))
      ((hf2 _ (by decide) (by decide)).trans h1_p2)
      (hf2 _ (by decide) (by decide)) (hf2 _ (by decide) (by decide))
      (hf2 _ (by decide) (by decide)) ((hf2 _ (by decide) (by decide)).trans h1_td)
      (h2_wd.trans hmin) (hf2 _ (by decide) (by decide))
      (rst_rem_step le_rfl hr1_ok hr2)
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  refine ⟨w3, r3,
    hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2 ev3),
    rst_rem_fin3 hCtot hr1 hr2 hr3, hw3_lt, Nat.le_trans h01 h13,
    Nat.le_trans h3_hi h3_hp_le, hFG3, hO3_3, hO3_e,
    opsArrMem_mono (sh := sh3.padZeroShape Z zs zd) cV
      (Nat.le_trans hO3_3 (Nat.le_add_right _ _)) le_rfl hOps3,
    fun x hx hnot hrg => ?_⟩
  exact (hf3 x hx (fun hm => hnot (List.mem_append_right _ hm))
      (rst_rg_widen hrg h01 le_rfl)).trans
    ((hf2 x hx (fun hm => hnot (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton.mpr hm))))).trans
      (hf1 x hx (fun hm => hnot (List.mem_append_left _ (List.mem_append_left _ hm)))
        (rst_rg_widen hrg le_rfl h13)))

private lemma rst_run_toLane_tail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf' : CanonCfg) (hd' : cf'.G.d = 64)
    {sh : FGShape} (S4 : CanonSlots sh)
    (ePos : sh.Pos ≃ cf'.G.Pos) (eArc : sh.Arc ≃ cf'.G.Arc)
    (hsrc : ∀ e, cf'.G.arcSrc (eArc e) = ePos (sh.src e))
    (hdst : ∀ e, cf'.G.arcDst (eArc e) = ePos (sh.dst e))
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F4 : sh.Factors} (C4 : CanonSymFactors S4 F4 lib)
    {F' : LaneFactors cf'.G (fun f => sh.b (eArc.symm f))}
    (hF' : laneToFG F' = (sh.toLaneLocal cf'.G ePos eArc hsrc hdst).apply F4)
    {numV numA4 : ℕ} (cV : Fin numV ≃ sh.Pos) (cA4 : Fin numA4 ≃ sh.Arc)
    {wm w1 om : ℕ → ℕ} (hw1_lt : ∀ z, w1 z < 2 ^ w)
    {hpLo hp0 hp1 s4Fg oldOps maxArgs hP hBnd r1 : ℕ}
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0) (h1_hp : hp1 = hp0 + hP)
    (h1_hp_slot : w1 dvHeap = hp1) (h1_gr : w1 dvCurGraph = hp0)
    (h1_fg : w1 dvCurFg = s4Fg) (h1_ops : w1 dvCurOpsPtr = oldOps)
    (h1_mem0 : ∀ x, 300 ≤ x → x < hp0 → w1 x = wm x)
    (h1_geom : SymGraphGeomMem w1 cf' (fun f => sh.b (eArc.symm f)) 300 hp1)
    (h1_wa3 : 300 ≤ w1 dvWorkA) (h1_wae : w1 dvWorkA + cf'.G.numPos ≤ hp1)
    (h1_wb3 : 300 ≤ w1 dvWorkB) (h1_wbe : w1 dvWorkB + 4 * numA4 ≤ hp1)
    (h1_ov : ∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      w1 (w1 dvWorkA + k.val) = (cV.symm (ePos.symm (canonPosEquiv cf' k))).val)
    (h1_atl : ∀ e : Fin numA4, let f := eArc (cA4 e)
      w1 (w1 dvWorkB + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
      w1 (w1 dvWorkB + 4 * e.val + 1) = f.1.2.val ∧
      w1 (w1 dvWorkB + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
      w1 (w1 dvWorkB + 4 * e.val + 3) = (cf'.G.inSlot f.1).val)
    (hFG4 : FGMem wm s4Fg S4 cV cA4 300 hp0)
    (hO300 : 300 ≤ oldOps) (hOEnd : oldOps + 4 * numV ≤ hp0)
    (hOps : OpsArrMem (sh := sh) wm oldOps numV cV C4 300 hp0)
    (hArgsC4 : ∀ v, ∀ op ∈ (C4.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hDeg4_eq : ∀ v, S4.outDeg v = 64 ∧ S4.inDeg v = 64)
    (hnp'_eq : cf'.G.numPos = numV) (hA4_eq : numA4 = numV * 64)
    (h64V_half : 64 * numV < 2 ^ (w - 1)) (h2L'_half : 2 ^ cf'.G.L < 2 ^ (w - 1))
    (hNB : ∀ q, (laneCanonSlots cf'.G (fun f => sh.b (eArc.symm f))).nBits q < 2 ^ w) :
    let C5 := applyFlatStep (flatStep_toLane S4 cf'.G ePos eArc hsrc hdst lib 2 hLibOK)
      heqLib hLibOK C4
    let cTL := buildToLaneCost numA4 cf'.nX cf'.G.numPos cf'.G.d 64
      (∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (C5.p (canonPosEquiv cf' k)).ops.length) maxArgs w
    (_hWires : ∀ q, (C5.p q).numIn + (C5.p q).numHid < 2 ^ w) →
    (_hHtot : hP + ((fgFromSymGraphHeapSz numV 64 + numV + 2 * numA4) +
      (7 * numV + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (3 * (S4.outDeg (ePos.symm (canonPosEquiv cf' k)) +
          S4.inDeg (ePos.symm (canonPosEquiv cf' k))) + 3)) +
      (4 * numV + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (7 * (C5.p (canonPosEquiv cf' k)).ops.length +
          2 * ((C5.p (canonPosEquiv cf' k)).ops.map (·.argsLen)).sum))) ≤ hBnd) →
    (_hEnd_w : hp0 + hBnd < 2 ^ w) →
    (_hr1_ok : 100 + cTL ≤ r1) →
    ∃ (w3 : ℕ → ℕ) (r3 : ℕ),
      evalMemStmt w R A u Dc (.seq (hAssign dvWorkD (eC (min hpLo 300))) hBuildToLane)
        w1 om r1 = some (w3, om, r3) ∧
      r1 - (100 + cTL) ≤ r3 ∧ (∀ z, w3 z < 2 ^ w) ∧
      hp1 ≤ w3 dvHeap ∧ w3 dvHeap ≤ hp0 + hBnd ∧
      SymGraphMem w3 cf' (fun f => sh.b (eArc.symm f)) (C5.congrFactors hF'.symm) hpLo ∧
      (∀ x, 32 ≤ x → x ≠ dvWorkD → x ∉ buildToLaneClobs →
        (x < hp1 ∨ w3 dvHeap ≤ x) → w3 x = w1 x) := by
  intro C5 cTL hWires hHtot hEnd_w hr1_ok
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have h01 : hp0 ≤ hp1 := by rw [h1_hp]; exact Nat.le_add_right _ _
  have h1_300 : 300 ≤ hp1 := Nat.le_trans h0_300 h01
  have hmin : min hpLo 300 = 300 := Nat.min_eq_right h300
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    runCanonRest_eval_assign_const (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvWorkD (min hpLo 300) (hmin.symm ▸ rst_300_lt hw) hw1_lt
      (Nat.le_trans (Nat.le_add_right _ _) hr1_ok)
  have h2_mem : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx =>
    hf2 x (Nat.le_trans (by decide) hx)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : dvWorkD < 300) hx))
  have h20_mem : ∀ x, 300 ≤ x → x < hp0 → w2 x = wm x := fun x hx1 hx2 =>
    (h2_mem x hx1).trans (h1_mem0 x hx1 hx2)
  have h2_geom : SymGraphGeomMem w2 cf' (fun f => sh.b (eArc.symm f)) 300 hp1 :=
    runCanonRest_geomMem_frame h1_geom le_rfl
      ⟨hf2 _ (by decide) (by decide), hf2 _ (by decide) (by decide),
       hf2 _ (by decide) (by decide), hf2 _ (by decide) (by decide),
       hf2 _ (by decide) (by decide), hf2 _ (by decide) (by decide)⟩
      (fun x hx1 _ => h2_mem x hx1)
  have h2_ov : ∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      w2 (w1 dvWorkA + k.val) = (cV.symm (ePos.symm (canonPosEquiv cf' k))).val := fun k =>
    (h2_mem _ (Nat.le_trans h1_wa3 (Nat.le_add_right _ _))).trans (h1_ov k)
  have h2_atl := rst_atl_frame (cf' := cf') (cA := cA4) (eArc := eArc) h1_wb3 h2_mem h1_atl
  have h3_hp_le :
      hp1 + (fgFromSymGraphHeapSz cf'.G.numPos cf'.G.d + cf'.G.numPos + 2 * numA4) +
        (7 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
          (3 * (S4.outDeg (ePos.symm (canonPosEquiv cf' k)) +
            S4.inDeg (ePos.symm (canonPosEquiv cf' k))) + 3)) +
        (4 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
          (7 * (C5.p (canonPosEquiv cf' k)).ops.length +
            2 * ((C5.p (canonPosEquiv cf' k)).ops.map (·.argsLen)).sum)) ≤ hp0 + hBnd := by
    rw [h1_hp, hnp'_eq, hd']; exact rst_add5_le hHtot
  have hV_half : numV < 2 ^ (w - 1) :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left numV (by decide : 0 < 64)) h64V_half
  obtain ⟨w3, r3, ev3, hr3, h3_sym, _, _, h13, h3_hi, hf3⟩ :=
    evalMemStmt_hBuildToLane (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf' (by rw [hd']; decide) S4 ePos eArc hsrc hdst
      heqLib hLibOK C4 hF' cV cA4 hw2_lt
      s4Fg oldOps (w1 dvWorkA) (w1 dvWorkB) 300 hp0 hp1 64 maxArgs
      hArgsC4 hArgs_half le_rfl h0_300 h01 hO300 hOEnd
      h1_wa3 h1_wae (fun _ => h1_wb3) h1_wbe
      h2_geom (fgMem_frame hFG4 h20_mem)
      (opsArrMem_frame (sh := sh) cV hOps
        (fun x hx1 hx2 => h20_mem x (Nat.le_trans hO300 hx1) (Nat.lt_of_lt_of_le hx2 hOEnd))
        h20_mem)
      h2_ov h2_atl
      (fun v => ⟨le_of_eq (hDeg4_eq v).1, le_of_eq (hDeg4_eq v).2⟩)
      (rst_64_half hw) hV_half (by rw [hA4_eq, Nat.mul_comm]; exact h64V_half)
      (by rw [hd']; exact rst_64_half hw) h2L'_half (by rw [hnp'_eq]; exact hV_half)
      hNB hWires (Nat.lt_of_le_of_lt h3_hp_le hEnd_w)
      ((hf2 _ (by decide) (by decide)).trans h1_fg)
      ((hf2 _ (by decide) (by decide)).trans h1_ops)
      (hf2 _ (by decide) (by decide)) (hf2 _ (by decide) (by decide))
      (h2_wd.trans hmin) ((hf2 _ (by decide) (by decide)).trans h1_hp_slot)
      (rst_rem_step le_rfl hr1_ok hr2)
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  have h3_gr : w3 dvCurGraph = hp0 :=
    (hf3 _ (by decide) rst_btl_keep_graph
      (Or.inl (Nat.lt_of_lt_of_le (by decide) h1_300))).trans
      ((hf2 _ (by decide) (by decide)).trans h1_gr)
  rcases h3_sym with ⟨s1, s2, s3, s4, _, s6, s7, s8, s9, s10, s11⟩
  refine ⟨w3, r3, hMemStmt_seq_eq hw1 hw1_lt ev2 ev3,
    by rw [← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le_sub_right hr2 cTL) hr3,
    hw3_lt, h13, Nat.le_trans h3_hi h3_hp_le,
    ⟨s1, s2, s3, s4, h3_gr.symm ▸ hHp0, s6, s7, s8, s9, s10, s11⟩,
    fun x hx hne hnot hrg => (hf3 x hx hnot hrg).trans (hf2 x hx hne)⟩

section

attribute [local irreducible]
  applyFlatStep flatStep_merge flatStep_padZero flatStep_toLane flatStep_subst
  CanonSlots.merge CanonSlots.padZero CanonSlots.subst laneCanonSlots
  Fintype.card mergeExtArcList mergeExtArcEquiv padZeroArcEquiv substArcEquiv
  canonRestArcEquivOf canonRestPosEquiv restNPosEquiv restPadArcEquiv
  restTieNonDemEquiv restTieGrpEquiv' canonPosEquiv
  canonRestPadOutList canonRestPadInList deg4SupEdgesList refRestData
  netStaticWords deg4RefWords canonRestPtwRsT

private lemma rst_run_st5 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (cfR : CanonCfg) (L' : ℕ)
    (hd : cfR.G.d = 2 ^ EB.kD) (hL : cfR.G.L = EB.kD + L')
    (bR : cfR.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net
        (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G ⟨hd, hL⟩).Dg
        (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G
          ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization
        (deg4_matrix_net
          (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G ⟨hd, hL⟩).Dg
          (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G
            ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G
      ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ bR) Rz')
    {S2 : CanonSlots ((restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD)
      EB.Dg cfR.G ⟨hd, hL⟩).shSubst bR Rz' ι)}
    (S4 : CanonSlots (canonRestPadShapeOf cfR EB.kD L'
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι))
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F4 : (canonRestPadShapeOf cfR EB.kD L'
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι).Factors}
    (C4 : CanonSymFactors S4 F4 lib)
    {F' : LaneFactors (canonRestCfg cfR EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL).G
      (fun f => (canonRestPadShapeOf cfR EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι).b
        ((canonRestArcEquivOf cfR EB.kD L'
          (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι).symm f))}
    (hF' : laneToFG F' = ((canonRestPadShapeOf cfR EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι).toLaneLocal
      (canonRestCfg cfR EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL).G
      (canonRestPosEquiv cfR EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL)
      (canonRestArcEquivOf cfR EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι)
      (canonRestArcEquivOf_src cfR EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι)
      (canonRestArcEquivOf_dst cfR EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι)).apply F4)
    {hpLo hp0 s2Fg dIdxP deg4P numPos sumOps maxArgs rem : ℕ}
    {wm om : ℕ → ℕ} :
    let Rd := restData EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg cfR.G ⟨hd, hL⟩
    let sh4 := canonRestPadShapeOf cfR EB.kD L'
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι
    let cf' := canonRestCfg cfR EB.kD L'
      (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL
    let ePos : sh4.Pos ≃ cf'.G.Pos :=
      canonRestPosEquiv cfR EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL
    let eArc : sh4.Arc ≃ cf'.G.Arc :=
      canonRestArcEquivOf cfR EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι
    let numV := cfR.nX * Rd.G.d * 2 ^ Rd.L'
    let numA2 := cfR.nX * Rd.G.d * 2 ^ Rd.L' + cfR.nX * 2 ^ Rd.L' * 2 *
      Fintype.card (deg4_matrix_net Rd.Dg Rd.d_pos).E
    let cV : Fin numV ≃ Rd.NPos := restNPosEquiv Rd cfR.eX
    let cA2 : Fin numA2 ≃ (Rd.shSubst bR Rz' ι).Arc :=
      substArcEquiv (N := deg4_matrix_net Rd.Dg Rd.d_pos)
        (restTieNonDemEquiv Rd bR Rz' cfR.eX) (restTieGrpEquiv' Rd cfR.eX)
    let cA3 := mergeExtArcEquiv (sh := Rd.shSubst bR Rz' ι) cA2 cV _root_.id
    let cA4 := padZeroArcEquiv cA3
      (restPadArcEquiv cfR EB.kD L' (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg)
    let C5 := applyFlatStep (flatStep_toLane S4 cf'.G ePos eArc
      (canonRestArcEquivOf_src cfR EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι)
      (canonRestArcEquivOf_dst cfR EB.kD L'
        (le_trans (two_le_degExp EB.s₀) EB.hkD) EB.Dg hd hL bR Rz' ι) lib 2 hLibOK)
      heqLib hLibOK C4
    let hBnd := runCanonRestSt5HeapConst EB maxArgs * (numPos + sumOps + 1)
    let cBnd := runCanonRestSt5CostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2
    (_hwm : ∀ z, wm z < 2 ^ w) →
    (_h300 : 300 ≤ hpLo) → (_hHp0 : hpLo ≤ hp0) → (_hV : numV ≤ numPos) →
    (_h300_dIdx : 300 ≤ dIdxP) →
    (_hDIdx_le : dIdxP + (diagDIdxWords EB dIdxP).length ≤ hp0) →
    (_hDIdx : ∀ i : Fin (diagDIdxWords EB dIdxP).length,
      wm (dIdxP + i.val) = (diagDIdxWords EB dIdxP)[i.val]'i.isLt) →
    (_h300_deg4 : 300 ≤ deg4P) →
    (_hDeg4_le : deg4P + (diagDeg4Words EB deg4P).length ≤ hp0) →
    (_hDeg4 : ∀ i : Fin (diagDeg4Words EB deg4P).length,
      wm (deg4P + i.val) = (diagDeg4Words EB deg4P)[i.val]'i.isLt) →
    (_h2L'_half : 2 ^ L' < 2 ^ (w - 1)) →
    (_hArgs_half : maxArgs < 2 ^ (w - 1)) →
    (_hArgsC4 : ∀ v, ∀ op ∈ (C4.p v).ops, op.argsLen ≤ maxArgs) →
    (_hDeg4_eq : ∀ v, S4.outDeg v = 64 ∧ S4.inDeg v = 64) →
    (_hNB : ∀ q, (laneCanonSlots cf'.G (fun f => sh4.b (eArc.symm f))).nBits q < 2 ^ w) →
    (_hWires : ∀ q, (C5.p q).numIn + (C5.p q).numHid < 2 ^ w) →
    (_hOps5_le : ∑ q : cf'.G.Pos, (C5.p q).ops.length ≤
      canonRestOpos EB.kD EB.ED.Csym * numPos + sumOps) →
    (_hArgsC5 : ∀ q, ∀ op ∈ (C5.p q).ops, op.argsLen ≤ maxArgs) →
    (_hGeom : SymGraphGeomMem wm cfR bR 300 hp0) →
    (_hFG2 : FGMem wm s2Fg S2 cV cA2 300 hp0) →
    (_hFG4 : FGMem wm (wm dvCurFg) S4 cV cA4 300 hp0) →
    (_hO300 : 300 ≤ wm dvCurOpsPtr) → (_hOEnd : wm dvCurOpsPtr + 4 * numV ≤ hp0) →
    (_hOps : OpsArrMem (sh := sh4) wm (wm dvCurOpsPtr) numV cV C4 300 hp0) →
    (_hNextFg : wm dvNextFg = s2Fg) → (_hDIdxPtr : wm dvDIdxPtr = dIdxP) →
    (_hDeg4Ptr : wm dvDeg4Ptr = deg4P) → (_hHp : wm dvHeap = hp0) →
    (_hEnd : hp0 + hBnd < 2 ^ (w - 1)) →
    (_hrem : cBnd ≤ rem) →
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc (hRunCanonRestSt5 EB hpLo) wm om rem = some (wm', om, rem') ∧
      rem - cBnd ≤ rem' ∧ (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + hBnd ∧
      SymGraphMem wm' cf' (fun f => sh4.b (eArc.symm f)) (C5.congrFactors hF'.symm) hpLo ∧
      (∀ x, 32 ≤ x → x ∉ runCanonRestSt5Clobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro Rd sh4 cf' ePos eArc numV numA2 cV cA2 cA3 cA4 C5 hBnd cBnd
    hwm h300 hHp0 hV h300_dIdx hDIdx_le hDIdx h300_deg4 hDeg4_le hDeg4
    h2L'_half hArgs_half hArgsC4 hDeg4_eq hNB hWires hOps5_le hArgsC5
    hGeom hFG2 hFG4 hO300 hOEnd hOps hNextFg hDIdxPtr hDeg4Ptr hHp hEnd hrem
  have hn : 2 ≤ EB.kD := le_trans (two_le_degExp EB.s₀) EB.hkD
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hEnd_w := rst_half_lt hEnd
  let nX' := cfR.nX * 2 ^ EB.kD
  let nE := (deg4SupEdgesList EB.Dg).length
  let numA4 := (mergeExtArcList
    (fun a => (cV.symm (_root_.id ((Rd.shSubst bR Rz' ι).src (cA2 a)))).val)
    (fun a => (cV.symm (_root_.id ((Rd.shSubst bR Rz' ι).dst (cA2 a)))).val) numA2).length +
    cfR.nX * (refRestData EB.kD hn EB.Dg).padM * 2 * 2 ^ L'
  have hRd : Rd.G.d = 2 ^ EB.kD := hd
  have hV_eq : numV = nX' * 2 ^ L' := by dsimp only [numV, nX']; rw [hRd]; rfl
  have hX_le : nX' ≤ numV := by rw [hV_eq]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L')
  have hnp'_eq : cf'.G.numPos = numV := by rw [canonCfg_numPos, hV_eq]; rfl
  have hcardE : Fintype.card (deg4_matrix_net Rd.Dg Rd.d_pos).E = 4 * 2 ^ EB.kD := by
    rw [restPlan_card_E, hRd]
  have hnE_eq : nE = 4 * 2 ^ EB.kD :=
    (restToLane_nE_eq cfR EB.kD L' hn EB.Dg hd hL).symm.trans hcardE
  have hA2_le : numA2 ≤ 9 * numV := by
    dsimp only [numA2]; rw [hcardE, hRd, hV_eq]; dsimp only [nX']
    change cfR.nX * 2 ^ EB.kD * 2 ^ L' + cfR.nX * 2 ^ L' * 2 * (4 * 2 ^ EB.kD) ≤
      9 * (cfR.nX * 2 ^ EB.kD * 2 ^ L')
    exact le_of_eq (by ring)
  have hA4_eq : numA4 = numV * 64 :=
    (restToLane_numA4_eq cfR EB.kD L' hn EB.Dg hd hL bR Rz' ι cA4).trans
      (congrArg (· * 64) hV_eq.symm)
  have hsD4 : ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      (3 * (S4.outDeg (ePos.symm (canonPosEquiv cf' k)) +
        S4.inDeg (ePos.symm (canonPosEquiv cf' k))) + 3) ≤ numV * 387 := by
    refine (rst_sum_const_le (K := 387) _ fun k => ?_).trans_eq ?_
    · have := hDeg4_eq (ePos.symm (canonPosEquiv cf' k)); rw [this.1, this.2]
    · rw [← canonCfg_numPos cf', hnp'_eq]
  have hsO5 : ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (C5.p (canonPosEquiv cf' k)).ops.length ≤
      canonRestOpos EB.kD EB.ED.Csym * numPos + sumOps :=
    (Fintype.sum_equiv (canonPosEquiv cf') (fun k => (C5.p (canonPosEquiv cf' k)).ops.length)
      (fun q => (C5.p q).ops.length) (fun _ => rfl)).trans_le hOps5_le
  have hsW := (costBd_sum_op_words_le (fun k => C5.p (canonPosEquiv cf' k))
    (fun k => hArgsC5 (canonPosEquiv cf' k))).trans (Nat.mul_le_mul_left _ hsO5)
  have hHtot := rst_st5_heap_arith hV hX_le hA2_le hA4_eq hnE_eq hsD4 hsW
  have hCtot : restToLaneParamsCost nX' numV numA2 numA4 nE w + (100 +
      buildToLaneCost numA4 cf'.nX cf'.G.numPos cf'.G.d 64
        (∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (C5.p (canonPosEquiv cf' k)).ops.length)
        maxArgs w) ≤ cBnd := by
    rw [← Nat.add_assoc, hnp'_eq]; exact rst_st5_cost_arith hV hX_le hA2_le hA4_eq hnE_eq hsO5
  let s4Fg := wm dvCurFg; let oldOps := wm dvCurOpsPtr
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, _, _, _, _, h1_gr, _, h1_hp, _, _, h1_geom,
      h1_wa3, h1_wae, h1_wb3, h1_wbe, h1_ov, h1_atl, hf1⟩ :=
    evalMemStmt_hBuildRestToLaneParams (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB cfR L' hd hL bR Rz' ι hwm s2Fg s4Fg dIdxP deg4P 300 hp0 hp0 hp0
      le_rfl h0_300 le_rfl le_rfl h300_dIdx hDIdx_le hDIdx h300_deg4 hDeg4_le hDeg4
      h2L'_half hGeom hFG2 hFG4 hNextFg rfl hDIdxPtr hDeg4Ptr hHp
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_add_right _ _) hHtot) hp0) hEnd_w)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hCtot hrem))
  have h01 : hp0 ≤ w1 dvHeap := by rw [h1_hp]; exact Nat.le_add_right _ _
  have h64V_half : 64 * numV < 2 ^ (w - 1) := by
    have hc : 64 ≤ runCanonRestSt5HeapConst EB maxArgs :=
      Nat.le_trans (by decide : 64 ≤ 1828)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hVS : numV ≤ numPos + sumOps + 1 :=
      Nat.le_trans hV (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact Nat.lt_of_le_of_lt ((Nat.mul_le_mul hc hVS).trans (Nat.le_add_left _ hp0)) hEnd
  obtain ⟨w3, r3, ev23, hr23, hw3_lt, h13, h3_hi, h3_sym, hf23⟩ :=
    rst_run_toLane_tail (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf' rfl S4 ePos eArc
      (canonRestArcEquivOf_src cfR EB.kD L' hn EB.Dg hd hL bR Rz' ι)
      (canonRestArcEquivOf_dst cfR EB.kD L' hn EB.Dg hd hL bR Rz' ι)
      heqLib hLibOK C4 hF' cV cA4 hw1_lt
      h300 hHp0 h1_hp rfl h1_gr
      (hf1 _ (by decide) rst_rtl_keep_fg (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      (hf1 _ (by decide) rst_rtl_keep_ops (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      (fun x hx1 hx2 => hf1 x (Nat.le_trans (by decide) hx1)
        (rst_notMem_ge300 restToLaneParamsClobs_lt hx1) (Or.inl hx2))
      h1_geom h1_wa3 h1_wae h1_wb3 h1_wbe h1_ov h1_atl
      hFG4 hO300 hOEnd hOps hArgsC4 hArgs_half hDeg4_eq hnp'_eq hA4_eq h64V_half h2L'_half
      hNB hWires hHtot hEnd_w (rst_rem_step hCtot hrem hr1)
  refine ⟨w3, r3, hMemStmt_seq_eq hw1 hwm ev1 ev23,
    (Nat.sub_le_sub_left hCtot rem).trans
      (by rw [← Nat.sub_sub]; exact (Nat.sub_le_sub_right hr1 _).trans hr23),
    hw3_lt, Nat.le_trans h01 h13, h3_hi, h3_sym,
    fun x hx hnot hrg => ?_⟩
  exact (hf23 x hx
      (fun hm => hnot (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton.mpr hm))))
      (fun hm => hnot (List.mem_append_right _ hm))
      (rst_rg_widen hrg h01 le_rfl)).trans
    (hf1 x hx (fun hm => hnot (List.mem_append_left _ (List.mem_append_left _ hm)))
      (rst_rg_widen hrg le_rfl h13))

/-! ### Static-table range helper -/

private lemma rst_static_ranges (EB : ExplicitLaneSymBlockParams) {lib0 hp0 : ℕ}
    (h300 : 300 ≤ lib0) (hend : diagStaticEnd EB lib0 ≤ hp0) :
    (300 ≤ diagBaseD EB lib0 ∧
      diagBaseD EB lib0 + (diagS1DWords EB (diagBaseD EB lib0)).length ≤ hp0) ∧
    (300 ≤ diagDIdxP EB lib0 ∧
      diagDIdxP EB lib0 + (diagDIdxWords EB (diagDIdxP EB lib0)).length ≤ hp0) ∧
    (300 ≤ diagDeg4P EB lib0 ∧
      diagDeg4P EB lib0 + (diagDeg4Words EB (diagDeg4P EB lib0)).length ≤ hp0) := by
  have h1 : (diagS1DWords EB (diagBaseD EB lib0)).length = (diagS1DWords EB 0).length :=
    s1StaticWords_length_eq _ _ _ _
  have h2 : (diagDIdxWords EB (diagDIdxP EB lib0)).length = (diagDIdxWords EB 0).length :=
    netStaticWords_length_eq _ _ _ _ _
  have h3 : (diagDeg4Words EB (diagDeg4P EB lib0)).length = (diagDeg4Words EB 0).length :=
    deg4RefWords_length_eq _ _ _ _
  rw [h1, h2, h3]
  dsimp only [diagDeg4P, diagDIdxP, diagSixIdxP, diagBaseD, diagBase6,
    diagStaticEnd, diagStaticSize] at hend ⊢
  omega

private lemma rst_args_345 (EB0 : ExplicitLaneSymBlockParams) (L'' : ℕ)
    (cfR : CanonCfg) (hd : cfR.G.d = 2 ^ EB0.kD) (hL : cfR.G.L = EB0.kD + L'')
    (bR : cfR.G.Arc → ℕ)
    (hH' : (0 : ℝ) ≤ (EB0.H_nat : ℝ)) (hC₀ : (0 : ℝ) ≤ (EB0.ED.C0_nat : ℝ))
    {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net
        (restData EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G ⟨hd, hL⟩).Dg
        (restData EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G
          ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net
          (restData EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G ⟨hd, hL⟩).Dg
          (restData EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G
            ⟨hd, hL⟩).d_pos) a (EB0.H_nat : ℝ) (EB0.ED.C0_nat : ℝ) EB0.ED.Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm EB0.Dg (two_pow_pos_nat EB0.kD)
        (restData EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G ⟨hd, hL⟩).d_pos
        (fun a => (EB0.ED.R a).toOuterWireRealization))
    (ι : (canonRestStep EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg hH' hC₀
      (fun a => (EB0.ED.R a).toOuterWireRealization)).Idx cfR ⟨hd, hL⟩ bR)
    {lib : List TermCircuit} (libOffD : ℕ)
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[initLib.length + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cfR.G bR} (CR : CanonSymFactors (laneCanonSlots cfR.G bR) (laneToFG F) lib)
    {maxArgs : ℕ} (hArgs2 : 2 ≤ maxArgs) (hArgsD : EB0.ED.Csym ≤ maxArgs)
    (hArgsC : ∀ v, ∀ op ∈ (CR.p v).ops, op.argsLen ≤ maxArgs)
    (hArgsC2 : ∀ v, ∀ op ∈
      ((canonRestPtwC2 cfR EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg hd hL bR
        hH' hC₀ Rzs' hRzT (fun a => (EB0.ED.R a).toOuterWireRealization) hEq ι
        lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR).p v).ops,
      op.argsLen ≤ maxArgs) :
    (∀ v, ∀ op ∈
      ((canonRestPtwC3 cfR EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg hd hL bR
        hH' hC₀ Rzs' hRzT (fun a => (EB0.ED.R a).toOuterWireRealization) hEq ι
        lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR).p v).ops,
      op.argsLen ≤ maxArgs) ∧
    (∀ v, ∀ op ∈
      ((canonRestPtwC4 cfR EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg hd hL bR
        hH' hC₀ Rzs' hRzT (fun a => (EB0.ED.R a).toOuterWireRealization) hEq ι
        lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR).p v).ops,
      op.argsLen ≤ maxArgs) ∧
    (∀ q, ∀ op ∈
      ((canonRestPtwC5 cfR EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg hd hL bR
        hH' hC₀ Rzs' hRzT (fun a => (EB0.ED.R a).toOuterWireRealization) hEq ι
        lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR).p q).ops,
      op.argsLen ≤ maxArgs) := by
  let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
  let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨hd, hL⟩
  let Rz := fun a => (EB0.ED.R a).toOuterWireRealization
  let Rz' := transportRz hd.symm EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos Rz
  let C2 := canonRestPtwC2 cfR EB0.kD L'' hn EB0.Dg hd hL bR hH' hC₀ Rzs' hRzT Rz
    hEq ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
  let C3 := canonRestPtwC3 cfR EB0.kD L'' hn EB0.Dg hd hL bR hH' hC₀ Rzs' hRzT Rz
    hEq ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
  have hdg := canonRest_deg_bounds cfR EB0.kD L'' hn EB0.Dg hd hL bR Rz' ι
  have hwd := canonRest_width_bounds cfR EB0.kD L'' hn EB0.Dg hd hL bR hH' hC₀ Rz' ι
  have B3 := flatStepBound_merge (canonRestPtwS2 cfR EB0.kD L'' hn EB0.Dg hd hL bR hH' hC₀ Rz ι)
    _root_.id (canonRestPtwCh3 Rd) (fun _ => List.nodup_singleton _)
    (fun _ x => List.mem_singleton.mpr (Subtype.ext x.2)) lib 2 hLibOK (Fst := 1)
    (fun _ => le_rfl) hdg.2.2.1 hdg.2.2.2.1 hwd.2.1
  have h3 : ∀ v, ∀ op ∈ (C3.p v).ops, op.argsLen ≤ maxArgs :=
    B3.argsLen_le heqLib hLibOK C2 hArgs2 hArgs2 hArgsC2
  have B4 := flatStepBound_padZero (canonRestPtwS3 cfR EB0.kD L'' hn EB0.Dg hd hL bR hH' hC₀ Rz ι)
    (CanonRestPadArc cfR EB0.kD L'' hn EB0.Dg)
    (canonRestPadSrc cfR EB0.kD L'' hn EB0.Dg hd hL)
    (canonRestPadDst cfR EB0.kD L'' hn EB0.Dg hd hL)
    (canonRestPadOutList cfR EB0.kD L'' hn EB0.Dg hd hL)
    (canonRestPadOutList_nodup cfR EB0.kD L'' hn EB0.Dg hd hL)
    (canonRestPadOutList_mem cfR EB0.kD L'' hn EB0.Dg hd hL)
    (canonRestPadInList cfR EB0.kD L'' hn EB0.Dg hd hL)
    (canonRestPadInList_nodup cfR EB0.kD L'' hn EB0.Dg hd hL)
    (canonRestPadInList_mem cfR EB0.kD L'' hn EB0.Dg hd hL)
    lib 2 hLibOK hdg.2.2.2.2.1 hdg.2.2.2.2.2.1 hwd.2.2.1
  have h4 : ∀ v, ∀ op ∈ ((canonRestPtwC4 cfR EB0.kD L'' hn EB0.Dg hd hL bR hH' hC₀ Rzs' hRzT Rz
      hEq ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR).p v).ops,
      op.argsLen ≤ maxArgs :=
    B4.argsLen_le heqLib hLibOK C3 hArgs2 hArgs2 h3
  have h5 : ∀ q, ∀ op ∈ ((canonRestPtwC5 cfR EB0.kD L'' hn EB0.Dg hd hL bR hH' hC₀ Rzs' hRzT Rz
      hEq ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR).p q).ops,
      op.argsLen ≤ maxArgs := fun q op hop =>
    canonRestCompilePtw_argsLen_le cfR EB0.kD L'' hn EB0.Dg hd hL bR hH' hC₀ Rzs' hRzT Rz hEq
      ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR hArgs2 hArgsD hArgsC q op hop
  exact ⟨h3, h4, h5⟩

private lemma rst_run_post_st5 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB0 : ExplicitLaneSymBlockParams) (L'' : ℕ)
    (cf0 : CanonCfg) (hd0 : cf0.G.d = 2 ^ degExp EB0.s₀) (hL0 : cf0.G.L = EB0.kD + L'')
    (bR : (canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0).G.Arc → ℕ)
    (ι : (γ : (restData EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg
        (canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0).G
        ⟨rfl, rfl⟩).TieGrp) →
      {q // q ∈ (EB0.ED.R (fun ih =>
        (restData EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg
          (canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0).G
          ⟨rfl, rfl⟩).tieWd (RestorationData.zeroSt _ bR) γ ih.1 ih.2)).admitted})
    {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[initLib.length + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < (compileLib (S1Inst.s1Lib EB0.ED.P)).length),
      lib[initLib.length + basicLibLen + (bridge_normalizeExplicitParams EB0).lib₆.length + i]? =
        some (compileLib (S1Inst.s1Lib EB0.ED.P))[i])
    {F : LaneFactors
      (canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0).G bR}
    (CR : CanonSymFactors (laneCanonSlots _ bR) (laneToFG F) lib)
    {hpLo hp3 s2Fg lib0 numPos sumOps maxArgs r3 : ℕ} {w3 om : ℕ → ℕ}
    (hw3_lt : ∀ z, w3 z < 2 ^ w) (h300 : 300 ≤ hpLo) (hHp3 : hpLo ≤ hp3)
    (hDI3 : 300 ≤ diagDIdxP (bridge_normalizeExplicitParams EB0) lib0)
    (hDIe : diagDIdxP (bridge_normalizeExplicitParams EB0) lib0 +
      (diagDIdxWords (bridge_normalizeExplicitParams EB0)
        (diagDIdxP (bridge_normalizeExplicitParams EB0) lib0)).length ≤ hp3)
    (hD43 : 300 ≤ diagDeg4P (bridge_normalizeExplicitParams EB0) lib0)
    (hD4e : diagDeg4P (bridge_normalizeExplicitParams EB0) lib0 +
      (diagDeg4Words (bridge_normalizeExplicitParams EB0)
        (diagDeg4P (bridge_normalizeExplicitParams EB0) lib0)).length ≤ hp3)
    (hStat3 : StaticPackMemOK (bridge_normalizeExplicitParams EB0) lib0
      (diagBase6 (bridge_normalizeExplicitParams EB0) lib0)
      (diagBaseD (bridge_normalizeExplicitParams EB0) lib0)
      (diagSixIdxP (bridge_normalizeExplicitParams EB0) lib0)
      (diagDIdxP (bridge_normalizeExplicitParams EB0) lib0)
      (diagDeg4P (bridge_normalizeExplicitParams EB0) lib0) w3)
    (h2L'_half : 2 ^ L'' < 2 ^ (w - 1)) (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hNextFg : w3 dvNextFg = s2Fg)
    (hDIdxPtr : w3 dvDIdxPtr = diagDIdxP (bridge_normalizeExplicitParams EB0) lib0)
    (hDeg4Ptr : w3 dvDeg4Ptr = diagDeg4P (bridge_normalizeExplicitParams EB0) lib0)
    (hHp : w3 dvHeap = hp3)
    (hEnd : hp3 + runCanonRestSt5HeapConst (bridge_normalizeExplicitParams EB0) maxArgs *
      (numPos + sumOps + 1) < 2 ^ (w - 1))
    (hrem : runCanonRestSt5CostConst (bridge_normalizeExplicitParams EB0) maxArgs *
      (numPos + sumOps + 1) * (w + 1) ^ 2 ≤ r3) :
    let EB := bridge_normalizeExplicitParams EB0
    let cfR := canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let Rz := fun a' => (EB0.ED.R a').toOuterWireRealization
    let libOffD := initLib.length + basicLibLen + EB.lib₆.length
    let S2 := canonRestPtwS2 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀' Rz ι
    let S4 := canonRestPtwS4 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀' Rz ι
    let C4 := canonRestPtwC4 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
      EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀) Rz
      (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
      ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
    let C5 := canonRestPtwC5 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
      EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀) Rz
      (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
      ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
    let numV := cfR.nX * Rd.G.d * 2 ^ L''
    let cV := restNPosEquiv Rd cfR.eX
    let cA2 := substArcEquiv (N := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD))
      (restTieNonDemEquiv Rd bR Rz cfR.eX) (restTieGrpEquiv' Rd cfR.eX)
    let cA3 := mergeExtArcEquiv (sh := Rd.shSubst bR Rz ι) cA2 cV _root_.id
    let cA4 := padZeroArcEquiv cA3 (restPadArcEquiv cfR EB0.kD L'' hn EB0.Dg)
    let τr := canonRestStep EB0.kD L'' hn EB0.Dg EB.hH' EB.hC₀' Rz
    numV ≤ numPos →
    (∀ v, ∀ op ∈ (C4.p v).ops, op.argsLen ≤ maxArgs) →
    (∀ v, S4.outDeg v = 64 ∧ S4.inDeg v = 64) →
    (∀ q, (laneCanonSlots (canonNewGraph cfR EB0.kD L'' hn EB0.Dg rfl rfl)
      (canonRestoredB cfR EB0.kD L'' hn EB0.Dg rfl rfl bR Rz ι)).nBits q < 2 ^ w) →
    (∀ q, (C5.p q).numIn + (C5.p q).numHid < 2 ^ w) →
    ∑ q, (C5.p q).ops.length ≤ canonRestOpos EB0.kD EB0.ED.Csym * numPos + sumOps →
    (∀ q, ∀ op ∈ (C5.p q).ops, op.argsLen ≤ maxArgs) →
    SymGraphGeomMem w3 cfR bR 300 hp3 →
    FGMem w3 s2Fg S2 cV cA2 300 hp3 →
    FGMem w3 (w3 dvCurFg) S4 cV cA4 300 hp3 →
    300 ≤ w3 dvCurOpsPtr → w3 dvCurOpsPtr + 4 * numV ≤ hp3 →
    OpsArrMem (sh := canonRestPadShapeOf cfR EB0.kD L'' hn EB0.Dg rfl rfl bR Rz ι)
      w3 (w3 dvCurOpsPtr) numV cV C4 300 hp3 →
    ∃ (w4 : ℕ → ℕ) (r4 : ℕ),
      evalMemStmt w R A u Dc (hRunCanonRestSt5 EB hpLo) w3 om r3 = some (w4, om, r4) ∧
      r3 - runCanonRestSt5CostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2 ≤ r4 ∧
      (∀ z, w4 z < 2 ^ w) ∧ hp3 ≤ w4 dvHeap ∧
      w4 dvHeap ≤ hp3 + runCanonRestSt5HeapConst EB maxArgs * (numPos + sumOps + 1) ∧
      SymGraphMem w4 (τr.next cfR ⟨rfl, rfl⟩ bR ι) (τr.b' cfR ⟨rfl, rfl⟩ bR ι)
        (canonRestCompilePtw cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
          EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀) Rz
          (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
          ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR) hpLo ∧
      (∀ x, 32 ≤ x → x ∉ runCanonRestSt5Clobs →
        (x < hp3 ∨ w4 dvHeap ≤ x) → w4 x = w3 x) := by
  intro EB cfR hn Rd Rz libOffD S2 S4 C4 C5 numV cV cA2 cA3 cA4 τr
    hV hA4 hd4 hNB hW5 hO5 hA5 hG4 hFG2 hFG4 hO3 hOE hOps4
  exact rst_run_st5 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
    hw EB cfR L'' rfl rfl bR Rz ι S4 heqLib hLibOK C4
    (canonRest_st5_hF' cfR EB0.kD L'' hn EB0.Dg rfl rfl bR Rz ι F)
    hw3_lt h300 hHp3 hV hDI3 hDIe hStat3.dIdx_eq hD43 hD4e hStat3.deg4_eq
    h2L'_half hArgs_half hA4 hd4 hNB hW5 hO5 hA5 hG4 hFG2 hFG4 hO3 hOE hOps4
    hNextFg hDIdxPtr hDeg4Ptr hHp hEnd hrem

/-! ### Main accepting and rejecting theorems for `hRunCanonRest` -/

lemma evalMemStmt_hRunCanonRest {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB0 : ExplicitLaneSymBlockParams) (L'' : ℕ)
    (cf0 : CanonCfg) (hd0 : cf0.G.d = 2 ^ degExp EB0.s₀) (hL0 : cf0.G.L = EB0.kD + L'') :
    let EB := bridge_normalizeExplicitParams EB0
    let cfR := canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
    let S_rn := deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat
    let Rz := fun a' => (EB0.ED.R a').toOuterWireRealization
    let libOffD := initLib.length + basicLibLen + EB.lib₆.length
    ∀ (bR : cfR.G.Arc → ℕ)
      (ι : (γ : Rd.TieGrp) →
        {q // q ∈ (EB0.ED.R
          (fun ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2)).admitted})
      {lib : List TermCircuit}
      (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
      (hLibOK : LibTrieOK lib [])
      (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
        lib[initLib.length + i]? = some (compileLib basicLib)[i])
      (hLibD : ∀ i (hi : i < (compileLib (S1Inst.s1Lib EB0.ED.P)).length),
        lib[libOffD + i]? = some (compileLib (S1Inst.s1Lib EB0.ED.P))[i])
      {F : LaneFactors cfR.G bR}
      (CR : CanonSymFactors (laneCanonSlots cfR.G bR) (laneToFG F) lib)
      {bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 lib0 eqPtr cp ce : ℕ}
      {wm om : ℕ → ℕ} (_hwm : ∀ z, wm z < 2 ^ w)
      (_h300 : 300 ≤ hpLo) (_hHp0 : hpLo ≤ hp0)
      (_hNP : cfR.G.numPos ≤ numPos)
      (_hSumOps : ∑ v : cfR.G.Pos, (CR.p v).ops.length ≤ sumOps)
      (_hArgs2 : 2 ≤ maxArgs) (_hArgsD : EB0.ED.Csym ≤ maxArgs)
      (_hArgsC : ∀ v, ∀ op ∈ (CR.p v).ops, op.argsLen ≤ maxArgs)
      (_hArgs_half : maxArgs < 2 ^ (w - 1))
      (_hW : maxWidth bR ≤ maxW) (_hHid : ∀ v, (CR.p v).numHid ≤ maxHid)
      (_hL_w : EB0.kD + L'' < w) (_h2L'_half : 2 ^ L'' < 2 ^ (w - 1))
      (_hbS_w : bBitsS ≤ w) (_hbE_w : bBitsE ≤ w)
      (_hs1_w : s1FrameSize Nw EB0.ED.P < 2 ^ w)
      (_hdeg4_half : 1 + 73 * 2 ^ EB0.kD < 2 ^ (w - 1))
      (_hWires_w : runCanonRestWireConst EB0 * (maxW + 1) ^ 3 + maxHid < 2 ^ w)
      (_hEO : S1EmitOK S_rn EB0.ED libOffD w maxW maxWc)
      (_h300_lib0 : 300 ≤ lib0) (_hStatEnd : diagStaticEnd EB lib0 ≤ hp0)
      (_hStat : StaticPackMemOK EB lib0 (diagBase6 EB lib0) (diagBaseD EB lib0)
        (diagSixIdxP EB lib0) (diagDIdxP EB lib0) (diagDeg4P EB lib0) wm)
      (_hEq300 : 300 ≤ eqPtr) (_hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
      (_hEq : CanonEquivMemOK EB eqPtr wm)
      (_hS : SymGraphMem wm cfR bR CR hpLo)
      (_hcp300 : 300 ≤ cp) (_hcp_le : cp ≤ ce) (_hce_hp0 : ce ≤ hp0)
      (_hW_slot : wm dvW = w) (_hEqPtr : wm dvEqTblPtr = eqPtr)
      (_hDTbl : wm dvDTbl = diagBaseD EB lib0)
      (_hDIdxPtr : wm dvDIdxPtr = diagDIdxP EB lib0)
      (_hDeg4Ptr : wm dvDeg4Ptr = diagDeg4P EB lib0)
      (_hCP : wm dvChoicePtr = cp) (_hCE : wm dvChoiceEnd = ce) (_hHp : wm dvHeap = hp0)
      (_hAllGood : ∀ γ : Fin (cfR.nX * 2 ^ Rd.L' * 2),
        substIterGood S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX)
          (fun γ' ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ' ih.1 ih.2)
          wm cp ce bBitsS bBitsE γ)
      (_hChoiceEq : ∀ γ : Fin (cfR.nX * 2 ^ Rd.L' * 2),
        let q := decodeSubstChoice wm cp bBitsS bBitsE (Fintype.card Nw.E) γ.val
        (ι (restTieGrpEquiv' Rd cfR.eX γ)).1 = (q.1, fun e => q.2 (eIdx Nw e)))
      (_hEnd : hp0 + runCanonRestHeapSz EB numPos sumOps maxArgs < 2 ^ (w - 1))
      {rem : ℕ} (_hrem : runCanonRestCost EB numPos sumOps maxArgs w ≤ rem),
      let τr := canonRestStep EB0.kD L'' hn EB0.Dg EB.hH' EB.hC₀' Rz
      let numΓ := cfR.nX * 2 ^ Rd.L' * 2
      ∃ wm' rem',
        evalMemStmt w R A u Dc (hRunCanonRest EB bBitsS bBitsE maxArgs hpLo) wm om rem =
          some (wm', om, rem') ∧
        rem - runCanonRestCost EB numPos sumOps maxArgs w ≤ rem' ∧
        (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧
        wm' dvHeap ≤ hp0 + runCanonRestHeapSz EB numPos sumOps maxArgs ∧
        wm' dvChoicePtr = cp + numΓ * (bBitsS + Fintype.card Nw.E * bBitsE) ∧
        SymGraphMem wm' (τr.next cfR ⟨rfl, rfl⟩ bR ι) (τr.b' cfR ⟨rfl, rfl⟩ bR ι)
          (canonRestCompilePtw cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
            EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀) Rz
            (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
            ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR) hpLo ∧
        (∀ x, 32 ≤ x → x ∉ runCanonRestClobs →
          (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro EB cfR hn Rd Nw S_rn Rz libOffD bR ι lib heqLib hLibOK hLibB hLibD F CR
    bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 lib0 eqPtr cp ce
    wm om hwm h300 hHp0 hNP hSumOps hArgs2 hArgsD hArgsC hArgs_half hW hHid
    hL_w h2L'_half hbS_w hbE_w hs1_w hdeg4_half hWires_w hEO h300_lib0 hStatEnd hStat
    hEq300 hEqEnd hEq hS hcp300 hcp_le hce_hp0 hW_slot hEqPtr hDTbl hDIdxPtr hDeg4Ptr
    hCP hCE hHp hAllGood hChoiceEq hEnd rem hrem τr numΓ
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  obtain ⟨⟨hB3, hBe⟩, ⟨hDI3, hDIe⟩, ⟨hD43, hD4e⟩⟩ := rst_static_ranges EB h300_lib0 hStatEnd
  let S := numPos + sumOps + 1
  let H1 := runCanonRestPreHeapSz EB numPos sumOps maxArgs
  let H3 := runCanonRestSt3HeapConst EB maxArgs * S
  let H4 := runCanonRestSt4HeapConst EB maxArgs * S
  let H5 := runCanonRestSt5HeapConst EB maxArgs * S
  let C1c := runCanonRestPreCost EB numPos sumOps maxArgs w
  let C3c := runCanonRestSt3CostConst EB maxArgs * S * (w + 1) ^ 2
  let C4c := runCanonRestSt4CostConst EB maxArgs * S * (w + 1) ^ 2
  let C5c := runCanonRestSt5CostConst EB maxArgs * S * (w + 1) ^ 2
  have hHsp : H1 + (H3 + (H4 + H5)) = runCanonRestHeapSz EB numPos sumOps maxArgs := by
    dsimp only [H1, H3, H4, H5, runCanonRestPreHeapSz, runCanonRestHeapSz,
      runCanonRestHeapConst, S]; ring
  have hCsp : C1c + (C3c + (C4c + C5c)) = runCanonRestCost EB numPos sumOps maxArgs w := by
    dsimp only [C1c, C3c, C4c, C5c, runCanonRestPreCost, runCanonRestCost,
      runCanonRestCostConst, S]; ring
  have hdeg2_half : 1 + 10 * 2 ^ EB0.kD < 2 ^ (w - 1) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) 1) hdeg4_half
  -- Moves 1-2
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h01, h1_hi, h1_cp, h1_nfg, hFG2, hO2_3, hO2_e, hOps2,
      hG2, hArgsC2, hf1⟩ :=
    evalMemStmt_hRunCanonRestPre (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB0 L'' cf0 hd0 hL0 bR ι libOffD heqLib hLibOK hLibB hLibD CR hwm
      h300 hHp0 hNP hSumOps hArgs2 hArgsD hArgsC hArgs_half hW hHid hL_w hbS_w hbE_w
      hs1_w hdeg2_half hWires_w hEO hStat.s1DOK hB3 hBe hEq300 hEqEnd hEq hS
      hcp300 hcp_le hce_hp0 hW_slot hEqPtr hDTbl hCP hCE hHp hAllGood hChoiceEq
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left ((Nat.le_add_right _ _).trans_eq hHsp) hp0) hEnd)
      (Nat.le_trans ((Nat.le_add_right _ _).trans_eq hCsp) hrem)
  let hp1 := w1 dvHeap; let s2Fg := w1 dvCurFg
  have h1_300 : 300 ≤ hp1 := Nat.le_trans h0_300 h01
  have hr1_ok : C3c + (C4c + C5c) ≤ r1 := rst_rem_step (le_of_eq hCsp) hrem hr1
  -- Pure bounds for Moves 3-5
  have hdg := canonRest_deg_bounds cfR EB0.kD L'' hn EB0.Dg rfl rfl bR Rz ι
  have hnt := canonRest_nBits_tau_bounds cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
    Rz ι lib 2 hLibOK
  have hd4_eq := canonRestS4_deg_eq cfR EB0.kD L'' hn EB0.Dg rfl rfl bR Rz ι
  obtain ⟨_, hC3_w, hC4_w, hC5_w, hO3_le, hO4_le, hO5_le, h3W_WB⟩ :=
    runCanonRest_all_bounds EB0 cfR L'' rfl rfl bR EB.hH' EB.hC₀'
      EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀)
      (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
      ι libOffD heqLib hLibOK hLibB hLibD CR hNP hSumOps hW hHid
  have h3W_lt : 3 * (1 + 10 * 2 ^ EB0.kD) *
      (restWidthConst EB0.kD (EB0.H_nat : ℝ) (EB0.ED.C0_nat : ℝ) * (maxWidth bR + 1)) < 2 ^ w :=
    Nat.lt_of_le_of_lt h3W_WB hWires_w
  have h2W_lt : 2 * (1 + 10 * 2 ^ EB0.kD) *
      (restWidthConst EB0.kD (EB0.H_nat : ℝ) (EB0.ED.C0_nat : ℝ) * (maxWidth bR + 1)) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))) h3W_lt
  let S2 := canonRestPtwS2 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀' Rz ι
  let S3 := canonRestPtwS3 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀' Rz ι
  let S4 := canonRestPtwS4 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀' Rz ι
  let C2 := canonRestPtwC2 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
    EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀) Rz
    (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
    ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
  let C3 := canonRestPtwC3 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
    EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀) Rz
    (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
    ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
  let C4 := canonRestPtwC4 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
    EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀) Rz
    (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
    ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
  obtain ⟨hArgsC3, hArgsC4, hArgsC5⟩ :=
    rst_args_345 EB0 L'' cfR rfl rfl bR EB.hH' EB.hC₀'
      EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀)
      (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
      ι libOffD heqLib hLibOK hLibB hLibD CR hArgs2 hArgsD hArgsC hArgsC2
  let numV := cfR.nX * Rd.G.d * 2 ^ L''
  let cV := restNPosEquiv Rd cfR.eX
  let cA2 := substArcEquiv (N := Nw) (restTieNonDemEquiv Rd bR Rz cfR.eX)
    (restTieGrpEquiv' Rd cfR.eX)
  have hV_le : numV ≤ numPos := by
    refine Nat.le_trans (le_of_eq ?_) hNP
    rw [canonCfg_numPos]; change cfR.nX * 2 ^ EB0.kD * 2 ^ L'' = cfR.nX * 2 ^ (EB0.kD + L'')
    rw [pow_add]; ring
  have hA2_le : cfR.nX * Rd.G.d * 2 ^ Rd.L' + numΓ * Fintype.card Nw.E ≤ 9 * numV := by
    rw [restPlan_card_E]
    change cfR.nX * 2 ^ EB0.kD * 2 ^ L'' + cfR.nX * 2 ^ L'' * 2 * (4 * 2 ^ EB0.kD) ≤
      9 * (cfR.nX * 2 ^ EB0.kD * 2 ^ L'')
    exact le_of_eq (by ring)
  -- Move 3
  have hEnd3_le : hp1 + H3 + (H4 + H5) ≤ hp0 + runCanonRestHeapSz EB numPos sumOps maxArgs :=
    (Nat.add_le_add_right (Nat.add_le_add_right h1_hi H3) _).trans_eq (by
      rw [← hHsp]; ring)
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h12, h2_hi, hFG3, hO3_3, hO3_e, hOps3, hf2⟩ :=
    rst_run_st3 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB S2 (canonRestPtwCh3 Rd) (fun _ => rfl)
      (fun _ => List.nodup_singleton _) (fun _ x => List.mem_singleton.mpr (Subtype.ext x.2))
      heqLib hLibOK C2 cV cA2 hw1_lt h300 (Nat.le_trans hHp0 h01) hV_le hA2_le
      hArgs2 hArgs_half hArgsC2
      (fun v => ⟨hdg.2.2.1 v, hdg.2.2.2.1 v⟩)
      (fun v => ⟨hdg.2.2.2.2.1 v, hdg.2.2.2.2.2.1 v⟩) hdeg2_half
      (fun v => Nat.lt_of_le_of_lt (hnt.2.1 v) h3W_lt)
      (fun v => Nat.lt_of_le_of_lt (hC3_w v) hWires_w) hO3_le hArgsC3
      (fgMem_mono h300 le_rfl hFG2) hO2_3 hO2_e
      (opsArrMem_mono (sh := (Rd.tieShape bR).substShape (Rd.tiePl bR Rz) ι) cV h300 le_rfl hOps2)
      rfl (Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans hEnd3_le) hEnd)
      (Nat.le_trans (Nat.le_add_right _ _) hr1_ok)
  let hp2 := w2 dvHeap
  have h2_300 : 300 ≤ hp2 := Nat.le_trans h1_300 h12
  have h02 : hp0 ≤ hp2 := Nat.le_trans h01 h12
  have hr2_ok : C4c + C5c ≤ r2 := rst_rem_step le_rfl hr1_ok hr2
  have h1_mem0 : ∀ x, 300 ≤ x → x < hp0 → w1 x = wm x := fun x hx1 hx2 =>
    hf1 x (Nat.le_trans (by decide) hx1)
      (rst_notMem_ge300 (fun y hy => (runCanonRestPreClobs_ok y hy).2.1) hx1) (Or.inl hx2)
  have h2_mem1 : ∀ x, 300 ≤ x → x < hp1 → w2 x = w1 x := fun x hx1 hx2 =>
    hf2 x (Nat.le_trans (by decide) hx1)
      (rst_notMem_ge300 (fun y hy => (rst_st3_ok y hy).2.1) hx1) (Or.inl hx2)
  have h1_k : ∀ s, 32 ≤ s → s < 300 → s ∈ runCanonRestPreKeepList → w1 s = wm s :=
    fun s h1 h2 hk => hf1 s h1 (fun hm => (runCanonRestPreClobs_ok s hm).2.2 hk)
      (Or.inl (Nat.lt_of_lt_of_le h2 h0_300))
  have h2_k : ∀ s, 32 ≤ s → s < 300 → s ∈ rstMidKeep → w2 s = w1 s :=
    fun s h1 h2 hk => hf2 s h1 (fun hm => (rst_st3_ok s hm).2.2 hk)
      (Or.inl (Nat.lt_of_lt_of_le h2 h1_300))
  have hG3 : SymGraphGeomMem w2 cfR bR 300 hp2 := by
    refine runCanonRest_geomMem_frame (runCanonRest_geomMem_mono h300 le_rfl hG2) h12
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ h2_mem1 <;> exact h2_k _ (by decide) (by decide) (by decide)
  have hStat2 := staticPackMemOK_frame EB lib0 (Nat.le_trans (by decide) h300_lib0) hStat
    fun x hx1 hx2 =>
      let h3 := Nat.le_trans h300_lib0 hx1
      let hl := Nat.lt_of_lt_of_le hx2 hStatEnd
      (h2_mem1 x h3 (Nat.lt_of_lt_of_le hl h01)).trans (h1_mem0 x h3 hl)
  -- Move 4
  have hEnd4_le : hp2 + H4 + H5 ≤ hp0 + runCanonRestHeapSz EB numPos sumOps maxArgs :=
    rst_add3_assoc_le h2_hi hEnd3_le
  let cA3 := mergeExtArcEquiv (sh := Rd.shSubst bR Rz ι) cA2 cV _root_.id
  obtain ⟨w3, r3, ev3, hr3, hw3_lt, h23, h3_hi, hFG4, hO4_3, hO4_e, hOps4, hf3⟩ :=
    rst_run_st4 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB cfR L'' rfl rfl bR Rz ι S3 heqLib hLibOK C3 cA3 hw2_lt
      h300 (Nat.le_trans hHp0 h02) hV_le hD43 (Nat.le_trans hD4e h02) hStat2.deg4_eq
      h2L'_half hArgs_half hArgsC3 (fun v => ⟨hdg.2.2.2.2.1 v, hdg.2.2.2.2.2.1 v⟩) hdeg4_half
      (fun v => Nat.lt_of_le_of_lt (hnt.2.2.1 v) h2W_lt)
      (fun v => Nat.lt_of_le_of_lt (hC4_w v) hWires_w) hO4_le hArgsC4
      hFG3 hO3_3 hO3_e hOps3 hG3.1 hG3.2.2.1
      ((h2_k _ (by decide) (by decide) (by decide)).trans
        ((h1_k _ (by decide) (by decide) (by decide)).trans hDeg4Ptr))
      rfl (Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans hEnd4_le) hEnd)
      (Nat.le_trans (Nat.le_add_right _ _) hr2_ok)
  let hp3 := w3 dvHeap
  have h3_300 : 300 ≤ hp3 := Nat.le_trans h2_300 h23
  have h03 : hp0 ≤ hp3 := Nat.le_trans h02 h23
  have h13 : hp1 ≤ hp3 := Nat.le_trans h12 h23
  have hr3_ok : C5c ≤ r3 := rst_rem_step le_rfl hr2_ok hr3
  have h3_mem2 : ∀ x, 300 ≤ x → x < hp2 → w3 x = w2 x := fun x hx1 hx2 =>
    hf3 x (Nat.le_trans (by decide) hx1)
      (rst_notMem_ge300 (fun y hy => (rst_st4_ok y hy).2.1) hx1) (Or.inl hx2)
  have h3_k : ∀ s, 32 ≤ s → s < 300 → s ∈ rstMidKeep → w3 s = w2 s :=
    fun s h1 h2 hk => hf3 s h1 (fun hm => (rst_st4_ok s hm).2.2 hk)
      (Or.inl (Nat.lt_of_lt_of_le h2 h2_300))
  have hG4 : SymGraphGeomMem w3 cfR bR 300 hp3 := by
    refine runCanonRest_geomMem_frame hG3 h23 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ h3_mem2 <;>
      exact h3_k _ (by decide) (by decide) (by decide)
  have hFG2_3 : FGMem w3 s2Fg S2 cV cA2 300 hp3 :=
    fgMem_mono le_rfl h13 (fgMem_frame (fgMem_mono h300 le_rfl hFG2) fun x hx1 hx2 =>
      (h3_mem2 x hx1 (Nat.lt_of_lt_of_le hx2 h12)).trans (h2_mem1 x hx1 hx2))
  have hStat3 := staticPackMemOK_frame EB lib0 (Nat.le_trans (by decide) h300_lib0) hStat2
    fun x hx1 hx2 => h3_mem2 x (Nat.le_trans h300_lib0 hx1)
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx2 hStatEnd) h02)
  -- Move 5
  have hEnd5_le : hp3 + H5 ≤ hp0 + runCanonRestHeapSz EB numPos sumOps maxArgs :=
    (Nat.add_le_add_right h3_hi H5).trans hEnd4_le
  obtain ⟨w4, r4, ev4, hr4, hw4_lt, h34, h4_hi, hSym4, hf4⟩ :=
    rst_run_post_st5 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB0 L'' cf0 hd0 hL0 bR ι heqLib hLibOK hLibB hLibD CR
      hw3_lt h300 (Nat.le_trans hHp0 h03)
      hDI3 (Nat.le_trans hDIe h03) hD43 (Nat.le_trans hD4e h03) hStat3
      h2L'_half hArgs_half
      ((h3_k _ (by decide) (by decide) (by decide)).trans
        ((h2_k _ (by decide) (by decide) (by decide)).trans h1_nfg))
      ((h3_k _ (by decide) (by decide) (by decide)).trans
        ((h2_k _ (by decide) (by decide) (by decide)).trans
          ((h1_k _ (by decide) (by decide) (by decide)).trans hDIdxPtr)))
      ((h3_k _ (by decide) (by decide) (by decide)).trans
        ((h2_k _ (by decide) (by decide) (by decide)).trans
          ((h1_k _ (by decide) (by decide) (by decide)).trans hDeg4Ptr)))
      rfl (Nat.lt_of_le_of_lt hEnd5_le hEnd) hr3_ok
      hV_le hArgsC4 hd4_eq
      (fun q => Nat.lt_of_le_of_lt (hnt.2.2.2 q) h2W_lt)
      (fun q => Nat.lt_of_le_of_lt (hC5_w q) hWires_w) hO5_le hArgsC5
      hG4 hFG2_3 hFG4 hO4_3 hO4_e hOps4
  have h4_cp : w4 dvChoicePtr = cp + numΓ * (bBitsS + Fintype.card Nw.E * bBitsE) :=
    (hf4 _ (by decide) (fun hm => (rst_st5_ok _ hm).2.2 (by decide))
      (Or.inl (Nat.lt_of_lt_of_le (by decide) h3_300))).trans
      ((h3_k _ (by decide) (by decide) (by decide)).trans
        ((h2_k _ (by decide) (by decide) (by decide)).trans h1_cp))
  refine ⟨w4, r4,
    hMemStmt_seq_eq hw1 hwm ev1
      (hMemStmt_seq_eq hw1 hw1_lt ev2 (hMemStmt_seq_eq hw1 hw2_lt ev3 ev4)),
    rst_rem_fin4 (le_of_eq hCsp) hr1 hr2 hr3 hr4, hw4_lt,
    Nat.le_trans h03 h34, Nat.le_trans h4_hi hEnd5_le, h4_cp, hSym4,
    fun x hx hnot hrg => ?_⟩
  have hn1 : x ∉ runCanonRestPreClobs := fun hm => hnot (List.mem_append_left _ hm)
  have hnp : x ∉ runCanonRestPostClobs := fun hm => hnot (List.mem_append_right _ hm)
  have hn2 : x ∉ runCanonRestSt3Clobs := fun hm =>
    hnp (List.mem_append_left _ (List.mem_append_left _ hm))
  have hn3 : x ∉ runCanonRestSt4Clobs := fun hm =>
    hnp (List.mem_append_left _ (List.mem_append_right _ hm))
  have hn4 : x ∉ runCanonRestSt5Clobs := fun hm => hnp (List.mem_append_right _ hm)
  exact (hf4 x hx hn4 (rst_rg_widen hrg h03 le_rfl)).trans
    ((hf3 x hx hn3 (rst_rg_widen hrg h02 h34)).trans
      ((hf2 x hx hn2 (rst_rg_widen hrg h01 (Nat.le_trans h23 h34))).trans
        (hf1 x hx hn1 (rst_rg_widen hrg le_rfl (Nat.le_trans h13 h34)))))

end

lemma evalRStmt_hRunCanonRest_reject {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB0 : ExplicitLaneSymBlockParams) (L'' : ℕ)
    (cf0 : CanonCfg) (hd0 : cf0.G.d = 2 ^ degExp EB0.s₀) (hL0 : cf0.G.L = EB0.kD + L'') :
    let EB := bridge_normalizeExplicitParams EB0
    let cfR := canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
    let S_rn := deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat
    let libOffD := initLib.length + basicLibLen + EB.lib₆.length
    ∀ (bR : cfR.G.Arc → ℕ) {lib : List TermCircuit}
      (_heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
      (_hLibOK : LibTrieOK lib [])
      (_hLibB : ∀ i (hi : i < (compileLib basicLib).length),
        lib[initLib.length + i]? = some (compileLib basicLib)[i])
      {F : LaneFactors cfR.G bR}
      (CR : CanonSymFactors (laneCanonSlots cfR.G bR) (laneToFG F) lib)
      {bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 lib0 eqPtr cp ce : ℕ}
      (m : SeqMachine) (rk rem : ℕ)
      (_hp : m.padded = false) (_hh : m.halted = none) (_hz : m.regs rZeroReg = 0)
      (_hwm : ∀ z, m.workMem z < 2 ^ w)
      (_h300 : 300 ≤ hpLo) (_hHp0 : hpLo ≤ hp0)
      (_hNP : cfR.G.numPos ≤ numPos)
      (_hSumOps : ∑ v : cfR.G.Pos, (CR.p v).ops.length ≤ sumOps)
      (_hArgs2 : 2 ≤ maxArgs) (_hArgsC : ∀ v, ∀ op ∈ (CR.p v).ops, op.argsLen ≤ maxArgs)
      (_hArgs_half : maxArgs < 2 ^ (w - 1))
      (_hW : maxWidth bR ≤ maxW) (_hHid : ∀ v, (CR.p v).numHid ≤ maxHid)
      (_hL_w : EB0.kD + L'' < w)
      (_hbS_w : bBitsS ≤ w) (_hbE_w : bBitsE ≤ w)
      (_hs1_w : s1FrameSize Nw EB0.ED.P < 2 ^ w)
      (_hdeg4_half : 1 + 73 * 2 ^ EB0.kD < 2 ^ (w - 1))
      (_hWires_w : runCanonRestWireConst EB0 * (maxW + 1) ^ 3 + maxHid < 2 ^ w)
      (_hEO : S1EmitOK S_rn EB0.ED libOffD w maxW maxWc)
      (_h300_lib0 : 300 ≤ lib0) (_hStatEnd : diagStaticEnd EB lib0 ≤ hp0)
      (_hStat : StaticPackMemOK EB lib0 (diagBase6 EB lib0) (diagBaseD EB lib0)
        (diagSixIdxP EB lib0) (diagDIdxP EB lib0) (diagDeg4P EB lib0) m.workMem)
      (_hEq300 : 300 ≤ eqPtr) (_hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
      (_hEq : CanonEquivMemOK EB eqPtr m.workMem)
      (_hS : SymGraphMem m.workMem cfR bR CR hpLo)
      (_hcp300 : 300 ≤ cp) (_hcp_le : cp ≤ ce) (_hce_hp0 : ce ≤ hp0)
      (_hW_slot : m.workMem dvW = w) (_hEqPtr : m.workMem dvEqTblPtr = eqPtr)
      (_hDTbl : m.workMem dvDTbl = diagBaseD EB lib0)
      (_hCP : m.workMem dvChoicePtr = cp) (_hCE : m.workMem dvChoiceEnd = ce)
      (_hHp : m.workMem dvHeap = hp0)
      (_hBad : ¬ ∀ γ : Fin (cfR.nX * 2 ^ Rd.L' * 2),
        substIterGood S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX)
          (fun γ' ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ' ih.1 ih.2)
          m.workMem cp ce bBitsS bBitsE γ)
      (_hEnd : hp0 + runCanonRestHeapSz EB numPos sumOps maxArgs < 2 ^ (w - 1))
      (_hrem : runCanonRestCost EB numPos sumOps maxArgs w ≤ rem)
      (_hpc : m.pc + 5 * (compileMemStmt w
        (hRunCanonRest EB bBitsS bBitsE maxArgs hpLo)).instrCount < 2 ^ w),
      evalRStmt w R A u Dc (fun _ => false)
        (compileMemStmt w (hRunCanonRest EB bBitsS bBitsE maxArgs hpLo)) m rk rem = none := by
  intro EB cfR hn Rd Nw S_rn libOffD bR lib heqLib hLibOK hLibB F CR
    bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 lib0 eqPtr cp ce
    m rk rem hp hh hz hwm h300 hHp0 hNP hSumOps hArgs2 hArgsC hArgs_half hW hHid
    hL_w hbS_w hbE_w hs1_w hdeg4_half hWires_w hEO h300_lib0 hStatEnd hStat
    hEq300 hEqEnd hEq hS hcp300 hcp_le hce_hp0 hW_slot hEqPtr hDTbl hCP hCE hHp
    hBad hEnd hrem hpc
  obtain ⟨⟨hB3, hBe⟩, _, _⟩ := rst_static_ranges EB h300_lib0 hStatEnd
  have hHle : runCanonRestPreHeapSz EB numPos sumOps maxArgs ≤
      runCanonRestHeapSz EB numPos sumOps maxArgs :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hCle : runCanonRestPreCost EB numPos sumOps maxArgs w ≤
      runCanonRestCost EB numPos sumOps maxArgs w :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hdeg2_half : 1 + 10 * 2 ^ EB0.kD < 2 ^ (w - 1) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) 1) hdeg4_half
  exact wiring_hReject_seq_left _ _ m rk rem
    (evalRStmt_hRunCanonRestPre_reject (R := R) (A := A) (u := u) (Dc := Dc)
      hw EB0 L'' cf0 hd0 hL0 bR libOffD heqLib hLibOK hLibB CR m rk rem
      hp hh hz hwm h300 hHp0 hNP hSumOps hArgs2 hArgsC hArgs_half hW hHid hL_w
      hbS_w hbE_w hs1_w hdeg2_half hWires_w hEO hStat.s1DOK hB3 hBe hEq300 hEqEnd hEq
      hS hcp300 hcp_le hce_hp0 hW_slot hEqPtr hDTbl hCP hCE hHp hBad
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hHle hp0) hEnd)
      (Nat.le_trans hCle hrem) (rst_pc_left hpc))

end MemStmtDiag

end Superlinear.CompressionBridge
