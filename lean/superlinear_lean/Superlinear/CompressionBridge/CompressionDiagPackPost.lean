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

public import Superlinear.CompressionBridge.CompressionDiagPackPost1
public import Superlinear.CompressionBridge.CompressionDiagPackPost2
public import Superlinear.CompressionBridge.CompressionDiagMerge
public import Superlinear.CompressionBridge.CompressionDiagRefine
public import Superlinear.CompressionBridge.CompressionDiagStepHelpers
public import Superlinear.CompressionBridge.CompressionDiagCostBounds
public import Superlinear.CompressionBridge.CompressionDiagWiringAux

/-!
# Compression-to-Diag RAM (Random-Access Machine) Post-Substitution Driver for `canonPack`

Composes `hBuildPackLayout` with Moves 6-9 of `canonPack` (`hBuildPackSt6Params` + `hBuildMerge`,
`hBuildPackSt7Params` + `hBuildPadZero`, `hBuildPackSt8Params` + `hBuildRefine`, and
`hBuildPackSt9Params` + `hBuildToLane`) into `hRunCanonPackPost`, together with shared
`canonPack` size, wire, operation-count, and surviving-score bounds (`runCanonPack_all_bounds`).

Moves 6-9 load `dvWorkD := eC (min hpLo 300)` (equal to `300` whenever `300 ≤ hpLo`) because
`evalMemStmt_hBuild{Subst,Merge,PadZero,Refine}` export `300 ≤ wm' dvCurOpsPtr`, and
`hpLo ≤ wm' dvCurGraph` is restored in the final `SymGraphMem` from `hBuildPackSt9Params`'s
`hp0 ≤ wm' dvCurGraph`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Program, clobbers, and closed-form constants -/

def hRunCanonPackSt6 (m hpLo : ℕ) : MemStmt :=
  mSeqList [hBuildPackSt6Params m, hAssign dvWorkD (eC (min hpLo 300)), hBuildMerge]

def hRunCanonPackSt7 (m hpLo : ℕ) : MemStmt :=
  mSeqList [hBuildPackSt7Params m, hAssign dvWorkD (eC (min hpLo 300)), hBuildPadZero]

noncomputable def hRunCanonPackSt8 (m hpLo : ℕ) : MemStmt :=
  mSeqList [hBuildPackSt8Params m, hAssign dvWorkD (eC (min hpLo 300)), hBuildRefine]

noncomputable def hRunCanonPackSt9 (m hpLo : ℕ) : MemStmt :=
  mSeqList [hBuildPackSt9Params m, hAssign dvWorkD (eC (min hpLo 300)), hBuildToLane]

/-- Post-substitution RAM (Random-Access Machine) driver: layout selection plus Moves 6-9. -/
noncomputable def hRunCanonPackPost (m hpLo : ℕ) : MemStmt :=
  mSeqList [hBuildPackLayout m, hRunCanonPackSt6 m hpLo, hRunCanonPackSt7 m hpLo,
    hRunCanonPackSt8 m hpLo, hRunCanonPackSt9 m hpLo]

def runCanonPackSt6Clobs : List ℕ := packSt6Clobs ++ [dvWorkD] ++ buildMergeClobs
def runCanonPackSt7Clobs : List ℕ := packSt7Clobs ++ [dvWorkD] ++ buildPadZeroClobs
def runCanonPackSt8Clobs : List ℕ := packSt8Clobs ++ [dvWorkD] ++ buildRefineClobs
def runCanonPackSt9Clobs : List ℕ := packSt9Clobs ++ [dvWorkD] ++ buildToLaneClobs

def runCanonPackPostClobs : List ℕ :=
  packLayoutClobs ++ (runCanonPackSt6Clobs ++ (runCanonPackSt7Clobs ++
    (runCanonPackSt8Clobs ++ runCanonPackSt9Clobs)))

/-- Outer-loop persistent slots preserved by `hRunCanonPack` (matches `wiringKeepSlots`). -/
def runCanonPackKeepList : List ℕ :=
  [46, 164, 265, 52, 53, 202, 203, 201, 276, 205, 73, 74]

/-- Persistent slots preserved by `hRunCanonPackPost` (includes `dvChoicePtr`). -/
def runCanonPackPostKeepList : List ℕ := runCanonPackKeepList ++ [dvChoicePtr]

def runCanonPackGammaK (m : ℕ) : ℕ :=
  2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m)

def runCanonPackV1K (m : ℕ) : ℕ :=
  lanePackJ (2 ^ m) + 1 + 2 * runCanonPackGammaK m

def runCanonPackPostDegConst (m : ℕ) : ℕ :=
  canonPackF6 m + canonPackDeg7 m

noncomputable def runCanonPackPostWireConst (m Csym : ℕ) (C₀ : ℝ) : ℕ :=
  3 * canonPackDeg6 m * packWidthConst C₀ +
    4 * canonPackHc m Csym C₀ +
    canonPackFblk m * (2 * 2 ^ m) +
    canonPackFblk m

noncomputable def runCanonPackScoreConst (m : ℕ) (C₀ : ℝ) : ℕ :=
  runCanonPackGammaK m * (∑ t : Fin 8, sixSiteQInvNum t) * packWidthConst C₀ ^ 2

def runCanonPackSt6HeapConst (m Csym maxArgs : ℕ) : ℕ :=
  let d := 2 ^ m; let J := lanePackJ d; let K := lanePackBigK d; let Q := lanePackQ d
  let gK := runCanonPackGammaK m; let v1K := runCanonPackV1K m
  let F6 := canonPackF6 m; let D5 := canonPackDeg5 m; let D6 := canonPackDeg6 m
  let O := canonPackOpos m Csym; let aK := 7 + 2 * maxArgs
  J * (4 + 6 * K + 16 * (d * Q)) + v1K + 4 + 22 * J + 40 * gK + 6 * J * D6 +
    J * F6 * (3 + 6 * D5) + aK * (O + 1)

def runCanonPackSt7HeapConst (m Csym maxArgs : ℕ) : ℕ :=
  let J := lanePackJ (2 ^ m); let d' := lanePackDPrime m
  let gK := runCanonPackGammaK m; let D6 := canonPackDeg6 m
  let O := canonPackOpos m Csym; let aK := 7 + 2 * maxArgs
  4 * J * (1 + d') + 4 + 22 * J + 14 * (4 * gK + J * d') + J * (6 * D6 + 3) + aK * (O + 1)

def runCanonPackSt8HeapConst (m Csym maxArgs : ℕ) : ℕ :=
  let J := lanePackJ (2 ^ m); let d' := lanePackDPrime m; let gK := runCanonPackGammaK m
  let O := canonPackOpos m Csym; let aK := 7 + 2 * maxArgs
  7 * J * d' + 4 * gK + 4 + 21 * J + 5 * J * d' + 6 * J * d' + J * (3 + 6 * d') + aK * (O + 1)

def runCanonPackSt9HeapConst (m Csym maxArgs : ℕ) : ℕ :=
  let J := lanePackJ (2 ^ m); let d' := lanePackDPrime m
  let O := canonPackOpos m Csym; let aK := 7 + 2 * maxArgs
  13 * J * d' + 4 + 17 * J + 9 * J * d' + J * (6 * d' + 3) + aK * (O + 1)

def runCanonPackPostHeapConst (m Csym maxArgs : ℕ) : ℕ :=
  runCanonPackSt6HeapConst m Csym maxArgs + (runCanonPackSt7HeapConst m Csym maxArgs +
    (runCanonPackSt8HeapConst m Csym maxArgs + runCanonPackSt9HeapConst m Csym maxArgs))

def runCanonPackLayCostConst (m : ℕ) : ℕ :=
  5000 * runCanonPackGammaK m + 1000

def runCanonPackSt6CostConst (m Csym maxArgs : ℕ) : ℕ :=
  let J := lanePackJ (2 ^ m); let gK := runCanonPackGammaK m
  let F6 := canonPackF6 m; let D5 := canonPackDeg5 m; let D6 := canonPackDeg6 m
  let O := canonPackOpos m Csym
  100000 * J ^ 5 + 10100 +
    costBdMergeConst F6 D5 D6 maxArgs * (12 * gK + J + J * F6 + O + 2)

def runCanonPackSt7CostConst (m Csym maxArgs : ℕ) : ℕ :=
  let J := lanePackJ (2 ^ m); let d' := lanePackDPrime m
  let gK := runCanonPackGammaK m; let D6 := canonPackDeg6 m
  let O := canonPackOpos m Csym
  4000 * J * (1 + d') + 2600 +
    costBdPadZeroConst D6 d' maxArgs * (J + 4 * gK + J * d' + O + 2)

def runCanonPackSt8CostConst (m Csym maxArgs : ℕ) : ℕ :=
  let J := lanePackJ (2 ^ m); let d' := lanePackDPrime m
  let D7 := canonPackDeg7 m; let O := canonPackOpos m Csym
  80000 * J * d' * d' + 2100 +
    costBdRefineConst D7 d' d' maxArgs * (J + J * d' + O + 2)

def runCanonPackSt9CostConst (m Csym maxArgs : ℕ) : ℕ :=
  let J := lanePackJ (2 ^ m); let d' := lanePackDPrime m
  let O := canonPackOpos m Csym
  80000 * J * d' * d' + 2100 +
    costBdToLaneConst d' d' maxArgs * (J * d' + 2 * J + O + 2)

def runCanonPackPostCostConst (m Csym maxArgs : ℕ) : ℕ :=
  runCanonPackLayCostConst m + (runCanonPackSt6CostConst m Csym maxArgs +
    (runCanonPackSt7CostConst m Csym maxArgs +
      (runCanonPackSt8CostConst m Csym maxArgs + runCanonPackSt9CostConst m Csym maxArgs)))

/-! ### Syntactic and instruction-count lemmas -/

private lemma pp_mSeq3_slt {bd : ℕ} {s1 s2 s3 : MemStmt}
    (h1 : s1.AllSlotsLt bd) (h2 : s2.AllSlotsLt bd) (h3 : s3.AllSlotsLt bd) :
    (mSeqList [s1, s2, s3]).AllSlotsLt bd := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

private lemma pp_mSeq3_mc {Bnd : ℕ} {s1 s2 s3 : MemStmt} (h0 : 0 < Bnd)
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) (h3 : s3.maxConst < Bnd) :
    (mSeqList [s1, s2, s3]).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ h0 fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

lemma hRunCanonPackPost_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (m hpLo : ℕ) : (hRunCanonPackPost m hpLo).AllSlotsLt (2 ^ w) := by
  have h294 : 294 ≤ 2 ^ w := Nat.le_trans (by decide) h300
  have hwd : (hAssign dvWorkD (eC (min hpLo 300))).AllSlotsLt (2 ^ w) :=
    hAssign_allSlotsLt w dvWorkD _
      (Nat.lt_of_lt_of_le (by decide : dvWorkD < 300) h300) h32
      (by simp [HExpr.depth]) trivial
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact hBuildPackLayout_allSlotsLt w h32 h300 m
  · exact pp_mSeq3_slt (hBuildPackSt6Params_allSlotsLt w h32 h300 m) hwd
      (hBuildMerge_allSlotsLt w h32 h294)
  · exact pp_mSeq3_slt (hBuildPackSt7Params_allSlotsLt w h32 h300 m) hwd
      (hBuildPadZero_allSlotsLt w h32 h294)
  · exact pp_mSeq3_slt (hBuildPackSt8Params_allSlotsLt w h32 h300 m) hwd
      (hBuildRefine_allSlotsLt w h32 h294)
  · exact pp_mSeq3_slt (hBuildPackSt9Params_allSlotsLt w h32 h300 m) hwd
      (hBuildToLane_allSlotsLt w h32 h294)

lemma hRunCanonPackPost_maxConst {Bnd : ℕ} (m hpLo : ℕ)
    (h24 : 24 < Bnd) (hJ : lanePackJ (2 ^ m) < Bnd) (hDp : lanePackDPrime m < Bnd)
    (hhpLo : hpLo < Bnd) : (hRunCanonPackPost m hpLo).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h8 : 8 ≤ Bnd := by omega
  have hwd : (hAssign dvWorkD (eC (min hpLo 300))).maxConst < Bnd := by
    rw [hAssign_maxConst]; exact Nat.lt_of_le_of_lt (Nat.min_le_left hpLo 300) hhpLo
  refine mSeqList_maxConst_lt _ h0 fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact hBuildPackLayout_maxConst m h24
  · exact pp_mSeq3_mc h0 (hBuildPackSt6Params_maxConst m hJ) hwd (hBuildMerge_maxConst h8)
  · exact pp_mSeq3_mc h0 (hBuildPackSt7Params_maxConst m hDp) hwd (hBuildPadZero_maxConst h8)
  · exact pp_mSeq3_mc h0 (hBuildPackSt8Params_maxConst m hDp) hwd (hBuildRefine_maxConst h8)
  · exact pp_mSeq3_mc h0 (hBuildPackSt9Params_maxConst m hDp) hwd (hBuildToLane_maxConst h8)

private lemma pp_mSeq3_wd_ic (s1 s3 : MemStmt) (a b : ℕ) :
    (compileMemStmt 0 (mSeqList [s1, hAssign dvWorkD (eC a), s3])).instrCount =
      (compileMemStmt 0 (mSeqList [s1, hAssign dvWorkD (eC b), s3])).instrCount := by
  rw [wiring_mSeqList_instrCount, wiring_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [wiring_hAssign_const_instrCount 0 dvWorkD a b]

lemma hRunCanonPackPost_instrCount (w m hpLo : ℕ) :
    (compileMemStmt w (hRunCanonPackPost m hpLo)).instrCount =
      (compileMemStmt 0 (hRunCanonPackPost m 0)).instrCount := by
  rw [wiring_compileMemStmt_instrCount_w w 0]
  dsimp only [hRunCanonPackPost]
  rw [wiring_mSeqList_instrCount, wiring_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h6 := pp_mSeq3_wd_ic (hBuildPackSt6Params m) hBuildMerge (min hpLo 300) (min 0 300)
  have h7 := pp_mSeq3_wd_ic (hBuildPackSt7Params m) hBuildPadZero (min hpLo 300) (min 0 300)
  have h8 := pp_mSeq3_wd_ic (hBuildPackSt8Params m) hBuildRefine (min hpLo 300) (min 0 300)
  have h9 := pp_mSeq3_wd_ic (hBuildPackSt9Params m) hBuildToLane (min hpLo 300) (min 0 300)
  change _ + ((compileMemStmt 0 (mSeqList [_, _, _])).instrCount +
    ((compileMemStmt 0 (mSeqList [_, _, _])).instrCount +
      ((compileMemStmt 0 (mSeqList [_, _, _])).instrCount +
        ((compileMemStmt 0 (mSeqList [_, _, _])).instrCount + 0)))) = _
  rw [h6, h7, h8, h9]; rfl

/-! ### Clobber safety -/

private def ppLayKeep : List ℕ :=
  runCanonPackPostKeepList ++ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths,
    dvCurOpsPtr, dvColArrPtr, dvPhiArrPtr, dvCurFg]

private def ppMidKeep : List ℕ :=
  runCanonPackPostKeepList ++ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths,
    dvColArrPtr, dvPhiArrPtr, dvLayoutL]

private lemma pp_lay_all :
    packLayoutClobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ ppLayKeep)) = true := by decide
private lemma pp_st6_all :
    runCanonPackSt6Clobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ ppMidKeep)) = true := by decide
private lemma pp_st7_all :
    runCanonPackSt7Clobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ ppMidKeep)) = true := by decide
private lemma pp_st8_all :
    runCanonPackSt8Clobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ ppMidKeep)) = true := by decide
private lemma pp_st9_all :
    runCanonPackSt9Clobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ runCanonPackPostKeepList)) = true := by decide
private lemma pp_btl_keep_graph : dvCurGraph ∉ buildToLaneClobs := by decide

private lemma pp_of_all {xs ks : List ℕ}
    (h : xs.all (fun x => decide (32 ≤ x ∧ x < 300) && !decide (x ∈ ks)) = true) :
    ∀ x ∈ xs, 32 ≤ x ∧ x < 300 ∧ x ∉ ks := by
  intro x hx
  have hx' := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hx'
  exact ⟨hx'.1.1, hx'.1.2, hx'.2⟩

private lemma pp_lay_ok : ∀ x ∈ packLayoutClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ ppLayKeep :=
  pp_of_all pp_lay_all
private lemma pp_st6_ok : ∀ x ∈ runCanonPackSt6Clobs, 32 ≤ x ∧ x < 300 ∧ x ∉ ppMidKeep :=
  pp_of_all pp_st6_all
private lemma pp_st7_ok : ∀ x ∈ runCanonPackSt7Clobs, 32 ≤ x ∧ x < 300 ∧ x ∉ ppMidKeep :=
  pp_of_all pp_st7_all
private lemma pp_st8_ok : ∀ x ∈ runCanonPackSt8Clobs, 32 ≤ x ∧ x < 300 ∧ x ∉ ppMidKeep :=
  pp_of_all pp_st8_all
private lemma pp_st9_ok :
    ∀ x ∈ runCanonPackSt9Clobs, 32 ≤ x ∧ x < 300 ∧ x ∉ runCanonPackPostKeepList :=
  pp_of_all pp_st9_all
private lemma pp_p6_fg_ops : dvCurFg ∉ packSt6Clobs ∧ dvCurOpsPtr ∉ packSt6Clobs := by decide
private lemma pp_p7_fg_ops : dvCurFg ∉ packSt7Clobs ∧ dvCurOpsPtr ∉ packSt7Clobs := by decide
private lemma pp_p8_fg_ops : dvCurFg ∉ packSt8Clobs ∧ dvCurOpsPtr ∉ packSt8Clobs := by decide
private lemma pp_p9_fg_ops : dvCurFg ∉ packSt9Clobs ∧ dvCurOpsPtr ∉ packSt9Clobs := by decide

lemma runCanonPackPostClobs_ok :
    ∀ x ∈ runCanonPackPostClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ runCanonPackPostKeepList := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨a, b, c⟩ := pp_lay_ok x h
    exact ⟨a, b, fun hk => c (List.mem_append_left _ hk)⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, b, c⟩ := pp_st6_ok x h
    exact ⟨a, b, fun hk => c (List.mem_append_left _ hk)⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, b, c⟩ := pp_st7_ok x h
    exact ⟨a, b, fun hk => c (List.mem_append_left _ hk)⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, b, c⟩ := pp_st8_ok x h
    exact ⟨a, b, fun hk => c (List.mem_append_left _ hk)⟩
  exact pp_st9_ok x h

/-! ### Shared memory-framing, assignment, and arithmetic micro-helpers -/

lemma runCanonPack_geomMem_frame {wm wm' : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 hp1 : ℕ} (hG : SymGraphGeomMem wm cf b hpLo hp0) (h01 : hp0 ≤ hp1)
    (hSc : wm' dvCurNX = wm dvCurNX ∧ wm' dvCurD = wm dvCurD ∧ wm' dvCurL = wm dvCurL ∧
      wm' dvCurNumPos = wm dvCurNumPos ∧ wm' dvCurGraph = wm dvCurGraph ∧
      wm' dvCurWidths = wm dvCurWidths)
    (hMem : ∀ x, hpLo ≤ x → x < hp0 → wm' x = wm x) :
    SymGraphGeomMem wm' cf b hpLo hp1 := by
  rcases hG with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  rcases hSc with ⟨s1, s2, s3, s4, s5, s6⟩
  dsimp only [SymGraphGeomMem]
  rw [s1, s2, s3, s4, s5, s6]
  refine ⟨g1, g2, g3, g4, g5, g6, Nat.le_trans g7 h01, fun ix h => ?_, fun ix ig h => ?_⟩
  · have hidx : ix.val * cf.G.d + h.val < cf.nX * cf.G.d := by
      have h1 : (ix.val + 1) * cf.G.d ≤ cf.nX * cf.G.d := Nat.mul_le_mul_right _ ix.isLt
      rw [Nat.add_one_mul] at h1; have := h.isLt; omega
    have he : ∀ k < 6, wm' (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + k) =
        wm (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + k) :=
      fun k hk => hMem _ (by omega) (by omega)
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := g8 ix h
    have he0 := he 0 (by decide); rw [Nat.add_zero] at he0
    exact ⟨he0.trans e0, (he 1 (by decide)).trans e1, (he 2 (by decide)).trans e2,
      (he 3 (by decide)).trans e3, (he 4 (by decide)).trans e4, (he 5 (by decide)).trans e5⟩
  · have hp : ix.val * 2 ^ cf.G.L + ig.val < cf.nX * 2 ^ cf.G.L := by
      have h1 : (ix.val + 1) * 2 ^ cf.G.L ≤ cf.nX * 2 ^ cf.G.L :=
        Nat.mul_le_mul_right _ ix.isLt
      rw [Nat.add_one_mul] at h1; have := ig.isLt; omega
    have hw : (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val <
        cf.nX * 2 ^ cf.G.L * cf.G.d := by
      have h1 : (ix.val * 2 ^ cf.G.L + ig.val + 1) * cf.G.d ≤
          cf.nX * 2 ^ cf.G.L * cf.G.d := Nat.mul_le_mul_right _ hp
      rw [Nat.add_one_mul] at h1; have := h.isLt; omega
    exact (hMem _ (by omega) (by omega)).trans (g9 ix ig h)

lemma runCanonPack_geomMem_mono {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {lo1 hi1 lo2 hi2 : ℕ} (h1 : lo2 ≤ lo1) (h2 : hi1 ≤ hi2)
    (hG : SymGraphGeomMem wm cf b lo1 hi1) : SymGraphGeomMem wm cf b lo2 hi2 :=
  ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, Nat.le_trans h1 hG.2.2.2.2.1,
   hG.2.2.2.2.2.1, Nat.le_trans hG.2.2.2.2.2.2.1 h2, hG.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2⟩

lemma runCanonPack_eval_assign_var {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst src : ℕ) (hsrc32 : 32 ≤ src) (hsrc300 : src < 300)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ} (hrem : 100 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV src)) wm om rem = some (wm', om, rem') ∧
      rem - 100 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = wm src ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h512 : 512 ≤ 2 ^ w := (by decide : 512 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right (by decide) hw)
  have hc : hExprCost w (eV src) + 24 ≤ 100 := by simp [hExprCost]
  obtain ⟨wm', rem', hev, hr, hd, hf⟩ :=
    evalMemStmt_hAssign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw1
      (dst := dst) (e := eV src) (by simp [HExpr.depth])
      ⟨hsrc32, Nat.lt_of_lt_of_le (by omega) h512⟩ hwm trivial rfl (Nat.le_trans hc hrem)
  have hwm' := (evalMemStmt_props w R A u Dc hw1 rem _ wm om wm' om rem' hev hwm).2
  exact ⟨wm', rem', hev, Nat.le_trans (Nat.sub_le_sub_left hc rem) hr, hwm', hd, hf⟩

lemma runCanonPack_eval_assign_const {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst val : ℕ) (hval : val < 2 ^ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ} (hrem : 100 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eC val)) wm om rem = some (wm', om, rem') ∧
      rem - 100 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have hc : hExprCost w (eC val) + 24 ≤ 100 := by simp [hExprCost]
  have hevE : evalHExpr w R A Dc wm (eC val) = some val := by
    simp only [evalHExpr, ramWordMask, Nat.mod_eq_of_lt hval]
  obtain ⟨wm', rem', hev, hr, hd, hf⟩ :=
    evalMemStmt_hAssign (R := R) (A := A) (u := u) (Dc := Dc) (om := om) hw1
      (dst := dst) (e := eC val) (by simp [HExpr.depth]) trivial hwm trivial hevE
      (Nat.le_trans hc hrem)
  have hwm' := (evalMemStmt_props w R A u Dc hw1 rem _ wm om wm' om rem' hev hwm).2
  exact ⟨wm', rem', hev, Nat.le_trans (Nat.sub_le_sub_left hc rem) hr, hwm', hd, hf⟩

private lemma pp_notMem_ge300 {xs : List ℕ} {x : ℕ}
    (hxs : ∀ y ∈ xs, y < 300) (hx : 300 ≤ x) : x ∉ xs :=
  fun hm => Nat.not_lt_of_ge hx (hxs x hm)

private lemma pp_rg_widen {x a1 a2 b1 b2 : ℕ} (h : x < a1 ∨ b2 ≤ x)
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) : x < a2 ∨ b1 ≤ x :=
  h.imp (fun h1 => Nat.lt_of_lt_of_le h1 ha) (fun h2 => Nat.le_trans hb h2)

private lemma pp_rem_step {rem rem1 c1 c2 cTot : ℕ}
    (hsum : c1 + c2 ≤ cTot) (hrem : cTot ≤ rem) (hr1 : rem - c1 ≤ rem1) : c2 ≤ rem1 := by omega

private lemma pp_rem_fin2 {rem r1 r2 c1 c2 cTot : ℕ}
    (hsum : c1 + c2 ≤ cTot) (h1 : rem - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) :
    rem - cTot ≤ r2 := by omega

private lemma pp_rem_fin5 {rem r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 cTot : ℕ}
    (hsum : c0 + (c1 + (c2 + (c3 + c4))) ≤ cTot)
    (h0 : rem - c0 ≤ r0) (h1 : r0 - c1 ≤ r1) (h2 : r1 - c2 ≤ r2)
    (h3 : r2 - c3 ≤ r3) (h4 : r3 - c4 ≤ r4) : rem - cTot ≤ r4 := by omega

private lemma pp_lin_w {a b : ℕ} (h : a ≤ b) (w : ℕ) : a * w + b ≤ b * (w + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right w h) b

private lemma pp_add5_le {hp0 hp1 hP c d e t : ℕ}
    (h1 : hp1 ≤ hp0 + hP) (h2 : hP + (c + d + e) ≤ t) : hp1 + c + d + e ≤ hp0 + t := by omega

private lemma pp_add6_le {hp0 hp1 hP c d e f t : ℕ}
    (h1 : hp1 ≤ hp0 + hP) (h2 : hP + (c + d + e + f) ≤ t) :
    hp1 + c + d + e + f ≤ hp0 + t := by omega

private lemma pp_hp_chain {hp1 hp0 h1 rest t : ℕ}
    (h : hp1 ≤ hp0 + h1) (ht : hp0 + (h1 + rest) ≤ t) : hp1 + rest ≤ t := by omega

private lemma pp_half_lt {w x : ℕ} (hx : x < 2 ^ (w - 1)) : x < 2 ^ w :=
  Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1))

private lemma pp_300_lt {w : ℕ} (hw : 9 ≤ w) : 300 < 2 ^ w :=
  Nat.lt_of_lt_of_le (by decide : 300 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma pp_ob_le {O np sOps : ℕ} : O * np + sOps ≤ (O + 1) * (np + sOps + 1) := by
  have h1 : O * np ≤ O * (np + sOps + 1) := Nat.mul_le_mul_left O (by omega)
  have h2 : sOps ≤ np + sOps + 1 := by omega
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

private lemma pp_sum_const_le {n K : ℕ} (f : Fin n → ℕ) (hf : ∀ k, f k ≤ K) :
    ∑ k : Fin n, f k ≤ n * K :=
  (Finset.sum_le_sum fun k _ => hf k).trans_eq (by simp)

private lemma pp_ge_add {p : ℕ} (hp : 300 ≤ p) (k : ℕ) : 300 ≤ p + k :=
  Nat.le_trans hp (Nat.le_add_right _ _)

private lemma pp_ge_add2 {p : ℕ} (hp : 300 ≤ p) (k j : ℕ) : 300 ≤ p + k + j :=
  Nat.le_trans (pp_ge_add hp k) (Nat.le_add_right _ _)

private lemma pp_lt_of_heap {x c K S hp0 B : ℕ}
    (hx : x ≤ c * S) (hc : c ≤ K) (hEnd : hp0 + K * S < B) : x < B :=
  Nat.lt_of_le_of_lt ((hx.trans (Nat.mul_le_mul_right S hc)).trans (Nat.le_add_left _ hp0)) hEnd

private lemma pp_np_le_S {np sOps : ℕ} : np ≤ np + sOps + 1 := by omega

private lemma pp_le_cube (x : ℕ) : x + 1 ≤ (x + 1) ^ 3 := by
  have h1 : 1 ≤ x + 1 := Nat.succ_pos x
  calc x + 1 = (x + 1) * 1 * 1 := by ring
    _ ≤ (x + 1) * (x + 1) * (x + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h1
    _ = (x + 1) ^ 3 := by ring

private lemma pp_clog_le (x : ℕ) : Nat.clog 2 (x + 2) + 2 ≤ 4 * (x + 1) := by
  have h : Nat.clog 2 (x + 2) ≤ x + 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  omega

private lemma pp_deg_parts (m : ℕ) :
    canonPackF6 m ≤ runCanonPackPostDegConst m ∧
    canonPackDeg5 m ≤ runCanonPackPostDegConst m ∧
    canonPackDeg6 m ≤ runCanonPackPostDegConst m ∧
    lanePackDPrime m ≤ runCanonPackPostDegConst m ∧
    canonPackDeg7 m ≤ runCanonPackPostDegConst m := by
  have hF1 : 1 ≤ canonPackF6 m := by dsimp only [canonPackF6]; omega
  have h56 : canonPackDeg5 m ≤ canonPackDeg6 m := Nat.le_mul_of_pos_left _ hF1
  dsimp only [runCanonPackPostDegConst, canonPackDeg7]
  omega

private lemma pp_hdr_frame {wm1 wm2 : ℕ → ℕ} {n hdr hp : ℕ}
    (len : Fin n → ℕ) (val : (k : Fin n) → Fin (len k) → ℕ)
    (hhdr : 300 ≤ hdr) (hmem : ∀ x, 300 ≤ x → wm2 x = wm1 x)
    (h : ∀ k : Fin n, let p := wm1 (hdr + 2 * k.val)
      wm1 (hdr + 2 * k.val + 1) = len k ∧
      (0 < len k → 300 ≤ p ∧ p + len k ≤ hp) ∧
      ∀ i : Fin (len k), wm1 (p + i.val) = val k i) :
    ∀ k : Fin n, let p := wm2 (hdr + 2 * k.val)
      wm2 (hdr + 2 * k.val + 1) = len k ∧
      (0 < len k → 300 ≤ p ∧ p + len k ≤ hp) ∧
      ∀ i : Fin (len k), wm2 (p + i.val) = val k i := fun k => by
  obtain ⟨a, b, c⟩ := h k
  dsimp only; rw [hmem _ (pp_ge_add hhdr _)]
  refine ⟨(hmem _ (pp_ge_add2 hhdr _ _)).trans a, b, fun i => ?_⟩
  exact (hmem _ (pp_ge_add (b (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).1 _)).trans (c i)

private lemma pp_zlist_frame {wm1 wm2 : ℕ → ℕ} {numV hdr hp : ℕ}
    (ptrs len : Fin numV → ℕ) (val : (k : Fin numV) → Fin (len k) → ℕ)
    (hhdr : 300 ≤ hdr) (hmem : ∀ x, 300 ≤ x → wm2 x = wm1 x)
    (hH : ∀ k : Fin numV, wm1 (hdr + 2 * k.val) = ptrs k ∧ wm1 (hdr + 2 * k.val + 1) = len k)
    (hL : ∀ k : Fin numV, 0 < len k → 300 ≤ ptrs k ∧ ptrs k + len k ≤ hp ∧
      ∀ j : Fin (len k), wm1 (ptrs k + j.val) = val k j) :
    (∀ k : Fin numV, wm2 (hdr + 2 * k.val) = ptrs k ∧ wm2 (hdr + 2 * k.val + 1) = len k) ∧
    (∀ k : Fin numV, 0 < len k → 300 ≤ ptrs k ∧ ptrs k + len k ≤ hp ∧
      ∀ j : Fin (len k), wm2 (ptrs k + j.val) = val k j) :=
  ⟨fun k => ⟨(hmem _ (pp_ge_add hhdr _)).trans (hH k).1,
     (hmem _ (pp_ge_add2 hhdr _ _)).trans (hH k).2⟩,
   fun k hk => by
     obtain ⟨a, b, c⟩ := hL k hk
     exact ⟨a, b, fun j => (hmem _ (pp_ge_add a _)).trans (c j)⟩⟩

private lemma pp_atl_frame {wm1 wm2 : ℕ → ℕ} {cf' : CanonCfg} {α : Type} {numA p : ℕ}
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
  exact ⟨(hmem _ (pp_ge_add hp _)).trans a, (hmem _ (pp_ge_add2 hp _ _)).trans b,
    (hmem _ (pp_ge_add2 hp _ _)).trans c, (hmem _ (pp_ge_add2 hp _ _)).trans d⟩

private lemma pp_pc_frame {wm wm' : ℕ → ℕ} {colP phiP hp0 : ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    (hPC : PackColorMem wm colP phiP cf hd hL)
    (hc3 : 300 ≤ colP) (hce : colP + cf.nX ≤ hp0)
    (hp3 : 300 ≤ phiP) (hpe : phiP + cf.nX ≤ hp0)
    (hmem : ∀ x, 300 ≤ x → x < hp0 → wm' x = wm x) :
    PackColorMem wm' colP phiP cf hd hL :=
  packColorMem_frame hPC
    (fun x h1 h2 => hmem x (Nat.le_trans hc3 h1) (Nat.lt_of_lt_of_le h2 hce))
    (fun x h1 h2 => hmem x (Nat.le_trans hp3 h1) (Nat.lt_of_lt_of_le h2 hpe))

/-! ### Pure `canonPack` size, wire, operation-count, and score bounds -/

lemma runCanonPack_sizes_le (cf : CanonCfg) {m L'' np : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (hNP : cf.G.numPos ≤ np) :
    let J := lanePackJ (2 ^ m); let gK := runCanonPackGammaK m
    let base := cf.nX * 2 ^ L''
    let numW := cf.nX * J * 2 ^ L''
    let numΓ := cf.nX * cf.G.d * J * 2 ^ L'' * lanePackQ (2 ^ m)
    let numV1 := numW + (cf.nX * 2 ^ cf.G.L + numΓ * 2)
    cf.nX * 2 ^ cf.G.L ≤ np ∧ base ≤ np ∧ numW ≤ J * np ∧ numΓ ≤ gK * np ∧
      numV1 ≤ runCanonPackV1K m * np ∧ cf.nX * J ≤ J * np := by
  intro J gK base numW numΓ numV1
  have hV0 : cf.nX * 2 ^ cf.G.L ≤ np := by rw [← canonCfg_numPos]; exact hNP
  have hbase : base ≤ np := by
    refine Nat.le_trans ?_ hV0
    dsimp only [base]; rw [hL]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hW : numW ≤ J * np := by
    calc numW = J * base := by dsimp only [numW, base]; ring
      _ ≤ J * np := Nat.mul_le_mul_left J hbase
  have hG : numΓ ≤ gK * np := by
    calc numΓ = gK * base := by dsimp only [numΓ, gK, runCanonPackGammaK, base]; rw [hd]; ring
      _ ≤ gK * np := Nat.mul_le_mul_left gK hbase
  have hV1 : numV1 ≤ runCanonPackV1K m * np := by
    calc numV1 ≤ J * np + (np + gK * np * 2) :=
          Nat.add_le_add hW (Nat.add_le_add hV0 (Nat.mul_le_mul_right 2 hG))
      _ = runCanonPackV1K m * np := by dsimp only [runCanonPackV1K]; ring
  have hX : cf.nX * J ≤ J * np :=
    (Nat.le_mul_of_pos_right (cf.nX * J) (Nat.two_pow_pos L'')).trans hW
  exact ⟨hV0, hbase, hW, hG, hV1, hX⟩

lemma runCanonPack_score_le (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX) Rz (packDummy b))
    {numPos maxW : ℕ} (hNP : cf.G.numPos ≤ numPos) (hW : maxWidth b ≤ maxW) (ℓ : Bool) :
    canonSurvScoreNat (canonPackSetup cf.G hd hL cf.eX) Rz (packDummy b) ι ℓ ≤
      runCanonPackScoreConst m C₀ * numPos * (maxW + 1) ^ 2 := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let S := packDummy b
  let Wc := packWidthConst C₀
  have hWb : ∀ f, S.b f ≤ maxW := fun f => ((maxWidth_le_iff b _).1 le_rfl f).trans hW
  have hterm : ∀ γ : P.Piece,
      ∑ t : Fin 8, (if t ∈ survSet ℓ then ((ι γ).1.1 + (ι γ).1.2 t) ^ 2 * sixSiteQInvNum t
        else 0) ≤ (Wc * (maxW + 1)) ^ 2 * ∑ t : Fin 8, sixSiteQInvNum t := fun γ => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (canonSupply_width_le P Rz hC₀ S hWb ι γ t) 2)
    · exact Nat.zero_le _
  have hcard : Fintype.card P.Piece =
      cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackQ (2 ^ m) := by
    rw [← Fintype.card_congr (packPieceEquiv P cf.eX), Fintype.card_fin]; rfl
  have hG := (runCanonPack_sizes_le cf hd hL hNP).2.2.2.1
  calc canonSurvScoreNat P Rz S ι ℓ
      ≤ ∑ _γ : P.Piece, (Wc * (maxW + 1)) ^ 2 * ∑ t : Fin 8, sixSiteQInvNum t :=
        Finset.sum_le_sum fun γ _ => hterm γ
    _ = Fintype.card P.Piece * ((Wc * (maxW + 1)) ^ 2 * ∑ t : Fin 8, sixSiteQInvNum t) := by
        simp
    _ ≤ (runCanonPackGammaK m * numPos) *
          ((Wc * (maxW + 1)) ^ 2 * ∑ t : Fin 8, sixSiteQInvNum t) := by
        rw [hcard]; exact Nat.mul_le_mul_right _ hG
    _ = runCanonPackScoreConst m C₀ * numPos * (maxW + 1) ^ 2 := by
        dsimp only [runCanonPackScoreConst, Wc]; ring

private lemma pp_compileAux_rfl_p (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    {lib : List TermCircuit} (libOff₆ : ℕ)
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b} (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :
    (canonPackCompileAux cf m L'' hd hL b Rs (fun a => (Rs a).toOuterWireRealization) rfl ι
      lib 2 libOff₆ heqLib hLibOK hLib₆ C).p =
    (canonPackC9 (canonPackSetup cf.G hd hL cf.eX) (canonPackSetup_phiGood cf.G hd hL cf.eX)
      (canonPackSetup cf.G hd hL cf.eX).roleCounts b Rs ι
      (canonChooseLayout (canonPackSetup cf.G hd hL cf.eX)
        (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι)
      lib 2 libOff₆ heqLib hLibOK hLib₆ C).p := by
  dsimp only [canonPackCompileAux, canonPackCompileAuxOf, CanonSymFactors.congrFactors]

section

attribute [local irreducible]
  applyFlatStep flatStep_merge flatStep_padZero flatStep_refine flatStep_toLane flatStep_subst
  CanonSlots.merge CanonSlots.padZero CanonSlots.refine CanonSlots.subst laneCanonSlots
  canonChooseLayout survSet canonSurvTypesList LanePackSetup.padCount
  canonPack6Children canonPackSites0 filterSubList
  canonPackPadOutList canonPackPadInList canonPhase5Fine refineFineList
  canonPackArc canonPackWidth canonLayoutHost canonTagShift
  packPadZEquiv packNewPosEquiv packPackedArcEquiv packPhase1PosEquiv
  packPieceEquiv packNonDemEquiv mergeExtArcList mergeExtArcEquiv
  substArcEquiv canonPosEquiv Fintype.card

private lemma pp_c9_bounds (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    {lib : List TermCircuit} (libOff₆ : ℕ)
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b} (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {numPos sumOps maxW maxHid maxArgs : ℕ}
    (hNP : cf.G.numPos ≤ numPos) (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hW : maxWidth b ≤ maxW) (hHid : ∀ v, (C.p v).numHid ≤ maxHid)
    (hArgs2 : 2 ≤ maxArgs) (hArgs6 : Csym ≤ maxArgs)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let ℓ := canonChooseLayout P (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι
    let C9 := canonPackC9 P hφ hc b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C
    let WB := runCanonPackPostWireConst m Csym C₀ * ((maxW + 1) ^ 3 + maxHid)
    (∀ q, (C9.p q).numIn + (C9.p q).numHid ≤ WB) ∧
    (∑ q, (C9.p q).ops.length ≤ canonPackOpos m Csym * numPos + sumOps) ∧
    (∀ q, ∀ op ∈ (C9.p q).ops, op.argsLen ≤ maxArgs) ∧
    3 * canonPackDeg6 m * (packWidthConst C₀ * (maxWidth b + 1)) ≤ WB := by
  intro P hφ hc ℓ C9 WB
  let W3 := (maxW + 1) ^ 3; let T := W3 + maxHid; let Wc := packWidthConst C₀
  have hW1 : maxWidth b + 1 ≤ maxW + 1 := Nat.add_le_add_right hW 1
  have hW3T : W3 ≤ T := Nat.le_add_right _ _
  have hcp := pp_compileAux_rfl_p cf hd hL b Rs ι libOff₆ heqLib hLibOK hLib₆ C
  obtain ⟨hOps9_raw, hHid9_raw, _, hArgs9_raw⟩ :=
    canonPackCompileAux_bounds cf m L'' hd hL b hC₀ Rs
      (fun a => (Rs a).toOuterWireRealization) rfl ι lib 2 libOff₆ heqLib hLibOK hLib₆ C
  have hnt9 := (canonPack_nBits_tau_bounds P hφ hc b hC₀ Rs ι ℓ lib 2 hLibOK).2.2.2.2.2.2.2.2
  have h3W : 3 * canonPackDeg6 m * (Wc * (maxWidth b + 1)) ≤
      3 * canonPackDeg6 m * Wc * T :=
    (le_of_eq (by ring : 3 * canonPackDeg6 m * (Wc * (maxWidth b + 1)) =
      3 * canonPackDeg6 m * Wc * (maxWidth b + 1))).trans
      (Nat.mul_le_mul_left _ ((hW1.trans (pp_le_cube maxW)).trans hW3T))
  have hH0 : (Finset.univ.sup fun v : cf.G.Pos => (C.p v).numIn + (C.p v).numHid) ≤
      2 * 2 ^ m * T + T := by
    refine Finset.sup_le fun v _ => ?_
    rw [C.numIn]
    have hn0 : (laneCanonSlots cf.G b).nBits v ≤ 2 * 2 ^ m * T :=
      (laneCanonSlots_nBits_le cf.G b v).trans (by
        rw [hd]
        exact Nat.mul_le_mul_left _
          (((hW.trans (Nat.le_succ _)).trans (pp_le_cube _)).trans hW3T))
    exact Nat.add_le_add hn0 ((hHid v).trans (Nat.le_add_left _ _))
  have hcl : (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) ≤ 4 * T := by
    have h1 := Nat.pow_le_pow_left hW1 2
    have h2 := (pp_clog_le (maxWidth b)).trans (Nat.mul_le_mul_left 4 hW1)
    exact ((Nat.mul_le_mul h1 h2).trans_eq (by dsimp only [W3]; ring)).trans
      (Nat.mul_le_mul_left 4 hW3T)
  have hC9w : ∀ q, (C9.p q).numIn + (C9.p q).numHid ≤ WB := fun q => by
    have hin : (C9.p q).numIn ≤ 3 * canonPackDeg6 m * Wc * T := by
      rw [C9.numIn]
      exact (hnt9 q).trans ((Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))).trans h3W)
    have hq : (C9.p q).numHid ≤
        canonPackHc m Csym C₀ * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) +
          canonPackFblk m * (Finset.univ.sup fun v => (C.p v).numIn + (C.p v).numHid) := by
      have := hHid9_raw q; rw [hcp] at this; exact this
    have t1 : canonPackHc m Csym C₀ * (maxWidth b + 1) ^ 2 *
        (Nat.clog 2 (maxWidth b + 2) + 2) ≤ 4 * canonPackHc m Csym C₀ * T := by
      rw [Nat.mul_assoc]; exact (Nat.mul_le_mul_left _ hcl).trans_eq (by ring)
    have t2 : canonPackFblk m *
        (Finset.univ.sup fun v : cf.G.Pos => (C.p v).numIn + (C.p v).numHid) ≤
        canonPackFblk m * (2 * 2 ^ m) * T + canonPackFblk m * T :=
      (Nat.mul_le_mul_left _ hH0).trans_eq (by ring)
    exact (Nat.add_le_add hin (hq.trans (Nat.add_le_add t1 t2))).trans_eq (by
      dsimp only [WB, runCanonPackPostWireConst, Wc, T]; ring)
  have hO9 : ∑ q, (C9.p q).ops.length ≤ canonPackOpos m Csym * numPos + sumOps := by
    rw [hcp] at hOps9_raw
    exact hOps9_raw.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hNP) hSumOps)
  have hA9 : ∀ q, ∀ op ∈ (C9.p q).ops, op.argsLen ≤ maxArgs := fun q op hop => by
    have := hArgs9_raw hArgsC q op (by rw [hcp]; exact hop)
    exact this.trans (max_le le_rfl (max_le hArgs2 hArgs6))
  have h3W_WB : 3 * canonPackDeg6 m * (Wc * (maxWidth b + 1)) ≤ WB :=
    h3W.trans (Nat.mul_le_mul_right T (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  exact ⟨hC9w, hO9, hA9, h3W_WB⟩

lemma runCanonPack_all_bounds (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    {lib : List TermCircuit} (libOff₆ : ℕ)
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b} (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {numPos sumOps maxW maxHid maxArgs : ℕ}
    (hNP : cf.G.numPos ≤ numPos) (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hW : maxWidth b ≤ maxW) (hHid : ∀ v, (C.p v).numHid ≤ maxHid)
    (hArgs2 : 2 ≤ maxArgs) (hArgs6 : Csym ≤ maxArgs)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let ℓ := canonChooseLayout P (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι
    let C5 := canonPackC5 P b Rs ι lib 2 libOff₆ heqLib hLibOK hLib₆ C
    let C6 := canonPackC6 P b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C
    let C7 := canonPackC7 P b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C
    let C8 := canonPackC8 P hφ hc b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C
    let C9 := canonPackC9 P hφ hc b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C
    let WB := runCanonPackPostWireConst m Csym C₀ * ((maxW + 1) ^ 3 + maxHid)
    let OB := canonPackOpos m Csym * numPos + sumOps
    (∀ p, (C5.p p).numIn + (C5.p p).numHid ≤ WB) ∧
    (∀ p, (C6.p p).numIn + (C6.p p).numHid ≤ WB) ∧
    (∀ p, (C7.p p).numIn + (C7.p p).numHid ≤ WB) ∧
    (∀ p, (C8.p p).numIn + (C8.p p).numHid ≤ WB) ∧
    (∀ q, (C9.p q).numIn + (C9.p q).numHid ≤ WB) ∧
    (∑ p, (C6.p p).ops.length ≤ OB) ∧
    (∑ p, (C7.p p).ops.length ≤ OB) ∧
    (∑ p, (C8.p p).ops.length ≤ OB) ∧
    (∑ q, (C9.p q).ops.length ≤ OB) ∧
    (∀ q, ∀ op ∈ (C9.p q).ops, op.argsLen ≤ maxArgs) ∧
    3 * canonPackDeg6 m * (packWidthConst C₀ * (maxWidth b + 1)) ≤ WB := by
  intro P hφ hc ℓ C5 C6 C7 C8 C9 WB OB
  let S := packDummy b
  obtain ⟨hC9w, hO9, hA9, h3W_WB⟩ :=
    pp_c9_bounds cf hd hL b hC₀ Rs ι libOff₆ heqLib hLibOK hLib₆ C
      hNP hSumOps hW hHid hArgs2 hArgs6 hArgsC
  have hC8w : ∀ p, (C8.p p).numIn + (C8.p p).numHid ≤ WB := fun p =>
    (costBd_applyFlatStep_wires_le (canonPackSt9 P hφ hc Rs S ι ℓ lib 2 hLibOK)
      heqLib hLibOK C8 p).trans ((Nat.le_add_left _ _).trans (hC9w _))
  have hC7w : ∀ p, (C7.p p).numIn + (C7.p p).numHid ≤ WB := fun p =>
    (costBd_applyFlatStep_wires_le (canonPackSt8 P hφ hc Rs S ι ℓ lib 2 hLibOK)
      heqLib hLibOK C7 p).trans ((Nat.le_add_left _ _).trans (hC8w _))
  have hC6w : ∀ p, (C6.p p).numIn + (C6.p p).numHid ≤ WB := fun p =>
    (costBd_applyFlatStep_wires_le (canonPackSt7 P Rs S ι ℓ lib 2 hLibOK)
      heqLib hLibOK C6 p).trans ((Nat.le_add_left _ _).trans (hC7w _))
  have hC5w : ∀ p, (C5.p p).numIn + (C5.p p).numHid ≤ WB := fun p =>
    (costBd_applyFlatStep_wires_le (canonPackSt6 P Rs S ι ℓ lib 2 hLibOK)
      heqLib hLibOK C5 p).trans ((Nat.le_add_left _ _).trans (hC6w _))
  have hO8 : ∑ p, (C8.p p).ops.length ≤ OB :=
    (costBd_applyFlatStep_sum_ops_le (canonPackSt9 P hφ hc Rs S ι ℓ lib 2 hLibOK)
      heqLib hLibOK C8).trans hO9
  have hO7 : ∑ p, (C7.p p).ops.length ≤ OB :=
    (costBd_applyFlatStep_sum_ops_le (canonPackSt8 P hφ hc Rs S ι ℓ lib 2 hLibOK)
      heqLib hLibOK C7).trans hO8
  have hO6 : ∑ p, (C6.p p).ops.length ≤ OB :=
    (costBd_applyFlatStep_sum_ops_le (canonPackSt7 P Rs S ι ℓ lib 2 hLibOK)
      heqLib hLibOK C6).trans hO7
  exact ⟨hC5w, hC6w, hC7w, hC8w, hC9w, hO6, hO7, hO8, hO9, hA9, h3W_WB⟩

private lemma pp_args_6 {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) (b : G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx P (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F5 : (canonPhase3 P (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι).shape.Factors}
    (C5 : CanonSymFactors (canonPackS5 P Rs (packDummy b) ι) F5 lib)
    {maxArgs : ℕ} (hArgs2 : 2 ≤ maxArgs)
    (hA5 : ∀ p, ∀ op ∈ (C5.p p).ops, op.argsLen ≤ maxArgs) :
    ∀ p, ∀ op ∈ ((applyFlatStep (canonPackSt6 P Rs (packDummy b) ι ℓ lib 2 hLibOK)
      heqLib hLibOK C5).p p).ops, op.argsLen ≤ maxArgs := by
  let S := packDummy b
  have hdg := canonPack_deg_bounds P hφ hc b Rs ι ℓ
  have hwd := canonPack_width_bounds P hφ hc b hC₀ (fun a => (Rs a).toOuterWireRealization) ι ℓ
  have B := flatStepBound_merge (canonPackS5 P Rs S ι) (canonLayoutHost P S ℓ)
    (canonPack6Children P S ℓ) (canonPack6Children_nodup P S ℓ) (canonPack6Children_mem P S ℓ)
    lib 2 hLibOK hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdg.2.2.2.2.2.2.2.2.2.2.2.1 hdg.2.2.2.2.2.2.2.2.2.2.2.2.1 hwd.2.2.2.2.2.1
  exact B.argsLen_le heqLib hLibOK C5 hArgs2 hArgs2 hA5

private lemma pp_args_7 {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) (b : G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx P (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F6 : (canonPhase4 P (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι ℓ).shape.Factors}
    (C6 : CanonSymFactors (canonPackS6 P Rs (packDummy b) ι ℓ) F6 lib)
    {maxArgs : ℕ} (hArgs2 : 2 ≤ maxArgs)
    (hA6 : ∀ p, ∀ op ∈ (C6.p p).ops, op.argsLen ≤ maxArgs) :
    ∀ p, ∀ op ∈ ((applyFlatStep (canonPackSt7 P Rs (packDummy b) ι ℓ lib 2 hLibOK)
      heqLib hLibOK C6).p p).ops, op.argsLen ≤ maxArgs := by
  let S := packDummy b
  have hdg := canonPack_deg_bounds P hφ hc b Rs ι ℓ
  have hwd := canonPack_width_bounds P hφ hc b hC₀ (fun a => (Rs a).toOuterWireRealization) ι ℓ
  have B := flatStepBound_padZero (canonPackS6 P Rs S ι ℓ) (P.PadZ ℓ) (fun z => (z.1.1, z.2))
    (fun z => (canonTagShift P z.1.1, z.2))
    (canonPackPadOutList P ℓ) (canonPackPadOutList_nodup P ℓ) (canonPackPadOutList_mem P ℓ)
    (canonPackPadInList P ℓ) (canonPackPadInList_nodup P ℓ) (canonPackPadInList_mem P ℓ)
    lib 2 hLibOK hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hwd.2.2.2.2.2.2.1
  exact B.argsLen_le heqLib hLibOK C6 hArgs2 hArgs2 hA6

private lemma pp_args_8 {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) (b : G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx P (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F7 : (canonPhase4Pad P (fun a => (Rs a).toOuterWireRealization)
      (packDummy b) ι ℓ).shape.Factors}
    (C7 : CanonSymFactors (canonPackS7 P Rs (packDummy b) ι ℓ) F7 lib)
    {maxArgs : ℕ} (hArgs2 : 2 ≤ maxArgs)
    (hA7 : ∀ p, ∀ op ∈ (C7.p p).ops, op.argsLen ≤ maxArgs) :
    ∀ p, ∀ op ∈ ((applyFlatStep (canonPackSt8 P hφ hc Rs (packDummy b) ι ℓ lib 2 hLibOK)
      heqLib hLibOK C7).p p).ops, op.argsLen ≤ maxArgs := by
  let S := packDummy b; let Rz := fun a => (Rs a).toOuterWireRealization
  have hdg := canonPack_deg_bounds P hφ hc b Rs ι ℓ
  have hwd := canonPack_width_bounds P hφ hc b hC₀ Rz ι ℓ
  have B := flatStepBound_refine (canonPackS7 P Rs S ι ℓ) (canonPackArc P Rz hφ hc S ι ℓ)
    (canonPackWidth P Rz hφ hc S ι ℓ) (canonPhase5Fine P Rz hφ hc S ι ℓ)
    (canonPhase5Fine_nodup P Rz hφ hc S ι ℓ) (canonPhase5Fine_mem P Rz hφ hc S ι ℓ)
    (canonPhase5_hsum P Rz hφ hc S ι ℓ) lib 2 hLibOK
    hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (canonPhase5Fine_length_le P Rz hφ hc S ι ℓ) hwd.2.2.2.2.2.2.2.2
  exact B.argsLen_le heqLib hLibOK C7 hArgs2 hArgs2 hA7

/-! ### Closed-form heap and cost arithmetic for Layout and Moves 6-9 -/

private lemma pp_lay_cost_arith {m nX L'' np sOps w : ℕ} (hb : nX * 2 ^ L'' ≤ np) :
    packLayoutCost m nX L'' w ≤ runCanonPackLayCostConst m * (np + sOps + 1) * (w + 1) := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hbS : nX * 2 ^ L'' ≤ S := hb.trans pp_np_le_S
  have a0 : 1200 * w + 5000 ≤ 5000 * (w + 1) := pp_lin_w (by decide) w
  have a1 : 1000 ≤ 1000 * S * (w + 1) :=
    (Nat.le_mul_of_pos_right 1000 hS1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  dsimp only [packLayoutCost, runCanonPackLayCostConst, runCanonPackGammaK]
  calc nX * 2 ^ L'' * (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) * (1200 * w + 5000)) + 1000
      ≤ S * (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) * (5000 * (w + 1))) +
          1000 * S * (w + 1) :=
        Nat.add_le_add (Nat.mul_le_mul hbS (Nat.mul_le_mul_left _ a0)) a1
    _ = _ := by ring

private lemma pp_st6_heap_arith {base numW numA5 numA6 sD6 sD5 sW pK v1K J gK F6 D5 D6 aK O
    np sOps : ℕ}
    (hb : base ≤ np) (hW : numW ≤ J * np) (hA5 : numA5 ≤ 8 * gK * np)
    (hA6 : numA6 ≤ 4 * gK * np) (hD6 : sD6 ≤ numW * (2 * D6))
    (hD5 : sD5 ≤ numW * (F6 * (3 + 6 * D5))) (hsW : sW ≤ aK * (O * np + sOps)) :
    base * pK + ((numA5 + 3 * numA6 + 5 * numW + sD6) +
      (4 + 5 * numW + 3 * numA6 + numW + 2 * numA6 + 2 * sD6) +
      (7 * numW + sD5) + (4 * numW + sW)) ≤
      (pK + v1K + 4 + 22 * J + 40 * gK + 6 * J * D6 + J * F6 * (3 + 6 * D5) +
        aK * (O + 1)) * (np + sOps + 1) := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hnS : np ≤ S := pp_np_le_S
  have t0 : base * pK ≤ pK * S := (Nat.mul_le_mul_right pK (hb.trans hnS)).trans_eq (by ring)
  have t1 : 4 ≤ 4 * S := Nat.le_mul_of_pos_right 4 hS1
  have hWS : numW ≤ J * S := hW.trans (Nat.mul_le_mul_left J hnS)
  have t2 : 22 * numW ≤ 22 * J * S := (Nat.mul_le_mul_left 22 hWS).trans_eq (by ring)
  have t3 : numA5 + 8 * numA6 ≤ 40 * gK * S := by
    have a : numA5 ≤ 8 * gK * S := hA5.trans (Nat.mul_le_mul_left _ hnS)
    have b : 8 * numA6 ≤ 8 * (4 * gK * S) :=
      Nat.mul_le_mul_left 8 (hA6.trans (Nat.mul_le_mul_left _ hnS))
    exact (Nat.add_le_add a b).trans_eq (by ring)
  have t4 : 3 * sD6 ≤ 6 * J * D6 * S :=
    (Nat.mul_le_mul_left 3 (hD6.trans (Nat.mul_le_mul_right _ hWS))).trans_eq (by ring)
  have t5 : sD5 ≤ J * F6 * (3 + 6 * D5) * S :=
    (hD5.trans (Nat.mul_le_mul_right _ hWS)).trans_eq (by ring)
  have t6 : sW ≤ aK * (O + 1) * S :=
    (hsW.trans (Nat.mul_le_mul_left aK pp_ob_le)).trans_eq (by ring)
  calc base * pK + ((numA5 + 3 * numA6 + 5 * numW + sD6) +
        (4 + 5 * numW + 3 * numA6 + numW + 2 * numA6 + 2 * sD6) +
        (7 * numW + sD5) + (4 * numW + sW))
      = base * pK + 0 + 4 + 22 * numW + (numA5 + 8 * numA6) + 3 * sD6 + sD5 + sW := by ring
    _ ≤ pK * S + v1K * S + 4 * S + 22 * J * S + 40 * gK * S + 6 * J * D6 * S +
          J * F6 * (3 + 6 * D5) * S + aK * (O + 1) * S :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add t0 (Nat.zero_le _)) t1) t2) t3) t4) t5) t6
    _ = _ := by ring

private lemma pp_st6_cost_arith {base numW numA5 numA6 sCh sO6 J gK F6 D5 D6 O np sOps
    maxArgs w : ℕ}
    (hb : base ≤ np) (hW : numW ≤ J * np) (hA5 : numA5 ≤ 8 * gK * np)
    (hA6 : numA6 ≤ 4 * gK * np) (hCh : sCh ≤ numW * F6) (hO6 : sO6 ≤ O * np + sOps) :
    (base * (J ^ 5 * (10000 * w + 100000)) + 1000 * w + 10000) +
      (100 + buildMergeCost numA5 numA6 numW F6 D5 D6 sCh sO6 maxArgs w) ≤
      (100000 * J ^ 5 + 10100 +
        costBdMergeConst F6 D5 D6 maxArgs * (12 * gK + J + J * F6 + O + 2)) *
        (np + sOps + 1) * (w + 1) := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hnS : np ≤ S := pp_np_le_S
  have hWS : numW ≤ J * S := hW.trans (Nat.mul_le_mul_left J hnS)
  have a0 : 10000 * w + 100000 ≤ 100000 * (w + 1) := pp_lin_w (by decide) w
  have a1 : 1000 * w + 10100 ≤ 10100 * (w + 1) * S :=
    (pp_lin_w (by decide) w).trans (Nat.le_mul_of_pos_right _ hS1)
  have h1 : base * (J ^ 5 * (10000 * w + 100000)) + (1000 * w + 10100) ≤
      (100000 * J ^ 5 + 10100) * S * (w + 1) :=
    (Nat.add_le_add (Nat.mul_le_mul (hb.trans hnS) (Nat.mul_le_mul_left _ a0)) a1).trans_eq
      (by ring)
  have hsz : numA5 + numA6 + numW + sCh + sO6 + 1 ≤ (12 * gK + J + J * F6 + O + 2) * S := by
    have t1 : numA5 ≤ 8 * gK * S := hA5.trans (Nat.mul_le_mul_left _ hnS)
    have t2 : numA6 ≤ 4 * gK * S := hA6.trans (Nat.mul_le_mul_left _ hnS)
    have t3 : sCh ≤ J * F6 * S := (hCh.trans (Nat.mul_le_mul_right _ hWS)).trans_eq (by ring)
    have t4 : sO6 ≤ (O + 1) * S := hO6.trans pp_ob_le
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add t1 t2) hWS) t3) t4) hS1).trans_eq (by ring)
  have h2 := (costBd_buildMergeCost_le numA5 numA6 numW F6 D5 D6 sCh sO6 maxArgs w).trans
    (Nat.mul_le_mul_right (w + 1) (Nat.mul_le_mul_left _ hsz))
  calc _ = (base * (J ^ 5 * (10000 * w + 100000)) + (1000 * w + 10100)) +
          buildMergeCost numA5 numA6 numW F6 D5 D6 sCh sO6 maxArgs w := by ring
    _ ≤ _ := (Nat.add_le_add h1 h2).trans_eq (by ring)

private lemma pp_st7_heap_arith {numW numA6 numZ sD6 sW J d' gK D6 aK O np sOps : ℕ}
    (hW : numW ≤ J * np) (hA7 : numA6 + numZ ≤ (4 * gK + J * d') * np)
    (hD6 : sD6 ≤ numW * (6 * D6 + 3)) (hsW : sW ≤ aK * (O * np + sOps)) :
    4 * numW * (1 + d') + ((11 * numW + 14 * (numA6 + numZ) + 4) +
      (7 * numW + sD6) + (4 * numW + sW)) ≤
      (4 * J * (1 + d') + 4 + 22 * J + 14 * (4 * gK + J * d') + J * (6 * D6 + 3) +
        aK * (O + 1)) * (np + sOps + 1) := by
  let S := np + sOps + 1
  have hnS : np ≤ S := pp_np_le_S
  have hWS : numW ≤ J * S := hW.trans (Nat.mul_le_mul_left J hnS)
  have t0 : 4 * numW * (1 + d') ≤ 4 * J * (1 + d') * S :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hWS)).trans_eq (by ring)
  have t1 : 4 ≤ 4 * S := Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)
  have t2 : 22 * numW ≤ 22 * J * S := (Nat.mul_le_mul_left 22 hWS).trans_eq (by ring)
  have t3 : 14 * (numA6 + numZ) ≤ 14 * (4 * gK + J * d') * S :=
    (Nat.mul_le_mul_left 14 (hA7.trans (Nat.mul_le_mul_left _ hnS))).trans_eq (by ring)
  have t4 : sD6 ≤ J * (6 * D6 + 3) * S :=
    (hD6.trans (Nat.mul_le_mul_right _ hWS)).trans_eq (by ring)
  have t5 : sW ≤ aK * (O + 1) * S :=
    (hsW.trans (Nat.mul_le_mul_left aK pp_ob_le)).trans_eq (by ring)
  calc _ = 4 * numW * (1 + d') + 4 + 22 * numW + 14 * (numA6 + numZ) + sD6 + sW := by ring
    _ ≤ _ := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add t0 t1) t2) t3) t4) t5).trans_eq (by ring)

private lemma pp_st7_cost_arith {base numW numA6 numZ sO7 J d' gK D6 O np sOps maxArgs w : ℕ}
    (hb : base ≤ np) (hW : numW ≤ J * np) (hA7 : numA6 + numZ ≤ (4 * gK + J * d') * np)
    (hO7 : sO7 ≤ O * np + sOps) :
    (base * (J * ((1 + d') * (250 * w + 4000))) + 200 * w + 2500) +
      (100 + buildPadZeroCost numW numA6 numZ D6 d' sO7 maxArgs w) ≤
      (4000 * J * (1 + d') + 2600 +
        costBdPadZeroConst D6 d' maxArgs * (J + 4 * gK + J * d' + O + 2)) *
        (np + sOps + 1) * (w + 1) := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hnS : np ≤ S := pp_np_le_S
  have a0 : 250 * w + 4000 ≤ 4000 * (w + 1) := pp_lin_w (by decide) w
  have a1 : 200 * w + 2600 ≤ 2600 * (w + 1) * S :=
    (pp_lin_w (by decide) w).trans (Nat.le_mul_of_pos_right _ hS1)
  have h1 : base * (J * ((1 + d') * (250 * w + 4000))) + (200 * w + 2600) ≤
      (4000 * J * (1 + d') + 2600) * S * (w + 1) :=
    (Nat.add_le_add (Nat.mul_le_mul (hb.trans hnS)
      (Nat.mul_le_mul_left J (Nat.mul_le_mul_left _ a0))) a1).trans_eq (by ring)
  have hsz : numW + numA6 + numZ + sO7 + 1 ≤ (J + 4 * gK + J * d' + O + 2) * S := by
    have t1 : numW ≤ J * S := hW.trans (Nat.mul_le_mul_left J hnS)
    have t2 : numA6 + numZ ≤ (4 * gK + J * d') * S := hA7.trans (Nat.mul_le_mul_left _ hnS)
    have t3 : sO7 ≤ (O + 1) * S := hO7.trans pp_ob_le
    calc numW + numA6 + numZ + sO7 + 1 = numW + (numA6 + numZ) + sO7 + 1 := by ring
      _ ≤ _ := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 t2) t3) hS1).trans_eq (by ring)
  have h2 := (costBd_buildPadZeroCost_le numW numA6 numZ D6 d' sO7 maxArgs w).trans
    (Nat.mul_le_mul_right (w + 1) (Nat.mul_le_mul_left _ hsz))
  calc _ = (base * (J * ((1 + d') * (250 * w + 4000))) + (200 * w + 2600)) +
          buildPadZeroCost numW numA6 numZ D6 d' sO7 maxArgs w := by ring
    _ ≤ _ := (Nat.add_le_add h1 h2).trans_eq (by ring)

private lemma pp_st8_heap_arith {numW numA8 sD8 sD8b sW J d' gK aK O np sOps : ℕ}
    (hW : numW ≤ J * np) (hA8 : numA8 = numW * d')
    (hD8 : sD8 ≤ numW * (2 * d')) (hD8b : sD8b ≤ numW * (3 + 6 * d'))
    (hsW : sW ≤ aK * (O * np + sOps)) :
    7 * (numW * d') + ((4 * numW + sD8) +
      (4 + 5 * numW + 3 * numA8 + numW + 2 * numA8 + 2 * sD8) +
      (7 * numW + sD8b) + (4 * numW + sW)) ≤
      (7 * J * d' + 4 * gK + 4 + 21 * J + 5 * J * d' + 6 * J * d' + J * (3 + 6 * d') +
        aK * (O + 1)) * (np + sOps + 1) := by
  let S := np + sOps + 1
  have hWS : numW ≤ J * S := hW.trans (Nat.mul_le_mul_left J pp_np_le_S)
  have hA8S : numW * d' ≤ J * d' * S := (Nat.mul_le_mul_right d' hWS).trans_eq (by ring)
  have t0 : 7 * (numW * d') ≤ 7 * J * d' * S := (Nat.mul_le_mul_left 7 hA8S).trans_eq (by ring)
  have t1 : 4 ≤ 4 * S := Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)
  have t2 : 21 * numW ≤ 21 * J * S := (Nat.mul_le_mul_left 21 hWS).trans_eq (by ring)
  have t3 : 5 * numA8 ≤ 5 * J * d' * S := by
    rw [hA8]; exact (Nat.mul_le_mul_left 5 hA8S).trans_eq (by ring)
  have t4 : 3 * sD8 ≤ 6 * J * d' * S :=
    (Nat.mul_le_mul_left 3 (hD8.trans (Nat.mul_le_mul_right _ hWS))).trans_eq (by ring)
  have t5 : sD8b ≤ J * (3 + 6 * d') * S :=
    (hD8b.trans (Nat.mul_le_mul_right _ hWS)).trans_eq (by ring)
  have t6 : sW ≤ aK * (O + 1) * S :=
    (hsW.trans (Nat.mul_le_mul_left aK pp_ob_le)).trans_eq (by ring)
  calc _ = 7 * (numW * d') + 0 + 4 + 21 * numW + 5 * numA8 + 3 * sD8 + sD8b + sW := by ring
    _ ≤ 7 * J * d' * S + 4 * gK * S + 4 * S + 21 * J * S + 5 * J * d' * S +
          6 * J * d' * S + J * (3 + 6 * d') * S + aK * (O + 1) * S :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add t0 (Nat.zero_le _)) t1) t2) t3) t4) t5) t6
    _ = _ := by ring

private lemma pp_st8_cost_arith {numW numA8 sO8 J d' D7 O np sOps maxArgs w : ℕ}
    (hW : numW ≤ J * np) (hA8 : numA8 = numW * d') (hO8 : sO8 ≤ O * np + sOps) :
    (80000 * (numW * d' * d') * (w + 1) + 2000) +
      (100 + buildRefineCost numW numA8 D7 d' d' sO8 maxArgs w) ≤
      (80000 * J * d' * d' + 2100 +
        costBdRefineConst D7 d' d' maxArgs * (J + J * d' + O + 2)) *
        (np + sOps + 1) * (w + 1) := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hWS : numW ≤ J * S := hW.trans (Nat.mul_le_mul_left J pp_np_le_S)
  have a0 : 80000 * (numW * d' * d') * (w + 1) ≤ 80000 * J * d' * d' * S * (w + 1) :=
    (Nat.mul_le_mul_right (w + 1) (Nat.mul_le_mul_left 80000
      (Nat.mul_le_mul_right d' (Nat.mul_le_mul_right d' hWS)))).trans_eq (by ring)
  have a1 : 2100 ≤ 2100 * S * (w + 1) :=
    (Nat.le_mul_of_pos_right 2100 hS1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  have hsz : numW + numA8 + sO8 + 1 ≤ (J + J * d' + O + 2) * S := by
    have t2 : numA8 ≤ J * d' * S := by
      rw [hA8]; exact (Nat.mul_le_mul_right d' hWS).trans_eq (by ring)
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hWS t2)
      (hO8.trans pp_ob_le)) hS1).trans_eq (by ring)
  have h2 := (costBd_buildRefineCost_le numW numA8 D7 d' d' sO8 maxArgs w).trans
    (Nat.mul_le_mul_right (w + 1) (Nat.mul_le_mul_left _ hsz))
  calc _ = (80000 * (numW * d' * d') * (w + 1) + 2100) +
          buildRefineCost numW numA8 D7 d' d' sO8 maxArgs w := by ring
    _ ≤ _ := (Nat.add_le_add (Nat.add_le_add a0 a1) h2).trans_eq (by ring)

private lemma pp_st9_heap_arith {numW numA8 sD8 sW J d' aK O np sOps : ℕ}
    (hW : numW ≤ J * np) (hA8 : numA8 = numW * d')
    (hD8 : sD8 ≤ numW * (6 * d' + 3)) (hsW : sW ≤ aK * (O * np + sOps)) :
    13 * (numW * d') + ((fgFromSymGraphHeapSz numW d' + numW + 2 * numA8) +
      (7 * numW + sD8) + (4 * numW + sW)) ≤
      (13 * J * d' + 4 + 17 * J + 9 * J * d' + J * (6 * d' + 3) + aK * (O + 1)) *
        (np + sOps + 1) := by
  let S := np + sOps + 1
  have hWS : numW ≤ J * S := hW.trans (Nat.mul_le_mul_left J pp_np_le_S)
  have hA8S : numW * d' ≤ J * d' * S := (Nat.mul_le_mul_right d' hWS).trans_eq (by ring)
  have t0 : 13 * (numW * d') ≤ 13 * J * d' * S := (Nat.mul_le_mul_left 13 hA8S).trans_eq (by ring)
  have t1 : 4 ≤ 4 * S := Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)
  have t2 : 17 * numW ≤ 17 * J * S := (Nat.mul_le_mul_left 17 hWS).trans_eq (by ring)
  have t3 : 9 * (numW * d') ≤ 9 * J * d' * S := (Nat.mul_le_mul_left 9 hA8S).trans_eq (by ring)
  have t4 : sD8 ≤ J * (6 * d' + 3) * S :=
    (hD8.trans (Nat.mul_le_mul_right _ hWS)).trans_eq (by ring)
  have t5 : sW ≤ aK * (O + 1) * S :=
    (hsW.trans (Nat.mul_le_mul_left aK pp_ob_le)).trans_eq (by ring)
  dsimp only [fgFromSymGraphHeapSz]; rw [hA8]
  calc _ = 13 * (numW * d') + 4 + 17 * numW + 9 * (numW * d') + sD8 + sW := by ring
    _ ≤ _ := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add t0 t1) t2) t3) t4) t5).trans_eq (by ring)

private lemma pp_st9_cost_arith {nX' numW numA8 sO9 J d' O np sOps maxArgs w : ℕ}
    (hX : nX' ≤ J * np) (hW : numW ≤ J * np) (hA8 : numA8 = numW * d')
    (hO9 : sO9 ≤ O * np + sOps) :
    (80000 * (numW * d' * d') * (w + 1) + 2000) +
      (100 + buildToLaneCost numA8 nX' numW d' d' sO9 maxArgs w) ≤
      (80000 * J * d' * d' + 2100 +
        costBdToLaneConst d' d' maxArgs * (J * d' + 2 * J + O + 2)) *
        (np + sOps + 1) * (w + 1) := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hnS : np ≤ S := pp_np_le_S
  have hWS : numW ≤ J * S := hW.trans (Nat.mul_le_mul_left J hnS)
  have hXS : nX' ≤ J * S := hX.trans (Nat.mul_le_mul_left J hnS)
  have a0 : 80000 * (numW * d' * d') * (w + 1) ≤ 80000 * J * d' * d' * S * (w + 1) :=
    (Nat.mul_le_mul_right (w + 1) (Nat.mul_le_mul_left 80000
      (Nat.mul_le_mul_right d' (Nat.mul_le_mul_right d' hWS)))).trans_eq (by ring)
  have a1 : 2100 ≤ 2100 * S * (w + 1) :=
    (Nat.le_mul_of_pos_right 2100 hS1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  have hsz : numA8 + nX' + numW + sO9 + 1 ≤ (J * d' + 2 * J + O + 2) * S := by
    have t1 : numA8 ≤ J * d' * S := by
      rw [hA8]; exact (Nat.mul_le_mul_right d' hWS).trans_eq (by ring)
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 hXS) hWS)
      (hO9.trans pp_ob_le)) hS1).trans_eq (by ring)
  have h2 := (costBd_buildToLaneCost_le numA8 nX' numW d' d' sO9 maxArgs w).trans
    (Nat.mul_le_mul_right (w + 1) (Nat.mul_le_mul_left _ hsz))
  calc _ = (80000 * (numW * d' * d') * (w + 1) + 2100) +
          buildToLaneCost numA8 nX' numW d' d' sO9 maxArgs w := by ring
    _ ≤ _ := (Nat.add_le_add (Nat.add_le_add a0 a1) h2).trans_eq (by ring)

/-! ### Generic `dvWorkD := min hpLo 300; hBuild*` tail runners -/

private lemma pp_merge_tail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh : FGShape} {P' : Type} [Fintype P'] [DecidableEq P']
    (S : CanonSlots sh) (π : sh.Pos → P')
    (ch : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (ch w').Nodup) (hcomp : ∀ w' v, v ∈ ch w')
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F : sh.Factors} (Cf : CanonSymFactors S F lib)
    {numV numA numW : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P')
    {wm w1 om : ℕ → ℕ} (hw1_lt : ∀ z, w1 z < 2 ^ w)
    {hpLo hp0 hp1 oldFg oldOps maxCh maxOld maxNew maxArgs hP hBnd r1 : ℕ}
    (h300 : 300 ≤ hpLo) (h0_300 : 300 ≤ hp0) (h01 : hp0 ≤ hp1) (h1_hi : hp1 ≤ hp0 + hP)
    (h1_hp : w1 dvHeap = hp1) (h1_fg : w1 dvCurFg = oldFg) (h1_ops : w1 dvCurOpsPtr = oldOps)
    (h1_p2 : w1 dvP2 = numW) (h1_mem0 : ∀ x, 300 ≤ x → x < hp0 → w1 x = wm x)
    (h1_wa3 : 300 ≤ w1 dvWorkA) (h1_wae : w1 dvWorkA + numV ≤ hp1)
    (h1_wb3 : 300 ≤ w1 dvWorkB) (h1_wbe : w1 dvWorkB + 2 * numW ≤ hp1)
    (h1_pi : ∀ v : Fin numV, w1 (w1 dvWorkA + v.val) = (cW.symm (π (cV v))).val)
    (h1_ch : ∀ k : Fin numW, let l := ch (cW k); let p := w1 (w1 dvWorkB + 2 * k.val)
      w1 (w1 dvWorkB + 2 * k.val + 1) = l.length ∧
      (0 < l.length → 300 ≤ p ∧ p + l.length ≤ hp1) ∧
      ∀ i : Fin l.length, w1 (p + i.val) = (cV.symm (l[i.val]'i.isLt).1).val)
    (hFG : FGMem wm oldFg S cV cA 300 hp0)
    (hO3 : 300 ≤ oldOps) (hOE : oldOps + 4 * numV ≤ hp0)
    (hOps : OpsArrMem (sh := sh) wm oldOps numV cV Cf 300 hp0)
    (hArgsC : ∀ v, ∀ op ∈ (Cf.p v).ops, op.argsLen ≤ maxArgs) (hArgs_h : maxArgs < 2 ^ (w - 1))
    (hMCh : ∀ w', (ch w').length ≤ maxCh)
    (hMO : ∀ v, S.outDeg v ≤ maxOld ∧ S.inDeg v ≤ maxOld)
    (hCh_h : maxCh < 2 ^ (w - 1)) (hO_h : maxOld < 2 ^ (w - 1)) (hN_h : maxNew < 2 ^ (w - 1))
    (hV_h : numV < 2 ^ (w - 1)) (hA_h : numA < 2 ^ (w - 1)) (hW_h : numW < 2 ^ (w - 1)) :
    let S' := S.merge π ch hnd hcomp
    let St := flatStep_merge S π ch hnd hcomp lib 2 hLibOK
    let Cn := applyFlatStep St heqLib hLibOK Cf
    let numA' := (mergeExtArcList (fun e => (cW.symm (π (sh.src (cA e)))).val)
      (fun e => (cW.symm (π (sh.dst (cA e)))).val) numA).length
    let cM := buildMergeCost numA numA' numW maxCh maxOld maxNew
      (∑ k : Fin numW, (ch (cW k)).length) (∑ k : Fin numW, (Cn.p (cW k)).ops.length) maxArgs w
    (_hMN : ∀ w', S'.outDeg w' ≤ maxNew ∧ S'.inDeg w' ≤ maxNew) →
    (_h3A'_h : 3 * numA' < 2 ^ (w - 1)) →
    (_hNT : ∀ w', S'.nBits w' + St.τ w' < 2 ^ w) →
    (_hWr : ∀ w', (Cn.p w').numIn + (Cn.p w').numHid < 2 ^ w) →
    (_hHt : hP + ((numA + 3 * numA' + 5 * numW + ∑ k : Fin numW,
        (S'.outDeg (cW k) + S'.inDeg (cW k))) +
      (4 + 5 * numW + 3 * numA' + numW + 2 * numA' +
        2 * ∑ k : Fin numW, (S'.outDeg (cW k) + S'.inDeg (cW k))) +
      (7 * numW + ∑ k : Fin numW, (3 * (ch (cW k)).length +
        ∑ i : Fin (ch (cW k)).length,
          3 * (S.outDeg ((ch (cW k))[i.val]'i.isLt).1 +
            S.inDeg ((ch (cW k))[i.val]'i.isLt).1))) +
      (4 * numW + ∑ k : Fin numW,
        (7 * (Cn.p (cW k)).ops.length + 2 * ((Cn.p (cW k)).ops.map (·.argsLen)).sum))) ≤ hBnd) →
    (_hEnd : hp0 + hBnd < 2 ^ w) → (_hr : 100 + cM ≤ r1) →
    ∃ (w3 : ℕ → ℕ) (r3 : ℕ),
      evalMemStmt w R A u Dc (.seq (hAssign dvWorkD (eC (min hpLo 300))) hBuildMerge)
        w1 om r1 = some (w3, om, r3) ∧
      r1 - (100 + cM) ≤ r3 ∧ (∀ z, w3 z < 2 ^ w) ∧ hp1 ≤ w3 dvHeap ∧ w3 dvHeap ≤ hp0 + hBnd ∧
      FGMem w3 (w3 dvCurFg) S' cW (mergeExtArcEquiv cA cW π) 300 (w3 dvHeap) ∧
      300 ≤ w3 dvCurOpsPtr ∧ w3 dvCurOpsPtr + 4 * numW ≤ w3 dvHeap ∧
      OpsArrMem (sh := sh.mergeShape π) w3 (w3 dvCurOpsPtr) numW cW Cn 300 (w3 dvHeap) ∧
      (∀ x, 32 ≤ x → x ≠ dvWorkD → x ∉ buildMergeClobs →
        (x < hp1 ∨ w3 dvHeap ≤ x) → w3 x = w1 x) := by
  intro S' St Cn numA' cM hMN h3A'_h hNT hWr hHt hEnd hr
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have hmin : min hpLo 300 = 300 := Nat.min_eq_right h300
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    runCanonPack_eval_assign_const (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvWorkD (min hpLo 300) (hmin.symm ▸ pp_300_lt hw) hw1_lt
      (Nat.le_trans (Nat.le_add_right _ _) hr)
  have h2_mem : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx =>
    hf2 x (Nat.le_trans (by decide) hx)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : dvWorkD < 300) hx))
  have h20 : ∀ x, 300 ≤ x → x < hp0 → w2 x = wm x := fun x a b => (h2_mem x a).trans (h1_mem0 x a b)
  have hhp_le : hp1 + (numA + 3 * numA' + 5 * numW +
        ∑ k : Fin numW, (S'.outDeg (cW k) + S'.inDeg (cW k))) +
      (4 + 5 * numW + 3 * numA' + numW + 2 * numA' +
        ∑ k : Fin numW, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k))) +
      (7 * numW + ∑ k : Fin numW, (3 * (ch (cW k)).length +
        ∑ i : Fin (ch (cW k)).length,
          3 * (S.outDeg ((ch (cW k))[i.val]'i.isLt).1 +
            S.inDeg ((ch (cW k))[i.val]'i.isLt).1))) +
      (4 * numW + ∑ k : Fin numW,
        (7 * (Cn.p (cW k)).ops.length + 2 * ((Cn.p (cW k)).ops.map (·.argsLen)).sum)) ≤
      hp0 + hBnd := by
    rw [← Finset.mul_sum]; exact pp_add6_le h1_hi hHt
  obtain ⟨w3, r3, ev3, hr3, hFG3, hO3', hOE', hOps3, h13, h3_hi, _, hf3⟩ :=
    evalMemStmt_hBuildMerge (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S π ch hnd hcomp heqLib hLibOK Cf cV cA cW hw2_lt
      oldFg oldOps (w1 dvWorkA) (w1 dvWorkB) 300 hp0 hp1 maxCh maxOld maxNew maxArgs
      hArgsC hArgs_h le_rfl h0_300 h01 hO3 hOE
      (fun _ => h1_wa3) h1_wae (fun _ => h1_wb3) h1_wbe
      (fgMem_frame hFG h20)
      (opsArrMem_frame (sh := sh) cV hOps
        (fun x a b => h20 x (Nat.le_trans hO3 a) (Nat.lt_of_lt_of_le b hOE)) h20)
      (fun v => (h2_mem _ (pp_ge_add h1_wa3 _)).trans (h1_pi v))
      (pp_hdr_frame (fun k => (ch (cW k)).length)
        (fun k i => (cV.symm ((ch (cW k))[i.val]'i.isLt).1).val) h1_wb3 h2_mem h1_ch)
      hMCh hMO hMN hCh_h hO_h hN_h hV_h hA_h hW_h h3A'_h hNT hWr
      (Nat.lt_of_le_of_lt hhp_le hEnd)
      ((hf2 _ (by decide) (by decide)).trans h1_fg)
      ((hf2 _ (by decide) (by decide)).trans h1_ops)
      ((hf2 _ (by decide) (by decide)).trans h1_p2)
      (hf2 _ (by decide) (by decide)) (hf2 _ (by decide) (by decide))
      (h2_wd.trans hmin) ((hf2 _ (by decide) (by decide)).trans h1_hp)
      (pp_rem_step le_rfl hr hr2)
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hw1_lt ev2 ev3, pp_rem_fin2 le_rfl hr2 hr3, hw3_lt,
    h13, h3_hi.trans hhp_le, hFG3, hO3', hOE',
    opsArrMem_mono (sh := sh.mergeShape π) cW (pp_ge_add hO3' _) le_rfl hOps3,
    fun x hx hne hnot hrg => (hf3 x hx hnot hrg).trans (hf2 x hx hne)⟩

private lemma pp_pad_tail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh : FGShape} (S : CanonSlots sh)
    {Z : Type} [Fintype Z] [DecidableEq Z] (zs zd : Z → sh.Pos)
    (zO : ∀ v, List {z : Z // zs z = v}) (zO_nd : ∀ v, (zO v).Nodup) (zO_m : ∀ v z, z ∈ zO v)
    (zI : ∀ v, List {z : Z // zd z = v}) (zI_nd : ∀ v, (zI v).Nodup) (zI_m : ∀ v z, z ∈ zI v)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F : sh.Factors} (Cf : CanonSymFactors S F lib)
    {numV numA numZ : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc) (cZ : Fin numZ ≃ Z)
    {wm w1 om : ℕ → ℕ} (hw1_lt : ∀ z, w1 z < 2 ^ w)
    (zOP zIP : Fin numV → ℕ)
    {hpLo hp0 hp1 oldFg oldOps maxOld maxZ maxArgs hP hBnd r1 : ℕ}
    (h300 : 300 ≤ hpLo) (h0_300 : 300 ≤ hp0) (h01 : hp0 ≤ hp1) (h1_hi : hp1 ≤ hp0 + hP)
    (h1_hp : w1 dvHeap = hp1) (h1_fg : w1 dvCurFg = oldFg) (h1_ops : w1 dvCurOpsPtr = oldOps)
    (h1_p2 : w1 dvP2 = numV) (h1_td : w1 dvTmpD = numZ)
    (h1_mem0 : ∀ x, 300 ≤ x → x < hp0 → w1 x = wm x)
    (h1_wa3 : 300 ≤ w1 dvWorkA) (h1_wae : w1 dvWorkA + 2 * numV ≤ hp1)
    (h1_wb3 : 300 ≤ w1 dvWorkB) (h1_wbe : w1 dvWorkB + 2 * numV ≤ hp1)
    (h1_wc3 : 300 ≤ w1 dvWorkC) (h1_wce : w1 dvWorkC + 3 * numZ ≤ hp1)
    (h1_zoh : ∀ k : Fin numV, w1 (w1 dvWorkA + 2 * k.val) = zOP k ∧
      w1 (w1 dvWorkA + 2 * k.val + 1) = (zO (cV k)).length)
    (h1_zol : ∀ k : Fin numV, 0 < (zO (cV k)).length → 300 ≤ zOP k ∧
      zOP k + (zO (cV k)).length ≤ hp1 ∧ ∀ j : Fin (zO (cV k)).length,
        w1 (zOP k + j.val) = (cZ.symm ((zO (cV k))[j.val]'j.isLt).1).val)
    (h1_zih : ∀ k : Fin numV, w1 (w1 dvWorkB + 2 * k.val) = zIP k ∧
      w1 (w1 dvWorkB + 2 * k.val + 1) = (zI (cV k)).length)
    (h1_zil : ∀ k : Fin numV, 0 < (zI (cV k)).length → 300 ≤ zIP k ∧
      zIP k + (zI (cV k)).length ≤ hp1 ∧ ∀ j : Fin (zI (cV k)).length,
        w1 (zIP k + j.val) = (cZ.symm ((zI (cV k))[j.val]'j.isLt).1).val)
    (h1_za : ∀ z : Fin numZ, w1 (w1 dvWorkC + 3 * z.val) = (cV.symm (zs (cZ z))).val ∧
      w1 (w1 dvWorkC + 3 * z.val + 1) = (cV.symm (zd (cZ z))).val ∧
      w1 (w1 dvWorkC + 3 * z.val + 2) = 0)
    (hFG : FGMem wm oldFg S cV cA 300 hp0)
    (hO3 : 300 ≤ oldOps) (hOE : oldOps + 4 * numV ≤ hp0)
    (hOps : OpsArrMem (sh := sh) wm oldOps numV cV Cf 300 hp0)
    (hArgsC : ∀ v, ∀ op ∈ (Cf.p v).ops, op.argsLen ≤ maxArgs) (hArgs_h : maxArgs < 2 ^ (w - 1))
    (hMO : ∀ v, S.outDeg v ≤ maxOld ∧ S.inDeg v ≤ maxOld)
    (hMZ : ∀ v, (zO v).length ≤ maxZ ∧ (zI v).length ≤ maxZ)
    (hD_h : maxOld + maxZ < 2 ^ (w - 1))
    (hV_h : numV < 2 ^ (w - 1)) (hA_h : 3 * (numA + numZ) < 2 ^ (w - 1)) :
    let S' := S.padZero Z zs zd zO zO_nd zO_m zI zI_nd zI_m
    let Cn := applyFlatStep (flatStep_padZero S Z zs zd zO zO_nd zO_m zI zI_nd zI_m
      lib 2 hLibOK) heqLib hLibOK Cf
    let cP := buildPadZeroCost numV numA numZ maxOld maxZ
      (∑ k : Fin numV, (Cn.p (cV k)).ops.length) maxArgs w
    (_hNB : ∀ v, S'.nBits v < 2 ^ w) →
    (_hWr : ∀ v, (Cn.p v).numIn + (Cn.p v).numHid < 2 ^ w) →
    (_hHt : hP + ((11 * numV + 14 * (numA + numZ) + 4) +
      (7 * numV + ∑ k : Fin numV, (3 * (S.outDeg (cV k) + S.inDeg (cV k)) + 3)) +
      (4 * numV + ∑ k : Fin numV,
        (7 * (Cn.p (cV k)).ops.length + 2 * ((Cn.p (cV k)).ops.map (·.argsLen)).sum))) ≤ hBnd) →
    (_hEnd : hp0 + hBnd < 2 ^ w) → (_hr : 100 + cP ≤ r1) →
    ∃ (w3 : ℕ → ℕ) (r3 : ℕ),
      evalMemStmt w R A u Dc (.seq (hAssign dvWorkD (eC (min hpLo 300))) hBuildPadZero)
        w1 om r1 = some (w3, om, r3) ∧
      r1 - (100 + cP) ≤ r3 ∧ (∀ z, w3 z < 2 ^ w) ∧ hp1 ≤ w3 dvHeap ∧ w3 dvHeap ≤ hp0 + hBnd ∧
      FGMem w3 (w3 dvCurFg) S' cV (padZeroArcEquiv cA cZ) 300 (w3 dvHeap) ∧
      300 ≤ w3 dvCurOpsPtr ∧ w3 dvCurOpsPtr + 4 * numV ≤ w3 dvHeap ∧
      OpsArrMem (sh := sh.padZeroShape Z zs zd) w3 (w3 dvCurOpsPtr) numV cV Cn 300 (w3 dvHeap) ∧
      (∀ x, 32 ≤ x → x ≠ dvWorkD → x ∉ buildPadZeroClobs →
        (x < hp1 ∨ w3 dvHeap ≤ x) → w3 x = w1 x) := by
  intro S' Cn cP hNB hWr hHt hEnd hr
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have hmin : min hpLo 300 = 300 := Nat.min_eq_right h300
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    runCanonPack_eval_assign_const (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvWorkD (min hpLo 300) (hmin.symm ▸ pp_300_lt hw) hw1_lt
      (Nat.le_trans (Nat.le_add_right _ _) hr)
  have h2_mem : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx =>
    hf2 x (Nat.le_trans (by decide) hx)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : dvWorkD < 300) hx))
  have h20 : ∀ x, 300 ≤ x → x < hp0 → w2 x = wm x := fun x a b => (h2_mem x a).trans (h1_mem0 x a b)
  obtain ⟨h2_zoh, h2_zol⟩ := pp_zlist_frame zOP (fun k => (zO (cV k)).length)
    (fun k j => (cZ.symm ((zO (cV k))[j.val]'j.isLt).1).val) h1_wa3 h2_mem h1_zoh h1_zol
  obtain ⟨h2_zih, h2_zil⟩ := pp_zlist_frame zIP (fun k => (zI (cV k)).length)
    (fun k j => (cZ.symm ((zI (cV k))[j.val]'j.isLt).1).val) h1_wb3 h2_mem h1_zih h1_zil
  have hhp_le := pp_add5_le h1_hi hHt
  obtain ⟨w3, r3, ev3, hr3, hFG3, hO3', hOE', hOps3, h13, h3_hi, hf3⟩ :=
    evalMemStmt_hBuildPadZero (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S zs zd zO zO_nd zO_m zI zI_nd zI_m heqLib hLibOK Cf cV cA cZ hw2_lt
      oldFg oldOps (w1 dvWorkA) (w1 dvWorkB) (w1 dvWorkC) 300 hp0 hp1 maxOld maxZ maxArgs
      zOP zIP hArgsC hArgs_h le_rfl h0_300 h01 hO3 hOE
      h1_wa3 h1_wae h1_wb3 h1_wbe (fun _ => h1_wc3) h1_wce
      (fgMem_frame hFG h20)
      (opsArrMem_frame (sh := sh) cV hOps
        (fun x a b => h20 x (Nat.le_trans hO3 a) (Nat.lt_of_lt_of_le b hOE)) h20)
      h2_zoh h2_zol h2_zih h2_zil
      (fun z => let ⟨a, b, c⟩ := h1_za z
        ⟨(h2_mem _ (pp_ge_add h1_wc3 _)).trans a, (h2_mem _ (pp_ge_add2 h1_wc3 _ _)).trans b,
         (h2_mem _ (pp_ge_add2 h1_wc3 _ _)).trans c⟩)
      hMO hMZ hD_h hV_h hA_h (fun k => hNB (cV k)) hWr (Nat.lt_of_le_of_lt hhp_le hEnd)
      ((hf2 _ (by decide) (by decide)).trans h1_fg)
      ((hf2 _ (by decide) (by decide)).trans h1_ops)
      ((hf2 _ (by decide) (by decide)).trans h1_p2)
      (hf2 _ (by decide) (by decide)) (hf2 _ (by decide) (by decide))
      (hf2 _ (by decide) (by decide)) ((hf2 _ (by decide) (by decide)).trans h1_td)
      (h2_wd.trans hmin) ((hf2 _ (by decide) (by decide)).trans h1_hp)
      (pp_rem_step le_rfl hr hr2)
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hw1_lt ev2 ev3, pp_rem_fin2 le_rfl hr2 hr3, hw3_lt,
    h13, h3_hi.trans hhp_le, hFG3, hO3', hOE',
    opsArrMem_mono (sh := sh.padZeroShape Z zs zd) cV (pp_ge_add hO3' _) le_rfl hOps3,
    fun x hx hne hnot hrg => (hf3 x hx hnot hrg).trans (hf2 x hx hne)⟩

private lemma pp_refine_tail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F : sh.Factors} (Cf : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib 2)
    {numV numA numA' : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numV ≃ sh'.Pos) (cA' : Fin numA' ≃ sh'.Arc)
    (fineList : Fin numA → List (Fin numA'))
    (hπ : ∀ v : Fin numV, D.π (cV v) = cW v)
    (hOutL : ∀ v : Fin numV,
      (List.finRange (S'.outDeg (cW v))).map (fun j => (cA'.symm (S'.outSlots (cW v) j).1).val) =
      ((List.finRange (S.outDeg (cV v))).map fun i =>
        (fineList (cA.symm (S.outSlots (cV v) i).1)).map (·.val)).flatten)
    (hInL : ∀ v : Fin numV,
      (List.finRange (S'.inDeg (cW v))).map (fun j => (cA'.symm (S'.inSlots (cW v) j).1).val) =
      ((List.finRange (S.inDeg (cV v))).map fun i =>
        (fineList (cA.symm (S.inSlots (cV v) i).1)).map (·.val)).flatten)
    (hFSum : ∀ c : Fin numA, ∑ k : Fin (fineList c).length,
      sh'.b (cA' ((fineList c)[k.val]'k.isLt)) = sh.b (cA c))
    (hCh : ∀ v : Fin numV, St.children (cW v) = [⟨cV v, hπ v⟩])
    (hTau : ∀ w', St.τ w' = 0) (hPK : ∀ w', (St.pK w').numHid = 0 ∧ (St.pK w').ops = [])
    (hCp : ∀ v : Fin numV,
      St.copies (cW v) ⟨0, by rw [hCh v]; simp⟩ =
      ((List.finRange (S.outDeg (cV v))).map fun i =>
        (List.finRange (fineList (cA.symm (S.outSlots (cV v) i).1)).length).map fun k =>
          let c := cA.symm (S.outSlots (cV v) i).1
          let e := (fineList c)[k.val]'k.isLt
          (S.outOff (cV v) i + finPrefixTake (fun q =>
            sh'.b (cA' ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S'.outDeg (cW v)),
             if (S'.outSlots (cW v) j).1 = cA' e then S'.outOff (cW v) j else 0,
           sh'.b (cA' e))).flatten ++
      ((List.finRange (S.inDeg (cV v))).map fun i =>
        (List.finRange (fineList (cA.symm (S.inSlots (cV v) i).1)).length).map fun k =>
          let c := cA.symm (S.inSlots (cV v) i).1
          let e := (fineList c)[k.val]'k.isLt
          (S.inOff (cV v) i + finPrefixTake (fun q =>
            sh'.b (cA' ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S'.inDeg (cW v)),
             if (S'.inSlots (cW v) j).1 = cA' e then S'.inOff (cW v) j else 0,
           sh'.b (cA' e))).flatten)
    {wm w1 om : ℕ → ℕ} (hw1_lt : ∀ z, w1 z < 2 ^ w)
    {hpLo hp0 hp1 oldFg oldOps maxOld maxFine maxNew maxArgs hP hBnd r1 : ℕ}
    (h300 : 300 ≤ hpLo) (h0_300 : 300 ≤ hp0) (h01 : hp0 ≤ hp1) (h1_hi : hp1 ≤ hp0 + hP)
    (h1_hp : w1 dvHeap = hp1) (h1_fg : w1 dvCurFg = oldFg) (h1_ops : w1 dvCurOpsPtr = oldOps)
    (h1_p2 : w1 dvP2 = numV) (h1_td : w1 dvTmpD = numA')
    (h1_mem0 : ∀ x, 300 ≤ x → x < hp0 → w1 x = wm x)
    (h1_wa3 : 300 ≤ w1 dvWorkA) (h1_wae : w1 dvWorkA + 2 * numA ≤ hp1)
    (h1_wc3 : 300 ≤ w1 dvWorkC) (h1_wce : w1 dvWorkC + 3 * numA' ≤ hp1)
    (h1_fine : ∀ c : Fin numA, let fP := w1 (w1 dvWorkA + 2 * c.val)
      w1 (w1 dvWorkA + 2 * c.val + 1) = (fineList c).length ∧
      (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ hp1) ∧
      ∀ k : Fin (fineList c).length, w1 (fP + k.val) = ((fineList c)[k.val]'k.isLt).val)
    (h1_arc : ∀ e : Fin numA',
      w1 (w1 dvWorkC + 3 * e.val) = (cW.symm (sh'.src (cA' e))).val ∧
      w1 (w1 dvWorkC + 3 * e.val + 1) = (cW.symm (sh'.dst (cA' e))).val ∧
      w1 (w1 dvWorkC + 3 * e.val + 2) = sh'.b (cA' e))
    (hFG : FGMem wm oldFg S cV cA 300 hp0)
    (hO3 : 300 ≤ oldOps) (hOE : oldOps + 4 * numV ≤ hp0)
    (hOps : OpsArrMem (sh := sh) wm oldOps numV cV Cf 300 hp0)
    (hArgsC : ∀ v, ∀ op ∈ (Cf.p v).ops, op.argsLen ≤ maxArgs) (hArgs_h : maxArgs < 2 ^ (w - 1))
    (hMO : ∀ v, S.outDeg v ≤ maxOld ∧ S.inDeg v ≤ maxOld)
    (hMF : ∀ c, (fineList c).length ≤ maxFine)
    (hMN : ∀ v, S'.outDeg v ≤ maxNew ∧ S'.inDeg v ≤ maxNew)
    (hO_h : maxOld < 2 ^ (w - 1)) (hF_h : maxFine < 2 ^ (w - 1)) (hN_h : maxNew < 2 ^ (w - 1))
    (hV_h : numV < 2 ^ (w - 1)) (hA_h : numA < 2 ^ (w - 1)) (hA'_h : numA' < 2 ^ (w - 1))
    (hNB : ∀ v, S'.nBits v < 2 ^ w) :
    let Cn := applyFlatStep St heqLib hLibOK Cf
    let cR := buildRefineCost numV numA' maxOld maxFine maxNew
      (∑ k : Fin numV, (Cn.p (cW k)).ops.length) maxArgs w
    (_hWr : ∀ v, (Cn.p v).numIn + (Cn.p v).numHid < 2 ^ w) →
    (_hHt : hP + ((4 * numV + ∑ k : Fin numV, (S'.outDeg (cW k) + S'.inDeg (cW k))) +
      (4 + 5 * numV + 3 * numA' + numV + 2 * numA' +
        2 * ∑ k : Fin numV, (S'.outDeg (cW k) + S'.inDeg (cW k))) +
      (7 * numV + ∑ k : Fin numV, (3 + 3 * (S'.outDeg (cW k) + S'.inDeg (cW k)))) +
      (4 * numV + ∑ k : Fin numV,
        (7 * (Cn.p (cW k)).ops.length + 2 * ((Cn.p (cW k)).ops.map (·.argsLen)).sum))) ≤ hBnd) →
    (_hEnd : hp0 + hBnd < 2 ^ w) → (_hr : 100 + cR ≤ r1) →
    ∃ (w3 : ℕ → ℕ) (r3 : ℕ),
      evalMemStmt w R A u Dc (.seq (hAssign dvWorkD (eC (min hpLo 300))) hBuildRefine)
        w1 om r1 = some (w3, om, r3) ∧
      r1 - (100 + cR) ≤ r3 ∧ (∀ z, w3 z < 2 ^ w) ∧ hp1 ≤ w3 dvHeap ∧ w3 dvHeap ≤ hp0 + hBnd ∧
      FGMem w3 (w3 dvCurFg) S' cW cA' 300 (w3 dvHeap) ∧
      300 ≤ w3 dvCurOpsPtr ∧ w3 dvCurOpsPtr + 4 * numV ≤ w3 dvHeap ∧
      OpsArrMem (sh := sh') w3 (w3 dvCurOpsPtr) numV cW Cn 300 (w3 dvHeap) ∧
      (∀ x, 32 ≤ x → x ≠ dvWorkD → x ∉ buildRefineClobs →
        (x < hp1 ∨ w3 dvHeap ≤ x) → w3 x = w1 x) := by
  intro Cn cR hWr hHt hEnd hr
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have hmin : min hpLo 300 = 300 := Nat.min_eq_right h300
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    runCanonPack_eval_assign_const (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvWorkD (min hpLo 300) (hmin.symm ▸ pp_300_lt hw) hw1_lt
      (Nat.le_trans (Nat.le_add_right _ _) hr)
  have h2_mem : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx =>
    hf2 x (Nat.le_trans (by decide) hx)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : dvWorkD < 300) hx))
  have h20 : ∀ x, 300 ≤ x → x < hp0 → w2 x = wm x := fun x a b => (h2_mem x a).trans (h1_mem0 x a b)
  have hhp_le : hp1 + (4 * numV + ∑ k : Fin numV, (S'.outDeg (cW k) + S'.inDeg (cW k))) +
      (4 + 5 * numV + 3 * numA' + numV + 2 * numA' +
        ∑ k : Fin numV, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k))) +
      (7 * numV + ∑ k : Fin numV, (3 + 3 * (S'.outDeg (cW k) + S'.inDeg (cW k)))) +
      (4 * numV + ∑ k : Fin numV,
        (7 * (Cn.p (cW k)).ops.length + 2 * ((Cn.p (cW k)).ops.map (·.argsLen)).sum)) ≤
      hp0 + hBnd := by
    rw [← Finset.mul_sum]; exact pp_add6_le h1_hi hHt
  obtain ⟨w3, r3, ev3, hr3, hFG3, hO3', hOE', hOps3, h13, h3_hi, hf3⟩ :=
    evalMemStmt_hBuildRefine (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw heqLib hLibOK Cf St cV cA cW cA' fineList hπ hOutL hInL hFSum hCh hTau hPK hCp
      hw2_lt oldFg oldOps (w1 dvWorkA) (w1 dvWorkC) 300 hp0 hp1 maxOld maxFine maxNew maxArgs
      hArgsC hArgs_h le_rfl h0_300 h01 hO3 hOE
      (fun _ => h1_wa3) h1_wae (fun _ => h1_wc3) h1_wce
      (fgMem_frame hFG h20)
      (opsArrMem_frame (sh := sh) cV hOps
        (fun x a b => h20 x (Nat.le_trans hO3 a) (Nat.lt_of_lt_of_le b hOE)) h20)
      (pp_hdr_frame (fun c => (fineList c).length)
        (fun c k => ((fineList c)[k.val]'k.isLt).val) h1_wa3 h2_mem h1_fine)
      (fun e => let ⟨a, b, c⟩ := h1_arc e
        ⟨(h2_mem _ (pp_ge_add h1_wc3 _)).trans a, (h2_mem _ (pp_ge_add2 h1_wc3 _ _)).trans b,
         (h2_mem _ (pp_ge_add2 h1_wc3 _ _)).trans c⟩)
      hMO hMF hMN hO_h hF_h hN_h hV_h hA_h hA'_h hNB hWr
      (Nat.lt_of_le_of_lt hhp_le hEnd)
      ((hf2 _ (by decide) (by decide)).trans h1_fg)
      ((hf2 _ (by decide) (by decide)).trans h1_ops)
      ((hf2 _ (by decide) (by decide)).trans h1_p2)
      ((hf2 _ (by decide) (by decide)).trans h1_td)
      (hf2 _ (by decide) (by decide)) (hf2 _ (by decide) (by decide))
      (h2_wd.trans hmin) ((hf2 _ (by decide) (by decide)).trans h1_hp)
      (pp_rem_step le_rfl hr hr2)
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hw1_lt ev2 ev3, pp_rem_fin2 le_rfl hr2 hr3, hw3_lt,
    h13, h3_hi.trans hhp_le, hFG3, hO3', hOE',
    opsArrMem_mono (sh := sh') cW (pp_ge_add hO3' _) le_rfl hOps3,
    fun x hx hne hnot hrg => (hf3 x hx hnot hrg).trans (hf2 x hx hne)⟩

private lemma pp_toLane_tail {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf' : CanonCfg) (d' : ℕ) (hd' : cf'.G.d = d') (hd'_pos : 0 < d')
    {sh : FGShape} (S : CanonSlots sh)
    (ePos : sh.Pos ≃ cf'.G.Pos) (eArc : sh.Arc ≃ cf'.G.Arc)
    (hsrc : ∀ e, cf'.G.arcSrc (eArc e) = ePos (sh.src e))
    (hdst : ∀ e, cf'.G.arcDst (eArc e) = ePos (sh.dst e))
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F : sh.Factors} (Cf : CanonSymFactors S F lib)
    {F' : LaneFactors cf'.G (fun f => sh.b (eArc.symm f))}
    (hF' : laneToFG F' = (sh.toLaneLocal cf'.G ePos eArc hsrc hdst).apply F)
    {numV numA : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    {wm w1 om : ℕ → ℕ} (hw1_lt : ∀ z, w1 z < 2 ^ w)
    {hpLo hp0 hp1 oldFg oldOps maxArgs hP hBnd r1 : ℕ}
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0) (h01 : hp0 ≤ hp1) (h1_hi : hp1 ≤ hp0 + hP)
    (h1_hp : w1 dvHeap = hp1) (h1_gr : hp0 ≤ w1 dvCurGraph)
    (h1_fg : w1 dvCurFg = oldFg) (h1_ops : w1 dvCurOpsPtr = oldOps)
    (h1_mem0 : ∀ x, 300 ≤ x → x < hp0 → w1 x = wm x)
    (h1_geom : SymGraphGeomMem w1 cf' (fun f => sh.b (eArc.symm f)) 300 hp1)
    (h1_wa3 : 300 ≤ w1 dvWorkA) (h1_wae : w1 dvWorkA + cf'.G.numPos ≤ hp1)
    (h1_wb3 : 300 ≤ w1 dvWorkB) (h1_wbe : w1 dvWorkB + 4 * numA ≤ hp1)
    (h1_ov : ∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      w1 (w1 dvWorkA + k.val) = (cV.symm (ePos.symm (canonPosEquiv cf' k))).val)
    (h1_atl : ∀ e : Fin numA, let f := eArc (cA e)
      w1 (w1 dvWorkB + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
      w1 (w1 dvWorkB + 4 * e.val + 1) = f.1.2.val ∧
      w1 (w1 dvWorkB + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
      w1 (w1 dvWorkB + 4 * e.val + 3) = (cf'.G.inSlot f.1).val)
    (hFG : FGMem wm oldFg S cV cA 300 hp0)
    (hO3 : 300 ≤ oldOps) (hOE : oldOps + 4 * numV ≤ hp0)
    (hOps : OpsArrMem (sh := sh) wm oldOps numV cV Cf 300 hp0)
    (hArgsC : ∀ v, ∀ op ∈ (Cf.p v).ops, op.argsLen ≤ maxArgs) (hArgs_h : maxArgs < 2 ^ (w - 1))
    (hDeg : ∀ v, S.outDeg v = d' ∧ S.inDeg v = d') (hnp' : cf'.G.numPos = numV)
    (hd'_h : d' < 2 ^ (w - 1)) (hV_h : numV < 2 ^ (w - 1)) (hA_h : numA < 2 ^ (w - 1))
    (h2L'_h : 2 ^ cf'.G.L < 2 ^ (w - 1))
    (hNB : ∀ q, (laneCanonSlots cf'.G (fun f => sh.b (eArc.symm f))).nBits q < 2 ^ w) :
    let Cn := applyFlatStep (flatStep_toLane S cf'.G ePos eArc hsrc hdst lib 2 hLibOK)
      heqLib hLibOK Cf
    let cTL := buildToLaneCost numA cf'.nX cf'.G.numPos cf'.G.d d'
      (∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (Cn.p (canonPosEquiv cf' k)).ops.length) maxArgs w
    (_hWr : ∀ q, (Cn.p q).numIn + (Cn.p q).numHid < 2 ^ w) →
    (_hHt : hP + ((fgFromSymGraphHeapSz numV d' + numV + 2 * numA) +
      (7 * numV + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (3 * (S.outDeg (ePos.symm (canonPosEquiv cf' k)) +
          S.inDeg (ePos.symm (canonPosEquiv cf' k))) + 3)) +
      (4 * numV + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (7 * (Cn.p (canonPosEquiv cf' k)).ops.length +
          2 * ((Cn.p (canonPosEquiv cf' k)).ops.map (·.argsLen)).sum))) ≤ hBnd) →
    (_hEnd : hp0 + hBnd < 2 ^ w) → (_hr : 100 + cTL ≤ r1) →
    ∃ (w3 : ℕ → ℕ) (r3 : ℕ),
      evalMemStmt w R A u Dc (.seq (hAssign dvWorkD (eC (min hpLo 300))) hBuildToLane)
        w1 om r1 = some (w3, om, r3) ∧
      r1 - (100 + cTL) ≤ r3 ∧ (∀ z, w3 z < 2 ^ w) ∧ hp1 ≤ w3 dvHeap ∧ w3 dvHeap ≤ hp0 + hBnd ∧
      SymGraphMem w3 cf' (fun f => sh.b (eArc.symm f)) (Cn.congrFactors hF'.symm) hpLo ∧
      (∀ x, 32 ≤ x → x ≠ dvWorkD → x ∉ buildToLaneClobs →
        (x < hp1 ∨ w3 dvHeap ≤ x) → w3 x = w1 x) := by
  intro Cn cTL hWr hHt hEnd hr
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have h1_300 : 300 ≤ hp1 := Nat.le_trans h0_300 h01
  have hmin : min hpLo 300 = 300 := Nat.min_eq_right h300
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    runCanonPack_eval_assign_const (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvWorkD (min hpLo 300) (hmin.symm ▸ pp_300_lt hw) hw1_lt
      (Nat.le_trans (Nat.le_add_right _ _) hr)
  have h2_mem : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx =>
    hf2 x (Nat.le_trans (by decide) hx)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : dvWorkD < 300) hx))
  have h20 : ∀ x, 300 ≤ x → x < hp0 → w2 x = wm x := fun x a b => (h2_mem x a).trans (h1_mem0 x a b)
  have h2_geom : SymGraphGeomMem w2 cf' (fun f => sh.b (eArc.symm f)) 300 hp1 :=
    runCanonPack_geomMem_frame h1_geom le_rfl
      ⟨hf2 _ (by decide) (by decide), hf2 _ (by decide) (by decide),
       hf2 _ (by decide) (by decide), hf2 _ (by decide) (by decide),
       hf2 _ (by decide) (by decide), hf2 _ (by decide) (by decide)⟩
      (fun x hx1 _ => h2_mem x hx1)
  have hhp_le : hp1 + (fgFromSymGraphHeapSz cf'.G.numPos cf'.G.d + cf'.G.numPos + 2 * numA) +
      (7 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (3 * (S.outDeg (ePos.symm (canonPosEquiv cf' k)) +
          S.inDeg (ePos.symm (canonPosEquiv cf' k))) + 3)) +
      (4 * cf'.G.numPos + ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        (7 * (Cn.p (canonPosEquiv cf' k)).ops.length +
          2 * ((Cn.p (canonPosEquiv cf' k)).ops.map (·.argsLen)).sum)) ≤ hp0 + hBnd := by
    rw [hnp', hd']; exact pp_add5_le h1_hi hHt
  obtain ⟨w3, r3, ev3, hr3, h3_sym, _, _, h13, h3_hi, hf3⟩ :=
    evalMemStmt_hBuildToLane (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf' (hd'.symm ▸ hd'_pos) S ePos eArc hsrc hdst heqLib hLibOK Cf hF' cV cA hw2_lt
      oldFg oldOps (w1 dvWorkA) (w1 dvWorkB) 300 hp0 hp1 d' maxArgs
      hArgsC hArgs_h le_rfl h0_300 h01 hO3 hOE
      h1_wa3 h1_wae (fun _ => h1_wb3) h1_wbe h2_geom (fgMem_frame hFG h20)
      (opsArrMem_frame (sh := sh) cV hOps
        (fun x a b => h20 x (Nat.le_trans hO3 a) (Nat.lt_of_lt_of_le b hOE)) h20)
      (fun k => (h2_mem _ (pp_ge_add h1_wa3 _)).trans (h1_ov k))
      (pp_atl_frame cA eArc h1_wb3 h2_mem h1_atl)
      (fun v => ⟨(hDeg v).1.le, (hDeg v).2.le⟩) hd'_h hV_h hA_h (hd'.symm ▸ hd'_h) h2L'_h
      (hnp'.symm ▸ hV_h) hNB hWr (Nat.lt_of_le_of_lt hhp_le hEnd)
      ((hf2 _ (by decide) (by decide)).trans h1_fg)
      ((hf2 _ (by decide) (by decide)).trans h1_ops)
      (hf2 _ (by decide) (by decide)) (hf2 _ (by decide) (by decide))
      (h2_wd.trans hmin) ((hf2 _ (by decide) (by decide)).trans h1_hp)
      (pp_rem_step le_rfl hr hr2)
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  have h3_gr : w3 dvCurGraph = w1 dvCurGraph :=
    (hf3 _ (by decide) pp_btl_keep_graph
      (Or.inl (Nat.lt_of_lt_of_le (by decide) h1_300))).trans (hf2 _ (by decide) (by decide))
  rcases h3_sym with ⟨s1, s2, s3, s4, _, s6, s7, s8, s9, s10, s11⟩
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hw1_lt ev2 ev3, pp_rem_fin2 le_rfl hr2 hr3, hw3_lt,
    h13, h3_hi.trans hhp_le,
    ⟨s1, s2, s3, s4, h3_gr.symm ▸ Nat.le_trans hHp0 h1_gr, s6, s7, s8, s9, s10, s11⟩,
    fun x hx hne hnot hrg => (hf3 x hx hnot hrg).trans (hf2 x hx hne)⟩

/-! ### Stage runners for Moves 6, 7, 8, and 9 -/

private lemma pp_stage_frame {wm w1 w3 : ℕ → ℕ} {c1 c3 : List ℕ} {hp0 hp1 hp3 x : ℕ}
    (h01 : hp0 ≤ hp1) (h13 : hp1 ≤ hp3)
    (hf1 : ∀ y, 32 ≤ y → y ∉ c1 → (y < hp0 ∨ hp1 ≤ y) → w1 y = wm y)
    (hf23 : ∀ y, 32 ≤ y → y ≠ dvWorkD → y ∉ c3 → (y < hp1 ∨ hp3 ≤ y) → w3 y = w1 y)
    (hx : 32 ≤ x) (hnot : x ∉ c1 ++ [dvWorkD] ++ c3) (hrg : x < hp0 ∨ hp3 ≤ x) :
    w3 x = wm x :=
  (hf23 x hx
    (fun hm => hnot (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr hm))))
    (fun hm => hnot (List.mem_append_right _ hm)) (pp_rg_widen hrg h01 le_rfl)).trans
    (hf1 x hx (fun hm => hnot (List.mem_append_left _ (List.mem_append_left _ hm)))
      (pp_rg_widen hrg le_rfl h13))

private lemma pp_K6 (m Csym maxArgs : ℕ) :
    runCanonPackV1K m ≤ runCanonPackSt6HeapConst m Csym maxArgs ∧
    8 * runCanonPackGammaK m ≤ runCanonPackSt6HeapConst m Csym maxArgs ∧
    lanePackJ (2 ^ m) ≤ runCanonPackSt6HeapConst m Csym maxArgs ∧
    12 * runCanonPackGammaK m ≤ runCanonPackSt6HeapConst m Csym maxArgs := by
  dsimp only [runCanonPackSt6HeapConst]; omega

private lemma pp_K7 (m Csym maxArgs : ℕ) :
    lanePackJ (2 ^ m) ≤ runCanonPackSt7HeapConst m Csym maxArgs ∧
    3 * (4 * runCanonPackGammaK m + lanePackJ (2 ^ m) * lanePackDPrime m) ≤
      runCanonPackSt7HeapConst m Csym maxArgs := by
  dsimp only [runCanonPackSt7HeapConst]; omega

private lemma pp_K8 (m Csym maxArgs : ℕ) :
    lanePackJ (2 ^ m) ≤ runCanonPackSt8HeapConst m Csym maxArgs ∧
    4 * runCanonPackGammaK m + lanePackJ (2 ^ m) * lanePackDPrime m ≤
      runCanonPackSt8HeapConst m Csym maxArgs ∧
    lanePackJ (2 ^ m) * lanePackDPrime m ≤ runCanonPackSt8HeapConst m Csym maxArgs := by
  dsimp only [runCanonPackSt8HeapConst]
  have h1 : lanePackJ (2 ^ m) * lanePackDPrime m ≤
      7 * lanePackJ (2 ^ m) * lanePackDPrime m := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
  omega

private lemma pp_K9 (m Csym maxArgs : ℕ) :
    lanePackJ (2 ^ m) ≤ runCanonPackSt9HeapConst m Csym maxArgs ∧
    lanePackJ (2 ^ m) * lanePackDPrime m ≤ runCanonPackSt9HeapConst m Csym maxArgs := by
  dsimp only [runCanonPackSt9HeapConst]
  have h1 : lanePackJ (2 ^ m) * lanePackDPrime m ≤
      13 * lanePackJ (2 ^ m) * lanePackDPrime m := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
  omega

attribute [local irreducible] padZeroArcEquiv

private lemma pp_run_st6 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F5 : (canonPhase3 (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι).shape.Factors}
    (C5 : CanonSymFactors (canonPackS5 (canonPackSetup cf.G hd hL cf.eX) Rs (packDummy b) ι)
      F5 lib)
    {hpLo hp0 colP phiP numPos sumOps maxArgs rem : ℕ} {wm om : ℕ → ℕ}
    (hwm : ∀ z, wm z < 2 ^ w) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hNP : cf.G.numPos ≤ numPos)
    (hCol : 300 ≤ colP ∧ colP + cf.nX ≤ hp0) (hPhi : 300 ≤ phiP ∧ phiP + cf.nX ≤ hp0)
    (hArgs_h : maxArgs < 2 ^ (w - 1)) (hDeg_h : runCanonPackPostDegConst m < 2 ^ (w - 1))
    (hA5 : ∀ v, ∀ op ∈ (C5.p v).ops, op.argsLen ≤ maxArgs) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b; let Rz := fun a => (Rs a).toOuterWireRealization
    let S5 := canonPackS5 P Rs S ι; let S6 := canonPackS6 P Rs S ι ℓ
    let numW := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L'
    let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let numV1 := numW + (cf.nX * 2 ^ cf.G.L + numΓ * 2)
    let cV1 := packPhase1PosEquiv P cf.eX; let cV6 := packNewPosEquiv P cf.eX
    let cA5 : Fin (0 + numΓ * Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
      substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P cf.eX)
    let C6 := applyFlatStep (canonPackSt6 P Rs S ι ℓ lib 2 hLibOK) heqLib hLibOK C5
    let hBnd := runCanonPackSt6HeapConst m Csym maxArgs * (numPos + sumOps + 1)
    let cBnd := runCanonPackSt6CostConst m Csym maxArgs * (numPos + sumOps + 1) * (w + 1)
    (∀ p, (canonPack6Children P S ℓ p).length ≤ canonPackF6 m) →
    (∀ p, S5.outDeg p ≤ canonPackDeg5 m ∧ S5.inDeg p ≤ canonPackDeg5 m) →
    (∀ p, S6.outDeg p ≤ canonPackDeg6 m ∧ S6.inDeg p ≤ canonPackDeg6 m) →
    (∀ p, S6.nBits p + (canonPackSt6 P Rs S ι ℓ lib 2 hLibOK).τ p < 2 ^ w) →
    (∀ p, (C6.p p).numIn + (C6.p p).numHid < 2 ^ w) →
    (∑ p, (C6.p p).ops.length ≤ canonPackOpos m Csym * numPos + sumOps) →
    (∀ p, ∀ op ∈ (C6.p p).ops, op.argsLen ≤ maxArgs) →
    SymGraphGeomMem wm cf b 300 hp0 → PackColorMem wm colP phiP cf hd hL →
    FGMem wm (wm dvCurFg) S5 cV1 cA5 300 hp0 →
    300 ≤ wm dvCurOpsPtr → wm dvCurOpsPtr + 4 * numV1 ≤ hp0 →
    OpsArrMem (sh := (canonPhase3 P Rz S ι).shape) wm (wm dvCurOpsPtr) numV1 cV1 C5 300 hp0 →
    wm dvColArrPtr = colP → wm dvPhiArrPtr = phiP →
    wm dvLayoutL = (if ℓ then 1 else 0) → wm dvHeap = hp0 →
    hp0 + hBnd < 2 ^ (w - 1) → cBnd ≤ rem →
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc (hRunCanonPackSt6 m hpLo) wm om rem = some (wm', om, rem') ∧
      rem - cBnd ≤ rem' ∧ (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + hBnd ∧
      FGMem wm' (wm' dvCurFg) S6 cV6
        (mergeExtArcEquiv (sh := (canonPhase3 P Rz S ι).shape) cA5 cV6 (canonLayoutHost P S ℓ))
        300 (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numW ≤ wm' dvHeap ∧
      OpsArrMem (sh := (canonPhase4 P Rz S ι ℓ).shape)
        wm' (wm' dvCurOpsPtr) numW cV6 C6 300 (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ runCanonPackSt6Clobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P S Rz S5 S6 numW numΓ numV1 cV1 cV6 cA5 C6 hBnd cBnd
    hCh hD5 hD6 hNT hWr hO6 hA6 hG hPC hFG hO3 hOE hOps hColS hPhiS hLay hHp hEnd hrem
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hEnd_w := pp_half_lt hEnd
  obtain ⟨_, hbase, hW, hGm, hV1, _⟩ := runCanonPack_sizes_le cf hd hL hNP
  let gK := runCanonPackGammaK m; let J := lanePackJ (2 ^ m)
  let F6 := canonPackF6 m; let D5 := canonPackDeg5 m; let D6 := canonPackDeg6 m
  have hA5_le : 0 + numΓ * Fintype.card six_site_net.E ≤ 8 * gK * numPos := by
    have hc : Fintype.card six_site_net.E = 8 := Fintype.card_fin 8
    rw [hc, Nat.zero_add, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 8 hGm).trans_eq (by ring)
  have hA6_eq := packPost2_cA6_length P (canonPackSetup_phiGood cf.G hd hL cf.eX) cf.eX Rz S ι ℓ
  let numA6 := (mergeExtArcList
    (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.src (cA5 e)))).val)
    (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.dst (cA5 e)))).val)
    (0 + numΓ * Fintype.card six_site_net.E)).length
  have hA6_le : numA6 ≤ 4 * gK * numPos := by
    have he : numA6 = numΓ * 4 := hA6_eq
    rw [he, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 4 hGm).trans_eq (by ring)
  have hsD6 : ∑ k : Fin numW, (S6.outDeg (cV6 k) + S6.inDeg (cV6 k)) ≤ numW * (2 * D6) :=
    pp_sum_const_le _ fun k =>
      (Nat.add_le_add (hD6 (cV6 k)).1 (hD6 (cV6 k)).2).trans_eq (by ring)
  have hsD5 : ∑ k : Fin numW, (3 * (canonPack6Children P S ℓ (cV6 k)).length +
      ∑ i : Fin (canonPack6Children P S ℓ (cV6 k)).length,
        3 * (S5.outDeg ((canonPack6Children P S ℓ (cV6 k))[i.val]'i.isLt).1 +
          S5.inDeg ((canonPack6Children P S ℓ (cV6 k))[i.val]'i.isLt).1)) ≤
      numW * (F6 * (3 + 6 * D5)) :=
    pp_sum_const_le _ fun k => by
      have hi := pp_sum_const_le
        (fun i : Fin (canonPack6Children P S ℓ (cV6 k)).length =>
          3 * (S5.outDeg ((canonPack6Children P S ℓ (cV6 k))[i.val]'i.isLt).1 +
            S5.inDeg ((canonPack6Children P S ℓ (cV6 k))[i.val]'i.isLt).1))
        (K := 6 * D5) fun i =>
          (Nat.mul_le_mul_left 3 (Nat.add_le_add (hD5 _).1 (hD5 _).2)).trans_eq (by ring)
      exact ((Nat.add_le_add_left hi _).trans_eq (by ring)).trans
        (Nat.mul_le_mul_right (3 + 6 * D5) (hCh (cV6 k)))
  have hsCh : ∑ k : Fin numW, (canonPack6Children P S ℓ (cV6 k)).length ≤ numW * F6 :=
    pp_sum_const_le _ fun k => hCh (cV6 k)
  have hsO6 : ∑ k : Fin numW, (C6.p (cV6 k)).ops.length ≤
      canonPackOpos m Csym * numPos + sumOps :=
    (Fintype.sum_equiv cV6 (fun k => (C6.p (cV6 k)).ops.length)
      (fun p => (C6.p p).ops.length) (fun _ => rfl)).trans_le hO6
  have hsW := (costBd_sum_op_words_le (fun k => C6.p (cV6 k)) (fun k => hA6 (cV6 k))).trans
    (Nat.mul_le_mul_left _ hsO6)
  have hHt := pp_st6_heap_arith (pK := J * (4 + 6 * lanePackBigK (2 ^ m) +
      16 * (2 ^ m * lanePackQ (2 ^ m)))) (v1K := runCanonPackV1K m)
    hbase hW hA5_le hA6_le hsD6 hsD5 hsW
  have hCt := pp_st6_cost_arith (D5 := D5) (D6 := D6) (maxArgs := maxArgs) (w := w)
    hbase hW hA5_le hA6_le hsCh hsO6
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h01, h1_hi, h1_p2, h1_wa3, h1_wae, h1_wb3, h1_wbe,
      h1_pi, h1_ch, hf1⟩ :=
    evalMemStmt_hBuildPackSt6Params (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b S ℓ hwm colP phiP 300 hp0 le_rfl hCol hPhi
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left ((Nat.le_add_right _ _).trans hHt) hp0) hEnd_w)
      hG hColS hPhiS hPC hLay hHp ((Nat.le_add_right _ _).trans (hCt.trans hrem))
  have hdp := pp_deg_parts m
  have hnS : numPos ≤ numPos + sumOps + 1 := pp_np_le_S
  have hK6 := pp_K6 m Csym maxArgs
  obtain ⟨w3, r3, ev23, hr23, hw3_lt, h13, h3_hi, hFG3, hO3', hOE', hOps3, hf23⟩ :=
    pp_merge_tail (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S5 (canonLayoutHost P S ℓ) (canonPack6Children P S ℓ)
      (canonPack6Children_nodup P S ℓ) (canonPack6Children_mem P S ℓ)
      heqLib hLibOK C5 cV1 cA5 cV6 hw1_lt h300 h0_300 h01 h1_hi rfl
      (hf1 _ (by decide) pp_p6_fg_ops.1 (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      (hf1 _ (by decide) pp_p6_fg_ops.2 (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      h1_p2 (fun x a b => hf1 x (Nat.le_trans (by decide) a)
        (pp_notMem_ge300 (fun y hy => (packSt6Clobs_bounds y hy).2) a) (Or.inl b))
      h1_wa3 h1_wae h1_wb3 h1_wbe h1_pi h1_ch hFG hO3 hOE hOps hA5 hArgs_h hCh hD5
      (Nat.lt_of_le_of_lt hdp.1 hDeg_h) (Nat.lt_of_le_of_lt hdp.2.1 hDeg_h)
      (Nat.lt_of_le_of_lt hdp.2.2.1 hDeg_h)
      (pp_lt_of_heap (hV1.trans (Nat.mul_le_mul_left _ hnS)) hK6.1 hEnd)
      (pp_lt_of_heap (hA5_le.trans (Nat.mul_le_mul_left _ hnS)) hK6.2.1 hEnd)
      (pp_lt_of_heap (hW.trans (Nat.mul_le_mul_left _ hnS)) hK6.2.2.1 hEnd)
      hD6 (pp_lt_of_heap ((Nat.mul_le_mul_left 3 (hA6_le.trans
        (Nat.mul_le_mul_left _ hnS))).trans_eq (by ring)) hK6.2.2.2 hEnd)
      hNT hWr hHt hEnd_w (pp_rem_step hCt hrem hr1)
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hwm ev1 ev23, pp_rem_fin2 hCt hr1 hr23, hw3_lt,
    h01.trans h13, h3_hi, hFG3, hO3', hOE', hOps3,
    fun x hx hnot hrg => pp_stage_frame h01 h13 hf1 hf23 hx hnot hrg⟩

private lemma pp_run_st7 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F6 : (canonPhase4 (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι ℓ).shape.Factors}
    (C6 : CanonSymFactors (canonPackS6 (canonPackSetup cf.G hd hL cf.eX) Rs (packDummy b) ι ℓ)
      F6 lib)
    {hpLo hp0 numPos sumOps maxArgs rem : ℕ} {wm om : ℕ → ℕ}
    (hwm : ∀ z, wm z < 2 ^ w) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hNP : cf.G.numPos ≤ numPos)
    (hArgs_h : maxArgs < 2 ^ (w - 1)) (hDeg_h : runCanonPackPostDegConst m < 2 ^ (w - 1))
    (hA6 : ∀ v, ∀ op ∈ (C6.p v).ops, op.argsLen ≤ maxArgs) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b; let Rz := fun a => (Rs a).toOuterWireRealization
    let S6 := canonPackS6 P Rs S ι ℓ; let S7 := canonPackS7 P Rs S ι ℓ
    let numW := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L'
    let cV6 := packNewPosEquiv P cf.eX
    let cA5 : Fin (0 + cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) *
        Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
      substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P cf.eX)
    let cA6 := mergeExtArcEquiv (sh := (canonPhase3 P Rz S ι).shape) cA5 cV6
      (canonLayoutHost P S ℓ)
    let C7 := applyFlatStep (canonPackSt7 P Rs S ι ℓ lib 2 hLibOK) heqLib hLibOK C6
    let hBnd := runCanonPackSt7HeapConst m Csym maxArgs * (numPos + sumOps + 1)
    let cBnd := runCanonPackSt7CostConst m Csym maxArgs * (numPos + sumOps + 1) * (w + 1)
    (∀ p, S6.outDeg p ≤ canonPackDeg6 m ∧ S6.inDeg p ≤ canonPackDeg6 m) →
    (∀ p, S7.nBits p < 2 ^ w) →
    (∀ p, (C7.p p).numIn + (C7.p p).numHid < 2 ^ w) →
    (∑ p, (C7.p p).ops.length ≤ canonPackOpos m Csym * numPos + sumOps) →
    (∀ p, ∀ op ∈ (C7.p p).ops, op.argsLen ≤ maxArgs) →
    FGMem wm (wm dvCurFg) S6 cV6 cA6 300 hp0 →
    300 ≤ wm dvCurOpsPtr → wm dvCurOpsPtr + 4 * numW ≤ hp0 →
    OpsArrMem (sh := (canonPhase4 P Rz S ι ℓ).shape) wm (wm dvCurOpsPtr) numW cV6 C6 300 hp0 →
    wm dvCurNX = cf.nX → wm dvCurL = cf.G.L →
    wm dvLayoutL = (if ℓ then 1 else 0) → wm dvHeap = hp0 →
    hp0 + hBnd < 2 ^ (w - 1) → cBnd ≤ rem →
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc (hRunCanonPackSt7 m hpLo) wm om rem = some (wm', om, rem') ∧
      rem - cBnd ≤ rem' ∧ (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + hBnd ∧
      FGMem wm' (wm' dvCurFg) S7 cV6 (padZeroArcEquiv cA6 (packPadZEquiv P cf.eX ℓ))
        300 (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numW ≤ wm' dvHeap ∧
      OpsArrMem (sh := (canonPhase4Pad P Rz S ι ℓ).shape)
        wm' (wm' dvCurOpsPtr) numW cV6 C7 300 (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ runCanonPackSt7Clobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P S Rz S6 S7 numW cV6 cA5 cA6 C7 hBnd cBnd
    hD6 hNB hWr hO7 hA7 hFG hO3 hOE hOps hNX hLS hLay hHp hEnd hrem
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hEnd_w := pp_half_lt hEnd
  obtain ⟨_, hbase, hW, hGm, _, _⟩ := runCanonPack_sizes_le cf hd hL hNP
  let gK := runCanonPackGammaK m; let J := lanePackJ (2 ^ m); let d' := lanePackDPrime m
  let numZ := cf.nX * J * P.padCount ℓ * 2 ^ L''
  have hpc_le : P.padCount ℓ ≤ d' :=
    (Nat.le_add_left (P.padCount ℓ) _).trans_eq (P.sum_lPar_add_padCount ℓ)
  have hZ_le : numZ ≤ J * d' * numPos := by
    calc numZ = (cf.nX * J * 2 ^ L'') * P.padCount ℓ := by dsimp only [numZ]; ring
      _ ≤ (J * numPos) * d' := Nat.mul_le_mul hW hpc_le
      _ = J * d' * numPos := by ring
  have hA6_eq := packPost2_cA6_length P (canonPackSetup_phiGood cf.G hd hL cf.eX) cf.eX Rz S ι ℓ
  have hA7_le : (mergeExtArcList
      (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.src (cA5 e)))).val)
      (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.dst (cA5 e)))).val)
      (0 + cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) *
        Fintype.card six_site_net.E)).length + numZ ≤ (4 * gK + J * d') * numPos := by
    dsimp only at hA6_eq; rw [hA6_eq, Nat.mul_comm _ 4]
    exact (Nat.add_le_add (Nat.mul_le_mul_left 4 hGm) hZ_le).trans_eq (by ring)
  have hsD6 : ∑ k : Fin numW, (3 * (S6.outDeg (cV6 k) + S6.inDeg (cV6 k)) + 3) ≤
      numW * (6 * canonPackDeg6 m + 3) :=
    pp_sum_const_le _ fun k =>
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3
        (Nat.add_le_add (hD6 (cV6 k)).1 (hD6 (cV6 k)).2)) 3).trans_eq (by ring)
  have hsO7 : ∑ k : Fin numW, (C7.p (cV6 k)).ops.length ≤
      canonPackOpos m Csym * numPos + sumOps :=
    (Fintype.sum_equiv cV6 (fun k => (C7.p (cV6 k)).ops.length)
      (fun p => (C7.p p).ops.length) (fun _ => rfl)).trans_le hO7
  have hsW := (costBd_sum_op_words_le (fun k => C7.p (cV6 k)) (fun k => hA7 (cV6 k))).trans
    (Nat.mul_le_mul_left _ hsO7)
  have hHt := pp_st7_heap_arith hW hA7_le hsD6 hsW
  have hCt := pp_st7_cost_arith (D6 := canonPackDeg6 m) (maxArgs := maxArgs) (w := w)
    hbase hW hA7_le hsO7
  obtain ⟨w1, r1, zOP, zIP, ev1, hr1, hw1_lt, h01, h1_hi, h1_p2, h1_td,
      h1_wa3, h1_wae, h1_wb3, h1_wbe, h1_wc3, h1_wce, h1_zoh, h1_zol, h1_zih, h1_zil,
      h1_za, hf1⟩ :=
    evalMemStmt_hBuildPackSt7Params (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL ℓ hwm hp0 h0_300
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left ((Nat.le_add_right _ _).trans hHt) hp0) hEnd_w)
      hNX hLS hLay hHp ((Nat.le_add_right _ _).trans (hCt.trans hrem))
  have hnS : numPos ≤ numPos + sumOps + 1 := pp_np_le_S
  have hK7 := pp_K7 m Csym maxArgs
  obtain ⟨w3, r3, ev23, hr23, hw3_lt, h13, h3_hi, hFG3, hO3', hOE', hOps3, hf23⟩ :=
    pp_pad_tail (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      (sh := (canonPhase4 P Rz S ι ℓ).shape) (Z := P.PadZ ℓ)
      hw S6 (fun z => (z.1.1, z.2)) (fun z => (canonTagShift P z.1.1, z.2))
      (canonPackPadOutList P ℓ) (canonPackPadOutList_nodup P ℓ) (canonPackPadOutList_mem P ℓ)
      (canonPackPadInList P ℓ) (canonPackPadInList_nodup P ℓ) (canonPackPadInList_mem P ℓ)
      heqLib hLibOK C6 cV6 cA6 (packPadZEquiv P cf.eX ℓ) hw1_lt zOP zIP
      h300 h0_300 h01 h1_hi rfl
      (hf1 _ (by decide) pp_p7_fg_ops.1 (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      (hf1 _ (by decide) pp_p7_fg_ops.2 (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      h1_p2 h1_td (fun x a b => hf1 x (Nat.le_trans (by decide) a)
        (pp_notMem_ge300 (fun y hy => (packSt7Clobs_bounds y hy).2) a) (Or.inl b))
      h1_wa3 h1_wae h1_wb3 h1_wbe h1_wc3 h1_wce h1_zoh h1_zol h1_zih h1_zil h1_za
      hFG hO3 hOE hOps hA6 hArgs_h hD6
      (fun p => ⟨canonPackPadOutList_length_le P ℓ p, canonPackPadInList_length_le P ℓ p⟩)
      (Nat.lt_of_le_of_lt (pp_deg_parts m).2.2.2.2 hDeg_h)
      (pp_lt_of_heap (hW.trans (Nat.mul_le_mul_left _ hnS)) hK7.1 hEnd)
      (pp_lt_of_heap ((Nat.mul_le_mul_left 3 (hA7_le.trans
        (Nat.mul_le_mul_left _ hnS))).trans_eq (by ring)) hK7.2 hEnd)
      hNB hWr hHt hEnd_w (pp_rem_step hCt hrem hr1)
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hwm ev1 ev23, pp_rem_fin2 hCt hr1 hr23, hw3_lt,
    h01.trans h13, h3_hi, hFG3, hO3', hOE', hOps3,
    fun x hx hnot hrg => pp_stage_frame h01 h13 hf1 hf23 hx hnot hrg⟩

private lemma pp_run_st8 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F7 : (canonPhase4Pad (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι ℓ).shape.Factors}
    (C7 : CanonSymFactors (canonPackS7 (canonPackSetup cf.G hd hL cf.eX) Rs (packDummy b) ι ℓ)
      F7 lib)
    {hpLo hp0 colP phiP numPos sumOps maxArgs rem : ℕ} {wm om : ℕ → ℕ}
    (hwm : ∀ z, wm z < 2 ^ w) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hNP : cf.G.numPos ≤ numPos)
    (hCol : 300 ≤ colP ∧ colP + cf.nX ≤ hp0) (hPhi : 300 ≤ phiP ∧ phiP + cf.nX ≤ hp0)
    (hArgs_h : maxArgs < 2 ^ (w - 1)) (hDeg_h : runCanonPackPostDegConst m < 2 ^ (w - 1))
    (hA7 : ∀ v, ∀ op ∈ (C7.p v).ops, op.argsLen ≤ maxArgs) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b; let Rz := fun a => (Rs a).toOuterWireRealization
    let S7 := canonPackS7 P Rs S ι ℓ
    let S8 := canonPackS8 P (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts Rs S ι ℓ
    let numW := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L'
    let cV6 := packNewPosEquiv P cf.eX
    let cA5 : Fin (0 + cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) *
        Fintype.card six_site_net.E) ≃ (canonPhase3 P Rz S ι).shape.Arc :=
      substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P cf.eX)
    let cA6 := mergeExtArcEquiv (sh := (canonPhase3 P Rz S ι).shape) cA5 cV6
      (canonLayoutHost P S ℓ)
    let cA7 := padZeroArcEquiv cA6 (packPadZEquiv P cf.eX ℓ)
    let cA8 := packPackedArcEquiv P cf.eX (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts ℓ
    let C8 := applyFlatStep (canonPackSt8 P (canonPackSetup_phiGood cf.G hd hL cf.eX)
      P.roleCounts Rs S ι ℓ lib 2 hLibOK) heqLib hLibOK C7
    let hBnd := runCanonPackSt8HeapConst m Csym maxArgs * (numPos + sumOps + 1)
    let cBnd := runCanonPackSt8CostConst m Csym maxArgs * (numPos + sumOps + 1) * (w + 1)
    (∀ p, S7.outDeg p ≤ canonPackDeg7 m ∧ S7.inDeg p ≤ canonPackDeg7 m) →
    (∀ p, S8.nBits p < 2 ^ w) →
    (∀ p, (C8.p p).numIn + (C8.p p).numHid < 2 ^ w) →
    (∑ p, (C8.p p).ops.length ≤ canonPackOpos m Csym * numPos + sumOps) →
    (∀ p, ∀ op ∈ (C8.p p).ops, op.argsLen ≤ maxArgs) →
    SymGraphGeomMem wm cf b 300 hp0 → PackColorMem wm colP phiP cf hd hL →
    FGMem wm (wm dvCurFg) S7 cV6 cA7 300 hp0 →
    300 ≤ wm dvCurOpsPtr → wm dvCurOpsPtr + 4 * numW ≤ hp0 →
    OpsArrMem (sh := (canonPhase4Pad P Rz S ι ℓ).shape)
      wm (wm dvCurOpsPtr) numW cV6 C7 300 hp0 →
    wm dvColArrPtr = colP → wm dvPhiArrPtr = phiP →
    wm dvLayoutL = (if ℓ then 1 else 0) → wm dvHeap = hp0 →
    hp0 + hBnd < 2 ^ (w - 1) → cBnd ≤ rem →
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc (hRunCanonPackSt8 m hpLo) wm om rem = some (wm', om, rem') ∧
      rem - cBnd ≤ rem' ∧ (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + hBnd ∧
      FGMem wm' (wm' dvCurFg) S8 cV6 cA8 300 (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numW ≤ wm' dvHeap ∧
      OpsArrMem (sh := (canonPhase5 P Rz (canonPackSetup_phiGood cf.G hd hL cf.eX)
        P.roleCounts S ι ℓ).shape) wm' (wm' dvCurOpsPtr) numW cV6 C8 300 (wm' dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ runCanonPackSt8Clobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P S Rz S7 S8 numW cV6 cA5 cA6 cA7 cA8 C8 hBnd cBnd
    hD7 hNB hWr hO8 hA8 hG hPC hFG hO3 hOE hOps hColS hPhiS hLay hHp hEnd hrem
  let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX; let hc := P.roleCounts
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hEnd_w := pp_half_lt hEnd
  obtain ⟨_, _, hW, hGm, _, _⟩ := runCanonPack_sizes_le cf hd hL hNP
  let gK := runCanonPackGammaK m; let J := lanePackJ (2 ^ m); let d' := lanePackDPrime m
  have hD8_eq := canonPackS8_deg_eq P hφ hc Rs S ι ℓ
  have hpc_le : P.padCount ℓ ≤ d' :=
    (Nat.le_add_left (P.padCount ℓ) _).trans_eq (P.sum_lPar_add_padCount ℓ)
  have hZ_le : cf.nX * J * P.padCount ℓ * 2 ^ L'' ≤ J * d' * numPos := by
    calc cf.nX * J * P.padCount ℓ * 2 ^ L'' = (cf.nX * J * 2 ^ L'') * P.padCount ℓ := by ring
      _ ≤ (J * numPos) * d' := Nat.mul_le_mul hW hpc_le
      _ = J * d' * numPos := by ring
  have hA6_eq := packPost2_cA6_length P hφ cf.eX Rz S ι ℓ
  have hA7_le : (mergeExtArcList
      (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.src (cA5 e)))).val)
      (fun e => (cV6.symm (canonLayoutHost P S ℓ ((canonPhase3 P Rz S ι).shape.dst (cA5 e)))).val)
      (0 + cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) *
        Fintype.card six_site_net.E)).length +
      cf.nX * J * P.padCount ℓ * 2 ^ L'' ≤ (4 * gK + J * d') * numPos := by
    dsimp only at hA6_eq; rw [hA6_eq, Nat.mul_comm _ 4]
    exact (Nat.add_le_add (Nat.mul_le_mul_left 4 hGm) hZ_le).trans_eq (by ring)
  have hsD8 : ∑ k : Fin numW, (S8.outDeg (cV6 k) + S8.inDeg (cV6 k)) ≤ numW * (2 * d') :=
    pp_sum_const_le _ fun k => by
      have h := hD8_eq (cV6 k); change S8.outDeg _ = d' ∧ S8.inDeg _ = d' at h
      rw [h.1, h.2]; exact le_of_eq (by ring)
  have hsD8b : ∑ k : Fin numW, (3 + 3 * (S8.outDeg (cV6 k) + S8.inDeg (cV6 k))) ≤
      numW * (3 + 6 * d') :=
    pp_sum_const_le _ fun k => by
      have h := hD8_eq (cV6 k); change S8.outDeg _ = d' ∧ S8.inDeg _ = d' at h
      rw [h.1, h.2]; exact le_of_eq (by ring)
  have hsO8 : ∑ k : Fin numW, (C8.p (cV6 k)).ops.length ≤
      canonPackOpos m Csym * numPos + sumOps :=
    (Fintype.sum_equiv cV6 (fun k => (C8.p (cV6 k)).ops.length)
      (fun p => (C8.p p).ops.length) (fun _ => rfl)).trans_le hO8
  have hsW := (costBd_sum_op_words_le (fun k => C8.p (cV6 k)) (fun k => hA8 (cV6 k))).trans
    (Nat.mul_le_mul_left _ hsO8)
  have hHt := pp_st8_heap_arith (gK := gK) hW rfl hsD8 hsD8b hsW
  have hCt := pp_st8_cost_arith (D7 := canonPackDeg7 m) (maxArgs := maxArgs) (w := w)
    hW (numA8 := numW * d') rfl hsO8
  have hdp := pp_deg_parts m
  have hd'_h : d' < 2 ^ (w - 1) := Nat.lt_of_le_of_lt hdp.2.2.2.1 hDeg_h
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h01, h1_hi, h1_p2, h1_td, h1_wa3, h1_wae, h1_wc3, h1_wce,
      h1_fine, h1_arc, hf1⟩ :=
    evalMemStmt_hBuildPackSt8Params (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf m L'' hd hL b Rs ι ℓ hwm 300 hp0 colP phiP (wm dvCurFg)
      le_rfl h0_300 hCol.1 hCol.2 hPhi.1 hPhi.2
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left ((Nat.le_add_right _ _).trans hHt) hp0) hEnd_w)
      (pp_half_lt hd'_h) hG hPC hFG hColS hPhiS hLay rfl hHp
      ((Nat.le_add_right _ _).trans (hCt.trans hrem))
  obtain ⟨hOutL, hInL, hFSum⟩ := canonPackSt8_refine_obligations P hφ hc Rs S ι ℓ cV6 cA7 cA8
  obtain ⟨hsfCh, hsfTau, hsfPK⟩ := canonPackSt8_step_facts P hφ hc Rs S ι ℓ lib 2 hLibOK
  have hnS : numPos ≤ numPos + sumOps + 1 := pp_np_le_S
  have hK8 := pp_K8 m Csym maxArgs
  have hA8S : numW * d' ≤ J * d' * (numPos + sumOps + 1) :=
    (Nat.mul_le_mul_right d' (hW.trans (Nat.mul_le_mul_left J hnS))).trans_eq (by ring)
  obtain ⟨w3, r3, ev23, hr23, hw3_lt, h13, h3_hi, hFG3, hO3', hOE', hOps3, hf23⟩ :=
    pp_refine_tail (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      (sh := (canonPhase4Pad P Rz S ι ℓ).shape)
      hw heqLib hLibOK C7 (canonPackSt8 P hφ hc Rs S ι ℓ lib 2 hLibOK) cV6 cA7 cV6 cA8
      (refineFineList (sh := (canonPhase4Pad P Rz S ι ℓ).shape)
        (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8)
      (fun _ => rfl) hOutL hInL hFSum (fun k => hsfCh (cV6 k)) hsfTau hsfPK
      (fun k => canonPackSt8_hCp P hφ hc Rs S ι ℓ lib 2 hLibOK cA7 cA8 (cV6 k) _)
      hw1_lt h300 h0_300 h01 h1_hi rfl
      (hf1 _ (by decide) pp_p8_fg_ops.1 (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      (hf1 _ (by decide) pp_p8_fg_ops.2 (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      h1_p2 h1_td (fun x a b => hf1 x (Nat.le_trans (by decide) a)
        (pp_notMem_ge300 (fun y hy => (packSt8Clobs_bounds y hy).2) a) (Or.inl b))
      h1_wa3 h1_wae h1_wc3 h1_wce h1_fine h1_arc hFG hO3 hOE hOps hA7 hArgs_h hD7
      (canonPackSt8_refineFineList_length_le P hφ hc Rs S ι ℓ cA7 cA8)
      (fun p => ⟨(hD8_eq p).1.le, (hD8_eq p).2.le⟩)
      (Nat.lt_of_le_of_lt hdp.2.2.2.2 hDeg_h) hd'_h hd'_h
      (pp_lt_of_heap (hW.trans (Nat.mul_le_mul_left _ hnS)) hK8.1 hEnd)
      (pp_lt_of_heap (hA7_le.trans (Nat.mul_le_mul_left _ hnS)) hK8.2.1 hEnd)
      (pp_lt_of_heap hA8S hK8.2.2 hEnd)
      hNB hWr hHt hEnd_w (pp_rem_step hCt hrem hr1)
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hwm ev1 ev23, pp_rem_fin2 hCt hr1 hr23, hw3_lt,
    h01.trans h13, h3_hi, hFG3, hO3', hOE', hOps3,
    fun x hx hnot hrg => pp_stage_frame h01 h13 hf1 hf23 hx hnot hrg⟩

private lemma pp_run_st9 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F8 : (canonPhase5 (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (canonPackSetup_phiGood cf.G hd hL cf.eX)
      (canonPackSetup cf.G hd hL cf.eX).roleCounts (packDummy b) ι ℓ).shape.Factors}
    (C8 : CanonSymFactors (canonPackS8 (canonPackSetup cf.G hd hL cf.eX)
      (canonPackSetup_phiGood cf.G hd hL cf.eX)
      (canonPackSetup cf.G hd hL cf.eX).roleCounts Rs (packDummy b) ι ℓ) F8 lib)
    {F' : LaneFactors (canonPackCfg (canonPackSetup cf.G hd hL cf.eX) cf.eX
        (canonPackSetup_phiGood cf.G hd hL cf.eX)
        (canonPackSetup cf.G hd hL cf.eX).roleCounts ℓ).G
      (canonPackWidth (canonPackSetup cf.G hd hL cf.eX)
        (fun a => (Rs a).toOuterWireRealization) (canonPackSetup_phiGood cf.G hd hL cf.eX)
        (canonPackSetup cf.G hd hL cf.eX).roleCounts (packDummy b) ι ℓ)}
    (hF' : laneToFG F' = ((canonPhase5 (canonPackSetup cf.G hd hL cf.eX)
        (fun a => (Rs a).toOuterWireRealization) (canonPackSetup_phiGood cf.G hd hL cf.eX)
        (canonPackSetup cf.G hd hL cf.eX).roleCounts (packDummy b) ι ℓ).shape.toLaneLocal
      (canonPackCfg (canonPackSetup cf.G hd hL cf.eX) cf.eX
        (canonPackSetup_phiGood cf.G hd hL cf.eX)
        (canonPackSetup cf.G hd hL cf.eX).roleCounts ℓ).G
      (Equiv.refl _) (Equiv.refl _)
      (canonPhase5_src (canonPackSetup cf.G hd hL cf.eX)
        (fun a => (Rs a).toOuterWireRealization) (canonPackSetup_phiGood cf.G hd hL cf.eX)
        (canonPackSetup cf.G hd hL cf.eX).roleCounts (packDummy b) ι ℓ)
      (canonPhase5_dst (canonPackSetup cf.G hd hL cf.eX)
        (fun a => (Rs a).toOuterWireRealization) (canonPackSetup_phiGood cf.G hd hL cf.eX)
        (canonPackSetup cf.G hd hL cf.eX).roleCounts (packDummy b) ι ℓ)).apply F8)
    {hpLo hp0 colP phiP numPos sumOps maxArgs rem : ℕ} {wm om : ℕ → ℕ}
    (hwm : ∀ z, wm z < 2 ^ w) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hNP : cf.G.numPos ≤ numPos)
    (hCol : 300 ≤ colP ∧ colP + cf.nX ≤ hp0) (hPhi : 300 ≤ phiP ∧ phiP + cf.nX ≤ hp0)
    (h2L''_h : 2 ^ L'' < 2 ^ (w - 1))
    (hArgs_h : maxArgs < 2 ^ (w - 1)) (hDeg_h : runCanonPackPostDegConst m < 2 ^ (w - 1))
    (hA8 : ∀ v, ∀ op ∈ (C8.p v).ops, op.argsLen ≤ maxArgs) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b; let Rz := fun a => (Rs a).toOuterWireRealization
    let sh8 := (canonPhase5 P Rz (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts S ι ℓ).shape
    let S8 := canonPackS8 P (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts Rs S ι ℓ
    let cf' := canonPackCfg P cf.eX (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts ℓ
    let numW := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L'
    let cV6 := packNewPosEquiv P cf.eX
    let cA8 := packPackedArcEquiv P cf.eX (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts ℓ
    let C9 := applyFlatStep (canonPackSt9 P (canonPackSetup_phiGood cf.G hd hL cf.eX)
      P.roleCounts Rs S ι ℓ lib 2 hLibOK) heqLib hLibOK C8
    let hBnd := runCanonPackSt9HeapConst m Csym maxArgs * (numPos + sumOps + 1)
    let cBnd := runCanonPackSt9CostConst m Csym maxArgs * (numPos + sumOps + 1) * (w + 1)
    (∀ q, (laneCanonSlots cf'.G (canonPackWidth P Rz
      (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts S ι ℓ)).nBits q < 2 ^ w) →
    (∀ q, (C9.p q).numIn + (C9.p q).numHid < 2 ^ w) →
    (∑ q, (C9.p q).ops.length ≤ canonPackOpos m Csym * numPos + sumOps) →
    (∀ q, ∀ op ∈ (C9.p q).ops, op.argsLen ≤ maxArgs) →
    SymGraphGeomMem wm cf b 300 hp0 → PackColorMem wm colP phiP cf hd hL →
    FGMem wm (wm dvCurFg) S8 cV6 cA8 300 hp0 →
    300 ≤ wm dvCurOpsPtr → wm dvCurOpsPtr + 4 * numW ≤ hp0 →
    OpsArrMem (sh := sh8) wm (wm dvCurOpsPtr) numW cV6 C8 300 hp0 →
    wm dvColArrPtr = colP → wm dvPhiArrPtr = phiP →
    wm dvLayoutL = (if ℓ then 1 else 0) → wm dvHeap = hp0 →
    hp0 + hBnd < 2 ^ (w - 1) → cBnd ≤ rem →
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc (hRunCanonPackSt9 m hpLo) wm om rem = some (wm', om, rem') ∧
      rem - cBnd ≤ rem' ∧ (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + hBnd ∧
      SymGraphMem wm' cf' (canonPackWidth P Rz
        (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts S ι ℓ)
        (C9.congrFactors hF'.symm) hpLo ∧
      (∀ x, 32 ≤ x → x ∉ runCanonPackSt9Clobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P S Rz sh8 S8 cf' numW cV6 cA8 C9 hBnd cBnd
    hNB hWr hO9 hA9 hG hPC hFG hO3 hOE hOps hColS hPhiS hLay hHp hEnd hrem
  let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX; let hc := P.roleCounts
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hEnd_w := pp_half_lt hEnd
  obtain ⟨_, _, hW, _, _, hX⟩ := runCanonPack_sizes_le cf hd hL hNP
  let J := lanePackJ (2 ^ m); let d' := lanePackDPrime m
  have hnp' : cf'.G.numPos = numW := by rw [canonCfg_numPos]; rfl
  have hD8_eq := canonPackS8_deg_eq P hφ hc Rs S ι ℓ
  have hsD8 : ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L),
      (3 * (S8.outDeg ((Equiv.refl _).symm (canonPosEquiv cf' k)) +
        S8.inDeg ((Equiv.refl _).symm (canonPosEquiv cf' k))) + 3) ≤ numW * (6 * d' + 3) :=
    pp_sum_const_le _ fun k => by
      have h := hD8_eq (canonPosEquiv cf' k); change S8.outDeg _ = d' ∧ S8.inDeg _ = d' at h
      change 3 * (S8.outDeg (canonPosEquiv cf' k) + S8.inDeg (canonPosEquiv cf' k)) + 3 ≤ 6 * d' + 3
      rw [h.1, h.2]; exact le_of_eq (by ring)
  have hsO9 : ∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (C9.p (canonPosEquiv cf' k)).ops.length ≤
      canonPackOpos m Csym * numPos + sumOps :=
    (Fintype.sum_equiv (canonPosEquiv cf') (fun k => (C9.p (canonPosEquiv cf' k)).ops.length)
      (fun q => (C9.p q).ops.length) (fun _ => rfl)).trans_le hO9
  have hsW := (costBd_sum_op_words_le (fun k => C9.p (canonPosEquiv cf' k))
    (fun k => hA9 (canonPosEquiv cf' k))).trans (Nat.mul_le_mul_left _ hsO9)
  have hHt := pp_st9_heap_arith hW rfl hsD8 hsW
  have hCt : packSt9Cost m cf.nX L'' w + (100 +
      buildToLaneCost (numW * d') cf'.nX cf'.G.numPos cf'.G.d d'
        (∑ k : Fin (cf'.nX * 2 ^ cf'.G.L), (C9.p (canonPosEquiv cf' k)).ops.length)
        maxArgs w) ≤ cBnd := by
    rw [hnp']; exact pp_st9_cost_arith hX hW rfl hsO9
  have hd'_h : d' < 2 ^ (w - 1) := Nat.lt_of_le_of_lt (pp_deg_parts m).2.2.2.1 hDeg_h
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h01, h1_hi, h1_gr, h1_geom,
      h1_wa3, h1_wae, h1_wb3, h1_wbe, h1_ov, h1_atl, hf1⟩ :=
    evalMemStmt_hBuildPackSt9Params (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf m L'' hd hL b Rs ι ℓ hwm 300 hp0 colP phiP (wm dvCurFg)
      le_rfl h0_300 hCol.1 hCol.2 hPhi.1 hPhi.2
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left ((Nat.le_add_right _ _).trans hHt) hp0) hEnd_w)
      (pp_half_lt hd'_h) hG hPC hFG hColS hPhiS hLay rfl hHp
      ((Nat.le_add_right _ _).trans (hCt.trans hrem))
  have hnS : numPos ≤ numPos + sumOps + 1 := pp_np_le_S
  have hK9 := pp_K9 m Csym maxArgs
  have hA8S : numW * d' ≤ J * d' * (numPos + sumOps + 1) :=
    (Nat.mul_le_mul_right d' (hW.trans (Nat.mul_le_mul_left J hnS))).trans_eq (by ring)
  obtain ⟨w3, r3, ev23, hr23, hw3_lt, h13, h3_hi, h3_sym, hf23⟩ :=
    pp_toLane_tail (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      (sh := sh8)
      hw cf' d' rfl (packDPrime_pos m) S8 (Equiv.refl cf'.G.Pos) (Equiv.refl cf'.G.Arc)
      (canonPhase5_src P Rz hφ hc S ι ℓ) (canonPhase5_dst P Rz hφ hc S ι ℓ)
      heqLib hLibOK C8 hF' cV6 cA8 hw1_lt h300 hHp0 h01 h1_hi rfl h1_gr
      (hf1 _ (by decide) pp_p9_fg_ops.1 (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      (hf1 _ (by decide) pp_p9_fg_ops.2 (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300)))
      (fun x a b => hf1 x (Nat.le_trans (by decide) a)
        (pp_notMem_ge300 (fun y hy => (packSt9Clobs_bounds y hy).2) a) (Or.inl b))
      h1_geom h1_wa3 h1_wae h1_wb3 h1_wbe h1_ov h1_atl hFG hO3 hOE hOps hA8 hArgs_h
      hD8_eq hnp' hd'_h
      (pp_lt_of_heap (hW.trans (Nat.mul_le_mul_left _ hnS)) hK9.1 hEnd)
      (pp_lt_of_heap hA8S hK9.2 hEnd) h2L''_h hNB hWr hHt hEnd_w
      (pp_rem_step hCt hrem hr1)
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hwm ev1 ev23, pp_rem_fin2 hCt hr1 hr23, hw3_lt,
    h01.trans h13, h3_hi, h3_sym,
    fun x hx hnot hrg => pp_stage_frame h01 h13 hf1 hf23 hx hnot hrg⟩

/-! ### Main correctness theorem for `hRunCanonPackPost` -/

lemma evalMemStmt_hRunCanonPackPost {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    {lib : List TermCircuit} (libOff₆ : ℕ)
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b} (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {hpLo hp0 colP phiP numPos sumOps maxW maxHid maxArgs rem : ℕ} {wm om : ℕ → ℕ}
    (hwm : ∀ z, wm z < 2 ^ w) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hNP : cf.G.numPos ≤ numPos) (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hW : maxWidth b ≤ maxW) (hHid : ∀ v, (C.p v).numHid ≤ maxHid)
    (hArgs2 : 2 ≤ maxArgs) (hArgs6 : Csym ≤ maxArgs)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgsC5 : ∀ p, ∀ op ∈ ((canonPackC5 (canonPackSetup cf.G hd hL cf.eX) b Rs ι
      lib 2 libOff₆ heqLib hLibOK hLib₆ C).p p).ops, op.argsLen ≤ maxArgs)
    (hArgs_h : maxArgs < 2 ^ (w - 1))
    (h2L''_h : 2 ^ L'' < 2 ^ (w - 1))
    (hDeg_h : runCanonPackPostDegConst m < 2 ^ (w - 1))
    (hWires_w : runCanonPackPostWireConst m Csym C₀ * ((maxW + 1) ^ 3 + maxHid) < 2 ^ w)
    (hScore_w : runCanonPackScoreConst m C₀ * numPos * (maxW + 1) ^ 2 < 2 ^ w)
    (hCol : 300 ≤ colP ∧ colP + cf.nX ≤ hp0) (hPhi : 300 ≤ phiP ∧ phiP + cf.nX ≤ hp0)
    (hG : SymGraphGeomMem wm cf b 300 hp0) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hFG :
      let P := canonPackSetup cf.G hd hL cf.eX; let S := packDummy b
      let Rz := fun a => (Rs a).toOuterWireRealization
      FGMem wm (wm dvCurFg) (canonPackS5 P Rs S ι) (packPhase1PosEquiv P cf.eX)
        (substArcEquiv (N := six_site_net) (packNonDemEquiv P Rz S) (packPieceEquiv P cf.eX))
        300 hp0)
    (hO3 : 300 ≤ wm dvCurOpsPtr)
    (hOE :
      let P := canonPackSetup cf.G hd hL cf.eX
      wm dvCurOpsPtr + 4 * (cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
        (cf.nX * 2 ^ cf.G.L +
          cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)) ≤ hp0)
    (hOps :
      let P := canonPackSetup cf.G hd hL cf.eX; let S := packDummy b
      let Rz := fun a => (Rs a).toOuterWireRealization
      let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
        (cf.nX * 2 ^ cf.G.L +
          cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
      OpsArrMem (sh := (canonPhase3 P Rz S ι).shape) wm (wm dvCurOpsPtr) numV1
        (packPhase1PosEquiv P cf.eX)
        (canonPackC5 P b Rs ι lib 2 libOff₆ heqLib hLibOK hLib₆ C) 300 hp0)
    (hColS : wm dvColArrPtr = colP) (hPhiS : wm dvPhiArrPtr = phiP)
    (hHp : wm dvHeap = hp0)
    (hEnd : hp0 + runCanonPackPostHeapConst m Csym maxArgs * (numPos + sumOps + 1) < 2 ^ (w - 1))
    (hrem : runCanonPackPostCostConst m Csym maxArgs * (numPos + sumOps + 1) * (w + 1) ≤ rem) :
    let τp := canonPackStep m L'' hC₀ (fun a => (Rs a).toOuterWireRealization)
    let hBnd := runCanonPackPostHeapConst m Csym maxArgs * (numPos + sumOps + 1)
    let cBnd := runCanonPackPostCostConst m Csym maxArgs * (numPos + sumOps + 1) * (w + 1)
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc (hRunCanonPackPost m hpLo) wm om rem = some (wm', om, rem') ∧
      rem - cBnd ≤ rem' ∧ (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + hBnd ∧
      SymGraphMem wm' (τp.next cf ⟨hd, hL⟩ b ι) (τp.b' cf ⟨hd, hL⟩ b ι)
        (canonPackCompileAux cf m L'' hd hL b Rs _ rfl ι lib 2 libOff₆
          heqLib hLibOK hLib₆ C) hpLo ∧
      (∀ x, 32 ≤ x → x ∉ runCanonPackPostClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro τp hBnd cBnd
  let P := canonPackSetup cf.G hd hL cf.eX
  let S := packDummy b; let Rz := fun a => (Rs a).toOuterWireRealization
  let cV1 := packPhase1PosEquiv P cf.eX
  let C5 := canonPackC5 P b Rs ι lib 2 libOff₆ heqLib hLibOK hLib₆ C
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  let Sz := numPos + sumOps + 1
  let H6 := runCanonPackSt6HeapConst m Csym maxArgs * Sz
  let H7 := runCanonPackSt7HeapConst m Csym maxArgs * Sz
  let H8 := runCanonPackSt8HeapConst m Csym maxArgs * Sz
  let H9 := runCanonPackSt9HeapConst m Csym maxArgs * Sz
  let C0c := runCanonPackLayCostConst m * Sz * (w + 1)
  let C6c := runCanonPackSt6CostConst m Csym maxArgs * Sz * (w + 1)
  let C7c := runCanonPackSt7CostConst m Csym maxArgs * Sz * (w + 1)
  let C8c := runCanonPackSt8CostConst m Csym maxArgs * Sz * (w + 1)
  let C9c := runCanonPackSt9CostConst m Csym maxArgs * Sz * (w + 1)
  have hHsp : H6 + (H7 + (H8 + H9)) = hBnd := by
    dsimp only [H6, H7, H8, H9, hBnd, runCanonPackPostHeapConst, Sz]; ring
  have hCsp : C0c + (C6c + (C7c + (C8c + C9c))) = cBnd := by
    dsimp only [C0c, C6c, C7c, C8c, C9c, cBnd, runCanonPackPostCostConst, Sz]; ring
  let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX; let hc := P.roleCounts
  let ℓ := canonChooseLayout P Rz S ι
  have hbase := (runCanonPack_sizes_le cf hd hL hNP).2.1
  have hC0_le : packLayoutCost m cf.nX L'' w ≤ C0c := pp_lay_cost_arith hbase
  -- Layout selection
  obtain ⟨w0, r0, ev0, hr0_raw, hw0_lt, h0_lay, h0_hp, hf0⟩ :=
    evalMemStmt_hBuildPackLayout (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL S Rs ι hwm (wm dvCurFg) 300 hp0 le_rfl
      (pp_half_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hEnd)) rfl hFG
      ⟨Nat.lt_of_le_of_lt (runCanonPack_score_le cf hd hL b hC₀ Rz ι hNP hW true) hScore_w,
       Nat.lt_of_le_of_lt (runCanonPack_score_le cf hd hL b hC₀ Rz ι hNP hW false) hScore_w⟩
      (hC0_le.trans (((Nat.le_add_right _ _).trans_eq hCsp).trans hrem))
  have hr0 : rem - C0c ≤ r0 := (Nat.sub_le_sub_left hC0_le rem).trans hr0_raw
  have hr0_ok : C6c + (C7c + (C8c + C9c)) ≤ r0 := pp_rem_step hCsp.le hrem hr0
  have h0_mem : ∀ x, 300 ≤ x → x < hp0 → w0 x = wm x := fun x a _ =>
    hf0 x (Nat.le_trans (by decide) a) (pp_notMem_ge300 (fun y hy => (pp_lay_ok y hy).2.1) a)
  have h0_k : ∀ s, 32 ≤ s → s ∈ ppLayKeep → w0 s = wm s := fun s h1 hk =>
    hf0 s h1 (fun hm => (pp_lay_ok s hm).2.2 hk)
  have h0_fg : w0 dvCurFg = wm dvCurFg := h0_k _ (by decide) (by decide)
  have h0_ops : w0 dvCurOpsPtr = wm dvCurOpsPtr := h0_k _ (by decide) (by decide)
  have hG0 : SymGraphGeomMem w0 cf b 300 hp0 := by
    refine runCanonPack_geomMem_frame hG le_rfl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ h0_mem <;>
      exact h0_k _ (by decide) (by decide)
  have hPC0 := pp_pc_frame hPC hCol.1 hCol.2 hPhi.1 hPhi.2 h0_mem
  -- Pure bounds for Moves 6-9
  have hdg := canonPack_deg_bounds P hφ hc b Rs ι ℓ
  have hnt := canonPack_nBits_tau_bounds P hφ hc b hC₀ Rs ι ℓ lib 2 hLibOK
  obtain ⟨_, hC6w, hC7w, hC8w, hC9w, hO6, hO7, hO8, hO9, hA9, h3W_WB⟩ :=
    runCanonPack_all_bounds cf hd hL b hC₀ Rs ι libOff₆ heqLib hLibOK hLib₆ C
      hNP hSumOps hW hHid hArgs2 hArgs6 hArgsC
  have hA6 := pp_args_6 P hφ hc b hC₀ Rs ι ℓ heqLib hLibOK C5 hArgs2 hArgsC5
  have hA7 := pp_args_7 P hφ hc b hC₀ Rs ι ℓ heqLib hLibOK
    (canonPackC6 P b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C) hArgs2 hA6
  have hA8 := pp_args_8 P hφ hc b hC₀ Rs ι ℓ heqLib hLibOK
    (canonPackC7 P b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C) hArgs2 hA7
  have h3W_lt := Nat.lt_of_le_of_lt h3W_WB hWires_w
  have h2W_lt : 2 * canonPackDeg6 m * (packWidthConst C₀ * (maxWidth b + 1)) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))) h3W_lt
  have hE0 : hp0 + (H6 + (H7 + (H8 + H9))) ≤ hp0 + hBnd := by rw [hHsp]
  -- Move 6
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h01, h1_hi, hFG6, hO6_3, hO6_e, hOps6, hf1⟩ :=
    pp_run_st6 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b Rs ι ℓ heqLib hLibOK C5 hw0_lt h300 hHp0 hNP hCol hPhi hArgs_h hDeg_h hArgsC5
      hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun p => ⟨hdg.2.2.2.2.2.2.2.2.2.2.2.1 p, hdg.2.2.2.2.2.2.2.2.2.2.2.2.1 p⟩)
      (fun p => ⟨hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p, hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p⟩)
      (fun p => Nat.lt_of_le_of_lt ((hnt.2.2.2.2.2.1 p).trans_eq (by
        dsimp only [canonPackDeg6]; rw [show P.m = m from rfl]; ring)) h3W_lt)
      (fun p => Nat.lt_of_le_of_lt (hC6w p) hWires_w) hO6 hA6 hG0 hPC0
      (h0_fg.symm ▸ fgMem_frame hFG h0_mem) (h0_ops.symm ▸ hO3) (h0_ops.symm ▸ hOE)
      (h0_ops.symm ▸ opsArrMem_frame (sh := (canonPhase3 P Rz S ι).shape) cV1 hOps
        (fun x a b => h0_mem x (Nat.le_trans hO3 a) (Nat.lt_of_lt_of_le b hOE)) h0_mem)
      ((h0_k _ (by decide) (by decide)).trans hColS)
      ((h0_k _ (by decide) (by decide)).trans hPhiS)
      h0_lay (h0_hp.trans hHp)
      (Nat.lt_of_le_of_lt ((Nat.add_le_add_left (Nat.le_add_right _ _) hp0).trans hE0) hEnd)
      ((Nat.le_add_right _ _).trans hr0_ok)
  let hp1 := w1 dvHeap; have h1_300 := h0_300.trans h01
  have hE1 := pp_hp_chain h1_hi hE0
  have hr1_ok := pp_rem_step le_rfl hr0_ok hr1
  have h1_mem : ∀ x, 300 ≤ x → x < hp0 → w1 x = w0 x := fun x a b =>
    hf1 x (Nat.le_trans (by decide) a) (pp_notMem_ge300 (fun y hy => (pp_st6_ok y hy).2.1) a)
      (Or.inl b)
  have h1_k : ∀ s, 32 ≤ s → s < 300 → s ∈ ppMidKeep → w1 s = w0 s := fun s a b hk =>
    hf1 s a (fun hm => (pp_st6_ok s hm).2.2 hk) (Or.inl (Nat.lt_of_lt_of_le b h0_300))
  have hG1 : SymGraphGeomMem w1 cf b 300 hp1 := by
    refine runCanonPack_geomMem_frame hG0 h01 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ h1_mem <;>
      exact h1_k _ (by decide) (by decide) (by decide)
  have hPC1 := pp_pc_frame hPC0 hCol.1 hCol.2 hPhi.1 hPhi.2 h1_mem
  have h1_lay := (h1_k _ (by decide) (by decide) (by decide)).trans h0_lay
  have h1_col := (h1_k _ (by decide) (by decide) (by decide)).trans
    ((h0_k _ (by decide) (by decide)).trans hColS)
  have h1_phi := (h1_k _ (by decide) (by decide) (by decide)).trans
    ((h0_k _ (by decide) (by decide)).trans hPhiS)
  -- Move 7
  let C6 := canonPackC6 P b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h12, h2_hi, hFG7, hO7_3, hO7_e, hOps7, hf2⟩ :=
    pp_run_st7 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b Rs ι ℓ heqLib hLibOK C6 hw1_lt h300 (hHp0.trans h01) hNP hArgs_h hDeg_h hA6
      (fun p => ⟨hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p, hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p⟩)
      (fun p => Nat.lt_of_le_of_lt (hnt.2.2.2.2.2.2.1 p) h2W_lt)
      (fun p => Nat.lt_of_le_of_lt (hC7w p) hWires_w) hO7 hA7
      hFG6 hO6_3 hO6_e hOps6 hG1.1 hG1.2.2.1 h1_lay rfl
      (Nat.lt_of_le_of_lt ((Nat.add_le_add_left (Nat.le_add_right _ _) hp1).trans hE1) hEnd)
      ((Nat.le_add_right _ _).trans hr1_ok)
  let hp2 := w2 dvHeap; have h2_300 := h1_300.trans h12; have h02 := h01.trans h12
  have hE2 := pp_hp_chain h2_hi hE1
  have hr2_ok := pp_rem_step le_rfl hr1_ok hr2
  have h2_mem : ∀ x, 300 ≤ x → x < hp1 → w2 x = w1 x := fun x a b =>
    hf2 x (Nat.le_trans (by decide) a) (pp_notMem_ge300 (fun y hy => (pp_st7_ok y hy).2.1) a)
      (Or.inl b)
  have h2_k : ∀ s, 32 ≤ s → s < 300 → s ∈ ppMidKeep → w2 s = w1 s := fun s a b hk =>
    hf2 s a (fun hm => (pp_st7_ok s hm).2.2 hk) (Or.inl (Nat.lt_of_lt_of_le b h1_300))
  have hG2 : SymGraphGeomMem w2 cf b 300 hp2 := by
    refine runCanonPack_geomMem_frame hG1 h12 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ h2_mem <;>
      exact h2_k _ (by decide) (by decide) (by decide)
  have hPC2 := pp_pc_frame hPC1 hCol.1 (hCol.2.trans h01) hPhi.1 (hPhi.2.trans h01) h2_mem
  have h2_lay := (h2_k _ (by decide) (by decide) (by decide)).trans h1_lay
  have h2_col := (h2_k _ (by decide) (by decide) (by decide)).trans h1_col
  have h2_phi := (h2_k _ (by decide) (by decide) (by decide)).trans h1_phi
  -- Move 8
  let C7 := canonPackC7 P b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C
  obtain ⟨w3, r3, ev3, hr3, hw3_lt, h23, h3_hi, hFG8, hO8_3, hO8_e, hOps8, hf3⟩ :=
    pp_run_st8 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b Rs ι ℓ heqLib hLibOK C7 hw2_lt h300 (hHp0.trans h02) hNP
      ⟨hCol.1, hCol.2.trans h02⟩ ⟨hPhi.1, hPhi.2.trans h02⟩ hArgs_h hDeg_h hA7
      (fun p => ⟨hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p,
        hdg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p⟩)
      (fun p => Nat.lt_of_le_of_lt (hnt.2.2.2.2.2.2.2.1 p) h2W_lt)
      (fun p => Nat.lt_of_le_of_lt (hC8w p) hWires_w) hO8 hA8
      hG2 hPC2 hFG7 hO7_3 hO7_e hOps7 h2_col h2_phi h2_lay rfl
      (Nat.lt_of_le_of_lt ((Nat.add_le_add_left (Nat.le_add_right _ _) hp2).trans hE2) hEnd)
      ((Nat.le_add_right _ _).trans hr2_ok)
  let hp3 := w3 dvHeap; have h3_300 := h2_300.trans h23; have h03 := h02.trans h23
  have hE3 := pp_hp_chain h3_hi hE2
  have hr3_ok := pp_rem_step le_rfl hr2_ok hr3
  have h3_mem : ∀ x, 300 ≤ x → x < hp2 → w3 x = w2 x := fun x a b =>
    hf3 x (Nat.le_trans (by decide) a) (pp_notMem_ge300 (fun y hy => (pp_st8_ok y hy).2.1) a)
      (Or.inl b)
  have h3_k : ∀ s, 32 ≤ s → s < 300 → s ∈ ppMidKeep → w3 s = w2 s := fun s a b hk =>
    hf3 s a (fun hm => (pp_st8_ok s hm).2.2 hk) (Or.inl (Nat.lt_of_lt_of_le b h2_300))
  have hG3 : SymGraphGeomMem w3 cf b 300 hp3 := by
    refine runCanonPack_geomMem_frame hG2 h23 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ h3_mem <;>
      exact h3_k _ (by decide) (by decide) (by decide)
  have hPC3 := pp_pc_frame hPC2 hCol.1 (hCol.2.trans h02) hPhi.1 (hPhi.2.trans h02) h3_mem
  -- Move 9
  let C8 := canonPackC8 P hφ hc b Rs ι ℓ lib 2 libOff₆ heqLib hLibOK hLib₆ C
  let F' := laneOfFG ((canonPackLoc P Rz hφ hc S ι ℓ).apply (laneToFG F))
  obtain ⟨w4, r4, ev4, hr4, hw4_lt, h34, h4_hi, hSym4, hf4⟩ :=
    pp_run_st9 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b Rs ι ℓ heqLib hLibOK C8 (F' := F')
      (canonPackSt9_hF' P hφ hc Rz S ι ℓ (laneToFG F))
      hw3_lt h300 (hHp0.trans h03) hNP
      ⟨hCol.1, hCol.2.trans h03⟩ ⟨hPhi.1, hPhi.2.trans h03⟩ h2L''_h hArgs_h hDeg_h hA8
      (fun q => Nat.lt_of_le_of_lt (hnt.2.2.2.2.2.2.2.2 q) h2W_lt)
      (fun q => Nat.lt_of_le_of_lt (hC9w q) hWires_w) hO9 hA9
      hG3 hPC3 hFG8 hO8_3 hO8_e hOps8
      ((h3_k _ (by decide) (by decide) (by decide)).trans h2_col)
      ((h3_k _ (by decide) (by decide) (by decide)).trans h2_phi)
      ((h3_k _ (by decide) (by decide) (by decide)).trans h2_lay)
      rfl (Nat.lt_of_le_of_lt hE3 hEnd) hr3_ok
  refine ⟨w4, r4,
    hMemStmt_seq_eq hw1 hwm ev0 (hMemStmt_seq_eq hw1 hw0_lt ev1
      (hMemStmt_seq_eq hw1 hw1_lt ev2 (hMemStmt_seq_eq hw1 hw2_lt ev3 ev4))),
    pp_rem_fin5 hCsp.le hr0 hr1 hr2 hr3 hr4, hw4_lt,
    h03.trans h34, h4_hi.trans hE3, hSym4,
    fun x hx hnot hrg => ?_⟩
  have hn0 : x ∉ packLayoutClobs := fun hm => hnot (List.mem_append_left _ hm)
  have hr_1 := fun hm => hnot (List.mem_append_right _ hm)
  have hn1 : x ∉ runCanonPackSt6Clobs := fun hm => hr_1 (List.mem_append_left _ hm)
  have hr_2 := fun hm => hr_1 (List.mem_append_right _ hm)
  have hn2 : x ∉ runCanonPackSt7Clobs := fun hm => hr_2 (List.mem_append_left _ hm)
  have hr_3 := fun hm => hr_2 (List.mem_append_right _ hm)
  have hn3 : x ∉ runCanonPackSt8Clobs := fun hm => hr_3 (List.mem_append_left _ hm)
  have hn4 : x ∉ runCanonPackSt9Clobs := fun hm => hr_3 (List.mem_append_right _ hm)
  exact (hf4 x hx hn4 (pp_rg_widen hrg h03 le_rfl)).trans
    ((hf3 x hx hn3 (pp_rg_widen hrg h02 h34)).trans
      ((hf2 x hx hn2 (pp_rg_widen hrg h01 (h23.trans h34))).trans
        ((hf1 x hx hn1 (pp_rg_widen hrg le_rfl (h12.trans (h23.trans h34)))).trans
          (hf0 x hx hn0))))

end

end MemStmtDiag

end Superlinear.CompressionBridge
