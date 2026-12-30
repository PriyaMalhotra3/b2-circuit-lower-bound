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

public import Superlinear.CompressionBridge.CompressionDiagPackPreParams
public import Superlinear.CompressionBridge.CompressionDiagMerge
public import Superlinear.CompressionBridge.CompressionDiagRefine
public import Superlinear.CompressionBridge.CompressionDiagStepHelpers
public import Superlinear.CompressionBridge.CompressionDiagStepHelpersFlip

/-!
# Compression-to-Diag RAM (Random Access Memory) Driver for `canonPack` Moves 1-4

Composes `hBuildPackColor`, `hFG_fromSymGraph`, and Moves 1-4 (`hBuildMerge`, `hBuildCoarsen`,
`hBuildRefine`, `hBuildFlip`) with their parameter builders `hBuildPackSt{1,2,3,4}Params` into
`hRunCanonPackPre m hpLo`, executing the first half of `canonPackCompileAux` (coloring, FG (Factor
Graph) extraction, and Moves 1-4) at `libEq = 2`.

Each of the four move steps loads `dvWorkD := min hpLo 300` (which equals `300` whenever
`300 ≤ hpLo`, while preserving `maxConst < Bnd` from `hpLo < Bnd`) because
`evalMemStmt_hBuild{Merge,Coarsen,Refine,Flip}` export `300 ≤ wm' dvCurOpsPtr` rather than
`hpLo ≤ wm' dvCurOpsPtr`. The lower bound `hpLo` of `SymGraphGeomMem` and all memory in
`[300, hp0)` are preserved separately via each step's heap frame.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Program, clobbers, constants, heap size, and cost -/

/-- RAM (Random Access Memory) driver executing coloring, FG (Factor Graph) extraction, and
`canonPack` Moves 1-4 (Merge, Coarsen, Refine, Flip) at degree `2 ^ m` and `libEq = 2`. -/
def hRunCanonPackPre (m hpLo : ℕ) : MemStmt :=
  mSeqList [
    hBuildPackColor m,
    hFG_fromSymGraph,
    hBuildPackSt1Params m,
    hAssign dvWorkD (eC (min hpLo 300)),
    hBuildMerge,
    hBuildPackSt2Params m,
    hAssign dvWorkD (eC (min hpLo 300)),
    hBuildCoarsen,
    hBuildPackSt3Params m,
    hAssign dvWorkD (eC (min hpLo 300)),
    hBuildRefine,
    hBuildPackSt4Params m,
    hAssign dvWorkD (eC (min hpLo 300)),
    hBuildFlip ]

/-- Register slots in `[32, 300)` that `hRunCanonPackPre` may modify. -/
def runCanonPackPreClobs : List ℕ :=
  packColorClobs ++ fgFromSymGraphClobs ++
    packPreSt1Clobs ++ [dvWorkD] ++ buildMergeClobs ++
    packPreSt2Clobs ++ buildCoarsenClobs ++
    packPreSt3Clobs ++ buildRefineClobs ++
    packPreSt4Clobs ++ buildFlipClobs

/-- Uniform degree/list-length constant (depending only on `m`) dominating all half-word
degree and fan-in bounds needed by `hRunCanonPackPre`. -/
def runCanonPackPreDegConst (m : ℕ) : ℕ :=
  2 * canonPackDeg3 m

/-- Uniform per-position wire constant (depending only on `m`) such that
`runCanonPackPreWireConst m * (maxW + maxHid + 1)` bounds all intermediate widths, `nBits`,
`nBits + τ`, and `numIn + numHid` across `canonPack` Moves 1-4. -/
def runCanonPackPreWireConst (m : ℕ) : ℕ :=
  5 * canonPackDeg1 m + 6 * canonPackDeg2 m * lanePackBigK (2 ^ m)

/-- Uniform per-position operation-growth constant (depending only on `m`) such that the total
operation count of each of `canonPackC1` through `canonPackC4` is at most
`sumOps + runCanonPackPreOpsConst m * numPos`. -/
def runCanonPackPreOpsConst (m : ℕ) : ℕ :=
  2 * 2 ^ m + 8 * 2 ^ m * canonPackDeg1 m + 16 * 2 ^ m * canonPackDeg3 m

/-- Upper bound on heap words allocated by `hRunCanonPackPre m hpLo`. -/
def runCanonPackPreHeapSz (m numPos sumOps maxArgs : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * numPos
  let nV1 := 4 * d * numPos
  let sOps := sumOps + runCanonPackPreOpsConst m * numPos
  (20 + lanePackJ d) + (22 + 6 * d) * numPos + 110 * nA0 +
    (98 + 12 * canonPackDeg1 m + 18 * canonPackDeg3 m) * nV1 +
    4 * (7 + 2 * maxArgs) * sOps

/-- Closed-form linear-factor constant for `runCanonPackPreHeapSz`, independent of `numPos`,
`sumOps`, `L''`, `w`, and `cf`. -/
def runCanonPackPreHeapConst (m maxArgs : ℕ) : ℕ :=
  let d := 2 ^ m
  (20 + lanePackJ d) + (22 + 6 * d) + 110 * d +
    (98 + 12 * canonPackDeg1 m + 18 * canonPackDeg3 m) * (4 * d) +
    4 * (7 + 2 * maxArgs) * (runCanonPackPreOpsConst m + 1)

/-- Upper bound on `evalMemStmt` fuel consumed by `hRunCanonPackPre m hpLo`. -/
def runCanonPackPreCost (m numPos sumOps maxArgs w : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * numPos
  let nA2 := 2 * d * numPos
  let nV1 := 4 * d * numPos
  let sOps := sumOps + runCanonPackPreOpsConst m * numPos
  200 +
    packColorCost numPos m +
    fgFromSymGraphCost numPos numPos d w +
    (nV1 * (100 * w + 600 * m + 5500) + (200 * w + 3000)) +
    buildMergeCost nA0 nA0 nV1 (lanePackBigK d) d (canonPackDeg1 m) numPos sOps maxArgs w +
    (nA0 * (300 * w + 6000) + numPos * (200 * w + 5500) +
      nV1 * ((canonPackDeg2 m + 1) * (300 * w + 6000)) + (300 * w + 4000)) +
    buildCoarsenCost nV1 nA0 nA2 (canonPackDeg1 m) (canonPackDeg2 m) sOps maxArgs w +
    ((numPos + 2 * nA0) * (400 * w + 3000) + (200 * w + 2500)) +
    buildRefineCost nV1 nA2 (canonPackDeg2 m) (lanePackQ d) (canonPackDeg3 m) sOps maxArgs w +
    (2 * nA0 * (100 * w + 1000) + (100 * w + 2000)) +
    buildFlipCost nV1 nA2 (canonPackDeg3 m) sOps maxArgs w

/-- Closed-form linear-factor constant for `runCanonPackPreCost`, independent of `numPos`,
`sumOps`, `L''`, `w`, and `cf`. -/
def runCanonPackPreCostConst (m maxArgs : ℕ) : ℕ :=
  let d := 2 ^ m
  let K := lanePackBigK d
  let Q := lanePackQ d
  let D1 := canonPackDeg1 m
  let D2 := canonPackDeg2 m
  let D3 := canonPackDeg3 m
  let cNP := 15300 + 5000 * lanePackJ d + 5100 * d
  let cA0 := 39094
  let cV1 := 65932 + 600 * m + 7200 * D1 + 13200 * D2 + 17600 * D3 +
    K * (3900 + 8800 * d) + 4400 * D2 * Q
  let cOps := 22800 + 4000 * maxArgs
  40720 + cNP + cA0 * d + cV1 * (4 * d) + cOps * (runCanonPackPreOpsConst m + 1)

/-! ### Syntactic and instruction-count properties -/

/-- Every register slot referenced by `hRunCanonPackPre m hpLo` is strictly below `2 ^ w`. -/
lemma hRunCanonPackPre_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (m hpLo : ℕ) : (hRunCanonPackPre m hpLo).AllSlotsLt (2 ^ w) := by
  have h294 : 294 ≤ 2 ^ w := Nat.le_trans (by decide) h300
  have h276 : 276 ≤ 2 ^ w := Nat.le_trans (by decide) h300
  have hwd : dvWorkD < 2 ^ w := Nat.lt_of_lt_of_le (by decide : dvWorkD < 300) h300
  have hAs : (hAssign dvWorkD (eC (min hpLo 300))).AllSlotsLt (2 ^ w) :=
    hAssign_allSlotsLt w dvWorkD (eC (min hpLo 300)) hwd h32 (by simp [HExpr.depth]) trivial
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact hBuildPackColor_allSlotsLt w h32 h294 m
  · exact hFG_fromSymGraph_allSlotsLt w h32 h276
  · exact hBuildPackSt1Params_allSlotsLt w m h32 h300
  · exact hAs
  · exact hBuildMerge_allSlotsLt w h32 h294
  · exact hBuildPackSt2Params_allSlotsLt w m h32 h300
  · exact hAs
  · exact hBuildCoarsen_allSlotsLt w h32 h294
  · exact hBuildPackSt3Params_allSlotsLt w m h32 h300
  · exact hAs
  · exact hBuildRefine_allSlotsLt w h32 h294
  · exact hBuildPackSt4Params_allSlotsLt w m h32 h300
  · exact hAs
  · exact hBuildFlip_allSlotsLt w h32 h294

/-- Every immediate constant in `hRunCanonPackPre m hpLo` is strictly below `Bnd`. -/
lemma hRunCanonPackPre_maxConst {Bnd : ℕ} (m hpLo : ℕ) (h8 : 8 ≤ Bnd)
    (hJ : lanePackJ (2 ^ m) < Bnd) (hhpLo : hpLo < Bnd) :
    (hRunCanonPackPre m hpLo).maxConst < Bnd := by
  have hAs : (hAssign dvWorkD (eC (min hpLo 300))).maxConst < Bnd := by
    rw [hAssign_maxConst]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left hpLo 300) hhpLo
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact hBuildPackColor_maxConst m hJ
  · exact hFG_fromSymGraph_maxConst (by omega)
  · exact hBuildPackSt1Params_maxConst m hJ
  · exact hAs
  · exact hBuildMerge_maxConst h8
  · exact hBuildPackSt2Params_maxConst m hJ
  · exact hAs
  · exact hBuildCoarsen_maxConst h8
  · exact hBuildPackSt3Params_maxConst m hJ
  · exact hAs
  · exact hBuildRefine_maxConst h8
  · exact hBuildPackSt4Params_maxConst m hJ
  · exact hAs
  · exact hBuildFlip_maxConst h8

/-- `hRunCanonPackPre m hpLo` performs no output-tape stores. -/
lemma hRunCanonPackPre_noStoreOut (m hpLo : ℕ) :
    (hRunCanonPackPre m hpLo).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact hBuildPackColor_noStoreOut m
  · exact hFG_fromSymGraph_noStoreOut
  · exact hBuildPackSt1Params_noStoreOut m
  · exact hAssign_noStoreOut _ _
  · exact hBuildMerge_noStoreOut
  · exact hBuildPackSt2Params_noStoreOut m
  · exact hAssign_noStoreOut _ _
  · exact hBuildCoarsen_noStoreOut
  · exact hBuildPackSt3Params_noStoreOut m
  · exact hAssign_noStoreOut _ _
  · exact hBuildRefine_noStoreOut
  · exact hBuildPackSt4Params_noStoreOut m
  · exact hAssign_noStoreOut _ _
  · exact hBuildFlip_noStoreOut

private lemma ppd_compileMemStmt_instrCount_w (w₁ w₂ : ℕ) (ms : MemStmt) :
    (compileMemStmt w₁ ms).instrCount = (compileMemStmt w₂ ms).instrCount := by
  induction ms with
  | nop => rfl
  | setConst _ _ => rfl
  | copy _ _ => rfl
  | binOp op _ _ _ => cases op <;> rfl
  | loadInd _ _ => rfl
  | storeInd _ _ => rfl
  | loadDescr _ _ => rfl
  | storeOut _ _ => rfl
  | assertNZ _ => rfl
  | ifZero _ _ _ ih1 ih2 =>
    simp only [compileMemStmt, rSeqList, RStmt.instrCount, ih1, ih2]
  | whileLt _ _ _ ih =>
    simp only [compileMemStmt, rSeqList, RStmt.instrCount, ih]
  | seq _ _ ih1 ih2 =>
    simp only [compileMemStmt, RStmt.instrCount, ih1, ih2]

private lemma ppd_mSeqList_instrCount (w : ℕ) :
    ∀ ss : List MemStmt,
      (compileMemStmt w (mSeqList ss)).instrCount =
        (ss.map fun s => (compileMemStmt w s).instrCount).sum
  | [] => rfl
  | [s] => by simp [mSeqList]
  | s :: t :: rest => by
    have ih := ppd_mSeqList_instrCount w (t :: rest)
    change (compileMemStmt w s).instrCount +
      (compileMemStmt w (mSeqList (t :: rest))).instrCount = _
    rw [ih]
    simp

private lemma ppd_hAssign_const_instrCount (w d v₁ v₂ : ℕ) :
    (compileMemStmt w (hAssign d (eC v₁))).instrCount =
      (compileMemStmt w (hAssign d (eC v₂))).instrCount := rfl

private lemma ppd_hRunCanonPackPre_eq (m hpLo : ℕ) :
    hRunCanonPackPre m hpLo =
      mSeqList [hBuildPackColor m, hFG_fromSymGraph,
        hBuildPackSt1Params m, hAssign dvWorkD (eC (min hpLo 300)), hBuildMerge,
        hBuildPackSt2Params m, hAssign dvWorkD (eC (min hpLo 300)), hBuildCoarsen,
        hBuildPackSt3Params m, hAssign dvWorkD (eC (min hpLo 300)), hBuildRefine,
        hBuildPackSt4Params m, hAssign dvWorkD (eC (min hpLo 300)), hBuildFlip] := rfl

private lemma ppd_mSeq14_instrCount (w : ℕ)
    (s0 s1 p1 b1 p2 b2 p3 b3 p4 b4 : MemStmt) (d v₁ v₂ : ℕ) :
    (compileMemStmt w (mSeqList [s0, s1, p1, hAssign d (eC v₁), b1,
        p2, hAssign d (eC v₁), b2, p3, hAssign d (eC v₁), b3,
        p4, hAssign d (eC v₁), b4])).instrCount =
      (compileMemStmt 0 (mSeqList [s0, s1, p1, hAssign d (eC v₂), b1,
        p2, hAssign d (eC v₂), b2, p3, hAssign d (eC v₂), b3,
        p4, hAssign d (eC v₂), b4])).instrCount := by
  rw [ppd_compileMemStmt_instrCount_w w 0, ppd_mSeqList_instrCount, ppd_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ppd_hAssign_const_instrCount 0 d v₁ v₂]

/-- The compiled instruction count of `hRunCanonPackPre m hpLo` is independent of `w` and
`hpLo`. -/
lemma hRunCanonPackPre_instrCount (w m hpLo : ℕ) :
    (compileMemStmt w (hRunCanonPackPre m hpLo)).instrCount =
      (compileMemStmt 0 (hRunCanonPackPre m 0)).instrCount :=
  ((congrArg (fun s => (compileMemStmt w s).instrCount) (ppd_hRunCanonPackPre_eq m hpLo)).trans
    (ppd_mSeq14_instrCount w (hBuildPackColor m) hFG_fromSymGraph
      (hBuildPackSt1Params m) hBuildMerge (hBuildPackSt2Params m) hBuildCoarsen
      (hBuildPackSt3Params m) hBuildRefine (hBuildPackSt4Params m) hBuildFlip
      dvWorkD (min hpLo 300) (min 0 300))).trans
    (congrArg (fun s => (compileMemStmt 0 s).instrCount) (ppd_hRunCanonPackPre_eq m 0).symm)

/-! ### Clobber-list safety and framing micro-lemmas -/

private def ppd_clobOkB (x : ℕ) : Bool :=
  decide (32 ≤ x) && decide (x < 300) &&
  !((decide (32 ≤ x) && decide (x ≤ 48)) || (decide (50 ≤ x) && decide (x ≤ 59)) ||
    (decide (63 ≤ x) && decide (x ≤ 75)) || decide (x = 164) ||
    (decide (200 ≤ x) && decide (x ≤ 209)) || decide (x = 218) || decide (x = 219) ||
    decide (x = 265) || decide (x = 276))

private def ppd_postColOkB (x : ℕ) : Bool :=
  ppd_clobOkB x && decide (x ≠ 210) && decide (x ≠ 211)

private def ppd_s0Clobs : List ℕ := packColorClobs ++ fgFromSymGraphClobs
private def ppd_s1Clobs : List ℕ := packPreSt1Clobs ++ [dvWorkD] ++ buildMergeClobs
private def ppd_s2Clobs : List ℕ := packPreSt2Clobs ++ [dvWorkD] ++ buildCoarsenClobs
private def ppd_s3Clobs : List ℕ := packPreSt3Clobs ++ [dvWorkD] ++ buildRefineClobs
private def ppd_s4Clobs : List ℕ := packPreSt4Clobs ++ [dvWorkD] ++ buildFlipClobs
private def ppd_s14Clobs : List ℕ := ppd_s1Clobs ++ ppd_s2Clobs ++ ppd_s3Clobs ++ ppd_s4Clobs

private lemma ppd_pc_ok : packColorClobs.all ppd_clobOkB = true := by decide
private lemma ppd_fg_ok : fgFromSymGraphClobs.all ppd_postColOkB = true := by decide
private lemma ppd_p1_ok : packPreSt1Clobs.all ppd_postColOkB = true := by decide
private lemma ppd_p2_ok : packPreSt2Clobs.all ppd_postColOkB = true := by decide
private lemma ppd_p3_ok : packPreSt3Clobs.all ppd_postColOkB = true := by decide
private lemma ppd_p4_ok : packPreSt4Clobs.all ppd_postColOkB = true := by decide
private lemma ppd_wd_ok : ([dvWorkD] : List ℕ).all ppd_postColOkB = true := by decide

private lemma ppd_mg_ok : buildMergeClobs.all ppd_postColOkB = true := by
  dsimp only [buildMergeClobs, buildFGFromListsClobs, allocAndExecFlatStepClobs]
  simp only [List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide

private lemma ppd_co_ok : buildCoarsenClobs.all ppd_postColOkB = true := by
  dsimp only [buildCoarsenClobs, buildFGFromListsClobs, runUnitArcStepAndExecClobs,
    buildUnitArcStepDescClobs]
  simp only [List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide

private lemma ppd_rf_ok : buildRefineClobs.all ppd_postColOkB = true := by
  dsimp only [buildRefineClobs, buildFGFromListsClobs, allocAndExecFlatStepClobs]
  simp only [List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide

private lemma ppd_fl_ok : buildFlipClobs.all ppd_postColOkB = true := by
  dsimp only [buildFlipClobs, buildFlipSideClobs, buildFGFromListsClobs,
    runUnitArcStepAndExecClobs, buildUnitArcStepDescClobs]
  simp only [List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide

private lemma ppd_all_clobOk_of_post {l : List ℕ} (h : l.all ppd_postColOkB = true) :
    l.all ppd_clobOkB = true :=
  List.all_eq_true.mpr fun x hx => by
    have hx' := List.all_eq_true.mp h x hx
    simp only [ppd_postColOkB, Bool.and_eq_true] at hx'
    exact hx'.1.1

private lemma ppd_clobs_all_ok : runCanonPackPreClobs.all ppd_clobOkB = true := by
  dsimp only [runCanonPackPreClobs]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ppd_pc_ok, ppd_all_clobOk_of_post ppd_fg_ok⟩,
    ppd_all_clobOk_of_post ppd_p1_ok⟩, ppd_all_clobOk_of_post ppd_wd_ok⟩,
    ppd_all_clobOk_of_post ppd_mg_ok⟩, ppd_all_clobOk_of_post ppd_p2_ok⟩,
    ppd_all_clobOk_of_post ppd_co_ok⟩, ppd_all_clobOk_of_post ppd_p3_ok⟩,
    ppd_all_clobOk_of_post ppd_rf_ok⟩, ppd_all_clobOk_of_post ppd_p4_ok⟩,
    ppd_all_clobOk_of_post ppd_fl_ok⟩

/-- Every slot in `runCanonPackPreClobs` lies in `[32, 300)` and avoids all persistent slots
`32..48`, `50..59`, `63..75`, `164`, `200..209`, `218..219`, `265`, and `276`. -/
lemma runCanonPackPreClobs_ok :
    ∀ x ∈ runCanonPackPreClobs,
      32 ≤ x ∧ x < 300 ∧
      ¬ (32 ≤ x ∧ x ≤ 48) ∧ ¬ (50 ≤ x ∧ x ≤ 59) ∧ ¬ (63 ≤ x ∧ x ≤ 75) ∧
      x ≠ 164 ∧ ¬ (200 ≤ x ∧ x ≤ 209) ∧ x ≠ 218 ∧ x ≠ 219 ∧ x ≠ 265 ∧ x ≠ 276 := by
  intro x hx
  have h := List.all_eq_true.mp ppd_clobs_all_ok x hx
  simp only [ppd_clobOkB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at h
  omega

/-- Every slot in `runCanonPackPreClobs` lies in `[32, 300)`. -/
lemma runCanonPackPreClobs_bounds :
    ∀ x ∈ runCanonPackPreClobs, 32 ≤ x ∧ x < 300 := fun x hx =>
  ⟨(runCanonPackPreClobs_ok x hx).1, (runCanonPackPreClobs_ok x hx).2.1⟩

private lemma ppd_s1_ok : ppd_s1Clobs.all ppd_postColOkB = true := by
  simp only [ppd_s1Clobs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨ppd_p1_ok, ppd_wd_ok⟩, ppd_mg_ok⟩

private lemma ppd_s2_ok : ppd_s2Clobs.all ppd_postColOkB = true := by
  simp only [ppd_s2Clobs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨ppd_p2_ok, ppd_wd_ok⟩, ppd_co_ok⟩

private lemma ppd_s3_ok : ppd_s3Clobs.all ppd_postColOkB = true := by
  simp only [ppd_s3Clobs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨ppd_p3_ok, ppd_wd_ok⟩, ppd_rf_ok⟩

private lemma ppd_s4_ok : ppd_s4Clobs.all ppd_postColOkB = true := by
  simp only [ppd_s4Clobs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨ppd_p4_ok, ppd_wd_ok⟩, ppd_fl_ok⟩

private lemma ppd_s14_ok : ppd_s14Clobs.all ppd_postColOkB = true := by
  simp only [ppd_s14Clobs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨ppd_s1_ok, ppd_s2_ok⟩, ppd_s3_ok⟩, ppd_s4_ok⟩

private lemma ppd_notMem_of_ok_false {l : List ℕ} {p : ℕ → Bool} {s : ℕ}
    (hl : l.all p = true) (hs : p s = false) : s ∉ l := fun hm => by
  have := List.all_eq_true.mp hl s hm
  rw [hs] at this
  exact Bool.false_ne_true this

private lemma ppd_notMem_300_cl {l : List ℕ} {x : ℕ} (hl : l.all ppd_clobOkB = true)
    (hx : 300 ≤ x) : x ∉ l := fun hm => by
  have h := List.all_eq_true.mp hl x hm
  simp only [ppd_clobOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.not_lt_of_ge hx h.1.2

private lemma ppd_notMem_300_pc {l : List ℕ} {x : ℕ} (hl : l.all ppd_postColOkB = true)
    (hx : 300 ≤ x) : x ∉ l :=
  ppd_notMem_300_cl (ppd_all_clobOk_of_post hl) hx

private lemma ppd_fg_keep_ops : dvCurOpsPtr ∉ fgFromSymGraphClobs := by decide
private lemma ppd_p1_keep : dvCurFg ∉ packPreSt1Clobs ∧ dvCurOpsPtr ∉ packPreSt1Clobs := by decide
private lemma ppd_p2_keep : dvCurFg ∉ packPreSt2Clobs ∧ dvCurOpsPtr ∉ packPreSt2Clobs := by decide
private lemma ppd_p3_keep : dvCurFg ∉ packPreSt3Clobs ∧ dvCurOpsPtr ∉ packPreSt3Clobs := by decide
private lemma ppd_p4_keep : dvCurFg ∉ packPreSt4Clobs ∧ dvCurOpsPtr ∉ packPreSt4Clobs := by decide

private lemma ppd_notMem_s0 {x : ℕ} (h : x ∉ ppd_s0Clobs) :
    x ∉ packColorClobs ∧ x ∉ fgFromSymGraphClobs := by
  simp only [ppd_s0Clobs, List.mem_append, not_or] at h
  exact h

private lemma ppd_notMem_tri {a b : List ℕ} {x : ℕ} (h : x ∉ a ++ [dvWorkD] ++ b) :
    x ∉ a ∧ x ≠ dvWorkD ∧ x ∉ b := by
  simp only [List.mem_append, List.mem_singleton, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma ppd_notMem_s14 {x : ℕ} (h : x ∉ ppd_s14Clobs) :
    x ∉ ppd_s1Clobs ∧ x ∉ ppd_s2Clobs ∧ x ∉ ppd_s3Clobs ∧ x ∉ ppd_s4Clobs := by
  simp only [ppd_s14Clobs, List.mem_append, not_or] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private lemma ppd_notMem_all {x : ℕ} (h : x ∉ runCanonPackPreClobs) :
    x ∉ ppd_s0Clobs ∧ x ∉ ppd_s14Clobs := by
  simp only [runCanonPackPreClobs, ppd_s0Clobs, ppd_s14Clobs, ppd_s1Clobs, ppd_s2Clobs,
    ppd_s3Clobs, ppd_s4Clobs, List.mem_append, List.mem_singleton, not_or] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, hfg⟩, hp1⟩, hwd⟩, hmg⟩, hp2⟩, hco⟩, hp3⟩, hrf⟩, hp4⟩, hfl⟩
  exact ⟨⟨hpc, hfg⟩, ⟨⟨⟨⟨⟨hp1, hwd⟩, hmg⟩, ⟨⟨hp2, hwd⟩, hco⟩⟩, ⟨⟨hp3, hwd⟩, hrf⟩⟩,
    ⟨⟨hp4, hwd⟩, hfl⟩⟩⟩

private lemma ppd_ge32 {x : ℕ} (h : 300 ≤ x) : 32 ≤ x := Nat.le_trans (by decide) h
private lemma ppd_ne_wd {x : ℕ} (h : 300 ≤ x) : x ≠ dvWorkD := by
  have : dvWorkD < 300 := by decide
  omega
private lemma ppd_lt300 {s hp : ℕ} (hs : s < 300) (hhp : 300 ≤ hp) : s < hp :=
  Nat.lt_of_lt_of_le hs hhp
private lemma ppd_rg_widen {x a b c d : ℕ} (h : x < a ∨ d ≤ x) (h1 : a ≤ b) (h2 : c ≤ d) :
    x < b ∨ c ≤ x :=
  h.elim (fun hl => Or.inl (Nat.lt_of_lt_of_le hl h1))
    (fun hr => Or.inr (Nat.le_trans h2 hr))
private lemma ppd_ge_add {a b : ℕ} (h : 300 ≤ a) : 300 ≤ a + b :=
  Nat.le_trans h (Nat.le_add_right a b)
private lemma ppd_ge_add2 {a b c : ℕ} (h : 300 ≤ a) : 300 ≤ a + b + c :=
  ppd_ge_add (ppd_ge_add h)

private lemma ppd_rem_use {base c rest r : ℕ} (h : base + (c + rest) ≤ r) : c ≤ r := by omega
private lemma ppd_rem_adv {base c rest r r' : ℕ} (h : base + (c + rest) ≤ r)
    (hs : r - c ≤ r') : base + rest ≤ r' := by omega
private lemma ppd_rem_use1 {base c r : ℕ} (h : base + c ≤ r) : c ≤ r := by omega
private lemma ppd_rem_adv1 {base c r r' : ℕ} (h : base + c ≤ r)
    (hs : r - c ≤ r') : base ≤ r' := by omega
private lemma ppd_rem_init {tot r : ℕ} (h : tot ≤ r) : (r - tot) + tot ≤ r := by omega
private lemma ppd_rem_mono {c1 c2 r r' : ℕ} (hc : c1 ≤ c2) (hs : r - c1 ≤ r') :
    r - c2 ≤ r' := by omega

private lemma ppd_hp_use {hp a b M : ℕ} (h : hp + (a + b) < M) : hp + a < M := by omega
private lemma ppd_hp_adv {hp hp' a b : ℕ} (h : hp' ≤ hp + a) : hp' + b ≤ hp + (a + b) := by omega

private lemma ppd_half_of_two_mul {w x : ℕ} (hw : 1 ≤ w) (h : 2 * x < 2 ^ w) :
    x < 2 ^ (w - 1) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw, pow_succ']
  omega

private lemma ppd_lt_pow_of_half {w x : ℕ} (hw : 1 ≤ w) (h : x < 2 ^ (w - 1)) :
    x < 2 ^ w := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw, pow_succ']
  omega

private lemma ppd_300_lt_pow {w : ℕ} (hw : 9 ≤ w) : 300 < 2 ^ w :=
  Nat.lt_of_lt_of_le (by decide : 300 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma ppd_assign_wd300 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} {rem hpLo : ℕ} (h300 : 300 ≤ hpLo) (hwm : ∀ a, wm a < 2 ^ w)
    (hrem : 42 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dvWorkD (eC (min hpLo 300))) wm om rem =
        some (wm', om, rem') ∧
      rem - 42 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dvWorkD = 300 ∧
      (∀ a, 32 ≤ a → a ≠ dvWorkD → wm' a = wm a) := by
  have hmin : min hpLo 300 = 300 := Nat.min_eq_right h300
  have hval : min hpLo 300 < 2 ^ w := by rw [hmin]; exact ppd_300_lt_pow hw
  obtain ⟨wm', rem', hev, hr, hwm', hwd, hfr⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      (dst := dvWorkD) (e := eC (min hpLo 300))
      (Nat.le_trans (by decide) hw) (by simp [HExpr.depth]) trivial hwm trivial
      (evalHExpr_const hval) hrem
  exact ⟨wm', rem', hev, hr, hwm', hwd.trans hmin, hfr⟩

private lemma ppd_geom_of_symGraphMem {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib} {hpLo hp0 : ℕ}
    (hS : SymGraphMem wm cf b C hpLo) (hHp : wm dvHeap = hp0) :
    SymGraphGeomMem wm cf b hpLo hp0 :=
  ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
    Nat.le_trans hS.2.2.2.2.2.2.1
      (Nat.le_trans (Nat.le_add_right _ _) (hHp ▸ hS.2.2.2.2.2.2.2.1)),
    hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1⟩

private lemma ppd_geom_mono {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {lo1 hi1 lo2 hi2 : ℕ} (h1 : lo2 ≤ lo1) (h2 : hi1 ≤ hi2)
    (hG : SymGraphGeomMem wm cf b lo1 hi1) : SymGraphGeomMem wm cf b lo2 hi2 :=
  ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, Nat.le_trans h1 hG.2.2.2.2.1,
    hG.2.2.2.2.2.1, Nat.le_trans hG.2.2.2.2.2.2.1 h2,
    hG.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2⟩

private lemma ppd_mul_add_lt {i n j d : ℕ} (hi : i < n) (hj : j < d) : i * d + j < n * d := by
  have h1 : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private lemma ppd_geom_frame {wm wm' : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 hpA hpB : ℕ} {cl : List ℕ}
    (hG : SymGraphGeomMem wm cf b hpLo hp0) (h300 : 300 ≤ hpLo) (h0A : hp0 ≤ hpA)
    (hok : cl.all ppd_clobOkB = true)
    (hfr : ∀ x, 32 ≤ x → x ∉ cl → (x < hpA ∨ hpB ≤ x) → wm' x = wm x) :
    SymGraphGeomMem wm' cf b hpLo hp0 := by
  rcases hG with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have hLo0 : hpLo ≤ hp0 :=
    Nat.le_trans g5 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) g6)
      (Nat.le_trans (Nat.le_add_right _ _) g7))
  have hA300 : 300 ≤ hpA := Nat.le_trans h300 (Nat.le_trans hLo0 h0A)
  have hreg : ∀ s, 32 ≤ s → s < 300 → ppd_clobOkB s = false → wm' s = wm s :=
    fun s h1 h2 hf => hfr s h1 (ppd_notMem_of_ok_false hok hf) (Or.inl (ppd_lt300 h2 hA300))
  have hmem : ∀ x, hpLo ≤ x → x < hp0 → wm' x = wm x := fun x hlo hhi =>
    have hx3 : 300 ≤ x := Nat.le_trans h300 hlo
    hfr x (ppd_ge32 hx3) (ppd_notMem_300_cl hok hx3) (Or.inl (Nat.lt_of_lt_of_le hhi h0A))
  have hgr : wm' dvCurGraph = wm dvCurGraph := hreg _ (by decide) (by decide) (by decide)
  have hwi : wm' dvCurWidths = wm dvCurWidths := hreg _ (by decide) (by decide) (by decide)
  have hgp_end : wm dvCurGraph + 6 * (cf.nX * cf.G.d) ≤ hp0 :=
    Nat.le_trans g6 (Nat.le_trans (Nat.le_add_right _ _) g7)
  have hwi_lo : hpLo ≤ wm dvCurWidths :=
    Nat.le_trans g5 (Nat.le_trans (Nat.le_add_right _ _) g6)
  dsimp only [SymGraphGeomMem]
  rw [hgr, hwi]
  refine ⟨(hreg _ (by decide) (by decide) (by decide)).trans g1,
    (hreg _ (by decide) (by decide) (by decide)).trans g2,
    (hreg _ (by decide) (by decide) (by decide)).trans g3,
    (hreg _ (by decide) (by decide) (by decide)).trans g4,
    g5, g6, g7, fun ix h => ?_, fun ix ig h => ?_⟩
  · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := g8 ix h
    have hk : ix.val * cf.G.d + h.val < cf.nX * cf.G.d := ppd_mul_add_lt ix.isLt h.isLt
    have he : ∀ t, t < 6 →
        wm' (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + t) =
          wm (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + t) := fun t ht =>
      hmem _ (Nat.le_trans g5 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (Nat.lt_of_lt_of_le (by omega) hgp_end)
    exact ⟨(he 0 (by decide)).trans e0, (he 1 (by decide)).trans e1,
      (he 2 (by decide)).trans e2, (he 3 (by decide)).trans e3,
      (he 4 (by decide)).trans e4, (he 5 (by decide)).trans e5⟩
  · have hp : ix.val * 2 ^ cf.G.L + ig.val < cf.nX * 2 ^ cf.G.L :=
      ppd_mul_add_lt ix.isLt ig.isLt
    have hk : (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val <
        cf.nX * 2 ^ cf.G.L * cf.G.d := ppd_mul_add_lt hp h.isLt
    have hlt : wm dvCurWidths + (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val < hp0 := by
      rw [Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) g7
    exact (hmem _ (Nat.le_trans hwi_lo
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hlt).trans (g9 ix ig h)

private lemma ppd_pc_frame {wm wm' : ℕ → ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    {hp0 hpA hpB : ℕ} {cl : List ℕ}
    (hPC : PackColorMem wm hp0 (hp0 + cf.nX) cf hd hL)
    (h300 : 300 ≤ hp0) (h2 : hp0 + 2 * cf.nX ≤ hpA)
    (hok : cl.all ppd_postColOkB = true)
    (hfr : ∀ x, 32 ≤ x → x ∉ cl → (x < hpA ∨ hpB ≤ x) → wm' x = wm x) :
    PackColorMem wm' hp0 (hp0 + cf.nX) cf hd hL :=
  packColorMem_frame hPC
    (fun x hlo hhi =>
      have hx3 : 300 ≤ x := Nat.le_trans h300 hlo
      hfr x (ppd_ge32 hx3) (ppd_notMem_300_pc hok hx3) (Or.inl (by omega)))
    (fun x hlo hhi =>
      have hx3 : 300 ≤ x := Nat.le_trans h300 (by omega)
      hfr x (ppd_ge32 hx3) (ppd_notMem_300_pc hok hx3) (Or.inl (by omega)))

private lemma ppd_ops_frame_300 {wm wm' : ℕ → ℕ} {opsPtr numV hpIn : ℕ}
    {sh : FGShape} (cV : Fin numV ≃ sh.Pos) {S : CanonSlots sh}
    {F : sh.Factors} {lib : List TermCircuit} {C : CanonSymFactors S F lib}
    (hO : OpsArrMem wm opsPtr numV cV C 300 hpIn)
    (h300 : 300 ≤ opsPtr) (hend : opsPtr + 4 * numV ≤ hpIn)
    (hmem : ∀ x, 300 ≤ x → x < hpIn → wm' x = wm x) :
    OpsArrMem wm' opsPtr numV cV C 300 hpIn :=
  opsArrMem_frame cV hO
    (fun x hlo hhi => hmem x (Nat.le_trans h300 hlo) (Nat.lt_of_lt_of_le hhi hend))
    hmem

/-! ### Stage heap/cost definitions, splits, monotonicity, and closed-form bounds -/

private def ppd_s0Heap (m np : ℕ) : ℕ :=
  let d := 2 ^ m
  (2 * np + lanePackJ d) + (4 + 5 * np + 7 * (d * np))

private def ppd_s1Heap (m np so ma : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * np
  let nV1 := 4 * d * np
  let sOps := so + runCanonPackPreOpsConst m * np
  (3 * np + 2 * nV1) +
    (4 + 9 * nA0 + (22 + 6 * canonPackDeg1 m) * nV1 + (3 + 6 * d) * np + (7 + 2 * ma) * sOps)

private def ppd_s2Heap (m np so ma : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * np
  let nA2 := 2 * d * np
  let nV1 := 4 * d * np
  let sOps := so + runCanonPackPreOpsConst m * np
  (4 * nV1 + 7 * np + 10 * nA0) +
    (4 + (21 + 6 * canonPackDeg1 m) * nV1 + 12 * nA2 + 2 * nA0 + (7 + 2 * ma) * sOps)

private def ppd_s3Heap (m np so ma : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * np
  let nA3 := 2 * d * np
  let nV1 := 4 * d * np
  let sOps := so + runCanonPackPreOpsConst m * np
  (2 * np + 10 * nA0) +
    (4 + (24 + 12 * canonPackDeg3 m) * nV1 + 5 * nA3 + (7 + 2 * ma) * sOps)

private def ppd_s4Heap (m np so ma : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * np
  let nA3 := 2 * d * np
  let nV1 := 4 * d * np
  let sOps := so + runCanonPackPreOpsConst m * np
  2 * nA0 +
    (4 + (25 + 6 * canonPackDeg3 m) * nV1 + 18 * nA3 + (7 + 2 * ma) * sOps)

private lemma ppd_heap_split (m np so ma : ℕ) :
    ppd_s0Heap m np + (ppd_s1Heap m np so ma + (ppd_s2Heap m np so ma +
      (ppd_s3Heap m np so ma + ppd_s4Heap m np so ma))) =
      runCanonPackPreHeapSz m np so ma := by
  dsimp only [ppd_s0Heap, ppd_s1Heap, ppd_s2Heap, ppd_s3Heap, ppd_s4Heap, runCanonPackPreHeapSz]
  ring

private lemma ppd_heap_halves {w hp0 m np so ma : ℕ} (hw : 1 ≤ w)
    (hEnd : hp0 + runCanonPackPreHeapSz m np so ma < 2 ^ w) :
    np < 2 ^ (w - 1) ∧ 4 * 2 ^ m * np < 2 ^ (w - 1) ∧ 3 * (2 * 2 ^ m * np) < 2 ^ (w - 1) := by
  dsimp only [runCanonPackPreHeapSz] at hEnd
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hnp : np ≤ 2 ^ m * np := Nat.le_mul_of_pos_left np hd
  have h1 : 2 * np ≤ 110 * (2 ^ m * np) := by omega
  have h2 : 2 * (4 * 2 ^ m * np) ≤ 110 * (2 ^ m * np) := by
    have : 4 * 2 ^ m * np = 4 * (2 ^ m * np) := by ring
    omega
  have h3 : 2 * (3 * (2 * 2 ^ m * np)) ≤ 110 * (2 ^ m * np) := by
    have : 2 * 2 ^ m * np = 2 * (2 ^ m * np) := by ring
    omega
  exact ⟨ppd_half_of_two_mul hw (by omega), ppd_half_of_two_mul hw (by omega),
    ppd_half_of_two_mul hw (by omega)⟩

private def ppd_s0Cost (m np w : ℕ) : ℕ :=
  packColorCost np m + fgFromSymGraphCost np np (2 ^ m) w

private def ppd_s1Cost (m np so ma w : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * np
  let nV1 := 4 * d * np
  let sOps := so + runCanonPackPreOpsConst m * np
  (nV1 * (100 * w + 600 * m + 5500) + (200 * w + 3000)) +
    (42 + buildMergeCost nA0 nA0 nV1 (lanePackBigK d) d (canonPackDeg1 m) np sOps ma w)

private def ppd_s2Cost (m np so ma w : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * np
  let nA2 := 2 * d * np
  let nV1 := 4 * d * np
  let sOps := so + runCanonPackPreOpsConst m * np
  (nA0 * (300 * w + 6000) + np * (200 * w + 5500) +
      nV1 * ((canonPackDeg2 m + 1) * (300 * w + 6000)) + (300 * w + 4000)) +
    (42 + buildCoarsenCost nV1 nA0 nA2 (canonPackDeg1 m) (canonPackDeg2 m) sOps ma w)

private def ppd_s3Cost (m np so ma w : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * np
  let nA3 := 2 * d * np
  let nV1 := 4 * d * np
  let sOps := so + runCanonPackPreOpsConst m * np
  ((np + 2 * nA0) * (400 * w + 3000) + (200 * w + 2500)) +
    (42 + buildRefineCost nV1 nA3 (canonPackDeg2 m) (lanePackQ d) (canonPackDeg3 m) sOps ma w)

private def ppd_s4Cost (m np so ma w : ℕ) : ℕ :=
  let d := 2 ^ m
  let nA0 := d * np
  let nA3 := 2 * d * np
  let nV1 := 4 * d * np
  let sOps := so + runCanonPackPreOpsConst m * np
  (2 * nA0 * (100 * w + 1000) + (100 * w + 2000)) +
    (42 + buildFlipCost nV1 nA3 (canonPackDeg3 m) sOps ma w)

private lemma ppd_cost_split (m np so ma w : ℕ) :
    ppd_s0Cost m np w + (ppd_s1Cost m np so ma w + (ppd_s2Cost m np so ma w +
      (ppd_s3Cost m np so ma w + ppd_s4Cost m np so ma w))) ≤
      runCanonPackPreCost m np so ma w := by
  dsimp only [ppd_s0Cost, ppd_s1Cost, ppd_s2Cost, ppd_s3Cost, ppd_s4Cost, runCanonPackPreCost]
  omega

private lemma ppd_pc_cost_mono {n1 n2 m : ℕ} (h : n1 ≤ n2) :
    packColorCost n1 m ≤ packColorCost n2 m := by
  dsimp only [packColorCost]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

private lemma ppd_fg_cost_mono {x1 x2 p1 p2 d w1 w2 : ℕ}
    (hx : x1 ≤ x2) (hp : p1 ≤ p2) (hw : w1 ≤ w2) :
    fgFromSymGraphCost x1 p1 d w1 ≤ fgFromSymGraphCost x2 p2 d w2 := by
  dsimp only [fgFromSymGraphCost, fgFromSymGraphStepOutCost, fgFromSymGraphStepInCost]
  gcongr

private lemma ppd_exec_cost_mono {v1 v2 c1 c2 s1 s2 a1 a2 w1 w2 : ℕ}
    (hv : v1 ≤ v2) (hc : c1 ≤ c2) (hs : s1 ≤ s2) (ha : a1 ≤ a2) (hw : w1 ≤ w2) :
    execFlatStepCost v1 c1 s1 a1 w1 (eC 2) ≤ execFlatStepCost v2 c2 s2 a2 w2 (eC 2) := by
  dsimp only [execFlatStepCost, cloneOpStepCost, flatCopyStepCost, emitEqBlockOpCost, hExprCost]
  gcongr

private lemma ppd_bfg_cost_mono {v1 v2 a1 a2 D w1 w2 : ℕ}
    (hv : v1 ≤ v2) (ha : a1 ≤ a2) (hw : w1 ≤ w2) :
    buildFGFromListsCost v1 a1 D w1 ≤ buildFGFromListsCost v2 a2 D w2 := by
  dsimp only [buildFGFromListsCost, buildFGFromListsVertCost, buildFGVertSlotsStepCost,
    copyWordStepCost]
  gcongr

private lemma ppd_rua_cost_mono {v1 v2 D s1 s2 a1 a2 w1 w2 : ℕ}
    (hv : v1 ≤ v2) (hs : s1 ≤ s2) (ha : a1 ≤ a2) (hw : w1 ≤ w2) :
    runUnitArcStepAndExecCost v1 D s1 a1 w1 ≤ runUnitArcStepAndExecCost v2 D s2 a2 w2 := by
  dsimp only [runUnitArcStepAndExecCost, buildUnitArcStepDescCost, buildUnitArcVertCost,
    copySideSlotsStepCost, runExecFlatStepCost]
  have hex := ppd_exec_cost_mono hv hv hs ha hw
  gcongr

private lemma ppd_merge_cost_mono {a1 a2 b1 b2 v1 v2 K d D1 c1 c2 s1 s2 ma1 ma2 w1 w2 : ℕ}
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hv : v1 ≤ v2) (hc : c1 ≤ c2)
    (hs : s1 ≤ s2) (hma : ma1 ≤ ma2) (hw : w1 ≤ w2) :
    buildMergeCost a1 b1 v1 K d D1 c1 s1 ma1 w1 ≤
      buildMergeCost a2 b2 v2 K d D1 c2 s2 ma2 w2 := by
  dsimp only [buildMergeCost, buildMergeArcsCost, buildMergeArcStepCost,
    buildMergeFilterSideCost, buildMergeFilterICost, buildMergeFilterJCost,
    buildMergeIntCost, buildMergeIntICost, buildMergeIntJCost,
    buildMergeCopySideCost, buildMergeCopyJCost, allocAndExecFlatStepCost]
  have hbfg := ppd_bfg_cost_mono (D := D1) hv hb hw
  have hex := ppd_exec_cost_mono hv hc hs hma hw
  gcongr

private lemma ppd_coarsen_cost_mono {v1 v2 a1 a2 c1 c2 D1 D2 s1 s2 ma1 ma2 w1 w2 : ℕ}
    (hv : v1 ≤ v2) (ha : a1 ≤ a2) (hc : c1 ≤ c2)
    (hs : s1 ≤ s2) (hma : ma1 ≤ ma2) (hw : w1 ≤ w2) :
    buildCoarsenCost v1 a1 c1 D1 D2 s1 ma1 w1 ≤
      buildCoarsenCost v2 a2 c2 D1 D2 s2 ma2 w2 := by
  dsimp only [buildCoarsenCost, coarsenArcsStepCost, coarsenTgtOuterBaseCost,
    coarsenTgtInnerStepCost]
  have hbfg := ppd_bfg_cost_mono (D := D2) hv hc hw
  have hrua := ppd_rua_cost_mono (D := D1) hv hs hma hw
  gcongr

private lemma ppd_refine_cost_mono {v1 v2 a1 a2 D2 Q D3 s1 s2 ma1 ma2 w1 w2 : ℕ}
    (hv : v1 ≤ v2) (ha : a1 ≤ a2) (hs : s1 ≤ s2) (hma : ma1 ≤ ma2) (hw : w1 ≤ w2) :
    buildRefineCost v1 a1 D2 Q D3 s1 ma1 w1 ≤
      buildRefineCost v2 a2 D2 Q D3 s2 ma2 w2 := by
  dsimp only [buildRefineCost, buildRefineSideCost, buildRefineSideVCost, buildRefineSideICost,
    buildRefineSideJCost, buildRefineCopySideCost, buildRefineCopyICost, buildRefineCopyJCost,
    allocAndExecFlatStepCost]
  have hbfg := ppd_bfg_cost_mono (D := D3) hv ha hw
  have hex := ppd_exec_cost_mono hv hv hs hma hw
  gcongr

private lemma ppd_flip_cost_mono {v1 v2 a1 a2 D3 s1 s2 ma1 ma2 w1 w2 : ℕ}
    (hv : v1 ≤ v2) (ha : a1 ≤ a2) (hs : s1 ≤ s2) (hma : ma1 ≤ ma2) (hw : w1 ≤ w2) :
    buildFlipCost v1 a1 D3 s1 ma1 w1 ≤ buildFlipCost v2 a2 D3 s2 ma2 w2 := by
  dsimp only [buildFlipCost, buildFlipSideCost, flipFilterStepCost]
  have hbfg := ppd_bfg_cost_mono (D := 2 * D3) hv ha hw
  have hrua := ppd_rua_cost_mono (D := D3) hv hs hma hw
  gcongr

/-- Monotonicity of `runCanonPackPreHeapSz` in `numPos`, `sumOps`, and `maxArgs`. -/
lemma runCanonPackPreHeapSz_mono (m : ℕ) {numPos1 numPos2 sumOps1 sumOps2 maxArgs1 maxArgs2 : ℕ}
    (hnp : numPos1 ≤ numPos2) (hso : sumOps1 ≤ sumOps2) (hma : maxArgs1 ≤ maxArgs2) :
    runCanonPackPreHeapSz m numPos1 sumOps1 maxArgs1 ≤
      runCanonPackPreHeapSz m numPos2 sumOps2 maxArgs2 := by
  dsimp only [runCanonPackPreHeapSz]
  gcongr

/-- Monotonicity of `runCanonPackPreCost` in `numPos`, `sumOps`, `maxArgs`, and `w`. -/
lemma runCanonPackPreCost_mono (m : ℕ)
    {numPos1 numPos2 sumOps1 sumOps2 maxArgs1 maxArgs2 w1 w2 : ℕ}
    (hnp : numPos1 ≤ numPos2) (hso : sumOps1 ≤ sumOps2)
    (hma : maxArgs1 ≤ maxArgs2) (hw : w1 ≤ w2) :
    runCanonPackPreCost m numPos1 sumOps1 maxArgs1 w1 ≤
      runCanonPackPreCost m numPos2 sumOps2 maxArgs2 w2 := by
  have ha0 : 2 ^ m * numPos1 ≤ 2 ^ m * numPos2 := Nat.mul_le_mul_left _ hnp
  have ha2 : 2 * 2 ^ m * numPos1 ≤ 2 * 2 ^ m * numPos2 := Nat.mul_le_mul_left _ hnp
  have hv1 : 4 * 2 ^ m * numPos1 ≤ 4 * 2 ^ m * numPos2 := Nat.mul_le_mul_left _ hnp
  have hs : sumOps1 + runCanonPackPreOpsConst m * numPos1 ≤
      sumOps2 + runCanonPackPreOpsConst m * numPos2 :=
    Nat.add_le_add hso (Nat.mul_le_mul_left _ hnp)
  have hpc := ppd_pc_cost_mono (m := m) hnp
  have hfg := ppd_fg_cost_mono (d := 2 ^ m) hnp hnp hw
  have hmg := ppd_merge_cost_mono (K := lanePackBigK (2 ^ m)) (d := 2 ^ m)
    (D1 := canonPackDeg1 m) ha0 ha0 hv1 hnp hs hma hw
  have hco := ppd_coarsen_cost_mono (D1 := canonPackDeg1 m) (D2 := canonPackDeg2 m)
    hv1 ha0 ha2 hs hma hw
  have hrf := ppd_refine_cost_mono (D2 := canonPackDeg2 m) (Q := lanePackQ (2 ^ m))
    (D3 := canonPackDeg3 m) hv1 ha2 hs hma hw
  have hfl := ppd_flip_cost_mono (D3 := canonPackDeg3 m) hv1 ha2 hs hma hw
  dsimp only [runCanonPackPreCost]
  gcongr

private lemma ppd_lin_P {c0 c1 c2 np so O : ℕ} :
    c0 + c1 * np + c2 * (so + O * np) ≤ (c0 + c1 + c2 * (O + 1)) * (np + so + 1) := by
  have h0 : c0 ≤ c0 * (np + so + 1) := Nat.le_mul_of_pos_right c0 (Nat.succ_pos _)
  have h1 : c1 * np ≤ c1 * (np + so + 1) := Nat.mul_le_mul_left c1 (by omega)
  have hs : so + O * np ≤ (O + 1) * (np + so + 1) := by nlinarith
  have h2 : c2 * (so + O * np) ≤ c2 * (O + 1) * (np + so + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c2 hs
  calc c0 + c1 * np + c2 * (so + O * np)
      ≤ c0 * (np + so + 1) + c1 * (np + so + 1) + c2 * (O + 1) * (np + so + 1) :=
        Nat.add_le_add (Nat.add_le_add h0 h1) h2
    _ = (c0 + c1 + c2 * (O + 1)) * (np + so + 1) := by ring

/-- Closed-form linear bound on `runCanonPackPreHeapSz`. -/
lemma runCanonPackPreHeapSz_le (m numPos sumOps maxArgs : ℕ) :
    runCanonPackPreHeapSz m numPos sumOps maxArgs ≤
      runCanonPackPreHeapConst m maxArgs * (numPos + sumOps + 1) := by
  dsimp only [runCanonPackPreHeapSz, runCanonPackPreHeapConst]
  refine ((le_of_eq ?_).trans (ppd_lin_P
    (c0 := 20 + lanePackJ (2 ^ m))
    (c1 := (22 + 6 * 2 ^ m) + 110 * 2 ^ m +
      (98 + 12 * canonPackDeg1 m + 18 * canonPackDeg3 m) * (4 * 2 ^ m))
    (c2 := 4 * (7 + 2 * maxArgs)) (np := numPos) (so := sumOps)
    (O := runCanonPackPreOpsConst m))).trans (le_of_eq ?_) <;>
    ring

private lemma ppd_aw_le {a b c w : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a * w + b ≤ c * (w + 1) := by nlinarith

private lemma ppd_ba_le {a b c w : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    b + a * w ≤ c * (w + 1) := by nlinarith

private lemma ppd_exec_cost_le (nW sCh sOps ma w : ℕ) :
    execFlatStepCost nW sCh sOps ma w (eC 2) ≤
      (180 + 3774 * nW + 3700 * sCh + (5700 + 1000 * ma) * sOps) * (w + 1) := by
  dsimp only [execFlatStepCost, cloneOpStepCost, flatCopyStepCost, emitEqBlockOpCost, hExprCost]
  have h1 : nW * (280 * w + 3774) ≤ nW * (3774 * (w + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : sCh * (360 * w + 3700) ≤ sCh * (3700 * (w + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hma : ma * (140 * w + 1000) ≤ ma * (1000 * (w + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hop : 200 * w + 2800 + ma * (140 * w + 1000) + (1900 + 18 + 66 * w + 750) + 200 ≤
      (5700 + 1000 * ma) * (w + 1) := by nlinarith
  have h3 := Nat.mul_le_mul_left sOps hop
  nlinarith

private lemma ppd_bfg_cost_le (nW nA D w : ℕ) :
    buildFGFromListsCost nW nA D w ≤
      (2000 + 1242 * nA + (2200 + 3200 * D) * nW) * (w + 1) := by
  dsimp only [buildFGFromListsCost, buildFGFromListsVertCost, buildFGVertSlotsStepCost,
    copyWordStepCost]
  have hD : 2 * D * (500 * w + 1600) ≤ 2 * D * (1600 * (w + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hv : 2200 + 800 * w + 2 * D * (500 * w + 1600) ≤ (2200 + 3200 * D) * (w + 1) := by
    nlinarith
  have hW := Nat.mul_le_mul_left nW hv
  have hA : 3 * nA * 414 ≤ 1242 * nA * (w + 1) := by nlinarith
  nlinarith

private lemma ppd_rua_cost_le (nW D sOps ma w : ℕ) :
    runUnitArcStepAndExecCost nW D sOps ma w ≤
      (1630 + (9974 + 4000 * D) * nW + (5700 + 1000 * ma) * sOps) * (w + 1) := by
  dsimp only [runUnitArcStepAndExecCost, buildUnitArcStepDescCost, buildUnitArcVertCost,
    copySideSlotsStepCost, runExecFlatStepCost]
  have hD : 2 * D * (700 * w + 2000) ≤ 2 * D * (2000 * (w + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hv : 2500 + 800 * w + 2 * D * (700 * w + 2000) ≤ (2500 + 4000 * D) * (w + 1) := by
    nlinarith
  have hW := Nat.mul_le_mul_left nW hv
  have hex := ppd_exec_cost_le nW nW sOps ma w
  nlinarith

private lemma ppd_fg_cost_le (np d w : ℕ) :
    fgFromSymGraphCost np np d w ≤ (2200 + (3100 + 5100 * d) * np) * (w + 1) := by
  dsimp only [fgFromSymGraphCost, fgFromSymGraphStepOutCost, fgFromSymGraphStepInCost]
  have hd : d * (460 * w + 2700 + (350 * w + 2000) + 400) ≤ d * (5100 * (w + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hv : 280 * w + 2600 + d * (460 * w + 2700 + (350 * w + 2000) + 400) ≤
      (2600 + 5100 * d) * (w + 1) := by nlinarith
  have hnp := Nat.mul_le_mul_left np hv
  have hx : np * 500 ≤ 500 * np * (w + 1) := by nlinarith
  nlinarith

private lemma ppd_merge_cost_le (nA nA' nW K d D1 sCh sOps ma w : ℕ) :
    buildMergeCost nA nA' nW K d D1 sCh sOps ma w ≤
      (6880 + 2500 * nA + 1242 * nA' +
        (10874 + 3200 * D1 + K * (3900 + 8800 * d)) * nW +
        3700 * sCh + (5700 + 1000 * ma) * sOps) * (w + 1) := by
  have ha : buildMergeArcsCost nA w ≤ (300 + 2500 * nA) * (w + 1) := by
    dsimp only [buildMergeArcsCost, buildMergeArcStepCost]
    have := Nat.mul_le_mul_left nA (ppd_aw_le (a := 700) (b := 2500) (c := 2500) (w := w)
      (by decide) le_rfl)
    nlinarith
  have hf : buildMergeFilterSideCost K d w ≤ (500 + K * (600 + 1500 * d)) * (w + 1) := by
    dsimp only [buildMergeFilterSideCost, buildMergeFilterICost, buildMergeFilterJCost]
    have h1 := Nat.mul_le_mul_left d (ppd_aw_le (a := 450) (b := 1500) (c := 1500) (w := w)
      (by decide) le_rfl)
    have h2 : 600 + 250 * w + d * (450 * w + 1500) ≤ (600 + 1500 * d) * (w + 1) := by nlinarith
    have h3 := Nat.mul_le_mul_left K h2
    nlinarith
  have hi : buildMergeIntCost K d w ≤ (400 + K * (600 + 1400 * d)) * (w + 1) := by
    dsimp only [buildMergeIntCost, buildMergeIntICost, buildMergeIntJCost]
    have h1 := Nat.mul_le_mul_left d (ppd_aw_le (a := 450) (b := 1400) (c := 1400) (w := w)
      (by decide) le_rfl)
    have h2 : 600 + 250 * w + d * (450 * w + 1400) ≤ (600 + 1400 * d) * (w + 1) := by nlinarith
    have h3 := Nat.mul_le_mul_left K h2
    nlinarith
  have hfi : 1000 + 300 * w + 2 * buildMergeFilterSideCost K d w + buildMergeIntCost K d w ≤
      (2400 + K * (1800 + 4400 * d)) * (w + 1) := by
    have h0 := ppd_ba_le (a := 300) (b := 1000) (c := 1000) (w := w) (by decide) le_rfl
    calc _ ≤ 1000 * (w + 1) + 2 * ((500 + K * (600 + 1500 * d)) * (w + 1)) +
            (400 + K * (600 + 1400 * d)) * (w + 1) :=
          Nat.add_le_add (Nat.add_le_add h0 (Nat.mul_le_mul_left 2 hf)) hi
      _ = _ := by ring
  have hc : 2500 + 400 * w + K * (1200 + 300 * w + 2 * buildMergeCopySideCost d w) ≤
      (2500 + K * (2100 + 4400 * d)) * (w + 1) := by
    dsimp only [buildMergeCopySideCost, buildMergeCopyJCost]
    have h1 := Nat.mul_le_mul_left d (ppd_aw_le (a := 600) (b := 2200) (c := 2200) (w := w)
      (by decide) le_rfl)
    have h2 : 1200 + 300 * w + 2 * (450 + 200 * w + d * (600 * w + 2200)) ≤
        (2100 + 4400 * d) * (w + 1) := by nlinarith
    have h3 := Nat.mul_le_mul_left K h2
    have h0 := ppd_ba_le (a := 400) (b := 2500) (c := 2500) (w := w) (by decide) le_rfl
    exact (Nat.add_le_add h0 h3).trans (le_of_eq (by ring))
  have hbfg := ppd_bfg_cost_le nW nA' D1 w
  have hex := ppd_exec_cost_le nW sCh sOps ma w
  have hp0 := ppd_ba_le (a := 600) (b := 4000) (c := 4000) (w := w) (by decide) le_rfl
  have hp1 := ppd_ba_le (a := 200) (b := 400) (c := 400) (w := w) (by decide) le_rfl
  dsimp only [buildMergeCost, allocAndExecFlatStepCost]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp0 ha)
    (Nat.mul_le_mul_left nW hfi)) hbfg) (Nat.mul_le_mul_left nW hc))
    (Nat.add_le_add hp1 hex)).trans (le_of_eq ?_)
  ring

private lemma ppd_coarsen_cost_le (nV nA nC D1 D2 sOps ma w : ℕ) :
    buildCoarsenCost nV nA nC D1 D2 sOps ma w ≤
      (6130 + 1500 * nA + 4842 * nC + (12492 + 4000 * D1 + 3200 * D2) * nV +
        (5700 + 1000 * ma) * sOps) * (w + 1) := by
  dsimp only [buildCoarsenCost, coarsenArcsStepCost, coarsenTgtOuterBaseCost,
    coarsenTgtInnerStepCost, fillIdStepCost]
  have hp0 := ppd_ba_le (a := 300) (b := 2500) (c := 2500) (w := w) (by decide) le_rfl
  have hc1 := Nat.mul_le_mul_left nC
    (ppd_aw_le (a := 200) (b := 1600) (c := 1600) (w := w) (by decide) le_rfl)
  have hbfg := ppd_bfg_cost_le nV nC D2 w
  have hfi : nV * 318 ≤ 318 * nV * (w + 1) := by nlinarith
  have hc2 := Nat.mul_le_mul_left nC
    (ppd_aw_le (a := 200) (b := 2000) (c := 2000) (w := w) (by decide) le_rfl)
  have ha := Nat.mul_le_mul_left nA
    (ppd_aw_le (a := 200) (b := 1500) (c := 1500) (w := w) (by decide) le_rfl)
  have hrua := ppd_rua_cost_le nV D1 sOps ma w
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hp0 hc1) hbfg) hfi) hc2) ha) hrua).trans (le_of_eq ?_)
  ring

private lemma ppd_refine_cost_le (nV nA' D2 Q D3 sOps ma w : ℕ) :
    buildRefineCost nV nA' D2 Q D3 sOps ma w ≤
      (6180 + 1242 * nA' + (14874 + 3200 * D3 + D2 * (4000 + 4400 * Q)) * nV +
        (5700 + 1000 * ma) * sOps) * (w + 1) := by
  have hs : buildRefineSideCost nV D2 Q w ≤
      (300 + (1200 + D2 * (600 + 700 * Q)) * nV) * (w + 1) := by
    dsimp only [buildRefineSideCost, buildRefineSideVCost, buildRefineSideICost,
      buildRefineSideJCost]
    have h1 := Nat.mul_le_mul_left Q
      (ppd_aw_le (a := 180) (b := 700) (c := 700) (w := w) (by decide) le_rfl)
    have h2 : 600 + 250 * w + Q * (180 * w + 700) ≤ (600 + 700 * Q) * (w + 1) := by nlinarith
    have h3 : 1200 + 400 * w + D2 * (600 + 250 * w + Q * (180 * w + 700)) ≤
        (1200 + D2 * (600 + 700 * Q)) * (w + 1) :=
      (Nat.add_le_add (ppd_ba_le (a := 400) (b := 1200) (c := 1200) (by decide) le_rfl)
        (Nat.mul_le_mul_left D2 h2)).trans (le_of_eq (by ring))
    have h0 : 300 ≤ 300 * (w + 1) := Nat.le_mul_of_pos_right 300 (Nat.succ_pos w)
    exact (Nat.add_le_add h0 (Nat.mul_le_mul_left nV h3)).trans (le_of_eq (by ring))
  have hc : 1800 + 400 * w + 2 * buildRefineCopySideCost D2 Q w ≤
      (2800 + D2 * (2800 + 3000 * Q)) * (w + 1) := by
    dsimp only [buildRefineCopySideCost, buildRefineCopyICost, buildRefineCopyJCost]
    have h1 := Nat.mul_le_mul_left Q
      (ppd_aw_le (a := 400) (b := 1500) (c := 1500) (w := w) (by decide) le_rfl)
    have h2 : 1400 + 300 * w + Q * (400 * w + 1500) ≤ (1400 + 1500 * Q) * (w + 1) := by nlinarith
    have h3 : 500 + 200 * w + D2 * (1400 + 300 * w + Q * (400 * w + 1500)) ≤
        (500 + D2 * (1400 + 1500 * Q)) * (w + 1) :=
      (Nat.add_le_add (ppd_ba_le (a := 200) (b := 500) (c := 500) (by decide) le_rfl)
        (Nat.mul_le_mul_left D2 h2)).trans (le_of_eq (by ring))
    exact (Nat.add_le_add (ppd_ba_le (a := 400) (b := 1800) (c := 1800) (by decide) le_rfl)
      (Nat.mul_le_mul_left 2 h3)).trans (le_of_eq (by ring))
  have hp0 := ppd_ba_le (a := 500) (b := 3000) (c := 3000) (w := w) (by decide) le_rfl
  have hp1 := ppd_ba_le (a := 200) (b := 400) (c := 400) (w := w) (by decide) le_rfl
  have hbfg := ppd_bfg_cost_le nV nA' D3 w
  have hex := ppd_exec_cost_le nV nV sOps ma w
  dsimp only [buildRefineCost, allocAndExecFlatStepCost]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp0
    (Nat.mul_le_mul_left 2 hs)) hbfg) (Nat.mul_le_mul_left nV hc))
    (Nat.add_le_add hp1 hex)).trans (le_of_eq ?_)
  ring

private lemma ppd_flip_cost_le (nV nA D3 sOps ma w : ℕ) :
    buildFlipCost nV nA D3 sOps ma w ≤
      (6630 + 3842 * nA + (16192 + 14400 * D3) * nV + (5700 + 1000 * ma) * sOps) * (w + 1) := by
  have hv : 900 + 200 * w + 2 * buildFlipSideCost D3 w ≤ (3700 + 4000 * D3) * (w + 1) := by
    dsimp only [buildFlipSideCost, flipFilterStepCost]
    have h1 := Nat.mul_le_mul_left (2 * D3)
      (ppd_aw_le (a := 100) (b := 1000) (c := 1000) (w := w) (by decide) le_rfl)
    nlinarith
  have hp0 := ppd_ba_le (a := 400) (b := 3000) (c := 3000) (w := w) (by decide) le_rfl
  have ha := Nat.mul_le_mul_left nA
    (ppd_ba_le (a := 300) (b := 2600) (c := 2600) (w := w) (by decide) le_rfl)
  have hbfg := ppd_bfg_cost_le nV nA (2 * D3) w
  have hfi : nV * fillIdStepCost ≤ 318 * nV * (w + 1) := by
    dsimp only [fillIdStepCost]; nlinarith
  have hrua := ppd_rua_cost_le nV D3 sOps ma w
  dsimp only [buildFlipCost]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp0
    (Nat.mul_le_mul_left nV hv)) ha) hbfg) hfi) hrua).trans (le_of_eq ?_)
  ring

/-- Closed-form `O((numPos + sumOps + 1) * (w + 1))` bound on `runCanonPackPreCost`. -/
lemma runCanonPackPreCost_le (m numPos sumOps maxArgs w : ℕ) :
    runCanonPackPreCost m numPos sumOps maxArgs w ≤
      runCanonPackPreCostConst m maxArgs * (numPos + sumOps + 1) * (w + 1) := by
  let d := 2 ^ m
  let nA0 := d * numPos
  let nA2 := 2 * d * numPos
  let nV1 := 4 * d * numPos
  let sOps := sumOps + runCanonPackPreOpsConst m * numPos
  have h0 : 200 ≤ 200 * (w + 1) := Nat.le_mul_of_pos_right 200 (Nat.succ_pos w)
  have hpc : packColorCost numPos m ≤ (1000 + 5000 * lanePackJ d * numPos) * (w + 1) := by
    dsimp only [packColorCost, d]
    exact (le_of_eq (by ring)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  have hfg := ppd_fg_cost_le numPos d w
  have hs1 : nV1 * (100 * w + 600 * m + 5500) + (200 * w + 3000) ≤
      (3000 + (600 * m + 5500) * nV1) * (w + 1) := by
    have ha : 100 * w + 600 * m + 5500 ≤ (600 * m + 5500) * (w + 1) := by nlinarith
    have hb := ppd_aw_le (a := 200) (b := 3000) (c := 3000) (w := w) (by decide) le_rfl
    exact (Nat.add_le_add (Nat.mul_le_mul_left nV1 ha) hb).trans (le_of_eq (by ring))
  have hmg := ppd_merge_cost_le nA0 nA0 nV1 (lanePackBigK d) d (canonPackDeg1 m)
    numPos sOps maxArgs w
  have hs2 : nA0 * (300 * w + 6000) + numPos * (200 * w + 5500) +
        nV1 * ((canonPackDeg2 m + 1) * (300 * w + 6000)) + (300 * w + 4000) ≤
      (4000 + 6000 * nA0 + 5500 * numPos + 6000 * (canonPackDeg2 m + 1) * nV1) * (w + 1) := by
    have h1 := Nat.mul_le_mul_left nA0
      (ppd_aw_le (a := 300) (b := 6000) (c := 6000) (w := w) (by decide) le_rfl)
    have h2 := Nat.mul_le_mul_left numPos
      (ppd_aw_le (a := 200) (b := 5500) (c := 5500) (w := w) (by decide) le_rfl)
    have h3 := Nat.mul_le_mul_left nV1 (Nat.mul_le_mul_left (canonPackDeg2 m + 1)
      (ppd_aw_le (a := 300) (b := 6000) (c := 6000) (w := w) (by decide) le_rfl))
    have h4 := ppd_aw_le (a := 300) (b := 4000) (c := 4000) (w := w) (by decide) le_rfl
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4).trans (le_of_eq (by ring))
  have hco := ppd_coarsen_cost_le nV1 nA0 nA2 (canonPackDeg1 m) (canonPackDeg2 m) sOps maxArgs w
  have hs3 : (numPos + 2 * nA0) * (400 * w + 3000) + (200 * w + 2500) ≤
      (2500 + 3000 * (numPos + 2 * nA0)) * (w + 1) := by
    have h1 := Nat.mul_le_mul_left (numPos + 2 * nA0)
      (ppd_aw_le (a := 400) (b := 3000) (c := 3000) (w := w) (by decide) le_rfl)
    have h2 := ppd_aw_le (a := 200) (b := 2500) (c := 2500) (w := w) (by decide) le_rfl
    exact (Nat.add_le_add h1 h2).trans (le_of_eq (by ring))
  have hrf := ppd_refine_cost_le nV1 nA2 (canonPackDeg2 m) (lanePackQ d) (canonPackDeg3 m)
    sOps maxArgs w
  have hs4 : 2 * nA0 * (100 * w + 1000) + (100 * w + 2000) ≤
      (2000 + 2000 * nA0) * (w + 1) := by
    have h1 := Nat.mul_le_mul_left (2 * nA0)
      (ppd_aw_le (a := 100) (b := 1000) (c := 1000) (w := w) (by decide) le_rfl)
    have h2 := ppd_aw_le (a := 100) (b := 2000) (c := 2000) (w := w) (by decide) le_rfl
    exact (Nat.add_le_add h1 h2).trans (le_of_eq (by ring))
  have hfl := ppd_flip_cost_le nV1 nA2 (canonPackDeg3 m) sOps maxArgs w
  let c1 := (15300 + 5000 * lanePackJ d + 5100 * d) + 39094 * d +
    (65932 + 600 * m + 7200 * canonPackDeg1 m + 13200 * canonPackDeg2 m +
      17600 * canonPackDeg3 m + lanePackBigK d * (3900 + 8800 * d) +
      4400 * canonPackDeg2 m * lanePackQ d) * (4 * d)
  let c2 := 22800 + 4000 * maxArgs
  have hsum : runCanonPackPreCost m numPos sumOps maxArgs w ≤
      (40720 + c1 * numPos + c2 * sOps) * (w + 1) := by
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        h0 hpc) hfg) hs1) hmg) hs2) hco) hs3) hrf) hs4) hfl).trans (le_of_eq ?_)
    dsimp only [c1, c2, nA0, nA2, nV1, sOps, d]
    ring
  have hlin : 40720 + c1 * numPos + c2 * sOps ≤
      runCanonPackPreCostConst m maxArgs * (numPos + sumOps + 1) := by
    refine (ppd_lin_P (c0 := 40720) (c1 := c1) (c2 := c2)
      (O := runCanonPackPreOpsConst m)).trans (le_of_eq ?_)
    dsimp only [runCanonPackPreCostConst, c1, c2, d]
    ring
  exact hsum.trans (Nat.mul_le_mul_right (w + 1) hlin)

/-! ### Pure `canonPack` Moves 1-4 size, degree, width, wire, and operation bounds -/

private lemma ppd_list_map_sum_le {α : Type*} (f : α → ℕ) (B : ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ppd_list_map_sum_le f B xs fun y hy => h y (List.mem_cons_of_mem x hy)
    omega

private lemma ppd_ops_words_le {ι : Type*} [Fintype ι] (ps : ι → SymbolicTermProg)
    (A1 S : ℕ) (hA : ∀ i, ∀ op ∈ (ps i).ops, op.argsLen ≤ A1)
    (hS : ∑ i, (ps i).ops.length ≤ S) :
    ∑ i, (7 * (ps i).ops.length + 2 * ((ps i).ops.map (·.argsLen)).sum) ≤ (7 + 2 * A1) * S := by
  calc ∑ i, (7 * (ps i).ops.length + 2 * ((ps i).ops.map (·.argsLen)).sum)
      ≤ ∑ i, (7 + 2 * A1) * (ps i).ops.length := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := ppd_list_map_sum_le (·.argsLen) A1 (ps i).ops (hA i)
        calc 7 * (ps i).ops.length + 2 * ((ps i).ops.map (·.argsLen)).sum
            ≤ 7 * (ps i).ops.length + 2 * ((ps i).ops.length * A1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _
          _ = (7 + 2 * A1) * (ps i).ops.length := by ring
    _ = (7 + 2 * A1) * ∑ i, (ps i).ops.length := (Finset.mul_sum _ _ _).symm
    _ ≤ (7 + 2 * A1) * S := Nat.mul_le_mul_left _ hS

private lemma ppd_fin_sum_le {n B : ℕ} (f : Fin n → ℕ) (hf : ∀ k, f k ≤ B) :
    ∑ k : Fin n, f k ≤ n * B :=
  (Finset.sum_le_sum fun k _ => hf k).trans (by simp [Finset.sum_const, smul_eq_mul])

private lemma ppd_deg_const_ge (m : ℕ) :
    2 ^ m ≤ runCanonPackPreDegConst m ∧
    lanePackBigK (2 ^ m) ≤ runCanonPackPreDegConst m ∧
    canonPackDeg1 m ≤ runCanonPackPreDegConst m ∧
    canonPackDeg2 m ≤ runCanonPackPreDegConst m ∧
    lanePackQ (2 ^ m) ≤ runCanonPackPreDegConst m ∧
    canonPackDeg3 m ≤ runCanonPackPreDegConst m := by
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hQ : 1 ≤ lanePackQ (2 ^ m) := packPre_Q_pos m
  have hK_le_D1 : lanePackBigK (2 ^ m) ≤ canonPackDeg1 m :=
    Nat.le_mul_of_pos_right _ hd
  have hd_le_D2 : 2 ^ m ≤ canonPackDeg2 m := Nat.le_add_right _ _
  have hD1_le_D2 : canonPackDeg1 m ≤ canonPackDeg2 m := Nat.le_add_left _ _
  have hD2_pos : 1 ≤ canonPackDeg2 m := Nat.le_trans hd hd_le_D2
  have hD2_le_D3 : canonPackDeg2 m ≤ canonPackDeg3 m :=
    Nat.le_mul_of_pos_right _ hQ
  have hQ_le_D3 : lanePackQ (2 ^ m) ≤ canonPackDeg3 m :=
    Nat.le_mul_of_pos_left _ hD2_pos
  have hD3_le : canonPackDeg3 m ≤ runCanonPackPreDegConst m := by
    dsimp only [runCanonPackPreDegConst]; omega
  exact ⟨(hd_le_D2.trans hD2_le_D3).trans hD3_le,
    ((hK_le_D1.trans hD1_le_D2).trans hD2_le_D3).trans hD3_le,
    (hD1_le_D2.trans hD2_le_D3).trans hD3_le,
    hD2_le_D3.trans hD3_le, hQ_le_D3.trans hD3_le, hD3_le⟩

private lemma ppd_sizes_le {m nX L'' numPos : ℕ}
    (hV0 : packPreNumV0 m nX L'' ≤ numPos) :
    nX ≤ numPos ∧
    packPreNumNP m nX L'' ≤ numPos ∧
    packPreNumB m nX L'' ≤ numPos ∧
    packPreNumA0 m nX L'' ≤ 2 ^ m * numPos ∧
    packPreNumP m nX L'' ≤ 2 ^ m * numPos ∧
    packPreNumV1 m nX L'' ≤ 4 * 2 ^ m * numPos := by
  have hNP_V0 : packPreNumNP m nX L'' ≤ packPreNumV0 m nX L'' := by
    rw [packPre_numV0_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hB_V0 : packPreNumB m nX L'' ≤ packPreNumV0 m nX L'' := by
    rw [packPre_numB_eq, packPre_numV0_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hA0 : packPreNumA0 m nX L'' ≤ 2 ^ m * numPos := by
    dsimp only [packPreNumA0]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hV0
  have hP_A0 : packPreNumP m nX L'' ≤ packPreNumA0 m nX L'' := by
    dsimp only [packPreNumP]
    rw [packPre_numA0_eq]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (packPre_Q_lt_K m))
  have hNP : packPreNumNP m nX L'' ≤ numPos := hNP_V0.trans hV0
  have hB : packPreNumB m nX L'' ≤ numPos := hB_V0.trans hV0
  have hP : packPreNumP m nX L'' ≤ 2 ^ m * numPos := hP_A0.trans hA0
  have hnp_d : numPos ≤ 2 ^ m * numPos := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)
  have hV1 : packPreNumV1 m nX L'' ≤ 4 * 2 ^ m * numPos := by
    dsimp only [packPreNumV1]
    have : 4 * 2 ^ m * numPos = 4 * (2 ^ m * numPos) := by ring
    omega
  exact ⟨(packPre_nX_le_numNP m nX L'').trans hNP, hNP, hB, hA0, hP, hV1⟩

private lemma ppd_numV1_eq (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') :
    let P := canonPackSetup cf.G hd hL cf.eX
    cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2) =
      packPreNumV1 m cf.nX L'' := by
  change cf.nX * lanePackJ (2 ^ m) * 2 ^ L'' +
    (cf.nX * 2 ^ cf.G.L +
      cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackQ (2 ^ m) * 2) = _
  rw [hd, hL]
  rfl

private lemma ppd_sum_children_eq {G : LaneBaseGraph} (P : LanePackSetup G)
    {numV1 : ℕ} (cV1 : Fin numV1 ≃ P.Phase1Pos) :
    ∑ k : Fin numV1, (canonPack1Children P (cV1 k)).length = Fintype.card G.Pos := by
  rw [Fintype.sum_equiv cV1 _ (fun p => (canonPack1Children P p).length) (fun _ => rfl)]
  have hfib : ∀ p : P.Phase1Pos,
      (canonPack1Children P p).length = ∑ _v : {v : G.Pos // P.phase1Map v = p}, (1 : ℕ) := by
    intro p
    have hc := Fintype.card_congr
      (listMemEquiv (canonPack1Children P p) (canonPack1Children_nodup P p)
        (canonPack1Children_mem P p))
    simpa using hc
  simp_rw [hfib]
  simpa using Fintype.sum_fiberwise P.phase1Map (fun _ : G.Pos => (1 : ℕ))

private lemma ppd_deg_bounds {G : LaneBaseGraph} (P : LanePackSetup G) (b : G.Arc → ℕ) :
    let m := P.m
    let S := packDummy b
    let S0 := laneCanonSlots G b
    let S1 := canonPackS1 P b
    let S2 := canonPackS2 P S
    let S3 := canonPackS3 P S
    (∀ v, S0.outDeg v ≤ 2 ^ m ∧ S0.inDeg v ≤ 2 ^ m) ∧
    (∀ p, S1.outDeg p ≤ canonPackDeg1 m ∧ S1.inDeg p ≤ canonPackDeg1 m) ∧
    (∀ p, (canonPhase2OutList P S S1 p).length ≤ canonPackDeg2 m ∧
      (canonPhase2InList P S S1 p).length ≤ canonPackDeg2 m) ∧
    (∀ p, S2.outDeg p ≤ canonPackDeg2 m ∧ S2.inDeg p ≤ canonPackDeg2 m) ∧
    (∀ p, S3.outDeg p ≤ canonPackDeg3 m ∧ S3.inDeg p ≤ canonPackDeg3 m) := by
  intro m S S0 S1 S2 S3
  have hd0 : ∀ v, S0.outDeg v ≤ 2 ^ m ∧ S0.inDeg v ≤ 2 ^ m := fun _ => ⟨P.hd.le, P.hd.le⟩
  have hd1 : ∀ p, S1.outDeg p ≤ canonPackDeg1 m ∧ S1.inDeg p ≤ canonPackDeg1 m := fun p =>
    ⟨(S0.merge_outDeg_le P.phase1Map (canonPack1Children P) _ _ p).trans
        ((Finset.sum_le_sum fun _ _ => (hd0 _).1).trans (by
          simpa [canonPackDeg1] using
            Nat.mul_le_mul_right (2 ^ m) (canonPack1Children_length_le P p))),
      (S0.merge_inDeg_le P.phase1Map (canonPack1Children P) _ _ p).trans
        ((Finset.sum_le_sum fun _ _ => (hd0 _).2).trans (by
          simpa [canonPackDeg1] using
            Nat.mul_le_mul_right (2 ^ m) (canonPack1Children_length_le P p)))⟩
  have hco : ∀ p, (canonPhase2OutList P S S1 p).length ≤ canonPackDeg2 m ∧
      (canonPhase2InList P S S1 p).length ≤ canonPackDeg2 m := fun p =>
    ⟨(canonPhase2OutList_length_le P S S1 p).trans (P.hd ▸ Nat.add_le_add_left (hd1 p).1 _),
      (canonPhase2InList_length_le P S S1 p).trans (P.hd ▸ Nat.add_le_add_left (hd1 p).2 _)⟩
  have hd2 : ∀ p, S2.outDeg p ≤ canonPackDeg2 m ∧ S2.inDeg p ≤ canonPackDeg2 m := fun p =>
    ⟨S1.coarsen_outDeg_le _ _ _ _ _ _ _ _ _ (fun u => (hco u).1) p,
      S1.coarsen_inDeg_le _ _ _ _ _ _ _ _ _ (fun u => (hco u).2) p⟩
  have hd3 : ∀ p, S3.outDeg p ≤ canonPackDeg3 m ∧ S3.inDeg p ≤ canonPackDeg3 m := fun p =>
    ⟨S2.refine_outDeg_le (P.pieceGroup S) (P.pieceWidth S) (canonPhase3Fine P S)
        (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S) (fun u => (hd2 u).1)
        (canonPhase3Fine_length_le P S) p,
      S2.refine_inDeg_le (P.pieceGroup S) (P.pieceWidth S) (canonPhase3Fine P S)
        (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S) (fun u => (hd2 u).2)
        (canonPhase3Fine_length_le P S) p⟩
  exact ⟨hd0, hd1, hco, hd2, hd3⟩

private lemma ppd_width_bounds {G : LaneBaseGraph} (P : LanePackSetup G) (b : G.Arc → ℕ)
    {maxW : ℕ} (hW : maxWidth b ≤ maxW) :
    let S := packDummy b
    (∀ e, (laneShape G b).b e ≤ maxW) ∧
    (∀ e, (P.phase1 S).shape.b e ≤ maxW) ∧
    (∀ e, (P.phase2 S).b e ≤ lanePackBigK (2 ^ P.m) * maxW) ∧
    (∀ e, P.pieceWidth S e ≤ 2 * maxW + 1) := by
  intro S
  have hb0 : ∀ f, S.b f ≤ maxW := (maxWidth_le_iff b maxW).1 hW
  have hk : 1 ≤ lanePackBigK (2 ^ P.m) := by
    rw [packPre_bigK_eq_pow]; exact Nat.one_le_two_pow
  refine ⟨hb0, fun e => hb0 e.1, fun e => ?_, fun e => ?_⟩
  · rcases e with β | e'
    · exact P.bundle_width_le S hb0 β
    · rw [P.phase2_b_inr S e']
      exact (hb0 e'.1.1).trans (Nat.le_mul_of_pos_left maxW hk)
  · rcases e with ⟨β, q⟩ | e'
    · exact P.pieceDem_zero_le S hb0 (β, q)
    · rw [LanePackSetup.pieceWidth, P.phase2_b_inr]
      exact (hb0 _).trans (by omega)

private lemma ppd_wire_arith (m W H : ℕ) :
    let d := 2 ^ m
    let K := lanePackBigK d
    let D1 := canonPackDeg1 m
    let D2 := canonPackDeg2 m
    let Z := runCanonPackPreWireConst m * (W + H + 1)
    2 * d * W ≤ Z ∧
    K * W ≤ Z ∧
    3 * D1 * W ≤ Z ∧
    2 * D2 * K * W ≤ Z ∧
    (5 * D1 + 6 * D2 * K) * W + K * H ≤ Z := by
  intro d K D1 D2 Z
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hK : 1 ≤ K := by dsimp only [K, d]; rw [packPre_bigK_eq_pow]; exact Nat.one_le_two_pow
  have hd_D1 : d ≤ D1 := Nat.le_mul_of_pos_left d hK
  have hD2 : 1 ≤ D2 := Nat.le_trans hd (Nat.le_add_right _ _)
  have hK_le : K ≤ 6 * D2 * K := by nlinarith
  have hWC : runCanonPackPreWireConst m = 5 * D1 + 6 * D2 * K := rfl
  have htop : (5 * D1 + 6 * D2 * K) * W + K * H ≤ Z := by
    dsimp only [Z]; rw [hWC]; nlinarith
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, htop⟩

private lemma ppd_c14_bounds (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b} {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {numPos sumOps maxArgs maxW maxHid : ℕ}
    (hNumPos : cf.nX * 2 ^ cf.G.L ≤ numPos)
    (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hArgs2 : 2 ≤ maxArgs)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hW : maxWidth b ≤ maxW) (hHid : ∀ v, (C.p v).numHid ≤ maxHid) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cV1 := packPhase1PosEquiv P cf.eX
    let C1 := canonPackC1 P b lib 2 heqLib hLibOK C
    let C2 := canonPackC2 P b lib 2 heqLib hLibOK C
    let C3 := canonPackC3 P b lib 2 heqLib hLibOK C
    let C4 := canonPackC4 P b lib 2 heqLib hLibOK C
    let sOps := sumOps + runCanonPackPreOpsConst m * numPos
    let Z := runCanonPackPreWireConst m * (maxW + maxHid + 1)
    (∀ v, (laneCanonSlots cf.G b).nBits v ≤ Z) ∧
    (∀ p, (canonPackS1 P b).nBits p + (canonPackSt1 P b lib 2 hLibOK).τ p ≤ Z) ∧
    (∀ β : P.Bundle, (P.phase2 S).b (Sum.inl β) ≤ Z) ∧
    (∀ p, (canonPackS2 P S).nBits p ≤ Z) ∧
    (∀ p, (canonPackS3 P S).nBits p ≤ Z) ∧
    (∀ p, (canonPackS4 P S).nBits p ≤ Z) ∧
    (∀ p, (C1.p p).numIn + (C1.p p).numHid ≤ Z) ∧
    (∀ p, (C2.p p).numIn + (C2.p p).numHid ≤ Z) ∧
    (∀ p, (C3.p p).numIn + (C3.p p).numHid ≤ Z) ∧
    (∀ p, (C4.p p).numIn + (C4.p p).numHid ≤ Z) ∧
    (∀ p, ∀ op ∈ (C1.p p).ops, op.argsLen ≤ maxArgs) ∧
    (∀ p, ∀ op ∈ (C2.p p).ops, op.argsLen ≤ maxArgs) ∧
    (∀ p, ∀ op ∈ (C3.p p).ops, op.argsLen ≤ maxArgs) ∧
    (∀ p, ∀ op ∈ (C4.p p).ops, op.argsLen ≤ maxArgs) ∧
    (∑ k, (C1.p (cV1 k)).ops.length ≤ sOps) ∧
    (∑ k, (C2.p (cV1 k)).ops.length ≤ sOps) ∧
    (∑ k, (C3.p (cV1 k)).ops.length ≤ sOps) ∧
    (∑ k, (C4.p (cV1 k)).ops.length ≤ sOps) := by
  intro P S cV1 C1 C2 C3 C4 sOps Z
  let d := 2 ^ m
  let K := lanePackBigK d
  let Q := lanePackQ d
  let D1 := canonPackDeg1 m
  let D2 := canonPackDeg2 m
  let D3 := canonPackDeg3 m
  obtain ⟨hd0, hd1, _, hd2, hd3⟩ := ppd_deg_bounds P b
  obtain ⟨hb0, hb1, hb2, hb3⟩ := ppd_width_bounds P b hW
  obtain ⟨hw0, hwK, hw1, hw2, hwtop⟩ := ppd_wire_arith m maxW maxHid
  have B1 := flatStepBound_merge (laneCanonSlots cf.G b) P.phase1Map (canonPack1Children P)
    (canonPack1Children_nodup P) (canonPack1Children_mem P) lib 2 hLibOK
    (canonPack1Children_length_le P) (fun v => (hd0 v).1) (fun v => (hd0 v).2) hb0
  have B2 := flatStepBound_coarsen (canonPackS1 P S.b) (P.bundleGroup S)
    (P.phase2Src S) (P.phase2Dst S) (P.phase2_src_compat S) (P.phase2_dst_compat S)
    (P.phase2 S).b (canonPhase2OutList P S (canonPackS1 P S.b))
    (canonPhase2OutList_nodup P S _) (canonPhase2OutList_mem P S _)
    (canonPhase2InList P S (canonPackS1 P S.b))
    (canonPhase2InList_nodup P S _) (canonPhase2InList_mem P S _)
    (canonPhase2Fine P S) (canonPhase2Fine_nodup P S) (canonPhase2Fine_mem P S)
    (canonPhase2_hsum P S) lib 2 hLibOK (fun p => (hd1 p).1) (fun p => (hd1 p).2) hb1
  have B3 := flatStepBound_refine (canonPackS2 P S) (P.pieceGroup S) (P.pieceWidth S)
    (canonPhase3Fine P S) (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S)
    (canonPhase3_hsum P S) lib 2 hLibOK (fun p => (hd2 p).1) (fun p => (hd2 p).2)
    (canonPhase3Fine_length_le P S) hb3
  have B4 := @flatStepBound_flip _ (canonPackS3 P S) (P.cdRev S) (P.decCdRev S)
    lib 2 hLibOK D3 D3 (2 * maxW + 1) (fun p => (hd3 p).1) (fun p => (hd3 p).2) hb3
  have hn0 : ∀ v, (laneCanonSlots cf.G b).nBits v ≤ 2 * d * maxW :=
    (laneCanonSlots cf.G b).nBits_le_of (fun v => (hd0 v).1) (fun v => (hd0 v).2) hb0
  have hn1 : ∀ p, (canonPackS1 P b).nBits p ≤ 2 * D1 * maxW :=
    (canonPackS1 P b).nBits_le_of (fun p => (hd1 p).1) (fun p => (hd1 p).2) hb1
  have hn2 : ∀ p, (canonPackS2 P S).nBits p ≤ 2 * D2 * K * maxW := fun p =>
    ((canonPackS2 P S).nBits_le_of (D := D2) (W := K * maxW)
      (fun q => (hd2 q).1) (fun q => (hd2 q).2) hb2 p).trans_eq
      (Nat.mul_assoc (2 * D2) K maxW).symm
  have hn3 : ∀ p, (canonPackS3 P S).nBits p ≤ 2 * D2 * K * maxW := fun p =>
    (canonPackS3_nBits_eq P S p).trans_le (hn2 p)
  have hn4 : ∀ p, (canonPackS4 P S).nBits p ≤ 2 * D2 * K * maxW := fun p =>
    (canonPackS4_nBits_eq P S p).trans_le (hn2 p)
  have hM0 : ∀ v, (C.p v).numIn + (C.p v).numHid ≤ 2 * d * maxW + maxHid := fun v => by
    rw [C.numIn v]; exact Nat.add_le_add (hn0 v) (hHid v)
  have hM1 : ∀ p, (C1.p p).numIn + (C1.p p).numHid ≤ 5 * D1 * maxW + K * maxHid := fun p => by
    have hh : (C1.p p).numHid ≤ K * d * maxW + K * (2 * d * maxW + maxHid) :=
      B1.numHid_le heqLib hLibOK C hM0 p
    rw [C1.numIn p]
    exact (Nat.add_le_add (hn1 p) hh).trans (le_of_eq (by dsimp only [D1, canonPackDeg1]; ring))
  have hM2 : ∀ p, (C2.p p).numIn + (C2.p p).numHid ≤
      (5 * D1 + 2 * D2 * K) * maxW + K * maxHid := fun p => by
    have hh : (C2.p p).numHid ≤ 0 + 1 * (5 * D1 * maxW + K * maxHid) :=
      B2.numHid_le heqLib hLibOK C1 hM1 p
    rw [C2.numIn p]
    exact (Nat.add_le_add (hn2 p) hh).trans (le_of_eq (by ring))
  have hM3 : ∀ p, (C3.p p).numIn + (C3.p p).numHid ≤
      (5 * D1 + 4 * D2 * K) * maxW + K * maxHid := fun p => by
    have hh : (C3.p p).numHid ≤ 0 + 1 * ((5 * D1 + 2 * D2 * K) * maxW + K * maxHid) :=
      B3.numHid_le heqLib hLibOK C2 hM2 p
    rw [C3.numIn p]
    exact (Nat.add_le_add (hn3 p) hh).trans (le_of_eq (by ring))
  have hM4 : ∀ p, (C4.p p).numIn + (C4.p p).numHid ≤
      (5 * D1 + 6 * D2 * K) * maxW + K * maxHid := fun p => by
    have hh : (C4.p p).numHid ≤ 0 + 1 * ((5 * D1 + 4 * D2 * K) * maxW + K * maxHid) :=
      B4.numHid_le heqLib hLibOK C3 hM3 p
    rw [C4.numIn p]
    exact (Nat.add_le_add (hn4 p) hh).trans (le_of_eq (by ring))
  have ha1 : ∀ p, ∀ op ∈ (C1.p p).ops, op.argsLen ≤ maxArgs :=
    B1.argsLen_le heqLib hLibOK C hArgs2 hArgs2 hArgsC
  have ha2 : ∀ p, ∀ op ∈ (C2.p p).ops, op.argsLen ≤ maxArgs :=
    B2.argsLen_le heqLib hLibOK C1 hArgs2 hArgs2 ha1
  have ha3 : ∀ p, ∀ op ∈ (C3.p p).ops, op.argsLen ≤ maxArgs :=
    B3.argsLen_le heqLib hLibOK C2 hArgs2 hArgs2 ha2
  have ha4 : ∀ p, ∀ op ∈ (C4.p p).ops, op.argsLen ≤ maxArgs :=
    B4.argsLen_le heqLib hLibOK C3 hArgs2 hArgs2 ha3
  have hcard0 : Fintype.card cf.G.Pos ≤ numPos := by
    have hc := Fintype.card_congr (canonPosEquiv cf).symm
    rw [Fintype.card_fin] at hc
    exact hc.le.trans hNumPos
  have hV0_le : packPreNumV0 m cf.nX L'' ≤ numPos := by
    dsimp only [packPreNumV0]; rw [← hL]; exact hNumPos
  have hcard1 : Fintype.card P.Phase1Pos ≤ 4 * d * numPos := by
    have hc := Fintype.card_congr cV1.symm
    rw [Fintype.card_fin, ppd_numV1_eq cf hd hL] at hc
    exact hc.le.trans (ppd_sizes_le hV0_le).2.2.2.2.2
  have hstep : ∀ {a c x s t u : ℕ} (y : ℕ), a ≤ c * 0 + x + s → x ≤ y → s ≤ t →
      t + y = u → a ≤ u := fun _ h1 h2 h3 h4 => by omega
  have ho1 : ∑ p : P.Phase1Pos, (C1.p p).ops.length ≤ sumOps + 2 * d * numPos :=
    hstep (2 * d * numPos) (B1.sum_ops_le heqLib hLibOK C)
      ((Nat.mul_le_mul_right (d + d) hcard0).trans (le_of_eq (by ring))) hSumOps rfl
  have ho2 : ∑ p : P.Phase1Pos, (C2.p p).ops.length ≤
      sumOps + (2 * d + 8 * d * D1) * numPos :=
    hstep (8 * d * D1 * numPos) (B2.sum_ops_le heqLib hLibOK C1)
      ((Nat.mul_le_mul_right (D1 + D1) hcard1).trans (le_of_eq (by ring))) ho1 (by ring)
  have ho3 : ∑ p : P.Phase1Pos, (C3.p p).ops.length ≤
      sumOps + (2 * d + 8 * d * D1 + 8 * d * D3) * numPos :=
    hstep (8 * d * D3 * numPos) (B3.sum_ops_le heqLib hLibOK C2)
      ((Nat.mul_le_mul_right ((D2 + D2) * Q) hcard1).trans
        (le_of_eq (by dsimp only [D3, canonPackDeg3, D2, Q]; ring))) ho2 (by ring)
  have ho4 : ∑ p : P.Phase1Pos, (C4.p p).ops.length ≤ sOps :=
    hstep (8 * d * D3 * numPos) (B4.sum_ops_le heqLib hLibOK C3)
      ((Nat.mul_le_mul_right (D3 + D3) hcard1).trans (le_of_eq (by ring))) ho3
      (by dsimp only [sOps, runCanonPackPreOpsConst, d, D1, D3]; ring)
  have hs1_le : sumOps + 2 * d * numPos ≤ sOps :=
    Nat.add_le_add_left (Nat.mul_le_mul_right numPos
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) sumOps
  have hs2_le : sumOps + (2 * d + 8 * d * D1) * numPos ≤ sOps :=
    Nat.add_le_add_left (Nat.mul_le_mul_right numPos (Nat.le_add_right _ _)) sumOps
  have hs3_le : sumOps + (2 * d + 8 * d * D1 + 8 * d * D3) * numPos ≤ sOps :=
    Nat.add_le_add_left (Nat.mul_le_mul_right numPos
      (Nat.add_le_add_left (Nat.mul_le_mul_right D3
        (Nat.mul_le_mul_right d (by decide : 8 ≤ 16))) _)) sumOps
  refine ⟨fun v => (hn0 v).trans hw0,
    fun p => by
      have ht : (canonPackSt1 P b lib 2 hLibOK).τ p ≤ D1 * maxW :=
        (Nat.le_add_right _ _).trans (B1.hid_le p)
      exact (Nat.add_le_add (hn1 p) ht).trans
        ((le_of_eq (by ring : 2 * D1 * maxW + D1 * maxW = 3 * D1 * maxW)).trans hw1),
    fun β => (hb2 (Sum.inl β)).trans hwK,
    fun p => (hn2 p).trans hw2,
    fun p => (hn3 p).trans hw2,
    fun p => (hn4 p).trans hw2,
    fun p => (hM1 p).trans (le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right maxW (Nat.le_add_right _ _)) _) hwtop),
    fun p => (hM2 p).trans (le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right maxW (Nat.add_le_add_left
        (Nat.mul_le_mul_right K (Nat.mul_le_mul_right D2 (by decide : 2 ≤ 6))) _)) _) hwtop),
    fun p => (hM3 p).trans (le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right maxW (Nat.add_le_add_left
        (Nat.mul_le_mul_right K (Nat.mul_le_mul_right D2 (by decide : 4 ≤ 6))) _)) _) hwtop),
    fun p => (hM4 p).trans hwtop,
    ha1, ha2, ha3, ha4,
    (Fintype.sum_equiv cV1 _ (fun p => (C1.p p).ops.length) (fun _ => rfl)).le.trans
      (ho1.trans hs1_le),
    (Fintype.sum_equiv cV1 _ (fun p => (C2.p p).ops.length) (fun _ => rfl)).le.trans
      (ho2.trans hs2_le),
    (Fintype.sum_equiv cV1 _ (fun p => (C3.p p).ops.length) (fun _ => rfl)).le.trans
      (ho3.trans hs3_le),
    (Fintype.sum_equiv cV1 _ (fun p => (C4.p p).ops.length) (fun _ => rfl)).le.trans ho4⟩

/-! ### Stage heap-bound micro-lemmas -/

private lemma ppd_ops_mono_300 {wm : ℕ → ℕ} {opsPtr numV lo1 hi1 hi2 : ℕ}
    {sh : FGShape} {cV : Fin numV ≃ sh.Pos} {S : CanonSlots sh}
    {F : sh.Factors} {lib : List TermCircuit} {C : CanonSymFactors S F lib}
    (hO : OpsArrMem wm opsPtr numV cV C lo1 hi1)
    (h1 : 300 ≤ lo1) (h2 : hi1 ≤ hi2) :
    OpsArrMem wm opsPtr numV cV C 300 hi2 :=
  opsArrMem_mono (sh := sh) cV h1 h2 hO

private lemma ppd_ops_fr_300 {wm wm' : ℕ → ℕ} {opsPtr numV hpIn : ℕ}
    {sh : FGShape} {cV : Fin numV ≃ sh.Pos} {S : CanonSlots sh}
    {F : sh.Factors} {lib : List TermCircuit} {C : CanonSymFactors S F lib}
    (hO : OpsArrMem wm opsPtr numV cV C 300 hpIn)
    (h300 : 300 ≤ opsPtr) (hend : opsPtr + 4 * numV ≤ hpIn)
    (hmem : ∀ x, 300 ≤ x → x < hpIn → wm' x = wm x) :
    OpsArrMem wm' opsPtr numV cV C 300 hpIn :=
  ppd_ops_frame_300 (sh := sh) cV hO h300 hend hmem

private lemma ppd_mg_hp_le {hp1 nA0 nA1 nV1 s1 s2 s3 s4 d D1 np sOps ma : ℕ}
    (hA0 : nA0 ≤ d * np) (hA1 : nA1 ≤ d * np) (hV1 : nV1 ≤ 4 * d * np)
    (hs1 : s1 ≤ nV1 * (2 * D1)) (hs2 : s2 ≤ nV1 * (4 * D1))
    (hs3 : s3 ≤ (3 + 6 * d) * np) (hs4 : s4 ≤ (7 + 2 * ma) * sOps) :
    hp1 + (nA0 + 3 * nA1 + 5 * nV1 + s1) +
      (4 + 5 * nV1 + 3 * nA1 + nV1 + 2 * nA1 + s2) +
      (7 * nV1 + s3) + (4 * nV1 + s4) ≤
      hp1 + (4 + 9 * (d * np) + (22 + 6 * D1) * (4 * d * np) +
        (3 + 6 * d) * np + (7 + 2 * ma) * sOps) := by
  have hv : (22 + 6 * D1) * nV1 ≤ (22 + 6 * D1) * (4 * d * np) :=
    Nat.mul_le_mul_left _ hV1
  have h12 : s1 + s2 ≤ 6 * D1 * nV1 :=
    (Nat.add_le_add hs1 hs2).trans (le_of_eq (by ring))
  have hveq : 22 * nV1 + 6 * D1 * nV1 = (22 + 6 * D1) * nV1 := by ring
  omega

private lemma ppd_co_hp_le {hp1 nV1 nA1 nA2 s1 s4 d D1 np sOps ma : ℕ}
    (hV1 : nV1 ≤ 4 * d * np) (hA1 : nA1 ≤ d * np) (hA2 : nA2 ≤ 2 * d * np)
    (hs1 : s1 ≤ nV1 * (6 * D1 + 3)) (hs4 : s4 ≤ (7 + 2 * ma) * sOps) :
    hp1 + (7 * nV1 + 12 * nA2 + 2 * nA1 + 4) +
      (7 * nV1 + s1) + (4 * nV1 + s4) ≤
      hp1 + (4 + (21 + 6 * D1) * (4 * d * np) + 12 * (2 * d * np) +
        2 * (d * np) + (7 + 2 * ma) * sOps) := by
  have hv : (21 + 6 * D1) * nV1 ≤ (21 + 6 * D1) * (4 * d * np) :=
    Nat.mul_le_mul_left _ hV1
  have hveq : 18 * nV1 + nV1 * (6 * D1 + 3) = (21 + 6 * D1) * nV1 := by ring
  omega

private lemma ppd_rf_hp_le {hp1 nV1 nA3 s1 s2 s3 s4 d D3 np sOps ma : ℕ}
    (hV1 : nV1 ≤ 4 * d * np) (hA3 : nA3 ≤ 2 * d * np)
    (hs1 : s1 ≤ nV1 * (2 * D3)) (hs2 : s2 ≤ nV1 * (4 * D3))
    (hs3 : s3 ≤ nV1 * (3 + 6 * D3)) (hs4 : s4 ≤ (7 + 2 * ma) * sOps) :
    hp1 + (4 * nV1 + s1) +
      (4 + 5 * nV1 + 3 * nA3 + nV1 + 2 * nA3 + s2) +
      (7 * nV1 + s3) + (4 * nV1 + s4) ≤
      hp1 + (4 + (24 + 12 * D3) * (4 * d * np) + 5 * (2 * d * np) +
        (7 + 2 * ma) * sOps) := by
  have hv : (24 + 12 * D3) * nV1 ≤ (24 + 12 * D3) * (4 * d * np) :=
    Nat.mul_le_mul_left _ hV1
  have h123 : s1 + s2 + s3 ≤ (3 + 12 * D3) * nV1 :=
    (Nat.add_le_add (Nat.add_le_add hs1 hs2) hs3).trans (le_of_eq (by ring))
  have hveq : 21 * nV1 + (3 + 12 * D3) * nV1 = (24 + 12 * D3) * nV1 := by ring
  omega

private lemma ppd_fl_hp_le {hp1 nV1 nA3 s1 s4 d D3 np sOps ma : ℕ}
    (hV1 : nV1 ≤ 4 * d * np) (hA3 : nA3 ≤ 2 * d * np)
    (hs1 : s1 ≤ nV1 * (6 * D3 + 3)) (hs4 : s4 ≤ (7 + 2 * ma) * sOps) :
    hp1 + (11 * nV1 + 18 * nA3 + 4) +
      (7 * nV1 + s1) + (4 * nV1 + s4) ≤
      hp1 + (4 + (25 + 6 * D3) * (4 * d * np) + 18 * (2 * d * np) +
        (7 + 2 * ma) * sOps) := by
  have hv : (25 + 6 * D3) * nV1 ≤ (25 + 6 * D3) * (4 * d * np) :=
    Nat.mul_le_mul_left _ hV1
  have hveq : 22 * nV1 + nV1 * (6 * D3 + 3) = (25 + 6 * D3) * nV1 := by ring
  omega

private lemma ppd_deg_add2 {a b D : ℕ} (h : a ≤ D ∧ b ≤ D) : a + b ≤ 2 * D := by omega
private lemma ppd_deg_mul2 {a b D : ℕ} (h : a ≤ D ∧ b ≤ D) : 2 * (a + b) ≤ 4 * D := by omega
private lemma ppd_deg_mul3a {a b D : ℕ} (h : a ≤ D ∧ b ≤ D) :
    3 * (a + b) + 3 ≤ 6 * D + 3 := by omega
private lemma ppd_deg_mul3b {a b D : ℕ} (h : a ≤ D ∧ b ≤ D) :
    3 + 3 * (a + b) ≤ 3 + 6 * D := by omega
private lemma ppd_deg_mul3c {a b D : ℕ} (h : a ≤ D ∧ b ≤ D) : 3 * (a + b) ≤ 6 * D := by omega

private lemma ppd_le_of_3mul {a b : ℕ} (h : 3 * a < b) : a < b := by omega
private lemma ppd_a0_le_a2 (d np : ℕ) : d * np ≤ 2 * d * np := by
  have : 2 * d * np = 2 * (d * np) := by ring
  omega
private lemma ppd_add_le_2a0 {x y d np : ℕ} (hx : x ≤ d * np) (hy : y ≤ d * np) :
    x + y ≤ 2 * d * np := by
  have : 2 * d * np = 2 * (d * np) := by ring
  omega
private lemma ppd_col_le {hp0 nX hpA : ℕ} (h : hp0 + 2 * nX ≤ hpA) :
    hp0 ≤ hpA ∧ hp0 + nX ≤ hpA := by omega

private lemma ppd_st1_hc_le {m nX L'' np w : ℕ} (hV0 : packPreNumV0 m nX L'' ≤ np) :
    packPreSt1HeapSz m nX L'' ≤ 3 * np + 2 * (4 * 2 ^ m * np) ∧
    packPreSt1Cost m nX L'' w ≤
      4 * 2 ^ m * np * (100 * w + 600 * m + 5500) + (200 * w + 3000) := by
  have hV1 := (ppd_sizes_le hV0).2.2.2.2.2
  dsimp only [packPreSt1HeapSz, packPreSt1Cost]
  exact ⟨by omega, Nat.add_le_add_right (Nat.mul_le_mul_right _ hV1) _⟩

private lemma ppd_st2_hc_le {m nX L'' np w : ℕ} (hV0 : packPreNumV0 m nX L'' ≤ np) :
    packPreSt2HeapSz m nX L'' ≤ 4 * (4 * 2 ^ m * np) + 7 * np + 10 * (2 ^ m * np) ∧
    packPreSt2Cost m nX L'' w ≤
      2 ^ m * np * (300 * w + 6000) + np * (200 * w + 5500) +
        4 * 2 ^ m * np * ((canonPackDeg2 m + 1) * (300 * w + 6000)) + (300 * w + 4000) := by
  obtain ⟨_, _, hB, hA0, _, hV1⟩ := ppd_sizes_le hV0
  dsimp only [packPreSt2HeapSz, packPreSt2Cost]
  exact ⟨by omega, by gcongr⟩

private lemma ppd_st3_hc_le {m nX L'' np w : ℕ} (hV0 : packPreNumV0 m nX L'' ≤ np) :
    packPreSt3HeapSz m nX L'' ≤ 2 * np + 10 * (2 ^ m * np) ∧
    packPreSt3Cost m nX L'' w ≤
      (np + 2 * (2 ^ m * np)) * (400 * w + 3000) + (200 * w + 2500) := by
  obtain ⟨_, _, hB, hA0, hP, _⟩ := ppd_sizes_le hV0
  dsimp only [packPreSt3HeapSz, packPreSt3Cost]
  exact ⟨by omega, Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _⟩

private lemma ppd_st4_hc_le {m nX L'' np w : ℕ} (hV0 : packPreNumV0 m nX L'' ≤ np) :
    packPreSt4HeapSz m nX L'' ≤ 2 * (2 ^ m * np) ∧
    packPreSt4Cost m nX L'' w ≤
      2 * (2 ^ m * np) * (100 * w + 1000) + (100 * w + 2000) := by
  obtain ⟨_, _, _, hA0, hP, _⟩ := ppd_sizes_le hV0
  dsimp only [packPreSt4HeapSz, packPreSt4Cost]
  exact ⟨by omega, Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _⟩

/-! ### Stage execution lemmas (Stages 0-4) -/

private lemma ppd_stage0 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'') (hd_pos : 0 < cf.G.d)
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b} {lib : List TermCircuit}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {hpLo hp0 numPos : ℕ} {wm om : ℕ → ℕ}
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hNumPos : cf.nX * 2 ^ cf.G.L ≤ numPos)
    (hd_half : 2 ^ m < 2 ^ (w - 1)) (h2L_half : 2 ^ cf.G.L < 2 ^ (w - 1))
    (hNB0_w : ∀ v, (laneCanonSlots cf.G b).nBits v < 2 ^ w)
    (hEnd : hp0 + ppd_s0Heap m numPos < 2 ^ w)
    (hS : SymGraphMem wm cf b C hpLo) (hHp : wm dvHeap = hp0)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ} (hrem : ppd_s0Cost m numPos w ≤ rem) :
    ∃ wA rA,
      (∀ (tail : MemStmt) (wf : ℕ → ℕ) (rf : ℕ),
        evalMemStmt w R A u Dc tail wA om rA = some (wf, om, rf) →
        evalMemStmt w R A u Dc (.seq (hBuildPackColor m) (.seq hFG_fromSymGraph tail))
          wm om rem = some (wf, om, rf)) ∧
      rem - ppd_s0Cost m numPos w ≤ rA ∧
      (∀ a, wA a < 2 ^ w) ∧
      hp0 + 2 * cf.nX ≤ wA dvHeap ∧
      wA dvHeap ≤ hp0 + ppd_s0Heap m numPos ∧
      wA dvColArrPtr = hp0 ∧ wA dvPhiArrPtr = hp0 + cf.nX ∧
      PackColorMem wA hp0 (hp0 + cf.nX) cf hd hL ∧
      SymGraphGeomMem wA cf b hpLo (wA dvHeap) ∧
      FGMem wA (wA dvCurFg) (laneCanonSlots cf.G b) (canonPosEquiv cf)
        (canonArcEquiv cf hd_pos) 300 (wA dvHeap) ∧
      300 ≤ wA dvCurOpsPtr ∧ wA dvCurOpsPtr + 4 * (cf.nX * 2 ^ cf.G.L) ≤ wA dvHeap ∧
      OpsArrMem wA (wA dvCurOpsPtr) (cf.nX * 2 ^ cf.G.L) (canonPosEquiv cf) C 300 (wA dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ ppd_s0Clobs → (x < hp0 ∨ wA dvHeap ≤ x) → wA x = wm x) := by
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have hnp_eq : cf.G.numPos = cf.nX * 2 ^ cf.G.L := canonCfg_numPos cf
  have hnp_le : cf.G.numPos ≤ numPos := hnp_eq.le.trans hNumPos
  have hnX_le : cf.nX ≤ numPos :=
    (Nat.le_mul_of_pos_right cf.nX (Nat.two_pow_pos cf.G.L)).trans hNumPos
  have hpc_hp : packColorHeapSz cf.nX m ≤ 2 * numPos + lanePackJ (2 ^ m) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 hnX_le) _
  have hfg_hp : fgFromSymGraphHeapSz cf.G.numPos cf.G.d ≤
      4 + 5 * numPos + 7 * (2 ^ m * numPos) := by
    dsimp only [fgFromSymGraphHeapSz]
    rw [hd, Nat.mul_comm cf.G.numPos (2 ^ m)]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hnp_le) 4)
      (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left (2 ^ m) hnp_le))
  have hb0 := ppd_rem_init hrem
  dsimp only [ppd_s0Cost] at hb0
  dsimp only [ppd_s0Heap] at hEnd ⊢
  have hpc_c : packColorCost cf.nX m ≤ packColorCost numPos m := ppd_pc_cost_mono hnX_le
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h1_col, h1_phi, h1_hp, h1_pc, h1_S, hf1⟩ :=
    evalMemStmt_hBuildPackColor_of_symGraphMem (R := R) (A := A) (u := u) (Dc := Dc)
      hw cf hd hL h300
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hpc_hp hp0) (ppd_hp_use hEnd))
      wm om rem hwm hHp hS (Nat.le_trans hpc_c (ppd_rem_use hb0))
  have hb1 := ppd_rem_adv hb0 (ppd_rem_mono hpc_c hr1)
  let hp1 := hp0 + packColorHeapSz cf.nX m
  have h0_2x : hp0 + 2 * cf.nX ≤ hp1 := Nat.add_le_add_left (Nat.le_add_right _ _) hp0
  have h01 : hp0 ≤ hp1 := (ppd_col_le h0_2x).1
  have h1_300 : 300 ≤ hp1 := Nat.le_trans h0_300 h01
  have h1_adv : hp1 + (4 + 5 * numPos + 7 * (2 ^ m * numPos)) ≤
      hp0 + ((2 * numPos + lanePackJ (2 ^ m)) + (4 + 5 * numPos + 7 * (2 ^ m * numPos))) :=
    ppd_hp_adv (Nat.add_le_add_left hpc_hp hp0)
  have h1_fg_le : hp1 + fgFromSymGraphHeapSz cf.G.numPos cf.G.d ≤
      hp0 + ((2 * numPos + lanePackJ (2 ^ m)) + (4 + 5 * numPos + 7 * (2 ^ m * numPos))) :=
    (Nat.add_le_add_left hfg_hp hp1).trans h1_adv
  have hfg_c : fgFromSymGraphCost cf.nX cf.G.numPos cf.G.d w ≤
      fgFromSymGraphCost numPos numPos (2 ^ m) w := by
    rw [hd]; exact ppd_fg_cost_mono hnX_le hnp_le le_rfl
  obtain ⟨w2, r2, ev2, hr2, h2_fg, _, h2_hp, hf2⟩ :=
    evalMemStmt_hFG_fromSymGraph (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf b hd_pos (hd.symm ▸ hd_half) h2L_half h300 (Nat.le_trans hHp0 h01) h1_S
      (Nat.lt_of_le_of_lt h1_fg_le hEnd) hNB0_w hw1_lt h1_hp
      (Nat.le_trans hfg_c (ppd_rem_use1 hb1))
  have hw2_lt := (evalMemStmt_props w R A u Dc hw1 r1 _ w1 om w2 om r2 ev2 hw1_lt).2
  have h12 : hp1 ≤ w2 dvHeap := by rw [h2_hp]; exact Nat.le_add_right _ _
  let ops0 := w1 dvCurOpsPtr
  have hLo_ops0 : hpLo ≤ ops0 :=
    Nat.le_trans h1_S.2.2.2.2.1 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
      h1_S.2.2.2.2.2.1) (Nat.le_trans (Nat.le_add_right _ _) h1_S.2.2.2.2.2.2.1))
  have hops0_300 : 300 ≤ ops0 := Nat.le_trans h300 hLo_ops0
  have hops0_end : ops0 + 4 * (cf.nX * 2 ^ cf.G.L) ≤ hp1 :=
    h1_S.2.2.2.2.2.2.2.1.trans_eq h1_hp
  have hopsArr1 : OpsArrMem w1 ops0 (cf.nX * 2 ^ cf.G.L) (canonPosEquiv cf) C 300 hp1 :=
    ppd_ops_mono_300 (symGraphMem_to_opsArrMem h1_S) (ppd_ge_add hops0_300) h1_hp.le
  have h2_ops : w2 dvCurOpsPtr = ops0 :=
    hf2 _ (by decide) ppd_fg_keep_ops (Or.inl (ppd_lt300 (by decide) h1_300))
  have hopsArr2 : OpsArrMem w2 ops0 (cf.nX * 2 ^ cf.G.L) (canonPosEquiv cf) C 300 (w2 dvHeap) :=
    ppd_ops_mono_300
      (ppd_ops_fr_300 hopsArr1 hops0_300 hops0_end
        fun x hx hlt => hf2 x (ppd_ge32 hx) (ppd_notMem_300_pc ppd_fg_ok hx) (Or.inl hlt))
      le_rfl h12
  have h2_col : w2 dvColArrPtr = hp0 :=
    (hf2 _ (by decide) (ppd_notMem_of_ok_false ppd_fg_ok (by decide))
      (Or.inl (ppd_lt300 (by decide) h1_300))).trans h1_col
  have h2_phi : w2 dvPhiArrPtr = hp0 + cf.nX :=
    (hf2 _ (by decide) (ppd_notMem_of_ok_false ppd_fg_ok (by decide))
      (Or.inl (ppd_lt300 (by decide) h1_300))).trans h1_phi
  have h2_pc := ppd_pc_frame h1_pc h0_300 h0_2x ppd_fg_ok hf2
  have h2_geom : SymGraphGeomMem w2 cf b hpLo (w2 dvHeap) :=
    ppd_geom_mono le_rfl h12
      (ppd_geom_frame (ppd_geom_of_symGraphMem h1_S h1_hp) h300 le_rfl
        (ppd_all_clobOk_of_post ppd_fg_ok) hf2)
  refine ⟨w2, r2,
    fun tail wf rf htail =>
      hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2 htail),
    ppd_rem_adv1 hb1 (ppd_rem_mono hfg_c hr2), hw2_lt,
    Nat.le_trans h0_2x h12, h2_hp.le.trans h1_fg_le,
    h2_col, h2_phi, h2_pc, h2_geom, fgMem_mono h1_300 le_rfl h2_fg,
    h2_ops.symm ▸ hops0_300, h2_ops.symm ▸ Nat.le_trans hops0_end h12,
    h2_ops.symm ▸ hopsArr2, fun x hx hnot hrg => ?_⟩
  obtain ⟨hn1, hn2⟩ := ppd_notMem_s0 hnot
  exact (hf2 x hx hn2 (ppd_rg_widen hrg h01 le_rfl)).trans
    (hf1 x hx hn1 (ppd_rg_widen hrg le_rfl h12))

private lemma ppd_stage1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'') (hd_pos : 0 < cf.G.d)
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b} {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {hpLo colP phiP hpIn numPos sumOps maxArgs : ℕ} {wm om : ℕ → ℕ}
    (h300 : 300 ≤ hpLo) (hIn300 : 300 ≤ hpIn)
    (hColLo : 300 ≤ colP) (hColHi : colP + cf.nX ≤ hpIn)
    (hV0_le : packPreNumV0 m cf.nX L'' ≤ numPos)
    (h2L_w : 2 ^ cf.G.L < 2 ^ w)
    (hDeg_half : runCanonPackPreDegConst m < 2 ^ (w - 1))
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hNP_half : numPos < 2 ^ (w - 1))
    (hV1_half : 4 * 2 ^ m * numPos < 2 ^ (w - 1))
    (h3A2_half : 3 * (2 * 2 ^ m * numPos) < 2 ^ (w - 1))
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgsC1 : ∀ p, ∀ op ∈ ((canonPackC1 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p p).ops, op.argsLen ≤ maxArgs)
    (hOpsC1 : ∑ k, ((canonPackC1 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k)).ops.length ≤
      sumOps + runCanonPackPreOpsConst m * numPos)
    (hNTau_w : ∀ p, (canonPackS1 (canonPackSetup cf.G hd hL cf.eX) b).nBits p +
      (canonPackSt1 (canonPackSetup cf.G hd hL cf.eX) b lib 2 hLibOK).τ p < 2 ^ w)
    (hWires1 : ∀ p,
      ((canonPackC1 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C).p p).numIn +
      ((canonPackC1 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C).p p).numHid < 2 ^ w)
    (hEnd : hpIn + ppd_s1Heap m numPos sumOps maxArgs < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hLm : wm dvCurL = cf.G.L)
    (hCol : wm dvColArrPtr = colP) (hHp : wm dvHeap = hpIn)
    (hPC : PackColorMem wm colP phiP cf hd hL)
    (hFG : FGMem wm (wm dvCurFg) (laneCanonSlots cf.G b) (canonPosEquiv cf)
      (canonArcEquiv cf hd_pos) 300 hpIn)
    (hOps3 : 300 ≤ wm dvCurOpsPtr)
    (hOpsE : wm dvCurOpsPtr + 4 * (cf.nX * 2 ^ cf.G.L) ≤ hpIn)
    (hOpsArr : OpsArrMem wm (wm dvCurOpsPtr) (cf.nX * 2 ^ cf.G.L) (canonPosEquiv cf) C 300 hpIn)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ}
    (hrem : ppd_s1Cost m numPos sumOps maxArgs w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let C1 := canonPackC1 P b lib 2 heqLib hLibOK C
    ∃ wB rB,
      (∀ (tail : MemStmt) (wf : ℕ → ℕ) (rf : ℕ),
        evalMemStmt w R A u Dc tail wB om rB = some (wf, om, rf) →
        evalMemStmt w R A u Dc
          (.seq (hBuildPackSt1Params m)
            (.seq (hAssign dvWorkD (eC (min hpLo 300))) (.seq hBuildMerge tail)))
          wm om rem = some (wf, om, rf)) ∧
      rem - ppd_s1Cost m numPos sumOps maxArgs w ≤ rB ∧
      (∀ a, wB a < 2 ^ w) ∧
      hpIn ≤ wB dvHeap ∧ wB dvHeap ≤ hpIn + ppd_s1Heap m numPos sumOps maxArgs ∧
      FGMem wB (wB dvCurFg) (canonPackS1 P b) cV1 cA1 300 (wB dvHeap) ∧
      300 ≤ wB dvCurOpsPtr ∧ wB dvCurOpsPtr + 4 * numV1 ≤ wB dvHeap ∧
      OpsArrMem wB (wB dvCurOpsPtr) numV1 cV1 C1 300 (wB dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ ppd_s1Clobs → (x < hpIn ∨ wB dvHeap ≤ x) → wB x = wm x) := by
  intro P cV1 cA1 numV1 C1
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  let cV0 := canonPosEquiv cf
  let cA0 := canonArcEquiv cf hd_pos
  let numV0 := cf.nX * 2 ^ cf.G.L
  let numA0 := numV0 * cf.G.d
  let oldFg := wm dvCurFg
  let ops0 := wm dvCurOpsPtr
  let sOps := sumOps + runCanonPackPreOpsConst m * numPos
  obtain ⟨_, _, _, hA0_le, _, hV1_le⟩ := ppd_sizes_le hV0_le
  have hnumV0_le : numV0 ≤ numPos := by
    change cf.nX * 2 ^ cf.G.L ≤ numPos; rw [hL]; exact hV0_le
  have hnumA0_eq : numA0 = packPreNumA0 m cf.nX L'' := by
    dsimp only [numA0, numV0, packPreNumA0, packPreNumV0]; rw [hd, hL]
  have hnumA0_le : numA0 ≤ 2 ^ m * numPos := hnumA0_eq.le.trans hA0_le
  have hnumV1_le : numV1 ≤ 4 * 2 ^ m * numPos := (ppd_numV1_eq cf hd hL).le.trans hV1_le
  have hnumA1_eq := packPre_mergeExtArcList_length cf P b hd_pos
  obtain ⟨hp1_bd, hc1_bd⟩ := ppd_st1_hc_le (w := w) hV0_le
  obtain ⟨hd_ge, hK_ge, hD1_ge, _, _, _⟩ := ppd_deg_const_ge m
  obtain ⟨hd0, hd1, _, _, _⟩ := ppd_deg_bounds P b
  have hb0 := ppd_rem_init hrem
  dsimp only [ppd_s1Cost] at hb0
  dsimp only [ppd_s1Heap] at hEnd ⊢
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h1_lo, h1_hi, _, h1_p2, h1_wa, h1_wb,
      h1_pi3, h1_pie, h1_ch3, h1_che, h1_pi, h1_ch, hf1⟩ :=
    evalMemStmt_hBuildPackSt1Params (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL h2L_w le_rfl hIn300 hColLo hColHi hPC
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hp1_bd hpIn) (ppd_hp_use hEnd))
      hNX hLm hCol hHp hwm (Nat.le_trans hc1_bd (ppd_rem_use hb0))
  have hb1 := ppd_rem_adv hb0 (ppd_rem_mono hc1_bd hr1)
  let hp1 := w1 dvHeap
  let piPtr := hpIn
  let chHdrPtr := hpIn + numV0
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    ppd_assign_wd300 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw h300 hw1_lt (ppd_rem_use hb1)
  have hb2 := ppd_rem_adv hb1 hr2
  have h2_hi : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx => hf2 x (ppd_ge32 hx) (ppd_ne_wd hx)
  have h2_in : ∀ x, 300 ≤ x → x < hpIn → w2 x = wm x := fun x hx hlt =>
    (h2_hi x hx).trans (hf1 x (ppd_ge32 hx) (ppd_notMem_300_pc ppd_p1_ok hx) (Or.inl hlt))
  have h2_fgm := fgMem_frame hFG h2_in
  have h2_opsArr := ppd_ops_fr_300 hOpsArr hOps3 hOpsE h2_in
  have h2_pi : ∀ vIdx : Fin numV0,
      w2 (piPtr + vIdx.val) = (cV1.symm (P.phase1Map (cV0 vIdx))).val := fun vIdx =>
    (h2_hi _ (ppd_ge_add h1_pi3)).trans (h1_pi vIdx)
  have h2_ch : ∀ wIdx : Fin numV1, let ch := canonPack1Children P (cV1 wIdx)
      let chP := w2 (chHdrPtr + 2 * wIdx.val)
      w2 (chHdrPtr + 2 * wIdx.val + 1) = ch.length ∧
      (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ hp1) ∧
      ∀ i : Fin ch.length, w2 (chP + i.val) = (cV0.symm (ch[i.val]'i.isLt).1).val := fun wIdx => by
    obtain ⟨hl, hrg, hi⟩ := h1_ch wIdx
    dsimp only
    rw [h2_hi _ (ppd_ge_add h1_ch3), h2_hi _ (ppd_ge_add2 h1_ch3)]
    exact ⟨hl, hrg, fun i =>
      (h2_hi _ (ppd_ge_add (hrg (Nat.zero_lt_of_lt i.isLt)).1)).trans (hi i)⟩
  have hsumCh : ∑ k : Fin numV1, (canonPack1Children P (cV1 k)).length ≤ numPos := by
    rw [ppd_sum_children_eq P cV1]
    have hc := Fintype.card_congr cV0.symm
    rw [Fintype.card_fin] at hc
    exact hc.le.trans hnumV0_le
  have hs1 := ppd_fin_sum_le
    (fun k : Fin numV1 => (canonPackS1 P b).outDeg (cV1 k) + (canonPackS1 P b).inDeg (cV1 k))
    (fun k => ppd_deg_add2 (hd1 (cV1 k)))
  have hs2 := ppd_fin_sum_le
    (fun k : Fin numV1 =>
      2 * ((canonPackS1 P b).outDeg (cV1 k) + (canonPackS1 P b).inDeg (cV1 k)))
    (fun k => ppd_deg_mul2 (hd1 (cV1 k)))
  have hs3 : ∑ k : Fin numV1,
      (3 * (canonPack1Children P (cV1 k)).length +
        ∑ i : Fin (canonPack1Children P (cV1 k)).length,
          3 * ((laneCanonSlots cf.G b).outDeg ((canonPack1Children P (cV1 k))[i.val]'i.isLt).1 +
            (laneCanonSlots cf.G b).inDeg ((canonPack1Children P (cV1 k))[i.val]'i.isLt).1)) ≤
      (3 + 6 * 2 ^ m) * numPos := by
    calc _ ≤ ∑ k : Fin numV1, (3 + 6 * 2 ^ m) * (canonPack1Children P (cV1 k)).length := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hi := ppd_fin_sum_le _ (fun i : Fin (canonPack1Children P (cV1 k)).length =>
            ppd_deg_mul3c (D := 2 ^ m) (hd0 ((canonPack1Children P (cV1 k))[i.val]'i.isLt).1))
          exact (Nat.add_le_add_left hi _).trans (le_of_eq (by ring))
      _ = (3 + 6 * 2 ^ m) * ∑ k : Fin numV1, (canonPack1Children P (cV1 k)).length :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 + 6 * 2 ^ m) * numPos := Nat.mul_le_mul_left _ hsumCh
  have hs4 := ppd_ops_words_le (fun k : Fin numV1 => C1.p (cV1 k)) maxArgs sOps
    (fun k => hArgsC1 (cV1 k)) hOpsC1
  have hmg_hp := ppd_mg_hp_le (hp1 := hp1) hnumA0_le (hnumA1_eq.le.trans hnumA0_le) hnumV1_le
    hs1 hs2 hs3 hs4
  have h1_adv := ppd_hp_adv (b := 4 + 9 * (2 ^ m * numPos) +
      (22 + 6 * canonPackDeg1 m) * (4 * 2 ^ m * numPos) +
      (3 + 6 * 2 ^ m) * numPos + (7 + 2 * maxArgs) * sOps)
    (h1_hi.trans (Nat.add_le_add_left hp1_bd hpIn))
  have h3A0_half : 3 * numA0 < 2 ^ (w - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 (hnumA0_le.trans (ppd_a0_le_a2 _ _))) h3A2_half
  have hmg_c := ppd_merge_cost_mono (K := lanePackBigK (2 ^ m)) (d := 2 ^ m)
    (D1 := canonPackDeg1 m) (ma1 := maxArgs) (ma2 := maxArgs) (w1 := w) (w2 := w)
    hnumA0_le (hnumA1_eq.le.trans hnumA0_le) hnumV1_le hsumCh hOpsC1 le_rfl le_rfl
  obtain ⟨w3, r3, ev3, hr3, h3_fgm, h3_ops3, h3_opse, h3_opsArr, h3_lo, h3_hi, _, hf3⟩ :=
    evalMemStmt_hBuildMerge (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw (laneCanonSlots cf.G b) P.phase1Map (canonPack1Children P)
      (canonPack1Children_nodup P) (canonPack1Children_mem P) heqLib hLibOK C cV0 cA0 cV1
      hw2_lt oldFg ops0 piPtr chHdrPtr 300 hpIn hp1
      (lanePackBigK (2 ^ m)) (2 ^ m) (canonPackDeg1 m) maxArgs
      hArgsC hArgs_half le_rfl hIn300 h1_lo hOps3 hOpsE
      (fun _ => h1_pi3) h1_pie (fun _ => h1_ch3) h1_che
      h2_fgm h2_opsArr h2_pi h2_ch
      (canonPack1Children_length_le P) hd0 hd1
      (Nat.lt_of_le_of_lt hK_ge hDeg_half)
      (Nat.lt_of_le_of_lt hd_ge hDeg_half)
      (Nat.lt_of_le_of_lt hD1_ge hDeg_half)
      (Nat.lt_of_le_of_lt hnumV0_le hNP_half)
      (ppd_le_of_3mul h3A0_half)
      (Nat.lt_of_le_of_lt hnumV1_le hV1_half)
      (lt_of_eq_of_lt (congrArg (3 * ·) hnumA1_eq) h3A0_half)
      hNTau_w hWires1 (Nat.lt_of_le_of_lt (hmg_hp.trans h1_adv) hEnd)
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) ppd_p1_keep.1 (Or.inl (ppd_lt300 (by decide) hIn300))))
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) ppd_p1_keep.2 (Or.inl (ppd_lt300 (by decide) hIn300))))
      ((hf2 _ (by decide) (by decide)).trans h1_p2)
      ((hf2 _ (by decide) (by decide)).trans h1_wa)
      ((hf2 _ (by decide) (by decide)).trans h1_wb)
      h2_wd
      (hf2 _ (by decide) (by decide))
      (Nat.le_trans hmg_c (ppd_rem_use1 hb2))
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  refine ⟨w3, r3,
    fun tail wf rf htail =>
      hMemStmt_seq_eq hw1 hwm ev1
        (hMemStmt_seq_eq hw1 hw1_lt ev2 (hMemStmt_seq_eq hw1 hw2_lt ev3 htail)),
    ppd_rem_adv1 hb2 (ppd_rem_mono hmg_c hr3), hw3_lt,
    Nat.le_trans h1_lo h3_lo, (h3_hi.trans hmg_hp).trans h1_adv,
    h3_fgm, h3_ops3, h3_opse,
    ppd_ops_mono_300 h3_opsArr (ppd_ge_add h3_ops3) le_rfl,
    fun x hx hnot hrg => ?_⟩
  obtain ⟨hn1, hn2, hn3⟩ := ppd_notMem_tri hnot
  exact (hf3 x hx hn3 (ppd_rg_widen hrg h1_lo le_rfl)).trans
    ((hf2 x hx hn2).trans (hf1 x hx hn1 (ppd_rg_widen hrg le_rfl h3_lo)))

private lemma ppd_stage2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'') (hd_pos : 0 < cf.G.d)
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b} {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {hpLo hpIn numPos sumOps maxArgs : ℕ} {wm om : ℕ → ℕ}
    (h300 : 300 ≤ hpLo) (hIn300 : 300 ≤ hpIn)
    (hV0_le : packPreNumV0 m cf.nX L'' ≤ numPos)
    (h2L_w : 2 ^ cf.G.L < 2 ^ w)
    (hDeg_half : runCanonPackPreDegConst m < 2 ^ (w - 1))
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hV1_half : 4 * 2 ^ m * numPos < 2 ^ (w - 1))
    (h3A2_half : 3 * (2 * 2 ^ m * numPos) < 2 ^ (w - 1))
    (hB2_w : ∀ β : (canonPackSetup cf.G hd hL cf.eX).Bundle,
      ((canonPackSetup cf.G hd hL cf.eX).phase2 (packDummy b)).b (Sum.inl β) < 2 ^ w)
    (hNB2_w : ∀ p, (canonPackS2 (canonPackSetup cf.G hd hL cf.eX) (packDummy b)).nBits p < 2 ^ w)
    (hArgsC1 : ∀ p, ∀ op ∈ ((canonPackC1 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p p).ops, op.argsLen ≤ maxArgs)
    (hArgsC2 : ∀ p, ∀ op ∈ ((canonPackC2 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p p).ops, op.argsLen ≤ maxArgs)
    (hOpsC2 : ∑ k, ((canonPackC2 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k)).ops.length ≤
      sumOps + runCanonPackPreOpsConst m * numPos)
    (hWires2 : ∀ p,
      ((canonPackC2 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C).p p).numIn +
      ((canonPackC2 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C).p p).numHid < 2 ^ w)
    (hEnd : hpIn + ppd_s2Heap m numPos sumOps maxArgs < 2 ^ w)
    (hHp : wm dvHeap = hpIn)
    (hGeom : SymGraphGeomMem wm cf b 300 hpIn)
    (hFG : FGMem wm (wm dvCurFg) (canonPackS1 (canonPackSetup cf.G hd hL cf.eX) b)
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
        (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
        (canonPackSetup cf.G hd hL cf.eX).phase1Map) 300 hpIn)
    (hOps3 : 300 ≤ wm dvCurOpsPtr)
    (hOpsE : wm dvCurOpsPtr + 4 * (cf.nX * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' +
      (cf.nX * 2 ^ cf.G.L + cf.nX * cf.G.d *
        lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' *
        lanePackQ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) * 2)) ≤ hpIn)
    (hOpsArr : OpsArrMem wm (wm dvCurOpsPtr) _
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (canonPackC1 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C) 300 hpIn)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ}
    (hrem : ppd_s2Cost m numPos sumOps maxArgs w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
    let cA2 := packPhase2ArcEquiv P S cf.eX cA1
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let C2 := canonPackC2 P b lib 2 heqLib hLibOK C
    ∃ wC rC,
      (∀ (tail : MemStmt) (wf : ℕ → ℕ) (rf : ℕ),
        evalMemStmt w R A u Dc tail wC om rC = some (wf, om, rf) →
        evalMemStmt w R A u Dc
          (.seq (hBuildPackSt2Params m)
            (.seq (hAssign dvWorkD (eC (min hpLo 300))) (.seq hBuildCoarsen tail)))
          wm om rem = some (wf, om, rf)) ∧
      rem - ppd_s2Cost m numPos sumOps maxArgs w ≤ rC ∧
      (∀ a, wC a < 2 ^ w) ∧
      hpIn ≤ wC dvHeap ∧ wC dvHeap ≤ hpIn + ppd_s2Heap m numPos sumOps maxArgs ∧
      FGMem wC (wC dvCurFg) (canonPackS2 P S) cV1 cA2 300 (wC dvHeap) ∧
      300 ≤ wC dvCurOpsPtr ∧ wC dvCurOpsPtr + 4 * numV1 ≤ wC dvHeap ∧
      OpsArrMem wC (wC dvCurOpsPtr) numV1 cV1 C2 300 (wC dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ ppd_s2Clobs → (x < hpIn ∨ wC dvHeap ≤ x) → wC x = wm x) := by
  intro P S cV1 cA1 cA2 numV1 C2
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  let S1 := canonPackS1 P S.b
  let C1 := canonPackC1 P b lib 2 heqLib hLibOK C
  let oldFg := wm dvCurFg
  let ops0 := wm dvCurOpsPtr
  let sOps := sumOps + runCanonPackPreOpsConst m * numPos
  let numC := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' + (packNonTTList P S cA1).length
  obtain ⟨_, _, hB_le, hA0_le, _, hV1_le⟩ := ppd_sizes_le hV0_le
  have hnumV1_le : numV1 ≤ 4 * 2 ^ m * numPos := (ppd_numV1_eq cf hd hL).le.trans hV1_le
  have hnumA1_le : (mergeExtArcList
      (fun e => (cV1.symm (P.phase1Map ((laneShape cf.G b).src
        (canonArcEquiv cf hd_pos e)))).val)
      (fun e => (cV1.symm (P.phase1Map ((laneShape cf.G b).dst
        (canonArcEquiv cf hd_pos e)))).val)
      (cf.nX * 2 ^ cf.G.L * cf.G.d)).length ≤ 2 ^ m * numPos := by
    refine (packPre_mergeExtArcList_length cf P b hd_pos).le.trans ?_
    rw [hd, hL]
    exact hA0_le
  have hnumC_le : numC ≤ 2 * 2 ^ m * numPos := by
    have hB_eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' = packPreNumB m cf.nX L'' := by
      change cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ L'' = _; rw [hd]; rfl
    have hB' : packPreNumB m cf.nX L'' ≤ 2 ^ m * numPos :=
      hB_le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m))
    exact ppd_add_le_2a0 (hB_eq.le.trans hB')
      ((packNonTTList_length_le P S cA1).trans hnumA1_le)
  obtain ⟨hp2_bd, hc2_bd⟩ := ppd_st2_hc_le (w := w) hV0_le
  obtain ⟨_, _, hD1_ge, hD2_ge, _, _⟩ := ppd_deg_const_ge m
  obtain ⟨_, hd1, hco, _, _⟩ := ppd_deg_bounds P b
  have hb0 := ppd_rem_init hrem
  dsimp only [ppd_s2Cost] at hb0
  dsimp only [ppd_s2Heap] at hEnd ⊢
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h1_lo, h1_hi, h1_p2, h1_wa, h1_wb, h1_wc, h1_td,
      h1_co3, h1_coe, h1_ci3, h1_cie, h1_cf3, h1_cfe, h1_cout, h1_cin, h1_cinfo, hf1⟩ :=
    evalMemStmt_hBuildPackSt2Params (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL hd_pos b h2L_w le_rfl hIn300 hGeom hFG hB2_w
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hp2_bd hpIn) (ppd_hp_use hEnd))
      rfl hHp hwm (Nat.le_trans hc2_bd (ppd_rem_use hb0))
  have hb1 := ppd_rem_adv hb0 (ppd_rem_mono hc2_bd hr1)
  let hp1 := w1 dvHeap
  let cOutP := hpIn + 2 * packPreNumA0 m cf.nX L''
  let cInP := cOutP + 2 * packPreNumV1 m cf.nX L''
  let cInfoP := cInP + 2 * packPreNumV1 m cf.nX L'' + packPreNumA0 m cf.nX L''
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    ppd_assign_wd300 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw h300 hw1_lt (ppd_rem_use hb1)
  have hb2 := ppd_rem_adv hb1 hr2
  have h2_hi : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx => hf2 x (ppd_ge32 hx) (ppd_ne_wd hx)
  have h2_in : ∀ x, 300 ≤ x → x < hpIn → w2 x = wm x := fun x hx hlt =>
    (h2_hi x hx).trans (hf1 x (ppd_ge32 hx) (ppd_notMem_300_pc ppd_p2_ok hx) (Or.inl hlt))
  have h2_fgm := fgMem_frame hFG h2_in
  have h2_opsArr := ppd_ops_fr_300 hOpsArr hOps3 hOpsE h2_in
  have hs1 := ppd_fin_sum_le
    (fun k : Fin numV1 => 3 * (S1.outDeg (cV1 k) + S1.inDeg (cV1 k)) + 3)
    (fun k => ppd_deg_mul3a (hd1 (cV1 k)))
  have hs4 := ppd_ops_words_le (fun k : Fin numV1 => C2.p (cV1 k)) maxArgs sOps
    (fun k => hArgsC2 (cV1 k)) hOpsC2
  have hco_hp := ppd_co_hp_le (hp1 := hp1) hnumV1_le hnumA1_le hnumC_le hs1 hs4
  have h1_adv := ppd_hp_adv (b := 4 + (21 + 6 * canonPackDeg1 m) * (4 * 2 ^ m * numPos) +
      12 * (2 * 2 ^ m * numPos) + 2 * (2 ^ m * numPos) + (7 + 2 * maxArgs) * sOps)
    (h1_hi.trans (Nat.add_le_add_left hp2_bd hpIn))
  have hco_c := ppd_coarsen_cost_mono (D1 := canonPackDeg1 m) (D2 := canonPackDeg2 m)
    (ma1 := maxArgs) (ma2 := maxArgs) (w1 := w) (w2 := w)
    hnumV1_le hnumA1_le hnumC_le hOpsC2 le_rfl le_rfl
  obtain ⟨w3, r3, ev3, hr3, h3_fgm, h3_ops3, h3_opse, h3_opsArr, h3_lo, h3_hi, hf3⟩ :=
    evalMemStmt_hBuildCoarsen (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S1 (P.bundleGroup S) (P.phase2Src S) (P.phase2Dst S)
      (P.phase2_src_compat S) (P.phase2_dst_compat S) (P.phase2 S).b
      (canonPhase2OutList P S S1) (canonPhase2OutList_nodup P S S1) (canonPhase2OutList_mem P S S1)
      (canonPhase2InList P S S1) (canonPhase2InList_nodup P S S1) (canonPhase2InList_mem P S S1)
      (canonPhase2Fine P S) (canonPhase2Fine_nodup P S) (canonPhase2Fine_mem P S)
      (canonPhase2_hsum P S) heqLib hLibOK C1 cV1 cA1 cA2
      hw2_lt oldFg ops0 cOutP cInP cInfoP 300 hpIn hp1
      (canonPackDeg1 m) (canonPackDeg2 m) maxArgs
      (fun k => w1 (cOutP + 2 * k.val)) (fun k => w1 (cInP + 2 * k.val))
      (fun c => w1 (cInfoP + 5 * c.val + 3))
      hArgsC1 hArgs_half le_rfl hIn300 h1_lo hOps3 hOpsE
      h1_co3 h1_coe h1_ci3 h1_cie (fun _ => h1_cf3) h1_cfe
      h2_fgm h2_opsArr
      (fun k => ⟨h2_hi _ (ppd_ge_add h1_co3),
        (h2_hi _ (ppd_ge_add2 h1_co3)).trans (h1_cout k).1⟩)
      (fun k hpos =>
        let ⟨a, b', c'⟩ := (h1_cout k).2 hpos
        ⟨a, b', fun j => (h2_hi _ (ppd_ge_add a)).trans (c' j)⟩)
      (fun k => ⟨h2_hi _ (ppd_ge_add h1_ci3),
        (h2_hi _ (ppd_ge_add2 h1_ci3)).trans (h1_cin k).1⟩)
      (fun k hpos =>
        let ⟨a, b', c'⟩ := (h1_cin k).2 hpos
        ⟨a, b', fun j => (h2_hi _ (ppd_ge_add a)).trans (c' j)⟩)
      (fun c =>
        let ⟨a0, a1, a2, a4, _⟩ := h1_cinfo c
        ⟨(h2_hi _ (ppd_ge_add h1_cf3)).trans a0,
          (h2_hi _ (ppd_ge_add2 h1_cf3)).trans a1,
          (h2_hi _ (ppd_ge_add2 h1_cf3)).trans a2,
          h2_hi _ (ppd_ge_add2 h1_cf3),
          (h2_hi _ (ppd_ge_add2 h1_cf3)).trans a4⟩)
      (fun c hpos =>
        let ⟨a, b', c'⟩ := (h1_cinfo c).2.2.2.2 hpos
        ⟨a, b', fun k => (h2_hi _ (ppd_ge_add a)).trans (c' k)⟩)
      hd1 hco
      (Nat.lt_of_le_of_lt hD1_ge hDeg_half)
      (Nat.lt_of_le_of_lt hD2_ge hDeg_half)
      (Nat.lt_of_le_of_lt hnumV1_le hV1_half)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 (hnumA1_le.trans (ppd_a0_le_a2 _ _))) h3A2_half)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hnumC_le) h3A2_half)
      (fun k => hNB2_w (cV1 k)) hWires2
      (Nat.lt_of_le_of_lt (hco_hp.trans h1_adv) hEnd)
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) ppd_p2_keep.1 (Or.inl (ppd_lt300 (by decide) hIn300))))
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) ppd_p2_keep.2 (Or.inl (ppd_lt300 (by decide) hIn300))))
      ((hf2 _ (by decide) (by decide)).trans h1_p2)
      ((hf2 _ (by decide) (by decide)).trans h1_wa)
      ((hf2 _ (by decide) (by decide)).trans h1_wb)
      ((hf2 _ (by decide) (by decide)).trans h1_wc)
      ((hf2 _ (by decide) (by decide)).trans h1_td)
      h2_wd
      (hf2 _ (by decide) (by decide))
      (Nat.le_trans hco_c (ppd_rem_use1 hb2))
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  refine ⟨w3, r3,
    fun tail wf rf htail =>
      hMemStmt_seq_eq hw1 hwm ev1
        (hMemStmt_seq_eq hw1 hw1_lt ev2 (hMemStmt_seq_eq hw1 hw2_lt ev3 htail)),
    ppd_rem_adv1 hb2 (ppd_rem_mono hco_c hr3), hw3_lt,
    Nat.le_trans h1_lo h3_lo, (h3_hi.trans hco_hp).trans h1_adv,
    h3_fgm, h3_ops3, h3_opse,
    ppd_ops_mono_300 h3_opsArr (ppd_ge_add h3_ops3) le_rfl,
    fun x hx hnot hrg => ?_⟩
  obtain ⟨hn1, hn2, hn3⟩ := ppd_notMem_tri hnot
  exact (hf3 x hx hn3 (ppd_rg_widen hrg h1_lo le_rfl)).trans
    ((hf2 x hx hn2).trans (hf1 x hx hn1 (ppd_rg_widen hrg le_rfl h3_lo)))

private lemma ppd_stage3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {numA1 : ℕ}
    (cA1 : Fin numA1 ≃ ((canonPackSetup cf.G hd hL cf.eX).phase1 (packDummy b)).Arc)
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {hpLo hpIn numPos sumOps maxArgs : ℕ} {wm om : ℕ → ℕ}
    (h300 : 300 ≤ hpLo) (hIn300 : 300 ≤ hpIn)
    (hV0_le : packPreNumV0 m cf.nX L'' ≤ numPos)
    (hnumA1_le : numA1 ≤ 2 ^ m * numPos)
    (h2L_w : 2 ^ cf.G.L < 2 ^ w)
    (hDeg_half : runCanonPackPreDegConst m < 2 ^ (w - 1))
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hV1_half : 4 * 2 ^ m * numPos < 2 ^ (w - 1))
    (h3A2_half : 3 * (2 * 2 ^ m * numPos) < 2 ^ (w - 1))
    (hNB3_w : ∀ p, (canonPackS3 (canonPackSetup cf.G hd hL cf.eX) (packDummy b)).nBits p < 2 ^ w)
    (hArgsC2 : ∀ p, ∀ op ∈ ((canonPackC2 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p p).ops, op.argsLen ≤ maxArgs)
    (hArgsC3 : ∀ p, ∀ op ∈ ((canonPackC3 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p p).ops, op.argsLen ≤ maxArgs)
    (hOpsC3 : ∑ k, ((canonPackC3 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k)).ops.length ≤
      sumOps + runCanonPackPreOpsConst m * numPos)
    (hWires3 : ∀ p,
      ((canonPackC3 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C).p p).numIn +
      ((canonPackC3 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C).p p).numHid < 2 ^ w)
    (hEnd : hpIn + ppd_s3Heap m numPos sumOps maxArgs < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hLm : wm dvCurL = cf.G.L) (hHp : wm dvHeap = hpIn)
    (hFG : FGMem wm (wm dvCurFg) (canonPackS2 (canonPackSetup cf.G hd hL cf.eX) (packDummy b))
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (packPhase2ArcEquiv (canonPackSetup cf.G hd hL cf.eX) (packDummy b) cf.eX cA1) 300 hpIn)
    (hOps3 : 300 ≤ wm dvCurOpsPtr)
    (hOpsE : wm dvCurOpsPtr + 4 * (cf.nX * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' +
      (cf.nX * 2 ^ cf.G.L + cf.nX * cf.G.d *
        lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' *
        lanePackQ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) * 2)) ≤ hpIn)
    (hOpsArr : OpsArrMem wm (wm dvCurOpsPtr) _
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (canonPackC2 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C) 300 hpIn)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ}
    (hrem : ppd_s3Cost m numPos sumOps maxArgs w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let C3 := canonPackC3 P b lib 2 heqLib hLibOK C
    ∃ wD rD,
      (∀ (tail : MemStmt) (wf : ℕ → ℕ) (rf : ℕ),
        evalMemStmt w R A u Dc tail wD om rD = some (wf, om, rf) →
        evalMemStmt w R A u Dc
          (.seq (hBuildPackSt3Params m)
            (.seq (hAssign dvWorkD (eC (min hpLo 300))) (.seq hBuildRefine tail)))
          wm om rem = some (wf, om, rf)) ∧
      rem - ppd_s3Cost m numPos sumOps maxArgs w ≤ rD ∧
      (∀ a, wD a < 2 ^ w) ∧
      hpIn ≤ wD dvHeap ∧ wD dvHeap ≤ hpIn + ppd_s3Heap m numPos sumOps maxArgs ∧
      FGMem wD (wD dvCurFg) (canonPackS3 P S) cV1 cA3 300 (wD dvHeap) ∧
      300 ≤ wD dvCurOpsPtr ∧ wD dvCurOpsPtr + 4 * numV1 ≤ wD dvHeap ∧
      OpsArrMem wD (wD dvCurOpsPtr) numV1 cV1 C3 300 (wD dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ ppd_s3Clobs → (x < hpIn ∨ wD dvHeap ≤ x) → wD x = wm x) := by
  intro P S cV1 cA3 numV1 C3
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  let cA2 := packPhase2ArcEquiv P S cf.eX cA1
  let C2 := canonPackC2 P b lib 2 heqLib hLibOK C
  let S3 := canonPackS3 P S
  let oldFg := wm dvCurFg
  let ops0 := wm dvCurOpsPtr
  let sOps := sumOps + runCanonPackPreOpsConst m * numPos
  let numA2 := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' + (packNonTTList P S cA1).length
  let numA3 := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
    (packNonTTList P S cA1).length
  let fineList := refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
  obtain ⟨_, _, hB_le, _, hP_le, hV1_le⟩ := ppd_sizes_le hV0_le
  have hnumV1_le : numV1 ≤ 4 * 2 ^ m * numPos := (ppd_numV1_eq cf hd hL).le.trans hV1_le
  have hntt_le : (packNonTTList P S cA1).length ≤ 2 ^ m * numPos :=
    (packNonTTList_length_le P S cA1).trans hnumA1_le
  have hnumA2_le : numA2 ≤ 2 * 2 ^ m * numPos := by
    have hB_eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' = packPreNumB m cf.nX L'' := by
      change cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ L'' = _; rw [hd]; rfl
    exact ppd_add_le_2a0
      (hB_eq.le.trans (hB_le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)))) hntt_le
  have hnumA3_le : numA3 ≤ 2 * 2 ^ m * numPos := by
    have hP_eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
        packPreNumP m cf.nX L'' := by
      change cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackQ (2 ^ m) = _; rw [hd]; rfl
    exact ppd_add_le_2a0 (hP_eq.le.trans hP_le) hntt_le
  obtain ⟨hp3_bd, hc3_bd⟩ := ppd_st3_hc_le (w := w) hV0_le
  obtain ⟨_, _, _, hD2_ge, hQ_ge, hD3_ge⟩ := ppd_deg_const_ge m
  obtain ⟨_, _, _, hd2, hd3⟩ := ppd_deg_bounds P b
  have hb0 := ppd_rem_init hrem
  dsimp only [ppd_s3Cost] at hb0
  dsimp only [ppd_s3Heap] at hEnd ⊢
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h1_lo, h1_hi, _, h1_p2, h1_td, h1_wa, h1_wc,
      h1_fh3, h1_fhe, h1_ai3, h1_aie, h1_fine, h1_arc, hf1⟩ :=
    evalMemStmt_hBuildPackSt3Params (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b cA1 h2L_w le_rfl hIn300
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hp3_bd hpIn) (ppd_hp_use hEnd))
      hFG hNX hLm rfl hHp hwm (Nat.le_trans hc3_bd (ppd_rem_use hb0))
  have hb1 := ppd_rem_adv hb0 (ppd_rem_mono hc3_bd hr1)
  let hp1 := w1 dvHeap
  let fhP := hpIn
  let aiP := hpIn + 2 * numA2
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    ppd_assign_wd300 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw h300 hw1_lt (ppd_rem_use hb1)
  have hb2 := ppd_rem_adv hb1 hr2
  have h2_hi : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx => hf2 x (ppd_ge32 hx) (ppd_ne_wd hx)
  have h2_in : ∀ x, 300 ≤ x → x < hpIn → w2 x = wm x := fun x hx hlt =>
    (h2_hi x hx).trans (hf1 x (ppd_ge32 hx) (ppd_notMem_300_pc ppd_p3_ok hx) (Or.inl hlt))
  have h2_fgm := fgMem_frame hFG h2_in
  have h2_opsArr := ppd_ops_fr_300 hOpsArr hOps3 hOpsE h2_in
  have h2_fine : ∀ c : Fin numA2, let fP := w2 (fhP + 2 * c.val)
      w2 (fhP + 2 * c.val + 1) = (fineList c).length ∧
      (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ hp1) ∧
      ∀ k : Fin (fineList c).length, w2 (fP + k.val) = ((fineList c)[k.val]'k.isLt).val :=
    fun c => by
      obtain ⟨hl, hrg, hk⟩ := h1_fine c
      dsimp only
      rw [h2_hi _ (ppd_ge_add h1_fh3), h2_hi _ (ppd_ge_add2 h1_fh3)]
      exact ⟨hl, hrg, fun k =>
        (h2_hi _ (ppd_ge_add (hrg (Nat.zero_lt_of_lt k.isLt)).1)).trans (hk k)⟩
  obtain ⟨hOutL, hInL, hFSum⟩ := canonPackSt3_refine_obligations P S cV1 cA2 cA3
  obtain ⟨hsfCh, hsfTau, hsfPK⟩ := canonPackSt3_step_facts P S lib 2 hLibOK
  have hs1 := ppd_fin_sum_le
    (fun k : Fin numV1 => S3.outDeg (cV1 k) + S3.inDeg (cV1 k))
    (fun k => ppd_deg_add2 (hd3 (cV1 k)))
  have hs2 := ppd_fin_sum_le
    (fun k : Fin numV1 => 2 * (S3.outDeg (cV1 k) + S3.inDeg (cV1 k)))
    (fun k => ppd_deg_mul2 (hd3 (cV1 k)))
  have hs3 := ppd_fin_sum_le
    (fun k : Fin numV1 => 3 + 3 * (S3.outDeg (cV1 k) + S3.inDeg (cV1 k)))
    (fun k => ppd_deg_mul3b (hd3 (cV1 k)))
  have hs4 := ppd_ops_words_le (fun k : Fin numV1 => C3.p (cV1 k)) maxArgs sOps
    (fun k => hArgsC3 (cV1 k)) hOpsC3
  have hrf_hp := ppd_rf_hp_le (hp1 := hp1) hnumV1_le hnumA3_le hs1 hs2 hs3 hs4
  have h1_adv := ppd_hp_adv (b := 4 + (24 + 12 * canonPackDeg3 m) * (4 * 2 ^ m * numPos) +
      5 * (2 * 2 ^ m * numPos) + (7 + 2 * maxArgs) * sOps)
    (h1_hi.trans (Nat.add_le_add_left hp3_bd hpIn))
  have hA2_half : 2 * 2 ^ m * numPos < 2 ^ (w - 1) := ppd_le_of_3mul h3A2_half
  have hrf_c := ppd_refine_cost_mono (D2 := canonPackDeg2 m) (Q := lanePackQ (2 ^ m))
    (D3 := canonPackDeg3 m) (ma1 := maxArgs) (ma2 := maxArgs) (w1 := w) (w2 := w)
    hnumV1_le hnumA3_le hOpsC3 le_rfl le_rfl
  obtain ⟨w3, r3, ev3, hr3, h3_fgm, h3_ops3, h3_opse, h3_opsArr, h3_lo, h3_hi, hf3⟩ :=
    evalMemStmt_hBuildRefine (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw heqLib hLibOK C2 (canonPackSt3 P S lib 2 hLibOK) cV1 cA2 cV1 cA3 fineList
      (fun _ => rfl) hOutL hInL hFSum (fun k => hsfCh (cV1 k)) hsfTau hsfPK
      (fun k => canonPackSt3_hCp P S lib 2 hLibOK cA2 cA3 (cV1 k) _)
      hw2_lt oldFg ops0 fhP aiP 300 hpIn hp1
      (canonPackDeg2 m) (lanePackQ (2 ^ m)) (canonPackDeg3 m) maxArgs
      hArgsC2 hArgs_half le_rfl hIn300 h1_lo hOps3 hOpsE
      (fun _ => h1_fh3) h1_fhe (fun _ => h1_ai3) h1_aie
      h2_fgm h2_opsArr h2_fine
      (fun e =>
        let ⟨a0, a1, a2⟩ := h1_arc e
        ⟨(h2_hi _ (ppd_ge_add h1_ai3)).trans a0,
          (h2_hi _ (ppd_ge_add2 h1_ai3)).trans a1,
          (h2_hi _ (ppd_ge_add2 h1_ai3)).trans a2⟩)
      hd2 (canonPackSt3_refineFineList_length_le P S cA2 cA3) hd3
      (Nat.lt_of_le_of_lt hD2_ge hDeg_half)
      (Nat.lt_of_le_of_lt hQ_ge hDeg_half)
      (Nat.lt_of_le_of_lt hD3_ge hDeg_half)
      (Nat.lt_of_le_of_lt hnumV1_le hV1_half)
      (Nat.lt_of_le_of_lt hnumA2_le hA2_half)
      (Nat.lt_of_le_of_lt hnumA3_le hA2_half)
      hNB3_w hWires3 (Nat.lt_of_le_of_lt (hrf_hp.trans h1_adv) hEnd)
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) ppd_p3_keep.1 (Or.inl (ppd_lt300 (by decide) hIn300))))
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) ppd_p3_keep.2 (Or.inl (ppd_lt300 (by decide) hIn300))))
      ((hf2 _ (by decide) (by decide)).trans h1_p2)
      ((hf2 _ (by decide) (by decide)).trans h1_td)
      ((hf2 _ (by decide) (by decide)).trans h1_wa)
      ((hf2 _ (by decide) (by decide)).trans h1_wc)
      h2_wd
      (hf2 _ (by decide) (by decide))
      (Nat.le_trans hrf_c (ppd_rem_use1 hb2))
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  refine ⟨w3, r3,
    fun tail wf rf htail =>
      hMemStmt_seq_eq hw1 hwm ev1
        (hMemStmt_seq_eq hw1 hw1_lt ev2 (hMemStmt_seq_eq hw1 hw2_lt ev3 htail)),
    ppd_rem_adv1 hb2 (ppd_rem_mono hrf_c hr3), hw3_lt,
    Nat.le_trans h1_lo h3_lo, (h3_hi.trans hrf_hp).trans h1_adv,
    h3_fgm, h3_ops3, h3_opse,
    ppd_ops_mono_300 h3_opsArr (ppd_ge_add h3_ops3) le_rfl,
    fun x hx hnot hrg => ?_⟩
  obtain ⟨hn1, hn2, hn3⟩ := ppd_notMem_tri hnot
  exact (hf3 x hx hn3 (ppd_rg_widen hrg h1_lo le_rfl)).trans
    ((hf2 x hx hn2).trans (hf1 x hx hn1 (ppd_rg_widen hrg le_rfl h3_lo)))

private lemma ppd_stage4 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {numA1 : ℕ}
    (cA1 : Fin numA1 ≃ ((canonPackSetup cf.G hd hL cf.eX).phase1 (packDummy b)).Arc)
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {hpLo hpIn numPos sumOps maxArgs : ℕ} {wm om : ℕ → ℕ}
    (h300 : 300 ≤ hpLo) (hIn300 : 300 ≤ hpIn)
    (hV0_le : packPreNumV0 m cf.nX L'' ≤ numPos)
    (hnumA1_le : numA1 ≤ 2 ^ m * numPos)
    (h2L_w : 2 ^ cf.G.L < 2 ^ w)
    (hDeg_half : runCanonPackPreDegConst m < 2 ^ (w - 1))
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hV1_half : 4 * 2 ^ m * numPos < 2 ^ (w - 1))
    (h3A2_half : 3 * (2 * 2 ^ m * numPos) < 2 ^ (w - 1))
    (hNB4_w : ∀ p, (canonPackS4 (canonPackSetup cf.G hd hL cf.eX) (packDummy b)).nBits p < 2 ^ w)
    (hArgsC3 : ∀ p, ∀ op ∈ ((canonPackC3 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p p).ops, op.argsLen ≤ maxArgs)
    (hArgsC4 : ∀ p, ∀ op ∈ ((canonPackC4 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p p).ops, op.argsLen ≤ maxArgs)
    (hOpsC4 : ∑ k, ((canonPackC4 (canonPackSetup cf.G hd hL cf.eX) b
      lib 2 heqLib hLibOK C).p
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX k)).ops.length ≤
      sumOps + runCanonPackPreOpsConst m * numPos)
    (hWires4 : ∀ p,
      ((canonPackC4 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C).p p).numIn +
      ((canonPackC4 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C).p p).numHid < 2 ^ w)
    (hEnd : hpIn + ppd_s4Heap m numPos sumOps maxArgs < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hLm : wm dvCurL = cf.G.L) (hHp : wm dvHeap = hpIn)
    (hFG : FGMem wm (wm dvCurFg) (canonPackS3 (canonPackSetup cf.G hd hL cf.eX) (packDummy b))
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (packPhase3ArcEquiv (canonPackSetup cf.G hd hL cf.eX) (packDummy b) cf.eX cA1) 300 hpIn)
    (hOps3 : 300 ≤ wm dvCurOpsPtr)
    (hOpsE : wm dvCurOpsPtr + 4 * (cf.nX * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' +
      (cf.nX * 2 ^ cf.G.L + cf.nX * cf.G.d *
        lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' *
        lanePackQ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) * 2)) ≤ hpIn)
    (hOpsArr : OpsArrMem wm (wm dvCurOpsPtr) _
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (canonPackC3 (canonPackSetup cf.G hd hL cf.eX) b lib 2 heqLib hLibOK C) 300 hpIn)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ}
    (hrem : ppd_s4Cost m numPos sumOps maxArgs w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let C4 := canonPackC4 P b lib 2 heqLib hLibOK C
    ∃ wE rE,
      evalMemStmt w R A u Dc
        (.seq (hBuildPackSt4Params m)
          (.seq (hAssign dvWorkD (eC (min hpLo 300))) hBuildFlip))
        wm om rem = some (wE, om, rE) ∧
      rem - ppd_s4Cost m numPos sumOps maxArgs w ≤ rE ∧
      (∀ a, wE a < 2 ^ w) ∧
      hpIn ≤ wE dvHeap ∧ wE dvHeap ≤ hpIn + ppd_s4Heap m numPos sumOps maxArgs ∧
      FGMem wE (wE dvCurFg) (canonPackS4 P S) cV1 cA3 300 (wE dvHeap) ∧
      300 ≤ wE dvCurOpsPtr ∧ wE dvCurOpsPtr + 4 * numV1 ≤ wE dvHeap ∧
      OpsArrMem wE (wE dvCurOpsPtr) numV1 cV1 C4 300 (wE dvHeap) ∧
      (∀ x, 32 ≤ x → x ∉ ppd_s4Clobs → (x < hpIn ∨ wE dvHeap ≤ x) → wE x = wm x) := by
  intro P S cV1 cA3 numV1 C4
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  let C3 := canonPackC3 P b lib 2 heqLib hLibOK C
  let S3 := canonPackS3 P S
  let oldFg := wm dvCurFg
  let ops0 := wm dvCurOpsPtr
  let sOps := sumOps + runCanonPackPreOpsConst m * numPos
  let numA3 := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
    (packNonTTList P S cA1).length
  obtain ⟨_, _, _, _, hP_le, hV1_le⟩ := ppd_sizes_le hV0_le
  have hnumV1_le : numV1 ≤ 4 * 2 ^ m * numPos := (ppd_numV1_eq cf hd hL).le.trans hV1_le
  have hnumA3_le : numA3 ≤ 2 * 2 ^ m * numPos := by
    have hP_eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
        packPreNumP m cf.nX L'' := by
      change cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackQ (2 ^ m) = _; rw [hd]; rfl
    exact ppd_add_le_2a0 (hP_eq.le.trans hP_le)
      ((packNonTTList_length_le P S cA1).trans hnumA1_le)
  obtain ⟨hp4_bd, hc4_bd⟩ := ppd_st4_hc_le (w := w) hV0_le
  obtain ⟨_, _, _, _, hd3⟩ := ppd_deg_bounds P b
  have hb0 := ppd_rem_init hrem
  dsimp only [ppd_s4Cost] at hb0
  dsimp only [ppd_s4Heap] at hEnd ⊢
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h1_lo, h1_hi, _, h1_p2, h1_wa,
      h1_rv3, h1_rve, h1_rev, hf1⟩ :=
    evalMemStmt_hBuildPackSt4Params (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b cA1 h2L_w le_rfl hIn300
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hp4_bd hpIn) (ppd_hp_use hEnd))
      hFG hNX hLm rfl hHp hwm (Nat.le_trans hc4_bd (ppd_rem_use hb0))
  have hb1 := ppd_rem_adv hb0 (ppd_rem_mono hc4_bd hr1)
  let hp1 := w1 dvHeap
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, h2_wd, hf2⟩ :=
    ppd_assign_wd300 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw h300 hw1_lt (ppd_rem_use hb1)
  have hb2 := ppd_rem_adv hb1 hr2
  have h2_hi : ∀ x, 300 ≤ x → w2 x = w1 x := fun x hx => hf2 x (ppd_ge32 hx) (ppd_ne_wd hx)
  have h2_in : ∀ x, 300 ≤ x → x < hpIn → w2 x = wm x := fun x hx hlt =>
    (h2_hi x hx).trans (hf1 x (ppd_ge32 hx) (ppd_notMem_300_pc ppd_p4_ok hx) (Or.inl hlt))
  have h2_fgm := fgMem_frame hFG h2_in
  have h2_opsArr := ppd_ops_fr_300 hOpsArr hOps3 hOpsE h2_in
  have hs1 := ppd_fin_sum_le
    (fun k : Fin numV1 => 3 * (S3.outDeg (cV1 k) + S3.inDeg (cV1 k)) + 3)
    (fun k => ppd_deg_mul3a (hd3 (cV1 k)))
  have hs4 := ppd_ops_words_le (fun k : Fin numV1 => C4.p (cV1 k)) maxArgs sOps
    (fun k => hArgsC4 (cV1 k)) hOpsC4
  have hfl_hp := ppd_fl_hp_le (hp1 := hp1) hnumV1_le hnumA3_le hs1 hs4
  have h1_adv := ppd_hp_adv (b := 4 + (25 + 6 * canonPackDeg3 m) * (4 * 2 ^ m * numPos) +
      18 * (2 * 2 ^ m * numPos) + (7 + 2 * maxArgs) * sOps)
    (h1_hi.trans (Nat.add_le_add_left hp4_bd hpIn))
  have hfl_c := ppd_flip_cost_mono (D3 := canonPackDeg3 m)
    (ma1 := maxArgs) (ma2 := maxArgs) (w1 := w) (w2 := w)
    hnumV1_le hnumA3_le hOpsC4 le_rfl le_rfl
  let : DecidablePred (P.cdRev S) := P.decCdRev S
  obtain ⟨w3, r3, ev3, hr3, h3_fgm, h3_ops3, h3_opse, h3_opsArr, h3_lo, h3_hi, hf3⟩ :=
    evalMemStmt_hBuildFlip (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S3 (P.cdRev S) heqLib hLibOK C3 cV1 cA3 hw2_lt
      oldFg ops0 hpIn 300 hpIn hp1 (canonPackDeg3 m) maxArgs
      hArgsC3 hArgs_half le_rfl hIn300 h1_lo hOps3 hOpsE h1_rv3 h1_rve
      h2_fgm h2_opsArr
      (fun e => by rw [h2_hi _ (ppd_ge_add h1_rv3)]; exact h1_rev e)
      hd3 hDeg_half
      (Nat.lt_of_le_of_lt hnumV1_le hV1_half)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hnumA3_le) h3A2_half)
      (fun k => hNB4_w (cV1 k)) hWires4
      (Nat.lt_of_le_of_lt (hfl_hp.trans h1_adv) hEnd)
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) ppd_p4_keep.1 (Or.inl (ppd_lt300 (by decide) hIn300))))
      ((hf2 _ (by decide) (by decide)).trans
        (hf1 _ (by decide) ppd_p4_keep.2 (Or.inl (ppd_lt300 (by decide) hIn300))))
      ((hf2 _ (by decide) (by decide)).trans h1_wa)
      ((hf2 _ (by decide) (by decide)).trans h1_p2)
      h2_wd
      (hf2 _ (by decide) (by decide))
      (Nat.le_trans hfl_c (ppd_rem_use1 hb2))
  have hw3_lt := (evalMemStmt_props w R A u Dc hw1 r2 _ w2 om w3 om r3 ev3 hw2_lt).2
  refine ⟨w3, r3,
    hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2 ev3),
    ppd_rem_adv1 hb2 (ppd_rem_mono hfl_c hr3), hw3_lt,
    Nat.le_trans h1_lo h3_lo, (h3_hi.trans hfl_hp).trans h1_adv,
    h3_fgm, h3_ops3, h3_opse,
    ppd_ops_mono_300 h3_opsArr (ppd_ge_add h3_ops3) le_rfl,
    fun x hx hnot hrg => ?_⟩
  obtain ⟨hn1, hn2, hn3⟩ := ppd_notMem_tri hnot
  exact (hf3 x hx hn3 (ppd_rg_widen hrg h1_lo le_rfl)).trans
    ((hf2 x hx hn2).trans (hf1 x hx hn1 (ppd_rg_widen hrg le_rfl h3_lo)))

/-! ### Main correctness theorem -/

/-- Correctness, fuel bound, heap bound, size/wire/arity bounds, and frame theorem for
`hRunCanonPackPre m hpLo`, executing coloring, FG (Factor Graph) extraction, and `canonPack`
Moves 1-4 (producing `canonPackS4` and `canonPackC4` matching `canonPackCompileAux` at
`libEq = 2`). -/
lemma evalMemStmt_hRunCanonPackPre {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b} {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {hpLo hp0 numPos sumOps maxArgs maxW maxHid : ℕ} {wm om : ℕ → ℕ}
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hNumPos : cf.nX * 2 ^ cf.G.L ≤ numPos)
    (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hArgs2 : 2 ≤ maxArgs)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hW : maxWidth b ≤ maxW)
    (hHid : ∀ v, (C.p v).numHid ≤ maxHid)
    (h2L_half : 2 ^ cf.G.L < 2 ^ (w - 1))
    (hDeg_half : runCanonPackPreDegConst m < 2 ^ (w - 1))
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (hWires_w : runCanonPackPreWireConst m * (maxW + maxHid + 1) < 2 ^ w)
    (hEnd : hp0 + runCanonPackPreHeapSz m numPos sumOps maxArgs < 2 ^ w)
    (hS : SymGraphMem wm cf b C hpLo) (hHp : wm dvHeap = hp0)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ}
    (hrem : runCanonPackPreCost m numPos sumOps maxArgs w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let hd_pos : 0 < cf.G.d := hd ▸ Nat.two_pow_pos m
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let C4 := canonPackC4 P b lib 2 heqLib hLibOK C
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hRunCanonPackPre m hpLo) wm om rem = some (wm', om, rem') ∧
      rem - runCanonPackPreCost m numPos sumOps maxArgs w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + runCanonPackPreHeapSz m numPos sumOps maxArgs ∧
      wm' dvColArrPtr = hp0 ∧
      wm' dvPhiArrPtr = hp0 + cf.nX ∧
      hp0 + 2 * cf.nX ≤ wm' dvHeap ∧
      PackColorMem wm' hp0 (hp0 + cf.nX) cf hd hL ∧
      SymGraphGeomMem wm' cf b hpLo (wm' dvHeap) ∧
      FGMem wm' (wm' dvCurFg) (canonPackS4 P S) cV1 cA3 300 (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧
      wm' dvCurOpsPtr + 4 * numV1 ≤ wm' dvHeap ∧
      OpsArrMem wm' (wm' dvCurOpsPtr) numV1 cV1 C4 300 (wm' dvHeap) ∧
      (∀ v, ∀ op ∈ (C4.p v).ops, op.argsLen ≤ maxArgs) ∧
      (∑ k : Fin numV1, (C4.p (cV1 k)).ops.length ≤
        sumOps + runCanonPackPreOpsConst m * numPos) ∧
      (∀ v, (C4.p v).numHid ≤ runCanonPackPreWireConst m * (maxW + maxHid + 1)) ∧
      (∀ x, 32 ≤ x → x ∉ runCanonPackPreClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P S hd_pos cV1 cA1 cA3 numV1 C4
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have h2L_w : 2 ^ cf.G.L < 2 ^ w := ppd_lt_pow_of_half hw1 h2L_half
  have hV0_le : packPreNumV0 m cf.nX L'' ≤ numPos := by
    dsimp only [packPreNumV0]; rw [← hL]; exact hNumPos
  have hnumA1_le : (mergeExtArcList
      (fun e => (cV1.symm (P.phase1Map ((laneShape cf.G b).src
        (canonArcEquiv cf hd_pos e)))).val)
      (fun e => (cV1.symm (P.phase1Map ((laneShape cf.G b).dst
        (canonArcEquiv cf hd_pos e)))).val)
      (cf.nX * 2 ^ cf.G.L * cf.G.d)).length ≤ 2 ^ m * numPos := by
    refine (packPre_mergeExtArcList_length cf P b hd_pos).le.trans ?_
    rw [hd, hL]
    exact (ppd_sizes_le hV0_le).2.2.2.1
  obtain ⟨hNP_half, hV1_half, h3A2_half⟩ := ppd_heap_halves hw1 hEnd
  obtain ⟨hn0, hnt1, hb2, hn2, hn3, hn4, hW1, hW2, hW3, hW4,
      ha1, ha2, ha3, ha4, ho1, ho2, ho3, ho4⟩ :=
    ppd_c14_bounds cf hd hL b heqLib hLibOK C hNumPos hSumOps hArgs2 hArgsC hW hHid
  have hEnd0 : hp0 + (ppd_s0Heap m numPos + (ppd_s1Heap m numPos sumOps maxArgs +
      (ppd_s2Heap m numPos sumOps maxArgs + (ppd_s3Heap m numPos sumOps maxArgs +
        ppd_s4Heap m numPos sumOps maxArgs)))) < 2 ^ w :=
    by rw [ppd_heap_split]; exact hEnd
  have hb0 := Nat.le_trans
    (Nat.add_le_add_left (ppd_cost_split m numPos sumOps maxArgs w) _)
    (ppd_rem_init hrem)
  -- Stage 0: coloring and FG extraction
  obtain ⟨wA, rA, ev0, hr0, hwA, hA_2x, hA_hi, hA_col, hA_phi, hA_pc, hA_geom,
      hA_fg, hA_o3, hA_oe, hA_oa, hf0⟩ :=
    ppd_stage0 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL hd_pos b C h300 hHp0 hNumPos
      (Nat.lt_of_le_of_lt (ppd_deg_const_ge m).1 hDeg_half) h2L_half
      (fun v => Nat.lt_of_le_of_lt (hn0 v) hWires_w)
      (ppd_hp_use hEnd0) hS hHp hwm (ppd_rem_use hb0)
  have hbA := ppd_rem_adv hb0 hr0
  have h0A : hp0 ≤ wA dvHeap := (ppd_col_le hA_2x).1
  have hA_300 : 300 ≤ wA dvHeap := Nat.le_trans h0_300 h0A
  have hA_adv := ppd_hp_adv (b := ppd_s1Heap m numPos sumOps maxArgs +
    (ppd_s2Heap m numPos sumOps maxArgs + (ppd_s3Heap m numPos sumOps maxArgs +
      ppd_s4Heap m numPos sumOps maxArgs))) hA_hi
  have hEndA := Nat.lt_of_le_of_lt hA_adv hEnd0
  -- Stage 1: Move 1 (Merge)
  obtain ⟨wB, rB, ev1, hr1, hwB, hAB, hB_hi, hB_fg, hB_o3, hB_oe, hB_oa, hf1⟩ :=
    ppd_stage1 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL hd_pos b heqLib hLibOK C h300 hA_300 h0_300 (ppd_col_le hA_2x).2
      hV0_le h2L_w hDeg_half hArgs_half hNP_half hV1_half h3A2_half
      hArgsC ha1 ho1
      (fun p => Nat.lt_of_le_of_lt (hnt1 p) hWires_w)
      (fun p => Nat.lt_of_le_of_lt (hW1 p) hWires_w)
      (ppd_hp_use hEndA) hA_geom.1 hA_geom.2.2.1 hA_col rfl hA_pc
      hA_fg hA_o3 hA_oe hA_oa hwA (ppd_rem_use hbA)
  have hbB := ppd_rem_adv hbA hr1
  have hB_300 : 300 ≤ wB dvHeap := Nat.le_trans hA_300 hAB
  have hB_adv := (ppd_hp_adv (b := ppd_s2Heap m numPos sumOps maxArgs +
    (ppd_s3Heap m numPos sumOps maxArgs + ppd_s4Heap m numPos sumOps maxArgs)) hB_hi).trans hA_adv
  have hEndB := Nat.lt_of_le_of_lt hB_adv hEnd0
  have hB_geom : SymGraphGeomMem wB cf b hpLo (wB dvHeap) :=
    ppd_geom_mono le_rfl hAB
      (ppd_geom_frame hA_geom h300 le_rfl (ppd_all_clobOk_of_post ppd_s1_ok) hf1)
  -- Stage 2: Move 2 (Coarsen)
  obtain ⟨wC, rC, ev2, hr2, hwC, hBC, hC_hi, hC_fg, hC_o3, hC_oe, hC_oa, hf2⟩ :=
    ppd_stage2 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL hd_pos b heqLib hLibOK C h300 hB_300
      hV0_le h2L_w hDeg_half hArgs_half hV1_half h3A2_half
      (fun β => Nat.lt_of_le_of_lt (hb2 β) hWires_w)
      (fun p => Nat.lt_of_le_of_lt (hn2 p) hWires_w)
      ha1 ha2 ho2 (fun p => Nat.lt_of_le_of_lt (hW2 p) hWires_w)
      (ppd_hp_use hEndB) rfl (ppd_geom_mono h300 le_rfl hB_geom)
      hB_fg hB_o3 hB_oe hB_oa hwB (ppd_rem_use hbB)
  have hbC := ppd_rem_adv hbB hr2
  have hC_300 : 300 ≤ wC dvHeap := Nat.le_trans hB_300 hBC
  have hC_adv := (ppd_hp_adv (b := ppd_s3Heap m numPos sumOps maxArgs +
    ppd_s4Heap m numPos sumOps maxArgs) hC_hi).trans hB_adv
  have hEndC := Nat.lt_of_le_of_lt hC_adv hEnd0
  have hC_nx : wC dvCurNX = cf.nX :=
    (hf2 _ (by decide) (ppd_notMem_of_ok_false ppd_s2_ok (by decide))
      (Or.inl (ppd_lt300 (by decide) hB_300))).trans hB_geom.1
  have hC_lm : wC dvCurL = cf.G.L :=
    (hf2 _ (by decide) (ppd_notMem_of_ok_false ppd_s2_ok (by decide))
      (Or.inl (ppd_lt300 (by decide) hB_300))).trans hB_geom.2.2.1
  -- Stage 3: Move 3 (Refine)
  obtain ⟨wD, rD, ev3, hr3, hwD, hCD, hD_hi, hD_fg, hD_o3, hD_oe, hD_oa, hf3⟩ :=
    ppd_stage3 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b cA1 heqLib hLibOK C h300 hC_300
      hV0_le hnumA1_le h2L_w hDeg_half hArgs_half hV1_half h3A2_half
      (fun p => Nat.lt_of_le_of_lt (hn3 p) hWires_w)
      ha2 ha3 ho3 (fun p => Nat.lt_of_le_of_lt (hW3 p) hWires_w)
      (ppd_hp_use hEndC) hC_nx hC_lm rfl hC_fg hC_o3 hC_oe hC_oa hwC (ppd_rem_use hbC)
  have hbD := ppd_rem_adv hbC hr3
  have hD_300 : 300 ≤ wD dvHeap := Nat.le_trans hC_300 hCD
  have hD_adv := (ppd_hp_adv (b := ppd_s4Heap m numPos sumOps maxArgs) hD_hi).trans hC_adv
  have hEndD := Nat.lt_of_le_of_lt hD_adv hEnd0
  have hD_nx : wD dvCurNX = cf.nX :=
    (hf3 _ (by decide) (ppd_notMem_of_ok_false ppd_s3_ok (by decide))
      (Or.inl (ppd_lt300 (by decide) hC_300))).trans hC_nx
  have hD_lm : wD dvCurL = cf.G.L :=
    (hf3 _ (by decide) (ppd_notMem_of_ok_false ppd_s3_ok (by decide))
      (Or.inl (ppd_lt300 (by decide) hC_300))).trans hC_lm
  -- Stage 4: Move 4 (Flip)
  obtain ⟨wE, rE, ev4, hr4, hwE, hDE, hE_hi, hE_fg, hE_o3, hE_oe, hE_oa, hf4⟩ :=
    ppd_stage4 (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b cA1 heqLib hLibOK C h300 hD_300
      hV0_le hnumA1_le h2L_w hDeg_half hArgs_half hV1_half h3A2_half
      (fun p => Nat.lt_of_le_of_lt (hn4 p) hWires_w)
      ha3 ha4 ho4 (fun p => Nat.lt_of_le_of_lt (hW4 p) hWires_w)
      hEndD hD_nx hD_lm rfl hD_fg hD_o3 hD_oe hD_oa hwD (ppd_rem_use1 hbD)
  have hAC : wA dvHeap ≤ wC dvHeap := Nat.le_trans hAB hBC
  have hAD : wA dvHeap ≤ wD dvHeap := Nat.le_trans hAC hCD
  have hAE : wA dvHeap ≤ wE dvHeap := Nat.le_trans hAD hDE
  have hCE : wC dvHeap ≤ wE dvHeap := Nat.le_trans hCD hDE
  have hBE : wB dvHeap ≤ wE dvHeap := Nat.le_trans hBC hCE
  have hf14 : ∀ x, 32 ≤ x → x ∉ ppd_s14Clobs →
      (x < wA dvHeap ∨ wE dvHeap ≤ x) → wE x = wA x := fun x hx hnot hrg => by
    obtain ⟨hn1', hn2', hn3', hn4'⟩ := ppd_notMem_s14 hnot
    exact (hf4 x hx hn4' (ppd_rg_widen hrg hAD le_rfl)).trans
      ((hf3 x hx hn3' (ppd_rg_widen hrg hAC hDE)).trans
        ((hf2 x hx hn2' (ppd_rg_widen hrg hAB hCE)).trans
          (hf1 x hx hn1' (ppd_rg_widen hrg le_rfl hBE))))
  have hE_col : wE dvColArrPtr = hp0 :=
    (hf14 _ (by decide) (ppd_notMem_of_ok_false ppd_s14_ok (by decide))
      (Or.inl (ppd_lt300 (by decide) hA_300))).trans hA_col
  have hE_phi : wE dvPhiArrPtr = hp0 + cf.nX :=
    (hf14 _ (by decide) (ppd_notMem_of_ok_false ppd_s14_ok (by decide))
      (Or.inl (ppd_lt300 (by decide) hA_300))).trans hA_phi
  have hE_pc := ppd_pc_frame hA_pc h0_300 hA_2x ppd_s14_ok hf14
  have hE_geom : SymGraphGeomMem wE cf b hpLo (wE dvHeap) :=
    ppd_geom_mono le_rfl hAE
      (ppd_geom_frame hA_geom h300 le_rfl (ppd_all_clobOk_of_post ppd_s14_ok) hf14)
  have hE_tot : wE dvHeap ≤ hp0 + runCanonPackPreHeapSz m numPos sumOps maxArgs :=
    (hE_hi.trans hD_adv).trans_eq (congrArg (hp0 + ·) (ppd_heap_split m numPos sumOps maxArgs))
  refine ⟨wE, rE,
    ev0 _ wE rE (ev1 _ wE rE (ev2 _ wE rE (ev3 _ wE rE ev4))),
    ppd_rem_adv1 hbD hr4, hwE,
    Nat.le_trans h0A hAE, hE_tot,
    hE_col, hE_phi, Nat.le_trans hA_2x hAE,
    hE_pc, hE_geom, hE_fg, hE_o3, hE_oe, hE_oa,
    ha4, ho4, fun v => (Nat.le_add_left _ _).trans (hW4 v),
    fun x hx hnot hrg => ?_⟩
  obtain ⟨hs0, hs14⟩ := ppd_notMem_all hnot
  exact (hf14 x hx hs14 (ppd_rg_widen hrg h0A le_rfl)).trans
    (hf0 x hx hs0 (ppd_rg_widen hrg le_rfl hAE))

end MemStmtDiag

end Superlinear.CompressionBridge
