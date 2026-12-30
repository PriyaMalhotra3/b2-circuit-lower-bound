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

public import Superlinear.CompressionBridge.CompressionDiagPackPre
public import Superlinear.CompressionBridge.CompressionDiagPackPlan
public import Superlinear.CompressionBridge.CompressionDiagSubst
public import Superlinear.CompressionBridge.CompressionDiagPackPost

/-!
# Compression-to-Diag RAM (Random-Access Machine) Driver for `canonPack`

Composes `hRunCanonPackPre` (coloring plus Moves 1-4), `hBuildPackPlan` (Move 5 substitution
plan), `dvTblPtr := dvSixTbl`, `hBuildSubst (eC 2)` (Move 5 substitution), and
`hRunCanonPackPost` (layout selection plus Moves 6-9) into `hRunCanonPack`, executing
`canonPackCompileAux` at `libEq = 2` (both accepting `evalMemStmt` and rejecting `evalRStmt`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Program, clobbers, and closed-form constants -/

noncomputable def hRunCanonPackSetup (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxArgs hpLo : ℕ) : MemStmt :=
  mSeqList [hRunCanonPackPre (degExp r.val) hpLo,
    hBuildPackPlan EB r bBitsS bBitsE (canonPackDeg5 (degExp r.val)) maxArgs,
    hAssign dvTblPtr (eV dvSixTbl)]

/-- Full RAM (Random-Access Machine) driver executing `canonPackCompileAux` at `libEq = 2`. -/
noncomputable def hRunCanonPack (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxArgs hpLo : ℕ) : MemStmt :=
  .seq (hRunCanonPackSetup EB r bBitsS bBitsE maxArgs hpLo)
    (.seq (hBuildSubst (eC 2)) (hRunCanonPackPost (degExp r.val) hpLo))

def runCanonPackSetupClobs : List ℕ :=
  runCanonPackPreClobs ++ (packPlanClobs ++ [dvTblPtr])

def runCanonPackClobs : List ℕ :=
  runCanonPackSetupClobs ++ (buildSubstClobs ++ runCanonPackPostClobs)

def runCanonPackPlanHeapConst (m : ℕ) : ℕ :=
  let d := 2 ^ m; let J := lanePackJ d; let Q := lanePackQ d
  let B := 2 ^ lanePackBits m; let vC := J + B + 2 * (d * J * Q)
  12 + (2 ^ (m + 2) + 3 * Q + 2 * (B * d) + 24 * (d * J * Q) +
    vC * (9 + packPlanPerVertHeap m))

def runCanonPackPlanCostConst (m : ℕ) : ℕ :=
  7350 + packPlanUnitCost m 0

def runCanonPackSetupHeapConst (m maxArgs : ℕ) : ℕ :=
  runCanonPackPreHeapConst m maxArgs + runCanonPackPlanHeapConst m

def runCanonPackSetupCostConst (m maxArgs : ℕ) : ℕ :=
  runCanonPackPreCostConst m maxArgs + (runCanonPackPlanCostConst m + 100)

def runCanonPackSubstSzK (m : ℕ) : ℕ :=
  runCanonPackV1K m + runCanonPackGammaK m + runCanonPackPreOpsConst m + 2

noncomputable def runCanonPackSubstHeapConst (EB : ExplicitLaneSymBlockParams)
    (m maxArgs : ℕ) : ℕ :=
  costBdSubstHeapConst sixSiteRatSpec EB.Esix (canonPackDeg4 m) (canonPackDeg5 m) maxArgs *
    runCanonPackSubstSzK m +
    (runCanonPackV1K m + 24 * runCanonPackGammaK m + 2 ^ m)

noncomputable def runCanonPackSubstCostConst (EB : ExplicitLaneSymBlockParams)
    (m maxArgs : ℕ) : ℕ :=
  costBdSubstCostConst sixSiteRatSpec EB.Esix (canonPackDeg4 m) (canonPackDeg5 m) maxArgs *
    runCanonPackSubstSzK m

noncomputable def runCanonPackHeapConst (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (maxArgs : ℕ) : ℕ :=
  let m := degExp r.val
  runCanonPackSetupHeapConst m maxArgs +
    (runCanonPackSubstHeapConst EB m maxArgs + runCanonPackPostHeapConst m EB.Esix.Csym maxArgs)

noncomputable def runCanonPackCostConst (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (maxArgs : ℕ) : ℕ :=
  let m := degExp r.val
  runCanonPackSetupCostConst m maxArgs +
    (runCanonPackSubstCostConst EB m maxArgs + runCanonPackPostCostConst m EB.Esix.Csym maxArgs)

noncomputable def runCanonPackHeapSz (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (numPos sumOps maxArgs : ℕ) : ℕ :=
  runCanonPackHeapConst EB r maxArgs * (numPos + sumOps + 1)

noncomputable def runCanonPackCost (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (numPos sumOps maxArgs w : ℕ) : ℕ :=
  runCanonPackCostConst EB r maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2

def runCanonPackDegConst (m : ℕ) : ℕ :=
  runCanonPackPreDegConst m + runCanonPackPostDegConst m

noncomputable def runCanonPackWireConst (EB0 : ExplicitLaneSymBlockParams) (m : ℕ) : ℕ :=
  runCanonPackPreWireConst m +
    runCanonPackPostWireConst m EB0.Esix.Csym (EB0.Esix.C0_nat : ℝ)

/-! ### Syntactic and instruction-count lemmas -/

lemma hRunCanonPackSetup_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxArgs hpLo : ℕ) :
    (hRunCanonPackSetup EB r bBitsS bBitsE maxArgs hpLo).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hRunCanonPackPre_allSlotsLt w h32 h300 (degExp r.val) hpLo
  · exact hBuildPackPlan_allSlotsLt w h32 h300 EB r bBitsS bBitsE
      (canonPackDeg5 (degExp r.val)) maxArgs
  · exact hAssign_allSlotsLt w dvTblPtr (eV dvSixTbl)
      (Nat.lt_of_lt_of_le (by decide : dvTblPtr < 300) h300) h32
      (by simp [HExpr.depth])
      ⟨by decide, Nat.lt_of_lt_of_le (by decide : dvSixTbl < 300) h300⟩

lemma hRunCanonPack_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxArgs hpLo : ℕ) :
    (hRunCanonPack EB r bBitsS bBitsE maxArgs hpLo).AllSlotsLt (2 ^ w) :=
  ⟨hRunCanonPackSetup_allSlotsLt w h32 h300 EB r bBitsS bBitsE maxArgs hpLo,
   hBuildSubst_allSlotsLt w (eC 2) h32 h300 (by simp [HExpr.depth]) trivial,
   hRunCanonPackPost_allSlotsLt w h32 h300 (degExp r.val) hpLo⟩

lemma hRunCanonPack_maxConst {Bnd : ℕ} (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxArgs hpLo : ℕ)
    (h60 : 60 < Bnd)
    (hJ : lanePackJ (2 ^ degExp r.val) < Bnd)
    (hDp : lanePackDPrime (degExp r.val) < Bnd)
    (hEq : canonEquivSize EB.kD EB.s₀ ≤ Bnd)
    (hS1 : s1FrameSize six_site_net EB.Esix.P < Bnd)
    (hD5 : canonPackDeg5 (degExp r.val) < Bnd)
    (hbS : bBitsS < Bnd) (hbE : bBitsE < Bnd) (hmA : maxArgs < Bnd) (hhpLo : hpLo < Bnd) :
    (hRunCanonPack EB r bBitsS bBitsE maxArgs hpLo).maxConst < Bnd := by
  dsimp only [hRunCanonPack, MemStmt.maxConst]
  refine max_lt ?_ (max_lt ?_ ?_)
  · refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hRunCanonPackPre_maxConst (degExp r.val) hpLo (by omega) hJ hhpLo
    · exact hBuildPackPlan_maxConst EB r bBitsS bBitsE (canonPackDeg5 (degExp r.val)) maxArgs
        hJ hEq hS1 hbS hbE hD5 hmA
    · rw [hAssign_maxConst]; simp only [HExpr.maxConst]; omega
  · exact hBuildSubst_maxConst h60 (by dsimp only [s1HdrSize]; omega)
      (by simp only [HExpr.maxConst]; omega)
  · exact hRunCanonPackPost_maxConst (degExp r.val) hpLo (by omega) hJ hDp hhpLo

lemma hRunCanonPack_instrCount (w : ℕ) (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (bBitsS bBitsE maxArgs hpLo : ℕ) :
    (compileMemStmt w (hRunCanonPack EB r bBitsS bBitsE maxArgs hpLo)).instrCount =
      (compileMemStmt 0 (hRunCanonPack EB r 0 0 0 0)).instrCount := by
  rw [wiring_compileMemStmt_instrCount_w w 0]
  dsimp only [hRunCanonPack, hRunCanonPackSetup, compileMemStmt, RStmt.instrCount]
  rw [wiring_mSeqList_instrCount, wiring_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hRunCanonPackPre_instrCount 0 (degExp r.val) hpLo,
    hBuildPackPlan_instrCount 0 EB r bBitsS bBitsE (canonPackDeg5 (degExp r.val)) maxArgs,
    hBuildPackPlan_instrCount 0 EB r 0 0 (canonPackDeg5 (degExp r.val)) 0,
    hRunCanonPackPost_instrCount 0 (degExp r.val) hpLo]

/-! ### Clobber safety -/

private def pkPreKeep : List ℕ :=
  runCanonPackKeepList ++ [dvChoicePtr, dvCurNX, dvCurD, dvCurL, dvCurNumPos,
    dvCurGraph, dvCurWidths]

private def pkPlanKeep : List ℕ :=
  pkPreKeep ++ [dvCurOpsPtr, dvColArrPtr, dvPhiArrPtr, dvCurFg]

private def pkSubstKeep : List ℕ :=
  runCanonPackKeepList ++ [dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths,
    dvColArrPtr, dvPhiArrPtr]

private lemma pk_pre_ok : ∀ x ∈ runCanonPackPreClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ pkPreKeep := by
  intro x hx
  obtain ⟨h32, h300, a1, a2, a3, a4, a5, _, _, a8, a9⟩ := runCanonPackPreClobs_ok x hx
  refine ⟨h32, h300, fun hk => ?_⟩
  simp only [pkPreKeep, runCanonPackKeepList, dvChoicePtr, dvCurNX, dvCurD, dvCurL,
    dvCurNumPos, dvCurGraph, dvCurWidths, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  omega

private lemma pk_plan_all :
    packPlanClobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ pkPlanKeep)) = true := by decide

private lemma pk_subst_all :
    buildSubstClobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ pkSubstKeep)) = true := by decide

private lemma pk_of_all {xs ks : List ℕ}
    (h : xs.all (fun x => decide (32 ≤ x ∧ x < 300) && !decide (x ∈ ks)) = true) :
    ∀ x ∈ xs, 32 ≤ x ∧ x < 300 ∧ x ∉ ks := by
  intro x hx
  have hx' := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hx'
  exact ⟨hx'.1.1, hx'.1.2, hx'.2⟩

private lemma pk_plan_ok : ∀ x ∈ packPlanClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ pkPlanKeep :=
  pk_of_all pk_plan_all
private lemma pk_subst_ok : ∀ x ∈ buildSubstClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ pkSubstKeep :=
  pk_of_all pk_subst_all

private lemma pk_setup_ok :
    ∀ x ∈ runCanonPackSetupClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ pkPreKeep := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact pk_pre_ok x h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, b, c⟩ := pk_plan_ok x h
    exact ⟨a, b, fun hk => c (List.mem_append_left _ hk)⟩
  · have := List.mem_singleton.mp h; subst this; decide

lemma runCanonPackClobs_ok :
    ∀ x ∈ runCanonPackClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ runCanonPackKeepList := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨a, b, c⟩ := pk_setup_ok x h
    exact ⟨a, b, fun hk => c (List.mem_append_left _ hk)⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, b, c⟩ := pk_subst_ok x h
    exact ⟨a, b, fun hk => c (List.mem_append_left _ hk)⟩
  · obtain ⟨a, b, c⟩ := runCanonPackPostClobs_ok x h
    exact ⟨a, b, fun hk => c (List.mem_append_left _ hk)⟩

/-! ### Arithmetic, `packPlan` cost/heap, and static-range helpers -/

private lemma pk_notMem_ge300 {xs : List ℕ} {x : ℕ}
    (hxs : ∀ y ∈ xs, y < 300) (hx : 300 ≤ x) : x ∉ xs :=
  fun hm => Nat.not_lt_of_ge hx (hxs x hm)

private lemma pk_rg_widen {x a1 a2 b1 b2 : ℕ} (h : x < a1 ∨ b2 ≤ x)
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) : x < a2 ∨ b1 ≤ x :=
  h.imp (fun h1 => Nat.lt_of_lt_of_le h1 ha) (fun h2 => Nat.le_trans hb h2)

private lemma pk_rem_step {rem rem1 c1 c2 cTot : ℕ}
    (hsum : c1 + c2 ≤ cTot) (hrem : cTot ≤ rem) (hr1 : rem - c1 ≤ rem1) : c2 ≤ rem1 := by omega

private lemma pk_rem_fin3 {rem r1 r2 r3 c1 c2 c3 cTot : ℕ}
    (hsum : c1 + (c2 + c3) ≤ cTot) (h1 : rem - c1 ≤ r1) (h2 : r1 - c2 ≤ r2)
    (h3 : r2 - c3 ≤ r3) : rem - cTot ≤ r3 := by omega

private lemma pk_hp_chain {hp1 hp0 h1 rest t : ℕ}
    (h : hp1 ≤ hp0 + h1) (ht : hp0 + (h1 + rest) ≤ t) : hp1 + rest ≤ t := by omega

private lemma pk_half_lt {w x : ℕ} (hx : x < 2 ^ (w - 1)) : x < 2 ^ w :=
  Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1))

private lemma pk_300_lt {w : ℕ} (hw : 9 ≤ w) : 300 < 2 ^ w :=
  Nat.lt_of_lt_of_le (by decide : 300 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma pk_w_le_sq (c w : ℕ) : c * (w + 1) ≤ c * (w + 1) ^ 2 := by
  rw [sq, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)

private lemma pk_lin_w {a b : ℕ} (h : a ≤ b) (w : ℕ) : a * w + b ≤ b * (w + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right w h) b

private lemma pk_c_w (c w : ℕ) : c ≤ c * (w + 1) :=
  Nat.le_mul_of_pos_right c (Nat.succ_pos w)

private lemma pk_add_w {x y a b w : ℕ} (hx : x ≤ a * (w + 1)) (hy : y ≤ b * (w + 1)) :
    x + y ≤ (a + b) * (w + 1) := by
  rw [Nat.add_mul]; exact Nat.add_le_add hx hy

private lemma pk_mul_w (k : ℕ) {x a w : ℕ} (hx : x ≤ a * (w + 1)) :
    k * x ≤ (k * a) * (w + 1) := by
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hx

private lemma pk_planUnitCost_le (m w : ℕ) :
    packPlanUnitCost m w ≤ packPlanUnitCost m 0 * (w + 1) := by
  have hco : packPlanCdOutUCost m w ≤ packPlanCdOutUCost m 0 * (w + 1) := by
    dsimp only [packPlanCdOutUCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_mul_w _ (pk_lin_w (by decide) w)) (pk_c_w _ w)
  have hci : packPlanCdInUCost w ≤ packPlanCdInUCost 0 * (w + 1) := by
    dsimp only [packPlanCdInUCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_lin_w (by decide) w
  have hch : packPlanCdInHCost m w ≤ packPlanCdInHCost m 0 * (w + 1) := by
    dsimp only [packPlanCdInHCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_lin_w (by decide) w) (pk_mul_w _ (pk_add_w hci (pk_c_w _ w)))
  have hcx : packPlanCdXCost m w ≤ packPlanCdXCost m 0 * (w + 1) := by
    dsimp only [packPlanCdXCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_add_w (pk_lin_w (by decide) w)
      (pk_mul_w _ (pk_add_w hco (pk_c_w _ w)))) (pk_mul_w _ (pk_add_w hch (pk_c_w _ w)))
  have hp3 : packPlanPhase3BCost m w ≤ packPlanPhase3BCost m 0 * (w + 1) := by
    dsimp only [packPlanPhase3BCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_lin_w (by decide) w) (pk_mul_w _ (pk_lin_w (by decide) w))
  have hs01 : packPlanSites01Cost m w ≤ packPlanSites01Cost m 0 * (w + 1) := by
    dsimp only [packPlanSites01Cost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_add_w (pk_c_w _ w)
      (pk_mul_w _ (pk_add_w (pk_lin_w (by decide) w) (pk_c_w _ w))))
      (pk_mul_w _ (pk_add_w (pk_lin_w (by decide) w) (pk_c_w _ w)))
  have hs2 : packPlanSites2Cost m w ≤ packPlanSites2Cost m 0 * (w + 1) := by
    dsimp only [packPlanSites2Cost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_c_w _ w) (pk_mul_w _ (pk_lin_w (by decide) w))
  have hs3 : packPlanSites3Cost m w ≤ packPlanSites3Cost m 0 * (w + 1) := by
    dsimp only [packPlanSites3Cost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_c_w _ w) (pk_mul_w _ (pk_lin_w (by decide) w))
  have hsp : packPlanSitePairsCost m w ≤ packPlanSitePairsCost m 0 * (w + 1) := by
    dsimp only [packPlanSitePairsCost]
    exact pk_add_w (pk_add_w (pk_add_w (pk_c_w _ w) hs01) hs2) hs3
  have hsl : packPlanSupListCost m w ≤ packPlanSupListCost m 0 * (w + 1) := by
    dsimp only [packPlanSupListCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_c_w _ w) (pk_mul_w _ (pk_lin_w (by decide) w))
  have hsd : packPlanScanDemCost m w ≤ packPlanScanDemCost m 0 * (w + 1) := by
    dsimp only [packPlanScanDemCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_c_w _ w) (pk_mul_w _ (pk_lin_w (by decide) w))
  have hsr : packPlanSiteRowsCost m w ≤ packPlanSiteRowsCost m 0 * (w + 1) := by
    dsimp only [packPlanSiteRowsCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_lin_w (by decide) w) (pk_mul_w _ (pk_lin_w (by decide) w))
  have hsm : packPlanSlotMapCost m w ≤ packPlanSlotMapCost m 0 * (w + 1) := by
    dsimp only [packPlanSlotMapCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_c_w _ w) (pk_mul_w _ (pk_lin_w (by decide) w))
  have hp4 : packPlanPhase4BodyCost m w ≤ packPlanPhase4BodyCost m 0 * (w + 1) := by
    dsimp only [packPlanPhase4BodyCost]; simp only [Nat.mul_zero, Nat.zero_add]
    exact pk_add_w (pk_add_w (pk_add_w (pk_add_w (pk_add_w
      (pk_lin_w (by decide) w) hsp) (pk_mul_w 2 hsl)) (pk_mul_w 2 hsd)) hsr) (pk_mul_w 2 hsm)
  dsimp only [packPlanUnitCost]; simp only [Nat.mul_zero, Nat.zero_add]
  exact pk_add_w (pk_add_w (pk_add_w (pk_add_w
    (pk_c_w _ w) (pk_add_w hcx (pk_c_w _ w)))
    (pk_mul_w _ (pk_lin_w (by decide) w)))
    (pk_mul_w _ (pk_add_w hp3 (pk_c_w _ w))))
    (pk_mul_w _ (pk_add_w hp4 (pk_c_w _ w)))

private lemma pk_plan_heap_le {nX L'' m np sOps : ℕ} (hb : nX * 2 ^ L'' ≤ np) :
    packPlanHeapSz nX L'' m ≤ runCanonPackPlanHeapConst m * (np + sOps + 1) := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hbS : nX * 2 ^ L'' ≤ S := hb.trans (by dsimp only [S]; omega)
  refine (packPlanHeapSz_le_linear nX L'' m).trans ?_
  dsimp only [runCanonPackPlanHeapConst]
  exact (Nat.add_le_add (Nat.le_mul_of_pos_right 12 hS1)
    (Nat.mul_le_mul_right _ hbS)).trans_eq (by ring)

private lemma pk_plan_cost_le {nX L'' m np sOps w : ℕ} (hb : nX * 2 ^ L'' ≤ np) :
    packPlanCost nX L'' m w ≤ runCanonPackPlanCostConst m * (np + sOps + 1) * (w + 1) := by
  let S := np + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hbS : nX * 2 ^ L'' ≤ S := hb.trans (by dsimp only [S]; omega)
  refine (packPlanCost_le_linear nX L'' m w).trans ?_
  have a0 : 600 * w + 7350 ≤ 7350 * (w + 1) * S :=
    (pk_lin_w (by decide) w).trans (Nat.le_mul_of_pos_right _ hS1)
  have a1 : nX * 2 ^ L'' * packPlanUnitCost m w ≤ S * (packPlanUnitCost m 0 * (w + 1)) :=
    Nat.mul_le_mul hbS (pk_planUnitCost_le m w)
  dsimp only [runCanonPackPlanCostConst]
  exact (Nat.add_le_add a0 a1).trans_eq (by ring)

private lemma pk_subst_sz_le {numV1 numΓ sO4 v1K gK Opre np sOps : ℕ}
    (hV1 : numV1 ≤ v1K * np) (hG : numΓ ≤ gK * np) (hO : sO4 ≤ sOps + Opre * np) :
    numV1 + 0 + numΓ + sO4 + 1 ≤ (v1K + gK + Opre + 2) * (np + sOps + 1) := by
  let S := np + sOps + 1
  have hnS : np ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have t1 : numV1 ≤ v1K * S := hV1.trans (Nat.mul_le_mul_left _ hnS)
  have t2 : numΓ ≤ gK * S := hG.trans (Nat.mul_le_mul_left _ hnS)
  have t3 : sO4 ≤ (Opre + 1) * S := by
    have hs : sOps ≤ S := by dsimp only [S]; omega
    exact (hO.trans (Nat.add_le_add hs (Nat.mul_le_mul_left Opre hnS))).trans_eq (by ring)
  rw [Nat.add_zero]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 t2) t3) hS1).trans_eq (by ring)

private lemma pk_deg_parts (m : ℕ) :
    runCanonPackPreDegConst m ≤ runCanonPackDegConst m ∧
    runCanonPackPostDegConst m ≤ runCanonPackDegConst m ∧
    canonPackDeg4 m ≤ runCanonPackDegConst m ∧
    canonPackDeg5 m ≤ runCanonPackDegConst m := by
  have h45 : canonPackDeg4 m ≤ canonPackDeg5 m := Nat.le_add_right _ _
  have hF1 : 1 ≤ canonPackF6 m := by dsimp only [canonPackF6]; omega
  have h56 : canonPackDeg5 m ≤ canonPackDeg6 m := Nat.le_mul_of_pos_left _ hF1
  dsimp only [runCanonPackDegConst, runCanonPackPostDegConst, canonPackDeg7]
  omega

private lemma pk_pre_wire_le (EB0 : ExplicitLaneSymBlockParams) (m maxW maxHid : ℕ) :
    runCanonPackPreWireConst m * (maxW + maxHid + 1) ≤
      runCanonPackWireConst EB0 m * ((maxW + 1) ^ 3 + maxHid) := by
  have h1 : 1 ≤ maxW + 1 := Nat.succ_pos maxW
  have hc : maxW + 1 ≤ (maxW + 1) ^ 3 := by
    calc maxW + 1 = (maxW + 1) * 1 * 1 := by ring
      _ ≤ (maxW + 1) * (maxW + 1) * (maxW + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h1
      _ = (maxW + 1) ^ 3 := by ring
  exact Nat.mul_le_mul (Nat.le_add_right _ _) (by omega)

private lemma pk_base6_range (EB : ExplicitLaneSymBlockParams) {lib0 hp0 : ℕ}
    (h300 : 300 ≤ lib0) (hend : diagStaticEnd EB lib0 ≤ hp0) :
    300 ≤ diagBase6 EB lib0 ∧
      diagBase6 EB lib0 + (diagS1SixWords EB (diagBase6 EB lib0)).length ≤ hp0 := by
  have h1 : (diagS1SixWords EB (diagBase6 EB lib0)).length = (diagS1SixWords EB 0).length :=
    s1StaticWords_length_eq _ _ _ _
  rw [h1]
  dsimp only [diagBase6, diagStaticEnd, diagStaticSize] at hend ⊢
  omega

private lemma pk_pc_mid {w pc pc1 : ℕ} {s1 s2 s3 : MemStmt}
    (hpc : pc + 5 * (compileMemStmt w (.seq s1 (.seq s2 s3))).instrCount < 2 ^ w)
    (hpc1 : pc1 = pc + 5 * (compileMemStmt w s1).instrCount) :
    pc1 + 5 * (compileMemStmt w s2).instrCount < 2 ^ w := by
  dsimp only [compileMemStmt, RStmt.instrCount] at hpc; omega

private lemma pk_K2 (EB : ExplicitLaneSymBlockParams) (m maxArgs : ℕ) :
    runCanonPackV1K m ≤ runCanonPackSubstHeapConst EB m maxArgs ∧
    runCanonPackGammaK m + 2 ^ m ≤ runCanonPackSubstHeapConst EB m maxArgs ∧
    24 * runCanonPackGammaK m ≤ runCanonPackSubstHeapConst EB m maxArgs := by
  dsimp only [runCanonPackSubstHeapConst]
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  omega

private lemma pk_heapConst_pos (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀) (maxArgs : ℕ) :
    1 ≤ runCanonPackHeapConst EB r maxArgs := by
  dsimp only [runCanonPackHeapConst, runCanonPackSetupHeapConst, runCanonPackPlanHeapConst]
  exact le_trans (by decide : 1 ≤ 12)
    ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))

private lemma pk_lt_of_heap {x c K S hp0 B : ℕ}
    (hx : x ≤ c * S) (hc : c ≤ K) (hEnd : hp0 + K * S < B) : x < B :=
  Nat.lt_of_le_of_lt ((hx.trans (Nat.mul_le_mul_right S hc)).trans (Nat.le_add_left _ hp0)) hEnd

private lemma pk_pc_frame {wm wm' : ℕ → ℕ} {colP phiP hp0 : ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    (hPC : PackColorMem wm colP phiP cf hd hL)
    (hc3 : 300 ≤ colP) (hce : colP + cf.nX ≤ hp0)
    (hp3 : 300 ≤ phiP) (hpe : phiP + cf.nX ≤ hp0)
    (hmem : ∀ x, 300 ≤ x → x < hp0 → wm' x = wm x) :
    PackColorMem wm' colP phiP cf hd hL :=
  packColorMem_frame hPC
    (fun x h1 h2 => hmem x (Nat.le_trans hc3 h1) (Nat.lt_of_lt_of_le h2 hce))
    (fun x h1 h2 => hmem x (Nat.le_trans hp3 h1) (Nat.lt_of_lt_of_le h2 hpe))

/-! ### Shared setup runner (`PackPre` + `PackPlan` + `dvTblPtr := dvSixTbl`) -/

section

attribute [local irreducible]
  applyFlatStep flatStep_merge flatStep_padZero flatStep_refine flatStep_toLane flatStep_subst
  CanonSlots.merge CanonSlots.padZero CanonSlots.refine CanonSlots.subst laneCanonSlots
  canonChooseLayout survSet canonSurvTypesList LanePackSetup.padCount
  canonPack6Children canonPackSites0 filterSubList
  packPhase1PosEquiv packPieceEquiv packNonDemEquiv
  mergeExtArcList mergeExtArcEquiv substArcEquiv Fintype.card

private lemma pk_eval_setup {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB : ExplicitLaneSymBlockParams) (r : Fin EB.s₀)
    (cf : CanonCfg) (L'' : ℕ)
    (hd : cf.G.d = 2 ^ degExp r.val) (hL : cf.G.L = lanePackBits (degExp r.val) + L'')
    (b : cf.G.Arc → ℕ) {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : LaneFactors cf.G b} (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {bBitsS bBitsE maxArgs numPos sumOps maxW maxHid hpLo hp0 eqPtr basePtr rem : ℕ}
    {wm om : ℕ → ℕ}
    (hwm : ∀ z, wm z < 2 ^ w) (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hNP : cf.G.numPos ≤ numPos) (hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps)
    (hArgs2 : 2 ≤ maxArgs) (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_h : maxArgs < 2 ^ (w - 1)) (hW : maxWidth b ≤ maxW)
    (hHid : ∀ v, (C.p v).numHid ≤ maxHid)
    (h2L_h : 2 ^ cf.G.L < 2 ^ (w - 1))
    (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
    (hs1_w : s1FrameSize six_site_net EB.Esix.P < 2 ^ w)
    (hDeg_h : runCanonPackDegConst (degExp r.val) < 2 ^ (w - 1))
    (hPreW_w : runCanonPackPreWireConst (degExp r.val) * (maxW + maxHid + 1) < 2 ^ w)
    (hEq300 : 300 ≤ eqPtr) (hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
    (hEq : CanonEquivMemOK EB eqPtr wm)
    (hS : SymGraphMem wm cf b C hpLo)
    (hEqPtr : wm dvEqTblPtr = eqPtr) (hSixTbl : wm dvSixTbl = basePtr) (hHp : wm dvHeap = hp0)
    (hEnd : hp0 + runCanonPackSetupHeapConst (degExp r.val) maxArgs *
      (numPos + sumOps + 1) < 2 ^ w)
    (hrem : runCanonPackSetupCostConst (degExp r.val) maxArgs *
      (numPos + sumOps + 1) * (w + 1) ≤ rem) :
    let m := degExp r.val
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b; let Rz := fun a => (EB.Esix.R a).toOuterWireRealization
    let hd_pos : 0 < cf.G.d := hd ▸ Nat.two_pow_pos m
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let S4 := canonPackS4 P S
    let C4 := canonPackC4 P b lib 2 heqLib hLibOK C
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc (hRunCanonPackSetup EB r bBitsS bBitsE maxArgs hpLo) wm om rem =
        some (wm', om, rem') ∧
      rem - runCanonPackSetupCostConst m maxArgs * (numPos + sumOps + 1) * (w + 1) ≤ rem' ∧
      (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + runCanonPackSetupHeapConst m maxArgs * (numPos + sumOps + 1) ∧
      wm' dvTblPtr = basePtr ∧ wm' dvColArrPtr = hp0 ∧ wm' dvPhiArrPtr = hp0 + cf.nX ∧
      hp0 + 2 * cf.nX ≤ wm' dvHeap ∧
      PackColorMem wm' hp0 (hp0 + cf.nX) cf hd hL ∧
      SymGraphGeomMem wm' cf b 300 (wm' dvHeap) ∧
      FGMem wm' (wm' dvCurFg) S4 cV1 cA3 300 (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numV1 ≤ wm' dvHeap ∧
      OpsArrMem (sh := (P.phase3b S).shape) wm' (wm' dvCurOpsPtr) numV1 cV1 C4 300 (wm' dvHeap) ∧
      SubstPlanMem wm' (wm' dvPlanPtr) (wm' dvHeap) sixSiteRatSpec EB.Esix
        (packPieceEquiv P cf.eX) (canonPieceDem P S) S4 (canonPackPlacement P Rz S).toDummy
        (canonPackSupOut P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supSrc)
        (fun p => canonPackInc_mem P S S4 p six_site_net.supSrc)
        (canonPackSupIn P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supDst)
        (fun p => canonPackInc_mem P S S4 p six_site_net.supDst)
        (canonPackDemU P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demSrc)
        (fun p => canonPackInc_mem P S S4 p six_site_net.demSrc)
        (canonPackDemW P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demDst)
        (fun p => canonPackInc_mem P S S4 p six_site_net.demDst)
        (canonPackSites P S S4) cV1 cA3 (packNonDemEquiv P Rz S)
        bBitsS bBitsE (canonPackDeg5 m) maxArgs ∧
      (∀ v, ∀ op ∈ (C4.p v).ops, op.argsLen ≤ maxArgs) ∧
      (∑ k : Fin numV1, (C4.p (cV1 k)).ops.length ≤
        sumOps + runCanonPackPreOpsConst m * numPos) ∧
      (∀ x, 32 ≤ x → x ∉ runCanonPackSetupClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro m P S Rz hd_pos cV1 cA1 cA3 S4 C4 numV1
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := h300.trans hHp0
  let Sz := numPos + sumOps + 1
  obtain ⟨hV0, hbase, _, _, _, _⟩ := runCanonPack_sizes_le cf hd hL hNP
  have hdp := pk_deg_parts m
  let H1 := runCanonPackPreHeapConst m maxArgs * Sz
  let H2 := runCanonPackPlanHeapConst m * Sz
  let C1 := runCanonPackPreCostConst m maxArgs * Sz * (w + 1)
  let C2 := runCanonPackPlanCostConst m * Sz * (w + 1)
  let C3 := 100 * Sz * (w + 1)
  have hHsp : H1 + H2 = runCanonPackSetupHeapConst m maxArgs * Sz := by
    dsimp only [H1, H2, runCanonPackSetupHeapConst]; ring
  have hCsp : C1 + (C2 + C3) = runCanonPackSetupCostConst m maxArgs * Sz * (w + 1) := by
    dsimp only [C1, C2, C3, runCanonPackSetupCostConst]; ring
  have hH1_le := runCanonPackPreHeapSz_le m numPos sumOps maxArgs
  have hC1_le := runCanonPackPreCost_le m numPos sumOps maxArgs w
  have hH2_le : packPlanHeapSz cf.nX L'' m ≤ H2 := pk_plan_heap_le hbase
  have hC2_le : packPlanCost cf.nX L'' m w ≤ C2 := pk_plan_cost_le hbase
  have hC3_le : 100 ≤ C3 :=
    (Nat.le_mul_of_pos_right 100 (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  -- Step 1: PackPre
  obtain ⟨w1, r1, ev1, hr1_raw, hw1_lt, h01, h1_hi_raw, h1_col, h1_phi, h1_cp2, hPC1, hG1,
      hFG1, hO1_3, hO1_e, hOps1, hA4, hO4, _, hf1⟩ :=
    evalMemStmt_hRunCanonPackPre (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b heqLib hLibOK C h300 hHp0 hV0 hSumOps hArgs2 hArgsC hW hHid h2L_h
      (Nat.lt_of_le_of_lt hdp.1 hDeg_h) hArgs_h hPreW_w
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left
        (hH1_le.trans ((Nat.le_add_right _ _).trans_eq hHsp)) hp0) hEnd)
      hS hHp hwm (hC1_le.trans (((Nat.le_add_right _ _).trans_eq hCsp).trans hrem))
  let hp1 := w1 dvHeap; have h1_300 := h0_300.trans h01
  have h1_hi : hp1 ≤ hp0 + H1 := h1_hi_raw.trans (Nat.add_le_add_left hH1_le hp0)
  have hr1 : rem - C1 ≤ r1 := (Nat.sub_le_sub_left hC1_le rem).trans hr1_raw
  have hr1_ok : C2 + C3 ≤ r1 := pk_rem_step hCsp.le hrem hr1
  have h1_mem : ∀ x, 300 ≤ x → x < hp0 → w1 x = wm x := fun x a b =>
    hf1 x (Nat.le_trans (by decide) a) (pk_notMem_ge300 (fun y hy => (pk_pre_ok y hy).2.1) a)
      (Or.inl b)
  have h1_k : ∀ s, 32 ≤ s → s < 300 → s ∈ pkPreKeep → w1 s = wm s := fun s a b hk =>
    hf1 s a (fun hm => (pk_pre_ok s hm).2.2 hk) (Or.inl (Nat.lt_of_lt_of_le b h0_300))
  have hEq1 : CanonEquivMemOK EB eqPtr w1 := canonEquivMemOK_frame hEq fun x a b =>
    h1_mem x (hEq300.trans a) (Nat.lt_of_lt_of_le b hEqEnd)
  have hG1' : SymGraphGeomMem w1 cf b 300 hp1 := runCanonPack_geomMem_mono h300 le_rfl hG1
  have hcol_hi : hp0 + cf.nX ≤ hp1 :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left cf.nX (by decide : 0 < 2)) hp0).trans h1_cp2
  have hphi_3 : 300 ≤ hp0 + cf.nX := h0_300.trans (Nat.le_add_right _ _)
  have hphi_hi : hp0 + cf.nX + cf.nX ≤ hp1 := by
    rw [Nat.add_assoc, ← Nat.two_mul]; exact h1_cp2
  have hE1 : hp1 + H2 ≤ hp0 + runCanonPackSetupHeapConst m maxArgs * Sz :=
    pk_hp_chain h1_hi (by rw [hHsp])
  -- Step 2: PackPlan
  obtain ⟨w2, r2, planPtr, planEnd, ev2, hr2_raw, hw2_lt, h1_pp, h2_pe, h2_hi_raw, h2_pl,
      hSP2, hf2⟩ :=
    evalMemStmt_hBuildPackPlan (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB r cf L'' hd hL hd_pos b hw1_lt le_rfl h1_300
      (Nat.lt_of_le_of_lt ((Nat.add_le_add_left hH2_le hp1).trans hE1) hEnd)
      hG1' hPC1 h1_col h1_phi h0_300 hcol_hi hphi_3 hphi_hi hFG1 rfl
      hEq1 ((h1_k _ (by decide) (by decide) (by decide)).trans hEqPtr)
      hEq300 (hEqEnd.trans h01) rfl
      (Nat.lt_of_le_of_lt hbS_w Nat.lt_two_pow_self)
      (Nat.lt_of_le_of_lt hbE_w Nat.lt_two_pow_self)
      (pk_half_lt (Nat.lt_of_le_of_lt hdp.2.2.2 hDeg_h))
      (pk_half_lt hArgs_h) hs1_w (hC2_le.trans ((Nat.le_add_right _ _).trans hr1_ok))
  have h12 : hp1 ≤ planEnd := h1_pp.trans ((Nat.le_add_right _ 12).trans hSP2.range_hdr.2)
  have h2_hi : planEnd ≤ hp0 + runCanonPackSetupHeapConst m maxArgs * Sz :=
    (h2_hi_raw.trans (Nat.add_le_add_left hH2_le hp1)).trans hE1
  have hr2 : r1 - C2 ≤ r2 := (Nat.sub_le_sub_left hC2_le r1).trans hr2_raw
  have hr2_ok : C3 ≤ r2 := pk_rem_step le_rfl hr1_ok hr2
  -- Step 3: dvTblPtr := dvSixTbl
  obtain ⟨w3, r3, ev3, hr3_raw, hw3_lt, h3_tbl, hf3⟩ :=
    runCanonPack_eval_assign_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvTblPtr dvSixTbl (by decide) (by decide) hw2_lt (hC3_le.trans hr2_ok)
  have hr3 : r2 - C3 ≤ r3 := (Nat.sub_le_sub_left hC3_le r2).trans hr3_raw
  have h3_mem : ∀ x, 300 ≤ x → w3 x = w2 x := fun x a =>
    hf3 x (Nat.le_trans (by decide) a)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : dvTblPtr < 300) a))
  have h31_mem : ∀ x, 300 ≤ x → x < hp1 → w3 x = w1 x := fun x a b =>
    (h3_mem x a).trans (hf2 x (Nat.le_trans (by decide) a)
      (pk_notMem_ge300 (fun y hy => (pk_plan_ok y hy).2.1) a) (Or.inl b))
  have h2_k : ∀ s, 32 ≤ s → s < 300 → s ∈ pkPlanKeep → w2 s = w1 s := fun s a b hk =>
    hf2 s a (fun hm => (pk_plan_ok s hm).2.2 hk) (Or.inl (Nat.lt_of_lt_of_le b h1_300))
  have h3_hp : w3 dvHeap = planEnd := (hf3 _ (by decide) (by decide)).trans h2_pe.symm
  have h3_pl : w3 dvPlanPtr = planPtr := (hf3 _ (by decide) (by decide)).trans h2_pl
  have h3_fg : w3 dvCurFg = w1 dvCurFg :=
    (hf3 _ (by decide) (by decide)).trans (h2_k _ (by decide) (by decide) (by decide))
  have h3_ops : w3 dvCurOpsPtr = w1 dvCurOpsPtr :=
    (hf3 _ (by decide) (by decide)).trans (h2_k _ (by decide) (by decide) (by decide))
  have hG3 : SymGraphGeomMem w3 cf b 300 planEnd := by
    refine runCanonPack_geomMem_frame hG1' h12 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ h31_mem <;>
      exact (hf3 _ (by decide) (by decide)).trans (h2_k _ (by decide) (by decide) (by decide))
  have hFG3 : FGMem w3 (w3 dvCurFg) S4 cV1 cA3 300 planEnd :=
    h3_fg.symm ▸ fgMem_mono le_rfl h12 (fgMem_frame hFG1 h31_mem)
  have hOps3 : OpsArrMem (sh := (P.phase3b S).shape) w3 (w3 dvCurOpsPtr) numV1 cV1 C4
      300 planEnd :=
    h3_ops.symm ▸ opsArrMem_mono (sh := (P.phase3b S).shape) cV1 le_rfl h12
      (opsArrMem_frame (sh := (P.phase3b S).shape) cV1 hOps1
        (fun x a b => h31_mem x (hO1_3.trans a) (Nat.lt_of_lt_of_le b hO1_e)) h31_mem)
  have hSP3 := substPlanMem_frame hSP2 (fun x a _ => h3_mem x a)
  refine ⟨w3, r3,
    hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2 ev3),
    pk_rem_fin3 hCsp.le hr1 hr2 hr3, hw3_lt,
    h3_hp.symm ▸ (h01.trans h12), h3_hp.symm ▸ h2_hi,
    h3_tbl.trans ((h2_k _ (by decide) (by decide) (by decide)).trans
      ((h1_k _ (by decide) (by decide) (by decide)).trans hSixTbl)),
    (hf3 _ (by decide) (by decide)).trans
      ((h2_k _ (by decide) (by decide) (by decide)).trans h1_col),
    (hf3 _ (by decide) (by decide)).trans
      ((h2_k _ (by decide) (by decide) (by decide)).trans h1_phi),
    h3_hp.symm ▸ (h1_cp2.trans h12),
    pk_pc_frame hPC1 h0_300 hcol_hi hphi_3 hphi_hi h31_mem,
    h3_hp.symm ▸ hG3, h3_hp.symm ▸ hFG3,
    h3_ops.symm ▸ hO1_3, h3_hp.symm ▸ (h3_ops.symm ▸ (hO1_e.trans h12)),
    h3_hp.symm ▸ hOps3, h3_hp.symm ▸ (h3_pl.symm ▸ hSP3), hA4, hO4,
    fun x hx hnot hrg => ?_⟩
  rw [h3_hp] at hrg
  have hn1 : x ∉ runCanonPackPreClobs := fun hm => hnot (List.mem_append_left _ hm)
  have hr_ := fun hm => hnot (List.mem_append_right _ hm)
  have hn2 : x ∉ packPlanClobs := fun hm => hr_ (List.mem_append_left _ hm)
  have hn3 : x ≠ dvTblPtr := fun hm => hr_ (List.mem_append_right _ (List.mem_singleton.mpr hm))
  exact (hf3 x hx hn3).trans ((hf2 x hx hn2 (pk_rg_widen hrg h01 le_rfl)).trans
    (hf1 x hx hn1 (pk_rg_widen hrg le_rfl h12)))

/-! ### Main accepting and rejecting theorems for `hRunCanonPack` -/

lemma evalMemStmt_hRunCanonPack {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB0 : ExplicitLaneSymBlockParams) (r : Fin EB0.s₀)
    (cf : CanonCfg) (L'' : ℕ)
    (hd : cf.G.d = 2 ^ degExp r.val) (hL : cf.G.L = lanePackBits (degExp r.val) + L'')
    (b : cf.G.Arc → ℕ)
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a' => (EB0.Esix.R a').toOuterWireRealization) (packDummy b))
    {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < (compileLib (S1Inst.s1Lib EB0.Esix.P)).length),
      lib[initLib.length + basicLibLen + i]? = some (compileLib (S1Inst.s1Lib EB0.Esix.P))[i])
    {F : LaneFactors cf.G b} (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 lib0 eqPtr cp ce rem : ℕ}
    {wm om : ℕ → ℕ} :
    let EB := bridge_normalizeExplicitParams EB0
    let m := degExp r.val
    let P := canonPackSetup cf.G hd hL cf.eX
    let a := canonPieceDem P (packDummy b)
    let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let τp := canonPackStep m L'' EB.hC₀ (fun a' => (EB0.Esix.R a').toOuterWireRealization)
    (_hwm : ∀ z, wm z < 2 ^ w) → (_h300 : 300 ≤ hpLo) → (_hHp0 : hpLo ≤ hp0) →
    (_hNP : cf.G.numPos ≤ numPos) → (_hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps) →
    (_hArgs2 : 2 ≤ maxArgs) → (_hArgs6 : EB0.Esix.Csym ≤ maxArgs) →
    (_hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs) →
    (_hArgs_h : maxArgs < 2 ^ (w - 1)) →
    (_hW : maxWidth b ≤ maxW) → (_hHid : ∀ v, (C.p v).numHid ≤ maxHid) →
    (_h2L_h : 2 ^ cf.G.L < 2 ^ (w - 1)) →
    (_hbS_w : bBitsS ≤ w) → (_hbE_w : bBitsE ≤ w) →
    (_hs1_w : s1FrameSize six_site_net EB0.Esix.P < 2 ^ w) →
    (_hDeg_h : runCanonPackDegConst m < 2 ^ (w - 1)) →
    (_hWires_w : runCanonPackWireConst EB0 m * ((maxW + 1) ^ 3 + maxHid) < 2 ^ w) →
    (_hScore_w : runCanonPackScoreConst m (EB0.Esix.C0_nat : ℝ) * numPos *
      (maxW + 1) ^ 2 < 2 ^ w) →
    (_hEO : S1EmitOK sixSiteRatSpec EB0.Esix (initLib.length + basicLibLen) w
      (2 * maxW + 1) maxWc) →
    (_h300_lib0 : 300 ≤ lib0) → (_hStatEnd : diagStaticEnd EB lib0 ≤ hp0) →
    (_hStat : StaticPackMemOK EB lib0 (diagBase6 EB lib0) (diagBaseD EB lib0)
      (diagSixIdxP EB lib0) (diagDIdxP EB lib0) (diagDeg4P EB lib0) wm) →
    (_hEq300 : 300 ≤ eqPtr) → (_hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0) →
    (_hEq : CanonEquivMemOK EB eqPtr wm) →
    (_hS : SymGraphMem wm cf b C hpLo) →
    (_hcp300 : 300 ≤ cp) → (_hcp_le : cp ≤ ce) → (_hce_hp0 : ce ≤ hp0) →
    (_hW_slot : wm dvW = w) → (_hEqPtr : wm dvEqTblPtr = eqPtr) →
    (_hSixTbl : wm dvSixTbl = diagBase6 EB lib0) →
    (_hCP : wm dvChoicePtr = cp) → (_hCE : wm dvChoiceEnd = ce) → (_hHp : wm dvHeap = hp0) →
    (_hAllGood : ∀ γ : Fin numΓ, substIterGood sixSiteRatSpec EB0.Esix
      (packPieceEquiv P cf.eX) a wm cp ce bBitsS bBitsE γ) →
    (_hChoiceEq : ∀ γ : Fin numΓ,
      let q := decodeSubstChoice wm cp bBitsS bBitsE (Fintype.card six_site_net.E) γ.val
      (ι (packPieceEquiv P cf.eX γ)).1 = (q.1, fun e => q.2 (eIdx six_site_net e))) →
    (_hEnd : hp0 + runCanonPackHeapSz EB r numPos sumOps maxArgs < 2 ^ (w - 1)) →
    (_hrem : runCanonPackCost EB r numPos sumOps maxArgs w ≤ rem) →
    ∃ (wm' : ℕ → ℕ) (rem' : ℕ),
      evalMemStmt w R A u Dc (hRunCanonPack EB r bBitsS bBitsE maxArgs hpLo) wm om rem =
        some (wm', om, rem') ∧
      rem - runCanonPackCost EB r numPos sumOps maxArgs w ≤ rem' ∧
      (∀ z, wm' z < 2 ^ w) ∧ hp0 ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hp0 + runCanonPackHeapSz EB r numPos sumOps maxArgs ∧
      wm' dvChoicePtr = cp + numΓ * (bBitsS + Fintype.card six_site_net.E * bBitsE) ∧
      SymGraphMem wm' (τp.next cf ⟨hd, hL⟩ b ι) (τp.b' cf ⟨hd, hL⟩ b ι)
        (canonPackCompileAux cf m L'' hd hL b EB0.Esix.R _ rfl ι
          lib 2 (initLib.length + basicLibLen) heqLib hLibOK hLib₆ C) hpLo ∧
      (∀ x, 32 ≤ x → x ∉ runCanonPackClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro EB m P a numΓ τp
    hwm h300 hHp0 hNP hSumOps hArgs2 hArgs6 hArgsC hArgs_h hW hHid h2L_h hbS_w hbE_w
    hs1_w hDeg_h hWires_w hScore_w hEO h300_lib0 hStatEnd hStat hEq300 hEqEnd hEq hS
    hcp300 hcp_le hce_hp0 hW_slot hEqPtr hSixTbl hCP hCE hHp hAllGood hChoiceEq hEnd hrem
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := h300.trans hHp0
  have hEnd_w := pk_half_lt hEnd
  obtain ⟨hB3, hBe⟩ := pk_base6_range EB h300_lib0 hStatEnd
  let Sz := numPos + sumOps + 1
  let H1 := runCanonPackSetupHeapConst m maxArgs * Sz
  let H2 := runCanonPackSubstHeapConst EB m maxArgs * Sz
  let H3 := runCanonPackPostHeapConst m EB.Esix.Csym maxArgs * Sz
  let C1 := runCanonPackSetupCostConst m maxArgs * Sz * (w + 1) ^ 2
  let C2 := runCanonPackSubstCostConst EB m maxArgs * Sz * (w + 1) ^ 2
  let C3 := runCanonPackPostCostConst m EB.Esix.Csym maxArgs * Sz * (w + 1) ^ 2
  have hHsp : H1 + (H2 + H3) = runCanonPackHeapSz EB r numPos sumOps maxArgs := by
    dsimp only [H1, H2, H3, runCanonPackHeapSz, runCanonPackHeapConst, m, Sz]; ring
  have hCsp : C1 + (C2 + C3) = runCanonPackCost EB r numPos sumOps maxArgs w := by
    dsimp only [C1, C2, C3, runCanonPackCost, runCanonPackCostConst, m, Sz]; ring
  have hC1_lin := pk_w_le_sq (runCanonPackSetupCostConst m maxArgs * Sz) w
  have hE0 : hp0 + (H1 + (H2 + H3)) ≤ hp0 + runCanonPackHeapSz EB r numPos sumOps maxArgs := by
    rw [hHsp]
  -- Stage 1: Setup (PackPre + PackPlan + dvTblPtr := dvSixTbl)
  obtain ⟨w1, r1, ev1, hr1_raw, hw1_lt, h01, h1_hi, h1_tbl, h1_col, h1_phi, h1_cp2,
      hPC1, hG1, hFG1, hO1_3, hO1_e, hOps1, hSP1, hA4, hO4, hf1⟩ :=
    pk_eval_setup (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB r cf L'' hd hL b heqLib hLibOK C hwm h300 hHp0 hNP hSumOps hArgs2 hArgsC hArgs_h
      hW hHid h2L_h hbS_w hbE_w hs1_w hDeg_h
      (Nat.lt_of_le_of_lt (pk_pre_wire_le EB0 m maxW maxHid) hWires_w)
      hEq300 hEqEnd hEq hS hEqPtr hSixTbl hHp
      (Nat.lt_of_le_of_lt ((Nat.add_le_add_left (Nat.le_add_right _ _) hp0).trans hE0) hEnd_w)
      (hC1_lin.trans (((Nat.le_add_right _ _).trans_eq hCsp).trans hrem))
  let hp1 := w1 dvHeap; have h1_300 := h0_300.trans h01
  have hE1 := pk_hp_chain h1_hi hE0
  have hr1 : rem - C1 ≤ r1 := (Nat.sub_le_sub_left hC1_lin rem).trans hr1_raw
  have hr1_ok : C2 + C3 ≤ r1 := pk_rem_step hCsp.le hrem hr1
  have h1_mem : ∀ x, 300 ≤ x → x < hp0 → w1 x = wm x := fun x p q =>
    hf1 x (Nat.le_trans (by decide) p) (pk_notMem_ge300 (fun y hy => (pk_setup_ok y hy).2.1) p)
      (Or.inl q)
  have h1_k : ∀ s, 32 ≤ s → s < 300 → s ∈ pkPreKeep → w1 s = wm s := fun s p q hk =>
    hf1 s p (fun hm => (pk_setup_ok s hm).2.2 hk) (Or.inl (Nat.lt_of_lt_of_le q h0_300))
  have hS1_1 : S1MemOK sixSiteRatSpec EB0.Esix (initLib.length + basicLibLen)
      (diagBase6 EB lib0) w1 :=
    s1MemOK_of_frame hStat.s1SixOK fun x p q =>
      h1_mem x (hB3.trans p) (Nat.lt_of_lt_of_le q hBe)
  have htape1 : ∀ x, cp ≤ x → x < ce → w1 x = wm x := fun x p q =>
    h1_mem x (hcp300.trans p) (Nat.lt_of_lt_of_le q hce_hp0)
  -- Stage 2: Move 5 (hBuildSubst (eC 2))
  let S := packDummy b; let Rz := fun a' => (EB0.Esix.R a').toOuterWireRealization
  let S4 := canonPackS4 P S
  let hd_pos : 0 < cf.G.d := hd ▸ Nat.two_pow_pos m
  let cV1 := packPhase1PosEquiv P cf.eX
  let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
  let cA3 := packPhase3ArcEquiv P S cf.eX cA1
  let C4 := canonPackC4 P b lib 2 heqLib hLibOK C
  let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' + (cf.nX * 2 ^ cf.G.L + numΓ * 2)
  obtain ⟨hV0, _, _, hGm, hV1, _⟩ := runCanonPack_sizes_le cf hd hL hNP
  have hnS : numPos ≤ Sz := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hsz_sub := pk_subst_sz_le hV1 hGm hO4
  let sO4 := ∑ k : Fin numV1, (C4.p (cV1 k)).ops.length
  have hSubH : buildSubstHeapSz sixSiteRatSpec EB0.Esix numV1 0 numΓ
      (canonPackDeg4 m) (canonPackDeg5 m) maxArgs sO4 ≤ H2 :=
    (costBd_buildSubstHeapSz_le _ _ _ _ _ _ _ _ _).trans
      (((Nat.mul_le_mul_left _ hsz_sub).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right Sz (Nat.le_add_right _ _)))
  have hSubC : buildSubstCost sixSiteRatSpec EB0.Esix numV1 0 numΓ
      (canonPackDeg4 m) (canonPackDeg5 m) maxArgs sO4 bBitsS bBitsE w (eC 2) ≤ C2 :=
    (costBd_buildSubstCost_le _ _ _ _ _ _ _ _ _ 2 hbS_w hbE_w).trans
      (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ hsz_sub).trans_eq (Nat.mul_assoc _ _ _).symm))
  have hEnd2_h : hp1 + H2 < 2 ^ (w - 1) :=
    Nat.lt_of_le_of_lt ((Nat.add_le_add_left (Nat.le_add_right _ _) hp1).trans hE1) hEnd
  have hA3_le : numΓ + (packNonTTList P S cA1).length ≤
      (runCanonPackGammaK m + 2 ^ m) * numPos := by
    have h1 : (packNonTTList P S cA1).length ≤ cf.nX * 2 ^ cf.G.L * cf.G.d :=
      (packNonTTList_length_le P S cA1).trans_eq (packPre_mergeExtArcList_length cf P b hd_pos)
    have h2 : cf.nX * 2 ^ cf.G.L * cf.G.d ≤ 2 ^ m * numPos := by
      rw [hd, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hV0
    exact (Nat.add_le_add hGm (h1.trans h2)).trans_eq (by ring)
  have hNA'_le : 3 * (0 + numΓ * Fintype.card six_site_net.E) ≤
      24 * runCanonPackGammaK m * Sz := by
    have hc : Fintype.card six_site_net.E = 8 := Fintype.card_fin 8
    rw [hc, Nat.zero_add]
    exact (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right 8
      (hGm.trans (Nat.mul_le_mul_left _ hnS)))).trans_eq (by ring)
  have hK2 := pk_K2 EB m maxArgs
  have hce_w : ce + 1 < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add hce_hp0
      (Nat.mul_pos (pk_heapConst_pos EB r maxArgs) (Nat.succ_pos _))) hEnd_w
  have hdp := pk_deg_parts m
  have hdg := canonPack_deg_bounds P (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts
    b EB0.Esix.R ι false
  have hPostW_w : runCanonPackPostWireConst m EB0.Esix.Csym (EB0.Esix.C0_nat : ℝ) *
      ((maxW + 1) ^ 3 + maxHid) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) hWires_w
  have hC5w := (runCanonPack_all_bounds cf hd hL b EB.hC₀ EB0.Esix.R ι
    (initLib.length + basicLibLen) heqLib hLibOK hLib₆ C
    hNP hSumOps hW hHid hArgs2 hArgs6 hArgsC).1
  obtain ⟨w2, r2, ev2, hr2_raw, hFG2, hO2_3, hO2_e, hOps2, h2_cp, h12, h2_hi_raw, hA5, hf2⟩ :=
    evalMemStmt_hBuildSubst (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw sixSiteRatSpec EB0.Esix (packPieceEquiv P cf.eX) a S4
      (canonPackPlacement P Rz S).toDummy ι
      (canonPackSupOut P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supSrc)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supSrc)
      (canonPackSupIn P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supDst)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supDst)
      (canonPackDemU P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demSrc)
      (fun p => canonPackInc_mem P S S4 p six_site_net.demSrc)
      (canonPackDemW P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demDst)
      (fun p => canonPackInc_mem P S S4 p six_site_net.demDst)
      (canonPackSites P S S4) (canonPackSites_nodup P S S4) (canonPackSites_mem P S S4)
      cV1 cA3 (packNonDemEquiv P Rz S) lib 2 heqLib hLibOK hLib₆
      (eC 2) (by simp [HExpr.depth]) trivial C4
      (fun γ i => (canonPack_pieceDem_le P b γ i).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hW) 1))
      hEO hS1_1 hFG1 hOps1 hSP1 hB3 (hBe.trans h01) le_rfl h1_300 le_rfl hO1_3 hO1_e le_rfl
      hcp300 hcp_le hce_w (hce_hp0.trans h01) hbS_w hbE_w
      (fun p => ⟨hdg.2.2.2.2.2.2.2.2.1 p, hdg.2.2.2.2.2.2.2.2.2.1 p⟩)
      (fun p => ⟨hdg.2.2.2.2.2.2.2.2.2.2.2.1 p, hdg.2.2.2.2.2.2.2.2.2.2.2.2.1 p⟩)
      hA4 ⟨hArgs6, hArgs2⟩
      (Nat.lt_of_le_of_lt hdp.2.2.1 hDeg_h) (Nat.lt_of_le_of_lt hdp.2.2.2 hDeg_h) hArgs_h
      (pk_lt_of_heap (hV1.trans (Nat.mul_le_mul_left _ hnS)) hK2.1 hEnd2_h)
      (pk_lt_of_heap (hA3_le.trans (Nat.mul_le_mul_left _ hnS)) hK2.2.1 hEnd2_h)
      (pk_lt_of_heap hNA'_le hK2.2.2 hEnd2_h)
      (fun p => Nat.lt_of_le_of_lt (hC5w p) hPostW_w)
      (pk_half_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hSubH hp1) hEnd2_h))
      h1_tbl ((h1_k _ (by decide) (by decide) (by decide)).trans hW_slot) rfl rfl rfl rfl
      ((h1_k _ (by decide) (by decide) (by decide)).trans hCP)
      ((h1_k _ (by decide) (by decide) (by decide)).trans hCE)
      (fun _ _ => ⟨trivial, by
        simp only [evalHExpr, ramWordMask, Nat.mod_eq_of_lt
          (Nat.lt_trans (by decide : 2 < 300) (pk_300_lt hw))]⟩)
      hw1_lt
      (fun γ => (costBd_substIterGood_iff _ _ _ _ γ htape1).mpr (hAllGood γ))
      (fun γ => by
        dsimp only
        rw [costBd_decodeSubstChoice_congr (hAllGood γ).1 htape1]
        exact hChoiceEq γ)
      (hSubC.trans ((Nat.le_add_right _ _).trans hr1_ok))
  have hw2_lt := (evalMemStmt_props w R A u Dc hw1 r1 _ w1 om w2 om r2 ev2 hw1_lt).2
  let hp2 := w2 dvHeap; have h2_300 := h1_300.trans h12; have h02 := h01.trans h12
  have h2_hi : hp2 ≤ hp1 + H2 := h2_hi_raw.trans (Nat.add_le_add_left hSubH hp1)
  have hE2 := pk_hp_chain h2_hi hE1
  have hr2 : r1 - C2 ≤ r2 := (Nat.sub_le_sub_left hSubC r1).trans hr2_raw
  have hr2_ok : C3 ≤ r2 := pk_rem_step le_rfl hr1_ok hr2
  have h2_mem : ∀ x, 300 ≤ x → x < hp1 → w2 x = w1 x := fun x p q =>
    hf2 x (Nat.le_trans (by decide) p) (pk_notMem_ge300 (fun y hy => (pk_subst_ok y hy).2.1) p)
      (Or.inl q)
  have h2_k : ∀ s, 32 ≤ s → s < 300 → s ∈ pkSubstKeep → w2 s = w1 s := fun s p q hk =>
    hf2 s p (fun hm => (pk_subst_ok s hm).2.2 hk) (Or.inl (Nat.lt_of_lt_of_le q h1_300))
  have hG2 : SymGraphGeomMem w2 cf b 300 hp2 := by
    refine runCanonPack_geomMem_frame hG1 h12 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ h2_mem <;>
      exact h2_k _ (by decide) (by decide) (by decide)
  have hcol_hi : hp0 + cf.nX ≤ hp1 :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left cf.nX (by decide : 0 < 2)) hp0).trans h1_cp2
  have hphi_3 : 300 ≤ hp0 + cf.nX := h0_300.trans (Nat.le_add_right _ _)
  have hphi_hi : hp0 + cf.nX + cf.nX ≤ hp1 := by
    rw [Nat.add_assoc, ← Nat.two_mul]; exact h1_cp2
  have hPC2 := pk_pc_frame hPC1 h0_300 hcol_hi hphi_3 hphi_hi h2_mem
  have h2L''_h : 2 ^ L'' < 2 ^ (w - 1) :=
    Nat.lt_of_le_of_lt (by
      rw [hL]; exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)) h2L_h
  have hC3_lin := pk_w_le_sq (runCanonPackPostCostConst m EB.Esix.Csym maxArgs * Sz) w
  -- Stage 3: Post (Layout + Moves 6-9)
  obtain ⟨w3, r3, ev3, hr3_raw, hw3_lt, h23, h3_hi, hSym3, hf3⟩ :=
    evalMemStmt_hRunCanonPackPost (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw cf hd hL b EB.hC₀ EB0.Esix.R ι (initLib.length + basicLibLen)
      heqLib hLibOK hLib₆ C hw2_lt h300 (hHp0.trans h02) hNP hSumOps hW hHid
      hArgs2 hArgs6 hArgsC hA5 hArgs_h h2L''_h (Nat.lt_of_le_of_lt hdp.2.1 hDeg_h)
      hPostW_w hScore_w ⟨h0_300, hcol_hi.trans h12⟩ ⟨hphi_3, hphi_hi.trans h12⟩
      hG2 hPC2 hFG2 hO2_3 hO2_e hOps2
      ((h2_k _ (by decide) (by decide) (by decide)).trans h1_col)
      ((h2_k _ (by decide) (by decide) (by decide)).trans h1_phi)
      rfl (Nat.lt_of_le_of_lt hE2 hEnd) (hC3_lin.trans hr2_ok)
  have hr3 : r2 - C3 ≤ r3 := (Nat.sub_le_sub_left hC3_lin r2).trans hr3_raw
  have h3_cp : w3 dvChoicePtr = cp + numΓ * (bBitsS + Fintype.card six_site_net.E * bBitsE) :=
    (hf3 _ (by decide) (fun hm => (runCanonPackPostClobs_ok _ hm).2.2 (by decide))
      (Or.inl (Nat.lt_of_lt_of_le (by decide) h2_300))).trans h2_cp
  refine ⟨w3, r3,
    hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2 ev3),
    pk_rem_fin3 hCsp.le hr1 hr2 hr3, hw3_lt, h02.trans h23, h3_hi.trans hE2,
    h3_cp, hSym3, fun x hx hnot hrg => ?_⟩
  have hn1 : x ∉ runCanonPackSetupClobs := fun hm => hnot (List.mem_append_left _ hm)
  have hr_ := fun hm => hnot (List.mem_append_right _ hm)
  have hn2 : x ∉ buildSubstClobs := fun hm => hr_ (List.mem_append_left _ hm)
  have hn3 : x ∉ runCanonPackPostClobs := fun hm => hr_ (List.mem_append_right _ hm)
  exact (hf3 x hx hn3 (pk_rg_widen hrg h02 le_rfl)).trans
    ((hf2 x hx hn2 (pk_rg_widen hrg h01 h23)).trans
      (hf1 x hx hn1 (pk_rg_widen hrg le_rfl (h12.trans h23))))

lemma evalRStmt_hRunCanonPack_reject {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB0 : ExplicitLaneSymBlockParams) (r : Fin EB0.s₀)
    (cf : CanonCfg) (L'' : ℕ)
    (hd : cf.G.d = 2 ^ degExp r.val) (hL : cf.G.L = lanePackBits (degExp r.val) + L'')
    (b : cf.G.Arc → ℕ) {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : LaneFactors cf.G b} (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 lib0 eqPtr cp ce : ℕ}
    (sm : SeqMachine) (rk rem : ℕ) :
    let EB := bridge_normalizeExplicitParams EB0
    let m := degExp r.val
    let P := canonPackSetup cf.G hd hL cf.eX
    let a := canonPieceDem P (packDummy b)
    let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    (_hp : sm.padded = false) → (_hh : sm.halted = none) → (_hz : sm.regs rZeroReg = 0) →
    (_hwm : ∀ z, sm.workMem z < 2 ^ w) → (_h300 : 300 ≤ hpLo) → (_hHp0 : hpLo ≤ hp0) →
    (_hNP : cf.G.numPos ≤ numPos) → (_hSumOps : ∑ v : cf.G.Pos, (C.p v).ops.length ≤ sumOps) →
    (_hArgs2 : 2 ≤ maxArgs) → (_hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs) →
    (_hArgs_h : maxArgs < 2 ^ (w - 1)) →
    (_hW : maxWidth b ≤ maxW) → (_hHid : ∀ v, (C.p v).numHid ≤ maxHid) →
    (_h2L_h : 2 ^ cf.G.L < 2 ^ (w - 1)) →
    (_hbS_w : bBitsS ≤ w) → (_hbE_w : bBitsE ≤ w) →
    (_hs1_w : s1FrameSize six_site_net EB0.Esix.P < 2 ^ w) →
    (_hDeg_h : runCanonPackDegConst m < 2 ^ (w - 1)) →
    (_hWires_w : runCanonPackWireConst EB0 m * ((maxW + 1) ^ 3 + maxHid) < 2 ^ w) →
    (_hEO : S1EmitOK sixSiteRatSpec EB0.Esix (initLib.length + basicLibLen) w
      (2 * maxW + 1) maxWc) →
    (_h300_lib0 : 300 ≤ lib0) → (_hStatEnd : diagStaticEnd EB lib0 ≤ hp0) →
    (_hStat : StaticPackMemOK EB lib0 (diagBase6 EB lib0) (diagBaseD EB lib0)
      (diagSixIdxP EB lib0) (diagDIdxP EB lib0) (diagDeg4P EB lib0) sm.workMem) →
    (_hEq300 : 300 ≤ eqPtr) → (_hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0) →
    (_hEq : CanonEquivMemOK EB eqPtr sm.workMem) →
    (_hS : SymGraphMem sm.workMem cf b C hpLo) →
    (_hcp300 : 300 ≤ cp) → (_hcp_le : cp ≤ ce) → (_hce_hp0 : ce ≤ hp0) →
    (_hW_slot : sm.workMem dvW = w) → (_hEqPtr : sm.workMem dvEqTblPtr = eqPtr) →
    (_hSixTbl : sm.workMem dvSixTbl = diagBase6 EB lib0) →
    (_hCP : sm.workMem dvChoicePtr = cp) → (_hCE : sm.workMem dvChoiceEnd = ce) →
    (_hHp : sm.workMem dvHeap = hp0) →
    (_hBad : ¬ ∀ γ : Fin numΓ, substIterGood sixSiteRatSpec EB0.Esix
      (packPieceEquiv P cf.eX) a sm.workMem cp ce bBitsS bBitsE γ) →
    (_hEnd : hp0 + runCanonPackHeapSz EB r numPos sumOps maxArgs < 2 ^ (w - 1)) →
    (_hrem : runCanonPackCost EB r numPos sumOps maxArgs w ≤ rem) →
    (_hpc : sm.pc + 5 * (compileMemStmt w
      (hRunCanonPack EB r bBitsS bBitsE maxArgs hpLo)).instrCount < 2 ^ w) →
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hRunCanonPack EB r bBitsS bBitsE maxArgs hpLo)) sm rk rem = none := by
  intro EB m P a numΓ
    hp hh hz hwm h300 hHp0 hNP hSumOps hArgs2 hArgsC hArgs_h hW hHid h2L_h hbS_w hbE_w
    hs1_w hDeg_h hWires_w hEO h300_lib0 hStatEnd hStat hEq300 hEqEnd hEq hS
    hcp300 hcp_le hce_hp0 hW_slot hEqPtr hSixTbl hCP hCE hHp hBad hEnd hrem hpc
  have hw2 : 2 ≤ w := Nat.le_trans (by decide) hw
  have h0_300 : 300 ≤ hp0 := h300.trans hHp0
  have h300_w : 300 ≤ 2 ^ w := (pk_300_lt hw).le
  have hEnd_w := pk_half_lt hEnd
  obtain ⟨hB3, hBe⟩ := pk_base6_range EB h300_lib0 hStatEnd
  let Sz := numPos + sumOps + 1
  let H1 := runCanonPackSetupHeapConst m maxArgs * Sz
  let H2 := runCanonPackSubstHeapConst EB m maxArgs * Sz
  let H3 := runCanonPackPostHeapConst m EB.Esix.Csym maxArgs * Sz
  let C1 := runCanonPackSetupCostConst m maxArgs * Sz * (w + 1) ^ 2
  let C2 := runCanonPackSubstCostConst EB m maxArgs * Sz * (w + 1) ^ 2
  let C3 := runCanonPackPostCostConst m EB.Esix.Csym maxArgs * Sz * (w + 1) ^ 2
  have hHsp : H1 + (H2 + H3) = runCanonPackHeapSz EB r numPos sumOps maxArgs := by
    dsimp only [H1, H2, H3, runCanonPackHeapSz, runCanonPackHeapConst, m, Sz]; ring
  have hCsp : C1 + (C2 + C3) = runCanonPackCost EB r numPos sumOps maxArgs w := by
    dsimp only [C1, C2, C3, runCanonPackCost, runCanonPackCostConst, m, Sz]; ring
  have hC1_lin := pk_w_le_sq (runCanonPackSetupCostConst m maxArgs * Sz) w
  have hE0 : hp0 + (H1 + (H2 + H3)) ≤ hp0 + runCanonPackHeapSz EB r numPos sumOps maxArgs := by
    rw [hHsp]
  obtain ⟨w1, r1, ev1, hr1_raw, hw1_lt, h01, h1_hi, h1_tbl, _, _, _,
      _, _, _, _, _, _, hSP1, _, _, hf1⟩ :=
    pk_eval_setup (R := R) (A := A) (u := u) (Dc := Dc) (om := sm.outMem)
      hw EB r cf L'' hd hL b heqLib hLibOK C hwm h300 hHp0 hNP hSumOps hArgs2 hArgsC hArgs_h
      hW hHid h2L_h hbS_w hbE_w hs1_w hDeg_h
      (Nat.lt_of_le_of_lt (pk_pre_wire_le EB0 m maxW maxHid) hWires_w)
      hEq300 hEqEnd hEq hS hEqPtr hSixTbl hHp
      (Nat.lt_of_le_of_lt ((Nat.add_le_add_left (Nat.le_add_right _ _) hp0).trans hE0) hEnd_w)
      (hC1_lin.trans (((Nat.le_add_right _ _).trans_eq hCsp).trans hrem))
  refine hReject_seq_right hw2 _ _
    (hRunCanonPackSetup_allSlotsLt w (Nat.le_trans (by decide) h300_w) h300_w
      EB r bBitsS bBitsE maxArgs hpLo)
    sm rk rem hwm hp hh hz hpc ev1 fun m1 r1' rem1 hp1 hh1 hz1 hpc1 hwm1 _ hrem1 _ => ?_
  refine wiring_hReject_seq_left _ _ m1 r1' rem1 ?_
  have h1_mem : ∀ x, 300 ≤ x → x < hp0 → w1 x = sm.workMem x := fun x p q =>
    hf1 x (Nat.le_trans (by decide) p) (pk_notMem_ge300 (fun y hy => (pk_setup_ok y hy).2.1) p)
      (Or.inl q)
  have h1_k : ∀ s, 32 ≤ s → s < 300 → s ∈ pkPreKeep → w1 s = sm.workMem s := fun s p q hk =>
    hf1 s p (fun hm => (pk_setup_ok s hm).2.2 hk) (Or.inl (Nat.lt_of_lt_of_le q h0_300))
  have hS1_1 : S1MemOK sixSiteRatSpec EB0.Esix (initLib.length + basicLibLen)
      (diagBase6 EB lib0) w1 :=
    s1MemOK_of_frame hStat.s1SixOK fun x p q =>
      h1_mem x (hB3.trans p) (Nat.lt_of_lt_of_le q hBe)
  have htape1 : ∀ x, cp ≤ x → x < ce → w1 x = sm.workMem x := fun x p q =>
    h1_mem x (hcp300.trans p) (Nat.lt_of_lt_of_le q hce_hp0)
  have hBad1 : ¬ ∀ γ : Fin numΓ, substIterGood sixSiteRatSpec EB0.Esix
      (packPieceEquiv P cf.eX) a w1 cp ce bBitsS bBitsE γ :=
    fun h => hBad fun γ => (costBd_substIterGood_iff _ _ _ _ γ htape1).mp (h γ)
  obtain ⟨_, _, _, hGm, hV1, _⟩ := runCanonPack_sizes_le cf hd hL hNP
  let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' + (cf.nX * 2 ^ cf.G.L + numΓ * 2)
  have hsz_sub := pk_subst_sz_le (Opre := runCanonPackPreOpsConst m) (sOps := sumOps)
    hV1 hGm (Nat.zero_le _)
  have hP1H : buildSubstPass1HeapSz sixSiteRatSpec EB0.Esix numΓ ≤ H2 :=
    (costBd_buildSubstPass1HeapSz_le sixSiteRatSpec EB0.Esix numV1 0 numΓ
      (canonPackDeg4 m) (canonPackDeg5 m) maxArgs 0).trans
      ((costBd_buildSubstHeapSz_le _ _ _ _ _ _ _ _ _).trans
        (((Nat.mul_le_mul_left _ hsz_sub).trans_eq (Nat.mul_assoc _ _ _).symm).trans
          (Nat.mul_le_mul_right Sz (Nat.le_add_right _ _))))
  have hSubC : buildSubstCost sixSiteRatSpec EB0.Esix numV1 0 numΓ
      (canonPackDeg4 m) (canonPackDeg5 m) maxArgs 0 bBitsS bBitsE w (eC 2) ≤ C2 :=
    (costBd_buildSubstCost_le _ _ _ _ _ _ _ _ _ 2 hbS_w hbE_w).trans
      (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ hsz_sub).trans_eq (Nat.mul_assoc _ _ _).symm))
  have hE1 := pk_hp_chain h1_hi hE0
  have hEnd_p1 : w1 dvHeap + buildSubstPass1HeapSz sixSiteRatSpec EB0.Esix numΓ < 2 ^ w :=
    Nat.lt_of_le_of_lt ((Nat.add_le_add_left (hP1H.trans (Nat.le_add_right _ _)) _).trans hE1)
      hEnd_w
  have hce_w : ce + 1 < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add hce_hp0
      (Nat.mul_pos (pk_heapConst_pos EB r maxArgs) (Nat.succ_pos _))) hEnd_w
  have hr1 : rem - C1 ≤ r1 := (Nat.sub_le_sub_left hC1_lin rem).trans hr1_raw
  have hr_sub := (hSubC.trans ((Nat.le_add_right _ _).trans
    (pk_rem_step hCsp.le hrem hr1))).trans hrem1
  let S := packDummy b; let Rz := fun a' => (EB0.Esix.R a').toOuterWireRealization
  let S4 := canonPackS4 P S
  let hd_pos : 0 < cf.G.d := hd ▸ Nat.two_pow_pos m
  let cV1 := packPhase1PosEquiv P cf.eX
  let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos) cV1 P.phase1Map
  exact evalRStmt_hBuildSubst_reject (R := R) (A := A) (u := u) (Dc := Dc)
    hw sixSiteRatSpec EB0.Esix (packPieceEquiv P cf.eX) a S4
    (canonPackPlacement P Rz S).toDummy
    (canonPackSupOut P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supSrc)
    (fun p => canonPackInc_mem P S S4 p six_site_net.supSrc)
    (canonPackSupIn P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.supDst)
    (fun p => canonPackInc_mem P S S4 p six_site_net.supDst)
    (canonPackDemU P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demSrc)
    (fun p => canonPackInc_mem P S S4 p six_site_net.demSrc)
    (canonPackDemW P S S4) (fun p => canonPackInc_nodup P S S4 p six_site_net.demDst)
    (fun p => canonPackInc_mem P S S4 p six_site_net.demDst)
    (canonPackSites P S S4) cV1 (packPhase3ArcEquiv P S cf.eX cA1) (packNonDemEquiv P Rz S)
    (eC 2) (fun γ i => (canonPack_pieceDem_le P b γ i).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hW) 1))
    m1 r1' rem1 (hwm1.symm ▸ hSP1) hB3 (hBe.trans h01) le_rfl hEnd_p1 hEO (hwm1.symm ▸ hS1_1)
    hbS_w hbE_w (hwm1.symm ▸ hw1_lt) hp1 hh1 hz1
    ((congrFun hwm1 dvTblPtr).trans h1_tbl)
    ((congrFun hwm1 dvW).trans ((h1_k _ (by decide) (by decide) (by decide)).trans hW_slot))
    (congrFun hwm1 dvPlanPtr) (congrFun hwm1 dvHeap)
    ((congrFun hwm1 dvChoicePtr).trans ((h1_k _ (by decide) (by decide) (by decide)).trans hCP))
    ((congrFun hwm1 dvChoiceEnd).trans ((h1_k _ (by decide) (by decide) (by decide)).trans hCE))
    hcp300 hce_w hcp_le (hce_hp0.trans h01) (hwm1.symm ▸ hBad1) 0 hr_sub
    (pk_pc_mid hpc hpc1)

end

end MemStmtDiag

end Superlinear.CompressionBridge
