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

public import Superlinear.CompressionBridge.CompressionDiagTie
public import Superlinear.CompressionBridge.CompressionDiagRestPlan
public import Superlinear.CompressionBridge.CompressionDiagSubst
public import Superlinear.CompressionBridge.CompressionDiagCostBounds
public import Superlinear.CompressionBridge.CompressionDiagWiringAux

/-!
# Compression-to-Diag RAM (Random-Access Machine) Prefix Driver for `canonRest`

Composes `hBuildTie`, `hBuildRestPlan`, `dvTblPtr := dvDTbl`, `hBuildSubst (eC 2)`, and
`dvNextFg := dvCurFg` into `hRunCanonRestPre`, covering Moves 1-2 of `canonRestCompilePtw`
(both the accepting `evalMemStmt` path and the rejecting `evalRStmt` path), and exports
closed-form heap/cost bounds plus shared wire, operation-count, and `SymGraphGeomMem`
framing lemmas for `CompressionDiagRest`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Program, clobbers, and closed-form constants -/

/-- Setup prefix of `hRunCanonRest`: Move 1 (`hBuildTie`), `SubstPlanMem` construction
(`hBuildRestPlan`), and loading `dvTblPtr := dvDTbl`. -/
noncomputable def hRunCanonRestSetup (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxArgs : ℕ) : MemStmt :=
  mSeqList [
    hBuildTie EB.kD initLib.length,
    hBuildRestPlan EB bBitsS bBitsE (1 + 10 * 2 ^ EB.kD) maxArgs,
    hAssign dvTblPtr (eV dvDTbl) ]

/-- Moves 1-2 of `hRunCanonRest`, saving the post-substitution FG (Factor Graph) pointer in
`dvNextFg` for `hBuildRestToLaneParams`. -/
noncomputable def hRunCanonRestPre (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxArgs : ℕ) : MemStmt :=
  .seq (hRunCanonRestSetup EB bBitsS bBitsE maxArgs)
    (.seq (hBuildSubst (eC 2)) (hAssign dvNextFg (eV dvCurFg)))

def runCanonRestSetupClobs : List ℕ :=
  buildTieClobs ++ restPlanClobs ++ [dvTblPtr]

def runCanonRestPreClobs : List ℕ :=
  runCanonRestSetupClobs ++ buildSubstClobs ++ [dvNextFg]

def runCanonRestTieHeapConst (kD maxArgs : ℕ) : ℕ :=
  let D := 2 ^ kD
  44 + 105 * D + (7 + 2 * maxArgs)

def runCanonRestPlanHeapConst (EB : ExplicitLaneSymBlockParams) : ℕ :=
  let D := 2 ^ EB.kD
  25 * (D * D) + 137 * D + 12

noncomputable def runCanonRestSubstHeapConst (EB : ExplicitLaneSymBlockParams)
    (maxArgs : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  costBdSubstHeapConst (deg4RatSpec EB.Dg (two_pow_pos_nat EB.kD) EB.H_nat) EB.ED
    (1 + 2 * D) (1 + 10 * D) maxArgs * (4 + 4 * D)

def runCanonRestSetupHeapConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  runCanonRestTieHeapConst EB.kD maxArgs + runCanonRestPlanHeapConst EB

noncomputable def runCanonRestPreHeapConst (EB : ExplicitLaneSymBlockParams)
    (maxArgs : ℕ) : ℕ :=
  runCanonRestSetupHeapConst EB maxArgs + runCanonRestSubstHeapConst EB maxArgs

def runCanonRestTieCostConst (kD maxArgs : ℕ) : ℕ :=
  let D := 2 ^ kD
  20100 + 18180 * D + 3200 * (2 + 2 * D) * (2 + 2 * D) +
    6400 * (maxArgs + 1) * (2 + 4 * D)

def runCanonRestPlanCostConst (EB : ExplicitLaneSymBlockParams) : ℕ :=
  let D := 2 ^ EB.kD
  (80 + 435 * D + 103 * (D * D)) * 250

def runCanonRestSetupCostConst (EB : ExplicitLaneSymBlockParams) (maxArgs : ℕ) : ℕ :=
  runCanonRestTieCostConst EB.kD maxArgs + runCanonRestPlanCostConst EB + 100

noncomputable def runCanonRestSubstCostConst (EB : ExplicitLaneSymBlockParams)
    (maxArgs : ℕ) : ℕ :=
  let D := 2 ^ EB.kD
  costBdSubstCostConst (deg4RatSpec EB.Dg (two_pow_pos_nat EB.kD) EB.H_nat) EB.ED
    (1 + 2 * D) (1 + 10 * D) maxArgs * (4 + 4 * D)

noncomputable def runCanonRestPreCostConst (EB : ExplicitLaneSymBlockParams)
    (maxArgs : ℕ) : ℕ :=
  runCanonRestSetupCostConst EB maxArgs + runCanonRestSubstCostConst EB maxArgs + 100

noncomputable def runCanonRestPreHeapSz (EB : ExplicitLaneSymBlockParams)
    (numPos sumOps maxArgs : ℕ) : ℕ :=
  runCanonRestPreHeapConst EB maxArgs * (numPos + sumOps + 1)

noncomputable def runCanonRestPreCost (EB : ExplicitLaneSymBlockParams)
    (numPos sumOps maxArgs w : ℕ) : ℕ :=
  runCanonRestPreCostConst EB maxArgs * (numPos + sumOps + 1) * (w + 1) ^ 2

/-- Constant controlling all intermediate `numIn + numHid` and `nBits + τ` bounds in
`canonRestCompilePtw` (at `bridge_normalizeExplicitParams EB0`). -/
noncomputable def runCanonRestWireConst (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let D := 2 ^ EB0.kD
  let Wc := restWidthConst EB0.kD (EB0.H_nat : ℝ) (EB0.ED.C0_nat : ℝ)
  let Hc := canonRestHc EB0.kD (EB0.H_nat : ℝ) (EB0.ED.C0_nat : ℝ) EB0.ED.Csym
  4 * Hc + 3 * (1 + 10 * D) * Wc + 2 * (1 + 2 * D) * D + 2 * D

/-! ### Syntactic and instruction-count lemmas -/

lemma hRunCanonRestSetup_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (bBitsS bBitsE maxArgs : ℕ) :
    (hRunCanonRestSetup EB bBitsS bBitsE maxArgs).AllSlotsLt (2 ^ w) := by
  have h294 : 294 ≤ 2 ^ w := Nat.le_trans (by decide) h300
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hBuildTie_allSlotsLt w h32 h294 EB.kD initLib.length
  · exact hBuildRestPlan_allSlotsLt w h32 h294 EB bBitsS bBitsE (1 + 10 * 2 ^ EB.kD) maxArgs
  · exact hAssign_allSlotsLt w dvTblPtr (eV dvDTbl)
      (Nat.lt_of_lt_of_le (by decide : dvTblPtr < 300) h300) h32
      (by simp [HExpr.depth])
      ⟨by decide, Nat.lt_of_lt_of_le (by decide : dvDTbl < 300) h300⟩

lemma hRunCanonRestPre_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (bBitsS bBitsE maxArgs : ℕ) :
    (hRunCanonRestPre EB bBitsS bBitsE maxArgs).AllSlotsLt (2 ^ w) :=
  ⟨hRunCanonRestSetup_allSlotsLt w h32 h300 EB bBitsS bBitsE maxArgs,
   hBuildSubst_allSlotsLt w (eC 2) h32 h300 (by simp [HExpr.depth]) trivial,
   hAssign_allSlotsLt w dvNextFg (eV dvCurFg)
     (Nat.lt_of_lt_of_le (by decide : dvNextFg < 300) h300) h32
     (by simp [HExpr.depth])
     ⟨by decide, Nat.lt_of_lt_of_le (by decide : dvCurFg < 300) h300⟩⟩

lemma hRunCanonRestSetup_maxConst {Bnd : ℕ} (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxArgs : ℕ)
    (h60 : 60 < Bnd)
    (hs1 : s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P < Bnd)
    (hdeg : 1 + 10 * 2 ^ EB.kD < Bnd)
    (hbS : bBitsS < Bnd) (hbE : bBitsE < Bnd) (hmA : maxArgs < Bnd) :
    (hRunCanonRestSetup EB bBitsS bBitsE maxArgs).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hBuildTie_maxConst EB.kD initLib.length (by omega) (by omega)
      (by rw [initLib_length]; omega)
  · exact hBuildRestPlan_maxConst EB bBitsS bBitsE (1 + 10 * 2 ^ EB.kD) maxArgs
      hs1 hbS hbE hdeg hmA
  · rw [hAssign_maxConst]; simp only [HExpr.maxConst]; omega

lemma hRunCanonRestPre_maxConst {Bnd : ℕ} (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxArgs : ℕ)
    (h60 : 60 < Bnd)
    (hs1 : s1FrameSize (deg4_matrix_net EB.Dg (two_pow_pos_nat EB.kD)) EB.ED.P < Bnd)
    (hdeg : 1 + 10 * 2 ^ EB.kD < Bnd)
    (hbS : bBitsS < Bnd) (hbE : bBitsE < Bnd) (hmA : maxArgs < Bnd) :
    (hRunCanonRestPre EB bBitsS bBitsE maxArgs).maxConst < Bnd := by
  dsimp only [hRunCanonRestPre, MemStmt.maxConst]
  refine max_lt (hRunCanonRestSetup_maxConst EB bBitsS bBitsE maxArgs h60 hs1 hdeg hbS hbE hmA)
    (max_lt ?_ ?_)
  · exact hBuildSubst_maxConst h60 (by dsimp only [s1HdrSize]; omega)
      (by simp only [HExpr.maxConst]; omega)
  · rw [hAssign_maxConst]; simp only [HExpr.maxConst]; omega

private lemma rpr_mSeq3_ic (s1 s2 s2' s3 : MemStmt)
    (h2 : (compileMemStmt 0 s2).instrCount = (compileMemStmt 0 s2').instrCount) :
    (compileMemStmt 0 (mSeqList [s1, s2, s3])).instrCount =
      (compileMemStmt 0 (mSeqList [s1, s2', s3])).instrCount := by
  rw [wiring_mSeqList_instrCount, wiring_mSeqList_instrCount]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2]

private lemma rpr_seq_ic (s1 s1' s2 : MemStmt)
    (h1 : (compileMemStmt 0 s1).instrCount = (compileMemStmt 0 s1').instrCount) :
    (compileMemStmt 0 (.seq s1 s2)).instrCount =
      (compileMemStmt 0 (.seq s1' s2)).instrCount := by
  dsimp only [compileMemStmt, RStmt.instrCount]; rw [h1]

lemma hRunCanonRestPre_instrCount (w : ℕ) (EB : ExplicitLaneSymBlockParams)
    (bBitsS bBitsE maxArgs : ℕ) :
    (compileMemStmt w (hRunCanonRestPre EB bBitsS bBitsE maxArgs)).instrCount =
      (compileMemStmt 0 (hRunCanonRestPre EB 0 0 0)).instrCount := by
  rw [wiring_compileMemStmt_instrCount_w w 0]
  have hp : (compileMemStmt 0
        (hBuildRestPlan EB bBitsS bBitsE (1 + 10 * 2 ^ EB.kD) maxArgs)).instrCount =
      (compileMemStmt 0
        (hBuildRestPlan EB 0 0 (1 + 10 * 2 ^ EB.kD) 0)).instrCount :=
    (hBuildRestPlan_instrCount 0 EB bBitsS bBitsE (1 + 10 * 2 ^ EB.kD) maxArgs).trans
      (hBuildRestPlan_instrCount 0 EB 0 0 (1 + 10 * 2 ^ EB.kD) 0).symm
  exact rpr_seq_ic _ _ _ (rpr_mSeq3_ic _ _ _ _ hp)

/-! ### Clobber safety and framing helpers -/

/-- Persistent slots plus `SymGraphGeomMem` scalar slots preserved by `hRunCanonRestPre`. -/
def runCanonRestPreKeepList : List ℕ :=
  [46, 164, 265, 52, 53, 202, 203, 201, 276, 205, 73, 74, 54, 55, 56, 57, 58, 59]

private lemma rpr_substClobs_all :
    buildSubstClobs.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ runCanonRestPreKeepList)) = true := by
  decide

lemma runCanonRest_buildSubstClobs_ok :
    ∀ x ∈ buildSubstClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ runCanonRestPreKeepList := by
  intro x hx
  have h := List.all_eq_true.mp rpr_substClobs_all x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma runCanonRestSetupClobs_ok :
    ∀ x ∈ runCanonRestSetupClobs,
      32 ≤ x ∧ x < 300 ∧ x ∉ runCanonRestPreKeepList ∧ x ≠ dvChoicePtr := by
  intro x hx
  dsimp only [runCanonRestSetupClobs] at hx
  rcases List.mem_append.mp hx with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · have ha := buildTieClobs_allowed x h1
      refine ⟨by omega, by omega, ?_, by dsimp only [dvChoicePtr]; omega⟩
      dsimp only [runCanonRestPreKeepList]
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · have ha := (restPlanClobs_mem_iff x).mp h2
      refine ⟨by omega, by omega, ?_, by dsimp only [dvChoicePtr]; omega⟩
      dsimp only [runCanonRestPreKeepList]
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · simp only [List.mem_singleton, dvTblPtr] at h3
    subst h3
    exact ⟨by decide, by decide, by decide, by decide⟩

lemma runCanonRestPreClobs_ok :
    ∀ x ∈ runCanonRestPreClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ runCanonRestPreKeepList := by
  intro x hx
  dsimp only [runCanonRestPreClobs] at hx
  rcases List.mem_append.mp hx with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨a, b, c, _⟩ := runCanonRestSetupClobs_ok x h1; exact ⟨a, b, c⟩
    · exact runCanonRest_buildSubstClobs_ok x h2
  · simp only [List.mem_singleton, dvNextFg] at h3
    subst h3
    exact ⟨by decide, by decide, by decide⟩

private lemma rpr_notMem_ge300 {xs : List ℕ} {x : ℕ}
    (hxs : ∀ y ∈ xs, y < 300) (hx : 300 ≤ x) : x ∉ xs :=
  fun hm => Nat.not_lt_of_ge hx (hxs x hm)

private lemma rpr_rg_widen {x a1 a2 b1 b2 : ℕ} (h : x < a1 ∨ b2 ≤ x)
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) : x < a2 ∨ b1 ≤ x :=
  h.imp (fun h1 => Nat.lt_of_lt_of_le h1 ha) (fun h2 => Nat.le_trans hb h2)

lemma runCanonRest_geomMem_frame {wm wm' : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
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

lemma runCanonRest_geomMem_mono {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {lo1 hi1 lo2 hi2 : ℕ} (h1 : lo2 ≤ lo1) (h2 : hi1 ≤ hi2)
    (hG : SymGraphGeomMem wm cf b lo1 hi1) : SymGraphGeomMem wm cf b lo2 hi2 :=
  ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, Nat.le_trans h1 hG.2.2.2.2.1,
   hG.2.2.2.2.2.1, Nat.le_trans hG.2.2.2.2.2.2.1 h2, hG.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2⟩

lemma runCanonRest_eval_assign_var {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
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

lemma runCanonRest_eval_assign_const {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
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

/-! ### Closed-form heap and cost inequalities -/

private lemma rpr_w_le_sq (c w : ℕ) : c * (w + 1) ≤ c * (w + 1) ^ 2 := by
  rw [sq, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)

private lemma rpr_tie_heap_le (kD np npCap sOps maxArgs : ℕ) (hnp : np ≤ npCap) :
    buildTieHeapSz kD np sOps maxArgs ≤
      runCanonRestTieHeapConst kD maxArgs * (npCap + sOps + 1) := by
  dsimp only [buildTieHeapSz, runCanonRestTieHeapConst]
  let D := 2 ^ kD; let S := npCap + sOps + 1
  have h1 : 4 + 4 * D ≤ (4 + 4 * D) * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : np * (40 + 101 * D) ≤ (40 + 101 * D) * S := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
  have h3 : (7 + 2 * maxArgs) * sOps ≤ (7 + 2 * maxArgs) * S :=
    Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans_eq (by ring)

private lemma rpr_plan_heap_le (EB : ExplicitLaneSymBlockParams)
    (nG npCap sOps : ℕ) (hnG : nG ≤ npCap) :
    restPlanHeapSz EB nG ≤ runCanonRestPlanHeapConst EB * (npCap + sOps + 1) := by
  dsimp only [restPlanHeapSz, runCanonRestPlanHeapConst]
  let D := 2 ^ EB.kD; let S := npCap + sOps + 1
  have h1 : 3 * (D * D) + 25 * D + 12 ≤ (3 * (D * D) + 25 * D + 12) * S :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : nG * (22 * (D * D) + 112 * D) ≤ (22 * (D * D) + 112 * D) * S := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

private lemma rpr_subst_sz_le {D np nG npCap sOps sOps1 : ℕ}
    (hnp : np ≤ npCap) (hnG : nG ≤ npCap) (hs1 : sOps1 ≤ 4 * D * np + sOps) :
    np + np + nG * 2 + sOps1 + 1 ≤ (4 + 4 * D) * (npCap + sOps + 1) := by
  let S := npCap + sOps + 1
  have a1 : np + np + nG * 2 + sOps + 1 ≤ 4 * S := by dsimp only [S]; omega
  have a2 : 4 * D * np ≤ 4 * D * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
  calc np + np + nG * 2 + sOps1 + 1
      ≤ np + np + nG * 2 + (4 * D * np + sOps) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_left hs1 _) 1
    _ = (np + np + nG * 2 + sOps + 1) + 4 * D * np := by ring
    _ ≤ 4 * S + 4 * D * S := Nat.add_le_add a1 a2
    _ = (4 + 4 * D) * S := by ring

private lemma rpr_tie_cost_le (kD np npCap sOps maxArgs w : ℕ) (hnp : np ≤ npCap) :
    buildTieCost kD np sOps maxArgs w ≤
      runCanonRestTieCostConst kD maxArgs * (npCap + sOps + 1) * (w + 1) ^ 2 := by
  dsimp only [buildTieCost, tieP1BodyCost, tieP3BodyCost, runCanonRestTieCostConst]
  let D := 2 ^ kD; let S := npCap + sOps + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hnpS : np ≤ S := by dsimp only [S]; omega
  have h0 : 180 * D + 300 * w + 4200 ≤ (180 * D + 4200) * S * (w + 1) := by
    have a : 180 * D + 300 * w + 4200 ≤ (180 * D + 4200) * (w + 1) := by
      have : 180 * D ≤ 180 * D * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
      have : 300 * w + 4200 ≤ 4200 * (w + 1) := by omega
      calc 180 * D + 300 * w + 4200 = 180 * D + (300 * w + 4200) := by ring
        _ ≤ 180 * D * (w + 1) + 4200 * (w + 1) := Nat.add_le_add ‹_› ‹_›
        _ = (180 * D + 4200) * (w + 1) := by ring
    exact a.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hS1))
  have h1 : np * (450 * w + 10500 + D * (220 * w + 6500) + 200) ≤
      (10700 + 6500 * D) * S * (w + 1) := by
    have b1 : 450 * w + 10700 ≤ 10700 * (w + 1) := by omega
    have b2 : 220 * w + 6500 ≤ 6500 * (w + 1) := by omega
    have bi : 450 * w + 10500 + D * (220 * w + 6500) + 200 ≤
        (10700 + 6500 * D) * (w + 1) := by
      calc 450 * w + 10500 + D * (220 * w + 6500) + 200
          = (450 * w + 10700) + D * (220 * w + 6500) := by ring
        _ ≤ 10700 * (w + 1) + D * (6500 * (w + 1)) :=
            Nat.add_le_add b1 (Nat.mul_le_mul_left D b2)
        _ = (10700 + 6500 * D) * (w + 1) := by ring
    calc np * (450 * w + 10500 + D * (220 * w + 6500) + 200)
        ≤ S * ((10700 + 6500 * D) * (w + 1)) := Nat.mul_le_mul hnpS bi
      _ = (10700 + 6500 * D) * S * (w + 1) := by ring
  have h2 : buildFGFromListsCost np (np * (1 + 2 * D)) (1 + 2 * D) w ≤
      3200 * (2 + 2 * D) * (2 + 2 * D) * S * (w + 1) := by
    have hsz : np + np * (1 + 2 * D) + 1 ≤ (2 + 2 * D) * S := by
      have a : np + 1 ≤ S := by dsimp only [S]; omega
      have b : np * (1 + 2 * D) ≤ (1 + 2 * D) * S := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hnpS
      calc np + np * (1 + 2 * D) + 1 = (np + 1) + np * (1 + 2 * D) := by ring
        _ ≤ S + (1 + 2 * D) * S := Nat.add_le_add a b
        _ = (2 + 2 * D) * S := by ring
    have hd : 1 + 2 * D + 1 = 2 + 2 * D := by ring
    refine (costBd_buildFGFromListsCost_le _ _ _ _).trans (Nat.mul_le_mul_right _ ?_)
    rw [hd]
    exact (Nat.mul_le_mul_left _ hsz).trans_eq (by ring)
  have h3 : np * (350 * w + 5000 + D * (700 * w + 11500) + 200) ≤
      (5200 + 11500 * D) * S * (w + 1) := by
    have b1 : 350 * w + 5200 ≤ 5200 * (w + 1) := by omega
    have b2 : 700 * w + 11500 ≤ 11500 * (w + 1) := by omega
    have bi : 350 * w + 5000 + D * (700 * w + 11500) + 200 ≤
        (5200 + 11500 * D) * (w + 1) := by
      calc 350 * w + 5000 + D * (700 * w + 11500) + 200
          = (350 * w + 5200) + D * (700 * w + 11500) := by ring
        _ ≤ 5200 * (w + 1) + D * (11500 * (w + 1)) :=
            Nat.add_le_add b1 (Nat.mul_le_mul_left D b2)
        _ = (5200 + 11500 * D) * (w + 1) := by ring
    calc np * (350 * w + 5000 + D * (700 * w + 11500) + 200)
        ≤ S * ((5200 + 11500 * D) * (w + 1)) := Nat.mul_le_mul hnpS bi
      _ = (5200 + 11500 * D) * S * (w + 1) := by ring
  have h4 : allocAndExecFlatStepCost np np (4 * D * np + sOps) maxArgs w (eC 2) ≤
      6400 * (maxArgs + 1) * (2 + 4 * D) * S * (w + 1) := by
    have hsz : np + np + (4 * D * np + sOps) + 1 ≤ (2 + 4 * D) * S := by
      have a : np + np + sOps + 1 ≤ 2 * S := by dsimp only [S]; omega
      have b : 4 * D * np ≤ 4 * D * S := Nat.mul_le_mul_left _ hnpS
      calc np + np + (4 * D * np + sOps) + 1 = (np + np + sOps + 1) + 4 * D * np := by ring
        _ ≤ 2 * S + 4 * D * S := Nat.add_le_add a b
        _ = (2 + 4 * D) * S := by ring
    refine (costBd_allocAndExecFlatStepCost_le _ _ _ _ _ 2).trans (Nat.mul_le_mul_right _ ?_)
    exact (Nat.mul_le_mul_left _ hsz).trans_eq (by ring)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3) h4
  refine (hsum.trans_eq ?_).trans (rpr_w_le_sq _ w)
  ring

private lemma rpr_plan_cost_le (EB : ExplicitLaneSymBlockParams)
    (nG npCap sOps w : ℕ) (hnG : nG ≤ npCap) :
    restPlanCost EB nG w ≤
      runCanonRestPlanCostConst EB * (npCap + sOps + 1) * (w + 1) ^ 2 := by
  dsimp only [restPlanCost, restPlanUnitCost, runCanonRestPlanCostConst]
  let D := 2 ^ EB.kD; let S := npCap + sOps + 1
  have h1 : 50 + 25 * D + 3 * (D * D) ≤ (50 + 25 * D + 3 * (D * D)) * S :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : nG * (30 + 410 * D + 100 * (D * D)) ≤ (30 + 410 * D + 100 * (D * D)) * S := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
  have hu : 100 * w + 250 ≤ 250 * (w + 1) := by omega
  have hm := Nat.mul_le_mul (Nat.add_le_add h1 h2) hu
  refine (hm.trans_eq ?_).trans (rpr_w_le_sq _ w)
  ring

private lemma rpr_100_le (S w : ℕ) (hS : 1 ≤ S) : 100 ≤ 100 * S * (w + 1) ^ 2 :=
  ((Nat.le_mul_of_pos_right 100 hS).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))).trans
    (rpr_w_le_sq _ w)

private lemma rpr_rem_step {rem rem1 c1 c2 cTot : ℕ}
    (hsum : c1 + c2 ≤ cTot) (hrem : cTot ≤ rem) (hr1 : rem - c1 ≤ rem1) :
    c2 ≤ rem1 := by omega

private lemma rpr_rem_fin {rem rem1 rem2 c1 c2 cTot : ℕ}
    (hsum : c1 + c2 ≤ cTot) (hr1 : rem - c1 ≤ rem1) (hr2 : rem1 - c2 ≤ rem2) :
    rem - cTot ≤ rem2 := by omega

private lemma rpr_rem_fin3 {rem r1 r2 r3 c1 c2 c3 cTot : ℕ}
    (hsum : c1 + c2 + c3 ≤ cTot) (h1 : rem - c1 ≤ r1) (h2 : r1 - c2 ≤ r2)
    (h3 : r2 - c3 ≤ r3) : rem - cTot ≤ r3 := by omega

private lemma rpr_half_lt_full {w x : ℕ} (_hw : 1 ≤ w) (hx : x < 2 ^ (w - 1)) : x < 2 ^ w :=
  Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1))

private lemma rpr_halves {hp0 kD maxArgs np npCap sOps nG B : ℕ}
    (hnp : np ≤ npCap) (hnp_eq : np = nG * 2 ^ kD)
    (hEnd : hp0 + runCanonRestTieHeapConst kD maxArgs * (npCap + sOps + 1) < B) :
    np < B ∧ np + nG * 2 * (2 ^ kD * 2 ^ kD) < B ∧ 3 * (np + nG * 2 * (4 * 2 ^ kD)) < B := by
  let D := 2 ^ kD; let S := npCap + sOps + 1
  have hK : runCanonRestTieHeapConst kD maxArgs * S < B :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ hp0) hEnd
  have hnpS : np ≤ S := by dsimp only [S]; omega
  have hA1 : np + nG * 2 * (D * D) = (1 + 2 * D) * np := by
    dsimp only [D]; rw [hnp_eq]; ring
  have hA2 : 3 * (np + nG * 2 * (4 * D)) = 27 * np := by
    dsimp only [D]; rw [hnp_eq]; ring
  have hc1 : 1 ≤ runCanonRestTieHeapConst kD maxArgs := by
    dsimp only [runCanonRestTieHeapConst]; omega
  have hc2 : 1 + 2 * D ≤ runCanonRestTieHeapConst kD maxArgs := by
    dsimp only [runCanonRestTieHeapConst, D]; omega
  have hc3 : 27 ≤ runCanonRestTieHeapConst kD maxArgs := by
    dsimp only [runCanonRestTieHeapConst]; omega
  refine ⟨Nat.lt_of_le_of_lt ((Nat.one_mul np).symm.trans_le (Nat.mul_le_mul hc1 hnpS)) hK,
    Nat.lt_of_le_of_lt (hA1.trans_le (Nat.mul_le_mul hc2 hnpS)) hK,
    Nat.lt_of_le_of_lt (hA2.trans_le (Nat.mul_le_mul hc3 hnpS)) hK⟩

/-! ### Pure `canonRestPtw` wire, `nBits`, and operation-count bounds -/

private lemma rpr_clog_le (x : ℕ) : Nat.clog 2 (x + 2) + 2 ≤ 4 * (x + 1) := by
  have h : Nat.clog 2 (x + 2) ≤ x + 2 :=
    Nat.clog_le_iff_le_pow (by decide) |>.2 (Nat.le_of_lt Nat.lt_two_pow_self)
  omega

private lemma rpr_le_cube (x : ℕ) : x + 1 ≤ (x + 1) ^ 3 := by
  have h1 : 1 ≤ (x + 1) * (x + 1) := Nat.mul_pos (Nat.succ_pos x) (Nat.succ_pos x)
  calc x + 1 ≤ (x + 1) * ((x + 1) * (x + 1)) := Nat.le_mul_of_pos_right _ h1
    _ = (x + 1) ^ 3 := by ring

lemma runCanonRest_c1_bounds (EB0 : ExplicitLaneSymBlockParams)
    (cfR : CanonCfg) (L' : ℕ) (hd : cfR.G.d = 2 ^ EB0.kD) (hL : cfR.G.L = EB0.kD + L')
    (bR : cfR.G.Arc → ℕ) {lib : List TermCircuit}
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[initLib.length + i]? = some (compileLib basicLib)[i])
    {F : LaneFactors cfR.G bR}
    (CR : CanonSymFactors (laneCanonSlots cfR.G bR) (laneToFG F) lib)
    {sumOps maxArgs maxW maxHid : ℕ}
    (hSumOps : ∑ v : cfR.G.Pos, (CR.p v).ops.length ≤ sumOps)
    (hArgs2 : 2 ≤ maxArgs) (hArgsC : ∀ v, ∀ op ∈ (CR.p v).ops, op.argsLen ≤ maxArgs)
    (hW : maxWidth bR ≤ maxW) (hHid : ∀ v, (CR.p v).numHid ≤ maxHid) :
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L' hn EB0.Dg cfR.G ⟨hd, hL⟩
    let St1 := canonTieFlatStep Rd bR lib 2 initLib.length hLibOK hLibB
    let C1 := applyFlatStep St1 heqLib hLibOK CR
    (∀ p, (C1.p p).numIn + (C1.p p).numHid ≤
      runCanonRestWireConst EB0 * (maxW + 1) ^ 3 + maxHid) ∧
    (∑ p : Rd.NPos, (C1.p p).ops.length ≤ 4 * 2 ^ EB0.kD * cfR.G.numPos + sumOps) ∧
    (∀ p, ∀ op ∈ (C1.p p).ops, op.argsLen ≤ maxArgs) := by
  intro hn Rd St1 C1
  have B1 := canonTieFlatStep_bound Rd bR lib 2 initLib.length hLibOK hLibB
  have hRd : Rd.G.d = 2 ^ EB0.kD := hd
  have h0 : ∀ v : cfR.G.Pos, (CR.p v).numIn + (CR.p v).numHid ≤
      2 * 2 ^ EB0.kD * maxW + maxHid := fun v => by
    rw [CR.numIn]
    have hn0 : (laneCanonSlots cfR.G bR).nBits v ≤ 2 * 2 ^ EB0.kD * maxW :=
      (laneCanonSlots_nBits_le cfR.G bR v).trans (by
        rw [hd]; exact Nat.mul_le_mul_left _ hW)
    exact Nat.add_le_add hn0 (hHid v)
  refine ⟨fun p => ?_, ?_, fun p op hop =>
    B1.argsLen_le heqLib hLibOK CR hArgs2 hArgs2 hArgsC p op hop⟩
  · have hh : (C1.p p).numHid ≤ 2 * 2 ^ EB0.kD * maxW + maxHid :=
      (B1.numHid_le heqLib hLibOK CR h0 p).trans_eq (by rw [zero_add, one_mul])
    have hd1 : (∀ q, (canonTieSlots Rd bR).outDeg q ≤ 1 + 2 * 2 ^ EB0.kD) ∧
        (∀ q, (canonTieSlots Rd bR).inDeg q ≤ 1 + 2 * 2 ^ EB0.kD) :=
      ⟨fun _ => by change 1 + 2 * Rd.G.d ≤ _; rw [hRd],
       fun _ => by change 1 + 2 * Rd.G.d ≤ _; rw [hRd]⟩
    have hb1 : ∀ e, (Rd.tieShape bR).b e ≤ 2 ^ EB0.kD * maxW := fun e =>
      (tieShape_b_le Rd bR e).trans (by rw [hRd]; exact Nat.mul_le_mul_left _ hW)
    have hni : (C1.p p).numIn ≤ 2 * (1 + 2 * 2 ^ EB0.kD) * 2 ^ EB0.kD * maxW := by
      rw [C1.numIn]
      exact ((canonTieSlots Rd bR).nBits_le_of hd1.1 hd1.2 hb1 p).trans_eq (by ring)
    have hW3 : maxW ≤ (maxW + 1) ^ 3 := (Nat.le_succ maxW).trans (rpr_le_cube maxW)
    have hK : 2 * (1 + 2 * 2 ^ EB0.kD) * 2 ^ EB0.kD + 2 * 2 ^ EB0.kD ≤
        runCanonRestWireConst EB0 := by
      dsimp only [runCanonRestWireConst]; omega
    calc (C1.p p).numIn + (C1.p p).numHid
        ≤ (2 * (1 + 2 * 2 ^ EB0.kD) * 2 ^ EB0.kD + 2 * 2 ^ EB0.kD) * maxW + maxHid :=
          (Nat.add_le_add hni hh).trans_eq (by ring)
      _ ≤ runCanonRestWireConst EB0 * (maxW + 1) ^ 3 + maxHid :=
          Nat.add_le_add_right (Nat.mul_le_mul hK hW3) maxHid
  · have hcardG : Fintype.card cfR.G.Pos = cfR.G.numPos := by
      rw [← Fintype.card_congr (canonPosEquiv cfR), Fintype.card_fin, canonCfg_numPos]
    have hcardN : Fintype.card Rd.NPos = cfR.G.numPos := by
      rw [← Fintype.card_congr (restNPosEquiv Rd cfR.eX), Fintype.card_fin, canonCfg_numPos,
        hRd, hL, pow_add]
      change cfR.nX * 2 ^ EB0.kD * 2 ^ L' = _
      ring
    have hs : ∑ p : Rd.NPos, (C1.p p).ops.length ≤
        Fintype.card Rd.NPos * (2 * Rd.G.d) + Fintype.card cfR.G.Pos * (2 * Rd.G.d) +
          ∑ v : cfR.G.Pos, (CR.p v).ops.length := B1.sum_ops_le heqLib hLibOK CR
    rw [hcardN, hcardG] at hs
    calc ∑ p : Rd.NPos, (C1.p p).ops.length
        ≤ cfR.G.numPos * (2 * 2 ^ EB0.kD) + cfR.G.numPos * (2 * 2 ^ EB0.kD) + sumOps :=
          hs.trans (Nat.add_le_add (by rw [hRd]) hSumOps)
      _ = 4 * 2 ^ EB0.kD * cfR.G.numPos + sumOps := by ring

lemma runCanonRest_all_bounds (EB0 : ExplicitLaneSymBlockParams)
    (cfR : CanonCfg) (L' : ℕ) (hd : cfR.G.d = 2 ^ EB0.kD) (hL : cfR.G.L = EB0.kD + L')
    (bR : cfR.G.Arc → ℕ)
    (hH' : (0 : ℝ) ≤ (EB0.H_nat : ℝ)) (hC₀ : (0 : ℝ) ≤ (EB0.ED.C0_nat : ℝ))
    {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net
        (restData EB0.kD L' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G ⟨hd, hL⟩).Dg
        (restData EB0.kD L' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G
          ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net
          (restData EB0.kD L' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G ⟨hd, hL⟩).Dg
          (restData EB0.kD L' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G
            ⟨hd, hL⟩).d_pos)
        a (EB0.H_nat : ℝ) (EB0.ED.C0_nat : ℝ) EB0.ED.Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm EB0.Dg (two_pow_pos_nat EB0.kD)
        (restData EB0.kD L' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg cfR.G ⟨hd, hL⟩).d_pos
        (fun a => (EB0.ED.R a).toOuterWireRealization))
    (ι : (canonRestStep EB0.kD L' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg hH' hC₀
      (fun a => (EB0.ED.R a).toOuterWireRealization)).Idx cfR ⟨hd, hL⟩ bR)
    {lib : List TermCircuit} (libOffD : ℕ)
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[initLib.length + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cfR.G bR}
    (CR : CanonSymFactors (laneCanonSlots cfR.G bR) (laneToFG F) lib)
    {numPos sumOps maxW maxHid : ℕ}
    (hNP : cfR.G.numPos ≤ numPos)
    (hSumOps : ∑ v : cfR.G.Pos, (CR.p v).ops.length ≤ sumOps)
    (hW : maxWidth bR ≤ maxW) (hHid : ∀ v, (CR.p v).numHid ≤ maxHid) :
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rz := fun a => (EB0.ED.R a).toOuterWireRealization
    let C2 := canonRestPtwC2 cfR EB0.kD L' hn EB0.Dg hd hL bR hH' hC₀ Rzs' hRzT Rz hEq ι
      lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
    let C3 := canonRestPtwC3 cfR EB0.kD L' hn EB0.Dg hd hL bR hH' hC₀ Rzs' hRzT Rz hEq ι
      lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
    let C4 := canonRestPtwC4 cfR EB0.kD L' hn EB0.Dg hd hL bR hH' hC₀ Rzs' hRzT Rz hEq ι
      lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
    let C5 := canonRestPtwC5 cfR EB0.kD L' hn EB0.Dg hd hL bR hH' hC₀ Rzs' hRzT Rz hEq ι
      lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
    let WB := runCanonRestWireConst EB0 * (maxW + 1) ^ 3 + maxHid
    let OB := canonRestOpos EB0.kD EB0.ED.Csym * numPos + sumOps
    (∀ p, (C2.p p).numIn + (C2.p p).numHid ≤ WB) ∧
    (∀ p, (C3.p p).numIn + (C3.p p).numHid ≤ WB) ∧
    (∀ p, (C4.p p).numIn + (C4.p p).numHid ≤ WB) ∧
    (∀ q, (C5.p q).numIn + (C5.p q).numHid ≤ WB) ∧
    (∑ p, (C3.p p).ops.length ≤ OB) ∧
    (∑ p, (C4.p p).ops.length ≤ OB) ∧
    (∑ q, (C5.p q).ops.length ≤ OB) ∧
    3 * (1 + 10 * 2 ^ EB0.kD) *
      (restWidthConst EB0.kD (EB0.H_nat : ℝ) (EB0.ED.C0_nat : ℝ) * (maxWidth bR + 1)) ≤ WB := by
  intro hn Rz C2 C3 C4 C5 WB OB
  let D := 2 ^ EB0.kD
  let Wc := restWidthConst EB0.kD (EB0.H_nat : ℝ) (EB0.ED.C0_nat : ℝ)
  let Hc := canonRestHc EB0.kD (EB0.H_nat : ℝ) (EB0.ED.C0_nat : ℝ) EB0.ED.Csym
  let W3 := (maxW + 1) ^ 3
  have hW1 : maxWidth bR + 1 ≤ maxW + 1 := Nat.add_le_add_right hW 1
  have hW1_3 : maxWidth bR + 1 ≤ W3 := hW1.trans (rpr_le_cube maxW)
  have hH0 : (Finset.univ.sup fun v : cfR.G.Pos => (CR.p v).numIn + (CR.p v).numHid) ≤
      2 * D * W3 + maxHid := by
    refine Finset.sup_le fun v _ => ?_
    rw [CR.numIn]
    have hn0 : (laneCanonSlots cfR.G bR).nBits v ≤ 2 * D * W3 :=
      (laneCanonSlots_nBits_le cfR.G bR v).trans (by
        rw [hd]; exact Nat.mul_le_mul_left _ ((hW.trans (Nat.le_succ _)).trans (rpr_le_cube maxW)))
    exact Nat.add_le_add hn0 (hHid v)
  have hHc : Hc * (maxWidth bR + 1) ^ 2 * (Nat.clog 2 (maxWidth bR + 2) + 2) ≤
      4 * Hc * W3 := by
    have hsq : (maxWidth bR + 1) ^ 2 ≤ (maxW + 1) ^ 2 := Nat.pow_le_pow_left hW1 2
    have hcl : Nat.clog 2 (maxWidth bR + 2) + 2 ≤ 4 * (maxW + 1) :=
      (rpr_clog_le _).trans (Nat.mul_le_mul_left 4 hW1)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left Hc hsq) hcl).trans_eq (by dsimp only [W3]; ring)
  have hC5_hid : ∀ q, (C5.p q).numHid ≤ (4 * Hc + 2 * D) * W3 + maxHid := fun q => by
    have hh := canonRestCompilePtw_numHid_le cfR EB0.kD L' hn EB0.Dg hd hL bR hH' hC₀
      Rzs' hRzT Rz hEq ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR q
    change (C5.p q).numHid ≤ _ at hh
    exact (hh.trans (Nat.add_le_add hHc hH0)).trans_eq (by ring)
  have hnt := canonRest_nBits_tau_bounds cfR EB0.kD L' hn EB0.Dg hd hL bR hH' hC₀
    (transportRz hd.symm EB0.Dg (two_pow_pos_nat EB0.kD)
      (restData EB0.kD L' hn EB0.Dg cfR.G ⟨hd, hL⟩).d_pos Rz) ι lib 2 hLibOK
  have h3W : 3 * (1 + 10 * D) * (Wc * (maxWidth bR + 1)) ≤ 3 * (1 + 10 * D) * Wc * W3 := by
    calc 3 * (1 + 10 * D) * (Wc * (maxWidth bR + 1))
        = 3 * (1 + 10 * D) * Wc * (maxWidth bR + 1) := by ring
      _ ≤ 3 * (1 + 10 * D) * Wc * W3 := Nat.mul_le_mul_left _ hW1_3
  have hK_all : 3 * (1 + 10 * D) * Wc + (4 * Hc + 2 * D) ≤ runCanonRestWireConst EB0 := by
    dsimp only [runCanonRestWireConst, D, Wc, Hc]; omega
  have hC5_w : ∀ q, (C5.p q).numIn + (C5.p q).numHid ≤ WB := fun q => by
    rw [C5.numIn]
    have hni : (laneCanonSlots (canonNewGraph cfR EB0.kD L' hn EB0.Dg hd hL)
        (canonRestoredB cfR EB0.kD L' hn EB0.Dg hd hL bR Rz ι)).nBits q ≤
        3 * (1 + 10 * D) * Wc * W3 :=
      (hnt.2.2.2 q).trans ((Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))).trans h3W)
    calc _ ≤ (3 * (1 + 10 * D) * Wc + (4 * Hc + 2 * D)) * W3 + maxHid :=
          (Nat.add_le_add hni (hC5_hid q)).trans_eq (by ring)
      _ ≤ WB := Nat.add_le_add_right (Nat.mul_le_mul_right W3 hK_all) maxHid
  have hC4_w : ∀ p, (C4.p p).numIn + (C4.p p).numHid ≤ WB := fun p =>
    (costBd_applyFlatStep_wires_le _ heqLib hLibOK C4 p).trans
      ((Nat.le_add_left _ _).trans (hC5_w _))
  have hC3_w : ∀ p, (C3.p p).numIn + (C3.p p).numHid ≤ WB := fun p =>
    (costBd_applyFlatStep_wires_le _ heqLib hLibOK C3 p).trans
      ((Nat.le_add_left _ _).trans (hC4_w _))
  have hC2_w : ∀ p, (C2.p p).numIn + (C2.p p).numHid ≤ WB := fun p =>
    (costBd_applyFlatStep_wires_le _ heqLib hLibOK C2 p).trans
      ((Nat.le_add_left _ _).trans (hC3_w _))
  have hO5 : ∑ q, (C5.p q).ops.length ≤ OB := by
    have hs := canonRestCompilePtw_sum_ops_le cfR EB0.kD L' hn EB0.Dg hd hL bR hH' hC₀
      Rzs' hRzT Rz hEq ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
    change ∑ q, (C5.p q).ops.length ≤ _ at hs
    exact hs.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hNP) hSumOps)
  have hO4 : ∑ p, (C4.p p).ops.length ≤ OB :=
    (costBd_applyFlatStep_sum_ops_le
      (canonRestPtwSt5 cfR EB0.kD L' hn EB0.Dg hd hL bR hH' hC₀ Rz ι lib 2 hLibOK)
      heqLib hLibOK C4).trans hO5
  have hO3 : ∑ p, (C3.p p).ops.length ≤ OB :=
    (costBd_applyFlatStep_sum_ops_le
      (canonRestPtwSt4 cfR EB0.kD L' hn EB0.Dg hd hL bR hH' hC₀ Rz ι lib 2 hLibOK)
      heqLib hLibOK C3).trans hO4
  have h3W_WB : 3 * (1 + 10 * D) * (Wc * (maxWidth bR + 1)) ≤ WB :=
    h3W.trans ((Nat.mul_le_mul_right W3 ((Nat.le_add_right _ _).trans hK_all)).trans
      (Nat.le_add_right _ maxHid))
  exact ⟨hC2_w, hC3_w, hC4_w, hC5_w, hO3, hO4, hO5, h3W_WB⟩

/-! ### Setup execution (`hBuildTie` + `hBuildRestPlan` + `dvTblPtr := dvDTbl`) -/

private lemma rpr_eval_setup {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB0 : ExplicitLaneSymBlockParams) (L'' : ℕ)
    (cf0 : CanonCfg) (hd0 : cf0.G.d = 2 ^ degExp EB0.s₀) (hL0 : cf0.G.L = EB0.kD + L'') :
    let EB := bridge_normalizeExplicitParams EB0
    let cfR := canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
    let S_rn := deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat
    let Rz := fun a' => (EB0.ED.R a').toOuterWireRealization
    ∀ (bR : cfR.G.Arc → ℕ) {lib : List TermCircuit}
      (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
      (hLibOK : LibTrieOK lib [])
      (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
        lib[initLib.length + i]? = some (compileLib basicLib)[i])
      {F : LaneFactors cfR.G bR}
      (CR : CanonSymFactors (laneCanonSlots cfR.G bR) (laneToFG F) lib)
      {bBitsS bBitsE maxArgs numPos sumOps maxW maxHid hpLo hp0 eqPtr basePtr : ℕ}
      {wm om : ℕ → ℕ} (hwm : ∀ z, wm z < 2 ^ w)
      (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
      (hNP : cfR.G.numPos ≤ numPos)
      (hSumOps : ∑ v : cfR.G.Pos, (CR.p v).ops.length ≤ sumOps)
      (hArgs2 : 2 ≤ maxArgs) (hArgsC : ∀ v, ∀ op ∈ (CR.p v).ops, op.argsLen ≤ maxArgs)
      (hArgs_half : maxArgs < 2 ^ (w - 1))
      (hW : maxWidth bR ≤ maxW) (hHid : ∀ v, (CR.p v).numHid ≤ maxHid)
      (hL_w : EB0.kD + L'' < w)
      (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
      (hs1_w : s1FrameSize Nw EB0.ED.P < 2 ^ w)
      (hdeg_half : 1 + 10 * 2 ^ EB0.kD < 2 ^ (w - 1))
      (hWires_w : runCanonRestWireConst EB0 * (maxW + 1) ^ 3 + maxHid < 2 ^ w)
      (hEq300 : 300 ≤ eqPtr) (hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
      (hEq : CanonEquivMemOK EB eqPtr wm)
      (hS : SymGraphMem wm cfR bR CR hpLo)
      (hEqPtr : wm dvEqTblPtr = eqPtr) (hDTbl : wm dvDTbl = basePtr) (hHp : wm dvHeap = hp0)
      (hEnd : hp0 + runCanonRestSetupHeapConst EB maxArgs * (numPos + sumOps + 1) < 2 ^ w)
      {rem : ℕ}
      (hrem : runCanonRestSetupCostConst EB maxArgs * (numPos + sumOps + 1) *
        (w + 1) ^ 2 ≤ rem),
      let a : Rd.TieGrp → Nw.I → ℕ :=
        fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
      let C1 := canonRestPtwC1 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR lib 2 initLib.length
        heqLib hLibOK hLibB CR
      let cV := restNPosEquiv Rd cfR.eX
      let cA := restTArcEquiv Rd cfR.eX
      let cND := restTieNonDemEquiv Rd bR Rz cfR.eX
      let cΓ := restTieGrpEquiv' Rd cfR.eX
      let numV := cfR.nX * Rd.G.d * 2 ^ L''
      ∃ wm' rem',
        evalMemStmt w R A u Dc (hRunCanonRestSetup EB bBitsS bBitsE maxArgs) wm om rem =
          some (wm', om, rem') ∧
        rem - runCanonRestSetupCostConst EB maxArgs * (numPos + sumOps + 1) *
          (w + 1) ^ 2 ≤ rem' ∧
        (∀ z, wm' z < 2 ^ w) ∧
        hp0 ≤ wm' dvHeap ∧
        wm' dvHeap ≤ hp0 + runCanonRestSetupHeapConst EB maxArgs * (numPos + sumOps + 1) ∧
        wm' dvTblPtr = basePtr ∧
        FGMem wm' (wm' dvCurFg) (canonTieSlots Rd bR) cV cA hpLo (wm' dvHeap) ∧
        300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numV ≤ wm' dvHeap ∧
        OpsArrMem (sh := Rd.tieShape bR) wm' (wm' dvCurOpsPtr) numV cV C1 hpLo (wm' dvHeap) ∧
        SymGraphGeomMem wm' cfR bR hpLo (wm' dvHeap) ∧
        SubstPlanMem wm' (wm' dvPlanPtr) (wm' dvHeap) S_rn EB0.ED cΓ a
          (canonTieSlots Rd bR) (Rd.tiePl bR Rz)
          (canonRestSupOut Rd bR Rz) (canonRestSupOut_nodup Rd bR Rz)
            (canonRestSupOut_mem Rd bR Rz)
          (canonRestSupIn Rd bR Rz) (canonRestSupIn_nodup Rd bR Rz)
            (canonRestSupIn_mem Rd bR Rz)
          (canonRestDemU Rd bR Rz) (canonRestDemU_nodup Rd bR Rz)
            (canonRestDemU_mem Rd bR Rz)
          (canonRestDemW Rd bR Rz) (canonRestDemW_nodup Rd bR Rz)
            (canonRestDemW_mem Rd bR Rz)
          (canonRestSites Rd bR Rz) cV cA cND bBitsS bBitsE (1 + 10 * 2 ^ EB0.kD) maxArgs ∧
        (∑ k : Fin numV, (C1.p (cV k)).ops.length ≤ 4 * 2 ^ EB0.kD * cfR.G.numPos + sumOps) ∧
        (∀ p, ∀ op ∈ (C1.p p).ops, op.argsLen ≤ maxArgs) ∧
        (∀ x, 32 ≤ x → x ∉ runCanonRestSetupClobs →
          (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro EB cfR hn Rd Nw S_rn Rz bR lib heqLib hLibOK hLibB F CR
    bBitsS bBitsE maxArgs numPos sumOps maxW maxHid hpLo hp0 eqPtr basePtr wm om hwm
    h300 hHp0 hNP hSumOps hArgs2 hArgsC hArgs_half hW hHid hL_w hbS_w hbE_w hs1_w
    hdeg_half hWires_w hEq300 hEqEnd hEq hS hEqPtr hDTbl hHp hEnd rem hrem
    a C1 cV cA cND cΓ numV
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have h512 : 512 ≤ 2 ^ w := (by decide : 512 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right (by decide) hw)
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  let S := numPos + sumOps + 1
  have hnp_eq : cfR.nX * 2 ^ cfR.G.L = cfR.G.numPos := (canonCfg_numPos cfR).symm
  have hnp_le : cfR.nX * 2 ^ cfR.G.L ≤ numPos := hnp_eq.trans_le hNP
  have hnG_le : cfR.nX * 2 ^ L'' ≤ numPos := by
    refine Nat.le_trans (Nat.mul_le_mul_left cfR.nX ?_) hnp_le
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left L'' EB0.kD)
  obtain ⟨hc1_w, hc1_ops, hc1_args⟩ :=
    runCanonRest_c1_bounds EB0 cfR L'' rfl rfl bR heqLib hLibOK hLibB CR
      hSumOps hArgs2 hArgsC hW hHid
  have htH := rpr_tie_heap_le EB0.kD (cfR.nX * 2 ^ cfR.G.L) numPos sumOps maxArgs hnp_le
  have hpH := rpr_plan_heap_le EB (cfR.nX * 2 ^ L'') numPos sumOps hnG_le
  have hHsplit : runCanonRestTieHeapConst EB0.kD maxArgs * S +
      runCanonRestPlanHeapConst EB * S = runCanonRestSetupHeapConst EB maxArgs * S := by
    dsimp only [runCanonRestSetupHeapConst, EB, bridge_normalizeExplicitParams]; ring
  have htC := rpr_tie_cost_le EB0.kD (cfR.nX * 2 ^ cfR.G.L) numPos sumOps maxArgs w hnp_le
  have hpC := rpr_plan_cost_le EB (cfR.nX * 2 ^ L'') numPos sumOps w hnG_le
  have haC : 100 ≤ 100 * S * (w + 1) ^ 2 := rpr_100_le S w (Nat.succ_pos _)
  have hCsum : buildTieCost EB.kD (cfR.nX * 2 ^ cfR.G.L) sumOps maxArgs w +
      restPlanCost EB (cfR.nX * 2 ^ L'') w + 100 ≤
      runCanonRestSetupCostConst EB maxArgs * S * (w + 1) ^ 2 :=
    (Nat.add_le_add (Nat.add_le_add htC hpC) haC).trans_eq (by
      dsimp only [runCanonRestSetupCostConst, EB, bridge_normalizeExplicitParams]; ring)
  have hEnd1 : hp0 + buildTieHeapSz EB.kD (cfR.nX * 2 ^ cfR.G.L) sumOps maxArgs < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (htH.trans ((Nat.le_add_right _ _).trans_eq hHsplit)) hp0) hEnd
  have hLibOff_w : initLib.length + 2 < 2 ^ w := by rw [initLib_length]; omega
  obtain ⟨w1, r1, ev1, hr1, hFG1, ⟨hO1_3, hO1_e⟩, hOps1, hG1, ⟨h01, h1_hi⟩, hf1, hw1_lt⟩ :=
    evalMemStmt_hBuildTie (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB cfR L'' rfl rfl bR initLib.length heqLib hLibOK hLibB CR
      hpLo hp0 eqPtr sumOps maxArgs hL_w hLibOff_w hArgs2 hArgsC hArgs_half hSumOps
      h300 hEq300 hEqEnd hS hEq hEqPtr hHp
      (fun p => Nat.lt_of_le_of_lt (hc1_w p) hWires_w) hEnd1 hwm
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_trans hCsum hrem))
  let hp1 := w1 dvHeap
  have hEnd2_le : hp1 + restPlanHeapSz EB (cfR.nX * 2 ^ L'') ≤
      hp0 + runCanonRestSetupHeapConst EB maxArgs * S := by
    calc hp1 + restPlanHeapSz EB (cfR.nX * 2 ^ L'')
        ≤ (hp0 + runCanonRestTieHeapConst EB0.kD maxArgs * S) +
            runCanonRestPlanHeapConst EB * S :=
          Nat.add_le_add (h1_hi.trans (Nat.add_le_add_left htH hp0)) hpH
      _ = hp0 + runCanonRestSetupHeapConst EB maxArgs * S := by
          rw [Nat.add_assoc, hHsplit]
  have hr1_ok : restPlanCost EB (cfR.nX * 2 ^ L'') w + 100 ≤ r1 :=
    rpr_rem_step (by rw [← Nat.add_assoc]; exact hCsum) hrem hr1
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, _, h2_hp, hSP2, hf2⟩ :=
    evalMemStmt_hBuildRestPlan (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB cfR L'' hn rfl rfl bR bBitsS bBitsE (1 + 10 * 2 ^ EB.kD) maxArgs
      hw1_lt (w1 dvCurFg) hpLo hp1 hp1 h300 le_rfl
      (Nat.lt_of_le_of_lt (Nat.le_add_left L'' EB0.kD) hL_w)
      (Nat.lt_of_le_of_lt hEnd2_le hEnd) hs1_w
      (Nat.lt_of_le_of_lt hbS_w hw_lt) (Nat.lt_of_le_of_lt hbE_w hw_lt)
      (rpr_half_lt_full hw1 hdeg_half) (rpr_half_lt_full hw1 hArgs_half)
      hG1.1 hG1.2.2.1 rfl rfl hFG1 (Nat.le_trans (Nat.le_add_right _ _) hr1_ok)
  let hp2 := w2 dvHeap
  have h12 : hp1 ≤ hp2 := by dsimp only [hp2]; rw [h2_hp]; exact Nat.le_add_right _ _
  have h2_hi : hp2 ≤ hp0 + runCanonRestSetupHeapConst EB maxArgs * S := by
    dsimp only [hp2]; rw [h2_hp]; exact hEnd2_le
  have hr2_ok : 100 ≤ r2 := rpr_rem_step le_rfl hr1_ok hr2
  obtain ⟨w3, r3, ev3, hr3, hw3_lt, h3_tbl, hf3⟩ :=
    runCanonRest_eval_assign_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvTblPtr dvDTbl (by decide) (by decide) hw2_lt hr2_ok
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have h1_300 : 300 ≤ hp1 := Nat.le_trans h0_300 h01
  have h3_hp : w3 dvHeap = hp2 := hf3 dvHeap (by decide) (by decide)
  have h2_mem : ∀ x, 300 ≤ x → x < hp1 → w2 x = w1 x := fun x hx1 hx2 =>
    hf2 x (by omega) (rpr_notMem_ge300 restPlanClobs_lt_300 hx1) (Or.inl hx2)
  have h3_mem : ∀ x, 300 ≤ x → w3 x = w2 x := fun x hx1 =>
    hf3 x (by omega) (by dsimp only [dvTblPtr]; omega)
  have h31_mem : ∀ x, 300 ≤ x → x < hp1 → w3 x = w1 x := fun x hx1 hx2 =>
    (h3_mem x hx1).trans (h2_mem x hx1 hx2)
  have h2_sc : ∀ s, 32 ≤ s → s < 300 → s ∉ restPlanClobs → w2 s = w1 s := fun s h1 h2 hn' =>
    hf2 s h1 hn' (Or.inl (Nat.lt_of_lt_of_le h2 h1_300))
  have h31_sc : ∀ s, 32 ≤ s → s < 300 → s ∉ restPlanClobs → s ≠ dvTblPtr → w3 s = w1 s :=
    fun s h1 h2 hn' hne => (hf3 s h1 hne).trans (h2_sc s h1 h2 hn')
  have h3_fg : w3 dvCurFg = w1 dvCurFg :=
    h31_sc _ (by decide) (by decide) (by rw [restPlanClobs_mem_iff]; decide) (by decide)
  have h3_ops : w3 dvCurOpsPtr = w1 dvCurOpsPtr :=
    h31_sc _ (by decide) (by decide) (by rw [restPlanClobs_mem_iff]; decide) (by decide)
  have h3_pl : w3 dvPlanPtr = w2 dvPlanPtr := hf3 _ (by decide) (by decide)
  have h2_dt : w2 dvDTbl = basePtr := by
    have h1_dt : w1 dvDTbl = basePtr :=
      (hf1 _ (by decide) (fun hm => by
          have := buildTieClobs_allowed _ hm; dsimp only [dvDTbl] at this; omega)
        (Or.inl (Nat.lt_of_lt_of_le (by decide) h0_300))).trans hDTbl
    exact (h2_sc _ (by decide) (by decide) (by rw [restPlanClobs_mem_iff]; decide)).trans h1_dt
  have hFG3 : FGMem w3 (w3 dvCurFg) (canonTieSlots Rd bR) cV cA hpLo (w3 dvHeap) := by
    rw [h3_fg, h3_hp]
    exact fgMem_mono le_rfl h12 (fgMem_frame hFG1 fun x hx1 hx2 =>
      h31_mem x (Nat.le_trans h300 hx1) hx2)
  have hOps3 : OpsArrMem (sh := Rd.tieShape bR) w3 (w3 dvCurOpsPtr) numV cV C1 hpLo
      (w3 dvHeap) := by
    rw [h3_ops, h3_hp]
    have hOps1' : OpsArrMem (sh := Rd.tieShape bR) w1 (w1 dvCurOpsPtr) numV cV C1 hpLo hp1 :=
      hOps1
    exact opsArrMem_mono (sh := Rd.tieShape bR) cV le_rfl h12
      (opsArrMem_frame (sh := Rd.tieShape bR) cV hOps1'
        (fun x hx1 hx2 => h31_mem x (Nat.le_trans hO1_3 hx1) (Nat.lt_of_lt_of_le hx2 hO1_e))
        (fun x hx1 hx2 => h31_mem x (Nat.le_trans h300 hx1) hx2))
  have hG3 : SymGraphGeomMem w3 cfR bR hpLo (w3 dvHeap) := by
    rw [h3_hp]
    refine runCanonRest_geomMem_frame hG1 h12 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      (fun x hx1 hx2 => h31_mem x (Nat.le_trans h300 hx1) hx2) <;>
      exact h31_sc _ (by decide) (by decide) (by rw [restPlanClobs_mem_iff]; decide) (by decide)
  have hSP3 : SubstPlanMem w3 (w3 dvPlanPtr) (w3 dvHeap) S_rn EB0.ED cΓ a
      (canonTieSlots Rd bR) (Rd.tiePl bR Rz)
      (canonRestSupOut Rd bR Rz) (canonRestSupOut_nodup Rd bR Rz) (canonRestSupOut_mem Rd bR Rz)
      (canonRestSupIn Rd bR Rz) (canonRestSupIn_nodup Rd bR Rz) (canonRestSupIn_mem Rd bR Rz)
      (canonRestDemU Rd bR Rz) (canonRestDemU_nodup Rd bR Rz) (canonRestDemU_mem Rd bR Rz)
      (canonRestDemW Rd bR Rz) (canonRestDemW_nodup Rd bR Rz) (canonRestDemW_mem Rd bR Rz)
      (canonRestSites Rd bR Rz) cV cA cND bBitsS bBitsE (1 + 10 * 2 ^ EB0.kD) maxArgs := by
    rw [h3_pl, h3_hp]
    exact substPlanMem_frame hSP2 (fun x hx1 _ => h3_mem x hx1)
  have hc1_sum : ∑ k : Fin numV, (C1.p (cV k)).ops.length ≤
      4 * 2 ^ EB0.kD * cfR.G.numPos + sumOps :=
    (Fintype.sum_equiv cV (fun k => (C1.p (cV k)).ops.length)
      (fun p => (C1.p p).ops.length) (fun _ => rfl)).trans_le hc1_ops
  refine ⟨w3, r3,
    hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2 ev3),
    rpr_rem_fin3 hCsum hr1 hr2 hr3, hw3_lt,
    h3_hp.symm ▸ Nat.le_trans h01 h12, h3_hp.symm ▸ h2_hi,
    h3_tbl.trans h2_dt, hFG3, h3_ops.symm ▸ hO1_3,
    by rw [h3_ops, h3_hp]; exact Nat.le_trans hO1_e h12,
    hOps3, hG3, hSP3, hc1_sum, hc1_args, fun x hx hnot hrg => ?_⟩
  rw [h3_hp] at hrg
  have hn1 : x ∉ buildTieClobs := fun hm =>
    hnot (List.mem_append_left _ (List.mem_append_left _ hm))
  have hn2 : x ∉ restPlanClobs := fun hm =>
    hnot (List.mem_append_left _ (List.mem_append_right _ hm))
  have hn3 : x ≠ dvTblPtr := fun hm =>
    hnot (List.mem_append_right _ (List.mem_singleton.mpr hm))
  exact (hf3 x hx hn3).trans
    ((hf2 x hx hn2 (rpr_rg_widen hrg h01 le_rfl)).trans
      (hf1 x hx hn1 (rpr_rg_widen hrg le_rfl h12)))

/-! ### Main accepting and rejecting theorems for `hRunCanonRestPre` -/

lemma evalMemStmt_hRunCanonRestPre {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB0 : ExplicitLaneSymBlockParams) (L'' : ℕ)
    (cf0 : CanonCfg) (hd0 : cf0.G.d = 2 ^ degExp EB0.s₀) (hL0 : cf0.G.L = EB0.kD + L'') :
    let EB := bridge_normalizeExplicitParams EB0
    let cfR := canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
    let S_rn := deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat
    let Rz := fun a' => (EB0.ED.R a').toOuterWireRealization
    ∀ (bR : cfR.G.Arc → ℕ)
      (ι : (γ : Rd.TieGrp) →
        {q // q ∈ (EB0.ED.R
          (fun ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2)).admitted})
      {lib : List TermCircuit} (libOffD : ℕ)
      (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
      (hLibOK : LibTrieOK lib [])
      (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
        lib[initLib.length + i]? = some (compileLib basicLib)[i])
      (hLibD : ∀ i (hi : i < (compileLib (S1Inst.s1Lib EB0.ED.P)).length),
        lib[libOffD + i]? = some (compileLib (S1Inst.s1Lib EB0.ED.P))[i])
      {F : LaneFactors cfR.G bR}
      (CR : CanonSymFactors (laneCanonSlots cfR.G bR) (laneToFG F) lib)
      {bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 eqPtr basePtr cp ce : ℕ}
      {wm om : ℕ → ℕ} (hwm : ∀ z, wm z < 2 ^ w)
      (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
      (hNP : cfR.G.numPos ≤ numPos)
      (hSumOps : ∑ v : cfR.G.Pos, (CR.p v).ops.length ≤ sumOps)
      (hArgs2 : 2 ≤ maxArgs) (hArgsD : EB0.ED.Csym ≤ maxArgs)
      (hArgsC : ∀ v, ∀ op ∈ (CR.p v).ops, op.argsLen ≤ maxArgs)
      (hArgs_half : maxArgs < 2 ^ (w - 1))
      (hW : maxWidth bR ≤ maxW) (hHid : ∀ v, (CR.p v).numHid ≤ maxHid)
      (hL_w : EB0.kD + L'' < w)
      (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
      (hs1_w : s1FrameSize Nw EB0.ED.P < 2 ^ w)
      (hdeg_half : 1 + 10 * 2 ^ EB0.kD < 2 ^ (w - 1))
      (hWires_w : runCanonRestWireConst EB0 * (maxW + 1) ^ 3 + maxHid < 2 ^ w)
      (hEO : S1EmitOK S_rn EB0.ED libOffD w maxW maxWc)
      (hS1 : S1MemOK S_rn EB0.ED libOffD basePtr wm)
      (hBase300 : 300 ≤ basePtr)
      (hBaseEnd : basePtr + (s1StaticWords S_rn EB0.ED libOffD basePtr).length ≤ hp0)
      (hEq300 : 300 ≤ eqPtr) (hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
      (hEq : CanonEquivMemOK EB eqPtr wm)
      (hS : SymGraphMem wm cfR bR CR hpLo)
      (hcp300 : 300 ≤ cp) (hcp_le : cp ≤ ce) (hce_hp0 : ce ≤ hp0)
      (hW_slot : wm dvW = w) (hEqPtr : wm dvEqTblPtr = eqPtr) (hDTbl : wm dvDTbl = basePtr)
      (hCP : wm dvChoicePtr = cp) (hCE : wm dvChoiceEnd = ce) (hHp : wm dvHeap = hp0)
      (hAllGood : ∀ γ : Fin (cfR.nX * 2 ^ Rd.L' * 2),
        substIterGood S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX)
          (fun γ' ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ' ih.1 ih.2)
          wm cp ce bBitsS bBitsE γ)
      (hChoiceEq : ∀ γ : Fin (cfR.nX * 2 ^ Rd.L' * 2),
        let q := decodeSubstChoice wm cp bBitsS bBitsE (Fintype.card Nw.E) γ.val
        (ι (restTieGrpEquiv' Rd cfR.eX γ)).1 = (q.1, fun e => q.2 (eIdx Nw e)))
      (hEnd : hp0 + runCanonRestPreHeapSz EB numPos sumOps maxArgs < 2 ^ (w - 1))
      {rem : ℕ} (hrem : runCanonRestPreCost EB numPos sumOps maxArgs w ≤ rem),
      let S2 := canonRestPtwS2 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀' Rz ι
      let C2 := canonRestPtwC2 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
        EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀) Rz
        (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
        ι lib 2 initLib.length libOffD heqLib hLibOK hLibB hLibD CR
      let cV := restNPosEquiv Rd cfR.eX
      let cA2 := substArcEquiv (N := Nw) (restTieNonDemEquiv Rd bR Rz cfR.eX)
        (restTieGrpEquiv' Rd cfR.eX)
      let numV := cfR.nX * Rd.G.d * 2 ^ L''
      let numΓ := cfR.nX * 2 ^ Rd.L' * 2
      ∃ wm' rem',
        evalMemStmt w R A u Dc (hRunCanonRestPre EB bBitsS bBitsE maxArgs) wm om rem =
          some (wm', om, rem') ∧
        rem - runCanonRestPreCost EB numPos sumOps maxArgs w ≤ rem' ∧
        (∀ z, wm' z < 2 ^ w) ∧
        hp0 ≤ wm' dvHeap ∧
        wm' dvHeap ≤ hp0 + runCanonRestPreHeapSz EB numPos sumOps maxArgs ∧
        wm' dvChoicePtr = cp + numΓ * (bBitsS + Fintype.card Nw.E * bBitsE) ∧
        wm' dvNextFg = wm' dvCurFg ∧
        FGMem wm' (wm' dvCurFg) S2 cV cA2 hpLo (wm' dvHeap) ∧
        300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numV ≤ wm' dvHeap ∧
        OpsArrMem (sh := (Rd.tieShape bR).substShape (Rd.tiePl bR Rz) ι)
          wm' (wm' dvCurOpsPtr) numV cV C2 hpLo (wm' dvHeap) ∧
        SymGraphGeomMem wm' cfR bR hpLo (wm' dvHeap) ∧
        (∀ p, ∀ op ∈ (C2.p p).ops, op.argsLen ≤ maxArgs) ∧
        (∀ x, 32 ≤ x → x ∉ runCanonRestPreClobs →
          (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro EB cfR hn Rd Nw S_rn Rz bR ι lib libOffD heqLib hLibOK hLibB hLibD F CR
    bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 eqPtr basePtr cp ce
    wm om hwm h300 hHp0 hNP hSumOps hArgs2 hArgsD hArgsC hArgs_half hW hHid hL_w
    hbS_w hbE_w hs1_w hdeg_half hWires_w hEO hS1 hBase300 hBaseEnd hEq300 hEqEnd hEq
    hS hcp300 hcp_le hce_hp0 hW_slot hEqPtr hDTbl hCP hCE hHp hAllGood hChoiceEq
    hEnd rem hrem S2 C2 cV cA2 numV numΓ
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have hEnd_w : hp0 + runCanonRestPreHeapSz EB numPos sumOps maxArgs < 2 ^ w :=
    rpr_half_lt_full hw1 hEnd
  let S := numPos + sumOps + 1
  have hHsplit : runCanonRestSetupHeapConst EB maxArgs * S +
      runCanonRestSubstHeapConst EB maxArgs * S =
        runCanonRestPreHeapSz EB numPos sumOps maxArgs := by
    dsimp only [runCanonRestPreHeapSz, runCanonRestPreHeapConst, S]; ring
  have hCsplit : runCanonRestSetupCostConst EB maxArgs * S * (w + 1) ^ 2 +
      runCanonRestSubstCostConst EB maxArgs * S * (w + 1) ^ 2 + 100 * S * (w + 1) ^ 2 =
      runCanonRestPreCost EB numPos sumOps maxArgs w := by
    dsimp only [runCanonRestPreCost, runCanonRestPreCostConst, S]; ring
  have hEnd_set : hp0 + runCanonRestSetupHeapConst EB maxArgs * S < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left ((Nat.le_add_right _ _).trans_eq hHsplit) hp0) hEnd_w
  have hrem_set : runCanonRestSetupCostConst EB maxArgs * S * (w + 1) ^ 2 ≤ rem :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
      ((Nat.le_add_right _ _).trans_eq hCsplit)) hrem
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h01, h1_hi, h1_tbl, hFG1, hO1_3, hO1_e, hOps1, hG1, hSP1,
      hc1_sum, hc1_args, hf1⟩ :=
    rpr_eval_setup (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw EB0 L'' cf0 hd0 hL0 bR heqLib hLibOK hLibB CR hwm h300 hHp0 hNP hSumOps
      hArgs2 hArgsC hArgs_half hW hHid hL_w hbS_w hbE_w hs1_w hdeg_half hWires_w
      hEq300 hEqEnd hEq hS hEqPtr hDTbl hHp hEnd_set hrem_set
  let hp1 := w1 dvHeap
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have h1_300 : 300 ≤ hp1 := Nat.le_trans h0_300 h01
  have h1_mem0 : ∀ x, 300 ≤ x → x < hp0 → w1 x = wm x := fun x hx1 hx2 =>
    hf1 x (by omega) (rpr_notMem_ge300 (fun y hy => (runCanonRestSetupClobs_ok y hy).2.1) hx1)
      (Or.inl hx2)
  have h1_sc : ∀ s, 32 ≤ s → s < 300 → s ∉ runCanonRestSetupClobs → w1 s = wm s :=
    fun s h1 h2 hn' => hf1 s h1 hn' (Or.inl (Nat.lt_of_lt_of_le h2 h0_300))
  have h1_keep : ∀ s ∈ runCanonRestPreKeepList, s ∉ runCanonRestSetupClobs :=
    fun s hs hm => (runCanonRestSetupClobs_ok s hm).2.2.1 hs
  have h1_W : w1 dvW = w :=
    (h1_sc _ (by decide) (by decide) (h1_keep _ (by decide))).trans hW_slot
  have h1_CE : w1 dvChoiceEnd = ce :=
    (h1_sc _ (by decide) (by decide) (h1_keep _ (by decide))).trans hCE
  have h1_CP : w1 dvChoicePtr = cp :=
    (h1_sc _ (by decide) (by decide)
      (fun hm => (runCanonRestSetupClobs_ok _ hm).2.2.2 rfl)).trans hCP
  have hS1_1 : S1MemOK S_rn EB0.ED libOffD basePtr w1 :=
    s1MemOK_of_frame hS1 fun x hx1 hx2 =>
      h1_mem0 x (Nat.le_trans hBase300 hx1) (Nat.lt_of_lt_of_le hx2 hBaseEnd)
  have htape1 : ∀ x, cp ≤ x → x < ce → w1 x = wm x := fun x hx1 hx2 =>
    h1_mem0 x (Nat.le_trans hcp300 hx1) (Nat.lt_of_lt_of_le hx2 hce_hp0)
  have hGood1 : ∀ γ : Fin numΓ, substIterGood S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX)
      (fun γ' ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ' ih.1 ih.2)
      w1 cp ce bBitsS bBitsE γ := fun γ =>
    (costBd_substIterGood_iff _ _ _ _ γ htape1).mpr (hAllGood γ)
  have hCh1 : ∀ γ : Fin numΓ,
      let (valS, valSep) := decodeSubstChoice w1 cp bBitsS bBitsE (Fintype.card Nw.E) γ.val
      (ι (restTieGrpEquiv' Rd cfR.eX γ)).1 = (valS, fun e => valSep (eIdx Nw e)) := fun γ => by
    rw [costBd_decodeSubstChoice_congr (hAllGood γ).1 htape1]
    exact hChoiceEq γ
  have hnp_eq : cfR.G.numPos = cfR.nX * 2 ^ L'' * 2 ^ EB0.kD := by
    rw [canonCfg_numPos]
    change cfR.nX * 2 ^ (EB0.kD + L'') = _
    rw [pow_add]; ring
  have hnumV_eq : numV = cfR.G.numPos := by
    rw [hnp_eq]; change cfR.nX * 2 ^ EB0.kD * 2 ^ L'' = _; ring
  have hnG_le : cfR.nX * 2 ^ L'' ≤ numPos := by
    refine Nat.le_trans ?_ hNP
    rw [hnp_eq]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hTieEnd : hp0 + runCanonRestTieHeapConst EB0.kD maxArgs * S < 2 ^ (w - 1) := by
    refine Nat.lt_of_le_of_lt (Nat.add_le_add_left ?_ hp0) hEnd
    have hle : runCanonRestTieHeapConst EB0.kD maxArgs ≤ runCanonRestPreHeapConst EB maxArgs :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact Nat.mul_le_mul_right S hle
  obtain ⟨hV_half, hA1_half, hA2_half⟩ := rpr_halves hNP hnp_eq hTieEnd
  have hsz_sub := rpr_subst_sz_le (D := 2 ^ EB0.kD) hNP hnG_le hc1_sum
  let C1 := canonRestPtwC1 cfR EB0.kD L'' hn EB0.Dg rfl rfl bR lib 2 initLib.length
    heqLib hLibOK hLibB CR
  let sOps1 := ∑ k : Fin numV, (C1.p (cV k)).ops.length
  have hSubH : buildSubstHeapSz S_rn EB0.ED numV numV numΓ (1 + 2 * 2 ^ EB0.kD)
      (1 + 10 * 2 ^ EB0.kD) maxArgs sOps1 ≤ runCanonRestSubstHeapConst EB maxArgs * S := by
    refine (costBd_buildSubstHeapSz_le _ _ _ _ _ _ _ _ _).trans ?_
    have hs : numV + numV + numΓ + sOps1 + 1 ≤ (4 + 4 * 2 ^ EB0.kD) * S := by
      rw [hnumV_eq]; exact hsz_sub
    exact (Nat.mul_le_mul_left _ hs).trans_eq (by
      dsimp only [runCanonRestSubstHeapConst, EB, bridge_normalizeExplicitParams]; ring)
  have hSubC : buildSubstCost S_rn EB0.ED numV numV numΓ (1 + 2 * 2 ^ EB0.kD)
      (1 + 10 * 2 ^ EB0.kD) maxArgs sOps1 bBitsS bBitsE w (eC 2) ≤
      runCanonRestSubstCostConst EB maxArgs * S * (w + 1) ^ 2 := by
    refine (costBd_buildSubstCost_le _ _ _ _ _ _ _ _ _ 2 hbS_w hbE_w).trans
      (Nat.mul_le_mul_right _ ?_)
    have hs : numV + numV + numΓ + sOps1 + 1 ≤ (4 + 4 * 2 ^ EB0.kD) * S := by
      rw [hnumV_eq]; exact hsz_sub
    exact (Nat.mul_le_mul_left _ hs).trans_eq (by
      dsimp only [runCanonRestSubstCostConst, EB, bridge_normalizeExplicitParams]; ring)
  have hEnd2_le : hp1 + buildSubstHeapSz S_rn EB0.ED numV numV numΓ (1 + 2 * 2 ^ EB0.kD)
      (1 + 10 * 2 ^ EB0.kD) maxArgs sOps1 ≤
      hp0 + runCanonRestPreHeapSz EB numPos sumOps maxArgs :=
    (Nat.add_le_add h1_hi hSubH).trans_eq (by rw [Nat.add_assoc, hHsplit])
  have hCsum : runCanonRestSetupCostConst EB maxArgs * S * (w + 1) ^ 2 +
      buildSubstCost S_rn EB0.ED numV numV numΓ (1 + 2 * 2 ^ EB0.kD)
        (1 + 10 * 2 ^ EB0.kD) maxArgs sOps1 bBitsS bBitsE w (eC 2) + 100 ≤
      runCanonRestPreCost EB numPos sumOps maxArgs w :=
    (Nat.add_le_add (Nat.add_le_add le_rfl hSubC) (rpr_100_le S w (Nat.succ_pos _))).trans_eq
      hCsplit
  have hr1_ok := rpr_rem_step (by rw [← Nat.add_assoc]; exact hCsum) hrem hr1
  have hdg := canonRest_deg_bounds cfR EB0.kD L'' hn EB0.Dg rfl rfl bR Rz ι
  have hall := runCanonRest_all_bounds EB0 cfR L'' rfl rfl bR EB.hH' EB.hC₀'
    EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀)
    (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
    ι libOffD heqLib hLibOK hLibB hLibD CR hNP hSumOps hW hHid
  have h2_lt : 2 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 9)
    (Nat.pow_le_pow_right (by decide) hw)
  have hce_w : ce + 1 < 2 ^ w := by
    have hpos : 1 ≤ runCanonRestPreHeapSz EB numPos sumOps maxArgs :=
      Nat.mul_pos (by
        dsimp only [runCanonRestPreHeapConst, runCanonRestSetupHeapConst,
          runCanonRestTieHeapConst]; omega) (Nat.succ_pos _)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add hce_hp0 hpos) hEnd_w
  have hdeg1_half : 1 + 2 * 2 ^ EB0.kD < 2 ^ (w - 1) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) 1) hdeg_half
  have hNA'_half : 3 * (numV + numΓ * Fintype.card Nw.E) < 2 ^ (w - 1) := by
    rw [hnumV_eq, restPlan_card_E]; exact hA2_half
  obtain ⟨w2, r2, ev2, hr2, hFG2, hO2_3, hO2_e, hOps2, h2_cp, h12, h2_hi, hc2_args, hf2⟩ :=
    evalMemStmt_hBuildSubst (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX)
      (fun γ' ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ' ih.1 ih.2)
      (canonTieSlots Rd bR) (Rd.tiePl bR Rz) ι
      (canonRestSupOut Rd bR Rz) (canonRestSupOut_nodup Rd bR Rz) (canonRestSupOut_mem Rd bR Rz)
      (canonRestSupIn Rd bR Rz) (canonRestSupIn_nodup Rd bR Rz) (canonRestSupIn_mem Rd bR Rz)
      (canonRestDemU Rd bR Rz) (canonRestDemU_nodup Rd bR Rz) (canonRestDemU_mem Rd bR Rz)
      (canonRestDemW Rd bR Rz) (canonRestDemW_nodup Rd bR Rz) (canonRestDemW_mem Rd bR Rz)
      (canonRestSites Rd bR Rz) (canonRestSites_nodup Rd bR Rz) (canonRestSites_mem Rd bR Rz)
      cV (restTArcEquiv Rd cfR.eX) (restTieNonDemEquiv Rd bR Rz cfR.eX)
      lib 2 heqLib hLibOK hLibD (eC 2) (by simp [HExpr.depth]) trivial C1
      (fun γ ih => (canonRest_tieWd_le Rd bR γ ih).trans hW)
      hEO hS1_1 hFG1 hOps1 hSP1
      hBase300 (Nat.le_trans hBaseEnd h01) h300 (Nat.le_trans hHp0 h01) le_rfl
      hO1_3 hO1_e le_rfl hcp300 hcp_le hce_w (Nat.le_trans hce_hp0 h01) hbS_w hbE_w
      (fun p => ⟨hdg.1 p, hdg.2.1 p⟩) (fun p => ⟨hdg.2.2.1 p, hdg.2.2.2.1 p⟩)
      hc1_args ⟨hArgsD, hArgs2⟩ hdeg1_half hdeg_half hArgs_half
      (lt_of_eq_of_lt hnumV_eq hV_half)
      (by change numV + cfR.nX * 2 ^ L'' * 2 * (2 ^ EB0.kD * 2 ^ EB0.kD) < _
          rw [hnumV_eq]; exact hA1_half)
      hNA'_half
      (fun p => Nat.lt_of_le_of_lt (hall.1 p) hWires_w)
      (Nat.lt_of_le_of_lt hEnd2_le hEnd_w)
      h1_tbl h1_W rfl rfl rfl rfl h1_CP h1_CE
      (fun _ _ => ⟨trivial, by simp only [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h2_lt]⟩)
      hw1_lt hGood1 hCh1 (Nat.le_trans (Nat.le_add_right _ _) hr1_ok)
  have hw2_lt := (evalMemStmt_props w R A u Dc hw1 r1 _ w1 om w2 om r2 ev2 hw1_lt).2
  let hp2 := w2 dvHeap
  have hr2_ok : 100 ≤ r2 := rpr_rem_step le_rfl hr1_ok hr2
  obtain ⟨w3, r3, ev3, hr3, hw3_lt, h3_nfg, hf3⟩ :=
    runCanonRest_eval_assign_var (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      hw dvNextFg dvCurFg (by decide) (by decide) hw2_lt hr2_ok
  have h3_hp : w3 dvHeap = hp2 := hf3 _ (by decide) (by decide)
  have h3_fg : w3 dvCurFg = w2 dvCurFg := hf3 _ (by decide) (by decide)
  have h3_ops : w3 dvCurOpsPtr = w2 dvCurOpsPtr := hf3 _ (by decide) (by decide)
  have h3_cp : w3 dvChoicePtr = w2 dvChoicePtr := hf3 _ (by decide) (by decide)
  have h3_mem : ∀ x, 300 ≤ x → w3 x = w2 x := fun x hx =>
    hf3 x (by omega) (by dsimp only [dvNextFg]; omega)
  have h2_mem : ∀ x, 300 ≤ x → x < hp1 → w2 x = w1 x := fun x hx1 hx2 =>
    hf2 x (by omega) (rpr_notMem_ge300 (fun y hy => (runCanonRest_buildSubstClobs_ok y hy).2.1) hx1)
      (Or.inl hx2)
  have h31_keep : ∀ s, 32 ≤ s → s < 300 → s ∈ runCanonRestPreKeepList → s ≠ dvNextFg →
      w3 s = w1 s := fun s h1 h2 hk hne =>
    (hf3 s h1 hne).trans (hf2 s h1 (fun hm => (runCanonRest_buildSubstClobs_ok s hm).2.2 hk)
      (Or.inl (Nat.lt_of_lt_of_le h2 h1_300)))
  have hFG3 : FGMem w3 (w3 dvCurFg) S2 cV cA2 hpLo (w3 dvHeap) := by
    rw [h3_fg, h3_hp]
    exact fgMem_frame hFG2 fun x hx1 _ => h3_mem x (Nat.le_trans h300 hx1)
  have hOps3 : OpsArrMem (sh := (Rd.tieShape bR).substShape (Rd.tiePl bR Rz) ι)
      w3 (w3 dvCurOpsPtr) numV cV C2 hpLo (w3 dvHeap) := by
    rw [h3_ops, h3_hp]
    have hOps2' : OpsArrMem (sh := (Rd.tieShape bR).substShape (Rd.tiePl bR Rz) ι)
        w2 (w2 dvCurOpsPtr) numV cV C2 hpLo hp2 := hOps2
    exact opsArrMem_frame (sh := (Rd.tieShape bR).substShape (Rd.tiePl bR Rz) ι) cV hOps2'
      (fun x hx1 _ => h3_mem x (Nat.le_trans hO2_3 hx1))
      (fun x hx1 _ => h3_mem x (Nat.le_trans h300 hx1))
  have hG3 : SymGraphGeomMem w3 cfR bR hpLo (w3 dvHeap) := by
    rw [h3_hp]
    refine runCanonRest_geomMem_frame hG1 h12 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      (fun x hx1 hx2 => (h3_mem x (Nat.le_trans h300 hx1)).trans
        (h2_mem x (Nat.le_trans h300 hx1) hx2)) <;>
      exact h31_keep _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨w3, r3,
    hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2 ev3),
    rpr_rem_fin3 hCsum hr1 hr2 hr3, hw3_lt,
    h3_hp.symm ▸ Nat.le_trans h01 h12,
    h3_hp.symm ▸ Nat.le_trans h2_hi hEnd2_le,
    h3_cp.trans h2_cp, h3_nfg.trans h3_fg.symm, hFG3,
    h3_ops.symm ▸ hO2_3, by rw [h3_ops, h3_hp]; exact hO2_e,
    hOps3, hG3, hc2_args, fun x hx hnot hrg => ?_⟩
  rw [h3_hp] at hrg
  have hn1 : x ∉ runCanonRestSetupClobs := fun hm =>
    hnot (List.mem_append_left _ (List.mem_append_left _ hm))
  have hn2 : x ∉ buildSubstClobs := fun hm =>
    hnot (List.mem_append_left _ (List.mem_append_right _ hm))
  have hn3 : x ≠ dvNextFg := fun hm =>
    hnot (List.mem_append_right _ (List.mem_singleton.mpr hm))
  exact (hf3 x hx hn3).trans
    ((hf2 x hx hn2 (rpr_rg_widen hrg h01 le_rfl)).trans
      (hf1 x hx hn1 (rpr_rg_widen hrg le_rfl h12)))

private lemma rpr_pc_mid {w pc pc1 : ℕ} {s1 s2 s3 : MemStmt}
    (hpc : pc + 5 * (compileMemStmt w (.seq s1 (.seq s2 s3))).instrCount < 2 ^ w)
    (hpc1 : pc1 = pc + 5 * (compileMemStmt w s1).instrCount) :
    pc1 + 5 * (compileMemStmt w s2).instrCount < 2 ^ w := by
  dsimp only [compileMemStmt, RStmt.instrCount] at hpc
  omega

lemma evalRStmt_hRunCanonRestPre_reject {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (EB0 : ExplicitLaneSymBlockParams) (L'' : ℕ)
    (cf0 : CanonCfg) (hd0 : cf0.G.d = 2 ^ degExp EB0.s₀) (hL0 : cf0.G.L = EB0.kD + L'') :
    let EB := bridge_normalizeExplicitParams EB0
    let cfR := canonRaiseCfg cf0 (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd0 hL0
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
    let S_rn := deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat
    ∀ (bR : cfR.G.Arc → ℕ) {lib : List TermCircuit} (libOffD : ℕ)
      (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
      (hLibOK : LibTrieOK lib [])
      (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
        lib[initLib.length + i]? = some (compileLib basicLib)[i])
      {F : LaneFactors cfR.G bR}
      (CR : CanonSymFactors (laneCanonSlots cfR.G bR) (laneToFG F) lib)
      {bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 eqPtr basePtr cp ce : ℕ}
      (m : SeqMachine) (rk rem : ℕ)
      (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
      (hwm : ∀ z, m.workMem z < 2 ^ w)
      (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
      (hNP : cfR.G.numPos ≤ numPos)
      (hSumOps : ∑ v : cfR.G.Pos, (CR.p v).ops.length ≤ sumOps)
      (hArgs2 : 2 ≤ maxArgs) (hArgsC : ∀ v, ∀ op ∈ (CR.p v).ops, op.argsLen ≤ maxArgs)
      (hArgs_half : maxArgs < 2 ^ (w - 1))
      (hW : maxWidth bR ≤ maxW) (hHid : ∀ v, (CR.p v).numHid ≤ maxHid)
      (hL_w : EB0.kD + L'' < w)
      (hbS_w : bBitsS ≤ w) (hbE_w : bBitsE ≤ w)
      (hs1_w : s1FrameSize Nw EB0.ED.P < 2 ^ w)
      (hdeg_half : 1 + 10 * 2 ^ EB0.kD < 2 ^ (w - 1))
      (_hWires_w : runCanonRestWireConst EB0 * (maxW + 1) ^ 3 + maxHid < 2 ^ w)
      (_hEO : S1EmitOK S_rn EB0.ED libOffD w maxW maxWc)
      (_hS1 : S1MemOK S_rn EB0.ED libOffD basePtr m.workMem)
      (_hBase300 : 300 ≤ basePtr)
      (_hBaseEnd : basePtr + (s1StaticWords S_rn EB0.ED libOffD basePtr).length ≤ hp0)
      (_hEq300 : 300 ≤ eqPtr) (_hEqEnd : eqPtr + canonEquivSize EB.kD EB.s₀ ≤ hp0)
      (_hEq : CanonEquivMemOK EB eqPtr m.workMem)
      (_hS : SymGraphMem m.workMem cfR bR CR hpLo)
      (_hcp300 : 300 ≤ cp) (_hcp_le : cp ≤ ce) (_hce_hp0 : ce ≤ hp0)
      (_hW_slot : m.workMem dvW = w) (_hEqPtr : m.workMem dvEqTblPtr = eqPtr)
      (_hDTbl : m.workMem dvDTbl = basePtr)
      (_hCP : m.workMem dvChoicePtr = cp) (_hCE : m.workMem dvChoiceEnd = ce)
      (_hHp : m.workMem dvHeap = hp0)
      (_hBad : ¬ ∀ γ : Fin (cfR.nX * 2 ^ Rd.L' * 2),
        substIterGood S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX)
          (fun γ' ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ' ih.1 ih.2)
          m.workMem cp ce bBitsS bBitsE γ)
      (_hEnd : hp0 + runCanonRestPreHeapSz EB numPos sumOps maxArgs < 2 ^ (w - 1))
      (_hrem : runCanonRestPreCost EB numPos sumOps maxArgs w ≤ rem)
      (_hpc : m.pc + 5 * (compileMemStmt w
        (hRunCanonRestPre EB bBitsS bBitsE maxArgs)).instrCount < 2 ^ w),
      evalRStmt w R A u Dc (fun _ => false)
        (compileMemStmt w (hRunCanonRestPre EB bBitsS bBitsE maxArgs)) m rk rem = none := by
  intro EB cfR hn Rd Nw S_rn bR lib libOffD heqLib hLibOK hLibB F CR
    bBitsS bBitsE maxArgs numPos sumOps maxW maxHid maxWc hpLo hp0 eqPtr basePtr cp ce
    m rk rem hp hh hz hwm h300 hHp0 hNP hSumOps hArgs2 hArgsC hArgs_half hW hHid
    hL_w hbS_w hbE_w hs1_w hdeg_half hWires_w hEO hS1 hBase300 hBaseEnd hEq300 hEqEnd
    hEq hS hcp300 hcp_le hce_hp0 hW_slot hEqPtr hDTbl hCP hCE hHp hBad hEnd hrem hpc
  have hw1 : 1 ≤ w := Nat.le_trans (by decide) hw
  have hw2 : 2 ≤ w := Nat.le_trans (by decide) hw
  have h512 : 512 ≤ 2 ^ w := (by decide : 512 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right (by decide) hw)
  have hEnd_w : hp0 + runCanonRestPreHeapSz EB numPos sumOps maxArgs < 2 ^ w :=
    rpr_half_lt_full hw1 hEnd
  let S := numPos + sumOps + 1
  have hHsplit : runCanonRestSetupHeapConst EB maxArgs * S +
      runCanonRestSubstHeapConst EB maxArgs * S =
        runCanonRestPreHeapSz EB numPos sumOps maxArgs := by
    dsimp only [runCanonRestPreHeapSz, runCanonRestPreHeapConst, S]; ring
  have hCsplit : runCanonRestSetupCostConst EB maxArgs * S * (w + 1) ^ 2 +
      runCanonRestSubstCostConst EB maxArgs * S * (w + 1) ^ 2 + 100 * S * (w + 1) ^ 2 =
      runCanonRestPreCost EB numPos sumOps maxArgs w := by
    dsimp only [runCanonRestPreCost, runCanonRestPreCostConst, S]; ring
  have hEnd_set : hp0 + runCanonRestSetupHeapConst EB maxArgs * S < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left ((Nat.le_add_right _ _).trans_eq hHsplit) hp0) hEnd_w
  have hrem_set : runCanonRestSetupCostConst EB maxArgs * S * (w + 1) ^ 2 ≤ rem :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
      ((Nat.le_add_right _ _).trans_eq hCsplit)) hrem
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, h01, h1_hi, h1_tbl, _, _, _, _, _, hSP1, _, _, hf1⟩ :=
    rpr_eval_setup (R := R) (A := A) (u := u) (Dc := Dc) (om := m.outMem)
      hw EB0 L'' cf0 hd0 hL0 bR heqLib hLibOK hLibB CR hwm h300 hHp0 hNP hSumOps
      hArgs2 hArgsC hArgs_half hW hHid hL_w hbS_w hbE_w hs1_w hdeg_half hWires_w
      hEq300 hEqEnd hEq hS hEqPtr hDTbl hHp hEnd_set hrem_set
  refine hReject_seq_right hw2 _ _
    (hRunCanonRestSetup_allSlotsLt w (Nat.le_trans (by decide) h512)
      (Nat.le_trans (by decide) h512) EB bBitsS bBitsE maxArgs)
    m rk rem hwm hp hh hz hpc ev1
    fun m1 r1' rem1 hp1 hh1 hz1 hpc1 hwm1 _ hrem1 _ => ?_
  refine wiring_hReject_seq_left _ _ m1 r1' rem1 ?_
  have h0_300 : 300 ≤ hp0 := Nat.le_trans h300 hHp0
  have h1_mem0 : ∀ x, 300 ≤ x → x < hp0 → w1 x = m.workMem x := fun x hx1 hx2 =>
    hf1 x (by omega) (rpr_notMem_ge300 (fun y hy => (runCanonRestSetupClobs_ok y hy).2.1) hx1)
      (Or.inl hx2)
  have h1_sc : ∀ s, 32 ≤ s → s < 300 → s ∉ runCanonRestSetupClobs → w1 s = m.workMem s :=
    fun s h1 h2 hn' => hf1 s h1 hn' (Or.inl (Nat.lt_of_lt_of_le h2 h0_300))
  have h1_keep : ∀ s ∈ runCanonRestPreKeepList, s ∉ runCanonRestSetupClobs :=
    fun s hs hm => (runCanonRestSetupClobs_ok s hm).2.2.1 hs
  have hS1_1 : S1MemOK S_rn EB0.ED libOffD basePtr w1 :=
    s1MemOK_of_frame hS1 fun x hx1 hx2 =>
      h1_mem0 x (Nat.le_trans hBase300 hx1) (Nat.lt_of_lt_of_le hx2 hBaseEnd)
  have htape1 : ∀ x, cp ≤ x → x < ce → w1 x = m.workMem x := fun x hx1 hx2 =>
    h1_mem0 x (Nat.le_trans hcp300 hx1) (Nat.lt_of_lt_of_le hx2 hce_hp0)
  have hBad1 : ¬ ∀ γ : Fin (cfR.nX * 2 ^ Rd.L' * 2),
      substIterGood S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX)
        (fun γ' ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ' ih.1 ih.2)
        w1 cp ce bBitsS bBitsE γ :=
    fun h => hBad fun γ => (costBd_substIterGood_iff _ _ _ _ γ htape1).mp (h γ)
  let numV := cfR.nX * Rd.G.d * 2 ^ L''
  let numΓ := cfR.nX * 2 ^ Rd.L' * 2
  have hnp_eq : cfR.G.numPos = cfR.nX * 2 ^ L'' * 2 ^ EB0.kD := by
    rw [canonCfg_numPos]; change cfR.nX * 2 ^ (EB0.kD + L'') = _; rw [pow_add]; ring
  have hnumV_eq : numV = cfR.G.numPos := by
    rw [hnp_eq]; change cfR.nX * 2 ^ EB0.kD * 2 ^ L'' = _; ring
  have hnG_le : cfR.nX * 2 ^ L'' ≤ numPos := by
    refine Nat.le_trans ?_ hNP
    rw [hnp_eq]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hsz_sub : numV + numV + numΓ + 0 + 1 ≤ (4 + 4 * 2 ^ EB0.kD) * S := by
    rw [hnumV_eq]; exact rpr_subst_sz_le hNP hnG_le (Nat.zero_le _)
  have hP1H : buildSubstPass1HeapSz S_rn EB0.ED numΓ ≤
      runCanonRestSubstHeapConst EB maxArgs * S :=
    (costBd_buildSubstPass1HeapSz_le S_rn EB0.ED numV numV numΓ (1 + 2 * 2 ^ EB0.kD)
      (1 + 10 * 2 ^ EB0.kD) maxArgs 0).trans
      ((costBd_buildSubstHeapSz_le _ _ _ _ _ _ _ _ _).trans
        ((Nat.mul_le_mul_left _ hsz_sub).trans_eq (by
          dsimp only [runCanonRestSubstHeapConst, EB, bridge_normalizeExplicitParams]; ring)))
  have hSubC : buildSubstCost S_rn EB0.ED numV numV numΓ (1 + 2 * 2 ^ EB0.kD)
      (1 + 10 * 2 ^ EB0.kD) maxArgs 0 bBitsS bBitsE w (eC 2) ≤
      runCanonRestSubstCostConst EB maxArgs * S * (w + 1) ^ 2 :=
    (costBd_buildSubstCost_le _ _ _ _ _ _ _ _ _ 2 hbS_w hbE_w).trans
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hsz_sub).trans_eq (by
        dsimp only [runCanonRestSubstCostConst, EB, bridge_normalizeExplicitParams]; ring)))
  have hEnd_p1 : w1 dvHeap + buildSubstPass1HeapSz S_rn EB0.ED numΓ < 2 ^ w :=
    Nat.lt_of_le_of_lt ((Nat.add_le_add h1_hi hP1H).trans_eq (by rw [Nat.add_assoc, hHsplit]))
      hEnd_w
  have hce_w : ce + 1 < 2 ^ w := by
    have hpos : 1 ≤ runCanonRestPreHeapSz EB numPos sumOps maxArgs :=
      Nat.mul_pos (by
        dsimp only [runCanonRestPreHeapConst, runCanonRestSetupHeapConst,
          runCanonRestTieHeapConst]; omega) (Nat.succ_pos _)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add hce_hp0 hpos) hEnd_w
  have hr_sub : buildSubstCost S_rn EB0.ED numV numV numΓ (1 + 2 * 2 ^ EB0.kD)
      (1 + 10 * 2 ^ EB0.kD) maxArgs 0 bBitsS bBitsE w (eC 2) ≤ rem1 :=
    Nat.le_trans (rpr_rem_step
      ((Nat.add_le_add le_rfl hSubC).trans ((Nat.le_add_right _ _).trans_eq hCsplit))
      hrem hr1) hrem1
  let Rz := fun a' => (EB0.ED.R a').toOuterWireRealization
  exact evalRStmt_hBuildSubst_reject (R := R) (A := A) (u := u) (Dc := Dc)
    hw S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX)
    (fun γ' ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ' ih.1 ih.2)
    (canonTieSlots Rd bR) (Rd.tiePl bR Rz)
    (canonRestSupOut Rd bR Rz) (canonRestSupOut_nodup Rd bR Rz) (canonRestSupOut_mem Rd bR Rz)
    (canonRestSupIn Rd bR Rz) (canonRestSupIn_nodup Rd bR Rz) (canonRestSupIn_mem Rd bR Rz)
    (canonRestDemU Rd bR Rz) (canonRestDemU_nodup Rd bR Rz) (canonRestDemU_mem Rd bR Rz)
    (canonRestDemW Rd bR Rz) (canonRestDemW_nodup Rd bR Rz) (canonRestDemW_mem Rd bR Rz)
    (canonRestSites Rd bR Rz)
    (restNPosEquiv Rd cfR.eX) (restTArcEquiv Rd cfR.eX) (restTieNonDemEquiv Rd bR Rz cfR.eX)
    (eC 2) (fun γ ih => (canonRest_tieWd_le Rd bR γ ih).trans hW)
    m1 r1' rem1 (hwm1.symm ▸ hSP1)
    hBase300 (Nat.le_trans hBaseEnd h01) le_rfl hEnd_p1 hEO (hwm1.symm ▸ hS1_1)
    hbS_w hbE_w (hwm1.symm ▸ hw1_lt) hp1 hh1 hz1
    (hwm1 ▸ h1_tbl)
    (hwm1 ▸ (h1_sc _ (by decide) (by decide) (h1_keep _ (by decide))).trans hW_slot)
    (congrFun hwm1 dvPlanPtr) (congrFun hwm1 dvHeap)
    (hwm1 ▸ (h1_sc _ (by decide) (by decide)
      (fun hm => (runCanonRestSetupClobs_ok _ hm).2.2.2 rfl)).trans hCP)
    (hwm1 ▸ (h1_sc _ (by decide) (by decide) (h1_keep _ (by decide))).trans hCE)
    hcp300 hce_w hcp_le (Nat.le_trans hce_hp0 h01) (hwm1.symm ▸ hBad1) 0 hr_sub
    (rpr_pc_mid hpc hpc1)

end MemStmtDiag

end Superlinear.CompressionBridge
