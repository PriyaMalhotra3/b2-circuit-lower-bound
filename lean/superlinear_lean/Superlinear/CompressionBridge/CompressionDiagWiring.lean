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

public import Superlinear.CompressionBridge.CompressionDiagWiringLoop
public import Superlinear.CompressionBridge.CompressionDiagInitGraph
public import Superlinear.CompressionBridge.CompressionDiagCanonSteps

/-!
# Compression-to-Diag End-to-End Wiring (`compression.md §§1–8`, `proof.md §§Diag 3–5`)

Instantiates `WiringDrivers` with the four compiled `MemStmt` drivers (`hBuildInit`,
`hRunCanonPack`, `hRunCanonRaise`, and `hRunCanonRest`), discharges all asymptotic program,
cost, heap, and word-width budgets via `wiring_schedule_budget`, and combines
`wiring_compMemStmtData_of_drivers` with `compressionDiagBridgeProp_of_memStmtSpec` to prove
`compMemStmtSpec_proved` and `compressionDiagBridgeProp_proved`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §5: `DiagContractionEvalHyp`, `CompressionDiagBridgeHyp`, and Final Theorem -/

section DiagBridgeFinal

/-! #### 5.1. `EB0`-only budget constants and runtime driver bounds -/

private def wrInitIC : ℕ :=
  (compileMemStmt 0 hBuildInit).instrCount

private noncomputable def wrPackSumIC (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  ((List.finRange EB0.s₀).map fun r =>
    (compileMemStmt 0 (hRunCanonPack EB r 0 0 0 0)).instrCount).sum

private def wrRaiseIC (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  (compileMemStmt 0 (hRunCanonRaise (degExp EB0.s₀) EB0.kD 0)).instrCount

private noncomputable def wrRestIC (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  (compileMemStmt 0 (hRunCanonRest EB 0 0 0 0)).instrCount

private noncomputable def wrKProg (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  wiringProgBound EB0 wrInitIC (wrPackSumIC EB0) (wrRaiseIC EB0) (wrRestIC EB0)

private noncomputable def wrPackHeapK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  ∑ r : Fin EB0.s₀, runCanonPackHeapConst EB r (wiringMaxArgs EB0)

private noncomputable def wrPackCostK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  ∑ r : Fin EB0.s₀, runCanonPackCostConst EB r (wiringMaxArgs EB0)

private noncomputable def wrRaiseHeapK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  200 * (wiringMaxArgs EB0 + 1) * 2 ^ EB0.kD

private noncomputable def wrRaiseCostK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  150000 * (wiringMaxArgs EB0 + 1) * 2 ^ EB0.kD

private noncomputable def wrOpsK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  (EB0.s₀ + 1) * canonStepO (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams + 5

private noncomputable def wrStepHeapK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  wrPackHeapK EB0 * (wrOpsK EB0 + 1) +
    wrRaiseHeapK EB0 * (wrOpsK EB0 + 1) +
    runCanonRestHeapConst EB (wiringMaxArgs EB0) * (wrOpsK EB0 + 4 * 2 ^ EB0.kD + 1)

private noncomputable def wrStepCostK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  wrPackCostK EB0 * (wrOpsK EB0 + 1) +
    wrRaiseCostK EB0 * (wrOpsK EB0 + 1) +
    runCanonRestCostConst EB (wiringMaxArgs EB0) * (wrOpsK EB0 + 4 * 2 ^ EB0.kD + 1)

private noncomputable def wrKHeap (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  wiringStaticHeapConst EB0 + (497 + 13 * wrOpsK EB0) +
    (EB0.s₀ + 1) * wrStepHeapK EB0 + 200

private noncomputable def wrKCost (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  wiringStaticCostConst EB0 + 536700 + 120 +
    ((EB0.s₀ + 1) * wrStepCostK EB0 + 174) + wiringTermCostConst EB0

private def wrPackJK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  ∑ r : Fin EB0.s₀, lanePackJ (2 ^ degExp r.val)

private def wrPackDpK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  ∑ r : Fin EB0.s₀, lanePackDPrime (degExp r.val)

private def wrPackD5K (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  ∑ r : Fin EB0.s₀, canonPackDeg5 (degExp r.val)

private def wrPackDegK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  ∑ r : Fin EB0.s₀, runCanonPackDegConst (degExp r.val)

private noncomputable def wrPackWireK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  ∑ r : Fin EB0.s₀, runCanonPackWireConst EB0 (degExp r.val)

private noncomputable def wrPackScoreK (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  ∑ r : Fin EB0.s₀, runCanonPackScoreConst (degExp r.val) (EB0.Esix.C0_nat : ℝ)

private noncomputable def wrKConst (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  wiringStaticConstMin EB0 +
    65 +
    wiringMaxArgs EB0 +
    canonEquivSize EB.kD EB.s₀ +
    (1 + 73 * 2 ^ EB0.kD) +
    s1FrameSize six_site_net EB0.Esix.P +
    s1FrameSize (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)) EB0.ED.P +
    wrPackJK EB0 +
    wrPackDpK EB0 +
    wrPackD5K EB0 +
    wrPackDegK EB0 +
    2 * wrPackWireK EB0 +
    wrPackScoreK EB0 +
    (6 * 2 ^ degExp EB0.s₀ + 1) +
    (runCanonRestWireConst EB0 + 8 * 2 ^ EB0.kD + 2 * 2 ^ degExp EB0.s₀ + 1)

private def wrInitHeap (np0 iOps eB : ℕ) : ℕ :=
  458 * np0 + 13 * iOps + 9 * 2 ^ eB + 30

private noncomputable def wrPackHeap (EB0 : ExplicitLaneSymBlockParams) (np0 sOps : ℕ) : ℕ :=
  wrPackHeapK EB0 * (np0 + sOps + 1)

private noncomputable def wrPackCost (EB0 : ExplicitLaneSymBlockParams) (np0 sOps w : ℕ) : ℕ :=
  wrPackCostK EB0 * (np0 + sOps + 1) * (w + 1) ^ 2

private noncomputable def wrRaiseHeap (EB0 : ExplicitLaneSymBlockParams) (np0 sOps : ℕ) : ℕ :=
  wrRaiseHeapK EB0 * (np0 + sOps + 1)

private noncomputable def wrRaiseCost (EB0 : ExplicitLaneSymBlockParams) (np0 sOps w : ℕ) : ℕ :=
  wrRaiseCostK EB0 * (np0 + sOps + 1) * (w + 1)

private noncomputable def wrRestHeap (EB0 : ExplicitLaneSymBlockParams) (np0 sOps : ℕ) : ℕ :=
  runCanonRestHeapSz (bridge_normalizeExplicitParams EB0) np0
    (4 * 2 ^ EB0.kD * np0 + sOps) (wiringMaxArgs EB0)

private noncomputable def wrRestCost (EB0 : ExplicitLaneSymBlockParams) (np0 sOps w : ℕ) : ℕ :=
  runCanonRestCost (bridge_normalizeExplicitParams EB0) np0
    (4 * 2 ^ EB0.kD * np0 + sOps) (wiringMaxArgs EB0) w

/-! #### 5.2. Clobber and frame helpers -/

private lemma wr_keep_eq_pack : wiringKeepSlots = runCanonPackKeepList := by decide

private lemma wr_keep_eq_rest : wiringKeepSlots = runCanonRestKeepList := by decide

private lemma wr_keep_range : ∀ x ∈ wiringKeepSlots, 32 ≤ x ∧ x < 300 := by decide

private lemma wr_init_keep_range : ∀ x ∈ wiringInitKeepSlots, 32 ≤ x ∧ x < 300 := by decide

private lemma wr_init_clobs_bool :
    buildInitClobbers.all (fun x =>
      decide (32 ≤ x ∧ x < 300) && !decide (x ∈ wiringInitKeepSlots)) = true := by
  decide

private lemma wr_init_clobs_ok :
    ∀ x ∈ buildInitClobbers, 32 ≤ x ∧ x < 300 ∧ x ∉ wiringInitKeepSlots := by
  intro x hx
  have h := List.all_eq_true.mp wr_init_clobs_bool x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma wr_raise_keep_disj :
    ∀ x ∈ wiringKeepSlots,
      ¬ (32 ≤ x ∧ x < 294 ∧
        ¬ (32 ≤ x ∧ x ≤ 48) ∧ ¬ (50 ≤ x ∧ x ≤ 53) ∧ ¬ (63 ≤ x ∧ x ≤ 75) ∧
        x ≠ 164 ∧ ¬ (200 ≤ x ∧ x ≤ 211) ∧ x ≠ 218 ∧ x ≠ 219 ∧ x ≠ 265 ∧ x ≠ 276) := by
  decide

private lemma wr_raise_clobs_ok :
    ∀ x ∈ runCanonRaiseClobs, 32 ≤ x ∧ x < 300 ∧ x ∉ wiringKeepSlots := by
  intro x hx
  have h := runCanonRaiseClobs_ok x hx
  exact ⟨h.1, lt_trans h.2.1 (by decide : 294 < 300), fun hk => wr_raise_keep_disj x hk h⟩

private lemma wr_raise_keep_cp : dvChoicePtr ∉ runCanonRaiseClobs := by
  intro hx
  have h := (runCanonRaiseClobs_ok dvChoicePtr hx).2.2.2.2.2.2.1
  exact h (by decide)

private lemma wr_frame_of_clobs {clobs keep : List ℕ} {wm wm' : ℕ → ℕ} {hpLo hp0 : ℕ}
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hkr : ∀ x ∈ keep, 32 ≤ x ∧ x < 300)
    (hcl : ∀ x ∈ clobs, 32 ≤ x ∧ x < 300 ∧ x ∉ keep)
    (hfr : ∀ x, 32 ≤ x → x ∉ clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) :
    ∀ z, (z ∈ keep ∨ (300 ≤ z ∧ z < hpLo)) → wm' z = wm z := by
  intro z hz
  rcases hz with hk | ⟨hz1, hz2⟩
  · obtain ⟨h1, h2⟩ := hkr z hk
    exact hfr z h1 (fun hc => (hcl z hc).2.2 hk)
      (Or.inl (lt_of_lt_of_le h2 (h300.trans hHp0)))
  · exact hfr z (le_trans (by decide : 32 ≤ 300) hz1)
      (fun hc => Nat.not_lt.mpr hz1 (hcl z hc).2.1)
      (Or.inl (lt_of_lt_of_le hz2 hHp0))

private lemma wr_symGraphMem_hpLo {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib} {hpLo : ℕ}
    (hS : SymGraphMem wm cf b C hpLo) : hpLo ≤ wm dvHeap := by
  rcases hS with ⟨_, _, _, _, h1, h2, h3, h4, _⟩
  exact h1.trans ((Nat.le_add_right _ _).trans (h2.trans
    ((Nat.le_add_right _ _).trans (h3.trans ((Nat.le_add_right _ _).trans h4)))))

/-! #### 5.3. Arithmetic, cost, heap, and word-width helpers -/

private lemma wr_lin_w {a b : ℕ} (h : a ≤ b) (w : ℕ) : a * w + b ≤ b * (w + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right w h) b

private lemma wr_le_fin_sum {s : ℕ} (f : Fin s → ℕ) (r : Fin s) :
    f r ≤ ∑ i : Fin s, f i :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

private lemma wr_w2_le_w1 (w : ℕ) : 2 ^ (w - 2) ≤ 2 ^ (w - 1) :=
  Nat.pow_le_pow_right (by decide) (by omega)

private lemma wr_w1_le_w (w : ℕ) : 2 ^ (w - 1) ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1)

private lemma wr_w2_le_w (w : ℕ) : 2 ^ (w - 2) ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le w 2)

private lemma wr_300_le_pow {w : ℕ} (hw : 12 ≤ w) : 300 ≤ 2 ^ w :=
  le_trans (by decide : 300 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) hw)

private lemma wr_pow_le_5 (w k : ℕ) (hk : k ≤ 5) : (w + 1) ^ k ≤ (w + 1) ^ 5 :=
  Nat.pow_le_pow_right (Nat.succ_pos w) hk

private lemma wr_lift_UW {c x U w k : ℕ} (hx : x ≤ U) (hk : k ≤ 5) :
    c * x * (w + 1) ^ k ≤ c * U * (w + 1) ^ 5 :=
  Nat.mul_le_mul (Nat.mul_le_mul_left c hx) (wr_pow_le_5 w k hk)

private lemma wr_lift_c {c U w : ℕ} (hU : 1 ≤ U) :
    c ≤ c * U * (w + 1) ^ 5 :=
  (Nat.le_mul_of_pos_right c hU).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos w)))

private lemma wr_lift_cW1 {c U w : ℕ} (hU : 1 ≤ U) :
    c * (w + 1) ≤ c * U * (w + 1) ^ 5 := by
  have h1 : w + 1 ≤ (w + 1) ^ 5 := by
    simpa only [pow_one] using wr_pow_le_5 w 1 (by decide)
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right c hU) h1

private lemma wr_lift_cU {c x U w : ℕ} (hx : x ≤ U) :
    c * x ≤ c * U * (w + 1) ^ 5 :=
  (Nat.mul_le_mul_left c hx).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos w)))

private lemma wr_lift_cUW1 {c U w : ℕ} :
    c * U * (w + 1) ≤ c * U * (w + 1) ^ 5 := by
  have h1 : w + 1 ≤ (w + 1) ^ 5 := by
    simpa only [pow_one] using wr_pow_le_5 w 1 (by decide)
  exact Nat.mul_le_mul_left _ h1

private lemma wr_bci_le {n nG U w : ℕ} (hns : n + 3 * nG + 2 ≤ U) (hU : 1 ≤ U) :
    buildCircuitInfoCost n nG w ≤ 16000 * U * (w + 1) ^ 2 := by
  have h1 : decodeTraceCost w + 900 * w + 6000 ≤ 10000 * (w + 1) := by
    have he : decodeTraceCost w + 900 * w + 6000 = 4400 * w + 10000 := by
      dsimp only [decodeTraceCost]; ring
    rw [he]; exact wr_lin_w (by decide) w
  have h2 : 2000 * w + 6000 ≤ 6000 * (w + 1) := wr_lin_w (by decide) w
  have hW : w + 1 ≤ (w + 1) ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos w) (by decide : 1 ≤ 2)
  have ha : (n + 3 * nG + 2) * (decodeTraceCost w + 900 * w + 6000) ≤
      10000 * U * (w + 1) ^ 2 := by
    calc (n + 3 * nG + 2) * (decodeTraceCost w + 900 * w + 6000)
        ≤ U * (10000 * (w + 1)) := Nat.mul_le_mul hns h1
      _ = 10000 * U * (w + 1) := by ring
      _ ≤ 10000 * U * (w + 1) ^ 2 := Nat.mul_le_mul_left _ hW
  have hb : 2000 * w + 6000 ≤ 6000 * U * (w + 1) ^ 2 :=
    h2.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right 6000 hU) hW)
  calc buildCircuitInfoCost n nG w
      = (n + 3 * nG + 2) * (decodeTraceCost w + 900 * w + 6000) + (2000 * w + 6000) := by
        dsimp only [buildCircuitInfoCost]; ring
    _ ≤ 10000 * U * (w + 1) ^ 2 + 6000 * U * (w + 1) ^ 2 := Nat.add_le_add ha hb
    _ = 16000 * U * (w + 1) ^ 2 := by ring

private lemma wr_fig_le {n nG U w : ℕ} (hns : n + 3 * nG + 2 ≤ U) (hU : 1 ≤ U) :
    fillInitGraphCost n nG w ≤ 408000 * U * (w + 1) ^ 2 := by
  have h1 : decodeTraceCost w + 60000 * w + 400000 ≤ 404000 * (w + 1) := by
    have he : decodeTraceCost w + 60000 * w + 400000 = 63500 * w + 404000 := by
      dsimp only [decodeTraceCost]; ring
    rw [he]; exact wr_lin_w (by decide) w
  have h2 : 2000 * w + 4000 ≤ 4000 * (w + 1) := wr_lin_w (by decide) w
  have hW : w + 1 ≤ (w + 1) ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos w) (by decide : 1 ≤ 2)
  have ha : (n + 3 * nG + 2) * (decodeTraceCost w + 60000 * w + 400000) ≤
      404000 * U * (w + 1) ^ 2 := by
    calc (n + 3 * nG + 2) * (decodeTraceCost w + 60000 * w + 400000)
        ≤ U * (404000 * (w + 1)) := Nat.mul_le_mul hns h1
      _ = 404000 * U * (w + 1) := by ring
      _ ≤ 404000 * U * (w + 1) ^ 2 := Nat.mul_le_mul_left _ hW
  have hb : 2000 * w + 4000 ≤ 4000 * U * (w + 1) ^ 2 :=
    h2.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right 4000 hU) hW)
  calc fillInitGraphCost n nG w
      = (n + 3 * nG + 2) * (decodeTraceCost w + 60000 * w + 400000) + (2000 * w + 4000) := by
        dsimp only [fillInitGraphCost]; ring
    _ ≤ 404000 * U * (w + 1) ^ 2 + 4000 * U * (w + 1) ^ 2 := Nat.add_le_add ha hb
    _ = 408000 * U * (w + 1) ^ 2 := by ring

private lemma wr_fiw_le {n nG H U w : ℕ} (hH : 1 ≤ H)
    (hnp : (n + 3 * nG + 2) * 2 * H ≤ U) (hU : 1 ≤ U) :
    fillInitWidthsCost n nG H w ≤ 36000 * U * (w + 1) ^ 2 := by
  have h1 : 64 * 500 + 800 * w + 1500 ≤ 33500 * (w + 1) := by
    have he : 64 * 500 + 800 * w + 1500 = 800 * w + 33500 := by ring
    rw [he]; exact wr_lin_w (by decide) w
  have h2 : 500 * w + 1500 ≤ H * (1500 * (w + 1)) :=
    (wr_lin_w (by decide) w).trans (Nat.le_mul_of_pos_left _ hH)
  have h3 : H * (64 * 500 + 800 * w + 1500) + 500 * w + 1500 ≤ H * (35000 * (w + 1)) := by
    calc H * (64 * 500 + 800 * w + 1500) + 500 * w + 1500
        = H * (64 * 500 + 800 * w + 1500) + (500 * w + 1500) := by ring
      _ ≤ H * (33500 * (w + 1)) + H * (1500 * (w + 1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left H h1) h2
      _ = H * (35000 * (w + 1)) := by ring
  have h4 : 600 * w + 1000 ≤ 1000 * (w + 1) := wr_lin_w (by decide) w
  have hW : w + 1 ≤ (w + 1) ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos w) (by decide : 1 ≤ 2)
  have ha : (n + 3 * nG + 2) * 2 * (H * (64 * 500 + 800 * w + 1500) + 500 * w + 1500) ≤
      35000 * U * (w + 1) ^ 2 := by
    calc (n + 3 * nG + 2) * 2 * (H * (64 * 500 + 800 * w + 1500) + 500 * w + 1500)
        ≤ (n + 3 * nG + 2) * 2 * (H * (35000 * (w + 1))) := Nat.mul_le_mul_left _ h3
      _ = 35000 * ((n + 3 * nG + 2) * 2 * H) * (w + 1) := by ring
      _ ≤ 35000 * U * (w + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hnp) hW
  have hb : 600 * w + 1000 ≤ 1000 * U * (w + 1) ^ 2 :=
    h4.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right 1000 hU) hW)
  calc fillInitWidthsCost n nG H w
      = (n + 3 * nG + 2) * 2 * (H * (64 * 500 + 800 * w + 1500) + 500 * w + 1500) +
          (600 * w + 1000) := by dsimp only [fillInitWidthsCost]; ring
    _ ≤ 35000 * U * (w + 1) ^ 2 + 1000 * U * (w + 1) ^ 2 := Nat.add_le_add ha hb
    _ = 36000 * U * (w + 1) ^ 2 := by ring

private lemma wr_eivo_le {np A H eB B0 R U w : ℕ} (hA : 1 ≤ A) (heB : eB ≤ w)
    (hHB : H * B0 = R) (hnp : np ≤ U) (hRA : R * A ≤ U) (hU : 1 ≤ U) :
    emitInitVertOpsCost np A H eB B0 w ≤ 76200 * U * (w + 1) ^ 2 := by
  have hW : w + 1 ≤ (w + 1) ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos w) (by decide : 1 ≤ 2)
  have hbase : emitInitVertOpsBaseCost eB w + 200 ≤ 25200 * (w + 1) ^ 2 := by
    have h1 : 8500 * w + 19200 ≤ 19200 * (w + 1) ^ 2 :=
      (wr_lin_w (by decide) w).trans (Nat.mul_le_mul_left _ hW)
    have h2 : eB * (400 * w + 6000) ≤ 6000 * (w + 1) ^ 2 := by
      calc eB * (400 * w + 6000)
          ≤ (w + 1) * (6000 * (w + 1)) :=
            Nat.mul_le_mul (heB.trans (Nat.le_succ w)) (wr_lin_w (by decide) w)
        _ = 6000 * (w + 1) ^ 2 := by ring
    calc emitInitVertOpsBaseCost eB w + 200
        = (8500 * w + 19200) + eB * (400 * w + 6000) := by
          dsimp only [emitInitVertOpsBaseCost, decodeTraceCost]; ring
      _ ≤ 19200 * (w + 1) ^ 2 + 6000 * (w + 1) ^ 2 := Nat.add_le_add h1 h2
      _ = 25200 * (w + 1) ^ 2 := by ring
  have ha : np * (emitInitVertOpsBaseCost eB w + 200) ≤ 25200 * U * (w + 1) ^ 2 := by
    calc np * (emitInitVertOpsBaseCost eB w + 200)
        ≤ U * (25200 * (w + 1) ^ 2) := Nat.mul_le_mul hnp hbase
      _ = 25200 * U * (w + 1) ^ 2 := by ring
  have h4A : 4 + A ≤ 5 * A := by omega
  have hb : (4 + A) * w * H * B0 * (2000 * w + 10000) ≤ 50000 * U * (w + 1) ^ 2 := by
    calc (4 + A) * w * H * B0 * (2000 * w + 10000)
        = (4 + A) * w * (H * B0) * (2000 * w + 10000) := by ring
      _ = (4 + A) * w * R * (2000 * w + 10000) := by rw [hHB]
      _ ≤ (5 * A) * (w + 1) * R * (10000 * (w + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right R (Nat.mul_le_mul h4A (Nat.le_succ w)))
            (wr_lin_w (by decide) w)
      _ = 50000 * (R * A) * (w + 1) ^ 2 := by ring
      _ ≤ 50000 * U * (w + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRA)
  have hc : 500 * w + 1000 ≤ 1000 * U * (w + 1) ^ 2 :=
    (wr_lin_w (by decide) w).trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right 1000 hU) hW)
  calc emitInitVertOpsCost np A H eB B0 w
      = np * (emitInitVertOpsBaseCost eB w + 200) +
          (4 + A) * w * H * B0 * (2000 * w + 10000) + (500 * w + 1000) := by
        dsimp only [emitInitVertOpsCost]; ring
    _ ≤ 25200 * U * (w + 1) ^ 2 + 50000 * U * (w + 1) ^ 2 + 1000 * U * (w + 1) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add ha hb) hc
    _ = 76200 * U * (w + 1) ^ 2 := by ring

private lemma wr_ns_le_np0 (n nG eH : ℕ) :
    n + 3 * nG + 2 ≤ wiringNumPos0 n nG eH := by
  dsimp only [wiringNumPos0]
  exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos eH))

private lemma wr_buildInitCost_le {n nG A eB eH N w : ℕ} (hA : 1 ≤ A) (heB : eB ≤ w) :
    buildInitCost n nG A (2 ^ eH) eB (2 ^ eB) w ≤
      536700 * (wiringNumPos0 n nG eH + 2 ^ (eB + eH) * A + N + 1) * (w + 1) ^ 2 := by
  set np0 := wiringNumPos0 n nG eH
  set R := 2 ^ (eB + eH)
  set U := np0 + R * A + N + 1
  have hU : 1 ≤ U := Nat.le_add_left 1 _
  have hnp : np0 ≤ U :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hRA : R * A ≤ U :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hns : n + 3 * nG + 2 ≤ U := (wr_ns_le_np0 n nG eH).trans hnp
  have hnp' : 2 * (n + 3 * nG + 2) * 2 ^ eH ≤ U := by
    have he : 2 * (n + 3 * nG + 2) * 2 ^ eH = np0 := by dsimp only [np0, wiringNumPos0]; ring
    rw [he]; exact hnp
  have hHB : 2 ^ eH * 2 ^ eB = R := by rw [Nat.mul_comm, ← pow_add]
  have h1 := wr_bci_le (w := w) hns hU
  have h2 := wr_fig_le (w := w) hns hU
  have h3 := wr_fiw_le (w := w) (Nat.one_le_two_pow (n := eH)) hnp hU
  have h4 := wr_eivo_le (w := w) hA heB hHB hnp' hRA hU
  have h5 : 500 ≤ 500 * U * (w + 1) ^ 2 :=
    (Nat.le_mul_of_pos_right 500 hU).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos w)))
  calc buildInitCost n nG A (2 ^ eH) eB (2 ^ eB) w
      = buildCircuitInfoCost n nG w + fillInitGraphCost n nG w +
          fillInitWidthsCost n nG (2 ^ eH) w +
          emitInitVertOpsCost (2 * (n + 3 * nG + 2) * 2 ^ eH) A (2 ^ eH) eB (2 ^ eB) w + 500 := rfl
    _ ≤ 16000 * U * (w + 1) ^ 2 + 408000 * U * (w + 1) ^ 2 + 36000 * U * (w + 1) ^ 2 +
          76200 * U * (w + 1) ^ 2 + 500 * U * (w + 1) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5
    _ = 536700 * U * (w + 1) ^ 2 := by ring

private lemma wr_init_heap_aux {hp0 n nG eB eH sum0 iOps : ℕ} (hs : sum0 ≤ iOps) :
    hp0 + 5 * n + 17 * nG + 8 +
      6 * (2 * (n + 3 * nG + 2) * 64) +
      64 * (2 * (n + 3 * nG + 2) * 2 ^ eH) +
      4 * (2 * (n + 3 * nG + 2) * 2 ^ eH) +
      13 * sum0 + 9 * 2 ^ eB + 30 ≤
      hp0 + wrInitHeap (wiringNumPos0 n nG eH) iOps eB := by
  set ns := n + 3 * nG + 2
  set np0 := wiringNumPos0 n nG eH
  have h1 : 5 * n + 17 * nG + 8 ≤ 6 * ns := by dsimp only [ns]; omega
  have h3 : 2 * ns ≤ 2 * ns * 2 ^ eH := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos eH)
  have h4 : 2 * ns * 2 ^ eH = np0 := by dsimp only [np0, wiringNumPos0, ns]; ring
  have h5 : 6 * ns ≤ 6 * np0 := by
    rw [← h4]; exact Nat.mul_le_mul_left 6 (le_trans (by omega : ns ≤ 2 * ns) h3)
  have h6 : 6 * (2 * ns * 64) ≤ 384 * np0 := by
    calc 6 * (2 * ns * 64) = 384 * (2 * ns) := by ring
      _ ≤ 384 * (2 * ns * 2 ^ eH) := Nat.mul_le_mul_left 384 h3
      _ = 384 * np0 := by rw [h4]
  have h7 : 13 * sum0 ≤ 13 * iOps := Nat.mul_le_mul_left 13 hs
  dsimp only [wrInitHeap]
  rw [h4]; omega

private lemma wr_ops_bounds {np0 RA N sOps Ko D w : ℕ}
    (hs : sOps ≤ Ko * (np0 + RA) * (w + 1)) :
    let U := np0 + RA + N + 1
    sOps ≤ Ko * U * (w + 1) ∧
    np0 + sOps + 1 ≤ (Ko + 1) * U * (w + 1) ∧
    np0 + (4 * D * np0 + sOps) + 1 ≤ (Ko + 4 * D + 1) * U * (w + 1) := by
  intro U
  have hW : 1 ≤ w + 1 := Nat.succ_pos w
  have h1 : np0 + RA ≤ U := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hsU : sOps ≤ Ko * U * (w + 1) :=
    hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Ko h1))
  have hnp1 : np0 + 1 ≤ U * (w + 1) := by
    have : np0 + 1 ≤ U := by dsimp only [U]; omega
    exact this.trans (Nat.le_mul_of_pos_right U hW)
  have hnp : np0 ≤ U * (w + 1) := (Nat.le_succ np0).trans hnp1
  refine ⟨hsU, ?_, ?_⟩
  · calc np0 + sOps + 1 = sOps + (np0 + 1) := by ring
      _ ≤ Ko * U * (w + 1) + U * (w + 1) := Nat.add_le_add hsU hnp1
      _ = (Ko + 1) * U * (w + 1) := by ring
  · calc np0 + (4 * D * np0 + sOps) + 1 = sOps + 4 * D * np0 + (np0 + 1) := by ring
      _ ≤ Ko * U * (w + 1) + 4 * D * (U * (w + 1)) + U * (w + 1) :=
          Nat.add_le_add (Nat.add_le_add hsU (Nat.mul_le_mul_left _ hnp)) hnp1
      _ = (Ko + 4 * D + 1) * U * (w + 1) := by ring

private lemma wr_initHeap_le {np0 RA N iOps Ko eB eH A w : ℕ}
    (hA : 1 ≤ A) (hRA : 2 ^ (eB + eH) * A = RA)
    (hi : iOps ≤ Ko * (np0 + RA + N + 1) * (w + 1)) :
    wrInitHeap np0 iOps eB ≤ (497 + 13 * Ko) * (np0 + RA + N + 1) * (w + 1) := by
  set U := np0 + RA + N + 1
  have hW : 1 ≤ w + 1 := Nat.succ_pos w
  have hU : 1 ≤ U := Nat.le_add_left 1 _
  have hnp : np0 ≤ U := by dsimp only [U]; omega
  have hB0 : 2 ^ eB ≤ U := by
    have h1 : 2 ^ eB ≤ 2 ^ (eB + eH) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have h2 : 2 ^ (eB + eH) ≤ RA := hRA ▸ Nat.le_mul_of_pos_right _ hA
    have h3 : RA ≤ U := by dsimp only [U]; omega
    exact h1.trans (h2.trans h3)
  have hlin : 458 * np0 + 9 * 2 ^ eB + 30 ≤ 497 * U * (w + 1) := by
    have h0 : 458 * np0 + 9 * 2 ^ eB + 30 ≤ 497 * U := by omega
    exact h0.trans (Nat.le_mul_of_pos_right _ hW)
  calc wrInitHeap np0 iOps eB
      = (458 * np0 + 9 * 2 ^ eB + 30) + 13 * iOps := by dsimp only [wrInitHeap]; ring
    _ ≤ 497 * U * (w + 1) + 13 * (Ko * U * (w + 1)) :=
        Nat.add_le_add hlin (Nat.mul_le_mul_left 13 hi)
    _ = (497 + 13 * Ko) * U * (w + 1) := by ring

private lemma wr_stepHeap_le {Kp Kr Ks S1 S2 Ko D U w : ℕ}
    (h1 : S1 ≤ (Ko + 1) * U * (w + 1))
    (h2 : S2 ≤ (Ko + 4 * D + 1) * U * (w + 1)) :
    max (Kp * S1) (Kr * S1 + Ks * S2) ≤
      (Kp * (Ko + 1) + Kr * (Ko + 1) + Ks * (Ko + 4 * D + 1)) * U * (w + 1) := by
  have hm : max (Kp * S1) (Kr * S1 + Ks * S2) ≤ Kp * S1 + (Kr * S1 + Ks * S2) :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  calc max (Kp * S1) (Kr * S1 + Ks * S2)
      ≤ Kp * S1 + (Kr * S1 + Ks * S2) := hm
    _ ≤ Kp * ((Ko + 1) * U * (w + 1)) +
          (Kr * ((Ko + 1) * U * (w + 1)) + Ks * ((Ko + 4 * D + 1) * U * (w + 1))) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1)
          (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2))
    _ = (Kp * (Ko + 1) + Kr * (Ko + 1) + Ks * (Ko + 4 * D + 1)) * U * (w + 1) := by ring

private lemma wr_stepCost_le {Kp Kr Ks S1 S2 Ko D U w : ℕ}
    (h1 : S1 ≤ (Ko + 1) * U * (w + 1))
    (h2 : S2 ≤ (Ko + 4 * D + 1) * U * (w + 1)) :
    max (Kp * S1 * (w + 1) ^ 2) (Kr * S1 * (w + 1) + Ks * S2 * (w + 1) ^ 2) ≤
      (Kp * (Ko + 1) + Kr * (Ko + 1) + Ks * (Ko + 4 * D + 1)) * U * (w + 1) ^ 3 := by
  have hW : w + 1 ≤ (w + 1) ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos w) (by decide : 1 ≤ 2)
  have hp : Kp * S1 * (w + 1) ^ 2 ≤ Kp * (Ko + 1) * U * (w + 1) ^ 3 := by
    calc Kp * S1 * (w + 1) ^ 2
        ≤ Kp * ((Ko + 1) * U * (w + 1)) * (w + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ = Kp * (Ko + 1) * U * (w + 1) ^ 3 := by ring
  have hr : Kr * S1 * (w + 1) ≤ Kr * (Ko + 1) * U * (w + 1) ^ 3 := by
    calc Kr * S1 * (w + 1)
        ≤ Kr * ((Ko + 1) * U * (w + 1)) * (w + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hW
      _ = Kr * (Ko + 1) * U * (w + 1) ^ 3 := by ring
  have hs : Ks * S2 * (w + 1) ^ 2 ≤ Ks * (Ko + 4 * D + 1) * U * (w + 1) ^ 3 := by
    calc Ks * S2 * (w + 1) ^ 2
        ≤ Ks * ((Ko + 4 * D + 1) * U * (w + 1)) * (w + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = Ks * (Ko + 4 * D + 1) * U * (w + 1) ^ 3 := by ring
  calc max (Kp * S1 * (w + 1) ^ 2) (Kr * S1 * (w + 1) + Ks * S2 * (w + 1) ^ 2)
      ≤ Kp * S1 * (w + 1) ^ 2 + (Kr * S1 * (w + 1) + Ks * S2 * (w + 1) ^ 2) :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    _ ≤ Kp * (Ko + 1) * U * (w + 1) ^ 3 +
          (Kr * (Ko + 1) * U * (w + 1) ^ 3 + Ks * (Ko + 4 * D + 1) * U * (w + 1) ^ 3) :=
        Nat.add_le_add hp (Nat.add_le_add hr hs)
    _ = (Kp * (Ko + 1) + Kr * (Ko + 1) + Ks * (Ko + 4 * D + 1)) * U * (w + 1) ^ 3 := by ring

private lemma wr_heapFit (EB0 : ExplicitLaneSymBlockParams)
    {n nG eB eH A N t w : ℕ} (hA : 1 ≤ A) (ht : t ≤ w) (heB : eB ≤ w) :
    let np0 := wiringNumPos0 n nG eH
    let R := 2 ^ (eB + eH)
    let iOps := wiringInitSumOpsCap n nG eB eH A w
    let sOps := wiringSumOpsCap EB0 t np0 iOps
    let stepHeap :=
      max (wrPackHeap EB0 np0 sOps) (wrRaiseHeap EB0 np0 sOps + wrRestHeap EB0 np0 sOps)
    wiringStaticHeapConst EB0 + wrInitHeap np0 iOps eB +
      t * (EB0.s₀ + 1) * stepHeap + 200 * np0 ≤
      wrKHeap EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 5 := by
  intro np0 R iOps sOps stepHeap
  set U := np0 + R * A + N + 1
  have hU : 1 ≤ U := Nat.le_add_left 1 _
  have hnp : np0 ≤ U :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨hsU, hS1, hS2⟩ := wr_ops_bounds (N := N) (D := 2 ^ EB0.kD)
    (wiring_sumOpsCap_le EB0 (n := n) (numGates := nG) (eHigh := eH) hA ht heB)
  have hiU : iOps ≤ wrOpsK EB0 * U * (w + 1) := (Nat.le_add_left _ _).trans hsU
  have h1 : wiringStaticHeapConst EB0 ≤ wiringStaticHeapConst EB0 * U * (w + 1) ^ 5 :=
    wr_lift_c hU
  have h2 : wrInitHeap np0 iOps eB ≤ (497 + 13 * wrOpsK EB0) * U * (w + 1) ^ 5 :=
    (wr_initHeap_le hA rfl hiU).trans wr_lift_cUW1
  have hsh : stepHeap ≤ wrStepHeapK EB0 * U * (w + 1) := wr_stepHeap_le hS1 hS2
  have h3 : t * (EB0.s₀ + 1) * stepHeap ≤
      (EB0.s₀ + 1) * wrStepHeapK EB0 * U * (w + 1) ^ 5 := by
    calc t * (EB0.s₀ + 1) * stepHeap
        ≤ (w + 1) * (EB0.s₀ + 1) * (wrStepHeapK EB0 * U * (w + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (ht.trans (Nat.le_succ w))) hsh
      _ = (EB0.s₀ + 1) * wrStepHeapK EB0 * U * (w + 1) ^ 2 := by ring
      _ ≤ (EB0.s₀ + 1) * wrStepHeapK EB0 * U * (w + 1) ^ 5 :=
          wr_lift_UW le_rfl (by decide)
  have h4 : 200 * np0 ≤ 200 * U * (w + 1) ^ 5 := wr_lift_cU hnp
  calc wiringStaticHeapConst EB0 + wrInitHeap np0 iOps eB +
        t * (EB0.s₀ + 1) * stepHeap + 200 * np0
      ≤ wiringStaticHeapConst EB0 * U * (w + 1) ^ 5 +
          (497 + 13 * wrOpsK EB0) * U * (w + 1) ^ 5 +
          (EB0.s₀ + 1) * wrStepHeapK EB0 * U * (w + 1) ^ 5 +
          200 * U * (w + 1) ^ 5 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
    _ = wrKHeap EB0 * U * (w + 1) ^ 5 := by dsimp only [wrKHeap]; ring

private lemma wr_costFit (EB0 : ExplicitLaneSymBlockParams)
    {n nG eB eH A N t w : ℕ} (hA : 1 ≤ A) (ht : t ≤ w) (heB : eB ≤ w) :
    let np0 := wiringNumPos0 n nG eH
    let R := 2 ^ (eB + eH)
    let iOps := wiringInitSumOpsCap n nG eB eH A w
    let sOps := wiringSumOpsCap EB0 t np0 iOps
    let stepCost :=
      max (wrPackCost EB0 np0 sOps w) (wrRaiseCost EB0 np0 sOps w + wrRestCost EB0 np0 sOps w)
    wiringStaticCostConst EB0 + buildInitCost n nG A (2 ^ eH) eB (2 ^ eB) w +
      (120 + t * ((EB0.s₀ + 1) * stepCost + 174)) +
      wiringTermCostConst EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 2 ≤
      wrKCost EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 5 := by
  intro np0 R iOps sOps stepCost
  set U := np0 + R * A + N + 1
  have hU : 1 ≤ U := Nat.le_add_left 1 _
  obtain ⟨_, hS1, hS2⟩ := wr_ops_bounds (N := N) (D := 2 ^ EB0.kD)
    (wiring_sumOpsCap_le EB0 (n := n) (numGates := nG) (eHigh := eH) hA ht heB)
  have h1 : wiringStaticCostConst EB0 ≤ wiringStaticCostConst EB0 * U * (w + 1) ^ 5 :=
    wr_lift_c hU
  have h2 : buildInitCost n nG A (2 ^ eH) eB (2 ^ eB) w ≤ 536700 * U * (w + 1) ^ 5 :=
    (wr_buildInitCost_le (N := N) hA heB).trans (wr_lift_UW le_rfl (by decide))
  have h3 : 120 ≤ 120 * U * (w + 1) ^ 5 := wr_lift_c hU
  have hsc : stepCost ≤ wrStepCostK EB0 * U * (w + 1) ^ 3 := wr_stepCost_le hS1 hS2
  have h4 : t * ((EB0.s₀ + 1) * stepCost + 174) ≤
      ((EB0.s₀ + 1) * wrStepCostK EB0 + 174) * U * (w + 1) ^ 5 := by
    have ha : (EB0.s₀ + 1) * wrStepCostK EB0 * U * (w + 1) ^ 4 ≤
        (EB0.s₀ + 1) * wrStepCostK EB0 * U * (w + 1) ^ 5 := wr_lift_UW le_rfl (by decide)
    have hb : 174 * (w + 1) ≤ 174 * U * (w + 1) ^ 5 := wr_lift_cW1 hU
    calc t * ((EB0.s₀ + 1) * stepCost + 174)
        ≤ (w + 1) * ((EB0.s₀ + 1) * (wrStepCostK EB0 * U * (w + 1) ^ 3) + 174) :=
          Nat.mul_le_mul (ht.trans (Nat.le_succ w))
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsc) 174)
      _ = (EB0.s₀ + 1) * wrStepCostK EB0 * U * (w + 1) ^ 4 + 174 * (w + 1) := by ring
      _ ≤ (EB0.s₀ + 1) * wrStepCostK EB0 * U * (w + 1) ^ 5 + 174 * U * (w + 1) ^ 5 :=
          Nat.add_le_add ha hb
      _ = ((EB0.s₀ + 1) * wrStepCostK EB0 + 174) * U * (w + 1) ^ 5 := by ring
  have h5 : wiringTermCostConst EB0 * U * (w + 1) ^ 2 ≤
      wiringTermCostConst EB0 * U * (w + 1) ^ 5 := wr_lift_UW le_rfl (by decide)
  calc wiringStaticCostConst EB0 + buildInitCost n nG A (2 ^ eH) eB (2 ^ eB) w +
        (120 + t * ((EB0.s₀ + 1) * stepCost + 174)) +
        wiringTermCostConst EB0 * U * (w + 1) ^ 2
      ≤ wiringStaticCostConst EB0 * U * (w + 1) ^ 5 + 536700 * U * (w + 1) ^ 5 +
          (120 * U * (w + 1) ^ 5 + ((EB0.s₀ + 1) * wrStepCostK EB0 + 174) * U * (w + 1) ^ 5) +
          wiringTermCostConst EB0 * U * (w + 1) ^ 5 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.add_le_add h3 h4)) h5
    _ = wrKCost EB0 * U * (w + 1) ^ 5 := by dsimp only [wrKCost]; ring

private lemma wr_sum15_le (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ) :
    let S := a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14
    a0 ≤ S ∧ a1 ≤ S ∧ a2 ≤ S ∧ a3 ≤ S ∧ a4 ≤ S ∧ a5 ≤ S ∧ a6 ≤ S ∧ a7 ≤ S ∧
      a8 ≤ S ∧ a9 ≤ S ∧ a10 ≤ S ∧ a11 ≤ S ∧ a12 ≤ S ∧ a13 ≤ S ∧ a14 ≤ S := by
  intro S; dsimp only [S]; omega

private lemma wr_c_lt_w2 {c K V W1 w : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W1) (hc : c ≤ K)
    (hK : K * V ^ 4 * W1 ^ 5 < 2 ^ (w - 2)) : c < 2 ^ (w - 2) := by
  have h1 : c ≤ c * V ^ 4 * W1 ^ 5 :=
    (Nat.le_mul_of_pos_right c (Nat.pow_pos hV)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hW))
  exact lt_of_le_of_lt
    (h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))) hK

private lemma wr_cV4_lt_w {c K V W1 w : ℕ} (hW : 1 ≤ W1) (hc : c ≤ K)
    (hK : K * V ^ 4 * W1 ^ 5 < 2 ^ (w - 2)) : c * V ^ 4 < 2 ^ w := by
  have h1 : c * V ^ 4 ≤ K * V ^ 4 * W1 ^ 5 :=
    (Nat.mul_le_mul_right _ hc).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hW))
  exact lt_of_lt_of_le (lt_of_le_of_lt h1 hK) (wr_w2_le_w w)

private lemma wr_hidW_lt {K np0 RA N Wmax Hmax eB eH A w : ℕ}
    (hA : 1 ≤ A) (heB : eB ≤ w) (hRA : 2 ^ (eB + eH) * A = RA) (h3 : 3 ≤ K)
    (hK : K * (np0 + RA + N + Wmax + Hmax + 1) ^ 4 * (w + 1) ^ 5 < 2 ^ (w - 2)) :
    (3 + eB) * 2 ^ eB < 2 ^ w := by
  set V := np0 + RA + N + Wmax + Hmax + 1
  have hV : 1 ≤ V := Nat.le_add_left 1 _
  have hB0 : 2 ^ eB ≤ V := by
    have h1 : 2 ^ eB ≤ 2 ^ (eB + eH) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have h2 : 2 ^ (eB + eH) ≤ RA := hRA ▸ Nat.le_mul_of_pos_right _ hA
    have h3' : RA ≤ V := by dsimp only [V]; omega
    exact h1.trans (h2.trans h3')
  have hV4 : V ≤ V ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hV (by decide : 1 ≤ 4)
  have hW5 : w + 1 ≤ (w + 1) ^ 5 := by
    simpa only [pow_one] using wr_pow_le_5 w 1 (by decide)
  have hle : (3 + eB) * 2 ^ eB ≤ K * V ^ 4 * (w + 1) ^ 5 := by
    calc (3 + eB) * 2 ^ eB
        ≤ 3 * (w + 1) * V := Nat.mul_le_mul (by omega) hB0
      _ = 3 * V * (w + 1) := by ring
      _ ≤ K * V ^ 4 * (w + 1) ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul h3 hV4) hW5
  exact lt_of_lt_of_le (lt_of_le_of_lt hle hK) (wr_w2_le_w w)

private lemma wr_pack_wires_le {c Wmax Hmax V : ℕ}
    (hW : Wmax + 1 ≤ V) (hH : Hmax ≤ V) (hV : 1 ≤ V) :
    c * ((Wmax + 1) ^ 3 + Hmax) ≤ (2 * c) * V ^ 4 := by
  have h1 : (Wmax + 1) ^ 3 ≤ V ^ 4 :=
    (Nat.pow_le_pow_left hW 3).trans (Nat.pow_le_pow_right hV (by decide : 3 ≤ 4))
  have h2 : Hmax ≤ V ^ 4 :=
    hH.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hV (by decide : 1 ≤ 4))
  calc c * ((Wmax + 1) ^ 3 + Hmax)
      ≤ c * (V ^ 4 + V ^ 4) := Nat.mul_le_mul_left c (Nat.add_le_add h1 h2)
    _ = (2 * c) * V ^ 4 := by ring

private lemma wr_pack_score_le {c np0 Wmax V : ℕ}
    (hnp : np0 ≤ V) (hW : Wmax + 1 ≤ V) (hV : 1 ≤ V) :
    c * np0 * (Wmax + 1) ^ 2 ≤ c * V ^ 4 := by
  have h1 : np0 * (Wmax + 1) ^ 2 ≤ V ^ 4 := by
    calc np0 * (Wmax + 1) ^ 2 ≤ V * V ^ 2 := Nat.mul_le_mul hnp (Nat.pow_le_pow_left hW 2)
      _ = V ^ 3 := by ring
      _ ≤ V ^ 4 := Nat.pow_le_pow_right hV (by decide : 3 ≤ 4)
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c h1

private lemma wr_raise_wires_le {Dm Wmax Hmax V : ℕ}
    (hW : Wmax ≤ V) (hH : Hmax ≤ V) (hV : 1 ≤ V) :
    6 * Dm * Wmax + Hmax ≤ (6 * Dm + 1) * V ^ 4 := by
  have hV4 : V ≤ V ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hV (by decide : 1 ≤ 4)
  calc 6 * Dm * Wmax + Hmax
      ≤ 6 * Dm * V ^ 4 + V ^ 4 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hW.trans hV4)) (hH.trans hV4)
    _ = (6 * Dm + 1) * V ^ 4 := by ring

private lemma wr_clog_add2_le (W : ℕ) : Nat.clog 2 (W + 2) + 2 ≤ 4 * (W + 1) := by
  have h : Nat.clog 2 (W + 2) ≤ W + 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 Nat.lt_two_pow_self.le
  omega

private lemma wr_rest_wires_le (EB0 : ExplicitLaneSymBlockParams) {Wmax Hmax V : ℕ}
    (hW : Wmax + 1 ≤ V) (hH : Hmax ≤ V) (hV : 1 ≤ V) :
    runCanonRestWireConst EB0 * (Wmax + 1) ^ 3 + wiringPostRaiseHidCap EB0 Wmax Hmax ≤
      (runCanonRestWireConst EB0 + 8 * 2 ^ EB0.kD + 2 * 2 ^ degExp EB0.s₀ + 1) * V ^ 4 := by
  have hV4 : V ≤ V ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hV (by decide : 1 ≤ 4)
  have hW3 : (Wmax + 1) ^ 3 ≤ V ^ 4 :=
    (Nat.pow_le_pow_left hW 3).trans (Nat.pow_le_pow_right hV (by decide : 3 ≤ 4))
  have hW1 : Wmax ≤ V ^ 4 := ((Nat.le_succ Wmax).trans hW).trans hV4
  have hH1 : Hmax ≤ V ^ 4 := hH.trans hV4
  have hcl : 2 * 2 ^ EB0.kD * (Wmax + 1) ^ 2 * (Nat.clog 2 (Wmax + 2) + 2) ≤
      8 * 2 ^ EB0.kD * V ^ 4 := by
    calc 2 * 2 ^ EB0.kD * (Wmax + 1) ^ 2 * (Nat.clog 2 (Wmax + 2) + 2)
        ≤ 2 * 2 ^ EB0.kD * (Wmax + 1) ^ 2 * (4 * (Wmax + 1)) :=
          Nat.mul_le_mul_left _ (wr_clog_add2_le Wmax)
      _ = 8 * 2 ^ EB0.kD * (Wmax + 1) ^ 3 := by ring
      _ ≤ 8 * 2 ^ EB0.kD * V ^ 4 := Nat.mul_le_mul_left _ hW3
  dsimp only [wiringPostRaiseHidCap]
  calc runCanonRestWireConst EB0 * (Wmax + 1) ^ 3 +
        (2 * 2 ^ EB0.kD * (Wmax + 1) ^ 2 * (Nat.clog 2 (Wmax + 2) + 2) +
          (2 * 2 ^ degExp EB0.s₀ * Wmax + Hmax))
      ≤ runCanonRestWireConst EB0 * V ^ 4 +
          (8 * 2 ^ EB0.kD * V ^ 4 + (2 * 2 ^ degExp EB0.s₀ * V ^ 4 + V ^ 4)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hW3)
          (Nat.add_le_add hcl (Nat.add_le_add (Nat.mul_le_mul_left _ hW1) hH1))
    _ = (runCanonRestWireConst EB0 + 8 * 2 ^ EB0.kD + 2 * 2 ^ degExp EB0.s₀ + 1) * V ^ 4 := by
        ring

private lemma wr_hpLo_lt {EB0 : ExplicitLaneSymBlockParams} {N U w : ℕ} (hU : 1 ≤ U)
    (hh : 300 + N + wrKHeap EB0 * U * (w + 1) ^ 5 < 2 ^ (w - 1)) :
    wiringHpLo EB0 N < 2 ^ w := by
  have heq : wiringHpLo EB0 N = 300 + N + wiringStaticHeapConst EB0 := by
    dsimp only [wiringHpLo, wiringStaticHeapConst, diagStaticEnd]
    exact Nat.add_assoc _ _ _
  have hst : wiringStaticHeapConst EB0 ≤ wrKHeap EB0 := by
    dsimp only [wrKHeap]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hle : wiringStaticHeapConst EB0 ≤ wrKHeap EB0 * U * (w + 1) ^ 5 :=
    hst.trans (wr_lift_c hU)
  rw [heq]
  exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_left hle _) hh) (wr_w1_le_w w)

private lemma wr_layout_le (EB0 : ExplicitLaneSymBlockParams) {N hp0 ptr : ℕ}
    (hHp0 : wiringHpLo EB0 N ≤ hp0) (hptr : ptr ≤ N) :
    let EB := bridge_normalizeExplicitParams EB0
    300 ≤ wiringHpLo EB0 N ∧ 300 ≤ 300 + N ∧ diagStaticEnd EB (300 + N) ≤ hp0 ∧
    300 ≤ diagStaticEnd EB (300 + N) ∧
    diagStaticEnd EB (300 + N) + canonEquivSize EB.kD EB.s₀ ≤ hp0 ∧
    300 ≤ 300 + ptr ∧ 300 + ptr ≤ 300 + N ∧ 300 + N ≤ hp0 := by
  intro EB
  have h0 : 300 ≤ 300 + N := Nat.le_add_right 300 N
  have h1 : 300 + N ≤ diagStaticEnd EB (300 + N) := Nat.le_add_right _ _
  have h2 : diagStaticEnd EB (300 + N) ≤ wiringHpLo EB0 N := Nat.le_add_right _ _
  exact ⟨h0.trans (h1.trans h2), h0, h2.trans hHp0, h0.trans h1, hHp0,
    Nat.le_add_right 300 ptr, Nat.add_le_add_left hptr 300, (h1.trans h2).trans hHp0⟩

private lemma wr_maxArgs_ge (EB0 : ExplicitLaneSymBlockParams) :
    2 ≤ wiringMaxArgs EB0 ∧ EB0.Esix.Csym ≤ wiringMaxArgs EB0 ∧
      EB0.ED.Csym ≤ wiringMaxArgs EB0 :=
  ⟨le_trans (by decide : 2 ≤ 3) (le_max_left _ _),
   le_trans (le_trans (le_max_left _ _) (le_max_right 2 _)) (le_max_right 3 _),
   le_trans (le_trans (le_max_right _ _) (le_max_right 2 _)) (le_max_right 3 _)⟩

private lemma wr_rem_mono {rem c1 c2 rem' : ℕ} (hc : c1 ≤ c2) (hr : rem - c1 ≤ rem') :
    rem - c2 ≤ rem' :=
  (Nat.sub_le_sub_left hc rem).trans hr

private lemma wr_eH_le_L {eB eH eu L : ℕ} (h : eB + eH + eu = L) : eH ≤ L := by omega

private lemma wr_kD_lt_of {kD B : ℕ} (h : 1 + 73 * 2 ^ kD < B) :
    kD < B ∧ 2 ^ kD < B ∧ 1 + 10 * 2 ^ kD < B := by
  have hk : kD < 2 ^ kD := Nat.lt_two_pow_self
  omega

/-! #### 5.4. Per-driver correctness and rejection adapters -/

private lemma wr_init_ok (EB0 : ExplicitLaneSymBlockParams)
    {M w eB eH eu A L N : ℕ} (C : ModelTransfer.B2Circuit (M / 2))
    (hw12 : 12 ≤ w) (hL_pos : 1 ≤ L) (hL_w : L < w - 1) (h2L_w : 2 ^ L < 2 ^ (w - 1))
    (hL_sum : eB + eH + eu = L) (hRu : 2 ^ (eB + eH) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (hRA_half : 2 ^ (eB + eH) * A < 2 ^ (w - 1))
    (hHidW : (3 + eB) * 2 ^ eB < 2 ^ w)
    (DcFin : Fin (2 ^ (eB + eH) * A) → ℕ) (circDc0 : ℕ)
    (hDcFin : ∀ a, DcFin a < 2 ^ w)
    (hCDc_ra : circDc0 + (3 + 6 * C.numGates) ≤ 2 ^ (eB + eH) * A)
    (hDcC : ∀ m (hm : m < 3 + 6 * C.numGates),
      (if h : circDc0 + m < 2 ^ (eB + eH) * A then DcFin ⟨circDc0 + m, h⟩ else 0) =
        (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm))
    (h300 : 300 ≤ wiringHpLo EB0 N)
    (hHpEnd : wiringHpLo EB0 N +
      wrInitHeap (wiringNumPos0 (M / 2) C.numGates eH)
        (wiringInitSumOpsCap (M / 2) C.numGates eB eH A w) eB < 2 ^ (w - 1))
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hsc : WiringInitScalarsOK (M / 2) C.numGates C.out.val eB eu A L w (2 ^ eB)
      (2 ^ (eB + eH)) (2 ^ eu) circDc0 (wiringHpLo EB0 N) wm)
    (hrem : buildInitCost (M / 2) C.numGates A (2 ^ eH) eB (2 ^ eB) w ≤ rem) :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let R := 2 ^ (eB + eH); let u := 2 ^ eu
    let Dc : ℕ → ℕ := fun a => if h : a < R * A then DcFin ⟨a, h⟩ else 0
    let hpLo := wiringHpLo EB0 N
    let iHp := wrInitHeap (wiringNumPos0 (M / 2) C.numGates eH)
      (wiringInitSumOpsCap (M / 2) C.numGates eB eH A w) eB
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildInit wm om rem = some (wm', om, rem') ∧
      rem - buildInitCost (M / 2) C.numGates A (2 ^ eH) eB (2 ^ eB) w ≤ rem' ∧
      hpLo ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpLo + iHp ∧
      SymGraphMem wm'
        (pairedInitCanonCfgWith eB eH eu w A L hL_pos hfit C)
        (pairedInitWidthsWith eB eH eu w A L hL_pos hfit C)
        (pairedInitCanonSymFactorsWith M w eB eH eu A L hL_pos hRu hfit
          C DcFin (B.combLibOf initLib) (wiring_combLib_pref EB)
          (B.combLibOf_libTrieOK initLib_trieOK)) hpLo ∧
      (∀ a, (a ∈ wiringInitKeepSlots ∨ (300 ≤ a ∧ a < hpLo)) → wm' a = wm a) := by
  intro EB B R u Dc hpLo iHp
  let np0 := wiringNumPos0 (M / 2) C.numGates eH
  let iOps := wiringInitSumOpsCap (M / 2) C.numGates eB eH A w
  let lib := B.combLibOf initLib
  have hspec := wiring_pairedInitCanonCfgWith_spec eB eH eu w A L hL_pos hfit C
  have hSum0 : ∑ pos : (pairedInitGraphWith eB eH eu w A L hL_pos hfit C).Pos,
      ((pairedInitCanonSymFactorsWith M w eB eH eu A L hL_pos hRu hfit
        C DcFin lib (wiring_combLib_pref EB) (B.combLibOf_libTrieOK initLib_trieOK)).p
          pos).ops.length ≤ iOps := by
    have hs := wiring_pairedInitCanonSymFactorsWith_sum_ops_le M w eB eH eu A L
      hL_pos hRu hfit C DcFin lib (wiring_combLib_pref EB)
      (B.combLibOf_libTrieOK initLib_trieOK)
    dsimp only at hs
    rwa [show (pairedInitGraphWith eB eH eu w A L hL_pos hfit C).numPos = np0
      from hspec.2.2.2] at hs
  have hhp_le := wr_init_heap_aux (hp0 := hpLo) (n := M / 2) (nG := C.numGates)
    (eB := eB) (eH := eH) hSum0
  have hNHalf : M / 2 + 3 * C.numGates + 2 < 2 ^ (w - 1) := by
    have h1 : np0 ≤ iHp := by
      have : np0 ≤ 458 * np0 := Nat.le_mul_of_pos_left np0 (by decide)
      exact this.trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    exact lt_of_le_of_lt ((wr_ns_le_np0 _ _ _).trans (h1.trans (Nat.le_add_left _ hpLo))) hHpEnd
  have hDcW : ∀ a < R * A, Dc a < 2 ^ w := fun a ha => by
    dsimp only [Dc]; rw [dif_pos ha]; exact hDcFin ⟨a, ha⟩
  obtain ⟨wm', rem', hev, hrem', hSym, hhi, hfr⟩ :=
    evalMemStmt_hBuildInit (Dc := Dc) (om := om) (rem := rem)
      hw12 hL_pos hL_w h2L_w hL_sum rfl rfl hfit C DcFin
      (fun a => dif_pos a.isLt) hDcW
      (lt_of_lt_of_le hRA_half (wr_w1_le_w w)).le hHidW
      lib (wiring_combLib_pref EB) (B.combLibOf_libTrieOK initLib_trieOK)
      h300 hCDc_ra (lt_of_le_of_lt hCDc_ra hRA_half) hDcC hNHalf
      (lt_of_le_of_lt hhp_le hHpEnd) hwm
      hsc.hN hsc.hNG hsc.hOW hsc.hEB hsc.hEu hsc.hA hsc.hL hsc.hW
      hsc.hB0 hsc.hR hsc.hU hsc.hCirc hsc.hHp hrem
  have hnX_eq : (pairedInitCanonCfgWith eB eH eu w A L hL_pos hfit C).nX =
      2 * (M / 2 + 3 * C.numGates + 2) :=
    hspec.2.2.1.trans (Nat.mul_comm _ _)
  have hnp_eq : (pairedInitCanonCfgWith eB eH eu w A L hL_pos hfit C).G.numPos =
      2 * (M / 2 + 3 * C.numGates + 2) * 2 ^ eH := by
    rw [hspec.2.2.2, Nat.mul_comm (M / 2 + 3 * C.numGates + 2) 2]
  have hhi' : wm' dvHeap ≤ hpLo + iHp := by
    rw [hnX_eq, hnp_eq] at hhi
    exact hhi.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hhp_le)
  exact ⟨wm', rem', hev, hrem', wr_symGraphMem_hpLo hSym, hhi', hSym,
    wr_frame_of_clobs h300 le_rfl wr_init_keep_range wr_init_clobs_ok hfr⟩

private noncomputable abbrev wrPackStep (EB0 : ExplicitLaneSymBlockParams)
    (r : Fin EB0.s₀) (L'' : ℕ) :=
  canonPackStep (degExp r.val) L'' (bridge_normalizeExplicitParams EB0).hC₀
    (fun a' => (EB0.Esix.R a').toOuterWireRealization)

private lemma wr_pack_ok (EB0 : ExplicitLaneSymBlockParams)
    {w R A u np0 N Wmax sOps Hmax Cmax eH L : ℕ}
    (hw12 : 12 ≤ w) (heH_L : eH ≤ L) (h2L_w : 2 ^ L < 2 ^ (w - 1))
    (hArgs_h : wiringMaxArgs EB0 < 2 ^ (w - 1))
    (hs1_w : s1FrameSize six_site_net EB0.Esix.P < 2 ^ w)
    (hEO : S1EmitOK sixSiteRatSpec EB0.Esix (initLib.length + basicLibLen) w (2 * Wmax + 1) w)
    (r : Fin EB0.s₀)
    (hDeg_h : runCanonPackDegConst (degExp r.val) < 2 ^ (w - 1))
    (hWires_w : runCanonPackWireConst EB0 (degExp r.val) * ((Wmax + 1) ^ 3 + Hmax) < 2 ^ w)
    (hScore_w : runCanonPackScoreConst (degExp r.val) (EB0.Esix.C0_nat : ℝ) * np0 *
      (Wmax + 1) ^ 2 < 2 ^ w)
    (L'' : ℕ) (Dc : ℕ → ℕ) (tblDc0 : ℕ) (x : Fin N → Bool)
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp r.val)
    (hL : cf.G.L = lanePackBits (degExp r.val) + L'')
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
    (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib))
    (ι : (wrPackStep EB0 r L'').Idx cf ⟨hd, hL⟩ b)
    (wm om : ℕ → ℕ) (hp0 ptr rem : ℕ)
    (hwm : ∀ z, wm z < 2 ^ w) (hP : WiringPersistentOK EB0 N tblDc0 w x wm)
    (hS : SymGraphMem wm cf b Ccur (wiringHpLo EB0 N))
    (gb : WiringGraphBounds cf b Ccur np0 eH Wmax sOps (wiringMaxArgs EB0) Hmax Cmax)
    (hHp : wm dvHeap = hp0) (hHp0 : wiringHpLo EB0 N ≤ hp0)
    (hEnd : hp0 + wrPackHeap EB0 np0 sOps < 2 ^ (w - 1))
    (hCP : wm dvChoicePtr = 300 + ptr) (hptr : ptr ≤ N)
    (hGood : ∀ γ : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' *
        lanePackQ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m)),
      substIterGood sixSiteRatSpec EB0.Esix
        (packPieceEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
        (canonPieceDem (canonPackSetup cf.G hd hL cf.eX) (packDummy b))
        wm (300 + ptr) (300 + N) (w - 2) (w - 2) γ)
    (hCh : ∀ γ : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' *
        lanePackQ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m)),
      let q := decodeSubstChoice wm (300 + ptr) (w - 2) (w - 2)
        (Fintype.card six_site_net.E) γ.val
      (ι (packPieceEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX γ)).1 =
        (q.1, fun e => q.2 (eIdx six_site_net e)))
    (hrem : wrPackCost EB0 np0 sOps w ≤ rem) :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let P := canonPackSetup cf.G hd hL cf.eX
    let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let τp := wrPackStep EB0 r L''
    let hpLo := wiringHpLo EB0 N
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hRunCanonPack EB r (w - 2) (w - 2) (wiringMaxArgs EB0) hpLo)
        wm om rem = some (wm', om, rem') ∧
      rem - wrPackCost EB0 np0 sOps w ≤ rem' ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + wrPackHeap EB0 np0 sOps ∧
      wm' dvChoicePtr = 300 + ptr + numΓ * ((w - 2) + Fintype.card six_site_net.E * (w - 2)) ∧
      SymGraphMem wm' (τp.next cf ⟨hd, hL⟩ b ι) (τp.b' cf ⟨hd, hL⟩ b ι)
        (canonPackCompileAux cf (degExp r.val) L'' hd hL b EB0.Esix.R _ rfl ι
          (B.combLibOf initLib) 2 (initLib.length + basicLibLen)
          (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
          (fun _ hi => combLib_get_six initLib B.lib₆ B.libD hi) Ccur) hpLo ∧
      (∀ z, (z ∈ wiringKeepSlots ∨ (300 ≤ z ∧ z < hpLo)) → wm' z = wm z) := by
  intro EB B P numΓ τp hpLo
  let mA := wiringMaxArgs EB0
  obtain ⟨h300, h300l, hstE, heq3, heqE, hcp3, hcpL, hceH⟩ := wr_layout_le EB0 hHp0 hptr
  obtain ⟨hmA2, hmA6, _⟩ := wr_maxArgs_ge EB0
  have h2L_h : 2 ^ cf.G.L < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (gb.hL.trans heH_L)) h2L_w
  have hhp_le : runCanonPackHeapSz EB r np0 sOps mA ≤ wrPackHeap EB0 np0 sOps :=
    Nat.mul_le_mul_right _ (wr_le_fin_sum (fun i : Fin EB0.s₀ => runCanonPackHeapConst EB i mA) r)
  have hc_le : runCanonPackCost EB r np0 sOps mA w ≤ wrPackCost EB0 np0 sOps w :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (wr_le_fin_sum (fun i : Fin EB0.s₀ => runCanonPackCostConst EB i mA) r))
  obtain ⟨wm', rem', hev, hrem', _, hlo, hhi, hcp', hSym, hfr⟩ :=
    evalMemStmt_hRunCanonPack (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      (le_trans (by decide : 9 ≤ 12) hw12) EB0 r cf L'' hd hL b ι
      (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
      (fun _ hi => combLib_get_six initLib B.lib₆ B.libD hi) Ccur
      hwm h300 hHp0 gb.hNumPos gb.hSumOps hmA2 hmA6 gb.hArgs hArgs_h gb.hW gb.hHid h2L_h
      (Nat.sub_le w 2) (Nat.sub_le w 2) hs1_w hDeg_h hWires_w hScore_w hEO
      h300l hstE hP.stat heq3 heqE hP.eqTbl hS hcp3 hcpL hceH
      hP.hW hP.hEqTbl hP.hSixTbl hCP hP.hCE hHp hGood hCh
      (lt_of_le_of_lt (Nat.add_le_add_left hhp_le hp0) hEnd) (hc_le.trans hrem)
  exact ⟨wm', rem', hev, wr_rem_mono hc_le hrem', hlo,
    hhi.trans (Nat.add_le_add_left hhp_le hp0), hcp', hSym,
    wr_frame_of_clobs h300 hHp0 wr_keep_range
      (fun z hz => by rw [wr_keep_eq_pack]; exact runCanonPackClobs_ok z hz) hfr⟩

private lemma wr_pack_rej (EB0 : ExplicitLaneSymBlockParams)
    {w R A u np0 N Wmax sOps Hmax Cmax eH L : ℕ}
    (hw12 : 12 ≤ w) (heH_L : eH ≤ L) (h2L_w : 2 ^ L < 2 ^ (w - 1))
    (hArgs_h : wiringMaxArgs EB0 < 2 ^ (w - 1))
    (hs1_w : s1FrameSize six_site_net EB0.Esix.P < 2 ^ w)
    (hEO : S1EmitOK sixSiteRatSpec EB0.Esix (initLib.length + basicLibLen) w (2 * Wmax + 1) w)
    (r : Fin EB0.s₀)
    (hDeg_h : runCanonPackDegConst (degExp r.val) < 2 ^ (w - 1))
    (hWires_w : runCanonPackWireConst EB0 (degExp r.val) * ((Wmax + 1) ^ 3 + Hmax) < 2 ^ w)
    (L'' : ℕ) (Dc : ℕ → ℕ) (tblDc0 : ℕ) (x : Fin N → Bool)
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp r.val)
    (hL : cf.G.L = lanePackBits (degExp r.val) + L'')
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
    (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib))
    (sm : SeqMachine) (rk hp0 ptr rem : ℕ)
    (hp : sm.padded = false) (hh : sm.halted = none) (hz : sm.regs rZeroReg = 0)
    (hwm : ∀ z, sm.workMem z < 2 ^ w) (hP : WiringPersistentOK EB0 N tblDc0 w x sm.workMem)
    (hS : SymGraphMem sm.workMem cf b Ccur (wiringHpLo EB0 N))
    (gb : WiringGraphBounds cf b Ccur np0 eH Wmax sOps (wiringMaxArgs EB0) Hmax Cmax)
    (hHp : sm.workMem dvHeap = hp0) (hHp0 : wiringHpLo EB0 N ≤ hp0)
    (hEnd : hp0 + wrPackHeap EB0 np0 sOps < 2 ^ (w - 1))
    (hCP : sm.workMem dvChoicePtr = 300 + ptr) (hptr : ptr ≤ N)
    (hBad : ¬ ∀ γ : Fin (cf.nX * cf.G.d * lanePackJ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m) *
        2 ^ (canonPackSetup cf.G hd hL cf.eX).L' *
        lanePackQ (2 ^ (canonPackSetup cf.G hd hL cf.eX).m)),
      substIterGood sixSiteRatSpec EB0.Esix
        (packPieceEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
        (canonPieceDem (canonPackSetup cf.G hd hL cf.eX) (packDummy b))
        sm.workMem (300 + ptr) (300 + N) (w - 2) (w - 2) γ)
    (hrem : wrPackCost EB0 np0 sOps w ≤ rem)
    (hpc : sm.pc + 5 * (compileMemStmt w
      (hRunCanonPack (bridge_normalizeExplicitParams EB0) r (w - 2) (w - 2)
        (wiringMaxArgs EB0) (wiringHpLo EB0 N))).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hRunCanonPack (bridge_normalizeExplicitParams EB0) r (w - 2) (w - 2)
        (wiringMaxArgs EB0) (wiringHpLo EB0 N))) sm rk rem = none := by
  let EB := bridge_normalizeExplicitParams EB0
  let B := EB.toLaneSymBlockParams
  let mA := wiringMaxArgs EB0
  obtain ⟨h300, h300l, hstE, heq3, heqE, hcp3, hcpL, hceH⟩ := wr_layout_le EB0 hHp0 hptr
  have h2L_h : 2 ^ cf.G.L < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (gb.hL.trans heH_L)) h2L_w
  have hhp_le : runCanonPackHeapSz EB r np0 sOps mA ≤ wrPackHeap EB0 np0 sOps :=
    Nat.mul_le_mul_right _ (wr_le_fin_sum (fun i : Fin EB0.s₀ => runCanonPackHeapConst EB i mA) r)
  have hc_le : runCanonPackCost EB r np0 sOps mA w ≤ wrPackCost EB0 np0 sOps w :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (wr_le_fin_sum (fun i : Fin EB0.s₀ => runCanonPackCostConst EB i mA) r))
  exact evalRStmt_hRunCanonPack_reject (R := R) (A := A) (u := u) (Dc := Dc)
    (le_trans (by decide : 9 ≤ 12) hw12) EB0 r cf L'' hd hL b
    (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK) Ccur sm rk rem
    hp hh hz hwm h300 hHp0 gb.hNumPos gb.hSumOps (wr_maxArgs_ge EB0).1 gb.hArgs hArgs_h
    gb.hW gb.hHid h2L_h (Nat.sub_le w 2) (Nat.sub_le w 2) hs1_w hDeg_h hWires_w hEO
    h300l hstE hP.stat heq3 heqE hP.eqTbl hS hcp3 hcpL hceH
    hP.hW hP.hEqTbl hP.hSixTbl hCP hP.hCE hHp hBad
    (lt_of_le_of_lt (Nat.add_le_add_left hhp_le hp0) hEnd) (hc_le.trans hrem) hpc

private lemma wr_raise_ok (EB0 : ExplicitLaneSymBlockParams)
    {w R A u np0 N Wmax sOps Hmax Cmax eH L : ℕ}
    (hw12 : 12 ≤ w) (heH_L : eH ≤ L) (h2L_w : 2 ^ L < 2 ^ (w - 1))
    (h2n_h : 2 ^ EB0.kD < 2 ^ (w - 1))
    (hArgs_h : wiringMaxArgs EB0 < 2 ^ (w - 1))
    (hWires_w : 6 * 2 ^ degExp EB0.s₀ * Wmax + Hmax < 2 ^ w)
    (L'' : ℕ) (Dc : ℕ → ℕ)
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'')
    (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
    (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib))
    (wm om : ℕ → ℕ) (hp0 rem : ℕ)
    (hwm : ∀ z, wm z < 2 ^ w)
    (hS : SymGraphMem wm cf b Ccur (wiringHpLo EB0 N))
    (gb : WiringGraphBounds cf b Ccur np0 eH Wmax sOps (wiringMaxArgs EB0) Hmax Cmax)
    (hHp : wm dvHeap = hp0) (hHp0 : wiringHpLo EB0 N ≤ hp0)
    (hEnd : hp0 + wrRaiseHeap EB0 np0 sOps < 2 ^ (w - 1))
    (hrem : wrRaiseCost EB0 np0 sOps w ≤ rem) :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let hpLo := wiringHpLo EB0 N
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hRunCanonRaise (degExp EB0.s₀) EB0.kD hpLo)
        wm om rem = some (wm', om, rem') ∧
      rem - wrRaiseCost EB0 np0 sOps w ≤ rem' ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + wrRaiseHeap EB0 np0 sOps ∧
      wm' dvChoicePtr = wm dvChoicePtr ∧
      SymGraphMem wm'
        (canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL)
        (canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL b)
        (canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
          (B.combLibOf initLib) 2 (wiring_combLib_eq2 EB)
          (B.combLibOf_libTrieOK initLib_trieOK) cf ⟨hd, hL⟩ b Ccur) hpLo ∧
      (∀ z, (z ∈ wiringKeepSlots ∨ (300 ≤ z ∧ z < hpLo)) → wm' z = wm z) := by
  intro EB B hpLo
  let mA := wiringMaxArgs EB0
  have h300 : 300 ≤ hpLo := (wr_layout_le EB0 hHp0 (Nat.zero_le N)).1
  have h2L_h : 2 ^ (EB0.kD + L'') < 2 ^ (w - 1) := by
    rw [← hL]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (gb.hL.trans heH_L)) h2L_w
  have hsz : cf.G.numPos + sOps + 1 ≤ np0 + sOps + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right gb.hNumPos sOps) 1
  have hhp_le : runCanonRaiseHeapSz cf.G.numPos sOps mA (degExp EB0.s₀) EB0.kD ≤
      wrRaiseHeap EB0 np0 sOps := by
    calc runCanonRaiseHeapSz cf.G.numPos sOps mA (degExp EB0.s₀) EB0.kD
        ≤ 200 * (cf.G.numPos + sOps + 1) * (mA + 1) * 2 ^ EB0.kD :=
          runCanonRaiseHeapSz_le _ _ _ _ _ EB0.hkD
      _ ≤ 200 * (np0 + sOps + 1) * (mA + 1) * 2 ^ EB0.kD :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 200 hsz))
      _ = wrRaiseHeap EB0 np0 sOps := by dsimp only [wrRaiseHeap, wrRaiseHeapK, mA]; ring
  have hc_le : runCanonRaiseCost cf.G.numPos sOps mA (degExp EB0.s₀) EB0.kD w ≤
      wrRaiseCost EB0 np0 sOps w := by
    calc runCanonRaiseCost cf.G.numPos sOps mA (degExp EB0.s₀) EB0.kD w
        ≤ 150000 * (cf.G.numPos + sOps + 1) * (mA + 1) * 2 ^ EB0.kD * (w + 1) :=
          runCanonRaiseCost_le _ _ _ _ _ _ EB0.hkD
      _ ≤ 150000 * (np0 + sOps + 1) * (mA + 1) * 2 ^ EB0.kD * (w + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 150000 hsz)))
      _ = wrRaiseCost EB0 np0 sOps w := by dsimp only [wrRaiseCost, wrRaiseCostK, mA]; ring
  have hEnd' : hp0 + runCanonRaiseHeapSz cf.G.numPos sOps mA (degExp EB0.s₀) EB0.kD < 2 ^ w :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_left hhp_le hp0) hEnd) (wr_w1_le_w w)
  obtain ⟨wm', rem', hev, hrem', _, hlo, hhi, hSym, hfr⟩ :=
    evalMemStmt_hRunCanonRaise (R := R) (A := A) (u := u) (Dc := Dc) (om := om)
      (le_trans (by decide : 9 ≤ 12) hw12) (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
      (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
      cf hd hL b Ccur hwm hpLo hp0 sOps mA Wmax Hmax h300 hHp0 hS hHp
      gb.hSumOps gb.hArgs ((maxWidth_le_iff b Wmax).1 gb.hW) gb.hHid
      h2n_h h2L_h hArgs_h hWires_w hEnd' (hc_le.trans hrem)
  have hcp' : wm' dvChoicePtr = wm dvChoicePtr :=
    hfr dvChoicePtr (by decide) wr_raise_keep_cp
      (Or.inl (lt_of_lt_of_le (by decide : dvChoicePtr < 300) (h300.trans hHp0)))
  exact ⟨wm', rem', hev, wr_rem_mono hc_le hrem', hlo,
    hhi.trans (Nat.add_le_add_left hhp_le hp0), hcp', hSym,
    wr_frame_of_clobs h300 hHp0 wr_keep_range wr_raise_clobs_ok hfr⟩

private abbrev wrCfR (EB0 : ExplicitLaneSymBlockParams) (L'' : ℕ) (cf : CanonCfg)
    (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'') : CanonCfg :=
  canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL

private abbrev wrRd (EB0 : ExplicitLaneSymBlockParams) (L'' : ℕ) (cf : CanonCfg)
    (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'') :=
  restData EB0.kD L'' (le_trans (two_le_degExp EB0.s₀) EB0.hkD) EB0.Dg
    (wrCfR EB0 L'' cf hd hL).G ⟨rfl, rfl⟩

private lemma wr_rest_ok (EB0 : ExplicitLaneSymBlockParams)
    {w R A u np0 N Wmax sOps Hmax Cmax eH L : ℕ}
    (hw12 : 12 ≤ w) (heH_L : eH ≤ L) (hL_w : L < w - 1) (h2L_w : 2 ^ L < 2 ^ (w - 1))
    (hArgs_h : wiringMaxArgs EB0 < 2 ^ (w - 1))
    (hs1_w : s1FrameSize (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)) EB0.ED.P < 2 ^ w)
    (hdeg4_h : 1 + 73 * 2 ^ EB0.kD < 2 ^ (w - 1))
    (hWires_w : runCanonRestWireConst EB0 * (Wmax + 1) ^ 3 +
      wiringPostRaiseHidCap EB0 Wmax Hmax < 2 ^ w)
    (hEO : S1EmitOK (deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat) EB0.ED
      (initLib.length + basicLibLen + (bridge_normalizeExplicitParams EB0).lib₆.length)
      w Wmax w)
    (L'' : ℕ) (Dc : ℕ → ℕ) (tblDc0 : ℕ) (x : Fin N → Bool)
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'')
    (bR : (wrCfR EB0 L'' cf hd hL).G.Arc → ℕ)
    {FR : LaneFactors (wrCfR EB0 L'' cf hd hL).G bR}
    (CR : CanonSymFactors (laneCanonSlots (wrCfR EB0 L'' cf hd hL).G bR) (laneToFG FR)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib))
    (ι : (γ : (wrRd EB0 L'' cf hd hL).TieGrp) →
      {q // q ∈ (EB0.ED.R (fun ih =>
        (wrRd EB0 L'' cf hd hL).tieWd
          (RestorationData.zeroSt (wrRd EB0 L'' cf hd hL) bR) γ ih.1 ih.2)).admitted})
    (wm om : ℕ → ℕ) (hp0 ptr rem : ℕ)
    (hwm : ∀ z, wm z < 2 ^ w) (hP : WiringPersistentOK EB0 N tblDc0 w x wm)
    (hS : SymGraphMem wm (wrCfR EB0 L'' cf hd hL) bR CR (wiringHpLo EB0 N))
    (gb : WiringGraphBounds (wrCfR EB0 L'' cf hd hL) bR CR np0 eH Wmax
      (4 * 2 ^ EB0.kD * np0 + sOps) (wiringMaxArgs EB0)
      (wiringPostRaiseHidCap EB0 Wmax Hmax) (wiringPostRaiseCntCap Wmax Cmax))
    (hHp : wm dvHeap = hp0) (hHp0 : wiringHpLo EB0 N ≤ hp0)
    (hEnd : hp0 + wrRestHeap EB0 np0 sOps < 2 ^ (w - 1))
    (hCP : wm dvChoicePtr = 300 + ptr) (hptr : ptr ≤ N)
    (hGood : ∀ γ : Fin ((wrCfR EB0 L'' cf hd hL).nX * 2 ^ (wrRd EB0 L'' cf hd hL).L' * 2),
      substIterGood (deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat) EB0.ED
        (restTieGrpEquiv' (wrRd EB0 L'' cf hd hL) (wrCfR EB0 L'' cf hd hL).eX)
        (fun γ' ih => (wrRd EB0 L'' cf hd hL).tieWd
          (RestorationData.zeroSt (wrRd EB0 L'' cf hd hL) bR) γ' ih.1 ih.2)
        wm (300 + ptr) (300 + N) (w - 2) (w - 2) γ)
    (hCh : ∀ γ : Fin ((wrCfR EB0 L'' cf hd hL).nX * 2 ^ (wrRd EB0 L'' cf hd hL).L' * 2),
      let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
      let q := decodeSubstChoice wm (300 + ptr) (w - 2) (w - 2) (Fintype.card Nw.E) γ.val
      (ι (restTieGrpEquiv' (wrRd EB0 L'' cf hd hL) (wrCfR EB0 L'' cf hd hL).eX γ)).1 =
        (q.1, fun e => q.2 (eIdx Nw e)))
    (hrem : wrRestCost EB0 np0 sOps w ≤ rem) :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let cfR := wrCfR EB0 L'' cf hd hL
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := wrRd EB0 L'' cf hd hL
    let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
    let τr := canonRestStep EB0.kD L'' hn EB0.Dg EB.hH' EB.hC₀'
      (fun a' => (EB0.ED.R a').toOuterWireRealization)
    let hpLo := wiringHpLo EB0 N
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hRunCanonRest EB (w - 2) (w - 2) (wiringMaxArgs EB0) hpLo)
        wm om rem = some (wm', om, rem') ∧
      rem - wrRestCost EB0 np0 sOps w ≤ rem' ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + wrRestHeap EB0 np0 sOps ∧
      wm' dvChoicePtr = 300 + ptr +
        (cfR.nX * 2 ^ Rd.L' * 2) * ((w - 2) + Fintype.card Nw.E * (w - 2)) ∧
      SymGraphMem wm' (τr.next cfR ⟨rfl, rfl⟩ bR ι) (τr.b' cfR ⟨rfl, rfl⟩ bR ι)
        (canonRestCompilePtw cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
          EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀)
          (fun a' => (EB0.ED.R a').toOuterWireRealization)
          (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
          ι (B.combLibOf initLib) 2 initLib.length
          (initLib.length + basicLibLen + B.lib₆.length)
          (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
          (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
          (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi) CR) hpLo ∧
      (∀ z, (z ∈ wiringKeepSlots ∨ (300 ≤ z ∧ z < hpLo)) → wm' z = wm z) := by
  intro EB B cfR hn Rd Nw τr hpLo
  obtain ⟨h300, h300l, hstE, heq3, heqE, hcp3, hcpL, hceH⟩ := wr_layout_le EB0 hHp0 hptr
  obtain ⟨hmA2, _, hmAD⟩ := wr_maxArgs_ge EB0
  have hkL_le : EB0.kD + L'' ≤ L := gb.hL.trans heH_L
  have hkL_w : EB0.kD + L'' < w :=
    lt_of_lt_of_le (lt_of_le_of_lt hkL_le hL_w) (Nat.sub_le w 1)
  have h2L'_h : 2 ^ L'' < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ((Nat.le_add_left _ _).trans hkL_le)) h2L_w
  have hcall := evalMemStmt_hRunCanonRest (R := R) (A := A) (u := u) (Dc := Dc)
    (le_trans (by decide : 9 ≤ 12) hw12) EB0 L'' cf hd hL
  dsimp only at hcall
  obtain ⟨wm', rem', hev, hrem', _, hlo, hhi, hcp', hSym, hfr⟩ :=
    hcall bR ι (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
      (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
      (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi) CR
      (om := om) hwm h300 hHp0 gb.hNumPos gb.hSumOps hmA2 hmAD gb.hArgs hArgs_h
      gb.hW gb.hHid hkL_w h2L'_h (Nat.sub_le w 2) (Nat.sub_le w 2)
      hs1_w hdeg4_h hWires_w hEO h300l hstE hP.stat heq3 heqE hP.eqTbl hS
      hcp3 hcpL hceH hP.hW hP.hEqTbl hP.hDTbl hP.hDIdx hP.hDeg4 hCP hP.hCE hHp
      hGood hCh hEnd hrem
  exact ⟨wm', rem', hev, hrem', hlo, hhi, hcp', hSym,
    wr_frame_of_clobs h300 hHp0 wr_keep_range
      (fun z hz => by rw [wr_keep_eq_rest]; exact runCanonRestClobs_ok z hz) hfr⟩

private lemma wr_rest_rej (EB0 : ExplicitLaneSymBlockParams)
    {w R A u np0 N Wmax sOps Hmax Cmax eH L : ℕ}
    (hw12 : 12 ≤ w) (heH_L : eH ≤ L) (hL_w : L < w - 1)
    (hArgs_h : wiringMaxArgs EB0 < 2 ^ (w - 1))
    (hs1_w : s1FrameSize (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)) EB0.ED.P < 2 ^ w)
    (hdeg4_h : 1 + 73 * 2 ^ EB0.kD < 2 ^ (w - 1))
    (hWires_w : runCanonRestWireConst EB0 * (Wmax + 1) ^ 3 +
      wiringPostRaiseHidCap EB0 Wmax Hmax < 2 ^ w)
    (hEO : S1EmitOK (deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat) EB0.ED
      (initLib.length + basicLibLen + (bridge_normalizeExplicitParams EB0).lib₆.length)
      w Wmax w)
    (L'' : ℕ) (Dc : ℕ → ℕ) (tblDc0 : ℕ) (x : Fin N → Bool)
    (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'')
    (bR : (wrCfR EB0 L'' cf hd hL).G.Arc → ℕ)
    {FR : LaneFactors (wrCfR EB0 L'' cf hd hL).G bR}
    (CR : CanonSymFactors (laneCanonSlots (wrCfR EB0 L'' cf hd hL).G bR) (laneToFG FR)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib))
    (sm : SeqMachine) (rk hp0 ptr rem : ℕ)
    (hp : sm.padded = false) (hh : sm.halted = none) (hz : sm.regs rZeroReg = 0)
    (hwm : ∀ z, sm.workMem z < 2 ^ w) (hP : WiringPersistentOK EB0 N tblDc0 w x sm.workMem)
    (hS : SymGraphMem sm.workMem (wrCfR EB0 L'' cf hd hL) bR CR (wiringHpLo EB0 N))
    (gb : WiringGraphBounds (wrCfR EB0 L'' cf hd hL) bR CR np0 eH Wmax
      (4 * 2 ^ EB0.kD * np0 + sOps) (wiringMaxArgs EB0)
      (wiringPostRaiseHidCap EB0 Wmax Hmax) (wiringPostRaiseCntCap Wmax Cmax))
    (hHp : sm.workMem dvHeap = hp0) (hHp0 : wiringHpLo EB0 N ≤ hp0)
    (hEnd : hp0 + wrRestHeap EB0 np0 sOps < 2 ^ (w - 1))
    (hCP : sm.workMem dvChoicePtr = 300 + ptr) (hptr : ptr ≤ N)
    (hBad : ¬ ∀ γ : Fin ((wrCfR EB0 L'' cf hd hL).nX * 2 ^ (wrRd EB0 L'' cf hd hL).L' * 2),
      substIterGood (deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat) EB0.ED
        (restTieGrpEquiv' (wrRd EB0 L'' cf hd hL) (wrCfR EB0 L'' cf hd hL).eX)
        (fun γ' ih => (wrRd EB0 L'' cf hd hL).tieWd
          (RestorationData.zeroSt (wrRd EB0 L'' cf hd hL) bR) γ' ih.1 ih.2)
        sm.workMem (300 + ptr) (300 + N) (w - 2) (w - 2) γ)
    (hrem : wrRestCost EB0 np0 sOps w ≤ rem)
    (hpc : sm.pc + 5 * (compileMemStmt w
      (hRunCanonRest (bridge_normalizeExplicitParams EB0) (w - 2) (w - 2)
        (wiringMaxArgs EB0) (wiringHpLo EB0 N))).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hRunCanonRest (bridge_normalizeExplicitParams EB0) (w - 2) (w - 2)
        (wiringMaxArgs EB0) (wiringHpLo EB0 N))) sm rk rem = none := by
  let EB := bridge_normalizeExplicitParams EB0
  let B := EB.toLaneSymBlockParams
  obtain ⟨h300, h300l, hstE, heq3, heqE, hcp3, hcpL, hceH⟩ := wr_layout_le EB0 hHp0 hptr
  have hkL_w : EB0.kD + L'' < w :=
    lt_of_lt_of_le (lt_of_le_of_lt (gb.hL.trans heH_L) hL_w) (Nat.sub_le w 1)
  have hcall := evalRStmt_hRunCanonRest_reject (R := R) (A := A) (u := u) (Dc := Dc)
    (le_trans (by decide : 9 ≤ 12) hw12) EB0 L'' cf hd hL
  dsimp only at hcall
  exact hcall bR (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
    (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi) CR sm rk rem
    hp hh hz hwm h300 hHp0 gb.hNumPos gb.hSumOps (wr_maxArgs_ge EB0).1 gb.hArgs hArgs_h
    gb.hW gb.hHid hkL_w (Nat.sub_le w 2) (Nat.sub_le w 2)
    hs1_w hdeg4_h hWires_w hEO h300l hstE hP.stat heq3 heqE hP.eqTbl hS
    hcp3 hcpL hceH hP.hW hP.hEqTbl hP.hDTbl hCP hP.hCE hHp hBad hEnd hrem hpc

/-! #### 5.5. `WiringDrivers` assembly and final theorems -/

private noncomputable def wr_drivers (EB0 : ExplicitLaneSymBlockParams)
    {K_sym d_sym M : ℕ} (C : ModelTransfer.B2Circuit (M / 2))
    (hb : WiringBudgetOK EB0 (wrKProg EB0) (wrKCost EB0) (wrKHeap EB0) (wrKConst EB0) 5
      K_sym d_sym M C) :
    WiringDrivers EB0 (wrKProg EB0) (wrKCost EB0) (wrKHeap EB0) (wrKConst EB0) 5
      K_sym d_sym M C hb := by
  let EB := bridge_normalizeExplicitParams EB0
  let B := EB.toLaneSymBlockParams
  let p := canonBlockParams B
  let sc := bridgeSchedScalars_of_bounds hb.hs
  let w := diagSchedW M
  let eB := diagSchedEBeta M
  let t := diagSchedT p M
  let eH := p.b₀ * t
  let A := diagSchedA M
  let R := 2 ^ (eB + eH)
  let B0 := diagSchedB0 M
  let np0 := wiringNumPos0 (M / 2) C.numGates eH
  let N := wiringChoiceLen EB0 t w np0 B0
  let hpLo := wiringHpLo EB0 N
  let Wmax := wiringMaxWidth EB0 t B0
  let Hmax := wiringMaxHidCap EB0 t eB
  let iOps := wiringInitSumOpsCap (M / 2) C.numGates eB eH A w
  let sOps := wiringSumOpsCap EB0 t np0 iOps
  let mA := wiringMaxArgs EB0
  let U := np0 + R * A + N + 1
  let V := np0 + R * A + N + Wmax + Hmax + 1
  have hA : 1 ≤ A := Nat.one_le_two_pow
  have hU : 1 ≤ U := Nat.le_add_left 1 _
  have hV : 1 ≤ V := Nat.le_add_left 1 _
  have hW1 : 1 ≤ w + 1 := Nat.succ_pos w
  have h300w : 300 ≤ 2 ^ w := wr_300_le_pow hb.hw12
  have h32w : 32 ≤ 2 ^ w := le_trans (by decide) h300w
  have hb_w : w - 2 < 2 ^ w := lt_of_le_of_lt (Nat.sub_le w 2) Nat.lt_two_pow_self
  have hR_eq : diagSchedR p M = R := sc.hR_eq
  have hRA_half : R * A < 2 ^ (w - 1) := hR_eq ▸ hb.hRA_half
  have heH_L : eH ≤ diagSchedL p M := wr_eH_le_L sc.hL_sum
  have hK : wrKConst EB0 * V ^ 4 * (w + 1) ^ 5 < 2 ^ (w - 2) := by
    have hk := hb.hconst_w2; dsimp only at hk; rwa [hR_eq] at hk
  have hhp_b : 300 + N + wrKHeap EB0 * U * (w + 1) ^ 5 < 2 ^ (w - 1) := by
    have hh := hb.hheap; dsimp only at hh; rwa [hR_eq] at hh
  have hhpLo_w : hpLo < 2 ^ w := wr_hpLo_lt hU hhp_b
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩ :=
    wr_sum15_le (wiringStaticConstMin EB0) 65 mA (canonEquivSize EB.kD EB.s₀)
      (1 + 73 * 2 ^ EB0.kD) (s1FrameSize six_site_net EB0.Esix.P)
      (s1FrameSize (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)) EB0.ED.P)
      (wrPackJK EB0) (wrPackDpK EB0) (wrPackD5K EB0) (wrPackDegK EB0)
      (2 * wrPackWireK EB0) (wrPackScoreK EB0) (6 * 2 ^ degExp EB0.s₀ + 1)
      (runCanonRestWireConst EB0 + 8 * 2 ^ EB0.kD + 2 * 2 ^ degExp EB0.s₀ + 1)
  have hmA_h : mA < 2 ^ (w - 1) := lt_of_lt_of_le (wr_c_lt_w2 hV hW1 hc2 hK) (wr_w2_le_w1 w)
  have hmA_w : mA < 2 ^ w := lt_of_lt_of_le hmA_h (wr_w1_le_w w)
  have heq_w : canonEquivSize EB.kD EB.s₀ ≤ 2 ^ w :=
    (lt_of_lt_of_le (wr_c_lt_w2 hV hW1 hc3 hK) (wr_w2_le_w w)).le
  have hdeg4_h : 1 + 73 * 2 ^ EB0.kD < 2 ^ (w - 1) :=
    lt_of_lt_of_le (wr_c_lt_w2 hV hW1 hc4 hK) (wr_w2_le_w1 w)
  obtain ⟨hkD_h, h2kD_h, hdeg10_h⟩ := wr_kD_lt_of hdeg4_h
  have hs1_6_w : s1FrameSize six_site_net EB0.Esix.P < 2 ^ w :=
    lt_of_lt_of_le (wr_c_lt_w2 hV hW1 hc5 hK) (wr_w2_le_w w)
  have hs1_D_w : s1FrameSize (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)) EB0.ED.P < 2 ^ w :=
    lt_of_lt_of_le (wr_c_lt_w2 hV hW1 hc6 hK) (wr_w2_le_w w)
  have hnp_V : np0 ≤ V :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hW_V : Wmax + 1 ≤ V :=
    Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) 1
  have hH_V : Hmax ≤ V := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hpDeg_h : ∀ r : Fin EB0.s₀, runCanonPackDegConst (degExp r.val) < 2 ^ (w - 1) := fun r =>
    lt_of_le_of_lt (wr_le_fin_sum (fun i : Fin EB0.s₀ => runCanonPackDegConst (degExp i.val)) r)
      (lt_of_lt_of_le (wr_c_lt_w2 hV hW1 hc10 hK) (wr_w2_le_w1 w))
  have hpWire_w : ∀ r : Fin EB0.s₀,
      runCanonPackWireConst EB0 (degExp r.val) * ((Wmax + 1) ^ 3 + Hmax) < 2 ^ w := fun r =>
    lt_of_le_of_lt
      ((Nat.mul_le_mul_right _
          (wr_le_fin_sum (fun i : Fin EB0.s₀ => runCanonPackWireConst EB0 (degExp i.val)) r)).trans
        (wr_pack_wires_le hW_V hH_V hV))
      (wr_cV4_lt_w hW1 hc11 hK)
  have hpScore_w : ∀ r : Fin EB0.s₀,
      runCanonPackScoreConst (degExp r.val) (EB0.Esix.C0_nat : ℝ) * np0 *
        (Wmax + 1) ^ 2 < 2 ^ w := fun r =>
    lt_of_le_of_lt
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (wr_le_fin_sum (fun i : Fin EB0.s₀ =>
            runCanonPackScoreConst (degExp i.val) (EB0.Esix.C0_nat : ℝ)) r))).trans
        (wr_pack_score_le hnp_V hW_V hV))
      (wr_cV4_lt_w hW1 hc12 hK)
  have hrWire_w : 6 * 2 ^ degExp EB0.s₀ * Wmax + Hmax < 2 ^ w :=
    lt_of_le_of_lt (wr_raise_wires_le ((Nat.le_succ Wmax).trans hW_V) hH_V hV)
      (wr_cV4_lt_w hW1 hc13 hK)
  have hsWire_w : runCanonRestWireConst EB0 * (Wmax + 1) ^ 3 +
      wiringPostRaiseHidCap EB0 Wmax Hmax < 2 ^ w :=
    lt_of_le_of_lt (wr_rest_wires_le EB0 hW_V hH_V hV) (wr_cV4_lt_w hW1 hc14 hK)
  have hHidW : (3 + eB) * 2 ^ eB < 2 ^ w :=
    wr_hidW_lt hA hb.heBeta_le_w rfl (le_trans (by decide : 3 ≤ 65) hc1) hK
  exact {
    initStmt := hBuildInit
    packStmt := fun r => hRunCanonPack EB r (w - 2) (w - 2) mA hpLo
    raiseStmt := hRunCanonRaise (degExp EB0.s₀) EB0.kD hpLo
    restStmt := hRunCanonRest EB (w - 2) (w - 2) mA hpLo
    initCost := buildInitCost (M / 2) C.numGates A (2 ^ eH) eB (2 ^ eB) w
    packCost := wrPackCost EB0 np0 sOps w
    raiseCost := wrRaiseCost EB0 np0 sOps w
    restCost := wrRestCost EB0 np0 sOps w
    initHeap := wrInitHeap np0 iOps eB
    packHeap := wrPackHeap EB0 np0 sOps
    raiseHeap := wrRaiseHeap EB0 np0 sOps
    restHeap := wrRestHeap EB0 np0 sOps
    initIC := wrInitIC
    packSumIC := wrPackSumIC EB0
    raiseIC := wrRaiseIC EB0
    restIC := wrRestIC EB0
    hInitIC := le_rfl
    hPackIC := le_of_eq (congrArg List.sum (List.map_congr_left fun r _ =>
      hRunCanonPack_instrCount 0 EB r (w - 2) (w - 2) mA hpLo))
    hRaiseIC := le_of_eq (hRunCanonRaise_instrCount 0 (degExp EB0.s₀) EB0.kD hpLo)
    hRestIC := le_of_eq (hRunCanonRest_instrCount 0 EB (w - 2) (w - 2) mA hpLo)
    hProgFit := le_rfl
    hInitSlots := hBuildInit_allSlotsLt w h32w (le_trans (by decide) h300w)
    hPackSlots := fun r => hRunCanonPack_allSlotsLt w h32w h300w EB r (w - 2) (w - 2) mA hpLo
    hRaiseSlots := hRunCanonRaise_allSlotsLt w h32w (le_trans (by decide) h300w)
      (degExp EB0.s₀) EB0.kD hpLo
    hRestSlots := hRunCanonRest_allSlotsLt w h32w h300w EB (w - 2) (w - 2) mA hpLo
    hInitMC := hBuildInit_maxConst (le_trans (by decide) h300w)
    hPackMC := fun r => hRunCanonPack_maxConst EB r (w - 2) (w - 2) mA hpLo
      (lt_of_lt_of_le (by decide : 60 < 300) h300w)
      (lt_of_le_of_lt (wr_le_fin_sum (fun i : Fin EB0.s₀ => lanePackJ (2 ^ degExp i.val)) r)
        (lt_of_lt_of_le (wr_c_lt_w2 hV hW1 hc7 hK) (wr_w2_le_w w)))
      (lt_of_le_of_lt (wr_le_fin_sum (fun i : Fin EB0.s₀ => lanePackDPrime (degExp i.val)) r)
        (lt_of_lt_of_le (wr_c_lt_w2 hV hW1 hc8 hK) (wr_w2_le_w w)))
      heq_w hs1_6_w
      (lt_of_le_of_lt (wr_le_fin_sum (fun i : Fin EB0.s₀ => canonPackDeg5 (degExp i.val)) r)
        (lt_of_lt_of_le (wr_c_lt_w2 hV hW1 hc9 hK) (wr_w2_le_w w)))
      hb_w hb_w hmA_w hhpLo_w
    hRaiseMC := hRunCanonRaise_maxConst (degExp EB0.s₀) EB0.kD hpLo
      (le_trans (by decide) h300w) (lt_of_lt_of_le hkD_h (wr_w1_le_w w)) hhpLo_w
    hRestMC := hRunCanonRest_maxConst EB (w - 2) (w - 2) mA hpLo
      (lt_of_lt_of_le (by decide : 64 < 300) h300w) hs1_D_w
      (lt_of_lt_of_le hdeg10_h (wr_w1_le_w w)) hb_w hb_w hmA_w hhpLo_w
    hConstFit := hc0
    hdCost1 := by decide
    hCostFit := wr_costFit EB0 hA hb.ht_le_w hb.heBeta_le_w
    hHeapFit := wr_heapFit EB0 hA hb.ht_le_w hb.heBeta_le_w
    init_ok := fun DcFin circDc0 hDcFin hCDc_ra hDcC h300 hHpEnd wm om rem hwm hsc hrem =>
      wr_init_ok EB0 C hb.hw12 hb.hs.hL_pos hb.hL_w hb.h2L_w sc.hL_sum sc.hRu hb.hs.hfit
        hRA_half hHidW DcFin circDc0 hDcFin hCDc_ra hDcC h300 hHpEnd wm om rem hwm hsc hrem
    pack_ok := fun r L'' Dc tblDc0 x cf hd hL b {_} Ccur ι wm om hp0 ptr rem
        hwm hP hS gb hHp hHp0 hEnd hCP hptr hGood hCh hrem =>
      wr_pack_ok EB0 hb.hw12 heH_L hb.h2L_w hmA_h hs1_6_w hb.hs1_six r
        (hpDeg_h r) (hpWire_w r) (hpScore_w r) L'' Dc tblDc0 x cf hd hL b Ccur ι
        wm om hp0 ptr rem hwm hP hS gb hHp hHp0 hEnd hCP hptr hGood hCh hrem
    pack_rej := fun r L'' Dc tblDc0 x cf hd hL b {_} Ccur sm rk hp0 ptr rem
        hp hh hz hwm hP hS gb hHp hHp0 hEnd hCP hptr hBad hrem hpc =>
      wr_pack_rej EB0 hb.hw12 heH_L hb.h2L_w hmA_h hs1_6_w hb.hs1_six r
        (hpDeg_h r) (hpWire_w r) L'' Dc tblDc0 x cf hd hL b Ccur sm rk hp0 ptr rem
        hp hh hz hwm hP hS gb hHp hHp0 hEnd hCP hptr hBad hrem hpc
    raise_ok := fun L'' Dc _ _ cf hd hL b {_} Ccur wm om hp0 rem
        hwm _ hS gb hHp hHp0 hEnd hrem =>
      wr_raise_ok EB0 hb.hw12 heH_L hb.h2L_w h2kD_h hmA_h hrWire_w
        L'' Dc cf hd hL b Ccur wm om hp0 rem hwm hS gb hHp hHp0 hEnd hrem
    rest_ok := fun L'' Dc tblDc0 x cf hd hL b {_} Ccur ι wm om hp0 ptr rem
        hwm hP hS gb hHp hHp0 hEnd hCP hptr hGood hCh hrem =>
      wr_rest_ok EB0 hb.hw12 heH_L hb.hL_w hb.h2L_w hmA_h hs1_D_w hdeg4_h hsWire_w hb.hs1_D
        L'' Dc tblDc0 x cf hd hL
        (canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL b)
        (canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
          (B.combLibOf initLib) 2 (wiring_combLib_eq2 EB)
          (B.combLibOf_libTrieOK initLib_trieOK) cf ⟨hd, hL⟩ b Ccur)
        ι wm om hp0 ptr rem
        hwm hP hS gb hHp hHp0 hEnd hCP hptr hGood hCh hrem
    rest_rej := fun L'' Dc tblDc0 x cf hd hL b {_} Ccur sm rk hp0 ptr rem
        hp hh hz hwm hP hS gb hHp hHp0 hEnd hCP hptr hBad hrem hpc =>
      wr_rest_rej EB0 hb.hw12 heH_L hb.hL_w hmA_h hs1_D_w hdeg4_h hsWire_w hb.hs1_D
        L'' Dc tblDc0 x cf hd hL
        (canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL b)
        (canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
          (B.combLibOf initLib) 2 (wiring_combLib_eq2 EB)
          (B.combLibOf_libTrieOK initLib_trieOK) cf ⟨hd, hL⟩ b Ccur)
        sm rk hp0 ptr rem
        hp hh hz hwm hP hS gb hHp hHp0 hEnd hCP hptr hBad hrem hpc
  }

/-- End-to-end proof of the compiled-program compression contract `CompMemStmtSpec`. -/
theorem compMemStmtSpec_proved : CompMemStmtSpec := by
  intro hcf
  obtain ⟨EB0⟩ := bridge_exists_explicitParams hcf
  let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
  obtain ⟨K_sym, d_sym, M₀, hM⟩ :=
    wiring_schedule_budget EB0 (wrKProg EB0) (wrKCost EB0) (wrKHeap EB0) (wrKConst EB0) 5
  refine ⟨p.nu, p.nu_pos, M₀, fun M hM₀ C hCs _ => ?_⟩
  have hb := hM M hM₀ C hCs
  exact wiring_compMemStmtData_of_drivers EB0 C hb (wr_drivers EB0 C hb)

/-- End-to-end compression-to-diagonalization bridge for `computationLangs`. -/
theorem compressionDiagBridgeProp_proved : CompressionDiagBridgeProp computationLangs :=
  compressionDiagBridgeProp_of_memStmtSpec compMemStmtSpec_proved

end DiagBridgeFinal

end Superlinear.CompressionBridge
