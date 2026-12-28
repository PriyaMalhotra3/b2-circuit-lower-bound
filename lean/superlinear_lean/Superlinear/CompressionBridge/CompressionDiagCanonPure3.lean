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

public import Superlinear.CompressionBridge.CompressionDiagCanonPure2

/-!
# Compression-to-Diag Canonical Step Facts (`§4B.3c.10–13`, data layout & bounds)

`MemStmt`-independent parameter formulas, exact `ℕ` reductions for `lPar`/`padCount`/
`canonSurvScore`/`canonChooseLayout`, public lifts of the `private` degree/width/`nBits` bounds
of `canonPack` (St1–St9) and `canonRest` (St1–St5), `canonRest` St2 list-index formulas,
`canonRest` St4/St5 pure obligations, and `R.idxEquiv` independence from `R.G`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! #### §4B.3c.10: Exact `ℕ` formulas for `six_site_net`, `lPar`, `padCount`, and layout score -/

section PackExactNat

/-- Numerators of `six_site_net.q e = sixSiteQNum e / 93`. -/
def sixSiteQNum : Fin 8 → ℕ := ![24, 24, 12, 12, 40, 40, 48, 48]

/-- Numerators of `1 / six_site_net.q e = (31 / 80) * sixSiteQInvNum e`. -/
def sixSiteQInvNum : Fin 8 → ℕ := ![10, 10, 20, 20, 6, 6, 5, 5]

lemma six_site_net_q_eq (e : Fin 8) :
    six_site_net.q e = (sixSiteQNum e : ℝ) / 93 := by
  rw [six_q]
  fin_cases e <;> norm_num [sixQ, sixSiteQNum]

lemma six_site_net_q_inv_eq (e : Fin 8) :
    1 / six_site_net.q e = (31 / 80 : ℝ) * (sixSiteQInvNum e : ℝ) := by
  rw [six_q]
  fin_cases e <;> norm_num [sixQ, sixSiteQInvNum]

/-- Closed-form integer division formula for `lPar m e = ⌊six_site_net.q e * lanePackRatio m⌋₊`. -/
lemma lPar_eq_natDiv (m : ℕ) (e : Fin 8) :
    lPar m e = (sixSiteQNum e * lanePackDPrime m) / (93 * (lanePackBigK (2 ^ m) * 2 ^ m)) := by
  unfold lPar lanePackRatio
  rw [six_site_net_q_eq]
  have heq : ((sixSiteQNum e : ℝ) / 93) *
      ((lanePackDPrime m : ℝ) / ((lanePackBigK (2 ^ m) * 2 ^ m : ℕ) : ℝ)) =
      ((sixSiteQNum e * lanePackDPrime m : ℕ) : ℝ) /
        ((93 * (lanePackBigK (2 ^ m) * 2 ^ m) : ℕ) : ℝ) := by
    push_cast; ring
  rw [heq]
  set a := sixSiteQNum e * lanePackDPrime m
  set b := 93 * (lanePackBigK (2 ^ m) * 2 ^ m)
  have hb : 0 < b := Nat.mul_pos (by decide) (by rw [lanePackBigK_eq]; positivity)
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨(le_div_iff₀ hbR).mpr (by exact_mod_cast Nat.div_mul_le_self a b),
    (div_lt_iff₀ hbR).mpr ?_⟩
  have hlt : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    nlinarith
  exact_mod_cast hlt

/-- Closed-form `ℕ` sum for `P.padCount ℓ`. -/
lemma canonPack_padCount_eq {G : LaneBaseGraph} (P : LanePackSetup G) (ℓ : Bool) :
    P.padCount ℓ = lanePackDPrime P.m - G.d * lanePackQ (2 ^ P.m) *
      (if ℓ then lPar P.m 0 + lPar P.m 2 + lPar P.m 4 + lPar P.m 7
       else lPar P.m 1 + lPar P.m 3 + lPar P.m 5 + lPar P.m 6) := by
  unfold LanePackSetup.padCount survSet
  cases ℓ <;> simp [add_assoc]

lemma canonSurvTypesList_val_true :
    (canonSurvTypesList true).map (fun t => t.1.val) = [0, 2, 4, 7] := by
  decide

lemma canonSurvTypesList_val_false :
    (canonSurvTypesList false).map (fun t => t.1.val) = [1, 3, 5, 6] := by
  decide

lemma survSet_true_iff (t : Fin 8) :
    t ∈ survSet true ↔ t = 0 ∨ t = 2 ∨ t = 4 ∨ t = 7 := by
  fin_cases t <;> decide

lemma survSet_false_iff (t : Fin 8) :
    t ∈ survSet false ↔ t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 6 := by
  fin_cases t <;> decide

/-- Exact `ℕ` scaled surviving supply score (`canonSurvScore = (31 / 80) * canonSurvScoreNat`). -/
noncomputable def canonSurvScoreNat {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P R_fn S) (ℓ : Bool) : ℕ :=
  ∑ γ : P.Piece, ∑ t : Fin 8,
    if t ∈ survSet ℓ then ((ι γ).1.1 + (ι γ).1.2 t) ^ 2 * sixSiteQInvNum t else 0

lemma canonSurvScore_eq_nat {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P R_fn S) (ℓ : Bool) :
    canonSurvScore P R_fn S ι ℓ = (31 / 80 : ℝ) * (canonSurvScoreNat P R_fn S ι ℓ : ℝ) := by
  unfold canonSurvScore canonSurvScoreNat
  rw [canonSum_phase3_arc P R_fn S ι, Fintype.sum_sigma, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  let t' : Fin 8 := t
  have hiff := canonPhase3_ext_iff P R_fn hφ S ι ℓ γ t'
  change (if canonLayoutHost P S ℓ ((canonPhase3 P R_fn S ι).src (canonSupArc P R_fn S ι γ t')) =
        canonLayoutHost P S ℓ ((canonPhase3 P R_fn S ι).dst (canonSupArc P R_fn S ι γ t')) then 0
      else ((canonPhase3 P R_fn S ι).b (canonSupArc P R_fn S ι γ t') : ℝ) ^ 2 *
        (1 / six_site_net.q t')) =
    (31 / 80 : ℝ) *
      ((if t' ∈ survSet ℓ then ((ι γ).1.1 + (ι γ).1.2 t') ^ 2 * sixSiteQInvNum t' else 0 : ℕ) : ℝ)
  by_cases ht : t' ∈ survSet ℓ
  · rw [if_neg (hiff.mpr ht), if_pos ht]
    change (((ι γ).1.1 + (ι γ).1.2 t' : ℕ) : ℝ) ^ 2 * (1 / six_site_net.q t') = _
    rw [six_site_net_q_inv_eq]
    push_cast; ring
  · have heq : canonLayoutHost P S ℓ ((canonPhase3 P R_fn S ι).src (canonSupArc P R_fn S ι γ t')) =
        canonLayoutHost P S ℓ ((canonPhase3 P R_fn S ι).dst (canonSupArc P R_fn S ι γ t')) := by
      by_contra hne
      exact ht (hiff.mp hne)
    rw [if_pos heq, if_neg ht]
    simp

/-- Exact `ℕ` decision formula for `canonChooseLayout` (zero `ℝ` arithmetic). -/
lemma canonChooseLayout_eq_decide_nat {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    {C₀ : ℝ} (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P R_fn S) :
    canonChooseLayout P R_fn S ι =
      decide (canonSurvScoreNat P R_fn S ι true < canonSurvScoreNat P R_fn S ι false) := by
  unfold canonChooseLayout
  rw [canonSurvScore_eq_nat P hφ R_fn S ι true, canonSurvScore_eq_nat P hφ R_fn S ι false]
  have hpos : (0 : ℝ) < 31 / 80 := by norm_num
  exact decide_eq_decide.mpr (by rw [mul_lt_mul_iff_right₀ hpos, Nat.cast_lt])

/-- `canonTagStep m` has integer value `1` under `canonTagEquiv m` (i.e. `canonTagShift` XORs
the tag index with `1`). -/
lemma canonTagEquiv_symm_step (m : ℕ) : ((canonTagEquiv m).symm (canonTagStep m)).val = 1 := by
  have hlog : 0 < Nat.log 2 (lanePackJ (2 ^ m)) := by
    have hgt := lanePackJ_gt (2 ^ m)
    have htb : 1 ≤ lanePackTagBound (2 ^ m) := by
      unfold lanePackTagBound
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      nlinarith
    exact Nat.log_pos (by decide) (by omega)
  change (finVecEquiv (Nat.log 2 (lanePackJ (2 ^ m))) (canonTagStep m)).val = 1
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 : ∀ j, 1 ≤ j → (1 : ℕ).testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hj))
  by_cases hk : k < Nat.log 2 (lanePackJ (2 ^ m))
  · change (vecToNat (canonTagStep m)).testBit k = (1 : ℕ).testBit k
    rw [vecToNat_testBit (canonTagStep m) ⟨k, hk⟩]
    cases k with
    | zero => simp [canonTagStep]
    | succ k' => simpa [canonTagStep] using h1 (k' + 1) (by omega)
  · change (vecToNat (canonTagStep m)).testBit k = (1 : ℕ).testBit k
    have hlt := vecToNat_lt (canonTagStep m)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact (h1 k (by omega)).symm

lemma canonTagShift_tag_xor (m : ℕ) (j : LaneTag (2 ^ m)) :
    ((canonTagEquiv m).symm (j + canonTagStep m)).val = ((canonTagEquiv m).symm j).val ^^^ 1 := by
  change (finVecEquiv (Nat.log 2 (lanePackJ (2 ^ m))) (j + canonTagStep m)).val = _
  rw [finVecEquiv_add]
  exact congrArg (((canonTagEquiv m).symm j).val ^^^ ·) (canonTagEquiv_symm_step m)

lemma canonPackedNewBaseEquiv_symm_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (v : P.NewBase) :
    ((canonPackedNewBaseEquiv P eX).symm v).val =
      (eX.symm v.1).val * lanePackJ (2 ^ P.m) + ((canonTagEquiv P.m).symm v.2).val :=
  rfl

lemma canonTagShift_newBase_idx {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (v : P.NewBase) :
    ((canonPackedNewBaseEquiv P eX).symm (canonTagShift P v)).val =
      (eX.symm v.1).val * lanePackJ (2 ^ P.m) + (((canonTagEquiv P.m).symm v.2).val ^^^ 1) := by
  rw [canonPackedNewBaseEquiv_symm_val]
  exact congrArg _ (canonTagShift_tag_xor P.m v.2)

lemma canonTagShift_symm_eq_self {G : LaneBaseGraph} (P : LanePackSetup G) (v : P.NewBase) :
    (canonTagShift P).symm v = canonTagShift P v := by
  have h2 : ∀ z : ZMod 2, -z = z := by decide
  refine Prod.ext rfl (funext fun i => ?_)
  change v.2 i + -(canonTagStep P.m i) = v.2 i + canonTagStep P.m i
  rw [h2]

end PackExactNat

/-! #### §4B.3c.11: `canonPack` St1–St9 explicit data-layout & parameter formulas -/

section PackLayoutFormulas

lemma canonPackSetup_m {G : LaneBaseGraph} {m L'' : ℕ} (hd : G.d = 2 ^ m)
    (hL : G.L = lanePackBits m + L'') {nX : ℕ} (eX : Fin nX ≃ G.X) :
    (canonPackSetup G hd hL eX).m = m := rfl

lemma canonPackSetup_L' {G : LaneBaseGraph} {m L'' : ℕ} (hd : G.d = 2 ^ m)
    (hL : G.L = lanePackBits m + L'') {nX : ℕ} (eX : Fin nX ≃ G.X) :
    (canonPackSetup G hd hL eX).L' = L'' := rfl

lemma canonPackSetup_col {G : LaneBaseGraph} {m L'' : ℕ} (hd : G.d = 2 ^ m)
    (hL : G.L = lanePackBits m + L'') {nX : ℕ} (eX : Fin nX ≃ G.X) :
    (canonPackSetup G hd hL eX).col = canonColVec G m hd eX := rfl

lemma canonPackSetup_phi {G : LaneBaseGraph} {m L'' : ℕ} (hd : G.d = 2 ^ m)
    (hL : G.L = lanePackBits m + L'') {nX : ℕ} (eX : Fin nX ≃ G.X) :
    (canonPackSetup G hd hL eX).phi = canonPhiVec (canonPackSetup0 G hd hL eX) eX := rfl

lemma pack_phase1Map_thick {G : LaneBaseGraph} (P : LanePackSetup G) (w : G.Pos)
    (hw : P.thick w) : P.phase1Map w = Sum.inl (P.thickHost w) :=
  if_pos hw

lemma pack_phase1Map_thin {G : LaneBaseGraph} (P : LanePackSetup G) (w : G.Pos)
    (hw : ¬ P.thick w) : P.phase1Map w = Sum.inr (Sum.inl w) :=
  if_neg hw

lemma pack_phase1Map_idx {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (w : G.Pos) :
    ((packPhase1PosEquiv P eX).symm (P.phase1Map w)).val =
      if P.thick w then ((packNewPosEquiv P eX).symm (P.thickHost w)).val
      else nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
        ((eX.symm w.1).val * 2 ^ G.L + (finVecEquiv G.L w.2).val) := by
  by_cases hw : P.thick w
  · rw [pack_phase1Map_thick P w hw, if_pos hw, packPhase1PosEquiv_symm_inl]
  · rw [pack_phase1Map_thin P w hw, if_neg hw, packPhase1PosEquiv_symm_inr_inl]

lemma pack_children1_inr_inl_thick {G : LaneBaseGraph} (P : LanePackSetup G) (w : G.Pos)
    (hw : P.thick w) : canonPack1Children P (Sum.inr (Sum.inl w)) = [] :=
  dif_pos hw

lemma pack_children1_inr_inl_thin {G : LaneBaseGraph} (P : LanePackSetup G) (w : G.Pos)
    (hw : ¬ P.thick w) :
    canonPack1Children P (Sum.inr (Sum.inl w)) =
      [⟨w, pack_phase1Map_thin P w hw⟩] :=
  dif_neg hw

lemma pack_children1_inr_inr {G : LaneBaseGraph} (P : LanePackSetup G) (x : P.Piece × Fin 2) :
    canonPack1Children P (Sum.inr (Sum.inr x)) = [] := rfl

lemma pack_cdRev_inl {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G) (γ : P.Piece) :
    ¬ P.cdRev S (Sum.inl γ) := id

lemma pack_cdRev_inr_iff {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}) :
    P.cdRev S (Sum.inr e) ↔ P.thick (G.arcSrc e.1.1) := Iff.rfl

lemma pack_bundleGroup_thickThick {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (e : (P.phase1 S).Arc) (h : P.thickThick e.1) :
    P.bundleGroup S e = Sum.inl (P.arcBundle e.1) := dif_pos h

lemma pack_bundleGroup_nonTT {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (e : (P.phase1 S).Arc) (h : ¬ P.thickThick e.1) :
    P.bundleGroup S e = Sum.inr ⟨e, h⟩ := dif_neg h

lemma pack_phase2_src_inl {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (β : P.Bundle) : P.phase2Src S (Sum.inl β) = Sum.inl (P.bundleA β) := rfl

lemma pack_phase2_dst_inl {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (β : P.Bundle) : P.phase2Dst S (Sum.inl β) = Sum.inl (P.bundleB β) := rfl

lemma pack_thick_iff {G : LaneBaseGraph} (P : LanePackSetup G) (w : G.Pos) :
    P.thick w ↔ LanePackSetup.dot (P.col w.1) (P.laneEquiv w.2).1 = 1 := Iff.rfl

lemma pack_thickThick_iff {G : LaneBaseGraph} (P : LanePackSetup G) (f : G.Arc) :
    P.thickThick f ↔ P.thick (G.arcSrc f) ∧ P.thick (G.arcDst f) := Iff.rfl

/-- `P.slotEquiv` depends only on `P.m` in `.val` (equals `finFunctionFinEquiv`). -/
lemma pack_slotEquiv_val {G : LaneBaseGraph} (P : LanePackSetup G) (s : Fin P.m → ZMod 2) :
    (P.slotEquiv s).val = (finFunctionFinEquiv (m := 2) (n := P.m) s).val := rfl

lemma pack_pieceGroup_inl {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (γ : P.Piece) : P.pieceGroup S (Sum.inl γ) = Sum.inl γ.1 := rfl

lemma pack_pieceGroup_inr {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}) :
    P.pieceGroup S (Sum.inr e) = Sum.inr e := rfl

lemma pack_pieceWidth_inl {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (γ : P.Piece) :
    P.pieceWidth S (Sum.inl γ) =
      Compression.nearlyEqualSplit ((P.phase2 S).b (Sum.inl γ.1)) (lanePackQ (2 ^ P.m)) γ.2 := rfl

lemma pack_pieceWidth_inr {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}) :
    P.pieceWidth S (Sum.inr e) = (P.phase2 S).b (Sum.inr e) := rfl

lemma pack_placement_arcOf {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (γ : P.Piece) :
    (canonPackPlacement P R_fn S).toDummy.arcOf ⟨γ, (0 : Fin 2)⟩ = Sum.inl γ ∧
      (canonPackPlacement P R_fn S).toDummy.arcOf ⟨γ, (1 : Fin 2)⟩ = Sum.inr (canonCdSub P S γ) :=
  ⟨rfl, rfl⟩

lemma pack_placement_sites {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (γ : P.Piece) :
    (canonPackPlacement P R_fn S).toDummy.site ⟨γ, (0 : Fin 6)⟩ = Sum.inl (P.bundleA γ.1) ∧
    (canonPackPlacement P R_fn S).toDummy.site ⟨γ, (1 : Fin 6)⟩ = Sum.inl (P.bundleB γ.1) ∧
    (canonPackPlacement P R_fn S).toDummy.site ⟨γ, (2 : Fin 6)⟩ = P.phase1Map (canonCOld P γ) ∧
    (canonPackPlacement P R_fn S).toDummy.site ⟨γ, (3 : Fin 6)⟩ =
      P.phase1Map (canonDOld P γ) ∧
    (canonPackPlacement P R_fn S).toDummy.site ⟨γ, (4 : Fin 6)⟩ = Sum.inr (Sum.inr (γ, 0)) ∧
    (canonPackPlacement P R_fn S).toDummy.site ⟨γ, (5 : Fin 6)⟩ = Sum.inr (Sum.inr (γ, 1)) :=
  ⟨rfl, rfl, canonPackSite_two P S γ, canonPackSite_three P S γ, rfl, rfl⟩

lemma pack_layoutHost_inl {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (ℓ : Bool) (h : P.NewPos) : canonLayoutHost P S ℓ (Sum.inl h) = h := rfl

lemma pack_layoutHost_inr_inl {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (ℓ : Bool) (w : G.Pos) :
    canonLayoutHost P S ℓ (Sum.inr (Sum.inl w)) = P.baseHost ℓ (Sum.inr (Sum.inl w)) := rfl

lemma pack_layoutHost_inr_inr {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (ℓ : Bool) (γ : P.Piece) (k : Fin 2) :
    canonLayoutHost P S ℓ (Sum.inr (Sum.inr (γ, k))) =
      if ℓ then (if k = 0 then canonDHost P true γ else P.bundleB γ.1)
      else (if k = 0 then P.bundleA γ.1 else canonDHost P false γ) := by
  change (if ℓ then _ else _) = _
  cases ℓ
  · simp [canonHostD_eq]
  · simp [canonHostD_eq]

lemma pack_padOutList_length {G : LaneBaseGraph} (P : LanePackSetup G) (ℓ : Bool) (p : P.NewPos) :
    (canonPackPadOutList P ℓ p).length = P.padCount ℓ := by
  simp [canonPackPadOutList]

lemma pack_padInList_length {G : LaneBaseGraph} (P : LanePackSetup G) (ℓ : Bool) (p : P.NewPos) :
    (canonPackPadInList P ℓ p).length = P.padCount ℓ := by
  simp [canonPackPadInList]

/-- `j`-th entry of `canonPackPadOutList P ℓ p` in `packPadZEquiv` index coordinates. -/
lemma pack_padOutList_getElem_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (p : P.NewPos) (j : Fin (canonPackPadOutList P ℓ p).length) :
    ((packPadZEquiv P eX ℓ).symm ((canonPackPadOutList P ℓ p)[j.val]'j.isLt).1).val =
      (((canonPackedNewBaseEquiv P eX).symm p.1).val * P.padCount ℓ + j.val) * 2 ^ P.L' +
        (finVecEquiv P.L' p.2).val := by
  rw [packPadZEquiv_symm_val]
  simp [canonPackPadOutList]

/-- `j`-th entry of `canonPackPadInList P ℓ p` in `packPadZEquiv` index coordinates. -/
lemma pack_padInList_getElem_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (p : P.NewPos) (j : Fin (canonPackPadInList P ℓ p).length) :
    ((packPadZEquiv P eX ℓ).symm ((canonPackPadInList P ℓ p)[j.val]'j.isLt).1).val =
      (((eX.symm p.1.1).val * lanePackJ (2 ^ P.m) +
          (((canonTagEquiv P.m).symm p.1.2).val ^^^ 1)) * P.padCount ℓ + j.val) * 2 ^ P.L' +
        (finVecEquiv P.L' p.2).val := by
  have hel : ((canonPackPadInList P ℓ p)[j.val]'j.isLt).1 =
      (((canonTagShift P).symm p.1, ⟨j.val, by simpa [canonPackPadInList] using j.isLt⟩), p.2) :=
    by simp [canonPackPadInList]
  refine (congrArg (fun z : P.PadZ ℓ => ((packPadZEquiv P eX ℓ).symm z).val) hel).trans ?_
  rw [packPadZEquiv_symm_val]
  dsimp only
  rw [canonTagShift_symm_eq_self, canonTagShift_newBase_idx]

/-- Source and target positions of a padding arc `z : P.PadZ ℓ` under `packNewPosEquiv`. -/
lemma pack_padArc_endpoints_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (z : P.PadZ ℓ) :
    ((packNewPosEquiv P eX).symm (z.1.1, z.2)).val =
      ((canonPackedNewBaseEquiv P eX).symm z.1.1).val * 2 ^ P.L' + (finVecEquiv P.L' z.2).val ∧
    ((packNewPosEquiv P eX).symm (canonTagShift P z.1.1, z.2)).val =
      ((eX.symm z.1.1.1).val * lanePackJ (2 ^ P.m) +
        (((canonTagEquiv P.m).symm z.1.1.2).val ^^^ 1)) * 2 ^ P.L' +
        (finVecEquiv P.L' z.2).val :=
  ⟨rfl, congrArg (· * 2 ^ P.L' + (finVecEquiv P.L' z.2).val) (canonTagShift_newBase_idx P eX z.1.1)⟩

/-- Explicit `canonPackSrc`/`Dst`/`Displ` on surviving-supply and padding base arcs. -/
lemma pack_packSrcDstDispl_inr {G : LaneBaseGraph} (P : LanePackSetup G) (ℓ : Bool)
    (z : P.NewBase × Fin (P.padCount ℓ)) :
    canonPackSrc P ℓ (Sum.inr z) = z.1 ∧
    canonPackDst P ℓ (Sum.inr z) = canonTagShift P z.1 ∧
    canonPackDispl P ℓ (Sum.inr z) = 0 :=
  ⟨rfl, rfl, rfl⟩

lemma pack_packArc_width_inr {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P R_fn S) (ℓ : Bool) (z : P.PadZ ℓ) :
    canonPackArc P R_fn hφ hc S ι ℓ (canonPackedArcEquiv P hφ hc ℓ (Sum.inr z.1, z.2)) =
      Sum.inr z ∧
    canonPackWidth P R_fn hφ hc S ι ℓ (canonPackedArcEquiv P hφ hc ℓ (Sum.inr z.1, z.2)) = 0 := by
  unfold canonPackArc canonPackWidth
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl, rfl⟩

/-- `canonPackSt7` `padZero` `outList`/`inList` formulas under `packPadZEquiv`. -/
lemma canonPack_st7_outIn_lists {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (S : LaneState G)
    (ι : CanonPackIdx P (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool) {numA6 : ℕ}
    (cA6 : Fin numA6 ≃ (canonPhase4 P (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape.Arc)
    (p : P.NewPos) :
    let S6 := canonPackS6 P Rs S ι ℓ
    let S7 := canonPackS7 P Rs S ι ℓ
    let cZ := packPadZEquiv P eX ℓ
    let cA7 : Fin _ ≃
        (canonPhase4Pad P (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape.Arc :=
      padZeroArcEquiv cA6 cZ
    (List.finRange (S7.outDeg p)).map (fun j => (cA7.symm (S7.outSlots p j).1).val) =
      ((List.finRange (S6.outDeg p)).map fun i => (cA6.symm (S6.outSlots p i).1).val) ++
      (canonPackPadOutList P ℓ p).map (fun z => numA6 + (cZ.symm z.1).val) ∧
    (List.finRange (S7.inDeg p)).map (fun j => (cA7.symm (S7.inSlots p j).1).val) =
      ((List.finRange (S6.inDeg p)).map fun i => (cA6.symm (S6.inSlots p i).1).val) ++
      (canonPackPadInList P ℓ p).map (fun z => numA6 + (cZ.symm z.1).val) := by
  dsimp only [canonPackS7]
  exact ⟨@padZero_outList_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cA6 (packPadZEquiv P eX ℓ) p,
    @padZero_inList_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cA6 (packPadZEquiv P eX ℓ) p⟩

/-- Exact length of `refineFineList` for a surviving-supply arc in `canonPackSt8`. -/
lemma canonPackSt8_fineList_inl_length {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P R_fn S) (ℓ : Bool) {numA7 numA8 : ℕ}
    (cA7 : Fin numA7 ≃ (canonPhase4Pad P R_fn S ι ℓ).shape.Arc)
    (cA8 : Fin numA8 ≃ (canonPackedGraph P hφ hc ℓ).Arc) (γ : P.Piece) (t : Fin 8)
    (he : canonLayoutHost P S ℓ ((canonPhase3 P R_fn S ι).src (canonSupArc P R_fn S ι γ t)) ≠
      canonLayoutHost P S ℓ ((canonPhase3 P R_fn S ι).dst (canonSupArc P R_fn S ι γ t))) :
    (refineFineList (sh := (canonPhase4Pad P R_fn S ι ℓ).shape)
        (canonPhase5Fine P R_fn hφ hc S ι ℓ) cA7 cA8
        (cA7.symm (canonSupPadArc P R_fn S ι ℓ γ t he))).length = lPar P.m t := by
  refine (refineFineList_symm_length (sh := (canonPhase4Pad P R_fn S ι ℓ).shape)
    (canonPhase5Fine P R_fn hφ hc S ι ℓ) cA7 cA8 _).trans ?_
  simp [canonPhase5Fine, canonSupPadArc, canonSupArc, canonExtractSup]
  rfl

/-- Exact singleton `refineFineList` for a padding arc `Sum.inr z` in `canonPackSt8`. -/
lemma canonPackSt8_fineList_inr {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P R_fn S) (ℓ : Bool) {numA7 numA8 : ℕ}
    (cA7 : Fin numA7 ≃ (canonPhase4Pad P R_fn S ι ℓ).shape.Arc)
    (cA8 : Fin numA8 ≃ (canonPackedGraph P hφ hc ℓ).Arc) (z : P.PadZ ℓ) :
    refineFineList (sh := (canonPhase4Pad P R_fn S ι ℓ).shape)
        (canonPhase5Fine P R_fn hφ hc S ι ℓ) cA7 cA8 (cA7.symm (Sum.inr z)) =
      [cA8.symm (canonPackedArcEquiv P hφ hc ℓ (Sum.inr z.1, z.2))] := by
  have hlen : (refineFineList (sh := (canonPhase4Pad P R_fn S ι ℓ).shape)
      (canonPhase5Fine P R_fn hφ hc S ι ℓ) cA7 cA8 (cA7.symm (Sum.inr z))).length = 1 :=
    refineFineList_symm_length (sh := (canonPhase4Pad P R_fn S ι ℓ).shape)
      (canonPhase5Fine P R_fn hφ hc S ι ℓ) cA7 cA8 (Sum.inr z)
  apply List.ext_getElem hlen
  intro k hk1 _
  have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq hk1 hlen)
  subst hk0
  have hg := refineFineList_symm_getElem (sh := (canonPhase4Pad P R_fn S ι ℓ).shape)
    (canonPhase5Fine P R_fn hφ hc S ι ℓ) cA7 cA8 (Sum.inr z) 0 hk1 Nat.zero_lt_one
  exact cA8.injective (hg.trans (cA8.apply_symm_apply _).symm)

/-- Public factor equality for `evalMemStmt_hBuildToLane` on `canonPackSt9`. -/
lemma canonPackSt9_hF' {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : CanonPackIdx P R_fn S) (ℓ : Bool)
    (F0 : (laneShape G S.b).Factors) :
    laneToFG (laneOfFG ((canonPackLoc P R_fn hφ hc S ι ℓ).apply F0)) =
      (canonPackD9 P R_fn hφ hc S ι ℓ).apply ((canonPackD8 P R_fn hφ hc S ι ℓ).apply
        ((canonPackD7 P R_fn S ι ℓ).apply ((canonPackD6 P R_fn S ι ℓ).apply
          ((canonPackD5 P R_fn S ι).apply ((P.packLoc4 S).apply ((canonPackD3 P S).apply
            ((canonPackD2 P S).apply ((P.packLoc1 S).apply F0)))))))) := by
  rw [laneToFG_laneOfFG]
  simp only [canonPackLoc, LocalData.apply_comp]

lemma canonPackStep_next_eq (cf : CanonCfg) (m L'' : ℕ) (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX) R_fn (packDummy b)) :
    let P := canonPackSetup cf.G hd hL cf.eX
    (canonPackStep m L'' hC₀ R_fn).next cf ⟨hd, hL⟩ b ι =
      canonPackCfg P cf.eX (canonPackSetup_phiGood cf.G hd hL cf.eX) P.roleCounts
        (canonChooseLayout P R_fn (packDummy b) ι) :=
  rfl

end PackLayoutFormulas

/-! #### §4B.3c.12: Public `canonPack` St1–St9 degree, width, `τ`, and `nBits` bounds -/

section PackBounds

private lemma cp3_length_flatMap_filterMap_le {α β : Type} (l : List α) (m : ℕ)
    (g : α → Fin m → Option β) {K : ℕ} (hK : l.length ≤ K) :
    (l.flatMap fun a => (List.finRange m).filterMap (g a)).length ≤ m * K := by
  have h1 : ∀ ls : List α, (ls.flatMap fun a => (List.finRange m).filterMap (g a)).length ≤
      m * ls.length := fun ls => by
    induction ls with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have hf : ((List.finRange m).filterMap (g a)).length ≤ m :=
        (List.length_filterMap_le (g a) (List.finRange m)).trans (by simp)
      omega
  exact (h1 l).trans (Nat.mul_le_mul_left m hK)

/-- Public degree bounds for `canonPackS0..S8`, `canonPackSites`, and `canonPack6Children`
(valid for any `ℓ : Bool`; lifts the `private` `canonPack_deg_all` of `CompressionDiagFlat`). -/
lemma canonPack_deg_bounds {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) (b : G.Arc → ℕ) {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx P (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool) :
    let m := P.m
    let S := packDummy b
    let S0 := laneCanonSlots G b
    let S1 := canonPackS1 P b
    let S2 := canonPackS2 P S
    let S3 := canonPackS3 P S
    let S4 := canonPackS4 P S
    let S5 := canonPackS5 P Rs S ι
    let S6 := canonPackS6 P Rs S ι ℓ
    let S7 := canonPackS7 P Rs S ι ℓ
    let S8 := canonPackS8 P hφ hc Rs S ι ℓ
    (∀ v, S0.outDeg v ≤ 2 ^ m) ∧ (∀ v, S0.inDeg v ≤ 2 ^ m) ∧
    (∀ p, S1.outDeg p ≤ canonPackDeg1 m) ∧ (∀ p, S1.inDeg p ≤ canonPackDeg1 m) ∧
    (∀ p, S2.outDeg p ≤ canonPackDeg2 m) ∧ (∀ p, S2.inDeg p ≤ canonPackDeg2 m) ∧
    (∀ p, S3.outDeg p ≤ canonPackDeg3 m) ∧ (∀ p, S3.inDeg p ≤ canonPackDeg3 m) ∧
    (∀ p, S4.outDeg p ≤ canonPackDeg4 m) ∧ (∀ p, S4.inDeg p ≤ canonPackDeg4 m) ∧
    (∀ p, (canonPackSites P S S4 p).length ≤ canonPackSitesBound m) ∧
    (∀ p, S5.outDeg p ≤ canonPackDeg5 m) ∧ (∀ p, S5.inDeg p ≤ canonPackDeg5 m) ∧
    (∀ p, (canonPack6Children P S ℓ p).length ≤ canonPackF6 m) ∧
    (∀ p, S6.outDeg p ≤ canonPackDeg6 m) ∧ (∀ p, S6.inDeg p ≤ canonPackDeg6 m) ∧
    (∀ p, S7.outDeg p ≤ canonPackDeg7 m) ∧ (∀ p, S7.inDeg p ≤ canonPackDeg7 m) ∧
    (∀ p, S8.outDeg p ≤ canonPackDeg8 m) ∧ (∀ p, S8.inDeg p ≤ canonPackDeg8 m) := by
  let m := P.m
  let S := packDummy b
  let Rz := fun a => (Rs a).toOuterWireRealization
  let S0 := laneCanonSlots G b
  let S1 := canonPackS1 P b
  let S2 := canonPackS2 P S
  let S3 := canonPackS3 P S
  let S4 := canonPackS4 P S
  let S5 := canonPackS5 P Rs S ι
  let S6 := canonPackS6 P Rs S ι ℓ
  let S7 := canonPackS7 P Rs S ι ℓ
  let S8 := canonPackS8 P hφ hc Rs S ι ℓ
  have hd0_out : ∀ v, S0.outDeg v ≤ 2 ^ m := fun _ => P.hd.le
  have hd0_in : ∀ v, S0.inDeg v ≤ 2 ^ m := fun _ => P.hd.le
  have hd1_out : ∀ p, S1.outDeg p ≤ canonPackDeg1 m := fun p =>
    (S0.merge_outDeg_le P.phase1Map (canonPack1Children P) _ _ p).trans
      ((Finset.sum_le_sum fun _ _ => hd0_out _).trans (by
        simpa [canonPackDeg1] using Nat.mul_le_mul_right (2 ^ m)
          (canonPack1Children_length_le P p)))
  have hd1_in : ∀ p, S1.inDeg p ≤ canonPackDeg1 m := fun p =>
    (S0.merge_inDeg_le P.phase1Map (canonPack1Children P) _ _ p).trans
      ((Finset.sum_le_sum fun _ _ => hd0_in _).trans (by
        simpa [canonPackDeg1] using Nat.mul_le_mul_right (2 ^ m)
          (canonPack1Children_length_le P p)))
  have hd2_out : ∀ p, S2.outDeg p ≤ canonPackDeg2 m := fun p =>
    S1.coarsen_outDeg_le _ _ _ _ _ _ _ _ _ (fun u =>
      (canonPhase2OutList_length_le P S S1 u).trans (P.hd ▸ Nat.add_le_add_left (hd1_out u) _)) p
  have hd2_in : ∀ p, S2.inDeg p ≤ canonPackDeg2 m := fun p =>
    S1.coarsen_inDeg_le _ _ _ _ _ _ _ _ _ (fun u =>
      (canonPhase2InList_length_le P S S1 u).trans (P.hd ▸ Nat.add_le_add_left (hd1_in u) _)) p
  have hd3_out : ∀ p, S3.outDeg p ≤ canonPackDeg3 m := fun p =>
    S2.refine_outDeg_le (P.pieceGroup S) (P.pieceWidth S) (canonPhase3Fine P S)
      (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S) hd2_out
      (canonPhase3Fine_length_le P S) p
  have hd3_in : ∀ p, S3.inDeg p ≤ canonPackDeg3 m := fun p =>
    S2.refine_inDeg_le (P.pieceGroup S) (P.pieceWidth S) (canonPhase3Fine P S)
      (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S) hd2_in
      (canonPhase3Fine_length_le P S) p
  have hd4_out : ∀ p, S4.outDeg p ≤ canonPackDeg4 m := fun p =>
    (@flip_outDeg_le _ S3 (P.cdRev S) (P.decCdRev S) p).trans
      (Nat.add_le_add (hd3_out p) (hd3_in p))
  have hd4_in : ∀ p, S4.inDeg p ≤ canonPackDeg4 m := fun p =>
    (@flip_inDeg_le _ S3 (P.cdRev S) (P.decCdRev S) p).trans
      (Nat.add_le_add (hd3_in p) (hd3_out p))
  have hSit : ∀ p, (canonPackSites P S S4 p).length ≤ canonPackSitesBound m := fun p => by
    simpa [canonPackSitesBound, P.hd] using canonPackSites_length_le P S S4 hd4_in p
  have hd5_out : ∀ p, S5.outDeg p ≤ canonPackDeg5 m := fun p =>
    (S4.subst_outDeg_le (canonPackPlacement P Rz S).toDummy _ _ _ _ _ _ _ p).trans
      (Nat.add_le_add (hd4_out p)
        (cp3_length_flatMap_filterMap_le (canonPackSites P S S4 p) 8 _ (hSit p)))
  have hd5_in : ∀ p, S5.inDeg p ≤ canonPackDeg5 m := fun p =>
    (S4.subst_inDeg_le (canonPackPlacement P Rz S).toDummy _ _ _ _ _ _ _ p).trans
      (Nat.add_le_add (hd4_in p)
        (cp3_length_flatMap_filterMap_le (canonPackSites P S S4 p) 8 _ (hSit p)))
  have hch6 : ∀ p, (canonPack6Children P S ℓ p).length ≤ canonPackF6 m :=
    canonPack6Children_length_le P hc S ℓ
  have hd6_out : ∀ p, S6.outDeg p ≤ canonPackDeg6 m := fun p =>
    (S5.merge_outDeg_le (canonLayoutHost P S ℓ) (canonPack6Children P S ℓ) _ _ p).trans
      ((Finset.sum_le_sum fun _ _ => hd5_out _).trans
        (by simpa [canonPackDeg6] using Nat.mul_le_mul_right (canonPackDeg5 m) (hch6 p)))
  have hd6_in : ∀ p, S6.inDeg p ≤ canonPackDeg6 m := fun p =>
    (S5.merge_inDeg_le (canonLayoutHost P S ℓ) (canonPack6Children P S ℓ) _ _ p).trans
      ((Finset.sum_le_sum fun _ _ => hd5_in _).trans
        (by simpa [canonPackDeg6] using Nat.mul_le_mul_right (canonPackDeg5 m) (hch6 p)))
  have hd7_out : ∀ p, S7.outDeg p ≤ canonPackDeg7 m := fun p =>
    Nat.add_le_add (hd6_out p) (canonPackPadOutList_length_le P ℓ p)
  have hd7_in : ∀ p, S7.inDeg p ≤ canonPackDeg7 m := fun p =>
    Nat.add_le_add (hd6_in p) (canonPackPadInList_length_le P ℓ p)
  have hd8_out : ∀ p, S8.outDeg p ≤ canonPackDeg8 m := fun p =>
    S7.refine_outDeg_le (canonPackArc P Rz hφ hc S ι ℓ) (canonPackWidth P Rz hφ hc S ι ℓ)
      (canonPhase5Fine P Rz hφ hc S ι ℓ) (canonPhase5Fine_nodup P Rz hφ hc S ι ℓ)
      (canonPhase5Fine_mem P Rz hφ hc S ι ℓ) hd7_out
      (canonPhase5Fine_length_le P Rz hφ hc S ι ℓ) p
  have hd8_in : ∀ p, S8.inDeg p ≤ canonPackDeg8 m := fun p =>
    S7.refine_inDeg_le (canonPackArc P Rz hφ hc S ι ℓ) (canonPackWidth P Rz hφ hc S ι ℓ)
      (canonPhase5Fine P Rz hφ hc S ι ℓ) (canonPhase5Fine_nodup P Rz hφ hc S ι ℓ)
      (canonPhase5Fine_mem P Rz hφ hc S ι ℓ) hd7_in
      (canonPhase5Fine_length_le P Rz hφ hc S ι ℓ) p
  exact ⟨hd0_out, hd0_in, hd1_out, hd1_in, hd2_out, hd2_in, hd3_out, hd3_in, hd4_out, hd4_in,
    hSit, hd5_out, hd5_in, hch6, hd6_out, hd6_in, hd7_out, hd7_in, hd8_out, hd8_in⟩

/-- Public width bounds for all 9 phases of `canonPack` (valid for any `ℓ : Bool`; lifts the
`private` `canonPack_hb_all` of `CompressionDiagFlat`). -/
lemma canonPack_width_bounds {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) (b : G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (ι : CanonPackIdx P R_fn (packDummy b)) (ℓ : Bool) :
    let m := P.m
    let S := packDummy b
    let W := maxWidth b
    let Wsup := packWidthConst C₀ * (W + 1)
    (∀ e, (laneShape G b).b e ≤ W) ∧
    (∀ e, (P.phase1 S).shape.b e ≤ W) ∧
    (∀ e, (P.phase2 S).shape.b e ≤ lanePackBigK (2 ^ m) * W) ∧
    (∀ e, (P.phase3a S).shape.b e ≤ 2 * W + 1) ∧
    (∀ e, (P.phase3b S).shape.b e ≤ 2 * W + 1) ∧
    (∀ e, (canonPhase3 P R_fn S ι).shape.b e ≤ Wsup) ∧
    (∀ e, (canonPhase4 P R_fn S ι ℓ).shape.b e ≤ Wsup) ∧
    (∀ e, (canonPhase4Pad P R_fn S ι ℓ).shape.b e ≤ Wsup) ∧
    (∀ e, (canonPhase5 P R_fn hφ hc S ι ℓ).shape.b e ≤ Wsup) := by
  let S := packDummy b
  let W := maxWidth b
  have hW : ∀ f, S.b f ≤ W := (maxWidth_le_iff b _).1 le_rfl
  have hk : 1 ≤ lanePackBigK (2 ^ P.m) := by
    rw [lanePackBigK_eq]; have : 1 ≤ 2 ^ P.m := Nat.one_le_two_pow; nlinarith
  have hb2 : ∀ e, (P.phase2 S).shape.b e ≤ lanePackBigK (2 ^ P.m) * W := fun e => by
    rcases e with β | e'
    · exact P.bundle_width_le S hW β
    · change (P.phase2 S).b (Sum.inr e') ≤ lanePackBigK (2 ^ P.m) * W
      rw [P.phase2_b_inr S e']
      exact (hW e'.1.1).trans (Nat.le_mul_of_pos_left W hk)
  have hb3 : ∀ e, (P.phase3a S).shape.b e ≤ 2 * W + 1 := fun e => by
    rcases e with ⟨β, q⟩ | e'
    · exact P.pieceDem_zero_le S hW (β, q)
    · change P.pieceWidth S (Sum.inr e') ≤ 2 * W + 1
      rw [LanePackSetup.pieceWidth, P.phase2_b_inr]
      exact (hW _).trans (by omega)
  have hb5 : ∀ e, (canonPhase3 P R_fn S ι).shape.b e ≤ packWidthConst C₀ * (W + 1) := fun e => by
    rcases e with nd | ⟨γ, t⟩
    · exact (canonIsEmpty_nonDem P R_fn S).elim nd
    · exact canonSupply_width_le P R_fn hC₀ S hW ι γ t
  exact ⟨hW, fun e => hW e.1, hb2, hb3, hb3, hb5, fun e => hb5 e.1,
    fun e => Sum.casesOn e (fun e0 => hb5 e0.1) (fun _ => Nat.zero_le _),
    canonPackedLaneAt_width_le P R_fn hC₀ hφ hc S hW ι ℓ⟩

/-- Demand-width bound `haLe` for `evalMemStmt_hBuildSubst` on `canonPackSt5`. -/
lemma canonPack_pieceDem_le {G : LaneBaseGraph} (P : LanePackSetup G) (b : G.Arc → ℕ)
    (γ : P.Piece) (i : Fin 2) :
    canonPieceDem P (packDummy b) γ i ≤ 2 * maxWidth b + 1 := by
  let S := packDummy b
  have hW : ∀ f, S.b f ≤ maxWidth b := (maxWidth_le_iff b _).1 le_rfl
  fin_cases i
  · exact P.pieceDem_zero_le S hW γ
  · change P.pieceWidth S (Sum.inr (canonCdSub P S γ)) ≤ 2 * maxWidth b + 1
    rw [LanePackSetup.pieceWidth, P.phase2_b_inr]
    exact (hW _).trans (by omega)

/-- `nBits` and `τ` bounds for `canonPack` St1–St9 (discharging `hNB_w` / `hNTau_w`). -/
lemma canonPack_nBits_tau_bounds {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood)
    (hc : P.RoleCounts) (b : G.Arc → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx P (fun a => (Rs a).toOuterWireRealization) (packDummy b)) (ℓ : Bool)
    (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :
    let m := P.m
    let S := packDummy b
    let Rz := fun a => (Rs a).toOuterWireRealization
    let W := maxWidth b
    let Wsup := packWidthConst C₀ * (W + 1)
    (∀ p, (canonPackS1 P b).nBits p +
        (canonPackSt1 P b lib libEq hLibOK).τ p ≤
      2 * canonPackDeg1 m * W + lanePackBigK (2 ^ m) * 2 ^ m * W) ∧
    (∀ p, (canonPackS2 P S).nBits p ≤ 2 * canonPackDeg2 m * (lanePackBigK (2 ^ m) * W)) ∧
    (∀ p, (canonPackS3 P S).nBits p ≤ 2 * canonPackDeg3 m * (2 * W + 1)) ∧
    (∀ p, (canonPackS4 P S).nBits p ≤ 2 * canonPackDeg3 m * (2 * W + 1)) ∧
    (∀ p, (canonPackS5 P Rs S ι).nBits p ≤ 2 * canonPackDeg5 m * Wsup) ∧
    (∀ p, (canonPackS6 P Rs S ι ℓ).nBits p +
        (canonPackSt6 P Rs S ι ℓ lib libEq hLibOK).τ p ≤
      2 * canonPackDeg6 m * Wsup + canonPackF6 m * canonPackDeg5 m * Wsup) ∧
    (∀ p, (canonPackS7 P Rs S ι ℓ).nBits p ≤ 2 * canonPackDeg6 m * Wsup) ∧
    (∀ p, (canonPackS8 P hφ hc Rs S ι ℓ).nBits p ≤ 2 * canonPackDeg6 m * Wsup) ∧
    (∀ p, (laneCanonSlots (canonPackedGraph P hφ hc ℓ)
        (canonPackWidth P Rz hφ hc S ι ℓ)).nBits p ≤ 2 * canonPackDeg6 m * Wsup) := by
  have hd := canonPack_deg_bounds P hφ hc b Rs ι ℓ
  have hw := canonPack_width_bounds P hφ hc b hC₀ (fun a => (Rs a).toOuterWireRealization) ι ℓ
  have hb1 := flatStepBound_merge (laneCanonSlots G b) P.phase1Map (canonPack1Children P)
    (canonPack1Children_nodup P) (canonPack1Children_mem P) lib libEq hLibOK
    (canonPack1Children_length_le P) hd.1 hd.2.1 hw.1
  have hb6 := flatStepBound_merge (canonPackS5 P Rs (packDummy b) ι)
    (canonLayoutHost P (packDummy b) ℓ) (canonPack6Children P (packDummy b) ℓ)
    (canonPack6Children_nodup P (packDummy b) ℓ) (canonPack6Children_mem P (packDummy b) ℓ)
    lib libEq hLibOK hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hd.2.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.1
  have hn1 : ∀ p, (canonPackS1 P b).nBits p ≤ 2 * canonPackDeg1 P.m * maxWidth b :=
    (canonPackS1 P b).nBits_le_of hd.2.2.1 hd.2.2.2.1 hw.2.1
  have hn3 : ∀ p, (canonPackS3 P (packDummy b)).nBits p ≤
      2 * canonPackDeg3 P.m * (2 * maxWidth b + 1) :=
    (canonPackS3 P (packDummy b)).nBits_le_of hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hw.2.2.2.1
  have hn6 : ∀ p, (canonPackS6 P Rs (packDummy b) ι ℓ).nBits p ≤
      2 * canonPackDeg6 P.m * (packWidthConst C₀ * (maxWidth b + 1)) :=
    (canonPackS6 P Rs (packDummy b) ι ℓ).nBits_le_of hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.1
  refine ⟨fun p => Nat.add_le_add (hn1 p) (le_trans (Nat.le_add_right _ _) (hb1.hid_le p)),
    (canonPackS2 P (packDummy b)).nBits_le_of hd.2.2.2.2.1 hd.2.2.2.2.2.1 hw.2.2.1,
    hn3,
    fun p => (@flip_nBits_eq _ (canonPackS3 P (packDummy b))
      (P.cdRev (packDummy b)) (P.decCdRev (packDummy b)) p).trans_le (hn3 p),
    (canonPackS5 P Rs (packDummy b) ι).nBits_le_of hd.2.2.2.2.2.2.2.2.2.2.2.1
      hd.2.2.2.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.1,
    fun p => Nat.add_le_add (hn6 p) (le_trans (Nat.le_add_right _ _) (hb6.hid_le p)),
    fun p => (canonPackS7_nBits_eq P Rs (packDummy b) ι ℓ p).trans_le (hn6 p),
    fun p => (canonPackS8_nBits_eq P hφ hc Rs (packDummy b) ι ℓ p).trans_le
      ((canonPackS7_nBits_eq P Rs (packDummy b) ι ℓ p).trans_le (hn6 p)),
    fun p => (canonPackSt9_nBits_eq P hφ hc Rs (packDummy b) ι ℓ p).trans_le
      ((canonPackS8_nBits_eq P hφ hc Rs (packDummy b) ι ℓ p).trans_le
        ((canonPackS7_nBits_eq P Rs (packDummy b) ι ℓ p).trans_le (hn6 p)))⟩

end PackBounds

/-! #### §4B.3c.13: `canonRest` St1–St5 pure facts, bounds, and `idxEquiv` ref-table lemmas -/

section RestPureFacts

private lemma cp3_equivFinOfCardEq_val_eq {α : Type} [Fintype α] {a b : ℕ}
    (ha : Fintype.card α = a) (hb : Fintype.card α = b) (u : α) :
    (Fintype.equivFinOfCardEq ha u).val = (Fintype.equivFinOfCardEq hb u).val := by
  cases ha.symm.trans hb
  rfl

/-- `R.idxEquiv` is independent of `R.G` (depends only on `R.n`) and agrees in `.val` with
`refRestData.idxEquiv`. -/
lemma restData_idxEquiv_val_eq_ref (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (u : Fin n → ZMod 2) :
    ((restData n L' hn Dg cf.G ⟨hd, hL⟩).idxEquiv u).val =
      ((refRestData n hn Dg).idxEquiv u).val :=
  cp3_equivFinOfCardEq_val_eq _ _ u

/-- Inverse `R.idxEquiv.symm` equals `(refRestData n hn Dg).idxEquiv.symm` on the same index. -/
lemma restData_idxEquiv_symm_eq_ref (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (i : Fin (2 ^ n)) :
    (restData n L' hn Dg cf.G ⟨hd, hL⟩).idxEquiv.symm ((finCastEquiv hd).symm i) =
      (refRestData n hn Dg).idxEquiv.symm i := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  have h1 := restData_idxEquiv_val_eq_ref cf n L' hn Dg hd hL
    (R.idxEquiv.symm ((finCastEquiv hd).symm i))
  have h2 : (R.idxEquiv (R.idxEquiv.symm ((finCastEquiv hd).symm i))).val = i.val :=
    congrArg Fin.val (R.idxEquiv.apply_symm_apply _)
  apply (refRestData n hn Dg).idxEquiv.injective
  exact (Fin.ext (h1.symm.trans h2)).trans ((refRestData n hn Dg).idxEquiv.apply_symm_apply i).symm

/-- Public lift of `canonRest_supWd_le_of_R`. -/
lemma restData_supWd_le (R : RestorationData) (n : ℕ) (hd : R.G.d = 2 ^ n)
    (b : R.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (RzR : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (ι : R.TieIdx (RestorationData.zeroSt R b) RzR)
    (γ : R.TieGrp) (e : (deg4_matrix_net R.Dg R.d_pos).E) :
    (ι γ).1.1 + (ι γ).1.2 e ≤ restWidthConst n H' C₀ * (maxWidth b + 1) := by
  have h1 := R.supWd_sq_le (RestorationData.zeroSt R b) RzR ι γ e
  have h2 := mul_le_mul_of_nonneg_left
    (R.sum_tieWd_sq_le (RestorationData.zeroSt R b)
      (fun f => Finset.le_sup (Finset.mem_univ f)) γ) hH'
  have hRd : (R.G.d : ℝ) = (2 : ℝ) ^ n := by rw [hd]; push_cast; ring
  rw [hRd] at h2
  have hX : 0 ≤ H' * ((2 : ℝ) ^ n) ^ 2 + C₀ := by positivity
  have h3 : H' * (((2 : ℝ) ^ n) ^ 2 * (maxWidth b : ℝ) ^ 2) + C₀ ≤
      (H' * ((2 : ℝ) ^ n) ^ 2 + C₀) * ((maxWidth b : ℝ) + 1) ^ 2 := by
    have hHD : 0 ≤ H' * ((2 : ℝ) ^ n) ^ 2 := mul_nonneg hH' (sq_nonneg _)
    nlinarith [Nat.cast_nonneg (α := ℝ) (maxWidth b), sq_nonneg (maxWidth b : ℝ)]
  have hv := RestorationData.le_ceil_sqrt_mul (v := (ι γ).1.1 + (ι γ).1.2 e)
    (W := maxWidth b) hX (h1.trans ((add_le_add h2 le_rfl).trans h3))
  exact hv.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-- Demand-width bound `haLe` for `evalMemStmt_hBuildSubst` on `canonRestSt2`. -/
lemma canonRest_tieWd_le (R : RestorationData) (b : R.G.Arc → ℕ) (γ : R.TieGrp)
    (ih : (deg4_matrix_net R.Dg R.d_pos).I) :
    R.tieWd (RestorationData.zeroSt R b) γ ih.1 ih.2 ≤ maxWidth b := by
  rcases γ with ⟨c, x, g⟩
  cases c <;> exact Finset.le_sup (f := b) (Finset.mem_univ _)

/-- Public lift of `canonRest_hb_all` (width bounds for `canonRest` St1–St4). -/
lemma canonRest_width_bounds (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz') :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    let W := restWidthConst n H' C₀
    (∀ e, (R.tieShape b).b e ≤ 2 ^ n * maxWidth b) ∧
    (∀ e, (R.shSubst b Rz' ι).b e ≤ W * (maxWidth b + 1)) ∧
    (∀ e, (R.shMerge b Rz' ι).b e ≤ W * (maxWidth b + 1)) ∧
    (∀ e, (canonRestPadShapeOf cf n L' hn Dg hd hL b Rz' ι).b e ≤ W * (maxWidth b + 1)) := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  have h2n : 2 ^ n ≤ restWidthConst n H' C₀ := Nat.le_add_right _ _
  have hb1 : ∀ e, (R.tieShape b).b e ≤ 2 ^ n * maxWidth b := fun e => hd ▸ tieShape_b_le R b e
  have hb2 : ∀ e, (R.shSubst b Rz' ι).b e ≤ restWidthConst n H' C₀ * (maxWidth b + 1) := by
    rintro (⟨e0, _⟩ | ⟨γ, e0⟩)
    · exact (hb1 e0).trans (Nat.mul_le_mul h2n (Nat.le_succ _))
    · exact restData_supWd_le R n hd b hH' hC₀ Rz' ι γ e0
  exact ⟨hb1, hb2, fun e => hb2 e.1,
    fun e => Sum.casesOn e (fun e0 => hb2 e0.1) (fun _ => Nat.zero_le _)⟩

/-- Public lift of `canonRest_deg_all` (degree bounds for `canonRest` St1–St4). -/
lemma canonRest_deg_bounds (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz') :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    let S1 := canonTieSlots R b
    let S2 := canonRestS2 R b Rz' ι
    let S3 := canonRestS3 R b Rz' ι
    let S4 := canonRestS4 cf n L' hn Dg hd hL b Rz' ι
    (∀ p, S1.outDeg p ≤ 1 + 2 * 2 ^ n) ∧ (∀ p, S1.inDeg p ≤ 1 + 2 * 2 ^ n) ∧
    (∀ p, S2.outDeg p ≤ 1 + 10 * 2 ^ n) ∧ (∀ p, S2.inDeg p ≤ 1 + 10 * 2 ^ n) ∧
    (∀ p, S3.outDeg p ≤ 1 + 10 * 2 ^ n) ∧ (∀ p, S3.inDeg p ≤ 1 + 10 * 2 ^ n) ∧
    (∀ p, S4.outDeg p ≤ 1 + 73 * 2 ^ n) ∧ (∀ p, S4.inDeg p ≤ 1 + 73 * 2 ^ n) := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let S1 := canonTieSlots R b
  let S2 := canonRestS2 R b Rz' ι
  let S3 := canonRestS3 R b Rz' ι
  have hRd : R.G.d = 2 ^ n := hd
  have hd1 : ∀ p, S1.outDeg p ≤ 1 + 2 * 2 ^ n := fun _ => by change 1 + 2 * R.G.d ≤ _; rw [hRd]
  have hd1_i : ∀ p, S1.inDeg p ≤ 1 + 2 * 2 ^ n := fun _ => by change 1 + 2 * R.G.d ≤ _; rw [hRd]
  have hd2_o : ∀ p, S2.outDeg p ≤ 1 + 10 * 2 ^ n := fun p => by
    refine (S1.subst_outDeg_le _ _ _ _ _ _ _ _ p).trans ?_
    have ho := hd1 p
    have hs := (canonRestSupOut_length_le R b Rz' p).trans (by rw [hRd])
    change S1.outDeg p + (canonRestSupOut R b Rz' p).length ≤ _
    omega
  have hd2_i : ∀ p, S2.inDeg p ≤ 1 + 10 * 2 ^ n := fun p => by
    refine (S1.subst_inDeg_le _ _ _ _ _ _ _ _ p).trans ?_
    have hi := hd1_i p
    have hs := (canonRestSupIn_length_le R b Rz' p).trans (by rw [hRd])
    change S1.inDeg p + (canonRestSupIn R b Rz' p).length ≤ _
    omega
  have hd3_o : ∀ p, S3.outDeg p ≤ 1 + 10 * 2 ^ n := fun p => by
    refine (S2.merge_outDeg_le id (canonRestCh3 R) _ _ p).trans (le_trans ?_ (hd2_o p))
    change (∑ _ : Fin 1, S2.outDeg p) ≤ S2.outDeg p; simp
  have hd3_i : ∀ p, S3.inDeg p ≤ 1 + 10 * 2 ^ n := fun p => by
    refine (S2.merge_inDeg_le id (canonRestCh3 R) _ _ p).trans (le_trans ?_ (hd2_i p))
    change (∑ _ : Fin 1, S2.inDeg p) ≤ S2.inDeg p; simp
  exact ⟨hd1, hd1_i, hd2_o, hd2_i, hd3_o, hd3_i,
    fun p => by
      have ho := hd3_o p
      have hp := canonRestPadOutList_length_le cf n L' hn Dg hd hL p
      change S3.outDeg p + (canonRestPadOutList cf n L' hn Dg hd hL p).length ≤ _; omega,
    fun p => by
      have hi := hd3_i p
      have hp := canonRestPadInList_length_le cf n L' hn Dg hd hL p
      change S3.inDeg p + (canonRestPadInList cf n L' hn Dg hd hL p).length ≤ _; omega⟩

/-- Exact degree `64` of `canonRestS4` at every position (via `canonRestSt5` `toLane`). -/
lemma canonRestS4_deg_eq (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    (p : (restData n L' hn Dg cf.G ⟨hd, hL⟩).NPos) :
    (canonRestS4 cf n L' hn Dg hd hL b Rz' ι).outDeg p = 64 ∧
      (canonRestS4 cf n L' hn Dg hd hL b Rz' ι).inDeg p = 64 := by
  let eP := canonRestPosEquiv cf n L' hn Dg hd hL
  have hp : eP.symm (eP p) = p := eP.symm_apply_apply p
  refine ⟨?_, ?_⟩
  · have h := toLane_outDeg_eq_old (canonRestS4 cf n L' hn Dg hd hL b Rz' ι)
      (canonNewGraph cf n L' hn Dg hd hL) eP (canonRestArcEquivOf cf n L' hn Dg hd hL b Rz' ι)
      (canonRestArcEquivOf_src cf n L' hn Dg hd hL b Rz' ι) (eP p)
    exact (congrArg (canonRestS4 cf n L' hn Dg hd hL b Rz' ι).outDeg hp.symm).trans h
  · have h := toLane_inDeg_eq_old (canonRestS4 cf n L' hn Dg hd hL b Rz' ι)
      (canonNewGraph cf n L' hn Dg hd hL) eP (canonRestArcEquivOf cf n L' hn Dg hd hL b Rz' ι)
      (canonRestArcEquivOf_dst cf n L' hn Dg hd hL b Rz' ι) (eP p)
    exact (congrArg (canonRestS4 cf n L' hn Dg hd hL b Rz' ι).inDeg hp.symm).trans h

lemma canonRestS4_nBits_eq (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    (p : (restData n L' hn Dg cf.G ⟨hd, hL⟩).NPos) :
    (canonRestS4 cf n L' hn Dg hd hL b Rz' ι).nBits p =
      (canonRestS3 (restData n L' hn Dg cf.G ⟨hd, hL⟩) b Rz' ι).nBits p := by
  dsimp only [canonRestS4]
  exact @padZero_nBits_eq ((restData n L' hn Dg cf.G ⟨hd, hL⟩).shMerge b Rz' ι)
    _ _ _ _ _ _ _ _ _ _ _ _ p

/-- `nBits` and `τ` bounds for `canonRest` St2–St5 (discharging `hNB_w` / `hNTau_w`). -/
lemma canonRest_nBits_tau_bounds (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    let W := restWidthConst n H' C₀ * (maxWidth b + 1)
    let D := 1 + 10 * 2 ^ n
    (∀ p, (canonRestS2 R b Rz' ι).nBits p ≤ 2 * D * W) ∧
    (∀ p, (canonRestS3 R b Rz' ι).nBits p +
        (canonRestSt3 R b Rz' ι lib libEq hLibOK).τ p ≤ 3 * D * W) ∧
    (∀ p, (canonRestS4 cf n L' hn Dg hd hL b Rz' ι).nBits p ≤ 2 * D * W) ∧
    (∀ w, (laneCanonSlots (canonNewGraph cf n L' hn Dg hd hL)
        (canonRestoredBOf cf n L' hn Dg hd hL b Rz' ι)).nBits w ≤ 2 * D * W) := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let W := restWidthConst n H' C₀ * (maxWidth b + 1)
  let D := 1 + 10 * 2 ^ n
  have hdg := canonRest_deg_bounds cf n L' hn Dg hd hL b Rz' ι
  have hwd := canonRest_width_bounds cf n L' hn Dg hd hL b hH' hC₀ Rz' ι
  have hb3 := flatStepBound_merge (canonRestS2 R b Rz' ι) id (canonRestCh3 R)
    (fun _ => List.nodup_singleton _) (fun _ ⟨v, hv⟩ => List.mem_singleton.mpr (Subtype.ext hv))
    lib libEq hLibOK (Fst := 1) (fun _ => le_rfl) hdg.2.2.1 hdg.2.2.2.1 hwd.2.1
  have hn3 : ∀ p, (canonRestS3 R b Rz' ι).nBits p ≤ 2 * D * W :=
    (canonRestS3 R b Rz' ι).nBits_le_of hdg.2.2.2.2.1 hdg.2.2.2.2.2.1 hwd.2.2.1
  refine ⟨(canonRestS2 R b Rz' ι).nBits_le_of hdg.2.2.1 hdg.2.2.2.1 hwd.2.1,
    fun p => (Nat.add_le_add (hn3 p)
      ((Nat.le_add_right _ _).trans (hb3.hid_le p))).trans_eq (by ring),
    fun p => (canonRestS4_nBits_eq cf n L' hn Dg hd hL b Rz' ι p).trans_le (hn3 p),
    fun w => ?_⟩
  have htl := toLane_nBits_eq (canonRestS4 cf n L' hn Dg hd hL b Rz' ι)
    (canonNewGraph cf n L' hn Dg hd hL) (canonRestPosEquiv cf n L' hn Dg hd hL)
    (canonRestArcEquivOf cf n L' hn Dg hd hL b Rz' ι)
    (canonRestArcEquivOf_src cf n L' hn Dg hd hL b Rz' ι)
    (canonRestArcEquivOf_dst cf n L' hn Dg hd hL b Rz' ι) w
  exact htl.trans_le ((canonRestS4_nBits_eq cf n L' hn Dg hd hL b Rz' ι _).trans_le (hn3 _))

/-- `canonRestSt2` demand-arc index formula under `restTArcEquiv`. -/
lemma canonRest_tieArc_val (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X)
    (c : Bool) (x : R.G.X) (g : R.Lane') (i h : Fin R.G.d) :
    ((restTArcEquiv R eX).symm (Sum.inr ((c, (x, g)), (i, h)))).val =
      nX * R.G.d * 2 ^ R.L' +
        ((((eX.symm x).val * 2 ^ R.L' + (finVecEquiv R.L' g).val) * 2 +
            (if c then 1 else 0)) * (R.G.d * R.G.d) + (i.val * R.G.d + h.val)) := by
  refine (padZeroArcEquiv_symm_inr (restNPosEquiv R eX) _ ((c, (x, g)), (i, h))).trans ?_
  cases c <;> rfl

/-- `canonRestSt2` `restTieGrpEquiv'` index formula. -/
lemma canonRest_tieGrp_val (R : RestorationData) {nX : ℕ} (eX : Fin nX ≃ R.G.X)
    (c : Bool) (x : R.G.X) (g : R.Lane') :
    ((restTieGrpEquiv' R eX).symm (c, (x, g))).val =
      ((eX.symm x).val * 2 ^ R.L' + (finVecEquiv R.L' g).val) * 2 + (if c then 1 else 0) := by
  cases c <;> rfl

/-- `canonRestSt2` `sites` list in `(γIdx, v₀)` coordinates under `restTieGrpEquiv'`. -/
lemma canonRest_sites_map_eq (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ R.G.X) (p : R.NPos) :
    let grp := (eX.symm p.1.1).val * 2 ^ R.L' + (finVecEquiv R.L' p.2).val
    (canonRestSites R b Rz p).map (fun s =>
        (((restTieGrpEquiv' R eX).symm s.1.1).val, s.1.2.val)) =
      [(grp * 2, p.1.2.val), (grp * 2 + 1, p.1.2.val)] :=
  rfl

/-- `canonRestSt2` `demU` list in `(γIdx, i₀, h₀)` coordinates under `restTieGrpEquiv'`. -/
lemma canonRest_demU_map_eq (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ R.G.X) (p : R.NPos) :
    let grp := (eX.symm p.1.1).val * 2 ^ R.L' + (finVecEquiv R.L' p.2).val
    (canonRestDemU R b Rz p).map (fun d =>
        (((restTieGrpEquiv' R eX).symm d.1.1).val, d.1.2.1.val, d.1.2.2.val)) =
      ((List.finRange R.G.d).map fun h => (grp * 2, p.1.2.val, h.val)) ++
      ((List.finRange R.G.d).map fun h => (grp * 2 + 1, p.1.2.val, h.val)) := by
  simp [canonRestDemU, restTieGrpEquiv', pureFinProdEquiv, restGrpEquiv, fin2BoolEquiv,
    canonFinMulEquiv, Function.comp_def]

/-- `canonRestSt2` `demW` list in `(γIdx, i₀, h₀)` coordinates under `restTieGrpEquiv'`. -/
lemma canonRest_demW_map_eq (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ R.G.X) (p : R.NPos) :
    let grp := (eX.symm p.1.1).val * 2 ^ R.L' + (finVecEquiv R.L' p.2).val
    (canonRestDemW R b Rz p).map (fun d =>
        (((restTieGrpEquiv' R eX).symm d.1.1).val, d.1.2.1.val, d.1.2.2.val)) =
      ((List.finRange R.G.d).map fun i => (grp * 2, i.val, p.1.2.val)) ++
      ((List.finRange R.G.d).map fun i => (grp * 2 + 1, i.val, p.1.2.val)) := by
  simp [canonRestDemW, restTieGrpEquiv', pureFinProdEquiv, restGrpEquiv, fin2BoolEquiv,
    canonFinMulEquiv, Function.comp_def]

/-- `canonRestSt2` `supOut` list in `(γIdx, u, v, r)` coordinates under `restTieGrpEquiv'`. -/
lemma canonRest_supOut_map_eq (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ R.G.X) (p : R.NPos) :
    let grp := (eX.symm p.1.1).val * 2 ^ R.L' + (finVecEquiv R.L' p.2).val
    let half : ℕ → List (ℕ × ℕ × ℕ × ℕ) := fun cOff => (List.finRange R.G.d).flatMap fun v =>
      (List.finRange 4).filterMap fun (r : Fin 4) =>
        if r.val < R.Dg.adjCount p.1.2 v then some (cOff, p.1.2.val, v.val, r.val) else none
    (canonRestSupOut R b Rz p).map (fun e =>
        (((restTieGrpEquiv' R eX).symm e.1.1).val, e.1.2.1.1.val, e.1.2.1.2.1.val,
          e.1.2.1.2.2.val)) =
      half (grp * 2) ++ half (grp * 2 + 1) := by
  intro grp half
  unfold canonRestSupOut
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.map_flatMap]
  refine congrArg₂ List.append (List.flatMap_congr fun v _ => ?_)
    (List.flatMap_congr fun v _ => ?_)
  · exact (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount p.1.2 v) _ _ _).trans
      (by simp [grp, restTieGrpEquiv', pureFinProdEquiv, restGrpEquiv, fin2BoolEquiv,
        canonFinMulEquiv])
  · exact (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount p.1.2 v) _ _ _).trans
      (by simp [grp, restTieGrpEquiv', pureFinProdEquiv, restGrpEquiv, fin2BoolEquiv,
        canonFinMulEquiv])

/-- `canonRestSt2` `supIn` list in `(γIdx, u, v, r)` coordinates under `restTieGrpEquiv'`. -/
lemma canonRest_supIn_map_eq (R : RestorationData) (b : R.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    {nX : ℕ} (eX : Fin nX ≃ R.G.X) (p : R.NPos) :
    let grp := (eX.symm p.1.1).val * 2 ^ R.L' + (finVecEquiv R.L' p.2).val
    let half : ℕ → List (ℕ × ℕ × ℕ × ℕ) := fun cOff => (List.finRange R.G.d).flatMap fun u =>
      (List.finRange 4).filterMap fun (r : Fin 4) =>
        if r.val < R.Dg.adjCount u p.1.2 then some (cOff, u.val, p.1.2.val, r.val) else none
    (canonRestSupIn R b Rz p).map (fun e =>
        (((restTieGrpEquiv' R eX).symm e.1.1).val, e.1.2.1.1.val, e.1.2.1.2.1.val,
          e.1.2.1.2.2.val)) =
      half (grp * 2) ++ half (grp * 2 + 1) := by
  intro grp half
  unfold canonRestSupIn
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.map_flatMap]
  refine congrArg₂ List.append (List.flatMap_congr fun u _ => ?_)
    (List.flatMap_congr fun u _ => ?_)
  · exact (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount u p.1.2) _ _ _).trans
      (by simp [grp, restTieGrpEquiv', pureFinProdEquiv, restGrpEquiv, fin2BoolEquiv,
        canonFinMulEquiv])
  · exact (list_map_filterMap_dite_pos (fun r : Fin 4 => r.val < R.Dg.adjCount u p.1.2) _ _ _).trans
      (by simp [grp, restTieGrpEquiv', pureFinProdEquiv, restGrpEquiv, fin2BoolEquiv,
        canonFinMulEquiv])

/-- `canonRestSt4` padding arc index and endpoint formulas under `restPadArcEquiv`. -/
lemma canonRest_padArc_symm_val (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (x : cf.G.X) (k : Fin (refRestData n hn Dg).padM)
    (dir : Bool) (g : Fin L' → ZMod 2) :
    ((restPadArcEquiv cf n L' hn Dg).symm (x, k, dir, g)).val =
      (((cf.eX.symm x).val * (refRestData n hn Dg).padM + k.val) * 2 +
        (if dir then 1 else 0)) * 2 ^ L' + (finVecEquiv L' g).val := by
  cases dir <;> rfl

lemma canonRest_padArc_endpoints_val (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (z : CanonRestPadArc cf n L' hn Dg) :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    ((restNPosEquiv R cf.eX).symm (canonRestPadSrc cf n L' hn Dg hd hL z)).val =
      ((cf.eX.symm z.1).val * 2 ^ n + ((refRestData n hn Dg).padEnd z.2.1 z.2.2.1).val) * 2 ^ L' +
        (finVecEquiv L' z.2.2.2).val ∧
    ((restNPosEquiv R cf.eX).symm (canonRestPadDst cf n L' hn Dg hd hL z)).val =
      ((cf.eX.symm z.1).val * 2 ^ n +
        ((refRestData n hn Dg).padEnd z.2.1 (!z.2.2.1)).val) * 2 ^ L' +
        (finVecEquiv L' z.2.2.2).val := by
  intro R
  refine ⟨?_, ?_⟩
  · have h : ((restNPosEquiv R cf.eX).symm (canonRestPadSrc cf n L' hn Dg hd hL z)).val =
        ((cf.eX.symm z.1).val * R.G.d + ((refRestData n hn Dg).padEnd z.2.1 z.2.2.1).val) *
          2 ^ L' + (finVecEquiv L' z.2.2.2).val := rfl
    exact h.trans (congrArg (fun d =>
      ((cf.eX.symm z.1).val * d + ((refRestData n hn Dg).padEnd z.2.1 z.2.2.1).val) *
        2 ^ L' + (finVecEquiv L' z.2.2.2).val) hd)
  · have h : ((restNPosEquiv R cf.eX).symm (canonRestPadDst cf n L' hn Dg hd hL z)).val =
        ((cf.eX.symm z.1).val * R.G.d + ((refRestData n hn Dg).padEnd z.2.1 (!z.2.2.1)).val) *
          2 ^ L' + (finVecEquiv L' z.2.2.2).val := rfl
    exact h.trans (congrArg (fun d =>
      ((cf.eX.symm z.1).val * d + ((refRestData n hn Dg).padEnd z.2.1 (!z.2.2.1)).val) *
        2 ^ L' + (finVecEquiv L' z.2.2.2).val) hd)

/-- `canonRestSt4` `padZero` `outList`/`inList` formulas under `restPadArcEquiv`. -/
lemma canonRest_st4_outIn_lists (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    {numA3 : ℕ}
    (cA3 : Fin numA3 ≃ ((restData n L' hn Dg cf.G ⟨hd, hL⟩).shMerge b Rz' ι).Arc)
    (p : (restData n L' hn Dg cf.G ⟨hd, hL⟩).NPos) :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    let S3 := canonRestS3 R b Rz' ι
    let S4 := canonRestS4 cf n L' hn Dg hd hL b Rz' ι
    let cZ := restPadArcEquiv cf n L' hn Dg
    let cA4 : Fin _ ≃ (canonRestPadShapeOf cf n L' hn Dg hd hL b Rz' ι).Arc :=
      padZeroArcEquiv cA3 cZ
    (List.finRange (S4.outDeg p)).map (fun j => (cA4.symm (S4.outSlots p j).1).val) =
      ((List.finRange (S3.outDeg p)).map fun i => (cA3.symm (S3.outSlots p i).1).val) ++
      (canonRestPadOutList cf n L' hn Dg hd hL p).map (fun z => numA3 + (cZ.symm z.1).val) ∧
    (List.finRange (S4.inDeg p)).map (fun j => (cA4.symm (S4.inSlots p j).1).val) =
      ((List.finRange (S3.inDeg p)).map fun i => (cA3.symm (S3.inSlots p i).1).val) ++
      (canonRestPadInList cf n L' hn Dg hd hL p).map (fun z => numA3 + (cZ.symm z.1).val) := by
  dsimp only [canonRestS4, canonRestPadShapeOf]
  exact ⟨@padZero_outList_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cA3 (restPadArcEquiv cf n L' hn Dg) p,
    @padZero_inList_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cA3 (restPadArcEquiv cf n L' hn Dg) p⟩

/-- Exact factor equality `hF'` for `evalMemStmt_hBuildToLane` on `canonRestSt5`. -/
lemma canonRest_st5_hF' (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    (F : LaneFactors cf.G b) :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    let D1 := R.tieLocal b
    let D2 := (R.tieShape b).substLocal (R.tiePl b Rz') ι
    let D3 := (R.shSubst b Rz' ι).mergeLocal id
    let D4 := (R.shMerge b Rz' ι).padZeroLocal (CanonRestPadArc cf n L' hn Dg)
      (canonRestPadSrc cf n L' hn Dg hd hL) (canonRestPadDst cf n L' hn Dg hd hL)
    let D5 := (canonRestPadShapeOf cf n L' hn Dg hd hL b Rz' ι).toLaneLocal
      (canonNewGraph cf n L' hn Dg hd hL) (canonRestPosEquiv cf n L' hn Dg hd hL)
      (canonRestArcEquivOf cf n L' hn Dg hd hL b Rz' ι)
      (canonRestArcEquivOf_src cf n L' hn Dg hd hL b Rz' ι)
      (canonRestArcEquivOf_dst cf n L' hn Dg hd hL b Rz' ι)
    laneToFG (laneOfFG ((canonRestLocOf cf n L' hn Dg hd hL b Rz' ι).apply (laneToFG F))) =
      D5.apply (D4.apply (D3.apply (D2.apply (D1.apply (laneToFG F))))) := by
  rw [laneToFG_laneOfFG]
  exact LocalData.apply_comp5 _ _ _ _ _ _

lemma canonRest_st5_nBits_eq (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    {H' C₀ : ℝ}
    (Rz' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos) a H' C₀)
    (ι : (restData n L' hn Dg cf.G ⟨hd, hL⟩).TieIdx (RestorationData.zeroSt _ b) Rz')
    (w : (canonNewGraph cf n L' hn Dg hd hL).Pos) :
    (laneCanonSlots (canonNewGraph cf n L' hn Dg hd hL)
        (canonRestoredBOf cf n L' hn Dg hd hL b Rz' ι)).nBits w =
      (canonRestS3 (restData n L' hn Dg cf.G ⟨hd, hL⟩) b Rz' ι).nBits
        ((canonRestPosEquiv cf n L' hn Dg hd hL).symm w) :=
  (toLane_nBits_eq (canonRestS4 cf n L' hn Dg hd hL b Rz' ι)
    (canonNewGraph cf n L' hn Dg hd hL) (canonRestPosEquiv cf n L' hn Dg hd hL)
    (canonRestArcEquivOf cf n L' hn Dg hd hL b Rz' ι)
    (canonRestArcEquivOf_src cf n L' hn Dg hd hL b Rz' ι)
    (canonRestArcEquivOf_dst cf n L' hn Dg hd hL b Rz' ι) w).trans
    (canonRestS4_nBits_eq cf n L' hn Dg hd hL b Rz' ι _)

lemma canonRest_st5_arcSrc_val (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (e : Fin (cf.nX * 2 ^ n * 2 ^ L' * 64)) :
    let cf' := canonRestCfg cf n L' hn Dg hd hL
    let cA' : Fin (cf.nX * 2 ^ n * 2 ^ L' * 64) ≃ cf'.G.Arc :=
      laneArcEquiv cf' (show (0 : ℕ) < 64 by decide)
    ((lanePosEquiv cf').symm (cf'.G.arcSrc (cA' e))).val = e.val / 64 ∧
      (cA' e).1.2.val = e.val % 64 :=
  ⟨laneArcEquiv_src_div (canonRestCfg cf n L' hn Dg hd hL) (show (0 : ℕ) < 64 by decide) e,
    laneArcEquiv_slot_mod (canonRestCfg cf n L' hn Dg hd hL) (show (0 : ℕ) < 64 by decide) e⟩

lemma canonRest_st3_ch_length (R : RestorationData) (p : R.NPos) :
    (canonRestCh3 R p).length = 1 := rfl

end RestPureFacts

end Superlinear.CompressionBridge
