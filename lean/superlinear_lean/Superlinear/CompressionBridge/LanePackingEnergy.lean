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

public import Superlinear.CompressionBridge.LanePackingTopology
public import Superlinear.CompressionBridge.LanePackingScore

/-!
# Lane Packing Step: Energy Contraction (`compression.md §5`)

* `sum_sq_packedLaneAt_le`: parallel-arc split energy of the packed lane state.
* `packedLaneAt_Lc_le`: `Lc' ≤ (128/127) (P d) · survScore + (P' d')^2 / 4` (parallel-arc split
  with `l_t p' ≥ (1 - 1/128) p q_t`, rounding error over `≤ P' d'` slots).
* `packedLane_Lc_le`: `Lc' ≤ (126/127) Lc + O(P^2)` with explicit error, and
  `packedLane_Lc_le_sq`: `Lc' ≤ (126/127) Lc + lanePackErr m C₀ · P^2`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-- Rescaled packing error constant (`d = 2^m`, `K = 4d^2`, `Q = 3d^2`, `d' = lanePackDPrime m`):
`(126/127) d^2 (3Q/4) / K + (64/127) d^2 Q C₀ / K + d'^2 / (4 K^2)`. -/
noncomputable def lanePackErr (m : ℕ) (C₀ : ℝ) : ℝ :=
  (126 / 127) * ((2 : ℝ) ^ m) ^ 2 * (3 * (lanePackQ (2 ^ m) : ℝ) / 4) /
      (lanePackBigK (2 ^ m) : ℝ) +
    (64 / 127) * ((2 : ℝ) ^ m) ^ 2 * (lanePackQ (2 ^ m) : ℝ) * C₀ /
      (lanePackBigK (2 ^ m) : ℝ) +
    (lanePackDPrime m : ℝ) ^ 2 / (4 * (lanePackBigK (2 ^ m) : ℝ) ^ 2)

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

/-- Parallel-arc split energy: `∑_j part² ≤ w²/l + l/4` summed over surviving types. -/
lemma sum_sq_packedLaneAt_le (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    ∑ f : (P.packedGraphOf hφ hc ℓ).Arc, ((P.packedLaneAt R_fn hφ hc S ι ℓ).b f : ℝ) ^ 2 ≤
      ∑ γ : P.Piece, ∑ t : SurvType ℓ,
        ((((ι γ).1.1 + (ι γ).1.2 t.1 : ℕ) : ℝ) ^ 2 / (lPar P.m t.1 : ℝ) +
          (lPar P.m t.1 : ℝ) / 4) := by
  refine (le_of_eq (P.sum_sq_packedLaneAt R_fn hφ hc S ι ℓ)).trans ?_
  refine Finset.sum_le_sum fun γ _ => ?_
  refine (le_of_eq (Fintype.sum_sigma (fun s : (Σ e : SurvType ℓ, Fin (lPar P.m e.1)) =>
    ((Compression.nearlyEqualSplit ((ι γ).1.1 + (ι γ).1.2 s.1.1) (lPar P.m s.1.1) s.2 :
      ℕ) : ℝ) ^ 2))).trans ?_
  refine Finset.sum_le_sum fun t _ => ?_
  exact (nearly_equal_split_energy ((ι γ).1.1 + (ι γ).1.2 t.1) (lPar P.m t.1)
    (lPar_pos P.m t.1)).2

/-- Surviving supply types are external under `PhiGood`, so they are counted in `survScore`. -/
lemma sum_surv_le_survScore (hφ : P.PhiGood) (S : LaneState G) (ι : P.PackIdx R_fn S)
    (ℓ : Bool) :
    ∑ γ : P.Piece, ∑ t : SurvType ℓ,
        (((ι γ).1.1 + (ι γ).1.2 t.1 : ℕ) : ℝ) ^ 2 / six_site_net.q t.1 ≤
      P.survScore R_fn S ι ℓ := by
  unfold survScore
  rw [P.sum_phase3_arc R_fn S ι, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [Finset.sum_coe_sort (survSet ℓ)
    (fun e => (((ι γ).1.1 + (ι γ).1.2 e : ℕ) : ℝ) ^ 2 / six_site_net.q e)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (survSet ℓ)) fun e _ _ => ?_)
  · split_ifs with hint
    · exact absurd hint ((P.phase3_ext_iff R_fn hφ S ι ℓ γ e).mpr he)
    · change (((ι γ).1.1 + (ι γ).1.2 e : ℕ) : ℝ) ^ 2 / six_site_net.q e =
        (((ι γ).1.1 + (ι γ).1.2 e : ℕ) : ℝ) ^ 2 * (1 / six_site_net.q e)
      ring
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (sq_nonneg _) (le_of_lt (one_div_pos.mpr (six_site_net.hq e)))

lemma card_piece_eq :
    Fintype.card P.Piece = Fintype.card P.NewPos * G.d * lanePackQ (2 ^ P.m) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- `|pieces| ∑_{surv} l_t ≤ P' d'` (`compression.md §5`: in/out counts per host `≤ d'`). -/
lemma card_piece_mul_sum_lPar_le (ℓ : Bool) :
    (Fintype.card P.Piece : ℝ) * ∑ t : SurvType ℓ, (lPar P.m t.1 : ℝ) ≤
      (Fintype.card P.NewPos : ℝ) * (lanePackDPrime P.m : ℝ) := by
  have h := sum_lPar_le P.m ℓ
  rw [show (2 : ℕ) ^ P.m * lanePackQ (2 ^ P.m) = G.d * lanePackQ (2 ^ P.m) by rw [P.hd]] at h
  have h' : ((G.d * lanePackQ (2 ^ P.m) * ∑ e ∈ survSet ℓ, lPar P.m e : ℕ) : ℝ) ≤
      (lanePackDPrime P.m : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  rw [P.card_piece_eq, Finset.sum_coe_sort (survSet ℓ) (fun e => (lPar P.m e : ℝ))]
  push_cast
  have hN : (0 : ℝ) ≤ (Fintype.card P.NewPos : ℝ) := Nat.cast_nonneg _
  calc (Fintype.card P.NewPos : ℝ) * G.d * lanePackQ (2 ^ P.m) *
        ∑ e ∈ survSet ℓ, (lPar P.m e : ℝ)
      = (Fintype.card P.NewPos : ℝ) *
          (G.d * lanePackQ (2 ^ P.m) * ∑ e ∈ survSet ℓ, (lPar P.m e : ℝ)) := by ring
    _ ≤ (Fintype.card P.NewPos : ℝ) * (lanePackDPrime P.m : ℝ) :=
        mul_le_mul_of_nonneg_left h' hN

/-- `P' d' / l_t ≤ (128/127) P d / q_t`. -/
lemma mass_ratio_le (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) (t : Fin 8) :
    (((P.packedGraphOf hφ hc ℓ).numPos * (P.packedGraphOf hφ hc ℓ).d : ℕ) : ℝ) /
        (lPar P.m t : ℝ) ≤
      (128 / 127) * ((G.numPos * G.d : ℕ) : ℝ) / six_site_net.q t := by
  have hl := lPar_ge P.m t
  have hq : 0 < six_site_net.q t := six_site_net.hq t
  have hKd := lanePackKd_pos P.m
  have hd' : (0 : ℝ) < (lanePackDPrime P.m : ℝ) := by
    have : 0 < lanePackDPrime P.m := by
      obtain ⟨j, hj⟩ := lanePackDPrime_isPow P.m
      rw [hj]
      positivity
    exact_mod_cast this
  have hN := P.numPos_eq_packed hφ hc ℓ
  rw [P.packedGraphOf_d]
  set N' := (P.packedGraphOf hφ hc ℓ).numPos with hN'
  have hpos : (0 : ℝ) < (1 - 1 / 128) * (six_site_net.q t * lanePackRatio P.m) := by
    unfold lanePackRatio
    positivity
  have h0 : (0 : ℝ) ≤ ((N' * lanePackDPrime P.m : ℕ) : ℝ) := Nat.cast_nonneg _
  refine (div_le_div_of_nonneg_left h0 hpos hl).trans (le_of_eq ?_)
  rw [hN, P.hd]
  unfold lanePackRatio
  push_cast
  push_cast at hKd
  field_simp
  ring

/-- `compression.md §5`: `Lc' ≤ (128/127) (P d) · survScore + (P' d')^2 / 4`. -/
theorem packedLaneAt_Lc_le (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) (ℓ : Bool) :
    (P.packedLaneAt R_fn hφ hc S ι ℓ).Lc ≤
      (128 / 127) * ((G.numPos * G.d : ℕ) : ℝ) * P.survScore R_fn S ι ℓ +
        (((P.packedGraphOf hφ hc ℓ).numPos * (P.packedGraphOf hφ hc ℓ).d : ℕ) : ℝ) ^ 2 / 4 := by
  set M : ℝ := (((P.packedGraphOf hφ hc ℓ).numPos * (P.packedGraphOf hφ hc ℓ).d : ℕ) : ℝ)
    with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hLc : (P.packedLaneAt R_fn hφ hc S ι ℓ).Lc =
      (∑ f : (P.packedGraphOf hφ hc ℓ).Arc,
        ((P.packedLaneAt R_fn hφ hc S ι ℓ).b f : ℝ) ^ 2) * M := by
    unfold LaneState.Lc
    rw [Finset.sum_mul]
  rw [hLc]
  have h1 := mul_le_mul_of_nonneg_right (P.sum_sq_packedLaneAt_le R_fn hφ hc S ι ℓ) hM0
  refine h1.trans ?_
  rw [Finset.sum_mul]
  simp only [Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  -- main term
  have hmain : ∑ γ : P.Piece, ∑ t : SurvType ℓ,
      (((ι γ).1.1 + (ι γ).1.2 t.1 : ℕ) : ℝ) ^ 2 / (lPar P.m t.1 : ℝ) * M ≤
      (128 / 127) * ((G.numPos * G.d : ℕ) : ℝ) * ∑ γ : P.Piece, ∑ t : SurvType ℓ,
        (((ι γ).1.1 + (ι γ).1.2 t.1 : ℕ) : ℝ) ^ 2 / six_site_net.q t.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hr := P.mass_ratio_le hφ hc ℓ t.1
    have hw : (0 : ℝ) ≤ (((ι γ).1.1 + (ι γ).1.2 t.1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left hr hw
    calc (((ι γ).1.1 + (ι γ).1.2 t.1 : ℕ) : ℝ) ^ 2 / (lPar P.m t.1 : ℝ) * M
        = (((ι γ).1.1 + (ι γ).1.2 t.1 : ℕ) : ℝ) ^ 2 * (M / (lPar P.m t.1 : ℝ)) := by ring
      _ ≤ (((ι γ).1.1 + (ι γ).1.2 t.1 : ℕ) : ℝ) ^ 2 *
          ((128 / 127) * ((G.numPos * G.d : ℕ) : ℝ) / six_site_net.q t.1) := this
      _ = _ := by ring
  have hscore := P.sum_surv_le_survScore R_fn hφ S ι ℓ
  have hN0 : (0 : ℝ) ≤ (128 / 127) * ((G.numPos * G.d : ℕ) : ℝ) := by positivity
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hscore hN0)
  -- error term
  have herr : ∑ γ : P.Piece, ∑ t : SurvType ℓ, (lPar P.m t.1 : ℝ) / 4 * M ≤ M ^ 2 / 4 := by
    have hcp := P.card_piece_mul_sum_lPar_le ℓ
    have hsum : ∑ γ : P.Piece, ∑ t : SurvType ℓ, (lPar P.m t.1 : ℝ) / 4 * M =
        (Fintype.card P.Piece : ℝ) * ∑ t : SurvType ℓ, (lPar P.m t.1 : ℝ) * (M / 4) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun t _ => by ring
    have hMeq : M = (Fintype.card P.NewPos : ℝ) * (lanePackDPrime P.m : ℝ) := by
      rw [hM, P.packedGraphOf_numPos, P.packedGraphOf_d]
      push_cast
      ring
    rw [hsum]
    have hM4 : (0 : ℝ) ≤ M / 4 := by positivity
    calc (Fintype.card P.Piece : ℝ) * ∑ t : SurvType ℓ, (lPar P.m t.1 : ℝ) * (M / 4)
        = ((Fintype.card P.Piece : ℝ) * ∑ t : SurvType ℓ, (lPar P.m t.1 : ℝ)) * (M / 4) := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ ((Fintype.card P.NewPos : ℝ) * (lanePackDPrime P.m : ℝ)) * (M / 4) :=
          mul_le_mul_of_nonneg_right hcp hM4
      _ = M ^ 2 / 4 := by
          rw [← hMeq]
          ring
  linarith

/-- Explicit `O(P^2)` error of the packing step before rescaling. -/
noncomputable def packErr (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) : ℝ :=
  (126 / 127) * (((G.numPos * G.d : ℕ) : ℝ) * (Fintype.card P.Bundle : ℝ) *
      (3 * (lanePackQ (2 ^ P.m) : ℝ) / 4)) +
    (64 / 127) * (((G.numPos * G.d : ℕ) : ℝ) * (Fintype.card P.Piece : ℝ) * C₀) +
    (((P.packedGraphOf hφ hc ℓ).numPos * (P.packedGraphOf hφ hc ℓ).d : ℕ) : ℝ) ^ 2 / 4

/-- `compression.md §5`: `Lc_new ≤ ρ₀ Lc + O(P^2)` with `ρ₀ = (63/32)/(2(1 - 1/128)) = 126/127`.
-/
theorem packedLane_Lc_le (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) :
    (P.packedLane R_fn hφ hc S ι).Lc ≤
      (126 / 127) * S.Lc + P.packErr (C₀ := C₀) hφ hc (P.chooseLayout R_fn S ι) := by
  have h1 := P.packedLaneAt_Lc_le R_fn hφ hc S ι (P.chooseLayout R_fn S ι)
  have h2 := P.survScore_choose_le_Lc R_fn S ι
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 128 / 127)
  unfold packErr
  change (P.packedLaneAt R_fn hφ hc S ι (P.chooseLayout R_fn S ι)).Lc ≤ _
  have he : (128 / 127) * ((G.numPos * G.d : ℕ) : ℝ) *
      P.survScore R_fn S ι (P.chooseLayout R_fn S ι) =
      (128 / 127) * (((G.numPos * G.d : ℕ) : ℝ) *
        P.survScore R_fn S ι (P.chooseLayout R_fn S ι)) := by
    ring
  linarith

lemma card_bundle_eq : Fintype.card P.Bundle = Fintype.card P.NewPos * G.d := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- `packErr = lanePackErr m C₀ · P^2`. -/
lemma packErr_eq (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    P.packErr (C₀ := C₀) hφ hc ℓ = lanePackErr P.m C₀ * (G.numPos : ℝ) ^ 2 := by
  unfold packErr lanePackErr
  have hK : (0 : ℝ) < (lanePackBigK (2 ^ P.m) : ℝ) := by
    rw [lanePackBigK_eq]
    positivity
  have hN := P.numPos_eq_packed hφ hc ℓ
  rw [P.packedGraphOf_numPos] at hN
  rw [P.packedGraphOf_numPos, P.packedGraphOf_d, P.card_piece_eq, P.card_bundle_eq, hN, P.hd]
  push_cast
  field_simp

/-- `compression.md §5` in `ShapedStep` form: `Lc' ≤ (126/127) Lc + lanePackErr m C₀ · P^2`. -/
theorem packedLane_Lc_le_sq (hφ : P.PhiGood) (hc : P.RoleCounts) (S : LaneState G)
    (ι : P.PackIdx R_fn S) :
    (P.packedLane R_fn hφ hc S ι).Lc ≤
      (126 / 127) * S.Lc + lanePackErr P.m C₀ * (G.numPos : ℝ) ^ 2 := by
  rw [← P.packErr_eq hφ hc (P.chooseLayout R_fn S ι)]
  exact P.packedLane_Lc_le R_fn hφ hc S ι

end LanePackSetup

end Superlinear.CompressionBridge
