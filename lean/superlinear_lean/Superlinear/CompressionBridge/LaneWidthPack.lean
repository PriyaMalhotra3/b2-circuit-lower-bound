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

public import Superlinear.CompressionBridge.LaneBlockChain

/-!
# Maximum Width Bounds for the Packing and Degree-Raising Steps (`compression.md §8`)

* `nearlyEqualSplit_le`, `nearlyEqualSplit_le_div`: parts of a nearly equal split.
* `LanePackSetup.bundle_width_le`: a bundle concatenates at most `K = 4d²` old wires.
* `LanePackSetup.pieceDem_zero_le` (`|AB piece| ≤ 2W + 1`), `pieceDem_one_le` (`|CD| ≤ W`).
* `LanePackSetup.supply_width_le`: six-site supply widths `ι.1 + ι.2 e ≤ packWidthConst C₀ (W+1)`
  from the `(16)` energy bound.
* `packShapedStep_width_le`: every new width after a packing step is `≤ packWidthConst C₀ (W+1)`.
* `raiseShapedStep_width_le`, `raiseRestStep_width_le`: the degree raise never increases widths.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

lemma nearlyEqualSplit_le_div (b l : ℕ) (i : Fin l) :
    Compression.nearlyEqualSplit b l i ≤ b / l + 1 := by
  unfold Compression.nearlyEqualSplit
  split_ifs <;> omega

lemma nearlyEqualSplit_le (b l : ℕ) (i : Fin l) : Compression.nearlyEqualSplit b l i ≤ b := by
  unfold Compression.nearlyEqualSplit
  split_ifs with h
  · have h1 := Nat.div_add_mod b l
    have hl : 1 ≤ l := by
      have := i.isLt
      omega
    have h2 : b / l ≤ l * (b / l) := Nat.le_mul_of_pos_left _ hl
    omega
  · rw [Nat.add_zero]
    exact Nat.div_le_self b l

/-- Six-site demand masses as a vector on `Fin 2`. -/
noncomputable def sixP : Fin 2 → ℝ := ![1 / 3, 1]

lemma six_p (i : Fin 2) : six_site_net.p i = sixP i :=
  rfl

/-- Width constant of the packing step: `6 + ⌈√C₀⌉`. -/
noncomputable def packWidthConst (C₀ : ℝ) : ℕ := 6 + ⌈Real.sqrt C₀⌉₊

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

lemma bundleGroup_eq_inl {S : LaneState G} {e : (P.phase1 S).Arc} {β : P.Bundle}
    (h : P.bundleGroup S e = Sum.inl β) : P.thickThick e.1 ∧ P.arcBundle e.1 = β := by
  unfold bundleGroup at h
  split_ifs at h with hT
  · exact ⟨hT, Sum.inl_injective h⟩

lemma card_bundle_fiber_le (S : LaneState G) (β : P.Bundle) :
    Fintype.card {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β} ≤
      lanePackBigK (2 ^ P.m) := by
  have hK : lanePackBigK (2 ^ P.m) =
      Fintype.card ((Fin (P.m + 2) → ZMod 2) × (Fin P.m → ZMod 2)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, lanePackBigK_eq, pow_add]
    ring
  rw [hK]
  refine Fintype.card_le_of_injective
    (fun e => ((P.laneEquiv e.1.1.2).1, (P.laneEquiv e.1.1.2).2.1)) ?_
  rintro ⟨⟨f, hf⟩, he⟩ ⟨⟨f', hf'⟩, he'⟩ h
  obtain ⟨_, hb⟩ := P.bundleGroup_eq_inl he
  obtain ⟨_, hb'⟩ := P.bundleGroup_eq_inl he'
  have hbb : P.arcBundle f = P.arcBundle f' := hb.trans hb'.symm
  simp only [Prod.mk.injEq] at h
  obtain ⟨hU, hh⟩ := h
  unfold arcBundle at hbb
  simp only [Prod.mk.injEq] at hbb
  obtain ⟨hx, hs, hj, hr⟩ := hbb
  have hlane : P.laneEquiv f.2 = P.laneEquiv f'.2 :=
    Prod.ext hU (Prod.ext hh (Prod.ext hj hr))
  have hf2 : f.2 = f'.2 := P.laneEquiv.injective hlane
  have hff : f = f' := Prod.ext (Prod.ext hx hs) hf2
  subst hff
  rfl

/-- A bundle concatenates at most `K` old wires. -/
lemma bundle_width_le (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W) (β : P.Bundle) :
    (P.phase2 S).b (Sum.inl β) ≤ lanePackBigK (2 ^ P.m) * W := by
  change ∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}, S.b e.1.1 ≤ _
  calc ∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}, S.b e.1.1
      ≤ ∑ _e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β}, W :=
        Finset.sum_le_sum fun e _ => hW _
    _ = Fintype.card {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inl β} * W := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ lanePackBigK (2 ^ P.m) * W := Nat.mul_le_mul_right _ (P.card_bundle_fiber_le S β)

/-- `|AB piece| ≤ 2W + 1`. -/
lemma pieceDem_zero_le (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W) (γ : P.Piece) :
    P.pieceDem S γ 0 ≤ 2 * W + 1 := by
  change Compression.nearlyEqualSplit ((P.phase2 S).b (Sum.inl γ.1)) (lanePackQ (2 ^ P.m))
    γ.2 ≤ _
  refine (nearlyEqualSplit_le_div _ _ _).trans (Nat.add_le_add_right ?_ 1)
  refine Nat.div_le_of_le_mul ((P.bundle_width_le S hW γ.1).trans ?_)
  rw [lanePackBigK_eq, lanePackQ_eq]
  nlinarith

/-- `|CD wire| ≤ W`. -/
lemma pieceDem_one_le (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W) (γ : P.Piece) :
    P.pieceDem S γ 1 ≤ W := by
  change ∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inr (P.cdSub S γ)},
    S.b e.1.1 ≤ W
  have hsub : ∀ e e' : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inr (P.cdSub S γ)},
      e = e' := by
    have key : ∀ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inr (P.cdSub S γ)},
        e.1 = (P.cdSub S γ).1 := by
      rintro ⟨e, he⟩
      unfold bundleGroup at he
      split_ifs at he with hT
      exact congrArg Subtype.val (Sum.inr_injective he)
    intro e e'
    exact Subtype.ext ((key e).trans (key e').symm)
  have hcard : Fintype.card
      {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inr (P.cdSub S γ)} ≤ 1 :=
    Fintype.card_le_one_iff.mpr hsub
  calc ∑ e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inr (P.cdSub S γ)}, S.b e.1.1
      ≤ ∑ _e : {e : (P.phase1 S).Arc // P.bundleGroup S e = Sum.inr (P.cdSub S γ)}, W :=
        Finset.sum_le_sum fun e _ => hW _
    _ = Fintype.card {e : (P.phase1 S).Arc //
          P.bundleGroup S e = Sum.inr (P.cdSub S γ)} * W := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ 1 * W := Nat.mul_le_mul_right _ hcard
    _ = W := one_mul W

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

/-- Six-site supply widths from the `(16)` energy bound: `ι.1 + ι.2 e ≤ (6 + ⌈√C₀⌉)(W + 1)`. -/
lemma supply_width_le (hC₀ : 0 ≤ C₀) (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W)
    (ι : P.PackIdx R_fn S) (γ : P.Piece) (t : Fin 8) :
    (ι γ).1.1 + (ι γ).1.2 t ≤ packWidthConst C₀ * (W + 1) := by
  have hE := (P.pieceReal R_fn S γ).energy_bound (ι γ).1 (ι γ).2
  have hq : ∀ e : Fin 8, 0 < six_site_net.q e := six_site_net.hq
  have hterm : ((((ι γ).1.1 + (ι γ).1.2 t : ℕ) : ℝ)) ^ 2 / six_site_net.q t ≤
      Compression.weightedNormSq six_site_net.q (fun e => ((ι γ).1.1 + (ι γ).1.2 e : ℝ)) := by
    unfold Compression.weightedNormSq
    push_cast
    exact Finset.single_le_sum (f := fun e : Fin 8 =>
      (((ι γ).1.1 : ℝ) + ((ι γ).1.2 e : ℝ)) ^ 2 / six_site_net.q e)
      (fun e _ => div_nonneg (sq_nonneg _) (hq e).le) (Finset.mem_univ t)
  have hsum : (∑ i : six_site_net.I, ((P.pieceDem S γ i : ℕ) : ℝ) ^ 2 / six_site_net.p i) =
      ((P.pieceDem S γ 0 : ℕ) : ℝ) ^ 2 / (1 / 3) + ((P.pieceDem S γ 1 : ℕ) : ℝ) ^ 2 / 1 := by
    change (∑ i : Fin 2, ((P.pieceDem S γ i : ℕ) : ℝ) ^ 2 / six_site_net.p i) = _
    rw [Fin.sum_univ_two, six_p, six_p]
    rfl
  have h0 : ((P.pieceDem S γ 0 : ℕ) : ℝ) ≤ 2 * W + 1 := by
    exact_mod_cast P.pieceDem_zero_le S hW γ
  have h1 : ((P.pieceDem S γ 1 : ℕ) : ℝ) ≤ W := by exact_mod_cast P.pieceDem_one_le S hW γ
  have h0' : (0 : ℝ) ≤ ((P.pieceDem S γ 0 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1' : (0 : ℝ) ≤ ((P.pieceDem S γ 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hW' : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hdem : ((P.pieceDem S γ 0 : ℕ) : ℝ) ^ 2 / (1 / 3) + ((P.pieceDem S γ 1 : ℕ) : ℝ) ^ 2 / 1
      ≤ 13 * ((W : ℝ) + 1) ^ 2 := by
    have e1 : ((P.pieceDem S γ 0 : ℕ) : ℝ) ^ 2 ≤ (2 * W + 1) ^ 2 := pow_le_pow_left₀ h0' h0 2
    have e2 : ((P.pieceDem S γ 1 : ℕ) : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 := pow_le_pow_left₀ h1' h1 2
    rw [div_one, div_div_eq_mul_div, div_one]
    nlinarith
  have hqt : six_site_net.q t ≤ 1 := by
    rw [six_q]
    fin_cases t <;> norm_num [sixQ]
  have hqpos := hq t
  set v : ℝ := (((ι γ).1.1 + (ι γ).1.2 t : ℕ) : ℝ) with hv
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have hbound : v ^ 2 ≤ 26 * ((W : ℝ) + 1) ^ 2 + C₀ := by
    have h3 : v ^ 2 / six_site_net.q t ≤ 63 / 32 * (13 * ((W : ℝ) + 1) ^ 2) + C₀ := by
      refine hterm.trans (hE.trans ?_)
      rw [hsum]
      nlinarith
    have h4 : v ^ 2 ≤ six_site_net.q t * (63 / 32 * (13 * ((W : ℝ) + 1) ^ 2) + C₀) := by
      rw [div_le_iff₀ hqpos] at h3
      linarith
    have h5 : (0 : ℝ) ≤ 63 / 32 * (13 * ((W : ℝ) + 1) ^ 2) + C₀ := by positivity
    nlinarith
  have hc : Real.sqrt C₀ ≤ (⌈Real.sqrt C₀⌉₊ : ℝ) := Nat.le_ceil _
  have hsq : C₀ ≤ (⌈Real.sqrt C₀⌉₊ : ℝ) ^ 2 := by
    have := Real.sq_sqrt hC₀
    nlinarith [Real.sqrt_nonneg C₀]
  have hB : v ≤ ((packWidthConst C₀ * (W + 1) : ℕ) : ℝ) := by
    unfold packWidthConst
    push_cast
    have hc0 : (0 : ℝ) ≤ (⌈Real.sqrt C₀⌉₊ : ℝ) := Nat.cast_nonneg _
    have hw1 : (1 : ℝ) ≤ ((W : ℝ) + 1) ^ 2 := by nlinarith
    have hB0 : (0 : ℝ) ≤ (6 + (⌈Real.sqrt C₀⌉₊ : ℝ)) * ((W : ℝ) + 1) := by positivity
    have hB2 : 26 * ((W : ℝ) + 1) ^ 2 + C₀ ≤
        ((6 + (⌈Real.sqrt C₀⌉₊ : ℝ)) * ((W : ℝ) + 1)) ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg (⌈Real.sqrt C₀⌉₊ : ℝ))
      nlinarith
    exact (pow_le_pow_iff_left₀ hv0 hB0 two_ne_zero).mp (hbound.trans hB2)
  rw [hv] at hB
  exact_mod_cast hB

/-- Every width of a packed lane state is bounded by `packWidthConst C₀ (W + 1)`. -/
lemma packedLaneAt_width_le (hC₀ : 0 ≤ C₀) (hφ : P.PhiGood) (hc : P.RoleCounts)
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W) (ι : P.PackIdx R_fn S) (ℓ : Bool)
    (f : (P.packedGraphOf hφ hc ℓ).Arc) :
    (P.packedLaneAt R_fn hφ hc S ι ℓ).b f ≤ packWidthConst C₀ * (W + 1) := by
  obtain ⟨⟨x | z, g⟩, rfl⟩ := (P.packedArcEquiv hφ hc ℓ).surjective f
  · rw [P.packedLaneAt_b_part]
    exact (nearlyEqualSplit_le _ _ _).trans (P.supply_width_le R_fn hC₀ S hW ι _ _)
  · rw [P.packedLaneAt_b_pad]
    exact Nat.zero_le _

end LanePackSetup

/-- `compression.md §8`: widths after a packing step are `≤ packWidthConst C₀ (W + 1)`. -/
theorem packShapedStep_width_le (m L'' : ℕ) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (hC₀ : 0 ≤ C₀) (G : LaneBaseGraph) (hG : PLift (G.d = 2 ^ m ∧ G.L = lanePackBits m + L''))
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W)
    (ι : ((packShapedStep m L'' R_fn).step G hG S).Idx)
    (f : (((packShapedStep m L'' R_fn).step G hG S).graph ι).Arc) :
    (((packShapedStep m L'' R_fn).step G hG S).state ι).b f ≤ packWidthConst C₀ * (W + 1) :=
  (LanePackSetup.ofShape G hG.down.1 hG.down.2).packedLaneAt_width_le R_fn hC₀
    (LanePackSetup.phiGood_ofShape G hG.down.1 hG.down.2)
    (LanePackSetup.ofShape G hG.down.1 hG.down.2).roleCounts S hW ι _ f

/-- Arc multiplication never increases widths. -/
lemma raiseLane_width_le (G : LaneBaseGraph) (r : ℕ) (S : LaneState G) (hr : 1 ≤ r) {W : ℕ}
    (hW : ∀ f, S.b f ≤ W) (f : (raiseGraph G r).Arc) : (raiseLane G r S hr).b f ≤ W :=
  (nearlyEqualSplit_le _ _ _).trans (hW _)

theorem raiseShapedStep_width_le (m n L : ℕ) (hmn : m ≤ n) (G : LaneBaseGraph)
    (hG : PLift (G.d = 2 ^ m ∧ G.L = L)) (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W)
    (ι : ((raiseShapedStep m n L hmn).step G hG S).Idx)
    (f : (((raiseShapedStep m n L hmn).step G hG S).graph ι).Arc) :
    (((raiseShapedStep m n L hmn).step G hG S).state ι).b f ≤ W :=
  raiseLane_width_le G _ S _ hW f

end Superlinear.CompressionBridge
