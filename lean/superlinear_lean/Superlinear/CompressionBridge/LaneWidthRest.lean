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
# Width Bounds for the Restoration Step (`compression.md §8`)

Every width of a restored lane state (`compression.md §6`) is at most
`restWidthConst n H' C₀ * (W + 1)` when all old widths are `≤ W`:

* external wires concatenate `D = 2^n` old wires, so they have width `≤ D W`;
* supply edges of the substituted comparison networks satisfy the `(16)` energy bound
  `v_e² ≤ H' ∑_{(i,h)} a_{ih}² + C₀ ≤ H' D² W² + C₀` (unit weights `q = p = 1`);
* padding arcs have width `0`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-- Linear width constant of the `§6` restoration step from degree `2^n`:
`2^n + ⌈√(H' (2^n)² + C₀)⌉`. -/
noncomputable def restWidthConst (n : ℕ) (H' C₀ : ℝ) : ℕ :=
  2 ^ n + ⌈Real.sqrt (H' * ((2 : ℝ) ^ n) ^ 2 + C₀)⌉₊

namespace RestorationData

variable (R : RestorationData) (S : LaneState R.G) {H' C₀ : ℝ}
  (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
    OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)

/-- Every tie demand has width `≤ W`. -/
lemma tieWd_le {W : ℕ} (hW : ∀ f, S.b f ≤ W) (γ : R.TieGrp) (i h : Fin R.G.d) :
    R.tieWd S γ i h ≤ W := by
  obtain ⟨c, g⟩ := γ
  cases c
  · exact hW _
  · exact hW _

/-- The tie demands of one tie matrix have squared total `≤ D² W²`. -/
lemma sum_tieWd_sq_le {W : ℕ} (hW : ∀ f, S.b f ≤ W) (γ : R.TieGrp) :
    ∑ ih : (deg4_matrix_net R.Dg R.d_pos).I, ((R.tieWd S γ ih.1 ih.2 : ℕ) : ℝ) ^ 2 ≤
      (R.G.d : ℝ) ^ 2 * (W : ℝ) ^ 2 := by
  change ∑ ih : Fin R.G.d × Fin R.G.d, ((R.tieWd S γ ih.1 ih.2 : ℕ) : ℝ) ^ 2 ≤ _
  have h1 : ∀ ih : Fin R.G.d × Fin R.G.d,
      ((R.tieWd S γ ih.1 ih.2 : ℕ) : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 := fun ih => by
    have h := R.tieWd_le S hW γ ih.1 ih.2
    have h' : ((R.tieWd S γ ih.1 ih.2 : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast h
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
  refine (Finset.sum_le_sum fun ih _ => h1 ih).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `(16)` for one supply edge of a substituted comparison network. -/
lemma supWd_sq_le (ι : R.TieIdx S Rz) (γ : R.TieGrp) (e : (deg4_matrix_net R.Dg R.d_pos).E) :
    (((ι γ).1.1 + (ι γ).1.2 e : ℕ) : ℝ) ^ 2 ≤
      H' * ∑ ih : (deg4_matrix_net R.Dg R.d_pos).I, ((R.tieWd S γ ih.1 ih.2 : ℕ) : ℝ) ^ 2 +
        C₀ := by
  have hE := (Rz fun ih => R.tieWd S γ ih.1 ih.2).energy_bound (ι γ).1 (ι γ).2
  have hq : ∀ e, (deg4_matrix_net R.Dg R.d_pos).q e = 1 := fun _ => rfl
  have hp : ∀ i, (deg4_matrix_net R.Dg R.d_pos).p i = 1 := fun _ => rfl
  simp only [Compression.weightedNormSq, hq, hp, div_one] at hE
  push_cast
  refine le_trans ?_ hE
  exact Finset.single_le_sum (f := fun e => (((ι γ).1.1 : ℝ) + ((ι γ).1.2 e : ℝ)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ e)

/-- A natural number whose square is `≤ X (W + 1)²` is `≤ ⌈√X⌉ (W + 1)`. -/
lemma le_ceil_sqrt_mul {v W : ℕ} {X : ℝ} (hX : 0 ≤ X)
    (hv : (v : ℝ) ^ 2 ≤ X * ((W : ℝ) + 1) ^ 2) : v ≤ ⌈Real.sqrt X⌉₊ * (W + 1) := by
  have hK : Real.sqrt X ≤ (⌈Real.sqrt X⌉₊ : ℝ) := Nat.le_ceil _
  have hs : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hsq : X ≤ (⌈Real.sqrt X⌉₊ : ℝ) ^ 2 :=
    calc X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX).symm
      _ ≤ _ := pow_le_pow_left₀ hs hK 2
  have hW1 : (0 : ℝ) ≤ ((W : ℝ) + 1) ^ 2 := sq_nonneg _
  have h2 : (v : ℝ) ^ 2 ≤ ((⌈Real.sqrt X⌉₊ : ℝ) * ((W : ℝ) + 1)) ^ 2 := by
    rw [mul_pow]
    exact hv.trans (mul_le_mul_of_nonneg_right hsq hW1)
  have hB : (0 : ℝ) ≤ (⌈Real.sqrt X⌉₊ : ℝ) * ((W : ℝ) + 1) := by positivity
  have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
  have h3 : (v : ℝ) ≤ (⌈Real.sqrt X⌉₊ : ℝ) * ((W : ℝ) + 1) := by nlinarith
  exact_mod_cast h3

/-- Every width of the padded state (before transport to the restored graph) is
`≤ restWidthConst n H' C₀ * (W + 1)`. -/
theorem paddedState_b_le {W : ℕ} (hW : ∀ f, S.b f ≤ W) (hH : 0 ≤ H') (hC : 0 ≤ C₀)
    (ι : R.TieIdx S Rz) (e : (R.paddedState S Rz ι).Arc) :
    (R.paddedState S Rz ι).b e ≤ restWidthConst R.n H' C₀ * (W + 1) := by
  unfold restWidthConst
  rcases e with ⟨⟨⟨ag | t, hd⟩ | ⟨γ, e⟩, hne⟩⟩ | z
  · change ∑ i, R.extParts S ag.1 ag.2 i ≤ _
    have h1 : ∑ i, R.extParts S ag.1 ag.2 i ≤ R.G.d * W := by
      refine (Finset.sum_le_sum fun i _ => hW _).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine h1.trans ?_
    rw [R.hD]
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_succ W)
  · exact absurd ⟨⟨t.1, t.2⟩, rfl⟩ hd
  · change (ι γ).1.1 + (ι γ).1.2 e ≤ _
    have hd : (R.G.d : ℝ) = (2 : ℝ) ^ R.n := by rw [R.hD]; push_cast; ring
    have hX : 0 ≤ H' * ((2 : ℝ) ^ R.n) ^ 2 + C₀ := by positivity
    have h1 := R.supWd_sq_le S Rz ι γ e
    have h2 := mul_le_mul_of_nonneg_left (R.sum_tieWd_sq_le S hW γ) hH
    rw [hd] at h2
    have hW0 : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
    have hD0 : (0 : ℝ) ≤ ((2 : ℝ) ^ R.n) ^ 2 := sq_nonneg _
    have h3 : H' * (((2 : ℝ) ^ R.n) ^ 2 * (W : ℝ) ^ 2) + C₀ ≤
        (H' * ((2 : ℝ) ^ R.n) ^ 2 + C₀) * ((W : ℝ) + 1) ^ 2 := by
      have hHD : 0 ≤ H' * ((2 : ℝ) ^ R.n) ^ 2 := mul_nonneg hH hD0
      nlinarith
    have hv := le_ceil_sqrt_mul (v := (ι γ).1.1 + (ι γ).1.2 e) (W := W) hX
      (h1.trans ((add_le_add h2 le_rfl).trans h3))
    exact hv.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · change 0 ≤ _
    exact Nat.zero_le _

/-- Every width of every restored state is `≤ restWidthConst n H' C₀ * (W + 1)`. -/
theorem restoredState_b_le {W : ℕ} (hW : ∀ f, S.b f ≤ W) (hH : 0 ≤ H') (hC : 0 ≤ C₀)
    (ι : R.TieIdx S Rz) (f : R.newGraph.Arc) :
    (R.restoredState S Rz ι).b f ≤ restWidthConst R.n H' C₀ * (W + 1) :=
  R.paddedState_b_le S Rz hW hH hC ι ((R.restArcEquiv S Rz ι).symm f)

end RestorationData

/-- `compression.md §8`: the `§6` restoration step multiplies the maximal width linearly,
`b' ≤ restWidthConst n H' C₀' * (W + 1)`. -/
theorem restShapedStep_width_le (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n)) {H' C₀' : ℝ}
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀')
    (hH' : 0 ≤ H') (hC₀' : 0 ≤ C₀') (G : LaneBaseGraph)
    (hG : PLift (G.d = 2 ^ n ∧ G.L = n + L')) (S : LaneState G) {W : ℕ}
    (hW : ∀ f, S.b f ≤ W) (ι : ((restShapedStep n L' hn Dg Rz).step G hG S).Idx)
    (f : (((restShapedStep n L' hn Dg Rz).step G hG S).graph ι).Arc) :
    (((restShapedStep n L' hn Dg Rz).step G hG S).state ι).b f ≤
      restWidthConst n H' C₀' * (W + 1) :=
  (restData n L' hn Dg G hG.down).restoredState_b_le S
    (transportRz hG.down.1.symm Dg (two_pow_pos_nat n) (restData n L' hn Dg G hG.down).d_pos Rz)
    hW hH' hC₀' ι f

end Superlinear.CompressionBridge
