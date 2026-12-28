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

public import Superlinear.Interfaces
public import Walks.W2Cat0BarycenterAndWalks
public import Walks.Defs

/-!
# `walks.md §4` Theorem (21): comparison families from degree-4 log-Poincaré graphs

We prove that if arbitrarily large degree-4 graphs satisfy the logarithmic Poincaré inequality
`v(x) ≤ A log₂ M E_G(x)` (with `8 A < 1`) uniformly over all test spaces, then a degree-4
comparison family exists (`walks.md §4`, Theorem (21) specialised to one branch with `k₀ = 4`).

The proof follows `walks.md §4`: barycentric iterates and the averaged walk `U_*`, symmetric integer
rounding (row supports are controlled by a ball-growth bound in place of the entropy truncation,
which suffices since `a = 2`), lifting through copies of a frozen graph with a matching involution,
a fixed point of the comparison recursion `F`, and a final conversion to connected degree-4 graphs
on powers of two.
-/

@[expose] public section

namespace Superlinear.WalksBridge

open Finset Walks Filter Topology

/-! ### Basic quantities and Minkowski inequalities -/

/-- Normalized independent-pair variance `V(x)` on an arbitrary finite vertex type. -/
noncomputable def pairVar {X V : Type*} [PseudoMetricSpace X] [Fintype V] (x : V → X) : ℝ :=
  (∑ i : V, ∑ j : V, dist (x i) (x j) ^ 2) / (Fintype.card V : ℝ) ^ 2

/-- Uniform comparison constant `γ` of a kernel `U` across all test spaces. -/
def HasComp {V : Type} [Fintype V] (U : V → V → ℝ) (γ : ℝ) : Prop :=
  ∀ T : TestSpace, ∀ x : V → T.Carrier,
    letI := T.cat0.toPseudoMetricSpace
    pairVar x ≤ γ * kernelEnergy U x

/-- Weighted Cauchy–Schwarz. -/
theorem sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * f i * g i ≤
      Real.sqrt (∑ i ∈ s, w i * f i ^ 2) * Real.sqrt (∑ i ∈ s, w i * g i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * f i)
    (fun i => Real.sqrt (w i) * g i)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * f i * (Real.sqrt (w i) * g i) = w i * f i * g i := by
    intro i hi
    have := Real.mul_self_sqrt (hw i hi)
    linear_combination f i * g i * this
  have e2 : ∀ i ∈ s, (Real.sqrt (w i) * f i) ^ 2 = w i * f i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * g i) ^ 2 = w i * g i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)

/-- Weighted Minkowski inequality for two terms. -/
theorem sum_mul_add_sq_le {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * (f i + g i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, w i * f i ^ 2) + Real.sqrt (∑ i ∈ s, w i * g i ^ 2)) ^ 2 := by
  have hP : 0 ≤ ∑ i ∈ s, w i * f i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hQ : 0 ≤ ∑ i ∈ s, w i * g i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hc := sum_mul_le_sqrt_mul_sqrt s w f g hw
  have e : ∑ i ∈ s, w i * (f i + g i) ^ 2 =
      ∑ i ∈ s, w i * f i ^ 2 + 2 * ∑ i ∈ s, w i * f i * g i + ∑ i ∈ s, w i * g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hP, Real.sq_sqrt hQ]
  nlinarith

/-- Weighted Minkowski inequality for a pointwise three-term bound. -/
theorem sum_sq_le_of_le_three {ι : Type*} (s : Finset ι) (w d f g h : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hle : ∀ i ∈ s, d i ≤ f i + g i + h i) :
    ∑ i ∈ s, w i * d i ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, w i * f i ^ 2) + Real.sqrt (∑ i ∈ s, w i * g i ^ 2) +
        Real.sqrt (∑ i ∈ s, w i * h i ^ 2)) ^ 2 := by
  have h1 : ∑ i ∈ s, w i * d i ^ 2 ≤ ∑ i ∈ s, w i * ((f i + g i) + h i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    exact pow_le_pow_left₀ (hd i hi) (hle i hi) 2
  have h2 := sum_mul_add_sq_le s w (fun i => f i + g i) h hw
  have h3 := sum_mul_add_sq_le s w f g hw
  have h4 : Real.sqrt (∑ i ∈ s, w i * (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * f i ^ 2) + Real.sqrt (∑ i ∈ s, w i * g i ^ 2) := by
    have := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq (by positivity)] at this
  refine h1.trans (h2.trans ?_)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- Projection estimate `√V(y) ≤ 2 ‖y - z‖₂ + √V(z)`. -/
theorem pairVar_le_proj {X W : Type*} [PseudoMetricSpace X] [Fintype W] (y z : W → X) :
    pairVar y ≤ (2 * Real.sqrt (meanSqDist y z) + Real.sqrt (pairVar z)) ^ 2 := by
  let N : ℝ := (Fintype.card W : ℝ)
  have key := sum_sq_le_of_le_three (Finset.univ : Finset (W × W)) (fun _ => 1 / N ^ 2)
    (fun p => dist (y p.1) (y p.2)) (fun p => dist (y p.1) (z p.1))
    (fun p => dist (z p.1) (z p.2)) (fun p => dist (z p.2) (y p.2))
    (fun _ _ => by positivity) (fun _ _ => dist_nonneg)
    (fun p _ => by
      have h1 := dist_triangle (y p.1) (z p.1) (y p.2)
      have h2 := dist_triangle (z p.1) (z p.2) (y p.2)
      linarith)
  have eL : ∑ p : W × W, 1 / N ^ 2 * dist (y p.1) (y p.2) ^ 2 = pairVar y := by
    rw [pairVar, ← Finset.mul_sum, Fintype.sum_prod_type]; ring
  have eG : ∑ p : W × W, 1 / N ^ 2 * dist (z p.1) (z p.2) ^ 2 = pairVar z := by
    rw [pairVar, ← Finset.mul_sum, Fintype.sum_prod_type]; ring
  have eF : ∑ p : W × W, 1 / N ^ 2 * dist (y p.1) (z p.1) ^ 2 = meanSqDist y z := by
    rw [meanSqDist, ← Finset.mul_sum, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos (Fintype.card W) with h | h
    · simp [N, h]
    · have : (Fintype.card W : ℝ) ≠ 0 := by positivity
      simp only [N]
      field_simp
  have eH : ∑ p : W × W, 1 / N ^ 2 * dist (z p.2) (y p.2) ^ 2 = meanSqDist y z := by
    rw [meanSqDist, ← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have : ∀ i, dist (z i) (y i) = dist (y i) (z i) := fun i => dist_comm _ _
    simp only [this]
    rcases Nat.eq_zero_or_pos (Fintype.card W) with h | h
    · simp [N, h]
    · have : (Fintype.card W : ℝ) ≠ 0 := by positivity
      simp only [N]
      field_simp
  rw [eL, eG, eF, eH] at key
  exact key.trans (le_of_eq (by ring))

/-! ### Barycenters in complete `CAT(0)` spaces (`walks.md §3`) -/

/-- Existence of weighted barycenters in complete `CAT(0)` spaces: a minimizing sequence is Cauchy
by the midpoint form of the `CAT(0)` inequality. -/
theorem exists_barycenter {X ι : Type*} [Cat0GeodesicSpace X] [CompleteSpace X] [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (x : ι → X) :
    ∃ b : X, IsWeightedBarycenter w x b := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  obtain ⟨i₀⟩ := hne
  have : Nonempty X := ⟨x i₀⟩
  let F : X → ℝ := fun z => ∑ i, w i * dist z (x i) ^ 2
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
  have hbdd : BddBelow (Set.range F) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hF0 z⟩
  have hmle : ∀ z, (⨅ z', F z') ≤ F z := fun z => ciInf_le hbdd z
  have hmid : ∀ a b : X,
      dist a b ^ 2 ≤ 2 * (F a - ⨅ z', F z') + 2 * (F b - ⨅ z', F z') := by
    intro a b
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hi : ∀ i ∈ (Finset.univ : Finset ι),
        w i * dist (Cat0GeodesicSpace.seg a b (1 / 2)) (x i) ^ 2 ≤
          1 / 2 * (w i * dist a (x i) ^ 2) + 1 / 2 * (w i * dist b (x i) ^ 2) -
            dist a b ^ 2 / 4 * w i := by
      intro i _
      have h := Cat0GeodesicSpace.cat0_ineq (x i) a b h0 h1
      rw [dist_comm (x i), dist_comm (x i) a, dist_comm (x i) b] at h
      have h' := mul_le_mul_of_nonneg_left h (hw0 i)
      calc _ ≤ _ := h'
        _ = _ := by ring
    have hs := Finset.sum_le_sum hi
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw1] at hs
    have := hmle (Cat0GeodesicSpace.seg a b (1 / 2))
    simp only [F] at this ⊢
    linarith
  have hex : ∀ n : ℕ, ∃ z, F z < (⨅ z', F z') + 1 / ((n : ℝ) + 1) := by
    intro n
    apply exists_lt_of_ciInf_lt
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose z hz using hex
  have hcs : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => Real.sqrt (4 / ((N : ℝ) + 1))) ?_ ?_
    · intro n m N hn hm
      have h1 := hmid (z n) (z m)
      have hn2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hm2 : (N : ℝ) ≤ m := by exact_mod_cast hm
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 := hz n
      have h3 := hz m
      have h4 : dist (z n) (z m) ^ 2 ≤ 4 / ((N : ℝ) + 1) := by
        have : 4 / ((N : ℝ) + 1) = 4 * (1 / ((N : ℝ) + 1)) := by ring
        rw [this]; linarith
      exact (le_abs_self _).trans (Real.abs_le_sqrt h4)
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (4 : ℝ)
      rw [mul_zero] at h
      have h' := (Real.continuous_sqrt.tendsto 0).comp h
      rw [Real.sqrt_zero] at h'
      refine h'.congr fun N => ?_
      simp only [Function.comp_apply]
      congr 1
      ring
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcs
  have hFc : Continuous F := by
    change Continuous fun z : X => ∑ i, w i * dist z (x i) ^ 2
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_id.dist continuous_const).pow 2)
  have hlim : Tendsto (fun n : ℕ => F (z n) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (F b - 0)) :=
    ((hFc.tendsto b).comp hb).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨b, fun z' => ?_⟩
  have hfin := le_of_tendsto' hlim fun n => by
    have := hz n
    have := hmle z'
    change F (z n) - 1 / ((n : ℝ) + 1) ≤ F z'
    linarith
  simpa [F] using hfin

/-! ### Kernel powers and barycentric telescoping (`walks.md §4`, (19)–(20)) -/

/-- The `r`-th power of a kernel, as a function. -/
noncomputable def kpow {V : Type*} [Fintype V] [DecidableEq V] (U : V → V → ℝ) (r : ℕ) :
    V → V → ℝ :=
  fun i k => (Matrix.of U ^ r) i k

theorem kpow_zero_apply {V : Type*} [Fintype V] [DecidableEq V] (U : V → V → ℝ) (i k : V) :
    kpow U 0 i k = if i = k then 1 else 0 := by
  simp [kpow, Matrix.one_apply]

theorem kpow_succ_apply {V : Type*} [Fintype V] [DecidableEq V] (U : V → V → ℝ) (r : ℕ)
    (i k : V) : kpow U (r + 1) i k = ∑ m, kpow U r i m * U m k := by
  simp [kpow, pow_succ, Matrix.mul_apply, Matrix.of_apply]

theorem kpow_symm {V : Type*} [Fintype V] [DecidableEq V] {U : V → V → ℝ}
    (hU : ∀ i j, U i j = U j i) (r : ℕ) (i k : V) : kpow U r i k = kpow U r k i := by
  have hT : Matrix.transpose (Matrix.of U) = Matrix.of U := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact hU j i
  change (Matrix.of U ^ r) i k = (Matrix.of U ^ r) k i
  rw [← Matrix.transpose_apply (Matrix.of U ^ r) k i, Matrix.transpose_pow, hT]

theorem kpow_isSymStoch {V : Type*} [Fintype V] [DecidableEq V] {U : V → V → ℝ}
    (hU : IsSymStoch U) (r : ℕ) : IsSymStoch (kpow U r) := by
  obtain ⟨h0, hs, h1⟩ := hU
  have main : (∀ i k, 0 ≤ kpow U r i k) ∧ ∀ i, ∑ k, kpow U r i k = 1 := by
    induction r with
    | zero =>
      refine ⟨fun i k => ?_, fun i => ?_⟩
      · rw [kpow_zero_apply]; split_ifs <;> norm_num
      · simp [kpow_zero_apply]
    | succ r ih =>
      refine ⟨fun i k => ?_, fun i => ?_⟩
      · rw [kpow_succ_apply]
        exact Finset.sum_nonneg fun m _ => mul_nonneg (ih.1 i m) (h0 m k)
      · simp_rw [kpow_succ_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, h1, mul_one]
        exact ih.2 i
  exact ⟨main.1, fun i k => kpow_symm hs r i k, main.2⟩

/-- Unnormalized cross energy `∑ i k, K i k * d(x i, y k)²`. -/
noncomputable def crossSum {X V : Type*} [PseudoMetricSpace X] [Fintype V] (K : V → V → ℝ)
    (x y : V → X) : ℝ :=
  ∑ i, ∑ k, K i k * dist (x i) (y k) ^ 2

theorem crossSum_lin {X V : Type*} [PseudoMetricSpace X] [Fintype V] (a b : ℝ)
    (K L : V → V → ℝ) (x y : V → X) :
    crossSum (fun i k => a * K i k + b * L i k) x y = a * crossSum K x y + b * crossSum L x y := by
  simp only [crossSum, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem crossSum_sum {X V ι : Type*} [PseudoMetricSpace X] [Fintype V] (s : Finset ι)
    (K : ι → V → V → ℝ) (x y : V → X) :
    crossSum (fun i k => ∑ j ∈ s, K j i k) x y = ∑ j ∈ s, crossSum (K j) x y := by
  simp only [crossSum, Finset.sum_mul]
  calc ∑ i, ∑ k, ∑ j ∈ s, K j i k * dist (x i) (y k) ^ 2
      = ∑ i, ∑ j ∈ s, ∑ k, K j i k * dist (x i) (y k) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem crossSum_nonneg {X V : Type*} [PseudoMetricSpace X] [Fintype V] {K : V → V → ℝ}
    (hK : ∀ i k, 0 ≤ K i k) (x y : V → X) : 0 ≤ crossSum K x y :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (hK i k) (sq_nonneg _)

/-- Unnormalized barycentric step energy `N q_g`. -/
noncomputable def stepSum {X V : Type*} [PseudoMetricSpace X] [Fintype V] (U : V → V → ℝ)
    (y yNext : V → X) : ℝ :=
  ∑ i, ∑ j, U i j * dist (yNext i) (y j) ^ 2

/-- One backward variance step of (20). -/
theorem backward_step {X V : Type*} [Cat0GeodesicSpace X] [Fintype V] [DecidableEq V]
    {U : V → V → ℝ} (hU : IsSymStoch U) (x y yNext : V → X)
    (hb : ∀ i, IsWeightedBarycenter (U i) y (yNext i)) (r : ℕ) :
    crossSum (kpow U r) x yNext + stepSum U y yNext ≤ crossSum (kpow U (r + 1)) x y := by
  have hP := kpow_isSymStoch hU r
  have eR : ∀ i, ∑ k, kpow U (r + 1) i k * dist (x i) (y k) ^ 2 =
      ∑ m, kpow U r i m * ∑ k, U m k * dist (x i) (y k) ^ 2 := by
    intro i
    simp_rw [kpow_succ_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  have hvar : ∀ i m, dist (x i) (yNext m) ^ 2 + ∑ k, U m k * dist (yNext m) (y k) ^ 2 ≤
      ∑ k, U m k * dist (x i) (y k) ^ 2 := fun i m =>
    cat0_barycenter_variance_ineq (U m) (hU.1 m) (hU.2.2 m) y (yNext m) (hb m) (x i)
  have h1 : ∀ i, ∑ m, kpow U r i m * (dist (x i) (yNext m) ^ 2 +
      ∑ k, U m k * dist (yNext m) (y k) ^ 2) ≤
        ∑ m, kpow U r i m * ∑ k, U m k * dist (x i) (y k) ^ 2 :=
    fun i => Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hvar i m) (hP.1 i m)
  have hcol : ∀ m, ∑ i, kpow U r i m = 1 := fun m => by
    rw [← hP.2.2 m]
    exact Finset.sum_congr rfl fun i _ => hP.2.1 i m
  have e2 : ∑ i, ∑ m, kpow U r i m * (dist (x i) (yNext m) ^ 2 +
      ∑ k, U m k * dist (yNext m) (y k) ^ 2) =
      crossSum (kpow U r) x yNext + stepSum U y yNext := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
    rfl
  calc _ = _ := e2.symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
    _ = _ := Finset.sum_congr rfl fun i _ => (eR i).symm

/-- Backward barycentric telescoping (`walks.md` (20)). -/
theorem barycentric_telescope {X V : Type*} [Cat0GeodesicSpace X] [Fintype V] [DecidableEq V]
    {U : V → V → ℝ} (hU : IsSymStoch U) (x : V → X) (it : ℕ → V → X)
    (hit : ∀ g i, IsWeightedBarycenter (U i) (it g) (it (g + 1) i)) (l : ℕ) :
    ∀ r g, crossSum (kpow U r) x (it (g + l)) +
      ∑ h ∈ range l, stepSum U (it (g + h)) (it (g + h + 1)) ≤
        crossSum (kpow U (r + l)) x (it g) := by
  induction l with
  | zero => intro r g; simp
  | succ l ih =>
    intro r g
    have h1 := ih (r + 1) g
    have h2 := backward_step hU x (it (g + l)) (it (g + l + 1)) (fun i => hit (g + l) i) r
    rw [Finset.sum_range_succ]
    have e1 : r + 1 + l = r + (l + 1) := by omega
    rw [e1] at h1
    have e2 : g + (l + 1) = g + l + 1 := rfl
    rw [e2]
    linarith

/-- Averaged walk `U_* = (1 - θ) U^s + (θ / (s + 1)) ∑_{j ≤ s} U^j` (`walks.md §4`). -/
noncomputable def ustar {V : Type*} [Fintype V] [DecidableEq V] (U : V → V → ℝ) (s : ℕ)
    (θ : ℝ) : V → V → ℝ :=
  fun i k => (1 - θ) * kpow U s i k + θ / ((s : ℝ) + 1) * ∑ j ∈ range (s + 1), kpow U j i k

theorem ustar_isSymStoch {V : Type*} [Fintype V] [DecidableEq V] {U : V → V → ℝ}
    (hU : IsSymStoch U) (s : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsSymStoch (ustar U s θ) := by
  have hP := fun j => kpow_isSymStoch hU j
  refine ⟨fun i k => ?_, fun i k => ?_, fun i => ?_⟩
  · have h1 : 0 ≤ 1 - θ := by linarith
    exact add_nonneg (mul_nonneg h1 ((hP s).1 i k))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (hP j).1 i k))
  · simp only [ustar, (hP s).2.1 i k]
    congr 2
    exact Finset.sum_congr rfl fun j _ => (hP j).2.1 i k
  · simp only [ustar, Finset.sum_add_distrib, ← Finset.mul_sum, (hP s).2.2 i]
    rw [Finset.sum_comm]
    simp only [(hP _).2.2 i, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have : ((s : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Comparison constant of the averaged walk: `V ≤ (√(8/θ) + √(γ/(s(1-θ))))² E_{U_*}`. -/
theorem ustar_comparison {X V : Type*} [Cat0GeodesicSpace X] [CompleteSpace X] [Fintype V]
    [DecidableEq V] [Nonempty V] {U : V → V → ℝ} (hU : IsSymStoch U) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcomp : ∀ y : V → X, pairVar y ≤ γ * kernelEnergy U y) {s : ℕ} (hs : 1 ≤ s) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : V → X) :
    pairVar x ≤ (Real.sqrt (8 / θ) + Real.sqrt (γ / (s * (1 - θ)))) ^ 2 *
      kernelEnergy (ustar U s θ) x := by
  classical
  have hb : ∀ (y : V → X) (i : V), ∃ b, IsWeightedBarycenter (U i) y b :=
    fun y i => exists_barycenter (U i) (hU.1 i) (hU.2.2 i) y
  choose bar hbar using hb
  let it : ℕ → V → X := fun g => (fun y i => bar y i)^[g] x
  have hit0 : it 0 = x := rfl
  have hit : ∀ g i, IsWeightedBarycenter (U i) (it g) (it (g + 1) i) := by
    intro g i
    simp only [it, Function.iterate_succ_apply']
    exact hbar _ _
  have hNpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hθ1' : 0 < 1 - θ := by linarith
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  let S : ℕ → ℝ := fun g => stepSum U (it g) (it (g + 1))
  let a : ℕ → ℝ := fun j => ∑ i, dist (x i) (it j i) ^ 2
  have hS0 : ∀ g, 0 ≤ S g := fun g =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hU.1 i j) (sq_nonneg _)
  have ha0 : ∀ j, 0 ≤ a j := fun j => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h20 : ∀ l, a l + ∑ g ∈ range l, S g ≤ crossSum (kpow U l) x x := by
    intro l
    have h := barycentric_telescope hU x it hit l 0 0
    simp only [zero_add] at h
    have e0 : crossSum (kpow U 0) x (it l) = a l := by
      simp only [crossSum, kpow_zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, a]
    rw [e0] at h
    exact h
  set E := kernelEnergy (ustar U s θ) x with hEdef
  have hUs := ustar_isSymStoch hU s hθ0.le hθ1.le
  have hE0 : 0 ≤ E := by
    rw [hEdef, kernelEnergy]
    exact div_nonneg (crossSum_nonneg hUs.1 x x) hNpos.le
  have eE : N * E = (1 - θ) * crossSum (kpow U s) x x +
      θ / ((s : ℝ) + 1) * ∑ j ∈ range (s + 1), crossSum (kpow U j) x x := by
    rw [hEdef, kernelEnergy, ← hN, mul_div_cancel₀ _ hNpos.ne']
    change crossSum (fun i k => (1 - θ) * kpow U s i k +
      θ / ((s : ℝ) + 1) * ∑ j ∈ range (s + 1), kpow U j i k) x x = _
    rw [crossSum_lin, crossSum_sum]
  -- lower bound on `N E`
  have hlow : (1 - θ) * ∑ g ∈ range s, S g + θ / ((s : ℝ) + 1) * ∑ j ∈ range (s + 1), a j ≤
      N * E := by
    rw [eE]
    have h1 : ∑ g ∈ range s, S g ≤ crossSum (kpow U s) x x := by
      have := h20 s; linarith [ha0 s]
    have h2 : ∑ j ∈ range (s + 1), a j ≤ ∑ j ∈ range (s + 1), crossSum (kpow U j) x x :=
      Finset.sum_le_sum fun j _ => by
        have := h20 j
        have : 0 ≤ ∑ g ∈ range j, S g := Finset.sum_nonneg fun g _ => hS0 g
        linarith
    have := mul_le_mul_of_nonneg_left h1 hθ1'.le
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ θ / ((s : ℝ) + 1))
    linarith
  -- midpoints
  let m : ℕ → V → X := fun g i => Cat0GeodesicSpace.seg (it g i) (it (g + 1) i) (1 / 2)
  let bm : ℕ → ℝ := fun g => ∑ i, dist (x i) (m g i) ^ 2
  have hbm : ∀ g, bm g ≤ (a g + a (g + 1)) / 2 := by
    intro g
    have : ∀ i ∈ (Finset.univ : Finset V), dist (x i) (m g i) ^ 2 ≤
        (dist (x i) (it g i) ^ 2 + dist (x i) (it (g + 1) i) ^ 2) / 2 := by
      intro i _
      have h := Cat0GeodesicSpace.cat0_ineq (x i) (it g i) (it (g + 1) i)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have := sq_nonneg (dist (it g i) (it (g + 1) i))
      simp only [m]
      linarith
    calc bm g ≤ ∑ i, (dist (x i) (it g i) ^ 2 + dist (x i) (it (g + 1) i) ^ 2) / 2 :=
          Finset.sum_le_sum this
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hbmsum : ∑ g ∈ range s, bm g ≤ ∑ j ∈ range (s + 1), a j := by
    have h1 : ∑ g ∈ range s, a g ≤ ∑ j ∈ range (s + 1), a j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ s))
        fun j _ _ => ha0 j
    have h2 : ∑ g ∈ range s, a (g + 1) ≤ ∑ j ∈ range (s + 1), a j := by
      rw [Finset.sum_range_succ' a s]; linarith [ha0 0]
    calc ∑ g ∈ range s, bm g ≤ ∑ g ∈ range s, (a g + a (g + 1)) / 2 :=
          Finset.sum_le_sum fun g _ => hbm g
      _ = (∑ g ∈ range s, a g + ∑ g ∈ range s, a (g + 1)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ _ := by linarith
  have hcomb : ∑ g ∈ range s, ((1 - θ) * S g + θ / (2 * s) * bm g) ≤
      ∑ _g ∈ range s, N * E / s := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have ha : 0 ≤ ∑ j ∈ range (s + 1), a j := Finset.sum_nonneg fun j _ => ha0 j
    have hc : θ / (2 * s) ≤ θ / ((s : ℝ) + 1) :=
      div_le_div_of_nonneg_left hθ0.le (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left hbmsum (by positivity : (0 : ℝ) ≤ θ / (2 * s))
    have := mul_le_mul_of_nonneg_right hc ha
    linarith
  obtain ⟨g, -, hg⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega)) hcomb
  have hSg : S g ≤ N * E / (s * (1 - θ)) := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ θ / (2 * s)) (Finset.sum_nonneg
      (fun i (_ : i ∈ Finset.univ) => sq_nonneg (dist (x i) (m g i))))
    rw [le_div_iff₀ (by positivity)]
    have h := hg
    simp only [bm] at h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hbmg : bm g ≤ 2 * (N * E) / θ := by
    have := mul_nonneg hθ1'.le (hS0 g)
    rw [le_div_iff₀ hθ0]
    have h := hg
    rw [le_div_iff₀ (by positivity)] at h
    have e : θ / (2 * s) * bm g * s = bm g * θ / 2 := by field_simp
    nlinarith
  -- midpoint energy (19) with `u = 0`
  have h19 := (walk_midpoint_energy_eq19 (inferInstance : Nonempty V) U hU (it g) (it (g + 1))
    (hit g) (u := 0) (fun i => hU.1 i i)).2
  simp only [zero_mul, add_zero] at h19
  have hpm : pairVar (m g) ≤ γ * E / (s * (1 - θ)) := by
    have h1 := hcomp (m g)
    have h2 : kernelEnergy U (m g) ≤ S g / N := h19
    have h3 : S g / N ≤ E / (s * (1 - θ)) := by
      rw [div_le_iff₀ hNpos]
      calc S g ≤ N * E / (s * (1 - θ)) := hSg
        _ = E / (s * (1 - θ)) * N := by ring
    calc pairVar (m g) ≤ γ * kernelEnergy U (m g) := h1
      _ ≤ γ * (E / (s * (1 - θ))) := mul_le_mul_of_nonneg_left (h2.trans h3) hγ
      _ = _ := by ring
  have hmsd : meanSqDist x (m g) ≤ 2 * E / θ := by
    change bm g / N ≤ 2 * E / θ
    rw [div_le_iff₀ hNpos]
    calc bm g ≤ 2 * (N * E) / θ := hbmg
      _ = 2 * E / θ * N := by ring
  have k1 : 2 * Real.sqrt (meanSqDist x (m g)) ≤ Real.sqrt (8 / θ) * Real.sqrt E := by
    rw [← Real.sqrt_mul (by positivity)]
    have e : 2 * Real.sqrt (meanSqDist x (m g)) = Real.sqrt (4 * meanSqDist x (m g)) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e]
    apply Real.sqrt_le_sqrt
    calc 4 * meanSqDist x (m g) ≤ 4 * (2 * E / θ) := by linarith
      _ = 8 / θ * E := by ring
  have hq : 0 ≤ γ / (s * (1 - θ)) := div_nonneg hγ (by positivity)
  have k2 : Real.sqrt (pairVar (m g)) ≤ Real.sqrt (γ / (s * (1 - θ))) * Real.sqrt E := by
    rw [← Real.sqrt_mul hq]
    apply Real.sqrt_le_sqrt
    calc pairVar (m g) ≤ γ * E / (s * (1 - θ)) := hpm
      _ = γ / (s * (1 - θ)) * E := by ring
  calc pairVar x ≤ (2 * Real.sqrt (meanSqDist x (m g)) + Real.sqrt (pairVar (m g))) ^ 2 :=
        pairVar_le_proj x (m g)
    _ ≤ (Real.sqrt (8 / θ) * Real.sqrt E + Real.sqrt (γ / (s * (1 - θ))) * Real.sqrt E) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (add_le_add k1 k2) 2
    _ = (Real.sqrt (8 / θ) + Real.sqrt (γ / (s * (1 - θ)))) ^ 2 * Real.sqrt E ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hE0]

/-! ### Arc pairings and lifting through copies (`walks.md §4`) -/

/-- Symmetric integer arc counts with constant row sums `R` are realised by an involution on
`V × Fin R` whose fibre counts are `C`. -/
theorem exists_arc_pairing {V : Type*} [Fintype V] [DecidableEq V] (C : V → V → ℕ) (R : ℕ)
    (hsymm : ∀ v w, C v w = C w v) (hrow : ∀ v, ∑ w, C v w = R) :
    ∃ σ : V × Fin R → V × Fin R, Function.Involutive σ ∧
      ∀ v w, (Finset.univ.filter (fun k : Fin R => (σ (v, k)).1 = w)).card = C v w := by
  classical
  have hcard : ∀ v, Fintype.card (Σ w, Fin (C v w)) = R := by
    intro v
    simp [Fintype.card_sigma, hrow v]
  let e : ∀ v, Fin R ≃ Σ w, Fin (C v w) := fun v => (Fintype.equivFinOfCardEq (hcard v)).symm
  let swap : (Σ v, Σ w, Fin (C v w)) → (Σ v, Σ w, Fin (C v w)) :=
    fun p => ⟨p.2.1, p.1, Fin.cast (hsymm p.1 p.2.1) p.2.2⟩
  have hswap : ∀ p, swap (swap p) = p := by
    rintro ⟨v, w, j⟩
    simp [swap]
  let E : V × Fin R ≃ Σ v, Σ w, Fin (C v w) :=
    (Equiv.sigmaEquivProd V (Fin R)).symm.trans (Equiv.sigmaCongrRight e)
  refine ⟨fun a => E.symm (swap (E a)), fun a => ?_, fun v w => ?_⟩
  · simp only [Equiv.apply_symm_apply, hswap, Equiv.symm_apply_apply]
  · have h1 : ∀ k, (E.symm (swap (E (v, k)))).1 = (e v k).1 := fun k => rfl
    simp only [h1]
    rw [Finset.card_filter]
    rw [show (∑ k : Fin R, if (e v k).1 = w then 1 else 0) =
        ∑ p : Σ w', Fin (C v w'), if p.1 = w then 1 else 0 from
      Equiv.sum_comp (e v) (fun p => if p.1 = w then 1 else 0)]
    rw [Fintype.sum_sigma,
      Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ w) h)]
    simp

/-- Mean squared distance satisfies a three-step triangle inequality. -/
theorem meanSqDist_le_three {X W : Type*} [PseudoMetricSpace X] [Fintype W] (p q r t : W → X) :
    meanSqDist p q ≤ (Real.sqrt (meanSqDist p r) + Real.sqrt (meanSqDist r t) +
      Real.sqrt (meanSqDist t q)) ^ 2 := by
  have key := sum_sq_le_of_le_three (Finset.univ : Finset W)
    (fun _ => 1 / (Fintype.card W : ℝ))
    (fun a => dist (p a) (q a)) (fun a => dist (p a) (r a)) (fun a => dist (r a) (t a))
    (fun a => dist (t a) (q a)) (fun _ _ => by positivity) (fun _ _ => dist_nonneg)
    (fun a _ => by
      have h1 := dist_triangle (p a) (r a) (q a)
      have h2 := dist_triangle (r a) (t a) (q a)
      linarith)
  have e : ∀ f g : W → X, ∑ a, 1 / (Fintype.card W : ℝ) * dist (f a) (g a) ^ 2 =
      meanSqDist f g := by
    intro f g
    rw [meanSqDist, ← Finset.mul_sum]
    ring
  simp only [e] at key
  exact key

/-- Reindexing a mean squared distance along a bijection. -/
theorem meanSqDist_comp_perm {X W : Type*} [PseudoMetricSpace X] [Fintype W] (σ : W → W)
    (hσ : Function.Involutive σ) (f g : W → X) :
    meanSqDist (fun a => f (σ a)) (fun a => g (σ a)) = meanSqDist f g := by
  rw [meanSqDist, meanSqDist]
  congr 1
  exact Equiv.sum_comp hσ.toPerm (fun a => dist (f a) (g a) ^ 2)

/-- Lifting through copies: for a placement `y` on `V × Fin R`, centres `x`, and a matching
involution `σ` with fibre counts `C`, if `C / R` has comparison `β` then
`√V(y) ≤ 2 (1 + √β) √μ + √β √J` (movement `μ`, matching energy `J`). -/
theorem pairVar_lift {X V : Type*} [PseudoMetricSpace X] [Fintype V] [DecidableEq V] {R : ℕ}
    (σ : V × Fin R → V × Fin R) (hσ : Function.Involutive σ) (C : V → V → ℕ)
    (hC : ∀ v w, (Finset.univ.filter (fun k : Fin R => (σ (v, k)).1 = w)).card = C v w)
    {β : ℝ} (hβ : 0 ≤ β)
    (hcomp : ∀ x : V → X, pairVar x ≤ β * kernelEnergy (fun v w => (C v w : ℝ) / R) x)
    (y : V × Fin R → X) (x : V → X) :
    pairVar y ≤ (2 * (1 + Real.sqrt β) * Real.sqrt (meanSqDist y (fun a => x a.1)) +
      Real.sqrt β * Real.sqrt (meanSqDist y (fun a => y (σ a)))) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    have : pairVar y = 0 := by simp [pairVar]
    rw [this]
    positivity
  set μ := meanSqDist y (fun a => x a.1) with hμ
  set J := meanSqDist y (fun a => y (σ a)) with hJ
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  -- pair variance of the centres, repeated `R` times
  have hpv : pairVar (fun a : V × Fin R => x a.1) = pairVar x := by
    simp only [pairVar, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Fintype.card_prod]
    rw [← Finset.mul_sum]
    simp_rw [← Finset.mul_sum]
    push_cast
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
    · simp [hV]
    · have : (Fintype.card V : ℝ) ≠ 0 := by positivity
      field_simp
  -- kernel energy of the centres via the matching
  have hE : kernelEnergy (fun v w => (C v w : ℝ) / R) x =
      meanSqDist (fun a : V × Fin R => x a.1) (fun a => x (σ a).1) := by
    have hfib : ∀ v, ∑ k : Fin R, dist (x v) (x (σ (v, k)).1) ^ 2 =
        ∑ w, (C v w : ℝ) * dist (x v) (x w) ^ 2 := by
      intro v
      rw [← Finset.sum_fiberwise Finset.univ (fun k : Fin R => (σ (v, k)).1)
        (fun k => dist (x v) (x (σ (v, k)).1) ^ 2)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]),
        Finset.sum_const, hC, nsmul_eq_mul]
    simp only [kernelEnergy, meanSqDist, Fintype.sum_prod_type, hfib, Fintype.card_prod,
      Fintype.card_fin]
    push_cast
    have e3 : ∀ v, ∑ w, (C v w : ℝ) / R * dist (x v) (x w) ^ 2 =
        (∑ w, (C v w : ℝ) * dist (x v) (x w) ^ 2) / R := fun v => by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [Finset.sum_congr rfl fun v _ => e3 v, ← Finset.sum_div, div_div, mul_comm (R : ℝ)]
  have hEle : kernelEnergy (fun v w => (C v w : ℝ) / R) x ≤
      (2 * Real.sqrt μ + Real.sqrt J) ^ 2 := by
    rw [hE]
    have h3 := meanSqDist_le_three (fun a : V × Fin R => x a.1) (fun a => x (σ a).1) y
      (fun a => y (σ a))
    have e1 : meanSqDist (fun a : V × Fin R => x a.1) y = μ := by
      rw [hμ, meanSqDist, meanSqDist]
      simp_rw [dist_comm (x _)]
    have e2 : meanSqDist (fun a => y (σ a)) (fun a => x (σ a).1) = μ :=
      meanSqDist_comp_perm σ hσ y (fun a => x a.1)
    rw [e1, e2] at h3
    calc _ ≤ _ := h3
      _ = _ := by ring
  have hsq : Real.sqrt (pairVar x) ≤ Real.sqrt β * (2 * Real.sqrt μ + Real.sqrt J) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt μ + Real.sqrt J),
      ← Real.sqrt_mul hβ]
    exact Real.sqrt_le_sqrt ((hcomp x).trans (mul_le_mul_of_nonneg_left hEle hβ))
  calc pairVar y ≤ (2 * Real.sqrt μ + Real.sqrt (pairVar (fun a : V × Fin R => x a.1))) ^ 2 :=
        pairVar_le_proj y _
    _ ≤ (2 * Real.sqrt μ + Real.sqrt β * (2 * Real.sqrt μ + Real.sqrt J)) ^ 2 := by
        rw [hpv]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = _ := by ring

/-- Two-term Cauchy–Schwarz: `(a √P + b √Q)² ≤ (a²/α + b²/β)(α P + β Q)`. -/
theorem sq_add_sqrt_le {a b P Q α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (a * Real.sqrt P + b * Real.sqrt Q) ^ 2 ≤ (a ^ 2 / α + b ^ 2 / β) * (α * P + β * Q) := by
  obtain ⟨p, hp0, rfl⟩ : ∃ p, 0 ≤ p ∧ P = p ^ 2 := ⟨Real.sqrt P, Real.sqrt_nonneg _,
    (Real.sq_sqrt hP).symm⟩
  obtain ⟨q, hq0, rfl⟩ : ∃ q, 0 ≤ q ∧ Q = q ^ 2 := ⟨Real.sqrt Q, Real.sqrt_nonneg _,
    (Real.sq_sqrt hQ).symm⟩
  rw [Real.sqrt_sq hp0, Real.sqrt_sq hq0, div_add_div _ _ hα.ne' hβ.ne', div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos hα hβ)]
  nlinarith [sq_nonneg (a * β * q - b * α * p)]

/-! ### Ball growth bound for row supports -/

open Classical in
/-- Support of row `v` of a kernel. -/
noncomputable def kNbr {V : Type*} [Fintype V] (U : V → V → ℝ) (v : V) : Finset V :=
  Finset.univ.filter (fun w => U v w ≠ 0)

open Classical in
/-- Ball of radius `r` around `v` in the support graph of `U`. -/
noncomputable def kBall {V : Type*} [Fintype V] (U : V → V → ℝ) (v : V) : ℕ → Finset V
  | 0 => {v}
  | r + 1 => kBall U v r ∪ (kBall U v r).biUnion (kNbr U)

theorem mem_kNbr {V : Type*} [Fintype V] (U : V → V → ℝ) (v w : V) :
    w ∈ kNbr U v ↔ U v w ≠ 0 := by
  simp [kNbr]

theorem mem_kBall_zero {V : Type*} [Fintype V] (U : V → V → ℝ) (v w : V) :
    w ∈ kBall U v 0 ↔ w = v := by
  simp [kBall]

theorem mem_kBall_succ {V : Type*} [Fintype V] (U : V → V → ℝ) (v w : V) (r : ℕ) :
    w ∈ kBall U v (r + 1) ↔ w ∈ kBall U v r ∨ ∃ u ∈ kBall U v r, w ∈ kNbr U u := by
  simp [kBall]

theorem kBall_subset_succ {V : Type*} [Fintype V] (U : V → V → ℝ) (v : V) (r : ℕ) :
    kBall U v r ⊆ kBall U v (r + 1) := fun w hw => (mem_kBall_succ U v w r).2 (Or.inl hw)

theorem kBall_mono {V : Type*} [Fintype V] (U : V → V → ℝ) (v : V) {r r' : ℕ} (h : r ≤ r') :
    kBall U v r ⊆ kBall U v r' :=
  (monotone_nat_of_le_succ (fun n => kBall_subset_succ U v n)) h

theorem mem_kBall_of_kpow_ne_zero {V : Type*} [Fintype V] [DecidableEq V] (U : V → V → ℝ)
    (v : V) (j : ℕ) : ∀ w, kpow U j v w ≠ 0 → w ∈ kBall U v j := by
  induction j with
  | zero =>
    intro w h
    rw [kpow_zero_apply] at h
    rw [mem_kBall_zero]
    split_ifs at h with hvw
    · exact hvw.symm
    · exact absurd rfl h
  | succ j ih =>
    intro w h
    rw [kpow_succ_apply] at h
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [mul_ne_zero_iff] at hm
    exact (mem_kBall_succ U v w j).2 (Or.inr ⟨m, ih m hm.1, (mem_kNbr U m w).2 hm.2⟩)

/-- Ball growth in a symmetric support graph of degree at most `5`:
`3 |B_r| + 2 ≤ 5 · 4^r`. -/
theorem kBall_card {V : Type*} [Fintype V] (U : V → V → ℝ) (hsym : ∀ i j, U i j = U j i)
    (hdeg : ∀ u, (kNbr U u).card ≤ 5) (v : V) (r : ℕ) :
    3 * (kBall U v r).card + 2 ≤ 5 * 4 ^ r := by
  classical
  have hsph : ∀ r, (kBall U v (r + 1) \ kBall U v r).card ≤ 5 * 4 ^ r := by
    intro r
    induction r with
    | zero =>
      refine (Finset.card_le_card ?_).trans (by simpa using hdeg v)
      intro w hw
      rw [Finset.mem_sdiff, mem_kBall_succ] at hw
      obtain ⟨h1 | ⟨u, hu, hwu⟩, h2⟩ := hw
      · exact absurd h1 h2
      · rw [mem_kBall_zero] at hu
        rw [← hu]
        exact hwu
    | succ r ih =>
      have hcover : kBall U v (r + 1 + 1) \ kBall U v (r + 1) ⊆
          (kBall U v (r + 1) \ kBall U v r).biUnion
            (fun u => kNbr U u \ kBall U v (r + 1)) := by
        intro w hw
        rw [Finset.mem_sdiff] at hw
        rw [Finset.mem_biUnion]
        obtain ⟨h1, h2⟩ := hw
        rcases (mem_kBall_succ U v w (r + 1)).1 h1 with h | ⟨u, hu, hwu⟩
        · exact absurd h h2
        · refine ⟨u, Finset.mem_sdiff.2 ⟨hu, fun hu' => h2 ?_⟩, Finset.mem_sdiff.2 ⟨hwu, h2⟩⟩
          exact (mem_kBall_succ U v w r).2 (Or.inr ⟨u, hu', hwu⟩)
      have hloc : ∀ u ∈ kBall U v (r + 1) \ kBall U v r,
          (kNbr U u \ kBall U v (r + 1)).card ≤ 4 := by
        intro u hu
        rw [Finset.mem_sdiff] at hu
        rcases (mem_kBall_succ U v u r).1 hu.1 with h | ⟨u', hu', huu'⟩
        · exact absurd h hu.2
        · have hu'n : u' ∈ kNbr U u := by
            rw [mem_kNbr] at huu' ⊢
            rwa [hsym]
          have hsub : kNbr U u \ kBall U v (r + 1) ⊆ (kNbr U u).erase u' := by
            intro w hw
            rw [Finset.mem_sdiff] at hw
            rw [Finset.mem_erase]
            refine ⟨fun h => hw.2 ?_, hw.1⟩
            rw [h]
            exact kBall_subset_succ U v r hu'
          calc _ ≤ ((kNbr U u).erase u').card := Finset.card_le_card hsub
            _ = (kNbr U u).card - 1 := Finset.card_erase_of_mem hu'n
            _ ≤ 4 := by have := hdeg u; omega
      calc _ ≤ _ := Finset.card_le_card hcover
        _ ≤ ∑ u ∈ (kBall U v (r + 1) \ kBall U v r), (kNbr U u \ kBall U v (r + 1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ (kBall U v (r + 1) \ kBall U v r), 4 := Finset.sum_le_sum hloc
        _ = 4 * (kBall U v (r + 1) \ kBall U v r).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 4 * (5 * 4 ^ r) := Nat.mul_le_mul_left 4 ih
        _ = 5 * 4 ^ (r + 1) := by ring
  induction r with
  | zero => simp [kBall]
  | succ r ih =>
    have h1 := Finset.card_sdiff_add_card_eq_card (kBall_subset_succ U v r)
    have h2 := hsph r
    rw [pow_succ]
    omega

/-- Row supports of `U_*` lie in balls of radius `s`, hence have at most `2 · 4^s` points. -/
theorem ustar_support {V : Type*} [Fintype V] [DecidableEq V] (U : V → V → ℝ)
    (hsym : ∀ i j, U i j = U j i) (hdeg : ∀ u, (kNbr U u).card ≤ 5) (s : ℕ) (θ : ℝ) (v : V) :
    ∃ S : Finset V, S.card ≤ 2 * 4 ^ s ∧ ∀ w, ustar U s θ v w ≠ 0 → w ∈ S := by
  refine ⟨kBall U v s, ?_, fun w hw => ?_⟩
  · have := kBall_card U hsym hdeg v s
    omega
  · by_contra hns
    apply hw
    have hz : ∀ j ≤ s, kpow U j v w = 0 := by
      intro j hj
      by_contra hne
      exact hns (kBall_mono U v hj (mem_kBall_of_kpow_ne_zero U v j w hne))
    simp only [ustar, hz s le_rfl, mul_zero, zero_add]
    rw [Finset.sum_eq_zero fun j hj => hz j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
      mul_zero]

/-! ### Symmetric integer rounding (`walks.md §4`) -/

/-- Symmetric upward rounding of `(1 - θ) M W` with diagonal filling to row sum `M`. -/
theorem exists_rounding {V : Type*} [Fintype V] (W : V → V → ℝ)
    (hW : IsSymStoch W) {M : ℕ} (hM : 0 < M) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hsupp : ∀ v, ∃ S : Finset V, (S.card : ℝ) ≤ θ * M ∧ ∀ w, W v w ≠ 0 → w ∈ S) :
    ∃ C : V → V → ℕ, (∀ v w, C v w = C w v) ∧ (∀ v, ∑ w, C v w = M) ∧
      ∀ v w, v ≠ w → (1 - θ) * W v w ≤ (C v w : ℝ) / M := by
  classical
  let r : V → V → ℕ := fun v w => ⌈(1 - θ) * M * W v w⌉₊
  have hrs : ∀ v w, r v w = r w v := fun v w => by simp only [r, hW.2.1 v w]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum : ∀ v, ∑ w ∈ Finset.univ.erase v, r v w ≤ M := by
    intro v
    obtain ⟨S, hS, hSW⟩ := hsupp v
    have h1 : ∀ w, (r v w : ℝ) ≤ (1 - θ) * M * W v w + (if w ∈ S then 1 else 0) := by
      intro w
      have hnn : 0 ≤ (1 - θ) * M * W v w :=
        mul_nonneg (mul_nonneg (by linarith) hMR.le) (hW.1 v w)
      by_cases hw : W v w = 0
      · simp only [r, hw, mul_zero, Nat.ceil_zero, Nat.cast_zero, zero_add]
        split_ifs <;> norm_num
      · rw [if_pos (hSW w hw)]
        exact (Nat.ceil_lt_add_one hnn).le
    have h2 : ((∑ w ∈ Finset.univ.erase v, r v w : ℕ) : ℝ) ≤
        ∑ w, ((1 - θ) * M * W v w + (if w ∈ S then 1 else 0)) := by
      push_cast
      calc ∑ w ∈ Finset.univ.erase v, (r v w : ℝ) ≤ ∑ w, (r v w : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => Nat.cast_nonneg _
        _ ≤ _ := Finset.sum_le_sum fun w _ => h1 w
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hW.2.2 v, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter] at h2
    have : ((∑ w ∈ Finset.univ.erase v, r v w : ℕ) : ℝ) ≤ M := by
      calc _ ≤ _ := h2
        _ ≤ (1 - θ) * M * 1 + θ * M := by linarith
        _ = M := by ring
    exact_mod_cast this
  refine ⟨fun v w => if v = w then M - ∑ w' ∈ Finset.univ.erase v, r v w' else r v w,
    fun v w => ?_, fun v => ?_, fun v w hvw => ?_⟩
  · by_cases h : v = w
    · subst h; rfl
    · simp only [h, if_false, Ne.symm h, hrs v w]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    dsimp only
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl fun w hw => if_neg (Finset.ne_of_mem_erase hw).symm]
    exact Nat.sub_add_cancel (hsum v)
  · simp only [hvw, if_false]
    rw [le_div_iff₀ hMR]
    calc (1 - θ) * W v w * M = (1 - θ) * M * W v w := by ring
      _ ≤ _ := Nat.le_ceil _

/-- Off-diagonal domination transfers kernel energies. -/
theorem kernelEnergy_le_of_offdiag {X V : Type*} [PseudoMetricSpace X] [Fintype V]
    (K L : V → V → ℝ) (c : ℝ) (h : ∀ v w, v ≠ w → c * K v w ≤ L v w) (x : V → X) :
    c * kernelEnergy K x ≤ kernelEnergy L x := by
  rw [kernelEnergy, kernelEnergy, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hvw : v = w
  · subst hvw; simp
  · have := h v w hvw
    calc c * (K v w * dist (x v) (x w) ^ 2) = c * K v w * dist (x v) (x w) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-! ### One amplification stage (`walks.md §4`, proof of (21)) -/

/-- Comparison constant of the rounded averaged walk `U'`, with `θ = 1/b`. -/
noncomputable def stepBeta (γ : ℝ) (s b : ℕ) : ℝ :=
  (Real.sqrt (8 / (1 / (b : ℝ))) + Real.sqrt (γ / (s * (1 - 1 / (b : ℝ))))) ^ 2 /
    (1 - 1 / (b : ℝ))

/-- The comparison recursion `F(γ) = 4κ(1 + √β)²/(1 - ξ) + β/ξ` with `ξ = 1/b`. -/
noncomputable def stepConst (κ γ : ℝ) (s b : ℕ) : ℝ :=
  4 * κ / (1 - 1 / (b : ℝ)) * (1 + Real.sqrt (stepBeta γ s b)) ^ 2 + b * stepBeta γ s b

theorem deg4_energy_nonneg {M : ℕ} (G : Deg4Graph M) (T : TestSpace) (y : Fin M → T.Carrier) :
    0 ≤ G.energy T y := by
  unfold Deg4Graph.energy
  split_ifs
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg ?_ (sq_nonneg _)) (Nat.cast_nonneg _)
    unfold Deg4Graph.kernel
    positivity

/-- One stage: from a regular symmetric walk on `V` with comparison `γ`, build a regular walk on
`V × Fin M` (copies of the frozen graph `G` plus a matching involution realising the rounded
`U_*`) with comparison `F(γ)`. -/
theorem stage_step {V : Type} [Fintype V] [Nonempty V]
    {d₀ : ℕ} (hd₀ : 0 < d₀) (C : V → V → ℕ) (hCs : ∀ v w, C v w = C w v)
    (hCr : ∀ v, ∑ w, C v w = d₀)
    (hCn : ∀ v, ∃ S : Finset V, S.card ≤ 5 ∧ ∀ w, C v w ≠ 0 → w ∈ S)
    {γ : ℝ} (hγ : 0 ≤ γ) (hcomp : HasComp (fun v w => (C v w : ℝ) / d₀) γ)
    {M : ℕ} (G : Deg4Graph M) {κ : ℝ} (hκ : 0 ≤ κ)
    (hG : ∀ (T : TestSpace) (y : Fin M → T.Carrier),
      (⨅ z : T.Carrier, (∑ i : Fin M,
        @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist z (y i) ^ 2) / (M : ℝ)) ≤
      κ * G.energy T y)
    {s : ℕ} (hs : 1 ≤ s) {b : ℕ} (hb : 2 ≤ b) (hsupp : 2 * 4 ^ s * b ≤ M) :
    ∃ C₂ : V × Fin M → V × Fin M → ℕ, (∀ a a', C₂ a a' = C₂ a' a) ∧
      (∀ a, ∑ a', C₂ a a' = 4 * b) ∧
      (∀ a, ∃ S : Finset (V × Fin M), S.card ≤ 5 ∧ ∀ a', C₂ a a' ≠ 0 → a' ∈ S) ∧
      HasComp (fun a a' => (C₂ a a' : ℝ) / ((4 * b : ℕ) : ℝ)) (stepConst κ γ s b) := by
  classical
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hsupp
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set θ : ℝ := 1 / (b : ℝ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hq : 0 < 1 - θ := by linarith
  set U : V → V → ℝ := fun v w => (C v w : ℝ) / d₀ with hUdef
  have hd₀R : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
  have hU : IsSymStoch U := by
    refine ⟨fun v w => by positivity, fun v w => by simp only [U, hCs v w], fun v => ?_⟩
    simp only [U]
    rw [← Finset.sum_div, ← Nat.cast_sum, hCr v, div_self hd₀R.ne']
  have hUn : ∀ v, (kNbr U v).card ≤ 5 := by
    intro v
    obtain ⟨S, hS, hSC⟩ := hCn v
    refine le_trans (Finset.card_le_card fun w hw => hSC w ?_) hS
    rw [mem_kNbr] at hw
    intro h0
    apply hw
    simp [U, h0]
  set W := ustar U s θ with hWdef
  have hW : IsSymStoch W := ustar_isSymStoch hU s hθ0.le hθ1.le
  have hWsupp : ∀ v, ∃ S : Finset V, (S.card : ℝ) ≤ θ * M ∧ ∀ w, W v w ≠ 0 → w ∈ S := by
    intro v
    obtain ⟨S, hS, hSW⟩ := ustar_support U hU.2.1 hUn s θ v
    refine ⟨S, ?_, hSW⟩
    have h1 : ((2 * 4 ^ s * b : ℕ) : ℝ) ≤ M := by exact_mod_cast hsupp
    have h2 : (S.card : ℝ) ≤ 2 * 4 ^ s := by exact_mod_cast hS
    push_cast at h1
    rw [hθ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨C', hC's, hC'r, hC'b⟩ := exists_rounding W hW hM hθ1.le hWsupp
  -- comparison of the rounded walk
  set β := stepBeta γ s b with hβdef
  have hβeq : β = (Real.sqrt (8 / θ) + Real.sqrt (γ / (s * (1 - θ)))) ^ 2 / (1 - θ) := by
    rw [hβdef, stepBeta]
  have hβ0 : 0 ≤ β := by
    rw [hβeq]
    exact div_nonneg (sq_nonneg _) hq.le
  have hcomp' : HasComp (fun v w => (C' v w : ℝ) / M) β := by
    intro T x
    let _ : Cat0GeodesicSpace T.Carrier := geomToWalksCat0 T.cat0
    have : CompleteSpace T.Carrier := T.complete
    have h1 := ustar_comparison (X := T.Carrier) hU hγ (fun y => hcomp T y) hs hθ0 hθ1 x
    have h2 := kernelEnergy_le_of_offdiag W (fun v w => (C' v w : ℝ) / M) (1 - θ)
      (fun v w hvw => hC'b v w hvw) x
    refine h1.trans ?_
    rw [hβeq]
    calc (Real.sqrt (8 / θ) + Real.sqrt (γ / (s * (1 - θ)))) ^ 2 * kernelEnergy W x
        = (Real.sqrt (8 / θ) + Real.sqrt (γ / (s * (1 - θ)))) ^ 2 / (1 - θ) *
          ((1 - θ) * kernelEnergy W x) := by rw [← mul_assoc, div_mul_cancel₀ _ hq.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg _) hq.le)
  obtain ⟨σ, hσ, hσC⟩ := exists_arc_pairing C' M hC's hC'r
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  let C₂ : V × Fin M → V × Fin M → ℕ := fun a a' =>
    b' * (if a.1 = a'.1 then G.adjCount a.2 a'.2 else 0) + 4 * (if σ a = a' then 1 else 0)
  have hσeq : ∀ a a', σ a = a' → σ a' = a := fun a a' h => by rw [← h, hσ a]
  refine ⟨C₂, fun a a' => ?_, fun a => ?_, fun a => ?_, ?_⟩
  · -- symmetry
    simp only [C₂]
    congr 2
    · by_cases h : a.1 = a'.1
      · rw [if_pos h, if_pos h.symm, G.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    · by_cases h : σ a = a'
      · rw [if_pos h, if_pos (hσeq a a' h)]
      · rw [if_neg h, if_neg (fun h' => h (hσeq a' a h'))]
  · -- row sums
    have e1 : ∑ a' : V × Fin M, (if σ a = a' then 1 else 0) = 1 := by simp
    have e2 : ∑ a' : V × Fin M, (if a.1 = a'.1 then G.adjCount a.2 a'.2 else 0) = 4 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact G.row_sum_four a.2
    simp only [C₂, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
    ring
  · -- support bound
    refine ⟨(Finset.univ.filter (fun i' => G.adjCount a.2 i' ≠ 0)).image (fun i' => (a.1, i')) ∪
      {σ a}, ?_, fun a' ha' => ?_⟩
    · have hf : (Finset.univ.filter (fun i' => G.adjCount a.2 i' ≠ 0)).card ≤ 4 := by
        calc _ = ∑ i' ∈ Finset.univ.filter (fun i' => G.adjCount a.2 i' ≠ 0), 1 := by
              rw [Finset.card_eq_sum_ones]
          _ ≤ ∑ i' ∈ Finset.univ.filter (fun i' => G.adjCount a.2 i' ≠ 0), G.adjCount a.2 i' :=
              Finset.sum_le_sum fun i' hi' =>
                Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi').2
          _ ≤ ∑ i', G.adjCount a.2 i' :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = 4 := G.row_sum_four a.2
      calc _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 4 + 1 := add_le_add (Finset.card_image_le.trans hf) (by simp)
    · rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      by_cases h1 : σ a = a'
      · exact Or.inr h1.symm
      · left
        by_cases h2 : a.1 = a'.1 ∧ G.adjCount a.2 a'.2 ≠ 0
        · exact ⟨a'.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.2⟩, Prod.ext h2.1 rfl⟩
        · exfalso
          apply ha'
          simp only [C₂, if_neg h1, mul_zero, add_zero]
          by_cases h3 : a.1 = a'.1
          · rw [if_pos h3]
            have : G.adjCount a.2 a'.2 = 0 := by
              by_contra h4
              exact h2 ⟨h3, h4⟩
            rw [this, mul_zero]
          · rw [if_neg h3, mul_zero]
  · -- comparison `F(γ)`
    intro T y
    let _ : Cat0GeodesicSpace T.Carrier := geomToWalksCat0 T.cat0
    have : CompleteSpace T.Carrier := T.complete
    have hNpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    set N : ℝ := (Fintype.card V : ℝ) with hN
    have hw1 : ∑ _i : Fin M, (1 / (M : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hbar : ∀ c : V, ∃ xc : T.Carrier,
        IsWeightedBarycenter (fun _ : Fin M => 1 / (M : ℝ)) (fun i => y (c, i)) xc :=
      fun c => exists_barycenter _ (fun _ => by positivity) hw1 _
    choose x hx using hbar
    let Ec : V → ℝ := fun c => G.energy T (fun i => y (c, i))
    have hEc0 : ∀ c, 0 ≤ Ec c := fun c => deg4_energy_nonneg G T _
    have hmov : ∀ c, (∑ i, dist (y (c, i)) (x c) ^ 2) / M ≤ κ * Ec c := by
      intro c
      refine le_trans ?_ (hG T (fun i => y (c, i)))
      have : Nonempty T.Carrier := ⟨x c⟩
      refine le_ciInf fun z => ?_
      have h := hx c z
      rw [← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div] at h
      simp_rw [dist_comm (y (c, _)) (x c)]
      exact h
    set I₀ : ℝ := (∑ c, Ec c) / N with hI₀
    set J₀ : ℝ := meanSqDist y (fun a => y (σ a)) with hJ₀
    set μ : ℝ := meanSqDist y (fun a => x a.1) with hμ
    have hμeq : μ = (∑ c, (∑ i, dist (y (c, i)) (x c) ^ 2) / M) / N := by
      rw [hμ, meanSqDist, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin]
      dsimp only
      push_cast
      rw [← hN, ← Finset.sum_div, div_div, mul_comm (M : ℝ) N]
    have hμle : μ ≤ κ * I₀ := by
      rw [hμeq, hI₀, mul_div_assoc', Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hmov c) hNpos.le
    have hI0 : 0 ≤ I₀ := div_nonneg (Finset.sum_nonneg fun c _ => hEc0 c) hNpos.le
    have hJ0 : 0 ≤ J₀ :=
      div_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _) (Nat.cast_nonneg _)
    -- energy identity `E = (1 - ξ) I₀ + ξ J₀`
    have hK : (fun a a' => (C₂ a a' : ℝ) / ((4 * (b' + 1) : ℕ) : ℝ)) =
        fun a a' => (1 - θ) * (if a.1 = a'.1 then (G.adjCount a.2 a'.2 : ℝ) / 4 else 0) +
          θ * (if σ a = a' then 1 else 0) := by
      funext a a'
      simp only [C₂, hθ]
      push_cast
      split_ifs <;> field_simp <;> ring
    have hK2 : crossSum (fun a a' => if σ a = a' then (1 : ℝ) else 0) y y =
        ∑ a, dist (y a) (y (σ a)) ^ 2 := by
      simp only [crossSum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    have hK1 : crossSum (fun a a' : V × Fin M =>
        if a.1 = a'.1 then (G.adjCount a.2 a'.2 : ℝ) / 4 else 0) y y = ∑ c, M * Ec c := by
      simp only [crossSum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      have e : ∀ i, ∑ a' : V × Fin M, (if (c, i).1 = a'.1 then
          (G.adjCount (c, i).2 a'.2 : ℝ) / 4 else 0) * dist (y (c, i)) (y a') ^ 2 =
          ∑ i', (G.adjCount i i' : ℝ) / 4 * dist (y (c, i)) (y (c, i')) ^ 2 := by
        intro i
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [Finset.sum_comm]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_congr rfl fun i _ => e i]
      simp only [Ec, Deg4Graph.energy, Deg4Graph.kernel, if_neg hM.ne']
      rw [mul_div_cancel₀ _ hMR.ne']
    have hEid : kernelEnergy (fun a a' => (C₂ a a' : ℝ) / ((4 * (b' + 1) : ℕ) : ℝ)) y =
        (1 - θ) * I₀ + θ * J₀ := by
      rw [hK]
      change crossSum _ y y / _ = _
      rw [crossSum_lin, hK1, hK2, hI₀, hJ₀, meanSqDist, Fintype.card_prod, Fintype.card_fin,
        ← Finset.mul_sum]
      push_cast
      rw [← hN]
      field_simp
    have hlift := pairVar_lift (X := T.Carrier) σ hσ C' hσC hβ0 (fun x' => hcomp' T x') y x
    have hsqμ : Real.sqrt μ ≤ Real.sqrt κ * Real.sqrt I₀ := by
      rw [← Real.sqrt_mul hκ]
      exact Real.sqrt_le_sqrt hμle
    refine hlift.trans ?_
    rw [hEid]
    calc (2 * (1 + Real.sqrt β) * Real.sqrt μ + Real.sqrt β * Real.sqrt J₀) ^ 2
        ≤ ((2 * (1 + Real.sqrt β) * Real.sqrt κ) * Real.sqrt I₀ +
            Real.sqrt β * Real.sqrt J₀) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          have := mul_le_mul_of_nonneg_left hsqμ (by positivity : 0 ≤ 2 * (1 + Real.sqrt β))
          linarith
      _ ≤ ((2 * (1 + Real.sqrt β) * Real.sqrt κ) ^ 2 / (1 - θ) + Real.sqrt β ^ 2 / θ) *
          ((1 - θ) * I₀ + θ * J₀) := sq_add_sqrt_le hq hθ0 hI0 hJ0
      _ = _ := by
          rw [stepConst, ← hβdef, ← hθ, mul_pow, mul_pow, Real.sq_sqrt hκ, Real.sq_sqrt hβ0, hθ]
          field_simp
          ring

/-! ### Fixed point of the comparison recursion and the iteration -/

/-- A quadratic recursion with leading coefficient `< 1` has a finite fixed point bound. -/
theorem exists_quadratic_fixed (K₁ K₂ c₀ c₁ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hρ : (K₁ + K₂) * c₁ ^ 2 < 1) :
    ∃ r : ℝ, 1 ≤ r ∧ K₁ * (1 + c₀ + c₁ * r) ^ 2 + K₂ * (c₀ + c₁ * r) ^ 2 ≤ r ^ 2 := by
  set ρ := (K₁ + K₂) * c₁ ^ 2 with hρdef
  set B := 2 * c₁ * (K₁ * (1 + c₀) + K₂ * c₀) with hB
  set Cc := K₁ * (1 + c₀) ^ 2 + K₂ * c₀ ^ 2 with hCc
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ Cc := by positivity
  have h1ρ : 0 < 1 - ρ := by linarith
  have hq0 : 0 ≤ (B + Cc) / (1 - ρ) := div_nonneg (by linarith) h1ρ.le
  refine ⟨(B + Cc) / (1 - ρ) + 1, by linarith, ?_⟩
  set r := (B + Cc) / (1 - ρ) + 1 with hr
  have hr1 : 1 ≤ r := by linarith
  have hkey : (1 - ρ) * (r - 1) = B + Cc := by
    rw [hr]
    field_simp
    ring
  have expand : K₁ * (1 + c₀ + c₁ * r) ^ 2 + K₂ * (c₀ + c₁ * r) ^ 2 = ρ * r ^ 2 + B * r + Cc := by
    rw [hρdef, hB, hCc]
    ring
  have h2 : (1 - ρ) * r ^ 2 = (B + Cc) * r + (1 - ρ) * r := by
    rw [← hkey]
    ring
  rw [expand]
  nlinarith [mul_nonneg hC0 (sub_nonneg.2 hr1), mul_nonneg h1ρ.le (zero_le_one.trans hr1)]

/-- `√β = c₀ + c₁ √γ` for the rounded comparison constant `β = stepBeta γ s b`. -/
theorem sqrt_stepBeta {γ : ℝ} (hγ : 0 ≤ γ) (s b : ℕ) (hb : 2 ≤ b) :
    Real.sqrt (stepBeta γ s b) = Real.sqrt (8 / (1 / (b : ℝ))) / Real.sqrt (1 - 1 / (b : ℝ)) +
      1 / (Real.sqrt (s * (1 - 1 / (b : ℝ))) * Real.sqrt (1 - 1 / (b : ℝ))) * Real.sqrt γ := by
  rw [stepBeta, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_div hγ]
  ring

/-- Comparison family from the degree-4 logarithmic Poincaré hypothesis, given the final
graph conversion and the degenerate case as hypotheses. -/
theorem comparison_family_aux (A : ℝ) (hA0 : 0 < A) (hA : 8 * A < 1)
    (hseq : ∀ M₀ : ℕ, ∃ M ≥ M₀, ∃ G : Deg4Graph M,
      ∀ (T : TestSpace) (x : Fin M → T.Carrier),
        (⨅ z : T.Carrier, (∑ i : Fin M,
          @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist z (x i) ^ 2) / (M : ℝ)) ≤
        A * Real.logb 2 (M : ℝ) * G.energy T x)
    (hdegF : (∀ (T : TestSpace) (p q : T.Carrier),
      @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist p q = 0) → ComparisonFamily)
    (hfinF : ∀ (d₀ : ℕ), 1 ≤ d₀ → ∀ (γ : ℝ), 0 ≤ γ →
      (∃ (T : TestSpace) (p q : T.Carrier),
        0 < @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist p q) →
      ∃ Γ : ℝ, 0 < Γ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (C : V → V → ℕ), (∀ v w, C v w = C w v) → (∀ v, ∑ w, C v w = d₀) →
        HasComp (fun v w => (C v w : ℝ) / d₀) γ →
        ∃ k : ℕ, Fintype.card V ≤ 2 ^ k ∧ ∃ G : Deg4Graph (2 ^ k),
          ∀ (T : TestSpace) (x : Fin (2 ^ k) → T.Carrier),
            independentPairVar T x ≤ Γ * G.energy T x) :
    ComparisonFamily := by
  classical
  by_cases hnd : ∃ (T : TestSpace) (p q : T.Carrier),
      0 < @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist p q
  swap
  · apply hdegF
    intro T p q
    push Not at hnd
    exact le_antisymm (hnd T p q) (@dist_nonneg _ T.cat0.toPseudoMetricSpace p q)
  -- parameters `ξ = θ = 1/b`
  have h18 : 0 < 1 - 8 * A := by linarith
  obtain ⟨b₁, hb₁⟩ := exists_nat_gt (3 / (1 - 8 * A))
  set b : ℕ := b₁ + 2 with hbdef
  have hb2 : 2 ≤ b := by omega
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have hb3 : 3 / (1 - 8 * A) < b := by
    have : (b₁ : ℝ) < b := by rw [hbdef]; push_cast; linarith
    linarith
  set θ : ℝ := 1 / (b : ℝ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ3 : 3 * θ < 1 - 8 * A := by
    rw [div_lt_iff₀ h18] at hb3
    rw [hθ, ← div_eq_mul_one_div, div_lt_iff₀ (by linarith)]
    linarith
  set q : ℝ := 1 - θ with hqdef
  have hq0 : 0 < q := by linarith
  have hq3 : 8 * A < q ^ 3 := by
    have : 1 - 3 * θ ≤ q ^ 3 := by
      rw [hqdef]
      nlinarith [sq_nonneg θ, mul_pos hθ0 hθ0, mul_pos (mul_pos hθ0 hθ0) hθ0]
    linarith
  set δ : ℝ := (q ^ 3 - 8 * A) / (2 * q) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  set L₀ : ℝ := ((b : ℝ) + (b + 1) * q ^ 2) / δ with hL₀
  obtain ⟨K, hK⟩ := exists_nat_ge L₀
  obtain ⟨M, hMge, G, hG⟩ := hseq (2 ^ K + 8 * b)
  have hK0 : 0 < 2 ^ K := by positivity
  have hM8 : 8 * b ≤ M := by omega
  have hMK : 2 ^ K ≤ M := by omega
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  set L : ℝ := Real.logb 2 M with hL
  have hLK : (K : ℝ) ≤ L := by
    have h1 : ((2 : ℝ) ^ K) ≤ M := by exact_mod_cast hMK
    calc (K : ℝ) = Real.logb 2 ((2 : ℝ) ^ K) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ L := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
  have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg K) hLK
  -- the walk length `s`
  set s : ℕ := Nat.log 4 (M / (2 * b)) with hsdef
  have hMdiv : 4 ≤ M / (2 * b) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hs1 : 1 ≤ s := Nat.log_pos (by norm_num) hMdiv
  have hs_le : 4 ^ s ≤ M / (2 * b) := Nat.pow_log_le_self 4 (by omega)
  have hsupp : 2 * 4 ^ s * b ≤ M := by
    calc 2 * 4 ^ s * b = 2 * b * 4 ^ s := by ring
      _ ≤ 2 * b * (M / (2 * b)) := Nat.mul_le_mul_left _ hs_le
      _ ≤ M := Nat.mul_div_le M (2 * b)
  have hs_gt : M / (2 * b) < 4 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h4b : ∀ n : ℕ, 2 * n + 1 ≤ 4 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hM_lt : M < 4 ^ (b + s + 1) := by
    have h1 : M < 2 * b * (M / (2 * b) + 1) := by
      have e := Nat.div_add_mod M (2 * b)
      have hm := Nat.mod_lt M (by omega : 2 * b > 0)
      calc M = 2 * b * (M / (2 * b)) + M % (2 * b) := e.symm
        _ < 2 * b * (M / (2 * b)) + 2 * b := Nat.add_lt_add_left hm _
        _ = 2 * b * (M / (2 * b) + 1) := by ring
    calc M < 2 * b * (M / (2 * b) + 1) := h1
      _ ≤ 4 ^ b * 4 ^ (s + 1) := Nat.mul_le_mul (by have := h4b b; omega) hs_gt
      _ = 4 ^ (b + s + 1) := by rw [← pow_add]; ring_nf
  have hLs : L < 2 * ((b : ℝ) + s + 1) := by
    have h1 : (M : ℝ) < (2 : ℝ) ^ (2 * (b + s + 1)) := by
      have : M < 2 ^ (2 * (b + s + 1)) := by
        rw [pow_mul]
        norm_num
        exact hM_lt
      exact_mod_cast this
    calc L < Real.logb 2 ((2 : ℝ) ^ (2 * (b + s + 1))) :=
          Real.logb_lt_logb one_lt_two hMR h1
      _ = 2 * ((b : ℝ) + s + 1) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]
          push_cast
          ring
  -- the recursion constants
  set κ : ℝ := A * L with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hA0.le hL0
  set K₁ : ℝ := 4 * κ / q with hK₁
  set c₀ : ℝ := Real.sqrt (8 / θ) / Real.sqrt q with hc₀
  set c₁ : ℝ := 1 / (Real.sqrt (s * q) * Real.sqrt q) with hc₁
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hc₁sq : c₁ ^ 2 = 1 / (s * q ^ 2) := by
    rw [hc₁, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hq0.le]
    ring
  have hmain : K₁ + b < s * q ^ 2 := by
    have e1 : K₁ = L * (q ^ 2 / 2 - δ) := by
      rw [hK₁, hκ, hδ]
      field_simp
      ring
    have e2 : (b : ℝ) + (b + 1) * q ^ 2 ≤ L * δ := by
      have h1 : L₀ ≤ L := le_trans hK hLK
      have h2 : L₀ * δ = (b : ℝ) + (b + 1) * q ^ 2 := by
        rw [hL₀, div_mul_cancel₀ _ hδ0.ne']
      nlinarith [mul_le_mul_of_nonneg_right h1 hδ0.le]
    have e3 : L / 2 - b - 1 < s := by linarith
    rw [e1]
    nlinarith [mul_lt_mul_of_pos_right e3 (pow_pos hq0 2)]
  have hρ : (K₁ + b) * c₁ ^ 2 < 1 := by
    rw [hc₁sq, ← div_eq_mul_one_div, div_lt_one (by positivity)]
    exact hmain
  obtain ⟨r, hr1, hrF⟩ := exists_quadratic_fixed K₁ b c₀ c₁ (by positivity) (by positivity)
    (by positivity) (by positivity) hρ
  set γ₀ : ℝ := r ^ 2 with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := sq_nonneg r
  have hF : stepConst κ γ₀ s b ≤ γ₀ := by
    have hsq : Real.sqrt (stepBeta γ₀ s b) = c₀ + c₁ * r := by
      rw [sqrt_stepBeta hγ₀0 s b hb2, hγ₀, Real.sqrt_sq (by linarith)]
    have hβsq : stepBeta γ₀ s b = (c₀ + c₁ * r) ^ 2 := by
      rw [← hsq, Real.sq_sqrt]
      rw [stepBeta]
      exact div_nonneg (sq_nonneg _) (by rw [← hθ]; linarith)
    rw [stepConst, hsq, hβsq, ← hθ, ← hqdef, ← hK₁]
    calc K₁ * (1 + (c₀ + c₁ * r)) ^ 2 + b * (c₀ + c₁ * r) ^ 2
        = K₁ * (1 + c₀ + c₁ * r) ^ 2 + b * (c₀ + c₁ * r) ^ 2 := by ring
      _ ≤ _ := hrF
  -- the iteration over stages
  have iter : ∀ j : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (C : V → V → ℕ),
      (∀ v w, C v w = C w v) ∧ (∀ v, ∑ w, C v w = 4 * b) ∧
      (∀ v, ∃ S : Finset V, S.card ≤ 5 ∧ ∀ w, C v w ≠ 0 → w ∈ S) ∧
      HasComp (fun v w => (C v w : ℝ) / ((4 * b : ℕ) : ℝ)) γ₀ ∧ Fintype.card V = M ^ j := by
    intro j
    induction j with
    | zero =>
      refine ⟨Unit, inferInstance, inferInstance, fun _ _ => 4 * b, fun _ _ => rfl,
        fun v => by simp, fun v => ⟨{()}, by simp, fun w _ => by simp⟩, ?_, by simp⟩
      intro T x
      let _ : PseudoMetricSpace T.Carrier := T.cat0.toPseudoMetricSpace
      have h0 : pairVar x = 0 := by simp [pairVar]
      rw [h0]
      exact mul_nonneg hγ₀0 (div_nonneg (crossSum_nonneg (fun _ _ => by positivity) x x)
        (Nat.cast_nonneg _))
    | succ j ih =>
      obtain ⟨V, hFV, hNV, C, hCs, hCr, hCn, hCc, hcard⟩ := ih
      obtain ⟨C₂, h2s, h2r, h2n, h2c⟩ := stage_step (V := V) (d₀ := 4 * b) (by omega) C hCs hCr
        hCn hγ₀0 hCc G hκ0 hG hs1 hb2 hsupp
      have : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
      refine ⟨V × Fin M, inferInstance, inferInstance, C₂, h2s, h2r, h2n, fun T x => ?_, ?_⟩
      · let _ : PseudoMetricSpace T.Carrier := T.cat0.toPseudoMetricSpace
        refine (h2c T x).trans (mul_le_mul_of_nonneg_right hF ?_)
        exact div_nonneg (crossSum_nonneg (fun _ _ => by positivity) x x) (Nat.cast_nonneg _)
      · rw [Fintype.card_prod, hcard, Fintype.card_fin, pow_succ]
  obtain ⟨Γ, hΓ, hfin⟩ := hfinF (4 * b) (by omega) γ₀ hγ₀0 hnd
  refine ⟨Γ, hΓ, fun D₀ => ?_⟩
  obtain ⟨V, hFV, hNV, C, hCs, hCr, -, hCc, hcard⟩ := iter D₀
  obtain ⟨k, hk, G', hG'⟩ := hfin V C hCs hCr hCc
  have hD : D₀ ≤ M ^ D₀ := by
    have h1 : D₀ < 2 ^ D₀ := Nat.lt_two_pow_self
    have h2 : 2 ^ D₀ ≤ M ^ D₀ := Nat.pow_le_pow_left (by omega) D₀
    omega
  exact ⟨k, le_trans hD (hcard ▸ hk), G', hG'⟩

/-! ### Final conversion to connected degree-4 graphs on powers of two (`walks.md §4`) -/

/-- A family of arcs with positive counts is bounded by four times the unnormalized energy. -/
theorem fc_sum_le {X W I : Type*} [PseudoMetricSpace X] [Fintype W] [Fintype I]
    (F : W → W → ℕ) (y : W → X) (src tgt : I → W) (hsrc : Function.Injective src)
    (hF : ∀ i, 1 ≤ F (src i) (tgt i)) :
    ∑ i, dist (y (src i)) (y (tgt i)) ^ 2 ≤
      4 * ∑ a, ∑ b, (F a b : ℝ) / 4 * dist (y a) (y b) ^ 2 := by
  let R : W → ℝ := fun a => ∑ b, (F a b : ℝ) / 4 * dist (y a) (y b) ^ 2
  have hR : ∀ a, 0 ≤ R a := fun a => Finset.sum_nonneg fun b _ => by positivity
  have h1 : ∀ i, dist (y (src i)) (y (tgt i)) ^ 2 ≤ 4 * R (src i) := by
    intro i
    have hs := Finset.single_le_sum
      (f := fun b => (F (src i) b : ℝ) / 4 * dist (y (src i)) (y b) ^ 2)
      (fun b _ => by positivity) (Finset.mem_univ (tgt i))
    have hf : (1 : ℝ) ≤ F (src i) (tgt i) := by exact_mod_cast hF i
    have h2 := mul_le_mul_of_nonneg_right hf (sq_nonneg (dist (y (src i)) (y (tgt i))))
    change _ ≤ 4 * ∑ b, (F (src i) b : ℝ) / 4 * dist (y (src i)) (y b) ^ 2
    linarith
  calc ∑ i, dist (y (src i)) (y (tgt i)) ^ 2 ≤ ∑ i, 4 * R (src i) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = 4 * ∑ a ∈ Finset.univ.map ⟨src, hsrc⟩, R a := by
        simp only [Finset.sum_map, Finset.mul_sum, Function.Embedding.coeFn_mk]
    _ ≤ 4 * ∑ a, R a :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun a _ _ => hR a) (by norm_num)

/-- Combining two square-root bounds under a common majorant. -/
theorem fc_sq_bound {A a b μ J M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M) (hμ : μ ≤ M)
    (hJ : J ≤ M) (h : A ≤ (a * Real.sqrt μ + b * Real.sqrt J) ^ 2) : A ≤ (a + b) ^ 2 * M := by
  have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hμ) ha
  have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ) hb
  have h3 : a * Real.sqrt μ + b * Real.sqrt J ≤ (a + b) * Real.sqrt M := by linarith
  calc A ≤ (a * Real.sqrt μ + b * Real.sqrt J) ^ 2 := h
    _ ≤ ((a + b) * Real.sqrt M) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    _ = (a + b) ^ 2 * M := by rw [mul_pow, Real.sq_sqrt hM]

/-- Reindexing kernel energies and pair variances along an equivalence. -/
theorem fc_reindex {X W M : Type*} [PseudoMetricSpace X] [Fintype W] [Fintype M] (e : W ≃ M)
    (K : W → W → ℝ) (x : M → X) :
    kernelEnergy (fun i j => K (e.symm i) (e.symm j)) x = kernelEnergy K (fun w => x (e w)) ∧
      pairVar x = pairVar (fun w => x (e w)) := by
  have hc : Fintype.card M = Fintype.card W := (Fintype.card_congr e).symm
  constructor
  · simp only [kernelEnergy, hc]
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
  · simp only [pairVar, hc]
    congr 1
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun w _ => (Equiv.sum_comp e _).symm

/-- A symmetric arc count with a uniform comparison inequality is connected, provided some test
space has two points at positive distance. -/
theorem fc_connected {M : ℕ} (A : Fin M → Fin M → ℕ) (hA : ∀ i j, A i j = A j i) (Γ : ℝ)
    (hnd : ∃ (T : TestSpace) (p q : T.Carrier),
      0 < @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist p q)
    (hcomp : ∀ (T : TestSpace) (x : Fin M → T.Carrier),
      letI := T.cat0.toPseudoMetricSpace
      pairVar x ≤ Γ * kernelEnergy (fun i j => (A i j : ℝ) / 4) x)
    (S : Finset (Fin M)) (hS : S.Nonempty) (hSu : S ≠ Finset.univ) :
    ∃ i ∈ S, ∃ j ∉ S, 0 < A i j := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨T, p, q, hpq⟩ := hnd
  let _ := T.cat0.toPseudoMetricSpace
  obtain ⟨i₀, hi₀⟩ := hS
  obtain ⟨j₀, hj₀⟩ : ∃ j, j ∉ S := by
    by_contra h
    push Not at h
    exact hSu (Finset.eq_univ_iff_forall.2 h)
  let x : Fin M → T.Carrier := fun i => if i ∈ S then p else q
  have hE : kernelEnergy (fun i j => (A i j : ℝ) / 4) x = 0 := by
    have h0 : ∀ i j, (A i j : ℝ) / 4 * dist (x i) (x j) ^ 2 = 0 := by
      intro i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [x, hi, hj]
      · simp [x, hi, hj, Nat.le_zero.1 (hcon i hi j hj)]
      · rw [hA]
        simp [x, hi, hj, Nat.le_zero.1 (hcon j hj i hi)]
      · simp [x, hi, hj]
    simp [kernelEnergy, h0]
  have hV : 0 < pairVar x := by
    unfold pairVar
    refine div_pos ?_ (pow_pos (by rw [Fintype.card_fin]; exact_mod_cast Fin.pos i₀) 2)
    have h1 : 0 < dist (x i₀) (x j₀) ^ 2 := by
      simp only [x, hi₀, hj₀, if_true, if_false]
      exact pow_pos hpq 2
    calc (0 : ℝ) < dist (x i₀) (x j₀) ^ 2 := h1
      _ ≤ ∑ j, dist (x i₀) (x j) ^ 2 :=
          Finset.single_le_sum (f := fun j => dist (x i₀) (x j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
      _ ≤ ∑ i, ∑ j, dist (x i) (x j) ^ 2 :=
          Finset.single_le_sum (f := fun i => ∑ j, dist (x i) (x j) ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
  have h := hcomp T x
  rw [hE, mul_zero] at h
  linarith

/-- Transfer of a degree-4 arc count with a comparison inequality to a `Deg4Graph`. -/
theorem fc_mk_graph {W : Type} [Fintype W] {M : ℕ} (hM : M ≠ 0) (e : W ≃ Fin M)
    (F : W → W → ℕ) (hF : ∀ a b, F a b = F b a) (hrow : ∀ a, ∑ b, F a b = 4) (Γ : ℝ)
    (hnd : ∃ (T : TestSpace) (p q : T.Carrier),
      0 < @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist p q)
    (hcomp : ∀ (T : TestSpace) (y : W → T.Carrier),
      letI := T.cat0.toPseudoMetricSpace
      pairVar y ≤ Γ * kernelEnergy (fun a b => (F a b : ℝ) / 4) y) :
    ∃ G : Deg4Graph M, ∀ (T : TestSpace) (x : Fin M → T.Carrier),
      independentPairVar T x ≤ Γ * G.energy T x := by
  have hcomp' : ∀ (T : TestSpace) (x : Fin M → T.Carrier),
      letI := T.cat0.toPseudoMetricSpace
      pairVar x ≤ Γ * kernelEnergy (fun i j => (F (e.symm i) (e.symm j) : ℝ) / 4) x := by
    intro T x
    let _ := T.cat0.toPseudoMetricSpace
    have h := hcomp T (fun w => x (e w))
    rw [(fc_reindex e (fun a b => (F a b : ℝ) / 4) x).1,
      (fc_reindex e (fun a b => (F a b : ℝ) / 4) x).2]
    exact h
  refine ⟨⟨fun i j => F (e.symm i) (e.symm j), fun i j => hF _ _, fun i => ?_,
    fc_connected _ (fun i j => hF _ _) Γ hnd hcomp'⟩, fun T x => ?_⟩
  · rw [← hrow (e.symm i)]
    exact Equiv.sum_comp e.symm (fun b => F (e.symm i) b)
  · have h := hcomp' T x
    simp only [pairVar, kernelEnergy, Fintype.card_fin] at h
    simp only [independentPairVar, Deg4Graph.energy, Deg4Graph.kernel, hM, if_false]
    exact h

/-- Cycle arc counts on the copies `V × Fin d₀`. -/
def fc_cyc {V : Type*} [DecidableEq V] {d₀ : ℕ} [NeZero d₀] (a b : V × Fin d₀) : ℕ :=
  if a.1 = b.1 then (if b.2 = a.2 + 1 then 1 else 0) + (if a.2 = b.2 + 1 then 1 else 0) else 0

theorem fc_cyc_symm {V : Type*} [DecidableEq V] {d₀ : ℕ} [NeZero d₀] (a b : V × Fin d₀) :
    fc_cyc a b = fc_cyc b a := by
  unfold fc_cyc
  by_cases h : a.1 = b.1
  · rw [if_pos h, if_pos h.symm, add_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem fc_cyc_row {V : Type*} [Fintype V] [DecidableEq V] {d₀ : ℕ} [NeZero d₀]
    (a : V × Fin d₀) : ∑ b, fc_cyc a b = 2 := by
  have h2 : ∀ k : Fin d₀, (a.2 = k + 1 ↔ k = a.2 - 1) := fun k => by
    rw [eq_sub_iff_add_eq, eq_comm]
  rw [Fintype.sum_prod_type,
    Finset.sum_eq_single a.1 (fun v _ hv => by simp [fc_cyc, Ne.symm hv]) (by simp)]
  simp [fc_cyc, Finset.sum_add_distrib, h2]

/-- Arc counts of the padded degree-4 graph on `S ⊕ P` (`walks.md §4`, final conversion). -/
def fc_F {V : Type*} [DecidableEq V] {d₀ : ℕ} [NeZero d₀] (τ : V × Fin d₀ → V × Fin d₀)
    (P : Finset (V × Fin d₀)) : (V × Fin d₀) ⊕ P → (V × Fin d₀) ⊕ P → ℕ
  | .inl a, .inl b => fc_cyc a b + (if τ a = b then 1 else 0) + (if a ∉ P ∧ a = b then 1 else 0)
  | .inl a, .inr l => if l.1 = a then 1 else 0
  | .inr l, .inl a => if l.1 = a then 1 else 0
  | .inr l, .inr l' => if l = l' then 3 else 0

theorem fc_F_symm {V : Type*} [DecidableEq V] {d₀ : ℕ} [NeZero d₀]
    (τ : V × Fin d₀ → V × Fin d₀) (hτ : Function.Involutive τ) (P : Finset (V × Fin d₀))
    (a b : (V × Fin d₀) ⊕ P) : fc_F τ P a b = fc_F τ P b a := by
  rcases a with a | a <;> rcases b with b | b
  · have h1 : (if τ a = b then 1 else 0 : ℕ) = (if τ b = a then 1 else 0 : ℕ) := by
      by_cases h : τ a = b
      · have h' : τ b = a := by rw [← h, hτ a]
        rw [if_pos h, if_pos h']
      · have h' : τ b ≠ a := fun h' => h (by rw [← h', hτ b])
        rw [if_neg h, if_neg h']
    have h2 : (if a ∉ P ∧ a = b then 1 else 0 : ℕ) = (if b ∉ P ∧ b = a then 1 else 0 : ℕ) := by
      by_cases h : a = b
      · subst h
        rfl
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h h'.2.symm)]
    simp only [fc_F, fc_cyc_symm a b, h1, h2]
  · rfl
  · rfl
  · by_cases h : a = b
    · subst h
      rfl
    · simp only [fc_F, if_neg h, if_neg (Ne.symm h)]

theorem fc_F_row {V : Type*} [Fintype V] [DecidableEq V] {d₀ : ℕ} [NeZero d₀]
    (τ : V × Fin d₀ → V × Fin d₀) (P : Finset (V × Fin d₀)) (a : (V × Fin d₀) ⊕ P) :
    ∑ b, fc_F τ P a b = 4 := by
  rcases a with a | l
  · have hP : ∑ l : P, (if l.1 = a then 1 else 0 : ℕ) = if a ∈ P then 1 else 0 := by
      by_cases ha : a ∈ P
      · rw [if_pos ha, Finset.sum_eq_single ⟨a, ha⟩
          (fun l _ hl => if_neg fun h => hl (Subtype.ext h))
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      · rw [if_neg ha]
        exact Finset.sum_eq_zero fun l _ => if_neg fun h => ha (by rw [← h]; exact l.2)
    rw [Fintype.sum_sum_type]
    simp only [fc_F, Finset.sum_add_distrib, fc_cyc_row]
    rw [hP]
    by_cases ha : a ∈ P <;> simp [ha]
  · rw [Fintype.sum_sum_type]
    simp [fc_F]

open Fin.NatCast in
/-- Path estimate along each cycle: `∑ d(y(v,k), y(v,0))² ≤ d₀² ∑ d(y(v,k), y(v,k+1))²`. -/
theorem fc_path {X V : Type*} [PseudoMetricSpace X] [Fintype V] {d₀ : ℕ} [NeZero d₀]
    (ys : V × Fin d₀ → X) :
    ∑ a, dist (ys a) (ys (a.1, 0)) ^ 2 ≤
      (d₀ : ℝ) ^ 2 * ∑ a, dist (ys a) (ys (a.1, a.2 + 1)) ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  set c := ∑ k : Fin d₀, dist (ys (v, k)) (ys (v, k + 1)) ^ 2 with hc
  let g : ℕ → X := fun j => ys (v, (j : Fin d₀))
  have hk : ∀ k : Fin d₀, dist (ys (v, k)) (ys (v, 0)) ^ 2 ≤ d₀ * c := by
    intro k
    have h1 : dist (ys (v, k)) (ys (v, 0)) ≤
        ∑ j ∈ Finset.range k.val, dist (g j) (g (j + 1)) := by
      have := dist_le_range_sum_dist g k.val
      simpa [g, dist_comm] using this
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k.val) (fun _ => (1 : ℝ))
      (fun j => dist (g j) (g (j + 1)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at h2
    have h3 : ∑ j ∈ Finset.range k.val, dist (g j) (g (j + 1)) ^ 2 ≤
        ∑ j ∈ Finset.range d₀, dist (g j) (g (j + 1)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono k.isLt.le)
        fun _ _ _ => sq_nonneg _
    have h4 : ∑ j ∈ Finset.range d₀, dist (g j) (g (j + 1)) ^ 2 = c := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => dist (g j) (g (j + 1)) ^ 2), hc]
      simp [g, Nat.cast_add, Nat.cast_one]
    have hk' : (k.val : ℝ) ≤ d₀ := by exact_mod_cast k.isLt.le
    calc dist (ys (v, k)) (ys (v, 0)) ^ 2
        ≤ (∑ j ∈ Finset.range k.val, dist (g j) (g (j + 1))) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg h1 2
      _ ≤ (k.val : ℝ) * ∑ j ∈ Finset.range k.val, dist (g j) (g (j + 1)) ^ 2 := h2
      _ ≤ d₀ * c := mul_le_mul hk' (h3.trans h4.le)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  calc ∑ k : Fin d₀, dist (ys (v, k)) (ys (v, 0)) ^ 2 ≤ ∑ _k : Fin d₀, (d₀ : ℝ) * c :=
        Finset.sum_le_sum fun k _ => hk k
    _ = (d₀ : ℝ) ^ 2 * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Pair variance of a pullback along a map with fibres of size at most two. -/
theorem fc_pairVar_proj {X S : Type*} [PseudoMetricSpace X] [Fintype S] [Nonempty S]
    (P : Finset S) (ys : S → X) :
    pairVar (fun w : S ⊕ P => ys (Sum.elim id (fun l : P => l.1) w)) ≤ 4 * pairVar ys := by
  have hsum : ∀ g : S → ℝ, (∀ a, 0 ≤ g a) →
      ∑ w : S ⊕ P, g (Sum.elim id (fun l : P => l.1) w) ≤ 2 * ∑ a, g a := by
    intro g hg
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    have : ∑ l : P, g l.1 ≤ ∑ a, g a := by
      rw [Finset.sum_coe_sort P g]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hg a
    linarith
  have hn : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hnN : (Fintype.card S : ℝ) ≤ Fintype.card (S ⊕ P) := by
    exact_mod_cast Fintype.card_le_of_injective _ Sum.inl_injective
  have hT0 : 0 ≤ ∑ a, ∑ b, dist (ys a) (ys b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ w : S ⊕ P, ∑ w' : S ⊕ P, dist (ys (Sum.elim id (fun l : P => l.1) w))
      (ys (Sum.elim id (fun l : P => l.1) w')) ^ 2 ≤ 4 * ∑ a, ∑ b, dist (ys a) (ys b) ^ 2 := by
    calc _ ≤ ∑ w : S ⊕ P, 2 * ∑ b, dist (ys (Sum.elim id (fun l : P => l.1) w)) (ys b) ^ 2 :=
          Finset.sum_le_sum fun w _ =>
            hsum (fun b => dist (ys (Sum.elim id (fun l : P => l.1) w)) (ys b) ^ 2)
              fun _ => sq_nonneg _
      _ = 2 * ∑ w : S ⊕ P, ∑ b, dist (ys (Sum.elim id (fun l : P => l.1) w)) (ys b) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (2 * ∑ a, ∑ b, dist (ys a) (ys b) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsum (fun a => ∑ b, dist (ys a) (ys b) ^ 2)
            fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      _ = 4 * ∑ a, ∑ b, dist (ys a) (ys b) ^ 2 := by ring
  unfold pairVar
  calc _ ≤ 4 * (∑ a, ∑ b, dist (ys a) (ys b) ^ 2) / (Fintype.card (S ⊕ P) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ 4 * (∑ a, ∑ b, dist (ys a) (ys b) ^ 2) / (Fintype.card S : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hn.le hnN 2)
    _ = _ := by ring

/-- Comparison for the padded graph `fc_F` (`walks.md §4`, final conversion). -/
theorem fc_main {X V : Type*} [PseudoMetricSpace X] [Fintype V] [DecidableEq V] [Nonempty V]
    {d₀ : ℕ} [NeZero d₀] (C : V → V → ℕ) (τ : V × Fin d₀ → V × Fin d₀)
    (hτ : Function.Involutive τ)
    (hC : ∀ v w, (Finset.univ.filter (fun k : Fin d₀ => (τ (v, k)).1 = w)).card = C v w)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hcomp : ∀ x : V → X, pairVar x ≤ γ * kernelEnergy (fun v w => (C v w : ℝ) / d₀) x)
    (P : Finset (V × Fin d₀)) (y : (V × Fin d₀) ⊕ P → X) :
    pairVar y ≤ 288 * (d₀ : ℝ) ^ 2 * (2 + 3 * Real.sqrt γ) ^ 2 *
      kernelEnergy (fun a b => (fc_F τ P a b : ℝ) / 4) y := by
  have : Nonempty (Fin d₀) := ⟨⟨0, NeZero.pos d₀⟩⟩
  set Q := ∑ a, ∑ b, (fc_F τ P a b : ℝ) / 4 * dist (y a) (y b) ^ 2 with hQ
  set N : ℝ := (Fintype.card ((V × Fin d₀) ⊕ P) : ℝ) with hN
  set n : ℝ := (Fintype.card (V × Fin d₀) : ℝ) with hn
  set E := kernelEnergy (fun a b => (fc_F τ P a b : ℝ) / 4) y with hE
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hNn : n ≤ N := by
    rw [hn, hN]
    exact_mod_cast Fintype.card_le_of_injective _ Sum.inl_injective
  have hN0 : N ≠ 0 := by linarith
  have hN2 : N ≤ 2 * n := by
    have h' : (P.card : ℝ) ≤ Fintype.card (V × Fin d₀) := by
      exact_mod_cast Finset.card_le_univ P
    rw [hn, hN, Fintype.card_sum, Fintype.card_coe]
    push_cast
    linarith
  have hEQ : E = Q / N := rfl
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  have hQN : Q = N * E := by
    rw [hEQ]
    field_simp
  have hE0 : 0 ≤ E := by
    rw [hEQ]
    exact div_nonneg hQ0 (by linarith)
  have hcyc : ∑ a, dist (y (Sum.inl a)) (y (Sum.inl (a.1, a.2 + 1))) ^ 2 ≤ 4 * Q :=
    fc_sum_le (fc_F τ P) y Sum.inl (fun a => Sum.inl (a.1, a.2 + 1)) Sum.inl_injective
      fun a => by simp [fc_F, fc_cyc]; omega
  have hmat : ∑ a, dist (y (Sum.inl a)) (y (Sum.inl (τ a))) ^ 2 ≤ 4 * Q :=
    fc_sum_le (fc_F τ P) y Sum.inl (fun a => Sum.inl (τ a)) Sum.inl_injective
      fun a => by simp [fc_F]; omega
  have hleaf : ∑ l : P, dist (y (Sum.inr l)) (y (Sum.inl l.1)) ^ 2 ≤ 4 * Q :=
    fc_sum_le (fc_F τ P) y Sum.inr (fun l => Sum.inl l.1) Sum.inr_injective
      fun l => by simp [fc_F]
  have hpath := fc_path (fun a => y (Sum.inl a))
  have hd1 : (1 : ℝ) ≤ (d₀ : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ d₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d₀)
    nlinarith
  have hK0 : 0 ≤ 8 * (d₀ : ℝ) ^ 2 * E := by positivity
  have hμ : meanSqDist (fun a => y (Sum.inl a)) (fun a => y (Sum.inl (a.1, 0))) ≤
      8 * (d₀ : ℝ) ^ 2 * E := by
    rw [meanSqDist, ← hn, div_le_iff₀ hn0]
    have h1 : (d₀ : ℝ) ^ 2 * (4 * Q) ≤ 8 * (d₀ : ℝ) ^ 2 * E * n := by
      rw [hQN]
      nlinarith [mul_le_mul_of_nonneg_left hN2 (by positivity : 0 ≤ (d₀ : ℝ) ^ 2 * E)]
    calc _ ≤ (d₀ : ℝ) ^ 2 * ∑ a, dist (y (Sum.inl a)) (y (Sum.inl (a.1, a.2 + 1))) ^ 2 := hpath
      _ ≤ (d₀ : ℝ) ^ 2 * (4 * Q) := mul_le_mul_of_nonneg_left hcyc (by positivity)
      _ ≤ _ := h1
  have hJ : meanSqDist (fun a => y (Sum.inl a)) (fun a => y (Sum.inl (τ a))) ≤
      8 * (d₀ : ℝ) ^ 2 * E := by
    rw [meanSqDist, ← hn, div_le_iff₀ hn0]
    have h1 : 4 * Q ≤ 8 * (d₀ : ℝ) ^ 2 * E * n := by
      rw [hQN]
      nlinarith [mul_le_mul_of_nonneg_left hN2 hE0,
        mul_le_mul_of_nonneg_right hd1 (by positivity : 0 ≤ E * n)]
    linarith
  have hlift := pairVar_lift τ hτ C hC hγ hcomp (fun a => y (Sum.inl a))
    (fun v => y (Sum.inl (v, 0)))
  have hys : pairVar (fun a => y (Sum.inl a)) ≤
      (2 + 3 * Real.sqrt γ) ^ 2 * (8 * (d₀ : ℝ) ^ 2 * E) := by
    have h := fc_sq_bound (by positivity) (Real.sqrt_nonneg γ) hK0 hμ hJ hlift
    calc _ ≤ _ := h
      _ = _ := by ring
  have hm : meanSqDist y (fun w => y (Sum.inl (Sum.elim id (fun l : P => l.1) w))) ≤ 4 * E := by
    rw [meanSqDist, ← hN, div_le_iff₀ (by linarith), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id, dist_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
    rw [hQN] at hleaf
    linarith
  have hpv := fc_pairVar_proj P (fun a => y (Sum.inl a))
  have hproj := pairVar_le_proj y (fun w => y (Sum.inl (Sum.elim id (fun l : P => l.1) w)))
  rw [← one_mul (Real.sqrt (pairVar _))] at hproj
  have hc4 : 4 ≤ (2 + 3 * Real.sqrt γ) ^ 2 := by nlinarith [Real.sqrt_nonneg γ]
  have hM0 : 0 ≤ 4 * (2 + 3 * Real.sqrt γ) ^ 2 * (8 * (d₀ : ℝ) ^ 2 * E) := by positivity
  have hm' : meanSqDist y (fun w => y (Sum.inl (Sum.elim id (fun l : P => l.1) w))) ≤
      4 * (2 + 3 * Real.sqrt γ) ^ 2 * (8 * (d₀ : ℝ) ^ 2 * E) := by
    have h1 := mul_le_mul_of_nonneg_right hd1 hE0
    have h2 := mul_le_mul_of_nonneg_right hc4 (by positivity : 0 ≤ (d₀ : ℝ) ^ 2 * E)
    nlinarith
  have hpv' : pairVar (fun w => y (Sum.inl (Sum.elim id (fun l : P => l.1) w))) ≤
      4 * (2 + 3 * Real.sqrt γ) ^ 2 * (8 * (d₀ : ℝ) ^ 2 * E) := by
    linarith
  have h := fc_sq_bound (by norm_num) (by norm_num) hM0 hm' hpv' hproj
  calc pairVar y ≤ _ := h
    _ = _ := by ring

/-- Lazy cycle arc counts on `Fin M`. -/
def fc_cycAdj (M : ℕ) [NeZero M] (i j : Fin M) : ℕ :=
  (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0) + (if i = j then 2 else 0)

open Fin.NatCast in
/-- The lazy cycle on `Fin M` as a connected degree-4 graph. -/
def fc_cycGraph (M : ℕ) [NeZero M] : Deg4Graph M where
  adjCount := fc_cycAdj M
  symm i j := by
    unfold fc_cycAdj
    by_cases h : i = j
    · subst h
      rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      ring
  row_sum_four i := by
    have h2 : ∀ j : Fin M, (i = j + 1 ↔ j = i - 1) := fun j => by
      rw [eq_sub_iff_add_eq, eq_comm]
    simp [fc_cycAdj, Finset.sum_add_distrib, h2]
  connected S hS hSu := by
    by_contra hcon
    push Not at hcon
    have hstep : ∀ i ∈ S, i + 1 ∈ S := by
      intro i hi
      by_contra hj
      have := hcon i hi (i + 1) hj
      simp [fc_cycAdj] at this
    obtain ⟨i₀, hi₀⟩ := hS
    have hall : ∀ n : ℕ, i₀ + (n : Fin M) ∈ S := by
      intro n
      induction n with
      | zero => simpa using hi₀
      | succ n ih =>
        have := hstep _ ih
        rwa [Nat.cast_succ, ← add_assoc]
    apply hSu
    ext j
    simp only [Finset.mem_univ, iff_true]
    have := hall (j - i₀).val
    rwa [Fin.cast_val_eq_self, add_sub_cancel] at this

/-- Degenerate case: if all test spaces are single points up to distance, the lazy cycles form a
comparison family with `Γ = 1`. -/
theorem comparisonFamily_of_degenerate
    (hdeg : ∀ (T : TestSpace) (p q : T.Carrier),
      @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist p q = 0) : ComparisonFamily := by
  refine ⟨1, one_pos, fun D₀ => ⟨D₀, Nat.lt_two_pow_self.le, ?_⟩⟩
  have : NeZero (2 ^ D₀) := ⟨pow_ne_zero _ two_ne_zero⟩
  refine ⟨fc_cycGraph _, fun T x => ?_⟩
  simp [independentPairVar, Deg4Graph.energy, hdeg]

/-- Final conversion (`walks.md §4`): a symmetric integer kernel with comparison constant `γ`
yields a connected degree-4 graph on a power of two with a uniform comparison constant. -/
theorem final_conversion (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (γ : ℝ) (hγ : 0 ≤ γ)
    (hnd : ∃ (T : TestSpace) (p q : T.Carrier),
      0 < @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist p q) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (C : V → V → ℕ),
      (∀ v w, C v w = C w v) → (∀ v, ∑ w, C v w = d₀) →
      HasComp (fun v w => (C v w : ℝ) / d₀) γ →
      ∃ k : ℕ, Fintype.card V ≤ 2 ^ k ∧ ∃ G : Deg4Graph (2 ^ k),
        ∀ (T : TestSpace) (x : Fin (2 ^ k) → T.Carrier),
          independentPairVar T x ≤ Γ * G.energy T x := by
  have hd : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
  refine ⟨288 * (d₀ : ℝ) ^ 2 * (2 + 3 * Real.sqrt γ) ^ 2,
    mul_pos (mul_pos (by norm_num) (pow_pos hd 2)) (by positivity), ?_⟩
  intro V _ _ _ C hsym hrow hcomp
  have : NeZero d₀ := ⟨by omega⟩
  have : Nonempty (Fin d₀) := ⟨⟨0, by omega⟩⟩
  obtain ⟨τ, hτ, hC⟩ := exists_arc_pairing C d₀ hsym hrow
  have hn0 : Fintype.card (V × Fin d₀) ≠ 0 := Fintype.card_ne_zero
  have hcardV : Fintype.card V ≤ Fintype.card (V × Fin d₀) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ hd₀
  have hlt : Fintype.card (V × Fin d₀) < 2 ^ (Nat.log 2 (Fintype.card (V × Fin d₀)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hle : 2 ^ (Nat.log 2 (Fintype.card (V × Fin d₀)) + 1) ≤ 2 * Fintype.card (V × Fin d₀) := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 hn0
    omega
  obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (V × Fin d₀)))
    (n := 2 ^ (Nat.log 2 (Fintype.card (V × Fin d₀)) + 1) - Fintype.card (V × Fin d₀))
    (by rw [Finset.card_univ]; omega)
  have hW : Fintype.card ((V × Fin d₀) ⊕ P) =
      2 ^ (Nat.log 2 (Fintype.card (V × Fin d₀)) + 1) := by
    rw [Fintype.card_sum, Fintype.card_coe, hP]
    omega
  refine ⟨Nat.log 2 (Fintype.card (V × Fin d₀)) + 1, hcardV.trans hlt.le,
    fc_mk_graph (pow_ne_zero _ two_ne_zero) (Fintype.equivFinOfCardEq hW) (fc_F τ P)
      (fc_F_symm τ hτ P) (fc_F_row τ P) _ hnd fun T y => ?_⟩
  let _ := T.cat0.toPseudoMetricSpace
  exact fc_main C τ hτ hC hγ (hcomp T) P y

/-! ### Main theorem -/

/-- `walks.md §4` Theorem (21) for a single symmetric degree-4 branch (`k₀ = 4`, `a = 2`): if
arbitrarily large degree-4 graphs satisfy `v(x) ≤ A log₂ M E_G(x)` uniformly over all test spaces
with `8 A < 1`, then a degree-4 comparison family exists. -/
theorem comparison_family_of_deg4_log_poincare
    (A : ℝ) (hA0 : 0 < A) (hA : 8 * A < 1)
    (hseq : ∀ M₀ : ℕ, ∃ M ≥ M₀, ∃ G : Deg4Graph M,
      ∀ (T : TestSpace) (x : Fin M → T.Carrier),
        (⨅ z : T.Carrier, (∑ i : Fin M,
          @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist z (x i) ^ 2) / (M : ℝ)) ≤
        A * Real.logb 2 (M : ℝ) * G.energy T x) :
    ComparisonFamily :=
  comparison_family_aux A hA0 hA hseq comparisonFamily_of_degenerate final_conversion

end Superlinear.WalksBridge
