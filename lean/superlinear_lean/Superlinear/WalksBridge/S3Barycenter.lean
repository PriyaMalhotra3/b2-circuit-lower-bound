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

public import Superlinear.WalksBridge.S1S5ComparisonFamily
public import Superlinear.WalksBridge.S3aCircuitTransport
public import Walks.W2Cat0BarycenterAndWalks

/-!
# `walks.md` §3: Shift-Averaged Lower Bound and the Degree-4 Log-Poincaré Inequality

This file proves `walks.md` §3 (`(13)`–`(18)`) on top of the verified §§1–2 constructions in
`Superlinear.WalksBridge.S1S5ComparisonFamily`:

- barycenter existence in complete `CAT(0)` test spaces;
- the scalar mean/RMS/variance estimates behind `(15)`;
- the clamped-walk averaging argument `(16)` giving the lower bound on `E J_Y(X_1, …, X_k)`;
- the combination with the circuit price upper bound `(13)`–`(14)` into `(17)`–`(18)`.
-/

@[expose] public section

namespace Superlinear.WalksBridge

open Finset Walks Filter Topology

/-! ### Barycenters in complete `CAT(0)` spaces -/

/-- Existence of weighted barycenters in complete `CAT(0)` spaces: a minimizing sequence is Cauchy
by the midpoint form of the `CAT(0)` inequality. -/
theorem s3_exists_barycenter {X ι : Type*} [Cat0GeodesicSpace X] [CompleteSpace X] [Fintype ι]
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

/-! ### Scalar mean / RMS / variance estimates behind `(15)` -/

/-- Mean is at least RMS minus standard deviation for nonnegative data:
`√(Σ f² / n) ≤ Σ f / n + √(Σ (f - μ)² / n)`. -/
lemma rms_le_mean_add_std {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt ((∑ i, f i ^ 2) / (Fintype.card ι : ℝ)) ≤
      (∑ i, f i) / (Fintype.card ι : ℝ) +
        Real.sqrt ((∑ i, (f i - (∑ j, f j) / (Fintype.card ι : ℝ)) ^ 2) /
          (Fintype.card ι : ℝ)) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set μ := (∑ j, f j) / n with hμ
  have hμnn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg (fun i _ => hf i)) hnpos.le
  set V := (∑ i, (f i - μ) ^ 2) / n with hV
  have hVnn : 0 ≤ V := div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hnpos.le
  have hid : (∑ i, f i ^ 2) / n = μ ^ 2 + V := by
    have hsum : ∑ j, f j = n * μ := by rw [hμ]; field_simp
    have h1 : ∑ i, (f i - μ) ^ 2 = ∑ i, f i ^ 2 - 2 * μ * ∑ i, f i + n * μ ^ 2 := by
      have : ∀ i, (f i - μ) ^ 2 = f i ^ 2 - 2 * μ * f i + μ ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hn]
    rw [hV, h1, hsum]
    field_simp
    ring
  rw [hid]
  have hsq : μ ^ 2 + V ≤ (μ + Real.sqrt V) ^ 2 := by
    have := Real.sq_sqrt hVnn
    nlinarith [Real.sqrt_nonneg V]
  calc Real.sqrt (μ ^ 2 + V) ≤ Real.sqrt ((μ + Real.sqrt V) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = μ + Real.sqrt V := Real.sqrt_sq (by positivity)

/-- Restricting a mean to a subset `S` (of size `m`) of an `n`-point set costs at most
`√(n/m) · std` (Cauchy–Schwarz). -/
lemma subset_mean_ge {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) (S : Finset ι)
    (hS : 0 < S.card) :
    c - Real.sqrt ((∑ i, (f i - c) ^ 2) / (S.card : ℝ)) ≤ (∑ i ∈ S, f i) / (S.card : ℝ) := by
  set m : ℝ := (S.card : ℝ) with hm
  have hmpos : 0 < m := by rw [hm]; exact_mod_cast hS
  have hcs := sq_sum_le_card_mul_sum_sq' S (fun i => f i - c)
  have hsub : ∑ i ∈ S, (f i - c) ^ 2 ≤ ∑ i, (f i - c) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hsum : ∑ i ∈ S, (f i - c) = ∑ i ∈ S, f i - m * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm]
  set Q := ∑ i, (f i - c) ^ 2 with hQ
  have hQnn : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 : (∑ i ∈ S, (f i - c)) ^ 2 ≤ (m * Real.sqrt (Q / m)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hQnn hmpos.le)]
    calc (∑ i ∈ S, (f i - c)) ^ 2 ≤ m * ∑ i ∈ S, (f i - c) ^ 2 := hcs
      _ ≤ m * Q := mul_le_mul_of_nonneg_left hsub hmpos.le
      _ = m ^ 2 * (Q / m) := by field_simp
  have h3 := (abs_le_of_sq_le_sq' h2 (by positivity)).1
  rw [hsum] at h3
  rw [le_div_iff₀ hmpos]
  have e : (c - Real.sqrt (Q / m)) * m = m * c - m * Real.sqrt (Q / m) := by ring
  linarith


/-- Minkowski on a subset: `√(Σ_S f² / m) ≤ c + √(Σ_S (f - c)² / m)` for `c ≥ 0`. -/
lemma subset_rms_le {ι : Type*} (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (S : Finset ι)
    (hS : 0 < S.card) :
    Real.sqrt ((∑ i ∈ S, f i ^ 2) / (S.card : ℝ)) ≤
      c + Real.sqrt ((∑ i ∈ S, (f i - c) ^ 2) / (S.card : ℝ)) := by
  set m : ℝ := (S.card : ℝ) with hm
  have hmpos : 0 < m := by rw [hm]; exact_mod_cast hS
  set Q := (∑ i ∈ S, (f i - c) ^ 2) / m with hQ
  have hQnn : 0 ≤ Q := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hmpos.le
  have hcs := sq_sum_le_card_mul_sum_sq' S (fun i => f i - c)
  have hlin : (∑ i ∈ S, (f i - c)) / m ≤ Real.sqrt Q := by
    have h2 : ((∑ i ∈ S, (f i - c)) / m) ^ 2 ≤ Q := by
      rw [div_pow, hQ, div_le_div_iff₀ (by positivity) hmpos]
      calc (∑ i ∈ S, (f i - c)) ^ 2 * m ≤ (m * ∑ i ∈ S, (f i - c) ^ 2) * m :=
            mul_le_mul_of_nonneg_right hcs hmpos.le
        _ = (∑ i ∈ S, (f i - c) ^ 2) * m ^ 2 := by ring
    exact Real.le_sqrt_of_sq_le h2
  have hid : (∑ i ∈ S, f i ^ 2) / m = c ^ 2 + 2 * c * ((∑ i ∈ S, (f i - c)) / m) + Q := by
    have : ∀ i, f i ^ 2 = c ^ 2 + 2 * c * (f i - c) + (f i - c) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hQ, ← hm]
    field_simp
  rw [hid]
  have hsq : c ^ 2 + 2 * c * ((∑ i ∈ S, (f i - c)) / m) + Q ≤ (c + Real.sqrt Q) ^ 2 := by
    have := Real.sq_sqrt hQnn
    nlinarith [mul_le_mul_of_nonneg_left hlin (by linarith : (0 : ℝ) ≤ 2 * c)]
  calc _ ≤ Real.sqrt ((c + Real.sqrt Q) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = c + Real.sqrt Q := Real.sqrt_sq (by positivity)

/-! ### The clamped walk `(16)` and the shift-averaged lower bound on `E J_Y` -/

section Walk

variable {X : Type*} [Cat0GeodesicSpace X]

/-- One clamped geodesic step of length `min(u, d(y, x))` from `y` toward `x`. -/
noncomputable def s3Step (u : ℝ) (y xI : X) : X :=
  if u ≤ dist y xI then Cat0GeodesicSpace.seg y xI (u / dist y xI) else xI

/-- The clamped walk `y_0 = z₀`, `y_{i+1} = step(y_i, X_i)` along the tuple `P j (p j)`. -/
noncomputable def s3Walk (u : ℝ) (z₀ : X) {k m : ℕ} (P : Fin k → Fin m → X)
    (p : Fin k → Fin m) : ℕ → X
  | 0 => z₀
  | i + 1 => if h : i < k then s3Step u (s3Walk u z₀ P p i) (P ⟨i, h⟩ (p ⟨i, h⟩))
      else s3Walk u z₀ P p i

lemma s3Walk_congr (u : ℝ) (z₀ : X) {k m : ℕ} (P : Fin k → Fin m → X)
    (p p' : Fin k → Fin m) : ∀ i : ℕ, (∀ j : Fin k, j.val < i → p j = p' j) →
      s3Walk u z₀ P p i = s3Walk u z₀ P p' i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    have hi := ih (fun j hj => h j (by omega))
    simp only [s3Walk]
    split_ifs with hik
    · rw [hi, h ⟨i, hik⟩ (by simp)]
    · exact hi

/-- Telescoped `(16)`: for every `z`, `Σ_i d(z, X_i) ≥ Σ_i D_i - d(z₀, z)² / (2u) - k u / 2`. -/
lemma s3Walk_lower (u : ℝ) (hu : 0 < u) (z₀ : X) {k m : ℕ} (P : Fin k → Fin m → X)
    (p : Fin k → Fin m) (z : X) :
    ∑ j : Fin k, dist (s3Walk u z₀ P p j.val) (P j (p j)) -
        dist z₀ z ^ 2 / (2 * u) - (k : ℝ) * u / 2 ≤
      ∑ j : Fin k, dist z (P j (p j)) := by
  have hstep : ∀ j : Fin k,
      2 * u * (dist (s3Walk u z₀ P p j.val) (P j (p j)) - dist z (P j (p j))) ≤
        dist (s3Walk u z₀ P p j.val) z ^ 2 - dist (s3Walk u z₀ P p (j.val + 1)) z ^ 2 +
          u ^ 2 := by
    intro j
    have h16 := cat0_iterative_move_eq16 (s3Walk u z₀ P p j.val) (P j (p j)) z hu
    simp only at h16
    have hnext : s3Walk u z₀ P p (j.val + 1) = s3Step u (s3Walk u z₀ P p j.val) (P j (p j)) := by
      simp only [s3Walk, dif_pos j.isLt]
    rw [hnext]
    exact h16
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hstep j)
  have htel : ∑ j : Fin k, (dist (s3Walk u z₀ P p j.val) z ^ 2 -
      dist (s3Walk u z₀ P p (j.val + 1)) z ^ 2 + u ^ 2) =
      dist z₀ z ^ 2 - dist (s3Walk u z₀ P p k) z ^ 2 + (k : ℝ) * u ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i => dist (s3Walk u z₀ P p i) z ^ 2 -
      dist (s3Walk u z₀ P p (i + 1)) z ^ 2) k, Finset.sum_range_sub']
    rfl
  rw [htel, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have hk0 : 0 ≤ dist (s3Walk u z₀ P p k) z ^ 2 := sq_nonneg _
  have hdiv : ∑ j : Fin k, dist (s3Walk u z₀ P p j.val) (P j (p j)) -
      ∑ j : Fin k, dist z (P j (p j)) ≤ dist z₀ z ^ 2 / (2 * u) + (k : ℝ) * u / 2 := by
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [hsum, hk0]
  linarith

/-- Fubini split of a sum over tuples at coordinate `j`, for summands insensitive to the other
coordinates' dependence beyond `{i ≠ j}`. -/
lemma s3_sum_split {k m : ℕ} (j : Fin k) (g : (Fin k → Fin m) → Fin m → ℝ)
    (hg : ∀ p p' : Fin k → Fin m, (∀ i, i ≠ j → p i = p' i) → ∀ q, g p q = g p' q)
    (q₀ : Fin m) :
    ∑ p : Fin k → Fin m, g p (p j) =
      ∑ r : {i // i ≠ j} → Fin m, ∑ q : Fin m,
        g ((Equiv.funSplitAt j (Fin m)).symm (q₀, r)) q := by
  rw [← (Equiv.funSplitAt j (Fin m)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun q _ => ?_))
  have h1 : ((Equiv.funSplitAt j (Fin m)).symm (q, r)) j = q := by
    simp [Equiv.funSplitAt_symm_apply]
  rw [h1]
  apply hg
  intro i hi
  simp [Equiv.funSplitAt_symm_apply, hi]

lemma s3_card_tuples {k m : ℕ} (j : Fin k) (q₀ : Fin m) :
    ((m : ℝ)) ^ k = ∑ _r : {i // i ≠ j} → Fin m, (m : ℝ) := by
  have h := s3_sum_split j (fun _ _ => (1 : ℝ)) (fun _ _ _ _ => rfl) q₀
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  push_cast at h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact h

lemma s3_sum_split_ge {k m : ℕ} (hm : 1 ≤ m) (j : Fin k) (g : (Fin k → Fin m) → Fin m → ℝ)
    (hg : ∀ p p' : Fin k → Fin m, (∀ i, i ≠ j → p i = p' i) → ∀ q, g p q = g p' q)
    (c : ℝ) (hc : ∀ p, c * m ≤ ∑ q, g p q) :
    c * (m : ℝ) ^ k ≤ ∑ p : Fin k → Fin m, g p (p j) := by
  rw [s3_sum_split j g hg ⟨0, hm⟩, s3_card_tuples j ⟨0, hm⟩, Finset.mul_sum]
  exact Finset.sum_le_sum (fun r _ => hc _)

lemma s3_sum_split_le {k m : ℕ} (hm : 1 ≤ m) (j : Fin k) (g : (Fin k → Fin m) → Fin m → ℝ)
    (hg : ∀ p p' : Fin k → Fin m, (∀ i, i ≠ j → p i = p' i) → ∀ q, g p q = g p' q)
    (c : ℝ) (hc : ∀ p, ∑ q, g p q ≤ c * m) :
    ∑ p : Fin k → Fin m, g p (p j) ≤ c * (m : ℝ) ^ k := by
  rw [s3_sum_split j g hg ⟨0, hm⟩, s3_card_tuples j ⟨0, hm⟩, Finset.mul_sum]
  exact Finset.sum_le_sum (fun r _ => hc _)

/-- Shift-averaged lower bound (`walks.md` §3, from `(15)`–`(16)`): if every bank mean of
`d(z, ·)` is at least `α` and every bank RMS of `d(z₀, ·)` is at most `β`, then
`(1/k) E J_Y(X_1, …, X_k) ≥ α - 2β²/(k u) - u/2` for independent uniform `X_j` over bank `j`. -/
theorem s3_shift_avg_lower {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (P : Fin k → Fin m → X)
    (z₀ : X) (α β : ℝ)
    (H1 : ∀ (z : X) (j : Fin k), α * m ≤ ∑ q, dist z (P j q))
    (H2 : ∀ j : Fin k, ∑ q, dist z₀ (P j q) ^ 2 ≤ β ^ 2 * m) (u : ℝ) (hu : 0 < u) :
    (α - 2 * β ^ 2 / (k * u) - u / 2) * ((m : ℝ) ^ k * k) ≤
      ∑ p : Fin k → Fin m, ⨅ z : X, ∑ j, dist z (P j (p j)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : Nonempty X := ⟨z₀⟩
  let D : (Fin k → Fin m) → Fin k → ℝ := fun p j => dist (s3Walk u z₀ P p j.val) (P j (p j))
  let R : (Fin k → Fin m) → ℝ := fun p => 2 / k * ∑ j, dist z₀ (P j (p j))
  have hJ : ∀ p : Fin k → Fin m,
      ∑ j, D p j - R p ^ 2 / (2 * u) - (k : ℝ) * u / 2 ≤ ⨅ z : X, ∑ j, dist z (P j (p j)) := by
    intro p
    refine le_ciInf (fun z => ?_)
    have hR0 : 0 ≤ R p := by
      have : 0 ≤ ∑ j, dist z₀ (P j (p j)) := Finset.sum_nonneg (fun _ _ => dist_nonneg)
      positivity
    by_cases hz : ∑ j, dist z (P j (p j)) ≤ ∑ j, dist z₀ (P j (p j))
    · have hdz : dist z₀ z ≤ R p := by
        have htri : ∀ j, dist z₀ z ≤ dist z₀ (P j (p j)) + dist z (P j (p j)) := fun j => by
          have := dist_triangle z₀ (P j (p j)) z
          rw [dist_comm (P j (p j)) z] at this
          exact this
        have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => htri j)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_add_distrib] at hs
        change dist z₀ z ≤ 2 / k * ∑ j, dist z₀ (P j (p j))
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      have hsq : dist z₀ z ^ 2 ≤ R p ^ 2 := pow_le_pow_left₀ dist_nonneg hdz 2
      have h1 := s3Walk_lower u hu z₀ P p z
      have h2 : dist z₀ z ^ 2 / (2 * u) ≤ R p ^ 2 / (2 * u) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      change ∑ j, dist (s3Walk u z₀ P p j.val) (P j (p j)) - R p ^ 2 / (2 * u) -
        (k : ℝ) * u / 2 ≤ _
      linarith
    · have h1 := s3Walk_lower u hu z₀ P p z₀
      rw [dist_self] at h1
      have h2 : 0 ≤ R p ^ 2 / (2 * u) := by positivity
      change ∑ j, dist (s3Walk u z₀ P p j.val) (P j (p j)) - R p ^ 2 / (2 * u) -
        (k : ℝ) * u / 2 ≤ _
      push Not at hz
      simp only [zero_pow (two_ne_zero), zero_div, sub_zero] at h1
      linarith
  have hD : ∀ j : Fin k, α * (m : ℝ) ^ k ≤ ∑ p : Fin k → Fin m, D p j := by
    intro j
    refine s3_sum_split_ge hm j (fun p q => dist (s3Walk u z₀ P p j.val) (P j q)) ?_ α ?_
    · intro p p' hpp' q
      rw [s3Walk_congr u z₀ P p p' j.val (fun i hi => hpp' i (fun h => by rw [h] at hi; omega))]
    · intro p
      exact H1 _ j
  have hR2 : ∀ p : Fin k → Fin m,
      R p ^ 2 ≤ 4 / k * ∑ j, dist z₀ (P j (p j)) ^ 2 := by
    intro p
    have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin k))
      (fun j => dist z₀ (P j (p j)))
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    change (2 / k * ∑ j, dist z₀ (P j (p j))) ^ 2 ≤ _
    rw [mul_pow, div_pow]
    have hkpos : (0 : ℝ) < k := by linarith
    calc (2 : ℝ) ^ 2 / (k : ℝ) ^ 2 * (∑ j, dist z₀ (P j (p j))) ^ 2
        ≤ (2 : ℝ) ^ 2 / (k : ℝ) ^ 2 * ((k : ℝ) * ∑ j, dist z₀ (P j (p j)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 4 / k * ∑ j, dist z₀ (P j (p j)) ^ 2 := by field_simp; ring
  have hRsum : ∑ p : Fin k → Fin m, R p ^ 2 ≤ 4 * β ^ 2 * (m : ℝ) ^ k := by
    have h1 : ∀ j : Fin k, ∑ p : Fin k → Fin m, dist z₀ (P j (p j)) ^ 2 ≤
        β ^ 2 * (m : ℝ) ^ k :=
      fun j => s3_sum_split_le hm j (fun _ q => dist z₀ (P j q) ^ 2) (fun _ _ _ _ => rfl)
        (β ^ 2) (fun _ => H2 j)
    calc ∑ p : Fin k → Fin m, R p ^ 2
        ≤ ∑ p : Fin k → Fin m, 4 / k * ∑ j, dist z₀ (P j (p j)) ^ 2 :=
          Finset.sum_le_sum (fun p _ => hR2 p)
      _ = 4 / k * ∑ j : Fin k, ∑ p : Fin k → Fin m, dist z₀ (P j (p j)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 4 / k * ∑ _j : Fin k, β ^ 2 * (m : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => h1 j)) (by positivity)
      _ = 4 * β ^ 2 * (m : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hsumJ := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hJ p)
  have hDtot : α * (m : ℝ) ^ k * k ≤ ∑ p : Fin k → Fin m, ∑ j, D p j := by
    rw [Finset.sum_comm]
    calc α * (m : ℝ) ^ k * k = ∑ _j : Fin k, α * (m : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hD j)
  have hsplit : ∑ p : Fin k → Fin m, (∑ j, D p j - R p ^ 2 / (2 * u) - (k : ℝ) * u / 2) =
      ∑ p : Fin k → Fin m, ∑ j, D p j - (∑ p : Fin k → Fin m, R p ^ 2) / (2 * u) -
        (m : ℝ) ^ k * ((k : ℝ) * u / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hsplit] at hsumJ
  have hRu : (∑ p : Fin k → Fin m, R p ^ 2) / (2 * u) ≤ 4 * β ^ 2 * (m : ℝ) ^ k / (2 * u) :=
    div_le_div_of_nonneg_right hRsum (by positivity)
  have hfin : (α - 2 * β ^ 2 / (k * u) - u / 2) * ((m : ℝ) ^ k * k) =
      α * (m : ℝ) ^ k * k - 4 * β ^ 2 * (m : ℝ) ^ k / (2 * u) -
        (m : ℝ) ^ k * ((k : ℝ) * u / 2) := by
    field_simp
    ring
  rw [hfin]
  linarith

end Walk


/-! ### `(15)` from the edge-site Poincaré inequality, and `(17)` -/

lemma s3_mean_minimizes {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ) :
    ∑ i, (f i - (∑ j, f j) / (Fintype.card ι : ℝ)) ^ 2 ≤ ∑ i, (f i - c) ^ 2 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set μ := (∑ j, f j) / n with hμ
  have hsum : ∑ j, f j = n * μ := by rw [hμ]; field_simp
  have hid : ∑ i, (f i - c) ^ 2 = ∑ i, (f i - μ) ^ 2 + n * (μ - c) ^ 2 := by
    have h1 : ∀ i, (f i - c) ^ 2 = (f i - μ) ^ 2 + (2 * (μ - c) * f i + (c ^ 2 - μ ^ 2)) :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, ← hn]
    ring
  rw [hid]
  nlinarith [mul_nonneg hnpos.le (sq_nonneg (μ - c))]

lemma s3_mean_le_rms {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (∑ i, f i) / (Fintype.card ι : ℝ) ≤ Real.sqrt ((∑ i, f i ^ 2) / (Fintype.card ι : ℝ)) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  apply Real.le_sqrt_of_sq_le
  have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset ι) f
  rw [Finset.card_univ, ← hn] at hcs
  rw [div_pow, div_le_div_iff₀ (by positivity) hnpos]
  nlinarith

section Fifteen

variable {X : Type*} [Cat0GeodesicSpace X] {Mh k m : ℕ} (K : Fin Mh → Fin Mh → ℝ)
  (hK : ∀ e e', 0 ≤ K e e') (Cst : ℝ)
  (hP : ∀ f : Fin Mh → ℝ, ∃ c : ℝ, ∑ e, (f e - c) ^ 2 ≤
    Cst * ∑ e, ∑ e', K e e' * (f e - f e') ^ 2)
  (σ : Fin k → Fin m → Fin Mh) (hσ : ∀ j, Function.Injective (σ j)) (x : Fin Mh → X)
  (z₀ : X) (hz₀ : ∀ z : X, ∑ i, dist z₀ (x i) ^ 2 ≤ ∑ i, dist z (x i) ^ 2)

include hK hP in
lemma s3_var_le (hCst : 0 ≤ Cst) (hMh : 0 < Mh) (z : X) :
    ∑ i, (dist z (x i) - (∑ j, dist z (x j)) / (Mh : ℝ)) ^ 2 ≤
      Cst * ∑ e, ∑ e', K e e' * dist (x e) (x e') ^ 2 := by
  have : Nonempty (Fin Mh) := ⟨⟨0, hMh⟩⟩
  obtain ⟨c, hc⟩ := hP (fun i => dist z (x i))
  have h1 := s3_mean_minimizes (fun i => dist z (x i)) c
  rw [Fintype.card_fin] at h1
  have hlip : ∀ e e', K e e' * (dist z (x e) - dist z (x e')) ^ 2 ≤
      K e e' * dist (x e) (x e') ^ 2 := by
    intro e e'
    refine mul_le_mul_of_nonneg_left ?_ (hK e e')
    have h := abs_dist_sub_le (x e) (x e') z
    rw [dist_comm (x e) z, dist_comm (x e') z] at h
    calc (dist z (x e) - dist z (x e')) ^ 2 = |dist z (x e) - dist z (x e')| ^ 2 :=
          (sq_abs _).symm
      _ ≤ dist (x e) (x e') ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hQ : ∑ e, ∑ e', K e e' * (dist z (x e) - dist z (x e')) ^ 2 ≤
      ∑ e, ∑ e', K e e' * dist (x e) (x e') ^ 2 :=
    Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun e' _ => hlip e e'))
  calc _ ≤ ∑ i, (dist z (x i) - c) ^ 2 := h1
    _ ≤ Cst * ∑ e, ∑ e', K e e' * (dist z (x e) - dist z (x e')) ^ 2 := hc
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ hCst

omit [Cat0GeodesicSpace X] in
lemma s3_card_le (σ : Fin k → Fin m → Fin Mh) (hσ : ∀ j, Function.Injective (σ j))
    (j : Fin k) : m ≤ Mh := by
  have h := Finset.card_le_card (Finset.subset_univ (Finset.univ.image (σ j)))
  rw [Finset.card_image_of_injective _ (hσ j), Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin] at h
  exact h

omit [Cat0GeodesicSpace X] in
lemma s3_sum_image (σ : Fin k → Fin m → Fin Mh) (hσ : ∀ j, Function.Injective (σ j))
    (j : Fin k) (f : Fin Mh → ℝ) :
    ∑ i ∈ Finset.univ.image (σ j), f i = ∑ q, f (σ j q) :=
  Finset.sum_image (fun _ _ _ _ h => hσ j h)

omit [Cat0GeodesicSpace X] in
lemma s3_card_image (σ : Fin k → Fin m → Fin Mh) (hσ : ∀ j, Function.Injective (σ j))
    (j : Fin k) : (Finset.univ.image (σ j)).card = m := by
  rw [Finset.card_image_of_injective _ (hσ j), Finset.card_univ, Fintype.card_fin]

include hK hP hσ hz₀ in
/-- `(15)`, first half: every bank mean of `d(z, ·)` is at least `√v₀ - 2Δ`. -/
lemma s3_H1 (hCst : 0 ≤ Cst) (hm : 0 < m) (j : Fin k) (z : X) :
    (Real.sqrt ((∑ i, dist z₀ (x i) ^ 2) / (Mh : ℝ)) -
        2 * Real.sqrt (Cst * (∑ e, ∑ e', K e e' * dist (x e) (x e') ^ 2) / (m : ℝ))) * m ≤
      ∑ q, dist z (x (σ j q)) := by
  have hmMh := s3_card_le σ hσ j
  have hMh : 0 < Mh := lt_of_lt_of_le hm hmMh
  have : Nonempty (Fin Mh) := ⟨⟨0, hMh⟩⟩
  set Q := ∑ e, ∑ e', K e e' * dist (x e) (x e') ^ 2 with hQdef
  have hQnn : 0 ≤ Q := Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun e' _ =>
    mul_nonneg (hK e e') (sq_nonneg _)))
  have hMhR : (0 : ℝ) < Mh := by exact_mod_cast hMh
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmMhR : (m : ℝ) ≤ Mh := by exact_mod_cast hmMh
  let f : Fin Mh → ℝ := fun i => dist z (x i)
  set μ := (∑ i, f i) / (Mh : ℝ) with hμ
  have hv : (∑ i, dist z₀ (x i) ^ 2) / (Mh : ℝ) ≤ (∑ i, f i ^ 2) / (Mh : ℝ) :=
    div_le_div_of_nonneg_right (hz₀ z) hMhR.le
  have hrms := rms_le_mean_add_std f (fun i => dist_nonneg)
  rw [Fintype.card_fin] at hrms
  have hvar := s3_var_le K hK Cst hP x hCst hMh z
  have hΔ1 : Real.sqrt ((∑ i, (f i - μ) ^ 2) / (Mh : ℝ)) ≤ Real.sqrt (Cst * Q / m) := by
    apply Real.sqrt_le_sqrt
    calc (∑ i, (f i - μ) ^ 2) / (Mh : ℝ) ≤ Cst * Q / Mh :=
          div_le_div_of_nonneg_right hvar hMhR.le
      _ ≤ Cst * Q / m := div_le_div_of_nonneg_left (mul_nonneg hCst hQnn) hmR hmMhR
  have hΔ2 : Real.sqrt ((∑ i, (f i - μ) ^ 2) / (m : ℝ)) ≤ Real.sqrt (Cst * Q / m) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvar hmR.le)
  have hsub := subset_mean_ge f μ (Finset.univ.image (σ j))
    (by rw [s3_card_image σ hσ j]; exact hm)
  rw [s3_card_image σ hσ j, s3_sum_image σ hσ j] at hsub
  have hsv : Real.sqrt ((∑ i, dist z₀ (x i) ^ 2) / (Mh : ℝ)) ≤
      Real.sqrt ((∑ i, f i ^ 2) / (Mh : ℝ)) := Real.sqrt_le_sqrt hv
  have hmean : (Real.sqrt ((∑ i, dist z₀ (x i) ^ 2) / (Mh : ℝ)) -
      2 * Real.sqrt (Cst * Q / m)) ≤ (∑ q, f (σ j q)) / (m : ℝ) := by linarith
  rw [le_div_iff₀ hmR] at hmean
  exact hmean

include hK hP hσ in
/-- `(15)`, second half: every bank RMS of `d(z₀, ·)` is at most `√v₀ + Δ`. -/
lemma s3_H2 (hCst : 0 ≤ Cst) (hm : 0 < m) (j : Fin k) :
    ∑ q, dist z₀ (x (σ j q)) ^ 2 ≤
      (Real.sqrt ((∑ i, dist z₀ (x i) ^ 2) / (Mh : ℝ)) +
        Real.sqrt (Cst * (∑ e, ∑ e', K e e' * dist (x e) (x e') ^ 2) / (m : ℝ))) ^ 2 * m := by
  have hmMh := s3_card_le σ hσ j
  have hMh : 0 < Mh := lt_of_lt_of_le hm hmMh
  have : Nonempty (Fin Mh) := ⟨⟨0, hMh⟩⟩
  set Q := ∑ e, ∑ e', K e e' * dist (x e) (x e') ^ 2 with hQdef
  have hMhR : (0 : ℝ) < Mh := by exact_mod_cast hMh
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let f : Fin Mh → ℝ := fun i => dist z₀ (x i)
  set μ := (∑ i, f i) / (Mh : ℝ) with hμ
  have hμnn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg (fun i _ => dist_nonneg)) hMhR.le
  have hμle := s3_mean_le_rms f
  rw [Fintype.card_fin] at hμle
  have hvar := s3_var_le K hK Cst hP x hCst hMh z₀
  have hS := subset_rms_le f μ hμnn (Finset.univ.image (σ j))
    (by rw [s3_card_image σ hσ j]; exact hm)
  rw [s3_card_image σ hσ j, s3_sum_image σ hσ j] at hS
  have hsubsum : ∑ i ∈ Finset.univ.image (σ j), (f i - μ) ^ 2 ≤ ∑ i, (f i - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hΔ : Real.sqrt ((∑ i ∈ Finset.univ.image (σ j), (f i - μ) ^ 2) / (m : ℝ)) ≤
      Real.sqrt (Cst * Q / m) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hsubsum.trans hvar) hmR.le)
  have hroot : Real.sqrt ((∑ q, f (σ j q) ^ 2) / (m : ℝ)) ≤
      Real.sqrt ((∑ i, dist z₀ (x i) ^ 2) / (Mh : ℝ)) + Real.sqrt (Cst * Q / m) := by
    calc _ ≤ μ + Real.sqrt ((∑ i ∈ Finset.univ.image (σ j), (f i - μ) ^ 2) / (m : ℝ)) := hS
      _ ≤ _ := add_le_add hμle hΔ
  have hnn : 0 ≤ (∑ q, f (σ j q) ^ 2) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hmR.le
  have hsq : (∑ q, f (σ j q) ^ 2) / (m : ℝ) ≤
      (Real.sqrt ((∑ i, dist z₀ (x i) ^ 2) / (Mh : ℝ)) + Real.sqrt (Cst * Q / m)) ^ 2 := by
    calc _ = Real.sqrt ((∑ q, f (σ j q) ^ 2) / (m : ℝ)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
  rw [div_le_iff₀ hmR] at hsq
  exact hsq

end Fifteen

/-- `walks.md` (17) in squared form: from the edge-site Poincaré inequality (constant `Cst`), the
shift-averaged price bound `(14)` `c · E J_Y ≤ R √E`, and `k ≥ 9`, the barycentric variance obeys
`v ≤ a_H² E` with `a_H = (R/(c k) + (2 + 2/√k) √(Cst Mh / m)) / (1 - 2/√k)`. -/
theorem s3_eq17 {X : Type*} [Cat0GeodesicSpace X] [CompleteSpace X] {Mh k m : ℕ}
    (K : Fin Mh → Fin Mh → ℝ) (hK : ∀ e e', 0 ≤ K e e') (Cst : ℝ) (hCst : 0 ≤ Cst)
    (hP : ∀ f : Fin Mh → ℝ, ∃ c : ℝ, ∑ e, (f e - c) ^ 2 ≤
      Cst * ∑ e, ∑ e', K e e' * (f e - f e') ^ 2)
    (σ : Fin k → Fin m → Fin Mh) (hσ : ∀ j, Function.Injective (σ j)) (x : Fin Mh → X)
    (hk : 9 ≤ k) (hm : 1 ≤ m) (c R : ℝ) (hc : 0 < c)
    (h14 : c * ((∑ p : Fin k → Fin m, ⨅ z : X, ∑ j, dist z (x (σ j (p j)))) / (m : ℝ) ^ k) ≤
      R * Real.sqrt ((∑ e, ∑ e', K e e' * dist (x e) (x e') ^ 2) / (Mh : ℝ))) :
    (⨅ z : X, (∑ i, dist z (x i) ^ 2) / (Mh : ℝ)) ≤
      ((R / (c * k) + (2 + 2 / Real.sqrt k) * Real.sqrt (Cst * Mh / m)) /
        (1 - 2 / Real.sqrt k)) ^ 2 *
        ((∑ e, ∑ e', K e e' * dist (x e) (x e') ^ 2) / (Mh : ℝ)) := by
  have hmMh := s3_card_le σ hσ ⟨0, by omega⟩
  have hMh : 0 < Mh := lt_of_lt_of_le hm hmMh
  have hMhR : (0 : ℝ) < Mh := by exact_mod_cast hMh
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : (3 : ℝ) ≤ Real.sqrt k := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hkR
  have hskpos : 0 < Real.sqrt k := by linarith
  set Q := ∑ e, ∑ e', K e e' * dist (x e) (x e') ^ 2 with hQdef
  have hQnn : 0 ≤ Q := Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun e' _ =>
    mul_nonneg (hK e e') (sq_nonneg _)))
  -- barycenter
  have hw1 : ∑ _i : Fin Mh, 1 / (Mh : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨z₀, hb⟩ := s3_exists_barycenter (fun _ : Fin Mh => 1 / (Mh : ℝ))
    (fun _ => by positivity) hw1 x
  have : Nonempty X := ⟨z₀⟩
  have hz₀ : ∀ z : X, ∑ i, dist z₀ (x i) ^ 2 ≤ ∑ i, dist z (x i) ^ 2 := by
    intro z
    have h := hb z
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h
    exact le_of_mul_le_mul_left h (by positivity)
  set v₀ := (∑ i, dist z₀ (x i) ^ 2) / (Mh : ℝ) with hv₀
  have hv₀nn : 0 ≤ v₀ := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hMhR.le
  have hvle : (⨅ z : X, (∑ i, dist z (x i) ^ 2) / (Mh : ℝ)) ≤ v₀ :=
    ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact div_nonneg (Finset.sum_nonneg
      (fun _ _ => sq_nonneg _)) hMhR.le⟩ z₀
  set Δ := Real.sqrt (Cst * Q / m) with hΔ
  have hΔnn : 0 ≤ Δ := Real.sqrt_nonneg _
  set E := Q / (Mh : ℝ) with hE
  have hEnn : 0 ≤ E := div_nonneg hQnn hMhR.le
  have hΔE : Δ = Real.sqrt (Cst * Mh / m) * Real.sqrt E := by
    rw [hΔ, hE, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  set a := (R / (c * k) + (2 + 2 / Real.sqrt k) * Real.sqrt (Cst * Mh / m)) /
    (1 - 2 / Real.sqrt k) with ha
  have hden : 0 < 1 - 2 / Real.sqrt k := by
    rw [sub_pos, div_lt_one hskpos]; linarith
  -- main inequality `√v₀ ≤ a √E`
  have hmain : Real.sqrt v₀ ≤ a * Real.sqrt E := by
    set β := Real.sqrt v₀ + Δ with hβ
    by_cases hβ0 : β = 0
    · have hs0 : Real.sqrt v₀ = 0 := by
        have := Real.sqrt_nonneg v₀; linarith
      have hD0 : Δ = 0 := by have := Real.sqrt_nonneg v₀; linarith
      rw [hs0]
      -- `a √E ≥ 0` follows from (14) with `Δ = 0`
      have hJnn : 0 ≤ ∑ p : Fin k → Fin m, ⨅ z : X, ∑ j, dist z (x (σ j (p j))) :=
        Finset.sum_nonneg (fun p _ => le_ciInf (fun z =>
          Finset.sum_nonneg (fun _ _ => dist_nonneg)))
      have hRnn : 0 ≤ R * Real.sqrt E := by
        have : 0 ≤ c * ((∑ p : Fin k → Fin m, ⨅ z : X, ∑ j, dist z (x (σ j (p j)))) /
            (m : ℝ) ^ k) := mul_nonneg hc.le (div_nonneg hJnn (by positivity))
        linarith
      have h2 : 0 ≤ (2 + 2 / Real.sqrt k) * Real.sqrt (Cst * Mh / m) * Real.sqrt E := by
        positivity
      have : a * Real.sqrt E = (R * Real.sqrt E / (c * k) +
          (2 + 2 / Real.sqrt k) * Real.sqrt (Cst * Mh / m) * Real.sqrt E) /
          (1 - 2 / Real.sqrt k) := by rw [ha]; ring
      rw [this]
      apply div_nonneg _ hden.le
      have : 0 ≤ R * Real.sqrt E / (c * k) := div_nonneg hRnn (by positivity)
      linarith
    have hβpos : 0 < β := lt_of_le_of_ne (by positivity) (Ne.symm hβ0)
    set u := 2 * β / Real.sqrt k with hu
    have hupos : 0 < u := by positivity
    have hH1 : ∀ (z : X) (j : Fin k), (Real.sqrt v₀ - 2 * Δ) * m ≤ ∑ q, dist z (x (σ j q)) :=
      fun z j => s3_H1 K hK Cst hP σ hσ x z₀ hz₀ hCst hm j z
    have hH2 : ∀ j : Fin k, ∑ q, dist z₀ (x (σ j q)) ^ 2 ≤ β ^ 2 * m :=
      fun j => s3_H2 K hK Cst hP σ hσ x z₀ hCst hm j
    have hlow := s3_shift_avg_lower (by omega) hm (fun j q => x (σ j q)) z₀
      (Real.sqrt v₀ - 2 * Δ) β hH1 hH2 u hupos
    have hkk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
    have e1 : 2 * β ^ 2 / (k * u) = β / Real.sqrt k := by
      rw [hu]
      nth_rw 1 [← hkk]
      have h1 := hskpos.ne'
      have h2 := hβpos.ne'
      field_simp
    have e2 : u / 2 = β / Real.sqrt k := by rw [hu]; ring
    have hsimp : Real.sqrt v₀ - 2 * Δ - 2 * β ^ 2 / (k * u) - u / 2 =
        Real.sqrt v₀ * (1 - 2 / Real.sqrt k) - Δ * (2 + 2 / Real.sqrt k) := by
      rw [e1, e2, hβ]
      ring
    rw [hsimp] at hlow
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    have hJ : ∑ p : Fin k → Fin m, ⨅ z : X, ∑ j, dist z (x (σ j (p j))) ≤
        R * Real.sqrt E * (m : ℝ) ^ k / c := by
      rw [le_div_iff₀ hc]
      have := h14
      rw [mul_div_assoc', div_le_iff₀ hmk] at this
      linarith
    have hkpos : (0 : ℝ) < k := by linarith
    have hfin : (Real.sqrt v₀ * (1 - 2 / Real.sqrt k) - Δ * (2 + 2 / Real.sqrt k)) * k ≤
        R * Real.sqrt E / c := by
      have h1 := hlow.trans hJ
      have h2 : (Real.sqrt v₀ * (1 - 2 / Real.sqrt k) - Δ * (2 + 2 / Real.sqrt k)) *
          ((m : ℝ) ^ k * k) = ((Real.sqrt v₀ * (1 - 2 / Real.sqrt k) -
            Δ * (2 + 2 / Real.sqrt k)) * k) * (m : ℝ) ^ k := by ring
      rw [h2, show R * Real.sqrt E * (m : ℝ) ^ k / c = (R * Real.sqrt E / c) * (m : ℝ) ^ k
        by ring] at h1
      exact le_of_mul_le_mul_right h1 hmk
    have hfin2 : Real.sqrt v₀ * (1 - 2 / Real.sqrt k) ≤
        R * Real.sqrt E / (c * k) + Δ * (2 + 2 / Real.sqrt k) := by
      have : (Real.sqrt v₀ * (1 - 2 / Real.sqrt k) - Δ * (2 + 2 / Real.sqrt k)) ≤
          R * Real.sqrt E / c / k := by rw [le_div_iff₀ hkpos]; exact hfin
      rw [div_div] at this
      linarith
    rw [ha, hΔE] at *
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have : (R / (c * k) + (2 + 2 / Real.sqrt k) * Real.sqrt (Cst * Mh / m)) * Real.sqrt E =
        R * Real.sqrt E / (c * k) + Real.sqrt (Cst * Mh / m) * Real.sqrt E *
          (2 + 2 / Real.sqrt k) := by ring
    rw [this]
    linarith
  have haE : 0 ≤ a * Real.sqrt E := le_trans (Real.sqrt_nonneg _) hmain
  calc (⨅ z : X, (∑ i, dist z (x i) ^ 2) / (Mh : ℝ)) ≤ v₀ := hvle
    _ = Real.sqrt v₀ ^ 2 := (Real.sq_sqrt hv₀nn).symm
    _ ≤ (a * Real.sqrt E) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmain 2
    _ = a ^ 2 * E := by rw [mul_pow, Real.sq_sqrt hEnn]


/-- `(17)` at a test space for a degree-4 walk `G` with edge-site Poincaré constant `Cst`. -/
theorem s3_eq17_testSpace (T : TestSpace) {Mh k m : ℕ} (G : Deg4Graph Mh) (Cst : ℝ)
    (hCst : 0 ≤ Cst)
    (hP : ∀ f : Fin Mh → ℝ, ∃ c : ℝ, ∑ e, (f e - c) ^ 2 ≤
      Cst * ∑ e, ∑ e', G.kernel e e' * (f e - f e') ^ 2)
    (σ : Fin k → Fin m → Fin Mh) (hσ : ∀ j, Function.Injective (σ j))
    (x : Fin Mh → T.Carrier) (hk : 9 ≤ k) (hm : 1 ≤ m) (c R : ℝ) (hc : 0 < c)
    (h14 : c * ((∑ p : Fin k → Fin m, J_centerSum T (fun j => x (σ j (p j)))) / (m : ℝ) ^ k) ≤
      R * Real.sqrt (G.energy T x)) :
    (⨅ z : T.Carrier, (∑ i : Fin Mh,
        @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist z (x i) ^ 2) / (Mh : ℝ)) ≤
      ((R / (c * k) + (2 + 2 / Real.sqrt k) * Real.sqrt (Cst * Mh / m)) /
        (1 - 2 / Real.sqrt k)) ^ 2 * G.energy T x := by
  let _ : Cat0GeodesicSpace T.Carrier := geomToWalksCat0 T.cat0
  have : CompleteSpace T.Carrier := T.complete
  have hmMh := s3_card_le σ hσ ⟨0, by omega⟩
  have hMh0 : Mh ≠ 0 := by omega
  have hE : G.energy T x = (∑ e, ∑ e', G.kernel e e' * dist (x e) (x e') ^ 2) / (Mh : ℝ) := by
    unfold Deg4Graph.energy
    rw [if_neg hMh0]
  have hK : ∀ e e', 0 ≤ G.kernel e e' := fun e e' => by
    unfold Deg4Graph.kernel; positivity
  rw [hE] at h14 ⊢
  exact s3_eq17 G.kernel hK Cst hCst hP σ hσ x hk hm c R hc h14


/-! ### Asymptotic constant bookkeeping for `(18)` -/

/-- If `g < √(3/25)`, then `(g √(L + c₀) + K ⁴√(L + c₀))² ≤ (3/25) L` for all large `L`. -/
lemma s3_asymp_sqrt (g K c₀ : ℝ) (hg0 : 0 ≤ g) (hgt : g < Real.sqrt (3 / 25)) (hK : 0 ≤ K)
    (hc₀ : 0 ≤ c₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      (g * Real.sqrt (L + c₀) + K * Real.sqrt (Real.sqrt (L + c₀))) ^ 2 ≤ 3 / 25 * L := by
  set q := Real.sqrt (3 / 25) - g with hq
  have hqpos : 0 < q := by rw [hq]; linarith
  set S₀ := (2 * K + g * Real.sqrt c₀) / q + 1 with hS₀
  have hS₀1 : 1 ≤ S₀ := by
    have : 0 ≤ (2 * K + g * Real.sqrt c₀) / q := by positivity
    linarith
  refine ⟨max c₀ (S₀ ^ 4), fun L hL => ?_⟩
  have hLc : c₀ ≤ L := le_trans (le_max_left _ _) hL
  have hLS : S₀ ^ 4 ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 ≤ L := le_trans hc₀ hLc
  set s := Real.sqrt (Real.sqrt L) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsS : S₀ ≤ s := by
    have h1 : S₀ ^ 2 ≤ Real.sqrt L := by
      rw [show S₀ ^ 4 = (S₀ ^ 2) ^ 2 by ring] at hLS
      calc S₀ ^ 2 = Real.sqrt ((S₀ ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLS
    calc S₀ = Real.sqrt (S₀ ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ s := Real.sqrt_le_sqrt h1
  -- main term
  have hm1 : Real.sqrt (L + c₀) ≤ Real.sqrt L + Real.sqrt c₀ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hL0, Real.sq_sqrt hc₀, Real.sqrt_nonneg L, Real.sqrt_nonneg c₀,
      mul_nonneg (Real.sqrt_nonneg L) (Real.sqrt_nonneg c₀)]
  -- error term `⁴√(L + c₀) ≤ 2 ⁴√L`
  have hm2 : Real.sqrt (Real.sqrt (L + c₀)) ≤ 2 * s := by
    have h1 : Real.sqrt (L + c₀) ≤ 4 * Real.sqrt L := by
      have h2L : L + c₀ ≤ 16 * L := by linarith
      calc Real.sqrt (L + c₀) ≤ Real.sqrt (16 * L) := Real.sqrt_le_sqrt h2L
        _ = 4 * Real.sqrt L := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (Real.sqrt (L + c₀)) ≤ Real.sqrt (4 * Real.sqrt L) := Real.sqrt_le_sqrt h1
      _ = 2 * s := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hgoal : g * Real.sqrt (L + c₀) + K * Real.sqrt (Real.sqrt (L + c₀)) ≤
      Real.sqrt (3 / 25) * Real.sqrt L := by
    have hA : g * Real.sqrt (L + c₀) ≤ g * Real.sqrt L + g * Real.sqrt c₀ := by
      have := mul_le_mul_of_nonneg_left hm1 hg0; linarith
    have hB : K * Real.sqrt (Real.sqrt (L + c₀)) ≤ 2 * K * s := by
      have := mul_le_mul_of_nonneg_left hm2 hK; linarith
    have hC : g * Real.sqrt c₀ + 2 * K * s ≤ q * (s * s) := by
      have hSq : (2 * K + g * Real.sqrt c₀) ≤ q * (S₀ - 1) := by
        rw [hS₀]; field_simp; linarith
      have hgc : 0 ≤ g * Real.sqrt c₀ := by positivity
      have h1 : q * (S₀ - 1) * s ≤ q * s * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hqpos.le) hs0
      have h2 := mul_le_mul_of_nonneg_right hSq hs0
      have h3 : g * Real.sqrt c₀ ≤ g * Real.sqrt c₀ * s :=
        le_mul_of_one_le_right hgc (by linarith)
      nlinarith
    have hss : s * s = Real.sqrt L := by rw [← hs2]; ring
    rw [hss] at hC
    have : Real.sqrt (3 / 25) * Real.sqrt L = g * Real.sqrt L + q * Real.sqrt L := by
      rw [hq]; ring
    linarith
  have hlhs0 : 0 ≤ g * Real.sqrt (L + c₀) + K * Real.sqrt (Real.sqrt (L + c₀)) := by positivity
  calc (g * Real.sqrt (L + c₀) + K * Real.sqrt (Real.sqrt (L + c₀))) ^ 2
      ≤ (Real.sqrt (3 / 25) * Real.sqrt L) ^ 2 := pow_le_pow_left₀ hlhs0 hgoal 2
    _ = 3 / 25 * L := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hL0]

/-- `⌈log₂ M⌉ ≤ log₂ M + 1`. -/
lemma s3_clog_le_logb (M : ℕ) (hM : 1 ≤ M) :
    (Nat.clog 2 M : ℝ) ≤ Real.logb 2 M + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 M) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have : 0 ≤ Real.logb 2 (M : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
    linarith
  · have hlt : 2 ^ (Nat.clog 2 M - 1) < M := Nat.pow_pred_clog_lt_self (by norm_num)
      (by
        by_contra hle
        push Not at hle
        have : Nat.clog 2 M = 0 := Nat.clog_of_right_le_one (by omega) _
        omega)
    have hltR : ((2 : ℝ) ^ (Nat.clog 2 M - 1)) < (M : ℝ) := by exact_mod_cast hlt
    have hlog : ((Nat.clog 2 M - 1 : ℕ) : ℝ) < Real.logb 2 M := by
      have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hltR
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have hcast : ((Nat.clog 2 M - 1 : ℕ) : ℝ) = (Nat.clog 2 M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hlog
    linarith


lemma s3_logb_le_four_sqrt (x : ℝ) (hx : 1 ≤ x) : Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at this ⊢
    linarith
  have hlx : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- Monotone bound `(ρ/(1-ε) + K₁√ρ)/(1 - 2/s) ≤ g √(L+c₀) + K ⁴√(L+c₀)` from
`ρ ≤ γ √(L + c₀)`. -/
lemma s3_a_bound (ρ L c₀ γ K₁ ε sk : ℝ) (hγ : 0 ≤ γ) (hK₁ : 0 ≤ K₁)
    (hε : ε < 1) (hsk : 2 < sk) (hρL : ρ ≤ γ * Real.sqrt (L + c₀)) :
    (ρ / (1 - ε) + K₁ * Real.sqrt ρ) / (1 - 2 / sk) ≤
      γ / ((1 - ε) * (1 - 2 / sk)) * Real.sqrt (L + c₀) +
        K₁ * Real.sqrt γ / (1 - 2 / sk) * Real.sqrt (Real.sqrt (L + c₀)) := by
  have hden : 0 < 1 - 2 / sk := by
    rw [sub_pos, div_lt_one (by linarith)]; exact hsk
  have he : 0 < 1 - ε := by linarith
  have hsq : Real.sqrt ρ ≤ Real.sqrt γ * Real.sqrt (Real.sqrt (L + c₀)) := by
    rw [← Real.sqrt_mul hγ]
    exact Real.sqrt_le_sqrt hρL
  have h1 : ρ / (1 - ε) ≤ γ * Real.sqrt (L + c₀) / (1 - ε) :=
    div_le_div_of_nonneg_right hρL he.le
  have h2 : K₁ * Real.sqrt ρ ≤ K₁ * (Real.sqrt γ * Real.sqrt (Real.sqrt (L + c₀))) :=
    mul_le_mul_of_nonneg_left hsq hK₁
  have h3 : (ρ / (1 - ε) + K₁ * Real.sqrt ρ) / (1 - 2 / sk) ≤
      (γ * Real.sqrt (L + c₀) / (1 - ε) +
        K₁ * (Real.sqrt γ * Real.sqrt (Real.sqrt (L + c₀)))) / (1 - 2 / sk) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  calc _ ≤ _ := h3
    _ = _ := by field_simp


/-- Rewriting `R/(c k) + C √(Cst Mh/m)` as `ρ/(1-ε) + K₁ √ρ` with `ρ = Mh/(kmb)`. -/
lemma s3_a_rewrite (Mh m b k ε Cst Ccoef : ℝ) (hMh : 0 < Mh) (hm : 0 < m) (hb : 0 < b)
    (hk : 0 < k) (hε : ε < 1) (hCst : 0 ≤ Cst) :
    (Mh + 15 * b * Real.sqrt ((k * m * b) * Mh)) / (m * b * (1 - ε) * k) +
        Ccoef * Real.sqrt (Cst * Mh / m) =
      Mh / (k * m * b) / (1 - ε) + (15 * b / (1 - ε) + Ccoef *
        Real.sqrt (Cst * (k * b))) * Real.sqrt (Mh / (k * m * b)) := by
  have he : 0 < 1 - ε := by linarith
  have hN : 0 < k * m * b := by positivity
  have h1 : Real.sqrt ((k * m * b) * Mh) = (k * m * b) * Real.sqrt (Mh / (k * m * b)) := by
    rw [show (k * m * b) * Mh = (k * m * b) ^ 2 * (Mh / (k * m * b)) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le]
  have h2 : Real.sqrt (Cst * Mh / m) =
      Real.sqrt (Cst * (k * b)) * Real.sqrt (Mh / (k * m * b)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [h1, h2]
  field_simp
  ring

/-- `walks.md` (18) bookkeeping for `k = 10000`, `ε = 1/100`, `A = 65536`, `D ≤ b`: for all large
data lengths `M`, every `(s, m, Mh)` obeying the circuit-size, `(12)`, and parsing constraints
gives `a_H² ≤ (3/25) log₂ Mh`. -/
theorem s3_final_ineq (b D : ℕ) (hb : 1 ≤ b) (hDb : D ≤ b) (Cst : ℝ) (hCst : 0 ≤ Cst) :
    ∃ Mbig : ℕ, ∀ M m : ℕ, Mbig ≤ M →
      (M : ℝ) - 10000 * (Real.logb 2 M + 1) - (10000 * b + D) ≤ (m : ℝ) * (10000 * b + D) →
      1 ≤ m ∧ (999 / 1000 : ℝ) * M ≤ (m : ℝ) * (10000 * b + D) ∧ ∀ s Mh : ℕ,
      (s : ℝ) ≤ 11 / 100 * M * Real.sqrt (Real.logb 2 M) →
      2 * 65536 * Mh ≤ (3 * 65536 + 96) * (2 * s + 4) →
      10000 * m * b ≤ Mh →
      ((((Mh : ℝ) + 15 * b * Real.sqrt (((10000 * m * b : ℕ) : ℝ) * Mh)) /
          ((m : ℝ) * b * (1 - 1 / 100) * ((10000 : ℕ) : ℝ)) +
          (2 + 2 / Real.sqrt ((10000 : ℕ) : ℝ)) * Real.sqrt (Cst * Mh / m)) /
        (1 - 2 / Real.sqrt ((10000 : ℕ) : ℝ))) ^ 2 ≤ 3 / 25 * Real.logb 2 Mh := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hDbR : (D : ℝ) ≤ b := by exact_mod_cast hDb
  have hsq : Real.sqrt ((10000 : ℕ) : ℝ) = 100 := by
    rw [show ((10000 : ℕ) : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set P : ℝ := 10000 * b + D with hP
  have hPpos : 0 < P := by positivity
  set lam : ℝ := (999 / 1000) / (10001 / 10000) with hlam
  set γ : ℝ := (3 * 65536 + 96) / (2 * 65536) * (22 / 100) * (1001 / 1000) / lam with hγ
  set c₀ : ℝ := Real.logb 2 (1 / lam) with hc₀
  have hc₀nn : 0 ≤ c₀ := Real.logb_nonneg (by norm_num) (by rw [hlam]; norm_num)
  set K₁ : ℝ := 15 * b / (1 - 1 / 100) + (2 + 2 / 100) * Real.sqrt (Cst * (10000 * b)) with hK₁
  have hK₁nn : 0 ≤ K₁ := by positivity
  set g : ℝ := γ / ((1 - 1 / 100) * (1 - 2 / 100)) with hg
  set K : ℝ := K₁ * Real.sqrt γ / (1 - 2 / 100) with hK
  have hγnn : 0 ≤ γ := by rw [hγ, hlam]; norm_num
  have hgnn : 0 ≤ g := by rw [hg]; positivity
  have hKnn : 0 ≤ K := by rw [hK]; positivity
  have hglt : g < Real.sqrt (3 / 25) := by
    rw [Real.lt_sqrt hgnn, hg, hγ, hlam]
    norm_num
  obtain ⟨L₀, hL₀⟩ := s3_asymp_sqrt g K c₀ hgnn hglt hKnn hc₀nn
  set T₁ : ℝ := ((50000 + P) * 1000) ^ 2 with hT₁
  set T₂ : ℝ := (2 : ℝ) ^ (L₀ + c₀) with hT₂
  refine ⟨max 20000 (max (Nat.ceil T₁) (Nat.ceil T₂)), ?_⟩
  intro M m hM hpar
  have hM20 : (20000 : ℝ) ≤ M := by
    have : 20000 ≤ M := le_trans (le_max_left _ _) hM
    exact_mod_cast this
  have hMT₁ : T₁ ≤ M := by
    have h1 : Nat.ceil T₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
    exact le_trans (Nat.le_ceil T₁) (by exact_mod_cast h1)
  have hMT₂ : T₂ ≤ M := by
    have h1 : Nat.ceil T₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
    exact le_trans (Nat.le_ceil T₂) (by exact_mod_cast h1)
  have hMpos : (0 : ℝ) < M := by linarith
  set ℓ := Real.logb 2 (M : ℝ) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hℓ4 := s3_logb_le_four_sqrt (M : ℝ) (by linarith)
  have hsqM1 : 1 ≤ Real.sqrt (M : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqMT : (50000 + P) * 1000 ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (50000 + P) * 1000)]
    exact Real.sqrt_le_sqrt hMT₁
  have hMsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = M := Real.mul_self_sqrt hMpos.le
  -- (D2)–(D3): `m P ≥ (1 - δ) M`
  have hD2 : 10000 * (ℓ + 1) + P ≤ 1 / 1000 * M := by
    have h1 : 10000 * (ℓ + 1) + P ≤ (50000 + P) * Real.sqrt (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqM1 hPpos.le
      linarith
    have h2 : (50000 + P) * Real.sqrt (M : ℝ) ≤ 1 / 1000 * M := by
      have h3 := mul_le_mul_of_nonneg_right hsqMT (Real.sqrt_nonneg (M : ℝ))
      linarith
    linarith
  have hmP : (999 / 1000) * M ≤ (m : ℝ) * P := by linarith
  have hmpos : (0 : ℝ) < m := by
    by_contra hneg
    push Not at hneg
    have : (m : ℝ) * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hPpos.le
    linarith
  have hm1 : 1 ≤ m := by exact_mod_cast hmpos
  refine ⟨hm1, hmP, fun s Mh hs h12 hN => ?_⟩
  -- N := 10000 m b
  have hNR : ((10000 * m * b : ℕ) : ℝ) = 10000 * m * b := by push_cast; ring
  have hκ : P ≤ 10001 / 10000 * (10000 * b) := by rw [hP]; linarith
  have hNlam : lam * M ≤ 10000 * (m : ℝ) * b := by
    have h1 : (999 / 1000) * M ≤ (m : ℝ) * (10001 / 10000 * (10000 * b)) :=
      hmP.trans (mul_le_mul_of_nonneg_left hκ hmpos.le)
    rw [hlam, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    have e : (m : ℝ) * (10001 / 10000 * (10000 * b)) = 10000 * m * b * (10001 / 10000) := by
      ring
    linarith
  have hNpos : (0 : ℝ) < 10000 * m * b := by positivity
  have hMhN : (10000 * (m : ℝ) * b) ≤ Mh := by exact_mod_cast hN
  have hMhpos : (0 : ℝ) < Mh := lt_of_lt_of_le hNpos hMhN
  -- (D4)–(D6): `ρ ≤ γ √ℓ`
  have hsqℓ1 : 1 ≤ Real.sqrt ℓ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hℓ1
  have h12R : 2 * 65536 * (Mh : ℝ) ≤ (3 * 65536 + 96) * (2 * s + 4) := by exact_mod_cast h12
  have hMℓ : 20000 ≤ (M : ℝ) * Real.sqrt ℓ := by
    have := mul_le_mul_of_nonneg_left hsqℓ1 hMpos.le
    linarith
  have hs4 : 2 * (s : ℝ) + 4 ≤ 22 / 100 * (1001 / 1000) * M * Real.sqrt ℓ := by
    have e1 : 11 / 100 * (M : ℝ) * Real.sqrt ℓ = 11 / 100 * ((M : ℝ) * Real.sqrt ℓ) := by ring
    have e2 : 22 / 100 * (1001 / 1000) * (M : ℝ) * Real.sqrt ℓ =
        22 / 100 * (1001 / 1000) * ((M : ℝ) * Real.sqrt ℓ) := by ring
    linarith
  have hMhbound : (Mh : ℝ) ≤ (3 * 65536 + 96) / (2 * 65536) * (22 / 100) * (1001 / 1000) * M *
      Real.sqrt ℓ := by
    have h1 : (Mh : ℝ) ≤ (3 * 65536 + 96) * (2 * s + 4) / (2 * 65536) := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    calc (Mh : ℝ) ≤ (3 * 65536 + 96) * (2 * s + 4) / (2 * 65536) := h1
      _ ≤ (3 * 65536 + 96) * (22 / 100 * (1001 / 1000) * M * Real.sqrt ℓ) / (2 * 65536) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs4 (by norm_num))
            (by norm_num)
      _ = _ := by ring
  set ρ := (Mh : ℝ) / (10000 * m * b) with hρ
  have hρnn : 0 ≤ ρ := by positivity
  have hρℓ : ρ ≤ γ * Real.sqrt ℓ := by
    rw [hρ, div_le_iff₀ hNpos, hγ]
    have hlampos : 0 < lam := by rw [hlam]; norm_num
    calc (Mh : ℝ) ≤ (3 * 65536 + 96) / (2 * 65536) * (22 / 100) * (1001 / 1000) * M *
          Real.sqrt ℓ := hMhbound
      _ = (3 * 65536 + 96) / (2 * 65536) * (22 / 100) * (1001 / 1000) / lam * Real.sqrt ℓ *
          (lam * M) := by field_simp
      _ ≤ (3 * 65536 + 96) / (2 * 65536) * (22 / 100) * (1001 / 1000) / lam * Real.sqrt ℓ *
          (10000 * m * b) := by
        apply mul_le_mul_of_nonneg_left hNlam
        positivity
  -- (D7): `ℓ ≤ L + c₀`
  set L := Real.logb 2 (Mh : ℝ) with hL
  have hℓL : ℓ ≤ L + c₀ := by
    have hlampos : 0 < lam := by rw [hlam]; norm_num
    have h1 : Real.logb 2 (lam * M) ≤ L :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (hNlam.trans hMhN)
    rw [Real.logb_mul hlampos.ne' hMpos.ne'] at h1
    have h2 : c₀ = - Real.logb 2 lam := by
      rw [hc₀, one_div, Real.logb_inv]
    linarith
  have hρL : ρ ≤ γ * Real.sqrt (L + c₀) :=
    hρℓ.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hℓL) hγnn)
  -- (D8): `L ≥ L₀`
  have hLL₀ : L₀ ≤ L := by
    have h1 : L₀ + c₀ ≤ ℓ := by
      rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) hMpos]
      exact hMT₂
    linarith
  -- (D9)–(D10)
  have hgoal_eq : ((((Mh : ℝ) + 15 * b * Real.sqrt (((10000 * m * b : ℕ) : ℝ) * Mh)) /
          ((m : ℝ) * b * (1 - 1 / 100) * ((10000 : ℕ) : ℝ)) +
          (2 + 2 / Real.sqrt ((10000 : ℕ) : ℝ)) * Real.sqrt (Cst * Mh / m)) /
        (1 - 2 / Real.sqrt ((10000 : ℕ) : ℝ))) =
      (ρ / (1 - 1 / 100) + K₁ * Real.sqrt ρ) / (1 - 2 / 100) := by
    have h := s3_a_rewrite (Mh : ℝ) m b 10000 (1 / 100) Cst (2 + 2 / 100) hMhpos hmpos
      (by linarith) (by norm_num) (by norm_num) hCst
    rw [hNR, hsq, hρ, hK₁, ← h]
    push_cast
    ring_nf
  have hab := s3_a_bound ρ L c₀ γ K₁ (1 / 100) 100 hγnn hK₁nn (by norm_num) (by norm_num) hρL
  rw [← hg, ← hK] at hab
  have hlhs_nn : 0 ≤ (ρ / (1 - 1 / 100) + K₁ * Real.sqrt ρ) / (1 - 2 / 100) := by positivity
  rw [hgoal_eq]
  calc ((ρ / (1 - 1 / 100) + K₁ * Real.sqrt ρ) / (1 - 2 / 100)) ^ 2
      ≤ (g * Real.sqrt (L + c₀) + K * Real.sqrt (Real.sqrt (L + c₀))) ^ 2 :=
        pow_le_pow_left₀ hlhs_nn hab 2
    _ ≤ 3 / 25 * L := hL₀ L hLL₀


/-! ### Assembly of `walks.md` §3 from the circuit-transport interface `(14)` -/

lemma s3_energy_nonneg {Mh : ℕ} (G : Deg4Graph Mh) (T : TestSpace) (x : Fin Mh → T.Carrier) :
    0 ≤ G.energy T x := by
  unfold Deg4Graph.energy
  split_ifs with h
  · exact le_rfl
  · apply div_nonneg _ (Nat.cast_nonneg _)
    refine Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun e' _ => ?_))
    unfold Deg4Graph.kernel
    exact mul_nonneg (by positivity) (sq_nonneg _)

/-- Real form of the `ShiftTableTest` block-count parse: `m P ≥ M - k(log₂ M + 1) - P`. -/
lemma s3_parse_bound (M t b : ℕ) (hM : 1 ≤ M) :
    (M : ℝ) - 10000 * (Real.logb 2 M + 1) - (10000 * b + 2 ^ (10000 * t) : ℕ) ≤
      (((M - 10000 * Nat.clog 2 M) / (10000 * b + 2 ^ (10000 * t)) : ℕ) : ℝ) *
        ((10000 * b + 2 ^ (10000 * t) : ℕ) : ℝ) := by
  set P := 10000 * b + 2 ^ (10000 * t) with hP
  set h := Nat.clog 2 M with hh
  have hPpos : 0 < P := by positivity
  have hdiv := Nat.div_add_mod (M - 10000 * h) P
  have hmod := Nat.mod_lt (M - 10000 * h) hPpos
  have hsub : (M : ℝ) - 10000 * h ≤ ((M - 10000 * h : ℕ) : ℝ) := by
    rcases le_total (10000 * h) M with hle | hle
    · rw [Nat.cast_sub hle]; push_cast; exact le_rfl
    · have : (M : ℝ) ≤ 10000 * h := by exact_mod_cast hle
      have : (0 : ℝ) ≤ ((M - 10000 * h : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  have hclog := s3_clog_le_logb M hM
  have hdivR : (((M - 10000 * h) / P : ℕ) : ℝ) * (P : ℝ) + ((M - 10000 * h) % P : ℕ) =
      ((M - 10000 * h : ℕ) : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hdiv
    push_cast at this ⊢
    linarith
  have hmodR : (((M - 10000 * h) % P : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hmod.le
  rw [← hh] at hclog
  nlinarith

/-- `walks.md` §3 assembled: from `GeometryBridgeProp` and the circuit-transport interface
`(13)`–`(14)` (`s3a_shift_averaged_bound`), small `ShiftTableTest` circuits yield arbitrarily large
degree-4 graphs with `v(x) ≤ (3/25) log₂ M · E_G(x)` in every test space. -/
theorem s3_assembly (hG : GeometryBridgeProp)
    (hS3A : ∀ (k t b : ℕ), 9 ≤ k → 1 ≤ t → 3 ≤ b → t ∣ b → ∀ (ε : ℝ), 0 < ε → ε < 1 →
      (∀ (T : TestSpace) (x : Fin k → T.Carrier), ∃ (A : (Fin k → Fin (2 ^ t)) → ZMod 2)
        (hA : ∃ a, A a ≠ 0), (1 - ε) * J_centerSum T x ≤ T.price (kLegTensor x t A hA) / (t : ℝ)) →
      ∀ (A : ℕ), 2 ≤ A → ∀ (M s : ℕ),
        2 ≤ (M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)) →
        A ≤ k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b →
        ModelTransfer.B2SizeLe (ShiftTableTest k t b M) s →
        ∃ (G₂ : CubicLeafGraph)
          (σ : Fin k → Fin ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) → Fin G₂.numEdges),
          (∀ j, Function.Injective (σ j)) ∧
          k * ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b ≤ G₂.numEdges ∧
          2 * A * G₂.numEdges ≤ (3 * A + 96) * (2 * s + 4) ∧
          (∀ f : Fin G₂.numEdges → ℝ, ∃ c : ℝ, ∑ e, (f e - c) ^ 2 ≤
            (1 / 3 + 2 * (2 * (1000000 * (((3 * A : ℕ) : ℝ) + 21) ^ 2))) *
            ∑ e, ∑ e', G₂.toDeg4Graph.kernel e e' * (f e - f e') ^ 2) ∧
          ∀ (T : TestSpace) (x : Fin G₂.numEdges → T.Carrier),
            (((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)) : ℕ) : ℝ) * b * (1 - ε) *
              ((∑ p : Fin k → Fin ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))),
                J_centerSum T (fun j => x (σ j (p j)))) /
                ((((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t)) : ℕ) : ℝ)) ^ k) ≤
              ((G₂.numEdges : ℝ) + 15 * b * Real.sqrt (((k *
                ((M - k * Nat.clog 2 M) / (k * b + 2 ^ (k * t))) * b : ℕ) : ℝ) * G₂.numEdges)) *
                Real.sqrt (G₂.toDeg4Graph.energy T x)) :
    ∃ k t b : ℕ, 9 ≤ k ∧ 1 ≤ t ∧ 3 ≤ b ∧ t ∣ b ∧
      ((∀ M₀ : ℕ, ∃ M ≥ M₀,
        ModelTransfer.B2SizeLe (ShiftTableTest k t b M)
          (Nat.floor ((11 / 100 : ℝ) * (M : ℝ) * Real.sqrt (Real.logb 2 M)))) →
       ∀ M₀ : ℕ, ∃ M ≥ M₀, ∃ G : Deg4Graph M,
         ∀ (T : TestSpace) (x : Fin M → T.Carrier),
           (⨅ z : T.Carrier, (∑ i : Fin M,
             @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist z (x i) ^ 2) / (M : ℝ)) ≤
           (3 / 25 : ℝ) * Real.logb 2 (M : ℝ) * G.energy T x) := by
  obtain ⟨t, ht1, htε⟩ := hG.2 10000 (1 / 100) (by norm_num) (by norm_num) (by norm_num)
  set D := 2 ^ (10000 * t) with hD
  set b := t * (D + 3) with hb
  have hb3 : 3 ≤ b := by
    have h1 : 1 * 3 ≤ t * (D + 3) := Nat.mul_le_mul ht1 (Nat.le_add_left 3 D)
    rw [hb]
    linarith
  have hb1 : 1 ≤ b := by omega
  have hDb : D ≤ b := by
    have h1 : 1 * (D + 3) ≤ t * (D + 3) := Nat.mul_le_mul ht1 le_rfl
    rw [hb]
    linarith
  have htb : t ∣ b := Dvd.intro _ rfl
  set Cst : ℝ := 1 / 3 + 2 * (2 * (1000000 * (((3 * 65536 : ℕ) : ℝ) + 21) ^ 2)) with hCstdef
  have hCst : 0 ≤ Cst := by positivity
  obtain ⟨Mbig, hMbig⟩ := s3_final_ineq b D hb1 hDb Cst hCst
  refine ⟨10000, t, b, by norm_num, ht1, hb3, htb, fun hsmall M₀ => ?_⟩
  set P := 10000 * b + 2 ^ (10000 * t) with hP
  have hPpos : 0 < P := by positivity
  obtain ⟨M, hMge, hC⟩ := hsmall (max (max Mbig 1) ((M₀ + 65536 + 2) * P * 2))
  have hMbig' : Mbig ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMge
  have hM1 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMge
  have hMbigP : (M₀ + 65536 + 2) * P * 2 ≤ M := le_trans (le_max_right _ _) hMge
  set m := (M - 10000 * Nat.clog 2 M) / P with hm
  set s := Nat.floor ((11 / 100 : ℝ) * (M : ℝ) * Real.sqrt (Real.logb 2 M)) with hs
  have hpar := s3_parse_bound M t b hM1
  rw [← hP, ← hm] at hpar
  have hsR : (s : ℝ) ≤ 11 / 100 * M * Real.sqrt (Real.logb 2 M) :=
    Nat.floor_le (by positivity)
  -- `m` is large
  have hpar' : (M : ℝ) - 10000 * (Real.logb 2 M + 1) - (10000 * b + D) ≤
      (m : ℝ) * (10000 * b + D) := by
    have hPR : ((P : ℕ) : ℝ) = 10000 * b + D := by rw [hP, hD]; push_cast; ring
    rw [hPR] at hpar
    exact hpar
  -- apply the final inequality with a placeholder `Mh` to extract the bound on `m`
  have hmlarge : M₀ + 65536 + 2 ≤ m := by
    obtain ⟨-, hmP, -⟩ := hMbig M m hMbig' hpar'
    have hPR : ((P : ℕ) : ℝ) = 10000 * b + D := by rw [hP, hD]; push_cast; ring
    have hMR : ((M₀ + 65536 + 2) * P * 2 : ℕ) ≤ (M : ℝ) := by exact_mod_cast hMbigP
    push_cast at hMR
    rw [hPR] at hMR
    have hPpos' : (0 : ℝ) < 10000 * b + D := by positivity
    have h1 : ((M₀ + 65536 + 2 : ℕ) : ℝ) * (10000 * b + D) < (m : ℝ) * (10000 * b + D) := by
      push_cast; nlinarith
    have h2 := lt_of_mul_lt_mul_right h1 hPpos'.le
    exact_mod_cast h2.le
  have hm2 : 2 ≤ m := by omega
  have hAm : 65536 ≤ 10000 * m * b := by
    have : 65536 ≤ m := by omega
    nlinarith
  obtain ⟨G₂, σ, hσ, hkmb, h12, hPoin, h14⟩ :=
    hS3A 10000 t b (by norm_num) ht1 hb3 htb (1 / 100) (by norm_num) (by norm_num)
      (fun T x => htε T x t le_rfl) 65536 (by norm_num) M s hm2 hAm hC
  obtain ⟨hm1, -, hfin'⟩ := hMbig M m hMbig' hpar'
  have hfin := hfin' s G₂.numEdges hsR h12 hkmb
  refine ⟨G₂.numEdges, ?_, G₂.toDeg4Graph, fun T x => ?_⟩
  · have : M₀ ≤ m := by omega
    calc M₀ ≤ m := this
      _ ≤ 10000 * m * b := by nlinarith
      _ ≤ G₂.numEdges := hkmb
  · have h17 := s3_eq17_testSpace T G₂.toDeg4Graph Cst hCst hPoin σ hσ x (by norm_num) hm1
      ((m : ℝ) * b * (1 - 1 / 100))
      ((G₂.numEdges : ℝ) + 15 * b * Real.sqrt (((10000 * m * b : ℕ) : ℝ) * G₂.numEdges))
      (by positivity) (h14 T x)
    have hE := s3_energy_nonneg G₂.toDeg4Graph T x
    calc _ ≤ _ := h17
      _ ≤ 3 / 25 * Real.logb 2 (G₂.numEdges : ℝ) * G₂.toDeg4Graph.energy T x :=
          mul_le_mul_of_nonneg_right hfin hE


/-- `walks.md` §3 (`(13)`–`(18)`): assuming `GeometryBridgeProp`, small `ShiftTableTest` circuits
yield arbitrarily large degree-4 graphs obeying `v(x) ≤ (3/25) log₂ M · E_G(x)` in every test
space. -/
theorem walks_s3_deg4_log_poincare (hG : GeometryBridgeProp) :
    ∃ k t b : ℕ, 9 ≤ k ∧ 1 ≤ t ∧ 3 ≤ b ∧ t ∣ b ∧
      ((∀ M₀ : ℕ, ∃ M ≥ M₀,
        ModelTransfer.B2SizeLe (ShiftTableTest k t b M)
          (Nat.floor ((11 / 100 : ℝ) * (M : ℝ) * Real.sqrt (Real.logb 2 M)))) →
       ∀ M₀ : ℕ, ∃ M ≥ M₀, ∃ G : Deg4Graph M,
         ∀ (T : TestSpace) (x : Fin M → T.Carrier),
           (⨅ z : T.Carrier, (∑ i : Fin M,
             @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist z (x i) ^ 2) / (M : ℝ)) ≤
           (3 / 25 : ℝ) * Real.logb 2 (M : ℝ) * G.energy T x) :=
  s3_assembly hG (s3a_shift_averaged_bound hG)

end Superlinear.WalksBridge
