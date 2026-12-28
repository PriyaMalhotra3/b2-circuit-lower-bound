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

public import Walks.Defs

/-!
# W2: `CAT(0)` Barycenters, Walk Doubling, and Cubic Core Green Function

Proofs of the six `W2` specifications of `Challenge.lean`: the `CAT(0)` barycenter variance
inequality, the clamped geodesic step inequality (16), the four-point quadrilateral inequality
with coupled-barycenter contractivity, the midpoint energy inequality (19), the walk power
doubling inequality, and the cubic-core tree Green function identities.
-/

@[expose] public section

namespace Walks

open Cat0GeodesicSpace

/-! ### Auxiliary `CAT(0)` lemmas -/

/-- Distance between two points on the same geodesic: `d(γ(s), γ(t))² ≤ (t - s)² d(a, b)²`. -/
theorem cat0_seg_dist_sq_le {X : Type*} [Cat0GeodesicSpace X] (a b : X) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (seg a b s) (seg a b t) ^ 2 ≤ (t - s) ^ 2 * dist a b ^ 2 := by
  have h := cat0_ineq (seg a b s) a b ht0 ht1
  rw [dist_comm (seg a b s) a, seg_dist_left a b hs0 hs1, seg_dist_right a b hs0 hs1] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- Midpoints of `[x, y]` and `[y, x]` coincide up to distance zero. -/
theorem cat0_seg_half_swap {X : Type*} [Cat0GeodesicSpace X] (x y : X) :
    dist (seg y x (1 / 2)) (seg x y (1 / 2)) = 0 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h := cat0_ineq (seg y x (1 / 2)) x y h0 h1
  have hl := seg_dist_left y x h0 h1
  have hr := seg_dist_right y x h0 h1
  rw [dist_comm y x] at hl hr
  rw [hr, dist_comm (seg y x (1 / 2)) y, hl] at h
  have hd := dist_nonneg (x := seg y x (1 / 2)) (y := seg x y (1 / 2))
  apply le_antisymm _ hd
  nlinarith [h]

/-- Weak quadrilateral inequality: squared diagonals are bounded by squared sides. -/
theorem cat0_quad_base {X : Type*} [Cat0GeodesicSpace X] (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 - dist x a ^ 2 - dist y b ^ 2 ≤
      dist x y ^ 2 + dist a b ^ 2 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hx := cat0_ineq x y a h0 h1
  have hb := cat0_ineq b y a h0 h1
  have ht := dist_triangle x (seg y a (1 / 2)) b
  rw [dist_comm (seg y a (1 / 2)) b] at ht
  rw [dist_comm b y, dist_comm b a] at hb
  have hxb := dist_nonneg (x := x) (y := b)
  have hsq := mul_self_le_mul_self hxb ht
  nlinarith [sq_nonneg (dist x (seg y a (1 / 2)) - dist b (seg y a (1 / 2)))]

/-- Subdividing the second pair `[a, b]` into `q` equal geodesic pieces. -/
theorem cat0_quad_subdiv {X : Type*} [Cat0GeodesicSpace X] {c e : ℝ} (he : 0 ≤ e)
    (h : ∀ x y a b : X, dist x b ^ 2 + dist y a ^ 2 - dist x a ^ 2 - dist y b ^ 2 ≤
      c * dist x y ^ 2 + e * dist a b ^ 2)
    (q : ℕ) (hq : 0 < q) (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 - dist x a ^ 2 - dist y b ^ 2 ≤
      c * q * dist x y ^ 2 + e / q * dist a b ^ 2 := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  obtain ⟨P, hP⟩ : ∃ P : ℕ → X, ∀ l, P l = seg a b ((l : ℝ) / q) := ⟨_, fun _ => rfl⟩
  have hP0 : P 0 = a := by rw [hP]; simp [seg_zero]
  have hPq : P q = b := by rw [hP, div_self hq'.ne', seg_one]
  have hstep : ∀ l ∈ Finset.range q,
      (dist x (P (l + 1)) ^ 2 - dist y (P (l + 1)) ^ 2) - (dist x (P l) ^ 2 - dist y (P l) ^ 2)
        ≤ c * dist x y ^ 2 + e / q ^ 2 * dist a b ^ 2 := by
    intro l hl
    have hl' : l + 1 ≤ q := Finset.mem_range.1 hl
    have hb := h x y (P l) (P (l + 1))
    have hd : dist (P l) (P (l + 1)) ^ 2 ≤ (1 / q) ^ 2 * dist a b ^ 2 := by
      have hs0 : (0 : ℝ) ≤ (l : ℝ) / q := by positivity
      have hs1 : (l : ℝ) / q ≤ 1 := by
        rw [div_le_one hq']; exact_mod_cast (by omega : l ≤ q)
      have ht0 : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) / q := by positivity
      have ht1 : ((l + 1 : ℕ) : ℝ) / q ≤ 1 := by
        rw [div_le_one hq']; exact_mod_cast hl'
      have hh := cat0_seg_dist_sq_le a b hs0 hs1 ht0 ht1
      have heq : ((l + 1 : ℕ) : ℝ) / q - l / q = 1 / q := by push_cast; ring
      rw [heq] at hh
      rw [hP l, hP (l + 1)]
      exact hh
    have hd' := mul_le_mul_of_nonneg_left hd he
    have heq2 : e * ((1 / q) ^ 2 * dist a b ^ 2) = e / q ^ 2 * dist a b ^ 2 := by ring
    linarith
  have hsum := Finset.sum_le_sum hstep
  have htel := Finset.sum_range_sub (fun l => dist x (P l) ^ 2 - dist y (P l) ^ 2) q
  rw [htel, hP0, hPq] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hfin : (q : ℝ) * (c * dist x y ^ 2 + e / q ^ 2 * dist a b ^ 2) =
      c * q * dist x y ^ 2 + e / q * dist a b ^ 2 := by
    field_simp
  linarith

/-- Rational-ratio quadrilateral bound `F ≤ (p/q) d(x,y)² + (q/p) d(a,b)²`. -/
theorem cat0_quad_rat {X : Type*} [Cat0GeodesicSpace X] (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 - dist x a ^ 2 - dist y b ^ 2 ≤
      (p : ℝ) / q * dist x y ^ 2 + (q : ℝ) / p * dist a b ^ 2 := by
  have h1 : ∀ x y a b : X, dist x b ^ 2 + dist y a ^ 2 - dist x a ^ 2 - dist y b ^ 2 ≤
      1 * dist x y ^ 2 + 1 * dist a b ^ 2 := fun x y a b => by
    have := cat0_quad_base x y a b
    linarith
  have h2 := cat0_quad_subdiv zero_le_one h1 q hq
  have h3 : ∀ x y a b : X, dist x b ^ 2 + dist y a ^ 2 - dist x a ^ 2 - dist y b ^ 2 ≤
      1 / (q : ℝ) * dist x y ^ 2 + (q : ℝ) * dist a b ^ 2 := by
    intro x y a b
    have := h2 a b x y
    rw [dist_comm a y, dist_comm b x, dist_comm a x, dist_comm b y] at this
    linarith
  have h4 := cat0_quad_subdiv (by positivity : (0 : ℝ) ≤ q) h3 p hp x y a b
  have e1 : 1 / (q : ℝ) * p = (p : ℝ) / q := by ring
  rw [e1] at h4
  exact h4

/-- From rational-ratio bounds to the real-parameter bound `t F ≤ t² A² + B²`. -/
theorem forall_pos_of_forall_nat_ratio {F A B : ℝ}
    (h : ∀ p q : ℕ, 0 < p → 0 < q → F ≤ (p : ℝ) / q * A ^ 2 + (q : ℝ) / p * B ^ 2) :
    ∀ t : ℝ, 0 < t → t * F ≤ t ^ 2 * A ^ 2 + B ^ 2 := by
  intro t ht
  have hrat : ∀ r : ℚ, (r : ℝ) ≤ 0 ∨ (r : ℝ) * F ≤ (r : ℝ) ^ 2 * A ^ 2 + B ^ 2 := by
    intro r
    rcases le_or_gt r 0 with hr | hr
    · left; exact_mod_cast hr
    · right
      have hnum : 0 < r.num := Rat.num_pos.2 hr
      have hp : 0 < r.num.toNat := by omega
      have hq : 0 < r.den := r.den_pos
      have hcast : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum.le
      have hr' : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
        rw [Rat.cast_def, hcast]
      have hh := h _ _ hp hq
      have hpR : (0 : ℝ) < r.num.toNat := by exact_mod_cast hp
      have hqR : (0 : ℝ) < r.den := by exact_mod_cast hq
      rw [hr']
      set P : ℝ := (r.num.toNat : ℝ)
      set Q : ℝ := (r.den : ℝ)
      have hmul := mul_le_mul_of_nonneg_left hh (div_pos hpR hqR).le
      have heq : P / Q * (P / Q * A ^ 2 + Q / P * B ^ 2) = (P / Q) ^ 2 * A ^ 2 + B ^ 2 := by
        field_simp
      linarith
  have hclosed : IsClosed {s : ℝ | s ≤ 0 ∨ s * F ≤ s ^ 2 * A ^ 2 + B ^ 2} :=
    (isClosed_le continuous_id continuous_const).union
      (isClosed_le (continuous_id.mul continuous_const) (by fun_prop))
  have hmem := Rat.denseRange_cast.induction_on
    (p := fun s : ℝ => s ≤ 0 ∨ s * F ≤ s ^ 2 * A ^ 2 + B ^ 2) t hclosed hrat
  rcases hmem with h1 | h1
  · linarith
  · exact h1

/-- If `t F ≤ t² A² + B²` for all `t > 0` with `A, B ≥ 0`, then `F ≤ 2 A B`. -/
theorem le_two_mul_of_forall_pos {F A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (key : ∀ t : ℝ, 0 < t → t * F ≤ t ^ 2 * A ^ 2 + B ^ 2) : F ≤ 2 * A * B := by
  by_contra hcon
  replace hcon := not_le.mp hcon
  have hAB : 0 ≤ 2 * A * B := by positivity
  have hF : 0 < F := lt_of_le_of_lt hAB hcon
  rcases hA.eq_or_lt with h0 | hpos
  · have ht : 0 < (B ^ 2 + 1) / F := by positivity
    have hk := key _ ht
    have htF : (B ^ 2 + 1) / F * F = B ^ 2 + 1 := div_mul_cancel₀ _ hF.ne'
    have hz : ((B ^ 2 + 1) / F) ^ 2 * A ^ 2 = 0 := by rw [← h0]; ring
    linarith
  · have hA2 : 0 < A ^ 2 := by positivity
    have ht : 0 < F / (2 * A ^ 2) := by positivity
    have hk := key _ ht
    have htA : F / (2 * A ^ 2) * A ^ 2 = F / 2 := by field_simp
    have e1 : (F / (2 * A ^ 2)) ^ 2 * A ^ 2 = F / (2 * A ^ 2) * (F / 2) := by
      rw [← htA]; ring
    have h5 : F / (2 * A ^ 2) * F ≤ 2 * B ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg A)
    have e2 : F / (2 * A ^ 2) * F * A ^ 2 = F ^ 2 / 2 := by
      rw [mul_right_comm, htA]; ring
    have h7 := mul_self_lt_mul_self hAB hcon
    nlinarith

/-! ### W2 theorems -/

/-- `CAT(0)` barycenter variance inequality: `d(z, b)^2 + E[d(b, X)^2] ≤ E[d(z, X)^2]`
(`walks.md §3`). -/
theorem cat0_barycenter_variance_ineq {X ι : Type*} [Cat0GeodesicSpace X] [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i : ι, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (x : ι → X) (b : X) (hb : IsWeightedBarycenter w x b) (z : X) :
    dist z b ^ 2 + ∑ i : ι, w i * dist b (x i) ^ 2 ≤ ∑ i : ι, w i * dist z (x i) ^ 2 := by
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∑ i : ι, w i * dist b (x i) ^ 2 + (1 - s) * dist z b ^ 2 ≤
        ∑ i : ι, w i * dist z (x i) ^ 2 := by
    intro s hs0 hs1
    have hineq : ∀ i ∈ Finset.univ, w i * dist (seg b z s) (x i) ^ 2 ≤
        (1 - s) * (w i * dist b (x i) ^ 2) + s * (w i * dist z (x i) ^ 2) -
          (s * (1 - s) * dist b z ^ 2) * w i := by
      intro i _
      have h := cat0_ineq (x i) b z hs0.le hs1
      rw [dist_comm (x i) (seg b z s), dist_comm (x i) b, dist_comm (x i) z] at h
      have h' := mul_le_mul_of_nonneg_left h (hw0 i)
      linarith
    have hsum := Finset.sum_le_sum hineq
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hw1] at hsum
    have hbp := hb (seg b z s)
    rw [dist_comm b z] at hsum
    have h2 : s * (∑ i : ι, w i * dist b (x i) ^ 2 + (1 - s) * dist z b ^ 2 -
        ∑ i : ι, w i * dist z (x i) ^ 2) ≤ 0 := by nlinarith
    nlinarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 ≤ dist z b ^ 2 := sq_nonneg _
  obtain ⟨s, hs0, hs1, h3⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * (dist z b ^ 2 + 1) ≤ ε := by
    refine ⟨min 1 (ε / (dist z b ^ 2 + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have hle : min 1 (ε / (dist z b ^ 2 + 1)) ≤ ε / (dist z b ^ 2 + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at hle
  have := key s hs0 hs1
  nlinarith

/-- Clamped geodesic step progress inequality (`walks.md` eq. (16)). -/
theorem cat0_iterative_move_eq16 {X : Type*} [Cat0GeodesicSpace X]
    (yPrev xI z : X) {u : ℝ} (hu : 0 < u) :
    let D := dist yPrev xI
    let a := dist z xI
    let yNext := if u ≤ D then Cat0GeodesicSpace.seg yPrev xI (u / D) else xI
    2 * u * (D - a) ≤ dist yPrev z ^ 2 - dist yNext z ^ 2 + u ^ 2 := by
  intro D a yNext
  have hDdef : D = dist yPrev xI := rfl
  have hadef : a = dist z xI := rfl
  have hp1 : D ≤ dist yPrev z + a := by
    rw [hDdef, hadef]; exact dist_triangle yPrev z xI
  have hp2 : a ≤ dist yPrev z + D := by
    rw [hDdef, hadef, dist_comm yPrev z]; exact dist_triangle z yPrev xI
  have ha0 : 0 ≤ a := dist_nonneg
  have hp0 : 0 ≤ dist yPrev z := dist_nonneg
  have hpsq : (D - a) ^ 2 ≤ dist yPrev z ^ 2 := by
    have habs : |D - a| ≤ dist yPrev z := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have := mul_self_le_mul_self (abs_nonneg (D - a)) habs
    nlinarith [sq_abs (D - a)]
  by_cases h : u ≤ D
  · have hD : 0 < D := lt_of_lt_of_le hu h
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = u / D := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg hu.le hD.le
    have hs1 : s ≤ 1 := by rw [hs]; exact (div_le_one hD).2 h
    have hus : u = s * D := by rw [hs, div_mul_cancel₀ u hD.ne']
    have hY : yNext = seg yPrev xI s := by simp only [yNext, if_pos h, hs]
    have hc := cat0_ineq z yPrev xI hs0 hs1
    rw [← hY, dist_comm z yNext, dist_comm z yPrev, ← hDdef, ← hadef] at hc
    rw [hus]
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hpsq)]
  · have hY : yNext = xI := by simp only [yNext, if_neg h]
    rw [hY, dist_comm xI z, ← hadef]
    replace h := not_le.mp h
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 h.le)]

/-- Four-point `CAT(0)` quadrilateral inequality and coupled-barycenter contractivity
(`walks.md §5`). -/
theorem cat0_four_point_and_coupled_barycenter {X ι : Type*} [Cat0GeodesicSpace X] [Fintype ι] :
    (∀ x y a b : X,
      dist x b ^ 2 + dist y a ^ 2 - dist x a ^ 2 - dist y b ^ 2 ≤ 2 * dist x y * dist a b) ∧
    (∀ (w : ι → ℝ) (_ : ∀ i : ι, 0 ≤ w i) (_ : ∑ i : ι, w i = 1)
        (x y : ι → X) (a b : X),
      IsWeightedBarycenter w x a → IsWeightedBarycenter w y b →
      dist a b ≤ ∑ i : ι, w i * dist (x i) (y i)) := by
  have quad : ∀ x y a b : X,
      dist x b ^ 2 + dist y a ^ 2 - dist x a ^ 2 - dist y b ^ 2 ≤ 2 * dist x y * dist a b := by
    intro x y a b
    exact le_two_mul_of_forall_pos dist_nonneg dist_nonneg
      (forall_pos_of_forall_nat_ratio (fun p q hp hq => cat0_quad_rat p q hp hq x y a b))
  refine ⟨quad, ?_⟩
  intro w hw0 hw1 x y a b ha hb
  have h1 := cat0_barycenter_variance_ineq w hw0 hw1 x a ha b
  have h2 := cat0_barycenter_variance_ineq w hw0 hw1 y b hb a
  rw [dist_comm b a] at h1
  have h3 : ∀ i ∈ Finset.univ, w i * dist b (x i) ^ 2 + w i * dist a (y i) ^ 2 -
      w i * dist a (x i) ^ 2 - w i * dist b (y i) ^ 2 ≤
        w i * (2 * dist (x i) (y i) * dist a b) := by
    intro i _
    have hq := quad (x i) (y i) a b
    rw [dist_comm (x i) b, dist_comm (y i) a, dist_comm (x i) a, dist_comm (y i) b] at hq
    have := mul_le_mul_of_nonneg_left hq (hw0 i)
    linarith
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h4
  have h6 : ∑ i : ι, w i * (2 * dist (x i) (y i) * dist a b) =
      2 * dist a b * ∑ i : ι, w i * dist (x i) (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h6] at h4
  have hS : 0 ≤ ∑ i : ι, w i * dist (x i) (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i) dist_nonneg)
  have hD : 0 ≤ dist a b := dist_nonneg
  nlinarith [mul_nonneg hS hD]

/-- Midpoint energy inequality `E_U(m_g) + u ‖x^{g+1} - x^g‖_2^2 ≤ q_g` (`walks.md` (19)). -/
theorem walk_midpoint_energy_eq19 {X V : Type*} [Cat0GeodesicSpace X] [Fintype V]
    (hV : Nonempty V) (U : V → V → ℝ) (hU : IsSymStoch U) (x xNext : V → X)
    (hNext : ∀ i : V, IsWeightedBarycenter (U i) x (xNext i))
    {u : ℝ} (hu : ∀ i : V, u ≤ U i i) :
    let q₀ := (∑ i : V, ∑ j : V, U i j * dist (xNext i) (x j) ^ 2) / (Fintype.card V : ℝ)
    let m := fun i => Cat0GeodesicSpace.seg (x i) (xNext i) (1 / 2)
    q₀ + meanSqDist xNext x ≤ kernelEnergy U x ∧
      kernelEnergy U m + u * meanSqDist xNext x ≤ q₀ := by
  classical
  intro q₀ m
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hV)
  obtain ⟨hU0, hUs, hU1⟩ := hU
  constructor
  · have h : ∀ i ∈ Finset.univ, dist (xNext i) (x i) ^ 2 +
        ∑ j : V, U i j * dist (xNext i) (x j) ^ 2 ≤ ∑ j : V, U i j * dist (x i) (x j) ^ 2 := by
      intro i _
      have := cat0_barycenter_variance_ineq (U i) (hU0 i) (hU1 i) x (xNext i) (hNext i) (x i)
      rwa [dist_comm (x i) (xNext i)] at this
    have hs := Finset.sum_le_sum h
    rw [Finset.sum_add_distrib] at hs
    simp only [q₀, meanSqDist, kernelEnergy]
    rw [← add_div, div_le_div_iff_of_pos_right hn]
    linarith
  · have hh0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hh1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hpt : ∀ i j : V, U i j * dist (m i) (m j) ^ 2 +
        (if i = j then U i j * dist (xNext i) (x j) ^ 2 else 0) ≤
          U i j * ((dist (xNext j) (x i) ^ 2 + dist (xNext i) (x j) ^ 2) / 2) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, dist_self]
        linarith
      · rw [if_neg hij, add_zero]
        apply mul_le_mul_of_nonneg_left _ (hU0 i j)
        have hc := seg_convex (x i) (xNext i) (xNext j) (x j) hh0 hh1
        have hsw := cat0_seg_half_swap (x j) (xNext j)
        have hle : dist (m i) (m j) ≤
            (1 - 1 / 2) * dist (x i) (xNext j) + 1 / 2 * dist (xNext i) (x j) := by
          have htri := dist_triangle (m i) (seg (xNext j) (x j) (1 / 2)) (m j)
          simp only [m] at htri ⊢
          linarith
        have h0 := dist_nonneg (x := m i) (y := m j)
        have hsq := mul_self_le_mul_self h0 hle
        rw [dist_comm (xNext j) (x i)]
        nlinarith [sq_nonneg (dist (x i) (xNext j) - dist (xNext i) (x j))]
    have hs : ∑ i : V, ∑ j : V, (U i j * dist (m i) (m j) ^ 2 +
        (if i = j then U i j * dist (xNext i) (x j) ^ 2 else 0)) ≤
          ∑ i : V, ∑ j : V,
            U i j * ((dist (xNext j) (x i) ^ 2 + dist (xNext i) (x j) ^ 2) / 2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hs
    have hsym : ∑ i : V, ∑ j : V, U i j * dist (xNext j) (x i) ^ 2 =
        ∑ i : V, ∑ j : V, U i j * dist (xNext i) (x j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hUs j i]
    have hR : ∑ i : V, ∑ j : V,
        U i j * ((dist (xNext j) (x i) ^ 2 + dist (xNext i) (x j) ^ 2) / 2) =
          ∑ i : V, ∑ j : V, U i j * dist (xNext i) (x j) ^ 2 := by
      have e : ∀ i j : V,
          U i j * ((dist (xNext j) (x i) ^ 2 + dist (xNext i) (x j) ^ 2) / 2) =
            U i j * dist (xNext j) (x i) ^ 2 / 2 + U i j * dist (xNext i) (x j) ^ 2 / 2 :=
        fun i j => by ring
      simp only [e, Finset.sum_add_distrib, ← Finset.sum_div, hsym]
      ring
    rw [hR] at hs
    have hu' : ∑ i : V, u * dist (xNext i) (x i) ^ 2 ≤
        ∑ i : V, U i i * dist (xNext i) (x i) ^ 2 :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _))
    rw [← Finset.mul_sum] at hu'
    simp only [q₀, meanSqDist, kernelEnergy]
    rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hn]
    linarith

/-- Walk power doubling lower bound `2 E_{Q_s}(m) ≤ E_{Q_{2s}}(y)` (`proof.md §D`). -/
theorem walk_power_doubling_ineq {X V : Type*} [Cat0GeodesicSpace X] [Fintype V]
    (hV : Nonempty V) (A : V → V → ℝ) (hA : IsDoublyStoch A) (y μA yNext : V → X)
    (hμA : ∀ i : V, IsWeightedBarycenter (A i) y (μA i)) :
    let B : V → V → ℝ := fun i j => A j i
    let Q : V → V → ℝ := fun i j => (A i j + B i j) / 2
    let Q2 : V → V → ℝ := fun u v => ∑ i : V, A i u * B i v
    let m := fun i => Cat0GeodesicSpace.seg (y i) (yNext i) (1 / 2)
    (∀ i : V, IsWeightedBarycenter (Q i) y (yNext i)) →
      2 * kernelEnergy Q m ≤ kernelEnergy Q2 y ∧ meanSqDist m y ≤ kernelEnergy Q y / 4 := by
  intro B Q Q2 m hNext
  obtain ⟨hA0, hArow, hAcol⟩ := hA
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hV)
  have hQ : IsSymStoch Q := by
    refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
    · simp only [Q, B]; linarith [hA0 i j, hA0 j i]
    · simp only [Q, B]; ring
    · simp only [Q, B]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hArow i, hAcol i]
      norm_num
  have h19 := walk_midpoint_energy_eq19 hV Q hQ y yNext hNext (fun i => hQ.1 i i)
  simp only at h19
  obtain ⟨hP1, hP2⟩ := h19
  simp only [m]
  have hh0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hper : ∀ i ∈ Finset.univ, 2 * ∑ j : V, Q i j * dist (yNext i) (y j) ^ 2 ≤
      ∑ u : V, ∑ v : V, A i u * A v i * dist (y u) (y v) ^ 2 := by
    intro i _
    have hvar : ∀ v ∈ Finset.univ, A v i * dist (y v) (μA i) ^ 2 +
        A v i * ∑ u : V, A i u * dist (μA i) (y u) ^ 2 ≤
          ∑ u : V, A i u * A v i * dist (y u) (y v) ^ 2 := by
      intro v _
      have h := cat0_barycenter_variance_ineq (A i) (hA0 i) (hArow i) y (μA i) (hμA i) (y v)
      have h' := mul_le_mul_of_nonneg_left h (hA0 v i)
      calc _ = A v i * (dist (y v) (μA i) ^ 2 + ∑ u : V, A i u * dist (μA i) (y u) ^ 2) := by
            ring
        _ ≤ A v i * ∑ u : V, A i u * dist (y v) (y u) ^ 2 := h'
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun u _ => by rw [dist_comm (y v) (y u)]; ring)
    have hs := Finset.sum_le_sum hvar
    have e1 : ∑ v : V, (A v i * dist (y v) (μA i) ^ 2 +
        A v i * ∑ u : V, A i u * dist (μA i) (y u) ^ 2) =
          ∑ v : V, A v i * dist (y v) (μA i) ^ 2 + ∑ u : V, A i u * dist (μA i) (y u) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hAcol i, one_mul]
    have e2 : ∑ v : V, ∑ u : V, A i u * A v i * dist (y u) (y v) ^ 2 =
        ∑ u : V, ∑ v : V, A i u * A v i * dist (y u) (y v) ^ 2 := Finset.sum_comm
    have e3 : ∑ j : V, Q i j * dist (yNext i) (y j) ^ 2 ≤
        ∑ j : V, Q i j * dist (μA i) (y j) ^ 2 := hNext i (μA i)
    have e4 : ∑ j : V, Q i j * dist (μA i) (y j) ^ 2 =
        (∑ j : V, A i j * dist (μA i) (y j) ^ 2 + ∑ j : V, A j i * dist (y j) (μA i) ^ 2) / 2 := by
      simp only [Q, B]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by rw [dist_comm (y j) (μA i)]; ring)
    linarith
  have hsumQ : 2 * ∑ i : V, ∑ j : V, Q i j * dist (yNext i) (y j) ^ 2 ≤
      ∑ u : V, ∑ v : V, Q2 u v * dist (y u) (y v) ^ 2 := by
    have hs := Finset.sum_le_sum hper
    rw [← Finset.mul_sum] at hs
    have e : ∑ u : V, ∑ v : V, Q2 u v * dist (y u) (y v) ^ 2 =
        ∑ i : V, ∑ u : V, ∑ v : V, A i u * A v i * dist (y u) (y v) ^ 2 := by
      simp only [Q2, B, Finset.sum_mul]
      calc _ = ∑ u : V, ∑ i : V, ∑ v : V, A i u * A v i * dist (y u) (y v) ^ 2 :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    rw [e]
    exact hs
  have hq2 : 2 * ((∑ i : V, ∑ j : V, Q i j * dist (yNext i) (y j) ^ 2) /
      (Fintype.card V : ℝ)) ≤ kernelEnergy Q2 y := by
    rw [kernelEnergy, mul_div_assoc', div_le_div_iff_of_pos_right hn]
    exact hsumQ
  have hq0 : 0 ≤ (∑ i : V, ∑ j : V, Q i j * dist (yNext i) (y j) ^ 2) /
      (Fintype.card V : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (hQ.1 i j) (sq_nonneg _)))) hn.le
  have hmy : ∀ i : V, dist (seg (y i) (yNext i) (1 / 2)) (y i) ^ 2 =
      1 / 4 * dist (yNext i) (y i) ^ 2 := by
    intro i
    rw [dist_comm, seg_dist_left (y i) (yNext i) hh0 hh1, dist_comm (y i) (yNext i)]
    ring
  have hmeq : meanSqDist (fun i => seg (y i) (yNext i) (1 / 2)) y =
      1 / 4 * meanSqDist yNext y := by
    simp only [meanSqDist, hmy]
    rw [← Finset.mul_sum]
    ring
  constructor
  · linarith
  · rw [hmeq]
    linarith

/-- Exact cubic-core tree Green function identities and marker-arm energy inequality
(`walks.md §6`, eq. (24)). -/
theorem tree_green_function_and_return_kernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let lam := lambdaParam r
    let u := r / 2
    let G0 := 1 / (3 * (1 + lam) - 3 * lam * u)
    let h0 := h0Param r
    let g := gParam r
    3 * (1 + lam) * u = lam * (1 + 2 * u ^ 2) ∧
    G0 * (1 + u) = (1 - r) / 3 ∧
    (∀ n : ℕ, 1 ≤ n →
      2 ^ (n + 1) * (G0 * (1 + u) ^ 2 * u ^ (n - 1) / 2) = h0 * ((1 - r) * r ^ (n - 1))) ∧
    9 * lam / (h0 * (1 + 2 * lam)) = g ∧
    (∀ A₁ A₂ E2 q : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ E2 →
      2 * A₁ + lam * A₂ ≤ h0 * q → 3 * E2 ≤ 2 * Real.sqrt A₁ + Real.sqrt A₂ →
      g * E2 ^ 2 ≤ q) := by
  intro lam u G0 h0 g
  have h1r : 0 < 1 - r := by linarith
  have h2r : 0 < 2 - r := by linarith
  have h1r' : 1 - r ≠ 0 := h1r.ne'
  have h2r' : 2 - r ≠ 0 := h2r.ne'
  have h3r : (2 + r) ≠ 0 := by linarith
  have h4r : (1 + r) ≠ 0 := by linarith
  have hlam : lam = 3 * r / ((1 - r) * (2 - r)) := rfl
  have hh0 : h0 = (2 + r) / 3 := rfl
  have hg : g = 81 * r / ((1 + r) * (2 + r) ^ 2) := rfl
  have hu : u = r / 2 := rfl
  have hG0 : G0 = 1 / (3 * (1 + lam) - 3 * lam * u) := rfl
  have hlampos : 0 < lam := by rw [hlam]; positivity
  have hh0pos : 0 < h0 := by rw [hh0]; positivity
  have hden : 3 * (1 + lam) - 3 * lam * u = 3 * (2 + r) / (2 * (1 - r)) := by
    rw [hlam, hu]; field_simp; ring
  have hG0' : G0 = 2 * (1 - r) / (3 * (2 + r)) := by
    rw [hG0, hden]; field_simp
  have h4 : 9 * lam / (h0 * (1 + 2 * lam)) = g := by
    rw [hlam, hh0, hg]; field_simp; ring
  refine ⟨?_, ?_, ?_, h4, ?_⟩
  · rw [hlam, hu]; field_simp; ring
  · rw [hG0', hu]; field_simp
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hG0', hu, hh0, Nat.add_sub_cancel, div_pow]
    field_simp
    ring
  · intro A₁ A₂ E2 q hA1 hA2 hE hq hE2
    have hsa := Real.sq_sqrt hA1
    have hsb := Real.sq_sqrt hA2
    have hsa0 := Real.sqrt_nonneg A₁
    have hsb0 := Real.sqrt_nonneg A₂
    have hE9 := mul_self_le_mul_self (by positivity) hE2
    have hre : (2 * lam + 1) * (2 * A₁ + lam * A₂) =
        (2 * lam + 1) * (2 * Real.sqrt A₁ ^ 2 + lam * Real.sqrt A₂ ^ 2) := by
      rw [hsa, hsb]
    have hCS : lam * (2 * Real.sqrt A₁ + Real.sqrt A₂) ^ 2 ≤
        (2 * lam + 1) * (2 * A₁ + lam * A₂) := by
      rw [hre]
      nlinarith [sq_nonneg (lam * Real.sqrt A₂ - Real.sqrt A₁)]
    have hk1 := mul_le_mul_of_nonneg_left hE9 hlampos.le
    have hk2 := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 2 * lam + 1)
    rw [← h4, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hh0pos (by linarith))]
    nlinarith

end Walks
