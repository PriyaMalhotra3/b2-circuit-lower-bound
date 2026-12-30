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

public import Geometry.Defs

/-!
# G2: Normed Planes, Sector Angles, and `CAT(0)` Cones

Proofs of the six `G2` statements of `Challenge.lean`: Jordan–von Neumann polarization, the dual
parallelogram inequality from the rank inequality `(7)`, the asymptotic sector angle and bisection
upgrade of `(8)` to `(9)`, `CAT(0)` cone identities, the admissible-form sign lemma, and the
barycenter characterization of cone maximizers.
-/

@[expose] public section

namespace Geometry

/-! ### Real-number helper lemmas -/

/-- If `a ≤ s * C` for every `s ∈ (0, 1]`, then `a ≤ 0`. -/
theorem g2_le_zero_of_forall_le_mul {a C : ℝ} (h : ∀ s : ℝ, 0 < s → s ≤ 1 → a ≤ s * C) :
    a ≤ 0 := by
  by_contra ha
  push Not at ha
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min 1 (a / (2 * (|C| + 1))) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := by rw [hs]; exact min_le_left _ _
  have hs2 : s ≤ a / (2 * (|C| + 1)) := by rw [hs]; exact min_le_right _ _
  have h1 := h s hs0 hs1
  have h2 : s * C ≤ s * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hs0.le
  have h3 : s * (|C| + 1) ≤ a / 2 := by
    calc s * (|C| + 1) ≤ a / (2 * (|C| + 1)) * (|C| + 1) := by gcongr
      _ = a / 2 := by field_simp
  nlinarith

/-- If `2 n m q ≤ m² α² + n² β²` for all positive integers `n, m`, then `q ≤ α β`. -/
theorem g2_le_mul_of_forall_nat {q α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ n m : ℕ, 0 < n → 0 < m →
      2 * (n : ℝ) * m * q ≤ (m : ℝ) ^ 2 * α ^ 2 + (n : ℝ) ^ 2 * β ^ 2) :
    q ≤ α * β := by
  by_contra hq
  push Not at hq
  rcases hβ.lt_or_eq with hβ | hβ
  · have hc0 : 0 < q - α * β := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (β ^ 2 / (2 * (q - α * β)))
    have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    have hm0' : 0 < m := by exact_mod_cast hm0
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = m * α / β := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊r⌋₊ + 1 := ⟨_, rfl⟩
    have hn1 : r < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one r
    have hn2 : (n : ℝ) ≤ r + 1 := by rw [hn]; push_cast; linarith [Nat.floor_le hr0]
    have hn0 : (1 : ℝ) ≤ n := by
      rw [hn]; push_cast; linarith [(Nat.cast_nonneg ⌊r⌋₊ : (0 : ℝ) ≤ _)]
    have key := h n m (by rw [hn]; exact Nat.succ_pos _) hm0'
    have e1 : m * α < n * β := by
      have := mul_lt_mul_of_pos_right hn1 hβ
      rwa [hr, div_mul_cancel₀ _ hβ.ne'] at this
    have e2 : (n : ℝ) * β ≤ m * α + β := by
      have := mul_le_mul_of_nonneg_right hn2 hβ.le
      rwa [hr, add_mul, div_mul_cancel₀ _ hβ.ne', one_mul] at this
    have hsq : ((n : ℝ) * β - m * α) ^ 2 ≤ β ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2mc : β ^ 2 < 2 * m * (q - α * β) := by
      rw [div_lt_iff₀ (by positivity)] at hm; linarith
    have h3 : 2 * (n : ℝ) * m * (q - α * β) ≤ β ^ 2 := by nlinarith
    have h4 : 0 ≤ 2 * (m : ℝ) * (q - α * β) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hn0) h4]
  · rw [← hβ] at hq h
    rw [mul_zero] at hq
    obtain ⟨n, hn⟩ := exists_nat_gt (α ^ 2 / (2 * q))
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have key := h n 1 (by exact_mod_cast hn0) one_pos
    rw [div_lt_iff₀ (by positivity)] at hn
    push_cast at key
    nlinarith

/-! ### Jordan–von Neumann polarization -/

/-- Jordan–von Neumann parallelogram polarization of a seminorm to an inner product
(`geometry.md §4`). -/
theorem parallelogram_implies_inner_product {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : E → ℝ) (hN0 : N 0 = 0)
    (hNhom : ∀ (t : ℝ) (x : E), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : E, N (x + y) ≤ N x + N y)
    (hpar : ∀ x y : E, N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * N x ^ 2 + 2 * N y ^ 2) :
    let B : E → E → ℝ := fun x y => (N (x + y) ^ 2 - N (x - y) ^ 2) / 4
    (∀ x y : E, B x y = B y x) ∧
    (∀ x : E, B x x = N x ^ 2) ∧
    (∀ x₁ x₂ y : E, B (x₁ + x₂) y = B x₁ y + B x₂ y) ∧
    (∀ (t : ℝ) (x y : E), B (t • x) y = t * B x y) := by
  intro B
  have hneg : ∀ z : E, N (-z) = N z := fun z => by
    rw [← neg_one_smul ℝ z, hNhom, abs_neg, abs_one, one_mul]
  have hB : ∀ x y, B x y = (N (x + y) ^ 2 - N (x - y) ^ 2) / 4 := fun _ _ => rfl
  have hsymm : ∀ x y : E, B x y = B y x := by
    intro x y
    rw [hB, hB, add_comm y x, ← neg_sub x y, hneg]
  have hdiag : ∀ x, B x x = N x ^ 2 := by
    intro x
    rw [hB, sub_self, hN0, ← two_smul ℝ x, hNhom, abs_two]
    ring
  have hadd : ∀ x₁ x₂ y : E, B (x₁ + x₂) y = B x₁ y + B x₂ y := by
    intro x₁ x₂ y
    have h1 := hpar (x₁ + y) x₂
    have h2 := hpar (x₂ + y) x₁
    have h3 := hpar (x₁ - y) x₂
    have h4 := hpar (x₂ - y) x₁
    rw [show x₁ + y + x₂ = x₁ + x₂ + y by abel] at h1
    rw [show x₂ + y + x₁ = x₁ + x₂ + y by abel] at h2
    rw [show x₁ - y + x₂ = x₁ + x₂ - y by abel,
      show x₁ - y - x₂ = -(x₂ + y - x₁) by abel, hneg] at h3
    rw [show x₂ - y + x₁ = x₁ + x₂ - y by abel,
      show x₂ - y - x₁ = -(x₁ + y - x₂) by abel, hneg] at h4
    rw [hB, hB, hB]
    linarith
  have hzero : ∀ y, B 0 y = 0 := by
    intro y
    rw [hB, zero_add, zero_sub, hneg, sub_self, zero_div]
  have hnegB : ∀ x y, B (-x) y = -B x y := by
    intro x y
    rw [hB, hB, show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel, hneg, hneg]
    ring
  have hnat : ∀ (n : ℕ) (x y : E), B ((n : ℝ) • x) y = n * B x y := by
    intro n x y
    induction n with
    | zero => rw [Nat.cast_zero, zero_smul, hzero, zero_mul]
    | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, hadd, ih]; ring
  have hint : ∀ (n : ℤ) (x y : E), B ((n : ℝ) • x) y = n * B x y := by
    intro n x y
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [Int.cast_natCast]; exact hnat m x y
    · rw [Int.cast_neg, Int.cast_natCast, neg_smul, hnegB, hnat]; ring
  have hrat : ∀ (q : ℚ) (x y : E), B ((q : ℝ) • x) y = q * B x y := by
    intro q x y
    have hd : (q.den : ℝ) ≠ 0 := by positivity
    have hq : (q : ℝ) = q.num / q.den := Rat.cast_def q
    have h3 : (q.den : ℝ) * (q : ℝ) = q.num := by rw [hq]; field_simp
    have h1 : B ((q.num : ℝ) • x) y = q.num * B x y := hint q.num x y
    rw [← h3, ← smul_smul, hnat] at h1
    apply mul_left_cancel₀ hd
    rw [h1, ← mul_assoc, h3]
  have hcont : ∀ x y : E, Continuous (fun t : ℝ => B (t • x) y) := by
    intro x y
    have hlip : ∀ z : E, Continuous (fun t : ℝ => N (t • x + z)) := by
      intro z
      refine (LipschitzWith.of_dist_le' (K := N x) fun s t => ?_).continuous
      rw [Real.dist_eq, Real.dist_eq]
      have e : s • x + z = (s - t) • x + (t • x + z) := by rw [sub_smul]; abel
      have e' : t • x + z = (t - s) • x + (s • x + z) := by rw [sub_smul]; abel
      have h1 := hNtri ((s - t) • x) (t • x + z)
      have h2 := hNtri ((t - s) • x) (s • x + z)
      rw [← e, hNhom] at h1
      rw [← e', hNhom, abs_sub_comm] at h2
      rw [abs_le]
      constructor <;> linarith
    change Continuous (fun t : ℝ => (N (t • x + y) ^ 2 - N (t • x - y) ^ 2) / 4)
    have e : ∀ t : ℝ, t • x - y = t • x + -y := fun t => sub_eq_add_neg _ _
    simp only [e]
    exact (((hlip y).pow 2).sub ((hlip (-y)).pow 2)).div_const 4
  have hreal : ∀ (t : ℝ) (x y : E), B (t • x) y = t * B x y := by
    intro t x y
    have hg : Continuous (fun t : ℝ => t * B x y) := continuous_id.mul continuous_const
    have := Continuous.ext_on Rat.denseRange_cast (hcont x y) hg ?_
    · exact congrFun this t
    · rintro r ⟨q, rfl⟩
      exact hrat q x y
  exact ⟨hsymm, hdiag, hadd, hreal⟩

/-! ### Rank inequality `(7)` and the dual parallelogram inequality -/

/-- Rank inequality `(7)` across `δ ∈ (-S, S)` yields the dual parallelogram inequality and
upgrades sub-parallelogram norms to exact equality (`geometry.md §4`). -/
theorem rank_ineq_7_implies_dual_parallelogram {E : Type*} [AddCommGroup E] [Module ℝ E] :
    (∀ {t u A_pos A_neg : ℝ}, 0 < t → 0 < u → 0 ≤ A_pos → 0 ≤ A_neg →
      A_pos ≤ t + u → A_neg ≤ t + u →
      (∀ δ : ℝ, -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
        ¬ (Real.sqrt (t ^ 2 + u ^ 2 + δ) < A_pos ∧ Real.sqrt (t ^ 2 + u ^ 2 - δ) < A_neg)) →
      A_pos ^ 2 + A_neg ^ 2 ≤ 2 * (t ^ 2 + u ^ 2)) ∧
    (∀ (N : E → ℝ), (∀ (t : ℝ) (x : E), N (t • x) = |t| * N x) →
      (∀ x y : E, N (x + y) ^ 2 + N (x - y) ^ 2 ≤ 2 * (N x ^ 2 + N y ^ 2)) →
      ∀ x y : E, N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * (N x ^ 2 + N y ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro t u A_pos A_neg ht hu hAp hAn hApu hAnu hδ
    by_contra hcon
    push Not at hcon
    have h1 : A_pos ^ 2 ≤ (t + u) ^ 2 := pow_le_pow_left₀ hAp hApu 2
    have h2 : A_neg ^ 2 ≤ (t + u) ^ 2 := pow_le_pow_left₀ hAn hAnu 2
    have hS : A_pos ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by nlinarith [sq_nonneg (t - u)]
    have hS' : A_neg ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by nlinarith [sq_nonneg (t - u)]
    have hApos : 0 < A_pos := by
      rcases hAp.lt_or_eq with h | h
      · exact h
      · rw [← h] at hcon; nlinarith
    have hAneg : 0 < A_neg := by
      rcases hAn.lt_or_eq with h | h
      · exact h
      · rw [← h] at hcon; nlinarith
    have hp2 := pow_pos hApos 2
    have hn2 := pow_pos hAneg 2
    apply hδ ((A_pos ^ 2 - A_neg ^ 2) / 2) (by linarith) (by linarith)
    constructor
    · rw [Real.sqrt_lt' hApos]; linarith
    · rw [Real.sqrt_lt' hAneg]; linarith
  · intro N hN hsub x y
    have h2 : ∀ z : E, N ((2 : ℝ) • z) = 2 * N z := fun z => by rw [hN, abs_two]
    have key := hsub (x + y) (x - y)
    have e1 : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
    have e2 : x + y - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
    rw [e1, e2, h2, h2] at key
    exact le_antisymm (hsub x y) (by linarith)

/-! ### Sector angles and the bisection upgrade of `(8)` to `(9)` -/

/-- Asymptotic Alexandrov comparison angle `u + v ≤ 0` (`geometry.md §4`) and bisection upgrade of
midpoint inequality `(8)` to full `CAT(0)` inequality `(9)`. -/
theorem sector_ray_angle_implies_cat0_midpoint :
    (∀ {A B u v : ℝ}, 0 < A → 0 < B → |u| ≤ 1 → |v| ≤ 1 →
      (∀ T : ℝ, 0 < T → 2 * T * A ≤
        Real.sqrt ((T * A) ^ 2 + B ^ 2 - 2 * T * A * B * u) +
          Real.sqrt ((T * A) ^ 2 + B ^ 2 - 2 * T * A * B * v)) →
      u + v ≤ 0 ∧
        2 * A ^ 2 + 2 * B ^ 2 ≤ (A ^ 2 + B ^ 2 - 2 * A * B * u) +
          (A ^ 2 + B ^ 2 - 2 * A * B * v)) ∧
    (∀ (φ : ℝ → ℝ) (D : ℝ), ContinuousOn φ (Set.Icc 0 1) →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        φ ((a + b) / 2) ≤ (φ a + φ b) / 2 - (b - a) ^ 2 * D ^ 2 / 4) →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → φ s ≤ (1 - s) * φ 0 + s * φ 1 - s * (1 - s) * D ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro A B u v hA hB hu hv hsum
    have hA0 : A ≠ 0 := hA.ne'
    have hB0 : B ≠ 0 := hB.ne'
    have bound : ∀ T : ℝ, 0 < T → ∀ w : ℝ, |w| ≤ 1 →
        Real.sqrt ((T * A) ^ 2 + B ^ 2 - 2 * T * A * B * w) ≤
          T * A - B * w + B ^ 2 / (2 * T * A) := by
      intro T hT w hw
      have hw1 := abs_le.mp hw
      have hT0 : T ≠ 0 := hT.ne'
      have hTA : 0 < T * A := mul_pos hT hA
      rw [Real.sqrt_le_iff]
      constructor
      · have h3 : T * A - B + B ^ 2 / (2 * T * A) =
            ((T * A - B) ^ 2 + (T * A) ^ 2) / (2 * T * A) := by
          field_simp; ring
        have h4 : 0 ≤ ((T * A - B) ^ 2 + (T * A) ^ 2) / (2 * T * A) := by positivity
        have h5 : B * w ≤ B * 1 := mul_le_mul_of_nonneg_left hw1.2 hB.le
        linarith
      · have h5 : (T * A - B * w + B ^ 2 / (2 * T * A)) ^ 2 =
            (T * A) ^ 2 + B ^ 2 - 2 * T * A * B * w + (B * w - B ^ 2 / (2 * T * A)) ^ 2 := by
          field_simp; ring
        nlinarith [sq_nonneg (B * w - B ^ 2 / (2 * T * A))]
    have huv : u + v ≤ 0 := by
      have key : ∀ T : ℝ, 0 < T → B * (u + v) ≤ B ^ 2 / (T * A) := by
        intro T hT
        have hT0 : T ≠ 0 := hT.ne'
        have h1 := hsum T hT
        have h2 := bound T hT u hu
        have h3 := bound T hT v hv
        have : B ^ 2 / (2 * T * A) + B ^ 2 / (2 * T * A) = B ^ 2 / (T * A) := by
          field_simp; ring
        linarith
      by_contra hpos
      push Not at hpos
      have huv0 : u + v ≠ 0 := hpos.ne'
      have := key (2 * B / (A * (u + v))) (by positivity)
      have e : B ^ 2 / (2 * B / (A * (u + v)) * A) = B * (u + v) / 2 := by
        field_simp
      rw [e] at this
      nlinarith [mul_pos hB hpos]
    refine ⟨huv, ?_⟩
    nlinarith [mul_nonneg (mul_pos hA hB).le (neg_nonneg.mpr huv)]
  · intro φ D hφ hmid s hs0 hs1
    obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ,
        h = fun s => φ s - ((1 - s) * φ 0 + s * φ 1 - s * (1 - s) * D ^ 2) := ⟨_, rfl⟩
    have hcont : ContinuousOn h (Set.Icc 0 1) := by
      rw [hh]; exact hφ.sub (by fun_prop)
    have h0 : h 0 = 0 := by rw [hh]; ring
    have h1 : h 1 = 0 := by rw [hh]; ring
    have hmid' : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → h ((a + b) / 2) ≤ (h a + h b) / 2 := by
      intro a b ha hab hb
      have := hmid a b ha hab hb
      rw [hh]
      linarith
    suffices hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ≤ 0 by
      have := hle s ⟨hs0, hs1⟩
      rw [hh] at this
      linarith
    obtain ⟨s₀, hs₀, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
    intro s hs
    by_contra hpos
    push Not at hpos
    have hM : 0 < h s₀ := lt_of_lt_of_le hpos (isMaxOn_iff.mp hmax s hs)
    have hKcl : IsClosed (Set.Icc (0 : ℝ) 1 ∩ h ⁻¹' {h s₀}) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hKc : IsCompact (Set.Icc (0 : ℝ) 1 ∩ h ⁻¹' {h s₀}) :=
      isCompact_Icc.of_isClosed_subset hKcl Set.inter_subset_left
    obtain ⟨s₁, ⟨hs₁I, hs₁M⟩, hmin⟩ :=
      hKc.exists_isMinOn ⟨s₀, hs₀, rfl⟩ continuousOn_id
    have hs₁M' : h s₁ = h s₀ := hs₁M
    have hs₁0 : s₁ ≠ 0 := by
      intro h'; rw [h', h0] at hs₁M'; linarith
    have hs₁1 : s₁ ≠ 1 := by
      intro h'; rw [h', h1] at hs₁M'; linarith
    have hpos1 : 0 < s₁ := lt_of_le_of_ne hs₁I.1 (Ne.symm hs₁0)
    have hpos2 : s₁ < 1 := lt_of_le_of_ne hs₁I.2 hs₁1
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min s₁ (1 - s₁) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hpos1 (by linarith)
    have hδ1 : δ ≤ s₁ := by rw [hδ]; exact min_le_left _ _
    have hδ2 : δ ≤ 1 - s₁ := by rw [hδ]; exact min_le_right _ _
    have hmid'' := hmid' (s₁ - δ) (s₁ + δ) (by linarith) (by linarith) (by linarith)
    rw [show (s₁ - δ + (s₁ + δ)) / 2 = s₁ by ring] at hmid''
    have ha : h (s₁ - δ) ≤ h s₀ :=
      isMaxOn_iff.mp hmax _ ⟨by linarith, by linarith⟩
    have hb : h (s₁ + δ) ≤ h s₀ :=
      isMaxOn_iff.mp hmax _ ⟨by linarith, by linarith⟩
    have haM : h (s₁ - δ) = h s₀ := by linarith
    have hmem : s₁ - δ ∈ Set.Icc (0 : ℝ) 1 ∩ h ⁻¹' {h s₀} :=
      ⟨⟨by linarith, by linarith⟩, haM⟩
    have := isMinOn_iff.mp hmin _ hmem
    simp only [id] at this
    linarith

/-! ### `CAT(0)` geodesic-space lemmas -/

section Cat0

variable {X : Type*}

/-- Squared distance between two points of a geodesic `seg x y`. -/
theorem g2_seg_dist_sq_le [Cat0GeodesicSpace X] (x y : X) {s s' : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hs0' : 0 ≤ s') (hs1' : s' ≤ 1) :
    dist (Cat0GeodesicSpace.seg x y s) (Cat0GeodesicSpace.seg x y s') ^ 2 ≤
      (s' - s) ^ 2 * dist x y ^ 2 := by
  have h := Cat0GeodesicSpace.cat0_ineq (Cat0GeodesicSpace.seg x y s) x y hs0' hs1'
  rw [dist_comm _ x, Cat0GeodesicSpace.seg_dist_left x y hs0 hs1,
    Cat0GeodesicSpace.seg_dist_right x y hs0 hs1] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- One step of the uniform subdivision `seg p q (k / N)`. -/
theorem g2_seg_step [Cat0GeodesicSpace X] (p q : X) (N k : ℕ) (hN : 0 < N) (hk : k < N) :
    dist (Cat0GeodesicSpace.seg p q ((k : ℝ) / N))
        (Cat0GeodesicSpace.seg p q (((k + 1 : ℕ) : ℝ) / N)) ^ 2 ≤
      (1 / (N : ℝ)) ^ 2 * dist p q ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk1 : (k : ℝ) / N ≤ 1 := by rw [div_le_one hN']; exact_mod_cast hk.le
  have hk2 : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by rw [div_le_one hN']; exact_mod_cast hk
  refine (g2_seg_dist_sq_le p q (by positivity) hk1 (by positivity) hk2).trans (le_of_eq ?_)
  push_cast
  ring

/-- `CAT(0)` roundness: the squared diagonals are bounded by the squared sides. -/
theorem g2_round [Cat0GeodesicSpace X] (a b c d : X) :
    dist a d ^ 2 + dist b c ^ 2 ≤
      dist a b ^ 2 + dist b d ^ 2 + dist d c ^ 2 + dist c a ^ 2 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb := Cat0GeodesicSpace.cat0_ineq b a d h0 h1
  have hc := Cat0GeodesicSpace.cat0_ineq c a d h0 h1
  have ht := dist_triangle b (Cat0GeodesicSpace.seg a d (1 / 2)) c
  have hbc : 0 ≤ dist b c := dist_nonneg
  have hsq := pow_le_pow_left₀ hbc ht 2
  have e1 : dist (Cat0GeodesicSpace.seg a d (1 / 2)) c =
      dist c (Cat0GeodesicSpace.seg a d (1 / 2)) := dist_comm _ _
  have e2 : dist b a = dist a b := dist_comm _ _
  have e3 : dist c d = dist d c := dist_comm _ _
  rw [e1] at hsq
  rw [e2] at hb
  rw [e3] at hc
  nlinarith [sq_nonneg (dist b (Cat0GeodesicSpace.seg a d (1 / 2)) -
    dist c (Cat0GeodesicSpace.seg a d (1 / 2)))]

/-- Quasi-linearization `⟨ab, cd⟩ = (d(a,d)² + d(b,c)² - d(a,c)² - d(b,d)²) / 2`. -/
noncomputable def g2Q [PseudoMetricSpace X] (a b c d : X) : ℝ :=
  (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

theorem g2Q_swap [PseudoMetricSpace X] (a b c d : X) : g2Q a b d c = -g2Q a b c d := by
  unfold g2Q; ring

theorem g2Q_abs_le [Cat0GeodesicSpace X] (a b c d : X) :
    |g2Q a b c d| ≤ (dist a b ^ 2 + dist c d ^ 2) / 2 := by
  have h1 := g2_round a b c d
  have h2 := g2_round a b d c
  have e1 : dist d c = dist c d := dist_comm _ _
  have e2 : dist c a = dist a c := dist_comm _ _
  have e3 : dist d a = dist a d := dist_comm _ _
  rw [e1, e2] at h1
  rw [e3] at h2
  rw [abs_le]
  unfold g2Q
  constructor <;> linarith

theorem g2Q_tel_right [PseudoMetricSpace X] (a b : X) (R : ℕ → X) (m : ℕ) :
    ∑ l ∈ Finset.range m, g2Q a b (R l) (R (l + 1)) = g2Q a b (R 0) (R m) := by
  induction m with
  | zero => simp only [Finset.sum_range_zero, g2Q]; ring
  | succ m ih => rw [Finset.sum_range_succ, ih]; simp only [g2Q]; ring

theorem g2Q_tel_left [PseudoMetricSpace X] (P : ℕ → X) (c d : X) (n : ℕ) :
    ∑ k ∈ Finset.range n, g2Q (P k) (P (k + 1)) c d = g2Q (P 0) (P n) c d := by
  induction n with
  | zero => simp only [Finset.sum_range_zero, g2Q]; ring
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp only [g2Q]; ring

theorem g2Q_tel_double [PseudoMetricSpace X] (P R : ℕ → X) (n m : ℕ) :
    ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range m, g2Q (P k) (P (k + 1)) (R l) (R (l + 1)) =
      g2Q (P 0) (P n) (R 0) (R m) := by
  rw [Finset.sum_congr rfl (fun k _ => g2Q_tel_right (P k) (P (k + 1)) R m)]
  exact g2Q_tel_left P (R 0) (R m) n

/-- Cauchy–Schwarz for the quasi-linearization in a `CAT(0)` space. -/
theorem g2Q_le_mul [Cat0GeodesicSpace X] (a b c d : X) :
    g2Q a b c d ≤ dist a b * dist c d := by
  apply g2_le_mul_of_forall_nat dist_nonneg dist_nonneg
  intro n m hn hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have hm0 : (m : ℝ) ≠ 0 := hm'.ne'
  have htel := g2Q_tel_double (fun k => Cat0GeodesicSpace.seg a b ((k : ℝ) / n))
    (fun l => Cat0GeodesicSpace.seg c d ((l : ℝ) / m)) n m
  simp only [Nat.cast_zero, zero_div, Cat0GeodesicSpace.seg_zero, div_self hn0, div_self hm0,
    Cat0GeodesicSpace.seg_one] at htel
  have habs : |g2Q a b c d| ≤ ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range m,
      ((1 / (n : ℝ)) ^ 2 * dist a b ^ 2 + (1 / (m : ℝ)) ^ 2 * dist c d ^ 2) / 2 := by
    rw [← htel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    refine (g2Q_abs_le _ _ _ _).trans ?_
    have h1 := g2_seg_step a b n k hn (Finset.mem_range.mp hk)
    have h2 := g2_seg_step c d m l hm (Finset.mem_range.mp hl)
    linarith
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at habs
  have hq := (le_abs_self (g2Q a b c d)).trans habs
  have hnm : (0 : ℝ) ≤ 2 * n * m := by positivity
  calc 2 * (n : ℝ) * m * g2Q a b c d ≤ 2 * n * m * _ := mul_le_mul_of_nonneg_left hq hnm
    _ = (m : ℝ) ^ 2 * dist a b ^ 2 + (n : ℝ) ^ 2 * dist c d ^ 2 := by
      field_simp

/-! ### `CAT(0)` cone lemmas -/

theorem g2_csmul_tip [Cat0Cone X] {t : ℝ} (ht : 0 ≤ t) :
    Cat0Cone.csmul t (Cat0Cone.tip : X) = Cat0Cone.tip := by
  have h := Cat0Cone.csmul_mul (s := t) (t := 0) (Cat0Cone.tip : X) ht le_rfl
  rw [Cat0Cone.csmul_zero, mul_zero, Cat0Cone.csmul_zero] at h
  exact h

theorem g2_dist_tip_csmul [Cat0Cone X] {t : ℝ} (ht : 0 ≤ t) (U : X) :
    dist Cat0Cone.tip (Cat0Cone.csmul t U) = t * dist Cat0Cone.tip U := by
  have h := Cat0Cone.dist_csmul (Cat0Cone.tip : X) U ht
  rwa [g2_csmul_tip ht] at h

theorem g2_coneK_comm [Cat0Cone X] (U V : X) : coneK U V = coneK V U := by
  unfold coneK; rw [dist_comm U V]; ring

theorem g2_coneK_csmul_left [Cat0Cone X] {t : ℝ} (ht : 0 ≤ t) (U V : X) :
    coneK (Cat0Cone.csmul t U) V = t * coneK U V :=
  Cat0Cone.coneK_csmul_left U V ht

theorem g2_coneK_csmul_right [Cat0Cone X] {t : ℝ} (ht : 0 ≤ t) (U V : X) :
    coneK U (Cat0Cone.csmul t V) = t * coneK U V := by
  rw [g2_coneK_comm, g2_coneK_csmul_left ht, g2_coneK_comm]

theorem g2_coneK_self [Cat0Cone X] (U : X) : coneK U U = dist Cat0Cone.tip U ^ 2 := by
  unfold coneK; rw [dist_self]; ring

/-- Exact norm of the geodesic midpoint in a `CAT(0)` cone. -/
theorem g2_mid_norm [Cat0Cone X] (U V : X) :
    dist Cat0Cone.tip (Cat0GeodesicSpace.seg U V (1 / 2)) ^ 2 =
      (dist Cat0Cone.tip U ^ 2 + dist Cat0Cone.tip V ^ 2) / 2 - dist U V ^ 2 / 4 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨M, hM⟩ : ∃ M, M = Cat0GeodesicSpace.seg U V (1 / 2) := ⟨_, rfl⟩
  rw [← hM]
  have hle := Cat0GeodesicSpace.cat0_ineq (Cat0Cone.tip : X) U V h0 h1
  have hge := Cat0GeodesicSpace.cat0_ineq (Cat0Cone.csmul 2 M) U V h0 h1
  have hMU := Cat0GeodesicSpace.seg_dist_left U V h0 h1
  have hMV := Cat0GeodesicSpace.seg_dist_right U V h0 h1
  rw [← hM] at hle hge hMU hMV
  have hn2 := g2_dist_tip_csmul h2 M
  have kMM := Cat0Cone.coneK_csmul_left M M h2
  have kMU := Cat0Cone.coneK_csmul_left M U h2
  have kMV := Cat0Cone.coneK_csmul_left M V h2
  rw [dist_self] at kMM
  rw [hn2] at kMM kMU kMV
  rw [dist_comm M U, hMU] at kMU
  rw [hMV] at kMV
  apply le_antisymm
  · linarith
  · nlinarith

/-- Norm identity and superadditivity of the cone sum `U ⊕ V`. -/
theorem g2_coneAdd [Cat0Cone X] (U V Z : X) :
    dist Cat0Cone.tip (coneAdd U V) ^ 2 =
        dist Cat0Cone.tip U ^ 2 + dist Cat0Cone.tip V ^ 2 + 2 * coneK U V ∧
      coneK U Z + coneK V Z ≤ coneK (coneAdd U V) Z := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hmid := g2_mid_norm U V
  constructor
  · unfold coneAdd
    rw [g2_dist_tip_csmul h2, mul_pow, hmid]
    unfold coneK
    ring
  · unfold coneAdd
    rw [g2_coneK_csmul_left h2]
    have hc := Cat0GeodesicSpace.cat0_ineq Z U V (s := 1 / 2) (by norm_num) (by norm_num)
    have e1 : dist Z (Cat0GeodesicSpace.seg U V (1 / 2)) =
        dist (Cat0GeodesicSpace.seg U V (1 / 2)) Z := dist_comm _ _
    have e2 : dist Z U = dist U Z := dist_comm _ _
    have e3 : dist Z V = dist V Z := dist_comm _ _
    rw [e1, e2, e3] at hc
    unfold coneK
    rw [hmid]
    linarith

end Cat0

/-- The real line as a `CAT(0)` cone with tip `0` and dilations `t * x`. -/
@[instance_reducible]
noncomputable def g2RealCone : Cat0Cone ℝ where
  toPseudoMetricSpace := Real.pseudoMetricSpace
  seg x y s := x + s * (y - x)
  seg_zero x y := by ring
  seg_one x y := by ring
  seg_dist_left := by
    intro x y s hs0 _
    rw [Real.dist_eq, Real.dist_eq, show x - (x + s * (y - x)) = s * (x - y) by ring, abs_mul,
      abs_of_nonneg hs0]
  seg_dist_right := by
    intro x y s _ hs1
    rw [Real.dist_eq, Real.dist_eq, show x + s * (y - x) - y = (1 - s) * (x - y) by ring,
      abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
  seg_convex := by
    intro x y z w s hs0 hs1
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
      show x + s * (y - x) - (z + s * (w - z)) = (1 - s) * (x - z) + s * (y - w) by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
  cat0_ineq := by
    intro z x y s _ _
    simp only [Real.dist_eq, sq_abs]
    exact le_of_eq (by ring)
  tip := 0
  csmul t x := t * x
  csmul_zero x := by ring
  csmul_one x := by ring
  csmul_mul := by
    intro s t x _ _
    ring
  dist_csmul := by
    intro t x y ht
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ht]
  coneK_csmul_left := by
    intro t U V _
    simp only [Real.dist_eq, sq_abs]
    ring

/-- `CAT(0)` cone properties: nontrivial `ℝ` instance matching `Real.pseudoMetricSpace`,
Cauchy–Schwarz and `4`-point Lipschitz for `coneK`, `coneAdd` superadditivity, and tip-centering
(`geometry.md §6 §C`). -/
theorem cat0_cone_inner_product_identities {X ι : Type*} [Cat0Cone X] [Fintype ι] :
    (∃ inst : Cat0Cone ℝ, inst.toPseudoMetricSpace = Real.pseudoMetricSpace) ∧
    (∀ U V : X, |coneK U V| ≤ dist Cat0Cone.tip U * dist Cat0Cone.tip V) ∧
    (∀ U V W Z : X, |coneK U Z - coneK U V - coneK W Z + coneK W V| ≤ dist U W * dist Z V) ∧
    (∀ U V : X, dist Cat0Cone.tip (Cat0GeodesicSpace.seg U V (1 / 2)) ^ 2 =
      (dist Cat0Cone.tip U ^ 2 + dist Cat0Cone.tip V ^ 2) / 2 - dist U V ^ 2 / 4) ∧
    (∀ U V Z : X,
      dist Cat0Cone.tip (coneAdd U V) ^ 2 =
        dist Cat0Cone.tip U ^ 2 + dist Cat0Cone.tip V ^ 2 + 2 * coneK U V ∧
      coneK U Z + coneK V Z ≤ coneK (coneAdd U V) Z) ∧
    (∀ (w : ι → ℝ) (x : ι → X), (∀ i : ι, 0 ≤ w i) → ∑ i : ι, w i = 1 →
      (IsWeightedBarycenter w x Cat0Cone.tip ↔ ∀ Z : X, ∑ i : ι, w i * coneK (x i) Z ≤ 0)) := by
  refine ⟨⟨g2RealCone, rfl⟩, ?_, ?_, g2_mid_norm, g2_coneAdd, ?_⟩
  · intro U V
    unfold coneK
    have h1 := dist_triangle U (Cat0Cone.tip : X) V
    have h2 := dist_triangle (Cat0Cone.tip : X) U V
    have h3 := dist_triangle (Cat0Cone.tip : X) V U
    rw [dist_comm U Cat0Cone.tip] at h1
    rw [dist_comm V U] at h3
    have hd : 0 ≤ dist U V := dist_nonneg
    have hsq := pow_le_pow_left₀ hd h1 2
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ dist U V + dist Cat0Cone.tip U -
        dist Cat0Cone.tip V) (by linarith : (0 : ℝ) ≤ dist U V - dist Cat0Cone.tip U +
        dist Cat0Cone.tip V)]
  · intro U V W Z
    have e : coneK U Z - coneK U V - coneK W Z + coneK W V = g2Q U W Z V := by
      unfold coneK g2Q; ring
    rw [e, abs_le]
    constructor
    · have h := g2Q_le_mul U W V Z
      rw [g2Q_swap, dist_comm V Z] at h
      linarith
    · exact g2Q_le_mul U W Z V
  · intro w x hw hsum
    have hexp : ∀ Z : X, ∑ i, w i * dist Z (x i) ^ 2 =
        ∑ i, w i * dist Cat0Cone.tip (x i) ^ 2 + dist Cat0Cone.tip Z ^ 2 -
          2 * ∑ i, w i * coneK (x i) Z := by
      intro Z
      have e : ∀ i, w i * dist Z (x i) ^ 2 = w i * dist Cat0Cone.tip (x i) ^ 2 +
          w i * dist Cat0Cone.tip Z ^ 2 - 2 * (w i * coneK (x i) Z) := by
        intro i; unfold coneK; rw [dist_comm Z (x i)]; ring
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, hsum, ← Finset.mul_sum]
      ring
    constructor
    · intro hbar Z
      have key : ∀ t : ℝ, 0 < t → 0 < t → t ≤ 1 →
          2 * ∑ i, w i * coneK (x i) Z ≤ t * dist Cat0Cone.tip Z ^ 2 := by
        intro t ht _ _
        have h := hbar (Cat0Cone.csmul t Z)
        rw [hexp (Cat0Cone.csmul t Z), g2_dist_tip_csmul ht.le] at h
        have e : ∑ i, w i * coneK (x i) (Cat0Cone.csmul t Z) =
            t * ∑ i, w i * coneK (x i) Z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [g2_coneK_csmul_right ht.le]; ring
        rw [e] at h
        have h' : t * (2 * ∑ i, w i * coneK (x i) Z) ≤ t * (t * dist Cat0Cone.tip Z ^ 2) := by
          linarith
        exact le_of_mul_le_mul_left h' ht
      have := g2_le_zero_of_forall_le_mul (fun s hs hs1 => key s hs hs hs1)
      linarith
    · intro hK
      change ∀ z, _
      intro z
      rw [hexp z]
      have := hK z
      nlinarith [sq_nonneg (dist Cat0Cone.tip z)]

/-! ### Admissible-form sign lemma -/

theorem g2_bilin_expand {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (a b : ι → ℝ) (α β : ℝ) :
    ∑ i, ∑ j, M i j * (α * a i + β * b i) * (α * a j + β * b j) =
      α ^ 2 * (∑ i, ∑ j, M i j * a i * a j) + α * β * (∑ i, ∑ j, M i j * a i * b j) +
      α * β * (∑ i, ∑ j, M i j * b i * a j) + β ^ 2 * (∑ i, ∑ j, M i j * b i * b j) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem g2_bilin_symm {ι : Type*} [Fintype ι] (μ : ι → ℝ) (D : ι → ι → ℝ)
    (hDsym : ∀ i j : ι, μ i * D i j = μ j * D j i) (a b : ι → ℝ) :
    ∑ i, ∑ j, μ i * D i j * b i * a j = ∑ i, ∑ j, μ i * D i j * a i * b j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hDsym j i]
  ring

theorem g2_abs_form {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i : ι, 0 < μ i)
    (D : ι → ι → ℝ) (hDoff : ∀ i j : ι, i ≠ j → 0 ≤ D i j) (k : ι → ℝ) :
    ∑ i, ∑ j, μ i * D i j * k i * k j ≤ ∑ i, ∑ j, μ i * D i j * |k i| * |k j| := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have e : |k i| * |k i| = k i * k i := abs_mul_abs_self _
    refine le_of_eq ?_
    calc μ i * D i i * k i * k i = μ i * D i i * (k i * k i) := by ring
      _ = μ i * D i i * (|k i| * |k i|) := by rw [e]
      _ = _ := by ring
  · have h1 : 0 ≤ μ i * D i j := mul_nonneg (hμ i).le (hDoff i j hij)
    have h2 : k i * k j ≤ |k i| * |k j| := by rw [← abs_mul]; exact le_abs_self _
    calc μ i * D i j * k i * k j = (μ i * D i j) * (k i * k j) := by ring
      _ ≤ (μ i * D i j) * (|k i| * |k j|) := mul_le_mul_of_nonneg_left h2 h1
      _ = _ := by ring

theorem g2_sign_aux {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (hμ : ∀ i : ι, 0 < μ i) (D : ι → ι → ℝ)
    (hDsym : ∀ i j : ι, μ i * D i j = μ j * D j i)
    (hDoff : ∀ i j : ι, i ≠ j → 0 ≤ D i j)
    (p : ι → ℝ) (hp : IsAdmissibleProb μ D p) (k : ι → ℝ)
    (hk : 0 < ∑ i : ι, ∑ j : ι, μ i * D i j * k i * k j)
    (hB : 0 ≤ ∑ i : ι, ∑ j : ι, μ i * D i j * |k i| * k j) :
    0 < ∑ i : ι, p i * k i := by
  obtain ⟨hp0, -, hpadm⟩ := hp
  have hQv := g2_abs_form μ hμ D hDoff k
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ i, p i * |k i| := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ i, p i * k i := ⟨_, rfl⟩
  rw [← hb]
  have ha0 : 0 ≤ a := by
    rw [ha]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (abs_nonneg _)
  have ha_pos : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hpadm (fun i => |k i|) (by rw [← ha]; exact h.symm)
      linarith
  by_contra hbpos
  push Not at hbpos
  have hz : ∑ i, p i * ((-b) * |k i| + a * k i) = 0 := by
    have e : ∀ i, p i * ((-b) * |k i| + a * k i) = (-b) * (p i * |k i|) + a * (p i * k i) :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← ha, ← hb]
    ring
  have hneg := hpadm (fun i => (-b) * |k i| + a * k i) hz
  have hexp := g2_bilin_expand (fun i j => μ i * D i j) (fun i => |k i|) k (-b) a
  have hsym := g2_bilin_symm μ D hDsym (fun i => |k i|) k
  rw [hsym] at hexp
  have f1 : 0 ≤ (-b) ^ 2 * ∑ i, ∑ j, μ i * D i j * |k i| * |k j| :=
    mul_nonneg (sq_nonneg _) (le_trans hk.le hQv)
  have f2 : 0 ≤ (-b) * a * ∑ i, ∑ j, μ i * D i j * |k i| * k j :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hbpos) ha_pos.le) hB
  have f3 : 0 < a ^ 2 * ∑ i, ∑ j, μ i * D i j * k i * k j := mul_pos (pow_pos ha_pos 2) hk
  linarith

/-- Strict common-sign pairing lemma for positive directions of admissible self-adjoint forms
(`geometry.md §6 §S`). -/
theorem cone_admissible_form_sign_lemma {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (hμ : ∀ i : ι, 0 < μ i) (D : ι → ι → ℝ)
    (hDsym : ∀ i j : ι, μ i * D i j = μ j * D j i)
    (hDoff : ∀ i j : ι, i ≠ j → 0 ≤ D i j)
    (p₁ p₂ : ι → ℝ) (hp₁ : IsAdmissibleProb μ D p₁) (hp₂ : IsAdmissibleProb μ D p₂)
    (k : ι → ℝ) (hk : 0 < ∑ i : ι, ∑ j : ι, μ i * D i j * k i * k j) :
    0 < (∑ i : ι, p₁ i * k i) * (∑ i : ι, p₂ i * k i) := by
  by_cases hB : 0 ≤ ∑ i : ι, ∑ j : ι, μ i * D i j * |k i| * k j
  · exact mul_pos (g2_sign_aux μ hμ D hDsym hDoff p₁ hp₁ k hk hB)
      (g2_sign_aux μ hμ D hDsym hDoff p₂ hp₂ k hk hB)
  · push Not at hB
    have hk' : 0 < ∑ i : ι, ∑ j : ι, μ i * D i j * (fun i => -k i) i * (fun i => -k i) j := by
      simp only [mul_neg, neg_mul, neg_neg]; exact hk
    have hB' : 0 ≤ ∑ i : ι, ∑ j : ι, μ i * D i j * |(fun i => -k i) i| * (fun i => -k i) j := by
      simp only [abs_neg, mul_neg, Finset.sum_neg_distrib]; linarith
    have h1 := g2_sign_aux μ hμ D hDsym hDoff p₁ hp₁ _ hk' hB'
    have h2 := g2_sign_aux μ hμ D hDsym hDoff p₂ hp₂ _ hk' hB'
    simp only [mul_neg, Finset.sum_neg_distrib] at h1 h2
    nlinarith [mul_pos h1 h2]

/-! ### Cone maximizers and scaled neighbor barycenters -/

/-- First-variation inequality `∑ D_ij K(X_j, V) ≤ λ K(X_i, V)` and scaled neighbor-barycenter
characterization of cone maximizers (`geometry.md §6 §S`). -/
theorem cone_maximizer_barycenter_fixed_point {X ι : Type*} [Cat0Cone X] [Fintype ι]
    [DecidableEq ι] (D : ι → ι → ℝ) (hDoff : ∀ i j : ι, i ≠ j → 0 ≤ D i j)
    (x : ι → X) (i : ι) {lam : ℝ} (hlam : D i i < lam)
    (hmax : ∀ V : X,
      2 * ∑ j ∈ Finset.univ.erase i, D i j * coneK (x j) V -
          (lam - D i i) * dist Cat0Cone.tip V ^ 2 ≤
        2 * ∑ j ∈ Finset.univ.erase i, D i j * coneK (x j) (x i) -
          (lam - D i i) * dist Cat0Cone.tip (x i) ^ 2) :
    (∀ V : X, ∑ j : ι, D i j * coneK (x j) V ≤ lam * coneK (x i) V) ∧
    (∑ j : ι, D i j * coneK (x j) (x i) = lam * coneK (x i) (x i)) ∧
    (let b_i := ∑ j ∈ Finset.univ.erase i, D i j
    (b_i = 0 → dist Cat0Cone.tip (x i) = 0) ∧
    (0 < b_i → IsWeightedBarycenter (fun j => if j = i then 0 else D i j / b_i) x
      (Cat0Cone.csmul ((lam - D i i) / b_i) (x i)))) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = lam - D i i := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc0' : c ≠ 0 := hc0.ne'
  obtain ⟨T, hT⟩ : ∃ T : X → ℝ,
      ∀ V, T V = ∑ j ∈ Finset.univ.erase i, D i j * coneK (x j) V := ⟨_, fun _ => rfl⟩
  have hmax' : ∀ V : X, 2 * T V - c * dist Cat0Cone.tip V ^ 2 ≤
      2 * T (x i) - c * dist Cat0Cone.tip (x i) ^ 2 := by
    intro V; rw [hT, hT, hc]; exact hmax V
  have hTscale : ∀ {t : ℝ}, 0 ≤ t → ∀ V, T (Cat0Cone.csmul t V) = t * T V := by
    intro t ht V
    rw [hT, hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [g2_coneK_csmul_right ht]; ring
  -- Step A: first variation along the ray through `x i`.
  have hS : T (x i) = c * dist Cat0Cone.tip (x i) ^ 2 := by
    have hA : ∀ t : ℝ, 0 ≤ t → 2 * t * T (x i) - c * t ^ 2 * dist Cat0Cone.tip (x i) ^ 2 ≤
        2 * T (x i) - c * dist Cat0Cone.tip (x i) ^ 2 := by
      intro t ht
      have h := hmax' (Cat0Cone.csmul t (x i))
      rw [hTscale ht, g2_dist_tip_csmul ht] at h
      linarith
    have h1 : 2 * (T (x i) - c * dist Cat0Cone.tip (x i) ^ 2) ≤ 0 := by
      apply g2_le_zero_of_forall_le_mul (C := c * dist Cat0Cone.tip (x i) ^ 2)
      intro s hs _
      have h := hA (1 + s) (by linarith)
      have : s * (2 * (T (x i) - c * dist Cat0Cone.tip (x i) ^ 2)) ≤
          s * (s * (c * dist Cat0Cone.tip (x i) ^ 2)) := by linarith
      exact le_of_mul_le_mul_left this hs
    have h2 : -(2 * (T (x i) - c * dist Cat0Cone.tip (x i) ^ 2)) ≤ 0 := by
      apply g2_le_zero_of_forall_le_mul (C := c * dist Cat0Cone.tip (x i) ^ 2)
      intro s hs hs1
      have h := hA (1 - s) (by linarith)
      have : s * (-(2 * (T (x i) - c * dist Cat0Cone.tip (x i) ^ 2))) ≤
          s * (s * (c * dist Cat0Cone.tip (x i) ^ 2)) := by linarith
      exact le_of_mul_le_mul_left this hs
    linarith
  -- Step B: first variation along cone sums `(1 - s) x i ⊕ s V`.
  have hstepB : ∀ V : X, T V ≤ c * coneK (x i) V := by
    intro V
    have key : ∀ s : ℝ, 0 < s → s ≤ 1 → 2 * (T V - c * coneK (x i) V) ≤
        s * (c * dist Cat0Cone.tip (x i) ^ 2 + c * dist Cat0Cone.tip V ^ 2 -
          2 * c * coneK (x i) V) := by
      intro s hs hs1
      have h1s : 0 ≤ 1 - s := by linarith
      obtain ⟨W, hW⟩ : ∃ W : X,
          W = coneAdd (Cat0Cone.csmul (1 - s) (x i)) (Cat0Cone.csmul s V) := ⟨_, rfl⟩
      have hTW : (1 - s) * T (x i) + s * T V ≤ T W := by
        rw [hT, hT, hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have hDij : 0 ≤ D i j := hDoff i j (Finset.ne_of_mem_erase hj).symm
        have hsup := (g2_coneAdd (Cat0Cone.csmul (1 - s) (x i)) (Cat0Cone.csmul s V) (x j)).2
        rw [g2_coneK_csmul_left h1s, g2_coneK_csmul_left hs.le, ← hW] at hsup
        rw [g2_coneK_comm (x j) W, g2_coneK_comm (x j) (x i), g2_coneK_comm (x j) V]
        nlinarith [mul_le_mul_of_nonneg_left hsup hDij]
      have hNW : dist Cat0Cone.tip W ^ 2 = (1 - s) ^ 2 * dist Cat0Cone.tip (x i) ^ 2 +
          s ^ 2 * dist Cat0Cone.tip V ^ 2 + 2 * ((1 - s) * s * coneK (x i) V) := by
        rw [hW, (g2_coneAdd _ _ (x i)).1, g2_dist_tip_csmul h1s, g2_dist_tip_csmul hs.le,
          g2_coneK_csmul_left h1s, g2_coneK_csmul_right hs.le]
        ring
      have h := hmax' W
      rw [hS] at h hTW
      have hcNW : c * dist Cat0Cone.tip W ^ 2 = c * ((1 - s) ^ 2 * dist Cat0Cone.tip (x i) ^ 2 +
          s ^ 2 * dist Cat0Cone.tip V ^ 2 + 2 * ((1 - s) * s * coneK (x i) V)) := by
        rw [hNW]
      have : s * (2 * (T V - c * coneK (x i) V)) ≤
          s * (s * (c * dist Cat0Cone.tip (x i) ^ 2 + c * dist Cat0Cone.tip V ^ 2 -
            2 * c * coneK (x i) V)) := by
        nlinarith
      exact le_of_mul_le_mul_left this hs
    have := g2_le_zero_of_forall_le_mul (a := 2 * (T V - c * coneK (x i) V)) key
    linarith
  have hsplit : ∀ V, ∑ j, D i j * coneK (x j) V = D i i * coneK (x i) V + T V := by
    intro V
    rw [hT]
    exact (Finset.add_sum_erase _ (fun j => D i j * coneK (x j) V) (Finset.mem_univ i)).symm
  refine ⟨fun V => ?_, ?_, ?_⟩
  · rw [hsplit]
    have := hstepB V
    rw [hc] at this
    linarith
  · rw [hsplit, hS, g2_coneK_self, hc]
    ring
  · dsimp only
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ∑ j ∈ Finset.univ.erase i, D i j := ⟨_, rfl⟩
    rw [← hb, ← hc]
    refine ⟨fun hb0 => ?_, fun hbpos => ?_⟩
    · have hD0 : ∀ j ∈ Finset.univ.erase i, D i j = 0 := by
        rw [hb] at hb0
        exact (Finset.sum_eq_zero_iff_of_nonneg
          fun j hj => hDoff i j (Finset.ne_of_mem_erase hj).symm).mp hb0
      have hT0 : T (x i) = 0 := by
        rw [hT]
        exact Finset.sum_eq_zero fun j hj => by rw [hD0 j hj, zero_mul]
      rw [hS] at hT0
      have h2 : dist Cat0Cone.tip (x i) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hT0 with h | h
        · exact absurd h hc0'
        · exact h
      exact (pow_eq_zero_iff two_ne_zero).mp h2
    · have hb0' : b ≠ 0 := hbpos.ne'
      have hcb : 0 ≤ c / b := (div_pos hc0 hbpos).le
      have hsumw : ∀ f : ι → ℝ, ∑ j, (if j = i then 0 else D i j / b) * f j =
          b⁻¹ * ∑ j ∈ Finset.univ.erase i, D i j * f j := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [if_true, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj)]
        ring
      obtain ⟨C, hC⟩ : ∃ C : ℝ,
          C = ∑ j ∈ Finset.univ.erase i, D i j * dist Cat0Cone.tip (x j) ^ 2 := ⟨_, rfl⟩
      have hexpand : ∀ z : X, ∑ j ∈ Finset.univ.erase i, D i j * dist z (x j) ^ 2 =
          b * dist Cat0Cone.tip z ^ 2 + C - 2 * T z := by
        intro z
        rw [hT, hC, hb]
        have e : ∀ j, D i j * dist z (x j) ^ 2 = D i j * dist Cat0Cone.tip z ^ 2 +
            D i j * dist Cat0Cone.tip (x j) ^ 2 - 2 * (D i j * coneK (x j) z) := by
          intro j; unfold coneK; rw [dist_comm z (x j)]; ring
        rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      change ∀ z, ∑ j, (if j = i then 0 else D i j / b) *
          dist (Cat0Cone.csmul (c / b) (x i)) (x j) ^ 2 ≤
        ∑ j, (if j = i then 0 else D i j / b) * dist z (x j) ^ 2
      intro z
      rw [hsumw (fun j => dist (Cat0Cone.csmul (c / b) (x i)) (x j) ^ 2),
        hsumw (fun j => dist z (x j) ^ 2)]
      rw [hexpand, hexpand]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hbpos.le)
      rw [g2_dist_tip_csmul hcb, hTscale hcb, hS]
      have hu : 0 < b / c := div_pos hbpos hc0
      have h := hmax' (Cat0Cone.csmul (b / c) z)
      rw [hTscale hu.le, g2_dist_tip_csmul hu.le, hS] at h
      have e1 : 2 * (b / c * T z) - c * (b / c * dist Cat0Cone.tip z) ^ 2 =
          b / c * (2 * T z - b * dist Cat0Cone.tip z ^ 2) := by
        field_simp
      have h' : c * (b / c * (2 * T z - b * dist Cat0Cone.tip z ^ 2)) ≤
          c * (c * dist Cat0Cone.tip (x i) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0.le
        linarith
      have e2 : c * (b / c * (2 * T z - b * dist Cat0Cone.tip z ^ 2)) =
          b * (2 * T z - b * dist Cat0Cone.tip z ^ 2) := by
        field_simp
      have e3 : b * (c / b * dist Cat0Cone.tip (x i)) ^ 2 =
          c ^ 2 * dist Cat0Cone.tip (x i) ^ 2 / b := by
        field_simp
      have e4 : c / b * (c * dist Cat0Cone.tip (x i) ^ 2) =
          c ^ 2 * dist Cat0Cone.tip (x i) ^ 2 / b := by
        field_simp
      have e5 : 2 * T z - b * dist Cat0Cone.tip z ^ 2 ≤
          c ^ 2 * dist Cat0Cone.tip (x i) ^ 2 / b := by
        rw [le_div_iff₀ hbpos]; linarith
      rw [e3, e4]
      linarith

end Geometry
