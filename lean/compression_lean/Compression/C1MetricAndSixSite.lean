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

public import Compression.Defs

/-!
# C1: Metric Geometry, Six-Site Inequality, and Adaptive Prefix Codes

Proofs of the six `C1` specifications in `Challenge.lean`: the real line as a `CAT(0)` space and
the midpoint inequality, the six-site `31 / 16` bound, Kraft prefix codes with charged costs, the
adaptive concatenation norm recurrence, the eq. (16) square completion, and deficit stub pairing.
-/

@[expose] public section

namespace Compression

/-! ### C1: Metric Geometry, Six-Site Inequality, and Adaptive Prefix Codes -/

/-- The real line with affine segments `(1 - s) x + s y` is a `CAT(0)` geodesic space. -/
@[instance_reducible]
noncomputable def realCat0GeodesicSpace : Cat0GeodesicSpace ℝ where
  toPseudoMetricSpace := Real.pseudoMetricSpace
  seg x y s := (1 - s) * x + s * y
  seg_zero x y := by ring
  seg_one x y := by ring
  seg_dist_left x y s hs _ := by
    rw [Real.dist_eq, Real.dist_eq, show x - ((1 - s) * x + s * y) = s * (x - y) by ring,
      abs_mul, abs_of_nonneg hs]
  seg_dist_right x y s _ hs1 := by
    rw [Real.dist_eq, Real.dist_eq, show (1 - s) * x + s * y - y = (1 - s) * (x - y) by ring,
      abs_mul, abs_of_nonneg (by linarith)]
  seg_convex x y z w s hs hs1 := by
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
      show (1 - s) * x + s * y - ((1 - s) * z + s * w) = (1 - s) * (x - z) + s * (y - w) by ring]
    calc |(1 - s) * (x - z) + s * (y - w)| ≤ |(1 - s) * (x - z)| + |s * (y - w)| :=
          abs_add_le _ _
      _ = (1 - s) * |x - z| + s * |y - w| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (by linarith)]
  cat0_ineq z x y s _ _ := by
    simp only [Real.dist_eq, sq_abs]
    exact le_of_eq (by ring)

theorem cat0_real_instance_and_midpoint_ineq {X : Type*} [Cat0GeodesicSpace X] (z x y : X) :
    Nonempty (Cat0GeodesicSpace ℝ) ∧
      2 * dist z (Cat0GeodesicSpace.seg x y (1 / 2)) ^ 2 + (1 / 2) * dist x y ^ 2 ≤
        dist z x ^ 2 + dist z y ^ 2 := by
  refine ⟨⟨realCat0GeodesicSpace⟩, ?_⟩
  have h := Cat0GeodesicSpace.cat0_ineq z x y (s := 1 / 2) (by norm_num) (by norm_num)
  linarith

theorem six_site_cat0_bound_31_16 {X : Type*} [Cat0GeodesicSpace X] (A B C D M N : X) :
    dist A B ^ 2 / 3 + dist C D ^ 2 ≤
      (31 / 16 : ℝ) *
        ((16 / 31) * (1 / 2) * (dist A C ^ 2 + dist B C ^ 2) +
          (16 / 31) * (1 / 4) * (dist A M ^ 2 + dist B N ^ 2) +
          (16 / 31) * (5 / 6) * (dist C M ^ 2 + dist C N ^ 2) +
          (16 / 31) * 1 * (dist D M ^ 2 + dist D N ^ 2)) := by
  set U := Cat0GeodesicSpace.seg C M (1 / 3 : ℝ)
  set V := Cat0GeodesicSpace.seg C N (1 / 3 : ℝ)
  set O := Cat0GeodesicSpace.seg M N (1 / 2 : ℝ)
  have hAU := Cat0GeodesicSpace.cat0_ineq A C M (s := 1 / 3) (by norm_num) (by norm_num)
  have hBV := Cat0GeodesicSpace.cat0_ineq B C N (s := 1 / 3) (by norm_num) (by norm_num)
  have hCO := Cat0GeodesicSpace.cat0_ineq C M N (s := 1 / 2) (by norm_num) (by norm_num)
  have hDO := Cat0GeodesicSpace.cat0_ineq D M N (s := 1 / 2) (by norm_num) (by norm_num)
  have hUV := Cat0GeodesicSpace.seg_convex C M C N (s := 1 / 3) (by norm_num) (by norm_num)
  rw [dist_self] at hUV
  have hAB : dist A B ≤ dist A U + dist B V + dist M N / 3 := by
    have h1 := dist_triangle A U B
    have h2 := dist_triangle U V B
    rw [dist_comm V B] at h2
    linarith
  have hCD : dist C D ≤ dist C O + dist D O := by
    have h := dist_triangle C O D
    rw [dist_comm O D] at h
    exact h
  set p := dist A U
  set q := dist B V
  set t := dist M N / 3
  have hp : 0 ≤ p := dist_nonneg
  have hq : 0 ≤ q := dist_nonneg
  have ht : 0 ≤ t := by positivity
  have hAB0 : 0 ≤ dist A B := dist_nonneg
  have hCD0 : 0 ≤ dist C D := dist_nonneg
  have hCO0 : 0 ≤ dist C O := dist_nonneg
  have hDO0 : 0 ≤ dist D O := dist_nonneg
  have hAB2 : dist A B ^ 2 ≤ (9 / 4) * (p ^ 2 + q ^ 2) + 9 * t ^ 2 := by
    have h1 : dist A B ^ 2 ≤ (p + q + t) ^ 2 := pow_le_pow_left₀ hAB0 hAB 2
    nlinarith [sq_nonneg (p - q), sq_nonneg (p - 4 * t), sq_nonneg (q - 4 * t)]
  have hCD2 : dist C D ^ 2 ≤ 2 * (dist C O ^ 2 + dist D O ^ 2) := by
    have h1 : dist C D ^ 2 ≤ (dist C O + dist D O) ^ 2 := pow_le_pow_left₀ hCD0 hCD 2
    nlinarith [sq_nonneg (dist C O - dist D O)]
  have hMN : dist M N ^ 2 = 9 * t ^ 2 := by simp only [t]; ring
  nlinarith

theorem prefix_code_kraft_and_charged_cost {ι E : Type*} [Fintype ι] [Fintype E]
    (hι : Nonempty ι) (l : E → ℝ) (hl : 0 < ∑ e : E, l e) (S : ι → E → ℝ) :
    let F : ℝ := scalarCost l S
    let s : ι → ℕ := fun j => Nat.ceil (F - innerProd l (S j) / ∑ e : E, l e)
    let c : ι → E → ℝ := fun j e => S j e + (s j : ℝ)
    kraftSum s ≤ 1 ∧ ∀ j : ι, innerProd l (c j) ≤ (F + 1) * ∑ e : E, l e := by
  intro F s c
  set L := ∑ e : E, l e with hL
  set a : ι → ℝ := fun j => innerProd l (S j) / L with ha
  set T := ∑ k : ι, (2 : ℝ) ^ a k with hT
  have hT0 : 0 < T := by
    obtain ⟨k⟩ := hι
    exact Finset.sum_pos (fun _ _ => by positivity) ⟨k, Finset.mem_univ _⟩
  have hF : F = Real.logb 2 T := rfl
  have h2F : (2 : ℝ) ^ F = T := by
    rw [hF]
    exact Real.rpow_logb (by norm_num) (by norm_num) hT0
  have haF : ∀ j, a j ≤ F := by
    intro j
    rw [hF, Real.le_logb_iff_rpow_le (by norm_num) hT0]
    exact Finset.single_le_sum (f := fun k => (2 : ℝ) ^ a k) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  refine ⟨?_, ?_⟩
  · have hterm : ∀ j, ((2 : ℝ)⁻¹) ^ s j ≤ (2 : ℝ) ^ a j * ((2 : ℝ) ^ F)⁻¹ := by
      intro j
      have hs : F - a j ≤ (s j : ℝ) := Nat.le_ceil _
      rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num), inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc kraftSum s = ∑ j : ι, ((2 : ℝ)⁻¹) ^ s j := rfl
      _ ≤ ∑ j : ι, (2 : ℝ) ^ a j * ((2 : ℝ) ^ F)⁻¹ := Finset.sum_le_sum (fun j _ => hterm j)
      _ = T * ((2 : ℝ) ^ F)⁻¹ := by rw [← Finset.sum_mul]
      _ = 1 := by rw [h2F]; exact mul_inv_cancel₀ hT0.ne'
  · intro j
    have hc : innerProd l (c j) = a j * L + (s j : ℝ) * L := by
      have h1 : a j * L = innerProd l (S j) := by
        simp only [a]
        field_simp
      rw [h1]
      simp only [innerProd, c, mul_add, Finset.sum_add_distrib, L]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun e _ => mul_comm _ _)
    have hs : (s j : ℝ) < F - a j + 1 := Nat.ceil_lt_add_one (by linarith [haF j])
    rw [hc]
    nlinarith

theorem adaptive_concat_norm_bound {E : Type*} [Fintype E] (q : E → ℝ) (hq : ∀ e : E, 0 < q e)
    {M R₁ B₀ : ℝ} (hM : 0 < M) (hR₁ : 0 ≤ R₁) (hB₀ : 0 ≤ B₀)
    (v : ℕ → E → ℝ) (hv0 : v 0 = 0)
    (hstep : ∀ j : ℕ,
      let c : E → ℝ := fun e => v (j + 1) e - v j e
      weightedNorm q c ≤ M * B₀ ∧
        ∑ e : E, v j e * c e / q e ≤ M * R₁ * weightedNorm q (v j)) :
    (∀ j : ℕ, weightedNormSq q (v (j + 1)) ≤
      weightedNormSq q (v j) + 2 * M * R₁ * weightedNorm q (v j) + (M * B₀) ^ 2) ∧
    (∀ j : ℕ, weightedNorm q (v j) ≤ M * ((j : ℝ) * R₁ + B₀ * Real.sqrt j)) := by
  have hsq_nonneg : ∀ w : E → ℝ, 0 ≤ weightedNormSq q w := fun w =>
    Finset.sum_nonneg (fun e _ => div_nonneg (sq_nonneg _) (hq e).le)
  have hsq : ∀ w : E → ℝ, weightedNorm q w ^ 2 = weightedNormSq q w := fun w =>
    Real.sq_sqrt (hsq_nonneg w)
  have hnn : ∀ w : E → ℝ, 0 ≤ weightedNorm q w := fun w => Real.sqrt_nonneg _
  have part1 : ∀ j : ℕ, weightedNormSq q (v (j + 1)) ≤
      weightedNormSq q (v j) + 2 * M * R₁ * weightedNorm q (v j) + (M * B₀) ^ 2 := by
    intro j
    obtain ⟨hc1, hc2⟩ := hstep j
    set c : E → ℝ := fun e => v (j + 1) e - v j e with hc
    have hexp : weightedNormSq q (v (j + 1)) =
        weightedNormSq q (v j) + 2 * ∑ e : E, v j e * c e / q e + weightedNormSq q c := by
      simp only [weightedNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e _ => by simp only [c]; ring)
    have hcsq : weightedNormSq q c ≤ (M * B₀) ^ 2 := by
      rw [← hsq c]
      exact pow_le_pow_left₀ (hnn c) hc1 2
    rw [hexp]
    linarith
  refine ⟨part1, ?_⟩
  intro j
  induction j with
  | zero =>
    have h0 : weightedNorm q (v 0) = 0 := by
      simp [weightedNorm, weightedNormSq, hv0]
    rw [h0]
    simp
  | succ j ih =>
    set b := M * ((j : ℝ) * R₁ + B₀ * Real.sqrt j) with hb
    set s := Real.sqrt (j : ℝ) with hs_def
    set t := Real.sqrt ((j : ℝ) + 1) with ht_def
    have hs2 : s ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
    have ht2 : t ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
    set b' := M * (((j : ℝ) + 1) * R₁ + B₀ * t) with hb'
    have hb'0 : 0 ≤ b' := by
      have : 0 ≤ t := Real.sqrt_nonneg _
      positivity
    have hN := hnn (v j)
    have key : b' ^ 2 - (b ^ 2 + 2 * M * R₁ * b + (M * B₀) ^ 2) =
        M ^ 2 * (R₁ ^ 2 + 2 * R₁ * B₀ * ((j : ℝ) + 1) * (t - s)) := by
      simp only [b, b']
      linear_combination M ^ 2 * B₀ ^ 2 * ht2 - M ^ 2 * B₀ ^ 2 * hs2
    have hkey0 : 0 ≤ M ^ 2 * (R₁ ^ 2 + 2 * R₁ * B₀ * ((j : ℝ) + 1) * (t - s)) := by
      have : 0 ≤ t - s := by linarith
      positivity
    have hsucc : weightedNormSq q (v (j + 1)) ≤ b' ^ 2 := by
      have h1 := part1 j
      rw [← hsq (v j)] at h1
      have h2 : weightedNorm q (v j) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hN ih 2
      have h3 : 2 * M * R₁ * weightedNorm q (v j) ≤ 2 * M * R₁ * b :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      linarith
    have hgoal : weightedNorm q (v (j + 1)) ≤ b' := by
      calc weightedNorm q (v (j + 1)) = Real.sqrt (weightedNormSq q (v (j + 1))) := rfl
        _ ≤ Real.sqrt (b' ^ 2) := Real.sqrt_le_sqrt hsucc
        _ = b' := Real.sqrt_sq hb'0
    push_cast
    exact hgoal

theorem adaptive_complete_square_eq16 {M R₁ R₂ B₀ H' : ℝ}
    (hM : 0 < M) (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) (hB₀ : 0 ≤ B₀) (hH' : R₂ ^ 2 < H') :
    (∃ j₀ : ℕ, 1 ≤ j₀ ∧ M * ((j₀ : ℝ) * R₁ + B₀ * Real.sqrt j₀) ≤ (j₀ : ℝ) * M * R₂) ∧
    (∀ j₀ : ℕ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ m_a : ℝ, 0 ≤ m_a → (R₂ * (m_a + (j₀ : ℝ) * M)) ^ 2 ≤ H' * m_a ^ 2 + C₀) := by
  refine ⟨?_, ?_⟩
  · set δ := R₂ - R₁ with hδ
    have _hR₂ : 0 < R₂ := lt_of_le_of_lt hR₁ hR₁₂
    have hδ0 : 0 < δ := sub_pos.2 hR₁₂
    refine ⟨Nat.ceil ((B₀ / δ) ^ 2) + 1, by omega, ?_⟩
    set j₀ := Nat.ceil ((B₀ / δ) ^ 2) + 1 with hj₀
    set r := Real.sqrt (j₀ : ℝ) with hr_def
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = (j₀ : ℝ) := Real.sq_sqrt (by positivity)
    have hle : (B₀ / δ) ^ 2 ≤ (j₀ : ℝ) := by
      have := Nat.le_ceil ((B₀ / δ) ^ 2)
      simp only [j₀]
      push_cast
      linarith
    have hBr : B₀ / δ ≤ r := by
      calc B₀ / δ = Real.sqrt ((B₀ / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ r := Real.sqrt_le_sqrt hle
    have hB : B₀ ≤ δ * r := by
      rw [div_le_iff₀ hδ0] at hBr
      linarith
    have key : (j₀ : ℝ) * M * R₂ - M * ((j₀ : ℝ) * R₁ + B₀ * r) = M * r * (δ * r - B₀) := by
      simp only [δ]
      linear_combination (-(M * (R₂ - R₁))) * hr2
    have : 0 ≤ M * r * (δ * r - B₀) := by
      have : 0 ≤ δ * r - B₀ := by linarith
      positivity
    linarith
  · intro j₀
    set K := (j₀ : ℝ) * M with hK
    set ε := H' - R₂ ^ 2 with hε_def
    have hε : 0 < ε := by linarith
    refine ⟨R₂ ^ 2 * K ^ 2 * (1 + R₂ ^ 2 / ε), by positivity, ?_⟩
    intro m_a _
    have key : H' * m_a ^ 2 + R₂ ^ 2 * K ^ 2 * (1 + R₂ ^ 2 / ε) - (R₂ * (m_a + K)) ^ 2 =
        (ε * m_a - R₂ ^ 2 * K) ^ 2 / ε := by
      field_simp
      simp only [ε]
      ring
    have : 0 ≤ (ε * m_a - R₂ ^ 2 * K) ^ 2 / ε := by positivity
    linarith

theorem deficit_stub_pairing_valid {D m : ℕ} (deficits : Fin D → ℕ)
    (hsum : ∑ v : Fin D, deficits v = 2 * m) (hmax : ∀ v : Fin D, deficits v ≤ m) :
    (deficitStubList deficits).length = 2 * m ∧
    (∀ v : Fin D, (deficitStubList deficits).count v = deficits v) ∧
    (∀ (i : Fin m) (h1 : i.val < (deficitStubList deficits).length)
        (h2 : i.val + m < (deficitStubList deficits).length),
      (deficitStubList deficits)[i.val]'h1 ≠ (deficitStubList deficits)[i.val + m]'h2) ∧
    (∀ {D' m' : ℕ} (d' : Fin D' → ℕ), 4 ≤ D' →
      (∀ v : Fin D', 47 ≤ d' v ∧ d' v ≤ 63) → ∑ v : Fin D', d' v = 2 * m' →
      ∀ v : Fin D', d' v ≤ m') := by
  have hlen : (deficitStubList deficits).length = 2 * m := by
    rw [← hsum, deficitStubList, List.length_flatMap]
    simp only [List.length_replicate]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  have hcount : ∀ v : Fin D, (deficitStubList deficits).count v = deficits v := by
    intro v
    rw [deficitStubList, List.count_flatMap]
    simp only [Function.comp_def, List.count_replicate]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    simp
  have hsorted : (deficitStubList deficits).Pairwise (· ≤ ·) := by
    rw [deficitStubList, List.pairwise_flatMap]
    refine ⟨fun a _ => List.pairwise_replicate.2 (Or.inr le_rfl), ?_⟩
    refine (List.pairwise_le_finRange D).imp ?_
    intro a b hab x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact hab
  refine ⟨hlen, hcount, ?_, ?_⟩
  · intro i h1 h2 heq
    set L := deficitStubList deficits with hL
    set v := L[i.val]'h1 with hv
    have hall : ∀ k (hk : k < L.length), i.val ≤ k → k ≤ i.val + m → L[k] = v := by
      intro k hk hik hkm
      have hp := List.pairwise_iff_getElem.1 hsorted
      apply le_antisymm
      · rcases hkm.lt_or_eq with hlt | heq'
        · rw [heq]; exact hp k (i.val + m) hk h2 hlt
        · subst heq'; rw [heq]
      · rcases hik.lt_or_eq with hlt | heq'
        · exact hp i.val k h1 hk hlt
        · subst heq'; rfl
    have hsub : (L.drop i.val).take (m + 1) = List.replicate (m + 1) v := by
      rw [List.eq_replicate_iff]
      refine ⟨?_, ?_⟩
      · simp only [List.length_take, List.length_drop]
        omega
      · intro b hb
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
        simp only [List.length_take, List.length_drop] at hk
        rw [List.getElem_take, List.getElem_drop]
        exact hall _ _ (by omega) (by omega)
    have hcle : (List.replicate (m + 1) v).count v ≤ L.count v := by
      rw [← hsub]
      exact ((List.take_sublist _ _).trans (List.drop_sublist _ _)).count_le v
    rw [List.count_replicate_self, hcount v] at hcle
    have := hmax v
    omega
  · intro D' m' d' hD' hd hsum' v
    have hge : (Finset.univ.erase v).card • 47 ≤ ∑ w ∈ Finset.univ.erase v, d' w :=
      Finset.card_nsmul_le_sum _ _ _ (fun w _ => (hd w).1)
    have hcard : (Finset.univ.erase v).card = D' - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hadd := Finset.add_sum_erase Finset.univ d' (Finset.mem_univ v)
    rw [hcard, smul_eq_mul] at hge
    have := (hd v).2
    have h3 : 3 * 47 ≤ (D' - 1) * 47 := Nat.mul_le_mul_right _ (by omega)
    omega

end Compression
