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

public import ModelTransfer.Defs
import ModelTransfer.Prob
import ModelTransfer.T1Field
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T3: Quadratic Curve Local Decoding, Johnson List Bound, and Simultaneous Trials

Formalizes all five `T3` theorems from `Challenge.lean`.
-/

@[expose] public section

namespace ModelTransfer

section Helpers

private lemma curveY_zero {F : Type*} [CommRing F] {b : ℕ}
    (x V₁ V₂ : Fin b → F) : curveY x V₁ V₂ 0 = x := by
  ext i
  simp [curveY]

private lemma curveY_curveV2 {F : Type*} [Field F] {b : ℕ}
    (x Z V₁ : Fin b → F) {A : F} (hA : A ≠ 0) :
    curveY x V₁ (curveV2 x Z V₁ A) A = Z := by
  ext i
  simp only [curveY, curveV2]
  field_simp [hA]
  ring

private lemma curveY_bijective_single {F : Type*} [Field F] {b : ℕ}
    (x V₂ : Fin b → F) {t : F} (ht : t ≠ 0) :
    Function.Bijective (fun V₁ : Fin b → F => curveY x V₁ V₂ t) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y i => (y i - x i - t ^ 2 * V₂ i) / t, ?_, ?_⟩
  · intro V₁
    ext i
    simp only [curveY]
    field_simp [ht]
    ring
  · intro y
    ext i
    simp only [curveY]
    field_simp [ht]
    ring

private noncomputable def curveMvPoly {F : Type*} [CommRing F] {b : ℕ}
    (P : MvPolynomial (Fin b) F) (x V₁ V₂ : Fin b → F) : Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.C (V₁ i) * Polynomial.X +
      Polynomial.C (V₂ i) * Polynomial.X ^ 2) P

private lemma curveMvPoly_eval {F : Type*} [CommRing F] {b : ℕ}
    (P : MvPolynomial (Fin b) F) (x V₁ V₂ : Fin b → F) (t : F) :
    (curveMvPoly P x V₁ V₂).eval t = MvPolynomial.eval (curveY x V₁ V₂ t) P := by
  rw [curveMvPoly, MvPolynomial.eval_eq]
  have h := MvPolynomial.map_eval₂Hom Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.C (V₁ i) * Polynomial.X +
      Polynomial.C (V₂ i) * Polynomial.X ^ 2)
    (Polynomial.evalRingHom t) P
  simp only [Polynomial.coe_evalRingHom] at h
  rw [h, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
    curveY]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

private lemma curveMvPoly_natDegree {F : Type*} [CommRing F] {b : ℕ}
    (P : MvPolynomial (Fin b) F) (x V₁ V₂ : Fin b → F) :
    (curveMvPoly P x V₁ V₂).natDegree ≤ 2 * P.totalDegree := by
  rw [curveMvPoly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hC : (Polynomial.C (MvPolynomial.coeff d P)).natDegree = 0 := Polynomial.natDegree_C _
  have hprod : (∏ i ∈ d.support, (Polynomial.C (x i) + Polynomial.C (V₁ i) * Polynomial.X +
      Polynomial.C (V₂ i) * Polynomial.X ^ 2) ^ d i).natDegree ≤
      2 * (d.sum fun _ k => k) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm : ∀ i ∈ d.support,
        ((Polynomial.C (x i) + Polynomial.C (V₁ i) * Polynomial.X +
          Polynomial.C (V₂ i) * Polynomial.X ^ 2) ^ d i).natDegree ≤ 2 * d i := by
      intro i _
      refine Polynomial.natDegree_pow_le.trans ?_
      refine (Nat.mul_le_mul_left (d i) ?_).trans_eq (mul_comm (d i) 2)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C]
          exact Nat.zero_le _
        · exact (Polynomial.natDegree_C_mul_le _ _).trans
            (Polynomial.natDegree_X_le.trans (by norm_num))
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le _).trans (by norm_num))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finsupp.sum]
  have hd_le : (d.sum fun _ k => k) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : Fin b →₀ ℕ => s.sum fun _ k => k) hd
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [hC, zero_add]
  exact hprod.trans (Nat.mul_le_mul_left 2 hd_le)

end Helpers

/-- Quadratic curve `(Z, V₁) ↦ (V₁, V₂)` and `(V₁, V₂) ↦ (Y(t₁), Y(t₂))` bijections over any
field (including characteristic 2), establishing pairwise independence. -/
theorem quadratic_curve_pairwise_indep {F : Type*} [Field F] {b : ℕ} (x : Fin b → F) :
    (∀ A : F, A ≠ 0 → Function.Bijective (fun p : (Fin b → F) × (Fin b → F) =>
      (p.snd, curveV2 x p.fst p.snd A))) ∧
    (∀ t₁ t₂ : F, t₁ ≠ 0 → t₂ ≠ 0 → t₁ ≠ t₂ →
      Function.Bijective (fun p : (Fin b → F) × (Fin b → F) =>
        (curveY x p.fst p.snd t₁, curveY x p.fst p.snd t₂))) := by
  constructor
  · intro A hA
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q => (fun i => x i + A * q.fst i + A ^ 2 * q.snd i, q.fst), ?_, ?_⟩
    · intro p
      ext i
      · simp only [curveV2]
        field_simp [hA]
        ring
      · rfl
    · intro q
      ext i
      · rfl
      · simp only [curveV2]
        field_simp [hA]
        ring
  · intro t₁ t₂ ht₁ ht₂ hne
    let Δ : F := t₁ * t₂ * (t₂ - t₁)
    have hΔ : Δ ≠ 0 :=
      mul_ne_zero (mul_ne_zero ht₁ ht₂) (sub_ne_zero.mpr hne.symm)
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q =>
        (fun i => (t₂ ^ 2 * (q.fst i - x i) - t₁ ^ 2 * (q.snd i - x i)) / Δ,
         fun i => (t₁ * (q.snd i - x i) - t₂ * (q.fst i - x i)) / Δ), ?_, ?_⟩
    · intro p
      ext i
      · simp only [curveY]
        field_simp [hΔ]
        ring
      · simp only [curveY]
        field_simp [hΔ]
        ring
    · intro q
      ext i
      · simp only [curveY]
        field_simp [hΔ]
        ring
      · simp only [curveY]
        field_simp [hΔ]
        ring

/-- Adversarial omission shift: since `tildeU ≤ U_bool` and density omits at most `3ρ`,
every polynomial `G`'s curve score changes by at most `6ρ`. -/
theorem adversarial_omission_score_shift {F : Type*} [Field F] [Fintype F]
    (lam : F →+ ZMod 2) (U_bool tildeU : F → F → Bool) (G : Polynomial F)
    {mu rho : ℝ} (hpos : ∀ t u : F, tildeU t u = true → U_bool t u = true)
    (htrue : uniformAvg (fun p : F × F => if U_bool p.fst p.snd then (1 : ℝ) else 0) ≤ mu + rho)
    (hdens : curveDensity tildeU ≥ mu - 2 * rho) :
    |curveScore lam tildeU G -
      uniformAvg (fun t : F =>
        |(∑ u : F, pmOne (U_bool t u) * pmOneZ2 (lam (u * G.eval t))) / (Fintype.card F : ℝ)|)| ≤
      6 * rho := by
  have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  let f₁ : F → ℝ := fun t =>
    |(∑ u : F, pmOne (tildeU t u) * pmOneZ2 (lam (u * G.eval t))) / (Fintype.card F : ℝ)|
  let f₂ : F → ℝ := fun t =>
    |(∑ u : F, pmOne (U_bool t u) * pmOneZ2 (lam (u * G.eval t))) / (Fintype.card F : ℝ)|
  have hpt : ∀ t : F, |f₁ t - f₂ t| ≤
      2 * (∑ u : F, ((if U_bool t u then (1 : ℝ) else 0) -
        (if tildeU t u then (1 : ℝ) else 0))) / (Fintype.card F : ℝ) := by
    intro t
    have hrev : |f₁ t - f₂ t| ≤
        |(∑ u : F, (pmOne (tildeU t u) - pmOne (U_bool t u)) *
          pmOneZ2 (lam (u * G.eval t))) / (Fintype.card F : ℝ)| := by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 2
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    refine hrev.trans ?_
    rw [abs_div, abs_of_pos hqpos]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hpm : |pmOneZ2 (lam (u * G.eval t))| = 1 := by
      dsimp [pmOneZ2]
      split_ifs <;> norm_num
    rw [abs_mul, hpm, mul_one]
    have htu := hpos t u
    cases ht : tildeU t u <;> cases hu : U_bool t u
    · norm_num [pmOne]
    · norm_num [pmOne]
    · exact absurd (htu ht) (by simp [hu])
    · norm_num [pmOne]
  have havg : |curveScore lam tildeU G - uniformAvg f₂| ≤
      uniformAvg (fun t => |f₁ t - f₂ t|) := by
    have h1 : curveScore lam tildeU G - uniformAvg f₂ =
        (∑ t : F, (f₁ t - f₂ t)) / (Fintype.card F : ℝ) := by
      simp only [curveScore, uniformAvg, f₁, Finset.sum_sub_distrib, sub_div]
    rw [h1, abs_div, abs_of_pos hqpos, uniformAvg]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hqpos.le
  refine havg.trans ?_
  have hsum : uniformAvg (fun t => |f₁ t - f₂ t|) ≤
      2 * (uniformAvg (fun p : F × F => if U_bool p.fst p.snd then (1 : ℝ) else 0) -
        curveDensity tildeU) := by
    calc
      uniformAvg (fun t => |f₁ t - f₂ t|)
          ≤ uniformAvg (fun t => 2 * (∑ u : F, ((if U_bool t u then (1 : ℝ) else 0) -
              (if tildeU t u then (1 : ℝ) else 0))) / (Fintype.card F : ℝ)) := by
            simp only [uniformAvg]
            gcongr with t
            exact hpt t
      _ = 2 * (uniformAvg (fun p : F × F => if U_bool p.fst p.snd then (1 : ℝ) else 0) -
            curveDensity tildeU) := by
          simp only [curveDensity, uniformAvg, Fintype.card_prod, Nat.cast_mul,
            Fintype.sum_prod_type, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
          ring
  linarith

/-- Johnson list-decoding bound: at most `32 δ⁻²` polynomials of degree `≤ 2b` achieve true
average score `≥ δ/4` when `2b / |F| ≤ δ² / 32`. -/
theorem johnson_list_bound {F : Type*} [Field F] [Fintype F]
    (b : ℕ) {delta : ℝ} (hdelta : 0 < delta)
    (hq : 2 * (b : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ 2 / 32)
    (c : F → F → ℝ) (hcnonneg : ∀ t v : F, 0 ≤ c t v) (hcunit : ∀ t : F, ∑ v : F, c t v ^ 2 = 1)
    (L : Finset (Polynomial F))
    (hdeg : ∀ G ∈ L, G.natDegree ≤ 2 * b)
    (hscore : ∀ G ∈ L, delta / 4 ≤ uniformAvg (fun t : F => c t (G.eval t))) :
    (L.card : ℝ) ≤ 32 * delta⁻¹ ^ 2 := by
  classical
  have _hcn := hcnonneg
  have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hqne : (Fintype.card F : ℝ) ≠ 0 := hqpos.ne'
  let q : ℝ := Fintype.card F
  let K : F → F → ℝ := fun t v => ∑ G ∈ L, if G.eval t = v then (1 : ℝ) else 0
  have hS_lower : (L.card : ℝ) * (delta / 4) ≤ ∑ G ∈ L, uniformAvg (fun t => c t (G.eval t)) := by
    calc
      (L.card : ℝ) * (delta / 4) = ∑ _G ∈ L, delta / 4 := by simp
      _ ≤ ∑ G ∈ L, uniformAvg (fun t => c t (G.eval t)) := Finset.sum_le_sum hscore
  have hS_eq : (∑ G ∈ L, uniformAvg (fun t => c t (G.eval t))) =
      (∑ p : F × F, c p.fst p.snd * K p.fst p.snd) / q := by
    simp only [uniformAvg, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hinner : ∀ G ∈ L, c t (G.eval t) =
        ∑ v : F, c t v * (if G.eval t = v then (1 : ℝ) else 0) := by
      intro G _
      rw [Finset.sum_eq_single (G.eval t)]
      · simp
      · intro v _ hv
        simp [hv.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    calc
      ∑ G ∈ L, c t (G.eval t)
          = ∑ G ∈ L, ∑ v : F, c t v * (if G.eval t = v then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl hinner
      _ = ∑ v : F, ∑ G ∈ L, c t v * (if G.eval t = v then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ v : F, c t v * K t v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum]
  have hcs : (∑ p : F × F, c p.fst p.snd * K p.fst p.snd) ^ 2 ≤
      (∑ p : F × F, c p.fst p.snd ^ 2) * (∑ p : F × F, K p.fst p.snd ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (F × F))
      (fun p : F × F => c p.fst p.snd) (fun p : F × F => K p.fst p.snd)
  have hc_sum : (∑ p : F × F, c p.fst p.snd ^ 2) = q := by
    simp [Fintype.sum_prod_type, hcunit, q]
  have hK_eq : (∑ p : F × F, K p.fst p.snd ^ 2) =
      ∑ G ∈ L, ∑ G' ∈ L, ∑ t : F, if G.eval t = G'.eval t then (1 : ℝ) else 0 := by
    simp only [Fintype.sum_prod_type, K, sq]
    have hexp : ∀ t : F, ∑ v : F,
        (∑ G ∈ L, if G.eval t = v then (1 : ℝ) else 0) *
        (∑ G' ∈ L, if G'.eval t = v then (1 : ℝ) else 0) =
        ∑ G ∈ L, ∑ G' ∈ L, if G.eval t = G'.eval t then (1 : ℝ) else 0 := by
      intro t
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G' _ => ?_
      rw [Finset.sum_eq_single (G.eval t)]
      · by_cases heq : G.eval t = G'.eval t <;> simp [heq, eq_comm]
      · intro v _ hv
        simp [Ne.symm hv]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun G _ => Finset.sum_comm
  have hK_bound : (∑ p : F × F, K p.fst p.snd ^ 2) ≤
      (L.card : ℝ) * q + (L.card : ℝ) ^ 2 * (2 * (b : ℝ)) := by
    rw [hK_eq]
    have hpair : ∀ G ∈ L, ∑ G' ∈ L, (∑ t : F, if G.eval t = G'.eval t then (1 : ℝ) else 0) ≤
        q + (L.card : ℝ) * (2 * (b : ℝ)) := by
      intro G hG
      calc
        ∑ G' ∈ L, ∑ t : F, (if G.eval t = G'.eval t then (1 : ℝ) else 0)
            ≤ ∑ G' ∈ L, (if G = G' then q else 2 * (b : ℝ)) := by
              refine Finset.sum_le_sum fun G' hG' => ?_
              split_ifs with heq
              · subst heq; simp [q]
              · have hsub : G - G' ≠ 0 := sub_ne_zero.mpr heq
                have hroots : ∀ t : F, G.eval t = G'.eval t → t ∈ (G - G').roots := by
                  intro t ht
                  rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub, ht,
                    sub_self]
                have hcard_le : (∑ t : F, if G.eval t = G'.eval t then (1 : ℝ) else 0) ≤
                    ((G - G').roots.card : ℝ) := by
                  rw [Finset.sum_boole]
                  norm_cast
                  refine (Finset.card_le_card
                    (s := Finset.univ.filter (fun t => G.eval t = G'.eval t))
                    (t := (G - G').roots.toFinset) fun t ht => ?_).trans
                    (Multiset.toFinset_card_le _)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Multiset.mem_toFinset] at ht ⊢
                  exact hroots t ht
                refine hcard_le.trans ?_
                have hdeg_le : (G - G').roots.card ≤ 2 * b :=
                  (Polynomial.card_roots' _).trans
                    ((Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg G hG) (hdeg G' hG')))
                exact_mod_cast hdeg_le
        _ = q + ∑ _G' ∈ L, (2 * (b : ℝ)) - 2 * (b : ℝ) := by
            rw [← Finset.sum_erase_add _ _ hG, if_pos rfl]
            have hrest : ∀ G' ∈ L.erase G, (if G = G' then q else 2 * (b : ℝ)) = 2 * (b : ℝ) := by
              intro G' hG'
              rw [if_neg (Finset.ne_of_mem_erase hG').symm]
            rw [Finset.sum_congr rfl hrest]
            simp only [Finset.sum_const, Finset.card_erase_of_mem hG, nsmul_eq_mul]
            rw [Nat.cast_sub (Finset.card_pos.mpr ⟨G, hG⟩), Nat.cast_one]
            ring
        _ ≤ q + (L.card : ℝ) * (2 * (b : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            have : (0 : ℝ) ≤ 2 * (b : ℝ) := by positivity
            linarith
    calc
      ∑ G ∈ L, ∑ G' ∈ L, ∑ t : F, (if G.eval t = G'.eval t then (1 : ℝ) else 0)
          ≤ ∑ _G ∈ L, (q + (L.card : ℝ) * (2 * (b : ℝ))) := Finset.sum_le_sum hpair
      _ = (L.card : ℝ) * q + (L.card : ℝ) ^ 2 * (2 * (b : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hL_nonneg : 0 ≤ (L.card : ℝ) * (delta / 4) := by positivity
  have hsq_bound : ((L.card : ℝ) * (delta / 4)) ^ 2 ≤
      (L.card : ℝ) + (L.card : ℝ) ^ 2 * (2 * (b : ℝ) / q) := by
    have h1 : ((L.card : ℝ) * (delta / 4)) ^ 2 ≤
        ((∑ p : F × F, c p.fst p.snd * K p.fst p.snd) / q) ^ 2 := by
      rw [← hS_eq]
      exact pow_le_pow_left₀ hL_nonneg hS_lower 2
    have h2 : ((∑ p : F × F, c p.fst p.snd * K p.fst p.snd) / q) ^ 2 ≤
        q * ((L.card : ℝ) * q + (L.card : ℝ) ^ 2 * (2 * (b : ℝ))) / q ^ 2 := by
      rw [div_pow]
      gcongr
      refine hcs.trans ?_
      rw [hc_sum]
      exact mul_le_mul_of_nonneg_left hK_bound hqpos.le
    have h3 : q * ((L.card : ℝ) * q + (L.card : ℝ) ^ 2 * (2 * (b : ℝ))) / q ^ 2 =
        (L.card : ℝ) + (L.card : ℝ) ^ 2 * (2 * (b : ℝ) / q) := by
      have hq0 : q ≠ 0 := hqne
      rw [sq q, mul_div_mul_left _ _ hq0, add_div, mul_div_cancel_right₀ _ hq0,
        mul_div_assoc ((L.card : ℝ) ^ 2) (2 * (b : ℝ)) q]
    exact h1.trans (h2.trans_eq h3)
  have hquad : (L.card : ℝ) ^ 2 * (delta ^ 2 / 32) ≤ (L.card : ℝ) := by
    have h2b : (L.card : ℝ) ^ 2 * (2 * (b : ℝ) / q) ≤ (L.card : ℝ) ^ 2 * (delta ^ 2 / 32) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    nlinarith
  by_cases hL0 : L.card = 0
  · simp only [hL0, Nat.cast_zero]
    positivity
  · have hLpos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
    have hle1 : (L.card : ℝ) * (delta ^ 2 / 32) ≤ 1 := by
      by_contra hcon
      have hcon' := not_le.mp hcon
      nlinarith [mul_lt_mul_of_pos_left hcon' hLpos]
    have hδ2 : 0 < delta ^ 2 := by positivity
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hδ2]
    linarith

section T6Helpers

private lemma corrScore_nonneg {F : Type*} [Field F] [Fintype F] {α : Type*}
    (lam : F →+ ZMod 2) (U : α → F → Bool) (y : α) (v : F) :
    0 ≤ corrScore lam U y v :=
  abs_nonneg _

private lemma corrScore_le_one {F : Type*} [Field F] [Fintype F] {α : Type*}
    (lam : F →+ ZMod 2) (U : α → F → Bool) (y : α) (v : F) :
    corrScore lam U y v ≤ 1 := by
  have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [corrScore, abs_div, abs_of_pos hqpos, div_le_one hqpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  calc
    ∑ u : F, |pmOne (U y u) * pmOneZ2 (lam (u * v))| = ∑ _u : F, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [abs_mul]
      have h1 : |pmOne (U y u)| = 1 := by cases U y u <;> simp [pmOne]
      have h2 : |pmOneZ2 (lam (u * v))| = 1 := by
        dsimp [pmOneZ2]; split_ifs <;> norm_num
      rw [h1, h2, mul_one]
    _ = (Fintype.card F : ℝ) := by simp

/-- Average of `f` along the quadratic curve through `x` with coefficients `p`. -/
private noncomputable def curveAvg {F : Type*} [CommRing F] [Fintype F] {b : ℕ}
    (x : Fin b → F) (f : (Fin b → F) → ℝ) (p : (Fin b → F) × (Fin b → F)) : ℝ :=
  uniformAvg (fun t : F => f (curveY x p.fst p.snd t))

/-- Row density `d(y) = q⁻¹ ∑_u U(y, u)`. -/
private noncomputable def densFn {F : Type*} [Fintype F] {b : ℕ}
    (U : (Fin b → F) → F → Bool) (y : Fin b → F) : ℝ :=
  uniformAvg (fun u : F => if U y u then (1 : ℝ) else 0)

/-- True correlation score `g(y) = c(y, P(y))`. -/
private noncomputable def scoreFn {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (lam : F →+ ZMod 2) (U : (Fin b → F) → F → Bool) (P : MvPolynomial (Fin b) F)
    (y : Fin b → F) : ℝ :=
  corrScore lam U y (MvPolynomial.eval y P)

private lemma densFn_nonneg {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (U : (Fin b → F) → F → Bool) (y : Fin b → F) : 0 ≤ densFn U y := by
  rw [densFn, uniformAvg]
  exact div_nonneg (Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

private lemma densFn_le_one {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (U : (Fin b → F) → F → Bool) (y : Fin b → F) : densFn U y ≤ 1 := by
  have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [densFn, uniformAvg, div_le_one hpos]
  calc
    ∑ u : F, (if U y u then (1 : ℝ) else 0) ≤ ∑ _u : F, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
    _ = (Fintype.card F : ℝ) := by simp

private lemma scoreFn_nonneg {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (lam : F →+ ZMod 2) (U : (Fin b → F) → F → Bool) (P : MvPolynomial (Fin b) F)
    (y : Fin b → F) : 0 ≤ scoreFn lam U P y :=
  corrScore_nonneg lam U y _

private lemma scoreFn_le_one {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (lam : F →+ ZMod 2) (U : (Fin b → F) → F → Bool) (P : MvPolynomial (Fin b) F)
    (y : Fin b → F) : scoreFn lam U P y ≤ 1 :=
  corrScore_le_one lam U y _

private lemma uniformAvg_mem_unit {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) : 0 ≤ uniformAvg f ∧ uniformAvg f ≤ 1 :=
  ⟨(uniformAvg_const (α := α) 0).symm.le.trans (uniformAvg_le_uniformAvg hf0),
    (uniformAvg_le_uniformAvg hf1).trans_eq (uniformAvg_const 1)⟩

private lemma sum_dev_eq_zero {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∑ y, (f y - uniformAvg f) = 0 := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniformAvg,
    mul_div_assoc', mul_div_cancel_left₀ _ hpos.ne', sub_self]

private lemma uniformAvg_sq_dev_le {α : Type*} [Fintype α] [Nonempty α] (X : α → ℝ) (c : ℝ) :
    uniformAvg (fun a => (X a - uniformAvg X) ^ 2) ≤ uniformAvg (fun a => (X a - c) ^ 2) := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hzero := sum_dev_eq_zero X
  obtain ⟨m, hm⟩ : ∃ m, uniformAvg X = m := ⟨_, rfl⟩
  rw [hm] at hzero ⊢
  rw [uniformAvg, uniformAvg]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have hpt : ∀ a, (X a - c) ^ 2 = (X a - m) ^ 2 + (2 * (m - c) * (X a - m) + (m - c) ^ 2) :=
    fun a => by ring
  rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hzero, mul_zero, zero_add, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hnn : 0 ≤ (Fintype.card α : ℝ) * (m - c) ^ 2 := by positivity
  linarith

private lemma sum_curve_eq {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (x : Fin b → F) (f : (Fin b → F) → ℝ) {t : F} (ht : t ≠ 0) :
    ∑ p : (Fin b → F) × (Fin b → F), f (curveY x p.fst p.snd t) =
      (Fintype.card (Fin b → F) : ℝ) * ∑ y, f y := by
  have h : ∀ V₂ : Fin b → F, ∑ V₁ : Fin b → F, f (curveY x V₁ V₂ t) = ∑ y, f y :=
    fun V₂ => Fintype.sum_bijective _ (curveY_bijective_single x V₂ ht) _ _ (fun _ => rfl)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun V₂ _ => h V₂).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma curve_sum_dev_eq_zero {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (x : Fin b → F) (f : (Fin b → F) → ℝ) {t : F} (ht : t ≠ 0) :
    ∑ p : (Fin b → F) × (Fin b → F), (f (curveY x p.fst p.snd t) - uniformAvg f) = 0 := by
  have hMpos : (0 : ℝ) < Fintype.card (Fin b → F) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_sub_distrib, sum_curve_eq x f ht, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, uniformAvg, mul_assoc, mul_div_assoc',
    mul_div_cancel_left₀ _ hMpos.ne', sub_self]

private lemma curve_sq_dev_le {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (x : Fin b → F) (f : (Fin b → F) → ℝ) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) :
    uniformAvg (fun p : (Fin b → F) × (Fin b → F) => (curveAvg x f p - uniformAvg f) ^ 2) ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hqne : (Fintype.card F : ℝ) ≠ 0 := hqpos.ne'
  have hNpos : (0 : ℝ) < Fintype.card ((Fin b → F) × (Fin b → F)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hmu := uniformAvg_mem_unit hf0 hf1
  have hzero := sum_dev_eq_zero f
  have hmean : ∀ t : F, t ≠ 0 → ∑ p : (Fin b → F) × (Fin b → F),
      (f (curveY x p.fst p.snd t) - uniformAvg f) = 0 :=
    fun t ht => curve_sum_dev_eq_zero x f ht
  obtain ⟨mu, hmu_def⟩ : ∃ m, uniformAvg f = m := ⟨_, rfl⟩
  rw [hmu_def] at hmu hzero hmean ⊢
  have hS : ∀ p : (Fin b → F) × (Fin b → F), curveAvg x f p - mu =
      (∑ t : F, (f (curveY x p.fst p.snd t) - mu)) / (Fintype.card F : ℝ) := by
    intro p
    rw [curveAvg, uniformAvg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hqne]
  have hcov : ∀ t t' : F, ∑ p : (Fin b → F) × (Fin b → F),
      (f (curveY x p.fst p.snd t) - mu) * (f (curveY x p.fst p.snd t') - mu) ≤
        if t = t' then (Fintype.card ((Fin b → F) × (Fin b → F)) : ℝ) else 0 := by
    intro t t'
    split_ifs with htt
    · rw [← htt]
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun p _ => ?_).trans_eq (by simp)
      have h0 := hf0 (curveY x p.fst p.snd t)
      have h1 := hf1 (curveY x p.fst p.snd t)
      change (f (curveY x p.fst p.snd t) - mu) * (f (curveY x p.fst p.snd t) - mu) ≤ 1
      nlinarith [mul_nonneg h0 hmu.1, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hmu.2),
        mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg hmu.1 (sub_nonneg.2 hmu.2)]
    · refine le_of_eq ?_
      by_cases ht0 : t = 0
      · have ht' : t' ≠ 0 := fun h => htt (ht0.trans h.symm)
        rw [ht0]
        simp only [curveY_zero]
        rw [← Finset.mul_sum, hmean t' ht', mul_zero]
      · by_cases ht'0 : t' = 0
        · rw [ht'0]
          simp only [curveY_zero]
          rw [← Finset.sum_mul, hmean t ht0, zero_mul]
        · have hbij := (quadratic_curve_pairwise_indep x).2 t t' ht0 ht'0 htt
          have hprod_eq : ∑ p : (Fin b → F) × (Fin b → F),
              (f (curveY x p.fst p.snd t) - mu) * (f (curveY x p.fst p.snd t') - mu) =
              ∑ q : (Fin b → F) × (Fin b → F), (f q.fst - mu) * (f q.snd - mu) :=
            Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
          rw [hprod_eq, Fintype.sum_prod_type]
          simp only [← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero]
  have hexpand : ∑ p : (Fin b → F) × (Fin b → F),
      (∑ t : F, (f (curveY x p.fst p.snd t) - mu)) ^ 2 =
      ∑ t : F, ∑ t' : F, ∑ p : (Fin b → F) × (Fin b → F),
        (f (curveY x p.fst p.snd t) - mu) * (f (curveY x p.fst p.snd t') - mu) := by
    calc
      ∑ p : (Fin b → F) × (Fin b → F), (∑ t : F, (f (curveY x p.fst p.snd t) - mu)) ^ 2
          = ∑ p : (Fin b → F) × (Fin b → F), ∑ t : F, ∑ t' : F,
            (f (curveY x p.fst p.snd t) - mu) * (f (curveY x p.fst p.snd t') - mu) :=
          Finset.sum_congr rfl fun p _ => by rw [sq, Finset.sum_mul_sum]
      _ = ∑ t : F, ∑ p : (Fin b → F) × (Fin b → F), ∑ t' : F,
            (f (curveY x p.fst p.snd t) - mu) * (f (curveY x p.fst p.snd t') - mu) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun t _ => Finset.sum_comm
  have hkey : ∑ p : (Fin b → F) × (Fin b → F),
      (∑ t : F, (f (curveY x p.fst p.snd t) - mu)) ^ 2 ≤
      (Fintype.card F : ℝ) * (Fintype.card ((Fin b → F) × (Fin b → F)) : ℝ) := by
    rw [hexpand]
    calc
      ∑ t : F, ∑ t' : F, ∑ p : (Fin b → F) × (Fin b → F),
          (f (curveY x p.fst p.snd t) - mu) * (f (curveY x p.fst p.snd t') - mu)
          ≤ ∑ t : F, ∑ t' : F,
            (if t = t' then (Fintype.card ((Fin b → F) × (Fin b → F)) : ℝ) else 0) :=
            Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => hcov t t'
      _ = (Fintype.card F : ℝ) * (Fintype.card ((Fin b → F) × (Fin b → F)) : ℝ) := by
            simp [Finset.sum_ite_eq]
  simp_rw [hS]
  rw [uniformAvg, div_le_iff₀ hNpos]
  calc
    ∑ p : (Fin b → F) × (Fin b → F),
        ((∑ t : F, (f (curveY x p.fst p.snd t) - mu)) / (Fintype.card F : ℝ)) ^ 2
        = (∑ p : (Fin b → F) × (Fin b → F),
            (∑ t : F, (f (curveY x p.fst p.snd t) - mu)) ^ 2) / (Fintype.card F : ℝ) ^ 2 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun p _ => div_pow _ _ _
    _ ≤ ((Fintype.card F : ℝ) * (Fintype.card ((Fin b → F) × (Fin b → F)) : ℝ)) /
          (Fintype.card F : ℝ) ^ 2 := div_le_div_of_nonneg_right hkey (sq_nonneg _)
    _ = 1 / (Fintype.card F : ℝ) * (Fintype.card ((Fin b → F) × (Fin b → F)) : ℝ) := by
          rw [sq, mul_div_mul_left _ _ hqne, div_eq_inv_mul, one_div]

private lemma curve_avg_bias {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (x : Fin b → F) (f : (Fin b → F) → ℝ) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) :
    |uniformAvg (curveAvg x f) - uniformAvg f| ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hqne : (Fintype.card F : ℝ) ≠ 0 := hqpos.ne'
  have hNpos : (0 : ℝ) < Fintype.card ((Fin b → F) × (Fin b → F)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hmu := uniformAvg_mem_unit hf0 hf1
  have hmean : ∀ t : F, t ≠ 0 → ∑ p : (Fin b → F) × (Fin b → F),
      (f (curveY x p.fst p.snd t) - uniformAvg f) = 0 :=
    fun t ht => curve_sum_dev_eq_zero x f ht
  obtain ⟨mu, hmu_def⟩ : ∃ m, uniformAvg f = m := ⟨_, rfl⟩
  rw [hmu_def] at hmu hmean ⊢
  have hS : ∀ p : (Fin b → F) × (Fin b → F), curveAvg x f p - mu =
      (∑ t : F, (f (curveY x p.fst p.snd t) - mu)) / (Fintype.card F : ℝ) := by
    intro p
    rw [curveAvg, uniformAvg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hqne]
  have heq : uniformAvg (curveAvg x f) - mu = (f x - mu) / (Fintype.card F : ℝ) := by
    have h1 : uniformAvg (curveAvg x f) - mu =
        (∑ p : (Fin b → F) × (Fin b → F), (curveAvg x f p - mu)) /
          (Fintype.card ((Fin b → F) × (Fin b → F)) : ℝ) := by
      rw [uniformAvg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ hNpos.ne']
    rw [h1]
    simp_rw [hS]
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_eq_single (0 : F)]
    · simp only [curveY_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_div_assoc, mul_div_cancel_left₀ _ hNpos.ne']
    · intro t _ ht
      exact hmean t ht
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heq, abs_div, abs_of_pos hqpos]
  refine div_le_div_of_nonneg_right ?_ hqpos.le
  rw [abs_le]
  constructor <;> linarith [hf0 x, hf1 x, hmu.1, hmu.2]

private lemma curve_avg_var {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (x : Fin b → F) (f : (Fin b → F) → ℝ) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) :
    uniformAvg (fun p : (Fin b → F) × (Fin b → F) =>
      (curveAvg x f p - uniformAvg (curveAvg x f)) ^ 2) ≤ 1 / (Fintype.card F : ℝ) :=
  (uniformAvg_sq_dev_le (curveAvg x f) (uniformAvg f)).trans (curve_sq_dev_le x f hf0 hf1)

/-- Deviation event `r ≤ |curveAvg x f p - E[curveAvg x f]|`. -/
private def curveDev {F : Type*} [Field F] [Fintype F] {b : ℕ} (x : Fin b → F)
    (f : (Fin b → F) → ℝ) (r : ℝ) (p : (Fin b → F) × (Fin b → F)) : Prop :=
  r ≤ |curveAvg x f p - uniformAvg (curveAvg x f)|

private lemma curve_chebyshev {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (x : Fin b → F) (f : (Fin b → F) → ℝ) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    uniformProb (curveDev x f r) ≤ 1 / (Fintype.card F : ℝ) / r ^ 2 := by
  have hc : 0 < r ^ 2 := by positivity
  refine (uniformProb_markov (P := curveDev x f r) hc
    (fun p => sq_nonneg (curveAvg x f p - uniformAvg (curveAvg x f)))
    (fun p hp => (pow_le_pow_left₀ hr.le hp 2).trans_eq (sq_abs _))).trans ?_
  exact div_le_div_of_nonneg_right (curve_avg_var x f hf0 hf1) hc.le

private lemma curveV2_curveY {F : Type*} [Field F] {b : ℕ} (x V₁ V₂ : Fin b → F) {A : F}
    (hA : A ≠ 0) : curveV2 x (curveY x V₁ V₂ A) V₁ A = V₂ := by
  ext i
  simp only [curveV2, curveY]
  field_simp [hA]
  ring

private noncomputable def allDegPolys (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (b : ℕ) : Finset (Polynomial F) :=
  (Finset.univ : Finset (Fin (2 * b + 1) → F)).image
    (fun coeffs => ∑ i : Fin (2 * b + 1), Polynomial.C (coeffs i) * Polynomial.X ^ i.val)

private lemma mem_allDegPolys {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : ℕ} {G : Polynomial F} (hG : G.natDegree ≤ 2 * b) : G ∈ allDegPolys F b := by
  rw [allDegPolys, Finset.mem_image]
  refine ⟨fun i => G.coeff i.val, Finset.mem_univ _, ?_⟩
  ext n
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < 2 * b + 1
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro i _ hi
      have hne : n ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hgt : G.natDegree < n := lt_of_le_of_lt hG (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : n ≠ i.val := by omega
    simp [hne]

open Classical in
private noncomputable def johnsonList {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : ℕ} (lam : F →+ ZMod 2) (P : MvPolynomial (Fin b) F)
    (U : (Fin b → F) → F → Bool) (x : Fin b → F) (delta : ℝ)
    (p : (Fin b → F) × (Fin b → F)) : Finset (Polynomial F) :=
  (allDegPolys F b).filter (fun G =>
    G.natDegree ≤ 2 * b ∧
    G.eval 0 ≠ MvPolynomial.eval x P ∧
    delta / 4 ≤ uniformAvg (fun t : F => corrScore lam U (curveY x p.fst p.snd t) (G.eval t)))

private lemma mem_johnsonList {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : ℕ} {lam : F →+ ZMod 2} {P : MvPolynomial (Fin b) F}
    {U : (Fin b → F) → F → Bool} {x : Fin b → F} {delta : ℝ}
    {p : (Fin b → F) × (Fin b → F)} {G : Polynomial F} :
    G ∈ johnsonList lam P U x delta p ↔
      G.natDegree ≤ 2 * b ∧
      G.eval 0 ≠ MvPolynomial.eval x P ∧
      delta / 4 ≤ uniformAvg (fun t : F =>
        corrScore lam U (curveY x p.fst p.snd t) (G.eval t)) := by
  classical
  simp only [johnsonList, Finset.mem_filter]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨mem_allDegPolys h.1, h⟩

private lemma card_subtype_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (Fintype.card {a : F // a ≠ 0} : ℝ) = (Fintype.card F : ℝ) - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one]

private lemma prob_eval_eq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {G H : Polynomial F} (hne : G ≠ H) (hG : G.natDegree ≤ n) (hH : H.natDegree ≤ n) :
    uniformProb (fun A : {a : F // a ≠ 0} => G.eval A.val = H.eval A.val) ≤
      (n : ℝ) / (Fintype.card {a : F // a ≠ 0} : ℝ) := by
  have hsub : G - H ≠ 0 := sub_ne_zero.mpr hne
  refine (uniformProb_le_card_div (fun A : {a : F // a ≠ 0} => G.eval A.val = H.eval A.val)
    (s := Finset.univ.filter (fun A : {a : F // a ≠ 0} => G.eval A.val = H.eval A.val))
    (fun A hA => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hmap : (Finset.univ.filter (fun A : {a : F // a ≠ 0} =>
      G.eval A.val = H.eval A.val)).map (Function.Embedding.subtype _) ⊆
      (G - H).roots.toFinset := by
    intro a ha
    rw [Finset.mem_map] at ha
    obtain ⟨A, hA, rfl⟩ := ha
    have hA' := (Finset.mem_filter.mp hA).2
    simp only [Function.Embedding.coe_subtype, Multiset.mem_toFinset, Polynomial.mem_roots hsub,
      Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    exact hA'
  have h1 : (Finset.univ.filter (fun A : {a : F // a ≠ 0} =>
      G.eval A.val = H.eval A.val)).card ≤ n := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    exact (Finset.card_le_card hmap).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le hG hH))))
  exact_mod_cast h1

/-- Soundness collision event for anchor `A`: some Johnson-list polynomial agrees with
`P(Y(T))` at `A`. -/
private def T6E3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {b : ℕ}
    (lam : F →+ ZMod 2) (P : MvPolynomial (Fin b) F) (U : (Fin b → F) → F → Bool)
    (x : Fin b → F) (delta : ℝ) (A : F) (p : (Fin b → F) × (Fin b → F)) : Prop :=
  ∃ G ∈ johnsonList lam P U x delta p, G.eval A = (curveMvPoly P x p.fst p.snd).eval A

private lemma t6_soundness_pointwise_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : ℕ} (hF : 2 ≤ Fintype.card F) (lam : F →+ ZMod 2) (hlam : lam ≠ 0)
    (P : MvPolynomial (Fin b) F) (hP : P.totalDegree ≤ b)
    (U : (Fin b → F) → F → Bool) (x : Fin b → F) {delta : ℝ} (hdelta : 0 < delta)
    (hq2 : 2 * (b : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ 2 / 32)
    (p : (Fin b → F) × (Fin b → F)) :
    uniformProb (fun A : {a : F // a ≠ 0} => T6E3 lam P U x delta A.val p) ≤
      (32 * delta⁻¹ ^ 2 * (2 * (b : ℝ))) / ((Fintype.card F : ℝ) - 1) := by
  have hq2_real : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hF
  have hA_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hG₀ : (curveMvPoly P x p.fst p.snd).natDegree ≤ 2 * b :=
    (curveMvPoly_natDegree P x p.fst p.snd).trans (Nat.mul_le_mul_left 2 hP)
  have hL : ((johnsonList lam P U x delta p).card : ℝ) ≤ 32 * delta⁻¹ ^ 2 := by
    refine johnson_list_bound b hdelta hq2
      (fun t v => corrScore lam U (curveY x p.fst p.snd t) v)
      (fun t v => corrScore_nonneg lam U _ _)
      (fun t => plancherel_identity lam hlam U _) (johnsonList lam P U x delta p) ?_ ?_
    · intro G hG
      exact (mem_johnsonList.mp hG).1
    · intro G hG
      exact (mem_johnsonList.mp hG).2.2
  have hterm : ∀ G ∈ johnsonList lam P U x delta p,
      uniformProb (fun A : {a : F // a ≠ 0} =>
        G.eval A.val = (curveMvPoly P x p.fst p.snd).eval A.val) ≤
        ((2 * b : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := by
    intro G hG
    have hmem := mem_johnsonList.mp hG
    have hne : G ≠ curveMvPoly P x p.fst p.snd := by
      intro h
      apply hmem.2.1
      rw [h, curveMvPoly_eval, curveY_zero]
    rw [← card_subtype_ne_zero]
    exact prob_eval_eq_le hne hmem.1 hG₀
  refine (uniformProb_finset_biUnion_le (johnsonList lam P U x delta p)
    (fun G (A : {a : F // a ≠ 0}) =>
      G.eval A.val = (curveMvPoly P x p.fst p.snd).eval A.val)).trans ?_
  calc
    ∑ G ∈ johnsonList lam P U x delta p, uniformProb (fun A : {a : F // a ≠ 0} =>
        G.eval A.val = (curveMvPoly P x p.fst p.snd).eval A.val)
        ≤ ∑ _G ∈ johnsonList lam P U x delta p,
            ((2 * b : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := Finset.sum_le_sum hterm
    _ = ((johnsonList lam P U x delta p).card : ℝ) *
          (((2 * b : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (32 * delta⁻¹ ^ 2) * (((2 * b : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hL (div_nonneg (Nat.cast_nonneg _) hA_pos.le)
    _ = (32 * delta⁻¹ ^ 2 * (2 * (b : ℝ))) / ((Fintype.card F : ℝ) - 1) := by
        push_cast
        ring

/-- The bad event of `(T6)` for anchor `A`, curve point `Z`, and direction `V₁`. -/
private def T6Bad {F : Type*} [Field F] [Fintype F] {b : ℕ} (lam : F →+ ZMod 2)
    (P : MvPolynomial (Fin b) F) (U : (Fin b → F) → F → Bool) (x : Fin b → F)
    (muHat rho delta : ℝ) (A : F) (Z V₁ : Fin b → F) : Prop :=
  ¬ (∃ G tildeU, PassesT5 lam P U x Z V₁ A muHat rho delta (MvPolynomial.eval x P) G tildeU) ∨
  (∃ v G tildeU, v ≠ MvPolynomial.eval x P ∧
    PassesT5 lam P U x Z V₁ A muHat rho delta v G tildeU)

private lemma t6_reparam {F : Type*} [Field F] [Fintype F] {b : ℕ} (x : Fin b → F) {A : F}
    (hA : A ≠ 0) (Q : (Fin b → F) → (Fin b → F) → Prop) :
    uniformProb (fun zv : (Fin b → F) × (Fin b → F) => Q zv.fst zv.snd) =
      uniformProb (fun p : (Fin b → F) × (Fin b → F) => Q (curveY x p.fst p.snd A) p.fst) := by
  have hbij : Function.Bijective (fun p : (Fin b → F) × (Fin b → F) =>
      ((curveY x p.fst p.snd A, p.fst) : (Fin b → F) × (Fin b → F))) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun zv => (zv.snd, curveV2 x zv.fst zv.snd A), ?_, ?_⟩
    · intro p
      simp [curveV2_curveY x p.fst p.snd hA]
    · intro zv
      simp [curveY_curveV2 x zv.fst zv.snd hA]
  exact (uniformProb_bijective hbij (fun zv => Q zv.fst zv.snd)).symm

private lemma t6_good_of_events {F : Type*} [Field F] [Fintype F] [DecidableEq F] {b : ℕ}
    (lam : F →+ ZMod 2) (P : MvPolynomial (Fin b) F) (hP : P.totalDegree ≤ b)
    (U : (Fin b → F) → F → Bool) (x : Fin b → F) {delta muHat : ℝ} (hdelta : 0 < delta)
    (hmu1 : uniformAvg (fun p : (Fin b → F) × F => if U p.fst p.snd then (1 : ℝ) else 0) -
        delta / 128 ≤ muHat)
    (hmu2 : muHat ≤ uniformAvg (fun p : (Fin b → F) × F => if U p.fst p.snd then (1 : ℝ) else 0))
    {A : F} (hA : A ≠ 0) (p : (Fin b → F) × (Fin b → F))
    (h1 : |curveAvg x (densFn U) p - uniformAvg (densFn U)| < delta / 128)
    (h2 : delta / 2 ≤ curveAvg x (scoreFn lam U P) p)
    (h3 : ¬ T6E3 lam P U x delta A p) :
    ¬ T6Bad lam P U x muHat (delta / 128) delta A (curveY x p.fst p.snd A) p.fst := by
  have hmu_eq : uniformAvg (densFn U) =
      uniformAvg (fun q : (Fin b → F) × F => if U q.fst q.snd then (1 : ℝ) else 0) :=
    (uniformAvg_prod (fun y u => if U y u then (1 : ℝ) else 0)).symm
  have hdens_eq : curveAvg x (densFn U) p =
      curveDensity (fun t u => U (curveY x p.fst p.snd t) u) :=
    (uniformAvg_prod (fun t u => if U (curveY x p.fst p.snd t) u then (1 : ℝ) else 0)).symm
  have hscore_eq : curveAvg x (scoreFn lam U P) p =
      curveScore lam (fun t u => U (curveY x p.fst p.snd t) u) (curveMvPoly P x p.fst p.snd) := by
    simp only [curveAvg, scoreFn, curveScore, corrScore, curveMvPoly_eval]
  have h1' := abs_lt.mp h1
  intro hbad
  rcases hbad with hnc | ⟨v, G, tildeU, hvne, hpass⟩
  · apply hnc
    refine ⟨curveMvPoly P x p.fst p.snd, fun t u => U (curveY x p.fst p.snd t) u,
      (curveMvPoly_natDegree P x p.fst p.snd).trans (Nat.mul_le_mul_left 2 hP), ?_,
      curveMvPoly_eval P x p.fst p.snd A, ?_, ?_, ?_⟩
    · rw [curveMvPoly_eval, curveY_zero]
    · intro t u htu
      rw [curveV2_curveY x p.fst p.snd hA]
      exact htu
    · rw [← hdens_eq]
      linarith [h1'.1]
    · rw [← hscore_eq]
      linarith
  · rcases hpass with ⟨hdegG, hv0, hvA, hsub, hdens, hscore⟩
    have hsub' : ∀ t u : F, tildeU t u = true → U (curveY x p.fst p.snd t) u = true := by
      intro t u htu
      have h := hsub t u htu
      rwa [curveV2_curveY x p.fst p.snd hA] at h
    have htrue : uniformAvg (fun q : F × F =>
        if U (curveY x p.fst p.snd q.fst) q.snd then (1 : ℝ) else 0) ≤
        uniformAvg (densFn U) + delta / 128 := by
      have hc : curveDensity (fun t u => U (curveY x p.fst p.snd t) u) ≤
          uniformAvg (densFn U) + delta / 128 := by
        rw [← hdens_eq]
        linarith [h1'.2]
      exact hc
    have hdens' : curveDensity tildeU ≥ uniformAvg (densFn U) - 2 * (delta / 128) := by
      linarith
    have hshift := adversarial_omission_score_shift lam
      (fun t u => U (curveY x p.fst p.snd t) u) tildeU G hsub' htrue hdens'
    have hle : curveScore lam tildeU G -
        uniformAvg (fun t : F => corrScore lam U (curveY x p.fst p.snd t) (G.eval t)) ≤
        6 * (delta / 128) := (abs_le.mp hshift).2
    have hscore4 : delta / 4 ≤
        uniformAvg (fun t : F => corrScore lam U (curveY x p.fst p.snd t) (G.eval t)) := by
      have hs : curveScore lam tildeU G ≥ delta / 2 := hscore
      linarith
    apply h3
    refine ⟨G, mem_johnsonList.mpr ⟨hdegG, ?_, hscore4⟩, ?_⟩
    · rw [hv0]
      exact hvne
    · rw [hvA, curveMvPoly_eval]

private lemma t6_bad_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {b : ℕ}
    (lam : F →+ ZMod 2) (P : MvPolynomial (Fin b) F) (hP : P.totalDegree ≤ b)
    (U : (Fin b → F) → F → Bool) (x : Fin b → F) {delta muHat : ℝ} (hdelta : 0 < delta)
    (hq1a : 1 / (Fintype.card F : ℝ) ≤ delta / 128 / 2)
    (hmu1 : uniformAvg (fun p : (Fin b → F) × F => if U p.fst p.snd then (1 : ℝ) else 0) -
        delta / 128 ≤ muHat)
    (hmu2 : muHat ≤ uniformAvg (fun p : (Fin b → F) × F => if U p.fst p.snd then (1 : ℝ) else 0))
    (hT4 : delta ≤ uniformAvg (scoreFn lam U P)) (A : {a : F // a ≠ 0}) :
    uniformProb (fun zv : (Fin b → F) × (Fin b → F) =>
      T6Bad lam P U x muHat (delta / 128) delta A.val zv.fst zv.snd) ≤
      (uniformProb (curveDev x (densFn U) (delta / 128 / 2)) +
        uniformProb (curveDev x (scoreFn lam U P) (delta / 8))) +
        uniformProb (T6E3 lam P U x delta A.val) := by
  have hbias_d := curve_avg_bias x (densFn U) (densFn_nonneg U) (densFn_le_one U)
  have hbias_g := curve_avg_bias x (scoreFn lam U P) (scoreFn_nonneg lam U P)
    (scoreFn_le_one lam U P)
  refine (t6_reparam x A.prop
    (fun Z V₁ => T6Bad lam P U x muHat (delta / 128) delta A.val Z V₁)).trans_le ?_
  refine (uniformProb_mono (Q := fun p : (Fin b → F) × (Fin b → F) =>
    (curveDev x (densFn U) (delta / 128 / 2) p ∨ curveDev x (scoreFn lam U P) (delta / 8) p) ∨
      T6E3 lam P U x delta A.val p) fun p hp => ?_).trans ?_
  · by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcon
    have hn1' : |curveAvg x (densFn U) p - uniformAvg (curveAvg x (densFn U))| <
        delta / 128 / 2 := not_le.mp hn1
    have hn2' : |curveAvg x (scoreFn lam U P) p - uniformAvg (curveAvg x (scoreFn lam U P))| <
        delta / 8 := not_le.mp hn2
    refine t6_good_of_events lam P hP U x hdelta hmu1 hmu2 A.prop p ?_ ?_ hn3 hp
    · have hb := abs_le.mp hbias_d
      have hn := abs_lt.mp hn1'
      rw [abs_lt]
      constructor <;> linarith
    · have hb := abs_le.mp hbias_g
      have hn := abs_lt.mp hn2'
      linarith
  · have h1 : uniformProb (fun p : (Fin b → F) × (Fin b → F) =>
          (curveDev x (densFn U) (delta / 128 / 2) p ∨
            curveDev x (scoreFn lam U P) (delta / 8) p) ∨ T6E3 lam P U x delta A.val p) ≤
        uniformProb (fun p : (Fin b → F) × (Fin b → F) =>
          curveDev x (densFn U) (delta / 128 / 2) p ∨
            curveDev x (scoreFn lam U P) (delta / 8) p) +
        uniformProb (T6E3 lam P U x delta A.val) := uniformProb_or_le _ _
    have h2 : uniformProb (fun p : (Fin b → F) × (Fin b → F) =>
          curveDev x (densFn U) (delta / 128 / 2) p ∨
            curveDev x (scoreFn lam U P) (delta / 8) p) ≤
        uniformProb (curveDev x (densFn U) (delta / 128 / 2)) +
          uniformProb (curveDev x (scoreFn lam U P) (delta / 8)) := uniformProb_or_le _ _
    linarith

end T6Helpers

/-- Single-trial completeness and soundness error bound `(T6)`. -/
theorem single_trial_completeness_and_soundness_T6 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : ℕ} (hF : 2 ≤ Fintype.card F)
    (lam : F →+ ZMod 2) (hlam : lam ≠ 0)
    (P : MvPolynomial (Fin b) F) (hP : P.totalDegree ≤ b)
    (U : (Fin b → F) → F → Bool) (x : Fin b → F)
    {delta muHat : ℝ} (hdelta : 0 < delta)
    (hq1 : (1 : ℝ) / (Fintype.card F : ℝ) ≤ min ((delta / 128) / 2) (delta / 8))
    (hq2 : 2 * (b : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ 2 / 32)
    (hmu1 : uniformAvg (fun p : (Fin b → F) × F => if U p.fst p.snd then (1 : ℝ) else 0) -
        delta / 128 ≤ muHat)
    (hmu2 : muHat ≤ uniformAvg (fun p : (Fin b → F) × F => if U p.fst p.snd then (1 : ℝ) else 0))
    (hT4 : delta ≤ uniformAvg (fun y : Fin b → F => corrScore lam U y (MvPolynomial.eval y P))) :
    let rho : ℝ := delta / 128
    uniformProb (fun tr : {a : F // a ≠ 0} × (Fin b → F) × (Fin b → F) =>
      ¬ (∃ G tildeU, PassesT5 lam P U x tr.snd.fst tr.snd.snd tr.fst.val muHat rho delta
          (MvPolynomial.eval x P) G tildeU) ∨
      (∃ v G tildeU, v ≠ MvPolynomial.eval x P ∧
          PassesT5 lam P U x tr.snd.fst tr.snd.snd tr.fst.val muHat rho delta v G tildeU)) ≤
      4 / ((Fintype.card F : ℝ) * rho ^ 2) +
        64 / ((Fintype.card F : ℝ) * delta ^ 2) +
        (32 * delta⁻¹ ^ 2 * (2 * (b : ℝ))) / ((Fintype.card F : ℝ) - 1) := by
  change uniformProb (fun tr : {a : F // a ≠ 0} × (Fin b → F) × (Fin b → F) =>
      T6Bad lam P U x muHat (delta / 128) delta tr.fst.val tr.snd.fst tr.snd.snd) ≤
    4 / ((Fintype.card F : ℝ) * (delta / 128) ^ 2) + 64 / ((Fintype.card F : ℝ) * delta ^ 2) +
      (32 * delta⁻¹ ^ 2 * (2 * (b : ℝ))) / ((Fintype.card F : ℝ) - 1)
  have hE₁ := (curve_chebyshev x (densFn U) (densFn_nonneg U) (densFn_le_one U)
    (r := delta / 128 / 2) (by positivity)).trans_eq
    (show 1 / (Fintype.card F : ℝ) / (delta / 128 / 2) ^ 2 =
      4 / ((Fintype.card F : ℝ) * (delta / 128) ^ 2) by ring)
  have hE₂ := (curve_chebyshev x (scoreFn lam U P) (scoreFn_nonneg lam U P)
    (scoreFn_le_one lam U P) (r := delta / 8) (by positivity)).trans_eq
    (show 1 / (Fintype.card F : ℝ) / (delta / 8) ^ 2 =
      64 / ((Fintype.card F : ℝ) * delta ^ 2) by ring)
  have hE₃ : uniformAvg (fun A : {a : F // a ≠ 0} =>
      uniformProb (T6E3 lam P U x delta A.val)) ≤
      (32 * delta⁻¹ ^ 2 * (2 * (b : ℝ))) / ((Fintype.card F : ℝ) - 1) := by
    refine (uniformAvg_prob_comm (fun (A : {a : F // a ≠ 0}) p =>
      T6E3 lam P U x delta A.val p)).trans_le ?_
    refine (uniformAvg_le_uniformAvg fun p =>
      t6_soundness_pointwise_bound hF lam hlam P hP U x hdelta hq2 p).trans_eq ?_
    exact uniformAvg_const _
  have hA := t6_bad_le lam P hP U x hdelta (hq1.trans (min_le_left _ _)) hmu1 hmu2 hT4
  have hne : Nonempty {a : F // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  refine (uniformProb_prod (fun (A : {a : F // a ≠ 0}) (zv : (Fin b → F) × (Fin b → F)) =>
    T6Bad lam P U x muHat (delta / 128) delta A.val zv.fst zv.snd)).trans_le ?_
  refine (uniformAvg_le_uniformAvg hA).trans ?_
  refine (@uniformAvg_const_add _ _ hne _ _).trans_le ?_
  exact add_le_add (add_le_add hE₁ hE₂) hE₃

/-- Simultaneous strict-majority amplification across `R` requests from `1/64` single-trial
error. -/
theorem simultaneous_majority_trials {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {R T : ℕ} (hT : 1 ≤ T) (Bad : Fin R → Ω → Prop)
    (hbad : ∀ r : Fin R, uniformProb (Bad r) ≤ (1 : ℝ) / 64)
    (hunion : (R : ℝ) * ((2 : ℝ)⁻¹) ^ (2 * T) < 1) :
    ∃ trials : Fin T → Ω, ∀ r : Fin R,
      2 * (letI := Classical.propDecidable
        (Finset.univ.filter (fun t => Bad r (trials t))).card) < T := by
  by_contra hnone
  push Not at hnone
  have hcover : (1 : ℝ) ≤ ∑ r : Fin R,
      uniformProb (fun trials : Fin T → Ω =>
        letI := Classical.propDecidable
        T ≤ 2 * (Finset.univ.filter (fun t => Bad r (trials t))).card) := by
    have h1 : uniformProb (fun _ : Fin T → Ω => True) = 1 := by
      rw [uniformProb_eq_avg]
      simp [uniformAvg]
    rw [← h1]
    refine (uniformProb_mono (Q := fun trials : Fin T → Ω => ∃ r ∈ (Finset.univ : Finset (Fin R)),
        letI := Classical.propDecidable
        T ≤ 2 * (Finset.univ.filter (fun t => Bad r (trials t))).card) fun trials _ => ?_).trans
      (uniformProb_finset_biUnion_le Finset.univ _)
    obtain ⟨r, hr⟩ := hnone trials
    exact ⟨r, Finset.mem_univ r, hr⟩
  have hsingle_r : ∀ r : Fin R,
      uniformProb (fun trials : Fin T → Ω =>
        letI := Classical.propDecidable
        T ≤ 2 * (Finset.univ.filter (fun t => Bad r (trials t))).card) ≤
      ((2 : ℝ)⁻¹) ^ (2 * T) := by
    intro r
    let majSets : Finset (Finset (Fin T)) :=
      Finset.univ.filter (fun S : Finset (Fin T) => T ≤ 2 * S.card)
    have hsub_r : uniformProb (fun trials : Fin T → Ω =>
          letI := Classical.propDecidable
          T ≤ 2 * (Finset.univ.filter (fun t => Bad r (trials t))).card) ≤
        ∑ S ∈ majSets, uniformProb (fun trials : Fin T → Ω => ∀ t ∈ S, Bad r (trials t)) := by
      classical
      refine (uniformProb_mono
        (Q := fun trials : Fin T → Ω => ∃ S ∈ majSets, ∀ t ∈ S, Bad r (trials t))
        fun trials htr => ?_).trans (uniformProb_finset_biUnion_le majSets _)
      refine ⟨@Finset.filter (Fin T) (fun t => Bad r (trials t))
        (fun _ => Classical.propDecidable _) Finset.univ, ?_, fun t ht => ?_⟩
      · simp only [majSets, Finset.mem_filter, Finset.mem_univ, true_and]
        exact htr
      · exact (Finset.mem_filter.mp ht).2
    have hterm : ∀ S ∈ majSets,
        uniformProb (fun trials : Fin T → Ω => ∀ t ∈ S, Bad r (trials t)) ≤
          ((1 : ℝ) / 8) ^ T := by
      intro S hS
      simp only [majSets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [uniformProb_pi_forall S (Bad r)]
      have hp0 : 0 ≤ uniformProb (Bad r) := uniformProb_nonneg (Bad r)
      calc
        (uniformProb (Bad r)) ^ S.card
            ≤ ((1 : ℝ) / 64) ^ S.card := pow_le_pow_left₀ hp0 (hbad r) S.card
        _ = ((1 : ℝ) / 8) ^ (2 * S.card) := by
            rw [pow_mul]
            norm_num
        _ ≤ ((1 : ℝ) / 8) ^ T :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hS
    refine hsub_r.trans ?_
    calc
      ∑ S ∈ majSets, uniformProb (fun trials : Fin T → Ω => ∀ t ∈ S, Bad r (trials t))
          ≤ ∑ _S ∈ majSets, ((1 : ℝ) / 8) ^ T := Finset.sum_le_sum hterm
      _ = (majSets.card : ℝ) * ((1 : ℝ) / 8) ^ T := by simp
      _ ≤ ((2 : ℝ) ^ T) * ((1 : ℝ) / 8) ^ T := by
          gcongr
          have hcard : majSets.card ≤ 2 ^ T := by
            have hemp : (∅ : Finset (Fin T)) ∉ majSets := by
              simp only [majSets, Finset.mem_filter, Finset.mem_univ, Finset.card_empty,
                mul_zero, true_and]
              omega
            calc
              majSets.card ≤ (Finset.univ.erase (∅ : Finset (Fin T))).card :=
                Finset.card_le_card fun S hS =>
                  Finset.mem_erase.mpr ⟨fun h => hemp (h ▸ hS), Finset.mem_univ S⟩
              _ ≤ (Finset.univ : Finset (Finset (Fin T))).card := Finset.card_le_univ _
              _ = 2 ^ T := by simp [Fintype.card_fin]
          exact_mod_cast hcard
      _ = ((2 : ℝ)⁻¹) ^ (2 * T) := by
          rw [← mul_pow, pow_mul]
          norm_num
  have hbad_sum : (∑ r : Fin R,
      uniformProb (fun trials : Fin T → Ω =>
        letI := Classical.propDecidable
        T ≤ 2 * (Finset.univ.filter (fun t => Bad r (trials t))).card)) ≤
      (R : ℝ) * ((2 : ℝ)⁻¹) ^ (2 * T) := by
    calc
      ∑ r : Fin R, uniformProb (fun trials : Fin T → Ω =>
          letI := Classical.propDecidable
          T ≤ 2 * (Finset.univ.filter (fun t => Bad r (trials t))).card)
          ≤ ∑ _r : Fin R, ((2 : ℝ)⁻¹) ^ (2 * T) := Finset.sum_le_sum fun r _ => hsingle_r r
      _ = (R : ℝ) * ((2 : ℝ)⁻¹) ^ (2 * T) := by simp
  linarith

end ModelTransfer
