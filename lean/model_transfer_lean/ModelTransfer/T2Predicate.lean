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
public import Mathlib.Algebra.Polynomial.FieldDivision
import ModelTransfer.Prob
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp

/-!
# T2: Pairwise Hash Variance, Polynomial Address Coupling, and Hybrid Extraction

Formalizes the six `T2` theorems specified in `Challenge.lean`:
* `hash_marginal_and_pairwise_prob`
* `back_substitution_tail_inj`
* `hash_variance_and_chebyshev`
* `block_refresh_bound_T3`
* `poly_address_coupling_overlap`
* `hybrid_existential_correlation_T2`
-/

@[expose] public section

namespace ModelTransfer

/-! ### Auxiliary lemmas -/

private lemma zmod2_add_one_eq_iff (x y : ZMod 2) : x + 1 = y ↔ x ≠ y := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> simp [h10, h11]

private lemma zmod2ToField_sub_ne_zero {F : Type*} [Field F] {a b : ZMod 2} (hab : a ≠ b) :
    (zmod2ToField a : F) - zmod2ToField b ≠ 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
  · exact absurd rfl hab
  · simp [zmod2ToField, h10]
  · simp [zmod2ToField, h10]
  · exact absurd rfl hab

private lemma uniformAvg_prod' {α β : Type*} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    uniformAvg g = uniformAvg (fun a : α => uniformAvg (fun b : β => g (a, b))) :=
  uniformAvg_prod (fun a b => g (a, b))

/-! ### T2 Theorems -/

/-- Single hash marginal probability `1/2` and pairwise collision bound `≤ 1/4 + D / (4|F|)`. -/
theorem hash_marginal_and_pairwise_prob {F : Type*} [Field F] [Fintype F]
    {D : ℕ} (lam : F →+ ZMod 2) (hlam : lam ≠ 0) (j : Fin D) (p : Fin D → ZMod 2) :
    (∀ γ β : F, uniformProb (fun e : ZMod 2 => HashPass lam j γ β e p) = 1 / 2) ∧
    (∀ p' : Fin D → ZMod 2,
      (p j ≠ p' j ∨ ∃ r : Fin D, j.val < r.val ∧ p r ≠ p' r) →
      uniformProb (fun h : F × F × ZMod 2 =>
        HashPass lam j h.fst h.snd.fst h.snd.snd p ∧
        HashPass lam j h.fst h.snd.fst h.snd.snd p') ≤
        1 / 4 + (D : ℝ) / (4 * (Fintype.card F : ℝ))) := by
  classical
  refine ⟨fun γ β => ?_, fun p' hdiff => ?_⟩
  · have hfilt :
        Finset.univ.filter (fun e : ZMod 2 => HashPass lam j γ β e p) =
          {p j + lam (β * hashTailSum j γ p)} := by
      ext e
      simp [HashPass, eq_comm]
    simp [uniformProb, hfilt, ZMod.card]
  · have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpair_iff : ∀ γ β : F,
        (∑ e : ZMod 2,
          if HashPass lam j γ β e p ∧ HashPass lam j γ β e p' then (1 : ℕ) else 0) =
        if lam (β * (hashTailSum j γ p - hashTailSum j γ p')) = p' j - p j then 1 else 0 := by
      intro γ β
      have heq :
          (p j + lam (β * hashTailSum j γ p) = p' j + lam (β * hashTailSum j γ p')) ↔
            lam (β * (hashTailSum j γ p - hashTailSum j γ p')) = p' j - p j := by
        rw [mul_sub, map_sub, sub_eq_sub_iff_add_eq_add, add_comm (lam _), eq_comm]
      by_cases hcond : lam (β * (hashTailSum j γ p - hashTailSum j γ p')) = p' j - p j
      · have hcond' : p j + lam (β * hashTailSum j γ p) = p' j + lam (β * hashTailSum j γ p') :=
          heq.mpr hcond
        have hsum :
            (∑ e : ZMod 2,
              if HashPass lam j γ β e p ∧ HashPass lam j γ β e p' then (1 : ℕ) else 0) =
              ∑ e : ZMod 2, if e = p j + lam (β * hashTailSum j γ p) then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp [HashPass, hcond', eq_comm]
        rw [hsum, Finset.sum_ite_eq']
        simp [hcond]
      · have hcond' : p j + lam (β * hashTailSum j γ p) ≠ p' j + lam (β * hashTailSum j γ p') :=
          fun h => hcond (heq.mp h)
        have hsum :
            (∑ e : ZMod 2,
              if HashPass lam j γ β e p ∧ HashPass lam j γ β e p' then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          split_ifs with he
          · exfalso
            exact hcond' (he.1.trans he.2.symm)
          · rfl
        simp [hsum, hcond]
    let countCard : ℕ :=
      (Finset.univ.filter (fun h : F × F × ZMod 2 =>
        HashPass lam j h.fst h.snd.fst h.snd.snd p ∧
        HashPass lam j h.fst h.snd.fst h.snd.snd p')).card
    have hcard_eq : countCard =
        ∑ γ : F, (Finset.univ.filter (fun β : F =>
          lam (β * (hashTailSum j γ p - hashTailSum j γ p')) = p' j - p j)).card := by
      simp only [countCard, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ _ => ?_
      refine Finset.sum_congr rfl fun β _ => ?_
      exact hpair_iff γ β
    by_cases htail : ∃ r : Fin D, j.val < r.val ∧ p r ≠ p' r
    · rcases htail with ⟨r₀, hr₀_lt, hr₀_ne⟩
      let P : Polynomial F :=
        ∑ r : Fin D,
          if j.val < r.val then
            Polynomial.C (zmod2ToField (p r) - zmod2ToField (p' r) : F) *
              Polynomial.X ^ (r.val - j.val - 1)
          else 0
      have hPeval : ∀ γ : F, P.eval γ = hashTailSum j γ p - hashTailSum j γ p' := by
        intro γ
        simp only [P, hashTailSum, Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs
        · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, sub_mul]
        · simp
      have hPne : P ≠ 0 := by
        intro hP0
        have hcoeff : P.coeff (r₀.val - j.val - 1) =
            (zmod2ToField (p r₀) : F) - zmod2ToField (p' r₀) := by
          simp only [P, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single r₀]
          · rw [if_pos hr₀_lt, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          · intro r _ hne
            split_ifs with hr
            · rw [Polynomial.coeff_C_mul_X_pow]
              split_ifs with heq
              · exfalso
                apply hne
                ext
                omega
              · rfl
            · rfl
          · intro hmem
            exact absurd (Finset.mem_univ r₀) hmem
        rw [hP0, Polynomial.coeff_zero] at hcoeff
        exact zmod2ToField_sub_ne_zero hr₀_ne hcoeff.symm
      have hPdeg : P.natDegree ≤ D := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
        split_ifs
        · refine le_trans (Polynomial.natDegree_mul_le) ?_
          rw [Polynomial.natDegree_C, zero_add]
          refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
          omega
        · simp
      let S₀ : Finset F := Finset.univ.filter (fun γ : F => P.eval γ = 0)
      have hS₀_card : S₀.card ≤ D := by
        have hsub : S₀ ⊆ P.roots.toFinset := by
          intro γ hγ
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
          exact hγ
        exact le_trans (Finset.card_le_card hsub)
          (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hPdeg))
      have hx₀ : ∃ x₀ : F, lam x₀ = 1 := by
        by_contra hnone
        apply hlam
        ext x
        rcases zmod2_eq_zero_or_one (lam x) with hx | hx
        · exact hx
        · exact absurd ⟨x, hx⟩ hnone
      rcases hx₀ with ⟨x₀, hx₀⟩
      have hhalf : ∀ γ : F, γ ∉ S₀ →
          2 * (Finset.univ.filter (fun β : F =>
            lam (β * (hashTailSum j γ p - hashTailSum j γ p')) = p' j - p j)).card =
            Fintype.card F := by
        intro γ hγ
        have hΔ : hashTailSum j γ p - hashTailSum j γ p' ≠ 0 := by
          rw [← hPeval γ]
          intro h0
          apply hγ
          simp [S₀, h0]
        let Δ := hashTailSum j γ p - hashTailSum j γ p'
        let A : Finset F := Finset.univ.filter (fun β : F => lam (β * Δ) = p' j - p j)
        let B : Finset F := Finset.univ.filter (fun β : F => lam (β * Δ) ≠ p' j - p j)
        have hAB_card : A.card = B.card := by
          refine Finset.card_bij (fun β _ => β + x₀ / Δ) ?_ ?_ ?_
          · intro β hβ
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [add_mul, div_mul_cancel₀ _ hΔ, map_add, hx₀]
            intro heq
            exact ((zmod2_add_one_eq_iff _ _).mp heq) hβ
          · intro β₁ _ β₂ _ h
            exact add_right_cancel h
          · intro β' hβ'
            refine ⟨β' - x₀ / Δ, ?_, sub_add_cancel β' (x₀ / Δ)⟩
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hβ'
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [sub_mul, div_mul_cancel₀ _ hΔ, map_sub, hx₀]
            have hadd : lam (β' * Δ) - 1 = lam (β' * Δ) + 1 := by
              rcases zmod2_eq_zero_or_one (lam (β' * Δ)) with h | h <;> rw [h] <;> decide
            rw [hadd]
            exact (zmod2_add_one_eq_iff _ _).mpr hβ'
        have hsum_card : A.card + B.card = Fintype.card F := by
          have hunion : A ∪ B = Finset.univ := by
            ext β
            simp [A, B, em]
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro β hA hB
            simp only [A, Finset.mem_filter] at hA
            simp only [B, Finset.mem_filter] at hB
            exact hB.2 hA.2
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        have hA_eq :
            (Finset.univ.filter (fun β : F =>
              lam (β * (hashTailSum j γ p - hashTailSum j γ p')) = p' j - p j)).card =
              A.card := by
          congr 1
        rw [hA_eq]
        omega
      have hbound_nat : 2 * countCard ≤ (Fintype.card F + D) * Fintype.card F := by
        rw [hcard_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun γ => γ ∈ S₀)]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        have hpart1 :
            (∑ γ ∈ Finset.univ.filter (fun γ => γ ∈ S₀),
              2 * (Finset.univ.filter (fun β : F =>
                lam (β * (hashTailSum j γ p - hashTailSum j γ p')) = p' j - p j)).card) ≤
              S₀.card * (2 * Fintype.card F) := by
          have hfilt_eq : Finset.univ.filter (fun γ => γ ∈ S₀) = S₀ := by ext; simp
          rw [hfilt_eq]
          refine le_trans (Finset.sum_le_sum fun γ _ =>
            Nat.mul_le_mul_left 2 (Finset.card_filter_le Finset.univ _)) ?_
          simp [Finset.card_univ]
        have hpart2 :
            (∑ γ ∈ Finset.univ.filter (fun γ => γ ∉ S₀),
              2 * (Finset.univ.filter (fun β : F =>
                lam (β * (hashTailSum j γ p - hashTailSum j γ p')) = p' j - p j)).card) =
              (Fintype.card F - S₀.card) * Fintype.card F := by
          have hsum_eq :
              (∑ γ ∈ Finset.univ.filter (fun γ => γ ∉ S₀),
                2 * (Finset.univ.filter (fun β : F =>
                  lam (β * (hashTailSum j γ p - hashTailSum j γ p')) = p' j - p j)).card) =
                ∑ _γ ∈ Finset.univ.filter (fun γ => γ ∉ S₀), Fintype.card F := by
            refine Finset.sum_congr rfl fun γ hγ => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
            exact hhalf γ hγ
          rw [hsum_eq, Finset.sum_const, smul_eq_mul]
          congr 1
          have hcompl :
              (Finset.univ.filter (fun γ => γ ∉ S₀)).card = Fintype.card F - S₀.card := by
            have hsum := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset F)) (p := fun γ => γ ∈ S₀)
            have h1 : (Finset.univ.filter (fun γ => γ ∈ S₀)).card = S₀.card := by
              congr 1; ext γ; simp
            have h2 : (Finset.univ.filter (fun γ => ¬ (γ ∈ S₀))).card =
                (Finset.univ.filter (fun γ => γ ∉ S₀)).card := by
              congr 1
            rw [h1, h2, Finset.card_univ] at hsum
            omega
          exact hcompl
        have hS₀_le_q : S₀.card ≤ Fintype.card F := Finset.card_le_univ S₀
        calc
          _ ≤ S₀.card * (2 * Fintype.card F) + (Fintype.card F - S₀.card) * Fintype.card F :=
            add_le_add hpart1 (le_of_eq hpart2)
          _ = (Fintype.card F + S₀.card) * Fintype.card F := by
            zify [hS₀_le_q]
            ring
          _ ≤ (Fintype.card F + D) * Fintype.card F :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_left hS₀_card _)
      have hbound_real : (2 : ℝ) * (countCard : ℝ) ≤
          ((Fintype.card F : ℝ) + (D : ℝ)) * (Fintype.card F : ℝ) := by
        exact_mod_cast hbound_nat
      rw [uniformProb_eq_div]
      change (countCard : ℝ) / (Fintype.card (F × F × ZMod 2) : ℝ) ≤
        1 / 4 + (D : ℝ) / (4 * (Fintype.card F : ℝ))
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      linarith [hbound_real]
    · have hpj_ne : p j ≠ p' j := hdiff.resolve_right htail
      have htail_eq : ∀ γ : F, hashTailSum j γ p = hashTailSum j γ p' := by
        intro γ
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hr
        · have hpr : p r = p' r := by
            by_contra hne
            exact htail ⟨r, hr, hne⟩
          rw [hpr]
        · rfl
      have hzero : countCard = 0 := by
        rw [hcard_eq]
        refine Finset.sum_eq_zero fun γ _ => ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro β _
        rw [htail_eq γ, sub_self, mul_zero, map_zero]
        exact Ne.symm (sub_ne_zero.mpr hpj_ne.symm)
      rw [uniformProb_eq_div]
      change (countCard : ℝ) / (Fintype.card (F × F × ZMod 2) : ℝ) ≤
        1 / 4 + (D : ℝ) / (4 * (Fintype.card F : ℝ))
      rw [hzero, Nat.cast_zero, zero_div]
      positivity

/-- Back-substitution through `H_0, ..., H_{j-1}` ensures distinct survivors differ in `r ≥ j`. -/
theorem back_substitution_tail_inj {F : Type*} [Field F] {D : ℕ}
    (lam : F →+ ZMod 2) (hashParams : Fin D → F × F × ZMod 2) (j : Fin (D + 1))
    {p p' : Fin D → ZMod 2} (hne : p ≠ p')
    (hp : ∀ t : Fin D, t.val < j.val →
      HashPass lam t (hashParams t).fst (hashParams t).snd.fst (hashParams t).snd.snd p)
    (hp' : ∀ t : Fin D, t.val < j.val →
      HashPass lam t (hashParams t).fst (hashParams t).snd.fst (hashParams t).snd.snd p') :
    ∃ r : Fin D, j.val ≤ r.val ∧ p r ≠ p' r := by
  by_contra hnone
  push Not at hnone
  let S : Finset (Fin D) := Finset.univ.filter (fun t : Fin D => p t ≠ p' t)
  have hS : S.Nonempty := by
    rcases Function.ne_iff.mp hne with ⟨t₀, ht₀⟩
    exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
  let t₀ : Fin D := S.max' hS
  have ht₀_mem : t₀ ∈ S := S.max'_mem hS
  have ht₀_ne : p t₀ ≠ p' t₀ := (Finset.mem_filter.mp ht₀_mem).2
  have ht₀_lt : t₀.val < j.val := by
    by_contra hge
    exact ht₀_ne (hnone t₀ (Nat.le_of_not_lt hge))
  have htail : ∀ γ : F, hashTailSum t₀ γ p = hashTailSum t₀ γ p' := by
    intro γ
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · have hr_not : r ∉ S := fun hmem =>
        Nat.not_lt.mpr (Fin.le_def.mp (S.le_max' r hmem)) hr
      have hpr : p r = p' r := by
        by_contra hne_r
        exact hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne_r⟩)
      rw [hpr]
    · rfl
  have h1 := hp t₀ ht₀_lt
  have h2 := hp' t₀ ht₀_lt
  simp only [HashPass, htail] at h1 h2
  exact ht₀_ne (add_right_cancel (h1.trans h2.symm))

/-- Hash Chebyshev bound: `Pr[no p ∈ V passes H_j] ≤ 1 / |V| + D / |F|`. -/
theorem hash_variance_and_chebyshev {F : Type*} [Field F] [Fintype F]
    {D : ℕ} (lam : F →+ ZMod 2) (hlam : lam ≠ 0) (j : Fin D)
    (V : Finset (Fin D → ZMod 2)) (hV : V.Nonempty)
    (hdiff : ∀ p ∈ V, ∀ p' ∈ V, p ≠ p' → p j ≠ p' j ∨ ∃ r : Fin D, j.val < r.val ∧ p r ≠ p' r) :
    uniformProb (fun h : F × F × ZMod 2 =>
      ∀ p ∈ V, ¬ HashPass lam j h.fst h.snd.fst h.snd.snd p) ≤
      1 / (V.card : ℝ) + (D : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let Ω := F × F × ZMod 2
  let I : (Fin D → ZMod 2) → Ω → ℝ := fun p h =>
    if HashPass lam j h.fst h.snd.fst h.snd.snd p then 1 else 0
  let X : Ω → ℝ := fun h => ∑ p ∈ V, I p h
  let m : ℝ := (V.card : ℝ) / 2
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hmarg : ∀ p : Fin D → ZMod 2, uniformAvg (I p) = 1 / 2 := by
    intro p
    have hm := (hash_marginal_and_pairwise_prob lam hlam j p).1
    have hsum : (∑ h : Ω, I p h) =
        ∑ γ : F, ∑ β : F, ∑ e : ZMod 2,
          if HashPass lam j γ β e p then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Fintype.sum_prod_type]
    have hinner : ∀ γ β : F,
        (∑ e : ZMod 2, if HashPass lam j γ β e p then (1 : ℝ) else 0) = 1 := by
      intro γ β
      have hprob := hm γ β
      simp only [uniformProb_eq_avg, uniformAvg, ZMod.card, Nat.cast_ofNat] at hprob
      linarith
    dsimp only [Ω]
    rw [uniformAvg, hsum]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hEX : uniformAvg X = m := by
    simp only [X, uniformAvg, Finset.sum_comm (s := Finset.univ) (t := V), div_eq_mul_inv]
    rw [Finset.sum_mul]
    have hsum : ∑ p ∈ V, uniformAvg (I p) = ∑ _p ∈ V, (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun p _ => hmarg p
    simp only [uniformAvg, div_eq_mul_inv] at hsum
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    simp only [m]
    ring
  have hvar_eq :
      uniformAvg (fun h : Ω => (X h - m) ^ 2) = uniformAvg (fun h : Ω => X h ^ 2) - m ^ 2 := by
    have hexp : (fun h : Ω => (X h - m) ^ 2) =
        fun h : Ω => X h ^ 2 + (-2 * m) * X h + m ^ 2 := by
      ext h
      ring
    rw [hexp, uniformAvg_add, uniformAvg_add, uniformAvg_const_mul, uniformAvg_const, hEX]
    ring
  have hX2 : uniformAvg (fun h : Ω => X h ^ 2) ≤
      m ^ 2 + (V.card : ℝ) / 4 + (V.card : ℝ) ^ 2 * (D : ℝ) / (4 * (Fintype.card F : ℝ)) := by
    have hexp2 : ∀ h : Ω, X h ^ 2 = ∑ p ∈ V, ∑ p' ∈ V, I p h * I p' h := by
      intro h
      simp only [X, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    have hswap : uniformAvg (fun h : Ω => X h ^ 2) =
        ∑ p ∈ V, ∑ p' ∈ V, uniformAvg (fun h : Ω => I p h * I p' h) := by
      simp_rw [hexp2]
      simp only [uniformAvg, div_eq_mul_inv]
      rw [Finset.sum_comm (s := Finset.univ) (t := V), Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := V), Finset.sum_mul]
    rw [hswap]
    have hrow : ∀ p ∈ V,
        (∑ p' ∈ V, uniformAvg (fun h : Ω => I p h * I p' h)) ≤
          1 / 2 + ((V.card : ℝ) - 1) * (1 / 4 + (D : ℝ) / (4 * (Fintype.card F : ℝ))) := by
      intro p hp
      rw [← Finset.add_sum_erase V _ hp]
      have hdiag : uniformAvg (fun h : Ω => I p h * I p h) = 1 / 2 := by
        have hsq : (fun h : Ω => I p h * I p h) = I p := by
          ext h
          simp only [I]
          split_ifs <;> norm_num
        rw [hsq, hmarg p]
      have hoff :
          (∑ p' ∈ V.erase p, uniformAvg (fun h : Ω => I p h * I p' h)) ≤
            ((V.card : ℝ) - 1) * (1 / 4 + (D : ℝ) / (4 * (Fintype.card F : ℝ))) := by
        have hterm : ∀ p' ∈ V.erase p,
            uniformAvg (fun h : Ω => I p h * I p' h) ≤
              1 / 4 + (D : ℝ) / (4 * (Fintype.card F : ℝ)) := by
          intro p' hp'
          rw [Finset.mem_erase] at hp'
          have hpair : (fun h : Ω => I p h * I p' h) =
              fun h : Ω => if HashPass lam j h.fst h.snd.fst h.snd.snd p ∧
                HashPass lam j h.fst h.snd.fst h.snd.snd p' then 1 else 0 := by
            ext h
            simp only [I]
            split_ifs <;> first | tauto | norm_num
          rw [hpair, ← uniformProb_eq_avg]
          exact (hash_marginal_and_pairwise_prob lam hlam j p).2 p' (hdiff p hp p' hp'.2 hp'.1.symm)
        refine le_trans (Finset.sum_le_sum hterm) ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hp, Nat.cast_sub hV.card_pos,
          Nat.cast_one]
      linarith
    have hsum_le : (∑ p ∈ V, ∑ p' ∈ V, uniformAvg (fun h : Ω => I p h * I p' h)) ≤
        (V.card : ℝ) * (1 / 2 + ((V.card : ℝ) - 1) *
          (1 / 4 + (D : ℝ) / (4 * (Fintype.card F : ℝ)))) := by
      refine le_trans (Finset.sum_le_sum hrow) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans hsum_le ?_
    have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) / (4 * (Fintype.card F : ℝ)) := by positivity
    have hv_le : (V.card : ℝ) * ((V.card : ℝ) - 1) ≤ (V.card : ℝ) ^ 2 := by nlinarith
    have hmul : (V.card : ℝ) * ((V.card : ℝ) - 1) * ((D : ℝ) / (4 * (Fintype.card F : ℝ))) ≤
        (V.card : ℝ) ^ 2 * ((D : ℝ) / (4 * (Fintype.card F : ℝ))) :=
      mul_le_mul_of_nonneg_right hv_le hD_nonneg
    have halg1 :
        (V.card : ℝ) * (1 / 2 + ((V.card : ℝ) - 1) *
          (1 / 4 + (D : ℝ) / (4 * (Fintype.card F : ℝ)))) =
        ((V.card : ℝ) / 2) ^ 2 + (V.card : ℝ) / 4 +
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((D : ℝ) / (4 * (Fintype.card F : ℝ))) := by
      ring
    have halg2 :
        (V.card : ℝ) ^ 2 * (D : ℝ) / (4 * (Fintype.card F : ℝ)) =
          (V.card : ℝ) ^ 2 * ((D : ℝ) / (4 * (Fintype.card F : ℝ))) := by
      ring
    simp only [m]
    linarith [hsum_le, halg1, halg2, hmul]
  have hmarkov :
      uniformProb (fun h : Ω => ∀ p ∈ V, ¬ HashPass lam j h.fst h.snd.fst h.snd.snd p) *
        (m ^ 2) ≤ uniformAvg (fun h : Ω => (X h - m) ^ 2) := by
    rw [uniformProb_eq_avg, mul_comm, ← uniformAvg_const_mul]
    refine uniformAvg_le_uniformAvg fun h => ?_
    split_ifs with hh
    · have hX0 : X h = 0 := Finset.sum_eq_zero fun p hp => by simp [I, hh p hp]
      rw [hX0]
      ring_nf
      exact le_rfl
    · rw [mul_zero]
      exact sq_nonneg _
  have hm2_pos : 0 < m ^ 2 := by
    simp only [m]
    positivity
  have hcombined :
      uniformProb (fun h : Ω => ∀ p ∈ V, ¬ HashPass lam j h.fst h.snd.fst h.snd.snd p) *
        (m ^ 2) ≤ (V.card : ℝ) / 4 + (V.card : ℝ) ^ 2 * (D : ℝ) / (4 * (Fintype.card F : ℝ)) :=
    le_trans hmarkov (by linarith [hvar_eq, hX2])
  rw [← le_div_iff₀ hm2_pos] at hcombined
  refine le_trans hcombined ?_
  simp only [m]
  rw [le_iff_eq_or_lt]
  left
  field_simp
  norm_num

/-- Conditional block refresh bound `(T3)`: `E[W_j] ≤ 2 N^{-12}` on refreshed block `j`. -/
theorem block_refresh_bound_T3 {F : Type*} [Field F] [Fintype F]
    {N L a : ℕ} (hN : 2 ≤ N) (hNL : (N : ℝ) ≤ (2 : ℝ) ^ L)
    (hFq : (N : ℝ) ^ 40 ≤ (Fintype.card F : ℝ))
    (lam : F →+ ZMod 2) (hlam : lam ≠ 0)
    (E : (Fin (N ^ 2) → ZMod 2) → (Fin a → Bool) → Bool)
    (addrs : Fin (N ^ 2 + 1) → Fin (32 * L) → (Fin a → Bool))
    (trainLbls : Fin (N ^ 2 + 1) → Fin (32 * L) → Bool)
    (hashParams : Fin (N ^ 2 + 1) → F × F × ZMod 2)
    (j : Fin (N ^ 2 + 1)) :
    uniformAvg (fun blk : (Fin (32 * L) → Bool) × (F × F × ZMod 2) =>
      WBlock lam E addrs (Function.update trainLbls j blk.fst)
        (Function.update hashParams j blk.snd) j) ≤
      2 / (N : ℝ) ^ 12 := by
  classical
  let V : Finset (Fin (N ^ 2) → ZMod 2) := Finset.univ.filter fun p =>
    (∀ j' : Fin (N ^ 2 + 1), j'.val < j.val → BlockHash lam j' (hashParams j') p) ∧
    (∀ j' : Fin (N ^ 2 + 1), j.val < j'.val → TrainingPass E (addrs j') (trainLbls j') p)
  have hB_cast : ∀ blk : (Fin (32 * L) → Bool) × (F × F × ZMod 2),
      BStar lam E addrs (Function.update trainLbls j blk.fst)
        (Function.update hashParams j blk.snd) j.castSucc ↔
      ∃ p ∈ V, TrainingPass E (addrs j) blk.fst p := by
    intro blk
    constructor
    · rintro ⟨p, hpH, hpT⟩
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, ?_⟩, ?_⟩
      · intro j' hj'
        have hne : j' ≠ j := Fin.ne_of_lt hj'
        simpa [Function.update_of_ne hne] using hpH j' hj'
      · intro j' hj'
        have hne : j' ≠ j := Fin.ne_of_gt hj'
        simpa [Function.update_of_ne hne] using hpT j' (Nat.le_of_lt hj')
      · simpa [Function.update_self] using hpT j (le_refl j.val)
    · rintro ⟨p, hpV, hpT⟩
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hpV
      refine ⟨p, ?_, ?_⟩
      · intro j' hj'
        have hne : j' ≠ j := Fin.ne_of_lt hj'
        rw [Function.update_of_ne hne]
        exact hpV.1 j' hj'
      · intro j' hj'
        rcases eq_or_lt_of_le hj' with heq | hlt
        · have hj'eq : j' = j := Fin.ext heq.symm
          subst hj'eq
          simpa [Function.update_self] using hpT
        · have hne : j' ≠ j := Fin.ne_of_gt hlt
          rw [Function.update_of_ne hne]
          exact hpV.2 j' hlt
  have hB_succ : ∀ blk : (Fin (32 * L) → Bool) × (F × F × ZMod 2),
      BStar lam E addrs (Function.update trainLbls j blk.fst)
        (Function.update hashParams j blk.snd) j.succ ↔
      ∃ p ∈ V, BlockHash lam j blk.snd p := by
    intro blk
    constructor
    · rintro ⟨p, hpH, hpT⟩
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, ?_⟩, ?_⟩
      · intro j' hj'
        have hne : j' ≠ j := Fin.ne_of_lt hj'
        simpa [Function.update_of_ne hne] using hpH j' (Nat.lt_succ_of_lt hj')
      · intro j' hj'
        have hne : j' ≠ j := Fin.ne_of_gt hj'
        simpa [Function.update_of_ne hne] using hpT j' hj'
      · simpa [Function.update_self] using hpH j (Nat.lt_succ_self j.val)
    · rintro ⟨p, hpV, hpH⟩
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hpV
      refine ⟨p, ?_, ?_⟩
      · intro j' hj'
        have hj'le : j'.val ≤ j.val := Nat.lt_succ_iff.mp hj'
        rcases eq_or_lt_of_le hj'le with heq | hlt
        · have hj'eq : j' = j := Fin.ext heq
          subst hj'eq
          simpa [Function.update_self] using hpH
        · have hne : j' ≠ j := Fin.ne_of_lt hlt
          rw [Function.update_of_ne hne]
          exact hpV.1 j' hlt
      · intro j' hj'
        have hne : j' ≠ j := Fin.ne_of_gt hj'
        rw [Function.update_of_ne hne]
        exact hpV.2 j' hj'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hVle : (V.card : ℝ) ≤ (N : ℝ) ^ 12
  · have hWle : ∀ blk : (Fin (32 * L) → Bool) × (F × F × ZMod 2),
        WBlock lam E addrs (Function.update trainLbls j blk.fst)
          (Function.update hashParams j blk.snd) j ≤
        if ∃ p ∈ V, TrainingPass E (addrs j) blk.fst p then 1 else 0 := by
      intro blk
      by_cases h1 : BStar lam E addrs (Function.update trainLbls j blk.fst)
          (Function.update hashParams j blk.snd) j.castSucc <;>
        by_cases h2 : BStar lam E addrs (Function.update trainLbls j blk.fst)
          (Function.update hashParams j blk.snd) j.succ <;>
        simp only [WBlock, h1, h2, ↓reduceIte]
      · simp [(hB_cast blk).mp h1]
      · simp [(hB_cast blk).mp h1]
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    have havg_le :
        uniformAvg (fun blk : (Fin (32 * L) → Bool) × (F × F × ZMod 2) =>
          WBlock lam E addrs (Function.update trainLbls j blk.fst)
            (Function.update hashParams j blk.snd) j) ≤
          uniformProb
            (fun lbls : Fin (32 * L) → Bool => ∃ p ∈ V, TrainingPass E (addrs j) lbls p) := by
      refine le_trans (uniformAvg_le_uniformAvg hWle) ?_
      rw [uniformAvg_prod (fun lbls (_ : F × F × ZMod 2) =>
        if ∃ p ∈ V, TrainingPass E (addrs j) lbls p then (1 : ℝ) else 0), uniformProb_eq_avg]
      have hconst : (fun lbls : Fin (32 * L) → Bool =>
          uniformAvg (fun _ : F × F × ZMod 2 =>
            if ∃ p ∈ V, TrainingPass E (addrs j) lbls p then (1 : ℝ) else 0)) =
          fun lbls => if ∃ p ∈ V, TrainingPass E (addrs j) lbls p then (1 : ℝ) else 0 := by
        ext lbls
        exact uniformAvg_const _
      rw [hconst]
    have hprob_le :
        uniformProb (fun lbls : Fin (32 * L) → Bool => ∃ p ∈ V, TrainingPass E (addrs j) lbls p) ≤
          (V.card : ℝ) / (2 : ℝ) ^ (32 * L) := by
      rw [uniformProb_eq_div]
      have hcard_dom : Fintype.card (Fin (32 * L) → Bool) = 2 ^ (32 * L) := by
        simp
      rw [hcard_dom, Nat.cast_pow, Nat.cast_ofNat]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsub :
          Finset.univ.filter (fun lbls : Fin (32 * L) → Bool =>
            ∃ p ∈ V, TrainingPass E (addrs j) lbls p) ⊆
          V.image (fun p t => E p (addrs j t)) := by
        intro lbls hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨p, hpV, hpT⟩
        refine Finset.mem_image.mpr ⟨p, hpV, ?_⟩
        ext t
        exact hpT t
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hN32 : (N : ℝ) ^ 32 ≤ (2 : ℝ) ^ (32 * L) := by
      calc
        (N : ℝ) ^ 32 ≤ ((2 : ℝ) ^ L) ^ 32 := pow_le_pow_left₀ (le_of_lt hNpos) hNL 32
        _ = (2 : ℝ) ^ (32 * L) := by rw [← pow_mul, mul_comm L 32]
    have hVdiv : (V.card : ℝ) / (2 : ℝ) ^ (32 * L) ≤ 1 / (N : ℝ) ^ 20 := by
      calc
        (V.card : ℝ) / (2 : ℝ) ^ (32 * L) ≤ (N : ℝ) ^ 12 / (2 : ℝ) ^ (32 * L) :=
          div_le_div_of_nonneg_right hVle (by positivity)
        _ ≤ (N : ℝ) ^ 12 / (N : ℝ) ^ 32 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hN32
        _ = 1 / (N : ℝ) ^ 20 := by
          rw [show (32 : ℕ) = 12 + 20 by rfl, pow_add]
          field_simp
    have h20_le_12 : (1 : ℝ) / (N : ℝ) ^ 20 ≤ 2 / (N : ℝ) ^ 12 := by
      have hpow : (N : ℝ) ^ 12 ≤ (N : ℝ) ^ 20 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc
        (1 : ℝ) / (N : ℝ) ^ 20 ≤ 1 / (N : ℝ) ^ 12 :=
          one_div_le_one_div_of_le (by positivity) hpow
        _ ≤ 2 / (N : ℝ) ^ 12 :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact le_trans havg_le (le_trans hprob_le (le_trans hVdiv h20_le_12))
  · have hVgt : (N : ℝ) ^ 12 < (V.card : ℝ) := lt_of_not_ge hVle
    have hN12_gt1 : (1 : ℝ) < (N : ℝ) ^ 12 := one_lt_pow₀ (by linarith) (by norm_num)
    have hV_gt1 : 1 < V.card := by
      exact_mod_cast lt_trans hN12_gt1 hVgt
    have hVne : V.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hV_gt1)
    have hjlt : j.val < N ^ 2 := by
      by_contra hge
      have hjeq : j.val = N ^ 2 := by omega
      rcases Finset.one_lt_card.mp hV_gt1 with ⟨p, hp, p', hp', hne⟩
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
      have hback := back_substitution_tail_inj lam (fun t => hashParams t.castSucc)
        (Fin.last (N ^ 2)) hne
        (fun t ht => by
          have hbh := hp.1 t.castSucc (by simp [hjeq, t.isLt])
          simpa [BlockHash, t.isLt] using hbh)
        (fun t ht => by
          have hbh := hp'.1 t.castSucc (by simp [hjeq, t.isLt])
          simpa [BlockHash, t.isLt] using hbh)
      rcases hback with ⟨r, hr, _⟩
      exact absurd hr (not_le.mpr r.isLt)
    let j₀ : Fin (N ^ 2) := ⟨j.val, hjlt⟩
    have hdiff : ∀ p ∈ V, ∀ p' ∈ V, p ≠ p' →
        p j₀ ≠ p' j₀ ∨ ∃ r : Fin (N ^ 2), j₀.val < r.val ∧ p r ≠ p' r := by
      intro p hp p' hp' hne
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
      have hback := back_substitution_tail_inj lam (fun t => hashParams t.castSucc)
        j hne
        (fun t ht => by
          have hbh := hp.1 t.castSucc ht
          simpa [BlockHash, t.isLt] using hbh)
        (fun t ht => by
          have hbh := hp'.1 t.castSucc ht
          simpa [BlockHash, t.isLt] using hbh)
      rcases hback with ⟨r, hr, hpr⟩
      rcases eq_or_lt_of_le hr with heq | hlt
      · left
        have hrj : r = j₀ := Fin.ext heq.symm
        simpa [hrj] using hpr
      · exact Or.inr ⟨r, hlt, hpr⟩
    have hWle : ∀ blk : (Fin (32 * L) → Bool) × (F × F × ZMod 2),
        WBlock lam E addrs (Function.update trainLbls j blk.fst)
          (Function.update hashParams j blk.snd) j ≤
        if ∀ p ∈ V, ¬ HashPass lam j₀ blk.snd.fst blk.snd.snd.fst blk.snd.snd.snd p then
          1 else 0 := by
      intro blk
      have hbh_iff : ∀ p, BlockHash lam j blk.snd p ↔
          HashPass lam j₀ blk.snd.fst blk.snd.snd.fst blk.snd.snd.snd p := by
        intro p
        simp [BlockHash, hjlt, j₀]
      by_cases h1 : BStar lam E addrs (Function.update trainLbls j blk.fst)
          (Function.update hashParams j blk.snd) j.castSucc <;>
        by_cases h2 : BStar lam E addrs (Function.update trainLbls j blk.fst)
          (Function.update hashParams j blk.snd) j.succ <;>
        simp only [WBlock, h1, h2, ↓reduceIte]
      · split_ifs <;> norm_num
      · have h3 : ∀ p ∈ V, ¬ HashPass lam j₀ blk.snd.fst blk.snd.snd.fst blk.snd.snd.snd p := by
          intro p hpV hpH
          exact h2 ((hB_succ blk).mpr ⟨p, hpV, (hbh_iff p).mpr hpH⟩)
        rw [if_pos h3]
        norm_num
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    have havg_le :
        uniformAvg (fun blk : (Fin (32 * L) → Bool) × (F × F × ZMod 2) =>
          WBlock lam E addrs (Function.update trainLbls j blk.fst)
            (Function.update hashParams j blk.snd) j) ≤
          uniformProb (fun h : F × F × ZMod 2 =>
            ∀ p ∈ V, ¬ HashPass lam j₀ h.fst h.snd.fst h.snd.snd p) := by
      refine le_trans (uniformAvg_le_uniformAvg hWle) ?_
      rw [uniformAvg_prod (fun (_ : Fin (32 * L) → Bool) (h : F × F × ZMod 2) =>
        if ∀ p ∈ V, ¬ HashPass lam j₀ h.fst h.snd.fst h.snd.snd p then (1 : ℝ) else 0),
        uniformProb_eq_avg, uniformAvg_const]
    have hcheb := hash_variance_and_chebyshev lam hlam j₀ V hVne hdiff
    have h1 : 1 / (V.card : ℝ) ≤ 1 / (N : ℝ) ^ 12 :=
      one_div_le_one_div_of_le (by positivity) (le_of_lt hVgt)
    have h2 : ((N ^ 2 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / (N : ℝ) ^ 12 := by
      rw [Nat.cast_pow]
      have hdiv : (N : ℝ) ^ 2 / (Fintype.card F : ℝ) ≤ (N : ℝ) ^ 2 / (N : ℝ) ^ 40 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hFq
      have hpow : (N : ℝ) ^ 12 ≤ (N : ℝ) ^ 38 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc
        (N : ℝ) ^ 2 / (Fintype.card F : ℝ) ≤ (N : ℝ) ^ 2 / (N : ℝ) ^ 40 := hdiv
        _ = 1 / (N : ℝ) ^ 38 := by
          rw [show (40 : ℕ) = 2 + 38 by rfl, pow_add]
          field_simp
        _ ≤ 1 / (N : ℝ) ^ 12 := one_div_le_one_div_of_le (by positivity) hpow
    have hsum : 1 / (N : ℝ) ^ 12 + 1 / (N : ℝ) ^ 12 = 2 / (N : ℝ) ^ 12 := by ring
    linarith [havg_le, hcheb, h1, h2, hsum]

/-- Degree-`≤ 30` polynomial address coupling limits row overlaps to `≤ 30` and makes
other occurrences depend only on those `≤ 30` shared bits of `y`. -/
theorem poly_address_coupling_overlap {FQ : Type*} [Field FQ] [DecidableEq FQ]
    {a : ℕ} (rowIdx : Fin a → FQ) (hrow : Function.Injective rowIdx)
    (π₀ π : Polynomial FQ) (hπ₀ : π₀.natDegree ≤ 30) (hπ : π.natDegree ≤ 30) (hne : π₀ ≠ π) :
    (commonRows rowIdx π₀ π).card ≤ 30 ∧
    ∀ (A : Fin a → FQ → Bool) (y₁ y₂ : Fin a → Bool),
      (∀ r ∈ commonRows rowIdx π₀ π, y₁ r = y₂ r) →
      evalPolyAddr rowIdx (substPolyAddr rowIdx A π₀ y₁) π =
        evalPolyAddr rowIdx (substPolyAddr rowIdx A π₀ y₂) π := by
  constructor
  · have hsub_ne : π₀ - π ≠ 0 := sub_ne_zero.mpr hne
    have hsub : (commonRows rowIdx π₀ π).image rowIdx ⊆ (π₀ - π).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      simp only [commonRows, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, hr, sub_self]
    have hdeg : (π₀ - π).natDegree ≤ 30 :=
      le_trans (Polynomial.natDegree_sub_le π₀ π) (max_le hπ₀ hπ)
    calc
      (commonRows rowIdx π₀ π).card = ((commonRows rowIdx π₀ π).image rowIdx).card :=
        (Finset.card_image_of_injective _ hrow).symm
      _ ≤ (π₀ - π).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card (π₀ - π).roots := Multiset.toFinset_card_le _
      _ ≤ (π₀ - π).natDegree := Polynomial.card_roots' (π₀ - π)
      _ ≤ 30 := hdeg
  · intro A y₁ y₂ hagree
    ext r
    simp only [evalPolyAddr, substPolyAddr]
    split_ifs with heq
    · exact hagree r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq.symm⟩)
    · rfl

private lemma substPolyAddr_equiv_involution {FQ : Type*} [CommSemiring FQ] [DecidableEq FQ]
    {a : ℕ} (rowIdx : Fin a → FQ) (π₀ : Polynomial FQ) :
    Function.Involutive (fun p : (Fin a → FQ → Bool) × (Fin a → Bool) =>
      (substPolyAddr rowIdx p.fst π₀ p.snd, fun r => p.fst r (π₀.eval (rowIdx r)))) := by
  intro ⟨A, y⟩
  ext r c
  · simp only [substPolyAddr]
    split_ifs with hc
    · rw [hc]
    · rfl
  · simp only [substPolyAddr, ↓reduceIte]

private def substPolyAddrPerm {FQ : Type*} [CommSemiring FQ] [DecidableEq FQ]
    {a : ℕ} (rowIdx : Fin a → FQ) (π₀ : Polynomial FQ) :
    (Fin a → FQ → Bool) × (Fin a → Bool) ≃ (Fin a → FQ → Bool) × (Fin a → Bool) where
  toFun p := (substPolyAddr rowIdx p.fst π₀ p.snd, fun r => p.fst r (π₀.eval (rowIdx r)))
  invFun p := (substPolyAddr rowIdx p.fst π₀ p.snd, fun r => p.fst r (π₀.eval (rowIdx r)))
  left_inv := substPolyAddr_equiv_involution rowIdx π₀
  right_inv := substPolyAddr_equiv_involution rowIdx π₀

private def splitBoolVec {w : ℕ} (t : Fin w) :
    (Fin w → Bool) ≃ (Fin t.val → Bool) × Bool × ({s : Fin w // t.val < s.val} → Bool) where
  toFun r :=
    (fun k => r ⟨k.val, lt_trans k.isLt t.isLt⟩, r t, fun s => r s.val)
  invFun p s :=
    if hlt : s.val < t.val then p.fst ⟨s.val, hlt⟩
    else if heq : s = t then p.snd.fst
    else p.snd.snd ⟨s, lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm heq))⟩
  left_inv r := by
    ext s
    dsimp only
    split_ifs with hlt heq
    · rfl
    · rw [heq]
    · rfl
  right_inv p := by
    rcases p with ⟨rPref, c, rSuff⟩
    refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (funext fun s => ?_))
    · have hk : (⟨k.val, lt_trans k.isLt t.isLt⟩ : Fin w).val < t.val := k.isLt
      simp [hk]
    · simp
    · have hlt : ¬ s.val.val < t.val := not_lt.mpr (le_of_lt s.property)
      have hne : s.val ≠ t := fun h => absurd s.property (by rw [h]; exact lt_irrefl t.val)
      simp [hlt, hne]

private lemma ite_patch_castSucc {β : Type*} {n : ℕ} (u rr : Fin n → β) (s t : Fin n) :
    (if s.val < t.val then rr s else u s) =
      (if hlt : s.val < t.val then rr ⟨s.val, lt_trans hlt t.isLt⟩
        else if s = t then u t else u s) := by
  by_cases h : s.val < t.val
  · rw [if_pos h, dif_pos h]
  · rw [if_neg h, dif_neg h]
    by_cases he : s = t
    · rw [if_pos he, he]
    · rw [if_neg he]

private lemma ite_patch_succ {β : Type*} {n : ℕ} (u rr : Fin n → β) (s t : Fin n) :
    (if s.val < t.val + 1 then rr s else u s) =
      (if hlt : s.val < t.val then rr ⟨s.val, lt_trans hlt t.isLt⟩
        else if s = t then rr t else u s) := by
  by_cases h : s.val < t.val
  · rw [if_pos (Nat.lt_succ_of_lt h), dif_pos h]
  · rw [dif_neg h]
    by_cases he : s = t
    · rw [if_pos he, if_pos (show s.val < t.val + 1 by rw [he]; exact Nat.lt_succ_self _), he]
    · rw [if_neg he, if_neg (show ¬ s.val < t.val + 1 from fun h' => he (Fin.ext (by omega)))]

/-- Hybrid extraction `(T2)`: if a `D`-bit program `pStar` computes `f` under `E` and refreshed
block weights satisfy `E[W_j] ≤ eps`, there exist block/position parameters yielding an existential
`B_i^*`-predicate `U(y)` with `|E_y[(-1)^{U(y) ⊕ f(y)}]| ≥ 2 (1/(D+1) - eps) / w`. -/
theorem hybrid_existential_correlation_T2 {F FQ : Type*} [Field F]
    [Field FQ] [Fintype FQ] [DecidableEq FQ]
    {D a wT wH : ℕ}
    (lam : F →+ ZMod 2)
    (E : (Fin D → ZMod 2) → (Fin a → Bool) → Bool)
    (f : (Fin a → Bool) → Bool) (pStar : Fin D → ZMod 2)
    (hpStar : ∀ y : Fin a → Bool, E pStar y = f y)
    (rowIdx : Fin a → FQ)
    (π : Fin (D + 1) → Fin (wT + wH) → Polynomial FQ)
    (decodeHash : (Fin wH → Bool) ≃ F × F × ZMod 2)
    (eps : ℝ)
    (hrefresh : ∀ j : Fin (D + 1),
      uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
        WBlock lam E
          (fun j' k => evalPolyAddr rowIdx p.fst (π j' (Fin.castAdd wH k)))
          (fun j' k =>
            if j' = j then p.snd (Fin.castAdd wH k)
            else f (evalPolyAddr rowIdx p.fst (π j' (Fin.castAdd wH k))))
          (fun j' =>
            decodeHash (fun k =>
              if j' = j then p.snd (Fin.natAdd wT k)
              else f (evalPolyAddr rowIdx p.fst (π j' (Fin.natAdd wT k))))) j) ≤ eps) :
    ∃ (j : Fin (D + 1)) (t : Fin (wT + wH)) (c : Bool)
      (rPref : Fin t.val → Bool) (Aext : Fin a → FQ → Bool),
      let i : Fin (D + 2) := if t.val < wT then j.castSucc else j.succ
      let U : (Fin a → Bool) → Bool := fun y =>
        let A' := substPolyAddr rowIdx Aext (π j t) y
        let L' := hybridLbls f rowIdx Aext π j t rPref c y
        letI := Classical.propDecidable
        decide (BStar lam E
          (fun j' k => evalPolyAddr rowIdx A' (π j' (Fin.castAdd wH k)))
          (fun j' k => L' j' (Fin.castAdd wH k))
          (fun j' => decodeHash (fun k => L' j' (Fin.natAdd wT k))) i)
      2 * (1 / ((D + 1 : ℕ) : ℝ) - eps) / ((wT + wH : ℕ) : ℝ) ≤
        |uniformAvg (fun y : Fin a → Bool => pmOne (xor (U y) (f y)))| := by
  classical
  have hwH_pos : 0 < wH := by
    by_contra hwH0
    have hwH_eq : wH = 0 := Nat.eq_zero_of_not_pos hwH0
    subst hwH_eq
    have hsub : Subsingleton (Fin 0 → Bool) := inferInstance
    have h01 : decodeHash.symm ((0 : F), (0 : F), (0 : ZMod 2)) =
        decodeHash.symm ((1 : F), (0 : F), (0 : ZMod 2)) := Subsingleton.elim _ _
    have hinj := decodeHash.symm.injective h01
    exact zero_ne_one (Prod.mk.inj hinj).1
  have hw_pos : 0 < wT + wH := Nat.add_pos_right wT hwH_pos
  have hw_real_pos : (0 : ℝ) < ((wT + wH : ℕ) : ℝ) := Nat.cast_pos.mpr hw_pos
  have hD_real_pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos D)
  let addrsOf : (Fin a → FQ → Bool) → Fin (D + 1) → Fin wT → (Fin a → Bool) :=
    fun A j' k => evalPolyAddr rowIdx A (π j' (Fin.castAdd wH k))
  let trainGen : (Fin a → FQ → Bool) → Fin (D + 1) → Fin wT → Bool :=
    fun A j' k => f (addrsOf A j' k)
  let hashGen : (Fin a → FQ → Bool) → Fin (D + 1) → F × F × ZMod 2 :=
    fun A j' => decodeHash (fun k => f (evalPolyAddr rowIdx A (π j' (Fin.natAdd wT k))))
  have hgen_sum : ∀ A : Fin a → FQ → Bool,
      ∑ j : Fin (D + 1), WBlock lam E (addrsOf A) (trainGen A) (hashGen A) j = 1 := by
    intro A
    have htele := fin_sum_univ_sub (fun i : Fin (D + 2) =>
      if BStar lam E (addrsOf A) (trainGen A) (hashGen A) i then (1 : ℝ) else 0)
    have hB0 : BStar lam E (addrsOf A) (trainGen A) (hashGen A) 0 := by
      refine ⟨pStar, fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun j' _ k => ?_⟩
      exact hpStar (addrsOf A j' k)
    have hBlast : ¬ BStar lam E (addrsOf A) (trainGen A) (hashGen A) (Fin.last (D + 1)) := by
      rintro ⟨p, hpH, _⟩
      have hfalse := hpH (Fin.last D) (Nat.lt_succ_self D)
      simp [BlockHash] at hfalse
    simp only [WBlock] at htele ⊢
    rw [htele, if_pos hB0, if_neg hBlast]
    norm_num
  have hsum_avg_gen :
      ∑ j : Fin (D + 1), uniformAvg (fun A : Fin a → FQ → Bool =>
        WBlock lam E (addrsOf A) (trainGen A) (hashGen A) j) = 1 := by
    simp only [uniformAvg, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hgen_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hdiff_sum :
      1 - ((D + 1 : ℕ) : ℝ) * eps ≤
        ∑ j : Fin (D + 1),
          (uniformAvg (fun A : Fin a → FQ → Bool =>
            WBlock lam E (addrsOf A) (trainGen A) (hashGen A) j) -
          uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
            WBlock lam E (addrsOf p.fst)
              (fun j' k => if j' = j then p.snd (Fin.castAdd wH k) else trainGen p.fst j' k)
              (fun j' => decodeHash (fun k =>
                if j' = j then p.snd (Fin.natAdd wT k)
                else f (evalPolyAddr rowIdx p.fst (π j' (Fin.natAdd wT k))))) j)) := by
    rw [Finset.sum_sub_distrib, hsum_avg_gen]
    have href_sum :
        (∑ j : Fin (D + 1),
          uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
            WBlock lam E (addrsOf p.fst)
              (fun j' k => if j' = j then p.snd (Fin.castAdd wH k) else trainGen p.fst j' k)
              (fun j' => decodeHash (fun k =>
                if j' = j then p.snd (Fin.natAdd wT k)
                else f (evalPolyAddr rowIdx p.fst (π j' (Fin.natAdd wT k))))) j)) ≤
          ((D + 1 : ℕ) : ℝ) * eps := by
      refine le_trans (Finset.sum_le_sum fun j _ => hrefresh j) ?_
      simp [Finset.card_univ]
    linarith
  have hj_ex : ∃ j : Fin (D + 1),
      1 / ((D + 1 : ℕ) : ℝ) - eps ≤
        uniformAvg (fun A : Fin a → FQ → Bool =>
          WBlock lam E (addrsOf A) (trainGen A) (hashGen A) j) -
        uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
          WBlock lam E (addrsOf p.fst)
            (fun j' k => if j' = j then p.snd (Fin.castAdd wH k) else trainGen p.fst j' k)
            (fun j' => decodeHash (fun k =>
              if j' = j then p.snd (Fin.natAdd wT k)
              else f (evalPolyAddr rowIdx p.fst (π j' (Fin.natAdd wT k))))) j) := by
    by_contra hnone
    push Not at hnone
    have hlt :
        (∑ j : Fin (D + 1),
          (uniformAvg (fun A : Fin a → FQ → Bool =>
            WBlock lam E (addrsOf A) (trainGen A) (hashGen A) j) -
          uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
            WBlock lam E (addrsOf p.fst)
              (fun j' k => if j' = j then p.snd (Fin.castAdd wH k) else trainGen p.fst j' k)
              (fun j' => decodeHash (fun k =>
                if j' = j then p.snd (Fin.natAdd wT k)
                else f (evalPolyAddr rowIdx p.fst (π j' (Fin.natAdd wT k))))) j))) <
          ∑ _j : Fin (D + 1), (1 / ((D + 1 : ℕ) : ℝ) - eps) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hnone j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hmul : ((D + 1 : ℕ) : ℝ) * (1 / ((D + 1 : ℕ) : ℝ) - eps) =
        1 - ((D + 1 : ℕ) : ℝ) * eps := by
      field_simp
    linarith
  rcases hj_ex with ⟨j, hj⟩
  let hybTrain : (Fin a → FQ → Bool) → (Fin (wT + wH) → Bool) → Fin (wT + wH + 1) →
      Fin (D + 1) → Fin wT → Bool := fun A r m j' k =>
    if j' = j then
      if (Fin.castAdd wH k).val < m.val then r (Fin.castAdd wH k) else trainGen A j' k
    else trainGen A j' k
  let hybHash : (Fin a → FQ → Bool) → (Fin (wT + wH) → Bool) → Fin (wT + wH + 1) →
      Fin (D + 1) → F × F × ZMod 2 := fun A r m j' =>
    decodeHash (fun k =>
      if j' = j then
        if (Fin.natAdd wT k).val < m.val then r (Fin.natAdd wT k)
        else f (evalPolyAddr rowIdx A (π j' (Fin.natAdd wT k)))
      else f (evalPolyAddr rowIdx A (π j' (Fin.natAdd wT k))))
  let hybW : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) → Fin (wT + wH + 1) → ℝ :=
    fun p m => WBlock lam E (addrsOf p.fst) (hybTrain p.fst p.snd m) (hybHash p.fst p.snd m) j
  have hm0 : uniformAvg (fun p => hybW p 0) =
      uniformAvg (fun A : Fin a → FQ → Bool =>
        WBlock lam E (addrsOf A) (trainGen A) (hashGen A) j) := by
    rw [uniformAvg_prod (fun A r => hybW (A, r) 0)]
    have hconst : ∀ A : Fin a → FQ → Bool,
        uniformAvg (fun r : Fin (wT + wH) → Bool => hybW (A, r) 0) =
          WBlock lam E (addrsOf A) (trainGen A) (hashGen A) j := by
      intro A
      have heq : (fun r : Fin (wT + wH) → Bool => hybW (A, r) 0) =
          fun _ => WBlock lam E (addrsOf A) (trainGen A) (hashGen A) j := by
        ext r
        simp [hybW, hybTrain, hybHash, hashGen, trainGen]
      rw [heq, uniformAvg_const]
    simp_rw [hconst]
  have hmLast : uniformAvg (fun p => hybW p (Fin.last (wT + wH))) =
      uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
        WBlock lam E (addrsOf p.fst)
          (fun j' k => if j' = j then p.snd (Fin.castAdd wH k) else trainGen p.fst j' k)
          (fun j' => decodeHash (fun k =>
            if j' = j then p.snd (Fin.natAdd wT k)
            else f (evalPolyAddr rowIdx p.fst (π j' (Fin.natAdd wT k))))) j) := by
    refine congr_arg uniformAvg (funext fun p => ?_)
    have hlt1 : ∀ k : Fin wT, (Fin.castAdd wH k).val < (Fin.last (wT + wH)).val :=
      fun k => (Fin.castAdd wH k).isLt
    have hlt2 : ∀ k : Fin wH, (Fin.natAdd wT k).val < (Fin.last (wT + wH)).val :=
      fun k => (Fin.natAdd wT k).isLt
    simp only [hybW, hybTrain, hybHash, hlt1, hlt2, ↓reduceIte]
  have htele_t :
      ∑ t : Fin (wT + wH),
        (uniformAvg (fun p => hybW p t.castSucc) - uniformAvg (fun p => hybW p t.succ)) =
        uniformAvg (fun p => hybW p 0) - uniformAvg (fun p => hybW p (Fin.last (wT + wH))) := by
    rw [← fin_sum_univ_sub (fun m => uniformAvg (fun p => hybW p m))]
  have ht_ex : ∃ t : Fin (wT + wH),
      (1 / ((D + 1 : ℕ) : ℝ) - eps) / ((wT + wH : ℕ) : ℝ) ≤
        uniformAvg (fun p => hybW p t.castSucc) - uniformAvg (fun p => hybW p t.succ) := by
    by_contra hnone
    push Not at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hw_pos)) fun t _ => hnone t
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    rw [htele_t, hm0, hmLast] at hlt
    have hmul : ((wT + wH : ℕ) : ℝ) *
        ((1 / ((D + 1 : ℕ) : ℝ) - eps) / ((wT + wH : ℕ) : ℝ)) =
        1 / ((D + 1 : ℕ) : ℝ) - eps := by
      field_simp
    linarith
  rcases ht_ex with ⟨t, ht⟩
  let patchB : (Fin a → FQ → Bool) → (Fin t.val → Bool) → Bool →
      Fin (D + 1) → Fin (wT + wH) → Bool := fun A rPref b j' s =>
    if j' = j then
      if hlt : s.val < t.val then rPref ⟨s.val, hlt⟩
      else if s = t then b
      else f (evalPolyAddr rowIdx A (π j' s))
    else f (evalPolyAddr rowIdx A (π j' s))
  let Bval : (Fin a → FQ → Bool) → (Fin t.val → Bool) → Fin (D + 2) → Bool → Prop :=
    fun A rPref i b =>
      BStar lam E (addrsOf A)
        (fun j' k => patchB A rPref b j' (Fin.castAdd wH k))
        (fun j' => decodeHash (fun k => patchB A rPref b j' (Fin.natAdd wT k))) i
  have hpatch_castSucc : ∀ A r,
      hybTrain A r t.castSucc =
        (fun j' k => patchB A (fun q => r ⟨q.val, lt_trans q.isLt t.isLt⟩)
          (f (evalPolyAddr rowIdx A (π j t))) j' (Fin.castAdd wH k)) ∧
      hybHash A r t.castSucc =
        (fun j' => decodeHash (fun k => patchB A (fun q => r ⟨q.val, lt_trans q.isLt t.isLt⟩)
          (f (evalPolyAddr rowIdx A (π j t))) j' (Fin.natAdd wT k))) := by
    intro A r
    constructor
    · funext j' k
      simp only [hybTrain, patchB, trainGen, addrsOf]
      by_cases hj' : j' = j
      · rw [if_pos hj', if_pos hj', hj']
        exact ite_patch_castSucc (fun s => f (evalPolyAddr rowIdx A (π j s))) r
          (Fin.castAdd wH k) t
      · rw [if_neg hj', if_neg hj']
    · funext j'
      simp only [hybHash, patchB]
      refine congrArg decodeHash (funext fun k => ?_)
      by_cases hj' : j' = j
      · rw [if_pos hj', if_pos hj', hj']
        exact ite_patch_castSucc (fun s => f (evalPolyAddr rowIdx A (π j s))) r
          (Fin.natAdd wT k) t
      · rw [if_neg hj', if_neg hj']
  have hpatch_succ : ∀ A r,
      hybTrain A r t.succ =
        (fun j' k => patchB A (fun q => r ⟨q.val, lt_trans q.isLt t.isLt⟩)
          (r t) j' (Fin.castAdd wH k)) ∧
      hybHash A r t.succ =
        (fun j' => decodeHash (fun k => patchB A (fun q => r ⟨q.val, lt_trans q.isLt t.isLt⟩)
          (r t) j' (Fin.natAdd wT k))) := by
    intro A r
    constructor
    · funext j' k
      simp only [hybTrain, patchB, trainGen, addrsOf]
      by_cases hj' : j' = j
      · rw [if_pos hj', if_pos hj', hj']
        exact ite_patch_succ (fun s => f (evalPolyAddr rowIdx A (π j s))) r
          (Fin.castAdd wH k) t
      · rw [if_neg hj', if_neg hj']
    · funext j'
      simp only [hybHash, patchB]
      refine congrArg decodeHash (funext fun k => ?_)
      by_cases hj' : j' = j
      · rw [if_pos hj', if_pos hj', hj']
        exact ite_patch_succ (fun s => f (evalPolyAddr rowIdx A (π j s))) r
          (Fin.natAdd wT k) t
      · rw [if_neg hj', if_neg hj']
  let i : Fin (D + 2) := if t.val < wT then j.castSucc else j.succ
  have hi :
      (1 / ((D + 1 : ℕ) : ℝ) - eps) / ((wT + wH : ℕ) : ℝ) ≤
        |uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
          (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) i
              (f (evalPolyAddr rowIdx p.fst (π j t))) then (1 : ℝ) else 0) -
          (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) i
              (p.snd t) then (1 : ℝ) else 0))| := by
    by_cases ht_split : t.val < wT
    · simp only [i, ht_split, ↓reduceIte]
      have heq_succ : ∀ A rPref b₀ b₁, Bval A rPref j.succ b₀ ↔ Bval A rPref j.succ b₁ := by
        intro A rPref b₀ b₁
        have hcongr :
            (∀ j' : Fin (D + 1), j'.val < j.succ.val →
              decodeHash (fun k => patchB A rPref b₀ j' (Fin.natAdd wT k)) =
              decodeHash (fun k => patchB A rPref b₁ j' (Fin.natAdd wT k))) ∧
            (∀ j' : Fin (D + 1), j.succ.val ≤ j'.val →
              (fun k => patchB A rPref b₀ j' (Fin.castAdd wH k)) =
              (fun k => patchB A rPref b₁ j' (Fin.castAdd wH k))) := by
          constructor
          · intro j' _
            refine congrArg decodeHash (funext fun k => ?_)
            have hne : Fin.natAdd wT k ≠ t := fun h => by
              have h' := congrArg Fin.val h
              simp only [Fin.val_natAdd] at h'
              omega
            simp only [patchB, hne, ↓reduceIte]
          · intro j' hj'
            funext k
            have hne : j' ≠ j := Fin.ne_of_gt hj'
            simp only [patchB, hne, ↓reduceIte]
        simp only [Bval, BStar]
        constructor <;> rintro ⟨p, hpH, hpT⟩ <;> refine ⟨p, fun j' hj' => ?_, fun j' hj' => ?_⟩
        · rw [← hcongr.1 j' hj']; exact hpH j' hj'
        · rw [← hcongr.2 j' hj']; exact hpT j' hj'
        · rw [hcongr.1 j' hj']; exact hpH j' hj'
        · rw [hcongr.2 j' hj']; exact hpT j' hj'
      have hdiff_eq : ∀ p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool),
          hybW p t.castSucc - hybW p t.succ =
          (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) j.castSucc
              (f (evalPolyAddr rowIdx p.fst (π j t))) then (1 : ℝ) else 0) -
          (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) j.castSucc
              (p.snd t) then (1 : ℝ) else 0) := by
        intro p
        have h1 := hpatch_castSucc p.fst p.snd
        have h2 := hpatch_succ p.fst p.snd
        simp only [hybW, WBlock, Bval]
        rw [h1.1, h1.2, h2.1, h2.2]
        have hs := heq_succ p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩)
          (f (evalPolyAddr rowIdx p.fst (π j t))) (p.snd t)
        simp only [Bval] at hs
        rw [if_congr hs rfl rfl]
        ring
      rw [← uniformAvg_sub] at ht
      simp_rw [hdiff_eq] at ht
      exact le_trans ht (le_abs_self _)
    · simp only [i, ht_split, ↓reduceIte]
      have heq_cast : ∀ A rPref b₀ b₁,
          Bval A rPref j.castSucc b₀ ↔ Bval A rPref j.castSucc b₁ := by
        intro A rPref b₀ b₁
        have hcongr :
            (∀ j' : Fin (D + 1), j'.val < j.castSucc.val →
              decodeHash (fun k => patchB A rPref b₀ j' (Fin.natAdd wT k)) =
              decodeHash (fun k => patchB A rPref b₁ j' (Fin.natAdd wT k))) ∧
            (∀ j' : Fin (D + 1), j.castSucc.val ≤ j'.val →
              (fun k => patchB A rPref b₀ j' (Fin.castAdd wH k)) =
              (fun k => patchB A rPref b₁ j' (Fin.castAdd wH k))) := by
          constructor
          · intro j' hj'
            have hne : j' ≠ j := Fin.ne_of_lt hj'
            refine congrArg decodeHash (funext fun k => ?_)
            simp only [patchB, hne, ↓reduceIte]
          · intro j' _
            funext k
            have hk := k.isLt
            have hne : Fin.castAdd wH k ≠ t := fun h => by
              have h' := congrArg Fin.val h
              simp only [Fin.val_castAdd] at h'
              omega
            simp only [patchB, hne, ↓reduceIte]
        simp only [Bval, BStar]
        constructor <;> rintro ⟨p, hpH, hpT⟩ <;> refine ⟨p, fun j' hj' => ?_, fun j' hj' => ?_⟩
        · rw [← hcongr.1 j' hj']; exact hpH j' hj'
        · rw [← hcongr.2 j' hj']; exact hpT j' hj'
        · rw [hcongr.1 j' hj']; exact hpH j' hj'
        · rw [hcongr.2 j' hj']; exact hpT j' hj'
      have hdiff_eq : ∀ p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool),
          hybW p t.castSucc - hybW p t.succ =
          -((if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) j.succ
              (f (evalPolyAddr rowIdx p.fst (π j t))) then (1 : ℝ) else 0) -
          (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) j.succ
              (p.snd t) then (1 : ℝ) else 0)) := by
        intro p
        have h1 := hpatch_castSucc p.fst p.snd
        have h2 := hpatch_succ p.fst p.snd
        simp only [hybW, WBlock, Bval]
        rw [h1.1, h1.2, h2.1, h2.2]
        have hc := heq_cast p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩)
          (f (evalPolyAddr rowIdx p.fst (π j t))) (p.snd t)
        simp only [Bval] at hc
        rw [if_congr hc rfl rfl]
        ring
      rw [← uniformAvg_sub] at ht
      simp_rw [hdiff_eq] at ht
      have hneg :
          uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
            -((if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) j.succ
                (f (evalPolyAddr rowIdx p.fst (π j t))) then (1 : ℝ) else 0) -
            (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) j.succ
                (p.snd t) then (1 : ℝ) else 0))) =
          -(uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
            (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) j.succ
                (f (evalPolyAddr rowIdx p.fst (π j t))) then (1 : ℝ) else 0) -
            (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) j.succ
                (p.snd t) then (1 : ℝ) else 0))) := by
        simp only [uniformAvg, Finset.sum_neg_distrib, neg_div]
      rw [hneg] at ht
      exact le_trans ht (neg_le_abs _)
  have havg_splitR :
      uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (wT + wH) → Bool) =>
        (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) i
            (f (evalPolyAddr rowIdx p.fst (π j t))) then (1 : ℝ) else 0) -
        (if Bval p.fst (fun q => p.snd ⟨q.val, lt_trans q.isLt t.isLt⟩) i
            (p.snd t) then (1 : ℝ) else 0)) =
      uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) =>
        -(pmOne (xor (decide (Bval q.fst q.snd i false))
            (f (evalPolyAddr rowIdx q.fst (π j t)))) -
          pmOne (xor (decide (Bval q.fst q.snd i true))
            (f (evalPolyAddr rowIdx q.fst (π j t))))) / 4) := by
    rw [uniformAvg_prod', uniformAvg_prod']
    refine congr_arg uniformAvg (funext fun A => ?_)
    rw [← uniformAvg_equiv (splitBoolVec t).symm, uniformAvg_prod']
    dsimp only
    refine congr_arg uniformAvg (funext fun rPref => ?_)
    have hsplit_eq : ∀ (x : Bool × ({s : Fin (wT + wH) // t.val < s.val} → Bool)),
        (fun q : Fin t.val =>
          ((splitBoolVec t).symm (rPref, x)) ⟨q.val, lt_trans q.isLt t.isLt⟩) = rPref := by
      intro x
      ext q
      simp only [splitBoolVec, Equiv.coe_fn_symm_mk, dif_pos q.isLt]
    have ht_eq : ∀ (x : Bool × ({s : Fin (wT + wH) // t.val < s.val} → Bool)),
        ((splitBoolVec t).symm (rPref, x)) t = x.fst := by
      intro x
      simp [splitBoolVec]
    simp_rw [hsplit_eq, ht_eq]
    rw [uniformAvg_prod']
    dsimp only
    have hconst : ∀ b : Bool,
        uniformAvg (fun _ : {s : Fin (wT + wH) // t.val < s.val} → Bool =>
          (if Bval A rPref i (f (evalPolyAddr rowIdx A (π j t))) then (1 : ℝ) else 0) -
          (if Bval A rPref i b then (1 : ℝ) else 0)) =
        (if Bval A rPref i (f (evalPolyAddr rowIdx A (π j t))) then (1 : ℝ) else 0) -
          (if Bval A rPref i b then (1 : ℝ) else 0) :=
      fun b => uniformAvg_const _
    simp_rw [hconst]
    have hbool : ∀ g : Bool → ℝ, uniformAvg g = (g false + g true) / 2 := by
      intro g
      simp only [uniformAvg, Fintype.card_bool, Nat.cast_ofNat]
      rw [Fintype.sum_bool, add_comm]
    rw [hbool]
    cases f (evalPolyAddr rowIdx A (π j t)) <;>
      by_cases h0 : Bval A rPref i false <;> by_cases h1 : Bval A rPref i true <;>
      norm_num [h0, h1, pmOne]
  rw [havg_splitR] at hi
  have htri :
      (1 / ((D + 1 : ℕ) : ℝ) - eps) / ((wT + wH : ℕ) : ℝ) ≤
        (|uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) =>
            pmOne (xor (decide (Bval q.fst q.snd i false))
              (f (evalPolyAddr rowIdx q.fst (π j t)))))| +
         |uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) =>
            pmOne (xor (decide (Bval q.fst q.snd i true))
              (f (evalPolyAddr rowIdx q.fst (π j t)))))|) / 4 := by
    have hrewrite :
        (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) =>
          -(pmOne (xor (decide (Bval q.fst q.snd i false))
              (f (evalPolyAddr rowIdx q.fst (π j t)))) -
            pmOne (xor (decide (Bval q.fst q.snd i true))
              (f (evalPolyAddr rowIdx q.fst (π j t))))) / 4) =
        fun q => (1 / 4 : ℝ) *
          (pmOne (xor (decide (Bval q.fst q.snd i true))
              (f (evalPolyAddr rowIdx q.fst (π j t)))) -
           pmOne (xor (decide (Bval q.fst q.snd i false))
              (f (evalPolyAddr rowIdx q.fst (π j t))))) := by
      ext q
      ring
    rw [hrewrite, uniformAvg_const_mul, uniformAvg_sub, abs_mul, abs_of_pos (by norm_num)] at hi
    have habs := abs_sub
      (uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) =>
        pmOne (xor (decide (Bval q.fst q.snd i true))
          (f (evalPolyAddr rowIdx q.fst (π j t))))))
      (uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) =>
        pmOne (xor (decide (Bval q.fst q.snd i false))
          (f (evalPolyAddr rowIdx q.fst (π j t))))))
    linarith
  have hc_ex : ∃ c : Bool,
      2 * (1 / ((D + 1 : ℕ) : ℝ) - eps) / ((wT + wH : ℕ) : ℝ) ≤
        |uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) =>
          pmOne (xor (decide (Bval q.fst q.snd i c))
            (f (evalPolyAddr rowIdx q.fst (π j t)))))| := by
    by_cases h01 :
        |uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) =>
          pmOne (xor (decide (Bval q.fst q.snd i false))
            (f (evalPolyAddr rowIdx q.fst (π j t)))))| ≤
        |uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) =>
          pmOne (xor (decide (Bval q.fst q.snd i true))
            (f (evalPolyAddr rowIdx q.fst (π j t)))))|
    · refine ⟨true, ?_⟩
      rw [mul_div_assoc]
      linarith
    · refine ⟨false, ?_⟩
      rw [mul_div_assoc]
      linarith
  rcases hc_ex with ⟨c, hc⟩
  let eΦ := substPolyAddrPerm rowIdx (π j t)
  let G : (Fin a → FQ → Bool) → (Fin t.val → Bool) → ℝ := fun A rPref =>
    pmOne (xor (decide (Bval A rPref i c)) (f (evalPolyAddr rowIdx A (π j t))))
  let H : (Fin a → FQ → Bool) → (Fin t.val → Bool) → (Fin a → Bool) → ℝ := fun Aext rPref y =>
    let A' := substPolyAddr rowIdx Aext (π j t) y
    let L' := hybridLbls f rowIdx Aext π j t rPref c y
    pmOne (xor (decide (BStar lam E
      (fun j' k => evalPolyAddr rowIdx A' (π j' (Fin.castAdd wH k)))
      (fun j' k => L' j' (Fin.castAdd wH k))
      (fun j' => decodeHash (fun k => L' j' (Fin.natAdd wT k))) i)) (f y))
  have hGH : ∀ Aext rPref y, G (substPolyAddr rowIdx Aext (π j t) y) rPref = H Aext rPref y := by
    intro Aext rPref y
    have heval_subst :
        evalPolyAddr rowIdx (substPolyAddr rowIdx Aext (π j t) y) (π j t) = y := by
      funext r
      simp [evalPolyAddr, substPolyAddr]
    have hpatch_hyb :
        patchB (substPolyAddr rowIdx Aext (π j t) y) rPref c =
          hybridLbls f rowIdx Aext π j t rPref c y := by
      funext j' s
      simp [patchB, hybridLbls]
    simp only [G, H, Bval, heval_subst, hpatch_hyb, addrsOf]
  have hkey : ∀ rPref, uniformAvg (fun A => G A rPref) =
      uniformAvg (fun Aext => uniformAvg (fun y => H Aext rPref y)) := by
    intro rPref
    calc uniformAvg (fun A => G A rPref)
        = uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin a → Bool) => G p.1 rPref) := by
          rw [uniformAvg_prod (fun A (_ : Fin a → Bool) => G A rPref)]
          simp only [uniformAvg_const]
      _ = uniformAvg (fun p => G (eΦ p).1 rPref) := (uniformAvg_equiv eΦ _).symm
      _ = uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin a → Bool) => H p.1 rPref p.2) :=
          congr_arg uniformAvg (funext fun p => hGH p.1 rPref p.2)
      _ = uniformAvg (fun Aext => uniformAvg (fun y => H Aext rPref y)) :=
          uniformAvg_prod (fun Aext y => H Aext rPref y)
  have heq : uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) => G q.1 q.2) =
      uniformAvg (fun rPref => uniformAvg (fun Aext => uniformAvg (fun y => H Aext rPref y))) :=
    ((uniformAvg_prod G).trans (uniformAvg_comm G)).trans (congr_arg uniformAvg (funext hkey))
  have hc' : 2 * (1 / ((D + 1 : ℕ) : ℝ) - eps) / ((wT + wH : ℕ) : ℝ) ≤
      uniformAvg (fun rPref => uniformAvg (fun Aext => |uniformAvg (fun y => H Aext rPref y)|)) :=
    calc 2 * (1 / ((D + 1 : ℕ) : ℝ) - eps) / ((wT + wH : ℕ) : ℝ)
        ≤ |uniformAvg (fun q : (Fin a → FQ → Bool) × (Fin t.val → Bool) => G q.1 q.2)| := hc
      _ = |uniformAvg (fun rPref =>
            uniformAvg (fun Aext => uniformAvg (fun y => H Aext rPref y)))| := by rw [heq]
      _ ≤ uniformAvg (fun rPref =>
            |uniformAvg (fun Aext => uniformAvg (fun y => H Aext rPref y))|) :=
          abs_uniformAvg_le _
      _ ≤ _ := uniformAvg_le_uniformAvg fun rPref => abs_uniformAvg_le _
  obtain ⟨rPref, hr⟩ := exists_le_of_le_uniformAvg hc'
  obtain ⟨Aext, hA⟩ := exists_le_of_le_uniformAvg hr
  exact ⟨j, t, c, rPref, Aext, hA⟩

end ModelTransfer
