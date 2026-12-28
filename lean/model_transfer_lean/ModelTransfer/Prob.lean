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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Finite-Probability & Expectation Lemmas

Reusable finite-type averaging (`uniformAvg`), uniform probability (`uniformProb`),
Markov bounds, and telescoping `Fin` sums shared across `T2` and `T3`.
-/

@[expose] public section

namespace ModelTransfer

/-- Explicit cardinality-ratio formula for `uniformProb` with any decidable predicate. -/
lemma uniformProb_eq_div {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  simp only [uniformProb, Finset.card_filter]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> rfl

/-- Rewrite `uniformProb P` as the expectation of its `0`/`1` indicator. -/
lemma uniformProb_eq_avg {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    uniformProb P = uniformAvg (fun x => if P x then (1 : ℝ) else 0) := by
  simp only [uniformProb, uniformAvg, Finset.sum_boole]
  congr 1
  simp only [Nat.cast_inj]
  congr 1
  ext x
  simp

/-- Nonnegativity of `uniformProb`. -/
lemma uniformProb_nonneg {α : Type*} [Fintype α] (P : α → Prop) :
    0 ≤ uniformProb P := by
  classical
  rw [uniformProb_eq_avg]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

/-- Pointwise implication gives monotonicity of `uniformProb`. -/
lemma uniformProb_mono {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    uniformProb P ≤ uniformProb Q := by
  classical
  rw [uniformProb_eq_avg, uniformProb_eq_avg]
  simp only [uniformAvg]
  gcongr with x
  split_ifs with hp hq hq
  · exact le_rfl
  · exact absurd (h x hp) hq
  · norm_num
  · exact le_rfl

/-- Finite union bound for two events under `uniformProb`. -/
lemma uniformProb_or_le {α : Type*} [Fintype α] (P Q : α → Prop) :
    uniformProb (fun x => P x ∨ Q x) ≤ uniformProb P + uniformProb Q := by
  classical
  rw [uniformProb_eq_avg, uniformProb_eq_avg, uniformProb_eq_avg]
  simp only [uniformAvg, ← add_div]
  gcongr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

/-- Invariance of `uniformAvg` under bijections. -/
lemma uniformAvg_bijective {α β : Type*} [Fintype α] [Fintype β]
    {e : α → β} (he : Function.Bijective e) (f : β → ℝ) :
    uniformAvg (fun a => f (e a)) = uniformAvg f := by
  simp only [uniformAvg, Fintype.card_of_bijective he]
  congr 1
  exact Fintype.sum_bijective e he _ _ (fun _ => rfl)

/-- Invariance of `uniformAvg` under equivalences. -/
lemma uniformAvg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    uniformAvg (fun a : α => f (e a)) = uniformAvg f :=
  uniformAvg_bijective e.bijective f

/-- Invariance of `uniformProb` under bijections. -/
lemma uniformProb_bijective {α β : Type*} [Fintype α] [Fintype β]
    {e : α → β} (he : Function.Bijective e) (P : β → Prop) :
    uniformProb (fun a => P (e a)) = uniformProb P := by
  classical
  rw [uniformProb_eq_avg, uniformProb_eq_avg]
  exact uniformAvg_bijective he (fun b => if P b then (1 : ℝ) else 0)

/-- Linearity of `uniformAvg` under addition. -/
lemma uniformAvg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformAvg (fun x => f x + g x) = uniformAvg f + uniformAvg g := by
  simp only [uniformAvg, Finset.sum_add_distrib, add_div]

/-- Linearity of `uniformAvg` under subtraction. -/
lemma uniformAvg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformAvg (fun x => f x - g x) = uniformAvg f - uniformAvg g := by
  simp only [uniformAvg, Finset.sum_sub_distrib, sub_div]

/-- Linearity of `uniformAvg` under left scalar multiplication. -/
lemma uniformAvg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformAvg (fun x => c * f x) = c * uniformAvg f := by
  simp only [uniformAvg, ← Finset.mul_sum, mul_div_assoc]

/-- Expectation of a constant on a nonempty finite type. -/
lemma uniformAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAvg (fun _ : α => c) = c := by
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpos]

/-- Expectation of `c + f x` on a nonempty finite type. -/
lemma uniformAvg_const_add {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) (f : α → ℝ) :
    uniformAvg (fun a => c + f a) = c + uniformAvg f := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [uniformAvg, uniformAvg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hpos.ne']

/-- Pointwise monotonicity of `uniformAvg`. -/
lemma uniformAvg_le_uniformAvg {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x : α, f x ≤ g x) : uniformAvg f ≤ uniformAvg g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun x _ => h x

/-- Triangle inequality for `uniformAvg`. -/
lemma abs_uniformAvg_le {α : Type*} [Fintype α] (f : α → ℝ) :
    |uniformAvg f| ≤ uniformAvg (fun x => |f x|) := by
  simp only [uniformAvg, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Pigeonhole principle for `uniformAvg`: some point attains at least the expectation. -/
lemma exists_le_of_le_uniformAvg {α : Type*} [Fintype α] [Nonempty α] {g : α → ℝ}
    {c : ℝ} (h : c ≤ uniformAvg g) : ∃ x, c ≤ g x := by
  by_contra hnone
  push Not at hnone
  have hlt : ∑ x : α, g x < ∑ _x : α, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hnone x
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  rw [uniformAvg, le_div_iff₀ hcard] at h
  linarith

/-- Fubini theorem for `uniformAvg` over a finite product. -/
lemma uniformAvg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uniformAvg (fun p : α × β => f p.fst p.snd) =
      uniformAvg (fun a : α => uniformAvg (fun b : β => f a b)) := by
  simp only [uniformAvg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_eq_mul_inv, Finset.sum_mul, mul_inv]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Commutativity of nested uniform expectations. -/
lemma uniformAvg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uniformAvg (fun a => uniformAvg (fun b => f a b)) =
      uniformAvg (fun b => uniformAvg (fun a => f a b)) := by
  rw [← uniformAvg_prod f, ← uniformAvg_prod (fun b a => f a b)]
  exact (uniformAvg_equiv (Equiv.prodComm β α) (fun p : α × β => f p.1 p.2)).symm

/-- Fubini theorem for `uniformProb` over a finite product. -/
lemma uniformProb_prod {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop) :
    uniformProb (fun p : α × β => P p.fst p.snd) =
      uniformAvg (fun a => uniformProb (fun b => P a b)) := by
  classical
  simp_rw [uniformProb_eq_avg]
  exact uniformAvg_prod (fun a b => if P a b then (1 : ℝ) else 0)

/-- Commutativity of `uniformAvg` and `uniformProb`. -/
lemma uniformAvg_prob_comm {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) :
    uniformAvg (fun a => uniformProb (fun b => R a b)) =
      uniformAvg (fun b => uniformProb (fun a => R a b)) := by
  calc
    uniformAvg (fun a => uniformProb (fun b => R a b))
        = uniformProb (fun p : α × β => R p.fst p.snd) := (uniformProb_prod R).symm
    _ = uniformProb (fun q : β × α => R q.snd q.fst) :=
        (uniformProb_bijective Prod.swap_bijective (fun p : α × β => R p.fst p.snd)).symm
    _ = uniformAvg (fun b => uniformProb (fun a => R a b)) := uniformProb_prod (fun b a => R a b)

/-- Markov's inequality for nonnegative random variables under `uniformProb`. -/
lemma uniformProb_markov {α : Type*} [Fintype α] [Nonempty α]
    {P : α → Prop} {f : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, 0 ≤ f x) (hPc : ∀ x, P x → c ≤ f x) :
    uniformProb P ≤ uniformAvg f / c := by
  classical
  rw [uniformProb_eq_avg, uniformAvg, uniformAvg, le_div_iff₀ hc, div_mul_eq_mul_div]
  gcongr
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hp
  · simpa using hPc x hp
  · simpa using hf x

/-- Union bound over a finite index set for `uniformProb`. -/
lemma uniformProb_finset_biUnion_le {α ι : Type*} [Fintype α]
    (s : Finset ι) (P : ι → α → Prop) :
    uniformProb (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, uniformProb (P i) := by
  classical
  simp_rw [uniformProb_eq_avg, uniformAvg, ← Finset.sum_div]
  gcongr
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hex
  · rcases hex with ⟨i, hi, hPx⟩
    calc
      (1 : ℝ) = if P i x then (1 : ℝ) else 0 := (if_pos hPx).symm
      _ ≤ ∑ j ∈ s, (if P j x then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun j => if P j x then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) hi
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- Bound `uniformProb P` by `s.card / |α|` when `P ⊆ s`. -/
lemma uniformProb_le_card_div {α : Type*} [Fintype α]
    (P : α → Prop) {s : Finset α} (hs : ∀ x, P x → x ∈ s) :
    uniformProb P ≤ (s.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  rw [uniformProb_eq_avg, uniformAvg]
  gcongr
  calc
    ∑ x : α, (if P x then (1 : ℝ) else 0)
        ≤ ∑ x : α, (if x ∈ s then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with hp hx hx
          · exact le_rfl
          · exact absurd (hs x hp) hx
          · norm_num
          · exact le_rfl
    _ = (s.card : ℝ) := by simp

/-- Independent product probability over `Fin T → Ω` on a coordinate subset `S`. -/
lemma uniformProb_pi_forall {Ω : Type*} [Fintype Ω] [Nonempty Ω] {T : ℕ}
    (S : Finset (Fin T)) (Q : Ω → Prop) :
    uniformProb (fun trials : Fin T → Ω => ∀ t ∈ S, Q (trials t)) =
      (uniformProb Q) ^ S.card := by
  classical
  let goodFinset : Fin T → Finset Ω := fun t =>
    if t ∈ S then Finset.univ.filter Q else Finset.univ
  have hpi_eq : @Finset.filter (Fin T → Ω) (fun trials => ∀ t ∈ S, Q (trials t))
      (fun trials => Classical.propDecidable _) Finset.univ = Fintype.piFinset goodFinset := by
    ext trials
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, goodFinset]
    constructor
    · intro h t
      split_ifs with ht
      · simp [h t ht]
      · simp
    · intro h t ht
      have := h t
      simp only [if_pos ht, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
  have hQ_eq : uniformProb Q = ((Finset.univ.filter Q).card : ℝ) / (Fintype.card Ω : ℝ) := by
    simp only [uniformProb]
  simp only [uniformProb]
  rw [hpi_eq, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hpow : (Fintype.card Ω : ℝ) ^ T = ∏ _t : Fin T, (Fintype.card Ω : ℝ) := by simp
  rw [hpow, ← Finset.prod_div_distrib]
  have hprod : (∏ t : Fin T, ((goodFinset t).card : ℝ) / (Fintype.card Ω : ℝ)) =
      ∏ t : Fin T, (if t ∈ S then uniformProb Q else 1) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp [goodFinset]
    split_ifs with ht
    · exact hQ_eq.symm
    · have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
      simp [hpos.ne']
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hQ_eq]

/-- Telescoping sum of adjacent differences over `Fin n`. -/
lemma fin_sum_univ_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (Fin.last n) := by
  induction n with
  | zero =>
    simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i => f i.castSucc)
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hcast : ∀ i : Fin k, i.succ.castSucc = i.castSucc.succ := fun _ => rfl
    have hlast : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
    simp only [h0, hcast] at hprev
    rw [hlast]
    linarith

end ModelTransfer
