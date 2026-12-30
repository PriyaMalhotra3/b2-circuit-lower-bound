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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# T1: Finite Fields of Characteristic 2, Irreducible Polynomials, and Plancherel

Formalization of the four `T1` foundations:
- `exists_monic_irreducible_zmod2`: existence of a monic irreducible polynomial of any degree
  `d ≥ 1` over `ZMod 2`.
- `exists_char2_field_and_linear_functional`: existence of a finite field `F` of size `2^d` and an
  additive map `lam : F →+ ZMod 2` with `lam 1 = 1`.
- `character_sum_eq_zero`: character orthogonality `∑ v : F, (-1)^{λ(cv)} = 0` for `λ ≠ 0, c ≠ 0`.
- `plancherel_identity`: `∑ v : F, corrScore lam U y v ^ 2 = 1`.
-/

@[expose] public section

namespace ModelTransfer

/-- Existence of a monic irreducible polynomial of every degree `d ≥ 1` over `ZMod 2`. -/
theorem exists_monic_irreducible_zmod2 {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : Polynomial (ZMod 2), f.Monic ∧ f.natDegree = d ∧ Irreducible f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) (GaloisField 2 d)
  have hint : IsIntegral (ZMod 2) α := IsIntegral.of_finite (ZMod 2) α
  refine ⟨minpoly (ZMod 2) α, minpoly.monic hint, ?_, minpoly.irreducible hint⟩
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) α).mp hα,
    GaloisField.finrank 2 (by omega)]

/-- Existence of a finite field `F` of size `2^d` (`CharP F 2`) and additive map `λ : F →+ ZMod 2`
with `λ 1 = 1` (hence nonzero). -/
theorem exists_char2_field_and_linear_functional {d : ℕ} (hd : 1 ≤ d) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (lam : F →+ ZMod 2),
      Fintype.card F = 2 ^ d ∧ lam 1 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 d
  let : Fintype F := Fintype.ofFinite F
  have hli : LinearIndepOn (ZMod 2) id ({(1 : F)} : Set F) :=
    LinearIndepOn.singleton (one_ne_zero : (1 : F) ≠ 0)
  let b := Module.Basis.extend hli
  let i1 : hli.extend (Set.subset_univ _) := ⟨1, hli.subset_extend (Set.subset_univ _) rfl⟩
  refine ⟨F, inferInstance, inferInstance, inferInstance, (b.coord i1).toAddMonoidHom, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 d (by omega)
  · simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply]
    have hbi : b i1 = 1 := Module.Basis.extend_apply_self hli i1
    calc (b.repr 1) i1 = (b.repr (b i1)) i1 := by rw [hbi]
      _ = (Finsupp.single i1 (1 : ZMod 2)) i1 := by rw [b.repr_self]
      _ = 1 := Finsupp.single_eq_same

/-- Character orthogonality: `∑ v : F, (-1)^{λ(cv)} = 0` for `λ ≠ 0` and `c ≠ 0`. -/
theorem character_sum_eq_zero {F : Type*} [Field F] [Fintype F]
    (lam : F →+ ZMod 2) (hlam : lam ≠ 0) {c : F} (hc : c ≠ 0) :
    ∑ v : F, pmOneZ2 (lam (c * v)) = 0 := by
  have hx : ∃ x₀ : F, lam x₀ = 1 := by
    by_contra h
    push Not at h
    apply hlam
    ext x
    have hx01 : lam x = 0 ∨ lam x = 1 := match lam x with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    exact hx01.resolve_right (h x)
  obtain ⟨x₀, hx₀⟩ := hx
  have hS : ∑ v : F, pmOneZ2 (lam (c * v)) = - ∑ v : F, pmOneZ2 (lam (c * v)) := by
    calc ∑ v : F, pmOneZ2 (lam (c * v))
      _ = ∑ v : F, pmOneZ2 (lam (c * (v + x₀ / c))) :=
          (Fintype.sum_equiv (Equiv.addRight (x₀ / c)) _ _ fun _ => rfl).symm
      _ = ∑ v : F, - pmOneZ2 (lam (c * v)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_add, mul_div_cancel₀ _ hc, map_add, hx₀, pmOneZ2_add]
          have hpm1 : pmOneZ2 1 = -1 := by simp [pmOneZ2]
          rw [hpm1, mul_neg_one]
      _ = - ∑ v : F, pmOneZ2 (lam (c * v)) := by rw [Finset.sum_neg_distrib]
  have hS2 : (2 : ℝ) * ∑ v : F, pmOneZ2 (lam (c * v)) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hS
  exact (mul_eq_zero.mp hS2).resolve_left two_ne_zero

/-- Plancherel identity: `∑ v : F, c(y, v)^2 = 1` for every `y`. -/
theorem plancherel_identity {F : Type*} [Field F] [Fintype F] {α : Type*}
    (lam : F →+ ZMod 2) (hlam : lam ≠ 0) (U : α → F → Bool) (y : α) :
    ∑ v : F, corrScore lam U y v ^ 2 = 1 := by
  classical
  have hq : (Fintype.card F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq (v : F) : corrScore lam U y v ^ 2 =
      (∑ u₁ : F, ∑ u₂ : F, (pmOne (U y u₁) * pmOneZ2 (lam (u₁ * v))) *
        (pmOne (U y u₂) * pmOneZ2 (lam (u₂ * v)))) / (Fintype.card F : ℝ) ^ 2 := by
    rw [corrScore, sq_abs, div_pow, sq, Finset.sum_mul_sum]
  have hinner (u₁ u₂ : F) :
      ∑ v : F, (pmOne (U y u₁) * pmOneZ2 (lam (u₁ * v))) *
          (pmOne (U y u₂) * pmOneZ2 (lam (u₂ * v))) =
        if u₁ = u₂ then (Fintype.card F : ℝ) else 0 := by
    have hterm (v : F) :
        (pmOne (U y u₁) * pmOneZ2 (lam (u₁ * v))) *
            (pmOne (U y u₂) * pmOneZ2 (lam (u₂ * v))) =
          (pmOne (U y u₁) * pmOne (U y u₂)) * pmOneZ2 (lam ((u₁ - u₂) * v)) := by
      rw [mul_mul_mul_comm, ← pmOneZ2_neg (lam (u₂ * v)), ← pmOneZ2_add, ← sub_eq_add_neg,
        ← map_sub, ← sub_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    split_ifs with h
    · subst h
      have hpm : pmOne (U y u₁) * pmOne (U y u₁) = 1 := by
        cases U y u₁ <;> simp [pmOne]
      simp [hpm, pmOneZ2]
    · rw [character_sum_eq_zero lam hlam (sub_ne_zero.mpr h), mul_zero]
  simp_rw [hsq, ← Finset.sum_div]
  rw [div_eq_iff (pow_ne_zero 2 hq), one_mul, Finset.sum_comm]
  calc ∑ u₁ : F, ∑ v : F, ∑ u₂ : F,
          (pmOne (U y u₁) * pmOneZ2 (lam (u₁ * v))) *
            (pmOne (U y u₂) * pmOneZ2 (lam (u₂ * v)))
    _ = ∑ u₁ : F, ∑ u₂ : F, ∑ v : F,
          (pmOne (U y u₁) * pmOneZ2 (lam (u₁ * v))) *
            (pmOne (U y u₂) * pmOneZ2 (lam (u₂ * v))) :=
        Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
    _ = ∑ u₁ : F, ∑ u₂ : F, if u₁ = u₂ then (Fintype.card F : ℝ) else 0 :=
        Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => hinner u₁ u₂
    _ = ∑ _u₁ : F, (Fintype.card F : ℝ) :=
        Finset.sum_congr rfl fun u₁ _ => by simp
    _ = (Fintype.card F : ℝ) ^ 2 := by simp [sq]

end ModelTransfer
