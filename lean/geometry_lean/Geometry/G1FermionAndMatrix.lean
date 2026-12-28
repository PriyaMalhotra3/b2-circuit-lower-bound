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
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section

namespace Geometry

/-! ### G1: Free-Fermion Algebra, Pascal/Hankel Matrices, and Partition Functions -/

open Finset Matrix

/-- Canonical anticommutation relations (`CAR`) in characteristic `2` (`geometry.md §3`). -/
theorem fermion_car_anticommutation :
    (∀ (i j : ℕ) (f : Finset ℕ → ZMod 2), insertOp i (insertOp j f) = insertOp j (insertOp i f)) ∧
    (∀ (i j : ℕ) (f : Finset ℕ → ZMod 2), deleteOp i (deleteOp j f) = deleteOp j (deleteOp i f)) ∧
    (∀ (i j : ℕ) (f : Finset ℕ → ZMod 2),
      deleteOp j (insertOp i f) + insertOp i (deleteOp j f) = if i = j then f else 0) := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i j f
    funext S
    by_cases hij : i = j
    · subst hij; rfl
    have hji : j ≠ i := Ne.symm hij
    simp only [insertOp, Finset.mem_erase, ne_eq, hij, hji, not_false_eq_true, true_and]
    rw [Finset.erase_right_comm]
    split_ifs <;> rfl
  · intro i j f
    funext S
    by_cases hij : i = j
    · subst hij; rfl
    have hji : j ≠ i := Ne.symm hij
    simp only [deleteOp, Finset.mem_insert, hij, hji, false_or]
    rw [Finset.insert_comm]
    split_ifs <;> rfl
  · intro i j f
    funext S
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ S
      · simp [deleteOp, insertOp, hi]
      · simp [deleteOp, insertOp, hi]
    · have hji : j ≠ i := Ne.symm hij
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [deleteOp, insertOp, hi, hj, hij, hji, Finset.erase_insert_of_ne, h2]

/-! #### Pascal matrices -/

theorem pascalMat_eq_zero {m : ℕ} {i j : Fin m} (h : i < j) : pascalMat m i j = 0 := by
  simp [pascalMat, Nat.choose_eq_zero_of_lt (show i.val < j.val from h)]

theorem pascalMat_diag (m : ℕ) (i : Fin m) : pascalMat m i i = 1 := by
  simp [pascalMat]

theorem det_pascal_submatrix_self {m k : ℕ} (I : Fin k → Fin m) (hI : StrictMono I) :
    ((pascalMat m).submatrix I I).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [pascalMat_diag]
  · intro a b hab
    exact pascalMat_eq_zero (hI (OrderDual.toDual_lt_toDual.mp hab))

theorem sum_range_choose_mul_choose (a b : ℕ) :
    ∑ r ∈ range (a + 1), a.choose r * b.choose r = (a + b).choose a := by
  rw [add_comm a b, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun r hr => ?_
  dsimp only
  rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hr), mul_comm]

theorem sum_fin_choose_mul_choose (m a b : ℕ) (ha : a < m) :
    ∑ x : Fin m, a.choose x * b.choose x = (a + b).choose a := by
  rw [Fin.sum_univ_eq_sum_range (fun x => a.choose x * b.choose x) m,
    ← sum_range_choose_mul_choose a b]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    simp only [Finset.mem_range] at hx
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

theorem pascal_mul_transpose (m : ℕ) : pascalMat m * (pascalMat m).transpose = binomMat m := by
  ext i j
  simp only [mul_apply, transpose_apply, pascalMat, binomMat]
  rw [← sum_fin_choose_mul_choose m i.val j.val i.isLt, Nat.cast_sum]
  simp only [Nat.cast_mul]

/-! #### Cauchy–Binet -/

theorem det_mul_rect {R : Type*} [CommRing R] {k m : ℕ} (A : Matrix (Fin k) (Fin m) R)
    (B : Matrix (Fin m) (Fin k) R) :
    (A * B).det =
      ∑ K : IncTuple m k, (A.submatrix id K.1).det * (B.submatrix K.1 id).det := by
  have h1 : (A * B).det = ∑ p : Fin k → Fin m, (∏ i, B (p i) i) * (A.submatrix id p).det := by
    rw [det_apply']
    simp only [mul_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [det_apply', mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [submatrix_apply, id, prod_mul_distrib]
    ring
  have he : Function.Injective
      (fun x : IncTuple m k × Equiv.Perm (Fin k) => x.1.1 ∘ x.2) := by
    rintro ⟨K, σ⟩ ⟨K', σ'⟩ h
    simp only at h
    have hK : K = K' := by
      apply Subtype.ext
      have h2 := congrArg Set.range h
      simp only [Set.range_comp, Set.range_eq_univ.mpr σ.surjective,
        Set.range_eq_univ.mpr σ'.surjective, Set.image_univ] at h2
      exact (K.2.range_inj K'.2).mp h2
    subst hK
    have hσ : σ = σ' := Equiv.ext fun i => K.2.injective (congrFun h i)
    rw [hσ]
  have hzero : ∀ p ∉ Set.range (fun x : IncTuple m k × Equiv.Perm (Fin k) => x.1.1 ∘ x.2),
      (∏ i, B (p i) i) * (A.submatrix id p).det = 0 := by
    intro p hp
    by_cases hinj : Function.Injective p
    · exfalso
      apply hp
      let s : Finset (Fin m) := Finset.univ.image p
      have hs : s.card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hex : ∀ i, ∃ j, s.orderEmbOfFin hs j = p i := by
        intro i
        have hmem : p i ∈ Set.range (s.orderEmbOfFin hs) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_univ i))
        exact hmem
      choose τ hτ using hex
      have hτinj : Function.Injective τ := by
        intro a b hab
        apply hinj
        rw [← hτ a, ← hτ b, hab]
      exact ⟨(⟨s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono⟩,
        Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)), funext hτ⟩
    · obtain ⟨a, b, hab, hne⟩ : ∃ a b, p a = p b ∧ a ≠ b := by
        by_contra hcon
        push Not at hcon
        exact hinj hcon
      rw [det_zero_of_column_eq hne (fun r => by simp [hab]), mul_zero]
  have hstep : ∀ (K : IncTuple m k) (σ : Equiv.Perm (Fin k)),
      (∏ i, B ((K.1 ∘ σ) i) i) * (A.submatrix id (K.1 ∘ σ)).det =
        (A.submatrix id K.1).det *
          (((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, B.submatrix K.1 id (σ i) i) := by
    intro K σ
    rw [show A.submatrix id (K.1 ∘ ⇑σ) = (A.submatrix id K.1).submatrix id σ from rfl,
      det_permute']
    simp only [submatrix_apply, Function.comp_apply, id]
    ring
  rw [h1, ← Fintype.sum_of_injective
    (fun x : IncTuple m k × Equiv.Perm (Fin k) => x.1.1 ∘ x.2) he
    (fun x => (∏ i, B ((x.1.1 ∘ x.2) i) i) * (A.submatrix id (x.1.1 ∘ x.2)).det)
    (fun p => (∏ i, B (p i) i) * (A.submatrix id p).det) hzero (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [det_apply' (B.submatrix K.1 id), mul_sum]
  exact Finset.sum_congr rfl fun σ _ => hstep K σ

theorem det_submatrix_mul {R : Type*} [CommRing R] {m k : ℕ} (M N : Matrix (Fin m) (Fin m) R)
    (I J : Fin k → Fin m) :
    ((M * N).submatrix I J).det =
      ∑ K : IncTuple m k, (M.submatrix I K.1).det * (N.submatrix K.1 J).det := by
  have h : (M * N).submatrix I J = M.submatrix I id * N.submatrix id J := by
    ext a b
    simp [mul_apply]
  rw [h, det_mul_rect]
  rfl

/-! #### Compound matrices -/

theorem compoundPascal_mul_transpose (m k : ℕ) :
    compoundPascal m k * (compoundPascal m k).transpose = compoundBinom m k := by
  ext I J
  simp only [mul_apply, transpose_apply, compoundPascal, compoundBinom]
  rw [← pascal_mul_transpose, det_submatrix_mul]
  refine Finset.sum_congr rfl fun K _ => ?_
  congr 1
  rw [← det_transpose ((pascalMat m).submatrix J.1 K.1), transpose_submatrix]

theorem det_pascal_submatrix_eq_zero {m k : ℕ} (I J : IncTuple m k) {a₀ : Fin k}
    (ha : I.1 a₀ < J.1 a₀) : ((pascalMat m).submatrix I.1 J.1).det = 0 := by
  rw [det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hi⟩ : ∃ i, I.1 (σ i) < J.1 i := by
    by_contra hcon
    push Not at hcon
    have hmap : Set.MapsTo σ (Finset.Ici a₀ : Set (Fin k)) (Finset.Ioi a₀ : Set (Fin k)) := by
      intro i hi
      simp only [Finset.coe_Ici, Set.mem_Ici] at hi
      simp only [Finset.coe_Ioi, Set.mem_Ioi]
      have h1 : J.1 a₀ ≤ J.1 i := J.2.monotone hi
      exact I.2.lt_iff_lt.mp (lt_of_lt_of_le ha (h1.trans (hcon i)))
    have hc := Finset.card_le_card_of_injOn σ hmap σ.injective.injOn
    rw [Fin.card_Ici, Fin.card_Ioi] at hc
    have := a₀.isLt
    omega
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ i) (pascalMat_eq_zero hi)

theorem compoundPascal_det (m k : ℕ) : (compoundPascal m k).det = 1 := by
  have hle : ∀ I J : IncTuple m k, compoundPascal m k I J ≠ 0 → ∀ a, J.1 a ≤ I.1 a := by
    intro I J h a
    by_contra hlt
    push Not at hlt
    exact h (det_pascal_submatrix_eq_zero I J hlt)
  have htri : (compoundPascal m k).transpose.BlockTriangular
      (fun I : IncTuple m k => ∑ a, (I.1 a).val) := by
    intro I J hJI
    by_contra hne
    have h1 := hle J I hne
    have h2 : ∑ a, (I.1 a).val ≤ ∑ a, (J.1 a).val :=
      Finset.sum_le_sum fun a _ => Fin.le_iff_val_le_val.mp (h1 a)
    exact absurd hJI (not_lt.mpr h2)
  rw [← det_transpose, htri.det]
  refine Finset.prod_eq_one fun n _ => ?_
  have hblk : (compoundPascal m k).transpose.toSquareBlock
      (fun I : IncTuple m k => ∑ a, (I.1 a).val) n = 1 := by
    ext ⟨I, hI⟩ ⟨J, hJ⟩
    simp only [toSquareBlock_def, of_apply, transpose_apply, one_apply]
    by_cases hIJ : I = J
    · subst hIJ
      simp [compoundPascal, det_pascal_submatrix_self I.1 I.2]
    · rw [if_neg (fun h => hIJ (congrArg Subtype.val h))]
      by_contra hne
      have h1 := hle J I hne
      apply hIJ
      have hsum : ∑ a, (I.1 a).val = ∑ a, (J.1 a).val := hI.trans hJ.symm
      have hiff := Finset.sum_eq_sum_iff_of_le
        (s := Finset.univ) (f := fun a => (I.1 a).val) (g := fun a => (J.1 a).val)
        (fun a _ => Fin.le_iff_val_le_val.mp (h1 a))
      exact Subtype.ext (funext fun a => Fin.ext (hiff.mp hsum a (Finset.mem_univ a)))
  rw [hblk, det_one]

/-- `P Pᵀ = C` (`choose(i+j, i)`) and unit determinant over `ZMod 2` for both raw matrices and
`k`-th compound minors (`geometry.md §3`). -/
theorem pascal_hankel_invertible_zmod2 :
    (∀ m : ℕ, pascalMat m * (pascalMat m).transpose = binomMat m ∧
      (pascalMat m).det = 1 ∧ (binomMat m).det = 1) ∧
    (∀ m k : ℕ, compoundPascal m k * (compoundPascal m k).transpose = compoundBinom m k ∧
      (compoundPascal m k).det = 1 ∧ (compoundBinom m k).det = 1) := by
  have hP : ∀ m : ℕ, (pascalMat m).det = 1 := fun m => by
    simpa using det_pascal_submatrix_self (m := m) id strictMono_id
  refine ⟨fun m => ⟨pascal_mul_transpose m, hP m, ?_⟩,
    fun m k => ⟨compoundPascal_mul_transpose m k, compoundPascal_det m k, ?_⟩⟩
  · rw [← pascal_mul_transpose, det_mul, det_transpose, hP, one_mul]
  · rw [← compoundPascal_mul_transpose, det_mul, det_transpose, compoundPascal_det, one_mul]

/-- Fermion level selection for prescribed consecutive binomial ratio `2^s` (`geometry.md §2`). -/
theorem fermion_level_binomial_ratio {Q : ℕ} (hQ : 2 ≤ Q) {t : ℝ}
    (ht1 : 1 / (Q : ℝ) ≤ t) (ht2 : t ≤ (Q : ℝ)) :
    ∃ b : ℕ, 1 ≤ b ∧ b < Q ∧
      (Nat.choose Q (b + 1) : ℝ) / (Nat.choose Q b : ℝ) ≤ t ∧
      (Nat.choose Q (b - 1) : ℝ) / (Nat.choose Q b : ℝ) ≤ 1 / t := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have htQ : 1 ≤ t * Q := by rwa [div_le_iff₀ hQpos] at ht1
  have hQ1 : 1 ≤ Q - 1 ∧ (Nat.choose Q (Q - 1 + 1) : ℝ) ≤ t * Nat.choose Q (Q - 1) := by
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Q), Nat.choose_self,
      Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right]
    push_cast
    linarith
  have hex : ∃ b : ℕ, 1 ≤ b ∧ (Nat.choose Q (b + 1) : ℝ) ≤ t * Nat.choose Q b := ⟨Q - 1, hQ1⟩
  have hspec := Nat.find_spec hex
  have hbQ : Nat.find hex ≤ Q - 1 := Nat.find_min' hex hQ1
  have hmin := fun c (hc : c < Nat.find hex) => Nat.find_min hex hc
  generalize Nat.find hex = b at hspec hbQ hmin
  obtain ⟨hb1, hb2⟩ := hspec
  have hcb : (0 : ℝ) < Nat.choose Q b := by exact_mod_cast Nat.choose_pos (by omega)
  refine ⟨b, hb1, by omega, ?_, ?_⟩
  · rw [div_le_iff₀ hcb]
    exact hb2
  · rw [div_le_div_iff₀ hcb htpos]
    rcases Nat.lt_or_ge b 2 with h | h
    · have hb : b = 1 := by omega
      subst hb
      simpa using ht2
    · have h3 := hmin (b - 1) (by omega)
      push Not at h3
      have h4 := h3 (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h4
      linarith

/-- Midpoint operator clipping recurrence: halving mixed differences while preserving within-row
bounds and equalizing shifted means (`geometry.md §2`). -/
theorem midpoint_clipping_recurrence (z : Fin 2 → Fin 2 → ℝ) {Mq : ℝ}
    (hrow : ∀ a : Fin 2, |z a 0 - z a 1| ≤ Mq) :
    let c : ℝ := ((z 0 0 - z 1 0) + (z 0 1 - z 1 1)) / 2
    let child0 : Fin 2 → Fin 2 → ℝ := fun a b => if a = 0 then min (z 0 b) (z 1 b + c) else z 1 b
    let child1 : Fin 2 → Fin 2 → ℝ := fun a b => if a = 0 then z 0 b else min (z 1 b) (z 0 b - c)
    let μ : ℝ := (z 0 0 + z 0 1 + z 1 0 + z 1 1) / 4
    let cRow : ℝ := ((z 0 0 + z 0 1) - (z 1 0 + z 1 1)) / 2
    (∀ a b : Fin 2, child0 a b ≤ z a b ∧ child1 a b ≤ z a b) ∧
    (∀ a : Fin 2, |child0 a 0 - child0 a 1| ≤ Mq ∧ |child1 a 0 - child1 a 1| ≤ Mq) ∧
    |(child0 0 0 - child0 1 0) - (child0 0 1 - child0 1 1)| ≤
      |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / 2 ∧
    |(child1 0 0 - child1 1 0) - (child1 0 1 - child1 1 1)| ≤
      |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / 2 ∧
    ((z 0 0 + z 0 1) / 2 - cRow / 2 = μ ∧ (z 1 0 + z 1 1) / 2 + cRow / 2 = μ) := by
  intro c child0 child1 μ cRow
  obtain ⟨h0a, h0b⟩ := abs_le.mp (hrow 0)
  obtain ⟨h1a, h1b⟩ := abs_le.mp (hrow 1)
  have hD1 := le_abs_self ((z 0 0 - z 1 0) - (z 0 1 - z 1 1))
  have hD2 := neg_abs_le ((z 0 0 - z 1 0) - (z 0 1 - z 1 1))
  have e10 : ¬ ((1 : Fin 2) = 0) := by decide
  have hc : c = ((z 0 0 - z 1 0) + (z 0 1 - z 1 1)) / 2 := rfl
  have c00 : child0 0 0 = min (z 0 0) (z 1 0 + c) := if_pos rfl
  have c01 : child0 0 1 = min (z 0 1) (z 1 1 + c) := if_pos rfl
  have c10 : ∀ b, child0 1 b = z 1 b := fun b => if_neg e10
  have d0 : ∀ b, child1 0 b = z 0 b := fun b => if_pos rfl
  have d10 : child1 1 0 = min (z 1 0) (z 0 0 - c) := if_neg e10
  have d11 : child1 1 1 = min (z 1 1) (z 0 1 - c) := if_neg e10
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [c00, d0]; exact ⟨min_le_left _ _, le_rfl⟩
    · rw [c01, d0]; exact ⟨min_le_left _ _, le_rfl⟩
    · rw [c10, d10]; exact ⟨le_rfl, min_le_left _ _⟩
    · rw [c10, d11]; exact ⟨le_rfl, min_le_left _ _⟩
  · refine Fin.forall_fin_two.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [c00, c01]
      rcases min_cases (z 0 0) (z 1 0 + c) with ⟨m1, l1⟩ | ⟨m1, l1⟩ <;>
      rcases min_cases (z 0 1) (z 1 1 + c) with ⟨m2, l2⟩ | ⟨m2, l2⟩ <;>
      rw [m1, m2, abs_le] <;> constructor <;> linarith
    · rw [d0, d0]; exact hrow 0
    · rw [c10, c10]; exact hrow 1
    · rw [d10, d11]
      rcases min_cases (z 1 0) (z 0 0 - c) with ⟨m1, l1⟩ | ⟨m1, l1⟩ <;>
      rcases min_cases (z 1 1) (z 0 1 - c) with ⟨m2, l2⟩ | ⟨m2, l2⟩ <;>
      rw [m1, m2, abs_le] <;> constructor <;> linarith
  · rw [c00, c01, c10, c10]
    rcases min_cases (z 0 0) (z 1 0 + c) with ⟨m1, l1⟩ | ⟨m1, l1⟩ <;>
    rcases min_cases (z 0 1) (z 1 1 + c) with ⟨m2, l2⟩ | ⟨m2, l2⟩ <;>
    rw [m1, m2, abs_le] <;> constructor <;> linarith
  · rw [d0, d0, d10, d11]
    rcases min_cases (z 1 0) (z 0 0 - c) with ⟨m1, l1⟩ | ⟨m1, l1⟩ <;>
    rcases min_cases (z 1 1) (z 0 1 - c) with ⟨m2, l2⟩ | ⟨m2, l2⟩ <;>
    rw [m1, m2, abs_le] <;> constructor <;> linarith
  · constructor <;> simp only [μ, cRow] <;> ring

/-- One-dimensional Hahn–Banach sublinear extension step (`geometry.md §1`). -/
theorem sublinear_extension_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) (hsub : ∀ x y : E, g (x + y) ≤ g x + g y)
    (hhom : ∀ (t : ℝ) (x : E), 0 ≤ t → g (t • x) = t * g x)
    (W : Submodule ℝ E) (f : W →ₗ[ℝ] ℝ) (hdom : ∀ y : W, f y ≤ g y.1) (w : E) :
    (∀ y₁ y₂ : W, f y₁ - g (y₁.1 - w) ≤ g (y₂.1 + w) - f y₂) ∧
    (∃ c : ℝ, ∀ (y : W) (t : ℝ), f y + t * c ≤ g (y.1 + t • w)) := by
  have key : ∀ y₁ y₂ : W, f y₁ - g (y₁.1 - w) ≤ g (y₂.1 + w) - f y₂ := by
    intro y₁ y₂
    have h1 : f y₁ + f y₂ ≤ g ((y₁ + y₂ : W) : E) := by
      rw [← map_add]
      exact hdom _
    have h2 : g ((y₁ + y₂ : W) : E) ≤ g (y₁.1 - w) + g (y₂.1 + w) := by
      have h3 := hsub (y₁.1 - w) (y₂.1 + w)
      have h4 : y₁.1 - w + (y₂.1 + w) = ((y₁ + y₂ : W) : E) := by
        rw [Submodule.coe_add]
        abel
      rwa [h4] at h3
    linarith
  refine ⟨key, ?_⟩
  have hne : (Set.range (fun y₁ : W => f y₁ - g (y₁.1 - w))).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hbdd : BddAbove (Set.range (fun y₁ : W => f y₁ - g (y₁.1 - w))) := by
    refine ⟨g ((0 : W).1 + w) - f 0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact key y 0
  refine ⟨sSup (Set.range (fun y₁ : W => f y₁ - g (y₁.1 - w))), fun y t => ?_⟩
  have hlo : ∀ y₁ : W, f y₁ - g (y₁.1 - w) ≤
      sSup (Set.range (fun y₁ : W => f y₁ - g (y₁.1 - w))) :=
    fun y₁ => le_csSup hbdd ⟨y₁, rfl⟩
  have hhi : ∀ y₂ : W, sSup (Set.range (fun y₁ : W => f y₁ - g (y₁.1 - w))) ≤
      g (y₂.1 + w) - f y₂ := by
    intro y₂
    refine csSup_le hne ?_
    rintro _ ⟨y₁, rfl⟩
    exact key y₁ y₂
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = -s := ⟨-t, by linarith, by ring⟩
    have h1 := hlo (s⁻¹ • y)
    rw [map_smul, smul_eq_mul, Submodule.coe_smul] at h1
    have hg : g (y.1 + (-s) • w) = s * g (s⁻¹ • y.1 - w) := by
      rw [← hhom s _ hs0.le]
      congr 1
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, neg_smul, sub_eq_add_neg]
    rw [hg]
    have h3 := mul_le_mul_of_nonneg_left h1 hs0.le
    have h4 : s * (s⁻¹ * f y - g (s⁻¹ • y.1 - w)) = f y - s * g (s⁻¹ • y.1 - w) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
    rw [h4] at h3
    linarith
  · simpa using hdom y
  · have h1 := hhi (t⁻¹ • y)
    rw [map_smul, smul_eq_mul, Submodule.coe_smul] at h1
    have hg : g (y.1 + t • w) = t * g (t⁻¹ • y.1 + w) := by
      rw [← hhom t _ ht.le]
      congr 1
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [hg]
    have h3 := mul_le_mul_of_nonneg_left h1 ht.le
    have h4 : t * (g (t⁻¹ • y.1 + w) - t⁻¹ * f y) = t * g (t⁻¹ • y.1 + w) - f y := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    rw [h4] at h3
    linarith

/-- Exact fermion partition product, Chernoff state-count bound `D_N(H) ≤ e^{λH} Z_N(λ)`, and
independent Fermi occupancy marginals (`geometry.md §3`). -/
theorem fermion_partition_upper_bound (N : ℕ) (H lam : ℝ) (hlam : 0 < lam) :
    (fermionPartFn N lam = ∑ I ∈ (Finset.range N).powerset, Real.exp (-lam * fermionEnergy I)) ∧
    (letI := Classical.propDecidable;
      (((Finset.range N).powerset.filter (fun I => fermionEnergy I ≤ H)).card : ℝ) ≤
        Real.exp (lam * H) * fermionPartFn N lam) ∧
    (∀ i ∈ Finset.range N,
      (∑ I ∈ (Finset.range N).powerset.filter (fun I => i ∈ I),
        Real.exp (-lam * fermionEnergy I)) / fermionPartFn N lam =
          (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹) := by
  have hterm : ∀ I : Finset ℕ, ∏ j ∈ I, Real.exp (-lam * ((j : ℝ) + 1 / 2)) =
      Real.exp (-lam * fermionEnergy I) := by
    intro I
    rw [fermionEnergy, Finset.mul_sum, Real.exp_sum]
  have hZ : fermionPartFn N lam =
      ∑ I ∈ (Finset.range N).powerset, Real.exp (-lam * fermionEnergy I) := by
    unfold fermionPartFn
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun I _ => hterm I
  have hZpos : 0 < fermionPartFn N lam := by
    unfold fermionPartFn
    exact Finset.prod_pos fun i _ => by positivity
  refine ⟨hZ, ?_, ?_⟩
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, hZ, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun I hI => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun I _ _ => by positivity)
    rw [Finset.mem_filter] at hI
    rw [← Real.exp_add]
    apply Real.one_le_exp
    nlinarith [mul_le_mul_of_nonneg_left hI.2 hlam.le]
  · intro i hi
    rw [div_eq_iff hZpos.ne']
    have hp : ∏ j ∈ Finset.range N,
        (Real.exp (-lam * ((j : ℝ) + 1 / 2)) + (if j = i then (0 : ℝ) else 1)) =
        ∑ t ∈ (Finset.range N).powerset,
          (∏ j ∈ t, Real.exp (-lam * ((j : ℝ) + 1 / 2))) *
            ∏ j ∈ Finset.range N \ t, (if j = i then (0 : ℝ) else 1) :=
      Finset.prod_add _ _ _
    have hL : ∏ j ∈ Finset.range N,
        (Real.exp (-lam * ((j : ℝ) + 1 / 2)) + (if j = i then (0 : ℝ) else 1)) =
        Real.exp (-lam * ((i : ℝ) + 1 / 2)) *
          ∏ j ∈ (Finset.range N).erase i, (1 + Real.exp (-lam * ((j : ℝ) + 1 / 2))) := by
      rw [← Finset.mul_prod_erase _ _ hi]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj), add_comm]
    have hR : ∑ t ∈ (Finset.range N).powerset,
          (∏ j ∈ t, Real.exp (-lam * ((j : ℝ) + 1 / 2))) *
            ∏ j ∈ Finset.range N \ t, (if j = i then (0 : ℝ) else 1) =
        ∑ I ∈ (Finset.range N).powerset.filter (fun I => i ∈ I),
          Real.exp (-lam * fermionEnergy I) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hterm]
      split_ifs with hit
      · rw [Finset.prod_eq_one, mul_one]
        intro j hj
        rw [if_neg]
        rintro rfl
        exact (Finset.mem_sdiff.mp hj).2 hit
      · apply mul_eq_zero_of_right
        exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hi, hit⟩) (by simp)
    have hZ' : fermionPartFn N lam = (1 + Real.exp (-lam * ((i : ℝ) + 1 / 2))) *
        ∏ j ∈ (Finset.range N).erase i, (1 + Real.exp (-lam * ((j : ℝ) + 1 / 2))) := by
      unfold fermionPartFn
      exact (Finset.mul_prod_erase _ _ hi).symm
    rw [← hR, ← hp, hL, hZ', ← mul_assoc]
    congr 1
    have he : Real.exp (-lam * ((i : ℝ) + 1 / 2)) = (Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    rw [he]
    have hpos : 0 < Real.exp (lam * ((i : ℝ) + 1 / 2)) := Real.exp_pos _
    have hmul : (1 + Real.exp (lam * ((i : ℝ) + 1 / 2))) *
        (Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹ =
        1 + (Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹ := by
      rw [add_mul, one_mul, mul_inv_cancel₀ hpos.ne', add_comm]
    rw [← hmul, inv_mul_cancel_left₀ (by positivity)]

end Geometry
