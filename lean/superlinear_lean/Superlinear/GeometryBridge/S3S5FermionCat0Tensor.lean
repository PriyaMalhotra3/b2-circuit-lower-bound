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
public import Geometry.Defs
public import Geometry.G1FermionAndMatrix
public import Geometry.G2NormedPlaneAndCat0
public import Geometry.G3OperatorAlgebraAndProof
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Geometry Bridge `§§3–5`: Free Fermions, `CAT(0)` Geometry, and Scale-1 Tensor Compactness

Formalizes `geometry.md §§3–5` reusing `Geometry.*` from `geometry_lean`:
1. `§3`: Free-fermion Wick/Laurent identity `(6)`, compound Pascal/Hankel inversion via
   `Geometry.pascal_hankel_invertible_zmod2`, partition asymptotics `log₂ D(H) ~ c √H` via
   `Geometry.fermion_partition_upper_bound`, and rank inequality `(7)`.
2. `§4`: Normed planes -> Euclidean via `Geometry.parallelogram_implies_inner_product` and
   `Geometry.rank_ineq_7_implies_dual_parallelogram`; sectors; blowup ->
   `Geometry.sector_ray_angle_implies_cat0_midpoint` -> `CAT(0)` inequalities `(8)`–`(9)`.
3. `§5`: Scale-1 tensor prices `(10)` on `Superlinear.TestSpace`, spanning-tree scale change,
   one-site extension `B(T)`, compactness proof of `(11)`, and `GeometryBridgeProp_from_S1S2`
   factored over explicit `§1–§2` Fekete/Dual/Midpoint hypotheses.
-/

@[expose] public section

namespace Superlinear.GeometryBridge

open scoped BigOperators

/-! ### Section 0: Typed `§1–§2` and Scale-`λ` Interfaces -/

/-- A spanning tree on finite vertex set `V` represented by parent edges `(v, parent v)`. -/
structure SpanningTree (V : Type*) [Fintype V] where
  root : V
  parent : V → V
  level : V → ℕ
  root_level : level root = 0
  parent_level : ∀ v : V, v ≠ root → level (parent v) < level v

/-- Total `d`-length of a spanning tree on `V`. -/
noncomputable def treeLength {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (T : SpanningTree V) : ℝ :=
  ∑ v ∈ Finset.univ.erase T.root, d v (T.parent v)

/-- Homogeneous wire inequality `(3)` on a finite metric `d` (`geometry.md §1`). -/
def SatisfiesEq3 {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) : Prop :=
  ∀ (D : V → V → ℕ) (k : ℕ) (S : Fin k → V → V → ℕ) (T : SpanningTree V),
    IsWireImpl D S →
    ∀ m : ℝ, (∀ j : Fin k, wireDot d (S j) ≤ m) →
      wireDot d D ≤ m + treeLength d T * Real.logb 2 k

/-- Scale-`λ` tensor price axioms on `PlacedTensor Y` (`geometry.md §5.1`, eq. `(10)`). -/
structure ScalePrice (Y : Type*) [PseudoMetricSpace Y]
    (P : PlacedTensor Y → ℝ) (lam : ℝ) : Prop where
  lam_pos : 0 < lam
  nonneg : ∀ T, 0 ≤ P T
  scalarOne_zero : P (scalarOne Y) = 0
  tensorProd_add : ∀ T₁ T₂, P (tensorProd T₁ T₂) = P T₁ + P T₂
  localImage_le : ∀ T₁ T₂, IsLocalImage T₁ T₂ → P T₂ ≤ P T₁
  sum_log : ∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → Y) (dim : Fin n → ℕ)
    (hdim : ∀ i, 0 < dim i)
    (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ j, ∃ a, entries j a ≠ 0)
    (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0),
    P ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ ≤
      lam * Real.logb 2 (∑ j : Fin m,
        (2 : ℝ) ^ (P ⟨n, loc, dim, hdim, entries j, hE j⟩ / lam))
  wire_dist : ∀ u v : Y, P (wireTensor u v 1) = dist u v

/-- Every `Superlinear.TestSpace` carries a scale-1 `ScalePrice`. -/
lemma testSpace_scalePrice (T : TestSpace) :
    @ScalePrice T.Carrier T.cat0.toPseudoMetricSpace T.price 1 :=
  letI := T.cat0.toPseudoMetricSpace
  { lam_pos := one_pos
    nonneg := T.price_nonneg
    scalarOne_zero := T.price_scalarOne
    tensorProd_add := T.price_tensorProd
    localImage_le := T.price_localImage
    sum_log := by
      intro m n hm loc dim hdim entries hE hSum
      simpa using T.price_sum hm loc dim hdim entries hE hSum
    wire_dist := T.wire_dist }

/-- Explicit typed `§1–§2` Fekete/Dual/Midpoint interface hypotheses needed by `§§3–5`. -/
structure S1S2Hypotheses : Prop where
  homog3_of_wireAdmissible :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : AdmissibleWireMetric V),
      SatisfiesEq3 d.distMat
  eq4_of_eq3 :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → V → ℝ),
      (∀ u v, d u v = d v u) → (∀ v, d v v = 0) →
      (∀ u v, 0 ≤ d u v) → (∀ u v w, d u w ≤ d u v + d v w) →
      SatisfiesEq3 d →
      ∀ A₀ A₁ U B₀ B₁ V' : V,
        d A₀ U = d A₀ A₁ / 2 → d U A₁ = d A₀ A₁ / 2 →
        d B₀ V' = d B₀ B₁ / 2 → d V' B₁ = d B₀ B₁ / 2 →
        d U V' ≤ (d A₀ B₀ + d A₁ B₁) / 2
  midpoint_extension_wireAdmissible :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : AdmissibleWireMetric V) (u v : V),
      ∃ d' : AdmissibleWireMetric (Option V),
        (∀ x y : V, d'.distMat (some x) (some y) = d.distMat x y) ∧
        d'.distMat (some u) none = d.distMat u v / 2 ∧
        d'.distMat none (some v) = d.distMat u v / 2
  scale1_finite_tensor_extension :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : AdmissibleWireMetric V)
      (Ts : List (PlacedTensor V)),
      ∃ P : PlacedTensor V → ℝ,
        (∀ T, 0 ≤ P T) ∧
        P (scalarOne V) = 0 ∧
        (∀ u v : V, P (wireTensor u v 1) = d.distMat u v) ∧
        (∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → tensorProd T₁ T₂ ∈ Ts →
          P (tensorProd T₁ T₂) = P T₁ + P T₂) ∧
        (∀ T₁ T₂, T₁ ∈ Ts → T₂ ∈ Ts → IsLocalImage T₁ T₂ → P T₂ ≤ P T₁) ∧
        (∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → V) (dim : Fin n → ℕ)
          (hdim : ∀ i, 0 < dim i)
          (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
          (hE : ∀ j, ∃ a, entries j a ≠ 0)
          (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0),
          (∀ j, (⟨n, loc, dim, hdim, entries j, hE j⟩ : PlacedTensor V) ∈ Ts) →
          (⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ :
            PlacedTensor V) ∈ Ts →
          P ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ ≤
            Real.logb 2 (∑ j : Fin m,
              (2 : ℝ) ^ P ⟨n, loc, dim, hdim, entries j, hE j⟩))

/-! ### Section 1A (`geometry.md §3`): Free-Fermion Identity `(6)` & 2-Term Factorization -/

/-- Basis state indicator vector `δ_S` in `Finset ℕ → ZMod 2`. -/
def fermionDelta (S : Finset ℕ) : Finset ℕ → ZMod 2 :=
  fun T => if T = S then 1 else 0

/-- Multi-mode creation operator `∏_{i ∈ A} c_i` acting on state vectors over `ZMod 2`. -/
def insertSetOp (A : Finset ℕ) (f : Finset ℕ → ZMod 2) : Finset ℕ → ZMod 2 :=
  fun S => if A ⊆ S then f (S \ A) else 0

/-- Multi-mode annihilation operator `∏_{j ∈ B} a_j` acting on state vectors over `ZMod 2`. -/
def deleteSetOp (B : Finset ℕ) (f : Finset ℕ → ZMod 2) : Finset ℕ → ZMod 2 :=
  fun S => if Disjoint B S then f (B ∪ S) else 0

lemma insertSetOp_empty (f : Finset ℕ → ZMod 2) : insertSetOp ∅ f = f := by
  funext S
  simp [insertSetOp]

lemma deleteSetOp_empty (f : Finset ℕ → ZMod 2) : deleteSetOp ∅ f = f := by
  funext S
  simp [deleteSetOp]

lemma insertSetOp_singleton (i : ℕ) : insertSetOp {i} = Geometry.insertOp i := by
  funext f S
  simp only [insertSetOp, Geometry.insertOp, Finset.singleton_subset_iff,
    Finset.sdiff_singleton_eq_erase]

lemma deleteSetOp_singleton (j : ℕ) : deleteSetOp {j} = Geometry.deleteOp j := by
  funext f S
  simp only [deleteSetOp, Geometry.deleteOp, Finset.disjoint_singleton_left,
    Finset.singleton_union]
  split_ifs <;> rfl

lemma insertSetOp_comp (A₁ A₂ : Finset ℕ) (f : Finset ℕ → ZMod 2) :
    insertSetOp A₁ (insertSetOp A₂ f) =
      if Disjoint A₁ A₂ then insertSetOp (A₁ ∪ A₂) f else 0 := by
  funext S
  by_cases hdis : Disjoint A₁ A₂
  · rw [if_pos hdis]
    simp only [insertSetOp]
    by_cases h1 : A₁ ⊆ S
    · by_cases h2 : A₂ ⊆ S \ A₁
      · have hu : A₁ ∪ A₂ ⊆ S := Finset.union_subset h1 (h2.trans Finset.sdiff_subset)
        have hsdiff : (S \ A₁) \ A₂ = S \ (A₁ ∪ A₂) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
        rw [if_pos h1, if_pos h2, if_pos hu, hsdiff]
      · have hnu : ¬ (A₁ ∪ A₂ ⊆ S) := by
          intro hu
          apply h2
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hu (Finset.mem_union_right _ hx),
            Finset.disjoint_right.mp hdis hx⟩
        rw [if_pos h1, if_neg h2, if_neg hnu]
    · have hnu : ¬ (A₁ ∪ A₂ ⊆ S) :=
        fun hu => h1 (Finset.Subset.trans Finset.subset_union_left hu)
      rw [if_neg h1, if_neg hnu]
  · rw [if_neg hdis]
    simp only [insertSetOp, Pi.zero_apply]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hdis
      exact (Finset.mem_sdiff.mp (h2 hx2)).2 hx1
    · rfl
    · rfl

lemma deleteSetOp_comp (B₁ B₂ : Finset ℕ) (f : Finset ℕ → ZMod 2) :
    deleteSetOp B₁ (deleteSetOp B₂ f) =
      if Disjoint B₁ B₂ then deleteSetOp (B₁ ∪ B₂) f else 0 := by
  funext S
  by_cases hdis : Disjoint B₁ B₂
  · rw [if_pos hdis]
    simp only [deleteSetOp]
    by_cases h1 : Disjoint B₁ S
    · by_cases h2 : Disjoint B₂ (B₁ ∪ S)
      · have hu : Disjoint (B₁ ∪ B₂) S :=
          Finset.disjoint_union_left.mpr
            ⟨h1, Finset.disjoint_of_subset_right Finset.subset_union_right h2⟩
        rw [if_pos h1, if_pos h2, if_pos hu, Finset.union_comm B₁ B₂, Finset.union_assoc]
      · have hnu : ¬ Disjoint (B₁ ∪ B₂) S := by
          intro hu
          apply h2
          exact Finset.disjoint_union_right.mpr
            ⟨hdis.symm, (Finset.disjoint_union_left.mp hu).2⟩
        rw [if_pos h1, if_neg h2, if_neg hnu]
    · have hnu : ¬ Disjoint (B₁ ∪ B₂) S :=
        fun hu => h1 ((Finset.disjoint_union_left.mp hu).1)
      rw [if_neg h1, if_neg hnu]
  · rw [if_neg hdis]
    simp only [deleteSetOp, Pi.zero_apply]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hdis
      exact Finset.disjoint_left.mp h2 hx2 (Finset.mem_union_left _ hx1)
    · rfl
    · rfl

/-- Exact multi-mode CAR Wick normal-ordering identity over `ZMod 2`. -/
theorem wick_deleteSetOp_insertSetOp (B A : Finset ℕ) (f : Finset ℕ → ZMod 2) :
    deleteSetOp B (insertSetOp A f) =
      ∑ S ∈ (A ∩ B).powerset, insertSetOp (A \ S) (deleteSetOp (B \ S) f) := by
  funext T
  rw [Finset.sum_apply]
  simp only [deleteSetOp, insertSetOp]
  by_cases hsub : A ⊆ B ∪ T
  · by_cases hBTA : B ∩ T ⊆ A
    · have h_term : ∀ S ∈ (A ∩ B).powerset,
          (if A \ S ⊆ T then if Disjoint (B \ S) (T \ (A \ S))
            then f ((B \ S) ∪ (T \ (A \ S))) else 0 else 0) =
          if (A ∩ B) \ T ⊆ S then f (((B ∪ T) \ A) ∪ (A ∩ B ∩ T)) else 0 := by
        intro S hS
        have hSAB : S ⊆ A ∩ B := Finset.mem_powerset.mp hS
        have hSA : S ⊆ A := hSAB.trans Finset.inter_subset_left
        have hSB : S ⊆ B := hSAB.trans Finset.inter_subset_right
        by_cases hAS : A \ S ⊆ T
        · have hS0 : (A ∩ B) \ T ⊆ S := by
            intro x hx
            obtain ⟨hxAB, hxT⟩ := Finset.mem_sdiff.mp hx
            by_contra hxS
            exact hxT (hAS (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hxAB).1, hxS⟩))
          have hdis : Disjoint (B \ S) (T \ (A \ S)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨hxB, hxS⟩ := Finset.mem_sdiff.mp hx1
            obtain ⟨hxT, hxAS⟩ := Finset.mem_sdiff.mp hx2
            have hxA : x ∈ A := hBTA (Finset.mem_inter.mpr ⟨hxB, hxT⟩)
            exact hxAS (Finset.mem_sdiff.mpr ⟨hxA, hxS⟩)
          have heq : (B \ S) ∪ (T \ (A \ S)) = ((B ∪ T) \ A) ∪ (A ∩ B ∩ T) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            constructor
            · rintro (⟨hxB, hxS⟩ | ⟨hxT, hxAS⟩)
              · by_cases hxA : x ∈ A
                · right
                  by_cases hxT : x ∈ T
                  · exact ⟨⟨hxA, hxB⟩, hxT⟩
                  · exfalso
                    exact hxS (hS0 (Finset.mem_sdiff.mpr
                      ⟨Finset.mem_inter.mpr ⟨hxA, hxB⟩, hxT⟩))
                · exact Or.inl ⟨Or.inl hxB, hxA⟩
              · by_cases hxA : x ∈ A
                · have hxS : x ∈ S := by
                    by_contra hxS'
                    exact hxAS ⟨hxA, hxS'⟩
                  exact Or.inr ⟨⟨hxA, hSB hxS⟩, hxT⟩
                · exact Or.inl ⟨Or.inr hxT, hxA⟩
            · rintro (⟨hxB | hxT, hxA⟩ | ⟨⟨hxA, hxB⟩, hxT⟩)
              · exact Or.inl ⟨hxB, fun hxS => hxA (hSA hxS)⟩
              · exact Or.inr ⟨hxT, fun h => hxA h.1⟩
              · by_cases hxS : x ∈ S
                · exact Or.inr ⟨hxT, fun h => h.2 hxS⟩
                · exact Or.inl ⟨hxB, hxS⟩
          rw [if_pos hAS, if_pos hdis, heq, if_pos hS0]
        · have hS0 : ¬ ((A ∩ B) \ T ⊆ S) := by
            intro hS0
            apply hAS
            intro x hx
            obtain ⟨hxA, hxS⟩ := Finset.mem_sdiff.mp hx
            rcases Finset.mem_union.mp (hsub hxA) with hxB | hxT
            · by_contra hxT
              exact hxS (hS0 (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxA, hxB⟩, hxT⟩))
            · exact hxT
          rw [if_neg hAS, if_neg hS0]
      rw [Finset.sum_congr rfl h_term]
      have hcard : (Finset.filter (fun S => (A ∩ B) \ T ⊆ S) (A ∩ B).powerset).card =
          2 ^ (A ∩ B ∩ T).card := by
        have hbij : Finset.filter (fun S => (A ∩ B) \ T ⊆ S) (A ∩ B).powerset =
            (A ∩ B ∩ T).powerset.image (fun U => ((A ∩ B) \ T) ∪ U) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
          constructor
          · rintro ⟨hSAB, hS0⟩
            refine ⟨S ∩ T, ?_, ?_⟩
            · intro x hx
              obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
              exact Finset.mem_inter.mpr ⟨hSAB hxS, hxT⟩
            · ext x
              simp only [Finset.mem_union, Finset.mem_sdiff]
              constructor
              · rintro (⟨hxAB, hxT⟩ | hxST)
                · exact hS0 (Finset.mem_sdiff.mpr ⟨hxAB, hxT⟩)
                · exact (Finset.mem_inter.mp hxST).1
              · intro hxS
                by_cases hxT : x ∈ T
                · exact Or.inr (Finset.mem_inter.mpr ⟨hxS, hxT⟩)
                · exact Or.inl ⟨hSAB hxS, hxT⟩
          · rintro ⟨U, hU, rfl⟩
            refine ⟨Finset.union_subset Finset.sdiff_subset ?_, Finset.subset_union_left⟩
            exact hU.trans Finset.inter_subset_left
        rw [hbij, Finset.card_image_of_injOn]
        · exact Finset.card_powerset _
        · intro U₁ hU₁ U₂ hU₂ heq
          have h1 := Finset.mem_powerset.mp hU₁
          have h2 := Finset.mem_powerset.mp hU₂
          ext x
          have hmem : x ∈ ((A ∩ B) \ T) ∪ U₁ ↔ x ∈ ((A ∩ B) \ T) ∪ U₂ := by
            change x ∈ (fun U => (A ∩ B) \ T ∪ U) U₁ ↔ x ∈ (fun U => (A ∩ B) \ T ∪ U) U₂
            rw [heq]
          simp only [Finset.mem_union, Finset.mem_sdiff] at hmem
          constructor
          · intro hx
            have hxT : x ∈ T := (Finset.mem_inter.mp (h1 hx)).2
            rcases hmem.mp (Or.inr hx) with ⟨_, h⟩ | hx2
            · exact absurd hxT h
            · exact hx2
          · intro hx
            have hxT : x ∈ T := (Finset.mem_inter.mp (h2 hx)).2
            rcases hmem.mpr (Or.inr hx) with ⟨_, h⟩ | hx1
            · exact absurd hxT h
            · exact hx1
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
      by_cases hBT : Disjoint B T
      · have hABT : A ∩ B ∩ T = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro h hxT
          exact Finset.disjoint_left.mp hBT h.2 hxT
        rw [hABT, Finset.card_empty, pow_zero, Nat.cast_one, one_mul, Finset.union_empty,
          if_pos hBT, if_pos hsub]
      · rw [if_neg hBT]
        have hpos : 0 < (A ∩ B ∩ T).card := by
          rw [Finset.card_pos]
          obtain ⟨x, hxB, hxT⟩ := Finset.not_disjoint_iff.mp hBT
          exact ⟨x, Finset.mem_inter.mpr
            ⟨Finset.mem_inter.mpr ⟨hBTA (Finset.mem_inter.mpr ⟨hxB, hxT⟩), hxB⟩, hxT⟩⟩
        have h2 : ((2 ^ (A ∩ B ∩ T).card : ℕ) : ZMod 2) = 0 := by
          rw [Nat.cast_pow, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_pow hpos.ne']
        rw [h2, zero_mul]
    · have hnot : ¬ Disjoint B T := fun h => hBTA (by
        intro x hx
        exact False.elim (Finset.disjoint_left.mp h (Finset.mem_inter.mp hx).1
          (Finset.mem_inter.mp hx).2))
      rw [if_neg hnot, eq_comm]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSAB : S ⊆ A ∩ B := Finset.mem_powerset.mp hS
      obtain ⟨x, hxBT, hxA⟩ := Finset.not_subset.mp hBTA
      obtain ⟨hxB, hxT⟩ := Finset.mem_inter.mp hxBT
      have hxS : x ∉ S := fun hxS => hxA (hSAB.trans Finset.inter_subset_left hxS)
      have hxAS : x ∉ A \ S := fun h => hxA (Finset.mem_sdiff.mp h).1
      have hndis : ¬ Disjoint (B \ S) (T \ (A \ S)) := by
        rw [Finset.not_disjoint_iff]
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxS⟩, Finset.mem_sdiff.mpr ⟨hxT, hxAS⟩⟩
      split_ifs <;> simp_all
  · have h_zero : ∀ S ∈ (A ∩ B).powerset,
        (if A \ S ⊆ T then if Disjoint (B \ S) (T \ (A \ S))
          then f ((B \ S) ∪ (T \ (A \ S))) else 0 else 0) = 0 := by
      intro S hS
      have hSB : S ⊆ B := (Finset.mem_powerset.mp hS).trans Finset.inter_subset_right
      have hnot : ¬ (A \ S ⊆ T) := by
        intro hAS
        apply hsub
        intro x hxA
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ (hSB hxS)
        · exact Finset.mem_union_right _ (hAS (Finset.mem_sdiff.mpr ⟨hxA, hxS⟩))
      rw [if_neg hnot, eq_comm]
    rw [Finset.sum_eq_zero h_zero]
    by_cases hBT : Disjoint B T
    · rw [if_pos hBT, if_neg hsub]
    · rw [if_neg hBT]

/-- Binomial inversion identity over `ZMod 2`: `∑_{t ≤ s} C(m, s - t) C(t + m, t) = 1`. -/
theorem fermion_binomial_zmod2_inversion (m s : ℕ) :
    ∑ t ∈ Finset.range (s + 1),
      ((Nat.choose m (s - t) * Nat.choose (t + m) t : ℕ) : ZMod 2) = 1 := by
  let P : ℕ → Polynomial (ZMod 2) := fun d =>
    ∑ t ∈ Finset.range (s + 1),
      Polynomial.C ((Nat.choose (t + d) d : ℕ) : ZMod 2) * Polynomial.X ^ t
  have hstep : ∀ d k, k ≤ s →
      ((1 + Polynomial.X) * P (d + 1)).coeff k = (P d).coeff k := by
    intro d k hk
    rw [add_mul, one_mul, Polynomial.coeff_add]
    have hPd : ∀ a (r : ℕ), r ≤ s → (P a).coeff r = ((Nat.choose (r + a) a : ℕ) : ZMod 2) := by
      intro a r hr
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single r]
      · simp
      · intro t _ htr; simp [htr.symm]
      · intro hrm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hrm
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, add_zero,
        hPd (d + 1) 0 (Nat.zero_le s), hPd d 0 (Nat.zero_le s)]
      simp
    | succ k' =>
      rw [Polynomial.coeff_X_mul, hPd (d + 1) (k' + 1) hk,
        hPd (d + 1) k' (Nat.le_of_succ_le hk), hPd d (k' + 1) hk]
      have hpas : Nat.choose (k' + 1 + (d + 1)) (d + 1) =
          Nat.choose (k' + d + 1) d + Nat.choose (k' + d + 1) (d + 1) := by
        rw [show k' + 1 + (d + 1) = (k' + d + 1) + 1 by omega,
          show k' + d + 1 = k' + (d + 1) by omega]
        exact Nat.choose_succ_succ (k' + d + 1) d
      have hpas2 : ((Nat.choose (k' + 1 + (d + 1)) (d + 1) : ℕ) : ZMod 2) =
          ((Nat.choose (k' + 1 + d) d : ℕ) : ZMod 2) +
          ((Nat.choose (k' + (d + 1)) (d + 1) : ℕ) : ZMod 2) := by
        rw [show k' + 1 + d = k' + d + 1 by omega, show k' + (d + 1) = k' + d + 1 by omega,
          hpas, Nat.cast_add]
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      rw [hpas2, add_assoc, h2, add_zero]
  have hind : ∀ d k, k ≤ s →
      ((1 + Polynomial.X) ^ d * P d).coeff k = (P 0).coeff k := by
    intro d
    induction d with
    | zero => intro k _; simp
    | succ d ih =>
      intro k hk
      rw [pow_succ, mul_assoc]
      have hpoly : ∀ (f g : Polynomial (ZMod 2)), (∀ r ≤ s, f.coeff r = g.coeff r) →
          ∀ r ≤ s, ((1 + Polynomial.X) ^ d * f).coeff r = ((1 + Polynomial.X) ^ d * g).coeff r := by
        intro f g hfg r hr
        simp only [Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp2 : p.2 ≤ r := by linarith [Finset.mem_antidiagonal.mp hp]
        rw [hfg p.2 (le_trans hp2 hr)]
      rw [hpoly ((1 + Polynomial.X) * P (d + 1)) (P d) (fun r hr => hstep d r hr) k hk]
      exact ih k hk
  have h0 : (P 0).coeff s = 1 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts.symm]
    · intro hs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) hs
  have hlhs : (P m * (1 + Polynomial.X) ^ m).coeff s =
      ∑ t ∈ Finset.range (s + 1),
        ((Nat.choose m (s - t) * Nat.choose (t + m) t : ℕ) : ZMod 2) := by
    have hexp : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ m =
        ∑ a ∈ Finset.range (m + 1),
          Polynomial.C ((Nat.choose m a : ℕ) : ZMod 2) * Polynomial.X ^ a := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [mul_comm]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun t ht => ?_
    dsimp only
    have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h1 : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ m).coeff (s - t) =
        ((Nat.choose m (s - t) : ℕ) : ZMod 2) := by
      rw [hexp, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hle : s - t ≤ m
      · rw [Finset.sum_eq_single (s - t)]
        · simp
        · intro a _ hat; simp [hat.symm]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle), Nat.cast_zero]
        refine Finset.sum_eq_zero fun a ha => ?_
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp only [ite_eq_right_iff]
        intro heq; omega
    have h2 : (P m).coeff t = ((Nat.choose (t + m) t : ℕ) : ZMod 2) := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single t]
      · simp only [↓reduceIte]
        rw [← Nat.choose_symm (Nat.le_add_left m t), Nat.add_sub_cancel]
      · intro a _ hat; simp [hat.symm]
      · intro htmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hts)) htmem
    rw [h2, h1, Nat.cast_mul, mul_comm]
  rw [mul_comm] at hlhs
  rw [← hlhs, hind m s le_rfl, h0]

/-- Single-pair truncated Laurent contraction scalar `S^{(M)}_{i,j}[z^{b₁} w^{b₂}]`. -/
def fermionPairContr (M i j : ℕ) (b₁ b₂ : ℤ) : ZMod 2 :=
  ∑ r ∈ Finset.range M,
    if b₁ = -(r : ℤ) - 1 - (i : ℤ) ∧ b₂ = (r : ℤ) - (j : ℤ) then
      ((Nat.choose (r + i) i * Nat.choose r j : ℕ) : ZMod 2)
    else 0

/-- Exact multinomial identity `C(t + i + j, i) C(t + j, j) = C(i + j, i) C(t + i + j, t)`. -/
lemma choose_mul_choose_eq (t i j : ℕ) :
    Nat.choose (t + i + j) i * Nat.choose (t + j) j =
      Nat.choose (i + j) i * Nat.choose (t + i + j) t := by
  have h1 : (t + i + j).choose i * (t + j).choose j *
        (Nat.factorial i * Nat.factorial j * Nat.factorial t) =
      (i + j).choose i * (t + i + j).choose t *
        (Nat.factorial i * Nat.factorial j * Nat.factorial t) := by
    have ha := Nat.choose_mul_factorial_mul_factorial (show i ≤ t + i + j by omega)
    have hb := Nat.choose_mul_factorial_mul_factorial (show j ≤ t + j by omega)
    have hc := Nat.choose_mul_factorial_mul_factorial (show i ≤ i + j by omega)
    have hd := Nat.choose_mul_factorial_mul_factorial (show t ≤ t + i + j by omega)
    rw [show t + i + j - i = t + j by omega] at ha
    rw [show t + j - j = t by omega] at hb
    rw [show i + j - i = j by omega] at hc
    rw [show t + i + j - t = i + j by omega] at hd
    calc (t + i + j).choose i * (t + j).choose j *
          (Nat.factorial i * Nat.factorial j * Nat.factorial t)
        = ((t + i + j).choose i * Nat.factorial i) *
          ((t + j).choose j * Nat.factorial j * Nat.factorial t) := by ring
      _ = ((t + i + j).choose i * Nat.factorial i) * (Nat.factorial (t + j)) := by rw [hb]
      _ = Nat.factorial (t + i + j) := ha
      _ = ((t + i + j).choose t * Nat.factorial t) * Nat.factorial (i + j) := by rw [← hd]
      _ = ((t + i + j).choose t * Nat.factorial t) *
          ((i + j).choose i * Nat.factorial i * Nat.factorial j) := by rw [hc]
      _ = (i + j).choose i * (t + i + j).choose t *
          (Nat.factorial i * Nat.factorial j * Nat.factorial t) := by ring
  have hpos : 0 < Nat.factorial i * Nat.factorial j * Nat.factorial t := by positivity
  exact Nat.mul_right_cancel hpos h1

/-- Single-mode free-fermion Laurent identity `(6)` (`|I| = |J| = 1`) at finite cutoff `M`. -/
theorem fermion_single_pair_laurent_id (M i j : ℕ) (s : ℤ) (hM : s.natAbs + i + j + 1 ≤ M) :
    ∑ a ∈ Finset.range (i + j + 1), ((Nat.choose (i + j) a : ℕ) : ZMod 2) *
      (fermionPairContr M i j (-s - 1 - ((i + j : ℕ) - a : ℤ)) (s - a) +
       fermionPairContr M j i (s - a) (-s - 1 - ((i + j : ℕ) - a : ℤ))) =
      ((Nat.choose (i + j) i : ℕ) : ZMod 2) := by
  have hpart : ∀ (p q : ℕ) (u : ℤ), u + (p + q + 1 : ℕ) ≤ M →
      ∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
        fermionPairContr M p q (-u - 1 - ((p + q : ℕ) - a : ℤ)) (u - a) =
      if 0 ≤ u then ((Nat.choose (p + q) p : ℕ) : ZMod 2) else 0 := by
    intro p q u hMu
    have hcontr : ∀ a ∈ Finset.range (p + q + 1),
        fermionPairContr M p q (-u - 1 - ((p + q : ℕ) - a : ℤ)) (u - a) =
        if (a : ℤ) ≤ u then
          ((Nat.choose ((u - a).toNat + p + q) p * Nat.choose ((u - a).toNat + q) q : ℕ) :
            ZMod 2)
        else 0 := by
      intro a ha
      have ha' : a ≤ p + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp only [fermionPairContr]
      by_cases hau : (a : ℤ) ≤ u
      · rw [if_pos hau]
        set t : ℕ := (u - a).toNat
        have ht : (t : ℤ) = u - a := Int.toNat_of_nonneg (sub_nonneg.mpr hau)
        have hr_lt : t + q < M := by omega
        rw [Finset.sum_eq_single (t + q)]
        · have hcond : (-u - 1 - ((p + q : ℕ) - a : ℤ) = -((t + q : ℕ) : ℤ) - 1 - p) ∧
              (u - a = ((t + q : ℕ) : ℤ) - q) := by
            push_cast
            constructor <;> linarith
          rw [if_pos hcond, show t + q + p = t + p + q by omega]
        · intro r _ hrne
          rw [if_neg]
          rintro ⟨_, h2⟩
          apply hrne
          omega
        · intro hmem; exact absurd (Finset.mem_range.mpr hr_lt) hmem
      · rw [if_neg hau]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hqr : q ≤ r
        · rw [if_neg]; rintro ⟨_, h2⟩; omega
        · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hqr)]
    have hsum_congr : ∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
          fermionPairContr M p q (-u - 1 - ((p + q : ℕ) - a : ℤ)) (u - a) =
        ∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
          (if (a : ℤ) ≤ u then
            ((Nat.choose ((u - a).toNat + p + q) p * Nat.choose ((u - a).toNat + q) q : ℕ) :
              ZMod 2)
          else 0) :=
      Finset.sum_congr rfl fun a ha => by rw [hcontr a ha]
    rw [hsum_congr]
    split_ifs with hu0
    · set n : ℕ := u.toNat
      have hn : (n : ℤ) = u := Int.toNat_of_nonneg hu0
      have hterm : ∀ a ∈ Finset.range (p + q + 1),
          ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
            (if (a : ℤ) ≤ u then
              ((Nat.choose ((u - a).toNat + p + q) p *
                Nat.choose ((u - a).toNat + q) q : ℕ) : ZMod 2)
            else 0) =
          if a ≤ n then
            ((Nat.choose (p + q) p : ℕ) : ZMod 2) *
              ((Nat.choose (p + q) (n - (n - a)) *
                Nat.choose ((n - a) + (p + q)) (n - a) : ℕ) : ZMod 2)
          else 0 := by
        intro a ha
        have ha' : a ≤ p + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases han : a ≤ n
        · have hau : (a : ℤ) ≤ u := by omega
          have hto : (u - a).toNat = n - a := by omega
          rw [if_pos hau, if_pos han, hto, choose_mul_choose_eq, Nat.sub_sub_self han]
          push_cast
          ring
        · have hau : ¬ ((a : ℤ) ≤ u) := by omega
          rw [if_neg hau, if_neg han, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      have hsum_flip : (∑ a ∈ Finset.range (p + q + 1),
          if a ≤ n then ((Nat.choose (p + q) p : ℕ) : ZMod 2) *
            ((Nat.choose (p + q) (n - (n - a)) *
              Nat.choose ((n - a) + (p + q)) (n - a) : ℕ) : ZMod 2)
          else 0) =
          ((Nat.choose (p + q) p : ℕ) : ZMod 2) *
            ∑ t ∈ Finset.range (n + 1),
              ((Nat.choose (p + q) (n - t) * Nat.choose (t + (p + q)) t : ℕ) : ZMod 2) := by
        conv_lhs => rw [← Finset.sum_filter, ← Finset.mul_sum]
        have hsub_eq : (Finset.range (p + q + 1)).filter (· ≤ n) =
            Finset.range (min (p + q + 1) (n + 1)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hsub_eq]
        by_cases hnp : n ≤ p + q
        · rw [min_eq_right (by omega)]
          congr 1
          refine Finset.sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
          · intro a₁ ha₁ a₂ ha₂ h
            simp only [Finset.mem_range] at ha₁ ha₂
            omega
          · intro t ht
            simp only [Finset.mem_range] at ht
            exact ⟨n - t,
              Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le n t) (Nat.lt_succ_self n)),
              by omega⟩
          · intro a _; rw [Nat.cast_mul]
        · rw [min_eq_left (by omega)]
          have hsplit : Finset.range (n + 1) =
              Finset.range (n - (p + q)) ∪
                (Finset.range (n + 1) \ Finset.range (n - (p + q))) := by
            ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_sdiff]; omega
          have hdisj : Disjoint (Finset.range (n - (p + q)))
              (Finset.range (n + 1) \ Finset.range (n - (p + q))) := disjoint_sdiff_self_right
          conv_rhs => rw [hsplit, Finset.sum_union hdisj]
          have hzero : ∀ t ∈ Finset.range (n - (p + q)),
              ((Nat.choose (p + q) (n - t) * Nat.choose (t + (p + q)) t : ℕ) : ZMod 2) = 0 := by
            intro t ht
            have hlt : p + q < n - t := by
              have := Finset.mem_range.mp ht
              omega
            rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, Nat.cast_zero]
          rw [Finset.sum_eq_zero hzero, zero_add]
          congr 1
          refine Finset.sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_sdiff, Finset.mem_range] at ha ⊢
            omega
          · intro a₁ ha₁ a₂ ha₂ h
            simp only [Finset.mem_range] at ha₁ ha₂
            omega
          · intro t ht
            simp only [Finset.mem_sdiff, Finset.mem_range] at ht ⊢
            exact ⟨n - t, by omega, by omega⟩
          · intro a _
            rw [Nat.cast_mul]
      rw [hsum_flip, fermion_binomial_zmod2_inversion, mul_one]
    · refine Finset.sum_eq_zero fun a ha => ?_
      rw [if_neg (by omega), mul_zero]
  have h1 := hpart i j s (by have := Int.le_natAbs (a := s); omega)
  have h2_eq : ∑ a ∈ Finset.range (i + j + 1), ((Nat.choose (i + j) a : ℕ) : ZMod 2) *
        fermionPairContr M j i (s - a) (-s - 1 - ((i + j : ℕ) - a : ℤ)) =
      ∑ a' ∈ Finset.range (j + i + 1), ((Nat.choose (j + i) a' : ℕ) : ZMod 2) *
        fermionPairContr M j i (-(-s - 1) - 1 - ((j + i : ℕ) - a' : ℤ)) ((-s - 1) - a') := by
    rw [add_comm j i]
    refine Finset.sum_bij (fun a _ => i + j - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_range] at ha₁ ha₂; omega
    · intro a' ha'
      simp only [Finset.mem_range] at ha'
      exact ⟨i + j - a', Finset.mem_range.mpr (by omega), by omega⟩
    · intro a ha
      have ha' : a ≤ i + j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Nat.choose_symm ha']
      congr 2
      · push_cast [ha']; ring
      · push_cast [ha']; ring
  have h2 := hpart j i (-s - 1)
    (by have := Int.le_natAbs (a := -s); rw [Int.natAbs_neg] at this; omega)
  have hsum : ∑ a ∈ Finset.range (i + j + 1), ((Nat.choose (i + j) a : ℕ) : ZMod 2) *
      (fermionPairContr M i j (-s - 1 - ((i + j : ℕ) - a : ℤ)) (s - a) +
       fermionPairContr M j i (s - a) (-s - 1 - ((i + j : ℕ) - a : ℤ))) =
      (∑ a ∈ Finset.range (i + j + 1), ((Nat.choose (i + j) a : ℕ) : ZMod 2) *
        fermionPairContr M i j (-s - 1 - ((i + j : ℕ) - a : ℤ)) (s - a)) +
      (∑ a ∈ Finset.range (i + j + 1), ((Nat.choose (i + j) a : ℕ) : ZMod 2) *
        fermionPairContr M j i (s - a) (-s - 1 - ((i + j : ℕ) - a : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum, h1, h2_eq, h2, show j + i = i + j by omega,
    show Nat.choose (i + j) j = Nat.choose (i + j) i by
      rw [← Nat.choose_symm (Nat.le_add_left j i), Nat.add_sub_cancel]]
  by_cases hs : 0 ≤ s
  · have hns : ¬ (0 ≤ -s - 1) := by omega
    rw [if_pos hs, if_neg hns, add_zero]
  · have hns : 0 ≤ -s - 1 := by omega
    rw [if_neg hs, if_pos hns, zero_add]

/-- Cleared single-pair polynomial identity: `(z + w)^{p + q + 1} S^{(M)}_{p,q}(z, w)` equals
`C(p + q, p)` at `(0, 0)` and vanishes at all `(d₁, d₂) ≠ (0, 0)` with `d₂ < M - (p + 2q + 1)`. -/
lemma fermion_single_pair_laurent_cleared_part (M p q : ℕ) (d₁ d₂ : ℤ)
    (hM : d₂ + (p + q + 2 : ℕ) ≤ M) :
    ∑ a ∈ Finset.range (p + q + 2), ((Nat.choose (p + q + 1) a : ℕ) : ZMod 2) *
      fermionPairContr M p q (d₁ - ((p + q + 1 : ℕ) - a : ℤ)) (d₂ - a) =
    if d₁ = 0 ∧ d₂ = 0 then ((Nat.choose (p + q) p : ℕ) : ZMod 2) else 0 := by
  have hpart : ∀ (u : ℤ), u + (p + q + 1 : ℕ) ≤ M →
      ∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
        fermionPairContr M p q (-u - 1 - ((p + q : ℕ) - a : ℤ)) (u - a) =
      if 0 ≤ u then ((Nat.choose (p + q) p : ℕ) : ZMod 2) else 0 := by
    intro u hMu
    have hcontr : ∀ a ∈ Finset.range (p + q + 1),
        fermionPairContr M p q (-u - 1 - ((p + q : ℕ) - a : ℤ)) (u - a) =
        if (a : ℤ) ≤ u then
          ((Nat.choose ((u - a).toNat + p + q) p * Nat.choose ((u - a).toNat + q) q : ℕ) :
            ZMod 2)
        else 0 := by
      intro a _
      simp only [fermionPairContr]
      by_cases hau : (a : ℤ) ≤ u
      · rw [if_pos hau]
        set t : ℕ := (u - a).toNat
        have ht : (t : ℤ) = u - a := Int.toNat_of_nonneg (sub_nonneg.mpr hau)
        have hr_lt : t + q < M := by omega
        rw [Finset.sum_eq_single (t + q)]
        · have hcond : (-u - 1 - ((p + q : ℕ) - a : ℤ) = -((t + q : ℕ) : ℤ) - 1 - p) ∧
              (u - a = ((t + q : ℕ) : ℤ) - q) := by
            push_cast; constructor <;> linarith
          rw [if_pos hcond, show t + q + p = t + p + q by omega]
        · intro r _ hrne; rw [if_neg]; rintro ⟨_, h2⟩; apply hrne; omega
        · intro hmem; exact absurd (Finset.mem_range.mpr hr_lt) hmem
      · rw [if_neg hau]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hqr : q ≤ r
        · rw [if_neg]; rintro ⟨_, h2⟩; omega
        · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hqr)]
    have hsum_congr : ∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
          fermionPairContr M p q (-u - 1 - ((p + q : ℕ) - a : ℤ)) (u - a) =
        ∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
          (if (a : ℤ) ≤ u then
            ((Nat.choose ((u - a).toNat + p + q) p * Nat.choose ((u - a).toNat + q) q : ℕ) :
              ZMod 2)
          else 0) :=
      Finset.sum_congr rfl fun a ha => by rw [hcontr a ha]
    rw [hsum_congr]
    split_ifs with hu0
    · set n : ℕ := u.toNat
      have hn : (n : ℤ) = u := Int.toNat_of_nonneg hu0
      have hterm : ∀ a ∈ Finset.range (p + q + 1),
          ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
            (if (a : ℤ) ≤ u then
              ((Nat.choose ((u - a).toNat + p + q) p *
                Nat.choose ((u - a).toNat + q) q : ℕ) : ZMod 2)
            else 0) =
          if a ≤ n then
            ((Nat.choose (p + q) p : ℕ) : ZMod 2) *
              ((Nat.choose (p + q) (n - (n - a)) *
                Nat.choose ((n - a) + (p + q)) (n - a) : ℕ) : ZMod 2)
          else 0 := by
        intro a _
        by_cases han : a ≤ n
        · have hau : (a : ℤ) ≤ u := by omega
          have hto : (u - a).toNat = n - a := by omega
          rw [if_pos hau, if_pos han, hto, choose_mul_choose_eq, Nat.sub_sub_self han]
          push_cast; ring
        · have hau : ¬ ((a : ℤ) ≤ u) := by omega
          rw [if_neg hau, if_neg han, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      have hsum_flip : (∑ a ∈ Finset.range (p + q + 1),
          if a ≤ n then ((Nat.choose (p + q) p : ℕ) : ZMod 2) *
            ((Nat.choose (p + q) (n - (n - a)) *
              Nat.choose ((n - a) + (p + q)) (n - a) : ℕ) : ZMod 2)
          else 0) =
          ((Nat.choose (p + q) p : ℕ) : ZMod 2) *
            ∑ t ∈ Finset.range (n + 1),
              ((Nat.choose (p + q) (n - t) * Nat.choose (t + (p + q)) t : ℕ) : ZMod 2) := by
        conv_lhs => rw [← Finset.sum_filter, ← Finset.mul_sum]
        have hsub_eq : (Finset.range (p + q + 1)).filter (· ≤ n) =
            Finset.range (min (p + q + 1) (n + 1)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hsub_eq]
        by_cases hnp : n ≤ p + q
        · rw [min_eq_right (by omega)]
          congr 1
          refine Finset.sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
          · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_range] at ha₁ ha₂; omega
          · intro t ht
            simp only [Finset.mem_range] at ht
            exact ⟨n - t,
              Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le n t) (Nat.lt_succ_self n)),
              by omega⟩
          · intro a _; rw [Nat.cast_mul]
        · rw [min_eq_left (by omega)]
          have hsplit : Finset.range (n + 1) =
              Finset.range (n - (p + q)) ∪
                (Finset.range (n + 1) \ Finset.range (n - (p + q))) := by
            ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_sdiff]; omega
          have hdisj : Disjoint (Finset.range (n - (p + q)))
              (Finset.range (n + 1) \ Finset.range (n - (p + q))) := disjoint_sdiff_self_right
          conv_rhs => rw [hsplit, Finset.sum_union hdisj]
          have hzero : ∀ t ∈ Finset.range (n - (p + q)),
              ((Nat.choose (p + q) (n - t) * Nat.choose (t + (p + q)) t : ℕ) : ZMod 2) = 0 := by
            intro t ht
            have hlt : p + q < n - t := by have := Finset.mem_range.mp ht; omega
            rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, Nat.cast_zero]
          rw [Finset.sum_eq_zero hzero, zero_add]
          congr 1
          refine Finset.sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_sdiff, Finset.mem_range] at ha ⊢; omega
          · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_range] at ha₁ ha₂; omega
          · intro t ht; simp only [Finset.mem_sdiff, Finset.mem_range] at ht ⊢
            exact ⟨n - t, by omega, by omega⟩
          · intro a _; rw [Nat.cast_mul]
      rw [hsum_flip, fermion_binomial_zmod2_inversion, mul_one]
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg (by omega), mul_zero]
  by_cases hsum0 : d₁ + d₂ = 0
  · have hd1 : d₁ = -d₂ := eq_neg_of_add_eq_zero_left hsum0
    subst hd1
    have hsplit_pascal : ∑ a ∈ Finset.range (p + q + 2), ((Nat.choose (p + q + 1) a : ℕ) : ZMod 2) *
          fermionPairContr M p q (-d₂ - ((p + q + 1 : ℕ) - a : ℤ)) (d₂ - a) =
        (∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
          fermionPairContr M p q (-d₂ - 1 - ((p + q : ℕ) - a : ℤ)) (d₂ - a)) +
        (∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
          fermionPairContr M p q (-(d₂ - 1) - 1 - ((p + q : ℕ) - a : ℤ)) ((d₂ - 1) - a)) := by
      let f : ℕ → ZMod 2 := fun a =>
        fermionPairContr M p q (-d₂ - ((p + q + 1 : ℕ) - a : ℤ)) (d₂ - a)
      have hf0 : ∀ a ∈ Finset.range (p + q + 1),
          fermionPairContr M p q (-d₂ - 1 - ((p + q : ℕ) - a : ℤ)) (d₂ - a) = f a := by
        intro a ha
        have ha' : a ≤ p + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp only [f]; congr 1; push_cast [ha']; ring
      have hf1 : ∀ a ∈ Finset.range (p + q + 1),
          fermionPairContr M p q (-(d₂ - 1) - 1 - ((p + q : ℕ) - a : ℤ)) ((d₂ - 1) - a) =
            f (a + 1) := by
        intro a ha
        have ha' : a ≤ p + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp only [f]; congr 1 <;> (push_cast [ha']; ring)
      have hR1 : (∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
            fermionPairContr M p q (-d₂ - 1 - ((p + q : ℕ) - a : ℤ)) (d₂ - a)) =
          ∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) * f a :=
        Finset.sum_congr rfl fun a ha => by rw [hf0 a ha]
      have hR2 : (∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) *
            fermionPairContr M p q (-(d₂ - 1) - 1 - ((p + q : ℕ) - a : ℤ)) ((d₂ - 1) - a)) =
          ∑ a ∈ Finset.range (p + q + 1), ((Nat.choose (p + q) a : ℕ) : ZMod 2) * f (a + 1) :=
        Finset.sum_congr rfl fun a ha => by rw [hf1 a ha]
      change (∑ a ∈ Finset.range (p + q + 2),
          ((Nat.choose (p + q + 1) a : ℕ) : ZMod 2) * f a) = _
      rw [hR1, hR2]
      rw [Finset.sum_range_succ' _ (p + q + 1), Nat.choose_zero_right, Nat.cast_one, one_mul]
      have hmid : (∑ a ∈ Finset.range (p + q + 1),
          ((Nat.choose (p + q + 1) (a + 1) : ℕ) : ZMod 2) * f (a + 1)) =
          (∑ a ∈ Finset.range (p + q),
            ((Nat.choose (p + q) (a + 1) : ℕ) : ZMod 2) * f (a + 1)) +
          (∑ a ∈ Finset.range (p + q),
            ((Nat.choose (p + q) a : ℕ) : ZMod 2) * f (a + 1)) +
          f (p + q + 1) := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [hmid]
      have hfront : ∑ a ∈ Finset.range (p + q + 1),
          ((Nat.choose (p + q) a : ℕ) : ZMod 2) * f a =
          f 0 + ∑ a ∈ Finset.range (p + q),
            ((Nat.choose (p + q) (a + 1) : ℕ) : ZMod 2) * f (a + 1) := by
        rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm]
      have hback : ∑ a ∈ Finset.range (p + q + 1),
          ((Nat.choose (p + q) a : ℕ) : ZMod 2) * f (a + 1) =
          (∑ a ∈ Finset.range (p + q),
            ((Nat.choose (p + q) a : ℕ) : ZMod 2) * f (a + 1)) +
            f (p + q + 1) := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
      rw [hfront, hback]
      ring
    rw [hsplit_pascal, hpart d₂ (by omega), hpart (d₂ - 1) (by omega)]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    by_cases hd2 : d₂ = 0
    · subst hd2; simp
    · have hne : ¬ (-d₂ = 0 ∧ d₂ = 0) := fun h => hd2 h.2
      rw [if_neg hne]
      by_cases hpos : 0 < d₂
      · rw [if_pos (by omega), if_pos (by omega), h2]
      · rw [if_neg (by omega), if_neg (by omega), add_zero]
  · have hne : ¬ (d₁ = 0 ∧ d₂ = 0) := fun h => hsum0 (by rw [h.1, h.2]; ring)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' : a ≤ p + q + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h0 : fermionPairContr M p q (d₁ - ((p + q + 1 : ℕ) - a : ℤ)) (d₂ - a) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hsum0
      have hadd : d₁ - ((p + q + 1 : ℕ) - a : ℤ) + (d₂ - a) =
          -(r : ℤ) - 1 - p + ((r : ℤ) - q) := by rw [h1, h2]
      push_cast [ha'] at hadd
      linarith
    rw [h0, mul_zero]

/-- Normal-ordered `c`-word `∏_{i ∈ K} c_{r(i)}` via sorted `List.foldr`. -/
noncomputable def cWord (K : Finset ℕ) (r : ℕ → ℕ) (f : Finset ℕ → ZMod 2) : Finset ℕ → ZMod 2 :=
  (K.sort (· ≤ ·)).foldr (fun i g => Geometry.insertOp (r i) g) f

/-- Normal-ordered `a`-word `∏_{i ∈ K} a_{r(i)}` via sorted `List.foldr`. -/
noncomputable def aWord (K : Finset ℕ) (r : ℕ → ℕ) (f : Finset ℕ → ZMod 2) : Finset ℕ → ZMod 2 :=
  (K.sort (· ≤ ·)).foldr (fun i g => Geometry.deleteOp (r i) g) f

lemma foldr_insertOp_perm (r : ℕ → ℕ) {L₁ L₂ : List ℕ} (h : L₁.Perm L₂)
    (f : Finset ℕ → ZMod 2) :
    L₁.foldr (fun i g => Geometry.insertOp (r i) g) f =
      L₂.foldr (fun i g => Geometry.insertOp (r i) g) f := by
  induction h generalizing f with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons]; rw [ih]
  | swap x y l =>
    simp only [List.foldr_cons]
    exact Geometry.fermion_car_anticommutation.1 (r y) (r x) _
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

lemma foldr_deleteOp_perm (r : ℕ → ℕ) {L₁ L₂ : List ℕ} (h : L₁.Perm L₂)
    (f : Finset ℕ → ZMod 2) :
    L₁.foldr (fun i g => Geometry.deleteOp (r i) g) f =
      L₂.foldr (fun i g => Geometry.deleteOp (r i) g) f := by
  induction h generalizing f with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons]; rw [ih]
  | swap x y l =>
    simp only [List.foldr_cons]
    exact Geometry.fermion_car_anticommutation.2.1 (r y) (r x) _
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

lemma cWord_empty (r : ℕ → ℕ) (f : Finset ℕ → ZMod 2) : cWord ∅ r f = f := by
  simp [cWord]

lemma aWord_empty (r : ℕ → ℕ) (f : Finset ℕ → ZMod 2) : aWord ∅ r f = f := by
  simp [aWord]

lemma cWord_insert {i : ℕ} {K : Finset ℕ} (hi : i ∉ K) (r : ℕ → ℕ) (f : Finset ℕ → ZMod 2) :
    cWord (insert i K) r f = Geometry.insertOp (r i) (cWord K r f) := by
  unfold cWord
  have hperm : ((insert i K).sort (· ≤ ·)).Perm (i :: K.sort (· ≤ ·)) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) ?_ ?_
    · exact List.nodup_cons.mpr ⟨by simp [hi], Finset.sort_nodup _ _⟩
    · ext a; simp
  exact foldr_insertOp_perm r hperm f

lemma aWord_insert {i : ℕ} {K : Finset ℕ} (hi : i ∉ K) (r : ℕ → ℕ) (f : Finset ℕ → ZMod 2) :
    aWord (insert i K) r f = Geometry.deleteOp (r i) (aWord K r f) := by
  unfold aWord
  have hperm : ((insert i K).sort (· ≤ ·)).Perm (i :: K.sort (· ≤ ·)) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) ?_ ?_
    · exact List.nodup_cons.mpr ⟨by simp [hi], Finset.sort_nodup _ _⟩
    · ext a; simp
  exact foldr_deleteOp_perm r hperm f

/-- Energy shift of `Geometry.insertOp`: maps `δ_γ` to `δ_{insert r γ}` (if `r ∉ γ`) or `0`. -/
lemma insertOp_fermionDelta (r : ℕ) (γ : Finset ℕ) :
    Geometry.insertOp r (fermionDelta γ) =
      if r ∉ γ then fermionDelta (insert r γ) else 0 := by
  funext β
  by_cases hrγ : r ∈ γ
  · rw [if_neg (not_not.mpr hrγ)]
    simp only [Geometry.insertOp, fermionDelta, Pi.zero_apply]
    by_cases hrβ : r ∈ β
    · have hne : β.erase r ≠ γ := fun h => Finset.notMem_erase r β (h ▸ hrγ)
      rw [if_pos hrβ, if_neg hne]
    · rw [if_neg hrβ]
  · rw [if_pos hrγ]
    simp only [Geometry.insertOp, fermionDelta]
    by_cases hrβ : r ∈ β
    · rw [if_pos hrβ]
      by_cases heq : β.erase r = γ
      · have hβ : β = insert r γ := (Finset.insert_erase hrβ).symm.trans (congrArg (insert r) heq)
        rw [if_pos heq, if_pos hβ]
      · have hne : β ≠ insert r γ := fun h => heq (by rw [h, Finset.erase_insert hrγ])
        rw [if_neg heq, if_neg hne]
    · rw [if_neg hrβ]
      have hne : β ≠ insert r γ := fun h => hrβ (h ▸ Finset.mem_insert_self r γ)
      rw [if_neg hne]

/-- Energy shift of `Geometry.deleteOp`: maps `δ_γ` to `δ_{γ.erase r}` (if `r ∈ γ`) or `0`. -/
lemma deleteOp_fermionDelta (r : ℕ) (γ : Finset ℕ) :
    Geometry.deleteOp r (fermionDelta γ) =
      if r ∈ γ then fermionDelta (γ.erase r) else 0 := by
  funext β
  by_cases hrγ : r ∈ γ
  · rw [if_pos hrγ]
    simp only [Geometry.deleteOp, fermionDelta]
    by_cases hrβ : r ∈ β
    · rw [if_pos hrβ]
      have hne : β ≠ γ.erase r := fun h => (Finset.notMem_erase r γ) (h ▸ hrβ)
      rw [if_neg hne]
    · rw [if_neg hrβ]
      by_cases heq : insert r β = γ
      · have hβ : β = γ.erase r := by rw [← heq, Finset.erase_insert hrβ]
        rw [if_pos heq, if_pos hβ]
      · have hne : β ≠ γ.erase r := fun h => heq (by rw [h, Finset.insert_erase hrγ])
        rw [if_neg heq, if_neg hne]
  · rw [if_neg hrγ]
    simp only [Geometry.deleteOp, fermionDelta, Pi.zero_apply]
    by_cases hrβ : r ∈ β
    · rw [if_pos hrβ]
    · rw [if_neg hrβ]
      have hne : insert r β ≠ γ := fun h => hrγ (h ▸ Finset.mem_insert_self r β)
      rw [if_neg hne]

/-- `ZMod 2`-linear operator space on `Finset ℕ → ZMod 2`. -/
abbrev FermionEnd := Module.End (ZMod 2) (Finset ℕ → ZMod 2)

/-- Linear lift of `Geometry.insertOp r` to `FermionEnd`. -/
def insertLin (r : ℕ) : FermionEnd where
  toFun := Geometry.insertOp r
  map_add' f g := by funext S; simp only [Geometry.insertOp, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c f := by
    funext S; simp only [Geometry.insertOp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Linear lift of `Geometry.deleteOp r` to `FermionEnd`. -/
def deleteLin (r : ℕ) : FermionEnd where
  toFun := Geometry.deleteOp r
  map_add' f g := by funext S; simp only [Geometry.deleteOp, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c f := by
    funext S; simp only [Geometry.deleteOp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Mode-`z^b` creation component of `ψ_i(z)` truncated to modes `< M`. -/
def psiCOp (M i : ℕ) (b : ℤ) : FermionEnd :=
  if _h : 0 ≤ b ∧ b.toNat + i < M then
    ((Nat.choose (b.toNat + i) i : ℕ) : ZMod 2) • insertLin (b.toNat + i)
  else 0

/-- Mode-`z^b` annihilation component of `ψ_i(z)` truncated to modes `< M`. -/
def psiAOp (M i : ℕ) (b : ℤ) : FermionEnd :=
  if _h : b < 0 ∧ i ≤ (-b - 1).toNat ∧ (-b - 1).toNat - i < M then
    ((Nat.choose (-b - 1).toNat i : ℕ) : ZMod 2) • deleteLin ((-b - 1).toNat - i)
  else 0

lemma psiCOp_comm (M i₁ i₂ : ℕ) (b₁ b₂ : ℤ) :
    psiCOp M i₁ b₁ * psiCOp M i₂ b₂ = psiCOp M i₂ b₂ * psiCOp M i₁ b₁ := by
  unfold psiCOp
  split_ifs
  · ext f S
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.map_smul, Pi.smul_apply,
      smul_eq_mul]
    have hcomm := congrFun (Geometry.fermion_car_anticommutation.1 (b₁.toNat + i₁)
      (b₂.toNat + i₂) f) S
    change _ * (_ * Geometry.insertOp (b₁.toNat + i₁) (Geometry.insertOp (b₂.toNat + i₂) f) S) =
      _ * (_ * Geometry.insertOp (b₂.toNat + i₂) (Geometry.insertOp (b₁.toNat + i₁) f) S)
    rw [hcomm]
    ring
  · simp
  · simp
  · rfl

lemma psiAOp_comm (M i₁ i₂ : ℕ) (b₁ b₂ : ℤ) :
    psiAOp M i₁ b₁ * psiAOp M i₂ b₂ = psiAOp M i₂ b₂ * psiAOp M i₁ b₁ := by
  unfold psiAOp
  split_ifs
  · ext f S
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.map_smul, Pi.smul_apply,
      smul_eq_mul]
    have hcomm := congrFun (Geometry.fermion_car_anticommutation.2.1 ((-b₁ - 1).toNat - i₁)
      ((-b₂ - 1).toNat - i₂) f) S
    change _ * (_ * Geometry.deleteOp ((-b₁ - 1).toNat - i₁)
      (Geometry.deleteOp ((-b₂ - 1).toNat - i₂) f) S) =
      _ * (_ * Geometry.deleteOp ((-b₂ - 1).toNat - i₂)
      (Geometry.deleteOp ((-b₁ - 1).toNat - i₁) f) S)
    rw [hcomm]
    ring
  · simp
  · simp
  · rfl

lemma psiAOp_psiCOp_anticomm (M i j : ℕ) (b₁ b₂ : ℤ) :
    psiAOp M i b₁ * psiCOp M j b₂ + psiCOp M j b₂ * psiAOp M i b₁ =
      fermionPairContr M i j b₁ b₂ • 1 := by
  ext f S
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.smul_apply, smul_eq_mul]
  unfold psiAOp psiCOp fermionPairContr
  by_cases h1 : b₁ < 0 ∧ i ≤ (-b₁ - 1).toNat ∧ (-b₁ - 1).toNat - i < M
  · by_cases h2 : 0 ≤ b₂ ∧ b₂.toNat + j < M
    · rw [dif_pos h1, dif_pos h2]
      set r₁ := (-b₁ - 1).toNat - i
      set r₂ := b₂.toNat + j
      have hc := congrFun (Geometry.fermion_car_anticommutation.2.2 r₂ r₁ f) S
      simp only [Pi.add_apply] at hc
      have hLHS :
          ((((Nat.choose (-b₁ - 1).toNat i : ℕ) : ZMod 2) • deleteLin r₁)
              ((((Nat.choose r₂ j : ℕ) : ZMod 2) • insertLin r₂) f) +
            (((Nat.choose r₂ j : ℕ) : ZMod 2) • insertLin r₂)
              ((((Nat.choose (-b₁ - 1).toNat i : ℕ) : ZMod 2) • deleteLin r₁) f)) S =
          ((Nat.choose (-b₁ - 1).toNat i : ℕ) : ZMod 2) *
            ((Nat.choose r₂ j : ℕ) : ZMod 2) *
            (Geometry.deleteOp r₁ (Geometry.insertOp r₂ f) S +
              Geometry.insertOp r₂ (Geometry.deleteOp r₁ f) S) := by
        simp only [Pi.add_apply, LinearMap.smul_apply, LinearMap.map_smul, Pi.smul_apply,
          smul_eq_mul]
        change _ * (_ * Geometry.deleteOp r₁ (Geometry.insertOp r₂ f) S) +
          _ * (_ * Geometry.insertOp r₂ (Geometry.deleteOp r₁ f) S) = _
        ring
      rw [hLHS, hc]
      by_cases heq : r₁ = r₂
      · rw [if_pos heq.symm]
        have hr2M : r₂ < M := h2.2
        have hrsum : ∑ r ∈ Finset.range M,
            (if b₁ = -(r : ℤ) - 1 - i ∧ b₂ = (r : ℤ) - j then
              ((Nat.choose (r + i) i * Nat.choose r j : ℕ) : ZMod 2) else 0) =
            ((Nat.choose (r₂ + i) i * Nat.choose r₂ j : ℕ) : ZMod 2) := by
          rw [Finset.sum_eq_single r₂]
          · have hcond : b₁ = -(r₂ : ℤ) - 1 - i ∧ b₂ = (r₂ : ℤ) - j := by
              constructor <;> omega
            rw [if_pos hcond]
          · intro r _ hrne; rw [if_neg]; rintro ⟨_, hb2⟩; apply hrne; omega
          · intro hmem; exact absurd (Finset.mem_range.mpr hr2M) hmem
        rw [hrsum]
        have hidx1 : (-b₁ - 1).toNat = r₂ + i := by omega
        rw [hidx1, Nat.cast_mul]
      · rw [if_neg (Ne.symm heq), Pi.zero_apply, mul_zero]
        have hrsum : ∑ r ∈ Finset.range M,
            (if b₁ = -(r : ℤ) - 1 - i ∧ b₂ = (r : ℤ) - j then
              ((Nat.choose (r + i) i * Nat.choose r j : ℕ) : ZMod 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [if_neg]
          rintro ⟨hb1, hb2⟩
          apply heq
          omega
        rw [hrsum, zero_mul]
    · rw [dif_pos h1, dif_neg h2]
      simp only [LinearMap.zero_apply, Pi.zero_apply, LinearMap.map_zero, add_zero]
      have hrsum : ∑ r ∈ Finset.range M,
          (if b₁ = -(r : ℤ) - 1 - i ∧ b₂ = (r : ℤ) - j then
            ((Nat.choose (r + i) i * Nat.choose r j : ℕ) : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrM : r < M := Finset.mem_range.mp hr
        by_cases hjr : j ≤ r
        · rw [if_neg]; rintro ⟨_, hb2⟩; apply h2; omega
        · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjr)]
      rw [hrsum, zero_mul]
  · rw [dif_neg h1]
    simp only [LinearMap.zero_apply, Pi.zero_apply, LinearMap.map_zero, add_zero]
    have hrsum : ∑ r ∈ Finset.range M,
        (if b₁ = -(r : ℤ) - 1 - i ∧ b₂ = (r : ℤ) - j then
          ((Nat.choose (r + i) i * Nat.choose r j : ℕ) : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrM : r < M := Finset.mem_range.mp hr
      rw [if_neg]
      rintro ⟨hb1, _⟩
      apply h1
      omega
    rw [hrsum, zero_mul]

/-- Support bound on exponents for `psiCOp` and `psiAOp`: both vanish outside `[-M - i, M]`. -/
lemma psiOp_support_zero {M i : ℕ} {e : ℤ} (he : e ∉ Finset.Icc (-(M : ℤ) - i) (M : ℤ)) :
    psiCOp M i e = 0 ∧ psiAOp M i e = 0 := by
  simp only [Finset.mem_Icc, not_and, not_le] at he
  constructor
  · unfold psiCOp
    rw [dif_neg]
    rintro ⟨h0, hM⟩
    have : (M : ℤ) < e := he (by omega)
    omega
  · unfold psiAOp
    rw [dif_neg]
    rintro ⟨hneg, hi, hM⟩
    have : e < -(M : ℤ) - i := by
      by_contra hle
      push Not at hle
      have : (M : ℤ) < e := he hle
      omega
    omega

/-- Normal-ordered fermion field `Y_L[z^b]` defined recursively on a mode list `L`. -/
noncomputable def YOpList (M : ℕ) : List ℕ → ℤ → FermionEnd
  | [], b => if b = 0 then 1 else 0
  | i :: L, b =>
    ∑ e ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
      (psiCOp M i e * YOpList M L (b - e) + YOpList M L (b - e) * psiAOp M i e)

lemma YOpList_swap (M i j : ℕ) (L : List ℕ) (b : ℤ) :
    YOpList M (i :: j :: L) b = YOpList M (j :: i :: L) b := by
  have hexp : ∀ p q : ℕ, ∀ B : ℤ,
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p) (M : ℤ),
        (psiCOp M p e₁ * ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
          (psiCOp M q e₂ * YOpList M L (B - e₁ - e₂) +
           YOpList M L (B - e₁ - e₂) * psiAOp M q e₂) +
         (∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
          (psiCOp M q e₂ * YOpList M L (B - e₁ - e₂) +
           YOpList M L (B - e₁ - e₂) * psiAOp M q e₂)) * psiAOp M p e₁) =
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p) (M : ℤ),
        ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
          (psiCOp M p e₁ * psiCOp M q e₂ * YOpList M L (B - e₁ - e₂) +
           psiCOp M p e₁ * YOpList M L (B - e₁ - e₂) * psiAOp M q e₂ +
           psiCOp M q e₂ * YOpList M L (B - e₁ - e₂) * psiAOp M p e₁ +
           YOpList M L (B - e₁ - e₂) * psiAOp M q e₂ * psiAOp M p e₁) := by
    intro p q B
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    simp only [mul_assoc]
    abel
  have he1 : ∀ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
      (psiCOp M i e₁ * YOpList M (j :: L) (b - e₁) +
       YOpList M (j :: L) (b - e₁) * psiAOp M i e₁) =
      psiCOp M i e₁ * ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
        (psiCOp M j e₂ * YOpList M L (b - e₁ - e₂) +
         YOpList M L (b - e₁ - e₂) * psiAOp M j e₂) +
      (∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
        (psiCOp M j e₂ * YOpList M L (b - e₁ - e₂) +
         YOpList M L (b - e₁ - e₂) * psiAOp M j e₂)) * psiAOp M i e₁ := by
    intro e₁ _; simp only [YOpList, sub_sub]
  have he2 : ∀ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
      (psiCOp M j e₂ * YOpList M (i :: L) (b - e₂) +
       YOpList M (i :: L) (b - e₂) * psiAOp M j e₂) =
      psiCOp M j e₂ * ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
        (psiCOp M i e₁ * YOpList M L (b - e₂ - e₁) +
         YOpList M L (b - e₂ - e₁) * psiAOp M i e₁) +
      (∑ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
        (psiCOp M i e₁ * YOpList M L (b - e₂ - e₁) +
         YOpList M L (b - e₂ - e₁) * psiAOp M i e₁)) * psiAOp M j e₂ := by
    intro e₂ _; simp only [YOpList, sub_sub]
  change ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
      (psiCOp M i e₁ * YOpList M (j :: L) (b - e₁) +
       YOpList M (j :: L) (b - e₁) * psiAOp M i e₁) =
    ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
      (psiCOp M j e₂ * YOpList M (i :: L) (b - e₂) +
       YOpList M (i :: L) (b - e₂) * psiAOp M j e₂)
  rw [Finset.sum_congr rfl he1, Finset.sum_congr rfl he2]
  rw [hexp i j b, hexp j i b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  rw [show b - e₂ - e₁ = b - e₁ - e₂ by ring, psiCOp_comm M i j e₂ e₁,
    mul_assoc (YOpList M L _) (psiAOp M j e₁),
    mul_assoc (YOpList M L _) (psiAOp M i e₂), psiAOp_comm M j i e₁ e₂]
  simp only [← mul_assoc]
  abel

lemma YOpList_perm (M : ℕ) {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    ∀ b : ℤ, YOpList M L₁ b = YOpList M L₂ b := by
  induction h with
  | nil => intro b; rfl
  | cons x _ ih =>
    intro b
    simp only [YOpList]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih (b - e)]
  | swap x y l => intro b; exact YOpList_swap M y x l b
  | trans _ _ ih₁ ih₂ => intro b; exact (ih₁ b).trans (ih₂ b)

/-- Normal-ordered fermion field `Y_I[z^b]` on finite mode set `I : Finset ℕ`. -/
noncomputable def YOp (M : ℕ) (I : Finset ℕ) (b : ℤ) : FermionEnd :=
  YOpList M (I.sort (· ≤ ·)) b

lemma YOp_empty (M : ℕ) (b : ℤ) : YOp M ∅ b = if b = 0 then 1 else 0 := by
  simp [YOp, YOpList]

lemma YOp_insert (M : ℕ) {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) (b : ℤ) :
    YOp M (insert i I) b =
      ∑ e ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
        (psiCOp M i e * YOp M I (b - e) + YOp M I (b - e) * psiAOp M i e) := by
  have hperm : ((insert i I).sort (· ≤ ·)).Perm (i :: I.sort (· ≤ ·)) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) ?_ ?_
    · exact List.nodup_cons.mpr ⟨by simp [hi], Finset.sort_nodup _ _⟩
    · ext a; simp
  rw [YOp, YOpList_perm M hperm b, YOpList]
  rfl

/-- Energy-shift property of `YOp M I b`: any transition `γ ↦ β` shifts `fermionEnergy` by
`b + fermionEnergy I`. -/
theorem YOp_energy_shift (M : ℕ) (I : Finset ℕ) (b : ℤ) (γ β : Finset ℕ)
    (h : YOp M I b (fermionDelta γ) β ≠ 0) :
    Geometry.fermionEnergy β = Geometry.fermionEnergy γ + (b : ℝ) + Geometry.fermionEnergy I := by
  have hlist : ∀ (L : List ℕ) (b : ℤ) (γ β : Finset ℕ), L.Nodup →
      YOpList M L b (fermionDelta γ) β ≠ 0 →
      Geometry.fermionEnergy β =
        Geometry.fermionEnergy γ + (b : ℝ) + (L.map (fun i : ℕ => (i : ℝ) + 1 / 2)).sum := by
    intro L
    induction L with
    | nil =>
      intro b γ β _ hne
      simp only [YOpList] at hne
      by_cases hb : b = 0
      · subst hb
        simp only [↓reduceIte, Module.End.one_apply, fermionDelta] at hne
        have hβγ : β = γ := by by_contra hne'; simp [hne'] at hne
        subst hβγ; simp
      · simp [hb] at hne
    | cons i L ih =>
      intro b γ β hnd hne
      simp only [YOpList, LinearMap.sum_apply, Finset.sum_apply] at hne
      obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      simp only [LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply] at he
      have hndL : L.Nodup := (List.nodup_cons.mp hnd).2
      rcases ne_or_eq (psiCOp M i e (YOpList M L (b - e) (fermionDelta γ)) β) 0 with hc | hc0
      · simp only [psiCOp] at hc
        split_ifs at hc with hec
        · simp only [LinearMap.smul_apply, insertLin, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.smul_apply, smul_eq_mul, Geometry.insertOp] at hc
          split_ifs at hc with hmem
          · have hrne : YOpList M L (b - e) (fermionDelta γ) (β.erase (e.toNat + i)) ≠ 0 :=
              fun hz => hc (by simp [hz])
            have ih' := ih (b - e) γ (β.erase (e.toNat + i)) hndL hrne
            have hE : Geometry.fermionEnergy β =
                Geometry.fermionEnergy (β.erase (e.toNat + i)) +
                  (((e.toNat + i : ℕ) : ℝ) + 1 / 2) := by
              unfold Geometry.fermionEnergy
              rw [← Finset.add_sum_erase β (fun x => (x : ℝ) + 1 / 2) hmem, add_comm]
            have he_cast : (e : ℝ) = (e.toNat : ℝ) :=
              by exact_mod_cast (Int.toNat_of_nonneg hec.1).symm
            rw [hE, ih', List.map_cons, List.sum_cons, Int.cast_sub, Nat.cast_add, he_cast]
            ring
          · simp at hc
        · simp at hc
      · rw [hc0, zero_add] at he
        simp only [psiAOp] at he
        split_ifs at he with hea
        · simp only [LinearMap.smul_apply, deleteLin, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.map_smul, Pi.smul_apply, smul_eq_mul] at he
          rw [deleteOp_fermionDelta] at he
          split_ifs at he with hmem
          · have hrne :
                YOpList M L (b - e) (fermionDelta (γ.erase ((-e - 1).toNat - i))) β ≠ 0 :=
              fun hz => he (by rw [hz, mul_zero])
            have ih' := ih (b - e) (γ.erase ((-e - 1).toNat - i)) β hndL hrne
            have hE : Geometry.fermionEnergy γ =
                Geometry.fermionEnergy (γ.erase ((-e - 1).toNat - i)) +
                  ((((-e - 1).toNat - i : ℕ) : ℝ) + 1 / 2) := by
              unfold Geometry.fermionEnergy
              rw [← Finset.add_sum_erase γ (fun x => (x : ℝ) + 1 / 2) hmem, add_comm]
            have he_cast : ((((-e - 1).toNat - i : ℕ) : ℝ)) = -(e : ℝ) - 1 - (i : ℝ) := by
              have hi_le : i ≤ (-e - 1).toNat := hea.2.1
              have hnat : ((((-e - 1).toNat - i : ℕ) : ℤ)) = -e - 1 - i := by omega
              exact_mod_cast hnat
            rw [ih', hE, he_cast, List.map_cons, List.sum_cons, Int.cast_sub]
            ring
          · simp at he
        · simp at he
  have h1 := hlist (I.sort (· ≤ ·)) b γ β (I.sort_nodup (· ≤ ·)) h
  have hsum : ((I.sort (· ≤ ·)).map (fun i : ℕ => (i : ℝ) + 1 / 2)).sum =
      Geometry.fermionEnergy I := by
    unfold Geometry.fermionEnergy
    have hs : ((I.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = I.1 := Finset.sort_eq I (· ≤ ·)
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hs]
    rfl
  rwa [hsum] at h1

/-- Normal-ordered joint field `:Y_{L₁}(z) Y_{L₂}(w):[z^{d₁} w^{d₂}]`. -/
noncomputable def normalMixedList (M : ℕ) : List ℕ → List ℕ → ℤ → ℤ → FermionEnd
  | [], [], d₁, d₂ => if d₁ = 0 ∧ d₂ = 0 then 1 else 0
  | i :: L₁, L₂, d₁, d₂ =>
    ∑ e ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
      (psiCOp M i e * normalMixedList M L₁ L₂ (d₁ - e) d₂ +
       normalMixedList M L₁ L₂ (d₁ - e) d₂ * psiAOp M i e)
  | [], j :: L₂, d₁, d₂ =>
    ∑ e ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
      (psiCOp M j e * normalMixedList M [] L₂ d₁ (d₂ - e) +
       normalMixedList M [] L₂ d₁ (d₂ - e) * psiAOp M j e)

lemma normalMixedList_swap_left (M i j : ℕ) (L₁ L₂ : List ℕ) (d₁ d₂ : ℤ) :
    normalMixedList M (i :: j :: L₁) L₂ d₁ d₂ = normalMixedList M (j :: i :: L₁) L₂ d₁ d₂ := by
  have he1 : ∀ p q : ℕ, ∀ B : ℤ,
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p) (M : ℤ),
        (psiCOp M p e₁ * ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
          (psiCOp M q e₂ * normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ +
           normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ * psiAOp M q e₂) +
         (∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
          (psiCOp M q e₂ * normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ +
           normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ * psiAOp M q e₂)) * psiAOp M p e₁) =
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p) (M : ℤ),
        ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
          (psiCOp M p e₁ * psiCOp M q e₂ * normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ +
           psiCOp M p e₁ * normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ * psiAOp M q e₂ +
           psiCOp M q e₂ * normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ * psiAOp M p e₁ +
           normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ * psiAOp M q e₂ * psiAOp M p e₁) := by
    intro p q B
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    simp only [mul_assoc]
    abel
  have hL : ∀ p q : ℕ, ∀ B : ℤ,
      normalMixedList M (p :: q :: L₁) L₂ B d₂ =
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p) (M : ℤ),
        (psiCOp M p e₁ * ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
          (psiCOp M q e₂ * normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ +
           normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ * psiAOp M q e₂) +
         (∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
          (psiCOp M q e₂ * normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ +
           normalMixedList M L₁ L₂ (B - e₁ - e₂) d₂ * psiAOp M q e₂)) * psiAOp M p e₁) := by
    intro p q B
    simp only [normalMixedList]
  rw [hL i j d₁, hL j i d₁, he1 i j d₁, he1 j i d₁, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  rw [show d₁ - e₂ - e₁ = d₁ - e₁ - e₂ by ring, psiCOp_comm M i j e₂ e₁,
    mul_assoc (normalMixedList M L₁ L₂ _ d₂) (psiAOp M j e₁),
    mul_assoc (normalMixedList M L₁ L₂ _ d₂) (psiAOp M i e₂), psiAOp_comm M j i e₁ e₂]
  simp only [← mul_assoc]
  abel

lemma normalMixedList_perm_left (M : ℕ) {L₁ L₁' : List ℕ} (h : L₁.Perm L₁') (L₂ : List ℕ) :
    ∀ d₁ d₂ : ℤ, normalMixedList M L₁ L₂ d₁ d₂ = normalMixedList M L₁' L₂ d₁ d₂ := by
  induction h with
  | nil => intro d₁ d₂; rfl
  | cons x _ ih =>
    intro d₁ d₂
    simp only [normalMixedList]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih (d₁ - e) d₂]
  | swap x y l => intro d₁ d₂; exact normalMixedList_swap_left M y x l L₂ d₁ d₂
  | trans _ _ ih₁ ih₂ => intro d₁ d₂; exact (ih₁ d₁ d₂).trans (ih₂ d₁ d₂)

lemma normalMixedList_right_cons (M : ℕ) (L₁ : List ℕ) (j : ℕ) (L₂ : List ℕ) (d₁ d₂ : ℤ) :
    normalMixedList M L₁ (j :: L₂) d₁ d₂ =
      ∑ e ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
        (psiCOp M j e * normalMixedList M L₁ L₂ d₁ (d₂ - e) +
         normalMixedList M L₁ L₂ d₁ (d₂ - e) * psiAOp M j e) := by
  induction L₁ generalizing d₁ d₂ with
  | nil => simp only [normalMixedList]
  | cons i L₁ ih =>
    simp only [normalMixedList]
    have hL : ∀ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
        (psiCOp M i e₁ * normalMixedList M L₁ (j :: L₂) (d₁ - e₁) d₂ +
         normalMixedList M L₁ (j :: L₂) (d₁ - e₁) d₂ * psiAOp M i e₁) =
        ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
          (psiCOp M i e₁ * psiCOp M j e₂ * normalMixedList M L₁ L₂ (d₁ - e₁) (d₂ - e₂) +
           psiCOp M i e₁ * normalMixedList M L₁ L₂ (d₁ - e₁) (d₂ - e₂) * psiAOp M j e₂ +
           psiCOp M j e₂ * normalMixedList M L₁ L₂ (d₁ - e₁) (d₂ - e₂) * psiAOp M i e₁ +
           normalMixedList M L₁ L₂ (d₁ - e₁) (d₂ - e₂) *
             (psiAOp M j e₂ * psiAOp M i e₁)) := by
      intro e₁ _
      rw [ih (d₁ - e₁) d₂, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      simp only [mul_add, add_mul, mul_assoc]
      abel
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [psiCOp_comm M i j e₁ e₂, psiAOp_comm M j i e₂ e₁]
    simp only [mul_add, add_mul, mul_assoc]
    abel

lemma normalMixedList_perm_right (M : ℕ) (L₁ : List ℕ) {L₂ L₂' : List ℕ} (h : L₂.Perm L₂') :
    ∀ d₁ d₂ : ℤ, normalMixedList M L₁ L₂ d₁ d₂ = normalMixedList M L₁ L₂' d₁ d₂ := by
  induction h with
  | nil => intro d₁ d₂; rfl
  | cons x _ ih =>
    intro d₁ d₂
    rw [normalMixedList_right_cons, normalMixedList_right_cons]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih d₁ (d₂ - e)]
  | swap x y l =>
    intro d₁ d₂
    rw [normalMixedList_right_cons, normalMixedList_right_cons]
    have hexp : ∀ p q : ℕ,
        ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p) (M : ℤ),
          (psiCOp M p e₁ * normalMixedList M L₁ (q :: l) d₁ (d₂ - e₁) +
           normalMixedList M L₁ (q :: l) d₁ (d₂ - e₁) * psiAOp M p e₁) =
        ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p) (M : ℤ),
          ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
            (psiCOp M p e₁ * psiCOp M q e₂ * normalMixedList M L₁ l d₁ (d₂ - e₁ - e₂) +
             psiCOp M p e₁ * normalMixedList M L₁ l d₁ (d₂ - e₁ - e₂) * psiAOp M q e₂ +
             psiCOp M q e₂ * normalMixedList M L₁ l d₁ (d₂ - e₁ - e₂) * psiAOp M p e₁ +
             normalMixedList M L₁ l d₁ (d₂ - e₁ - e₂) * psiAOp M q e₂ * psiAOp M p e₁) := by
      intro p q
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [normalMixedList_right_cons, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      simp only [sub_sub, mul_add, add_mul, mul_assoc]
      abel
    rw [hexp y x, hexp x y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [show d₂ - e₂ - e₁ = d₂ - e₁ - e₂ by ring, psiCOp_comm M y x e₂ e₁,
      mul_assoc (normalMixedList M L₁ l d₁ _) (psiAOp M x e₁),
      mul_assoc (normalMixedList M L₁ l d₁ _) (psiAOp M y e₂), psiAOp_comm M x y e₁ e₂]
    simp only [← mul_assoc]
    abel
  | trans _ _ ih₁ ih₂ => intro d₁ d₂; exact (ih₁ d₁ d₂).trans (ih₂ d₁ d₂)

lemma normalMixedList_symm (M : ℕ) (L₁ L₂ : List ℕ) (d₁ d₂ : ℤ) :
    normalMixedList M L₁ L₂ d₁ d₂ = normalMixedList M L₂ L₁ d₂ d₁ := by
  induction L₁ generalizing L₂ d₁ d₂ with
  | nil =>
    induction L₂ generalizing d₁ d₂ with
    | nil => simp [normalMixedList, and_comm]
    | cons j L₂ ih =>
      simp only [normalMixedList]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [ih d₁ (d₂ - e)]
  | cons i L₁ ih =>
    rw [normalMixedList, normalMixedList_right_cons]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih L₂ (d₁ - e) d₂]

/-- Normal-ordered joint field `:Y_U(z) Y_V(w):[z^{d₁} w^{d₂}]`. -/
noncomputable def normalMixed (M : ℕ) (U V : Finset ℕ) (d₁ d₂ : ℤ) : FermionEnd :=
  normalMixedList M (U.sort (· ≤ ·)) (V.sort (· ≤ ·)) d₁ d₂

lemma normalMixed_symm (M : ℕ) (U V : Finset ℕ) (d₁ d₂ : ℤ) :
    normalMixed M U V d₁ d₂ = normalMixed M V U d₂ d₁ :=
  normalMixedList_symm M _ _ d₁ d₂

lemma normalMixed_empty (M : ℕ) (d₁ d₂ : ℤ) :
    normalMixed M ∅ ∅ d₁ d₂ = if d₁ = 0 ∧ d₂ = 0 then 1 else 0 := by
  simp [normalMixed, normalMixedList]

lemma normalMixed_insert_left (M : ℕ) {i : ℕ} {U : Finset ℕ} (hi : i ∉ U) (V : Finset ℕ)
    (d₁ d₂ : ℤ) :
    normalMixed M (insert i U) V d₁ d₂ =
      ∑ e ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
        (psiCOp M i e * normalMixed M U V (d₁ - e) d₂ +
         normalMixed M U V (d₁ - e) d₂ * psiAOp M i e) := by
  have hperm : ((insert i U).sort (· ≤ ·)).Perm (i :: U.sort (· ≤ ·)) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) ?_ ?_
    · exact List.nodup_cons.mpr ⟨by simp [hi], Finset.sort_nodup _ _⟩
    · ext a; simp
  rw [normalMixed, normalMixedList_perm_left M hperm _ d₁ d₂, normalMixedList]
  rfl

lemma normalMixed_insert_right (M : ℕ) (U : Finset ℕ) {j : ℕ} {V : Finset ℕ} (hj : j ∉ V)
    (d₁ d₂ : ℤ) :
    normalMixed M U (insert j V) d₁ d₂ =
      ∑ e ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
        (psiCOp M j e * normalMixed M U V d₁ (d₂ - e) +
         normalMixed M U V d₁ (d₂ - e) * psiAOp M j e) := by
  rw [normalMixed_symm, normalMixed_insert_left M hj]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [normalMixed_symm]

/-- Partial matching predicate on `m : Finset (ℕ × ℕ)`. -/
def IsMatching (m : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ m, ∀ q ∈ m, p.1 = q.1 → p = q) ∧
  (∀ p ∈ m, ∀ q ∈ m, p.2 = q.2 → p = q)

instance (m : Finset (ℕ × ℕ)) : Decidable (IsMatching m) := by
  unfold IsMatching; infer_instance

/-- Finite set of all partial matchings between `I` and `J`. -/
def matchings (I J : Finset ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (I ×ˢ J).powerset.filter IsMatching

/-- `[a_i[e₁], Y_J[b₂]]_+ = ∑_{j ∈ J, e₂} contr(i, j, e₁, e₂) • Y_{J \ {j}}[b₂ - e₂]`. -/
lemma psiAOp_YOp_anticomm (M i : ℕ) (e₁ : ℤ) (J : Finset ℕ) (b₂ : ℤ) :
    psiAOp M i e₁ * YOp M J b₂ + YOp M J b₂ * psiAOp M i e₁ =
      ∑ j ∈ J, ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
        fermionPairContr M i j e₁ e₂ • YOp M (J.erase j) (b₂ - e₂) := by
  induction J using Finset.induction_on generalizing b₂ with
  | empty =>
    rw [YOp_empty, Finset.sum_empty]
    split_ifs
    · have h2 : ∀ x : FermionEnd, x + x = 0 := fun x => by
        ext f S; simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.zero_apply, Pi.zero_apply]
        exact CharTwo.add_self_eq_zero _
      simpa using h2 (psiAOp M i e₁)
    · simp
  | @insert j J₀ hj ih =>
    rw [YOp_insert M hj b₂, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    have hstep : ∀ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
        (psiAOp M i e₁ * (psiCOp M j e₂ * YOp M J₀ (b₂ - e₂) +
          YOp M J₀ (b₂ - e₂) * psiAOp M j e₂) +
         (psiCOp M j e₂ * YOp M J₀ (b₂ - e₂) +
          YOp M J₀ (b₂ - e₂) * psiAOp M j e₂) * psiAOp M i e₁) =
        fermionPairContr M i j e₁ e₂ • YOp M J₀ (b₂ - e₂) +
        (psiCOp M j e₂ * (psiAOp M i e₁ * YOp M J₀ (b₂ - e₂) +
          YOp M J₀ (b₂ - e₂) * psiAOp M i e₁) +
         (psiAOp M i e₁ * YOp M J₀ (b₂ - e₂) +
          YOp M J₀ (b₂ - e₂) * psiAOp M i e₁) * psiAOp M j e₂) := by
      intro e₂ _
      have hantic := psiAOp_psiCOp_anticomm M i j e₁ e₂
      have h1 : psiAOp M i e₁ * psiCOp M j e₂ =
          psiCOp M j e₂ * psiAOp M i e₁ + fermionPairContr M i j e₁ e₂ • 1 := by
        rw [← hantic]
        ext f S
        simp only [LinearMap.add_apply, Pi.add_apply]
        rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
      rw [mul_add, add_mul, ← mul_assoc, h1, add_mul, smul_mul_assoc, one_mul,
        mul_assoc (YOp M J₀ _) (psiAOp M j e₂), psiAOp_comm M j i e₂ e₁]
      simp only [mul_add, add_mul, ← mul_assoc]
      abel
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hrest : ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
        (psiCOp M j e₂ * (psiAOp M i e₁ * YOp M J₀ (b₂ - e₂) +
          YOp M J₀ (b₂ - e₂) * psiAOp M i e₁) +
         (psiAOp M i e₁ * YOp M J₀ (b₂ - e₂) +
          YOp M J₀ (b₂ - e₂) * psiAOp M i e₁) * psiAOp M j e₂) =
        ∑ j' ∈ J₀, ∑ e' ∈ Finset.Icc (-(M : ℤ) - j') (M : ℤ),
          fermionPairContr M i j' e₁ e' • YOp M ((insert j J₀).erase j') (b₂ - e') := by
      have hcongr : ∀ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
          (psiCOp M j e₂ * (psiAOp M i e₁ * YOp M J₀ (b₂ - e₂) +
            YOp M J₀ (b₂ - e₂) * psiAOp M i e₁) +
           (psiAOp M i e₁ * YOp M J₀ (b₂ - e₂) +
            YOp M J₀ (b₂ - e₂) * psiAOp M i e₁) * psiAOp M j e₂) =
          ∑ j' ∈ J₀, ∑ e' ∈ Finset.Icc (-(M : ℤ) - j') (M : ℤ),
            fermionPairContr M i j' e₁ e' •
              (psiCOp M j e₂ * YOp M (J₀.erase j') (b₂ - e₂ - e') +
               YOp M (J₀.erase j') (b₂ - e₂ - e') * psiAOp M j e₂) := by
        intro e₂ _
        rw [ih (b₂ - e₂)]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun e' _ => ?_
        simp only [mul_smul_comm, smul_mul_assoc, smul_add]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [← Finset.smul_sum]
      congr 1
      have hne : j ≠ j' := fun h => hj (h ▸ hj')
      have hj_er : j ∉ J₀.erase j' := fun h => hj (Finset.erase_subset _ _ h)
      rw [Finset.erase_insert_of_ne hne, YOp_insert M hj_er (b₂ - e')]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [show b₂ - e' - e₂ = b₂ - e₂ - e' by ring]
    rw [hrest, Finset.sum_insert hj, Finset.erase_insert hj]

/-- Linear ordering key on `ℕ × ℕ` for canonical sorting of matchings. -/
def pairLexLe (p q : ℕ × ℕ) : Bool :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

lemma pairLexLe_refl (p : ℕ × ℕ) : pairLexLe p p = true := by
  simp [pairLexLe]

lemma pairLexLe_trans {p q r : ℕ × ℕ} :
    pairLexLe p q = true → pairLexLe q r = true → pairLexLe p r = true := by
  simp only [pairLexLe, decide_eq_true_eq]
  rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, by omega⟩

lemma pairLexLe_antisymm {p q : ℕ × ℕ} :
    pairLexLe p q = true → pairLexLe q p = true → p = q := by
  simp only [pairLexLe, decide_eq_true_eq]
  rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
  · omega
  · omega
  · omega
  · ext <;> omega

lemma pairLexLe_total (p q : ℕ × ℕ) :
    pairLexLe p q = true ∨ pairLexLe q p = true := by
  simp only [pairLexLe, decide_eq_true_eq]
  omega

instance : IsTrans (ℕ × ℕ) (fun p q => pairLexLe p q = true) where
  trans _ _ _ h1 h2 := pairLexLe_trans h1 h2

instance : Std.Antisymm (fun p q : ℕ × ℕ => pairLexLe p q = true) where
  antisymm _ _ h1 h2 := pairLexLe_antisymm h1 h2

instance : Std.Total (fun p q : ℕ × ℕ => pairLexLe p q = true) where
  total := pairLexLe_total

/-- Convolution of contraction scalars along a list of matched pairs `ms`. -/
noncomputable def contrApply (M : ℕ) :
    List (ℕ × ℕ) → (ℤ → ℤ → FermionEnd) → ℤ → ℤ → FermionEnd
  | [], G, b₁, b₂ => G b₁ b₂
  | (i, j) :: ms, G, b₁, b₂ =>
    ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
      ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
        fermionPairContr M i j e₁ e₂ • contrApply M ms G (b₁ - e₁) (b₂ - e₂)

lemma contrApply_swap (M : ℕ) (p q : ℕ × ℕ) (ms : List (ℕ × ℕ))
    (G : ℤ → ℤ → FermionEnd) (b₁ b₂ : ℤ) :
    contrApply M (p :: q :: ms) G b₁ b₂ = contrApply M (q :: p :: ms) G b₁ b₂ := by
  rcases p with ⟨i₁, j₁⟩
  rcases q with ⟨i₂, j₂⟩
  simp only [contrApply]
  have he : ∀ (u₁ v₁ u₂ v₂ : ℕ),
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - u₁) (M : ℤ),
      ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - v₁) (M : ℤ),
        fermionPairContr M u₁ v₁ e₁ e₂ •
          (∑ f₁ ∈ Finset.Icc (-(M : ℤ) - u₂) (M : ℤ),
           ∑ f₂ ∈ Finset.Icc (-(M : ℤ) - v₂) (M : ℤ),
             fermionPairContr M u₂ v₂ f₁ f₂ • contrApply M ms G (b₁ - e₁ - f₁) (b₂ - e₂ - f₂)) =
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - u₁) (M : ℤ),
      ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - v₁) (M : ℤ),
      ∑ f₁ ∈ Finset.Icc (-(M : ℤ) - u₂) (M : ℤ),
      ∑ f₂ ∈ Finset.Icc (-(M : ℤ) - v₂) (M : ℤ),
        (fermionPairContr M u₁ v₁ e₁ e₂ * fermionPairContr M u₂ v₂ f₁ f₂) •
          contrApply M ms G (b₁ - e₁ - f₁) (b₂ - e₂ - f₂) := by
    intro u₁ v₁ u₂ v₂
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    rw [smul_smul]
  rw [he i₁ j₁ i₂ j₂, he i₂ j₂ i₁ j₁]
  conv_lhs => arg 2; ext e₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₁ _ => ?_
  conv_lhs => arg 2; ext e₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₂ _ =>
    Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  rw [mul_comm (fermionPairContr M i₁ j₁ e₁ e₂), show b₁ - e₁ - f₁ = b₁ - f₁ - e₁ by ring,
    show b₂ - e₂ - f₂ = b₂ - f₂ - e₂ by ring]

lemma contrApply_perm (M : ℕ) {ms₁ ms₂ : List (ℕ × ℕ)} (h : ms₁.Perm ms₂)
    (G : ℤ → ℤ → FermionEnd) (b₁ b₂ : ℤ) :
    contrApply M ms₁ G b₁ b₂ = contrApply M ms₂ G b₁ b₂ := by
  induction h generalizing b₁ b₂ with
  | nil => rfl
  | cons p _ ih =>
    rcases p with ⟨i, j⟩
    simp only [contrApply]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [ih]
  | swap p q l => exact contrApply_swap M q p l G b₁ b₂
  | trans _ _ ih₁ ih₂ => exact (ih₁ b₁ b₂).trans (ih₂ b₁ b₂)

lemma contrApply_congr (M : ℕ) (ms : List (ℕ × ℕ)) {G₁ G₂ : ℤ → ℤ → FermionEnd}
    (hG : ∀ d₁ d₂, G₁ d₁ d₂ = G₂ d₁ d₂) (b₁ b₂ : ℤ) :
    contrApply M ms G₁ b₁ b₂ = contrApply M ms G₂ b₁ b₂ := by
  induction ms generalizing b₁ b₂ with
  | nil => exact hG b₁ b₂
  | cons p ms ih =>
    rcases p with ⟨i, j⟩
    simp only [contrApply]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [ih]

lemma contrApply_add_left (M : ℕ) (ms : List (ℕ × ℕ)) (G₁ G₂ : ℤ → ℤ → FermionEnd) (b₁ b₂ : ℤ) :
    contrApply M ms (fun d₁ d₂ => G₁ d₁ d₂ + G₂ d₁ d₂) b₁ b₂ =
      contrApply M ms G₁ b₁ b₂ + contrApply M ms G₂ b₁ b₂ := by
  induction ms generalizing b₁ b₂ with
  | nil => rfl
  | cons p ms ih =>
    rcases p with ⟨i, j⟩
    simp only [contrApply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [ih, smul_add]

lemma contrApply_sum_left {ι : Type*} (M : ℕ) (ms : List (ℕ × ℕ)) (s : Finset ι)
    (G : ι → ℤ → ℤ → FermionEnd) (b₁ b₂ : ℤ) :
    contrApply M ms (fun d₁ d₂ => ∑ x ∈ s, G x d₁ d₂) b₁ b₂ =
      ∑ x ∈ s, contrApply M ms (G x) b₁ b₂ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction ms generalizing b₁ b₂ with
    | nil => rfl
    | cons p ms ih =>
      rcases p with ⟨i, j⟩
      simp only [contrApply, ih, smul_zero, Finset.sum_const_zero]
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [contrApply_add_left, ih]

lemma contrApply_mul_left (M : ℕ) (ms : List (ℕ × ℕ)) (A : FermionEnd)
    (G : ℤ → ℤ → FermionEnd) (b₁ b₂ : ℤ) :
    A * contrApply M ms G b₁ b₂ = contrApply M ms (fun d₁ d₂ => A * G d₁ d₂) b₁ b₂ := by
  induction ms generalizing b₁ b₂ with
  | nil => rfl
  | cons p ms ih =>
    rcases p with ⟨i, j⟩
    simp only [contrApply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [mul_smul_comm, ih]

lemma contrApply_mul_right (M : ℕ) (ms : List (ℕ × ℕ)) (G : ℤ → ℤ → FermionEnd)
    (A : FermionEnd) (b₁ b₂ : ℤ) :
    contrApply M ms G b₁ b₂ * A = contrApply M ms (fun d₁ d₂ => G d₁ d₂ * A) b₁ b₂ := by
  induction ms generalizing b₁ b₂ with
  | nil => rfl
  | cons p ms ih =>
    rcases p with ⟨i, j⟩
    simp only [contrApply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [smul_mul_assoc, ih]

/-- Contraction along a finite matching `m : Finset (ℕ × ℕ)`. -/
noncomputable def contrMatching (M : ℕ) (m : Finset (ℕ × ℕ))
    (G : ℤ → ℤ → FermionEnd) (b₁ b₂ : ℤ) : FermionEnd :=
  contrApply M (m.sort (fun p q => pairLexLe p q = true)) G b₁ b₂

lemma contrMatching_insert (M : ℕ) {p : ℕ × ℕ} {m : Finset (ℕ × ℕ)} (hp : p ∉ m)
    (G : ℤ → ℤ → FermionEnd) (b₁ b₂ : ℤ) :
    contrMatching M (insert p m) G b₁ b₂ =
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p.1) (M : ℤ),
        ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - p.2) (M : ℤ),
          fermionPairContr M p.1 p.2 e₁ e₂ • contrMatching M m G (b₁ - e₁) (b₂ - e₂) := by
  have hr : ∀ a b c : ℕ × ℕ, pairLexLe a b = true → pairLexLe b c = true →
      pairLexLe a c = true := fun _ _ _ h1 h2 => pairLexLe_trans h1 h2
  have ha : ∀ a b : ℕ × ℕ, pairLexLe a b = true → pairLexLe b a = true → a = b :=
    fun _ _ h1 h2 => pairLexLe_antisymm h1 h2
  have ht : ∀ a b : ℕ × ℕ, pairLexLe a b = true ∨ pairLexLe b a = true := pairLexLe_total
  have hperm : ((insert p m).sort (fun a b => pairLexLe a b = true)).Perm
      (p :: m.sort (fun a b => pairLexLe a b = true)) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) ?_ ?_
    · exact List.nodup_cons.mpr ⟨by simp [hp], Finset.sort_nodup _ _⟩
    · ext a; simp
  unfold contrMatching
  rw [contrApply_perm M hperm G b₁ b₂]
  rfl

lemma matchings_insert_partition (i : ℕ) {I₀ J : Finset ℕ} (hi : i ∉ I₀) :
    (matchings (insert i I₀) J) =
      matchings I₀ J ∪
      (J.biUnion fun j => (matchings I₀ (J.erase j)).image (insert (i, j))) := by
  ext m
  simp only [matchings, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨hm_sub, hm_match⟩
    by_cases hi_m : ∃ j ∈ J, (i, j) ∈ m
    · rcases hi_m with ⟨j, hjJ, hijm⟩
      right
      refine ⟨j, hjJ, m.erase (i, j), ⟨⟨?_, ?_⟩, ?_⟩⟩
      · intro p hp
        have hp_er := Finset.mem_erase.mp hp
        have hp_sub := hm_sub hp_er.2
        simp only [Finset.mem_product, Finset.mem_insert] at hp_sub
        have hp1 : p.1 ≠ i := fun h => hp_er.1 (hm_match.1 p hp_er.2 (i, j) hijm h)
        have hp2 : p.2 ≠ j := fun h => hp_er.1 (hm_match.2 p hp_er.2 (i, j) hijm h)
        exact Finset.mem_product.mpr ⟨(hp_sub.1).resolve_left hp1,
          Finset.mem_erase.mpr ⟨hp2, hp_sub.2⟩⟩
      · exact ⟨fun p hp q hq h => hm_match.1 p (Finset.erase_subset _ _ hp) q
            (Finset.erase_subset _ _ hq) h,
          fun p hp q hq h => hm_match.2 p (Finset.erase_subset _ _ hp) q
            (Finset.erase_subset _ _ hq) h⟩
      · exact Finset.insert_erase hijm
    · left
      refine ⟨fun p hp => ?_, hm_match⟩
      have hp_sub := hm_sub hp
      simp only [Finset.mem_product, Finset.mem_insert] at hp_sub
      rcases hp_sub with ⟨rfl | hp1, hp2⟩
      · exact absurd ⟨p.2, hp2, hp⟩ hi_m
      · exact Finset.mem_product.mpr ⟨hp1, hp2⟩
  · rintro (⟨hm_sub, hm_match⟩ | ⟨j, hjJ, m', ⟨hm'_sub, hm'_match⟩, rfl⟩)
    · refine ⟨hm_sub.trans (Finset.product_subset_product_left (Finset.subset_insert i I₀)),
        hm_match⟩
    · refine ⟨?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_product.mpr ⟨Finset.mem_insert_self i I₀, hjJ⟩
        · have h1 := hm'_sub hp'
          simp only [Finset.mem_product, Finset.mem_erase] at h1 ⊢
          exact ⟨Finset.mem_insert_of_mem h1.1, h1.2.2⟩
      · constructor
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · rfl
          · exfalso; have h1 := (Finset.mem_product.mp (hm'_sub hq')).1
            rw [← hpq] at h1; exact hi h1
          · exfalso; have h1 := (Finset.mem_product.mp (hm'_sub hp')).1
            rw [hpq] at h1; exact hi h1
          · exact hm'_match.1 p hp' q hq' hpq
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · rfl
          · exfalso; have h2 := (Finset.mem_product.mp (hm'_sub hq')).2
            exact (Finset.mem_erase.mp h2).1 hpq.symm
          · exfalso; have h2 := (Finset.mem_product.mp (hm'_sub hp')).2
            exact (Finset.mem_erase.mp h2).1 hpq
          · exact hm'_match.2 p hp' q hq' hpq

lemma matchings_insert_disjoint (i : ℕ) {I₀ J : Finset ℕ} (hi : i ∉ I₀) :
    Disjoint (matchings I₀ J)
      (J.biUnion fun j => (matchings I₀ (J.erase j)).image (insert (i, j))) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  simp only [matchings, Finset.mem_filter, Finset.mem_powerset] at hm1
  simp only [Finset.mem_biUnion, Finset.mem_image] at hm2
  rcases hm2 with ⟨j, _, m', _, rfl⟩
  have hmem := (Finset.mem_product.mp (hm1.1 (Finset.mem_insert_self (i, j) m'))).1
  exact hi hmem

lemma matchings_insert_biUnion_pairwiseDisjoint (i : ℕ) {I₀ : Finset ℕ} (hi : i ∉ I₀)
    (J : Finset ℕ) :
    (J : Set ℕ).PairwiseDisjoint
      (fun j => (matchings I₀ (J.erase j)).image (insert (i, j))) := by
  intro j₁ _ j₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  simp only [Finset.mem_image, matchings, Finset.mem_filter, Finset.mem_powerset] at hm1 hm2
  rcases hm1 with ⟨m₁, ⟨hm₁_sub, _⟩, rfl⟩
  rcases hm2 with ⟨m₂, ⟨hm₂_sub, hm₂_match⟩, heq⟩
  have hmem : (i, j₁) ∈ insert (i, j₂) m₂ := heq ▸ Finset.mem_insert_self (i, j₁) m₁
  rcases Finset.mem_insert.mp hmem with hpair | hm₂_mem
  · exact hne (congrArg Prod.snd hpair)
  · exact hi (Finset.mem_product.mp (hm₂_sub hm₂_mem)).1

/-- Exact multi-mode CAR Wick expansion of `Y_I[z^{b₁}] ∘ Y_J[w^{b₂}]`. -/
theorem wick_YOp_product (M : ℕ) (I J : Finset ℕ) (b₁ b₂ : ℤ) :
    YOp M I b₁ * YOp M J b₂ =
      ∑ m ∈ matchings I J,
        contrMatching M m (normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd)) b₁ b₂ := by
  induction I using Finset.induction_on generalizing J b₁ b₂ with
  | empty =>
    have hm : matchings ∅ J = {∅} := by
      ext m
      simp only [matchings, Finset.empty_product, Finset.powerset_empty, Finset.mem_filter,
        Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by subst h; exact ⟨fun _ hp => by simp at hp,
        fun _ hp => by simp at hp⟩⟩⟩
    rw [hm, Finset.sum_singleton, contrMatching]
    simp only [Finset.sort_empty, contrApply, Finset.image_empty, Finset.sdiff_empty,
      YOp_empty]
    have hYJ : YOp M J b₂ = normalMixed M ∅ J 0 b₂ := by
      clear hm
      induction J using Finset.induction_on generalizing b₂ with
      | empty => simp [YOp_empty, normalMixed_empty]
      | @insert j J₀ hj ih =>
        rw [YOp_insert M hj b₂, normalMixed_insert_right M ∅ hj 0 b₂]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [ih (b₂ - e)]
    split_ifs with hb1
    · subst hb1; rw [one_mul, hYJ]
    · rw [zero_mul]
      clear hm hYJ
      symm
      induction J using Finset.induction_on generalizing b₂ with
      | empty => simp [normalMixed_empty, hb1]
      | @insert j J₀ hj ih =>
        rw [normalMixed_insert_right M (∅ : Finset ℕ) hj b₁ b₂]
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [ih (b₂ - e), mul_zero, zero_mul, add_zero]
  | @insert i I₀ hi ih =>
    rw [YOp_insert M hi b₁, Finset.sum_mul]
    have hsplit_lhs : ∀ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
        (psiCOp M i e₁ * YOp M I₀ (b₁ - e₁) + YOp M I₀ (b₁ - e₁) * psiAOp M i e₁) *
          YOp M J b₂ =
        (psiCOp M i e₁ * (YOp M I₀ (b₁ - e₁) * YOp M J b₂) +
         (YOp M I₀ (b₁ - e₁) * YOp M J b₂) * psiAOp M i e₁) +
        ∑ j ∈ J, ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
          fermionPairContr M i j e₁ e₂ • (YOp M I₀ (b₁ - e₁) * YOp M (J.erase j) (b₂ - e₂)) := by
      intro e₁ _
      have hcomm := psiAOp_YOp_anticomm M i e₁ J b₂
      have h1 : psiAOp M i e₁ * YOp M J b₂ =
          YOp M J b₂ * psiAOp M i e₁ +
          ∑ j ∈ J, ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
            fermionPairContr M i j e₁ e₂ • YOp M (J.erase j) (b₂ - e₂) := by
        rw [← hcomm]
        ext f S
        simp only [LinearMap.add_apply, Pi.add_apply]
        rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
      rw [add_mul, mul_assoc (YOp M I₀ _), h1, mul_add]
      have h2 : YOp M I₀ (b₁ - e₁) * ∑ j ∈ J, ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
            fermionPairContr M i j e₁ e₂ • YOp M (J.erase j) (b₂ - e₂) =
          ∑ j ∈ J, ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
            fermionPairContr M i j e₁ e₂ •
              (YOp M I₀ (b₁ - e₁) * YOp M (J.erase j) (b₂ - e₂)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        rw [mul_smul_comm]
      rw [h2, ← mul_assoc (YOp M I₀ _), mul_assoc (psiCOp M i e₁)]
      abel
    rw [Finset.sum_congr rfl hsplit_lhs, Finset.sum_add_distrib]
    have hA : ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
        (psiCOp M i e₁ * (YOp M I₀ (b₁ - e₁) * YOp M J b₂) +
         (YOp M I₀ (b₁ - e₁) * YOp M J b₂) * psiAOp M i e₁) =
        ∑ m ∈ matchings I₀ J,
          contrMatching M m (normalMixed M (insert i I₀ \ m.image Prod.fst)
            (J \ m.image Prod.snd)) b₁ b₂ := by
      have h1 : ∀ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
          psiCOp M i e₁ * (YOp M I₀ (b₁ - e₁) * YOp M J b₂) +
          (YOp M I₀ (b₁ - e₁) * YOp M J b₂) * psiAOp M i e₁ =
          ∑ m ∈ matchings I₀ J,
            contrMatching M m (fun d₁ d₂ =>
              psiCOp M i e₁ * normalMixed M (I₀ \ m.image Prod.fst)
                (J \ m.image Prod.snd) d₁ d₂ +
              normalMixed M (I₀ \ m.image Prod.fst)
                (J \ m.image Prod.snd) d₁ d₂ * psiAOp M i e₁) (b₁ - e₁) b₂ := by
        intro e₁ _
        rw [ih J (b₁ - e₁) b₂, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold contrMatching
        rw [contrApply_mul_left, contrApply_mul_right, ← contrApply_add_left]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hi_dom : i ∉ m.image Prod.fst := by
        intro hmem
        simp only [Finset.mem_image, matchings, Finset.mem_filter, Finset.mem_powerset] at hmem hm
        rcases hmem with ⟨p, hp, rfl⟩
        exact hi (Finset.mem_product.mp (hm.1 hp)).1
      have hdiff : insert i I₀ \ m.image Prod.fst = insert i (I₀ \ m.image Prod.fst) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hnx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hnx⟩
        · rintro (rfl | ⟨hx, hnx⟩)
          · exact ⟨Or.inl rfl, hi_dom⟩
          · exact ⟨Or.inr hx, hnx⟩
      have hi_diff : i ∉ I₀ \ m.image Prod.fst := fun h => hi (Finset.mem_sdiff.mp h).1
      rw [hdiff]
      have hsw : ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
          contrMatching M m (fun d₁ d₂ =>
            psiCOp M i e₁ * normalMixed M (I₀ \ m.image Prod.fst)
              (J \ m.image Prod.snd) d₁ d₂ +
            normalMixed M (I₀ \ m.image Prod.fst)
              (J \ m.image Prod.snd) d₁ d₂ * psiAOp M i e₁) (b₁ - e₁) b₂ =
          contrMatching M m (fun d₁ d₂ =>
            ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
              (psiCOp M i e₁ * normalMixed M (I₀ \ m.image Prod.fst)
                (J \ m.image Prod.snd) (d₁ - e₁) d₂ +
               normalMixed M (I₀ \ m.image Prod.fst)
                (J \ m.image Prod.snd) (d₁ - e₁) d₂ * psiAOp M i e₁)) b₁ b₂ := by
        clear h1 hdiff hi_dom hi_diff hm hsplit_lhs
        unfold contrMatching
        set ms := m.sort (fun p q => pairLexLe p q = true)
        induction ms generalizing b₁ b₂ with
        | nil => rfl
        | cons p ms ih_ms =>
          rcases p with ⟨p1, p2⟩
          simp only [contrApply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f₂ _ => ?_
          rw [← Finset.smul_sum]
          congr 1
          have hshift : ∀ e₁, b₁ - e₁ - f₁ = b₁ - f₁ - e₁ := fun e₁ => by ring
          simp_rw [hshift]
          exact ih_ms (b₁ - f₁) (b₂ - f₂)
      rw [hsw]
      unfold contrMatching
      refine contrApply_congr M _ (fun d₁ d₂ => ?_) b₁ b₂
      exact (normalMixed_insert_left M hi_diff _ d₁ d₂).symm
    have hB : ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
        ∑ j ∈ J, ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
          fermionPairContr M i j e₁ e₂ • (YOp M I₀ (b₁ - e₁) * YOp M (J.erase j) (b₂ - e₂)) =
        ∑ m ∈ J.biUnion (fun j => (matchings I₀ (J.erase j)).image (insert (i, j))),
          contrMatching M m (normalMixed M (insert i I₀ \ m.image Prod.fst)
            (J \ m.image Prod.snd)) b₁ b₂ := by
      rw [Finset.sum_biUnion (matchings_insert_biUnion_pairwiseDisjoint i hi J)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hjJ => ?_
      have hinj : Set.InjOn (insert (i, j)) (matchings I₀ (J.erase j) : Set (Finset (ℕ × ℕ))) := by
        intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, matchings, Finset.mem_filter, Finset.mem_powerset] at hm₁ hm₂
        have hnm1 : (i, j) ∉ m₁ := fun h => hi (Finset.mem_product.mp (hm₁.1 h)).1
        have hnm2 : (i, j) ∉ m₂ := fun h => hi (Finset.mem_product.mp (hm₂.1 h)).1
        ext p
        have hp : p ∈ insert (i, j) m₁ ↔ p ∈ insert (i, j) m₂ := by rw [heq]
        simp only [Finset.mem_insert] at hp
        constructor
        · intro h1
          rcases hp.mp (Or.inr h1) with rfl | h2
          · exact absurd h1 hnm1
          · exact h2
        · intro h2
          rcases hp.mpr (Or.inr h2) with rfl | h1
          · exact absurd h2 hnm2
          · exact h1
      rw [Finset.sum_image (fun m₁ hm₁ m₂ hm₂ => hinj hm₁ hm₂)]
      have hlhs_j : ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - i) (M : ℤ),
          ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - j) (M : ℤ),
            fermionPairContr M i j e₁ e₂ • (YOp M I₀ (b₁ - e₁) * YOp M (J.erase j) (b₂ - e₂)) =
          ∑ m ∈ matchings I₀ (J.erase j),
            contrMatching M (insert (i, j) m)
              (normalMixed M (I₀ \ m.image Prod.fst) ((J.erase j) \ m.image Prod.snd))
              b₁ b₂ := by
        have hsub : ∀ e₁ e₂, fermionPairContr M i j e₁ e₂ •
              (YOp M I₀ (b₁ - e₁) * YOp M (J.erase j) (b₂ - e₂)) =
            ∑ m ∈ matchings I₀ (J.erase j),
              fermionPairContr M i j e₁ e₂ •
                contrMatching M m
                  (normalMixed M (I₀ \ m.image Prod.fst) ((J.erase j) \ m.image Prod.snd))
                  (b₁ - e₁) (b₂ - e₂) := by
          intro e₁ e₂
          rw [ih (J.erase j) (b₁ - e₁) (b₂ - e₂), Finset.smul_sum]
        simp_rw [hsub]
        conv_lhs => arg 2; ext e₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [matchings, Finset.mem_filter, Finset.mem_powerset] at hm
        have hnm : (i, j) ∉ m := fun h => hi (Finset.mem_product.mp (hm.1 h)).1
        rw [contrMatching_insert M hnm]
      rw [hlhs_j]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [matchings, Finset.mem_filter, Finset.mem_powerset] at hm
      have hi_m : i ∉ m.image Prod.fst := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩
        exact hi (Finset.mem_product.mp (hm.1 hp)).1
      have hj_m : j ∉ m.image Prod.snd := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩
        exact (Finset.mem_erase.mp (Finset.mem_product.mp (hm.1 hp)).2).1 rfl
      have hdiff1 : insert i I₀ \ (insert (i, j) m).image Prod.fst = I₀ \ m.image Prod.fst := by
        rw [Finset.image_insert]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hnx⟩
          · exact absurd (Or.inl rfl) hnx
          · exact ⟨hx, fun h => hnx (Or.inr h)⟩
        · rintro ⟨hx, hnx⟩
          refine ⟨Or.inr hx, ?_⟩
          rintro (rfl | h)
          · exact hi hx
          · exact hnx h
      have hdiff2 : J \ (insert (i, j) m).image Prod.snd = (J.erase j) \ m.image Prod.snd := by
        rw [Finset.image_insert]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [hdiff1, hdiff2]
    rw [hA, hB, matchings_insert_partition i hi,
      Finset.sum_union (matchings_insert_disjoint i hi)]

/-- Binomial-cleared convolution `(z + w)^w * F` on bivariate integer-exponent functions. -/
def clearPow {α : Type*} [AddCommMonoid α] [Module (ZMod 2) α]
    (w : ℕ) (F : ℤ → ℤ → α) (d₁ d₂ : ℤ) : α :=
  ∑ a ∈ Finset.range (w + 1), ((Nat.choose w a : ℕ) : ZMod 2) • F (d₁ - ((w : ℤ) - a)) (d₂ - a)

lemma clearPow_zero {α : Type*} [AddCommMonoid α] [Module (ZMod 2) α]
    (F : ℤ → ℤ → α) (d₁ d₂ : ℤ) : clearPow 0 F d₁ d₂ = F d₁ d₂ := by
  simp [clearPow]

lemma clearPow_add {α : Type*} [AddCommMonoid α] [Module (ZMod 2) α]
    (w₁ w₂ : ℕ) (F : ℤ → ℤ → α) (d₁ d₂ : ℤ) :
    clearPow w₁ (clearPow w₂ F) d₁ d₂ = clearPow (w₁ + w₂) F d₁ d₂ := by
  simp only [clearPow, Finset.smul_sum, smul_smul]
  have hshift : ∀ a₁ ∈ Finset.range (w₁ + 1), ∀ a₂ ∈ Finset.range (w₂ + 1),
      ((Nat.choose w₁ a₁ * Nat.choose w₂ a₂ : ℕ) : ZMod 2) •
        F (d₁ - ((w₁ : ℤ) - a₁) - ((w₂ : ℤ) - a₂)) (d₂ - a₁ - a₂) =
      ((Nat.choose w₁ a₁ * Nat.choose w₂ a₂ : ℕ) : ZMod 2) •
        F (d₁ - (((w₁ + w₂ : ℕ) : ℤ) - (a₁ + a₂ : ℕ))) (d₂ - (a₁ + a₂ : ℕ)) := by
    intro a₁ _ a₂ _
    congr 2 <;> (push_cast; ring)
  have hL : (∑ a₁ ∈ Finset.range (w₁ + 1), ∑ a₂ ∈ Finset.range (w₂ + 1),
      (((Nat.choose w₁ a₁ : ℕ) : ZMod 2) * ((Nat.choose w₂ a₂ : ℕ) : ZMod 2)) •
        F (d₁ - ((w₁ : ℤ) - a₁) - ((w₂ : ℤ) - a₂)) (d₂ - a₁ - a₂)) =
      ∑ a₁ ∈ Finset.range (w₁ + 1), ∑ a₂ ∈ Finset.range (w₂ + 1),
        ((Nat.choose w₁ a₁ * Nat.choose w₂ a₂ : ℕ) : ZMod 2) •
          F (d₁ - (((w₁ + w₂ : ℕ) : ℤ) - (a₁ + a₂ : ℕ))) (d₂ - (a₁ + a₂ : ℕ)) := by
    refine Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun a₂ ha₂ => ?_
    rw [← Nat.cast_mul, hshift a₁ ha₁ a₂ ha₂]
  have hL' : (∑ a₁ ∈ Finset.range (w₁ + 1), ∑ a₂ ∈ Finset.range (w₂ + 1),
      ((Nat.choose w₁ a₁ * Nat.choose w₂ a₂ : ℕ) : ZMod 2) •
        F (d₁ - (((w₁ + w₂ : ℕ) : ℤ) - (a₁ + a₂ : ℕ))) (d₂ - (a₁ + a₂ : ℕ))) =
      ∑ p ∈ Finset.range (w₁ + 1) ×ˢ Finset.range (w₂ + 1),
        ((Nat.choose w₁ p.1 * Nat.choose w₂ p.2 : ℕ) : ZMod 2) •
          F (d₁ - (((w₁ + w₂ : ℕ) : ℤ) - (p.1 + p.2 : ℕ))) (d₂ - (p.1 + p.2 : ℕ)) := by
    exact (Finset.sum_product (s := Finset.range (w₁ + 1)) (t := Finset.range (w₂ + 1))
      (f := fun p : ℕ × ℕ => ((Nat.choose w₁ p.1 * Nat.choose w₂ p.2 : ℕ) : ZMod 2) •
        F (d₁ - (((w₁ + w₂ : ℕ) : ℤ) - (p.1 + p.2 : ℕ))) (d₂ - (p.1 + p.2 : ℕ)))).symm
  rw [hL, hL']
  have hmap := Finset.sum_fiberwise_of_maps_to (s := Finset.range (w₁ + 1) ×ˢ Finset.range (w₂ + 1))
    (t := Finset.range (w₁ + w₂ + 1)) (g := fun p : ℕ × ℕ => p.1 + p.2)
    (fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      omega)
    (fun p => ((Nat.choose w₁ p.1 * Nat.choose w₂ p.2 : ℕ) : ZMod 2) •
      F (d₁ - (((w₁ + w₂ : ℕ) : ℤ) - (p.1 + p.2 : ℕ))) (d₂ - (p.1 + p.2 : ℕ)))
  rw [← hmap]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ w₁ + w₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hcongr : ∀ p ∈ (Finset.range (w₁ + 1) ×ˢ Finset.range (w₂ + 1)).filter
      (fun p => p.1 + p.2 = a),
      ((Nat.choose w₁ p.1 * Nat.choose w₂ p.2 : ℕ) : ZMod 2) •
        F (d₁ - (((w₁ + w₂ : ℕ) : ℤ) - (p.1 + p.2 : ℕ))) (d₂ - (p.1 + p.2 : ℕ)) =
      ((Nat.choose w₁ p.1 * Nat.choose w₂ p.2 : ℕ) : ZMod 2) •
        F (d₁ - (((w₁ + w₂ : ℕ) : ℤ) - a)) (d₂ - a) := by
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul]
  congr 1
  have hv := Nat.add_choose_eq w₁ w₂ a
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  have hfilt : (Finset.range (w₁ + 1) ×ˢ Finset.range (w₂ + 1)).filter
      (fun p => p.1 + p.2 = a) =
      ((Finset.range (a + 1)).filter (fun k => k ≤ w₁ ∧ a - k ≤ w₂)).image
        (fun k => (k, a - k)) := by
    ext ⟨k, l⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk, hl⟩, hkl⟩
      exact ⟨k, ⟨by omega, by omega, by omega⟩, Prod.ext rfl (by dsimp; omega)⟩
    · rintro ⟨k', ⟨hk', h1, h2⟩, heq⟩
      have hk1 : k = k' := congrArg Prod.fst heq |>.symm
      have hl1 : l = a - k' := congrArg Prod.snd heq |>.symm
      subst hk1 hl1
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hfilt, Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)]
  have hvan : ∑ x ∈ Finset.range (a + 1),
      ((Nat.choose w₁ x * Nat.choose w₂ (a - x) : ℕ) : ZMod 2) =
      ((Nat.choose (w₁ + w₂) a : ℕ) : ZMod 2) := by
    rw [← Nat.cast_sum, hv]
  rw [← hvan]
  refine Finset.sum_subset (Finset.filter_subset _ (Finset.range (a + 1))) fun k hk hk' => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
  by_cases hkw1 : k ≤ w₁
  · have hlt : w₂ < a - k := by
      by_contra hle
      exact hk' ⟨hk, hkw1, Nat.le_of_not_lt hle⟩
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, Nat.cast_zero]
  · have hlt : w₁ < k := Nat.lt_of_not_ge hkw1
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, Nat.cast_zero]

lemma clearPow_congr {α : Type*} [AddCommMonoid α] [Module (ZMod 2) α]
    (w : ℕ) {F₁ F₂ : ℤ → ℤ → α} (hF : ∀ d₁ d₂, F₁ d₁ d₂ = F₂ d₁ d₂) (d₁ d₂ : ℤ) :
    clearPow w F₁ d₁ d₂ = clearPow w F₂ d₁ d₂ := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hF]

lemma clearPow_add_fun {α : Type*} [AddCommMonoid α] [Module (ZMod 2) α]
    (w : ℕ) (F₁ F₂ : ℤ → ℤ → α) (d₁ d₂ : ℤ) :
    clearPow w (fun a b => F₁ a b + F₂ a b) d₁ d₂ =
      clearPow w F₁ d₁ d₂ + clearPow w F₂ d₁ d₂ := by
  simp only [clearPow, smul_add, Finset.sum_add_distrib]

lemma clearPow_sum_fun {α ι : Type*} [AddCommMonoid α] [Module (ZMod 2) α]
    (w : ℕ) (s : Finset ι) (F : ι → ℤ → ℤ → α) (d₁ d₂ : ℤ) :
    clearPow w (fun a b => ∑ x ∈ s, F x a b) d₁ d₂ =
      ∑ x ∈ s, clearPow w (F x) d₁ d₂ := by
  simp only [clearPow, Finset.smul_sum]
  exact Finset.sum_comm

/-- Support bound on `(d₁, d₂)` for `normalMixed M U V d₁ d₂` between states in `range M₀`. -/
lemma normalMixed_support_bound (M M₀ : ℕ) (U V : Finset ℕ) (d₁ d₂ : ℤ)
    (α β : Finset ℕ) (hα : α ⊆ Finset.range M₀) (hβ : β ⊆ Finset.range M₀)
    (h : normalMixed M U V d₁ d₂ (fermionDelta α) β ≠ 0) :
    d₁.natAbs ≤ U.card * (M₀ + U.sup id + 1) ∧
    d₂.natAbs ≤ V.card * (M₀ + V.sup id + 1) := by
  have hlist : ∀ (L₁ L₂ : List ℕ) (d₁ d₂ : ℤ) (α β : Finset ℕ),
      α ⊆ Finset.range M₀ → β ⊆ Finset.range M₀ →
      normalMixedList M L₁ L₂ d₁ d₂ (fermionDelta α) β ≠ 0 →
      d₁.natAbs ≤ L₁.length * (M₀ + (L₁.foldr max 0) + 1) ∧
      d₂.natAbs ≤ L₂.length * (M₀ + (L₂.foldr max 0) + 1) := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂
      induction L₂ with
      | nil =>
        intro d₁ d₂ α β _ _ hne
        simp only [normalMixedList] at hne
        split_ifs at hne with hd
        · simp [hd.1, hd.2]
        · simp at hne
      | cons j L₂ ih =>
        intro d₁ d₂ α β hα hβ hne
        simp only [normalMixedList, LinearMap.sum_apply, Finset.sum_apply] at hne
        obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        simp only [LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply] at he
        rcases ne_or_eq (psiCOp M j e (normalMixedList M [] L₂ d₁ (d₂ - e) (fermionDelta α)) β)
            0 with hc | hc0
        · simp only [psiCOp] at hc
          split_ifs at hc with hec
          · simp only [LinearMap.smul_apply, insertLin, LinearMap.coe_mk, AddHom.coe_mk,
              Pi.smul_apply, smul_eq_mul, Geometry.insertOp] at hc
            split_ifs at hc with hmem
            · have hβ' : β.erase (e.toNat + j) ⊆ Finset.range M₀ :=
                Finset.Subset.trans (Finset.erase_subset _ _) hβ
              have hrne : normalMixedList M [] L₂ d₁ (d₂ - e) (fermionDelta α)
                  (β.erase (e.toNat + j)) ≠ 0 := fun hz => hc (by simp [hz])
              have ih' := ih d₁ (d₂ - e) α (β.erase (e.toNat + j)) hα hβ' hrne
              have heM0 : e.toNat + j < M₀ := Finset.mem_range.mp (hβ hmem)
              have he_abs : e.natAbs ≤ M₀ + (j :: L₂).foldr max 0 + 1 := by omega
              refine ⟨ih'.1, ?_⟩
              have hm : (L₂.foldr max 0) ≤ ((j :: L₂).foldr max 0) := by
                simp [List.foldr_cons]
              have h2 : (d₂ - e).natAbs ≤ L₂.length * (M₀ + (j :: L₂).foldr max 0 + 1) :=
                le_trans ih'.2 (Nat.mul_le_mul_left _ (by omega))
              calc d₂.natAbs = ((d₂ - e) + e).natAbs := by congr 1; ring
                _ ≤ (d₂ - e).natAbs + e.natAbs := Int.natAbs_add_le _ _
                _ ≤ L₂.length * (M₀ + (j :: L₂).foldr max 0 + 1) +
                    (M₀ + (j :: L₂).foldr max 0 + 1) := add_le_add h2 he_abs
                _ = (j :: L₂).length * (M₀ + (j :: L₂).foldr max 0 + 1) := by
                    simp [List.length_cons, add_mul, one_mul]
            · simp at hc
          · simp at hc
        · rw [hc0, zero_add] at he
          simp only [psiAOp] at he
          split_ifs at he with hea
          · simp only [LinearMap.smul_apply, deleteLin, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.map_smul, Pi.smul_apply, smul_eq_mul] at he
            rw [deleteOp_fermionDelta] at he
            split_ifs at he with hmem
            · have hα' : α.erase ((-e - 1).toNat - j) ⊆ Finset.range M₀ :=
                Finset.Subset.trans (Finset.erase_subset _ _) hα
              have hrne : normalMixedList M [] L₂ d₁ (d₂ - e)
                  (fermionDelta (α.erase ((-e - 1).toNat - j))) β ≠ 0 :=
                fun hz => he (by rw [hz, mul_zero])
              have ih' := ih d₁ (d₂ - e) (α.erase ((-e - 1).toNat - j)) β hα' hβ hrne
              have heM0 : (-e - 1).toNat - j < M₀ := Finset.mem_range.mp (hα hmem)
              have hj_le : j ≤ (j :: L₂).foldr max 0 := by simp [List.foldr_cons]
              have he_abs : e.natAbs ≤ M₀ + (j :: L₂).foldr max 0 + 1 := by
                have hi_le : j ≤ (-e - 1).toNat := hea.2.1
                omega
              refine ⟨ih'.1, ?_⟩
              have hm : (L₂.foldr max 0) ≤ ((j :: L₂).foldr max 0) := by
                simp [List.foldr_cons]
              have h2 : (d₂ - e).natAbs ≤ L₂.length * (M₀ + (j :: L₂).foldr max 0 + 1) :=
                le_trans ih'.2 (Nat.mul_le_mul_left _ (by omega))
              calc d₂.natAbs = ((d₂ - e) + e).natAbs := by congr 1; ring
                _ ≤ (d₂ - e).natAbs + e.natAbs := Int.natAbs_add_le _ _
                _ ≤ L₂.length * (M₀ + (j :: L₂).foldr max 0 + 1) +
                    (M₀ + (j :: L₂).foldr max 0 + 1) := add_le_add h2 he_abs
                _ = (j :: L₂).length * (M₀ + (j :: L₂).foldr max 0 + 1) := by
                    simp [List.length_cons, add_mul, one_mul]
            · simp at he
          · simp at he
    | cons i L₁ ih =>
      intro L₂ d₁ d₂ α β hα hβ hne
      simp only [normalMixedList, LinearMap.sum_apply, Finset.sum_apply] at hne
      obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      simp only [LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply] at he
      rcases ne_or_eq (psiCOp M i e (normalMixedList M L₁ L₂ (d₁ - e) d₂ (fermionDelta α)) β)
          0 with hc | hc0
      · simp only [psiCOp] at hc
        split_ifs at hc with hec
        · simp only [LinearMap.smul_apply, insertLin, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.smul_apply, smul_eq_mul, Geometry.insertOp] at hc
          split_ifs at hc with hmem
          · have hβ' : β.erase (e.toNat + i) ⊆ Finset.range M₀ :=
              Finset.Subset.trans (Finset.erase_subset _ _) hβ
            have hrne : normalMixedList M L₁ L₂ (d₁ - e) d₂ (fermionDelta α)
                (β.erase (e.toNat + i)) ≠ 0 := fun hz => hc (by simp [hz])
            have ih' := ih L₂ (d₁ - e) d₂ α (β.erase (e.toNat + i)) hα hβ' hrne
            have heM0 : e.toNat + i < M₀ := Finset.mem_range.mp (hβ hmem)
            have he_abs : e.natAbs ≤ M₀ + (i :: L₁).foldr max 0 + 1 := by omega
            refine ⟨?_, ih'.2⟩
            have hm : (L₁.foldr max 0) ≤ ((i :: L₁).foldr max 0) := by
              simp [List.foldr_cons]
            have h1 : (d₁ - e).natAbs ≤ L₁.length * (M₀ + (i :: L₁).foldr max 0 + 1) :=
              le_trans ih'.1 (Nat.mul_le_mul_left _ (by omega))
            calc d₁.natAbs = ((d₁ - e) + e).natAbs := by congr 1; ring
              _ ≤ (d₁ - e).natAbs + e.natAbs := Int.natAbs_add_le _ _
              _ ≤ L₁.length * (M₀ + (i :: L₁).foldr max 0 + 1) +
                  (M₀ + (i :: L₁).foldr max 0 + 1) := add_le_add h1 he_abs
              _ = (i :: L₁).length * (M₀ + (i :: L₁).foldr max 0 + 1) := by
                  simp [List.length_cons, add_mul, one_mul]
          · simp at hc
        · simp at hc
      · rw [hc0, zero_add] at he
        simp only [psiAOp] at he
        split_ifs at he with hea
        · simp only [LinearMap.smul_apply, deleteLin, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.map_smul, Pi.smul_apply, smul_eq_mul] at he
          rw [deleteOp_fermionDelta] at he
          split_ifs at he with hmem
          · have hα' : α.erase ((-e - 1).toNat - i) ⊆ Finset.range M₀ :=
              Finset.Subset.trans (Finset.erase_subset _ _) hα
            have hrne : normalMixedList M L₁ L₂ (d₁ - e) d₂
                (fermionDelta (α.erase ((-e - 1).toNat - i))) β ≠ 0 :=
              fun hz => he (by rw [hz, mul_zero])
            have ih' := ih L₂ (d₁ - e) d₂ (α.erase ((-e - 1).toNat - i)) β hα' hβ hrne
            have heM0 : (-e - 1).toNat - i < M₀ := Finset.mem_range.mp (hα hmem)
            have hi_le : i ≤ (i :: L₁).foldr max 0 := by simp [List.foldr_cons]
            have he_abs : e.natAbs ≤ M₀ + (i :: L₁).foldr max 0 + 1 := by
              have hi_le2 : i ≤ (-e - 1).toNat := hea.2.1
              omega
            refine ⟨?_, ih'.2⟩
            have hm : (L₁.foldr max 0) ≤ ((i :: L₁).foldr max 0) := by
              simp [List.foldr_cons]
            have h1 : (d₁ - e).natAbs ≤ L₁.length * (M₀ + (i :: L₁).foldr max 0 + 1) :=
              le_trans ih'.1 (Nat.mul_le_mul_left _ (by omega))
            calc d₁.natAbs = ((d₁ - e) + e).natAbs := by congr 1; ring
              _ ≤ (d₁ - e).natAbs + e.natAbs := Int.natAbs_add_le _ _
              _ ≤ L₁.length * (M₀ + (i :: L₁).foldr max 0 + 1) +
                  (M₀ + (i :: L₁).foldr max 0 + 1) := add_le_add h1 he_abs
              _ = (i :: L₁).length * (M₀ + (i :: L₁).foldr max 0 + 1) := by
                  simp [List.length_cons, add_mul, one_mul]
          · simp at he
        · simp at he
  have h1 := hlist (U.sort (· ≤ ·)) (V.sort (· ≤ ·)) d₁ d₂ α β hα hβ h
  have hfold_le : ∀ S : Finset ℕ, (S.sort (· ≤ ·)).foldr max 0 ≤ S.sup id := by
    intro S
    have hmem : ∀ l : List ℕ, (∀ x ∈ l, x ≤ S.sup id) → l.foldr max 0 ≤ S.sup id := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldr_cons]
        exact max_le (hl x (List.mem_cons_self)) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact hmem _ fun x hx => Finset.le_sup (f := id) ((Finset.mem_sort _).mp hx)
  refine ⟨le_trans h1.1 ?_, le_trans h1.2 ?_⟩
  · rw [Finset.length_sort]
    exact Nat.mul_le_mul_left _ (by have := hfold_le U; omega)
  · rw [Finset.length_sort]
    exact Nat.mul_le_mul_left _ (by have := hfold_le V; omega)

/-- Scalar evaluation of `contrApply` on `ℤ → ℤ → ZMod 2`. -/
noncomputable def contrApplyScalar (M : ℕ) : List (ℕ × ℕ) → (ℤ → ℤ → ZMod 2) → ℤ → ℤ → ZMod 2
  | [], g, b₁, b₂ => g b₁ b₂
  | p :: ms, g, b₁, b₂ =>
    ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p.1) (M : ℤ),
      ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - p.2) (M : ℤ),
        fermionPairContr M p.1 p.2 e₁ e₂ * contrApplyScalar M ms g (b₁ - e₁) (b₂ - e₂)

lemma contrApply_nil (M : ℕ) (G : ℤ → ℤ → FermionEnd) (b₁ b₂ : ℤ) :
    contrApply M [] G b₁ b₂ = G b₁ b₂ := rfl

lemma contrApply_cons (M : ℕ) (p : ℕ × ℕ) (ms : List (ℕ × ℕ)) (G : ℤ → ℤ → FermionEnd)
    (b₁ b₂ : ℤ) :
    contrApply M (p :: ms) G b₁ b₂ =
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p.1) (M : ℤ),
        ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - p.2) (M : ℤ),
          fermionPairContr M p.1 p.2 e₁ e₂ • contrApply M ms G (b₁ - e₁) (b₂ - e₂) := rfl

lemma contrApplyScalar_nil (M : ℕ) (g : ℤ → ℤ → ZMod 2) (b₁ b₂ : ℤ) :
    contrApplyScalar M [] g b₁ b₂ = g b₁ b₂ := rfl

lemma contrApplyScalar_cons (M : ℕ) (p : ℕ × ℕ) (ms : List (ℕ × ℕ)) (g : ℤ → ℤ → ZMod 2)
    (b₁ b₂ : ℤ) :
    contrApplyScalar M (p :: ms) g b₁ b₂ =
      ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p.1) (M : ℤ),
        ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - p.2) (M : ℤ),
          fermionPairContr M p.1 p.2 e₁ e₂ * contrApplyScalar M ms g (b₁ - e₁) (b₂ - e₂) := rfl

lemma contrApplyScalar_congr (M : ℕ) (ms : List (ℕ × ℕ)) {g₁ g₂ : ℤ → ℤ → ZMod 2}
    (hg : ∀ u₁ u₂, g₁ u₁ u₂ = g₂ u₁ u₂) (b₁ b₂ : ℤ) :
    contrApplyScalar M ms g₁ b₁ b₂ = contrApplyScalar M ms g₂ b₁ b₂ := by
  induction ms generalizing b₁ b₂ with
  | nil => exact hg b₁ b₂
  | cons p ms ih =>
    simp only [contrApplyScalar_cons]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [ih]

lemma contrApply_eval (M : ℕ) (ms : List (ℕ × ℕ)) (G : ℤ → ℤ → FermionEnd)
    (α β : Finset ℕ) (b₁ b₂ : ℤ) :
    contrApply M ms G b₁ b₂ (fermionDelta α) β =
      contrApplyScalar M ms (fun u₁ u₂ => G u₁ u₂ (fermionDelta α) β) b₁ b₂ := by
  induction ms generalizing b₁ b₂ with
  | nil => rfl
  | cons p ms ih =>
    simp only [contrApply_cons, contrApplyScalar_cons, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [ih]

lemma fermionPairContr_eq_zero_of_not_mem (M p q : ℕ) (e₁ e₂ : ℤ)
    (h : e₁ ∉ Finset.Icc (-(M : ℤ) - p) (M : ℤ) ∨
      e₂ ∉ Finset.Icc (-(M : ℤ) - q) (M : ℤ)) :
    fermionPairContr M p q e₁ e₂ = 0 := by
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrM : r < M := Finset.mem_range.mp hr
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  rcases h with h1 | h2
  · apply h1; simp only [Finset.mem_Icc]; constructor <;> omega
  · apply h2; simp only [Finset.mem_Icc]; constructor <;> omega

lemma contrApplyScalar_lower_bound (M : ℕ) (ms : List (ℕ × ℕ)) (g : ℤ → ℤ → ZMod 2)
    (B : ℤ) (hg : ∀ u₁ u₂ : ℤ, u₂ < -B → g u₁ u₂ = 0) :
    ∀ b₁ b₂ : ℤ, b₂ < -B - (ms.map (fun p => (p.2 : ℤ))).sum →
      contrApplyScalar M ms g b₁ b₂ = 0 := by
  induction ms with
  | nil =>
    intro b₁ b₂ hb₂
    exact hg b₁ b₂ (by simp only [List.map_nil, List.sum_nil, sub_zero] at hb₂; exact hb₂)
  | cons p ms ih =>
    rcases p with ⟨p1, p2⟩
    intro b₁ b₂ hb₂
    rw [contrApplyScalar_cons]
    refine Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ _ => ?_
    by_cases he : e₂ ≥ -(p2 : ℤ)
    · have hlt : b₂ - e₂ < -B - (ms.map (fun x => (x.2 : ℤ))).sum := by
        simp only [List.map_cons, List.sum_cons] at hb₂
        omega
      rw [ih (b₁ - e₁) (b₂ - e₂) hlt, mul_zero]
    · have h0 : fermionPairContr M p1 p2 e₁ e₂ = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [if_neg]; rintro ⟨_, rfl⟩; omega
      rw [h0, zero_mul]

lemma contrApplyScalar_clear_step (M p q : ℕ) (ms : List (ℕ × ℕ)) (g : ℤ → ℤ → ZMod 2)
    (B : ℤ) (hg : ∀ u₁ u₂ : ℤ, u₂ < -B → g u₁ u₂ = 0)
    (d₁ d₂ : ℤ) (hM : d₂ + B + (ms.map (fun x => (x.2 : ℤ))).sum + (p + q + 2 : ℕ) ≤ M) :
    clearPow (p + q + 1) (contrApplyScalar M ((p, q) :: ms) g) d₁ d₂ =
      ((Nat.choose (p + q) p : ℕ) : ZMod 2) • contrApplyScalar M ms g d₁ d₂ := by
  set L1 : ℤ := (ms.map (fun x => (x.2 : ℤ))).sum
  set B1 : ℤ := (d₁ - ((p + q + 1 : ℕ) : ℤ) - (M : ℤ))
  set B1' : ℤ := d₁ + (M : ℤ) + (p : ℤ)
  set B2 : ℤ := -B - L1
  set B2' : ℤ := d₂ + (M : ℤ) + (q : ℤ)
  have hrewrite : ∀ a ∈ Finset.range (p + q + 2),
      contrApplyScalar M ((p, q) :: ms) g (d₁ - ((p + q + 1 : ℕ) - a : ℤ)) (d₂ - a) =
      ∑ u₁ ∈ Finset.Icc B1 B1', ∑ u₂ ∈ Finset.Icc B2 B2',
        fermionPairContr M p q (d₁ - ((p + q + 1 : ℕ) - a : ℤ) - u₁) ((d₂ - a) - u₂) *
          contrApplyScalar M ms g u₁ u₂ := by
    intro a ha
    have ha' : a ≤ p + q + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [contrApplyScalar_cons]
    set b₁ := d₁ - ((p + q + 1 : ℕ) - a : ℤ)
    set b₂ := d₂ - a
    have hbij : ∑ e₁ ∈ Finset.Icc (-(M : ℤ) - p) (M : ℤ),
          ∑ e₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ),
            fermionPairContr M p q e₁ e₂ * contrApplyScalar M ms g (b₁ - e₁) (b₂ - e₂) =
        ∑ u₁ ∈ Finset.Icc (b₁ - M) (b₁ + M + p),
          ∑ u₂ ∈ Finset.Icc (b₂ - M) (b₂ + M + q),
            fermionPairContr M p q (b₁ - u₁) (b₂ - u₂) * contrApplyScalar M ms g u₁ u₂ := by
      refine Finset.sum_bij (fun e₁ _ => b₁ - e₁) ?_ ?_ ?_ ?_
      · intro e₁ he₁; simp only [Finset.mem_Icc] at he₁ ⊢; constructor <;> omega
      · intro e₁ _ e₁' _ h; omega
      · intro u₁ hu₁; simp only [Finset.mem_Icc] at hu₁
        exact ⟨b₁ - u₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
      · intro e₁ _
        refine Finset.sum_bij (fun e₂ _ => b₂ - e₂) ?_ ?_ ?_ ?_
        · intro e₂ he₂; simp only [Finset.mem_Icc] at he₂ ⊢; constructor <;> omega
        · intro e₂ _ e₂' _ h; omega
        · intro u₂ hu₂; simp only [Finset.mem_Icc] at hu₂
          exact ⟨b₂ - u₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
        · intro e₂ _; ring_nf
    rw [hbij]
    have hzero1 : ∀ u₁ : ℤ, u₁ ∉ Finset.Icc (b₁ - M) (b₁ + M + p) →
        ∑ u₂ ∈ Finset.Icc B2 B2',
          fermionPairContr M p q (b₁ - u₁) (b₂ - u₂) * contrApplyScalar M ms g u₁ u₂ = 0 := by
      intro u₁ hu₁
      refine Finset.sum_eq_zero fun u₂ _ => ?_
      have h0 := fermionPairContr_eq_zero_of_not_mem M p q (b₁ - u₁) (b₂ - u₂) (Or.inl (by
        simp only [Finset.mem_Icc] at hu₁ ⊢; omega))
      rw [h0, zero_mul]
    have hzero1' : ∀ u₁ : ℤ, u₁ ∉ Finset.Icc B1 B1' →
        ∑ u₂ ∈ Finset.Icc (b₂ - M) (b₂ + M + q),
          fermionPairContr M p q (b₁ - u₁) (b₂ - u₂) * contrApplyScalar M ms g u₁ u₂ = 0 := by
      intro u₁ hu₁
      refine Finset.sum_eq_zero fun u₂ _ => ?_
      have h0 := fermionPairContr_eq_zero_of_not_mem M p q (b₁ - u₁) (b₂ - u₂) (Or.inl (by
        simp only [Finset.mem_Icc] at hu₁ ⊢
        dsimp only [B1, B1', b₁] at hu₁ ⊢
        omega))
      rw [h0, zero_mul]
    have hsum1 : ∑ u₁ ∈ Finset.Icc (b₁ - M) (b₁ + M + p),
          ∑ u₂ ∈ Finset.Icc (b₂ - M) (b₂ + M + q),
            fermionPairContr M p q (b₁ - u₁) (b₂ - u₂) * contrApplyScalar M ms g u₁ u₂ =
        ∑ u₁ ∈ Finset.Icc B1 B1',
          ∑ u₂ ∈ Finset.Icc (b₂ - M) (b₂ + M + q),
            fermionPairContr M p q (b₁ - u₁) (b₂ - u₂) * contrApplyScalar M ms g u₁ u₂ := by
      refine Finset.sum_bij_ne_zero (fun u₁ _ _ => u₁) ?_ ?_ ?_ ?_
      · intro u₁ hu₁ hne
        by_contra hnb
        exact hne (hzero1' u₁ hnb)
      · intro u₁ _ _ u₁' _ _ h; exact h
      · intro u₁ hu₁ hne
        refine ⟨u₁, ?_, hne, rfl⟩
        by_contra hnb
        apply hne
        refine Finset.sum_eq_zero fun u₂ _ => ?_
        have h0 := fermionPairContr_eq_zero_of_not_mem M p q (b₁ - u₁) (b₂ - u₂) (Or.inl (by
          simp only [Finset.mem_Icc] at hnb ⊢; omega))
        rw [h0, zero_mul]
      · intro _ _ _; rfl
    rw [hsum1]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    refine Finset.sum_bij_ne_zero (fun u₂ _ _ => u₂) ?_ ?_ ?_ ?_
    · intro u₂ hu₂ hne
      simp only [Finset.mem_Icc] at hu₂ ⊢
      have hge : B2 ≤ u₂ := by
        by_contra hlt
        push Not at hlt
        exact hne (by rw [contrApplyScalar_lower_bound M ms g B hg u₁ u₂ hlt, mul_zero])
      exact ⟨hge, by dsimp only [B2', b₂] at hu₂ ⊢; omega⟩
    · intro u₂ _ _ u₂' _ _ h; exact h
    · intro u₂ hu₂ hne
      refine ⟨u₂, ?_, hne, rfl⟩
      by_contra hnb
      apply hne
      have h0 := fermionPairContr_eq_zero_of_not_mem M p q (b₁ - u₁) (b₂ - u₂) (Or.inr (by
        simp only [Finset.mem_Icc] at hnb ⊢; omega))
      rw [h0, zero_mul]
    · intro _ _ _; rfl
  unfold clearPow
  rw [Finset.sum_congr rfl (fun a ha => by rw [hrewrite a ha, Finset.smul_sum])]
  rw [Finset.sum_comm]
  have hswap : ∑ u₁ ∈ Finset.Icc B1 B1', ∑ a ∈ Finset.range (p + q + 2),
        ((Nat.choose (p + q + 1) a : ℕ) : ZMod 2) •
          ∑ u₂ ∈ Finset.Icc B2 B2',
            fermionPairContr M p q (d₁ - ((p + q + 1 : ℕ) - a : ℤ) - u₁) ((d₂ - a) - u₂) *
              contrApplyScalar M ms g u₁ u₂ =
      ∑ u₁ ∈ Finset.Icc B1 B1', ∑ u₂ ∈ Finset.Icc B2 B2',
        (∑ a ∈ Finset.range (p + q + 2), ((Nat.choose (p + q + 1) a : ℕ) : ZMod 2) *
          fermionPairContr M p q ((d₁ - u₁) - ((p + q + 1 : ℕ) - a : ℤ)) ((d₂ - u₂) - a)) *
          contrApplyScalar M ms g u₁ u₂ := by
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [smul_eq_mul]
    ring_nf
  rw [hswap]
  have hclean : ∀ u₁ ∈ Finset.Icc B1 B1', ∀ u₂ ∈ Finset.Icc B2 B2',
      (∑ a ∈ Finset.range (p + q + 2), ((Nat.choose (p + q + 1) a : ℕ) : ZMod 2) *
        fermionPairContr M p q ((d₁ - u₁) - ((p + q + 1 : ℕ) - a : ℤ)) ((d₂ - u₂) - a)) =
      if u₁ = d₁ ∧ u₂ = d₂ then ((Nat.choose (p + q) p : ℕ) : ZMod 2) else 0 := by
    intro u₁ _ u₂ hu₂
    have hu2 : B2 ≤ u₂ := (Finset.mem_Icc.mp hu₂).1
    have hbd : (d₂ - u₂) + (p + q + 2 : ℕ) ≤ M := by
      dsimp only [B2, L1] at hu2
      omega
    rw [fermion_single_pair_laurent_cleared_part M p q (d₁ - u₁) (d₂ - u₂) hbd]
    have heq : (d₁ - u₁ = 0 ∧ d₂ - u₂ = 0) ↔ (u₁ = d₁ ∧ u₂ = d₂) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    simp [heq]
  have hcollapse : ∑ u₁ ∈ Finset.Icc B1 B1', ∑ u₂ ∈ Finset.Icc B2 B2',
        (∑ a ∈ Finset.range (p + q + 2), ((Nat.choose (p + q + 1) a : ℕ) : ZMod 2) *
          fermionPairContr M p q ((d₁ - u₁) - ((p + q + 1 : ℕ) - a : ℤ)) ((d₂ - u₂) - a)) *
          contrApplyScalar M ms g u₁ u₂ =
      ∑ u₁ ∈ Finset.Icc B1 B1', ∑ u₂ ∈ Finset.Icc B2 B2',
        (if u₁ = d₁ ∧ u₂ = d₂ then ((Nat.choose (p + q) p : ℕ) : ZMod 2) else 0) *
          contrApplyScalar M ms g u₁ u₂ := by
    refine Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun u₂ hu₂ => ?_
    rw [hclean u₁ hu₁ u₂ hu₂]
  rw [hcollapse]
  by_cases hd : d₁ ∈ Finset.Icc B1 B1' ∧ d₂ ∈ Finset.Icc B2 B2'
  · rw [Finset.sum_eq_single d₁]
    · rw [Finset.sum_eq_single d₂]
      · simp [smul_eq_mul]
      · intro u₂ _ hu2; simp [hu2]
      · intro h; exact absurd hd.2 h
    · intro u₁ _ hu1
      refine Finset.sum_eq_zero fun u₂ _ => ?_
      simp [hu1]
    · intro h; exact absurd hd.1 h
  · have hzero : contrApplyScalar M ms g d₁ d₂ = 0 := by
      by_cases hd1 : d₁ ∈ Finset.Icc B1 B1'
      · have hd2 : d₂ ∉ Finset.Icc B2 B2' := fun h => hd ⟨hd1, h⟩
        simp only [Finset.mem_Icc, not_and, not_le] at hd2
        by_cases hle : B2 ≤ d₂
        · have : d₂ + (M : ℤ) + (q : ℤ) < d₂ := hd2 hle
          omega
        · exact contrApplyScalar_lower_bound M ms g B hg d₁ d₂
            (by dsimp only [B2, L1] at hle; omega)
      · simp only [Finset.mem_Icc, not_and, not_le] at hd1
        dsimp only [B1, B1'] at hd1
        omega
    rw [hzero, smul_zero]
    refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun u₂ _ => ?_
    split_ifs with hu
    · exact absurd ⟨hu.1 ▸ (by assumption), hu.2 ▸ (by assumption)⟩ hd
    · simp

lemma list_sum_map_cast (ms : List (ℕ × ℕ)) :
    (ms.map (fun x => (x.1 : ℤ) + (x.2 : ℤ) + 1)).sum =
      (((ms.map (fun x : ℕ × ℕ => x.1 + x.2 + 1)).sum : ℕ) : ℤ) := by
  induction ms with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    simp only [Nat.cast_add, Nat.cast_one]

lemma contrApplyScalar_clear_all (M : ℕ) (ms : List (ℕ × ℕ)) (g : ℤ → ℤ → ZMod 2)
    (B : ℤ) (hg : ∀ u₁ u₂ : ℤ, u₂ < -B → g u₁ u₂ = 0)
    (d₁ d₂ : ℤ)
    (hM : d₂ + B + (ms.map (fun x => (x.1 : ℤ) + x.2 + 1)).sum + 1 ≤ M) :
    clearPow (ms.map (fun x => x.1 + x.2 + 1)).sum (contrApplyScalar M ms g) d₁ d₂ =
      (ms.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod • g d₁ d₂ := by
  induction ms generalizing d₁ d₂ with
  | nil => simp [clearPow_zero]; rfl
  | cons x ms ih =>
    rcases x with ⟨p, q⟩
    simp only [List.map_cons, List.sum_cons]
    rw [add_comm (p + q + 1) _, ← clearPow_add]
    set L_ms := (ms.map (fun x => x.1 + x.2 + 1)).sum
    have hstep : ∀ a ∈ Finset.range (L_ms + 1),
        clearPow (p + q + 1) (contrApplyScalar M ((p, q) :: ms) g)
          (d₁ - ((L_ms : ℤ) - a)) (d₂ - a) =
        ((Nat.choose (p + q) p : ℕ) : ZMod 2) •
          contrApplyScalar M ms g (d₁ - ((L_ms : ℤ) - a)) (d₂ - a) := by
      intro a ha
      have ha' : a ≤ L_ms := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub_le : (ms.map (fun x => (x.2 : ℤ))).sum ≤ (L_ms : ℤ) := by
        dsimp [L_ms]
        clear ha ha' hM ih
        induction ms with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
          omega
      have hM_step : (d₂ - a) + B + (ms.map (fun x => (x.2 : ℤ))).sum + (p + q + 2 : ℕ) ≤ M := by
        have hLms_cast : (ms.map (fun x => (x.1 : ℤ) + (x.2 : ℤ) + 1)).sum = (L_ms : ℤ) :=
          list_sum_map_cast ms
        simp only [List.map_cons, List.sum_cons] at hM
        rw [← hLms_cast] at hsub_le
        omega
      exact contrApplyScalar_clear_step M p q ms g B hg (d₁ - ((L_ms : ℤ) - a)) (d₂ - a) hM_step
    have hcongr : clearPow L_ms (clearPow (p + q + 1) (contrApplyScalar M ((p, q) :: ms) g))
          d₁ d₂ =
        clearPow L_ms (fun b₁ b₂ =>
          ((Nat.choose (p + q) p : ℕ) : ZMod 2) • contrApplyScalar M ms g b₁ b₂) d₁ d₂ := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hstep a ha]
    rw [hcongr]
    have hpull : clearPow L_ms (fun b₁ b₂ =>
          ((Nat.choose (p + q) p : ℕ) : ZMod 2) • contrApplyScalar M ms g b₁ b₂) d₁ d₂ =
        ((Nat.choose (p + q) p : ℕ) : ZMod 2) •
          clearPow L_ms (contrApplyScalar M ms g) d₁ d₂ := by
      dsimp only [clearPow]
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring_nf
    rw [hpull,
      ih d₁ d₂ (by simp only [List.map_cons, List.sum_cons] at hM; omega),
      smul_smul, List.prod_cons]

lemma contrApplyScalar_append (M : ℕ) (ms₁ ms₂ : List (ℕ × ℕ)) (g : ℤ → ℤ → ZMod 2)
    (b₁ b₂ : ℤ) :
    contrApplyScalar M (ms₁ ++ ms₂) g b₁ b₂ =
      contrApplyScalar M ms₁ (contrApplyScalar M ms₂ g) b₁ b₂ := by
  induction ms₁ generalizing b₁ b₂ with
  | nil => rfl
  | cons p ms₁ ih =>
    rcases p with ⟨p1, p2⟩
    simp only [List.cons_append, contrApplyScalar_cons]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [ih]

lemma contrApplyScalar_singleton_lower (M p q : ℕ) (g : ℤ → ℤ → ZMod 2)
    (u₁ u₂ : ℤ) (hu₂ : u₂ < -(q : ℤ)) (hg : ∀ a b, a ≠ 0 ∨ b ≠ 0 → g a b = 0) :
    contrApplyScalar M [(p, q)] g u₁ u₂ = 0 := by
  rw [contrApplyScalar_cons]
  refine Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ _ => ?_
  by_cases he₂ : e₂ ≥ -(q : ℤ)
  · have hne : u₁ - e₁ ≠ 0 ∨ u₂ - e₂ ≠ 0 := Or.inr (by omega)
    rw [contrApplyScalar_nil, hg _ _ hne, mul_zero]
  · have h0 : fermionPairContr M p q e₁ e₂ = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]; rintro ⟨_, rfl⟩; omega
    rw [h0, zero_mul]

lemma contrApplyScalar_singleton_delta (M p q : ℕ) (b₁ b₂ : ℤ) :
    contrApplyScalar M [(p, q)] (fun u₁ u₂ => if u₁ = 0 ∧ u₂ = 0 then (1 : ZMod 2) else 0) b₁ b₂ =
      fermionPairContr M p q b₁ b₂ := by
  simp only [contrApplyScalar_cons, contrApplyScalar_nil]
  by_cases hb1 : b₁ ∈ Finset.Icc (-(M : ℤ) - p) (M : ℤ)
  · by_cases hb2 : b₂ ∈ Finset.Icc (-(M : ℤ) - q) (M : ℤ)
    · rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single b₂]
        · simp
        · intro e₂ _ he2; simp [show b₂ - e₂ ≠ 0 by omega]
        · intro h; exact absurd hb2 h
      · intro e₁ _ he1
        refine Finset.sum_eq_zero fun e₂ _ => ?_
        simp [show b₁ - e₁ ≠ 0 by omega]
      · intro h; exact absurd hb1 h
    · rw [fermionPairContr_eq_zero_of_not_mem M p q b₁ b₂ (Or.inr hb2)]
      refine Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ he₂ => ?_
      have he2' : e₂ ≠ b₂ := fun h => hb2 (h ▸ he₂)
      simp [show b₂ - e₂ ≠ 0 by omega]
  · rw [fermionPairContr_eq_zero_of_not_mem M p q b₁ b₂ (Or.inl hb1)]
    refine Finset.sum_eq_zero fun e₁ he₁ => Finset.sum_eq_zero fun e₂ _ => ?_
    have he1' : e₁ ≠ b₁ := fun h => hb1 (h ▸ he₁)
    simp [show b₁ - e₁ ≠ 0 by omega]

/-- Swapped `clearPow`: clears `(z + w)^{w}` on `fun b₁ b₂ => F b₂ b₁` by symmetry `a ↦ w - a`. -/
lemma clearPow_symm_arg {α : Type*} [AddCommMonoid α] [Module (ZMod 2) α]
    (w : ℕ) (F : ℤ → ℤ → α) (d₁ d₂ : ℤ) :
    clearPow w (fun b₁ b₂ => F b₂ b₁) d₁ d₂ =
      ∑ a ∈ Finset.range (w + 1), ((Nat.choose w a : ℕ) : ZMod 2) •
        F (d₂ - ((w : ℤ) - a)) (d₁ - a) := by
  unfold clearPow
  refine Finset.sum_bij (fun a _ => w - a) ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
  · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_range] at ha₁ ha₂; omega
  · intro a' ha'; simp only [Finset.mem_range] at ha'
    exact ⟨w - a', Finset.mem_range.mpr (by omega), by omega⟩
  · intro a ha
    have ha' : a ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Nat.choose_symm ha']
    congr 2 <;> (push_cast [ha']; ring)

lemma contrApplyScalar_clear_all_swapped (M : ℕ) (ms : List (ℕ × ℕ)) (g : ℤ → ℤ → ZMod 2)
    (B : ℤ) (hg : ∀ u₁ u₂ : ℤ, u₁ < -B → g u₂ u₁ = 0)
    (d₁ d₂ : ℤ)
    (hM : d₁ + B + (ms.map (fun x => (x.1 : ℤ) + x.2 + 1)).sum + 1 ≤ M) :
    clearPow (ms.map (fun x => x.1 + x.2 + 1)).sum
        (fun b₁ b₂ => contrApplyScalar M (ms.map Prod.swap) g b₂ b₁) d₁ d₂ =
      (ms.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod • g d₂ d₁ := by
  have hL : (ms.map (fun x => x.1 + x.2 + 1)).sum =
      ((ms.map Prod.swap).map (fun x => x.1 + x.2 + 1)).sum := by
    congr 1
    clear hM
    induction ms with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, Prod.fst_swap, Prod.snd_swap]
      rw [ih]; simp [add_comm]
  have hP : (ms.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod =
      ((ms.map Prod.swap).map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod := by
    congr 1
    clear hM hL
    induction ms with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, Prod.fst_swap, Prod.snd_swap]
      rw [ih, add_comm x.2 x.1, ← Nat.choose_symm (Nat.le_add_right x.1 x.2),
        Nat.add_sub_cancel_left]
  rw [hL, hP]
  have h1 : clearPow ((ms.map Prod.swap).map (fun x => x.1 + x.2 + 1)).sum
        (fun b₁ b₂ => contrApplyScalar M (ms.map Prod.swap) g b₂ b₁) d₁ d₂ =
      clearPow ((ms.map Prod.swap).map (fun x => x.1 + x.2 + 1)).sum
        (contrApplyScalar M (ms.map Prod.swap) g) d₂ d₁ := by
    rw [clearPow_symm_arg]
    rfl
  rw [h1]
  refine contrApplyScalar_clear_all M (ms.map Prod.swap) g B (fun u₁ u₂ h => hg u₂ u₁ h) d₂ d₁ ?_
  have hL2 : ((ms.map Prod.swap).map (fun x => (x.1 : ℤ) + x.2 + 1)).sum =
      (ms.map (fun x => (x.1 : ℤ) + x.2 + 1)).sum := by
    clear hM hL hP h1
    induction ms with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Prod.fst_swap, Prod.snd_swap]
      rw [ih]; omega
  rw [hL2]
  exact hM

lemma contrApplyScalar_perm (M : ℕ) {ms₁ ms₂ : List (ℕ × ℕ)} (h : ms₁.Perm ms₂)
    (g : ℤ → ℤ → ZMod 2) (b₁ b₂ : ℤ) :
    contrApplyScalar M ms₁ g b₁ b₂ = contrApplyScalar M ms₂ g b₁ b₂ := by
  have h' := congrFun (LinearMap.congr_fun (contrApply_perm M h
    (fun u₁ u₂ => g u₁ u₂ • (1 : FermionEnd)) b₁ b₂) (fermionDelta ∅)) ∅
  have hev : ∀ ms, (contrApply M ms (fun u₁ u₂ => g u₁ u₂ • (1 : FermionEnd)) b₁ b₂)
      (fermionDelta ∅) ∅ = contrApplyScalar M ms g b₁ b₂ := by
    intro ms
    rw [contrApply_eval]
    congr 1
    funext u₁ u₂
    simp [fermionDelta]
  rw [hev ms₁, hev ms₂] at h'
  exact h'

lemma matchings_swap_bij (I J : Finset ℕ) :
    matchings J I = (matchings I J).image (fun m => m.image Prod.swap) := by
  ext m'
  dsimp only [matchings]
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hm'_sub, hm'_match⟩
    refine ⟨m'.image Prod.swap, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hq' := Finset.mem_product.mp (hm'_sub hq)
      exact Finset.mem_product.mpr ⟨hq'.2, hq'.1⟩
    · constructor
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
        exact congrArg Prod.swap (hm'_match.2 p' hp' q' hq' hpq)
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
        exact congrArg Prod.swap (hm'_match.1 p' hp' q' hq' hpq)
    · ext ⟨a, b⟩
      simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨x, y, ⟨x', y', hxy, rfl, rfl⟩, rfl, rfl⟩; exact hxy
      · intro h; exact ⟨b, a, ⟨a, b, h, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨m, ⟨hm_sub, hm_match⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hq' := Finset.mem_product.mp (hm_sub hq)
      exact Finset.mem_product.mpr ⟨hq'.2, hq'.1⟩
    · constructor
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
        exact congrArg Prod.swap (hm_match.2 p' hp' q' hq' hpq)
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
        exact congrArg Prod.swap (hm_match.1 p' hp' q' hq' hpq)

lemma matchings_swap_injOn (I J : Finset ℕ) :
    Set.InjOn (fun m : Finset (ℕ × ℕ) => m.image Prod.swap)
      (matchings I J : Set (Finset (ℕ × ℕ))) := by
  intro m₁ _ m₂ _ heq
  ext ⟨a, b⟩
  have h1 : (b, a) ∈ m₁.image Prod.swap ↔ (b, a) ∈ m₂.image Prod.swap := by
    change (b, a) ∈ (fun m : Finset (ℕ × ℕ) => m.image Prod.swap) m₁ ↔
      (b, a) ∈ (fun m : Finset (ℕ × ℕ) => m.image Prod.swap) m₂
    rw [heq]
  simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h1
  constructor
  · intro h; rcases h1.mp ⟨a, b, h, rfl, rfl⟩ with ⟨x, y, hxy, rfl, rfl⟩; exact hxy
  · intro h; rcases h1.mpr ⟨a, b, h, rfl, rfl⟩ with ⟨x, y, hxy, rfl, rfl⟩; exact hxy

/-- Free-fermion Laurent identity `(6)` (`geometry.md §3`) at finite mode cutoff `M`:
`(z + w)^L (Y_I(z) Y_J(w) + Y_J(w) Y_I(z))` at `[z^{-s-1} w^s]` equals `C_{IJ} δ_{α, β}`. -/
theorem fermion_eq6_laurent_identity (M M₀ N_bound k : ℕ) (hk : 1 ≤ k)
    (I_emb J_emb : Geometry.IncTuple N_bound k)
    {I J : Finset ℕ} (hI : I = Finset.image (fun a => (I_emb.1 a).val) Finset.univ)
    (hJ : J = Finset.image (fun a => (J_emb.1 a).val) Finset.univ)
    (α β : Finset ℕ) (hα : α ⊆ Finset.range M₀) (hβ : β ⊆ Finset.range M₀)
    (s : ℤ)
    (hM : (k + k + 2) * (M₀ + (∑ i ∈ I, i) + (∑ j ∈ J, j) + k + s.natAbs + 3) ≤ M) :
    let L := ∑ i ∈ I, i + ∑ j ∈ J, j + k - 1
    clearPow L (fun b₁ b₂ =>
      (YOp M I b₁ * YOp M J b₂ + YOp M J b₂ * YOp M I b₁) (fermionDelta α) β) (-s - 1) s =
      Geometry.compoundBinom N_bound k I_emb J_emb * fermionDelta α β := by
  intro L
  have hIcard : I.card = k := by
    rw [hI, Finset.card_image_of_injective _ (fun a b h => I_emb.2.injective (Fin.ext h)),
      Finset.card_univ, Fintype.card_fin]
  have hJcard : J.card = k := by
    rw [hJ, Finset.card_image_of_injective _ (fun a b h => J_emb.2.injective (Fin.ext h)),
      Finset.card_univ, Fintype.card_fin]
  have hL_split : clearPow L (fun b₁ b₂ =>
      (YOp M I b₁ * YOp M J b₂ + YOp M J b₂ * YOp M I b₁) (fermionDelta α) β) (-s - 1) s =
    clearPow L (fun b₁ b₂ => (YOp M I b₁ * YOp M J b₂) (fermionDelta α) β) (-s - 1) s +
    clearPow L (fun b₁ b₂ => (YOp M J b₂ * YOp M I b₁) (fermionDelta α) β) (-s - 1) s := by
    rw [← clearPow_add_fun]
    refine clearPow_congr L (fun b₁ b₂ => rfl) (-s - 1) s
  rw [hL_split]
  have hW1 : ∀ b₁ b₂, (YOp M I b₁ * YOp M J b₂) (fermionDelta α) β =
      ∑ m ∈ matchings I J, contrApplyScalar M (m.sort (fun p q => pairLexLe p q = true))
        (fun u₁ u₂ => normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
          (fermionDelta α) β) b₁ b₂ := by
    intro b₁ b₂
    rw [wick_YOp_product]
    simp only [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact contrApply_eval M _ _ α β b₁ b₂
  have hW2 : ∀ b₁ b₂, (YOp M J b₂ * YOp M I b₁) (fermionDelta α) β =
      ∑ m ∈ matchings I J, contrApplyScalar M
        ((m.sort (fun p q => pairLexLe p q = true)).map Prod.swap)
        (fun u₂ u₁ => normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
          (fermionDelta α) β) b₂ b₁ := by
    intro b₁ b₂
    rw [wick_YOp_product]
    simp only [LinearMap.sum_apply, Finset.sum_apply]
    rw [matchings_swap_bij I J, Finset.sum_image (matchings_swap_injOn I J)]
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp only [contrMatching]
    rw [contrApply_eval]
    have hperm_swap : ((m.image Prod.swap).sort (fun p q => pairLexLe p q = true)).Perm
        ((m.sort (fun p q => pairLexLe p q = true)).map Prod.swap) := by
      have hnd1 : ((m.image Prod.swap).sort (fun p q => pairLexLe p q = true)).Nodup :=
        Finset.sort_nodup _ _
      have hnd2 : ((m.sort (fun p q => pairLexLe p q = true)).map Prod.swap).Nodup := by
        refine List.Nodup.map ?_ (Finset.sort_nodup _ _)
        exact fun a b h => Prod.swap_injective h
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro ⟨a, b⟩
      simp only [Finset.mem_sort, List.mem_map, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
        Prod.mk.injEq]
    rw [contrApplyScalar_perm M hperm_swap]
    have hdom : (m.image Prod.swap).image Prod.fst = m.image Prod.snd := by
      ext x; simp [Finset.mem_image]
    have hran : (m.image Prod.swap).image Prod.snd = m.image Prod.fst := by
      ext x; simp [Finset.mem_image]
    rw [hdom, hran]
    congr 1
    funext u₂ u₁
    rw [normalMixed_symm]
  rw [clearPow_congr L hW1, clearPow_congr L hW2, clearPow_sum_fun, clearPow_sum_fun,
    ← Finset.sum_add_distrib]
  have hfull_eq : ∑ m ∈ matchings I J,
      (clearPow L (contrApplyScalar M (m.sort (fun p q => pairLexLe p q = true))
        (fun u₁ u₂ => normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
          (fermionDelta α) β)) (-s - 1) s +
       clearPow L (fun b₁ b₂ => contrApplyScalar M
        ((m.sort (fun p q => pairLexLe p q = true)).map Prod.swap)
        (fun u₂ u₁ => normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
          (fermionDelta α) β) b₂ b₁) (-s - 1) s) =
      ∑ m ∈ (matchings I J).filter (fun m => m.card = k),
        (∏ p ∈ m, ((Nat.choose (p.1 + p.2) p.1 : ℕ) : ZMod 2)) * fermionDelta α β := by
    have hsplit : matchings I J =
        ((matchings I J).filter (fun m => m.card = k)) ∪
        ((matchings I J).filter (fun m => m.card ≠ k)) := by
      ext m; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdis : Disjoint ((matchings I J).filter (fun m => m.card = k))
        ((matchings I J).filter (fun m => m.card ≠ k)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    nth_rw 1 [hsplit]
    rw [Finset.sum_union hdis]
    have hnonfull : ∀ m ∈ (matchings I J).filter (fun m => m.card ≠ k),
        clearPow L (contrApplyScalar M (m.sort (fun p q => pairLexLe p q = true))
          (fun u₁ u₂ => normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
            (fermionDelta α) β)) (-s - 1) s +
        clearPow L (fun b₁ b₂ => contrApplyScalar M
          ((m.sort (fun p q => pairLexLe p q = true)).map Prod.swap)
          (fun u₂ u₁ => normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
            (fermionDelta α) β) b₂ b₁) (-s - 1) s = 0 := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hm_sub := (Finset.mem_filter.mp hm'.1).1
      have hm_match := (Finset.mem_filter.mp hm'.1).2
      have hm_sub' := Finset.mem_powerset.mp hm_sub
      have hcard_lt : m.card < k := by
        have hle1 : m.card ≤ I.card := by
          have := Finset.card_le_card (Finset.image_subset_iff.mpr (fun p hp =>
            (Finset.mem_product.mp (hm_sub' hp)).1))
          rw [Finset.card_image_of_injOn (fun p hp q hq h => hm_match.1 p hp q hq h)] at this
          exact this
        omega
      set ms := m.sort (fun p q => pairLexLe p q = true)
      set Lm := (ms.map (fun x => x.1 + x.2 + 1)).sum
      have hLm_eq : Lm = ∑ p ∈ m, (p.1 + p.2 + 1) := by
        dsimp [Lm, ms]
        have hperm := Finset.sort_eq m (fun p q => pairLexLe p q = true)
        rw [← Multiset.sum_coe, ← Multiset.map_coe, hperm]
        rfl
      have hLm_le : Lm ≤ L := by
        rw [hLm_eq]
        have h1 : ∑ p ∈ m, p.1 ≤ ∑ i ∈ I, i := by
          have hinj : Set.InjOn Prod.fst (m : Set (ℕ × ℕ)) :=
            fun p hp q hq h => hm_match.1 p hp q hq h
          rw [← Finset.sum_image (f := fun i : ℕ => i) hinj]
          exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun p hp =>
            (Finset.mem_product.mp (hm_sub' hp)).1)
        have h2 : ∑ p ∈ m, p.2 ≤ ∑ j ∈ J, j := by
          have hinj : Set.InjOn Prod.snd (m : Set (ℕ × ℕ)) :=
            fun p hp q hq h => hm_match.2 p hp q hq h
          rw [← Finset.sum_image (f := fun j : ℕ => j) hinj]
          exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun p hp =>
            (Finset.mem_product.mp (hm_sub' hp)).2)
        have hsum_m : ∑ p ∈ m, (p.1 + p.2 + 1) = (∑ p ∈ m, p.1) + (∑ p ∈ m, p.2) + m.card := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        omega
      obtain ⟨Lrem, hLrem⟩ := Nat.exists_eq_add_of_le hLm_le
      have hB : ∃ B₀ : ℤ, B₀ = (k : ℤ) * (M₀ + (∑ i ∈ I, i) + (∑ j ∈ J, j) + 2) ∧
          (∀ u₁ u₂ : ℤ, u₁ < -B₀ →
            normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
              (fermionDelta α) β = 0) ∧
          (∀ u₁ u₂ : ℤ, u₂ < -B₀ →
            normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
              (fermionDelta α) β = 0) := by
        refine ⟨(k : ℤ) * (M₀ + (∑ i ∈ I, i) + (∑ j ∈ J, j) + 2), rfl, ?_, ?_⟩
        · intro u₁ u₂ hu₁
          by_contra hne
          have hbd := normalMixed_support_bound M M₀ (I \ m.image Prod.fst)
            (J \ m.image Prod.snd) u₁ u₂ α β hα hβ hne
          have hU1 : (I \ m.image Prod.fst).card ≤ k :=
            le_trans (Finset.card_le_card Finset.sdiff_subset) hIcard.le
          have hU2 : (I \ m.image Prod.fst).sup id ≤ ∑ i ∈ I, i := by
            refine Finset.sup_le fun x hx => ?_
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.sdiff_subset hx)
          have hbd1_nat : u₁.natAbs ≤ k * (M₀ + ∑ i ∈ I, i + ∑ j ∈ J, j + 2) :=
            le_trans hbd.1 (Nat.mul_le_mul hU1 (by omega))
          have hbd1 : (u₁.natAbs : ℤ) ≤
              (k : ℤ) * (M₀ + (∑ i ∈ I, i : ℕ) + (∑ j ∈ J, j : ℕ) + 2) := by
            exact_mod_cast hbd1_nat
          omega
        · intro u₁ u₂ hu₂
          by_contra hne
          have hbd := normalMixed_support_bound M M₀ (I \ m.image Prod.fst)
            (J \ m.image Prod.snd) u₁ u₂ α β hα hβ hne
          have hV1 : (J \ m.image Prod.snd).card ≤ k :=
            le_trans (Finset.card_le_card Finset.sdiff_subset) hJcard.le
          have hV2 : (J \ m.image Prod.snd).sup id ≤ ∑ j ∈ J, j := by
            refine Finset.sup_le fun x hx => ?_
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.sdiff_subset hx)
          have hbd2_nat : u₂.natAbs ≤ k * (M₀ + ∑ i ∈ I, i + ∑ j ∈ J, j + 2) :=
            le_trans hbd.2 (Nat.mul_le_mul hV1 (by omega))
          have hbd2 : (u₂.natAbs : ℤ) ≤
              (k : ℤ) * (M₀ + (∑ i ∈ I, i : ℕ) + (∑ j ∈ J, j : ℕ) + 2) := by
            exact_mod_cast hbd2_nat
          omega
      rcases hB with ⟨B₀, hB0_eq, hB1, hB2⟩
      have hM_k2_nat : (k + 2) * (M₀ + ∑ i ∈ I, i + ∑ j ∈ J, j + k + s.natAbs + 3) ≤ M :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) hM
      have hM_k2_z : ((k : ℤ) + 2) *
          ((M₀ : ℤ) + (∑ i ∈ I, i : ℕ) + (∑ j ∈ J, j : ℕ) + k + s.natAbs + 3) ≤ M := by
        exact_mod_cast hM_k2_nat
      have hB_bound_z : B₀ + (L : ℤ) + (s.natAbs : ℤ) + 1 ≤ M := by
        rw [hB0_eq]
        have hL_z : (L : ℤ) ≤ (∑ i ∈ I, i : ℕ) + (∑ j ∈ J, j : ℕ) + k := by
          exact_mod_cast (by omega : L ≤ ∑ i ∈ I, i + ∑ j ∈ J, j + k)
        nlinarith [show (0 : ℤ) ≤ M₀ by omega, show (0 : ℤ) ≤ (∑ i ∈ I, i : ℕ) by omega,
          show (0 : ℤ) ≤ (∑ j ∈ J, j : ℕ) by omega, show (0 : ℤ) ≤ s.natAbs by omega,
          show (1 : ℤ) ≤ k by omega]
      rw [hLrem, add_comm Lm Lrem, ← clearPow_add Lrem Lm, ← clearPow_add Lrem Lm]
      have hC1 : clearPow Lrem (clearPow Lm (contrApplyScalar M ms
          (fun u₁ u₂ => normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
            (fermionDelta α) β))) (-s - 1) s =
        clearPow Lrem (fun b₁ b₂ =>
          (ms.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod •
            normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) b₁ b₂
              (fermionDelta α) β) (-s - 1) s := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : (a : ℤ) ≤ Lrem := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        congr 1
        refine contrApplyScalar_clear_all M ms _ B₀ hB2 _ _ ?_
        have h1 : (ms.map (fun x => (x.1 : ℤ) + x.2 + 1)).sum = (Lm : ℤ) :=
          list_sum_map_cast ms
        have hs_pos : s ≤ (s.natAbs : ℤ) := Int.le_natAbs
        have hL_sum_z : (Lm : ℤ) + (Lrem : ℤ) = (L : ℤ) := by exact_mod_cast hLrem.symm
        rw [h1]
        omega
      have hC2 : clearPow Lrem (clearPow Lm (fun b₁ b₂ => contrApplyScalar M (ms.map Prod.swap)
          (fun u₂ u₁ => normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) u₁ u₂
            (fermionDelta α) β) b₂ b₁)) (-s - 1) s =
        clearPow Lrem (fun b₁ b₂ =>
          (ms.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod •
            normalMixed M (I \ m.image Prod.fst) (J \ m.image Prod.snd) b₁ b₂
              (fermionDelta α) β) (-s - 1) s := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : (a : ℤ) ≤ Lrem := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        congr 1
        refine contrApplyScalar_clear_all_swapped M ms _ B₀ hB1 _ _ ?_
        have h1 : (ms.map (fun x => (x.1 : ℤ) + x.2 + 1)).sum = (Lm : ℤ) :=
          list_sum_map_cast ms
        have hs_neg : -s ≤ (s.natAbs : ℤ) := by
          have := Int.le_natAbs (a := -s); rw [Int.natAbs_neg] at this; exact this
        have hL_sum_z : (Lm : ℤ) + (Lrem : ℤ) = (L : ℤ) := by exact_mod_cast hLrem.symm
        rw [h1]
        omega
      rw [hC1, hC2]
      exact CharTwo.add_self_eq_zero _
    rw [Finset.sum_eq_zero hnonfull, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_filter.mp hm
    have hm_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hm'.1).1
    have hm_match := (Finset.mem_filter.mp hm'.1).2
    have hm_card : m.card = k := hm'.2
    have hdom_eq : m.image Prod.fst = I := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.image_subset_iff.mpr fun p hp => (Finset.mem_product.mp (hm_sub hp)).1
      · rw [Finset.card_image_of_injOn (fun p hp q hq h => hm_match.1 p hp q hq h), hm_card, hIcard]
    have hran_eq : m.image Prod.snd = J := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.image_subset_iff.mpr fun p hp => (Finset.mem_product.mp (hm_sub hp)).2
      · rw [Finset.card_image_of_injOn (fun p hp q hq h => hm_match.2 p hp q hq h), hm_card, hJcard]
    rw [hdom_eq, hran_eq, Finset.sdiff_self, Finset.sdiff_self]
    have hnm_empty : ∀ u₁ u₂ : ℤ,
        normalMixed M ∅ ∅ u₁ u₂ (fermionDelta α) β =
          (if u₁ = 0 ∧ u₂ = 0 then (1 : ZMod 2) else 0) * fermionDelta α β := by
      intro u₁ u₂; rw [normalMixed_empty]; split_ifs <;> simp
    simp_rw [hnm_empty]
    have hm_ne : m.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨p₀, q₀⟩, hp₀⟩ := hm_ne
    set m' := m.erase (p₀, q₀)
    set ms' := m'.sort (fun p q => pairLexLe p q = true)
    have hperm_m : (m.sort (fun p q => pairLexLe p q = true)).Perm (ms' ++ [(p₀, q₀)]) := by
      have hnd1 : (m.sort (fun p q => pairLexLe p q = true)).Nodup := Finset.sort_nodup _ _
      have hnd2 : (ms' ++ [(p₀, q₀)]).Nodup := by
        refine List.nodup_append.mpr ⟨Finset.sort_nodup _ _, List.nodup_singleton _, ?_⟩
        intro a ha b hb heq
        subst heq
        simp only [List.mem_singleton] at hb
        subst hb
        exact (Finset.mem_erase.mp ((Finset.mem_sort _).mp ha)).1 rfl
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro x
      simp only [m', ms', Finset.mem_sort, List.mem_append, List.mem_singleton, Finset.mem_erase]
      constructor
      · intro hx
        if heq : x = (p₀, q₀) then exact Or.inr heq else exact Or.inl ⟨heq, hx⟩
      · rintro (⟨_, hx⟩ | rfl)
        · exact hx
        · exact hp₀
    have hperm_swap : ((m.sort (fun p q => pairLexLe p q = true)).map Prod.swap).Perm
        ((ms'.map Prod.swap) ++ [(q₀, p₀)]) := by
      simpa [List.map_append] using hperm_m.map Prod.swap
    have hL_sum : L = (p₀ + q₀) + (ms'.map (fun x => x.1 + x.2 + 1)).sum := by
      have hsum_m : ∑ p ∈ m, (p.1 + p.2 + 1) = L + 1 := by
        have h1 : ∑ p ∈ m, p.1 = ∑ i ∈ I, i := by
          rw [← hdom_eq, Finset.sum_image (fun p hp q hq h => hm_match.1 p hp q hq h)]
        have h2 : ∑ p ∈ m, p.2 = ∑ j ∈ J, j := by
          rw [← hran_eq, Finset.sum_image (fun p hp q hq h => hm_match.2 p hp q hq h)]
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, h1, h2, hm_card]
        omega
      have hsum_m' : (ms'.map (fun x => x.1 + x.2 + 1)).sum = ∑ p ∈ m', (p.1 + p.2 + 1) := by
        dsimp [ms']
        have hperm := Finset.sort_eq m' (fun p q => pairLexLe p q = true)
        rw [← Multiset.sum_coe, ← Multiset.map_coe, hperm]
        rfl
      have hsplit_sum := Finset.add_sum_erase m (fun p : ℕ × ℕ => p.1 + p.2 + 1) hp₀
      change (p₀ + q₀ + 1) + ∑ p ∈ m', (p.1 + p.2 + 1) = ∑ p ∈ m, (p.1 + p.2 + 1) at hsplit_sum
      omega
    have hdelta_pull : ∀ (ls : List (ℕ × ℕ)) (b₁ b₂ : ℤ),
        contrApplyScalar M ls (fun u₁ u₂ =>
          (if u₁ = 0 ∧ u₂ = 0 then (1 : ZMod 2) else 0) * fermionDelta α β) b₁ b₂ =
        contrApplyScalar M ls (fun u₁ u₂ =>
          if u₁ = 0 ∧ u₂ = 0 then (1 : ZMod 2) else 0) b₁ b₂ * fermionDelta α β := by
      intro ls
      induction ls with
      | nil => intro b₁ b₂; rfl
      | cons x xs ih =>
        intro b₁ b₂
        simp only [contrApplyScalar_cons, Finset.sum_mul, mul_assoc, ih]
    have hrew1 : clearPow L (contrApplyScalar M (m.sort (fun p q => pairLexLe p q = true))
          (fun u₁ u₂ => (if u₁ = 0 ∧ u₂ = 0 then (1 : ZMod 2) else 0) * fermionDelta α β))
          (-s - 1) s =
        clearPow L (fun b₁ b₂ =>
          contrApplyScalar M ms' (fermionPairContr M p₀ q₀) b₁ b₂ * fermionDelta α β)
          (-s - 1) s := by
      refine clearPow_congr L (fun b₁ b₂ => ?_) (-s - 1) s
      rw [contrApplyScalar_perm M hperm_m, hdelta_pull, contrApplyScalar_append]
      congr 1
      refine contrApplyScalar_congr M ms' (fun u₁ u₂ => ?_) b₁ b₂
      exact contrApplyScalar_singleton_delta M p₀ q₀ u₁ u₂
    have hrew2 : clearPow L (fun b₁ b₂ =>
          contrApplyScalar M ((m.sort (fun p q => pairLexLe p q = true)).map Prod.swap)
            (fun u₂ u₁ => (if u₁ = 0 ∧ u₂ = 0 then (1 : ZMod 2) else 0) * fermionDelta α β)
            b₂ b₁) (-s - 1) s =
        clearPow L (fun b₁ b₂ =>
          contrApplyScalar M (ms'.map Prod.swap) (fun u₂ u₁ => fermionPairContr M q₀ p₀ u₂ u₁)
            b₂ b₁ * fermionDelta α β) (-s - 1) s := by
      refine clearPow_congr L (fun b₁ b₂ => ?_) (-s - 1) s
      rw [contrApplyScalar_perm M hperm_swap]
      have hswap_delta : contrApplyScalar M ((ms'.map Prod.swap) ++ [(q₀, p₀)])
            (fun u₂ u₁ => (if u₁ = 0 ∧ u₂ = 0 then (1 : ZMod 2) else 0) * fermionDelta α β)
            b₂ b₁ =
          contrApplyScalar M ((ms'.map Prod.swap) ++ [(q₀, p₀)])
            (fun u₂ u₁ => (if u₂ = 0 ∧ u₁ = 0 then (1 : ZMod 2) else 0) * fermionDelta α β)
            b₂ b₁ := by
        refine contrApplyScalar_congr M _ (fun u₂ u₁ => ?_) b₂ b₁
        simp only [and_comm]
      rw [hswap_delta, hdelta_pull, contrApplyScalar_append]
      congr 1
      refine contrApplyScalar_congr M (ms'.map Prod.swap) (fun u₂ u₁ => ?_) b₂ b₁
      exact contrApplyScalar_singleton_delta M q₀ p₀ u₂ u₁
    have hpull_clear : ∀ (F : ℤ → ℤ → ZMod 2),
        clearPow L (fun b₁ b₂ => F b₁ b₂ * fermionDelta α β) (-s - 1) s =
        clearPow L F (-s - 1) s * fermionDelta α β := by
      intro F
      dsimp only [clearPow]
      simp only [smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew1, hrew2, hpull_clear, hpull_clear, ← add_mul]
    congr 1
    rw [hL_sum, ← clearPow_add (p₀ + q₀), ← clearPow_add (p₀ + q₀)]
    set Lms := (ms'.map (fun x => x.1 + x.2 + 1)).sum
    have hM2_nat : 2 * (M₀ + ∑ i ∈ I, i + ∑ j ∈ J, j + k + s.natAbs + 3) ≤ M :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hM
    have hM2_z : 2 * ((M₀ : ℤ) + (∑ i ∈ I, i : ℕ) + (∑ j ∈ J, j : ℕ) + k + s.natAbs + 3) ≤ M := by
      exact_mod_cast hM2_nat
    have hp0_le_z : (p₀ : ℤ) ≤ (∑ i ∈ I, i : ℕ) := by
      exact_mod_cast Finset.single_le_sum (f := fun i : ℕ => i)
        (fun _ _ => Nat.zero_le _) (hdom_eq ▸ Finset.mem_image.mpr ⟨(p₀, q₀), hp₀, rfl⟩)
    have hq0_le_z : (q₀ : ℤ) ≤ (∑ j ∈ J, j : ℕ) := by
      exact_mod_cast Finset.single_le_sum (f := fun j : ℕ => j)
        (fun _ _ => Nat.zero_le _) (hran_eq ▸ Finset.mem_image.mpr ⟨(p₀, q₀), hp₀, rfl⟩)
    have hC1 : ∀ a ∈ Finset.range (p₀ + q₀ + 1),
        clearPow Lms (contrApplyScalar M ms' (fermionPairContr M p₀ q₀))
          (-s - 1 - ((p₀ + q₀ : ℕ) - a : ℤ)) (s - a) =
        (ms'.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod •
          fermionPairContr M p₀ q₀ (-s - 1 - ((p₀ + q₀ : ℕ) - a : ℤ)) (s - a) := by
      intro a ha
      refine contrApplyScalar_clear_all M ms' (fermionPairContr M p₀ q₀) (q₀ : ℤ)
        (fun u₁ u₂ hu₂ => ?_) _ _ ?_
      · unfold fermionPairContr
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [if_neg]; rintro ⟨_, rfl⟩; omega
      · have ha' : (a : ℤ) ≤ p₀ + q₀ := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hs_pos : s ≤ (s.natAbs : ℤ) := Int.le_natAbs
        have hLms_le : (ms'.map (fun x => (x.1 : ℤ) + x.2 + 1)).sum ≤ L := by
          rw [list_sum_map_cast]
          exact_mod_cast (by omega : (ms'.map (fun x => x.1 + x.2 + 1)).sum ≤ L)
        omega
    have hC2 : ∀ a ∈ Finset.range (p₀ + q₀ + 1),
        clearPow Lms (fun b₁ b₂ => contrApplyScalar M (ms'.map Prod.swap)
          (fun u₂ u₁ => fermionPairContr M q₀ p₀ u₂ u₁) b₂ b₁)
          (-s - 1 - ((p₀ + q₀ : ℕ) - a : ℤ)) (s - a) =
        (ms'.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod •
          fermionPairContr M q₀ p₀ (s - a) (-s - 1 - ((p₀ + q₀ : ℕ) - a : ℤ)) := by
      intro a ha
      refine contrApplyScalar_clear_all_swapped M ms' (fermionPairContr M q₀ p₀) (p₀ : ℤ)
        (fun u₁ u₂ hu₁ => ?_) _ _ ?_
      · unfold fermionPairContr
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [if_neg]; rintro ⟨_, rfl⟩; omega
      · have ha' : (a : ℤ) ≤ p₀ + q₀ := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hs_neg : -s ≤ (s.natAbs : ℤ) := by
          have := Int.le_natAbs (a := -s); rw [Int.natAbs_neg] at this; exact this
        have hLms_le : (ms'.map (fun x => (x.1 : ℤ) + x.2 + 1)).sum ≤ L := by
          rw [list_sum_map_cast]
          exact_mod_cast (by omega : (ms'.map (fun x => x.1 + x.2 + 1)).sum ≤ L)
        omega
    have hsum1 : clearPow (p₀ + q₀) (clearPow Lms (contrApplyScalar M ms'
          (fermionPairContr M p₀ q₀))) (-s - 1) s =
        (ms'.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod •
          clearPow (p₀ + q₀) (fermionPairContr M p₀ q₀) (-s - 1) s := by
      nth_rw 1 [clearPow]
      rw [Finset.sum_congr rfl (fun a ha => by rw [hC1 a ha])]
      unfold clearPow
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_comm]
    have hsum2 : clearPow (p₀ + q₀) (clearPow Lms (fun b₁ b₂ => contrApplyScalar M
          (ms'.map Prod.swap) (fun u₂ u₁ => fermionPairContr M q₀ p₀ u₂ u₁) b₂ b₁)) (-s - 1) s =
        (ms'.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod •
          clearPow (p₀ + q₀) (fun b₁ b₂ => fermionPairContr M q₀ p₀ b₂ b₁) (-s - 1) s := by
      nth_rw 1 [clearPow]
      rw [Finset.sum_congr rfl (fun a ha => by rw [hC2 a ha])]
      unfold clearPow
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_comm]
    rw [hsum1, hsum2, ← smul_add]
    have hid := fermion_single_pair_laurent_id M p₀ q₀ s (by omega)
    have hclear_eq : clearPow (p₀ + q₀) (fermionPairContr M p₀ q₀) (-s - 1) s +
        clearPow (p₀ + q₀) (fun b₁ b₂ => fermionPairContr M q₀ p₀ b₂ b₁) (-s - 1) s =
        ((Nat.choose (p₀ + q₀) p₀ : ℕ) : ZMod 2) := by
      dsimp only [clearPow] at *
      simpa [smul_eq_mul, mul_add, Finset.sum_add_distrib] using hid
    rw [hclear_eq, smul_eq_mul]
    have hprod_m' : (ms'.map (fun x => ((Nat.choose (x.1 + x.2) x.1 : ℕ) : ZMod 2))).prod =
        ∏ p ∈ m', ((Nat.choose (p.1 + p.2) p.1 : ℕ) : ZMod 2) := by
      dsimp [ms']
      have hperm := Finset.sort_eq m' (fun p q => pairLexLe p q = true)
      rw [← Multiset.prod_coe, ← Multiset.map_coe, hperm]
      rfl
    rw [hprod_m', mul_comm _ ((Nat.choose (p₀ + q₀) p₀ : ℕ) : ZMod 2)]
    exact Finset.mul_prod_erase m (fun p : ℕ × ℕ => ((Nat.choose (p.1 + p.2) p.1 : ℕ) : ZMod 2)) hp₀
  rw [hfull_eq, ← Finset.sum_mul]
  congr 1
  rw [Geometry.compoundBinom, Matrix.det_apply']
  symm
  refine Finset.sum_bij (fun σ _ => Finset.univ.image (fun a : Fin k =>
      ((I_emb.1 (σ a)).val, (J_emb.1 a).val))) ?_ ?_ ?_ ?_
  · intro σ _
    dsimp only [matchings]
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      rw [hI, hJ]
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · constructor
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
        have hab : a = b := σ.injective (I_emb.2.injective (Fin.ext hpq))
        subst hab; rfl
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
        have hab : a = b := J_emb.2.injective (Fin.ext hpq)
        subst hab; rfl
    · rw [Finset.card_image_of_injective _ (fun a b h =>
        J_emb.2.injective (Fin.ext (congrArg Prod.snd h))), Finset.card_univ, Fintype.card_fin]
  · intro σ₁ _ σ₂ _ heq
    ext a
    have hmem : ((I_emb.1 (σ₁ a)).val, (J_emb.1 a).val) ∈
        Finset.univ.image (fun b : Fin k => ((I_emb.1 (σ₂ b)).val, (J_emb.1 b).val)) :=
      heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
    rcases Finset.mem_image.mp hmem with ⟨b, _, hpair⟩
    have hab : a = b := J_emb.2.injective (Fin.ext (congrArg Prod.snd hpair).symm)
    subst hab
    exact congrArg Fin.val (I_emb.2.injective (Fin.ext (congrArg Prod.fst hpair).symm))
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hm_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hm'.1).1
    have hm_match := (Finset.mem_filter.mp hm'.1).2
    have hdom_eq : m.image Prod.fst = I := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.image_subset_iff.mpr fun p hp => (Finset.mem_product.mp (hm_sub hp)).1
      · rw [Finset.card_image_of_injOn (fun p hp q hq h => hm_match.1 p hp q hq h), hm'.2, hIcard]
    have hran_eq : m.image Prod.snd = J := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.image_subset_iff.mpr fun p hp => (Finset.mem_product.mp (hm_sub hp)).2
      · rw [Finset.card_image_of_injOn (fun p hp q hq h => hm_match.2 p hp q hq h), hm'.2, hJcard]
    have hex : ∀ b : Fin k, ∃ a : Fin k, ((I_emb.1 a).val, (J_emb.1 b).val) ∈ m := by
      intro b
      have hbJ : (J_emb.1 b).val ∈ J := hJ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
      rw [← hran_eq, Finset.mem_image] at hbJ
      rcases hbJ with ⟨p, hp, hpb⟩
      have hpI : p.1 ∈ I := (Finset.mem_product.mp (hm_sub hp)).1
      rw [hI, Finset.mem_image] at hpI
      rcases hpI with ⟨a, _, hpa⟩
      exact ⟨a, by rw [hpa, ← hpb, Prod.mk.eta]; exact hp⟩
    choose f hf using hex
    have hfinj : Function.Injective f := by
      intro b₁ b₂ hfb
      have heq := hm_match.1 _ (hf b₁) _ (hf b₂) (by simp [hfb])
      exact J_emb.2.injective (Fin.ext (congrArg Prod.snd heq))
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      exact hf a
    · rw [Finset.card_image_of_injective _ (fun a b h =>
        J_emb.2.injective (Fin.ext (congrArg Prod.snd h))), Finset.card_univ, Fintype.card_fin,
        hm'.2]
  · intro σ _
    have hsgn : ((Equiv.Perm.sign σ : ℤ) : ZMod 2) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
    rw [hsgn, one_mul]
    rw [Finset.prod_image (fun a _ b _ h =>
      J_emb.2.injective (Fin.ext (congrArg Prod.snd h)))]
    refine Finset.prod_congr rfl fun a _ => ?_
    unfold Geometry.binomMat
    rfl

/-! ### Section 1B (`geometry.md §3`): Compound Inversion, Partition Asymptotics, Rank `(7)` -/

section FermionTwoTermFactorization

/-- Count of subsets `I ⊆ ℕ` with `fermionEnergy I ≤ H` (`D(H)` in `geometry.md §3`). -/
noncomputable def fermionStateCount (H : ℝ) : ℕ :=
  letI := Classical.propDecidable
  if H < 0 then 0
  else ((Finset.range (Nat.floor H + 1)).powerset.filter
    (fun I => Geometry.fermionEnergy I ≤ H)).card

lemma fermionEnergy_nonneg (I : Finset ℕ) : 0 ≤ Geometry.fermionEnergy I := by
  unfold Geometry.fermionEnergy
  exact Finset.sum_nonneg fun i _ => by positivity

lemma subset_range_of_fermionEnergy_le {I : Finset ℕ} {H : ℝ} (hI : Geometry.fermionEnergy I ≤ H) :
    I ⊆ Finset.range (Nat.floor H + 1) := by
  intro i hi
  have h1 : (i : ℝ) + 1 / 2 ≤ Geometry.fermionEnergy I := by
    unfold Geometry.fermionEnergy
    exact Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) + 1 / 2)
      (fun j _ => by positivity) hi
  have hH : 0 ≤ H := le_trans (fermionEnergy_nonneg I) hI
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.le_floor (by linarith)

lemma fermionStateCount_eq_card_range {N : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hN : Nat.floor H + 1 ≤ N) :
    fermionStateCount H =
      (letI := Classical.propDecidable;
        ((Finset.range N).powerset.filter (fun I => Geometry.fermionEnergy I ≤ H)).card) := by
  classical
  unfold fermionStateCount
  rw [if_neg (not_lt.mpr hH)]
  congr 1
  ext I
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hE⟩
    exact ⟨hsub.trans (Finset.range_mono hN), hE⟩
  · rintro ⟨_, hE⟩
    exact ⟨subset_range_of_fermionEnergy_le hE, hE⟩

lemma fermionStateCount_mono {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) :
    fermionStateCount H₁ ≤ fermionStateCount H₂ := by
  classical
  by_cases h1 : H₁ < 0
  · unfold fermionStateCount
    rw [if_pos h1]
    exact Nat.zero_le _
  · push Not at h1
    have h2 : 0 ≤ H₂ := le_trans h1 h
    have hN : Nat.floor H₁ + 1 ≤ Nat.floor H₂ + 1 :=
      Nat.succ_le_succ (Nat.floor_mono h)
    rw [fermionStateCount_eq_card_range h1 hN, fermionStateCount_eq_card_range h2 le_rfl]
    refine Finset.card_le_card fun I hI => ?_
    simp only [Finset.mem_filter] at hI ⊢
    exact ⟨hI.1, le_trans hI.2 h⟩

lemma nonempty_fermionStateCount_pos {H : ℝ} (hH : 0 ≤ H) : 1 ≤ fermionStateCount H := by
  classical
  rw [fermionStateCount_eq_card_range hH le_rfl]
  refine Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
  unfold Geometry.fermionEnergy
  simp [hH]

lemma fermionStateCount_nonempty_eq {H : ℝ} (hH : 0 ≤ H) :
    (letI := Classical.propDecidable;
      ((Finset.range (Nat.floor H + 1)).powerset.filter
        (fun I => I.Nonempty ∧ Geometry.fermionEnergy I ≤ H)).card) =
      fermionStateCount H - 1 := by
  classical
  rw [fermionStateCount_eq_card_range hH le_rfl]
  set S := (Finset.range (Nat.floor H + 1)).powerset.filter
    (fun I => Geometry.fermionEnergy I ≤ H)
  have h0 : (∅ : Finset ℕ) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    unfold Geometry.fermionEnergy
    simp [hH]
  have hfilter : ((Finset.range (Nat.floor H + 1)).powerset.filter
      (fun I => I.Nonempty ∧ Geometry.fermionEnergy I ≤ H)) = S.erase ∅ := by
    ext I
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset,
      Finset.nonempty_iff_ne_empty]
    tauto
  rw [← Finset.card_erase_of_mem h0]
  convert congrArg Finset.card hfilter

/-- Increasing `k`-tuples in `Fin M₀` whose mode energy is at most `H`. -/
abbrev IncH (M₀ k : ℕ) (H : ℝ) :=
  { I : Geometry.IncTuple M₀ k //
    Geometry.fermionEnergy (Finset.univ.image (fun a => (I.1 a).val)) ≤ H }

/-- Restricted compound Pascal matrix on `IncH M₀ k H`. -/
def pascalH (M₀ k : ℕ) (H : ℝ) : Matrix (IncH M₀ k H) (IncH M₀ k H) (ZMod 2) :=
  fun I J => Geometry.compoundPascal M₀ k I.1 J.1

/-- Restricted compound Hankel binomial matrix on `IncH M₀ k H`. -/
def binomH (M₀ k : ℕ) (H : ℝ) : Matrix (IncH M₀ k H) (IncH M₀ k H) (ZMod 2) :=
  fun I J => Geometry.compoundBinom M₀ k I.1 J.1

lemma fermionEnergy_le_of_entry_le {M₀ k : ℕ} (I J : Geometry.IncTuple M₀ k)
    (hle : ∀ a : Fin k, J.1 a ≤ I.1 a) :
    Geometry.fermionEnergy (Finset.univ.image (fun a => (J.1 a).val)) ≤
      Geometry.fermionEnergy (Finset.univ.image (fun a => (I.1 a).val)) := by
  have hsumJ : Geometry.fermionEnergy (Finset.univ.image (fun a => (J.1 a).val)) =
      ∑ a : Fin k, ((J.1 a).val : ℝ) + (k : ℝ) / 2 := by
    unfold Geometry.fermionEnergy
    rw [Finset.sum_image (fun a _ b _ h => J.2.injective (Fin.ext h)), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsumI : Geometry.fermionEnergy (Finset.univ.image (fun a => (I.1 a).val)) =
      ∑ a : Fin k, ((I.1 a).val : ℝ) + (k : ℝ) / 2 := by
    unfold Geometry.fermionEnergy
    rw [Finset.sum_image (fun a _ b _ h => I.2.injective (Fin.ext h)), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hsumJ, hsumI]
  gcongr with a
  exact Fin.le_iff_val_le_val.mp (hle a)

lemma pascalH_mul_transpose (M₀ k : ℕ) (H : ℝ) :
    pascalH M₀ k H * (pascalH M₀ k H).transpose = binomH M₀ k H := by
  ext I J
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pascalH, binomH]
  have hfull := congrFun (congrFun (Geometry.pascal_hankel_invertible_zmod2.2 M₀ k).1 I.1) J.1
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hfull
  rw [← hfull]
  refine Fintype.sum_of_injective (fun K : IncH M₀ k H => K.1) Subtype.val_injective
    (f := fun K : IncH M₀ k H =>
      Geometry.compoundPascal M₀ k I.1 K.1 * Geometry.compoundPascal M₀ k J.1 K.1)
    (g := fun K : Geometry.IncTuple M₀ k =>
      Geometry.compoundPascal M₀ k I.1 K * Geometry.compoundPascal M₀ k J.1 K)
    (fun K hK => ?_) (fun _ => rfl)
  by_contra hne
  have hK_gt : ¬ Geometry.fermionEnergy (Finset.univ.image (fun a => (K.1 a).val)) ≤ H :=
    fun h => hK ⟨⟨K, h⟩, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin k, I.1.1 a₀ < K.1 a₀ := by
    by_contra hcon
    push Not at hcon
    exact hK_gt (le_trans (fermionEnergy_le_of_entry_le I.1 K hcon) I.2)
  have hz : Geometry.compoundPascal M₀ k I.1 K = 0 :=
    Geometry.det_pascal_submatrix_eq_zero I.1 K ha₀
  exact hne (by rw [hz, zero_mul])

lemma pascalH_det (M₀ k : ℕ) (H : ℝ) : (pascalH M₀ k H).det = 1 := by
  have hle : ∀ I J : IncH M₀ k H, pascalH M₀ k H I J ≠ 0 → ∀ a, J.1.1 a ≤ I.1.1 a := by
    intro I J h a
    by_contra hlt
    push Not at hlt
    exact h (Geometry.det_pascal_submatrix_eq_zero I.1 J.1 hlt)
  have htri : (pascalH M₀ k H).transpose.BlockTriangular
      (fun I : IncH M₀ k H => ∑ a, (I.1.1 a).val) := by
    intro I J hJI
    by_contra hne
    have h1 := hle J I hne
    have h2 : ∑ a, (I.1.1 a).val ≤ ∑ a, (J.1.1 a).val :=
      Finset.sum_le_sum fun a _ => Fin.le_iff_val_le_val.mp (h1 a)
    exact absurd hJI (not_lt.mpr h2)
  rw [← Matrix.det_transpose, htri.det]
  refine Finset.prod_eq_one fun n _ => ?_
  have hblk : (pascalH M₀ k H).transpose.toSquareBlock
      (fun I : IncH M₀ k H => ∑ a, (I.1.1 a).val) n = 1 := by
    ext ⟨I, hI⟩ ⟨J, hJ⟩
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    by_cases hIJ : I = J
    · subst hIJ
      simp [pascalH, Geometry.compoundPascal, Geometry.det_pascal_submatrix_self I.1.1 I.1.2]
    · rw [if_neg (fun h => hIJ (congrArg Subtype.val h))]
      by_contra hne
      have h1 := hle J I hne
      apply hIJ
      have hsum : ∑ a, (I.1.1 a).val = ∑ a, (J.1.1 a).val := hI.trans hJ.symm
      have hiff := Finset.sum_eq_sum_iff_of_le
        (s := Finset.univ) (f := fun a => (I.1.1 a).val) (g := fun a => (J.1.1 a).val)
        (fun a _ => Fin.le_iff_val_le_val.mp (h1 a))
      exact Subtype.ext (Subtype.ext (funext fun a =>
        Fin.ext (hiff.mp hsum a (Finset.mem_univ a))))
  rw [hblk, Matrix.det_one]

lemma binomH_inv_mul (M₀ k : ℕ) (H : ℝ) : (binomH M₀ k H)⁻¹ * binomH M₀ k H = 1 := by
  have hdet : (binomH M₀ k H).det = 1 := by
    rw [← pascalH_mul_transpose, Matrix.det_mul, Matrix.det_transpose, pascalH_det, one_mul]
  exact Matrix.nonsing_inv_mul _ (hdet ▸ isUnit_one)

lemma psiCOp_support_range (M i : ℕ) (b : ℤ) (f : Finset ℕ → ZMod 2)
    (hf : ∀ S : Finset ℕ, f S ≠ 0 → S ⊆ Finset.range M) :
    ∀ S : Finset ℕ, psiCOp M i b f S ≠ 0 → S ⊆ Finset.range M := by
  intro S hS
  unfold psiCOp at hS
  split_ifs at hS with h
  · change _ * Geometry.insertOp (b.toNat + i) f S ≠ 0 at hS
    unfold Geometry.insertOp at hS
    split_ifs at hS with hmem
    · have hne : f (S.erase (b.toNat + i)) ≠ 0 := right_ne_zero_of_mul hS
      have hsub := hf _ hne
      intro x hx
      by_cases hx' : x = b.toNat + i
      · subst hx'; exact Finset.mem_range.mpr h.2
      · exact hsub (Finset.mem_erase.mpr ⟨hx', hx⟩)
    · simp at hS
  · simp at hS

lemma psiAOp_support_range (M i : ℕ) (b : ℤ) (f : Finset ℕ → ZMod 2)
    (hf : ∀ S : Finset ℕ, f S ≠ 0 → S ⊆ Finset.range M) :
    ∀ S : Finset ℕ, psiAOp M i b f S ≠ 0 → S ⊆ Finset.range M := by
  intro S hS
  unfold psiAOp at hS
  split_ifs at hS with h
  · change _ * Geometry.deleteOp ((-b - 1).toNat - i) f S ≠ 0 at hS
    unfold Geometry.deleteOp at hS
    split_ifs at hS with hmem
    · simp at hS
    · have hne : f (insert ((-b - 1).toNat - i) S) ≠ 0 := right_ne_zero_of_mul hS
      exact Finset.Subset.trans (Finset.subset_insert _ _) (hf _ hne)
  · simp at hS

lemma YOpList_support_range (M : ℕ) (L : List ℕ) (b : ℤ) (f : Finset ℕ → ZMod 2)
    (hf : ∀ S : Finset ℕ, f S ≠ 0 → S ⊆ Finset.range M) :
    ∀ S : Finset ℕ, YOpList M L b f S ≠ 0 → S ⊆ Finset.range M := by
  induction L generalizing b f with
  | nil =>
    intro S hS
    unfold YOpList at hS
    split_ifs at hS
    · exact hf S hS
    · simp at hS
  | cons i xs ih =>
    intro S hS
    unfold YOpList at hS
    simp only [LinearMap.sum_apply, Finset.sum_apply] at hS
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    by_cases h1 : psiCOp M i e (YOpList M xs (b - e) f) S ≠ 0
    · exact psiCOp_support_range M i e _ (ih (b - e) f hf) S h1
    · push Not at h1
      have h2 : YOpList M xs (b - e) (psiAOp M i e f) S ≠ 0 := by
        intro hz
        apply he
        change psiCOp M i e (YOpList M xs (b - e) f) S +
            YOpList M xs (b - e) (psiAOp M i e f) S = 0
        rw [h1, hz, add_zero]
      exact ih (b - e) _ (psiAOp_support_range M i e f hf) S h2

lemma YOp_support_range (M : ℕ) (I : Finset ℕ) (b : ℤ) {α : Finset ℕ}
    (hα : α ⊆ Finset.range M) :
    ∀ γ : Finset ℕ, YOp M I b (fermionDelta α) γ ≠ 0 → γ ⊆ Finset.range M := by
  intro γ hγ
  unfold YOp at hγ
  refine YOpList_support_range M (I.sort (· ≤ ·)) b (fermionDelta α) (fun S hS => ?_) γ hγ
  unfold fermionDelta at hS
  split_ifs at hS with heq
  · subst heq; exact hα
  · exact absurd rfl hS

lemma fermionVec_eq_sum_delta (M : ℕ) (f : Finset ℕ → ZMod 2)
    (hf : ∀ S : Finset ℕ, f S ≠ 0 → S ⊆ Finset.range M) :
    f = ∑ γ ∈ (Finset.range M).powerset, f γ • fermionDelta γ := by
  funext S
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hS : S ⊆ Finset.range M
  · rw [Finset.sum_eq_single S]
    · simp [fermionDelta]
    · intro γ _ hγS
      have : fermionDelta γ S = 0 := if_neg (Ne.symm hγS)
      rw [this, mul_zero]
    · intro hmem; exact absurd (Finset.mem_powerset.mpr hS) hmem
  · have hzero : f S = 0 := by
      by_contra hne
      exact hS (hf S hne)
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hγS : S ≠ γ := fun h => hS (h ▸ Finset.mem_powerset.mp hγ)
    have : fermionDelta γ S = 0 := if_neg hγS
    rw [this, mul_zero]

lemma YOp_comp_eval (M : ℕ) (I J : Finset ℕ) (b₁ b₂ : ℤ) {α : Finset ℕ}
    (hα : α ⊆ Finset.range M) (β : Finset ℕ) :
    (YOp M I b₁ * YOp M J b₂) (fermionDelta α) β =
      ∑ γ ∈ (Finset.range M).powerset,
        YOp M J b₂ (fermionDelta α) γ * YOp M I b₁ (fermionDelta γ) β := by
  change (YOp M I b₁) ((YOp M J b₂) (fermionDelta α)) β = _
  conv_lhs =>
    rw [fermionVec_eq_sum_delta M (YOp M J b₂ (fermionDelta α))
      (YOp_support_range M J b₂ hα)]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Packing local wire segments for `edges : m → V × V` with widths `w : m → ℕ` into `wireArray`. -/
noncomputable def edgePackEquiv {V m : Type*} [Fintype V] [DecidableEq V]
    [Fintype m] [DecidableEq m] (edges : m → V × V) (w : m → ℕ) (u v : V) :
    ((k : {k : m // edges k = (u, v)}) → Fin (2 ^ w k.val)) ≃
      Fin (2 ^ (∑ k : m, if edges k = (u, v) then w k else 0)) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun k : m => edges k = (u, v)),
      ← Finset.sum_coe_sort (Finset.univ.filter (fun k => edges k = (u, v)))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ (fun _ => rfl))

/-- Unpack one endpoint side (`false` = source, `true` = target) of a `wireArray` assignment. -/
noncomputable def logicalUnpackSide {V m : Type*} [Fintype V] [DecidableEq V]
    [Fintype m] [DecidableEq m] (edges : m → V × V) (w : m → ℕ) (fl : Bool)
    (assn : (i : Fin (wireArray (fun u v =>
        ∑ k : m, if edges k = (u, v) then w k else 0)).numLegs) →
      Fin ((wireArray (fun u v =>
        ∑ k : m, if edges k = (u, v) then w k else 0)).dim i)) :
    (k : m) → Fin (2 ^ w k) := fun k =>
  let eIdx := Fintype.equivFin (V × V × Bool)
  let u := (edges k).1
  let v := (edges k).2
  let idx := eIdx (u, v, fl)
  have hdim : (wireArray (fun u' v' => ∑ k' : m,
      if edges k' = (u', v') then w k' else 0)).dim idx =
      2 ^ (∑ k' : m, if edges k' = (u, v) then w k' else 0) := by
    dsimp [wireArray]
    rw [eIdx.symm_apply_apply]
  (edgePackEquiv edges w u v).symm (Fin.cast hdim (assn idx)) ⟨k, Prod.mk.eta⟩

/-- Pack source and target endpoint maps into a `wireArray` leg assignment. -/
noncomputable def logicalPackFull {V m : Type*} [Fintype V] [DecidableEq V]
    [Fintype m] [DecidableEq m] (edges : m → V × V) (w : m → ℕ) :
    (((k : m) → Fin (2 ^ w k)) × ((k : m) → Fin (2 ^ w k))) ≃
      ((i : Fin (wireArray (fun u v =>
          ∑ k : m, if edges k = (u, v) then w k else 0)).numLegs) →
        Fin ((wireArray (fun u v =>
          ∑ k : m, if edges k = (u, v) then w k else 0)).dim i)) :=
  let eIdx := Fintype.equivFin (V × V × Bool)
  { toFun := fun ⟨x₀, x₁⟩ i =>
      let u := (eIdx.symm i).1; let v := (eIdx.symm i).2.1; let fl := (eIdx.symm i).2.2
      have hdim : 2 ^ (∑ k : m, if edges k = (u, v) then w k else 0) =
          (wireArray (fun u' v' => ∑ k : m,
            if edges k = (u', v') then w k else 0)).dim i := rfl
      Fin.cast hdim (edgePackEquiv edges w u v (fun k => if fl then x₁ k.val else x₀ k.val))
    invFun := fun a => (logicalUnpackSide edges w false a, logicalUnpackSide edges w true a)
    left_inv := by
      rintro ⟨x₀, x₁⟩
      have hpt : ∀ (fl : Bool) (k : m) (p : V × V × Bool)
          (hp : p = ((edges k).1, (edges k).2, fl))
          (hdim1 : (wireArray (fun u' v' => ∑ k' : m,
              if edges k' = ((edges k).1, (edges k).2) then w k' else 0)).dim
              (eIdx ((edges k).1, (edges k).2, fl)) =
            2 ^ (∑ k' : m, if edges k' = ((edges k).1, (edges k).2) then w k' else 0))
          (hdim2 : 2 ^ (∑ k' : m, if edges k' = (p.1, p.2.1) then w k' else 0) =
            (wireArray (fun u' v' => ∑ k' : m,
              if edges k' = ((edges k).1, (edges k).2) then w k' else 0)).dim
              (eIdx ((edges k).1, (edges k).2, fl))),
          (edgePackEquiv edges w (edges k).1 (edges k).2).symm
            (Fin.cast hdim1 (Fin.cast hdim2 (edgePackEquiv edges w p.1 p.2.1
              (fun k₁ => if p.2.2 then x₁ k₁.val else x₀ k₁.val)))) ⟨k, Prod.mk.eta⟩ =
            if fl then x₁ k else x₀ k := by
        intro fl k p hp hdim1 hdim2
        subst hp
        simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
      apply Prod.ext
      · funext k
        exact hpt false k (eIdx.symm (eIdx ((edges k).1, (edges k).2, false)))
          (eIdx.symm_apply_apply _) (by dsimp [wireArray])
          (by dsimp [wireArray]; rw [eIdx.symm_apply_apply])
      · funext k
        exact hpt true k (eIdx.symm (eIdx ((edges k).1, (edges k).2, true)))
          (eIdx.symm_apply_apply _) (by dsimp [wireArray])
          (by dsimp [wireArray]; rw [eIdx.symm_apply_apply])
    right_inv := by
      intro a
      funext i
      have haux : ∀ (u₁ v₁ u₂ v₂ : V) (h1 : u₁ = u₂) (h2 : v₁ = v₂) (fl : Bool) (k : m)
          (hk₁ : edges k = (u₁, v₁)) (hk₂ : edges k = (u₂, v₂))
          (hdim1 : (wireArray (fun u' v' => ∑ k' : m,
              if edges k' = (u', v') then w k' else 0)).dim (eIdx (u₁, v₁, fl)) =
            2 ^ (∑ k' : m, if edges k' = (u₁, v₁) then w k' else 0))
          (hdim2 : (wireArray (fun u' v' => ∑ k' : m,
              if edges k' = (u', v') then w k' else 0)).dim (eIdx (u₂, v₂, fl)) =
            2 ^ (∑ k' : m, if edges k' = (u₂, v₂) then w k' else 0)),
          (edgePackEquiv edges w u₁ v₁).symm
            (Fin.cast hdim1 (a (eIdx (u₁, v₁, fl)))) ⟨k, hk₁⟩ =
          (edgePackEquiv edges w u₂ v₂).symm
            (Fin.cast hdim2 (a (eIdx (u₂, v₂, fl)))) ⟨k, hk₂⟩ := by
        intro u₁ v₁ u₂ v₂ h1 h2; subst h1 h2; intros; rfl
      have hfun : ∀ (u v : V) (fl : Bool),
          (fun k : {k : m // edges k = (u, v)} =>
            if fl then logicalUnpackSide edges w true a k.val
            else logicalUnpackSide edges w false a k.val) =
          (edgePackEquiv edges w u v).symm
            (Fin.cast (by dsimp [wireArray]; rw [eIdx.symm_apply_apply])
              (a (eIdx (u, v, fl)))) := by
        intro u v fl
        funext ⟨k, hk⟩
        cases fl
        · exact haux (edges k).1 (edges k).2 u v (congrArg Prod.fst hk)
            (congrArg Prod.snd hk) false k Prod.mk.eta hk _ _
        · exact haux (edges k).1 (edges k).2 u v (congrArg Prod.fst hk)
            (congrArg Prod.snd hk) true k Prod.mk.eta hk _ _
      have heq_i : eIdx ((eIdx.symm i).1, (eIdx.symm i).2.1, (eIdx.symm i).2.2) = i :=
        eIdx.apply_symm_apply i
      dsimp only
      have hsub := hfun (eIdx.symm i).1 (eIdx.symm i).2.1 (eIdx.symm i).2.2
      change Fin.cast (rfl : 2 ^ (∑ k : m, if edges k = ((eIdx.symm i).1, (eIdx.symm i).2.1)
          then w k else 0) = _)
        (edgePackEquiv edges w (eIdx.symm i).1 (eIdx.symm i).2.1 _) = a i
      rw [hsub, Equiv.apply_symm_apply]
      apply Fin.ext
      exact congrArg (fun j => (a j).val) heq_i }

lemma logicalPackFull_apply_val {V m : Type*} [Fintype V] [DecidableEq V]
    [Fintype m] [DecidableEq m] (edges : m → V × V) (w : m → ℕ)
    (x₀ x₁ : (k : m) → Fin (2 ^ w k)) (u v : V) (fl : Bool) :
    (logicalPackFull edges w (x₀, x₁) (Fintype.equivFin (V × V × Bool) (u, v, fl))).val =
      (edgePackEquiv edges w u v (fun k => if fl then x₁ k.val else x₀ k.val)).val := by
  let eIdx := Fintype.equivFin (V × V × Bool)
  have h1 : (logicalPackFull edges w (x₀, x₁) (eIdx (u, v, fl))).val =
      (Fin.cast (by dsimp [wireArray])
        (edgePackEquiv edges w (eIdx.symm (eIdx (u, v, fl))).1
          (eIdx.symm (eIdx (u, v, fl))).2.1
          (fun k => if (eIdx.symm (eIdx (u, v, fl))).2.2 then x₁ k.val else x₀ k.val))).val :=
    rfl
  rw [h1, Fin.val_cast, eIdx.symm_apply_apply]

lemma logicalPackFull_apply_unpack {V m : Type*} [Fintype V] [DecidableEq V]
    [Fintype m] [DecidableEq m] (edges : m → V × V) (w : m → ℕ)
    (b : (i : Fin (wireArray (fun u v =>
        ∑ k : m, if edges k = (u, v) then w k else 0)).numLegs) →
      Fin ((wireArray (fun u v =>
        ∑ k : m, if edges k = (u, v) then w k else 0)).dim i)) :
    logicalPackFull edges w (logicalUnpackSide edges w false b, logicalUnpackSide edges w true b) =
      b :=
  (logicalPackFull edges w).right_inv b

lemma logicalUnpackSide_packFull {V m : Type*} [Fintype V] [DecidableEq V]
    [Fintype m] [DecidableEq m] (edges : m → V × V) (w : m → ℕ)
    (b₀ b₁ : (k : m) → Fin (2 ^ w k)) :
    logicalUnpackSide edges w false (logicalPackFull edges w (b₀, b₁)) = b₀ ∧
    logicalUnpackSide edges w true (logicalPackFull edges w (b₀, b₁)) = b₁ :=
  ⟨congrArg Prod.fst ((logicalPackFull edges w).left_inv (b₀, b₁)),
   congrArg Prod.snd ((logicalPackFull edges w).left_inv (b₀, b₁))⟩

lemma wireArray_entry_eq_ite {V : Type*} [Fintype V] (W : V → V → ℕ)
    (a : (i : Fin (wireArray W).numLegs) → Fin ((wireArray W).dim i)) :
    (wireArray W).entry a =
      letI := Classical.propDecidable
      let eIdx := Fintype.equivFin (V × V × Bool)
      if ∀ u v : V, (a (eIdx (u, v, false))).val = (a (eIdx (u, v, true))).val
      then 1 else 0 := rfl

lemma wireArray_logical_entry_eq {V m : Type*} [Fintype V] [DecidableEq V]
    [Fintype m] [DecidableEq m] (edges : m → V × V) (w : m → ℕ)
    (b : (i : Fin (wireArray (fun u v =>
        ∑ k : m, if edges k = (u, v) then w k else 0)).numLegs) →
      Fin ((wireArray (fun u v =>
        ∑ k : m, if edges k = (u, v) then w k else 0)).dim i)) :
    (wireArray (fun u v => ∑ k : m, if edges k = (u, v) then w k else 0)).entry b =
      if logicalUnpackSide edges w false b = logicalUnpackSide edges w true b then 1 else 0 := by
  classical
  let eIdx := Fintype.equivFin (V × V × Bool)
  let x₀ := logicalUnpackSide edges w false b
  let x₁ := logicalUnpackSide edges w true b
  have hP : logicalPackFull edges w (x₀, x₁) = b :=
    logicalPackFull_apply_unpack edges w b
  have hiff : (∀ u v : V,
      (logicalPackFull edges w (x₀, x₁) (eIdx (u, v, false))).val =
      (logicalPackFull edges w (x₀, x₁) (eIdx (u, v, true))).val) ↔ x₀ = x₁ := by
    constructor
    · intro h
      funext k
      let u := (edges k).1; let v := (edges k).2
      have huv := h u v
      have hfalse : (logicalPackFull edges w (x₀, x₁) (eIdx (u, v, false))).val =
          (edgePackEquiv edges w u v (fun k' => x₀ k'.val)).val := by
        simpa using logicalPackFull_apply_val edges w x₀ x₁ u v false
      have htrue : (logicalPackFull edges w (x₀, x₁) (eIdx (u, v, true))).val =
          (edgePackEquiv edges w u v (fun k' => x₁ k'.val)).val := by
        simpa using logicalPackFull_apply_val edges w x₀ x₁ u v true
      rw [hfalse, htrue] at huv
      exact congrFun ((edgePackEquiv edges w u v).injective (Fin.ext huv)) ⟨k, Prod.mk.eta⟩
    · intro h u v
      have h0 : (logicalPackFull edges w (x₀, x₁) (eIdx (u, v, false))).val =
          (edgePackEquiv edges w u v (fun k' => x₀ k'.val)).val := by
        simpa using logicalPackFull_apply_val edges w x₀ x₁ u v false
      have h1 : (logicalPackFull edges w (x₀, x₁) (eIdx (u, v, true))).val =
          (edgePackEquiv edges w u v (fun k' => x₁ k'.val)).val := by
        simpa using logicalPackFull_apply_val edges w x₀ x₁ u v true
      rw [h0, h1, h]
  have hEntry : (wireArray (fun u v => ∑ k : m, if edges k = (u, v) then w k else 0)).entry
      (logicalPackFull edges w (x₀, x₁)) = if x₀ = x₁ then 1 else 0 := by
    rw [wireArray_entry_eq_ite]
    dsimp only
    by_cases hxeq : x₀ = x₁
    · rw [if_pos (hiff.mpr hxeq), if_pos hxeq]
    · rw [if_neg (mt hiff.mp hxeq), if_neg hxeq]
  conv_lhs => rw [← hP]
  exact hEntry

/-- Decode wire legs incident to site `y` into source and target logical edge maps. -/
noncomputable def decodeAtSite {V m : Type*} [Fintype V] [DecidableEq V]
    [Fintype m] [DecidableEq m]
    (edges : m → V × V) (w : m → ℕ) (y : V)
    (locAssn : (j : {j : Fin (wireArray (fun u v =>
        ∑ k : m, if edges k = (u, v) then w k else 0)).numLegs //
        (wireArray (fun u v => ∑ k : m, if edges k = (u, v) then w k else 0)).loc j = y}) →
      Fin ((wireArray (fun u v => ∑ k : m, if edges k = (u, v) then w k else 0)).dim j.val)) :
    (((k : {k : m // (edges k).1 = y}) → Fin (2 ^ w k.val)) ×
     ((k : {k : m // (edges k).2 = y}) → Fin (2 ^ w k.val))) :=
  let eIdx := Fintype.equivFin (V × V × Bool)
  ⟨fun k =>
    let u := (edges k.val).1; let v := (edges k.val).2
    let idx := eIdx (u, v, false)
    have hloc : (wireArray (fun u' v' => ∑ k' : m,
        if edges k' = (u', v') then w k' else 0)).loc idx = y := by
      dsimp [wireArray]; rw [eIdx.symm_apply_apply]; exact k.2
    have hdim : (wireArray (fun u' v' => ∑ k' : m,
        if edges k' = (u', v') then w k' else 0)).dim idx =
        2 ^ (∑ k' : m, if edges k' = (u, v) then w k' else 0) := by
      dsimp [wireArray]; rw [eIdx.symm_apply_apply]
    (edgePackEquiv edges w u v).symm (Fin.cast hdim (locAssn ⟨idx, hloc⟩)) ⟨k.val, Prod.mk.eta⟩,
   fun k =>
    let u := (edges k.val).1; let v := (edges k.val).2
    let idx := eIdx (u, v, true)
    have hloc : (wireArray (fun u' v' => ∑ k' : m,
        if edges k' = (u', v') then w k' else 0)).loc idx = y := by
      dsimp [wireArray]; rw [eIdx.symm_apply_apply]; exact k.2
    have hdim : (wireArray (fun u' v' => ∑ k' : m,
        if edges k' = (u', v') then w k' else 0)).dim idx =
        2 ^ (∑ k' : m, if edges k' = (u, v) then w k' else 0) := by
      dsimp [wireArray]; rw [eIdx.symm_apply_apply]
    (edgePackEquiv edges w u v).symm (Fin.cast hdim (locAssn ⟨idx, hloc⟩)) ⟨k.val, Prod.mk.eta⟩⟩

/-- Helper: `LocalImageEntry` from logical wire array `edges₁, w₁` to `edges₂, w₂` via an
explicit factorization over site-local functions. -/
lemma wireArray_localImage_of_logical {V m₁ m₂ : Type*} [Fintype V] [DecidableEq V]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (edges₁ : m₁ → V × V) (w₁ : m₁ → ℕ)
    (edges₂ : m₂ → V × V) (w₂ : m₂ → ℕ)
    (sites : Finset V)
    (_hs₁ : ∀ k : m₁, (edges₁ k).1 ∈ sites ∧ (edges₁ k).2 ∈ sites)
    (_hs₂ : ∀ k : m₂, (edges₂ k).1 ∈ sites ∧ (edges₂ k).2 ∈ sites)
    (e₂ : ((i : Fin (wireArray (fun u v => ∑ k : m₂,
        if edges₂ k = (u, v) then w₂ k else 0)).numLegs) →
      Fin ((wireArray (fun u v => ∑ k : m₂,
        if edges₂ k = (u, v) then w₂ k else 0)).dim i)) → ZMod 2)
    (factors : (y : V) →
      (((k : {k : m₂ // (edges₂ k).1 = y}) → Fin (2 ^ w₂ k.val)) ×
       ((k : {k : m₂ // (edges₂ k).2 = y}) → Fin (2 ^ w₂ k.val))) →
      (((k : {k : m₁ // (edges₁ k).1 = y}) → Fin (2 ^ w₁ k.val)) ×
       ((k : {k : m₁ // (edges₁ k).2 = y}) → Fin (2 ^ w₁ k.val))) → ZMod 2)
    (hspec : ∀ (b₀ b₁ : (k : m₂) → Fin (2 ^ w₂ k)),
      e₂ (logicalPackFull edges₂ w₂ (b₀, b₁)) =
      ∑ x : ((k : m₁) → Fin (2 ^ w₁ k)),
        ∏ y ∈ sites, factors y
          (fun k => b₀ k.val, fun k => b₁ k.val)
          (fun k => x k.val, fun k => x k.val)) :
    LocalImageEntry
      (wireArray (fun u v => ∑ k : m₁, if edges₁ k = (u, v) then w₁ k else 0))
      (wireArray (fun u v => ∑ k : m₂, if edges₂ k = (u, v) then w₂ k else 0)).numLegs
      (wireArray (fun u v => ∑ k : m₂, if edges₂ k = (u, v) then w₂ k else 0)).loc
      (wireArray (fun u v => ∑ k : m₂, if edges₂ k = (u, v) then w₂ k else 0)).dim
      e₂ := by
  classical
  set W₁ : V → V → ℕ := fun u v => ∑ k : m₁, if edges₁ k = (u, v) then w₁ k else 0
  refine ⟨Finset.univ, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _, ?_⟩
  refine ⟨fun y b_y a_y =>
    if y ∈ sites then factors y (decodeAtSite edges₂ w₂ y b_y) (decodeAtSite edges₁ w₁ y a_y)
    else 1, fun b => ?_⟩
  have hprod : ∀ (a : (i : Fin (wireArray W₁).numLegs) → Fin ((wireArray W₁).dim i)),
      (∏ y : V, if y ∈ sites then
          factors y (decodeAtSite edges₂ w₂ y (fun j => b j.val))
            (decodeAtSite edges₁ w₁ y (fun i => a i.val))
        else 1) =
      ∏ y ∈ sites, factors y
        (fun k => logicalUnpackSide edges₂ w₂ false b k.val,
         fun k => logicalUnpackSide edges₂ w₂ true b k.val)
        (fun k => logicalUnpackSide edges₁ w₁ false a k.val,
         fun k => logicalUnpackSide edges₁ w₁ true a k.val) := by
    intro a
    rw [← Finset.prod_filter (p := fun y => y ∈ sites)]
    have hfilt : Finset.univ.filter (fun y : V => y ∈ sites) = sites := by
      ext y
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [hfilt]
    rfl
  have hsum_eq1 : (∑ a : (i : Fin (wireArray W₁).numLegs) → Fin ((wireArray W₁).dim i),
      (wireArray W₁).entry a * ∏ y ∈ Finset.univ,
        if y ∈ sites then
          factors y (decodeAtSite edges₂ w₂ y (fun j => b j.val))
            (decodeAtSite edges₁ w₁ y (fun i => a i.val))
        else 1) =
      ∑ a : (i : Fin (wireArray W₁).numLegs) → Fin ((wireArray W₁).dim i),
      (wireArray W₁).entry a * ∏ y ∈ sites, factors y
        (fun k => logicalUnpackSide edges₂ w₂ false b k.val,
         fun k => logicalUnpackSide edges₂ w₂ true b k.val)
        (fun k => logicalUnpackSide edges₁ w₁ false a k.val,
         fun k => logicalUnpackSide edges₁ w₁ true a k.val) :=
    Finset.sum_congr rfl fun a _ => congrArg ((wireArray W₁).entry a * ·) (hprod a)
  rw [hsum_eq1]
  let P₁ := logicalPackFull edges₁ w₁
  rw [← Equiv.sum_comp P₁]
  have hsum_eq : ∑ p : ((k : m₁) → Fin (2 ^ w₁ k)) × ((k : m₁) → Fin (2 ^ w₁ k)),
      (wireArray W₁).entry (P₁ p) *
        ∏ y ∈ sites, factors y
          (fun k => logicalUnpackSide edges₂ w₂ false b k.val,
           fun k => logicalUnpackSide edges₂ w₂ true b k.val)
          (fun k => (logicalUnpackSide edges₁ w₁ false (P₁ p)) k.val,
           fun k => (logicalUnpackSide edges₁ w₁ true (P₁ p)) k.val) =
      ∑ x : ((k : m₁) → Fin (2 ^ w₁ k)),
        ∏ y ∈ sites, factors y
          (fun k => logicalUnpackSide edges₂ w₂ false b k.val,
           fun k => logicalUnpackSide edges₂ w₂ true b k.val)
          (fun k => x k.val, fun k => x k.val) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [Finset.sum_eq_single x₀]
    · have h0 : logicalUnpackSide edges₁ w₁ false (P₁ (x₀, x₀)) = x₀ :=
        (logicalUnpackSide_packFull edges₁ w₁ x₀ x₀).1
      have h1 : logicalUnpackSide edges₁ w₁ true (P₁ (x₀, x₀)) = x₀ :=
        (logicalUnpackSide_packFull edges₁ w₁ x₀ x₀).2
      rw [wireArray_logical_entry_eq edges₁ w₁ (P₁ (x₀, x₀)), h0, h1, if_pos rfl, one_mul]
    · intro x₁ _ hx
      have h0 : logicalUnpackSide edges₁ w₁ false (P₁ (x₀, x₁)) = x₀ :=
        (logicalUnpackSide_packFull edges₁ w₁ x₀ x₁).1
      have h1 : logicalUnpackSide edges₁ w₁ true (P₁ (x₀, x₁)) = x₁ :=
        (logicalUnpackSide_packFull edges₁ w₁ x₀ x₁).2
      rw [wireArray_logical_entry_eq edges₁ w₁ (P₁ (x₀, x₁)), h0, h1, if_neg hx.symm, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ x₀) hmem
  rw [hsum_eq, ← hspec (logicalUnpackSide edges₂ w₂ false b) (logicalUnpackSide edges₂ w₂ true b)]
  congr 1
  exact (logicalPackFull_apply_unpack edges₂ w₂ b).symm

private noncomputable abbrev FermionStateH (H : ℝ) : Finset (Finset ℕ) :=
  (Finset.range (Nat.floor H + 1)).powerset.filter
    (fun I => I.Nonempty ∧ Geometry.fermionEnergy I ≤ H)

private noncomputable abbrev FermionStateE (E : ℝ) : Finset (Finset ℕ) :=
  (Finset.range (Nat.floor E + 1)).powerset.filter
    (fun α => Geometry.fermionEnergy α ≤ E)

private lemma fermion_eq6_inv_factorization (H E : ℝ) (hH : 0 < H) (_hE : 0 < E) (s : ℤ) :
    ∃ (IdxPos IdxNeg : Type) (_ : Fintype IdxPos) (_ : Fintype IdxNeg)
      (Upos : FermionStateH H → FermionStateE E → IdxPos → ZMod 2)
      (Vpos : FermionStateH H → FermionStateE E → IdxPos → ZMod 2)
      (Uneg : FermionStateH H → FermionStateE E → IdxNeg → ZMod 2)
      (Vneg : FermionStateH H → FermionStateE E → IdxNeg → ZMod 2),
      Fintype.card IdxPos ≤ (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H + s) ∧
      Fintype.card IdxNeg ≤ (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H - s) ∧
      (∀ I₀ J : FermionStateH H, ∀ α β : FermionStateE E,
        (∑ idx : IdxPos, Upos I₀ α idx * Vpos J β idx) +
        (∑ idx : IdxNeg, Uneg I₀ β idx * Vneg J α idx) =
        if I₀ = J ∧ α = β then 1 else 0) := by
  classical
  set M₀ := Nat.floor (max H E) + 2
  let StateH := FermionStateH H
  let StateE := FermionStateE E
  -- Choose cutoff `M` large enough for all states in `StateH, StateE` and shift `s`
  set Kbound := Nat.floor (2 * H) + 1
  set M := (2 * Kbound + 2) * (M₀ + 2 * Kbound + Kbound + s.natAbs + 10)
  have hStateH_sub_M₀ : ∀ I : StateH, I.1 ⊆ Finset.range M₀ := by
    intro I i hi
    have := subset_range_of_fermionEnergy_le (Finset.mem_filter.mp I.2).2.2 hi
    rw [Finset.mem_range] at this ⊢
    have : H ≤ max H E := le_max_left H E
    have := Nat.floor_mono this
    omega
  have hStateE_sub_M₀ : ∀ α : StateE, α.1 ⊆ Finset.range M₀ := by
    intro α i hi
    have := subset_range_of_fermionEnergy_le (Finset.mem_filter.mp α.2).2 hi
    rw [Finset.mem_range] at this ⊢
    have : E ≤ max H E := le_max_right H E
    have := Nat.floor_mono this
    omega
  have hM₀_le_M : M₀ ≤ M := by
    dsimp [M, Kbound]
    nlinarith [Nat.zero_le M₀, Nat.zero_le (Nat.floor (2 * H)), Nat.zero_le s.natAbs]
  have hStateE_sub_M : ∀ α : StateE, α.1 ⊆ Finset.range M :=
    fun α => (hStateE_sub_M₀ α).trans (Finset.range_mono hM₀_le_M)
  -- Helper: convert `I : StateH` with `I.1.card = k` to `IncH M₀ k H`
  let toIncH : ∀ (k : ℕ) (I : StateH) (hk : I.1.card = k), IncH M₀ k H := fun k I hk =>
    ⟨⟨fun a => ⟨I.1.orderEmbOfFin hk a, Finset.mem_range.mp
        (hStateH_sub_M₀ I (I.1.orderEmbOfFin_mem hk a))⟩,
      fun a b hab => (I.1.orderEmbOfFin hk).strictMono hab⟩,
     by
       have him : Finset.univ.image (fun a : Fin k => I.1.orderEmbOfFin hk a) = I.1 := by
         ext x
         simp only [Finset.mem_image, Finset.mem_univ, true_and]
         constructor
         · rintro ⟨a, rfl⟩; exact I.1.orderEmbOfFin_mem hk a
         · intro hx
           have hmem : x ∈ Set.range (I.1.orderEmbOfFin hk) := by
             rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hx
           rcases hmem with ⟨a, ha⟩
           exact ⟨a, ha⟩
       rw [him]
       exact (Finset.mem_filter.mp I.2).2.2⟩
  have htoIncH_range : ∀ (k : ℕ) (I : StateH) (hk : I.1.card = k),
      Finset.univ.image (fun a => ((toIncH k I hk).1.1 a).val) = I.1 := by
    intro k I hk
    ext x
    simp only [toIncH, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact I.1.orderEmbOfFin_mem hk a
    · intro hx
      have hmem : x ∈ Set.range (I.1.orderEmbOfFin hk) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hx
      rcases hmem with ⟨a, ha⟩
      exact ⟨a, ha⟩
  -- For any `I, J : StateH`, bounds on cardinality, sum of elements, and `L`
  have hStateH_card_lt : ∀ I : StateH, 1 ≤ I.1.card ∧ I.1.card < Kbound := by
    intro I
    have hne := (Finset.mem_filter.mp I.2).2.1
    have hE := (Finset.mem_filter.mp I.2).2.2
    have hcard_pos : 1 ≤ I.1.card := Finset.card_pos.mpr hne
    have hcard_le : (I.1.card : ℝ) / 2 ≤ Geometry.fermionEnergy I.1 := by
      unfold Geometry.fermionEnergy
      calc (I.1.card : ℝ) / 2 = ∑ _i ∈ I.1, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ I.1, ((i : ℝ) + 1 / 2) := Finset.sum_le_sum fun i _ => by linarith
    have : I.1.card ≤ Nat.floor (2 * H) := Nat.le_floor (by linarith)
    exact ⟨hcard_pos, Nat.lt_succ_iff.mpr this⟩
  have hStateH_sum_le : ∀ I : StateH, ∑ i ∈ I.1, i < Kbound := by
    intro I
    have hE := (Finset.mem_filter.mp I.2).2.2
    have hsum_le : ((∑ i ∈ I.1, i : ℕ) : ℝ) ≤ Geometry.fermionEnergy I.1 := by
      unfold Geometry.fermionEnergy
      push_cast
      exact Finset.sum_le_sum fun i _ => by linarith
    have : ∑ i ∈ I.1, i ≤ Nat.floor (2 * H) := Nat.le_floor (by linarith)
    exact Nat.lt_succ_iff.mpr this
  -- Apply `fermion_eq6_laurent_identity` at `-s`
  have heq6 : ∀ (I J : StateH) (hk : I.1.card = J.1.card) (α β : StateE),
      let k := I.1.card
      let L := ∑ i ∈ I.1, i + ∑ j ∈ J.1, j + k - 1
      clearPow L (fun b₁ b₂ =>
        (YOp M I.1 b₁ * YOp M J.1 b₂ + YOp M J.1 b₂ * YOp M I.1 b₁)
          (fermionDelta α.1) β.1) (s - 1) (-s) =
        binomH M₀ k H (toIncH k I rfl) (toIncH k J hk.symm) *
          (if α = β then (1 : ZMod 2) else 0) := by
    intro I J hk α β k L
    have h1 := (hStateH_card_lt I).1
    have hI_sum := hStateH_sum_le I
    have hJ_sum := hStateH_sum_le J
    have hk_lt := (hStateH_card_lt I).2
    have hM_req : (k + k + 2) *
        (M₀ + ∑ i ∈ I.1, i + ∑ j ∈ J.1, j + k + (-s).natAbs + 3) ≤ M := by
      rw [Int.natAbs_neg]
      dsimp [M]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hid := fermion_eq6_laurent_identity M M₀ M₀ k h1
      (toIncH k I rfl).1 (toIncH k J hk.symm).1
      (htoIncH_range k I rfl).symm (htoIncH_range k J hk.symm).symm
      α.1 β.1 (hStateE_sub_M₀ α) (hStateE_sub_M₀ β) (-s) hM_req
    have hs_eq : -(-s) - 1 = s - 1 := by ring
    rw [hs_eq] at hid
    dsimp only [binomH]
    convert hid using 2
    unfold fermionDelta
    by_cases h : α = β <;> simp [h, eq_comm]
  -- Index types for the two intermediate cuts
  set StatePos := (Finset.range (Nat.floor (E + H + s) + 1)).powerset.filter
    (fun γ => Geometry.fermionEnergy γ ≤ E + H + s)
  set StateNeg := (Finset.range (Nat.floor (E + H - s) + 1)).powerset.filter
    (fun γ => Geometry.fermionEnergy γ ≤ E + H - s)
  let IdxPos := Fin Kbound × Fin Kbound × Fin Kbound × Fin Kbound × StatePos
  let IdxNeg := Fin Kbound × Fin Kbound × Fin Kbound × Fin Kbound × StateNeg
  have hcard_IdxPos :
      Fintype.card IdxPos ≤ (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H + s) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe]
    have hst : StatePos.card = fermionStateCount (E + H + s) := by
      by_cases hneg : E + H + s < 0
      · have h0 : StatePos = ∅ := by
          ext γ; simp only [StatePos, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _; exact not_le.mpr (lt_of_lt_of_le hneg (fermionEnergy_nonneg γ))
        rw [h0, Finset.card_empty]
        unfold fermionStateCount
        rw [if_pos hneg]
      · push Not at hneg
        exact (fermionStateCount_eq_card_range hneg le_rfl).symm
    rw [hst]
    simp [Kbound, pow_succ, mul_assoc]
  have hcard_IdxNeg :
      Fintype.card IdxNeg ≤ (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H - s) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe]
    have hst : StateNeg.card = fermionStateCount (E + H - s) := by
      by_cases hneg : E + H - s < 0
      · have h0 : StateNeg = ∅ := by
          ext γ; simp only [StateNeg, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _; exact not_le.mpr (lt_of_lt_of_le hneg (fermionEnergy_nonneg γ))
        rw [h0, Finset.card_empty]
        unfold fermionStateCount
        rw [if_pos hneg]
      · push Not at hneg
        exact (fermionStateCount_eq_card_range hneg le_rfl).symm
    rw [hst]
    simp [Kbound, pow_succ, mul_assoc]
  -- Define bilinear rank factors `U_pos, V_pos` and `U_neg, V_neg` on `StateH × StateE × Idx`
  let L_of_sum : ℕ → ℕ → ℕ → ℕ := fun sI sJ k => sI + sJ + k - 1
  let U_pos_raw : StateH → StateE → IdxPos → ZMod 2 := fun I α ⟨k, sI, sJ, a, γ⟩ =>
    if I.1.card = k.val ∧ (∑ i ∈ I.1, i) = sI.val ∧ a.val ≤ L_of_sum sI.val sJ.val k.val then
      ((Nat.choose (L_of_sum sI.val sJ.val k.val) a.val : ℕ) : ZMod 2) *
        YOp M I.1 ((s : ℤ) - 1 - ((L_of_sum sI.val sJ.val k.val : ℕ) : ℤ) + (a.val : ℤ))
          (fermionDelta α.1) γ.1
    else 0
  let V_pos_raw : StateH → StateE → IdxPos → ZMod 2 := fun J β ⟨k, _sI, sJ, a, γ⟩ =>
    if J.1.card = k.val ∧ (∑ j ∈ J.1, j) = sJ.val then
      YOp M J.1 (-s - (a.val : ℤ)) (fermionDelta γ.1) β.1
    else 0
  let U_neg_raw : StateH → StateE → IdxNeg → ZMod 2 := fun I β ⟨k, sI, sJ, a, γ⟩ =>
    if I.1.card = k.val ∧ (∑ i ∈ I.1, i) = sI.val ∧ a.val ≤ L_of_sum sI.val sJ.val k.val then
      ((Nat.choose (L_of_sum sI.val sJ.val k.val) a.val : ℕ) : ZMod 2) *
        YOp M I.1 ((s : ℤ) - 1 - ((L_of_sum sI.val sJ.val k.val : ℕ) : ℤ) + (a.val : ℤ))
          (fermionDelta γ.1) β.1
    else 0
  let V_neg_raw : StateH → StateE → IdxNeg → ZMod 2 := fun J α ⟨k, _sI, sJ, a, γ⟩ =>
    if J.1.card = k.val ∧ (∑ j ∈ J.1, j) = sJ.val then
      YOp M J.1 (-s - (a.val : ℤ)) (fermionDelta α.1) γ.1
    else 0
  -- Verify `∑ U_pos_raw * V_pos_raw + ∑ U_neg_raw * V_neg_raw = binomH * [α = β]`
  have hraw_id : ∀ (I J : StateH) (α β : StateE),
      (∑ idx : IdxPos, U_pos_raw I α idx * V_pos_raw J β idx) +
      (∑ idx : IdxNeg, U_neg_raw I β idx * V_neg_raw J α idx) =
      if h : I.1.card = J.1.card then
        binomH M₀ I.1.card H (toIncH I.1.card I rfl) (toIncH I.1.card J h.symm) *
          (if α = β then 1 else 0)
      else 0 := by
    intro I J α β
    by_cases hcard : I.1.card = J.1.card
    · rw [dif_pos hcard, ← heq6 I J hcard α β]
      have hL_lt : ∑ i ∈ I.1, i + ∑ j ∈ J.1, j + I.1.card - 1 < Kbound := by
        have hI := hStateH_sum_le I
        have hJ := hStateH_sum_le J
        have h1 : Geometry.fermionEnergy I.1 + Geometry.fermionEnergy J.1 =
            ((∑ i ∈ I.1, i + ∑ j ∈ J.1, j + I.1.card : ℕ) : ℝ) := by
          unfold Geometry.fermionEnergy
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
          push_cast
          ring
        have hE1 := (Finset.mem_filter.mp I.2).2.2
        have hE2 := (Finset.mem_filter.mp J.2).2.2
        have h2 : ∑ i ∈ I.1, i + ∑ j ∈ J.1, j + I.1.card ≤ Nat.floor (2 * H) :=
          Nat.le_floor (by linarith)
        omega
      let k₀ : Fin Kbound := ⟨I.1.card, (hStateH_card_lt I).2⟩
      let sI₀ : Fin Kbound := ⟨∑ i ∈ I.1, i, hStateH_sum_le I⟩
      let sJ₀ : Fin Kbound := ⟨∑ j ∈ J.1, j, hStateH_sum_le J⟩
      -- Collapse sums over `k, sI, sJ` to `(k₀, sI₀, sJ₀)`
      have hpos_sum : ∑ idx : IdxPos, U_pos_raw I α idx * V_pos_raw J β idx =
          ∑ a : Fin Kbound, ∑ γ : StatePos,
            U_pos_raw I α (k₀, sI₀, sJ₀, a, γ) * V_pos_raw J β (k₀, sI₀, sJ₀, a, γ) := by
        dsimp only [IdxPos]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single sI₀]
          · rw [Finset.sum_eq_single sJ₀]
            · intro sJ' _ hsJ'
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun γ _ => ?_
              dsimp [V_pos_raw]
              rw [if_neg (fun h => hsJ' (Fin.ext h.2.symm)), mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro sI' _ hsI'
            refine Finset.sum_eq_zero fun sJ' _ => Finset.sum_eq_zero fun a _ =>
              Finset.sum_eq_zero fun γ _ => ?_
            dsimp [U_pos_raw]
            rw [if_neg (fun h => hsI' (Fin.ext h.2.1.symm)), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun sI' _ => Finset.sum_eq_zero fun sJ' _ =>
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun γ _ => ?_
          dsimp [U_pos_raw]
          rw [if_neg (fun h => hk' (Fin.ext h.1.symm)), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hneg_sum : ∑ idx : IdxNeg, U_neg_raw I β idx * V_neg_raw J α idx =
          ∑ a : Fin Kbound, ∑ γ : StateNeg,
            U_neg_raw I β (k₀, sI₀, sJ₀, a, γ) * V_neg_raw J α (k₀, sI₀, sJ₀, a, γ) := by
        dsimp only [IdxNeg]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single sI₀]
          · rw [Finset.sum_eq_single sJ₀]
            · intro sJ' _ hsJ'
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun γ _ => ?_
              dsimp [V_neg_raw]
              rw [if_neg (fun h => hsJ' (Fin.ext h.2.symm)), mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro sI' _ hsI'
            refine Finset.sum_eq_zero fun sJ' _ => Finset.sum_eq_zero fun a _ =>
              Finset.sum_eq_zero fun γ _ => ?_
            dsimp [U_neg_raw]
            rw [if_neg (fun h => hsI' (Fin.ext h.2.1.symm)), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun sI' _ => Finset.sum_eq_zero fun sJ' _ =>
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun γ _ => ?_
          dsimp [U_neg_raw]
          rw [if_neg (fun h => hk' (Fin.ext h.1.symm)), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      -- Match each `a ≤ L` with `clearPow` term
      set L := L_of_sum sI₀.val sJ₀.val k₀.val
      have hL_lt2 : L < Kbound := by
        dsimp [L, L_of_sum, k₀, sI₀, sJ₀]; exact hL_lt
      have hpos_eval : ∑ idx : IdxPos, U_pos_raw I α idx * V_pos_raw J β idx =
          clearPow L (fun b₁ b₂ => (YOp M J.1 b₂ * YOp M I.1 b₁) (fermionDelta α.1) β.1)
            (s - 1) (-s) := by
        rw [hpos_sum]
        unfold clearPow
        rw [← Fin.sum_univ_eq_sum_range (f := fun a =>
          ((Nat.choose L a : ℕ) : ZMod 2) •
            (YOp M J.1 (-s - (a : ℤ)) * YOp M I.1 (s - 1 - ((L : ℤ) - a)))
              (fermionDelta α.1) β.1) (L + 1)]
        have ha_sub : ∑ a : Fin Kbound, ∑ γ : StatePos,
              U_pos_raw I α (k₀, sI₀, sJ₀, a, γ) * V_pos_raw J β (k₀, sI₀, sJ₀, a, γ) =
            ∑ a : Fin (L + 1), ∑ γ : StatePos,
              U_pos_raw I α (k₀, sI₀, sJ₀, ⟨a.val, by omega⟩, γ) *
                V_pos_raw J β (k₀, sI₀, sJ₀, ⟨a.val, by omega⟩, γ) := by
          symm
          refine Fintype.sum_of_injective (Fin.castLE (by omega) : Fin (L + 1) → Fin Kbound)
            (Fin.castLE_injective (by omega)) _ _ (fun a ha => ?_) (fun _ => rfl)
          refine Finset.sum_eq_zero fun γ _ => ?_
          have ha_gt : ¬ a.val ≤ L := by
            intro hle
            exact ha ⟨⟨a.val, Nat.lt_succ_of_le hle⟩, Fin.ext rfl⟩
          dsimp [U_pos_raw]
          rw [if_neg (fun h => ha_gt h.2.2), zero_mul]
        rw [ha_sub]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcond1 : I.1.card = k₀.val ∧ (∑ i ∈ I.1, i) = sI₀.val ∧ a.val ≤ L :=
          ⟨rfl, rfl, Nat.lt_succ_iff.mp a.isLt⟩
        have hcond2 : J.1.card = k₀.val ∧ (∑ j ∈ J.1, j) = sJ₀.val :=
          ⟨hcard.symm, rfl⟩
        rw [YOp_comp_eval M J.1 I.1 _ _ (hStateE_sub_M α) β.1]
        simp only [smul_eq_mul, Finset.mul_sum]
        have heq_exp : (s : ℤ) - 1 - ((L_of_sum sI₀.val sJ₀.val k₀.val : ℕ) : ℤ) + a.val =
            (s : ℤ) - 1 - ((L : ℤ) - a.val) := by
          dsimp [L]; ring
        have hsum_pos : ∑ γ : StatePos,
              U_pos_raw I α (k₀, sI₀, sJ₀, ⟨a.val, by omega⟩, γ) *
                V_pos_raw J β (k₀, sI₀, sJ₀, ⟨a.val, by omega⟩, γ) =
            ∑ γ ∈ (Finset.range M).powerset,
              ((Nat.choose L a.val : ℕ) : ZMod 2) *
                (YOp M I.1 (s - 1 - ((L : ℤ) - a.val)) (fermionDelta α.1) γ *
                 YOp M J.1 (-s - (a.val : ℤ)) (fermionDelta γ) β.1) := by
          refine Finset.sum_bij_ne_zero (fun γ _ _ => γ.1) ?_ ?_ ?_ ?_
          · intro γ _ _
            exact Finset.mem_powerset.mpr
              ((subset_range_of_fermionEnergy_le (Finset.mem_filter.mp γ.2).2).trans
                (Finset.range_mono (by
                  have hmono := Nat.floor_mono (show E + H + s ≤
                      ((M₀ + 2 * Kbound + s.natAbs + 10 : ℕ) : ℝ) by
                    have h1 : E ≤ max H E := le_max_right H E
                    have h2 : H ≤ 2 * H := by linarith
                    have hs_le : (s : ℝ) ≤ (s.natAbs : ℝ) := by
                      simpa using Int.cast_le (R := ℝ).mpr Int.le_natAbs
                    have hfl := Nat.lt_floor_add_one (max H E)
                    have hHfl := Nat.lt_floor_add_one (2 * H)
                    dsimp [M₀, Kbound]
                    push_cast
                    linarith)
                  rw [Nat.floor_natCast] at hmono
                  have hleM : Nat.floor (E + H + s) + 1 ≤ M := by
                    calc Nat.floor (E + H + s) + 1
                      _ ≤ M₀ + 2 * Kbound + s.natAbs + 10 + 1 := Nat.succ_le_succ hmono
                      _ ≤ 1 * (M₀ + 2 * Kbound + Kbound + s.natAbs + 10) := by omega
                      _ ≤ (2 * Kbound + 2) * (M₀ + 2 * Kbound + Kbound + s.natAbs + 10) :=
                        Nat.mul_le_mul_right _ (by omega)
                  exact hleM)))
          · intro γ₁ _ _ γ₂ _ _ h; exact Subtype.ext h
          · intro γ hγ hne
            have hne1 : YOp M I.1 (s - 1 - ((L : ℤ) - a.val)) (fermionDelta α.1) γ ≠ 0 := by
              intro hz; apply hne; simp [hz]
            have hen := YOp_energy_shift M I.1 (s - 1 - ((L : ℤ) - a.val)) α.1 γ hne1
            have hL_real :
                (L : ℝ) + 1 = Geometry.fermionEnergy I.1 + Geometry.fermionEnergy J.1 := by
              unfold Geometry.fermionEnergy
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
                Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
              have hL1 : 1 ≤ ∑ i ∈ I.1, i + ∑ j ∈ J.1, j + J.1.card := by
                have := (hStateH_card_lt J).1; omega
              dsimp [L, L_of_sum, k₀, sI₀, sJ₀]
              rw [hcard]
              push_cast [hL1]
              ring
            have hE_γ : Geometry.fermionEnergy γ ≤ E + H + s := by
              push_cast at hen
              have hEα := (Finset.mem_filter.mp α.2).2
              have hEI := (Finset.mem_filter.mp I.2).2.2
              have hEJ0 := fermionEnergy_nonneg J.1
              have ha_le : (a.val : ℝ) ≤ (L : ℝ) := by
                exact_mod_cast Nat.lt_succ_iff.mp a.isLt
              linarith
            have hγ_mem : γ ∈ StatePos := Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (subset_range_of_fermionEnergy_le hE_γ), hE_γ⟩
            refine ⟨⟨γ, hγ_mem⟩, Finset.mem_univ _, ?_, rfl⟩
            intro hz; apply hne
            dsimp [U_pos_raw, V_pos_raw] at hz
            rw [if_pos hcond1, if_pos hcond2, heq_exp, mul_assoc] at hz
            exact hz
          · intro γ _ _
            dsimp [U_pos_raw, V_pos_raw]
            rw [if_pos hcond1, if_pos hcond2, heq_exp, mul_assoc]
        exact hsum_pos
      have hneg_eval : ∑ idx : IdxNeg, U_neg_raw I β idx * V_neg_raw J α idx =
          clearPow L (fun b₁ b₂ => (YOp M I.1 b₁ * YOp M J.1 b₂) (fermionDelta α.1) β.1)
            (s - 1) (-s) := by
        rw [hneg_sum]
        unfold clearPow
        rw [← Fin.sum_univ_eq_sum_range (f := fun a =>
          ((Nat.choose L a : ℕ) : ZMod 2) •
            (YOp M I.1 (s - 1 - ((L : ℤ) - a)) * YOp M J.1 (-s - (a : ℤ)))
              (fermionDelta α.1) β.1) (L + 1)]
        have ha_sub : ∑ a : Fin Kbound, ∑ γ : StateNeg,
              U_neg_raw I β (k₀, sI₀, sJ₀, a, γ) * V_neg_raw J α (k₀, sI₀, sJ₀, a, γ) =
            ∑ a : Fin (L + 1), ∑ γ : StateNeg,
              U_neg_raw I β (k₀, sI₀, sJ₀, ⟨a.val, by omega⟩, γ) *
                V_neg_raw J α (k₀, sI₀, sJ₀, ⟨a.val, by omega⟩, γ) := by
          symm
          refine Fintype.sum_of_injective (Fin.castLE (by omega) : Fin (L + 1) → Fin Kbound)
            (Fin.castLE_injective (by omega)) _ _ (fun a ha => ?_) (fun _ => rfl)
          refine Finset.sum_eq_zero fun γ _ => ?_
          have ha_gt : ¬ a.val ≤ L := by
            intro hle
            exact ha ⟨⟨a.val, Nat.lt_succ_of_le hle⟩, Fin.ext rfl⟩
          dsimp [U_neg_raw]
          rw [if_neg (fun h => ha_gt h.2.2), zero_mul]
        rw [ha_sub]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcond1 : I.1.card = k₀.val ∧ (∑ i ∈ I.1, i) = sI₀.val ∧ a.val ≤ L :=
          ⟨rfl, rfl, Nat.lt_succ_iff.mp a.isLt⟩
        have hcond2 : J.1.card = k₀.val ∧ (∑ j ∈ J.1, j) = sJ₀.val :=
          ⟨hcard.symm, rfl⟩
        rw [YOp_comp_eval M I.1 J.1 _ _ (hStateE_sub_M α) β.1]
        simp only [smul_eq_mul, Finset.mul_sum]
        have heq_exp : (s : ℤ) - 1 - ((L_of_sum sI₀.val sJ₀.val k₀.val : ℕ) : ℤ) + a.val =
            (s : ℤ) - 1 - ((L : ℤ) - a.val) := by
          dsimp [L]; ring
        refine Finset.sum_bij_ne_zero (fun γ _ _ => γ.1) ?_ ?_ ?_ ?_
        · intro γ _ _
          exact Finset.mem_powerset.mpr
            ((subset_range_of_fermionEnergy_le (Finset.mem_filter.mp γ.2).2).trans
              (Finset.range_mono (by
                have hmono := Nat.floor_mono (show E + H - s ≤
                    ((M₀ + 2 * Kbound + s.natAbs + 10 : ℕ) : ℝ) by
                  have h1 : E ≤ max H E := le_max_right H E
                  have h2 : H ≤ 2 * H := by linarith
                  have hs_le : (-s : ℝ) ≤ (s.natAbs : ℝ) := by
                    cases s <;> simp
                  have hfl := Nat.lt_floor_add_one (max H E)
                  have hHfl := Nat.lt_floor_add_one (2 * H)
                  dsimp [M₀, Kbound]
                  push_cast
                  linarith)
                rw [Nat.floor_natCast] at hmono
                have hleM : Nat.floor (E + H - s) + 1 ≤ M := by
                  calc Nat.floor (E + H - s) + 1
                    _ ≤ M₀ + 2 * Kbound + s.natAbs + 10 + 1 := Nat.succ_le_succ hmono
                    _ ≤ 1 * (M₀ + 2 * Kbound + Kbound + s.natAbs + 10) := by omega
                    _ ≤ (2 * Kbound + 2) * (M₀ + 2 * Kbound + Kbound + s.natAbs + 10) :=
                      Nat.mul_le_mul_right _ (by omega)
                exact hleM)))
        · intro γ₁ _ _ γ₂ _ _ h; exact Subtype.ext h
        · intro γ hγ hne
          have hne1 : YOp M J.1 (-s - (a.val : ℤ)) (fermionDelta α.1) γ ≠ 0 := by
            intro hz; apply hne; simp [hz]
          have hen := YOp_energy_shift M J.1 (-s - (a.val : ℤ)) α.1 γ hne1
          have hE_γ : Geometry.fermionEnergy γ ≤ E + H - s := by
            push_cast at hen
            have hEα := (Finset.mem_filter.mp α.2).2
            have hEJ := (Finset.mem_filter.mp J.2).2.2
            have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
            linarith
          have hγ_mem : γ ∈ StateNeg := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (subset_range_of_fermionEnergy_le hE_γ), hE_γ⟩
          refine ⟨⟨γ, hγ_mem⟩, Finset.mem_univ _, ?_, rfl⟩
          intro hz; apply hne
          dsimp [U_neg_raw, V_neg_raw] at hz
          rw [if_pos hcond1, if_pos hcond2, heq_exp] at hz
          change ↑(L.choose a.val) *
              (YOp M I.1 (s - 1 - ((L : ℤ) - a.val)) (fermionDelta γ) β.1) *
              (YOp M J.1 (-s - (a.val : ℤ)) (fermionDelta α.1) γ) = 0 at hz
          rw [mul_assoc,
            mul_comm (YOp M I.1 (s - 1 - ((L : ℤ) - a.val)) (fermionDelta γ) β.1)] at hz
          exact hz
        · intro γ _ _
          dsimp [U_neg_raw, V_neg_raw]
          rw [if_pos hcond1, if_pos hcond2, heq_exp]
          ring
      rw [hpos_eval, hneg_eval, add_comm (clearPow L _ (s - 1) (-s)), ← clearPow_add_fun]
      have hL_eq : L = ∑ i ∈ I.1, i + ∑ j ∈ J.1, j + I.1.card - 1 := rfl
      exact congrArg (fun k => clearPow k _ (s - 1) (-s)) hL_eq
    · rw [dif_neg hcard]
      have h1 : ∑ idx : IdxPos, U_pos_raw I α idx * V_pos_raw J β idx = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        rcases idx with ⟨k, sI, sJ, a, γ⟩
        by_cases hk1 : I.1.card = k.val
        · have hk2 : ¬ J.1.card = k.val := fun h => hcard (hk1.trans h.symm)
          dsimp [V_pos_raw]; rw [if_neg (fun h => hk2 h.1), mul_zero]
        · dsimp [U_pos_raw]; rw [if_neg (fun h => hk1 h.1), zero_mul]
      have h2 : ∑ idx : IdxNeg, U_neg_raw I β idx * V_neg_raw J α idx = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        rcases idx with ⟨k, sI, sJ, a, γ⟩
        by_cases hk1 : I.1.card = k.val
        · have hk2 : ¬ J.1.card = k.val := fun h => hcard (hk1.trans h.symm)
          dsimp [V_neg_raw]; rw [if_neg (fun h => hk2 h.1), mul_zero]
        · dsimp [U_neg_raw]; rw [if_neg (fun h => hk1 h.1), zero_mul]
      rw [h1, h2, add_zero]
  -- Apply `(binomH M₀ k H)⁻¹` on the `I₀` leg
  let U_pos_inv : StateH → StateE → IdxPos → ZMod 2 := fun I₀ α idx =>
    ∑ I : StateH, if h : I.1.card = I₀.1.card then
      (binomH M₀ I₀.1.card H)⁻¹ (toIncH I₀.1.card I₀ rfl) (toIncH I₀.1.card I h) *
        U_pos_raw I α idx
    else 0
  let U_neg_inv : StateH → StateE → IdxNeg → ZMod 2 := fun I₀ β idx =>
    ∑ I : StateH, if h : I.1.card = I₀.1.card then
      (binomH M₀ I₀.1.card H)⁻¹ (toIncH I₀.1.card I₀ rfl) (toIncH I₀.1.card I h) *
        U_neg_raw I β idx
    else 0
  have hinv_id : ∀ (I₀ J : StateH) (α β : StateE),
      (∑ idx : IdxPos, U_pos_inv I₀ α idx * V_pos_raw J β idx) +
      (∑ idx : IdxNeg, U_neg_inv I₀ β idx * V_neg_raw J α idx) =
      if I₀ = J ∧ α = β then 1 else 0 := by
    intro I₀ J α β
    have hswap1 : ∑ idx : IdxPos, U_pos_inv I₀ α idx * V_pos_raw J β idx =
        ∑ I : StateH, (if h : I.1.card = I₀.1.card then
          (binomH M₀ I₀.1.card H)⁻¹ (toIncH I₀.1.card I₀ rfl) (toIncH I₀.1.card I h)
          else 0) * ∑ idx : IdxPos, U_pos_raw I α idx * V_pos_raw J β idx := by
      have h1 : ∀ idx : IdxPos, U_pos_inv I₀ α idx * V_pos_raw J β idx =
          ∑ I : StateH, (if h : I.1.card = I₀.1.card then
            (binomH M₀ I₀.1.card H)⁻¹ (toIncH I₀.1.card I₀ rfl) (toIncH I₀.1.card I h)
            else 0) * (U_pos_raw I α idx * V_pos_raw J β idx) := by
        intro idx
        dsimp only [U_pos_inv]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hc : I.1.card = I₀.1.card
        · simp only [dif_pos hc, mul_assoc]
        · simp only [dif_neg hc, zero_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
    have hswap2 : ∑ idx : IdxNeg, U_neg_inv I₀ β idx * V_neg_raw J α idx =
        ∑ I : StateH, (if h : I.1.card = I₀.1.card then
          (binomH M₀ I₀.1.card H)⁻¹ (toIncH I₀.1.card I₀ rfl) (toIncH I₀.1.card I h)
          else 0) * ∑ idx : IdxNeg, U_neg_raw I β idx * V_neg_raw J α idx := by
      have h1 : ∀ idx : IdxNeg, U_neg_inv I₀ β idx * V_neg_raw J α idx =
          ∑ I : StateH, (if h : I.1.card = I₀.1.card then
            (binomH M₀ I₀.1.card H)⁻¹ (toIncH I₀.1.card I₀ rfl) (toIncH I₀.1.card I h)
            else 0) * (U_neg_raw I β idx * V_neg_raw J α idx) := by
        intro idx
        dsimp only [U_neg_inv]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hc : I.1.card = I₀.1.card
        · simp only [dif_pos hc, mul_assoc]
        · simp only [dif_neg hc, zero_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
    rw [hswap1, hswap2, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun I _ =>
      (mul_add _ _ _).symm.trans (congrArg _ (hraw_id I J α β))) ?_
    have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (A₁ B₁ : StateH)
        (hA₁ : A₁.1.card = k₁) (hB₁ : B₁.1.card = k₁)
        (hA₂ : A₁.1.card = k₂) (hB₂ : B₁.1.card = k₂),
        binomH M₀ k₁ H (toIncH k₁ A₁ hA₁) (toIncH k₁ B₁ hB₁) =
        binomH M₀ k₂ H (toIncH k₂ A₁ hA₂) (toIncH k₂ B₁ hB₂) := by
      intro k₁ k₂ hk; subst hk; intros; rfl
    by_cases hcard0 : I₀.1.card = J.1.card
    · have hsum_mat : ∑ I : StateH,
          (if h : I.1.card = I₀.1.card then
            (binomH M₀ I₀.1.card H)⁻¹ (toIncH I₀.1.card I₀ rfl) (toIncH I₀.1.card I h)
            else 0) *
          (if hJ : I.1.card = J.1.card then
            binomH M₀ I.1.card H (toIncH I.1.card I rfl) (toIncH I.1.card J hJ.symm) *
              (if α = β then 1 else 0)
          else 0) =
          (if I₀ = J then (1 : ZMod 2) else 0) * (if α = β then 1 else 0) := by
        have hmul := congrFun (congrFun (binomH_inv_mul M₀ I₀.1.card H)
          (toIncH I₀.1.card I₀ rfl)) (toIncH I₀.1.card J hcard0.symm)
        simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
        have heq_inc : (toIncH I₀.1.card I₀ rfl = toIncH I₀.1.card J hcard0.symm) ↔ I₀ = J := by
          constructor
          · intro h
            have hs : Finset.univ.image (fun a => ((toIncH I₀.1.card I₀ rfl).1.1 a).val) =
                Finset.univ.image (fun a => ((toIncH I₀.1.card J hcard0.symm).1.1 a).val) := by
              rw [h]
            rw [htoIncH_range, htoIncH_range] at hs
            exact Subtype.ext hs
          · intro h; subst h; rfl
        have hmul' := hmul.trans (if_congr heq_inc rfl rfl)
        have hrhs := congrArg (· * (if α = β then (1 : ZMod 2) else 0)) hmul'
        refine Eq.trans ?_ (Eq.trans (Finset.sum_mul _ _ _).symm hrhs)
        symm
        refine Finset.sum_bij_ne_zero (fun K _ _ =>
          ⟨Finset.univ.image (fun a => (K.1.1 a).val), by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (subset_range_of_fermionEnergy_le K.2), ?_, K.2⟩
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hc := congrArg Finset.card hemp
            rw [Finset.card_image_of_injective _ (fun a b h => K.1.2.injective (Fin.ext h)),
              Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hc
            exact absurd hc (by have := (hStateH_card_lt I₀).1; omega)⟩) ?_ ?_ ?_ ?_
        · intro K _ _
          exact Finset.mem_univ _
        · intro K₁ _ _ K₂ _ _ heq
          have heq' : Finset.univ.image (fun a => (K₁.1.1 a).val) =
              Finset.univ.image (fun a => (K₂.1.1 a).val) :=
            congrArg Subtype.val heq
          ext a
          have hset : Set.range (fun a => (K₁.1.1 a).val) =
              Set.range (fun a => (K₂.1.1 a).val) := by
            simpa [Finset.coe_image] using congrArg (fun s : Finset ℕ => (s : Set ℕ)) heq'
          have hmono1 : StrictMono (fun a : Fin I₀.1.card => (K₁.1.1 a).val) := K₁.1.2
          have hmono2 : StrictMono (fun a : Fin I₀.1.card => (K₂.1.1 a).val) := K₂.1.2
          exact congrFun ((hmono1.range_inj hmono2).mp hset) a
        · intro I _ hne
          have hcardI : I.1.card = I₀.1.card := by
            by_contra hc; apply hne; simp [hc]
          refine ⟨toIncH I₀.1.card I hcardI, Finset.mem_univ _, ?_, ?_⟩
          · intro hz; apply hne
            rw [dif_pos hcardI, dif_pos (hcardI.trans hcard0)]
            have hconv := hcast I.1.card I₀.1.card hcardI I J rfl
              (hcardI.trans hcard0).symm hcardI hcard0.symm
            rw [hconv, ← mul_assoc]
            exact hz
          · exact Subtype.ext (htoIncH_range I₀.1.card I hcardI)
        · intro K _ _
          have hcardK : (Finset.univ.image (fun a => (K.1.1 a).val)).card = I₀.1.card := by
            rw [Finset.card_image_of_injective _ (fun a b h => K.1.2.injective (Fin.ext h)),
              Finset.card_univ, Fintype.card_fin]
          rw [dif_pos hcardK, dif_pos (hcardK.trans hcard0)]
          let K_st : StateH := ⟨Finset.univ.image (fun a => (K.1.1 a).val), by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (subset_range_of_fermionEnergy_le K.2), ?_, K.2⟩
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hc := congrArg Finset.card hemp
            rw [Finset.card_image_of_injective _ (fun a b h => K.1.2.injective (Fin.ext h)),
              Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hc
            exact absurd hc (by have := (hStateH_card_lt I₀).1; omega)⟩
          have hK_eq : toIncH I₀.1.card K_st hcardK = K := by
            ext a
            have hset : Set.range (fun a => ((toIncH I₀.1.card K_st hcardK).1.1 a).val) =
                Set.range (fun a => (K.1.1 a).val) := by
              simpa [K_st, Finset.coe_image] using
                congrArg (fun s : Finset ℕ => (s : Set ℕ)) (htoIncH_range I₀.1.card K_st hcardK)
            have hmono1 : StrictMono (fun a => ((toIncH I₀.1.card K_st hcardK).1.1 a).val) :=
              fun _ _ h => (toIncH I₀.1.card K_st hcardK).1.2 h
            have hmono2 : StrictMono (fun a => (K.1.1 a).val) := fun _ _ h => K.1.2 h
            exact congrFun ((hmono1.range_inj hmono2).mp hset) a
          rw [hK_eq]
          have hK_eq2 : toIncH I₀.1.card K_st hcardK = K := hK_eq
          have hconv : binomH M₀ K_st.1.card H (toIncH K_st.1.card K_st rfl)
              (toIncH K_st.1.card J (hcardK.trans hcard0).symm) =
              binomH M₀ I₀.1.card H K (toIncH I₀.1.card J hcard0.symm) := by
            rw [hcast K_st.1.card I₀.1.card hcardK K_st J rfl
              (hcardK.trans hcard0).symm hcardK hcard0.symm, hK_eq2]
          rw [mul_assoc]
          congr 2
          exact hconv.symm
      rw [hsum_mat]
      by_cases hIJ : I₀ = J <;> by_cases hαβ : α = β <;>
        simp only [hIJ, hαβ, and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero]
    · rw [Finset.sum_eq_zero, if_neg (fun h => hcard0 (congrArg (fun x : StateH => x.1.card) h.1))]
      intro I _
      by_cases hc : I.1.card = I₀.1.card
      · have hJ : ¬ I.1.card = J.1.card := fun h => hcard0 (hc.symm.trans h)
        rw [dif_neg hJ, mul_zero]
      · rw [dif_neg hc, zero_mul]
  exact ⟨IdxPos, IdxNeg, inferInstance, inferInstance,
    U_pos_inv, V_pos_raw, U_neg_inv, V_neg_raw, hcard_IdxPos, hcard_IdxNeg, hinv_id⟩

private lemma fermion_cut_localImage {V : Type*} [Fintype V] [DecidableEq V]
    (Xp Xm Yp Ym z w : V) (swapY : Bool)
    {H E : ℝ} {wX wY wX' wY' r : ℕ}
    {Idx : Type} [Fintype Idx]
    (embedX : Fin (2 ^ wX) → FermionStateH H)
    (embedY : Fin (2 ^ wY) → FermionStateE E)
    (embH : FermionStateH H ↪ Fin (2 ^ wX'))
    (embE : FermionStateE E ↪ Fin (2 ^ wY'))
    (encIdx : Idx ↪ Fin (2 ^ r))
    (decIdx : Fin (2 ^ r) → Option Idx)
    (hdecIdx_enc : ∀ idx, decIdx (encIdx idx) = some idx)
    (hdecIdx_none : ∀ n : Fin (2 ^ r), (∀ idx, encIdx idx ≠ n) → decIdx n = none)
    (Ufn Vfn : FermionStateH H → FermionStateE E → Idx → ZMod 2) :
    let edgesD : Fin 2 → V × V := fun k => match k with
      | ⟨0, _⟩ => (Xp, Xm)
      | ⟨1, _⟩ => (Yp, Ym)
    let wD : Fin 2 → ℕ := fun k => match k with
      | ⟨0, _⟩ => wX
      | ⟨1, _⟩ => wY
    let pY1 := if swapY then Ym else Yp
    let pY2 := if swapY then Yp else Ym
    let edges1 : Fin 5 → V × V := fun k => match k with
      | ⟨0, _⟩ => (Xp, z)
      | ⟨1, _⟩ => (Xm, w)
      | ⟨2, _⟩ => (pY1, z)
      | ⟨3, _⟩ => (pY2, w)
      | ⟨4, _⟩ => (z, w)
    let w1 : Fin 5 → ℕ := fun k => match k with
      | ⟨0, _⟩ => wX'
      | ⟨1, _⟩ => wX'
      | ⟨2, _⟩ => wY'
      | ⟨3, _⟩ => wY'
      | ⟨4, _⟩ => r
    let W1 : V → V → ℕ := fun u v => ∑ k : Fin 5, if edges1 k = (u, v) then w1 k else 0
    let WD : V → V → ℕ := fun u v => ∑ k : Fin 2, if edgesD k = (u, v) then wD k else 0
    LocalImageEntry (wireArray W1) (wireArray WD).numLegs (wireArray WD).loc (wireArray WD).dim
      (fun b =>
        let b₀ := logicalUnpackSide edgesD wD false b
        let b₁ := logicalUnpackSide edgesD wD true b
        ∑ idx : Idx,
          Ufn (embedX (b₀ 0)) (embedY (if swapY then b₁ 1 else b₀ 1)) idx *
          Vfn (embedX (b₁ 0)) (embedY (if swapY then b₀ 1 else b₁ 1)) idx) := by
  classical
  intro edgesD wD pY1 pY2 edges1 w1 W1 WD
  let decH : Fin (2 ^ wX') → Option (FermionStateH H) := fun n =>
    if h : ∃ I : FermionStateH H, embH I = n then some (Classical.choose h) else none
  let decE : Fin (2 ^ wY') → Option (FermionStateE E) := fun n =>
    if h : ∃ α : FermionStateE E, embE α = n then some (Classical.choose h) else none
  have hdecH : ∀ I, decH (embH I) = some I := fun I => by
    have h : ∃ J, embH J = embH I := ⟨I, rfl⟩
    dsimp [decH]; rw [dif_pos h]; exact congrArg some (embH.injective (Classical.choose_spec h))
  have hdecE : ∀ α, decE (embE α) = some α := fun α => by
    have h : ∃ β, embE β = embE α := ⟨α, rfl⟩
    dsimp [decE]; rw [dif_pos h]; exact congrArg some (embE.injective (Classical.choose_spec h))
  let sites : Finset V := {Xp, Xm, Yp, Ym, z, w}
  let factors : (y : V) →
      (((k : {k : Fin 2 // (edgesD k).1 = y}) → Fin (2 ^ wD k.val)) ×
       ((k : {k : Fin 2 // (edgesD k).2 = y}) → Fin (2 ^ wD k.val))) →
      (((k : {k : Fin 5 // (edges1 k).1 = y}) → Fin (2 ^ w1 k.val)) ×
       ((k : {k : Fin 5 // (edges1 k).2 = y}) → Fin (2 ^ w1 k.val))) → ZMod 2 :=
    fun y ⟨b₀y, b₁y⟩ ⟨x₀y, x₁y⟩ =>
      (if h : Xp = y then
        if x₀y ⟨0, h⟩ = embH (embedX (b₀y ⟨0, h⟩)) then 1 else 0
      else 1) *
      (if h : Xm = y then
        if x₀y ⟨1, h⟩ = embH (embedX (b₁y ⟨0, h⟩)) then 1 else 0
      else 1) *
      (if h : pY1 = y then
        let bv := if hsw : swapY then b₁y ⟨1, by simpa [pY1, hsw] using h⟩
          else b₀y ⟨1, by simpa [pY1, hsw] using h⟩
        if x₀y ⟨2, h⟩ = embE (embedY bv) then 1 else 0
      else 1) *
      (if h : pY2 = y then
        let bv := if hsw : swapY then b₀y ⟨1, by simpa [pY2, hsw] using h⟩
          else b₁y ⟨1, by simpa [pY2, hsw] using h⟩
        if x₀y ⟨3, h⟩ = embE (embedY bv) then 1 else 0
      else 1) *
      (if h : z = y then
        match decH (x₁y ⟨0, h⟩), decE (x₁y ⟨2, h⟩), decIdx (x₀y ⟨4, h⟩) with
        | some I₀, some α₀, some idx => Ufn I₀ α₀ idx
        | _, _, _ => 0
      else 1) *
      (if h : w = y then
        match decH (x₁y ⟨1, h⟩), decE (x₁y ⟨3, h⟩), decIdx (x₁y ⟨4, h⟩) with
        | some J₀, some β₀, some idx => Vfn J₀ β₀ idx
        | _, _, _ => 0
      else 1)
  refine wireArray_localImage_of_logical edges1 w1 edgesD wD sites
    (by
      intro k; fin_cases k <;> simp [edges1, pY1, pY2]
      all_goals cases swapY <;> simp [sites])
    (by intro k; fin_cases k <;> simp [edgesD, sites])
    _ factors (fun b₀ b₁ => ?_)
  have hpack_lhs :
      (∑ idx : Idx,
        Ufn (embedX ((logicalUnpackSide edgesD wD false (logicalPackFull edgesD wD (b₀, b₁))) 0))
          (embedY (if swapY then
            (logicalUnpackSide edgesD wD true (logicalPackFull edgesD wD (b₀, b₁))) 1 else
            (logicalUnpackSide edgesD wD false (logicalPackFull edgesD wD (b₀, b₁))) 1)) idx *
        Vfn (embedX ((logicalUnpackSide edgesD wD true (logicalPackFull edgesD wD (b₀, b₁))) 0))
          (embedY (if swapY then
            (logicalUnpackSide edgesD wD false (logicalPackFull edgesD wD (b₀, b₁))) 1 else
            (logicalUnpackSide edgesD wD true (logicalPackFull edgesD wD (b₀, b₁))) 1)) idx) =
      ∑ idx : Idx,
        Ufn (embedX (b₀ 0)) (embedY (if swapY then b₁ 1 else b₀ 1)) idx *
        Vfn (embedX (b₁ 0)) (embedY (if swapY then b₀ 1 else b₁ 1)) idx := by
    have h0 := (logicalUnpackSide_packFull edgesD wD b₀ b₁).1
    have h1 := (logicalUnpackSide_packFull edgesD wD b₀ b₁).2
    rw [h0, h1]
  rw [hpack_lhs]
  have hpY1_mem : pY1 ∈ sites := by dsimp [pY1]; cases swapY <;> simp [sites]
  have hpY2_mem : pY2 ∈ sites := by dsimp [pY2]; cases swapY <;> simp [sites]
  have hprod_dite : ∀ (a : V) (ha : a ∈ sites) (f : ∀ y, a = y → ZMod 2),
      (∏ y ∈ sites, if h : a = y then f y h else (1 : ZMod 2)) = f a rfl := by
    intro a ha f
    have h1 : ∀ y ∈ sites, (if h : a = y then f y h else (1 : ZMod 2)) =
        if a = y then f a rfl else 1 := by
      intro y _
      by_cases hy : a = y
      · subst hy; rw [dif_pos rfl, if_pos rfl]
      · rw [dif_neg hy, if_neg hy]
    rw [Finset.prod_congr rfl h1]
    exact (Finset.prod_eq_single a (fun y _ hy => if_neg (Ne.symm hy))
      (fun hna => absurd ha hna)).trans (if_pos rfl)
  have hprod_collapse : ∀ x : ((k : Fin 5) → Fin (2 ^ w1 k)),
      (∏ y ∈ sites, factors y
        (fun k => b₀ k.val, fun k => b₁ k.val)
        (fun k => x k.val, fun k => x k.val)) =
      (if x 0 = embH (embedX (b₀ 0)) then (1 : ZMod 2) else 0) *
      (if x 1 = embH (embedX (b₁ 0)) then 1 else 0) *
      (if x 2 = embE (embedY (if swapY then b₁ 1 else b₀ 1)) then 1 else 0) *
      (if x 3 = embE (embedY (if swapY then b₀ 1 else b₁ 1)) then 1 else 0) *
      (match decH (x 0), decE (x 2), decIdx (x 4) with
      | some I₀, some α₀, some idx => Ufn I₀ α₀ idx
      | _, _, _ => 0) *
      (match decH (x 1), decE (x 3), decIdx (x 4) with
      | some J₀, some β₀, some idx => Vfn J₀ β₀ idx
      | _, _, _ => 0) := by
    intro x
    dsimp only [factors]
    simp only [Finset.prod_mul_distrib]
    rw [hprod_dite Xp (by simp [sites])]
    rw [hprod_dite Xm (by simp [sites])]
    rw [hprod_dite pY1 hpY1_mem]
    rw [hprod_dite pY2 hpY2_mem]
    rw [hprod_dite z (by simp [sites])]
    rw [hprod_dite w (by simp [sites])]
    cases swapY <;> rfl
  simp_rw [hprod_collapse]
  symm
  let e5 : ((k : Fin 5) → Fin (2 ^ w1 k)) ≃
      Fin (2 ^ wX') × Fin (2 ^ wX') × Fin (2 ^ wY') × Fin (2 ^ wY') × Fin (2 ^ r) :=
    { toFun := fun x => (x 0, x 1, x 2, x 3, x 4)
      invFun := fun ⟨x0, x1, x2, x3, x4⟩ k => match k with
        | ⟨0, _⟩ => x0
        | ⟨1, _⟩ => x1
        | ⟨2, _⟩ => x2
        | ⟨3, _⟩ => x3
        | ⟨4, _⟩ => x4
      left_inv := fun x => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e5.symm]
  simp only [Fintype.sum_prod_type, e5, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_eq_single (embH (embedX (b₀ 0)))]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single (embH (embedX (b₁ 0)))]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (embE (embedY (if swapY then b₁ 1 else b₀ 1)))]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single (embE (embedY (if swapY then b₀ 1 else b₁ 1)))]
        · simp only [↓reduceIte, one_mul, hdecH, hdecE]
          symm
          refine Fintype.sum_of_injective encIdx encIdx.injective _ _ (fun x4 hx4 => ?_) ?_
          · rw [hdecIdx_none x4 (fun idx h => hx4 ⟨idx, h⟩)]; simp
          · intro idx
            rw [hdecIdx_enc idx]
        · intro x3 _ hx3
          refine Finset.sum_eq_zero fun x4 _ => ?_
          rw [if_neg hx3]; simp only [zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x2 _ hx2
        refine Finset.sum_eq_zero fun x3 _ => Finset.sum_eq_zero fun x4 _ => ?_
        rw [if_neg hx2]; simp only [zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x1 _ hx1
      refine Finset.sum_eq_zero fun x2 _ => Finset.sum_eq_zero fun x3 _ =>
        Finset.sum_eq_zero fun x4 _ => ?_
      rw [if_neg hx1]; simp only [zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x0 _ hx0
    refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ =>
      Finset.sum_eq_zero fun x3 _ => Finset.sum_eq_zero fun x4 _ => ?_
    rw [if_neg hx0]; simp only [zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Free-fermion 2-term matrix factorization (`geometry.md §3`) realized as an exact `k = 2`
`IsWireImpl D S` on `V`. -/
theorem fermion_two_term_matrix_factorization {V : Type*} [Fintype V] [DecidableEq V]
    (Xp Xm Yp Ym zp wp zm wm : V)
    (H E : ℝ) (hH : 0 < H) (hE : 0 < E) (s : ℤ)
    (wX wY rp rm : ℕ)
    (hwX : 2 ^ wX ≤ fermionStateCount H - 1)
    (hwY : 2 ^ wY ≤ fermionStateCount E)
    (hrp : (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H + s) ≤ 2 ^ rp)
    (hrm : (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H - s) ≤ 2 ^ rm) :
    let wX' := Nat.clog 2 (fermionStateCount H)
    let wY' := Nat.clog 2 (fermionStateCount E)
    let D : V → V → ℕ := fun u v =>
      (if u = Xp ∧ v = Xm then wX else 0) + (if u = Yp ∧ v = Ym then wY else 0)
    let S : Fin 2 → V → V → ℕ := ![
      fun u v =>
        (if u = Xp ∧ v = zp then wX' else 0) + (if u = Xm ∧ v = wp then wX' else 0) +
        (if u = Yp ∧ v = zp then wY' else 0) + (if u = Ym ∧ v = wp then wY' else 0) +
        (if u = zp ∧ v = wp then rp else 0),
      fun u v =>
        (if u = Xp ∧ v = zm then wX' else 0) + (if u = Xm ∧ v = wm then wX' else 0) +
        (if u = Ym ∧ v = zm then wY' else 0) + (if u = Yp ∧ v = wm then wY' else 0) +
        (if u = zm ∧ v = wm then rm else 0)
    ]
    IsWireImpl D S := by
  classical
  intro wX' wY' D S
  rcases fermion_eq6_inv_factorization H E hH hE s with
    ⟨IdxPos, IdxNeg, _, _, U_pos, V_pos, U_neg, V_neg, hcard_Pos, hcard_Neg, hinv_id⟩
  let StateH := FermionStateH H
  let StateE := FermionStateE E
  have hStateH_card : StateH.card = fermionStateCount H - 1 := by
    convert fermionStateCount_nonempty_eq hH.le
  have hStateE_card : StateE.card = fermionStateCount E := by
    convert (fermionStateCount_eq_card_range hE.le le_rfl).symm
  let encH : StateH ≃ Fin StateH.card := StateH.equivFin
  let encE : StateE ≃ Fin StateE.card := StateE.equivFin
  let embH : StateH ↪ Fin (2 ^ wX') := encH.toEmbedding.trans
    (Fin.castLEEmb (hStateH_card ▸ le_trans (Nat.sub_le _ _) (Nat.le_pow_clog one_lt_two _)))
  let embE : StateE ↪ Fin (2 ^ wY') := encE.toEmbedding.trans
    (Fin.castLEEmb (hStateE_card ▸ Nat.le_pow_clog one_lt_two _))
  let embedX : Fin (2 ^ wX) → StateH := fun x => encH.symm (Fin.castLE (hStateH_card ▸ hwX) x)
  let embedY : Fin (2 ^ wY) → StateE := fun y => encE.symm (Fin.castLE (hStateE_card ▸ hwY) y)
  have hembedX_inj : Function.Injective embedX := fun a b hab =>
    Fin.castLE_injective _ (encH.symm.injective hab)
  have hembedY_inj : Function.Injective embedY := fun a b hab =>
    Fin.castLE_injective _ (encE.symm.injective hab)
  let encPos : IdxPos ↪ Fin (2 ^ rp) :=
    (Fintype.equivFin IdxPos).toEmbedding.trans (Fin.castLEEmb (le_trans hcard_Pos hrp))
  let encNeg : IdxNeg ↪ Fin (2 ^ rm) :=
    (Fintype.equivFin IdxNeg).toEmbedding.trans (Fin.castLEEmb (le_trans hcard_Neg hrm))
  let decPos : Fin (2 ^ rp) → Option IdxPos := fun n =>
    if h : n.val < Fintype.card IdxPos then some ((Fintype.equivFin IdxPos).symm ⟨n.val, h⟩)
    else none
  let decNeg : Fin (2 ^ rm) → Option IdxNeg := fun n =>
    if h : n.val < Fintype.card IdxNeg then some ((Fintype.equivFin IdxNeg).symm ⟨n.val, h⟩)
    else none
  have hdecPos_enc : ∀ idx, decPos (encPos idx) = some idx := fun idx => by
    have hval : (encPos idx).val = (Fintype.equivFin IdxPos idx).val := rfl
    dsimp [decPos]
    rw [dif_pos (hval ▸ (Fintype.equivFin IdxPos idx).isLt)]
    congr 1
    exact (Fintype.equivFin IdxPos).symm_apply_eq.mpr (Fin.ext hval)
  have hdecPos_none : ∀ n : Fin (2 ^ rp), (∀ idx, encPos idx ≠ n) → decPos n = none :=
    fun n hn => by
      dsimp [decPos]; rw [dif_neg]; intro hlt
      exact hn ((Fintype.equivFin IdxPos).symm ⟨n.val, hlt⟩) (by ext; simp [encPos])
  have hdecNeg_enc : ∀ idx, decNeg (encNeg idx) = some idx := fun idx => by
    have hval : (encNeg idx).val = (Fintype.equivFin IdxNeg idx).val := rfl
    dsimp [decNeg]
    rw [dif_pos (hval ▸ (Fintype.equivFin IdxNeg idx).isLt)]
    congr 1
    exact (Fintype.equivFin IdxNeg).symm_apply_eq.mpr (Fin.ext hval)
  have hdecNeg_none : ∀ n : Fin (2 ^ rm), (∀ idx, encNeg idx ≠ n) → decNeg n = none :=
    fun n hn => by
      dsimp [decNeg]; rw [dif_neg]; intro hlt
      exact hn ((Fintype.equivFin IdxNeg).symm ⟨n.val, hlt⟩) (by ext; simp [encNeg])
  let edgesD : Fin 2 → V × V := fun k => match k with | ⟨0, _⟩ => (Xp, Xm) | ⟨1, _⟩ => (Yp, Ym)
  let wD : Fin 2 → ℕ := fun k => match k with | ⟨0, _⟩ => wX | ⟨1, _⟩ => wY
  let edges0 : Fin 5 → V × V := fun k => match k with
    | ⟨0, _⟩ => (Xp, zp) | ⟨1, _⟩ => (Xm, wp) | ⟨2, _⟩ => (Yp, zp)
    | ⟨3, _⟩ => (Ym, wp) | ⟨4, _⟩ => (zp, wp)
  let w0 : Fin 5 → ℕ := fun k => match k with
    | ⟨0, _⟩ => wX' | ⟨1, _⟩ => wX' | ⟨2, _⟩ => wY' | ⟨3, _⟩ => wY' | ⟨4, _⟩ => rp
  let edges1 : Fin 5 → V × V := fun k => match k with
    | ⟨0, _⟩ => (Xp, zm) | ⟨1, _⟩ => (Xm, wm) | ⟨2, _⟩ => (Ym, zm)
    | ⟨3, _⟩ => (Yp, wm) | ⟨4, _⟩ => (zm, wm)
  let w1 : Fin 5 → ℕ := fun k => match k with
    | ⟨0, _⟩ => wX' | ⟨1, _⟩ => wX' | ⟨2, _⟩ => wY' | ⟨3, _⟩ => wY' | ⟨4, _⟩ => rm
  have hpair : ∀ {a b u v : V}, ((a, b) = (u, v)) ↔ (u = a ∧ v = b) := fun {_ _ _ _} =>
    ⟨fun h => ⟨(Prod.ext_iff.mp h).1.symm, (Prod.ext_iff.mp h).2.symm⟩,
     fun ⟨h1, h2⟩ => Prod.ext h1.symm h2.symm⟩
  have hD_eq : D = fun u v => ∑ k : Fin 2, if edgesD k = (u, v) then wD k else 0 := by
    funext u v
    rw [Fin.sum_univ_two]
    dsimp only [D, edgesD, wD]
    simp only [hpair]
  have hS_eq : S = ![
      (fun u v => ∑ k : Fin 5, if edges0 k = (u, v) then w0 k else 0),
      (fun u v => ∑ k : Fin 5, if edges1 k = (u, v) then w1 k else 0)] := by
    funext j
    fin_cases j
    · funext u v
      change ((if u = Xp ∧ v = zp then wX' else 0) + (if u = Xm ∧ v = wp then wX' else 0) +
        (if u = Yp ∧ v = zp then wY' else 0) + (if u = Ym ∧ v = wp then wY' else 0) +
        (if u = zp ∧ v = wp then rp else 0)) =
        ∑ k : Fin 5, if edges0 k = (u, v) then w0 k else 0
      rw [Fin.sum_univ_five]
      dsimp only [edges0, w0]
      simp only [hpair]
    · funext u v
      change ((if u = Xp ∧ v = zm then wX' else 0) + (if u = Xm ∧ v = wm then wX' else 0) +
        (if u = Ym ∧ v = zm then wY' else 0) + (if u = Yp ∧ v = wm then wY' else 0) +
        (if u = zm ∧ v = wm then rm else 0)) =
        ∑ k : Fin 5, if edges1 k = (u, v) then w1 k else 0
      rw [Fin.sum_univ_five]
      dsimp only [edges1, w1]
      simp only [hpair]
  rw [hD_eq, hS_eq]
  refine ⟨by omega, ?_⟩
  let e₀ : ((i : Fin (wireArray (fun u v => ∑ k : Fin 2,
      if edgesD k = (u, v) then wD k else 0)).numLegs) →
    Fin ((wireArray (fun u v => ∑ k : Fin 2,
      if edgesD k = (u, v) then wD k else 0)).dim i)) → ZMod 2 := fun b =>
    let b₀ := logicalUnpackSide edgesD wD false b
    let b₁ := logicalUnpackSide edgesD wD true b
    ∑ idx : IdxPos, U_pos (embedX (b₀ 0)) (embedY (b₀ 1)) idx *
      V_pos (embedX (b₁ 0)) (embedY (b₁ 1)) idx
  let e₁ : ((i : Fin (wireArray (fun u v => ∑ k : Fin 2,
      if edgesD k = (u, v) then wD k else 0)).numLegs) →
    Fin ((wireArray (fun u v => ∑ k : Fin 2,
      if edgesD k = (u, v) then wD k else 0)).dim i)) → ZMod 2 := fun b =>
    let b₀ := logicalUnpackSide edgesD wD false b
    let b₁ := logicalUnpackSide edgesD wD true b
    ∑ idx : IdxNeg, U_neg (embedX (b₀ 0)) (embedY (b₁ 1)) idx *
      V_neg (embedX (b₁ 0)) (embedY (b₀ 1)) idx
  refine ⟨![e₀, e₁], ?_, ?_⟩
  · intro j; fin_cases j
    · exact fermion_cut_localImage Xp Xm Yp Ym zp wp false
        embedX embedY embH embE encPos decPos hdecPos_enc hdecPos_none U_pos V_pos
    · exact fermion_cut_localImage Xp Xm Yp Ym zm wm true
        embedX embedY embH embE encNeg decNeg hdecNeg_enc hdecNeg_none U_neg V_neg
  · intro b
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    dsimp only [e₀, e₁]
    rw [hinv_id, wireArray_logical_entry_eq edgesD wD b]
    by_cases h1 : logicalUnpackSide edgesD wD false b = logicalUnpackSide edgesD wD true b
    · have h2 : embedX (logicalUnpackSide edgesD wD false b 0) =
          embedX (logicalUnpackSide edgesD wD true b 0) ∧
          embedY (logicalUnpackSide edgesD wD false b 1) =
          embedY (logicalUnpackSide edgesD wD true b 1) :=
        ⟨congrArg (fun f => embedX (f 0)) h1, congrArg (fun f => embedY (f 1)) h1⟩
      rw [if_pos h2, if_pos h1]
    · have h2 : ¬ (embedX (logicalUnpackSide edgesD wD false b 0) =
          embedX (logicalUnpackSide edgesD wD true b 0) ∧
          embedY (logicalUnpackSide edgesD wD false b 1) =
          embedY (logicalUnpackSide edgesD wD true b 1)) := by
        rintro ⟨hx, hy⟩
        apply h1; funext k; fin_cases k <;> [exact hembedX_inj hx; exact hembedY_inj hy]
      rw [if_neg h2, if_neg h1]

end FermionTwoTermFactorization

section FermionPartitionAsymptotics

/-- Constant `A = ∑_{k ≥ 0} (-1)^k / (k+1)^2` in `log₂ D(H) ~ c √H` (`geometry.md §3`). -/
noncomputable def fermionConstA : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2

/-- Asymptotic coefficient `c = 2 √A / ln 2` in `log₂ D(H) ~ c √H` (`geometry.md §3`). -/
noncomputable def fermionConstC : ℝ :=
  2 * Real.sqrt fermionConstA / Real.log 2

lemma summable_fermionConstA :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have h1 : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_norm_bounded h1 fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]

lemma three_fourths_le_fermionConstA : (3 / 4 : ℝ) ≤ fermionConstA := by
  have hpair : ∀ m : ℕ,
      (3 / 4 : ℝ) ≤ ∑ k ∈ Finset.range (2 * (m + 1)),
        (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    intro m
    induction m with
    | zero => norm_num [Finset.sum_range_succ]
    | succ m ih =>
      rw [show 2 * (m + 1 + 1) = 2 * m + 2 + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hpos : (0 : ℝ) ≤
          (-1 : ℝ) ^ (2 * m + 2) / ((2 * m + 2 + 1 : ℕ) : ℝ) ^ 2 +
          (-1 : ℝ) ^ (2 * m + 3) / ((2 * m + 3 + 1 : ℕ) : ℝ) ^ 2 := by
        have he1 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
          rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]
          simp
        have he2 : (-1 : ℝ) ^ (2 * m + 3) = -1 := by
          rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]
          simp
        rw [he1, he2]
        have hlt : (((2 * m + 2 + 1 : ℕ) : ℝ) ^ 2) ≤ ((2 * m + 3 + 1 : ℕ) : ℝ) ^ 2 := by
          gcongr; norm_cast
        have h0 : (0 : ℝ) < ((2 * m + 2 + 1 : ℕ) : ℝ) ^ 2 := by positivity
        rw [neg_div, ← sub_eq_add_neg, sub_nonneg]
        exact one_div_le_one_div_of_le h0 hlt
      rw [show 2 * m + 2 = 2 * (m + 1) by omega] at hpos ⊢
      linarith
  have htend : Filter.Tendsto
      (fun m : ℕ => ∑ k ∈ Finset.range (2 * (m + 1)),
        (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds fermionConstA) :=
    summable_fermionConstA.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * (m + 1) by omega) Filter.tendsto_id)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hpair)

lemma fermionConstA_pos : 0 < fermionConstA := by
  linarith [three_fourths_le_fermionConstA]

lemma fermionConstC_pos : 0 < fermionConstC := by
  unfold fermionConstC
  have hA := fermionConstA_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

private lemma sum_one_div_sq_Ico_le {K M : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico K M, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  by_cases hKM : K ≤ M
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_sub_div _ _ hk0.ne' hk1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    have htele : ∀ n : ℕ, K ≤ n →
        ∑ k ∈ Finset.Ico K n, ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
          1 / (K : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hKn ih =>
        rw [Finset.sum_Ico_succ_top hKn, ih]
        ring
    calc ∑ k ∈ Finset.Ico K M, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
      _ ≤ ∑ k ∈ Finset.Ico K M, ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k hk => hstep k (le_trans hK (Finset.mem_Ico.mp hk).1)
      _ = 1 / (K : ℝ) - 1 / (M : ℝ) := htele M hKM
      _ ≤ 1 / (K : ℝ) := sub_le_self _ (by positivity)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma sum_one_div_sq_range_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  cases K with
  | zero => simp
  | succ K =>
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K)]
    have h1 := sum_one_div_sq_Ico_le (K := 1) (M := K + 1) le_rfl
    norm_num at h1 ⊢
    linarith

private lemma two_mul_le_exp_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    2 * t ≤ Real.exp t - Real.exp (-t) := by
  have hS : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at h
    norm_num [Nat.factorial] at h
    linarith
  set S := 1 + t + t ^ 2 / 2 + t ^ 3 / 6
  have hSpos : 0 < S := by positivity
  have hexp_neg : Real.exp (-t) ≤ S⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hSpos hS
  have hpoly : 2 * t * S ≤ S ^ 2 - 1 := by
    dsimp [S]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), pow_nonneg ht 3]
  have hdiv : 2 * t ≤ S - S⁻¹ := by
    rw [le_sub_iff_add_le]
    have hmul : (2 * t + S⁻¹) * S ≤ S * S := by
      rw [add_mul, inv_mul_cancel₀ hSpos.ne', ← sq]
      linarith
    exact le_of_mul_le_mul_right hmul hSpos
  linarith

private lemma exp_sub_exp_neg_le_cubic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - Real.exp (-t) ≤ 2 * t + t ^ 3 := by
  have ht_abs : |t| ≤ 1 := by rwa [abs_of_nonneg ht0]
  have hnt_abs : |-t| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht0]; exact ht1
  have hb1 := Real.exp_bound ht_abs (n := 3) (by decide)
  have hb2 := Real.exp_bound hnt_abs (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hb1 hb2
  norm_num [Nat.factorial, abs_neg, abs_of_nonneg ht0] at hb1 hb2
  rw [abs_le] at hb1 hb2
  have hpow : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  linarith

private lemma hasSum_finset_sum_nat {α : Type*} {s : Finset α} {f : α → ℕ → ℝ}
    {L : α → ℝ} (hf : ∀ a ∈ s, HasSum (f a) (L a)) :
    HasSum (fun k => ∑ a ∈ s, f a k) (∑ a ∈ s, L a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma log_fermionPartFn_approx {N K : ℕ} (_hN : 1 ≤ N) (hK : 1 ≤ K)
    {lam : ℝ} (hlam : 0 < lam) (hlamK : lam * (K : ℝ) ≤ 1) :
    |Real.log (Geometry.fermionPartFn N lam) - fermionConstA / lam| ≤
      lam * (K : ℝ) ^ 2 + 2 / (lam * (K : ℝ)) + 2 * Real.exp (-lam * (N : ℝ)) / lam := by
  have hZpos : 0 < Geometry.fermionPartFn N lam := by
    unfold Geometry.fermionPartFn
    exact Finset.prod_pos fun _ _ => by positivity
  have hlogZ : Real.log (Geometry.fermionPartFn N lam) =
      ∑ i ∈ Finset.range N, Real.log (1 + Real.exp (-lam * ((i : ℝ) + 1 / 2))) := by
    unfold Geometry.fermionPartFn
    rw [Real.log_prod fun i _ => by positivity]
  have hr_sum : ∀ i ∈ Finset.range N,
      HasSum (fun k : ℕ => (-1 : ℝ) ^ k *
        Real.exp (-lam * ((k + 1 : ℕ) : ℝ) * ((i : ℝ) + 1 / 2)) / ((k + 1 : ℕ) : ℝ))
        (Real.log (1 + Real.exp (-lam * ((i : ℝ) + 1 / 2)))) := by
    intro i _
    have hlt : |-Real.exp (-lam * ((i : ℝ) + 1 / 2))| < 1 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      have hi0 : (0 : ℝ) < (i : ℝ) + 1 / 2 := by positivity
      nlinarith
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one hlt
    have hs' := hs.neg
    have hlog_eq : -(-Real.log (1 - -Real.exp (-lam * ((i : ℝ) + 1 / 2)))) =
        Real.log (1 + Real.exp (-lam * ((i : ℝ) + 1 / 2))) := by
      ring_nf
    rw [hlog_eq] at hs'
    refine hs'.congr_fun fun k => ?_
    rw [neg_pow (Real.exp _), ← Real.exp_nat_mul]
    have hexp : ((k + 1 : ℕ) : ℝ) * (-lam * ((i : ℝ) + 1 / 2)) =
        -lam * ((k + 1 : ℕ) : ℝ) * ((i : ℝ) + 1 / 2) := by ring
    rw [hexp]
    push_cast
    rw [pow_succ]
    ring
  let t : ℕ → ℝ := fun k => ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) *
    ((1 - Real.exp (-lam * ((k + 1 : ℕ) : ℝ) * (N : ℝ))) /
      (Real.exp (lam * ((k + 1 : ℕ) : ℝ) / 2) - Real.exp (-lam * ((k + 1 : ℕ) : ℝ) / 2)))
  let a : ℕ → ℝ := fun k =>
    ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) * (1 / (lam * ((k + 1 : ℕ) : ℝ)))
  have ht_has : HasSum t (Real.log (Geometry.fermionPartFn N lam)) := by
    rw [hlogZ]
    refine (hasSum_finset_sum_nat hr_sum).congr_fun fun k => Eq.symm ?_
    have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    set u := lam * ((k + 1 : ℕ) : ℝ)
    have hu0 : 0 < u := mul_pos hlam hk0
    have hgeom : ∑ i ∈ Finset.range N, Real.exp (-u * ((i : ℝ) + 1 / 2)) =
        Real.exp (-u / 2) * ∑ i ∈ Finset.range N, (Real.exp (-u)) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    have hq_ne : Real.exp (-u) ≠ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).ne
    have hsum_q : ∑ i ∈ Finset.range N, (Real.exp (-u)) ^ i =
        (1 - Real.exp (-u * (N : ℝ))) / (1 - Real.exp (-u)) := by
      have : (Real.exp (-u) ^ N - 1) / (Real.exp (-u) - 1) =
          (1 - Real.exp (-u * (N : ℝ))) / (1 - Real.exp (-u)) := by
        rw [← Real.exp_nat_mul, ← neg_div_neg_eq]
        congr 1 <;> [ring_nf; ring]
      rw [geom_sum_eq hq_ne, this]
    have hdenom : Real.exp (u / 2) * (1 - Real.exp (-u)) =
        Real.exp (u / 2) - Real.exp (-u / 2) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 1; ring_nf
    have hS_pos : 0 < Real.exp (u / 2) - Real.exp (-u / 2) := by
      have := two_mul_le_exp_sub_exp_neg (t := u / 2) (by positivity)
      rw [show -(u / 2) = -u / 2 by ring] at this
      linarith
    have hfrac : Real.exp (-u / 2) * ((1 - Real.exp (-u * (N : ℝ))) / (1 - Real.exp (-u))) =
        (1 - Real.exp (-u * (N : ℝ))) / (Real.exp (u / 2) - Real.exp (-u / 2)) := by
      have h1m : 1 - Real.exp (-u) ≠ 0 := sub_ne_zero.mpr hq_ne.symm
      have h0 : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
        rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
      rw [← hdenom]
      calc Real.exp (-u / 2) * ((1 - Real.exp (-u * (N : ℝ))) / (1 - Real.exp (-u)))
        _ = (Real.exp (u / 2) * Real.exp (-u / 2)) * (1 - Real.exp (-u * (N : ℝ))) /
              (Real.exp (u / 2) * (1 - Real.exp (-u))) := by field_simp
        _ = (1 - Real.exp (-u * (N : ℝ))) / (Real.exp (u / 2) * (1 - Real.exp (-u))) := by
              rw [h0, one_mul]
    calc ∑ i ∈ Finset.range N, (-1 : ℝ) ^ k *
          Real.exp (-lam * ((k + 1 : ℕ) : ℝ) * ((i : ℝ) + 1 / 2)) / ((k + 1 : ℕ) : ℝ)
      _ = ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.range N, Real.exp (-u * ((i : ℝ) + 1 / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [u]; ring
      _ = ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) *
          ((1 - Real.exp (-u * (N : ℝ))) / (Real.exp (u / 2) - Real.exp (-u / 2))) := by
        rw [hgeom, hsum_q, hfrac]
      _ = t k := by
          have hexp1 : Real.exp (-u * (N : ℝ)) =
              Real.exp (-lam * ((k + 1 : ℕ) : ℝ) * (N : ℝ)) := by
            congr 1; dsimp [u]; ring
          have hexp2 : Real.exp (-u / 2) = Real.exp (-lam * ((k + 1 : ℕ) : ℝ) / 2) := by
            congr 1; dsimp [u]; ring
          dsimp [t]; rw [hexp1, hexp2]
  have ha_has : HasSum a (fermionConstA / lam) := by
    have hs0 : HasSum (fun k : ℕ => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) fermionConstA :=
      summable_fermionConstA.hasSum
    have hs := hs0.mul_right (1 / lam)
    rw [← div_eq_mul_one_div] at hs
    refine hs.congr_fun fun k => ?_
    dsimp [a]; ring
  have hdiff : HasSum (fun k => t k - a k)
      (Real.log (Geometry.fermionPartFn N lam) - fermionConstA / lam) :=
    ht_has.sub ha_has
  have hfin : ∀ M : ℕ, K ≤ M →
      |∑ k ∈ Finset.range M, (t k - a k)| ≤
        lam * (K : ℝ) ^ 2 + 2 / (lam * (K : ℝ)) + 2 * Real.exp (-lam * (N : ℝ)) / lam := by
    intro M hKM
    have hsplit : ∑ k ∈ Finset.range M, (t k - a k) =
        ∑ k ∈ Finset.range K, (t k - a k) + ∑ k ∈ Finset.Ico K M, (t k - a k) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive (fun k => t k - a k) (Nat.zero_le K) hKM).symm
    have hhead : ∑ k ∈ Finset.range K, |t k - a k| ≤
        lam * (K : ℝ) ^ 2 + 2 * Real.exp (-lam * (N : ℝ)) / lam := by
      have hterm : ∀ k ∈ Finset.range K, |t k - a k| ≤
          lam / 8 + (Real.exp (-lam * (N : ℝ)) / lam) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        intro k hk
        have hk_lt : k < K := Finset.mem_range.mp hk
        set u := lam * ((k + 1 : ℕ) : ℝ)
        have hu0 : 0 < u := by positivity
        have hu1 : u ≤ 1 := by
          calc u = lam * ((k + 1 : ℕ) : ℝ) := rfl
            _ ≤ lam * (K : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hk_lt) hlam.le
            _ ≤ 1 := hlamK
        set S := Real.exp (u / 2) - Real.exp (-u / 2)
        have hSu : u ≤ S := by
          have := two_mul_le_exp_sub_exp_neg (t := u / 2) (by positivity)
          rw [show -(u / 2) = -u / 2 by ring] at this
          linarith
        have hScub : S ≤ u + (u / 2) ^ 3 := by
          have := exp_sub_exp_neg_le_cubic (t := u / 2) (by positivity) (by linarith)
          rw [show -(u / 2) = -u / 2 by ring] at this
          linarith
        have hSpos : 0 < S := lt_of_lt_of_le hu0 hSu
        have hinv_diff : |1 / S - 1 / u| ≤ u / 8 := by
          have h1 : 1 / S - 1 / u = -((S - u) / (u * S)) := by field_simp; ring
          rw [h1, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hSu) (mul_pos hu0 hSpos).le),
            div_le_iff₀ (mul_pos hu0 hSpos)]
          have h2 : S - u ≤ u ^ 3 / 8 := by linarith
          calc S - u ≤ u ^ 3 / 8 := h2
            _ = (u / 8) * (u * u) := by ring
            _ ≤ (u / 8) * (u * S) := by gcongr
        have hexp_N : Real.exp (-u * (N : ℝ)) ≤ Real.exp (-lam * (N : ℝ)) := by
          rw [Real.exp_le_exp]
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hu_ge : lam ≤ u := by dsimp [u]; exact le_mul_of_one_le_right hlam.le hk1
          nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
        have hfrac_diff : |(1 - Real.exp (-u * (N : ℝ))) / S - 1 / u| ≤
            u / 8 + Real.exp (-lam * (N : ℝ)) / u := by
          have hsplit2 : (1 - Real.exp (-u * (N : ℝ))) / S - 1 / u =
              (1 / S - 1 / u) - Real.exp (-u * (N : ℝ)) / S := by ring
          rw [hsplit2]
          refine (abs_sub _ _).trans ?_
          have h2 : |Real.exp (-u * (N : ℝ)) / S| ≤ Real.exp (-lam * (N : ℝ)) / u := by
            rw [abs_of_nonneg (by positivity)]
            calc Real.exp (-u * (N : ℝ)) / S
              _ ≤ Real.exp (-lam * (N : ℝ)) / S := div_le_div_of_nonneg_right hexp_N hSpos.le
              _ ≤ Real.exp (-lam * (N : ℝ)) / u :=
                  div_le_div_of_nonneg_left (Real.exp_pos _).le hu0 hSu
          linarith
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hta : |t k - a k| =
            (1 / ((k + 1 : ℕ) : ℝ)) * |(1 - Real.exp (-u * (N : ℝ))) / S - 1 / u| := by
          have hexp1 : Real.exp (-u * (N : ℝ)) =
              Real.exp (-lam * ((k + 1 : ℕ) : ℝ) * (N : ℝ)) := by
            congr 1; dsimp [u]; ring
          have hexp2 : Real.exp (-u / 2) = Real.exp (-lam * ((k + 1 : ℕ) : ℝ) / 2) := by
            congr 1; dsimp [u]; ring
          dsimp [t, a, S]
          rw [hexp1, hexp2]
          dsimp [u]
          rw [← mul_sub, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos hk1pos]
        rw [hta]
        have hm1 : (1 / ((k + 1 : ℕ) : ℝ)) * (u / 8 + Real.exp (-lam * (N : ℝ)) / u) =
            lam / 8 + (Real.exp (-lam * (N : ℝ)) / lam) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          dsimp [u]; field_simp
        exact (mul_le_mul_of_nonneg_left hfrac_diff (by positivity)).trans_eq hm1
      calc ∑ k ∈ Finset.range K, |t k - a k|
        _ ≤ ∑ k ∈ Finset.range K,
            (lam / 8 + (Real.exp (-lam * (N : ℝ)) / lam) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
        _ = (K : ℝ) * (lam / 8) + (Real.exp (-lam * (N : ℝ)) / lam) *
            ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
        _ ≤ lam * (K : ℝ) ^ 2 + 2 * Real.exp (-lam * (N : ℝ)) / lam := by
          have hK1 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
            nlinarith
          have h1 : (K : ℝ) * (lam / 8) ≤ lam * (K : ℝ) ^ 2 := by nlinarith
          have hsum2 := sum_one_div_sq_range_le K
          have h2 : (Real.exp (-lam * (N : ℝ)) / lam) *
              ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
              2 * Real.exp (-lam * (N : ℝ)) / lam := by
            calc (Real.exp (-lam * (N : ℝ)) / lam) *
                  ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
              _ ≤ (Real.exp (-lam * (N : ℝ)) / lam) * 2 :=
                  mul_le_mul_of_nonneg_left hsum2 (by positivity)
              _ = 2 * Real.exp (-lam * (N : ℝ)) / lam := by ring
          linarith
    have htail : ∑ k ∈ Finset.Ico K M, |t k - a k| ≤ 2 / (lam * (K : ℝ)) := by
      have hterm : ∀ k ∈ Finset.Ico K M,
          |t k - a k| ≤ (2 / lam) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        intro k _
        set u := lam * ((k + 1 : ℕ) : ℝ)
        have hu0 : 0 < u := by positivity
        have hSu : u ≤ Real.exp (u / 2) - Real.exp (-u / 2) := by
          have := two_mul_le_exp_sub_exp_neg (t := u / 2) (by positivity)
          rw [show -(u / 2) = -u / 2 by ring] at this
          linarith
        have hSpos : 0 < Real.exp (u / 2) - Real.exp (-u / 2) := lt_of_lt_of_le hu0 hSu
        have hnum0 : 0 ≤ 1 - Real.exp (-u * (N : ℝ)) := by
          rw [sub_nonneg, Real.exp_le_one_iff]
          nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
        have hnum1 : 1 - Real.exp (-u * (N : ℝ)) ≤ 1 := by
          linarith [Real.exp_pos (-u * (N : ℝ))]
        have ht_bd : |t k| ≤ 1 / (lam * ((k + 1 : ℕ) : ℝ) ^ 2) := by
          have hexp1 : -lam * ((k + 1 : ℕ) : ℝ) * (N : ℝ) = -u * (N : ℝ) := by dsimp [u]; ring
          have hexp2 : -lam * ((k + 1 : ℕ) : ℝ) / 2 = -u / 2 := by dsimp [u]; ring
          dsimp [t]
          rw [hexp1, hexp2, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
            abs_of_nonneg (div_nonneg hnum0 hSpos.le)]
          calc (1 / ((k + 1 : ℕ) : ℝ)) *
                ((1 - Real.exp (-u * (N : ℝ))) / (Real.exp (u / 2) - Real.exp (-u / 2)))
            _ ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (1 / u) := by
              gcongr
            _ = 1 / (lam * ((k + 1 : ℕ) : ℝ) ^ 2) := by dsimp [u]; ring
        have ha_bd : |a k| = 1 / (lam * ((k + 1 : ℕ) : ℝ) ^ 2) := by
          dsimp [a]
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (lam * ((k + 1 : ℕ) : ℝ)))]
          ring
        calc |t k - a k| ≤ |t k| + |a k| := abs_sub _ _
          _ ≤ 1 / (lam * ((k + 1 : ℕ) : ℝ) ^ 2) + 1 / (lam * ((k + 1 : ℕ) : ℝ) ^ 2) := by
              rw [ha_bd]; exact add_le_add_left ht_bd _
          _ = 2 / (lam * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
          _ = (2 / lam) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      calc ∑ k ∈ Finset.Ico K M, |t k - a k|
        _ ≤ ∑ k ∈ Finset.Ico K M, (2 / lam) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
        _ = (2 / lam) * ∑ k ∈ Finset.Ico K M, 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / lam) * (1 / (K : ℝ)) := by gcongr; exact sum_one_div_sq_Ico_le hK
        _ = 2 / (lam * (K : ℝ)) := by ring
    calc |∑ k ∈ Finset.range M, (t k - a k)|
      _ = |∑ k ∈ Finset.range K, (t k - a k) + ∑ k ∈ Finset.Ico K M, (t k - a k)| := by
        rw [hsplit]
      _ ≤ |∑ k ∈ Finset.range K, (t k - a k)| + |∑ k ∈ Finset.Ico K M, (t k - a k)| :=
        abs_add_le _ _
      _ ≤ ∑ k ∈ Finset.range K, |t k - a k| + ∑ k ∈ Finset.Ico K M, |t k - a k| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ lam * (K : ℝ) ^ 2 + 2 / (lam * (K : ℝ)) + 2 * Real.exp (-lam * (N : ℝ)) / lam := by
        linarith
  have htend : Filter.Tendsto (fun M => |∑ k ∈ Finset.range M, (t k - a k)|)
      Filter.atTop (nhds |Real.log (Geometry.fermionPartFn N lam) - fermionConstA / lam|) :=
    hdiff.tendsto_sum_nat.abs
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨K, hfin⟩)

lemma fermionConstA_le_one : fermionConstA ≤ 1 := by
  have hpair : ∀ m : ℕ,
      ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    intro m
    induction m with
    | zero => norm_num [Finset.sum_range_succ]
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hnonpos :
          (-1 : ℝ) ^ (2 * m + 1) / ((2 * m + 1 + 1 : ℕ) : ℝ) ^ 2 +
          (-1 : ℝ) ^ (2 * m + 2) / ((2 * m + 2 + 1 : ℕ) : ℝ) ^ 2 ≤ 0 := by
        have ho : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; simp
        have he : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
          rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; simp
        rw [ho, he]
        have hlt : ((2 * m + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * m + 2 + 1 : ℕ) : ℝ) ^ 2 := by
          gcongr; norm_cast
        have h0 : (0 : ℝ) < ((2 * m + 1 + 1 : ℕ) : ℝ) ^ 2 := by positivity
        rw [neg_div, add_comm, ← sub_eq_add_neg, sub_nonpos]
        exact one_div_le_one_div_of_le h0 hlt
      linarith
  have htend : Filter.Tendsto
      (fun m : ℕ => ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds fermionConstA) :=
    summable_fermionConstA.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m + 1 by omega) Filter.tendsto_id)
  exact le_of_tendsto htend (Filter.Eventually.of_forall hpair)

private lemma fermionStateCount_pos {H : ℝ} (hH : 0 ≤ H) : 0 < fermionStateCount H := by
  have hmem : ∅ ∈ (Finset.range (Nat.floor H + 1)).powerset.filter
      (fun I => Geometry.fermionEnergy I ≤ H) := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    unfold Geometry.fermionEnergy; simp [hH]
  rw [fermionStateCount_eq_card_range hH le_rfl]
  exact Finset.card_pos.mpr ⟨∅, hmem⟩

private lemma fermion_partition_upper_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      Real.logb 2 (fermionStateCount H) ≤ (fermionConstC + ε) * Real.sqrt H := by
  have hA0 := fermionConstA_pos
  have hA1 := fermionConstA_le_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B : ℝ := max 4 (18 / (ε * Real.log 2) + 1)
  refine ⟨B ^ 4, ?_, fun H hH => ?_⟩
  · have hB4 : 4 ≤ B := le_max_left _ _
    have hB2 : 16 ≤ B ^ 2 := by nlinarith
    have hB4' : 256 ≤ B ^ 4 := by nlinarith
    linarith
  · have hB4 : 4 ≤ B := le_max_left _ _
    have hH16 : 256 ≤ H := by
      have hB2 : 16 ≤ B ^ 2 := by nlinarith
      have hB4' : 256 ≤ B ^ 4 := by nlinarith
      linarith
    have hH0 : 0 < H := by linarith
    have hsqrtH_ge : B ^ 2 ≤ Real.sqrt H := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B ^ 2)]
      apply Real.sqrt_le_sqrt
      linarith [show (B ^ 2) ^ 2 = B ^ 4 by ring]
    have hqqH_ge : B ≤ Real.sqrt (Real.sqrt H) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B)]
      exact Real.sqrt_le_sqrt hsqrtH_ge
    let lam : ℝ := Real.sqrt (fermionConstA / H)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hA0 hH0)
    have hlam_le : lam ≤ 1 / Real.sqrt H := by
      dsimp [lam]
      rw [Real.sqrt_div hA0.le, div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hH0)]
      simpa using Real.sqrt_le_sqrt hA1
    have hlam_ge : Real.sqrt (3 / 4) / Real.sqrt H ≤ lam := by
      dsimp [lam]
      rw [Real.sqrt_div hA0.le, div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hH0)]
      exact Real.sqrt_le_sqrt three_fourths_le_fermionConstA
    let N : ℕ := Nat.floor H + 1
    have hN1 : 1 ≤ N := Nat.succ_pos _
    have hHN : H ≤ (N : ℝ) := by
      dsimp [N]; push_cast; exact (Nat.lt_floor_add_one H).le
    let K : ℕ := Nat.floor (Real.sqrt (Real.sqrt H))
    have hK_ge2 : 4 ≤ K := by
      apply Nat.le_floor
      norm_num at hB4 ⊢
      linarith
    have hK1 : 1 ≤ K := by omega
    have hK_le : (K : ℝ) ≤ Real.sqrt (Real.sqrt H) := Nat.floor_le (Real.sqrt_nonneg _)
    have hK_ge_half : Real.sqrt (Real.sqrt H) / 2 ≤ (K : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt (Real.sqrt H))
      have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
      linarith
    have hK2_le : (K : ℝ) ^ 2 ≤ Real.sqrt H := by
      calc (K : ℝ) ^ 2 ≤ (Real.sqrt (Real.sqrt H)) ^ 2 := by gcongr
        _ = Real.sqrt H := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hlamK : lam * (K : ℝ) ≤ 1 := by
      have hK_le_sq : (K : ℝ) ≤ Real.sqrt H := by
        calc (K : ℝ) ≤ (K : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
              nlinarith
          _ ≤ Real.sqrt H := hK2_le
      calc lam * (K : ℝ) ≤ (1 / Real.sqrt H) * Real.sqrt H := by gcongr
        _ = 1 := one_div_mul_cancel (Real.sqrt_pos.mpr hH0).ne'
    have hub := (Geometry.fermion_partition_upper_bound N H lam hlam_pos).2.1
    have hcount_eq : (fermionStateCount H : ℝ) ≤
        Real.exp (lam * H) * Geometry.fermionPartFn N lam := by
      rw [← fermionStateCount_eq_card_range hH0.le le_rfl] at hub
      exact hub
    have hcount_pos : 0 < (fermionStateCount H : ℝ) := by
      exact_mod_cast fermionStateCount_pos hH0.le
    have hZpos : 0 < Geometry.fermionPartFn N lam := by
      unfold Geometry.fermionPartFn
      exact Finset.prod_pos fun _ _ => by positivity
    have hlog_bd : Real.log (fermionStateCount H : ℝ) ≤
        lam * H + Real.log (Geometry.fermionPartFn N lam) := by
      have := Real.log_le_log hcount_pos hcount_eq
      rw [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at this
      exact this
    have happrox := log_fermionPartFn_approx hN1 hK1 hlam_pos hlamK
    have hlogZ_le : Real.log (Geometry.fermionPartFn N lam) ≤
        fermionConstA / lam +
          (lam * (K : ℝ) ^ 2 + 2 / (lam * (K : ℝ)) + 2 * Real.exp (-lam * (N : ℝ)) / lam) :=
      (abs_le.mp happrox).2 |> fun h => by linarith
    have hmain_eq : lam * H + fermionConstA / lam = 2 * Real.sqrt fermionConstA * Real.sqrt H := by
      have hlam_sq : lam ^ 2 = fermionConstA / H := Real.sq_sqrt (div_pos hA0 hH0).le
      have h1 : lam * H = Real.sqrt fermionConstA * Real.sqrt H := by
        calc lam * H
          _ = (Real.sqrt fermionConstA / Real.sqrt H) * (Real.sqrt H * Real.sqrt H) := by
              dsimp [lam]; rw [Real.sqrt_div hA0.le, Real.mul_self_sqrt hH0.le]
          _ = Real.sqrt fermionConstA * Real.sqrt H := by field_simp
      have h2 : fermionConstA / lam = Real.sqrt fermionConstA * Real.sqrt H := by
        calc fermionConstA / lam
          _ = (Real.sqrt fermionConstA * Real.sqrt fermionConstA) /
                (Real.sqrt fermionConstA / Real.sqrt H) := by
              dsimp [lam]; rw [Real.mul_self_sqrt hA0.le, Real.sqrt_div hA0.le]
          _ = Real.sqrt fermionConstA * Real.sqrt H := by field_simp
      linarith
    have herr1 : lam * (K : ℝ) ^ 2 ≤ 1 := by
      calc lam * (K : ℝ) ^ 2 ≤ (1 / Real.sqrt H) * Real.sqrt H := by gcongr
        _ = 1 := one_div_mul_cancel (Real.sqrt_pos.mpr hH0).ne'
    have herr2 : 2 / (lam * (K : ℝ)) ≤ 8 * Real.sqrt (Real.sqrt H) := by
      have hsq34 : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        apply Real.sqrt_le_sqrt; norm_num
      have hlam_lo : 1 / (2 * Real.sqrt H) ≤ lam := by
        calc 1 / (2 * Real.sqrt H) = (1 / 2) / Real.sqrt H := by ring
          _ ≤ Real.sqrt (3 / 4) / Real.sqrt H := by gcongr
          _ ≤ lam := hlam_ge
      have hmul_lo : Real.sqrt (Real.sqrt H) / (4 * Real.sqrt H) ≤ lam * (K : ℝ) := by
        have := mul_le_mul hlam_lo hK_ge_half (by positivity) hlam_pos.le
        calc Real.sqrt (Real.sqrt H) / (4 * Real.sqrt H)
            = 1 / (2 * Real.sqrt H) * (Real.sqrt (Real.sqrt H) / 2) := by ring
          _ ≤ lam * (K : ℝ) := this
      have hdiv_hi : 2 / (lam * (K : ℝ)) ≤ 8 * Real.sqrt H / Real.sqrt (Real.sqrt H) := by
        rw [div_le_div_iff₀ (mul_pos hlam_pos (by positivity))
          (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hH0))]
        have : (8 * Real.sqrt H) * (lam * (K : ℝ)) ≥
            (8 * Real.sqrt H) * (Real.sqrt (Real.sqrt H) / (4 * Real.sqrt H)) := by gcongr
        have hcalc : (8 * Real.sqrt H) * (Real.sqrt (Real.sqrt H) / (4 * Real.sqrt H)) =
            2 * Real.sqrt (Real.sqrt H) := by
          field_simp; ring
        linarith
      have hrt : Real.sqrt H / Real.sqrt (Real.sqrt H) = Real.sqrt (Real.sqrt H) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hH0)).ne']
        exact (Real.mul_self_sqrt (Real.sqrt_nonneg H)).symm
      rw [mul_div_assoc, hrt] at hdiv_hi
      exact hdiv_hi
    have herr3 : 2 * Real.exp (-lam * (N : ℝ)) / lam ≤ 8 := by
      have ht0 : 0 ≤ lam * (N : ℝ) := by positivity
      have hexp_t : (lam * (N : ℝ)) ^ 2 / 2 ≤ Real.exp (lam * (N : ℝ)) := by
        have h := Real.sum_le_exp_of_nonneg ht0 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at h
        norm_num at h
        linarith
      have ht_lo : (1 / 2 : ℝ) * Real.sqrt H ≤ lam * (N : ℝ) := by
        have hsq34 : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          apply Real.sqrt_le_sqrt; norm_num
        calc (1 / 2 : ℝ) * Real.sqrt H ≤ Real.sqrt (3 / 4) * Real.sqrt H := by gcongr
          _ = (Real.sqrt (3 / 4) / Real.sqrt H) * H := by
                rw [div_mul_eq_mul_div, mul_div_assoc]
                congr 1
                rw [eq_div_iff (Real.sqrt_pos.mpr hH0).ne']
                exact Real.mul_self_sqrt hH0.le
          _ ≤ lam * (N : ℝ) := mul_le_mul hlam_ge hHN hH0.le hlam_pos.le
      have hexp_neg : Real.exp (-lam * (N : ℝ)) ≤ 8 / H := by
        rw [show -lam * (N : ℝ) = -(lam * (N : ℝ)) by ring, Real.exp_neg]
        have hsq_lo : H / 8 ≤ (lam * (N : ℝ)) ^ 2 / 2 := by
          have : (1 / 4 : ℝ) * H ≤ (lam * (N : ℝ)) ^ 2 := by
            calc (1 / 4 : ℝ) * H = ((1 / 2 : ℝ) * Real.sqrt H) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hH0.le]; ring
              _ ≤ (lam * (N : ℝ)) ^ 2 := by gcongr
          linarith
        exact (inv_anti₀ (by positivity) (le_trans hsq_lo hexp_t)).trans_eq (by ring)
      have hlam_lo : 1 / (2 * Real.sqrt H) ≤ lam := by
        have hsq34 : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          apply Real.sqrt_le_sqrt; norm_num
        calc 1 / (2 * Real.sqrt H) = (1 / 2) / Real.sqrt H := by ring
          _ ≤ Real.sqrt (3 / 4) / Real.sqrt H := by gcongr
          _ ≤ lam := hlam_ge
      calc 2 * Real.exp (-lam * (N : ℝ)) / lam
        _ ≤ 2 * (8 / H) / (1 / (2 * Real.sqrt H)) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hlam_lo
        _ = 32 * Real.sqrt H / H := by field_simp; ring
        _ = 32 / Real.sqrt H := by
              have hsqH : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH0.le
              calc 32 * Real.sqrt H / H
                  = 32 * Real.sqrt H / (Real.sqrt H * Real.sqrt H) := by rw [hsqH]
                _ = 32 / Real.sqrt H := by
                      have hrtpos : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH0).ne'
                      field_simp
        _ ≤ 8 := by
              have hrt16 : (4 : ℝ) ≤ Real.sqrt H := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
                apply Real.sqrt_le_sqrt; linarith
              rw [div_le_iff₀ (Real.sqrt_pos.mpr hH0)]
              linarith
    have herr_sum :
        lam * (K : ℝ) ^ 2 + 2 / (lam * (K : ℝ)) + 2 * Real.exp (-lam * (N : ℝ)) / lam ≤
          (ε * Real.log 2) * Real.sqrt H := by
      have hB_eps : 18 / (ε * Real.log 2) ≤ B := (le_trans (by linarith) (le_max_right 4 _))
      have h18 : 18 ≤ B * (ε * Real.log 2) := (div_le_iff₀ (by positivity)).mp hB_eps
      have h9_qq : 9 ≤ 9 * Real.sqrt (Real.sqrt H) := by
        have : (1 : ℝ) ≤ Real.sqrt (Real.sqrt H) := by linarith
        linarith
      have h17 : 17 * Real.sqrt (Real.sqrt H) ≤ (ε * Real.log 2) * Real.sqrt H := by
        calc 17 * Real.sqrt (Real.sqrt H) ≤ 18 * Real.sqrt (Real.sqrt H) := by linarith
          _ ≤ (B * (ε * Real.log 2)) * Real.sqrt (Real.sqrt H) := by gcongr
          _ = (ε * Real.log 2) * (B * Real.sqrt (Real.sqrt H)) := by ring
          _ ≤ (ε * Real.log 2) * (Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt H)) := by
                gcongr
          _ = (ε * Real.log 2) * Real.sqrt H := by
                rw [Real.mul_self_sqrt (Real.sqrt_nonneg H)]
      linarith
    have hlog_final : Real.log (fermionStateCount H : ℝ) ≤
        (2 * Real.sqrt fermionConstA + ε * Real.log 2) * Real.sqrt H := by
      linarith
    rw [Real.logb, div_le_iff₀ hlog2]
    calc Real.log (fermionStateCount H : ℝ)
      _ ≤ (2 * Real.sqrt fermionConstA + ε * Real.log 2) * Real.sqrt H := hlog_final
      _ = ((fermionConstC + ε) * Real.sqrt H) * Real.log 2 := by
            unfold fermionConstC; field_simp

private lemma fermionPartFn_two_site_marginal (N i j : ℕ) (hi : i ∈ Finset.range N)
    (hj : j ∈ Finset.range N) (hij : i ≠ j) (lam : ℝ) :
    (∑ I ∈ (Finset.range N).powerset.filter (fun I => i ∈ I ∧ j ∈ I),
        Real.exp (-lam * Geometry.fermionEnergy I)) / Geometry.fermionPartFn N lam =
      (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹ *
        (1 + Real.exp (lam * ((j : ℝ) + 1 / 2)))⁻¹ := by
  have hZpos : 0 < Geometry.fermionPartFn N lam := by
    unfold Geometry.fermionPartFn
    exact Finset.prod_pos fun _ _ => by positivity
  have hterm : ∀ I : Finset ℕ, ∏ m ∈ I, Real.exp (-lam * ((m : ℝ) + 1 / 2)) =
      Real.exp (-lam * Geometry.fermionEnergy I) := by
    intro I; rw [Geometry.fermionEnergy, Finset.mul_sum, Real.exp_sum]
  rw [div_eq_iff hZpos.ne']
  have hp : ∏ m ∈ Finset.range N,
      (Real.exp (-lam * ((m : ℝ) + 1 / 2)) + (if m = i ∨ m = j then (0 : ℝ) else 1)) =
      ∑ t ∈ (Finset.range N).powerset,
        (∏ m ∈ t, Real.exp (-lam * ((m : ℝ) + 1 / 2))) *
          ∏ m ∈ Finset.range N \ t, (if m = i ∨ m = j then (0 : ℝ) else 1) :=
    Finset.prod_add _ _ _
  have hR : ∑ t ∈ (Finset.range N).powerset,
        (∏ m ∈ t, Real.exp (-lam * ((m : ℝ) + 1 / 2))) *
          ∏ m ∈ Finset.range N \ t, (if m = i ∨ m = j then (0 : ℝ) else 1) =
      ∑ I ∈ (Finset.range N).powerset.filter (fun I => i ∈ I ∧ j ∈ I),
        Real.exp (-lam * Geometry.fermionEnergy I) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hterm]
    split_ifs with hij_t
    · rw [Finset.prod_eq_one, mul_one]
      intro m hm
      rw [if_neg]
      rintro (rfl | rfl)
      · exact (Finset.mem_sdiff.mp hm).2 hij_t.1
      · exact (Finset.mem_sdiff.mp hm).2 hij_t.2
    · apply mul_eq_zero_of_right
      by_cases hi_t : i ∈ t
      · have hj_t : j ∉ t := fun h => hij_t ⟨hi_t, h⟩
        exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hj, hj_t⟩) (by simp)
      · exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hi, hi_t⟩) (by simp)
  have hj_er : j ∈ (Finset.range N).erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hL : ∏ m ∈ Finset.range N,
      (Real.exp (-lam * ((m : ℝ) + 1 / 2)) + (if m = i ∨ m = j then (0 : ℝ) else 1)) =
      Real.exp (-lam * ((i : ℝ) + 1 / 2)) * Real.exp (-lam * ((j : ℝ) + 1 / 2)) *
        ∏ m ∈ ((Finset.range N).erase i).erase j,
          (1 + Real.exp (-lam * ((m : ℝ) + 1 / 2))) := by
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj_er, ← mul_assoc]
    congr 1
    · congr 1
      · simp
      · simp [hij.symm]
    · refine Finset.prod_congr rfl fun m hm => ?_
      have hm1 : m ≠ j := Finset.ne_of_mem_erase hm
      have hm2 : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
      rw [if_neg (by tauto), add_comm]
  have hZ' : Geometry.fermionPartFn N lam =
      (1 + Real.exp (-lam * ((i : ℝ) + 1 / 2))) *
      (1 + Real.exp (-lam * ((j : ℝ) + 1 / 2))) *
      ∏ m ∈ ((Finset.range N).erase i).erase j,
        (1 + Real.exp (-lam * ((m : ℝ) + 1 / 2))) := by
    unfold Geometry.fermionPartFn
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj_er, ← mul_assoc]
  rw [← hR, ← hp, hL, hZ']
  have he : ∀ k : ℕ, Real.exp (-lam * ((k : ℝ) + 1 / 2)) =
      (Real.exp (lam * ((k : ℝ) + 1 / 2)))⁻¹ := fun k => by rw [neg_mul, Real.exp_neg]
  have hinv : ∀ k : ℕ, (1 + Real.exp (lam * ((k : ℝ) + 1 / 2)))⁻¹ *
      (1 + Real.exp (-lam * ((k : ℝ) + 1 / 2))) = Real.exp (-lam * ((k : ℝ) + 1 / 2)) := by
    intro k
    rw [he k]
    have hpos : 0 < Real.exp (lam * ((k : ℝ) + 1 / 2)) := Real.exp_pos _
    have hmul : (1 + Real.exp (lam * ((k : ℝ) + 1 / 2))) *
        (Real.exp (lam * ((k : ℝ) + 1 / 2)))⁻¹ =
        1 + (Real.exp (lam * ((k : ℝ) + 1 / 2)))⁻¹ := by
      rw [add_mul, one_mul, mul_inv_cancel₀ hpos.ne', add_comm]
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  set P := ∏ m ∈ ((Finset.range N).erase i).erase j,
    (1 + Real.exp (-lam * ((m : ℝ) + 1 / 2)))
  calc Real.exp (-lam * ((i : ℝ) + 1 / 2)) * Real.exp (-lam * ((j : ℝ) + 1 / 2)) * P
    _ = ((1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹ *
          (1 + Real.exp (-lam * ((i : ℝ) + 1 / 2)))) *
        ((1 + Real.exp (lam * ((j : ℝ) + 1 / 2)))⁻¹ *
          (1 + Real.exp (-lam * ((j : ℝ) + 1 / 2)))) * P := by
        rw [hinv i, hinv j]
    _ = (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹ *
        (1 + Real.exp (lam * ((j : ℝ) + 1 / 2)))⁻¹ *
        ((1 + Real.exp (-lam * ((i : ℝ) + 1 / 2))) *
          (1 + Real.exp (-lam * ((j : ℝ) + 1 / 2))) * P) := by ring

private lemma fermionEnergy_mean_variance (N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let Z := Geometry.fermionPartFn N lam
    let w : Finset ℕ → ℝ := fun I => Real.exp (-lam * Geometry.fermionEnergy I) / Z
    let p : ℕ → ℝ := fun i => (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹
    let μ : ℝ := ∑ I ∈ (Finset.range N).powerset, w I * Geometry.fermionEnergy I
    (∑ I ∈ (Finset.range N).powerset, w I = 1) ∧
    (μ = ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) * p i) ∧
    (∑ I ∈ (Finset.range N).powerset, w I * (Geometry.fermionEnergy I - μ) ^ 2 =
      ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i)) := by
  intro Z w p μ
  have hZpos : 0 < Z := by
    unfold Z Geometry.fermionPartFn
    exact Finset.prod_pos fun _ _ => by positivity
  have hpart := Geometry.fermion_partition_upper_bound N 0 lam hlam
  have hsum_w : ∑ I ∈ (Finset.range N).powerset, w I = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, ← hpart.1, div_self hZpos.ne']
  have hmarg1 : ∀ i ∈ Finset.range N,
      ∑ I ∈ (Finset.range N).powerset, w I * (if i ∈ I then (1 : ℝ) else 0) = p i := by
    intro i hi
    have h1 : ∀ I ∈ (Finset.range N).powerset,
        w I * (if i ∈ I then (1 : ℝ) else 0) = if i ∈ I then w I else 0 := by
      intro I _; split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    dsimp [w, Z]
    rw [← Finset.sum_div]
    exact hpart.2.2 i hi
  have hmarg2 : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
      ∑ I ∈ (Finset.range N).powerset,
        w I * (if i ∈ I then (1 : ℝ) else 0) * (if j ∈ I then (1 : ℝ) else 0) = p i * p j := by
    intro i hi j hj hij
    have h1 : ∀ I ∈ (Finset.range N).powerset,
        w I * (if i ∈ I then (1 : ℝ) else 0) * (if j ∈ I then (1 : ℝ) else 0) =
          if i ∈ I ∧ j ∈ I then w I else 0 := by
      intro I _
      by_cases h1 : i ∈ I <;> by_cases h2 : j ∈ I <;> simp [h1, h2]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    dsimp [w, Z]
    rw [← Finset.sum_div]
    exact fermionPartFn_two_site_marginal N i j hi hj hij lam
  have hE_eq : ∀ I ∈ (Finset.range N).powerset,
      Geometry.fermionEnergy I =
        ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) * (if i ∈ I then (1 : ℝ) else 0) := by
    intro I hI
    have hsub := Finset.mem_powerset.mp hI
    unfold Geometry.fermionEnergy
    have hite : ∀ i ∈ Finset.range N,
        ((i : ℝ) + 1 / 2) * (if i ∈ I then (1 : ℝ) else 0) =
          if i ∈ I then ((i : ℝ) + 1 / 2) else 0 := by
      intro i _; split_ifs <;> ring
    have hfilt : (Finset.range N).filter (fun i => i ∈ I) = I := by
      ext i
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun hi => Finset.mem_filter.mpr ⟨hsub hi, hi⟩⟩
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, hfilt]
  have hμ : μ = ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) * p i := by
    calc μ = ∑ I ∈ (Finset.range N).powerset, w I *
          ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) * (if i ∈ I then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun I hI => by rw [hE_eq I hI]
      _ = ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) *
          ∑ I ∈ (Finset.range N).powerset, w I * (if i ∈ I then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun I _ => by ring
      _ = ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) * p i :=
        Finset.sum_congr rfl fun i hi => by rw [hmarg1 i hi]
  have hE2 : ∑ I ∈ (Finset.range N).powerset, w I * Geometry.fermionEnergy I ^ 2 =
      (∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i)) + μ ^ 2 := by
    have hsq_I : ∀ I ∈ (Finset.range N).powerset,
        w I * Geometry.fermionEnergy I ^ 2 =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            ((i : ℝ) + 1 / 2) * ((j : ℝ) + 1 / 2) *
              (w I * (if i ∈ I then (1 : ℝ) else 0) * (if j ∈ I then (1 : ℝ) else 0)) := by
      intro I hI
      rw [sq, hE_eq I hI, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hsq_I, Finset.sum_comm]
    have hswap2 : (∑ i ∈ Finset.range N, ∑ I ∈ (Finset.range N).powerset,
          ∑ j ∈ Finset.range N, ((i : ℝ) + 1 / 2) * ((j : ℝ) + 1 / 2) *
            (w I * (if i ∈ I then (1 : ℝ) else 0) * (if j ∈ I then (1 : ℝ) else 0))) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ((i : ℝ) + 1 / 2) * ((j : ℝ) + 1 / 2) *
            ∑ I ∈ (Finset.range N).powerset,
              w I * (if i ∈ I then (1 : ℝ) else 0) * (if j ∈ I then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hswap2]
    have hterm_ij : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
        ((i : ℝ) + 1 / 2) * ((j : ℝ) + 1 / 2) *
          (∑ I ∈ (Finset.range N).powerset,
            w I * (if i ∈ I then (1 : ℝ) else 0) * (if j ∈ I then (1 : ℝ) else 0)) =
        ((i : ℝ) + 1 / 2) * ((j : ℝ) + 1 / 2) * (p i * p j) +
          if i = j then ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i) else 0 := by
      intro i hi j hj
      by_cases hij : i = j
      · subst hij
        have hdiag : ∑ I ∈ (Finset.range N).powerset,
              w I * (if i ∈ I then (1 : ℝ) else 0) * (if i ∈ I then (1 : ℝ) else 0) = p i := by
          have h1 : ∀ I ∈ (Finset.range N).powerset,
              w I * (if i ∈ I then (1 : ℝ) else 0) * (if i ∈ I then (1 : ℝ) else 0) =
                w I * (if i ∈ I then (1 : ℝ) else 0) := by
            intro I _; split_ifs <;> ring
          rw [Finset.sum_congr rfl h1, hmarg1 i hi]
        rw [hdiag, if_pos rfl]
        ring
      · rw [hmarg2 i hi j hj hij, if_neg hij, add_zero]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm_ij i hi j hj]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
    have hdiag_sum : (∑ i ∈ Finset.range N,
          if i ∈ Finset.range N then ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i) else 0) =
        ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i) :=
      Finset.sum_congr rfl fun i hi => if_pos hi
    have hμ_sq : μ ^ 2 =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ((i : ℝ) + 1 / 2) * ((j : ℝ) + 1 / 2) * (p i * p j) := by
      rw [sq, hμ, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdiag_sum, hμ_sq, add_comm]
  have hvar : ∑ I ∈ (Finset.range N).powerset, w I * (Geometry.fermionEnergy I - μ) ^ 2 =
      ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i) := by
    have hexp : ∀ I ∈ (Finset.range N).powerset,
        w I * (Geometry.fermionEnergy I - μ) ^ 2 =
          w I * Geometry.fermionEnergy I ^ 2 - 2 * μ * (w I * Geometry.fermionEnergy I) +
            μ ^ 2 * w I := fun I _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_w, mul_one]
    change ∑ I ∈ (Finset.range N).powerset, w I * Geometry.fermionEnergy I ^ 2 - 2 * μ * μ +
      μ ^ 2 = _
    rw [hE2]
    ring
  exact ⟨hsum_w, hμ, hvar⟩

private lemma fermionEnergy_variance_bound (N : ℕ) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) :
    let p : ℕ → ℝ := fun i => (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))⁻¹
    ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i) ≤ 6400 / lam ^ 3 := by
  intro p
  have hp_bd : ∀ i : ℕ, 0 ≤ p i ∧ p i ≤ 1 ∧ p i ≤ Real.exp (-lam * ((i : ℝ) + 1 / 2)) := by
    intro i
    have hexp := Real.exp_pos (lam * ((i : ℝ) + 1 / 2))
    refine ⟨by dsimp [p]; positivity, ?_, ?_⟩
    · dsimp [p]; rw [inv_le_one_iff₀]; right; linarith
    · dsimp [p]
      rw [show -lam * ((i : ℝ) + 1 / 2) = -(lam * ((i : ℝ) + 1 / 2)) by ring, Real.exp_neg]
      exact inv_anti₀ hexp (by linarith)
  have hterm_le : ∀ i : ℕ,
      ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i) ≤
        ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) := by
    intro i
    obtain ⟨hp0, hp1, hpe⟩ := hp_bd i
    have h1p : 0 ≤ 1 - p i := sub_nonneg.mpr hp1
    calc ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i)
      _ ≤ ((i : ℝ) + 1 / 2) ^ 2 * p i * 1 := by
            gcongr; exact sub_le_self _ hp0
      _ ≤ ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) := by
            rw [mul_one]; gcongr
  let K : ℕ := Nat.floor (1 / lam) + 1
  have hK1 : 1 ≤ K := Nat.succ_pos _
  have hlamK : 1 ≤ lam * (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / lam)
    have h1 : 1 / lam < (K : ℝ) := by dsimp [K]; push_cast; exact hlt
    exact (div_le_iff₀ hlam0).mp h1.le |>.trans_eq (mul_comm _ _)
  have hK_le : (K : ℝ) ≤ 2 / lam := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ 1 / lam)
    have h1lam : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
    dsimp [K]; push_cast
    linarith [show 1 / lam + 1 / lam = 2 / lam by ring]
  let M : ℕ := N / K + 1
  have hNMK : N ≤ M * K := by
    have := Nat.lt_mul_div_succ N hK1
    dsimp [M]; nlinarith
  have hsub_sum : ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i) ≤
      ∑ m ∈ Finset.range M, ∑ i ∈ Finset.Ico (m * K) ((m + 1) * K),
        ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) := by
    have h1 : ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i) ≤
        ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) :=
      Finset.sum_le_sum fun i _ => hterm_le i
    have h2 : ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) ≤
        ∑ i ∈ Finset.range (M * K),
          ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNMK) fun _ _ _ => by positivity
    have hpart_ico : ∀ m : ℕ,
        ∑ i ∈ Finset.range (m * K), ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) =
          ∑ j ∈ Finset.range m, ∑ i ∈ Finset.Ico (j * K) ((j + 1) * K),
            ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.add_mul, one_mul, ← Nat.Ico_zero_eq_range,
          ← Nat.Ico_zero_eq_range]
        exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
    linarith [hpart_ico M]
  have hblk_le : ∀ m : ℕ,
      ∑ i ∈ Finset.Ico (m * K) ((m + 1) * K),
        ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) ≤
      (K : ℝ) ^ 3 * (400 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    have hterm_blk : ∀ i ∈ Finset.Ico (m * K) ((m + 1) * K),
        ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2)) ≤
          ((m + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ) ^ 2 * Real.exp (-(m : ℝ)) := by
      intro i hi
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hi
      have hi_le : (i : ℝ) + 1 / 2 ≤ ((m + 1 : ℕ) : ℝ) * (K : ℝ) := by
        have hlt : (i : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) * (K : ℝ) := by
          exact_mod_cast hm2
        linarith
      have hexp_le : Real.exp (-lam * ((i : ℝ) + 1 / 2)) ≤ Real.exp (-(m : ℝ)) := by
        rw [Real.exp_le_exp]
        have hmK : (m : ℝ) * (K : ℝ) ≤ (i : ℝ) := by exact_mod_cast hm1
        have h1 : (m : ℝ) ≤ lam * ((i : ℝ) + 1 / 2) := by
          calc (m : ℝ) = (m : ℝ) * 1 := by ring
            _ ≤ (m : ℝ) * (lam * (K : ℝ)) := by gcongr
            _ = lam * ((m : ℝ) * (K : ℝ)) := by ring
            _ ≤ lam * ((i : ℝ) + 1 / 2) := by gcongr; linarith
        linarith
      have hi0 : 0 ≤ (i : ℝ) + 1 / 2 := by positivity
      calc ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2))
        _ ≤ (((m + 1 : ℕ) : ℝ) * (K : ℝ)) ^ 2 * Real.exp (-(m : ℝ)) := by gcongr
        _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ) ^ 2 * Real.exp (-(m : ℝ)) := by ring
    have hexp_m : ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(m : ℝ)) ≤
        400 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      cases m with
      | zero => norm_num
      | succ m =>
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hpow4 : ((m + 1 : ℕ) : ℝ) ^ 4 / 24 ≤ Real.exp ((m + 1 : ℕ) : ℝ) := by
          have h5 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) 5
          have hs := Finset.single_le_sum
            (f := fun i : ℕ => ((m + 1 : ℕ) : ℝ) ^ i / (Nat.factorial i : ℝ))
            (fun _ _ => by positivity) (by decide : 4 ∈ Finset.range 5)
          norm_num [Nat.factorial] at hs
          push_cast at h5 ⊢
          linarith only [hs, h5]
        have hm2 : ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have h4 : ((m + 1 + 1 : ℕ) : ℝ) ^ 4 ≤ 400 * Real.exp ((m + 1 : ℕ) : ℝ) := by
          calc ((m + 1 + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ 4 := by gcongr
            _ = 16 * ((m + 1 : ℕ) : ℝ) ^ 4 := by ring
            _ = 384 * (((m + 1 : ℕ) : ℝ) ^ 4 / 24) := by ring
            _ ≤ 384 * Real.exp ((m + 1 : ℕ) : ℝ) := by gcongr
            _ ≤ 400 * Real.exp ((m + 1 : ℕ) : ℝ) := by linarith [Real.exp_pos ((m + 1 : ℕ) : ℝ)]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        nlinarith [show ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 =
          ((m + 1 + 1 : ℕ) : ℝ) ^ 4 by ring]
    calc ∑ i ∈ Finset.Ico (m * K) ((m + 1) * K),
          ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-lam * ((i : ℝ) + 1 / 2))
      _ ≤ ∑ _i ∈ Finset.Ico (m * K) ((m + 1) * K),
          ((m + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ) ^ 2 * Real.exp (-(m : ℝ)) :=
        Finset.sum_le_sum hterm_blk
      _ = (K : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ) ^ 2 * Real.exp (-(m : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Ico,
          show (m + 1) * K - m * K = K from Nat.sub_eq_of_eq_add (by ring), nsmul_eq_mul]
      _ = (K : ℝ) ^ 3 * (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(m : ℝ))) := by ring
      _ ≤ (K : ℝ) ^ 3 * (400 / ((m + 1 : ℕ) : ℝ) ^ 2) := by gcongr
  calc ∑ i ∈ Finset.range N, ((i : ℝ) + 1 / 2) ^ 2 * p i * (1 - p i)
    _ ≤ ∑ m ∈ Finset.range M, (K : ℝ) ^ 3 * (400 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      hsub_sum.trans (Finset.sum_le_sum fun m _ => hblk_le m)
    _ = ∑ m ∈ Finset.range M, ((K : ℝ) ^ 3 * 400) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = (K : ℝ) ^ 3 * 400 * ∑ m ∈ Finset.range M, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2 / lam) ^ 3 * 400 * 2 := by
      gcongr; exact sum_one_div_sq_range_le M
    _ = 6400 / lam ^ 3 := by ring

private lemma fermionEnergy_mean_bound (N : ℕ) {lam lam' : ℝ} (hlam : 0 < lam)
    (hlam' : 0 < lam') :
    let Z := Geometry.fermionPartFn N lam
    let w : Finset ℕ → ℝ := fun I => Real.exp (-lam * Geometry.fermionEnergy I) / Z
    let μ : ℝ := ∑ I ∈ (Finset.range N).powerset, w I * Geometry.fermionEnergy I
    (lam - lam') * μ ≤ Real.log (Geometry.fermionPartFn N lam') - Real.log Z := by
  intro Z w μ
  have hZpos : 0 < Z := by
    unfold Z Geometry.fermionPartFn
    exact Finset.prod_pos fun _ _ => by positivity
  have hZ'pos : 0 < Geometry.fermionPartFn N lam' := by
    unfold Geometry.fermionPartFn
    exact Finset.prod_pos fun _ _ => by positivity
  have hZeq := (Geometry.fermion_partition_upper_bound N 0 lam hlam).1
  have hZ'eq := (Geometry.fermion_partition_upper_bound N 0 lam' hlam').1
  have hsum_w : ∑ I ∈ (Finset.range N).powerset, w I = 1 := by
    dsimp [w]; rw [← Finset.sum_div, ← hZeq, div_self hZpos.ne']
  have hjensen : 1 ≤
      Real.exp (-(lam - lam') * μ) * (Geometry.fermionPartFn N lam' / Z) := by
    have hpt : ∀ I ∈ (Finset.range N).powerset,
        w I * (1 + (lam - lam') * (Geometry.fermionEnergy I - μ)) ≤
          Real.exp (-(lam - lam') * μ) *
            (Real.exp (-lam' * Geometry.fermionEnergy I) / Z) := by
      intro I _
      have hw0 : 0 ≤ w I := by dsimp [w]; positivity
      have hle := Real.add_one_le_exp ((lam - lam') * (Geometry.fermionEnergy I - μ))
      have hmul := mul_le_mul_of_nonneg_left hle hw0
      have hexp : w I * Real.exp ((lam - lam') * (Geometry.fermionEnergy I - μ)) =
          Real.exp (-(lam - lam') * μ) *
            (Real.exp (-lam' * Geometry.fermionEnergy I) / Z) := by
        dsimp [w]
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm _ Z⁻¹, ← Real.exp_add]
        calc Real.exp (-lam * Geometry.fermionEnergy I +
                (lam - lam') * (Geometry.fermionEnergy I - μ)) * Z⁻¹
          _ = Real.exp (-(lam - lam') * μ + -lam' * Geometry.fermionEnergy I) * Z⁻¹ := by
                congr 2; ring
          _ = Real.exp (-(lam - lam') * μ) *
                (Real.exp (-lam' * Geometry.fermionEnergy I) * Z⁻¹) := by
                rw [Real.exp_add, mul_assoc]
      nlinarith
    have hsum_lhs : ∑ I ∈ (Finset.range N).powerset,
        w I * (1 + (lam - lam') * (Geometry.fermionEnergy I - μ)) = 1 := by
      have h1 : ∀ I ∈ (Finset.range N).powerset,
          w I * (1 + (lam - lam') * (Geometry.fermionEnergy I - μ)) =
            w I + (lam - lam') * (w I * Geometry.fermionEnergy I) -
              (lam - lam') * μ * w I := fun I _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum_w]
      dsimp [μ]; ring
    have hsum_rhs : ∑ I ∈ (Finset.range N).powerset,
        Real.exp (-(lam - lam') * μ) * (Real.exp (-lam' * Geometry.fermionEnergy I) / Z) =
        Real.exp (-(lam - lam') * μ) * (Geometry.fermionPartFn N lam' / Z) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, ← hZ'eq]
    calc 1 = ∑ I ∈ (Finset.range N).powerset,
          w I * (1 + (lam - lam') * (Geometry.fermionEnergy I - μ)) := hsum_lhs.symm
      _ ≤ ∑ I ∈ (Finset.range N).powerset,
          Real.exp (-(lam - lam') * μ) * (Real.exp (-lam' * Geometry.fermionEnergy I) / Z) :=
        Finset.sum_le_sum hpt
      _ = Real.exp (-(lam - lam') * μ) * (Geometry.fermionPartFn N lam' / Z) := hsum_rhs
  have hexp_le : Real.exp ((lam - lam') * μ) ≤ Geometry.fermionPartFn N lam' / Z := by
    have h1 := mul_le_mul_of_nonneg_left hjensen (Real.exp_pos ((lam - lam') * μ)).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add,
      show (lam - lam') * μ + -(lam - lam') * μ = 0 by ring, Real.exp_zero, one_mul] at h1
    exact h1
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_div hZ'pos.ne' hZpos.ne'] at hlog
  exact hlog

private lemma fermion_logZ_err_aux {H : ℝ} {N K : ℕ} {l : ℝ}
    (hH0 : 0 < H) (hN1 : 1 ≤ N) (hK1 : 1 ≤ K)
    (hHN : H ≤ (N : ℝ)) (hqqH : 16 ≤ Real.sqrt (Real.sqrt H)) (hrtH : 256 ≤ Real.sqrt H)
    (hK_ge_eighth : Real.sqrt (Real.sqrt H) / 8 ≤ (K : ℝ))
    (hK2_le : (K : ℝ) ^ 2 ≤ Real.sqrt H / 16)
    (hl_lo : 1 / (4 * Real.sqrt H) ≤ l) (hl_hi : l ≤ 3 / Real.sqrt H)
    (hlK : l * (K : ℝ) ≤ 1) :
    |Real.log (Geometry.fermionPartFn N l) - fermionConstA / l| ≤
      65 * Real.sqrt (Real.sqrt H) := by
  have hl_pos : 0 < l := lt_of_lt_of_le (by positivity) hl_lo
  have h1 := log_fermionPartFn_approx hN1 hK1 hl_pos hlK
  have ht1 : l * (K : ℝ) ^ 2 ≤ 1 := by
    calc l * (K : ℝ) ^ 2 ≤ (3 / Real.sqrt H) * (Real.sqrt H / 16) := by gcongr
      _ = 3 / 16 := by field_simp
      _ ≤ 1 := by norm_num
  have ht2 : 2 / (l * (K : ℝ)) ≤ 64 * Real.sqrt (Real.sqrt H) := by
    have hmul_lo : Real.sqrt (Real.sqrt H) / (32 * Real.sqrt H) ≤ l * (K : ℝ) := by
      calc Real.sqrt (Real.sqrt H) / (32 * Real.sqrt H)
        _ = (1 / (4 * Real.sqrt H)) * (Real.sqrt (Real.sqrt H) / 8) := by ring
        _ ≤ l * (K : ℝ) := mul_le_mul hl_lo hK_ge_eighth (by positivity) hl_pos.le
    rw [div_le_iff₀ (mul_pos hl_pos (by positivity))]
    have hrt : Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt H) = Real.sqrt H :=
      Real.mul_self_sqrt (Real.sqrt_nonneg H)
    calc 2 = 64 * Real.sqrt (Real.sqrt H) * (Real.sqrt (Real.sqrt H) / (32 * Real.sqrt H)) := by
          field_simp; linarith
      _ ≤ 64 * Real.sqrt (Real.sqrt H) * (l * (K : ℝ)) := by gcongr
  have ht3 : 2 * Real.exp (-l * (N : ℝ)) / l ≤ 8 := by
    have ht0 : 0 ≤ l * (N : ℝ) := by positivity
    have hexp_t : (l * (N : ℝ)) ^ 2 / 2 ≤ Real.exp (l * (N : ℝ)) := by
      have h := Real.sum_le_exp_of_nonneg ht0 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at h
      norm_num at h
      linarith
    have hln : Real.sqrt H / 4 ≤ l * (N : ℝ) := by
      have hrt : Real.sqrt H / 4 = (1 / (4 * Real.sqrt H)) * H := by
        rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
        nlinarith [Real.mul_self_sqrt hH0.le]
      rw [hrt]
      exact mul_le_mul hl_lo hHN hH0.le hl_pos.le
    have hexp_neg : Real.exp (-l * (N : ℝ)) ≤ 32 / H := by
      rw [show -l * (N : ℝ) = -(l * (N : ℝ)) by ring, Real.exp_neg]
      have hsq : H / 32 ≤ (l * (N : ℝ)) ^ 2 / 2 := by
        have : H / 16 ≤ (l * (N : ℝ)) ^ 2 := by
          calc H / 16 = (Real.sqrt H / 4) ^ 2 := by rw [div_pow, Real.sq_sqrt hH0.le]; norm_num
            _ ≤ (l * (N : ℝ)) ^ 2 := by gcongr
        linarith
      exact (inv_anti₀ (by positivity) (le_trans hsq hexp_t)).trans_eq (by ring)
    calc 2 * Real.exp (-l * (N : ℝ)) / l
      _ ≤ 2 * (32 / H) / (1 / (4 * Real.sqrt H)) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hl_lo
      _ = 256 * Real.sqrt H / H := by field_simp; ring
      _ = 256 * Real.sqrt H / (Real.sqrt H * Real.sqrt H) := by
            rw [Real.mul_self_sqrt hH0.le]
      _ = 256 / Real.sqrt H := by
            have hrt0 : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH0).ne'
            field_simp
      _ ≤ 1 := (div_le_one (by positivity)).mpr hrtH
      _ ≤ 8 := by norm_num
  linarith

private lemma fermion_partition_lower_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      (fermionConstC - ε) * Real.sqrt H ≤ Real.logb 2 (fermionStateCount H) := by
  have hA0 := fermionConstA_pos
  have hA1 := fermionConstA_le_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ,
      δ = min (1 / 8) (ε * Real.log 2 / (18 * Real.sqrt fermionConstA + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_eq]; exact lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 8 := by rw [hδ_eq]; exact min_le_left _ _
  have hδ_right : δ ≤ ε * Real.log 2 / (18 * Real.sqrt fermionConstA + 1) := by
    rw [hδ_eq]; exact min_le_right _ _
  have h1m3 : 5 / 8 ≤ 1 - 3 * δ := by linarith
  have h1m6 : 1 / 4 ≤ 1 - 6 * δ := by linarith
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ,
      B = max 16 (102400 / δ ^ 2 + 132 / (ε * Real.log 2) + 1) := ⟨_, rfl⟩
  have hB16 : 16 ≤ B := by rw [hB_eq]; exact le_max_left _ _
  have hB_err : 260 / δ ^ 2 ≤ B := by
    rw [hB_eq]
    have h1 : 260 / δ ^ 2 ≤ 102400 / δ ^ 2 := by gcongr; norm_num
    have hsum : 102400 / δ ^ 2 ≤ 102400 / δ ^ 2 + 132 / (ε * Real.log 2) + 1 := by
      linarith only [show (0 : ℝ) ≤ 132 / (ε * Real.log 2) + 1 by positivity]
    exact h1.trans (hsum.trans (le_max_right _ _))
  have hB_var : 102400 / δ ^ 2 ≤ B := by
    rw [hB_eq]
    exact (by linarith [show 0 ≤ 132 / (ε * Real.log 2) + 1 by positivity] :
      102400 / δ ^ 2 ≤ 102400 / δ ^ 2 + 132 / (ε * Real.log 2) + 1).trans (le_max_right _ _)
  have hB_eps : 132 / (ε * Real.log 2) ≤ B := by
    rw [hB_eq]
    exact (by linarith [show 0 ≤ 102400 / δ ^ 2 by positivity] :
      132 / (ε * Real.log 2) ≤ 102400 / δ ^ 2 + 132 / (ε * Real.log 2) + 1).trans
      (le_max_right _ _)
  refine ⟨B ^ 4, ?_, fun H hH => ?_⟩
  · calc (1 : ℝ) ≤ 16 ^ 4 := by norm_num
      _ ≤ B ^ 4 := by gcongr
  · have hH0 : 0 < H := by
      have : (1 : ℝ) ≤ B ^ 4 := by
        calc (1 : ℝ) ≤ 16 ^ 4 := by norm_num
          _ ≤ B ^ 4 := by gcongr
      linarith
    have hsqrtH_ge : B ^ 2 ≤ Real.sqrt H := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B ^ 2)]
      apply Real.sqrt_le_sqrt
      linarith [show (B ^ 2) ^ 2 = B ^ 4 by ring]
    have hqqH_ge : B ≤ Real.sqrt (Real.sqrt H) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B)]
      exact Real.sqrt_le_sqrt hsqrtH_ge
    have hrtH_256 : 256 ≤ Real.sqrt H := by nlinarith
    obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = Nat.floor H + 1 := ⟨_, rfl⟩
    have hN1 : 1 ≤ N := by rw [hN_eq]; exact Nat.succ_pos _
    have hHN : H ≤ (N : ℝ) := by rw [hN_eq]; push_cast; exact (Nat.lt_floor_add_one H).le
    obtain ⟨lam, hlam_eq⟩ : ∃ lam : ℝ,
        lam = Real.sqrt (fermionConstA / ((1 - 3 * δ) * H)) := ⟨_, rfl⟩
    obtain ⟨lam', hlam'_eq⟩ : ∃ lam' : ℝ, lam' = (1 - δ) * lam := ⟨_, rfl⟩
    obtain ⟨lam'', hlam''_eq⟩ : ∃ lam'' : ℝ, lam'' = (1 + δ) * lam := ⟨_, rfl⟩
    have hlam_pos : 0 < lam := by
      rw [hlam_eq]; exact Real.sqrt_pos.mpr (div_pos hA0 (mul_pos (by linarith) hH0))
    have hlam'_pos : 0 < lam' := by rw [hlam'_eq]; exact mul_pos (by linarith) hlam_pos
    have hlam''_pos : 0 < lam'' := by rw [hlam''_eq]; exact mul_pos (by linarith) hlam_pos
    have hlam_sq : lam ^ 2 = fermionConstA / ((1 - 3 * δ) * H) := by
      rw [hlam_eq]; exact Real.sq_sqrt (div_pos hA0 (mul_pos (by linarith) hH0)).le
    have hA_div_lam2 : fermionConstA / lam ^ 2 = (1 - 3 * δ) * H := by
      rw [hlam_sq, div_div_eq_mul_div, mul_comm fermionConstA,
        mul_div_cancel_right₀ _ hA0.ne']
    have hlam_le_sq : lam ≤ 2 / Real.sqrt H := by
      have h1 : fermionConstA / ((1 - 3 * δ) * H) ≤ 4 / H := by
        rw [div_le_div_iff₀ (mul_pos (by linarith) hH0) hH0]
        nlinarith [hA1, h1m3]
      calc lam ≤ Real.sqrt (4 / H) := by rw [hlam_eq]; exact Real.sqrt_le_sqrt h1
        _ = 2 / Real.sqrt H := by
              rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
    have hlam_ge_sq : Real.sqrt (3 / 4) / Real.sqrt H ≤ lam := by
      have h1 : (3 / 4) / H ≤ fermionConstA / ((1 - 3 * δ) * H) := by
        rw [div_le_div_iff₀ hH0 (mul_pos (by linarith only [hδ_le]) hH0)]
        have h34 := three_fourths_le_fermionConstA
        have h1m : 1 - 3 * δ ≤ 1 := by linarith only [hδ0]
        nlinarith only [hH0, h34, h1m]
      calc Real.sqrt (3 / 4) / Real.sqrt H = Real.sqrt ((3 / 4) / H) :=
            (Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3 / 4) H).symm
        _ ≤ lam := by rw [hlam_eq]; exact Real.sqrt_le_sqrt h1
    have hlam_ge_half : 1 / (2 * Real.sqrt H) ≤ lam := by
      have hsq34 : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        apply Real.sqrt_le_sqrt; norm_num
      calc 1 / (2 * Real.sqrt H) = (1 / 2) / Real.sqrt H := by ring
        _ ≤ Real.sqrt (3 / 4) / Real.sqrt H := by gcongr
        _ ≤ lam := hlam_ge_sq
    have hlam_le_one : lam'' ≤ 1 := by
      calc lam'' = (1 + δ) * lam := hlam''_eq
        _ ≤ (9 / 8) * (2 / Real.sqrt H) := by gcongr; linarith only [hδ_le]
        _ ≤ (9 / 8) * (2 / 256) := by gcongr
        _ ≤ 1 := by norm_num
    obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = Nat.floor (Real.sqrt (Real.sqrt H) / 4) := ⟨_, rfl⟩
    have hK_ge : 4 ≤ K := by
      rw [hK_eq]; apply Nat.le_floor
      norm_num at hB16 ⊢
      linarith only [hB16, hqqH_ge]
    have hK1 : 1 ≤ K := by omega
    have hK_le : (K : ℝ) ≤ Real.sqrt (Real.sqrt H) / 4 := by
      rw [hK_eq]; exact Nat.floor_le (by positivity)
    have hK_ge_eighth : Real.sqrt (Real.sqrt H) / 8 ≤ (K : ℝ) := by
      have h1 : Real.sqrt (Real.sqrt H) / 4 < (K : ℝ) + 1 := by
        rw [hK_eq]; exact Nat.lt_floor_add_one (Real.sqrt (Real.sqrt H) / 4)
      have h16_qq : 16 ≤ Real.sqrt (Real.sqrt H) := hB16.trans hqqH_ge
      linarith only [h1, h16_qq]
    have hK2_le : (K : ℝ) ^ 2 ≤ Real.sqrt H / 16 := by
      calc (K : ℝ) ^ 2 ≤ (Real.sqrt (Real.sqrt H) / 4) ^ 2 := by gcongr
        _ = Real.sqrt H / 16 := by rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg H)]; norm_num
    have hlam''K : lam'' * (K : ℝ) ≤ 1 := by
      have hK_rt : (K : ℝ) ≤ Real.sqrt H / 4 := by
        have h16_qq : 16 ≤ Real.sqrt (Real.sqrt H) := hB16.trans hqqH_ge
        have hle : Real.sqrt (Real.sqrt H) ≤ Real.sqrt H := by
          calc Real.sqrt (Real.sqrt H) = Real.sqrt (Real.sqrt H) * 1 := by ring
            _ ≤ Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt H) := by
                gcongr; linarith only [h16_qq]
            _ = Real.sqrt H := Real.mul_self_sqrt (Real.sqrt_nonneg H)
        linarith only [hK_le, hle]
      calc lam'' * (K : ℝ) ≤ ((9 / 8) * (2 / Real.sqrt H)) * (Real.sqrt H / 4) := by
            rw [hlam''_eq]; gcongr; linarith only [hδ_le]
        _ = 9 / 16 := by field_simp; ring
        _ ≤ 1 := by norm_num
    have hlamK : lam * (K : ℝ) ≤ 1 := by
      calc lam * (K : ℝ) ≤ lam'' * (K : ℝ) := by
            gcongr; rw [hlam''_eq]; nlinarith only [hδ0, hlam_pos]
        _ ≤ 1 := hlam''K
    have hlam'K : lam' * (K : ℝ) ≤ 1 := by
      calc lam' * (K : ℝ) ≤ lam * (K : ℝ) := by
            gcongr; rw [hlam'_eq]; nlinarith only [hδ0, hlam_pos]
        _ ≤ 1 := hlamK
    have herr_bd : ∀ l : ℝ, lam' ≤ l → l ≤ lam'' →
        |Real.log (Geometry.fermionPartFn N l) - fermionConstA / l| ≤
          65 * Real.sqrt (Real.sqrt H) := by
      intro l hl1 hl2
      have hl_lo : 1 / (4 * Real.sqrt H) ≤ l := by
        calc 1 / (4 * Real.sqrt H) = (1 / 2) * (1 / (2 * Real.sqrt H)) := by ring
          _ ≤ (1 - δ) * lam :=
            mul_le_mul (by linarith only [hδ_le]) hlam_ge_half (by positivity)
              (by linarith only [hδ_le])
          _ ≤ l := by rw [← hlam'_eq]; exact hl1
      have hl_hi : l ≤ 3 / Real.sqrt H := by
        calc l ≤ lam'' := hl2
          _ = (1 + δ) * lam := hlam''_eq
          _ ≤ (9 / 8) * (2 / Real.sqrt H) := by gcongr; linarith only [hδ_le]
          _ = (9 / 4) / Real.sqrt H := by ring
          _ ≤ 3 / Real.sqrt H := by gcongr; norm_num
      have hlK : l * (K : ℝ) ≤ 1 := by
        calc l * (K : ℝ) ≤ lam'' * (K : ℝ) := by gcongr
          _ ≤ 1 := hlam''K
      exact fermion_logZ_err_aux hH0 hN1 hK1 hHN (hB16.trans hqqH_ge) hrtH_256
        hK_ge_eighth hK2_le hl_lo hl_hi hlK
    have hlogZ_err : |Real.log (Geometry.fermionPartFn N lam) - fermionConstA / lam| ≤
        65 * Real.sqrt (Real.sqrt H) :=
      herr_bd lam (by rw [hlam'_eq]; nlinarith only [hδ0, hlam_pos])
        (by rw [hlam''_eq]; nlinarith only [hδ0, hlam_pos])
    have hlogZ'_err : |Real.log (Geometry.fermionPartFn N lam') - fermionConstA / lam'| ≤
        65 * Real.sqrt (Real.sqrt H) :=
      herr_bd lam' le_rfl (by rw [hlam'_eq, hlam''_eq]; nlinarith only [hδ0, hlam_pos])
    have hlogZ''_err : |Real.log (Geometry.fermionPartFn N lam'') - fermionConstA / lam''| ≤
        65 * Real.sqrt (Real.sqrt H) :=
      herr_bd lam'' (by rw [hlam'_eq, hlam''_eq]; nlinarith only [hδ0, hlam_pos]) le_rfl
    let Z := Geometry.fermionPartFn N lam
    let w : Finset ℕ → ℝ := fun I => Real.exp (-lam * Geometry.fermionEnergy I) / Z
    let μ : ℝ := ∑ I ∈ (Finset.range N).powerset, w I * Geometry.fermionEnergy I
    let σsq : ℝ := ∑ I ∈ (Finset.range N).powerset, w I * (Geometry.fermionEnergy I - μ) ^ 2
    have hZpos : 0 < Z := by
      unfold Z Geometry.fermionPartFn
      exact Finset.prod_pos fun _ _ => by positivity
    have hZ'pos : 0 < Geometry.fermionPartFn N lam' := by
      unfold Geometry.fermionPartFn
      exact Finset.prod_pos fun _ _ => by positivity
    have hZ''pos : 0 < Geometry.fermionPartFn N lam'' := by
      unfold Geometry.fermionPartFn
      exact Finset.prod_pos fun _ _ => by positivity
    have hmv := fermionEnergy_mean_variance N hlam_pos
    have hsum_w : ∑ I ∈ (Finset.range N).powerset, w I = 1 := hmv.1
    have hσsq_le : σsq ≤ 6400 / lam ^ 3 := by
      have hlam_le1 : lam ≤ 1 := by
        rw [hlam''_eq] at hlam_le_one
        nlinarith only [hlam_pos, hδ0, hlam_le_one]
      have hvar_eq : σsq = _ := hmv.2.2
      exact hvar_eq.le.trans (fermionEnergy_variance_bound N hlam_pos hlam_le1)
    have h1_lam_le : 1 / lam ≤ 2 * Real.sqrt H := by
      calc 1 / lam ≤ 1 / (1 / (2 * Real.sqrt H)) :=
            one_div_le_one_div_of_le (by positivity) hlam_ge_half
        _ = 2 * Real.sqrt H := by rw [one_div_div, div_one]
    have h1_lam_pos : 0 < 1 / lam := by positivity
    have hB_err' : 260 / δ ^ 2 ≤ B := hB_err
    have hB_var' : 102400 / δ ^ 2 ≤ B := hB_var
    have hB_eps' : 132 / (ε * Real.log 2) ≤ B := hB_eps
    have htail_err : 130 * Real.sqrt (Real.sqrt H) / (δ * lam) ≤ δ * H := by
      have hqq_pos : 0 < Real.sqrt (Real.sqrt H) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hH0)
      have h1 : 130 * Real.sqrt (Real.sqrt H) / (δ * lam) ≤
          260 * Real.sqrt (Real.sqrt H) * Real.sqrt H / δ := by
        calc 130 * Real.sqrt (Real.sqrt H) / (δ * lam)
          _ = 130 * Real.sqrt (Real.sqrt H) / δ * (1 / lam) := by ring
          _ ≤ 130 * Real.sqrt (Real.sqrt H) / δ * (2 * Real.sqrt H) := by gcongr
          _ = 260 * Real.sqrt (Real.sqrt H) * Real.sqrt H / δ := by ring
      have h2 : 260 / δ ^ 2 ≤ Real.sqrt (Real.sqrt H) := hB_err'.trans hqqH_ge
      have h3 : 260 ≤ δ ^ 2 * Real.sqrt (Real.sqrt H) := by
        rwa [div_le_iff₀ (sq_pos_of_pos hδ0), mul_comm] at h2
      have h4 : 260 * Real.sqrt (Real.sqrt H) * Real.sqrt H ≤
          δ ^ 2 * (Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt H)) * Real.sqrt H := by
        calc 260 * Real.sqrt (Real.sqrt H) * Real.sqrt H
            ≤ (δ ^ 2 * Real.sqrt (Real.sqrt H)) * Real.sqrt (Real.sqrt H) * Real.sqrt H := by
                gcongr
          _ = δ ^ 2 * (Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt H)) * Real.sqrt H := by
                ring
      rw [Real.mul_self_sqrt (Real.sqrt_nonneg H)] at h4
      have h5 : 260 * Real.sqrt (Real.sqrt H) * Real.sqrt H ≤ δ ^ 2 * H := by
        rwa [mul_assoc (δ ^ 2), Real.mul_self_sqrt hH0.le] at h4
      have h6 : 260 * Real.sqrt (Real.sqrt H) * Real.sqrt H / δ ≤ δ * H := by
        rw [div_le_iff₀ hδ0]
        linarith only [h5, show δ * H * δ = δ ^ 2 * H by ring]
      exact h1.trans h6
    have hlogZ_abs := abs_le.mp hlogZ_err
    have hlogZ'_abs := abs_le.mp hlogZ'_err
    have hlogZ''_abs := abs_le.mp hlogZ''_err
    have hμ_upper : μ ≤ (1 - δ) * H := by
      have hm := fermionEnergy_mean_bound N hlam_pos hlam'_pos
      have hm1 : (lam - lam') * μ = δ * lam * μ := by rw [hlam'_eq]; ring
      have h1m : 1 - δ ≠ 0 := by linarith only [hδ_le]
      have hdiff : fermionConstA / lam' - fermionConstA / lam =
          δ / (1 - δ) * (fermionConstA / lam) := by
        rw [hlam'_eq]; field_simp; ring
      have hbound1 : δ * lam * μ ≤
          δ / (1 - δ) * (fermionConstA / lam) + 130 * Real.sqrt (Real.sqrt H) := by
        linarith only [hm, hm1, hdiff, hlogZ'_abs.2, hlogZ_abs.1]
      have hdiv : μ ≤
          (1 / (1 - δ)) * (fermionConstA / lam ^ 2) +
            130 * Real.sqrt (Real.sqrt H) / (δ * lam) := by
        have hpos : 0 < δ * lam := mul_pos hδ0 hlam_pos
        refine le_of_mul_le_mul_left ?_ hpos
        calc δ * lam * μ ≤ δ / (1 - δ) * (fermionConstA / lam) +
              130 * Real.sqrt (Real.sqrt H) := hbound1
          _ = δ * lam * ((1 / (1 - δ)) * (fermionConstA / lam ^ 2) +
              130 * Real.sqrt (Real.sqrt H) / (δ * lam)) := by
              field_simp
      have hcoef : (1 - 3 * δ) / (1 - δ) ≤ 1 - 2 * δ := by
        rw [div_le_iff₀ (by linarith only [hδ_le])]
        nlinarith only [sq_nonneg δ]
      have hmain : (1 / (1 - δ)) * (fermionConstA / lam ^ 2) ≤ (1 - 2 * δ) * H := by
        rw [hA_div_lam2]
        calc (1 / (1 - δ)) * ((1 - 3 * δ) * H) = ((1 - 3 * δ) / (1 - δ)) * H := by ring
          _ ≤ (1 - 2 * δ) * H := by gcongr
      linarith only [hdiv, hmain, htail_err]
    have hμ_lower : (1 - 5 * δ) * H ≤ μ := by
      have hm := fermionEnergy_mean_bound N hlam_pos hlam''_pos
      have hm1 : (lam - lam'') * μ = -(δ * lam * μ) := by rw [hlam''_eq]; ring
      have h1p : 1 + δ ≠ 0 := by linarith only [hδ0]
      have hdiff : fermionConstA / lam - fermionConstA / lam'' =
          δ / (1 + δ) * (fermionConstA / lam) := by
        rw [hlam''_eq]; field_simp; ring
      have hbound1 : δ / (1 + δ) * (fermionConstA / lam) - 130 * Real.sqrt (Real.sqrt H) ≤
          δ * lam * μ := by
        linarith only [hm, hm1, hdiff, hlogZ_abs.1, hlogZ''_abs.2]
      have hdiv : (1 / (1 + δ)) * (fermionConstA / lam ^ 2) -
          130 * Real.sqrt (Real.sqrt H) / (δ * lam) ≤ μ := by
        have hpos : 0 < δ * lam := mul_pos hδ0 hlam_pos
        refine le_of_mul_le_mul_left ?_ hpos
        calc δ * lam * ((1 / (1 + δ)) * (fermionConstA / lam ^ 2) -
              130 * Real.sqrt (Real.sqrt H) / (δ * lam))
          _ = δ / (1 + δ) * (fermionConstA / lam) - 130 * Real.sqrt (Real.sqrt H) := by
              field_simp
          _ ≤ δ * lam * μ := hbound1
      have hcoef : 1 - 4 * δ ≤ (1 - 3 * δ) / (1 + δ) := by
        rw [le_div_iff₀ (by linarith only [hδ0])]
        nlinarith only [sq_nonneg δ]
      have hmain : (1 - 4 * δ) * H ≤ (1 / (1 + δ)) * (fermionConstA / lam ^ 2) := by
        rw [hA_div_lam2]
        calc (1 - 4 * δ) * H ≤ ((1 - 3 * δ) / (1 + δ)) * H := by gcongr
          _ = (1 / (1 + δ)) * ((1 - 3 * δ) * H) := by ring
      linarith only [hdiv, hmain, htail_err]
    classical
    let S := (Finset.range N).powerset
    let good := S.filter (fun I => |Geometry.fermionEnergy I - μ| ≤ δ * H)
    let bad := S.filter (fun I => ¬ |Geometry.fermionEnergy I - μ| ≤ δ * H)
    have hgood_bad : (∑ I ∈ good, w I) + (∑ I ∈ bad, w I) = 1 := by
      rw [← hsum_w]
      exact Finset.sum_filter_add_sum_filter_not S _ w
    have hbad_le : ∑ I ∈ bad, w I ≤ 1 / 2 := by
      have hpt : ∀ I ∈ bad, w I * (δ * H) ^ 2 ≤ w I * (Geometry.fermionEnergy I - μ) ^ 2 := by
        intro I hI
        have hw0 : 0 ≤ w I := by dsimp [w]; positivity
        have hgt : δ * H < |Geometry.fermionEnergy I - μ| :=
          not_le.mp (Finset.mem_filter.mp hI).2
        have hsq : (δ * H) ^ 2 ≤ (Geometry.fermionEnergy I - μ) ^ 2 := by
          rw [← sq_abs (Geometry.fermionEnergy I - μ)]
          exact pow_le_pow_left₀ (by positivity) hgt.le 2
        exact mul_le_mul_of_nonneg_left hsq hw0
      have hsum_bad : (∑ I ∈ bad, w I) * (δ * H) ^ 2 ≤ σsq := by
        rw [Finset.sum_mul]
        calc ∑ I ∈ bad, w I * (δ * H) ^ 2
          _ ≤ ∑ I ∈ bad, w I * (Geometry.fermionEnergy I - μ) ^ 2 := Finset.sum_le_sum hpt
          _ ≤ ∑ I ∈ S, w I * (Geometry.fermionEnergy I - μ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I _ _ => by
                dsimp [w]; positivity
          _ = σsq := rfl
      have hvar_bd : σsq ≤ 51200 * (Real.sqrt H) ^ 3 := by
        calc σsq ≤ 6400 * (1 / lam) ^ 3 := by
              linarith only [hσsq_le, show 6400 / lam ^ 3 = 6400 * (1 / lam) ^ 3 by ring]
          _ ≤ 6400 * (2 * Real.sqrt H) ^ 3 := by gcongr
          _ = 51200 * (Real.sqrt H) ^ 3 := by ring
      have hrt_sq : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH0.le
      have hδH_pos : 0 < (δ * H) ^ 2 := by positivity
      have hsqrtH_ge_var : 102400 / δ ^ 2 ≤ Real.sqrt H := by
        have h1 : B ≤ B ^ 2 := by nlinarith only [hB16]
        exact (hB_var'.trans h1).trans hsqrtH_ge
      refine le_of_mul_le_mul_right ?_ hδH_pos
      calc (∑ I ∈ bad, w I) * (δ * H) ^ 2 ≤ σsq := hsum_bad
        _ ≤ 51200 * (Real.sqrt H) ^ 3 := hvar_bd
        _ = 51200 * Real.sqrt H * H := by
            rw [show (Real.sqrt H) ^ 3 = Real.sqrt H * (Real.sqrt H) ^ 2 by ring, hrt_sq]; ring
        _ ≤ (1 / 2) * (δ ^ 2 * Real.sqrt H) * Real.sqrt H * H := by
            have h2 : 102400 ≤ δ ^ 2 * Real.sqrt H := by
              rwa [div_le_iff₀ (sq_pos_of_pos hδ0), mul_comm] at hsqrtH_ge_var
            have h3 : 51200 ≤ (1 / 2) * (δ ^ 2 * Real.sqrt H) := by linarith only [h2]
            gcongr
        _ = (1 / 2) * (δ * H) ^ 2 := by
            have : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH0.le
            calc (1 / 2) * (δ ^ 2 * Real.sqrt H) * Real.sqrt H * H
              _ = (1 / 2) * δ ^ 2 * (Real.sqrt H * Real.sqrt H) * H := by ring
              _ = (1 / 2) * (δ * H) ^ 2 := by rw [this]; ring
    have hgood_ge : 1 / 2 ≤ ∑ I ∈ good, w I := by linarith only [hgood_bad, hbad_le]
    have hgood_ub : ∑ I ∈ good, w I ≤
        (fermionStateCount H : ℝ) * (Real.exp (-lam * ((1 - 6 * δ) * H)) / Z) := by
      have hterm : ∀ I ∈ good, w I ≤ Real.exp (-lam * ((1 - 6 * δ) * H)) / Z := by
        intro I hI
        have habs := abs_le.mp (Finset.mem_filter.mp hI).2
        have hE_ge : (1 - 6 * δ) * H ≤ Geometry.fermionEnergy I := by
          linarith only [hμ_lower, habs.1]
        dsimp [w]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZpos.le
        nlinarith only [hE_ge, hlam_pos]
      have hsub : good ⊆ S.filter (fun I => Geometry.fermionEnergy I ≤ H) := by
        intro I hI
        rw [Finset.mem_filter] at hI ⊢
        have habs := abs_le.mp hI.2
        exact ⟨hI.1, by linarith only [hμ_upper, habs.2]⟩
      calc ∑ I ∈ good, w I
        _ ≤ ∑ _I ∈ good, (Real.exp (-lam * ((1 - 6 * δ) * H)) / Z) := Finset.sum_le_sum hterm
        _ = (good.card : ℝ) * (Real.exp (-lam * ((1 - 6 * δ) * H)) / Z) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((S.filter (fun I => Geometry.fermionEnergy I ≤ H)).card : ℝ) *
              (Real.exp (-lam * ((1 - 6 * δ) * H)) / Z) := by
            gcongr
        _ = (fermionStateCount H : ℝ) * (Real.exp (-lam * ((1 - 6 * δ) * H)) / Z) := by
            dsimp [S]; rw [hN_eq, fermionStateCount_eq_card_range hH0.le le_rfl]
    have hD_pos : 0 < (fermionStateCount H : ℝ) := by
      exact_mod_cast fermionStateCount_pos hH0.le
    have hD_exp : Real.exp (Real.log Z + lam * ((1 - 6 * δ) * H) - Real.log 2) ≤
        (fermionStateCount H : ℝ) := by
      have h1 : (1 / 2 : ℝ) * Z * Real.exp (lam * ((1 - 6 * δ) * H)) ≤
          (fermionStateCount H : ℝ) := by
        have h2 : (1 / 2 : ℝ) ≤
            (fermionStateCount H : ℝ) * (Real.exp (-lam * ((1 - 6 * δ) * H)) / Z) :=
          hgood_ge.trans hgood_ub
        have h3 : (1 / 2 : ℝ) * Z * Real.exp (lam * ((1 - 6 * δ) * H)) =
            (1 / 2 : ℝ) * (Z * Real.exp (lam * ((1 - 6 * δ) * H))) := by ring
        rw [h3]
        have h4 : (Real.exp (-lam * ((1 - 6 * δ) * H)) / Z) *
            (Z * Real.exp (lam * ((1 - 6 * δ) * H))) = 1 := by
          calc (Real.exp (-lam * ((1 - 6 * δ) * H)) / Z) *
                (Z * Real.exp (lam * ((1 - 6 * δ) * H)))
            _ = (Z / Z) * (Real.exp (-lam * ((1 - 6 * δ) * H)) *
                  Real.exp (lam * ((1 - 6 * δ) * H))) := by ring
            _ = 1 * 1 := by
                rw [div_self hZpos.ne', ← Real.exp_add,
                  show -lam * ((1 - 6 * δ) * H) + lam * ((1 - 6 * δ) * H) = 0 by ring,
                  Real.exp_zero]
            _ = 1 := mul_one 1
        calc (1 / 2 : ℝ) * (Z * Real.exp (lam * ((1 - 6 * δ) * H)))
          _ ≤ ((fermionStateCount H : ℝ) * (Real.exp (-lam * ((1 - 6 * δ) * H)) / Z)) *
                (Z * Real.exp (lam * ((1 - 6 * δ) * H))) := by gcongr
          _ = (fermionStateCount H : ℝ) := by rw [mul_assoc, h4, mul_one]
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hZpos, Real.exp_neg,
        Real.exp_log zero_lt_two]
      linarith only [h1]
    have hlogD_ge : Real.log Z + lam * ((1 - 6 * δ) * H) - Real.log 2 ≤
        Real.log (fermionStateCount H : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hD_exp
      rwa [Real.log_exp] at this
    have hmain_exp : (2 - 9 * δ) * Real.sqrt fermionConstA * Real.sqrt H ≤
        fermionConstA / lam + lam * ((1 - 6 * δ) * H) := by
      have hs : 0 < Real.sqrt (1 - 3 * δ) := Real.sqrt_pos.mpr (by linarith only [h1m3])
      have hs_le : Real.sqrt (1 - 3 * δ) ≤ 1 :=
        Real.sqrt_le_one.mpr (by linarith only [hδ0])
      have hlam_eq' : lam = Real.sqrt fermionConstA / (Real.sqrt (1 - 3 * δ) * Real.sqrt H) := by
        rw [hlam_eq, Real.sqrt_div hA0.le, Real.sqrt_mul (by linarith only [h1m3])]
      have hterm1 : fermionConstA / lam =
          Real.sqrt fermionConstA * Real.sqrt (1 - 3 * δ) * Real.sqrt H := by
        calc fermionConstA / lam
          _ = (Real.sqrt fermionConstA * Real.sqrt fermionConstA) /
                (Real.sqrt fermionConstA / (Real.sqrt (1 - 3 * δ) * Real.sqrt H)) := by
              rw [hlam_eq', Real.mul_self_sqrt hA0.le]
          _ = Real.sqrt fermionConstA * Real.sqrt (1 - 3 * δ) * Real.sqrt H := by field_simp
      have hterm2 : lam * ((1 - 6 * δ) * H) =
          Real.sqrt fermionConstA * ((1 - 6 * δ) / Real.sqrt (1 - 3 * δ)) * Real.sqrt H := by
        rw [hlam_eq']
        have hsq : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH0.le
        field_simp
        rw [hsq]; ring
      have hsum_coef : 2 - 9 * δ ≤
          Real.sqrt (1 - 3 * δ) + (1 - 6 * δ) / Real.sqrt (1 - 3 * δ) := by
        have h1 : Real.sqrt (1 - 3 * δ) + (1 - 6 * δ) / Real.sqrt (1 - 3 * δ) =
            (2 - 9 * δ) / Real.sqrt (1 - 3 * δ) := by
          field_simp
          rw [Real.sq_sqrt (by linarith only [h1m3])]
          ring
        rw [h1, le_div_iff₀ hs]
        have h2m9 : 0 ≤ 2 - 9 * δ := by linarith only [hδ_le]
        nlinarith only [hs_le, h2m9]
      rw [hterm1, hterm2]
      calc (2 - 9 * δ) * Real.sqrt fermionConstA * Real.sqrt H
        _ ≤ (Real.sqrt (1 - 3 * δ) + (1 - 6 * δ) / Real.sqrt (1 - 3 * δ)) *
              Real.sqrt fermionConstA * Real.sqrt H := by gcongr
        _ = Real.sqrt fermionConstA * Real.sqrt (1 - 3 * δ) * Real.sqrt H +
              Real.sqrt fermionConstA * ((1 - 6 * δ) / Real.sqrt (1 - 3 * δ)) * Real.sqrt H := by
              ring
    have hδ_eps : 9 * δ * Real.sqrt fermionConstA ≤ ε * Real.log 2 / 2 := by
      have h1 : δ ≤ ε * Real.log 2 / (18 * Real.sqrt fermionConstA + 1) := hδ_right
      have h2 : 0 < 18 * Real.sqrt fermionConstA + 1 := by positivity
      calc 9 * δ * Real.sqrt fermionConstA
        _ ≤ 9 * (ε * Real.log 2 / (18 * Real.sqrt fermionConstA + 1)) *
              Real.sqrt fermionConstA := by gcongr
        _ = ε * Real.log 2 *
              (9 * Real.sqrt fermionConstA / (18 * Real.sqrt fermionConstA + 1)) := by
              ring
        _ ≤ ε * Real.log 2 * (1 / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_iff₀ h2]
              linarith only [Real.sqrt_nonneg fermionConstA]
        _ = ε * Real.log 2 / 2 := by ring
    have herr_eps : 65 * Real.sqrt (Real.sqrt H) + Real.log 2 ≤
        (ε * Real.log 2 / 2) * Real.sqrt H := by
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
      have h1_qq : 1 ≤ Real.sqrt (Real.sqrt H) := by linarith only [hB16, hqqH_ge]
      have h66 : 65 * Real.sqrt (Real.sqrt H) + Real.log 2 ≤ 66 * Real.sqrt (Real.sqrt H) := by
        linarith only [hlog2_le, h1_qq]
      have hdiv_rt : 66 / (ε * Real.log 2 / 2) ≤ Real.sqrt (Real.sqrt H) := by
        have hcalc : 66 / (ε * Real.log 2 / 2) = 132 / (ε * Real.log 2) := by ring
        rw [hcalc]
        exact hB_eps'.trans hqqH_ge
      have hmul : 66 ≤ (ε * Real.log 2 / 2) * Real.sqrt (Real.sqrt H) := by
        rw [div_le_iff₀ (by positivity)] at hdiv_rt
        linarith only [hdiv_rt]
      have hsq_rt : Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt H) = Real.sqrt H :=
        Real.mul_self_sqrt (Real.sqrt_nonneg H)
      calc 65 * Real.sqrt (Real.sqrt H) + Real.log 2
        _ ≤ 66 * Real.sqrt (Real.sqrt H) := h66
        _ ≤ ((ε * Real.log 2 / 2) * Real.sqrt (Real.sqrt H)) * Real.sqrt (Real.sqrt H) := by
            gcongr
        _ = (ε * Real.log 2 / 2) * Real.sqrt H := by rw [mul_assoc, hsq_rt]
    have hlogD_final : (2 * Real.sqrt fermionConstA - ε * Real.log 2) * Real.sqrt H ≤
        Real.log (fermionStateCount H : ℝ) := by
      have hA_Z : fermionConstA / lam - 65 * Real.sqrt (Real.sqrt H) ≤ Real.log Z := by
        linarith only [hlogZ_abs.1]
      have h9 : 9 * δ * Real.sqrt fermionConstA * Real.sqrt H ≤
          (ε * Real.log 2 / 2) * Real.sqrt H :=
        mul_le_mul_of_nonneg_right hδ_eps (Real.sqrt_nonneg H)
      linarith only [hlogD_ge, hA_Z, hmain_exp, h9, herr_eps,
        show (2 - 9 * δ) * Real.sqrt fermionConstA * Real.sqrt H =
          2 * Real.sqrt fermionConstA * Real.sqrt H - 9 * δ * Real.sqrt fermionConstA * Real.sqrt H
          by ring,
        show (2 * Real.sqrt fermionConstA - ε * Real.log 2) * Real.sqrt H =
          2 * Real.sqrt fermionConstA * Real.sqrt H - (ε * Real.log 2 / 2) * Real.sqrt H -
            (ε * Real.log 2 / 2) * Real.sqrt H by ring]
    rw [Real.logb, le_div_iff₀ hlog2]
    calc ((fermionConstC - ε) * Real.sqrt H) * Real.log 2
      _ = (2 * Real.sqrt fermionConstA - ε * Real.log 2) * Real.sqrt H := by
            unfold fermionConstC; field_simp
      _ ≤ Real.log (fermionStateCount H : ℝ) := hlogD_final

/-- Exact free-fermion partition asymptotics `log₂ D(H) ~ c √H` (`geometry.md §3`). -/
theorem fermion_partition_asymptotics (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      (fermionConstC - ε) * Real.sqrt H ≤ Real.logb 2 (fermionStateCount H) ∧
      Real.logb 2 (fermionStateCount H) ≤ (fermionConstC + ε) * Real.sqrt H := by
  obtain ⟨H₁, hH₁1, hupp⟩ := fermion_partition_upper_asymptotic ε hε
  obtain ⟨H₂, hH₂1, hlow⟩ := fermion_partition_lower_asymptotic ε hε
  exact ⟨max H₁ H₂, le_trans hH₁1 (le_max_left _ _), fun H hH =>
    ⟨hlow H (le_trans (le_max_right _ _) hH), hupp H (le_trans (le_max_left _ _) hH)⟩⟩

private lemma nat_clog_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp
  · have hk_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two hn1
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle
      push Not at hle
      have hc : Nat.clog 2 n ≤ Nat.clog 2 n - 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
      omega
    have hreal : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by
      exact_mod_cast hlt
    have hlog := Real.logb_lt_logb (one_lt_two) (by positivity) hreal
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    linarith

private lemma nat_log_ge_logb_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 n - 1 ≤ (Nat.log 2 n : ℝ) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hreal : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog := Real.logb_lt_logb one_lt_two hn_pos hreal
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add, Nat.cast_one] at hlog
  linarith

private lemma rank_ineq_7_exists_n {t u Sp Sm H₀ L α C₁ : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hSp : 0 < Sp) (hSm : 0 < Sm)
    (_hH₀ : 0 ≤ H₀) (_hL : 0 < L) (_hα : 0 < α) (_hC₁ : 0 ≤ C₁) :
    ∃ n : ℕ, (1 : ℝ) ≤ (n : ℝ) ∧
      Real.sqrt (H₀ * fermionConstC ^ 2 / min t u ^ 2) ≤ (n : ℝ) ∧
      Real.sqrt ((H₀ + 1) * fermionConstC ^ 2 / min Sp Sm) ≤ (n : ℝ) ∧
      fermionConstC / t ≤ (n : ℝ) ∧
      4 / min t u ≤ (n : ℝ) ∧
      ((L + 17 + 32 * C₁) / (α / 2) + 1) ^ 2 ≤ (n : ℝ) := by
  have hc0 : 0 < fermionConstC := fermionConstC_pos
  have hmin_tu : 0 < min t u := lt_min ht hu
  have hmin_S : 0 < min Sp Sm := lt_min hSp hSm
  let A1 := Real.sqrt (H₀ * fermionConstC ^ 2 / min t u ^ 2) + 1
  let A2 := Real.sqrt ((H₀ + 1) * fermionConstC ^ 2 / min Sp Sm) + 1
  let A3 := fermionConstC / t + 1
  let A4 := 4 / min t u + 1
  let A5 := ((L + 17 + 32 * C₁) / (α / 2) + 1) ^ 2
  let N₀ := max 1 (max A1 (max A2 (max A3 (max A4 A5))))
  refine ⟨Nat.ceil N₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (Nat.le_ceil N₀)
  · have hA1 : A1 ≤ N₀ := le_trans (le_max_left _ _) (le_max_right (1 : ℝ) _)
    exact (by dsimp only [A1] at hA1; linarith :
      Real.sqrt (H₀ * fermionConstC ^ 2 / min t u ^ 2) ≤ N₀).trans (Nat.le_ceil N₀)
  · have hA2 : A2 ≤ N₀ := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right (1 : ℝ) _))
    exact (by dsimp only [A2] at hA2; linarith :
      Real.sqrt ((H₀ + 1) * fermionConstC ^ 2 / min Sp Sm) ≤ N₀).trans
      (Nat.le_ceil N₀)
  · have hA3 : A3 ≤ N₀ := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right (1 : ℝ) _)))
    exact (by dsimp only [A3] at hA3; linarith : fermionConstC / t ≤ N₀).trans (Nat.le_ceil N₀)
  · have hA4 : A4 ≤ N₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right (1 : ℝ) _))))
    exact (by dsimp only [A4] at hA4; linarith : 4 / min t u ≤ N₀).trans (Nat.le_ceil N₀)
  · exact (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right (1 : ℝ) _))))).trans (Nat.le_ceil N₀)

private lemma rank_ineq_7_branch_bound
    {wX' wY' r d1 d2 d3 n t u sR deltaRatio α M_d C_small L RHS : ℝ}
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hd1M : d1 ≤ M_d) (hd2M : d2 ≤ M_d) (hd3M : d3 ≤ M_d) (h1Md : 1 ≤ M_d) (hMd_pos : 0 < M_d)
    (hn_pos : 0 < n) (ht : 0 ≤ t) (hu : 0 ≤ u) (hsR : 0 ≤ sR) (hCs : 0 ≤ C_small)
    (hL0 : 0 ≤ L) (hdr : 0 ≤ deltaRatio)
    (hwX' : wX' ≤ n * t + n * t * deltaRatio + 1)
    (hwY' : wY' ≤ n * u + n * u * deltaRatio + 1)
    (hr : r ≤ n * sR + n * sR * deltaRatio + C_small)
    (hR : t * d1 + u * d2 + sR * d3 ≤ RHS)
    (hdelta : (t + u + sR) * deltaRatio ≤ α)
    (hsmall_L : 2 + C_small + L ≤ n * α) :
    wX' * d1 + wY' * d2 + r * d3 + L ≤ n * RHS + 2 * n * α * M_d := by
  have hm1 := mul_le_mul_of_nonneg_right hwX' hd1
  have hm2 := mul_le_mul_of_nonneg_right hwY' hd2
  have hm3 := mul_le_mul_of_nonneg_right hr hd3
  have hmx : t * d1 + u * d2 + sR * d3 ≤ (t + u + sR) * M_d := by
    nlinarith only [ht, hu, hsR, hd1M, hd2M, hd3M]
  have hcoef1 : (t * d1 + u * d2 + sR * d3) * deltaRatio ≤ α * M_d := by
    calc (t * d1 + u * d2 + sR * d3) * deltaRatio
      _ ≤ (t + u + sR) * M_d * deltaRatio := mul_le_mul_of_nonneg_right hmx hdr
      _ = (t + u + sR) * deltaRatio * M_d := by ring
      _ ≤ α * M_d := mul_le_mul_of_nonneg_right hdelta hMd_pos.le
  have hsmall : 1 * d1 + 1 * d2 + C_small * d3 + L ≤ n * α * M_d := by
    have hle1 : 1 * d1 + 1 * d2 + C_small * d3 + L ≤ (2 + C_small + L) * M_d := by
      nlinarith only [hd1M, hd2M, hd3M, hCs, hL0, h1Md]
    have hle2 : (2 + C_small + L) * M_d ≤ n * α * M_d :=
      mul_le_mul_of_nonneg_right hsmall_L hMd_pos.le
    linarith only [hle1, hle2]
  nlinarith only [hm1, hm2, hm3, hR, hcoef1, hsmall, hn_pos]

private lemma rank_ineq_7_wire_comb {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (heq3 : SatisfiesEq3 d) (T : SpanningTree V)
    (Xp Xm Yp Ym zp wp zm wm : V) {H E L : ℝ} (hH : 0 < H) (hE : 0 < E) (s : ℤ)
    (hL_eq : L = |treeLength d T| + 1)
    (wX wY rp rm : ℕ)
    (hwX : 2 ^ wX ≤ fermionStateCount H - 1)
    (hwY : 2 ^ wY ≤ fermionStateCount E)
    (hrp : (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H + s) ≤ 2 ^ rp)
    (hrm : (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H - s) ≤ 2 ^ rm) :
    let wX' := Nat.clog 2 (fermionStateCount H)
    let wY' := Nat.clog 2 (fermionStateCount E)
    (wX : ℝ) * d Xp Xm + (wY : ℝ) * d Yp Ym ≤
      max
        ((wX' : ℝ) * (d Xp zp + d Xm wp) + (wY' : ℝ) * (d Yp zp + d Ym wp) + (rp : ℝ) * d zp wp)
        ((wX' : ℝ) * (d Xp zm + d Xm wm) + (wY' : ℝ) * (d Ym zm + d Yp wm) + (rm : ℝ) * d zm wm) +
        L := by
  intro wX' wY'
  have himpl := fermion_two_term_matrix_factorization Xp Xm Yp Ym zp wp zm wm H E hH hE
    s wX wY rp rm hwX hwY hrp hrm
  have heq3_inst := heq3 _ 2 _ T himpl
    (max (wireDot d (fun u v =>
        (if u = Xp ∧ v = zp then wX' else 0) + (if u = Xm ∧ v = wp then wX' else 0) +
        (if u = Yp ∧ v = zp then wY' else 0) + (if u = Ym ∧ v = wp then wY' else 0) +
        (if u = zp ∧ v = wp then rp else 0)))
      (wireDot d (fun u v =>
        (if u = Xp ∧ v = zm then wX' else 0) + (if u = Xm ∧ v = wm then wX' else 0) +
        (if u = Ym ∧ v = zm then wY' else 0) + (if u = Yp ∧ v = wm then wY' else 0) +
        (if u = zm ∧ v = wm then rm else 0))))
    (fun j => by fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _])
  have hsingle : ∀ (a b : V) (c : ℕ),
      (∑ u : V, ∑ v : V, d u v * ((if u = a ∧ v = b then c else 0 : ℕ) : ℝ)) =
        (c : ℝ) * d a b := by
    intro a b c
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro v _ hvb; simp [hvb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro u _ hua
      refine Finset.sum_eq_zero fun v _ => by simp [hua]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hdotD : wireDot d (fun u v =>
      (if u = Xp ∧ v = Xm then wX else 0) + (if u = Yp ∧ v = Ym then wY else 0)) =
      (wX : ℝ) * d Xp Xm + (wY : ℝ) * d Yp Ym := by
    unfold wireDot
    dsimp only
    simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib, hsingle]
  have hdot_5 : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ : V) (c₁ c₂ c₃ c₄ c₅ : ℕ),
      wireDot d (fun u v =>
        (if u = a₁ ∧ v = b₁ then c₁ else 0) + (if u = a₂ ∧ v = b₂ then c₂ else 0) +
        (if u = a₃ ∧ v = b₃ then c₃ else 0) + (if u = a₄ ∧ v = b₄ then c₄ else 0) +
        (if u = a₅ ∧ v = b₅ then c₅ else 0)) =
      (c₁ : ℝ) * d a₁ b₁ + (c₂ : ℝ) * d a₂ b₂ + (c₃ : ℝ) * d a₃ b₃ +
        (c₄ : ℝ) * d a₄ b₄ + (c₅ : ℝ) * d a₅ b₅ := by
    intro a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ c₁ c₂ c₃ c₄ c₅
    unfold wireDot
    dsimp only
    simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib, hsingle]
  have hdotS0 := hdot_5 Xp zp Xm wp Yp zp Ym wp zp wp wX' wX' wY' wY' rp
  have hdotS1 := hdot_5 Xp zm Xm wm Ym zm Yp wm zm wm wX' wX' wY' wY' rm
  have heq : treeLength d T * Real.logb 2 2 ≤ L := by
    rw [Real.logb_self_eq_one one_lt_two, mul_one, hL_eq]
    linarith only [le_abs_self (treeLength d T)]
  have hS0' : (wX' : ℝ) * d Xp zp + (wX' : ℝ) * d Xm wp + (wY' : ℝ) * d Yp zp +
      (wY' : ℝ) * d Ym wp + (rp : ℝ) * d zp wp =
      (wX' : ℝ) * (d Xp zp + d Xm wp) + (wY' : ℝ) * (d Yp zp + d Ym wp) +
        (rp : ℝ) * d zp wp := by ring
  have hS1' : (wX' : ℝ) * d Xp zm + (wX' : ℝ) * d Xm wm + (wY' : ℝ) * d Ym zm +
      (wY' : ℝ) * d Yp wm + (rm : ℝ) * d zm wm =
      (wX' : ℝ) * (d Xp zm + d Xm wm) + (wY' : ℝ) * (d Ym zm + d Yp wm) +
        (rm : ℝ) * d zm wm := by ring
  push_cast at heq3_inst
  rw [hdotD, hdotS0, hdotS1, hS0', hS1'] at heq3_inst
  linarith only [heq, heq3_inst]

private lemma rank_ineq_7_rhs_bound {V : Type*}
    (d : V → V → ℝ) (hnonneg : ∀ u v, 0 ≤ d u v)
    (Xp Xm Yp Ym zp wp zm wm : V)
    {t u S delta n wX' wY' rp rm M_d α δ₀ C₁ L RHS : ℝ}
    (ht : 0 < t) (hu : 0 < u) (_hSp : 0 ≤ S + delta) (_hSm : 0 ≤ S - delta)
    (hn_pos : 0 < n) (hMd_pos : 0 < M_d) (hc0 : 0 < fermionConstC)
    (hL : 0 < L) (hα : 0 < α) (hC₁ : 0 ≤ C₁) (hδ₀ : 0 < δ₀)
    (hfc_le : fermionConstC ≤ 4) (hδ₀_le : δ₀ ≤ fermionConstC / 2)
    (hδ₀_le' :
      δ₀ ≤ α * fermionConstC / (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta) + 1))
    (hRHS_eq : RHS = max
      (t * (d Xp zp + d Xm wp) + u * (d Yp zp + d Ym wp) + Real.sqrt (S + delta) * d zp wp)
      (t * (d Xp zm + d Xm wm) + u * (d Ym zm + d Yp wm) + Real.sqrt (S - delta) * d zm wm))
    (hMd_12 : d Xp zp + d Xm wp ≤ M_d ∧ d Yp zp + d Ym wp ≤ M_d ∧ d zp wp ≤ M_d ∧
      d Xp zm + d Xm wm ≤ M_d ∧ d Ym zm + d Yp wm ≤ M_d ∧ d zm wm ≤ M_d ∧ 1 ≤ M_d)
    (herr_n : L + 17 + 32 * C₁ * Real.sqrt n ≤ (α / 2) * n)
    (hwX'_hi : wX' ≤ n * t + n * t * (δ₀ / fermionConstC) + 1)
    (hwY'_hi : wY' ≤ n * u + n * u * (δ₀ / fermionConstC) + 1)
    (hrp_hi : rp ≤ n * Real.sqrt (S + delta) +
      n * Real.sqrt (S + delta) * (δ₀ / fermionConstC) + (9 + 32 * C₁ * Real.sqrt n))
    (hrm_hi : rm ≤ n * Real.sqrt (S - delta) +
      n * Real.sqrt (S - delta) * (δ₀ / fermionConstC) +
      (fermionConstC + δ₀ + 9 + 32 * C₁ * Real.sqrt n)) :
    max
      (wX' * (d Xp zp + d Xm wp) + wY' * (d Yp zp + d Ym wp) + rp * d zp wp)
      (wX' * (d Xp zm + d Xm wm) + wY' * (d Ym zm + d Yp wm) + rm * d zm wm) + L ≤
      n * RHS + 2 * n * α * M_d := by
  have h_αn : 17 + 32 * C₁ * Real.sqrt n + L ≤ (α / 2) * n := by linarith only [herr_n]
  have h1Md : 1 ≤ M_d := hMd_12.2.2.2.2.2.2
  have hδ_tuS :
      (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta)) * (δ₀ / fermionConstC) ≤ α := by
    rw [mul_div_assoc', div_le_iff₀ hc0]
    calc (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta)) * δ₀
      _ ≤ (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta)) *
            (α * fermionConstC /
              (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta) + 1)) := by gcongr
      _ = α * fermionConstC *
            ((t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta)) /
              (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta) + 1)) := by ring
      _ ≤ α * fermionConstC * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith only [ht, hu, Real.sqrt_nonneg (S + delta), Real.sqrt_nonneg (S - delta)]
      _ = α * fermionConstC := by ring
  have hb0 : wX' * (d Xp zp + d Xm wp) + wY' * (d Yp zp + d Ym wp) +
      rp * d zp wp + L ≤ n * RHS + 2 * n * α * M_d := by
    have hR0 : t * (d Xp zp + d Xm wp) + u * (d Yp zp + d Ym wp) +
        Real.sqrt (S + delta) * d zp wp ≤ RHS := by rw [hRHS_eq]; exact le_max_left _ _
    have hdel : (t + u + Real.sqrt (S + delta)) * (δ₀ / fermionConstC) ≤ α := by
      have hr0 : 0 ≤ Real.sqrt (S - delta) * (δ₀ / fermionConstC) := by positivity
      linarith only [hδ_tuS, hr0]
    have hsm : 2 + (9 + 32 * C₁ * Real.sqrt n) + L ≤ n * α := by
      have hαn : (α / 2) * n ≤ n * α := by nlinarith only [hα, hn_pos]
      linarith only [h_αn, hαn]
    exact rank_ineq_7_branch_bound (deltaRatio := δ₀ / fermionConstC)
      (C_small := 9 + 32 * C₁ * Real.sqrt n)
      (add_nonneg (hnonneg _ _) (hnonneg _ _))
      (add_nonneg (hnonneg _ _) (hnonneg _ _)) (hnonneg _ _)
      hMd_12.1 hMd_12.2.1 hMd_12.2.2.1 h1Md hMd_pos hn_pos
      ht.le hu.le (Real.sqrt_nonneg _) (by positivity) hL.le (by positivity)
      hwX'_hi hwY'_hi hrp_hi hR0 hdel hsm
  have hb1 : wX' * (d Xp zm + d Xm wm) + wY' * (d Ym zm + d Yp wm) +
      rm * d zm wm + L ≤ n * RHS + 2 * n * α * M_d := by
    have hR1 : t * (d Xp zm + d Xm wm) + u * (d Ym zm + d Yp wm) +
        Real.sqrt (S - delta) * d zm wm ≤ RHS := by rw [hRHS_eq]; exact le_max_right _ _
    have hdel : (t + u + Real.sqrt (S - delta)) * (δ₀ / fermionConstC) ≤ α := by
      have hr0 : 0 ≤ Real.sqrt (S + delta) * (δ₀ / fermionConstC) := by positivity
      linarith only [hδ_tuS, hr0]
    have hsm : 2 + (fermionConstC + δ₀ + 9 + 32 * C₁ * Real.sqrt n) + L ≤ n * α := by
      have hc_le6 : fermionConstC + δ₀ ≤ 6 := by linarith only [hfc_le, hδ₀_le]
      have hαn : (α / 2) * n ≤ n * α := by nlinarith only [hα, hn_pos]
      linarith only [h_αn, hαn, hc_le6]
    exact rank_ineq_7_branch_bound (deltaRatio := δ₀ / fermionConstC)
      (C_small := fermionConstC + δ₀ + 9 + 32 * C₁ * Real.sqrt n)
      (add_nonneg (hnonneg _ _) (hnonneg _ _))
      (add_nonneg (hnonneg _ _) (hnonneg _ _)) (hnonneg _ _)
      hMd_12.2.2.2.1 hMd_12.2.2.2.2.1 hMd_12.2.2.2.2.2.1 h1Md hMd_pos hn_pos
      ht.le hu.le (Real.sqrt_nonneg _) (by positivity) hL.le (by positivity)
      hwX'_hi hwY'_hi hrm_hi hR1 hdel hsm
  rcases le_total
    (wX' * (d Xp zp + d Xm wp) + wY' * (d Yp zp + d Ym wp) + rp * d zp wp)
    (wX' * (d Xp zm + d Xm wm) + wY' * (d Ym zm + d Yp wm) + rm * d zm wm)
    with hmax | hmax
  · rw [max_eq_right hmax]; exact hb1
  · rw [max_eq_left hmax]; exact hb0

/-- Rank inequality `(7)` (`geometry.md §3`) derived from wire inequality `(3)` via free-fermion
`IsWireImpl` factorization (`fermion_two_term_matrix_factorization`) and partition asymptotics. -/
theorem rank_ineq_7_of_eq3 {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hnonneg : ∀ u v, 0 ≤ d u v) (heq3 : SatisfiesEq3 d)
    (T : SpanningTree V) (Xp Xm Yp Ym zp wp zm wm : V)
    {t u delta : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hdelta1 : -(t ^ 2 + u ^ 2) < delta) (hdelta2 : delta < t ^ 2 + u ^ 2) :
    t * d Xp Xm + u * d Yp Ym ≤
      max
        (t * (d Xp zp + d Xm wp) + u * (d Yp zp + d Ym wp) +
          Real.sqrt (t ^ 2 + u ^ 2 + delta) * d zp wp)
        (t * (d Xp zm + d Xm wm) + u * (d Ym zm + d Yp wm) +
          Real.sqrt (t ^ 2 + u ^ 2 - delta) * d zm wm) := by
  obtain ⟨S, hS_eq⟩ : ∃ S : ℝ, S = t ^ 2 + u ^ 2 := ⟨_, rfl⟩
  rw [← hS_eq] at hdelta1 hdelta2 ⊢
  have hSp : 0 < S + delta := by linarith
  have hSm : 0 < S - delta := by linarith
  obtain ⟨LHS, hLHS_eq⟩ : ∃ LHS : ℝ, LHS = t * d Xp Xm + u * d Yp Ym := ⟨_, rfl⟩
  obtain ⟨RHS, hRHS_eq⟩ : ∃ RHS : ℝ, RHS = max
    (t * (d Xp zp + d Xm wp) + u * (d Yp zp + d Ym wp) + Real.sqrt (S + delta) * d zp wp)
    (t * (d Xp zm + d Xm wm) + u * (d Ym zm + d Yp wm) + Real.sqrt (S - delta) * d zm wm) :=
    ⟨_, rfl⟩
  rw [← hLHS_eq, ← hRHS_eq]
  suffices hε : ∀ ε : ℝ, 0 < ε → LHS ≤ RHS + ε by
    by_contra hlt
    push Not at hlt
    have := hε ((LHS - RHS) / 2) (by linarith)
    linarith
  intro ε hε
  have hc0 : 0 < fermionConstC := fermionConstC_pos
  obtain ⟨M_d, hMd_eq⟩ : ∃ M_d : ℝ, M_d =
    d Xp Xm + d Yp Ym + d Xp zp + d Xm wp + d Yp zp + d Ym wp + d zp wp +
      d Xp zm + d Xm wm + d Ym zm + d Yp wm + d zm wm + 1 := ⟨_, rfl⟩
  have hMd_pos : 0 < M_d := by
    have h1 := hnonneg Xp Xm; have h2 := hnonneg Yp Ym; have h3 := hnonneg Xp zp
    have h4 := hnonneg Xm wp; have h5 := hnonneg Yp zp; have h6 := hnonneg Ym wp
    have h7 := hnonneg zp wp; have h8 := hnonneg Xp zm; have h9 := hnonneg Xm wm
    have h10 := hnonneg Ym zm; have h11 := hnonneg Yp wm; have h12 := hnonneg zm wm
    rw [hMd_eq]; linarith
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = ε / (10 * M_d) := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hα_eq]; positivity
  obtain ⟨δ₀, hδ₀_eq⟩ : ∃ δ₀ : ℝ, δ₀ = min (fermionConstC / 2)
    (α * fermionConstC / (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta) + 1)) :=
    ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := by rw [hδ₀_eq]; exact lt_min (by positivity) (by positivity)
  have hδ₀_le : δ₀ ≤ fermionConstC / 2 := by rw [hδ₀_eq]; exact min_le_left _ _
  have hδ₀_le' :
      δ₀ ≤ α * fermionConstC / (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta) + 1) := by
    rw [hδ₀_eq]; exact min_le_right _ _
  have hc_sub_pos : 0 < fermionConstC - δ₀ := by linarith
  obtain ⟨H₀, hH₀1, hasy⟩ := fermion_partition_asymptotics δ₀ hδ₀
  obtain ⟨L, hL_eq⟩ : ∃ L : ℝ, L = |treeLength d T| + 1 := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hL_eq]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at this
    linarith
  have hlog_sqrt : ∀ y : ℝ, 1 ≤ y → Real.logb 2 y ≤ 4 * Real.sqrt y := by
    intro y hy
    have hrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
    have hlog_rt : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
      linarith [Real.log_le_sub_one_of_pos hrt_pos]
    have hlog_y : Real.log y = 2 * Real.log (Real.sqrt y) := by
      calc Real.log y = Real.log (Real.sqrt y ^ 2) := by rw [Real.sq_sqrt (by linarith)]
        _ = 2 * Real.log (Real.sqrt y) := by rw [Real.log_pow]; norm_num
    rw [Real.logb, div_le_iff₀ hlog2]
    nlinarith
  obtain ⟨C₁, hC₁_eq⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (t / fermionConstC + 1) := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := by rw [hC₁_eq]; exact Real.sqrt_nonneg _
  obtain ⟨n, hn1, hN1, hN2, hN3, hN4, hN5⟩ :=
    rank_ineq_7_exists_n (H₀ := H₀) ht hu hSp hSm (by linarith) hL hα hC₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmin_tu : 0 < min t u := lt_min ht hu
  have hmin_S : 0 < min (S + delta) (S - delta) := lt_min hSp hSm
  obtain ⟨H, hH_eq⟩ : ∃ H : ℝ, H = ((n : ℝ) * t / fermionConstC) ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE_eq⟩ : ∃ E : ℝ, E = ((n : ℝ) * u / fermionConstC) ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs_eq⟩ : ∃ s : ℤ, s = Int.floor ((n : ℝ) ^ 2 * delta / fermionConstC ^ 2) :=
    ⟨_, rfl⟩
  have hH_pos : 0 < H := by rw [hH_eq]; positivity
  have hE_pos : 0 < E := by rw [hE_eq]; positivity
  have hrtH : Real.sqrt H = (n : ℝ) * t / fermionConstC := by
    rw [hH_eq]; exact Real.sqrt_sq (by positivity)
  have hrtE : Real.sqrt E = (n : ℝ) * u / fermionConstC := by
    rw [hE_eq]; exact Real.sqrt_sq (by positivity)
  have hH0_le_H : H₀ ≤ H := by
    have h1 : H₀ * fermionConstC ^ 2 / min t u ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hsq : Real.sqrt (H₀ * fermionConstC ^ 2 / min t u ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h2 : H₀ * fermionConstC ^ 2 ≤ (n : ℝ) ^ 2 * min t u ^ 2 :=
      (div_le_iff₀ (by positivity)).mp h1
    have h3 : min t u ^ 2 ≤ t ^ 2 := by gcongr; exact min_le_left _ _
    have h4 : H₀ * fermionConstC ^ 2 ≤ (n : ℝ) ^ 2 * t ^ 2 := by nlinarith only [h2, h3]
    rw [hH_eq, show ((n : ℝ) * t / fermionConstC) ^ 2 =
      (n : ℝ) ^ 2 * t ^ 2 / fermionConstC ^ 2 by ring, le_div_iff₀ (by positivity)]
    exact h4
  have hH0_le_E : H₀ ≤ E := by
    have h1 : H₀ * fermionConstC ^ 2 / min t u ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hsq : Real.sqrt (H₀ * fermionConstC ^ 2 / min t u ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h2 : H₀ * fermionConstC ^ 2 ≤ (n : ℝ) ^ 2 * min t u ^ 2 :=
      (div_le_iff₀ (by positivity)).mp h1
    have h3 : min t u ^ 2 ≤ u ^ 2 := by gcongr; exact min_le_right _ _
    have h4 : H₀ * fermionConstC ^ 2 ≤ (n : ℝ) ^ 2 * u ^ 2 := by nlinarith only [h2, h3]
    rw [hE_eq, show ((n : ℝ) * u / fermionConstC) ^ 2 =
      (n : ℝ) ^ 2 * u ^ 2 / fermionConstC ^ 2 by ring, le_div_iff₀ (by positivity)]
    exact h4
  have hHp_ge : H₀ + 1 ≤ (n : ℝ) ^ 2 * (S + delta) / fermionConstC ^ 2 := by
    have h1 : (H₀ + 1) * fermionConstC ^ 2 / min (S + delta) (S - delta) ≤ (n : ℝ) ^ 2 := by
      have hsq : Real.sqrt ((H₀ + 1) * fermionConstC ^ 2 / min (S + delta) (S - delta)) ^ 2 ≤
          (n : ℝ) ^ 2 := by gcongr
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h2 : (H₀ + 1) * fermionConstC ^ 2 ≤ (n : ℝ) ^ 2 * min (S + delta) (S - delta) :=
      (div_le_iff₀ (by positivity)).mp h1
    have h3 : min (S + delta) (S - delta) ≤ S + delta := min_le_left _ _
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h2, h3]
  have hHm_ge : H₀ + 1 ≤ (n : ℝ) ^ 2 * (S - delta) / fermionConstC ^ 2 := by
    have h1 : (H₀ + 1) * fermionConstC ^ 2 / min (S + delta) (S - delta) ≤ (n : ℝ) ^ 2 := by
      have hsq : Real.sqrt ((H₀ + 1) * fermionConstC ^ 2 / min (S + delta) (S - delta)) ^ 2 ≤
          (n : ℝ) ^ 2 := by gcongr
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h2 : (H₀ + 1) * fermionConstC ^ 2 ≤ (n : ℝ) ^ 2 * min (S + delta) (S - delta) :=
      (div_le_iff₀ (by positivity)).mp h1
    have h3 : min (S + delta) (S - delta) ≤ S - delta := min_le_right _ _
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h2, h3]
  have hs_le : (s : ℝ) ≤ (n : ℝ) ^ 2 * delta / fermionConstC ^ 2 := by
    rw [hs_eq]; exact Int.floor_le _
  have hs_gt : (n : ℝ) ^ 2 * delta / fermionConstC ^ 2 - 1 < (s : ℝ) := by
    rw [hs_eq]; exact Int.sub_one_lt_floor _
  have hEHs_pos_ub : E + H + (s : ℝ) ≤ (n : ℝ) ^ 2 * (S + delta) / fermionConstC ^ 2 := by
    have hsum : E + H = (n : ℝ) ^ 2 * S / fermionConstC ^ 2 := by
      rw [hE_eq, hH_eq, hS_eq]; ring
    linarith only [hs_le, hsum, show (n : ℝ) ^ 2 * (S + delta) / fermionConstC ^ 2 =
      (n : ℝ) ^ 2 * S / fermionConstC ^ 2 + (n : ℝ) ^ 2 * delta / fermionConstC ^ 2 by ring]
  have hEHs_neg_ub : E + H - (s : ℝ) ≤ (n : ℝ) ^ 2 * (S - delta) / fermionConstC ^ 2 + 1 := by
    have hsum : E + H = (n : ℝ) ^ 2 * S / fermionConstC ^ 2 := by
      rw [hE_eq, hH_eq, hS_eq]; ring
    linarith only [hs_gt, hsum, show (n : ℝ) ^ 2 * (S - delta) / fermionConstC ^ 2 =
      (n : ℝ) ^ 2 * S / fermionConstC ^ 2 - (n : ℝ) ^ 2 * delta / fermionConstC ^ 2 by ring]
  have hasyH := hasy H hH0_le_H
  have hasyE := hasy E hH0_le_E
  have hDH_ge2 : 2 ≤ fermionStateCount H := by
    have hmin_ge : 4 ≤ (n : ℝ) * min t u := by rwa [div_le_iff₀ hmin_tu] at hN4
    have hlog_ge : 1 ≤ Real.logb 2 (fermionStateCount H) := by
      have hrt : 2 / fermionConstC ≤ Real.sqrt H := by
        rw [hrtH]
        have hmt : min t u ≤ t := min_le_left _ _
        have h4nt : 4 ≤ (n : ℝ) * t := by nlinarith only [hmin_ge, hmt, hn_pos]
        have h2_eq : 2 / fermionConstC * fermionConstC = 2 := div_mul_cancel₀ _ hc0.ne'
        rw [le_div_iff₀ hc0]; linarith only [h4nt, h2_eq]
      have hmul : 1 ≤ (fermionConstC - δ₀) * Real.sqrt H := by
        have h1 : fermionConstC / 2 ≤ fermionConstC - δ₀ := by linarith only [hδ₀_le]
        calc (1 : ℝ) = (fermionConstC / 2) * (2 / fermionConstC) := by field_simp
          _ ≤ (fermionConstC - δ₀) * Real.sqrt H := by gcongr
      linarith only [hmul, hasyH.1]
    by_contra hlt
    have hle1 : fermionStateCount H ≤ 1 := by omega
    have hzero : Real.logb 2 (fermionStateCount H) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le (fermionStateCount H)) with h0 | hpos
      · have h0' : fermionStateCount H = 0 := by omega
        rw [h0', Nat.cast_zero, Real.logb_zero]
      · have h1 : fermionStateCount H = 1 := by omega
        rw [h1, Nat.cast_one, Real.logb_one]
    linarith only [hlog_ge, hzero]
  have hDE_ge2 : 2 ≤ fermionStateCount E := by
    have hmin_ge : 4 ≤ (n : ℝ) * min t u := by rwa [div_le_iff₀ hmin_tu] at hN4
    have hlog_ge : 1 ≤ Real.logb 2 (fermionStateCount E) := by
      have hrt : 2 / fermionConstC ≤ Real.sqrt E := by
        rw [hrtE]
        have hmu : min t u ≤ u := min_le_right _ _
        have h4nu : 4 ≤ (n : ℝ) * u := by nlinarith only [hmin_ge, hmu, hn_pos]
        have h2_eq : 2 / fermionConstC * fermionConstC = 2 := div_mul_cancel₀ _ hc0.ne'
        rw [le_div_iff₀ hc0]; linarith only [h4nu, h2_eq]
      have hmul : 1 ≤ (fermionConstC - δ₀) * Real.sqrt E := by
        have h1 : fermionConstC / 2 ≤ fermionConstC - δ₀ := by linarith only [hδ₀_le]
        calc (1 : ℝ) = (fermionConstC / 2) * (2 / fermionConstC) := by field_simp
          _ ≤ (fermionConstC - δ₀) * Real.sqrt E := by gcongr
      linarith only [hmul, hasyE.1]
    by_contra hlt
    have hle1 : fermionStateCount E ≤ 1 := by omega
    have hzero : Real.logb 2 (fermionStateCount E) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le (fermionStateCount E)) with h0 | hpos
      · have h0' : fermionStateCount E = 0 := by omega
        rw [h0', Nat.cast_zero, Real.logb_zero]
      · have h1 : fermionStateCount E = 1 := by omega
        rw [h1, Nat.cast_one, Real.logb_one]
    linarith only [hlog_ge, hzero]
  let wX : ℕ := Nat.log 2 (fermionStateCount H - 1)
  let wY : ℕ := Nat.log 2 (fermionStateCount E)
  let wX' : ℕ := Nat.clog 2 (fermionStateCount H)
  let wY' : ℕ := Nat.clog 2 (fermionStateCount E)
  let rp : ℕ := Nat.clog 2 ((Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H + s))
  let rm : ℕ := Nat.clog 2 ((Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H - s))
  have hwX_bd : 2 ^ wX ≤ fermionStateCount H - 1 := Nat.pow_log_le_self 2 (by omega)
  have hwY_bd : 2 ^ wY ≤ fermionStateCount E := Nat.pow_log_le_self 2 (by omega)
  have hrp_bd : (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H + s) ≤ 2 ^ rp :=
    Nat.le_pow_clog one_lt_two _
  have hrm_bd : (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H - s) ≤ 2 ^ rm :=
    Nat.le_pow_clog one_lt_two _
  have hcomb : (wX : ℝ) * d Xp Xm + (wY : ℝ) * d Yp Ym ≤
      max
        ((wX' : ℝ) * (d Xp zp + d Xm wp) + (wY' : ℝ) * (d Yp zp + d Ym wp) + (rp : ℝ) * d zp wp)
        ((wX' : ℝ) * (d Xp zm + d Xm wm) + (wY' : ℝ) * (d Ym zm + d Yp wm) + (rm : ℝ) * d zm wm) +
        L :=
    rank_ineq_7_wire_comb d heq3 T Xp Xm Yp Ym zp wp zm wm hH_pos hE_pos s hL_eq
      wX wY rp rm hwX_bd hwY_bd hrp_bd hrm_bd
  have hwX_lo : (n : ℝ) * t - (n : ℝ) * t * (δ₀ / fermionConstC) - 2 ≤ (wX : ℝ) := by
    have h1 := nat_log_ge_logb_sub_one (n := fermionStateCount H - 1) (by omega)
    have h2 : (fermionStateCount H : ℝ) / 2 ≤ ((fermionStateCount H - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ fermionStateCount H), Nat.cast_one]
      have h2' : (2 : ℝ) ≤ fermionStateCount H := by exact_mod_cast hDH_ge2
      linarith only [h2']
    have h3 : Real.logb 2 (fermionStateCount H) - 1 ≤
        Real.logb 2 ((fermionStateCount H - 1 : ℕ) : ℝ) := by
      have h2pos : (0 : ℝ) < (fermionStateCount H : ℝ) / 2 := by
        have h2' : (2 : ℝ) ≤ fermionStateCount H := by exact_mod_cast hDH_ge2
        linarith only [h2']
      have hl := Real.logb_le_logb_of_le one_lt_two h2pos h2
      rw [Real.logb_div (by linarith only [h2pos]) two_ne_zero,
        Real.logb_self_eq_one one_lt_two] at hl
      exact hl
    have h4 : (fermionConstC - δ₀) * Real.sqrt H =
        (n : ℝ) * t - (n : ℝ) * t * (δ₀ / fermionConstC) := by
      rw [hrtH]; field_simp
    linarith only [h1, h3, h4, hasyH.1]
  have hwY_lo : (n : ℝ) * u - (n : ℝ) * u * (δ₀ / fermionConstC) - 1 ≤ (wY : ℝ) := by
    have h1 := nat_log_ge_logb_sub_one (n := fermionStateCount E) (by omega)
    have h4 : (fermionConstC - δ₀) * Real.sqrt E =
        (n : ℝ) * u - (n : ℝ) * u * (δ₀ / fermionConstC) := by
      rw [hrtE]; field_simp
    linarith only [h1, h4, hasyE.1]
  have hwX'_hi : (wX' : ℝ) ≤ (n : ℝ) * t + (n : ℝ) * t * (δ₀ / fermionConstC) + 1 := by
    have h1 := nat_clog_le_logb_add_one (n := fermionStateCount H) (by omega)
    have h4 : (fermionConstC + δ₀) * Real.sqrt H =
        (n : ℝ) * t + (n : ℝ) * t * (δ₀ / fermionConstC) := by
      rw [hrtH]; field_simp
    linarith only [h1, h4, hasyH.2]
  have hwY'_hi : (wY' : ℝ) ≤ (n : ℝ) * u + (n : ℝ) * u * (δ₀ / fermionConstC) + 1 := by
    have h1 := nat_clog_le_logb_add_one (n := fermionStateCount E) (by omega)
    have h4 : (fermionConstC + δ₀) * Real.sqrt E =
        (n : ℝ) * u + (n : ℝ) * u * (δ₀ / fermionConstC) := by
      rw [hrtE]; field_simp
    linarith only [h1, h4, hasyE.2]
  have hlog_floor_bd : 4 * Real.logb 2 ((Nat.floor (2 * H) + 1 : ℕ) : ℝ) ≤
      8 + 32 * C₁ * Real.sqrt (n : ℝ) := by
    have hfl_le : ((Nat.floor (2 * H) + 1 : ℕ) : ℝ) ≤ 2 * H + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * H)]
    set y : ℝ := (n : ℝ) * (t / fermionConstC + 1)
    have hy1 : 1 ≤ y := by
      have hntc : 0 ≤ t / fermionConstC := by positivity
      dsimp [y]; nlinarith only [hn1, hntc]
    have h2H_le : 2 * H + 1 ≤ 4 * y ^ 2 := by
      have hnt : (n : ℝ) * t / fermionConstC ≤ y := by
        dsimp [y]; rw [mul_add, mul_one]
        have hnt_eq : (n : ℝ) * t / fermionConstC = (n : ℝ) * (t / fermionConstC) := by ring
        linarith only [hn_pos, hnt_eq]
      have hy_sq : ((n : ℝ) * t / fermionConstC) ^ 2 ≤ y ^ 2 := by gcongr
      rw [hH_eq]
      nlinarith only [hy1, hy_sq]
    have hpos_fl : (0 : ℝ) < ((Nat.floor (2 * H) + 1 : ℕ) : ℝ) := by positivity
    have hl1 : Real.logb 2 ((Nat.floor (2 * H) + 1 : ℕ) : ℝ) ≤ Real.logb 2 (4 * y ^ 2) :=
      Real.logb_le_logb_of_le one_lt_two hpos_fl (hfl_le.trans h2H_le)
    have hl2 : Real.logb 2 (4 * y ^ 2) = 2 + 2 * Real.logb 2 y := by
      rw [show (4 : ℝ) * y ^ 2 = (2 : ℝ) ^ 2 * y ^ 2 by ring,
        Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow]
      push_cast; rfl
    have hl3 : Real.logb 2 y ≤ 4 * Real.sqrt y := hlog_sqrt y hy1
    have hl4 : Real.sqrt y = C₁ * Real.sqrt (n : ℝ) := by
      dsimp [y]
      rw [hC₁_eq, Real.sqrt_mul hn_pos.le, mul_comm]
    linarith only [hl1, hl2, hl3, hl4]
  have hD_p_pos : 1 ≤ fermionStateCount (E + H + s) := by
    have h0 : 0 ≤ E + H + (s : ℝ) := by
      have hsum : E + H = (n : ℝ) ^ 2 * S / fermionConstC ^ 2 := by
        rw [hE_eq, hH_eq, hS_eq]; ring
      have h1 : (n : ℝ) ^ 2 * (S + delta) / fermionConstC ^ 2 - 1 ≤ E + H + (s : ℝ) := by
        linarith only [hs_gt, hsum, show (n : ℝ) ^ 2 * (S + delta) / fermionConstC ^ 2 =
          (n : ℝ) ^ 2 * S / fermionConstC ^ 2 + (n : ℝ) ^ 2 * delta / fermionConstC ^ 2 by ring]
      linarith only [h1, hHp_ge, hH₀1]
    have hmem : ∅ ∈ (Finset.range (Nat.floor (E + H + (s : ℝ)) + 1)).powerset.filter
        (fun I => Geometry.fermionEnergy I ≤ E + H + (s : ℝ)) := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
      unfold Geometry.fermionEnergy; simp [h0]
    rw [fermionStateCount_eq_card_range h0 le_rfl]
    exact Finset.card_pos.mpr ⟨∅, hmem⟩
  have hD_m_pos : 1 ≤ fermionStateCount (E + H - s) := by
    have h0 : 0 ≤ E + H - (s : ℝ) := by
      have hsum : E + H = (n : ℝ) ^ 2 * S / fermionConstC ^ 2 := by
        rw [hE_eq, hH_eq, hS_eq]; ring
      have h1 : (n : ℝ) ^ 2 * (S - delta) / fermionConstC ^ 2 ≤ E + H - (s : ℝ) := by
        linarith only [hs_le, hsum, show (n : ℝ) ^ 2 * (S - delta) / fermionConstC ^ 2 =
          (n : ℝ) ^ 2 * S / fermionConstC ^ 2 - (n : ℝ) ^ 2 * delta / fermionConstC ^ 2 by ring]
      linarith only [h1, hHm_ge, hH₀1]
    have hmem : ∅ ∈ (Finset.range (Nat.floor (E + H - (s : ℝ)) + 1)).powerset.filter
        (fun I => Geometry.fermionEnergy I ≤ E + H - (s : ℝ)) := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
      unfold Geometry.fermionEnergy; simp [h0]
    rw [fermionStateCount_eq_card_range h0 le_rfl]
    exact Finset.card_pos.mpr ⟨∅, hmem⟩
  have hrp_hi : (rp : ℝ) ≤ (n : ℝ) * Real.sqrt (S + delta) +
      (n : ℝ) * Real.sqrt (S + delta) * (δ₀ / fermionConstC) +
      (9 + 32 * C₁ * Real.sqrt (n : ℝ)) := by
    have h1 := nat_clog_le_logb_add_one
      (n := (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H + s))
      (Nat.mul_pos (pow_pos (Nat.succ_pos _) 4) hD_p_pos)
    have hprod_eq :
        Real.logb 2 (((Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H + s) : ℕ) : ℝ) =
        4 * Real.logb 2 ((Nat.floor (2 * H) + 1 : ℕ) : ℝ) +
          Real.logb 2 (fermionStateCount (E + H + s) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow,
        Real.logb_mul (pow_ne_zero 4 (by positivity)) (by positivity), Real.logb_pow]
      push_cast; rfl
    set Hp : ℝ := (n : ℝ) ^ 2 * (S + delta) / fermionConstC ^ 2
    have hmono : (fermionStateCount (E + H + s) : ℝ) ≤ (fermionStateCount Hp : ℝ) := by
      exact_mod_cast fermionStateCount_mono hEHs_pos_ub
    have hlog_mono : Real.logb 2 (fermionStateCount (E + H + s) : ℝ) ≤
        Real.logb 2 (fermionStateCount Hp : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hD_p_pos) hmono
    have hasyHp := (hasy Hp (by linarith only [hHp_ge])).2
    have hrtHp : Real.sqrt Hp = (n : ℝ) * Real.sqrt (S + delta) / fermionConstC := by
      dsimp [Hp]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le,
        Real.sqrt_sq hc0.le]
    have h4 : (fermionConstC + δ₀) * Real.sqrt Hp =
        (n : ℝ) * Real.sqrt (S + delta) +
          (n : ℝ) * Real.sqrt (S + delta) * (δ₀ / fermionConstC) := by
      rw [hrtHp]; field_simp
    linarith only [h1, hprod_eq, hlog_floor_bd, hlog_mono, hasyHp, h4]
  have hrm_hi : (rm : ℝ) ≤ (n : ℝ) * Real.sqrt (S - delta) +
      (n : ℝ) * Real.sqrt (S - delta) * (δ₀ / fermionConstC) +
      (fermionConstC + δ₀ + 9 + 32 * C₁ * Real.sqrt (n : ℝ)) := by
    have h1 := nat_clog_le_logb_add_one
      (n := (Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H - s))
      (Nat.mul_pos (pow_pos (Nat.succ_pos _) 4) hD_m_pos)
    have hprod_eq :
        Real.logb 2 (((Nat.floor (2 * H) + 1) ^ 4 * fermionStateCount (E + H - s) : ℕ) : ℝ) =
        4 * Real.logb 2 ((Nat.floor (2 * H) + 1 : ℕ) : ℝ) +
          Real.logb 2 (fermionStateCount (E + H - s) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow,
        Real.logb_mul (pow_ne_zero 4 (by positivity)) (by positivity), Real.logb_pow]
      push_cast; rfl
    set Hm0 : ℝ := (n : ℝ) ^ 2 * (S - delta) / fermionConstC ^ 2
    set Hm : ℝ := Hm0 + 1
    have hHm0_1 : 1 ≤ Hm0 := by linarith only [hHm_ge, hH₀1]
    have hmono : (fermionStateCount (E + H - s) : ℝ) ≤ (fermionStateCount Hm : ℝ) := by
      exact_mod_cast fermionStateCount_mono hEHs_neg_ub
    have hlog_mono : Real.logb 2 (fermionStateCount (E + H - s) : ℝ) ≤
        Real.logb 2 (fermionStateCount Hm : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hD_m_pos) hmono
    have hasyHm := (hasy Hm (by dsimp [Hm, Hm0]; linarith only [hHm_ge])).2
    have hrtHm0 : Real.sqrt Hm0 = (n : ℝ) * Real.sqrt (S - delta) / fermionConstC := by
      dsimp [Hm0]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le,
        Real.sqrt_sq hc0.le]
    have hrtHm : Real.sqrt Hm ≤ (n : ℝ) * Real.sqrt (S - delta) / fermionConstC + 1 := by
      rw [← hrtHm0]
      have hsq : Real.sqrt (Hm0 + 1) ≤ Real.sqrt Hm0 + 1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith only [Real.sq_sqrt (by linarith only [hHm0_1] : 0 ≤ Hm0), Real.sqrt_nonneg Hm0]
      exact hsq
    have h4 : (fermionConstC + δ₀) * ((n : ℝ) * Real.sqrt (S - delta) / fermionConstC + 1) =
        (n : ℝ) * Real.sqrt (S - delta) +
          (n : ℝ) * Real.sqrt (S - delta) * (δ₀ / fermionConstC) + fermionConstC + δ₀ := by
      field_simp; ring
    have h5 : (fermionConstC + δ₀) * Real.sqrt Hm ≤
        (fermionConstC + δ₀) * ((n : ℝ) * Real.sqrt (S - delta) / fermionConstC + 1) := by
      gcongr
    linarith only [h1, hprod_eq, hlog_floor_bd, hlog_mono, hasyHm, h4, h5]
  have hfc_le : fermionConstC ≤ 4 := by
    have hA1 := fermionConstA_le_one
    have hrtA : Real.sqrt fermionConstA ≤ 1 := Real.sqrt_le_one.mpr hA1
    unfold fermionConstC
    rw [div_le_iff₀ hlog2]
    linarith only [hrtA, hlog2_ge]
  have hδ₀_div : δ₀ / fermionConstC ≤ α := by
    rw [div_le_iff₀ hc0]
    calc δ₀ ≤ α * fermionConstC / (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta) + 1) :=
          hδ₀_le'
      _ ≤ α * fermionConstC / 1 := by
          gcongr
          linarith only [ht, hu, Real.sqrt_nonneg (S + delta), Real.sqrt_nonneg (S - delta)]
      _ = α * fermionConstC := by ring
  have herr_n : L + 17 + 32 * C₁ * Real.sqrt (n : ℝ) ≤ (α / 2) * (n : ℝ) := by
    have hsqrt_ge : (L + 17 + 32 * C₁) / (α / 2) + 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (L + 17 + 32 * C₁) / (α / 2) + 1)]
      exact Real.sqrt_le_sqrt hN5
    have h1 : L + 17 + 32 * C₁ ≤ (α / 2) * Real.sqrt (n : ℝ) := by
      have hdiv : (L + 17 + 32 * C₁) / (α / 2) ≤ Real.sqrt (n : ℝ) := by
        linarith only [hsqrt_ge]
      rw [div_le_iff₀ (by positivity)] at hdiv
      linarith only [hdiv, show Real.sqrt (n : ℝ) * (α / 2) = (α / 2) * Real.sqrt (n : ℝ) by ring]
    have hrt1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
    have hmul : (L + 17 + 32 * C₁) * Real.sqrt (n : ℝ) ≤ (α / 2) * (n : ℝ) := by
      calc (L + 17 + 32 * C₁) * Real.sqrt (n : ℝ)
        _ ≤ ((α / 2) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by gcongr
        _ = (α / 2) * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
    nlinarith only [hL, hC₁, hrt1, hmul]
  have hMd_bd : d Xp Xm ≤ M_d ∧ d Yp Ym ≤ M_d ∧ d Xp zp + d Xm wp ≤ M_d ∧
      d Yp zp + d Ym wp ≤ M_d ∧ d zp wp ≤ M_d ∧ d Xp zm + d Xm wm ≤ M_d ∧
      d Ym zm + d Yp wm ≤ M_d ∧ d zm wm ≤ M_d ∧ 1 ≤ M_d := by
    have ha := hnonneg Xp Xm; have hb := hnonneg Yp Ym; have hc := hnonneg Xp zp
    have hd := hnonneg Xm wp; have he := hnonneg Yp zp; have hf := hnonneg Ym wp
    have hg := hnonneg zp wp; have hh := hnonneg Xp zm; have hi := hnonneg Xm wm
    have hj := hnonneg Ym zm; have hk := hnonneg Yp wm; have hl := hnonneg zm wm
    rw [hMd_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk, hl]
  have hLHS_bd : (n : ℝ) * LHS - 2 * (n : ℝ) * α * M_d ≤
      (wX : ℝ) * d Xp Xm + (wY : ℝ) * d Yp Ym := by
    have h1 := hnonneg Xp Xm
    have h2 := hnonneg Yp Ym
    have hdx_le : d Xp Xm ≤ M_d := hMd_bd.1
    have hdy_le : d Yp Ym ≤ M_d := hMd_bd.2.1
    have hmul1 : ((n : ℝ) * t - (n : ℝ) * t * (δ₀ / fermionConstC) - 2) * d Xp Xm ≤
        (wX : ℝ) * d Xp Xm := mul_le_mul_of_nonneg_right hwX_lo h1
    have hmul2 : ((n : ℝ) * u - (n : ℝ) * u * (δ₀ / fermionConstC) - 1) * d Yp Ym ≤
        (wY : ℝ) * d Yp Ym := mul_le_mul_of_nonneg_right hwY_lo h2
    have hδ_tu : (t + u) * (δ₀ / fermionConstC) ≤ α := by
      have hdiv_tu : (t + u) * δ₀ / fermionConstC ≤ α := by
        rw [div_le_iff₀ hc0]
        calc (t + u) * δ₀ ≤ (t + u) *
              (α * fermionConstC /
                (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta) + 1)) := by gcongr
          _ = α * fermionConstC *
                ((t + u) / (t + u + Real.sqrt (S + delta) + Real.sqrt (S - delta) + 1)) := by ring
          _ ≤ α * fermionConstC * 1 := by
                gcongr
                rw [div_le_one (by positivity)]
                linarith only [Real.sqrt_nonneg (S + delta), Real.sqrt_nonneg (S - delta)]
          _ = α * fermionConstC := by ring
      linarith only [hdiv_tu,
        show (t + u) * (δ₀ / fermionConstC) = (t + u) * δ₀ / fermionConstC by ring]
    have h2_le : 2 * d Xp Xm + 1 * d Yp Ym ≤ (n : ℝ) * α * M_d := by
      have h3M : 2 * d Xp Xm + 1 * d Yp Ym ≤ 3 * M_d := by linarith only [hdx_le, hdy_le]
      have hL1 : 1 ≤ L := by rw [hL_eq]; linarith only [abs_nonneg (treeLength d T)]
      have h14 : (14 : ℝ) ≤ (α / 2) * (n : ℝ) := by
        have hr0 : 0 ≤ 32 * C₁ * Real.sqrt (n : ℝ) := by positivity
        linarith only [herr_n, hL1, hr0]
      nlinarith only [h3M, h14, hMd_pos]
    have hloss : (n : ℝ) * (t * d Xp Xm + u * d Yp Ym) * (δ₀ / fermionConstC) ≤
        (n : ℝ) * α * M_d := by
      have hpos_sum : t * d Xp Xm + u * d Yp Ym ≤ (t + u) * M_d := by
        nlinarith only [ht.le, hu.le, hdx_le, hdy_le]
      have hloss0 : (t * d Xp Xm + u * d Yp Ym) * (δ₀ / fermionConstC) ≤ α * M_d := by
        calc (t * d Xp Xm + u * d Yp Ym) * (δ₀ / fermionConstC)
          _ ≤ (t + u) * M_d * (δ₀ / fermionConstC) := by gcongr
          _ = (t + u) * (δ₀ / fermionConstC) * M_d := by ring
          _ ≤ α * M_d := by gcongr
      nlinarith only [hn_pos, hloss0]
    rw [hLHS_eq]
    nlinarith only [hmul1, hmul2, h2_le, hloss]
  have hRHS_bd :
      max
        ((wX' : ℝ) * (d Xp zp + d Xm wp) + (wY' : ℝ) * (d Yp zp + d Ym wp) + (rp : ℝ) * d zp wp)
        ((wX' : ℝ) * (d Xp zm + d Xm wm) + (wY' : ℝ) * (d Ym zm + d Yp wm) + (rm : ℝ) * d zm wm) +
        L ≤ (n : ℝ) * RHS + 2 * (n : ℝ) * α * M_d :=
    rank_ineq_7_rhs_bound d hnonneg Xp Xm Yp Ym zp wp zm wm ht hu hSp.le hSm.le hn_pos hMd_pos
      hc0 hL hα hC₁ hδ₀ hfc_le hδ₀_le hδ₀_le' hRHS_eq
      ⟨hMd_bd.2.2.1, hMd_bd.2.2.2.1, hMd_bd.2.2.2.2.1, hMd_bd.2.2.2.2.2.1,
        hMd_bd.2.2.2.2.2.2.1, hMd_bd.2.2.2.2.2.2.2.1, hMd_bd.2.2.2.2.2.2.2.2⟩
      herr_n hwX'_hi hwY'_hi hrp_hi hrm_hi
  have hn_final : (n : ℝ) * LHS ≤ (n : ℝ) * (RHS + 4 * α * M_d) := by
    nlinarith only [hLHS_bd, hcomb, hRHS_bd]
  have hcancel : LHS ≤ RHS + 4 * α * M_d := (mul_le_mul_iff_right₀ hn_pos).mp hn_final
  have h4α : 4 * α * M_d ≤ ε := by
    rw [hα_eq]
    have h4 : 4 * (ε / (10 * M_d)) * M_d = (4 / 10) * ε := by field_simp
    linarith only [h4, hε]
  linarith only [hcancel, h4α]

end FermionPartitionAsymptotics

/-! ### Section 2 (`geometry.md §4`): Normed Planes, Sectors, Blowup, and `CAT(0)` -/

section NormedPlaneSection

private def planeDot (a b : Fin 2 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1

private def planeSq (a : Fin 2 → ℝ) : ℝ := planeDot a a

private lemma planeDot_comm (a b : Fin 2 → ℝ) : planeDot a b = planeDot b a := by
  simp only [planeDot]; ring

private lemma planeDot_add_left (a b c : Fin 2 → ℝ) :
    planeDot (a + b) c = planeDot a c + planeDot b c := by
  simp only [planeDot, Pi.add_apply]; ring

private lemma planeDot_add_right (a b c : Fin 2 → ℝ) :
    planeDot a (b + c) = planeDot a b + planeDot a c := by
  simp only [planeDot, Pi.add_apply]; ring

private lemma planeDot_sub_left (a b c : Fin 2 → ℝ) :
    planeDot (a - b) c = planeDot a c - planeDot b c := by
  simp only [planeDot, Pi.sub_apply]; ring

private lemma planeDot_sub_right (a b c : Fin 2 → ℝ) :
    planeDot a (b - c) = planeDot a b - planeDot a c := by
  simp only [planeDot, Pi.sub_apply]; ring

private lemma planeDot_smul_left (t : ℝ) (a b : Fin 2 → ℝ) :
    planeDot (t • a) b = t * planeDot a b := by
  simp only [planeDot, Pi.smul_apply, smul_eq_mul]; ring

private lemma planeDot_smul_right (t : ℝ) (a b : Fin 2 → ℝ) :
    planeDot a (t • b) = t * planeDot a b := by
  simp only [planeDot, Pi.smul_apply, smul_eq_mul]; ring

private lemma planeSq_nonneg (a : Fin 2 → ℝ) : 0 ≤ planeSq a := by
  unfold planeSq planeDot
  nlinarith only [mul_self_nonneg (a 0), mul_self_nonneg (a 1)]

private lemma planeSq_eq_zero_iff (a : Fin 2 → ℝ) : planeSq a = 0 ↔ a = 0 := by
  constructor
  · intro h
    unfold planeSq planeDot at h
    have h0 : a 0 = 0 := by nlinarith
    have h1 : a 1 = 0 := by nlinarith
    ext i; fin_cases i <;> assumption
  · intro h; subst h; simp [planeSq, planeDot]

private lemma planeDot_le_norm (a b : Fin 2 → ℝ) : |planeDot a b| ≤ 2 * ‖a‖ * ‖b‖ := by
  have ha0 : |a 0| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a 0
  have ha1 : |a 1| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a 1
  have hb0 : |b 0| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b 0
  have hb1 : |b 1| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b 1
  unfold planeDot
  calc |a 0 * b 0 + a 1 * b 1| ≤ |a 0 * b 0| + |a 1 * b 1| := abs_add_le _ _
    _ = |a 0| * |b 0| + |a 1| * |b 1| := by rw [abs_mul, abs_mul]
    _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by gcongr
    _ = 2 * ‖a‖ * ‖b‖ := by ring

private lemma norm_sq_le_planeSq (a : Fin 2 → ℝ) : ‖a‖ ^ 2 ≤ planeSq a := by
  have hle : ∀ i : Fin 2, |a i| ^ 2 ≤ planeSq a := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, planeSq, planeDot, sq_abs]
      nlinarith only [mul_self_nonneg (a 1), show a 0 ^ 2 = a 0 * a 0 by ring]
    · simp only [Fin.mk_one, planeSq, planeDot, sq_abs]
      nlinarith only [mul_self_nonneg (a 0), show a 1 ^ 2 = a 1 * a 1 by ring]
  have hpi : ‖a‖ ≤ Real.sqrt (planeSq a) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg (a i))]
    exact Real.sqrt_le_sqrt (hle i)
  calc ‖a‖ ^ 2 ≤ Real.sqrt (planeSq a) ^ 2 := by gcongr
    _ = planeSq a := Real.sq_sqrt (planeSq_nonneg a)

private lemma planeSq_le_two_norm_sq (a : Fin 2 → ℝ) : planeSq a ≤ 2 * ‖a‖ ^ 2 := by
  have ha0 : |a 0| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a 0
  have ha1 : |a 1| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a 1
  unfold planeSq planeDot
  have h0 : a 0 ^ 2 ≤ ‖a‖ ^ 2 := by rw [← sq_abs (a 0)]; gcongr
  have h1 : a 1 ^ 2 ≤ ‖a‖ ^ 2 := by rw [← sq_abs (a 1)]; gcongr
  nlinarith

private lemma plane_seminorm_nonneg (N : (Fin 2 → ℝ) → ℝ)
    (hNhom : ∀ (t : ℝ) (x : Fin 2 → ℝ), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : Fin 2 → ℝ, N (x + y) ≤ N x + N y) (x : Fin 2 → ℝ) : 0 ≤ N x := by
  have h0 : N (0 : Fin 2 → ℝ) = 0 := by
    have := hNhom 0 x; simpa using this
  have hneg : N (-x) = N x := by
    have := hNhom (-1) x; simpa using this
  have hsum := hNtri x (-x)
  rw [add_neg_cancel, h0, hneg] at hsum
  linarith

private lemma plane_seminorm_lipschitz (N : (Fin 2 → ℝ) → ℝ)
    (hNhom : ∀ (t : ℝ) (x : Fin 2 → ℝ), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : Fin 2 → ℝ, N (x + y) ≤ N x + N y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Fin 2 → ℝ, |N x - N y| ≤ C * ‖x - y‖ := by
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have hnn := plane_seminorm_nonneg N hNhom hNtri
  refine ⟨N e₀ + N e₁, add_nonneg (hnn e₀) (hnn e₁), fun x y => ?_⟩
  have hdecomp : ∀ z : Fin 2 → ℝ, z = z 0 • e₀ + z 1 • e₁ := by
    intro z; ext i; fin_cases i <;> simp [e₀, e₁]
  have hN_le : ∀ z : Fin 2 → ℝ, N z ≤ (N e₀ + N e₁) * ‖z‖ := by
    intro z
    have h0 : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0
    have h1 : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1
    calc N z = N (z 0 • e₀ + z 1 • e₁) := by rw [← hdecomp z]
      _ ≤ N (z 0 • e₀) + N (z 1 • e₁) := hNtri _ _
      _ = |z 0| * N e₀ + |z 1| * N e₁ := by rw [hNhom, hNhom]
      _ ≤ ‖z‖ * N e₀ + ‖z‖ * N e₁ := by gcongr <;> exact hnn _
      _ = (N e₀ + N e₁) * ‖z‖ := by ring
  have hxy : N x - N y ≤ N (x - y) := by
    have := hNtri (x - y) y; rw [sub_add_cancel] at this; linarith
  have hyx : N y - N x ≤ N (x - y) := by
    have hneg : N (y - x) = N (x - y) := by
      have := hNhom (-1) (x - y); simpa [neg_sub] using this
    have := hNtri (y - x) x; rw [sub_add_cancel, hneg] at this; linarith
  exact abs_le.mpr ⟨by linarith [hN_le (x - y)], by linarith [hN_le (x - y)]⟩

private lemma plane_seminorm_rank_le_one (N : (Fin 2 → ℝ) → ℝ)
    (hNhom : ∀ (t : ℝ) (x : Fin 2 → ℝ), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : Fin 2 → ℝ, N (x + y) ≤ N x + N y)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ≠ 0) (hNx₀ : N x₀ = 0) :
    ∀ x y : Fin 2 → ℝ, N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * N x ^ 2 + 2 * N y ^ 2 := by
  have hnn := plane_seminorm_nonneg N hNhom hNtri
  have hsq : 0 < planeSq x₀ := by
    rcases (planeSq_nonneg x₀).lt_or_eq with h | h
    · exact h
    · exact absurd ((planeSq_eq_zero_iff x₀).mp h.symm) hx₀
  let v : Fin 2 → ℝ := ![-x₀ 1, x₀ 0]
  let β : (Fin 2 → ℝ) → ℝ := fun z => (x₀ 0 * z 1 - x₀ 1 * z 0) / planeSq x₀
  have hdecomp : ∀ z : Fin 2 → ℝ,
      z = ((planeDot x₀ z / planeSq x₀) • x₀) + (β z • v) := by
    intro z
    ext i
    have hsq0 : x₀ 0 ^ 2 + x₀ 1 ^ 2 ≠ 0 := by
      unfold planeSq planeDot at hsq; nlinarith only [hsq]
    fin_cases i <;> simp [v, β, planeDot, planeSq] <;> field_simp [hsq0] <;> ring
  have hN_eq : ∀ z : Fin 2 → ℝ, N z = |β z| * N v := by
    intro z
    have hkill : ∀ α : ℝ, N (α • x₀) = 0 := fun α => by rw [hNhom, hNx₀, mul_zero]
    have h1 : N z ≤ |β z| * N v := by
      calc N z = N (((planeDot x₀ z / planeSq x₀) • x₀) + (β z • v)) := by rw [← hdecomp z]
        _ ≤ N ((planeDot x₀ z / planeSq x₀) • x₀) + N (β z • v) := hNtri _ _
        _ = |β z| * N v := by rw [hkill, zero_add, hNhom]
    have h2 : |β z| * N v ≤ N z := by
      have hsub : β z • v = z + ((-(planeDot x₀ z / planeSq x₀)) • x₀) := by
        ext i
        have hz := congrFun (hdecomp z) i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz ⊢
        linarith only [hz]
      calc |β z| * N v = N (β z • v) := (hNhom _ _).symm
        _ = N (z + ((-(planeDot x₀ z / planeSq x₀)) • x₀)) := by rw [hsub]
        _ ≤ N z + N ((-(planeDot x₀ z / planeSq x₀)) • x₀) := hNtri _ _
        _ = N z := by rw [hkill, add_zero]
    exact le_antisymm h1 h2
  have hβ_add : ∀ x y, β (x + y) = β x + β y := fun x y => by
    simp only [β, Pi.add_apply]; field_simp [hsq.ne']; ring
  have hβ_sub : ∀ x y, β (x - y) = β x - β y := fun x y => by
    simp only [β, Pi.sub_apply]; field_simp [hsq.ne']; ring
  intro x y
  rw [hN_eq (x + y), hN_eq (x - y), hN_eq x, hN_eq y, hβ_add, hβ_sub]
  simp only [mul_pow, sq_abs]
  ring

private lemma satisfy_eq3_scale {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) {η : ℝ} (hη : 0 < η)
    (heq3 : SatisfiesEq3 (fun u v => η * d u v)) : SatisfiesEq3 d := by
  intro D k S T himpl m hm
  have hm' : ∀ j : Fin k, wireDot (fun u v => η * d u v) (S j) ≤ η * m := by
    intro j
    have hj : wireDot (fun u v => η * d u v) (S j) = η * wireDot d (S j) := by
      simp only [wireDot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hj]
    exact mul_le_mul_of_nonneg_left (hm j) hη.le
  have h3 := heq3 D k S T himpl (η * m) hm'
  have hD : wireDot (fun u v => η * d u v) D = η * wireDot d D := by
    simp only [wireDot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hT : treeLength (fun u v => η * d u v) T = η * treeLength d T := by
    simp only [treeLength, Finset.mul_sum]
  rw [hD, hT] at h3
  have h3' : η * wireDot d D ≤ η * (m + treeLength d T * Real.logb 2 k) := by
    linarith only [h3]
  exact le_of_mul_le_mul_left h3' hη

private lemma plane_norm_rank_ineq_7 (N : (Fin 2 → ℝ) → ℝ)
    (hNhom : ∀ (t : ℝ) (x : Fin 2 → ℝ), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : Fin 2 → ℝ, N (x + y) ≤ N x + N y)
    {p : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r)
    (heq3 : ∀ (f : Fin 8 → Fin 2 → ℝ), (∀ i, f i ∈ Metric.ball p r) →
      SatisfiesEq3 (fun i j => N (f i - f j)))
    (Xp Xm Yp Ym zp wp zm wm : Fin 2 → ℝ) {t u delta : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hdelta1 : -(t ^ 2 + u ^ 2) < delta) (hdelta2 : delta < t ^ 2 + u ^ 2) :
    t * N (Xp - Xm) + u * N (Yp - Ym) ≤
      max
        (t * (N (Xp - zp) + N (Xm - wp)) + u * (N (Yp - zp) + N (Ym - wp)) +
          Real.sqrt (t ^ 2 + u ^ 2 + delta) * N (zp - wp))
        (t * (N (Xp - zm) + N (Xm - wm)) + u * (N (Ym - zm) + N (Yp - wm)) +
          Real.sqrt (t ^ 2 + u ^ 2 - delta) * N (zm - wm)) := by
  let g : Fin 8 → Fin 2 → ℝ := ![Xp, Xm, Yp, Ym, zp, wp, zm, wm]
  let M : ℝ := 1 + ∑ i : Fin 8, ‖g i‖
  have hM : 1 ≤ M := by
    have : 0 ≤ ∑ i : Fin 8, ‖g i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [M]; linarith
  let η : ℝ := r / (2 * M)
  have hη : 0 < η := by dsimp [η]; positivity
  let f : Fin 8 → Fin 2 → ℝ := fun i => p + η • g i
  have hf_ball : ∀ i : Fin 8, f i ∈ Metric.ball p r := by
    intro i
    rw [Metric.mem_ball, dist_eq_norm, show f i - p = η • g i by dsimp [f]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos hη]
    have hgi : ‖g i‖ ≤ M := by
      have hi : ‖g i‖ ≤ ∑ j : Fin 8, ‖g j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (g j)) (Finset.mem_univ i)
      dsimp [M]; linarith
    calc η * ‖g i‖ ≤ (r / (2 * M)) * M := by gcongr
      _ = r / 2 := by field_simp [show M ≠ 0 by linarith]
      _ < r := by linarith
  have heq3_f := heq3 f hf_ball
  have hdist_f : ∀ i j : Fin 8, N (f i - f j) = η * N (g i - g j) := by
    intro i j
    have hsub : f i - f j = η • (g i - g j) := by
      dsimp [f]; rw [smul_sub]; abel
    rw [hsub, hNhom, abs_of_pos hη]
  have heq3_g : SatisfiesEq3 (fun i j => N (g i - g j)) := by
    refine satisfy_eq3_scale (fun i j => N (g i - g j)) hη ?_
    simpa [hdist_f] using heq3_f
  let T : SpanningTree (Fin 8) :=
    { root := 0
      parent := fun _ => 0
      level := fun i => if i = 0 then 0 else 1
      root_level := by simp
      parent_level := fun v hv => by simp [hv] }
  have h7 := rank_ineq_7_of_eq3 (fun i j => N (g i - g j))
    (fun i j => plane_seminorm_nonneg N hNhom hNtri _) heq3_g T 0 1 2 3 4 5 6 7
    ht hu hdelta1 hdelta2
  simpa [g] using h7

private noncomputable def planeDualNorm (N : (Fin 2 → ℝ) → ℝ) (g : Fin 2 → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin 2 → ℝ, N v ≤ 1 ∧ planeDot g v = r }

private lemma plane_dual_norm_props (N : (Fin 2 → ℝ) → ℝ)
    (hNhom : ∀ (t : ℝ) (x : Fin 2 → ℝ), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : Fin 2 → ℝ, N (x + y) ≤ N x + N y)
    (hNpos : ∀ x : Fin 2 → ℝ, N x = 0 → x = 0) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : Fin 2 → ℝ, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖) ∧
    (∀ g : Fin 2 → ℝ, ∃ v : Fin 2 → ℝ, N v ≤ 1 ∧ planeDot g v = planeDualNorm N g) ∧
    (∀ g v : Fin 2 → ℝ, |planeDot g v| ≤ planeDualNorm N g * N v) ∧
    (∀ g : Fin 2 → ℝ, 0 ≤ planeDualNorm N g) ∧
    (∀ g : Fin 2 → ℝ, planeDualNorm N g = 0 → g = 0) ∧
    (∀ (t : ℝ) (g : Fin 2 → ℝ), planeDualNorm N (t • g) = |t| * planeDualNorm N g) ∧
    (∀ g₁ g₂ : Fin 2 → ℝ,
      planeDualNorm N (g₁ + g₂) ≤ planeDualNorm N g₁ + planeDualNorm N g₂) := by
  obtain ⟨C, hC0, hClip⟩ := plane_seminorm_lipschitz N hNhom hNtri
  have hN0 : N (0 : Fin 2 → ℝ) = 0 := by simpa using hNhom 0 0
  have hcontN : Continuous N := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (C + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    calc |N y - N x| ≤ C * ‖y - x‖ := hClip y x
      _ = C * dist y x := by rw [dist_eq_norm]
      _ < C * (ε / (C + 1)) + (ε / (C + 1)) := by
            have : C * dist y x ≤ C * (ε / (C + 1)) := by gcongr
            linarith [show (0 : ℝ) < ε / (C + 1) by positivity]
      _ = ε := by field_simp
  have hS_comp : IsCompact (Metric.sphere (0 : Fin 2 → ℝ) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : Fin 2 → ℝ) 1).Nonempty := by
    refine ⟨![1, 0], ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hcontN.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h => by rw [h, norm_zero] at hu₀_norm; linarith
  have hc₁ : 0 < N u₀ :=
    lt_of_le_of_ne (plane_seminorm_nonneg N hNhom hNtri u₀)
      (fun h => hu₀_ne (hNpos u₀ h.symm))
  let c₁ : ℝ := N u₀
  let c₂ : ℝ := C + 1
  have hN_equiv : ∀ x : Fin 2 → ℝ, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hN0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
      have hmin := isMinOn_iff.mp hu₀_min _ hmem
      rw [hNhom, abs_of_pos (inv_pos.mpr hnx)] at hmin
      have hlo : c₁ * ‖x‖ ≤ N x := by
        calc c₁ * ‖x‖ = N u₀ * ‖x‖ := rfl
          _ ≤ (‖x‖⁻¹ * N x) * ‖x‖ := by gcongr
          _ = N x := by rw [mul_right_comm, inv_mul_cancel₀ hnx.ne', one_mul]
      have hhi : N x ≤ c₂ * ‖x‖ := by
        have h1 : |N x - N 0| ≤ C * ‖x - 0‖ := hClip x 0
        rw [hN0, sub_zero, sub_zero, abs_of_nonneg (plane_seminorm_nonneg N hNhom hNtri x)] at h1
        have : C * ‖x‖ ≤ (C + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
        exact h1.trans this
      exact ⟨hlo, hhi⟩
  have hball_comp : IsCompact { v : Fin 2 → ℝ | N v ≤ 1 } := by
    have hcl : IsClosed { v : Fin 2 → ℝ | N v ≤ 1 } :=
      isClosed_le hcontN continuous_const
    have hsub : { v : Fin 2 → ℝ | N v ≤ 1 } ⊆ Metric.closedBall (0 : Fin 2 → ℝ) (1 / c₁) := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := (hN_equiv v).1
      rw [le_div_iff₀ hc₁, mul_comm]
      exact h1.trans hv
    exact (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / c₁)).of_isClosed_subset hcl hsub
  have hball_ne : ({ v : Fin 2 → ℝ | N v ≤ 1 }).Nonempty :=
    ⟨0, show N 0 ≤ 1 by rw [hN0]; exact zero_le_one⟩
  have hcont_dot : ∀ g : Fin 2 → ℝ, Continuous (fun v : Fin 2 → ℝ => planeDot g v) := by
    intro g; unfold planeDot; fun_prop
  have hatt : ∀ g : Fin 2 → ℝ,
      ∃ v : Fin 2 → ℝ, N v ≤ 1 ∧ planeDot g v = planeDualNorm N g := by
    intro g
    obtain ⟨v, hv, hvmax⟩ := hball_comp.exists_isMaxOn hball_ne (hcont_dot g).continuousOn
    refine ⟨v, hv, ?_⟩
    apply le_antisymm
    · refine le_csSup ?_ ⟨v, hv, rfl⟩
      refine ⟨planeDot g v, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact isMaxOn_iff.mp hvmax w hw
    · refine csSup_le ⟨planeDot g v, ⟨v, hv, rfl⟩⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact isMaxOn_iff.mp hvmax w hw
  have hdual_nonneg : ∀ g : Fin 2 → ℝ, 0 ≤ planeDualNorm N g := by
    intro g
    obtain ⟨v, _, hveq⟩ := hatt g
    have hmem : planeDot g 0 ∈ { r : ℝ | ∃ w : Fin 2 → ℝ, N w ≤ 1 ∧ planeDot g w = r } :=
      ⟨0, by rw [hN0]; exact zero_le_one, rfl⟩
    have hbdd : BddAbove { r : ℝ | ∃ w : Fin 2 → ℝ, N w ≤ 1 ∧ planeDot g w = r } := by
      refine ⟨planeDot g v, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨w', hw', hweq⟩ := hatt g
      have : planeDot g w ≤ planeDot g v := by
        calc planeDot g w ≤ planeDualNorm N g := le_csSup ?_ ⟨w, hw, rfl⟩
          _ = planeDot g v := hveq.symm
        · refine ⟨2 * ‖g‖ * (1 / c₁), ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          have hz' : ‖z‖ ≤ 1 / c₁ := by
            rw [le_div_iff₀ hc₁, mul_comm]; exact (hN_equiv z).1.trans hz
          calc planeDot g z ≤ |planeDot g z| := le_abs_self _
            _ ≤ 2 * ‖g‖ * ‖z‖ := planeDot_le_norm g z
            _ ≤ 2 * ‖g‖ * (1 / c₁) := by gcongr
      exact this
    have h0 : planeDot g 0 ≤ planeDualNorm N g := le_csSup hbdd hmem
    simpa [planeDot] using h0
  have hcs : ∀ g v : Fin 2 → ℝ, |planeDot g v| ≤ planeDualNorm N g * N v := by
    intro g v
    by_cases hv : v = 0
    · subst hv; simp [planeDot, hN0]
    · have hNv : 0 < N v :=
        lt_of_le_of_ne (plane_seminorm_nonneg N hNhom hNtri v) (fun h => hv (hNpos v h.symm))
      let w₁ : Fin 2 → ℝ := (N v)⁻¹ • v
      let w₂ : Fin 2 → ℝ := (-(N v)⁻¹) • v
      have hw₁ : N w₁ ≤ 1 := by
        rw [hNhom, abs_of_pos (inv_pos.mpr hNv), inv_mul_cancel₀ hNv.ne']
      have hw₂ : N w₂ ≤ 1 := by
        rw [hNhom, abs_neg, abs_of_pos (inv_pos.mpr hNv), inv_mul_cancel₀ hNv.ne']
      obtain ⟨vmax, hvmax, hmaxeq⟩ := hatt g
      have hbd1 : planeDot g w₁ ≤ planeDualNorm N g := by
        have hbdd : BddAbove { r : ℝ | ∃ z : Fin 2 → ℝ, N z ≤ 1 ∧ planeDot g z = r } := by
          refine ⟨2 * ‖g‖ * (1 / c₁), ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          have hz' : ‖z‖ ≤ 1 / c₁ := by
            rw [le_div_iff₀ hc₁, mul_comm]; exact (hN_equiv z).1.trans hz
          exact (le_abs_self _).trans ((planeDot_le_norm g z).trans (by gcongr))
        exact le_csSup hbdd ⟨w₁, hw₁, rfl⟩
      have hbd2 : planeDot g w₂ ≤ planeDualNorm N g := by
        have hbdd : BddAbove { r : ℝ | ∃ z : Fin 2 → ℝ, N z ≤ 1 ∧ planeDot g z = r } := by
          refine ⟨2 * ‖g‖ * (1 / c₁), ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          have hz' : ‖z‖ ≤ 1 / c₁ := by
            rw [le_div_iff₀ hc₁, mul_comm]; exact (hN_equiv z).1.trans hz
          exact (le_abs_self _).trans ((planeDot_le_norm g z).trans (by gcongr))
        exact le_csSup hbdd ⟨w₂, hw₂, rfl⟩
      rw [planeDot_smul_right] at hbd1 hbd2
      have hle1 : planeDot g v ≤ planeDualNorm N g * N v := by
        have := mul_le_mul_of_nonneg_left hbd1 hNv.le
        rwa [← mul_assoc, mul_inv_cancel₀ hNv.ne', one_mul, mul_comm] at this
      have hle2 : -(planeDualNorm N g * N v) ≤ planeDot g v := by
        have := mul_le_mul_of_nonneg_left hbd2 hNv.le
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hNv.ne'] at this
        linarith
      exact abs_le.mpr ⟨hle2, hle1⟩
  have hdual_eq_zero : ∀ g : Fin 2 → ℝ, planeDualNorm N g = 0 → g = 0 := by
    intro g hg
    by_cases hg0 : g = 0
    · exact hg0
    · have hng : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      have hle := hcs g g
      rw [hg, zero_mul, abs_nonpos_iff] at hle
      have : planeSq g = 0 := hle
      exact absurd ((planeSq_eq_zero_iff g).mp this) hg0
  have hdual_hom : ∀ (t : ℝ) (g : Fin 2 → ℝ),
      planeDualNorm N (t • g) = |t| * planeDualNorm N g := by
    intro t g
    obtain ⟨v₁, hv₁, heq₁⟩ := hatt (t • g)
    obtain ⟨v₂, hv₂, heq₂⟩ := hatt g
    have h1 : planeDualNorm N (t • g) ≤ |t| * planeDualNorm N g := by
      rw [← heq₁, planeDot_smul_left]
      calc t * planeDot g v₁ ≤ |t * planeDot g v₁| := le_abs_self _
        _ = |t| * |planeDot g v₁| := abs_mul _ _
        _ ≤ |t| * (planeDualNorm N g * N v₁) := by gcongr; exact hcs g v₁
        _ ≤ |t| * (planeDualNorm N g * 1) := by gcongr; exact hdual_nonneg g
        _ = |t| * planeDualNorm N g := by ring
    have h2 : |t| * planeDualNorm N g ≤ planeDualNorm N (t • g) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht, ← heq₂]
        have := hcs (t • g) v₂
        rw [planeDot_smul_left, abs_mul, abs_of_nonneg ht] at this
        have hbd : t * planeDot g v₂ ≤ |t| * |planeDot g v₂| := by
          rw [abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left (le_abs_self _) ht
        calc t * planeDot g v₂ ≤ |t| * |planeDot g v₂| := hbd
          _ = |t * planeDot g v₂| := (abs_mul _ _).symm
          _ ≤ planeDualNorm N (t • g) * N v₂ := by simpa [planeDot_smul_left] using hcs (t • g) v₂
          _ ≤ planeDualNorm N (t • g) * 1 := by gcongr; exact hdual_nonneg _
          _ = planeDualNorm N (t • g) := mul_one _
      · rw [abs_of_neg ht, ← heq₂]
        have hneg_v : N (-v₂) ≤ 1 := by
          rw [← neg_one_smul ℝ v₂, hNhom, abs_neg, abs_one, one_mul]
          exact hv₂
        have hbd : (-t) * planeDot g v₂ = planeDot (t • g) (-v₂) := by
          simp only [planeDot, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
        calc (-t) * planeDot g v₂ = planeDot (t • g) (-v₂) := hbd
          _ ≤ |planeDot (t • g) (-v₂)| := le_abs_self _
          _ ≤ planeDualNorm N (t • g) * N (-v₂) := hcs _ _
          _ ≤ planeDualNorm N (t • g) * 1 := by gcongr; exact hdual_nonneg _
          _ = planeDualNorm N (t • g) := mul_one _
    exact le_antisymm h1 h2
  have hdual_tri : ∀ g₁ g₂ : Fin 2 → ℝ,
      planeDualNorm N (g₁ + g₂) ≤ planeDualNorm N g₁ + planeDualNorm N g₂ := by
    intro g₁ g₂
    obtain ⟨v, hv, hveq⟩ := hatt (g₁ + g₂)
    rw [← hveq, planeDot_add_left]
    have h1 := (le_abs_self _).trans (hcs g₁ v)
    have h2 := (le_abs_self _).trans (hcs g₂ v)
    have hn1 := hdual_nonneg g₁
    have hn2 := hdual_nonneg g₂
    nlinarith [mul_le_mul_of_nonneg_left hv hn1, mul_le_mul_of_nonneg_left hv hn2]
  exact ⟨⟨c₁, c₂, hc₁, by positivity, hN_equiv⟩, hatt, hcs, hdual_nonneg, hdual_eq_zero,
    hdual_hom, hdual_tri⟩

private lemma plane_dual_bipolar (N : (Fin 2 → ℝ) → ℝ)
    (hNhom : ∀ (t : ℝ) (x : Fin 2 → ℝ), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : Fin 2 → ℝ, N (x + y) ≤ N x + N y)
    (_ : ∀ x : Fin 2 → ℝ, N x = 0 → x = 0) (x : Fin 2 → ℝ) :
    ∃ f : Fin 2 → ℝ, planeDualNorm N f ≤ 1 ∧ planeDot f x = N x := by
  classical
  have hsub : ∀ a b : Fin 2 → ℝ, N (a + b) ≤ N a + N b := hNtri
  have hhom : ∀ (t : ℝ) (a : Fin 2 → ℝ), 0 ≤ t → N (t • a) = t * N a := fun t a ht => by
    rw [hNhom, abs_of_nonneg ht]
  let W₀ : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {x}
  let f₀ : W₀ →ₗ[ℝ] ℝ :=
    { toFun := fun y =>
        if h : ∃ t : ℝ, y.1 = t • x then Classical.choose h * N x else 0
      map_add' := fun y₁ y₂ => by
        obtain ⟨t₁, ht₁⟩ := Submodule.mem_span_singleton.mp y₁.2
        obtain ⟨t₂, ht₂⟩ := Submodule.mem_span_singleton.mp y₂.2
        have hy₁ : ∃ t : ℝ, y₁.1 = t • x := ⟨t₁, ht₁.symm⟩
        have hy₂ : ∃ t : ℝ, y₂.1 = t • x := ⟨t₂, ht₂.symm⟩
        have hy₁₂ : ∃ t : ℝ, (y₁ + y₂).1 = t • x :=
          ⟨t₁ + t₂, by rw [Submodule.coe_add, ← ht₁, ← ht₂, add_smul]⟩
        simp only [hy₁₂, hy₁, hy₂, dite_true]
        by_cases hx : x = 0
        · have hN0 : N x = 0 := by rw [hx]; simpa using hNhom 0 0
          rw [hN0]; ring
        · have uniq : ∀ a b : ℝ, a • x = b • x → a = b := fun a b hab => by
            have h0 : (a - b) • x = 0 := by rw [sub_smul, hab, sub_self]
            rcases smul_eq_zero.mp h0 with h | h
            · linarith
            · exact absurd h hx
          have h1 := uniq _ _ ((Classical.choose_spec hy₁).symm.trans ht₁.symm)
          have h2 := uniq _ _ ((Classical.choose_spec hy₂).symm.trans ht₂.symm)
          have h12 := uniq _ _ ((Classical.choose_spec hy₁₂).symm.trans
            (by rw [Submodule.coe_add, ← ht₁, ← ht₂, add_smul]))
          rw [h1, h2, h12]; ring
      map_smul' := fun r y => by
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp y.2
        have hy : ∃ s : ℝ, y.1 = s • x := ⟨t, ht.symm⟩
        have hry : ∃ s : ℝ, (r • y).1 = s • x :=
          ⟨r * t, by rw [Submodule.coe_smul, ← ht, smul_smul]⟩
        simp only [hry, hy, dite_true, RingHom.id_apply, smul_eq_mul]
        by_cases hx : x = 0
        · have hN0 : N x = 0 := by rw [hx]; simpa using hNhom 0 0
          rw [hN0]; ring
        · have uniq : ∀ a b : ℝ, a • x = b • x → a = b := fun a b hab => by
            have h0 : (a - b) • x = 0 := by rw [sub_smul, hab, sub_self]
            rcases smul_eq_zero.mp h0 with h | h
            · linarith
            · exact absurd h hx
          have h1 := uniq _ _ ((Classical.choose_spec hy).symm.trans ht.symm)
          have h2 := uniq _ _ ((Classical.choose_spec hry).symm.trans
            (by rw [Submodule.coe_smul, ← ht, smul_smul]))
          rw [h1, h2]; ring }
  have hf₀_x : ∀ t : ℝ, (∃ hy : (t • x) ∈ W₀, f₀ ⟨t • x, hy⟩ = t * N x) := by
    intro t
    have hy : (t • x) ∈ W₀ := Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
    refine ⟨hy, ?_⟩
    have hex : ∃ s : ℝ, (⟨t • x, hy⟩ : W₀).1 = s • x := ⟨t, rfl⟩
    dsimp [f₀]; rw [dif_pos hex]
    by_cases hx : x = 0
    · subst hx; have hN0 : N 0 = 0 := by simpa using hNhom 0 0
      simp [hN0]
    · have h0 : (Classical.choose hex - t) • x = 0 := by
        rw [sub_smul, ← Classical.choose_spec hex, sub_self]
      have hch := (smul_eq_zero.mp h0).resolve_right hx
      rw [sub_eq_zero.mp hch]
  have hdom₀ : ∀ y : W₀, f₀ y ≤ N y.1 := by
    intro y
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp y.2
    obtain ⟨hy, heq⟩ := hf₀_x t
    have hy_eq : y = ⟨t • x, hy⟩ := Subtype.ext ht.symm
    rw [hy_eq, heq, hNhom]
    exact mul_le_mul_of_nonneg_right (le_abs_self t) (plane_seminorm_nonneg N hNhom hNtri x)
  have extend_one : ∀ (W : Submodule ℝ (Fin 2 → ℝ)) (f : W →ₗ[ℝ] ℝ)
      (_ : ∀ y : W, f y ≤ N y.1) (w : Fin 2 → ℝ),
      ∃ f' : ↥(W ⊔ Submodule.span ℝ {w}) →ₗ[ℝ] ℝ,
        (∀ y : W, f' ⟨y.1, Submodule.mem_sup_left y.2⟩ = f y) ∧
        (∀ y : ↥(W ⊔ Submodule.span ℝ {w}), f' y ≤ N y.1) := by
    intro W f hdom w
    obtain ⟨_, c, hc⟩ := Geometry.sublinear_extension_step N hsub hhom W f hdom w
    have huniq : ∀ y₁ y₂ : W, ∀ t₁ t₂ : ℝ, y₁.1 + t₁ • w = y₂.1 + t₂ • w →
        f y₁ + t₁ * c = f y₂ + t₂ * c := by
      intro y₁ y₂ t₁ t₂ heq
      have hdiff : (y₁ - y₂ : W).1 + (t₁ - t₂) • w = 0 := by
        rw [Submodule.coe_sub, sub_smul]
        calc y₁.1 - y₂.1 + (t₁ • w - t₂ • w)
          _ = (y₁.1 + t₁ • w) - (y₂.1 + t₂ • w) := by abel
          _ = 0 := sub_eq_zero.mpr heq
      have h1 := hc (y₁ - y₂) (t₁ - t₂)
      have h2 := hc (y₂ - y₁) (t₂ - t₁)
      have hdiff2 : (y₂ - y₁ : W).1 + (t₂ - t₁) • w = 0 := by
        rw [show (y₂ - y₁ : W).1 + (t₂ - t₁) • w = -((y₁ - y₂ : W).1 + (t₁ - t₂) • w) by
          rw [Submodule.coe_sub, Submodule.coe_sub, sub_smul, sub_smul]; abel, hdiff, neg_zero]
      have hN0 : N (0 : Fin 2 → ℝ) = 0 := by simpa using hNhom 0 0
      rw [hdiff, hN0] at h1
      rw [hdiff2, hN0] at h2
      rw [map_sub] at h1 h2
      linarith
    let f' : ↥(W ⊔ Submodule.span ℝ {w}) →ₗ[ℝ] ℝ :=
      { toFun := fun z =>
          if h : ∃ p : W × ℝ, z.1 = p.1.1 + p.2 • w then
            f (Classical.choose h).1 + (Classical.choose h).2 * c
          else 0
        map_add' := fun z₁ z₂ => by
          obtain ⟨y₁, hy₁, s₁, hs₁, hsum₁⟩ := Submodule.mem_sup.mp z₁.2
          obtain ⟨t₁, ht₁⟩ := Submodule.mem_span_singleton.mp hs₁
          obtain ⟨y₂, hy₂, s₂, hs₂, hsum₂⟩ := Submodule.mem_sup.mp z₂.2
          obtain ⟨t₂, ht₂⟩ := Submodule.mem_span_singleton.mp hs₂
          have hex₁ : ∃ p : W × ℝ, z₁.1 = p.1.1 + p.2 • w :=
            ⟨(⟨y₁, hy₁⟩, t₁), by rw [← hsum₁, ← ht₁]⟩
          have hex₂ : ∃ p : W × ℝ, z₂.1 = p.1.1 + p.2 • w :=
            ⟨(⟨y₂, hy₂⟩, t₂), by rw [← hsum₂, ← ht₂]⟩
          have hex₁₂ : ∃ p : W × ℝ, (z₁ + z₂).1 = p.1.1 + p.2 • w :=
            ⟨(⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩, t₁ + t₂), by
              rw [Submodule.coe_add, Submodule.coe_add, add_smul, ← hsum₁, ← hsum₂, ← ht₁, ← ht₂]
              abel⟩
          simp only [hex₁₂, hex₁, hex₂, dite_true]
          rw [huniq (Classical.choose hex₁).1 ⟨y₁, hy₁⟩ (Classical.choose hex₁).2 t₁
              (by rw [← Classical.choose_spec hex₁, ← hsum₁, ← ht₁]),
            huniq (Classical.choose hex₂).1 ⟨y₂, hy₂⟩ (Classical.choose hex₂).2 t₂
              (by rw [← Classical.choose_spec hex₂, ← hsum₂, ← ht₂]),
            huniq (Classical.choose hex₁₂).1 (⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩)
              (Classical.choose hex₁₂).2 (t₁ + t₂)
              (by rw [← Classical.choose_spec hex₁₂, Submodule.coe_add, Submodule.coe_add,
                add_smul, ← hsum₁, ← hsum₂, ← ht₁, ← ht₂]; abel)]
          rw [map_add]; ring
        map_smul' := fun r z => by
          obtain ⟨y, hy, s, hs, hsum⟩ := Submodule.mem_sup.mp z.2
          obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hs
          have hex : ∃ p : W × ℝ, z.1 = p.1.1 + p.2 • w :=
            ⟨(⟨y, hy⟩, t), by rw [← hsum, ← ht]⟩
          have hrex : ∃ p : W × ℝ, (r • z).1 = p.1.1 + p.2 • w :=
            ⟨(r • ⟨y, hy⟩, r * t), by
              rw [Submodule.coe_smul, Submodule.coe_smul, ← hsum, ← ht, smul_add, smul_smul]⟩
          simp only [hrex, hex, dite_true, RingHom.id_apply, smul_eq_mul]
          rw [huniq (Classical.choose hex).1 ⟨y, hy⟩ (Classical.choose hex).2 t
              (by rw [← Classical.choose_spec hex, ← hsum, ← ht]),
            huniq (Classical.choose hrex).1 (r • ⟨y, hy⟩) (Classical.choose hrex).2 (r * t)
              (by rw [← Classical.choose_spec hrex, Submodule.coe_smul, Submodule.coe_smul,
                ← hsum, ← ht, smul_add, smul_smul])]
          rw [map_smul, smul_eq_mul]; ring }
    refine ⟨f', fun y => ?_, fun z => ?_⟩
    · have hex : ∃ p : W × ℝ, (⟨y.1, Submodule.mem_sup_left y.2⟩ :
          ↥(W ⊔ Submodule.span ℝ {w})).1 = p.1.1 + p.2 • w := ⟨(y, 0), by simp⟩
      dsimp [f']; rw [dif_pos hex]
      rw [huniq (Classical.choose hex).1 y (Classical.choose hex).2 0
        (by rw [← Classical.choose_spec hex]; simp)]
      simp
    · obtain ⟨y, hy, s, hs, hsum⟩ := Submodule.mem_sup.mp z.2
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hs
      have hex : ∃ p : W × ℝ, z.1 = p.1.1 + p.2 • w := ⟨(⟨y, hy⟩, t), by rw [← hsum, ← ht]⟩
      dsimp [f']; rw [dif_pos hex]
      rw [huniq (Classical.choose hex).1 ⟨y, hy⟩ (Classical.choose hex).2 t
        (by rw [← Classical.choose_spec hex, ← hsum, ← ht])]
      simpa [← hsum, ← ht] using hc ⟨y, hy⟩ t
  obtain ⟨f₁, hf₁_ext, hf₁_dom⟩ := extend_one W₀ f₀ hdom₀ ![1, 0]
  obtain ⟨f₂, hf₂_ext, hf₂_dom⟩ := extend_one _ f₁ hf₁_dom ![0, 1]
  let W₂ : Submodule ℝ (Fin 2 → ℝ) :=
    (W₀ ⊔ Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ))) ⊔
      Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ))
  have htop : W₂ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h0 : (![1, 0] : Fin 2 → ℝ) ∈ W₂ :=
      Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))
    have h1 : (![0, 1] : Fin 2 → ℝ) ∈ W₂ :=
      Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hz : z = z 0 • ![1, 0] + z 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  have he₀_mem : (![1, 0] : Fin 2 → ℝ) ∈ W₂ := by rw [htop]; trivial
  have he₁_mem : (![0, 1] : Fin 2 → ℝ) ∈ W₂ := by rw [htop]; trivial
  let f : Fin 2 → ℝ := ![f₂ ⟨![1, 0], he₀_mem⟩, f₂ ⟨![0, 1], he₁_mem⟩]
  have hf_val : ∀ z (hz : z ∈ W₂), planeDot f z = f₂ ⟨z, hz⟩ := by
    intro z hz
    have h01 : (⟨z, hz⟩ : W₂) =
        z 0 • (⟨![1, 0], he₀_mem⟩ : W₂) + z 1 • (⟨![0, 1], he₁_mem⟩ : W₂) := by
      ext i; fin_cases i <;> simp
    rw [h01, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [planeDot, f]; ring
  have hle_N : ∀ v : Fin 2 → ℝ, planeDot f v ≤ N v := by
    intro v
    have hv : v ∈ W₂ := by rw [htop]; trivial
    rw [hf_val v hv]
    exact hf₂_dom ⟨v, hv⟩
  have hf_dual : planeDualNorm N f ≤ 1 := by
    refine csSup_le ⟨planeDot f 0, ⟨0, by simp [show N 0 = 0 by simpa using hNhom 0 0], rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hle_N v).trans hv
  refine ⟨f, hf_dual, ?_⟩
  obtain ⟨hx0, hfx0⟩ := hf₀_x 1
  have hx1' : (1 : ℝ) • x ∈ W₀ ⊔ Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)) :=
    Submodule.mem_sup_left hx0
  have hx2' : (1 : ℝ) • x ∈ W₂ := Submodule.mem_sup_left hx1'
  calc planeDot f x = planeDot f ((1 : ℝ) • x) := by rw [one_smul]
    _ = f₂ ⟨(1 : ℝ) • x, hx2'⟩ := hf_val _ hx2'
    _ = f₁ ⟨(1 : ℝ) • x, hx1'⟩ := hf₂_ext ⟨(1 : ℝ) • x, hx1'⟩
    _ = f₀ ⟨(1 : ℝ) • x, hx0⟩ := hf₁_ext ⟨(1 : ℝ) • x, hx0⟩
    _ = 1 * N x := hfx0
    _ = N x := one_mul _

private def IsUniqSuppDual (N : (Fin 2 → ℝ) → ℝ) (f : Fin 2 → ℝ) : Prop :=
  planeDualNorm N f = 1 ∧
  ∃ x : Fin 2 → ℝ, N x = 1 ∧ planeDot f x = 1 ∧
    ∀ g : Fin 2 → ℝ, planeDualNorm N g ≤ 1 → planeDot g x = 1 → g = f

private lemma plane_uniq_supp_hull (N : (Fin 2 → ℝ) → ℝ)
    (hNhom : ∀ (t : ℝ) (x : Fin 2 → ℝ), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : Fin 2 → ℝ, N (x + y) ≤ N x + N y)
    (hNpos : ∀ x : Fin 2 → ℝ, N x = 0 → x = 0) :
    { g : Fin 2 → ℝ | planeDualNorm N g ≤ 1 } =
      closure (convexHull ℝ { f : Fin 2 → ℝ | IsUniqSuppDual N f }) := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hN_equiv⟩, hatt, hcs, hdual_nn, hdual_0, hdual_hom, hdual_tri⟩ :=
    plane_dual_norm_props N hNhom hNtri hNpos
  have hB_conv : Convex ℝ { g : Fin 2 → ℝ | planeDualNorm N g ≤ 1 } := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab
    calc planeDualNorm N (a • g₁ + b • g₂)
      _ ≤ planeDualNorm N (a • g₁) + planeDualNorm N (b • g₂) := hdual_tri _ _
      _ = |a| * planeDualNorm N g₁ + |b| * planeDualNorm N g₂ := by rw [hdual_hom, hdual_hom]
      _ = a * planeDualNorm N g₁ + b * planeDualNorm N g₂ := by
            rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hg₁ ha) (mul_le_mul_of_nonneg_left hg₂ hb)
      _ = 1 := by linarith
  have hB_cont : Continuous (planeDualNorm N) := by
    rw [Metric.continuous_iff]
    intro g ε hε
    have hbd : ∃ M : ℝ, 0 < M ∧ ∀ z : Fin 2 → ℝ, planeDualNorm N z ≤ M * ‖z‖ := by
      refine ⟨2 / c₁, by positivity, fun z => ?_⟩
      obtain ⟨v, hv, hveq⟩ := hatt z
      have hvnorm : ‖v‖ ≤ 1 / c₁ := by
        rw [le_div_iff₀ hc₁, mul_comm]; exact (hN_equiv v).1.trans hv
      calc planeDualNorm N z = planeDot z v := hveq.symm
        _ ≤ |planeDot z v| := le_abs_self _
        _ ≤ 2 * ‖z‖ * ‖v‖ := planeDot_le_norm z v
        _ ≤ 2 * ‖z‖ * (1 / c₁) := by gcongr
        _ = (2 / c₁) * ‖z‖ := by ring
    obtain ⟨M, hM, hMbd⟩ := hbd
    refine ⟨ε / M, by positivity, fun g' hg' => ?_⟩
    rw [Real.dist_eq]
    have h1 : planeDualNorm N g' - planeDualNorm N g ≤ planeDualNorm N (g' - g) := by
      have := hdual_tri (g' - g) g; rw [sub_add_cancel] at this; linarith
    have h2 : planeDualNorm N g - planeDualNorm N g' ≤ planeDualNorm N (g' - g) := by
      have hneg : planeDualNorm N (g - g') = planeDualNorm N (g' - g) := by
        have := hdual_hom (-1) (g' - g); simpa [neg_sub] using this
      have := hdual_tri (g - g') g'; rw [sub_add_cancel, hneg] at this; linarith
    calc |planeDualNorm N g' - planeDualNorm N g|
      _ ≤ planeDualNorm N (g' - g) := abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ M * ‖g' - g‖ := hMbd _
      _ = M * dist g' g := by rw [dist_eq_norm]
      _ < M * (ε / M) := by gcongr
      _ = ε := mul_div_cancel₀ _ hM.ne'
  have hB_closed : IsClosed { g : Fin 2 → ℝ | planeDualNorm N g ≤ 1 } :=
    isClosed_le hB_cont continuous_const
  have hB_comp : IsCompact { g : Fin 2 → ℝ | planeDualNorm N g ≤ 1 } := by
    have hsub : { g : Fin 2 → ℝ | planeDualNorm N g ≤ 1 } ⊆
        Metric.closedBall (0 : Fin 2 → ℝ) (2 * c₂) := by
      intro g hg
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hg0 : g = 0
      · subst hg0
        simp only [norm_zero, mul_nonneg_iff_of_pos_left, Nat.ofNat_pos]
        positivity
      · have hng : 0 < ‖g‖ := norm_pos_iff.mpr hg0
        have hdot := hcs g g
        have hng2 : ‖g‖ ^ 2 ≤ planeSq g := norm_sq_le_planeSq g
        have hNg : N g ≤ c₂ * ‖g‖ := (hN_equiv g).2
        have hsq : ‖g‖ ^ 2 ≤ 1 * (c₂ * ‖g‖) := by
          calc ‖g‖ ^ 2 ≤ planeSq g := hng2
            _ ≤ |planeDot g g| := le_abs_self _
            _ ≤ planeDualNorm N g * N g := hdot
            _ ≤ 1 * (c₂ * ‖g‖) :=
                  mul_le_mul hg (hN_equiv g).2 (plane_seminorm_nonneg N hNhom hNtri g) zero_le_one
        have hle : ‖g‖ ≤ c₂ := by nlinarith only [hsq, hng]
        linarith
    exact (isCompact_closedBall (0 : Fin 2 → ℝ) (2 * c₂)).of_isClosed_subset hB_closed hsub
  let S : Set (Fin 2 → ℝ) := { f : Fin 2 → ℝ | IsUniqSuppDual N f }
  have hS_symm : ∀ f ∈ S, -f ∈ S := by
    rintro f ⟨hf1, x, hxN, hfx, huniq⟩
    refine ⟨?_, -x, ?_, ?_, ?_⟩
    · have := hdual_hom (-1) f; simpa [hf1] using this
    · have := hNhom (-1) x; simpa [hxN] using this
    · simp only [planeDot, Pi.neg_apply, neg_mul, mul_neg, neg_neg]; exact hfx
    · intro g hg hgx
      have hg' : planeDualNorm N (-g) ≤ 1 := by
        rw [← neg_one_smul ℝ g, hdual_hom, abs_neg, abs_one, one_mul]; exact hg
      have hgx' : planeDot (-g) x = 1 := by
        simpa [planeDot, Pi.neg_apply] using hgx
      have heq := huniq (-g) hg' hgx'
      simpa using congrArg Neg.neg heq
  have hB_max_eq : ∀ y : Fin 2 → ℝ, ∀ f ∈ { g : Fin 2 → ℝ | planeDualNorm N g ≤ 1 },
      (∀ g, planeDualNorm N g ≤ 1 → planeDot g y ≤ planeDot f y) → planeDot f y = N y := by
    intro y f hf hmax
    obtain ⟨h, hhB, hhy⟩ := plane_dual_bipolar N hNhom hNtri hNpos y
    have h1 : N y ≤ planeDot f y := hhy ▸ hmax h hhB
    have h2 : planeDot f y ≤ N y := by
      calc planeDot f y ≤ |planeDot f y| := le_abs_self _
        _ ≤ planeDualNorm N f * N y := hcs f y
        _ ≤ 1 * N y :=
          mul_le_mul hf (le_refl (N y)) (plane_seminorm_nonneg N hNhom hNtri y) zero_le_one
        _ = N y := one_mul _
    exact le_antisymm h2 h1
  have hquad_supp : ∀ (x₀ : Fin 2 → ℝ) (g₀ : Fin 2 → ℝ) (R : ℝ),
      planeDualNorm N g₀ ≤ 1 → 0 < R → 0 < 2 * R * planeDot x₀ g₀ + planeSq g₀ →
      ∃ f₀ ∈ S, 2 * R * planeDot x₀ g₀ + planeSq g₀ ≤ 2 * R * planeDot x₀ f₀ + planeSq f₀ := by
    intro x₀ g₀ R hg₀ hR hpos0
    let F : (Fin 2 → ℝ) → ℝ := fun g => 2 * R * planeDot x₀ g + planeSq g
    have hFcont : Continuous F := by
      simp only [F, planeSq, planeDot]; fun_prop
    obtain ⟨f₀, hf₀B, hf₀max⟩ :=
      hB_comp.exists_isMaxOn ⟨g₀, hg₀⟩ hFcont.continuousOn
    have hmax_ge : 2 * R * planeDot x₀ g₀ + planeSq g₀ ≤ F f₀ :=
      isMaxOn_iff.mp hf₀max g₀ hg₀
    have hFpos : 0 < F f₀ := hpos0.trans_le hmax_ge
    let y' : Fin 2 → ℝ := R • x₀ + f₀
    have hkey : ∀ g : Fin 2 → ℝ, planeDualNorm N g ≤ 1 →
        2 * planeDot g y' + planeSq (g - f₀) ≤ 2 * planeDot f₀ y' := by
      intro g hg
      have hle : F g ≤ F f₀ := isMaxOn_iff.mp hf₀max g hg
      have hid : 2 * planeDot g y' + planeSq (g - f₀) - 2 * planeDot f₀ y' = F g - F f₀ := by
        simp only [F, y', planeDot, planeSq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      linarith only [hle, hid]
    have hdot_pos : 0 < planeDot f₀ y' := by
      have hid : 2 * planeDot f₀ y' = F f₀ + planeSq f₀ := by
        simp only [F, y', planeDot, planeSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      linarith only [hFpos, planeSq_nonneg f₀, hid]
    have hy'0 : y' ≠ 0 := fun h => by
      rw [h] at hdot_pos; simp [planeDot] at hdot_pos
    have hNy' : 0 < N y' :=
      lt_of_le_of_ne (plane_seminorm_nonneg N hNhom hNtri y') (fun h => hy'0 (hNpos y' h.symm))
    have hf₀_dual : planeDualNorm N f₀ = 1 := by
      by_contra hne
      have hlt1 : planeDualNorm N f₀ < 1 := lt_of_le_of_ne hf₀B hne
      have hf₀0 : f₀ ≠ 0 := fun h => by
        rw [h] at hdot_pos; simp [planeDot] at hdot_pos
      have hdpos : 0 < planeDualNorm N f₀ :=
        lt_of_le_of_ne (hdual_nn f₀) (fun h => hf₀0 (hdual_0 f₀ h.symm))
      let f' := (planeDualNorm N f₀)⁻¹ • f₀
      have hf'B : planeDualNorm N f' ≤ 1 := by
        rw [hdual_hom, abs_of_pos (inv_pos.mpr hdpos), inv_mul_cancel₀ hdpos.ne']
      have h1 := hkey f' hf'B
      rw [planeDot_smul_left] at h1
      have hinv1 : 1 < (planeDualNorm N f₀)⁻¹ := (one_lt_inv₀ hdpos).mpr hlt1
      have := planeSq_nonneg (f' - f₀)
      nlinarith only [h1, hinv1, hdot_pos, this]
    let x' := (N y')⁻¹ • y'
    have hx'N : N x' = 1 := by
      rw [hNhom, abs_of_pos (inv_pos.mpr hNy'), inv_mul_cancel₀ hNy'.ne']
    have hmax_f₀ : ∀ g : Fin 2 → ℝ, planeDualNorm N g ≤ 1 → planeDot g y' ≤ planeDot f₀ y' := by
      intro g hg
      have := hkey g hg
      linarith only [this, planeSq_nonneg (g - f₀)]
    have hfx' : planeDot f₀ x' = 1 := by
      rw [planeDot_smul_right, hB_max_eq y' f₀ hf₀B hmax_f₀, inv_mul_cancel₀ hNy'.ne']
    refine ⟨f₀, ⟨hf₀_dual, x', hx'N, hfx', fun g hg hgx => ?_⟩, hmax_ge⟩
    have hgy' : planeDot g y' = planeDot f₀ y' := by
      have hg1 : planeDot g x' = 1 := hgx
      rw [planeDot_smul_right] at hg1 hfx'
      have h1 : (N y')⁻¹ * planeDot g y' = (N y')⁻¹ * planeDot f₀ y' := hg1.trans hfx'.symm
      exact mul_left_cancel₀ (inv_ne_zero hNy'.ne') h1
    have hsq0 : planeSq (g - f₀) = 0 := by
      have := hkey g hg
      rw [hgy'] at this
      linarith only [this, planeSq_nonneg (g - f₀)]
    exact sub_eq_zero.mp ((planeSq_eq_zero_iff (g - f₀)).mp hsq0)
  have hS_ne : S.Nonempty := by
    let e : Fin 2 → ℝ := ![1, 0]
    have he0 : e ≠ 0 := by
      intro h; have := congrFun h 0; simp [e] at this
    have hNe : 0 < N e :=
      lt_of_le_of_ne (plane_seminorm_nonneg N hNhom hNtri e) (fun h => he0 (hNpos e h.symm))
    obtain ⟨g₁, hg₁B, hg₁e⟩ := plane_dual_bipolar N hNhom hNtri hNpos e
    have hpos0 : 0 < 2 * (1 : ℝ) * planeDot e g₁ + planeSq g₁ := by
      rw [planeDot_comm, hg₁e]
      linarith only [hNe, planeSq_nonneg g₁]
    obtain ⟨f₀, hf₀S, _⟩ := hquad_supp e g₁ 1 hg₁B one_pos hpos0
    exact ⟨f₀, hf₀S⟩
  have hzero_K : (0 : Fin 2 → ℝ) ∈ closure (convexHull ℝ S) := by
    obtain ⟨f₀, hf₀S⟩ := hS_ne
    apply subset_closure
    have hmem : (1 / 2 : ℝ) • f₀ + (1 / 2 : ℝ) • (-f₀) ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S) (subset_convexHull ℝ S hf₀S)
        (subset_convexHull ℝ S (hS_symm f₀ hf₀S)) (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg, add_neg_cancel] using hmem
  have hsub : S ⊆ { g : Fin 2 → ℝ | planeDualNorm N g ≤ 1 } := fun f hf => hf.1.le
  refine Set.Subset.antisymm ?_ (closure_minimal (convexHull_min hsub hB_conv) hB_closed)
  intro g₀ hg₀
  by_contra hg₀_not
  let K := closure (convexHull ℝ S)
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ S).closure
  have hK_cl : IsClosed K := isClosed_closure
  obtain ⟨φ, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed hK_conv hK_cl hg₀_not
  let x : Fin 2 → ℝ := ![-φ (Pi.single 0 1), -φ (Pi.single 1 1)]
  have hφ_eq : ∀ g : Fin 2 → ℝ, planeDot x g = -φ g := by
    intro g
    have hg_dec : g = g 0 • Pi.single 0 1 + g 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hg_dec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [planeDot, x, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hsep : ∀ f ∈ K, planeDot x f < -u ∧ -u < planeDot x g₀ := fun f hf => by
    rw [hφ_eq, hφ_eq]; exact ⟨by linarith [hgt f hf], by linarith [hlt]⟩
  have h0_lt : 0 < -u := by
    have := (hsep 0 hzero_K).1
    simpa [planeDot] using this
  have hx_g₀ : -u < planeDot x g₀ := (hsep 0 hzero_K).2
  have hgap : 0 < planeDot x g₀ - (-u) := by linarith
  let R : ℝ := (8 * c₂ ^ 2 + 1) / (2 * (planeDot x g₀ - (-u))) + 1
  have hR : 0 < R := by positivity
  have hpos0 : 0 < 2 * R * planeDot x g₀ + planeSq g₀ := by
    have := planeSq_nonneg g₀
    nlinarith only [h0_lt, hx_g₀, hR, this]
  obtain ⟨f₀, hf₀S, hmax_ge⟩ := hquad_supp x g₀ R hg₀ hR hpos0
  have hf₀B : planeDualNorm N f₀ ≤ 1 := hf₀S.1.le
  have hnorm_bd : ∀ g : Fin 2 → ℝ, planeDualNorm N g ≤ 1 → planeSq g ≤ 2 * (2 * c₂) ^ 2 := by
    intro g hg
    have hg2 := hB_comp.isBounded
    by_cases hg_0 : g = 0
    · subst hg_0
      simp only [planeSq, planeDot, Pi.zero_apply, mul_zero, add_zero, mul_nonneg_iff_of_pos_left,
        Nat.ofNat_pos]
      positivity
    · have hng : 0 < ‖g‖ := norm_pos_iff.mpr hg_0
      have hdot := hcs g g
      have hng2 : ‖g‖ ^ 2 ≤ planeSq g := norm_sq_le_planeSq g
      have hNg : N g ≤ c₂ * ‖g‖ := (hN_equiv g).2
      have hsq : ‖g‖ ^ 2 ≤ 1 * (c₂ * ‖g‖) := by
        calc ‖g‖ ^ 2 ≤ planeSq g := hng2
          _ ≤ |planeDot g g| := le_abs_self _
          _ ≤ planeDualNorm N g * N g := hdot
          _ ≤ 1 * (c₂ * ‖g‖) := by gcongr; exact plane_seminorm_nonneg N hNhom hNtri g
      have hle : ‖g‖ ≤ c₂ := by nlinarith only [hsq, hng]
      calc planeSq g ≤ 2 * ‖g‖ ^ 2 := planeSq_le_two_norm_sq g
        _ ≤ 2 * c₂ ^ 2 := by gcongr
        _ ≤ 2 * (2 * c₂) ^ 2 := by nlinarith [sq_nonneg c₂]
  have hsq_f₀ : planeSq f₀ ≤ 8 * c₂ ^ 2 := by
    have := hnorm_bd f₀ hf₀B; linarith
  have hR_ge : (8 * c₂ ^ 2 + 1) / (2 * (planeDot x g₀ - (-u))) < R := by linarith
  have hdiff_bd : 2 * R * (planeDot x g₀ - planeDot x f₀) ≤ planeSq f₀ - planeSq g₀ := by
    linarith only [hmax_ge]
  have hf₀_K : f₀ ∈ K := subset_closure (subset_convexHull ℝ S hf₀S)
  have hf₀_sep : planeDot x f₀ < -u := (hsep f₀ hf₀_K).1
  have h1 : 2 * R * (planeDot x g₀ - (-u)) < 2 * R * (planeDot x g₀ - planeDot x f₀) := by
    nlinarith only [hR, hf₀_sep]
  have h2 : 8 * c₂ ^ 2 + 1 < 2 * R * (planeDot x g₀ - (-u)) := by
    have hmul := (div_lt_iff₀ (by linarith only [hgap])).mp hR_ge
    linarith only [hmul]
  linarith only [h1, h2, hdiff_bd, hsq_f₀, planeSq_nonneg g₀]

private lemma plane_dual_par_on_uniq_supp (N : (Fin 2 → ℝ) → ℝ)
    (hNhom : ∀ (t : ℝ) (x : Fin 2 → ℝ), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : Fin 2 → ℝ, N (x + y) ≤ N x + N y)
    (hNpos : ∀ x : Fin 2 → ℝ, N x = 0 → x = 0)
    {p : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r)
    (heq3 : ∀ (f : Fin 8 → Fin 2 → ℝ), (∀ i, f i ∈ Metric.ball p r) →
      SatisfiesEq3 (fun i j => N (f i - f j)))
    {f g : Fin 2 → ℝ} (hf : IsUniqSuppDual N f) (hg : IsUniqSuppDual N g)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    planeDualNorm N (t • f + u • g) ^ 2 + planeDualNorm N (t • f - u • g) ^ 2 ≤
      2 * (t ^ 2 + u ^ 2) := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hN_equiv⟩, hatt, hcs, hdual_nn, _, hdual_hom, hdual_tri⟩ :=
    plane_dual_norm_props N hNhom hNtri hNpos
  obtain ⟨hf1, x, hxN, hfx, hxf_uniq⟩ := hf
  obtain ⟨hg1, y, hyN, hgy, hyg_uniq⟩ := hg
  let A_pos : ℝ := planeDualNorm N (t • f + u • g)
  let A_neg : ℝ := planeDualNorm N (t • f - u • g)
  have hAp : 0 ≤ A_pos := hdual_nn _
  have hAn : 0 ≤ A_neg := hdual_nn _
  have hApu : A_pos ≤ t + u := by
    calc A_pos ≤ planeDualNorm N (t • f) + planeDualNorm N (u • g) := hdual_tri _ _
      _ = |t| * planeDualNorm N f + |u| * planeDualNorm N g := by rw [hdual_hom, hdual_hom]
      _ = t + u := by rw [abs_of_pos ht, abs_of_pos hu, hf1, hg1]; ring
  have hAnu : A_neg ≤ t + u := by
    have hneg : planeDualNorm N (-(u • g)) = u := by
      rw [← neg_one_smul ℝ (u • g), hdual_hom, abs_neg, abs_one, one_mul, hdual_hom,
        abs_of_pos hu, hg1, mul_one]
    calc A_neg = planeDualNorm N (t • f + -(u • g)) := by dsimp [A_neg]; rw [sub_eq_add_neg]
      _ ≤ planeDualNorm N (t • f) + planeDualNorm N (-(u • g)) := hdual_tri _ _
      _ = t + u := by rw [hdual_hom, abs_of_pos ht, hf1, mul_one, hneg]
  refine (@Geometry.rank_ineq_7_implies_dual_parallelogram (Fin 2 → ℝ) _ _).1
    ht hu hAp hAn hApu hAnu ?_
  intro delta hdelta1 hdelta2 ⟨hltp, hltn⟩
  obtain ⟨vp, hvpN, hvpeq⟩ := hatt (t • f + u • g)
  obtain ⟨vn, hvnN, hvneq⟩ := hatt (t • f - u • g)
  have hB_comp : IsCompact { h : Fin 2 → ℝ | planeDualNorm N h ≤ 1 } := by
    have hB_cont : Continuous (planeDualNorm N) := by
      rw [Metric.continuous_iff]
      intro a ε hε
      have hbd : ∀ z : Fin 2 → ℝ, planeDualNorm N z ≤ (2 / c₁) * ‖z‖ := by
        intro z
        obtain ⟨v, hv, hveq⟩ := hatt z
        have hvnorm : ‖v‖ ≤ 1 / c₁ := by
          rw [le_div_iff₀ hc₁, mul_comm]; exact (hN_equiv v).1.trans hv
        calc planeDualNorm N z = planeDot z v := hveq.symm
          _ ≤ |planeDot z v| := le_abs_self _
          _ ≤ 2 * ‖z‖ * ‖v‖ := planeDot_le_norm z v
          _ ≤ 2 * ‖z‖ * (1 / c₁) := by gcongr
          _ = (2 / c₁) * ‖z‖ := by ring
      refine ⟨ε / (2 / c₁ + 1), by positivity, fun b hb => ?_⟩
      rw [Real.dist_eq]
      have h1 : planeDualNorm N b - planeDualNorm N a ≤ planeDualNorm N (b - a) := by
        have := hdual_tri (b - a) a; rw [sub_add_cancel] at this; linarith
      have h2 : planeDualNorm N a - planeDualNorm N b ≤ planeDualNorm N (b - a) := by
        have hn : planeDualNorm N (a - b) = planeDualNorm N (b - a) := by
          have := hdual_hom (-1) (b - a); simpa [neg_sub] using this
        have := hdual_tri (a - b) b; rw [sub_add_cancel, hn] at this; linarith
      calc |planeDualNorm N b - planeDualNorm N a|
        _ ≤ planeDualNorm N (b - a) := abs_le.mpr ⟨by linarith, by linarith⟩
        _ ≤ (2 / c₁) * ‖b - a‖ := hbd _
        _ < (2 / c₁ + 1) * (ε / (2 / c₁ + 1)) := by
              rw [← dist_eq_norm]
              nlinarith [show (0 : ℝ) ≤ dist b a by exact dist_nonneg,
                show (0 : ℝ) < 2 / c₁ + 1 by positivity]
        _ = ε := by field_simp
    have hcl : IsClosed { h : Fin 2 → ℝ | planeDualNorm N h ≤ 1 } :=
      isClosed_le hB_cont continuous_const
    have hsub : { h : Fin 2 → ℝ | planeDualNorm N h ≤ 1 } ⊆
        Metric.closedBall (0 : Fin 2 → ℝ) (2 * c₂) := by
      intro h hh
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hh0 : h = 0
      · subst hh0; rw [norm_zero]; positivity
      · have hnh : 0 < ‖h‖ := norm_pos_iff.mpr hh0
        have hsq : ‖h‖ ^ 2 ≤ 1 * (c₂ * ‖h‖) := by
          calc ‖h‖ ^ 2 ≤ planeSq h := norm_sq_le_planeSq h
            _ ≤ |planeDot h h| := le_abs_self _
            _ ≤ planeDualNorm N h * N h := hcs h h
            _ ≤ 1 * (c₂ * ‖h‖) :=
                  mul_le_mul hh (hN_equiv h).2 (plane_seminorm_nonneg N hNhom hNtri h) zero_le_one
        have hle : ‖h‖ ≤ c₂ := by nlinarith only [hsq, hnh]
        linarith
    exact (isCompact_closedBall (0 : Fin 2 → ℝ) (2 * c₂)).of_isClosed_subset hcl hsub
  have hderiv : ∀ (f₀ x₀ v : Fin 2 → ℝ), N x₀ = 1 → planeDot f₀ x₀ = 1 →
      (∀ h, planeDualNorm N h ≤ 1 → planeDot h x₀ = 1 → h = f₀) →
      ∀ ε : ℝ, 0 < ε → ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ →
        N (x₀ - η • v) ≤ 1 - η * (planeDot f₀ v - ε) := by
    intro f₀ x₀ v hx₀ hf₀x huniq ε hε
    have hclose : ∃ δ₀ > 0, ∀ h : Fin 2 → ℝ, planeDualNorm N h ≤ 1 →
        1 - δ₀ ≤ planeDot h x₀ → |planeDot h v - planeDot f₀ v| ≤ ε := by
      by_contra hnot
      push Not at hnot
      have hseq : ∀ n : ℕ, ∃ h : Fin 2 → ℝ, planeDualNorm N h ≤ 1 ∧
          1 - (1 / ((n : ℝ) + 1)) ≤ planeDot h x₀ ∧ ε < |planeDot h v - planeDot f₀ v| :=
        fun n => hnot (1 / ((n : ℝ) + 1)) (by positivity)
      choose hs hB hdot_lo hfar using hseq
      obtain ⟨hlim, hlimB, φ, hφ_mono, hφ_lim⟩ := hB_comp.isSeqCompact hB
      have hcont_x₀ : Continuous (fun h : Fin 2 → ℝ => planeDot h x₀) := by
        unfold planeDot; fun_prop
      have hcont_v : Continuous (fun h : Fin 2 → ℝ => planeDot h v) := by
        unfold planeDot; fun_prop
      have h1 : 1 ≤ planeDot hlim x₀ := by
        have htend : Filter.Tendsto (fun k => planeDot (hs (φ k)) x₀) Filter.atTop
            (nhds (planeDot hlim x₀)) :=
          (hcont_x₀.continuousAt).tendsto.comp hφ_lim
        have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - (1 / ((φ k : ℝ) + 1))) Filter.atTop
            (nhds (1 : ℝ)) := by
          have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop
              (nhds (0 : ℝ)) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        exact le_of_tendsto_of_tendsto' hinv htend (fun k => hdot_lo (φ k))
      have h2 : planeDot hlim x₀ ≤ 1 := by
        calc planeDot hlim x₀ ≤ |planeDot hlim x₀| := le_abs_self _
          _ ≤ planeDualNorm N hlim * N x₀ := hcs hlim x₀
          _ ≤ 1 * 1 :=
              mul_le_mul hlimB hx₀.le (plane_seminorm_nonneg N hNhom hNtri x₀) zero_le_one
          _ = 1 := one_mul 1
      have heq : hlim = f₀ := huniq hlim hlimB (le_antisymm h2 h1)
      have hfar_lim : ε ≤ |planeDot hlim v - planeDot f₀ v| := by
        have htend : Filter.Tendsto (fun k => |planeDot (hs (φ k)) v - planeDot f₀ v|)
            Filter.atTop (nhds |planeDot hlim v - planeDot f₀ v|) :=
          ((hcont_v.sub continuous_const).abs.continuousAt).tendsto.comp hφ_lim
        exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k => (hfar (φ k)).le)
      rw [heq, sub_self, abs_zero] at hfar_lim
      linarith only [hε, hfar_lim]
    obtain ⟨δ₀, hδ₀, hcl⟩ := hclose
    have hnv_nn : 0 ≤ N v := plane_seminorm_nonneg N hNhom hNtri v
    refine ⟨δ₀ / (2 * (N v + 1)), by positivity, fun η hη0 hηle => ?_⟩
    obtain ⟨h, hhB, hheq⟩ := plane_dual_bipolar N hNhom hNtri hNpos (x₀ - η • v)
    have hN_nonneg : 0 ≤ N (x₀ - η • v) := plane_seminorm_nonneg N hNhom hNtri _
    have hdot_x₀ : 1 - δ₀ ≤ planeDot h x₀ := by
      have h1 : N (x₀ - η • v) ≤ 1 + η * N v := by
        calc N (x₀ - η • v) = N (x₀ + (-η) • v) := by rw [sub_eq_add_neg, neg_smul]
          _ ≤ N x₀ + N ((-η) • v) := hNtri _ _
          _ = 1 + η * N v := by rw [hx₀, hNhom, abs_neg, abs_of_pos hη0]
      have hdot_bd : planeDot h x₀ - η * planeDot h v = N (x₀ - η • v) := by
        rw [← hheq, planeDot_sub_right, planeDot_smul_right]
      have h2 : N x₀ - N (η • v) ≤ N (x₀ - η • v) := by
        have := hNtri (x₀ - η • v) (η • v)
        rw [sub_add_cancel] at this; linarith
      have h3 : 1 - η * N v ≤ planeDot h x₀ - η * planeDot h v := by
        rw [hNhom, abs_of_pos hη0, hx₀] at h2; linarith
      have h4 : -(η * N v) ≤ η * planeDot h v := by
        have hneg : -(planeDot h v) ≤ N v := by
          calc -(planeDot h v) ≤ |planeDot h v| := neg_le_abs _
            _ ≤ planeDualNorm N h * N v := hcs h v
            _ ≤ 1 * N v := mul_le_mul_of_nonneg_right hhB hnv_nn
            _ = N v := one_mul _
        nlinarith [mul_le_mul_of_nonneg_left hneg hη0.le]
      have h5 : 2 * η * (N v + 1) ≤ δ₀ := by
        have hpos : 0 < 2 * (N v + 1) := by positivity
        calc 2 * η * (N v + 1) = η * (2 * (N v + 1)) := by ring
          _ ≤ (δ₀ / (2 * (N v + 1))) * (2 * (N v + 1)) := by gcongr
          _ = δ₀ := div_mul_cancel₀ _ hpos.ne'
      linarith only [h3, h4, h5, hη0]
    have herr := abs_le.mp (hcl h hhB hdot_x₀)
    have hdot_x₀_le : planeDot h x₀ ≤ 1 := by
      calc planeDot h x₀ ≤ |planeDot h x₀| := le_abs_self _
        _ ≤ planeDualNorm N h * N x₀ := hcs h x₀
        _ ≤ 1 * 1 := mul_le_mul hhB hx₀.le (plane_seminorm_nonneg N hNhom hNtri x₀) zero_le_one
        _ = 1 := one_mul 1
    calc N (x₀ - η • v) = planeDot h (x₀ - η • v) := hheq.symm
      _ = planeDot h x₀ - η * planeDot h v := by
            rw [planeDot_sub_right, planeDot_smul_right]
      _ ≤ 1 - η * (planeDot f₀ v - ε) := by nlinarith only [hdot_x₀_le, herr.1, hη0]
  let ε₁ : ℝ := A_pos - Real.sqrt (t ^ 2 + u ^ 2 + delta)
  let ε₂ : ℝ := A_neg - Real.sqrt (t ^ 2 + u ^ 2 - delta)
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; linarith
  have hε₂ : 0 < ε₂ := by dsimp [ε₂]; linarith
  let ε : ℝ := min ε₁ ε₂ / (2 * (t + u))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨η₁, hη₁, hd1⟩ := hderiv f x vp hxN hfx hxf_uniq ε hε
  obtain ⟨η₂, hη₂, hd2⟩ := hderiv g y vp hyN hgy hyg_uniq ε hε
  obtain ⟨η₃, hη₃, hd3⟩ := hderiv f x vn hxN hfx hxf_uniq ε hε
  obtain ⟨η₄, hη₄, hd4⟩ := hderiv g y (-vn) hyN hgy hyg_uniq ε hε
  let η : ℝ := min (min η₁ η₂) (min η₃ η₄)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄)
  have h1 := hd1 η hη (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 := hd2 η hη (le_trans (min_le_left _ _) (min_le_right _ _))
  have h3 := hd3 η hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 := hd4 η hη (le_trans (min_le_right _ _) (min_le_right _ _))
  have h7 := plane_norm_rank_ineq_7 N hNhom hNtri hr heq3
    x (-x) y (-y) (η • vp) (-(η • vp)) (η • vn) (-(η • vn)) ht hu hdelta1 hdelta2
  have hsymm : ∀ a b : Fin 2 → ℝ, N (-a - (-b)) = N (a - b) := fun a b => by
    have : -a - (-b) = (-1 : ℝ) • (a - b) := by
      ext i; fin_cases i <;> simp <;> ring
    rw [this, hNhom, abs_neg, abs_one, one_mul]
  have hxx : N (x - (-x)) = 2 := by
    have : x - (-x) = (2 : ℝ) • x := by ext i; fin_cases i <;> simp <;> ring
    rw [this, hNhom, abs_two, hxN, mul_one]
  have hyy : N (y - (-y)) = 2 := by
    have : y - (-y) = (2 : ℝ) • y := by ext i; fin_cases i <;> simp <;> ring
    rw [this, hNhom, abs_two, hyN, mul_one]
  have hzpwp : N (η • vp - (-(η • vp))) ≤ 2 * η := by
    have : η • vp - (-(η • vp)) = (2 * η) • vp := by
      ext i; fin_cases i <;> simp <;> ring
    have h2η : 0 ≤ 2 * η := by linarith
    rw [this, hNhom, abs_of_nonneg h2η]
    exact (mul_le_mul_of_nonneg_left hvpN h2η).trans_eq (mul_one _)
  have hzmwm : N (η • vn - (-(η • vn))) ≤ 2 * η := by
    have : η • vn - (-(η • vn)) = (2 * η) • vn := by
      ext i; fin_cases i <;> simp <;> ring
    have h2η : 0 ≤ 2 * η := by linarith
    rw [this, hNhom, abs_of_nonneg h2η]
    exact (mul_le_mul_of_nonneg_left hvnN h2η).trans_eq (mul_one _)
  have hneg_y : N (-y - η • vn) = N (y - η • (-vn)) := by
    have : -y - η • vn = (-1 : ℝ) • (y - η • (-vn)) := by
      ext i; fin_cases i <;> simp <;> ring
    rw [this, hNhom, abs_neg, abs_one, one_mul]
  have hpos_y : N (y - (-(η • vn))) = N (y - η • (-vn)) := by
    congr 1; ext i; fin_cases i <;> simp
  have hrhs1 : t * (N (x - η • vp) + N (-x - (-(η • vp)))) +
      u * (N (y - η • vp) + N (-y - (-(η • vp)))) +
      Real.sqrt (t ^ 2 + u ^ 2 + delta) * N (η • vp - (-(η • vp))) < 2 * (t + u) := by
    rw [hsymm x (η • vp), hsymm y (η • vp)]
    have hdot_p : t * planeDot f vp + u * planeDot g vp = A_pos := by
      dsimp [A_pos]; rw [← hvpeq, planeDot_add_left, planeDot_smul_left, planeDot_smul_left]
    have hsr : Real.sqrt (t ^ 2 + u ^ 2 + delta) * N (η • vp - (-(η • vp))) ≤
        Real.sqrt (t ^ 2 + u ^ 2 + delta) * (2 * η) :=
      mul_le_mul_of_nonneg_left hzpwp (Real.sqrt_nonneg _)
    have heps : 2 * (t + u) * ε ≤ ε₁ := by
      have : 2 * (t + u) * ε = min ε₁ ε₂ := by
        dsimp [ε]; field_simp [show t + u ≠ 0 by linarith]
      linarith [this, min_le_left ε₁ ε₂]
    have ht1 : 2 * t * N (x - η • vp) ≤ 2 * t - 2 * t * η * planeDot f vp + 2 * t * η * ε := by
      nlinarith only [h1, ht]
    have hu1 : 2 * u * N (y - η • vp) ≤ 2 * u - 2 * u * η * planeDot g vp + 2 * u * η * ε := by
      nlinarith only [h2, hu]
    have hdot_mul : t * η * planeDot f vp + u * η * planeDot g vp = η * A_pos := by
      calc t * η * planeDot f vp + u * η * planeDot g vp
        _ = η * (t * planeDot f vp + u * planeDot g vp) := by ring
        _ = η * A_pos := by rw [hdot_p]
    have hηε : 2 * η * ((t + u) * ε) ≤ η * ε₁ := by nlinarith only [heps, hη]
    have hη_ε₁ : η * ε₁ = η * A_pos - η * Real.sqrt (t ^ 2 + u ^ 2 + delta) := by
      dsimp [ε₁]; ring
    have hηpos : 0 < η * ε₁ := mul_pos hη hε₁
    linarith only [ht1, hu1, hdot_mul, hsr, hηε, hη_ε₁, hηpos]
  have hrhs2 : t * (N (x - η • vn) + N (-x - (-(η • vn)))) +
      u * (N (-y - η • vn) + N (y - (-(η • vn)))) +
      Real.sqrt (t ^ 2 + u ^ 2 - delta) * N (η • vn - (-(η • vn))) < 2 * (t + u) := by
    rw [hsymm x (η • vn), hneg_y, hpos_y]
    have hdot_n : t * planeDot f vn + u * planeDot g (-vn) = A_neg := by
      dsimp [A_neg]; rw [← hvneq, planeDot_sub_left, planeDot_smul_left, planeDot_smul_left]
      simp only [planeDot, Pi.neg_apply, mul_neg]; ring
    have hsr : Real.sqrt (t ^ 2 + u ^ 2 - delta) * N (η • vn - (-(η • vn))) ≤
        Real.sqrt (t ^ 2 + u ^ 2 - delta) * (2 * η) :=
      mul_le_mul_of_nonneg_left hzmwm (Real.sqrt_nonneg _)
    have heps : 2 * (t + u) * ε ≤ ε₂ := by
      have : 2 * (t + u) * ε = min ε₁ ε₂ := by
        dsimp [ε]; field_simp [show t + u ≠ 0 by linarith]
      linarith [this, min_le_right ε₁ ε₂]
    have ht1 : 2 * t * N (x - η • vn) ≤ 2 * t - 2 * t * η * planeDot f vn + 2 * t * η * ε := by
      nlinarith only [h3, ht]
    have hu1 : 2 * u * N (y - η • (-vn)) ≤
        2 * u - 2 * u * η * planeDot g (-vn) + 2 * u * η * ε := by
      nlinarith only [h4, hu]
    have hdot_mul : t * η * planeDot f vn + u * η * planeDot g (-vn) = η * A_neg := by
      calc t * η * planeDot f vn + u * η * planeDot g (-vn)
        _ = η * (t * planeDot f vn + u * planeDot g (-vn)) := by ring
        _ = η * A_neg := by rw [hdot_n]
    have hηε : 2 * η * ((t + u) * ε) ≤ η * ε₂ := by nlinarith only [heps, hη]
    have hη_ε₂ : η * ε₂ = η * A_neg - η * Real.sqrt (t ^ 2 + u ^ 2 - delta) := by
      dsimp [ε₂]; ring
    have hηpos : 0 < η * ε₂ := mul_pos hη hε₂
    linarith only [ht1, hu1, hdot_mul, hsr, hηε, hη_ε₂, hηpos]
  rw [hxx, hyy] at h7
  linarith [lt_of_le_of_lt h7 (max_lt hrhs1 hrhs2)]

/-- A real seminorm on `ℝ²` obeying eq. `(3)` on an open ball satisfies the parallelogram
identity (`geometry.md §4`). -/
theorem normed_plane_eq3_implies_inner_product (N : (Fin 2 → ℝ) → ℝ)
    (_hN0 : N 0 = 0)
    (hNhom : ∀ (t : ℝ) (x : Fin 2 → ℝ), N (t • x) = |t| * N x)
    (hNtri : ∀ x y : Fin 2 → ℝ, N (x + y) ≤ N x + N y)
    {p : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r)
    (heq3 : ∀ (f : Fin 8 → Fin 2 → ℝ), (∀ i, f i ∈ Metric.ball p r) →
      SatisfiesEq3 (fun i j => N (f i - f j))) :
    ∀ x y : Fin 2 → ℝ, N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * N x ^ 2 + 2 * N y ^ 2 := by
  by_cases hpos : ∀ x : Fin 2 → ℝ, N x = 0 → x = 0
  · obtain ⟨⟨c₁, c₂, hc₁, hc₂, hN_equiv⟩, hatt, hcs, hdual_nn, hdual_0, hdual_hom, hdual_tri⟩ :=
      plane_dual_norm_props N hNhom hNtri hpos
    have hB_cont : Continuous (planeDualNorm N) := by
      rw [Metric.continuous_iff]
      intro a ε hε
      have hbd : ∀ z : Fin 2 → ℝ, planeDualNorm N z ≤ (2 / c₁) * ‖z‖ := by
        intro z
        obtain ⟨v, hv, hveq⟩ := hatt z
        have hvnorm : ‖v‖ ≤ 1 / c₁ := by
          rw [le_div_iff₀ hc₁, mul_comm]; exact (hN_equiv v).1.trans hv
        calc planeDualNorm N z = planeDot z v := hveq.symm
          _ ≤ |planeDot z v| := le_abs_self _
          _ ≤ 2 * ‖z‖ * ‖v‖ := planeDot_le_norm z v
          _ ≤ 2 * ‖z‖ * (1 / c₁) := by gcongr
          _ = (2 / c₁) * ‖z‖ := by ring
      refine ⟨ε / (2 / c₁ + 1), by positivity, fun b hb => ?_⟩
      rw [Real.dist_eq]
      have h1 : planeDualNorm N b - planeDualNorm N a ≤ planeDualNorm N (b - a) := by
        have := hdual_tri (b - a) a; rw [sub_add_cancel] at this; linarith
      have h2 : planeDualNorm N a - planeDualNorm N b ≤ planeDualNorm N (b - a) := by
        have hn : planeDualNorm N (a - b) = planeDualNorm N (b - a) := by
          have := hdual_hom (-1) (b - a); simpa [neg_sub] using this
        have := hdual_tri (a - b) b; rw [sub_add_cancel, hn] at this; linarith
      calc |planeDualNorm N b - planeDualNorm N a|
        _ ≤ planeDualNorm N (b - a) := abs_le.mpr ⟨by linarith, by linarith⟩
        _ ≤ (2 / c₁) * ‖b - a‖ := hbd _
        _ < (2 / c₁ + 1) * (ε / (2 / c₁ + 1)) := by
              rw [← dist_eq_norm]
              nlinarith [show (0 : ℝ) ≤ dist b a by exact dist_nonneg,
                show (0 : ℝ) < 2 / c₁ + 1 by positivity]
        _ = ε := by field_simp
    have hhull := plane_uniq_supp_hull N hNhom hNtri hpos
    have hpar_half : ∀ {f g : Fin 2 → ℝ}, planeDualNorm N f ≤ 1 → planeDualNorm N g ≤ 1 →
        ∀ {t u : ℝ}, 0 < t → 0 < u →
        planeDualNorm N (t • f + u • g) ^ 2 + planeDualNorm N (t • f - u • g) ^ 2 ≤
          2 * (t ^ 2 + u ^ 2) := by
      intro f g hf hg t u ht hu
      have hconv_set : ∀ g₀ : Fin 2 → ℝ, IsUniqSuppDual N g₀ →
          Convex ℝ { f₀ : Fin 2 → ℝ |
            planeDualNorm N (t • f₀ + u • g₀) ^ 2 +
              planeDualNorm N (t • f₀ - u • g₀) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) } ∧
          IsClosed { f₀ : Fin 2 → ℝ |
            planeDualNorm N (t • f₀ + u • g₀) ^ 2 +
              planeDualNorm N (t • f₀ - u • g₀) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) } := by
        intro g₀ _
        refine ⟨?_, ?_⟩
        · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
          have htri1 : planeDualNorm N (t • (a • x₁ + b • x₂) + u • g₀) ≤
              a * planeDualNorm N (t • x₁ + u • g₀) +
                b * planeDualNorm N (t • x₂ + u • g₀) := by
            have heq : t • (a • x₁ + b • x₂) + u • g₀ =
                a • (t • x₁ + u • g₀) + b • (t • x₂ + u • g₀) := by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              linear_combination -(u * g₀ i) * hab
            rw [heq]
            calc planeDualNorm N _ ≤ planeDualNorm N (a • (t • x₁ + u • g₀)) +
                  planeDualNorm N (b • (t • x₂ + u • g₀)) := hdual_tri _ _
              _ = a * planeDualNorm N (t • x₁ + u • g₀) +
                    b * planeDualNorm N (t • x₂ + u • g₀) := by
                    rw [hdual_hom, hdual_hom, abs_of_nonneg ha, abs_of_nonneg hb]
          have htri2 : planeDualNorm N (t • (a • x₁ + b • x₂) - u • g₀) ≤
              a * planeDualNorm N (t • x₁ - u • g₀) +
                b * planeDualNorm N (t • x₂ - u • g₀) := by
            have heq : t • (a • x₁ + b • x₂) - u • g₀ =
                a • (t • x₁ - u • g₀) + b • (t • x₂ - u • g₀) := by
              ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              linear_combination (u * g₀ i) * hab
            rw [heq]
            calc planeDualNorm N _ ≤ planeDualNorm N (a • (t • x₁ - u • g₀)) +
                  planeDualNorm N (b • (t • x₂ - u • g₀)) := hdual_tri _ _
              _ = a * planeDualNorm N (t • x₁ - u • g₀) +
                    b * planeDualNorm N (t • x₂ - u • g₀) := by
                    rw [hdual_hom, hdual_hom, abs_of_nonneg ha, abs_of_nonneg hb]
          have hsq_conv : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
              (a * p + b * q) ^ 2 ≤ a * p ^ 2 + b * q ^ 2 := by
            intro p q _ _
            have h1 : a * b * (p - q) ^ 2 ≥ 0 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
            nlinarith [show (a * p + b * q) ^ 2 - (a * p ^ 2 + b * q ^ 2) =
              - (a * b * (p - q) ^ 2) + (a + b - 1) * (a * p ^ 2 + b * q ^ 2) by ring, hab]
          have hs1 : planeDualNorm N (t • (a • x₁ + b • x₂) + u • g₀) ^ 2 ≤
              a * planeDualNorm N (t • x₁ + u • g₀) ^ 2 +
                b * planeDualNorm N (t • x₂ + u • g₀) ^ 2 := by
            have hsq1 : planeDualNorm N (t • (a • x₁ + b • x₂) + u • g₀) ^ 2 ≤
                (a * planeDualNorm N (t • x₁ + u • g₀) +
                  b * planeDualNorm N (t • x₂ + u • g₀)) ^ 2 :=
              pow_le_pow_left₀ (hdual_nn _) htri1 2
            exact hsq1.trans (hsq_conv _ _ (hdual_nn _) (hdual_nn _))
          have hs2 : planeDualNorm N (t • (a • x₁ + b • x₂) - u • g₀) ^ 2 ≤
              a * planeDualNorm N (t • x₁ - u • g₀) ^ 2 +
                b * planeDualNorm N (t • x₂ - u • g₀) ^ 2 := by
            have hsq2 : planeDualNorm N (t • (a • x₁ + b • x₂) - u • g₀) ^ 2 ≤
                (a * planeDualNorm N (t • x₁ - u • g₀) +
                  b * planeDualNorm N (t • x₂ - u • g₀)) ^ 2 :=
              pow_le_pow_left₀ (hdual_nn _) htri2 2
            exact hsq2.trans (hsq_conv _ _ (hdual_nn _) (hdual_nn _))
          have hx₁' : planeDualNorm N (t • x₁ + u • g₀) ^ 2 +
              planeDualNorm N (t • x₁ - u • g₀) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := hx₁
          have hx₂' : planeDualNorm N (t • x₂ + u • g₀) ^ 2 +
              planeDualNorm N (t • x₂ - u • g₀) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := hx₂
          have ha1 := mul_le_mul_of_nonneg_left hx₁' ha
          have hb1 := mul_le_mul_of_nonneg_left hx₂' hb
          rw [mul_add] at ha1 hb1
          calc planeDualNorm N (t • (a • x₁ + b • x₂) + u • g₀) ^ 2 +
                planeDualNorm N (t • (a • x₁ + b • x₂) - u • g₀) ^ 2
            _ ≤ a * (planeDualNorm N (t • x₁ + u • g₀) ^ 2 +
                  planeDualNorm N (t • x₁ - u • g₀) ^ 2) +
                b * (planeDualNorm N (t • x₂ + u • g₀) ^ 2 +
                  planeDualNorm N (t • x₂ - u • g₀) ^ 2) := by
                  rw [mul_add, mul_add]; linarith only [hs1, hs2]
            _ ≤ a * (2 * (t ^ 2 + u ^ 2)) + b * (2 * (t ^ 2 + u ^ 2)) := by
                  rw [mul_add, mul_add]; linarith only [ha1, hb1]
            _ = 2 * (t ^ 2 + u ^ 2) := by rw [← add_mul, hab, one_mul]
        · refine isClosed_le ?_ continuous_const
          have hc1 : Continuous (fun f₀ : Fin 2 → ℝ => planeDualNorm N (t • f₀ + u • g₀)) :=
            hB_cont.comp ((continuous_const_smul t).add continuous_const)
          have hc2 : Continuous (fun f₀ : Fin 2 → ℝ => planeDualNorm N (t • f₀ - u • g₀)) :=
            hB_cont.comp ((continuous_const_smul t).sub continuous_const)
          exact (hc1.pow 2).add (hc2.pow 2)
      have h_f_S : ∀ g₀ : Fin 2 → ℝ, IsUniqSuppDual N g₀ →
          planeDualNorm N (t • f + u • g₀) ^ 2 + planeDualNorm N (t • f - u • g₀) ^ 2 ≤
            2 * (t ^ 2 + u ^ 2) := by
        intro g₀ hg₀
        have hfK : f ∈ closure (convexHull ℝ { f₀ | IsUniqSuppDual N f₀ }) :=
          hhull ▸ (show f ∈ { g₀ | planeDualNorm N g₀ ≤ 1 } from hf)
        have hsub : { f₀ | IsUniqSuppDual N f₀ } ⊆ { f₀ : Fin 2 → ℝ |
            planeDualNorm N (t • f₀ + u • g₀) ^ 2 +
              planeDualNorm N (t • f₀ - u • g₀) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) } :=
          fun f₀ hf₀ => plane_dual_par_on_uniq_supp N hNhom hNtri hpos hr heq3 hf₀ hg₀ ht hu
        exact closure_minimal (convexHull_min hsub (hconv_set g₀ hg₀).1)
          (hconv_set g₀ hg₀).2 hfK
      have hconv_g : Convex ℝ { g₀ : Fin 2 → ℝ |
          planeDualNorm N (t • f + u • g₀) ^ 2 +
            planeDualNorm N (t • f - u • g₀) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) } ∧
        IsClosed { g₀ : Fin 2 → ℝ |
          planeDualNorm N (t • f + u • g₀) ^ 2 +
            planeDualNorm N (t • f - u • g₀) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) } := by
        refine ⟨?_, ?_⟩
        · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
          have htri1 : planeDualNorm N (t • f + u • (a • x₁ + b • x₂)) ≤
              a * planeDualNorm N (t • f + u • x₁) +
                b * planeDualNorm N (t • f + u • x₂) := by
            have heq : t • f + u • (a • x₁ + b • x₂) =
                a • (t • f + u • x₁) + b • (t • f + u • x₂) := by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              linear_combination -(t * f i) * hab
            rw [heq]
            calc planeDualNorm N _ ≤ planeDualNorm N (a • (t • f + u • x₁)) +
                  planeDualNorm N (b • (t • f + u • x₂)) := hdual_tri _ _
              _ = a * planeDualNorm N (t • f + u • x₁) +
                    b * planeDualNorm N (t • f + u • x₂) := by
                    rw [hdual_hom, hdual_hom, abs_of_nonneg ha, abs_of_nonneg hb]
          have htri2 : planeDualNorm N (t • f - u • (a • x₁ + b • x₂)) ≤
              a * planeDualNorm N (t • f - u • x₁) +
                b * planeDualNorm N (t • f - u • x₂) := by
            have heq : t • f - u • (a • x₁ + b • x₂) =
                a • (t • f - u • x₁) + b • (t • f - u • x₂) := by
              ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              linear_combination -(t * f i) * hab
            rw [heq]
            calc planeDualNorm N _ ≤ planeDualNorm N (a • (t • f - u • x₁)) +
                  planeDualNorm N (b • (t • f - u • x₂)) := hdual_tri _ _
              _ = a * planeDualNorm N (t • f - u • x₁) +
                    b * planeDualNorm N (t • f - u • x₂) := by
                    rw [hdual_hom, hdual_hom, abs_of_nonneg ha, abs_of_nonneg hb]
          have hsq_conv : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
              (a * p + b * q) ^ 2 ≤ a * p ^ 2 + b * q ^ 2 := by
            intro p q _ _
            have h1 : a * b * (p - q) ^ 2 ≥ 0 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
            nlinarith [show (a * p + b * q) ^ 2 - (a * p ^ 2 + b * q ^ 2) =
              - (a * b * (p - q) ^ 2) + (a + b - 1) * (a * p ^ 2 + b * q ^ 2) by ring, hab]
          have hs1 : planeDualNorm N (t • f + u • (a • x₁ + b • x₂)) ^ 2 ≤
              a * planeDualNorm N (t • f + u • x₁) ^ 2 +
                b * planeDualNorm N (t • f + u • x₂) ^ 2 :=
            (pow_le_pow_left₀ (hdual_nn _) htri1 2).trans
              (hsq_conv _ _ (hdual_nn _) (hdual_nn _))
          have hs2 : planeDualNorm N (t • f - u • (a • x₁ + b • x₂)) ^ 2 ≤
              a * planeDualNorm N (t • f - u • x₁) ^ 2 +
                b * planeDualNorm N (t • f - u • x₂) ^ 2 :=
            (pow_le_pow_left₀ (hdual_nn _) htri2 2).trans
              (hsq_conv _ _ (hdual_nn _) (hdual_nn _))
          have hx₁' : planeDualNorm N (t • f + u • x₁) ^ 2 +
              planeDualNorm N (t • f - u • x₁) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := hx₁
          have hx₂' : planeDualNorm N (t • f + u • x₂) ^ 2 +
              planeDualNorm N (t • f - u • x₂) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := hx₂
          have ha1 := mul_le_mul_of_nonneg_left hx₁' ha
          have hb1 := mul_le_mul_of_nonneg_left hx₂' hb
          rw [mul_add] at ha1 hb1
          calc planeDualNorm N (t • f + u • (a • x₁ + b • x₂)) ^ 2 +
                planeDualNorm N (t • f - u • (a • x₁ + b • x₂)) ^ 2
            _ ≤ a * (planeDualNorm N (t • f + u • x₁) ^ 2 +
                  planeDualNorm N (t • f - u • x₁) ^ 2) +
                b * (planeDualNorm N (t • f + u • x₂) ^ 2 +
                  planeDualNorm N (t • f - u • x₂) ^ 2) := by
                  rw [mul_add, mul_add]; linarith only [hs1, hs2]
            _ ≤ a * (2 * (t ^ 2 + u ^ 2)) + b * (2 * (t ^ 2 + u ^ 2)) := by
                  rw [mul_add, mul_add]; linarith only [ha1, hb1]
            _ = 2 * (t ^ 2 + u ^ 2) := by rw [← add_mul, hab, one_mul]
        · refine isClosed_le ?_ continuous_const
          have hc1 : Continuous (fun g₀ : Fin 2 → ℝ => planeDualNorm N (t • f + u • g₀)) :=
            hB_cont.comp (continuous_const.add (continuous_const_smul u))
          have hc2 : Continuous (fun g₀ : Fin 2 → ℝ => planeDualNorm N (t • f - u • g₀)) :=
            hB_cont.comp (continuous_const.sub (continuous_const_smul u))
          exact (hc1.pow 2).add (hc2.pow 2)
      have hgK : g ∈ closure (convexHull ℝ { g₀ | IsUniqSuppDual N g₀ }) :=
        hhull ▸ (show g ∈ { g₀ | planeDualNorm N g₀ ≤ 1 } from hg)
      exact closure_minimal (convexHull_min h_f_S hconv_g.1) hconv_g.2 hgK
    have hdual_sub : ∀ a b : Fin 2 → ℝ,
        planeDualNorm N (a + b) ^ 2 + planeDualNorm N (a - b) ^ 2 ≤
          2 * (planeDualNorm N a ^ 2 + planeDualNorm N b ^ 2) := by
      intro a b
      by_cases ha : a = 0
      · subst ha
        have hneg : planeDualNorm N (-b) = planeDualNorm N b := by
          have := hdual_hom (-1) b; simpa using this
        have h0 : planeDualNorm N 0 = 0 := by simpa using hdual_hom 0 0
        simp [h0, hneg]; ring_nf; rfl
      · by_cases hb : b = 0
        · subst hb
          have h0 : planeDualNorm N 0 = 0 := by simpa using hdual_hom 0 0
          simp [h0]; ring_nf; rfl
        · have hna : 0 < planeDualNorm N a :=
            lt_of_le_of_ne (hdual_nn a) (fun h => ha (hdual_0 a h.symm))
          have hnb : 0 < planeDualNorm N b :=
            lt_of_le_of_ne (hdual_nn b) (fun h => hb (hdual_0 b h.symm))
          let f := (planeDualNorm N a)⁻¹ • a
          let g := (planeDualNorm N b)⁻¹ • b
          have hf1 : planeDualNorm N f ≤ 1 := by
            rw [hdual_hom, abs_of_pos (inv_pos.mpr hna), inv_mul_cancel₀ hna.ne']
          have hg1 : planeDualNorm N g ≤ 1 := by
            rw [hdual_hom, abs_of_pos (inv_pos.mpr hnb), inv_mul_cancel₀ hnb.ne']
          have hle := hpar_half hf1 hg1 hna hnb
          have e1 : planeDualNorm N a • f + planeDualNorm N b • g = a + b := by
            dsimp [f, g]; rw [smul_smul, mul_inv_cancel₀ hna.ne', one_smul,
              smul_smul, mul_inv_cancel₀ hnb.ne', one_smul]
          have e2 : planeDualNorm N a • f - planeDualNorm N b • g = a - b := by
            dsimp [f, g]; rw [smul_smul, mul_inv_cancel₀ hna.ne', one_smul,
              smul_smul, mul_inv_cancel₀ hnb.ne', one_smul]
          rwa [e1, e2] at hle
    have hdual_par : ∀ a b : Fin 2 → ℝ,
        planeDualNorm N (a + b) ^ 2 + planeDualNorm N (a - b) ^ 2 =
          2 * planeDualNorm N a ^ 2 + 2 * planeDualNorm N b ^ 2 := by
      intro a b
      linarith only [Geometry.rank_ineq_7_implies_dual_parallelogram.2 (planeDualNorm N)
        hdual_hom hdual_sub a b]
    have hdual_ip := Geometry.parallelogram_implies_inner_product (planeDualNorm N)
      (by simpa using hdual_hom 0 0) hdual_hom hdual_tri hdual_par
    dsimp only at hdual_ip
    obtain ⟨hBsymm, hBdiag, hBadd, hBsmul⟩ := hdual_ip
    let B := fun a b : Fin 2 → ℝ =>
      (planeDualNorm N (a + b) ^ 2 - planeDualNorm N (a - b) ^ 2) / 4
    let i₀ : Fin 2 → ℝ := ![1, 0]
    let i₁ : Fin 2 → ℝ := ![0, 1]
    have hi₀_ne : i₀ ≠ 0 := fun h => by have := congrFun h 0; simp [i₀] at this
    have hni₀ : 0 < planeDualNorm N i₀ :=
      lt_of_le_of_ne (hdual_nn i₀) (fun h => hi₀_ne (hdual_0 i₀ h.symm))
    let e₁ : Fin 2 → ℝ := (planeDualNorm N i₀)⁻¹ • i₀
    have he₁ : planeDualNorm N e₁ = 1 := by
      rw [hdual_hom, abs_of_pos (inv_pos.mpr hni₀), inv_mul_cancel₀ hni₀.ne']
    have hBe₁ : B e₁ e₁ = 1 := by
      dsimp only [B]; rw [hBdiag e₁, he₁, one_pow]
    let u₂ : Fin 2 → ℝ := i₁ - (B i₁ e₁) • e₁
    have hu₂_ne : u₂ ≠ 0 := by
      intro h
      have h0 : i₁ = (B i₁ e₁) • e₁ := sub_eq_zero.mp h
      have hc0 := congrFun h0 0
      have hc1 := congrFun h0 1
      simp only [i₁, e₁, i₀, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hc0 hc1
      have hB0 : B i₁ e₁ = 0 := by nlinarith [hni₀]
      rw [hB0, zero_mul] at hc1
      norm_num at hc1
    have hnu₂ : 0 < planeDualNorm N u₂ :=
      lt_of_le_of_ne (hdual_nn u₂) (fun h => hu₂_ne (hdual_0 u₂ h.symm))
    let e₂ : Fin 2 → ℝ := (planeDualNorm N u₂)⁻¹ • u₂
    have he₂ : planeDualNorm N e₂ = 1 := by
      rw [hdual_hom, abs_of_pos (inv_pos.mpr hnu₂), inv_mul_cancel₀ hnu₂.ne']
    have hBe₂ : B e₂ e₂ = 1 := by
      dsimp only [B]; rw [hBdiag e₂, he₂, one_pow]
    have hBu₂ : B u₂ e₁ = 0 := by
      have h1 : B (i₁ + (-(B i₁ e₁)) • e₁) e₁ = B i₁ e₁ + (-(B i₁ e₁)) * B e₁ e₁ := by
        dsimp only [B]
        rw [hBadd i₁ ((-(B i₁ e₁)) • e₁) e₁, hBsmul (-(B i₁ e₁)) e₁ e₁]
      rw [neg_smul, ← sub_eq_add_neg, hBe₁, mul_one, add_neg_cancel] at h1
      exact h1
    have hBe₂₁ : B e₂ e₁ = 0 := by
      change (planeDualNorm N ((planeDualNorm N u₂)⁻¹ • u₂ + e₁) ^ 2 -
        planeDualNorm N ((planeDualNorm N u₂)⁻¹ • u₂ - e₁) ^ 2) / 4 = 0
      rw [hBsmul (planeDualNorm N u₂)⁻¹ u₂ e₁]
      change (planeDualNorm N u₂)⁻¹ * B u₂ e₁ = 0
      rw [hBu₂, mul_zero]
    have hBe₁₂ : B e₁ e₂ = 0 := by
      change (planeDualNorm N (e₁ + e₂) ^ 2 - planeDualNorm N (e₁ - e₂) ^ 2) / 4 = 0
      rw [hBsymm e₁ e₂]
      exact hBe₂₁
    have hB_coord : ∀ α β : ℝ, planeDualNorm N (α • e₁ + β • e₂) ^ 2 = α ^ 2 + β ^ 2 := by
      intro α β
      rw [← hBdiag (α • e₁ + β • e₂)]
      rw [hBadd (α • e₁) (β • e₂) (α • e₁ + β • e₂)]
      rw [hBsmul α e₁ (α • e₁ + β • e₂), hBsmul β e₂ (α • e₁ + β • e₂)]
      rw [hBsymm e₁ (α • e₁ + β • e₂), hBsymm e₂ (α • e₁ + β • e₂)]
      rw [hBadd (α • e₁) (β • e₂) e₁, hBadd (α • e₁) (β • e₂) e₂]
      rw [hBsmul α e₁ e₁, hBsmul β e₂ e₁, hBsmul α e₁ e₂, hBsmul β e₂ e₂]
      change α * (α * B e₁ e₁ + β * B e₂ e₁) + β * (α * B e₁ e₂ + β * B e₂ e₂) =
        α ^ 2 + β ^ 2
      rw [hBe₁, hBe₂, hBe₁₂, hBe₂₁]
      ring
    have he₁₂_span : ∀ a : Fin 2 → ℝ, ∃ α β : ℝ, a = α • e₁ + β • e₂ := by
      intro a
      let α : ℝ := a 0 * planeDualNorm N i₀ + a 1 * (B i₁ e₁)
      let β : ℝ := a 1 * planeDualNorm N u₂
      refine ⟨α, β, ?_⟩
      have he₁₀ : e₁ 0 = (planeDualNorm N i₀)⁻¹ := by simp [e₁, i₀]
      have he₁₁ : e₁ 1 = 0 := by simp [e₁, i₀]
      have hu₂₀ : u₂ 0 = -(B i₁ e₁) * (planeDualNorm N i₀)⁻¹ := by
        change i₁ 0 - B i₁ e₁ * e₁ 0 = _
        rw [he₁₀]
        simp [i₁]
      have hu₂₁ : u₂ 1 = 1 := by
        change i₁ 1 - B i₁ e₁ * e₁ 1 = _
        rw [he₁₁]
        simp [i₁]
      have he₂₀ : e₂ 0 = (planeDualNorm N u₂)⁻¹ * u₂ 0 := by simp [e₂]
      have he₂₁ : e₂ 1 = (planeDualNorm N u₂)⁻¹ * u₂ 1 := by simp [e₂]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₁₀, he₂₀, hu₂₀]
        dsimp [α, β]
        field_simp [hni₀.ne', hnu₂.ne']
        ring
      · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₁₁, he₂₁, hu₂₁]
        dsimp [β]
        field_simp [hnu₂.ne']
        ring
    have hN_euclid : ∀ x : Fin 2 → ℝ,
        N x ^ 2 = planeDot e₁ x ^ 2 + planeDot e₂ x ^ 2 := by
      intro x
      have h1 : N x ^ 2 ≤ planeDot e₁ x ^ 2 + planeDot e₂ x ^ 2 := by
        obtain ⟨f, hfB, hfx⟩ := plane_dual_bipolar N hNhom hNtri hpos x
        obtain ⟨α, β, rfl⟩ := he₁₂_span f
        have hab : α ^ 2 + β ^ 2 ≤ 1 := by
          rw [← hB_coord α β]
          exact (pow_le_pow_left₀ (hdual_nn _) hfB 2).trans_eq (one_pow 2)
        have hdot : planeDot (α • e₁ + β • e₂) x = α * planeDot e₁ x + β * planeDot e₂ x := by
          rw [planeDot_add_left, planeDot_smul_left α e₁ x, planeDot_smul_left β e₂ x]
        rw [← hfx, hdot]
        have hcs2 : (α * planeDot e₁ x + β * planeDot e₂ x) ^ 2 ≤
            (α ^ 2 + β ^ 2) * (planeDot e₁ x ^ 2 + planeDot e₂ x ^ 2) := by
          nlinarith [sq_nonneg (α * planeDot e₂ x - β * planeDot e₁ x)]
        have hp0 : 0 ≤ planeDot e₁ x ^ 2 + planeDot e₂ x ^ 2 := by positivity
        nlinarith [hcs2, mul_le_mul_of_nonneg_right hab hp0]
      have h2 : planeDot e₁ x ^ 2 + planeDot e₂ x ^ 2 ≤ N x ^ 2 := by
        by_cases h0 : planeDot e₁ x = 0 ∧ planeDot e₂ x = 0
        · rw [h0.1, h0.2]; norm_num; positivity
        · let r2 := planeDot e₁ x ^ 2 + planeDot e₂ x ^ 2
          have hr2 : 0 < r2 := by
            by_contra hle; push Not at hle
            have h01 : planeDot e₁ x = 0 := by nlinarith
            have h02 : planeDot e₂ x = 0 := by nlinarith
            exact h0 ⟨h01, h02⟩
          let s := Real.sqrt r2
          have hs : 0 < s := Real.sqrt_pos.mpr hr2
          let a := (s⁻¹ * planeDot e₁ x) • e₁ + (s⁻¹ * planeDot e₂ x) • e₂
          have ha : planeDualNorm N a = 1 := by
            have hsq : planeDualNorm N a ^ 2 = 1 := by
              dsimp [a]; rw [hB_coord]
              calc (s⁻¹ * planeDot e₁ x) ^ 2 + (s⁻¹ * planeDot e₂ x) ^ 2
                _ = (s ^ 2)⁻¹ * r2 := by dsimp [r2]; ring
                _ = r2⁻¹ * r2 := by rw [Real.sq_sqrt hr2.le]
                _ = 1 := inv_mul_cancel₀ hr2.ne'
            have hnn := hdual_nn a
            nlinarith [hsq, hnn]
          have hdot : planeDot a x = s := by
            let c₁' := s⁻¹ * planeDot e₁ x
            let c₂' := s⁻¹ * planeDot e₂ x
            calc planeDot a x
              _ = c₁' * planeDot e₁ x + c₂' * planeDot e₂ x := by
                    change planeDot (c₁' • e₁ + c₂' • e₂) x = _
                    rw [planeDot_add_left, planeDot_smul_left c₁' e₁ x,
                      planeDot_smul_left c₂' e₂ x]
              _ = s⁻¹ * r2 := by dsimp [c₁', c₂', r2]; ring
              _ = s⁻¹ * (s * s) := by rw [Real.mul_self_sqrt hr2.le]
              _ = s := by field_simp [hs.ne']
          have hle := hcs a x
          rw [ha, one_mul, hdot, abs_of_pos hs] at hle
          calc planeDot e₁ x ^ 2 + planeDot e₂ x ^ 2 = s ^ 2 := (Real.sq_sqrt hr2.le).symm
            _ ≤ N x ^ 2 := pow_le_pow_left₀ hs.le hle 2
      exact le_antisymm h1 h2
    intro x y
    rw [hN_euclid (x + y), hN_euclid (x - y), hN_euclid x, hN_euclid y,
      planeDot_add_right, planeDot_add_right, planeDot_sub_right, planeDot_sub_right]
    ring
  · push Not at hpos
    obtain ⟨x₀, hNx₀, hx₀⟩ := hpos
    exact plane_seminorm_rank_le_one N hNhom hNtri hx₀ hNx₀

end NormedPlaneSection

/-! ### Section 2B (`geometry.md §4`): Geodesic Completion, Dyadic Interpolation, and Uniqueness -/

section Cat0Section

/-- Construct a `PseudoMetricSpace` directly from a distance function obeying metric axioms. -/
@[instance_reducible]
def mkPseudoMetricSpace {α : Type*} (d : α → α → ℝ) (h0 : ∀ x, d x x = 0)
    (hs : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z) :
    PseudoMetricSpace α where
  dist := d
  dist_self := h0
  dist_comm := hs
  dist_triangle := ht

/-- Binary midpoint expression trees over base labels `α`. -/
inductive MidExpr (α : Type*) : Type _
  | leaf : α → MidExpr α
  | mid : MidExpr α → MidExpr α → MidExpr α

/-- Prefix Polish encoding of `MidExpr α` into `List (Option α)`. -/
def midExprToList {α : Type*} : MidExpr α → List (Option α)
  | .leaf a => [some a]
  | .mid l r => none :: (midExprToList l ++ midExprToList r)

lemma midExprToList_append_inj {α : Type*} :
    ∀ (e₁ e₂ : MidExpr α) (s₁ s₂ : List (Option α)),
      midExprToList e₁ ++ s₁ = midExprToList e₂ ++ s₂ → e₁ = e₂ ∧ s₁ = s₂ := by
  intro e₁
  induction e₁ with
  | leaf a =>
    intro e₂ s₁ s₂ h
    cases e₂ with
    | leaf b =>
      simp only [midExprToList, List.cons_append, List.nil_append, List.cons.injEq,
        Option.some.injEq] at h
      exact ⟨congrArg MidExpr.leaf h.1, h.2⟩
    | mid l r =>
      simp only [midExprToList, List.cons_append, List.nil_append, List.cons.injEq] at h
      cases h.1
  | mid l₁ r₁ ihl ihr =>
    intro e₂ s₁ s₂ h
    cases e₂ with
    | leaf b =>
      simp only [midExprToList, List.cons_append, List.nil_append, List.cons.injEq] at h
      cases h.1
    | mid l₂ r₂ =>
      simp only [midExprToList, List.cons_append, List.cons.injEq, List.append_assoc] at h
      obtain ⟨hl, hr⟩ := ihl l₂ (midExprToList r₁ ++ s₁) (midExprToList r₂ ++ s₂) h.2
      obtain ⟨hr', hs⟩ := ihr r₂ s₁ s₂ hr
      exact ⟨congrArg₂ MidExpr.mid hl hr', hs⟩

lemma countable_midExpr (α : Type*) [Countable α] : Countable (MidExpr α) := by
  refine Function.Injective.countable (f := midExprToList (α := α)) ?_
  intro e₁ e₂ h
  have h' : midExprToList e₁ ++ [] = midExprToList e₂ ++ [] := by simpa using h
  exact (midExprToList_append_inj e₁ e₂ [] [] h').1

/-- Diagonal subsequence convergence on a bounded countable family of real sequences. -/
lemma diag_subseq_countable {I : Type*} [Countable I] (f : ℕ → I → ℝ)
    (L U : I → ℝ) (hLU : ∀ n i, L i ≤ f n i ∧ f n i ≤ U i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : I, ∃ l : ℝ, Filter.Tendsto (fun n => f (φ n) i) Filter.atTop (nhds l) := by
  let K : Set (I → ℝ) := Set.pi Set.univ (fun i => Set.Icc (L i) (U i))
  have hK : IsCompact K := isCompact_univ_pi fun i => isCompact_Icc
  have hfK : ∀ n, f n ∈ K := fun n i _ => hLU n i
  obtain ⟨l, _, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hfK
  refine ⟨φ, hφ_mono, fun i => ⟨l i, (tendsto_pi_nhds.mp hφ_lim) i⟩⟩

/-- Every finite configuration in a pseudometric space obeys eq. `(3)`. -/
def MetricSatisfiesEq3 (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (n : ℕ) (f : Fin n → X), SatisfiesEq3 (fun i j => dist (f i) (f j))

lemma metricSatisfiesEq3_eq4 {X : Type*} [PseudoMetricSpace X]
    (hS1S2 : S1S2Hypotheses) (heq3 : MetricSatisfiesEq3 X) :
    ∀ A₀ A₁ U B₀ B₁ V' : X,
      dist A₀ U = dist A₀ A₁ / 2 → dist U A₁ = dist A₀ A₁ / 2 →
      dist B₀ V' = dist B₀ B₁ / 2 → dist V' B₁ = dist B₀ B₁ / 2 →
      dist U V' ≤ (dist A₀ B₀ + dist A₁ B₁) / 2 := by
  intro A₀ A₁ U B₀ B₁ V' h1 h2 h3 h4
  let f : Fin 6 → X := ![A₀, A₁, U, B₀, B₁, V']
  have hd : SatisfiesEq3 (fun i j : Fin 6 => dist (f i) (f j)) := heq3 6 f
  exact hS1S2.eq4_of_eq3 (fun i j : Fin 6 => dist (f i) (f j))
    (fun i j => dist_comm _ _) (fun i => dist_self _) (fun i j => dist_nonneg)
    (fun i j k => dist_triangle _ _ _) hd 0 1 2 3 4 5 h1 h2 h3 h4

lemma satisfiesEq3_tendsto {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ → V → V → ℝ} {dlim : V → V → ℝ}
    (htend : ∀ u v, Filter.Tendsto (fun n => d n u v) Filter.atTop (nhds (dlim u v)))
    (h3 : ∀ n, SatisfiesEq3 (d n)) : SatisfiesEq3 dlim := by
  intro D k S T himpl m hm
  by_contra hlt
  push Not at hlt
  let δ : ℝ := wireDot dlim D - (m + treeLength dlim T * Real.logb 2 k)
  have hδ : 0 < δ := sub_pos.mpr hlt
  let wS : ℝ := ∑ j : Fin k, ∑ u : V, ∑ v : V, (S j u v : ℝ)
  let wD : ℝ := ∑ u : V, ∑ v : V, (D u v : ℝ)
  let C : ℝ := wS + wD + (Fintype.card V : ℝ) * |Real.logb 2 k| + 1
  have hC : 0 < C := by
    have hwS : 0 ≤ wS := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hwD : 0 ≤ wD := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Nat.cast_nonneg _
    positivity
  let ε : ℝ := δ / (2 * C)
  have hε : 0 < ε := by positivity
  have hev : ∀ u v : V, ∀ᶠ n in Filter.atTop, |d n u v - dlim u v| ≤ ε := fun u v => by
    have h := (Metric.tendsto_nhds.mp (htend u v)) ε hε
    exact h.mono fun n hn => by rw [Real.dist_eq] at hn; exact hn.le
  have hall : ∀ᶠ n in Filter.atTop, ∀ u v : V, |d n u v - dlim u v| ≤ ε :=
    Filter.eventually_all.mpr fun u => Filter.eventually_all.mpr fun v => hev u v
  obtain ⟨n, hn⟩ := hall.exists
  have hS_bd : ∀ j : Fin k, wireDot (d n) (S j) ≤ m + wS * ε := by
    intro j
    have hj : wireDot (d n) (S j) - wireDot dlim (S j) ≤
        ∑ u : V, ∑ v : V, (S j u v : ℝ) * ε := by
      simp only [wireDot, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      have hs : d n u v * (S j u v : ℝ) - dlim u v * (S j u v : ℝ) =
          (S j u v : ℝ) * (d n u v - dlim u v) := by ring
      rw [hs]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hn u v)).2 (Nat.cast_nonneg _)
    have hSj_le : ∑ u : V, ∑ v : V, (S j u v : ℝ) * ε ≤ wS * ε := by
      simp only [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hε.le
      dsimp [wS]
      exact Finset.single_le_sum (f := fun i : Fin k => ∑ u : V, ∑ v : V, (S i u v : ℝ))
        (fun i _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ j)
    linarith [hm j]
  have hD_bd : wireDot dlim D ≤ wireDot (d n) D + wD * ε := by
    have h : wireDot dlim D - wireDot (d n) D ≤ wD * ε := by
      simp only [wireDot, wD, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      have hd : dlim u v * (D u v : ℝ) - d n u v * (D u v : ℝ) =
          (D u v : ℝ) * (dlim u v - d n u v) := by ring
      rw [hd]
      have hneg := (abs_le.mp (hn u v)).1
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have hT_bd : |treeLength (d n) T - treeLength dlim T| ≤ (Fintype.card V : ℝ) * ε := by
    calc |treeLength (d n) T - treeLength dlim T|
      _ = |∑ v ∈ Finset.univ.erase T.root, (d n v (T.parent v) - dlim v (T.parent v))| := by
            simp only [treeLength, Finset.sum_sub_distrib]
      _ ≤ ∑ v ∈ Finset.univ.erase T.root, |d n v (T.parent v) - dlim v (T.parent v)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ Finset.univ.erase T.root, ε :=
            Finset.sum_le_sum fun v _ => hn v (T.parent v)
      _ = ((Finset.univ.erase T.root).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * ε := by
            gcongr; exact (Finset.card_le_univ _).trans_eq rfl
  have hlog : treeLength (d n) T * Real.logb 2 k ≤
      treeLength dlim T * Real.logb 2 k + (Fintype.card V : ℝ) * |Real.logb 2 k| * ε := by
    have hdiff : (treeLength (d n) T - treeLength dlim T) * Real.logb 2 k ≤
        |treeLength (d n) T - treeLength dlim T| * |Real.logb 2 k| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    have hmul := mul_le_mul_of_nonneg_right hT_bd (abs_nonneg (Real.logb 2 k))
    linarith [hdiff, hmul]
  have h3n := h3 n D k S T himpl (m + wS * ε) hS_bd
  have hCε : (wS + wD + (Fintype.card V : ℝ) * |Real.logb 2 k|) * ε ≤ δ / 2 := by
    have hC' : wS + wD + (Fintype.card V : ℝ) * |Real.logb 2 k| ≤ C := by dsimp [C]; linarith
    calc (wS + wD + (Fintype.card V : ℝ) * |Real.logb 2 k|) * ε
      _ ≤ C * ε := mul_le_mul_of_nonneg_right hC' hε.le
      _ = δ / 2 := by dsimp [ε]; field_simp [hC.ne']
  linarith [hD_bd, h3n, hlog, hCε]

lemma completion_metricSatisfiesEq3 {X₀ : Type*} [PseudoMetricSpace X₀]
    (heq3 : MetricSatisfiesEq3 X₀) : MetricSatisfiesEq3 (UniformSpace.Completion X₀) := by
  intro n f
  have hdense := Metric.denseRange_iff.mp (UniformSpace.Completion.denseRange_coe (α := X₀))
  have happrox : ∀ m : ℕ, ∃ g : Fin n → X₀,
      ∀ i : Fin n, dist ((g i : UniformSpace.Completion X₀)) (f i) < 1 / ((m : ℝ) + 1) := by
    intro m
    have h1 : ∀ i : Fin n, ∃ a : X₀, dist (a : UniformSpace.Completion X₀) (f i) <
        1 / ((m : ℝ) + 1) := fun i => by
      obtain ⟨a, ha⟩ := hdense (f i) (1 / ((m : ℝ) + 1)) (by positivity)
      rw [dist_comm] at ha
      exact ⟨a, ha⟩
    exact Classical.axiomOfChoice h1
  choose g hg using happrox
  refine satisfiesEq3_tendsto (d := fun m i j => dist (g m i) (g m j))
    (dlim := fun i j => dist (f i) (f j)) ?_ (fun m => heq3 n (g m))
  intro i j
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  rw [Filter.eventually_atTop]
  refine ⟨M, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 := hg m i
  have h2 := hg m j
  have hd_eq : dist (g m i) (g m j) =
      dist ((g m i : UniformSpace.Completion X₀)) (g m j : UniformSpace.Completion X₀) :=
    (UniformSpace.Completion.dist_eq (g m i) (g m j)).symm
  rw [Real.dist_eq, hd_eq]
  have htri1 : dist (g m i : UniformSpace.Completion X₀) (g m j) - dist (f i) (f j) ≤
      dist (g m i : UniformSpace.Completion X₀) (f i) +
      dist (g m j : UniformSpace.Completion X₀) (f j) := by
    have := dist_triangle4 (g m i : UniformSpace.Completion X₀) (f i) (f j) (g m j)
    rw [dist_comm (f j) (g m j : UniformSpace.Completion X₀)] at this
    linarith
  have htri2 : dist (f i) (f j) - dist (g m i : UniformSpace.Completion X₀) (g m j) ≤
      dist (g m i : UniformSpace.Completion X₀) (f i) +
      dist (g m j : UniformSpace.Completion X₀) (f j) := by
    have := dist_triangle4 (f i) (g m i : UniformSpace.Completion X₀) (g m j) (f j)
    rw [dist_comm (f i) (g m i : UniformSpace.Completion X₀)] at this
    linarith
  have hlt : 2 / ((m : ℝ) + 1) < ε := by
    have hM0 : 2 / ε < (m : ℝ) + 1 := lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hm)
    rw [div_lt_iff₀ hε] at hM0
    rw [div_lt_iff₀ hm_pos]
    linarith
  have hsum_inv : (1 : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by ring
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma completion_midpoint_extension {X₀ : Type*} [PseudoMetricSpace X₀]
    (mid₀ : X₀ → X₀ → X₀)
    (hL : ∀ x y : X₀, dist x (mid₀ x y) = dist x y / 2)
    (hR : ∀ x y : X₀, dist (mid₀ x y) y = dist x y / 2)
    (heq4 : ∀ x y z w : X₀, dist (mid₀ x y) (mid₀ z w) ≤ (dist x z + dist y w) / 2) :
    ∃ mid : UniformSpace.Completion X₀ → UniformSpace.Completion X₀ →
        UniformSpace.Completion X₀,
      (∀ x y : X₀, mid x y = (mid₀ x y : UniformSpace.Completion X₀)) ∧
      (∀ x y : UniformSpace.Completion X₀, dist x (mid x y) = dist x y / 2) ∧
      (∀ x y : UniformSpace.Completion X₀, dist (mid x y) y = dist x y / 2) ∧
      (∀ x y z w : UniformSpace.Completion X₀,
        dist (mid x y) (mid z w) ≤ (dist x z + dist y w) / 2) := by
  have huc : UniformContinuous (Function.uncurry mid₀) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun {a b} hab => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hab
    exact (heq4 a.1 a.2 b.1 b.2).trans_lt (by linarith)
  let mid := UniformSpace.Completion.map₂ mid₀
  have hcoe : ∀ x y : X₀, mid x y = (mid₀ x y : UniformSpace.Completion X₀) :=
    fun x y => UniformSpace.Completion.map₂_coe_coe x y mid₀ huc
  have hcont : Continuous (fun p : UniformSpace.Completion X₀ × UniformSpace.Completion X₀ =>
      mid p.1 p.2) :=
    UniformSpace.Completion.continuous_map₂ continuous_fst continuous_snd
  have hL_c : ∀ x y : UniformSpace.Completion X₀, dist x (mid x y) = dist x y / 2 := by
    intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (continuous_fst.dist hcont)
        ((continuous_fst.dist continuous_snd).div_const 2)
    | ih a b =>
      rw [hcoe a b, UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
      exact hL a b
  have hR_c : ∀ x y : UniformSpace.Completion X₀, dist (mid x y) y = dist x y / 2 := by
    intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (hcont.dist continuous_snd)
        ((continuous_fst.dist continuous_snd).div_const 2)
    | ih a b =>
      rw [hcoe a b, UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
      exact hR a b
  have heq4_c : ∀ x y z w : UniformSpace.Completion X₀,
      dist (mid x y) (mid z w) ≤ (dist x z + dist y w) / 2 := by
    have hfix : ∀ (a b : X₀) (z w : UniformSpace.Completion X₀),
        dist (mid a b) (mid z w) ≤ (dist (a : UniformSpace.Completion X₀) z +
          dist (b : UniformSpace.Completion X₀) w) / 2 := by
      intro a b z w
      induction z, w using UniformSpace.Completion.induction_on₂ with
      | hp =>
        refine isClosed_le (continuous_const.dist hcont) ?_
        exact (((continuous_const.dist continuous_fst).add
          (continuous_const.dist continuous_snd)).div_const 2)
      | ih c d =>
        rw [hcoe a b, hcoe c d, UniformSpace.Completion.dist_eq,
          UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
        exact heq4 a b c d
    intro x y z w
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      refine isClosed_le (hcont.dist continuous_const) ?_
      exact (((continuous_fst.dist continuous_const).add
        (continuous_snd.dist continuous_const)).div_const 2)
    | ih a b => exact hfix a b z w
  exact ⟨mid, hcoe, hL_c, hR_c, heq4_c⟩

/-- Dyadic midpoint subdivisions `k / 2 ^ n` between `x` and `y`. -/
def dyadPt {X : Type*} (mid : X → X → X) (x y : X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x else y
  | n + 1, k =>
      if k % 2 = 0 then dyadPt mid x y n (k / 2)
      else mid (dyadPt mid x y n (k / 2)) (dyadPt mid x y n (k / 2 + 1))

lemma dyadPt_zero {X : Type*} (mid : X → X → X) (x y : X) (n : ℕ) :
    dyadPt mid x y n 0 = x := by
  induction n with
  | zero => simp [dyadPt]
  | succ n ih => simp [dyadPt, ih]

lemma dyadPt_pow {X : Type*} (mid : X → X → X) (x y : X) (n : ℕ) :
    dyadPt mid x y n (2 ^ n) = y := by
  induction n with
  | zero => simp [dyadPt]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    simp [dyadPt, hpow, ih]

lemma dyadPt_double {X : Type*} (mid : X → X → X) (x y : X) (n k : ℕ) :
    dyadPt mid x y (n + 1) (2 * k) = dyadPt mid x y n k := by
  simp [dyadPt]

lemma dyadPt_step_dist {X : Type*} [PseudoMetricSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) :
    ∀ n k : ℕ, k < 2 ^ n →
      dist (dyadPt mid x y n k) (dyadPt mid x y n (k + 1)) = dist x y / 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp [dyadPt]
  | succ n ih =>
    intro k hk
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj : j < 2 ^ n := by omega
      have h2j : j + j = 2 * j := by ring
      have heven : (2 * j) % 2 = 0 := by omega
      have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
      rw [h2j]
      simp only [dyadPt, heven, ite_true, hodd, ite_false,
        show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
      rw [hL, ih j hj, pow_succ]
      ring
    · have hj : j < 2 ^ n := by omega
      have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
      have heven : (2 * j + 1 + 1) % 2 = 0 := by omega
      simp only [dyadPt, hodd, ite_false, heven, ite_true,
        show (2 * j + 1) / 2 = j by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega]
      rw [hR, ih j hj, pow_succ]
      ring

lemma dyadPt_dist {X : Type*} [PseudoMetricSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) :
    ∀ n a b : ℕ, a ≤ b → b ≤ 2 ^ n →
      dist (dyadPt mid x y n a) (dyadPt mid x y n b) =
        ((b - a : ℕ) : ℝ) * dist x y / 2 ^ n := by
  intro n
  have hle : ∀ a b : ℕ, a ≤ b → b ≤ 2 ^ n →
      dist (dyadPt mid x y n a) (dyadPt mid x y n b) ≤
        ((b - a : ℕ) : ℝ) * dist x y / 2 ^ n := by
    intro a b hab hb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction m with
    | zero => simp
    | succ m ihm =>
      have hm1 : a + m ≤ 2 ^ n := by omega
      have hm2 : a + m < 2 ^ n := by omega
      calc dist (dyadPt mid x y n a) (dyadPt mid x y n (a + (m + 1)))
        _ ≤ dist (dyadPt mid x y n a) (dyadPt mid x y n (a + m)) +
            dist (dyadPt mid x y n (a + m)) (dyadPt mid x y n (a + m + 1)) :=
              dist_triangle _ _ _
        _ ≤ ((a + m - a : ℕ) : ℝ) * dist x y / 2 ^ n + dist x y / 2 ^ n :=
              add_le_add (ihm hm1) (dyadPt_step_dist mid hL hR x y n (a + m) hm2).le
        _ = ((a + (m + 1) - a : ℕ) : ℝ) * dist x y / 2 ^ n := by
              have h1 : a + m - a = m := by omega
              have h2 : a + (m + 1) - a = m + 1 := by omega
              rw [h1, h2]; push_cast; ring
  intro a b hab hb
  have h1 := hle 0 a (Nat.zero_le a) (hab.trans hb)
  have h2 := hle a b hab hb
  have h3 := hle b (2 ^ n) hb le_rfl
  rw [dyadPt_zero, Nat.sub_zero] at h1
  rw [dyadPt_pow] at h3
  have hsum : dist x y ≤ dist x (dyadPt mid x y n a) +
      dist (dyadPt mid x y n a) (dyadPt mid x y n b) + dist (dyadPt mid x y n b) y :=
    calc dist x y ≤ dist x (dyadPt mid x y n a) + dist (dyadPt mid x y n a) y :=
            dist_triangle _ _ _
      _ ≤ dist x (dyadPt mid x y n a) +
          (dist (dyadPt mid x y n a) (dyadPt mid x y n b) + dist (dyadPt mid x y n b) y) := by
            gcongr; exact dist_triangle _ _ _
      _ = _ := by ring
  have hsum_eq : (a : ℝ) * dist x y / 2 ^ n + ((b - a : ℕ) : ℝ) * dist x y / 2 ^ n +
      ((2 ^ n - b : ℕ) : ℝ) * dist x y / 2 ^ n = dist x y := by
    have hcast1 : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by rw [Nat.cast_sub hab]
    have hcast2 : ((2 ^ n - b : ℕ) : ℝ) = (2 ^ n : ℝ) - b := by
      rw [Nat.cast_sub hb]; push_cast; rfl
    rw [hcast1, hcast2]
    have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp; ring
  linarith

lemma dyadPt_convex {X : Type*} [PseudoMetricSpace X] (mid : X → X → X)
    (heq4 : ∀ a b c d : X, dist (mid a b) (mid c d) ≤ (dist a c + dist b d) / 2)
    (x y z w : X) :
    ∀ n k : ℕ, k ≤ 2 ^ n →
      dist (dyadPt mid x y n k) (dyadPt mid z w n k) ≤
        (1 - (k : ℝ) / 2 ^ n) * dist x z + ((k : ℝ) / 2 ^ n) * dist y w := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
      simp [dyadPt]
  | succ n ih =>
    intro k hk
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj : j ≤ 2 ^ n := by omega
      have h2j : j + j = 2 * j := by ring
      rw [h2j, dyadPt_double, dyadPt_double]
      have hcast : ((2 * j : ℕ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
        push_cast; rw [pow_succ]; ring
      rw [hcast]
      exact ih j hj
    · have hj1 : j ≤ 2 ^ n := by omega
      have hj2 : j + 1 ≤ 2 ^ n := by omega
      have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
      simp only [dyadPt, hodd, ite_false, show (2 * j + 1) / 2 = j by omega]
      have h1 := ih j hj1
      have h2 := ih (j + 1) hj2
      have h4 := heq4 (dyadPt mid x y n j) (dyadPt mid x y n (j + 1))
        (dyadPt mid z w n j) (dyadPt mid z w n (j + 1))
      have ha : (1 - ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) =
          ((1 - (j : ℝ) / 2 ^ n) + (1 - ((j + 1 : ℕ) : ℝ) / 2 ^ n)) / 2 := by
        push_cast; rw [pow_succ]; field_simp; ring
      have hb : ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1) =
          ((j : ℝ) / 2 ^ n + ((j + 1 : ℕ) : ℝ) / 2 ^ n) / 2 := by
        push_cast; rw [pow_succ]; field_simp; ring
      rw [ha, hb]
      linarith

/-- Constant-speed geodesic interpolation `dyadSeg` in a complete midpoint space. -/
noncomputable def dyadSeg {X : Type*} [TopologicalSpace X] (mid : X → X → X)
    (x y : X) (s : ℝ) : X :=
  letI : Nonempty X := ⟨x⟩
  if 0 ≤ s ∧ s ≤ 1 then
    Filter.limUnder Filter.atTop (fun n => dyadPt mid x y n ⌊s * 2 ^ n⌋₊)
  else if s < 0 then x else y

lemma dyadSeg_tendsto {X : Type*} [MetricSpace X] [CompleteSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2)
    (x y : X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Filter.Tendsto (fun n => dyadPt mid x y n ⌊s * 2 ^ n⌋₊) Filter.atTop
      (nhds (dyadSeg mid x y s)) := by
  have hcauchy : CauchySeq (fun n => dyadPt mid x y n ⌊s * 2 ^ n⌋₊) := by
    refine cauchySeq_of_le_geometric_two (C := dist x y) fun n => ?_
    let k := ⌊s * 2 ^ n⌋₊
    let k' := ⌊s * 2 ^ (n + 1)⌋₊
    have hk_le : (k : ℝ) ≤ s * 2 ^ n := Nat.floor_le (by positivity)
    have hk_lt : s * 2 ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk'_le : (k' : ℝ) ≤ s * 2 ^ (n + 1) := Nat.floor_le (by positivity)
    have hk'_lt : s * 2 ^ (n + 1) < (k' : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_pow : k ≤ 2 ^ n := by
      have h : (k : ℝ) ≤ (2 ^ n : ℕ) := by
        calc (k : ℝ) ≤ s * 2 ^ n := hk_le
          _ ≤ 1 * 2 ^ n := mul_le_mul_of_nonneg_right hs1 (by positivity)
          _ = (2 ^ n : ℕ) := by push_cast; ring
      exact_mod_cast h
    have hk'_pow : k' ≤ 2 ^ (n + 1) := by
      have h : (k' : ℝ) ≤ (2 ^ (n + 1) : ℕ) := by
        calc (k' : ℝ) ≤ s * 2 ^ (n + 1) := hk'_le
          _ ≤ 1 * 2 ^ (n + 1) := mul_le_mul_of_nonneg_right hs1 (by positivity)
          _ = (2 ^ (n + 1) : ℕ) := by push_cast; ring
      exact_mod_cast h
    have hlo : 2 * k ≤ k' := by
      have h : ((2 * k : ℕ) : ℝ) ≤ s * 2 ^ (n + 1) := by
        push_cast
        calc 2 * (k : ℝ) ≤ 2 * (s * 2 ^ n) := by linarith
          _ = s * 2 ^ (n + 1) := by rw [pow_succ]; ring
      exact Nat.le_floor h
    have hhi : k' ≤ 2 * k + 1 := by
      have h : (k' : ℝ) < (2 * k + 2 : ℝ) := by
        calc (k' : ℝ) ≤ s * 2 ^ (n + 1) := hk'_le
          _ = 2 * (s * 2 ^ n) := by rw [pow_succ]; ring
          _ < 2 * ((k : ℝ) + 1) := by linarith
          _ = 2 * k + 2 := by ring
      have hnat : k' < 2 * k + 2 := by exact_mod_cast h
      omega
    rw [← dyadPt_double mid x y n k]
    rcases Nat.le_or_eq_of_le_succ hhi with h_eq | h_eq
    · have h2k : k' = 2 * k := le_antisymm h_eq hlo
      rw [show ⌊s * 2 ^ (n + 1)⌋₊ = 2 * k from h2k, dist_self]
      have hd0 : 0 ≤ dist x y := dist_nonneg
      positivity
    · rw [show ⌊s * 2 ^ (n + 1)⌋₊ = 2 * k + 1 from h_eq,
        dyadPt_step_dist mid hL hR x y (n + 1) (2 * k) (by omega), pow_succ]
      have hring : dist x y / (2 ^ n * 2) = dist x y / 2 / 2 ^ n := by ring
      exact le_of_eq hring
  have hconv := cauchySeq_tendsto_of_complete hcauchy
  have : Nonempty X := ⟨x⟩
  have hseg : dyadSeg mid x y s =
      Filter.limUnder Filter.atTop (fun n => dyadPt mid x y n ⌊s * 2 ^ n⌋₊) := by
    simp [dyadSeg, hs0, hs1]
  rw [hseg]
  exact tendsto_nhds_limUnder hconv

lemma dyadSeg_zero {X : Type*} [MetricSpace X] [CompleteSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) :
    dyadSeg mid x y 0 = x := by
  have ht := dyadSeg_tendsto mid hL hR x y le_rfl zero_le_one
  have hconst : (fun n => dyadPt mid x y n ⌊(0 : ℝ) * 2 ^ n⌋₊) = fun _ => x := by
    ext n; simp [dyadPt_zero]
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma dyadSeg_one {X : Type*} [MetricSpace X] [CompleteSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) :
    dyadSeg mid x y 1 = y := by
  have ht := dyadSeg_tendsto mid hL hR x y zero_le_one le_rfl
  have hconst : (fun n => dyadPt mid x y n ⌊(1 : ℝ) * 2 ^ n⌋₊) = fun _ => y := by
    ext n
    have hfl : ⌊(1 : ℝ) * 2 ^ n⌋₊ = 2 ^ n := by
      have : (1 : ℝ) * 2 ^ n = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hfl, dyadPt_pow]
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma dyadSeg_dist {X : Type*} [MetricSpace X] [CompleteSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2)
    (x y : X) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (dyadSeg mid x y s) (dyadSeg mid x y t) = |t - s| * dist x y := by
  have hts : Filter.Tendsto (fun n => dyadPt mid x y n ⌊s * 2 ^ n⌋₊) Filter.atTop
      (nhds (dyadSeg mid x y s)) := dyadSeg_tendsto mid hL hR x y hs0 hs1
  have htt : Filter.Tendsto (fun n => dyadPt mid x y n ⌊t * 2 ^ n⌋₊) Filter.atTop
      (nhds (dyadSeg mid x y t)) := dyadSeg_tendsto mid hL hR x y ht0 ht1
  have hdist_lim : Filter.Tendsto
      (fun n => dist (dyadPt mid x y n ⌊s * 2 ^ n⌋₊) (dyadPt mid x y n ⌊t * 2 ^ n⌋₊))
      Filter.atTop (nhds (dist (dyadSeg mid x y s) (dyadSeg mid x y t))) :=
    hts.dist htt
  have hrat : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      Filter.Tendsto (fun n : ℕ => (⌊r * 2 ^ n⌋₊ : ℝ) / 2 ^ n) Filter.atTop (nhds r) := by
    intro r hr0 _
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hfl1 : (⌊r * 2 ^ n⌋₊ : ℝ) ≤ r * 2 ^ n := Nat.floor_le (by positivity)
    have hfl2 : r * 2 ^ n < (⌊r * 2 ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    rw [Real.dist_eq, abs_lt]
    have hN0 : (1 : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have h2n_lt : (n : ℝ) < 2 ^ n := by
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hinv : 1 / (2 ^ n : ℝ) < ε := by
      rw [div_lt_iff₀ h2n]
      rw [div_lt_iff₀ hε] at hN0
      have : (1 : ℝ) < (n : ℝ) * ε := hN0
      nlinarith [h2n_lt]
    constructor
    · have hlo : r * 2 ^ n - 1 < (⌊r * 2 ^ n⌋₊ : ℝ) := by linarith
      have hdiv : (r * 2 ^ n - 1) / 2 ^ n < (⌊r * 2 ^ n⌋₊ : ℝ) / 2 ^ n :=
        div_lt_div_of_pos_right hlo h2n
      rw [sub_div, mul_div_cancel_right₀ _ h2n.ne'] at hdiv
      linarith
    · have : (⌊r * 2 ^ n⌋₊ : ℝ) / 2 ^ n ≤ r := (div_le_iff₀ h2n).mpr hfl1
      linarith
  have hrhs_lim : Filter.Tendsto
      (fun n : ℕ => |((⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n) - ((⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n)| * dist x y)
      Filter.atTop (nhds (|t - s| * dist x y)) :=
    (((hrat ht0 ht1).sub (hrat hs0 hs1)).abs.mul_const (dist x y))
  have heq_fn : (fun n => dist (dyadPt mid x y n ⌊s * 2 ^ n⌋₊) (dyadPt mid x y n ⌊t * 2 ^ n⌋₊)) =
      (fun n : ℕ =>
        |((⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n) - ((⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n)| * dist x y) := by
    ext n
    let a := ⌊s * 2 ^ n⌋₊
    let b := ⌊t * 2 ^ n⌋₊
    have ha : a ≤ 2 ^ n := by
      have : (a : ℝ) ≤ 2 ^ n := (Nat.floor_le (by positivity)).trans
        (by nlinarith [show (0 : ℝ) ≤ 2 ^ n by positivity])
      exact_mod_cast this
    have hb : b ≤ 2 ^ n := by
      have : (b : ℝ) ≤ 2 ^ n := (Nat.floor_le (by positivity)).trans
        (by nlinarith [show (0 : ℝ) ≤ 2 ^ n by positivity])
      exact_mod_cast this
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    rcases le_total a b with hab | hba
    · rw [dyadPt_dist mid hL hR x y n a b hab hb, Nat.cast_sub hab]
      rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right
        (show (a : ℝ) ≤ b from by exact_mod_cast hab) (by positivity)))]
      dsimp [a, b]; field_simp
    · rw [dist_comm, dyadPt_dist mid hL hR x y n b a hba ha, Nat.cast_sub hba]
      rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right
        (show (b : ℝ) ≤ a from by exact_mod_cast hba) (by positivity)))]
      dsimp [a, b]; field_simp; ring
  rw [heq_fn] at hdist_lim
  exact tendsto_nhds_unique hdist_lim hrhs_lim

lemma dyadSeg_dist_left {X : Type*} [MetricSpace X] [CompleteSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2)
    (x y : X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist x (dyadSeg mid x y s) = s * dist x y := by
  have hx0 : x = dyadSeg mid x y 0 := (dyadSeg_zero mid hL hR x y).symm
  conv_lhs => arg 1; rw [hx0]
  rw [dyadSeg_dist mid hL hR x y le_rfl zero_le_one hs0 hs1, sub_zero, abs_of_nonneg hs0]

lemma dyadSeg_dist_right {X : Type*} [MetricSpace X] [CompleteSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2)
    (x y : X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist (dyadSeg mid x y s) y = (1 - s) * dist x y := by
  have hy1 : y = dyadSeg mid x y 1 := (dyadSeg_one mid hL hR x y).symm
  conv_lhs => arg 2; rw [hy1]
  rw [dyadSeg_dist mid hL hR x y hs0 hs1 zero_le_one le_rfl,
    abs_of_nonneg (sub_nonneg.mpr hs1)]

lemma dyadSeg_convex {X : Type*} [MetricSpace X] [CompleteSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2)
    (heq4 : ∀ a b c d : X, dist (mid a b) (mid c d) ≤ (dist a c + dist b d) / 2)
    (x y z w : X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist (dyadSeg mid x y s) (dyadSeg mid z w s) ≤
      (1 - s) * dist x z + s * dist y w := by
  have h1 := dyadSeg_tendsto mid hL hR x y hs0 hs1
  have h2 := dyadSeg_tendsto mid hL hR z w hs0 hs1
  have hlim : Filter.Tendsto
      (fun n => dist (dyadPt mid x y n ⌊s * 2 ^ n⌋₊) (dyadPt mid z w n ⌊s * 2 ^ n⌋₊))
      Filter.atTop (nhds (dist (dyadSeg mid x y s) (dyadSeg mid z w s))) := h1.dist h2
  have hrat : Filter.Tendsto (fun n : ℕ => (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n) Filter.atTop (nhds s) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hfl1 : (⌊s * 2 ^ n⌋₊ : ℝ) ≤ s * 2 ^ n := Nat.floor_le (by positivity)
    have hfl2 : s * 2 ^ n < (⌊s * 2 ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hN0 : (1 : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have h2n_lt : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hinv : 1 / (2 ^ n : ℝ) < ε := by
      rw [div_lt_iff₀ h2n]; rw [div_lt_iff₀ hε] at hN0; nlinarith [h2n_lt]
    rw [Real.dist_eq, abs_lt]
    constructor
    · have hlo : s * 2 ^ n - 1 < (⌊s * 2 ^ n⌋₊ : ℝ) := by linarith
      have hdiv : (s * 2 ^ n - 1) / 2 ^ n < (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n :=
        div_lt_div_of_pos_right hlo h2n
      rw [sub_div, mul_div_cancel_right₀ _ h2n.ne'] at hdiv
      linarith
    · have : (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n ≤ s := (div_le_iff₀ h2n).mpr hfl1
      linarith
  have hrhs : Filter.Tendsto
      (fun n : ℕ => (1 - (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n) * dist x z +
        ((⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n) * dist y w)
      Filter.atTop (nhds ((1 - s) * dist x z + s * dist y w)) :=
    (((tendsto_const_nhds.sub hrat).mul_const _).add (hrat.mul_const _))
  refine le_of_tendsto_of_tendsto' hlim hrhs fun n => ?_
  apply dyadPt_convex mid heq4
  have : (⌊s * 2 ^ n⌋₊ : ℝ) ≤ 2 ^ n :=
    (Nat.floor_le (by positivity)).trans (by nlinarith [show (0 : ℝ) ≤ 2 ^ n by positivity])
  exact_mod_cast this

/-- Uniqueness of geodesic points from unique midpoints and midpoint stability `(4)`. -/
lemma geodesic_point_unique {X : Type*} [MetricSpace X] (mid : X → X → X)
    (seg : X → X → ℝ → X)
    (hseg_zero : ∀ a b, seg a b 0 = a)
    (hseg_one : ∀ a b, seg a b 1 = b)
    (hseg_dist : ∀ (a b : X) {s t : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      dist (seg a b s) (seg a b t) = |t - s| * dist a b)
    (huniq_mid : ∀ a b m : X, dist a m = dist a b / 2 → dist m b = dist a b / 2 →
      m = mid a b)
    {x y p : X} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hL : dist x p = s * dist x y) (hR : dist p y = (1 - s) * dist x y) :
    p = seg x y s := by
  by_cases hs_eq0 : s = 0
  · subst hs_eq0
    rw [zero_mul] at hL
    rw [hseg_zero]
    exact (dist_eq_zero.mp hL).symm
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    rw [sub_self, zero_mul] at hR
    rw [hseg_one]
    exact dist_eq_zero.mp hR
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq0)
  have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_eq1
  let γ : ℝ → X := fun t => if t ≤ s then seg x p (t / s) else seg p y ((t - s) / (1 - s))
  have hγ_seg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      dist (γ a) (γ b) = (b - a) * dist x y := by
    intro a b ha hab hb
    have hγ_left : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → dist x (γ t) = t * dist x y := by
      intro t ht0 ht1
      dsimp [γ]
      split_ifs with hts
      · have h0 : 0 ≤ t / s := div_nonneg ht0 hs_pos.le
        have h1 : t / s ≤ 1 := (div_le_one hs_pos).mpr hts
        have hx0 : x = seg x p 0 := (hseg_zero x p).symm
        conv_lhs => arg 1; rw [hx0]
        rw [hseg_dist x p le_rfl zero_le_one h0 h1, sub_zero, abs_of_nonneg h0, hL]
        field_simp [hs_pos.ne']
      · have h0 : 0 ≤ (t - s) / (1 - s) := div_nonneg (by linarith) (by linarith)
        have h1 : (t - s) / (1 - s) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hdist_p : dist p (seg p y ((t - s) / (1 - s))) = (t - s) * dist x y := by
          have hp0 : p = seg p y 0 := (hseg_zero p y).symm
          conv_lhs => arg 1; rw [hp0]
          rw [hseg_dist p y le_rfl zero_le_one h0 h1, sub_zero, abs_of_nonneg h0, hR]
          field_simp [show 1 - s ≠ 0 by linarith]
        have hdist_y : dist (seg p y ((t - s) / (1 - s))) y = (1 - t) * dist x y := by
          have hy1 : y = seg p y 1 := (hseg_one p y).symm
          conv_lhs => arg 2; rw [hy1]
          rw [hseg_dist p y h0 h1 zero_le_one le_rfl,
            abs_of_nonneg (sub_nonneg.mpr h1), hR]
          field_simp [show 1 - s ≠ 0 by linarith]; ring
        have hu : dist x (seg p y ((t - s) / (1 - s))) ≤ t * dist x y :=
          (dist_triangle _ p _).trans_eq (by rw [hL, hdist_p]; ring)
        have hl : t * dist x y ≤ dist x (seg p y ((t - s) / (1 - s))) := by
          linarith [dist_triangle x (seg p y ((t - s) / (1 - s))) y, hdist_y]
        exact le_antisymm hu hl
    have hγ_right : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → dist (γ t) y = (1 - t) * dist x y := by
      intro t ht0 ht1
      have h1 : dist (γ t) y ≤ (1 - t) * dist x y := by
        dsimp [γ]
        split_ifs with hts
        · have h0 : 0 ≤ t / s := div_nonneg ht0 hs_pos.le
          have h1s : t / s ≤ 1 := (div_le_one hs_pos).mpr hts
          have htp : dist (seg x p (t / s)) p = (s - t) * dist x y := by
            calc dist (seg x p (t / s)) p
              _ = dist (seg x p (t / s)) (seg x p 1) := by rw [hseg_one]
              _ = |1 - t / s| * dist x p := hseg_dist x p h0 h1s zero_le_one le_rfl
              _ = (1 - t / s) * (s * dist x y) := by
                    rw [abs_of_nonneg (sub_nonneg.mpr h1s), hL]
              _ = (s - t) * dist x y := by field_simp [hs_pos.ne']
          exact (dist_triangle _ p _).trans_eq (by rw [htp, hR]; ring)
        · have h0 : 0 ≤ (t - s) / (1 - s) := div_nonneg (by linarith) (by linarith)
          have h1s : (t - s) / (1 - s) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have heq_y : dist (seg p y ((t - s) / (1 - s))) y = (1 - t) * dist x y := by
            calc dist (seg p y ((t - s) / (1 - s))) y
              _ = dist (seg p y ((t - s) / (1 - s))) (seg p y 1) := by rw [hseg_one]
              _ = |1 - (t - s) / (1 - s)| * dist p y := hseg_dist p y h0 h1s zero_le_one le_rfl
              _ = (1 - (t - s) / (1 - s)) * ((1 - s) * dist x y) := by
                    rw [abs_of_nonneg (sub_nonneg.mpr h1s), hR]
              _ = (1 - t) * dist x y := by
                    field_simp [show 1 - s ≠ 0 by linarith]; ring
          exact heq_y.le
      have h2 : (1 - t) * dist x y ≤ dist (γ t) y := by
        linarith [dist_triangle x (γ t) y, hγ_left t ht0 ht1]
      exact le_antisymm h1 h2
    have hub : dist (γ a) (γ b) ≤ (b - a) * dist x y := by
      rcases le_or_gt a s with ha_s | ha_s <;> rcases le_or_gt b s with hb_s | hb_s
      · have heq : dist (γ a) (γ b) = (b - a) * dist x y := by
          dsimp [γ]; simp only [ha_s, hb_s, if_true]
          rw [hseg_dist x p (div_nonneg ha hs_pos.le) ((div_le_one hs_pos).mpr ha_s)
              (div_nonneg (ha.trans hab) hs_pos.le) ((div_le_one hs_pos).mpr hb_s),
            abs_of_nonneg (by rw [← sub_div]; exact div_nonneg (by linarith) hs_pos.le), hL]
          field_simp [hs_pos.ne']
        exact heq.le
      · have hga : γ a = seg x p (a / s) := by dsimp [γ]; simp [ha_s]
        have hgb : γ b = seg p y ((b - s) / (1 - s)) := by dsimp [γ]; simp [not_le.mpr hb_s]
        have h1 : dist (γ a) p = (s - a) * dist x y := by
          rw [hga]
          have ha0 := div_nonneg ha hs_pos.le
          have ha1 := (div_le_one hs_pos).mpr ha_s
          calc dist (seg x p (a / s)) p
            _ = dist (seg x p (a / s)) (seg x p 1) := by rw [hseg_one]
            _ = |1 - a / s| * dist x p := hseg_dist x p ha0 ha1 zero_le_one le_rfl
            _ = (1 - a / s) * (s * dist x y) := by
                  rw [abs_of_nonneg (sub_nonneg.mpr ha1), hL]
            _ = (s - a) * dist x y := by field_simp [hs_pos.ne']
        have h2 : dist p (γ b) = (b - s) * dist x y := by
          rw [hgb]
          have hb0 := div_nonneg (sub_nonneg.mpr hb_s.le) (sub_pos.mpr hs_lt1).le
          have hb1 : (b - s) / (1 - s) ≤ 1 := (div_le_one (sub_pos.mpr hs_lt1)).mpr (by linarith)
          calc dist p (seg p y ((b - s) / (1 - s)))
            _ = dist (seg p y 0) (seg p y ((b - s) / (1 - s))) := by rw [hseg_zero]
            _ = |(b - s) / (1 - s) - 0| * dist p y := hseg_dist p y le_rfl zero_le_one hb0 hb1
            _ = ((b - s) / (1 - s)) * ((1 - s) * dist x y) := by
                  rw [sub_zero, abs_of_nonneg hb0, hR]
            _ = (b - s) * dist x y := by field_simp [show 1 - s ≠ 0 by linarith]
        exact (dist_triangle _ p _).trans_eq (by rw [h1, h2]; ring)
      · exact False.elim (not_lt.mpr (hab.trans hb_s) ha_s)
      · have ha0 := div_nonneg (sub_nonneg.mpr ha_s.le) (sub_pos.mpr hs_lt1).le
        have ha1 : (a - s) / (1 - s) ≤ 1 := (div_le_one (sub_pos.mpr hs_lt1)).mpr (by linarith)
        have hb0 := div_nonneg (sub_nonneg.mpr hb_s.le) (sub_pos.mpr hs_lt1).le
        have hb1 : (b - s) / (1 - s) ≤ 1 := (div_le_one (sub_pos.mpr hs_lt1)).mpr (by linarith)
        have heq : dist (γ a) (γ b) = (b - a) * dist x y := by
          dsimp [γ]; simp only [not_le.mpr ha_s, not_le.mpr hb_s, if_false]
          rw [hseg_dist p y ha0 ha1 hb0 hb1, ← sub_div,
            abs_of_nonneg (div_nonneg (by linarith) (sub_pos.mpr hs_lt1).le), hR]
          field_simp [show 1 - s ≠ 0 by linarith]; ring
        exact heq.le
    have hlb : (b - a) * dist x y ≤ dist (γ a) (γ b) := by
      have htri : dist x y ≤ dist x (γ a) + dist (γ a) (γ b) + dist (γ b) y :=
        (dist_triangle x (γ a) y).trans (by
          rw [add_assoc]; exact add_le_add_right (dist_triangle _ _ _) _)
      rw [hγ_left a ha (hab.trans hb), hγ_right b (ha.trans hab) hb] at htri
      linarith
    exact le_antisymm hub hlb
  have hseg_eq : ∀ n k : ℕ, k ≤ 2 ^ n →
      γ ((k : ℝ) / 2 ^ n) = dyadPt mid x y n k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · simp [γ, dyadPt, hseg_zero, hs_pos.le]
      · have : ¬(1 : ℝ) ≤ s := not_le.mpr hs_lt1
        simp [γ, dyadPt, this, div_self (show 1 - s ≠ 0 by linarith), hseg_one]
    | succ n ih =>
      intro k hk
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj : j ≤ 2 ^ n := by omega
        have h2j : j + j = 2 * j := by ring
        rw [h2j, dyadPt_double]
        have hcast : ((2 * j : ℕ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
          push_cast; rw [pow_succ]; ring
        rw [hcast]
        exact ih j hj
      · have hj1 : j ≤ 2 ^ n := by omega
        have hj2 : j + 1 ≤ 2 ^ n := by omega
        have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
        simp only [dyadPt, hodd, ite_false, show (2 * j + 1) / 2 = j by omega]
        rw [← ih j hj1, ← ih (j + 1) hj2]
        let a : ℝ := (j : ℝ) / 2 ^ n
        let b : ℝ := ((j + 1 : ℕ) : ℝ) / 2 ^ n
        let m : ℝ := ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)
        have ha0 : 0 ≤ a := by positivity
        have ha1 : a ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj1) (by positivity)
        have hb1 : b ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj2) (by positivity)
        have hab : a ≤ b := by
          dsimp [a, b]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j)
            (by positivity)
        have hm_mid : m = (a + b) / 2 := by
          dsimp [a, b, m]; push_cast; rw [pow_succ]; field_simp; ring
        have hm1 : dist (γ a) (γ m) = dist (γ a) (γ b) / 2 := by
          rw [hγ_seg a m ha0 (by linarith) (by linarith), hγ_seg a b ha0 hab hb1, hm_mid]; ring
        have hm2 : dist (γ m) (γ b) = dist (γ a) (γ b) / 2 := by
          rw [hγ_seg m b (by linarith) (by linarith) hb1, hγ_seg a b ha0 hab hb1, hm_mid]; ring
        exact huniq_mid (γ a) (γ b) (γ m) hm1 hm2
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro a ha ε hε
    refine ⟨ε / (dist x y + 1), by positivity, fun b hb hba => ?_⟩
    rcases le_total a b with hab | hba'
    · rw [dist_comm, hγ_seg a b ha.1 hab hb.2]
      calc (b - a) * dist x y ≤ |b - a| * (dist x y + 1) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hab)]
              exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ < (ε / (dist x y + 1)) * (dist x y + 1) := by
              rw [Real.dist_eq] at hba
              exact mul_lt_mul_of_pos_right hba (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
    · rw [hγ_seg b a hb.1 hba' ha.2]
      calc (a - b) * dist x y ≤ |b - a| * (dist x y + 1) := by
              rw [abs_of_nonpos (sub_nonpos.mpr hba'), neg_sub]
              exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hba')
        _ < (ε / (dist x y + 1)) * (dist x y + 1) := by
              rw [Real.dist_eq] at hba
              exact mul_lt_mul_of_pos_right hba (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
  have hσ_eq : ∀ n k : ℕ, k ≤ 2 ^ n →
      seg x y ((k : ℝ) / 2 ^ n) = dyadPt mid x y n k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · simp [dyadPt, hseg_zero]
      · simp [dyadPt, hseg_one]
    | succ n ih =>
      intro k hk
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj : j ≤ 2 ^ n := by omega
        have h2j : j + j = 2 * j := by ring
        rw [h2j, dyadPt_double]
        have hcast : ((2 * j : ℕ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
          push_cast; rw [pow_succ]; ring
        rw [hcast]
        exact ih j hj
      · have hj1 : j ≤ 2 ^ n := by omega
        have hj2 : j + 1 ≤ 2 ^ n := by omega
        have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
        simp only [dyadPt, hodd, ite_false, show (2 * j + 1) / 2 = j by omega]
        rw [← ih j hj1, ← ih (j + 1) hj2]
        let a : ℝ := (j : ℝ) / 2 ^ n
        let b : ℝ := ((j + 1 : ℕ) : ℝ) / 2 ^ n
        let m : ℝ := ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)
        have ha0 : 0 ≤ a := by positivity
        have ha1 : a ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj1) (by positivity)
        have hb0 : 0 ≤ b := by positivity
        have hb1 : b ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj2) (by positivity)
        have hm0 : 0 ≤ m := by positivity
        have hm1 : m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
        have hab : a ≤ b := by
          dsimp [a, b]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j)
            (by positivity)
        have hm_mid : m = (a + b) / 2 := by
          dsimp [a, b, m]; push_cast; rw [pow_succ]; field_simp; ring
        have h1 : dist (seg x y a) (seg x y m) = dist (seg x y a) (seg x y b) / 2 := by
          rw [hseg_dist x y ha0 ha1 hm0 hm1, hseg_dist x y ha0 ha1 hb0 hb1,
            abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr hab), hm_mid]; ring
        have h2 : dist (seg x y m) (seg x y b) = dist (seg x y a) (seg x y b) / 2 := by
          rw [hseg_dist x y hm0 hm1 hb0 hb1, hseg_dist x y ha0 ha1 hb0 hb1,
            abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr hab), hm_mid]; ring
        exact huniq_mid (seg x y a) (seg x y b) (seg x y m) h1 h2
  have hσ_cont : ContinuousOn (fun t => seg x y t) (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro a ha ε hε
    refine ⟨ε / (dist x y + 1), by positivity, fun b hb hba => ?_⟩
    rw [dist_comm, hseg_dist x y ha.1 ha.2 hb.1 hb.2]
    calc |b - a| * dist x y ≤ |b - a| * (dist x y + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (dist x y + 1)) * (dist x y + 1) := by
            rw [Real.dist_eq] at hba
            exact mul_lt_mul_of_pos_right hba (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hp_eq : γ s = p := by
    dsimp [γ]; rw [if_pos le_rfl, div_self hs_pos.ne', hseg_one]
  rw [← hp_eq]
  have hdense : ∀ n : ℕ, ∃ k : ℕ, k ≤ 2 ^ n ∧ |((k : ℝ) / 2 ^ n) - s| ≤ 1 / 2 ^ n := by
    intro n
    let k := ⌊s * 2 ^ n⌋₊
    have hk_le : k ≤ 2 ^ n := by
      have : (k : ℝ) ≤ 2 ^ n := (Nat.floor_le (by positivity)).trans
        (by nlinarith [show (0 : ℝ) ≤ 2 ^ n by positivity])
      exact_mod_cast this
    have hk1 : (k : ℝ) ≤ s * 2 ^ n := Nat.floor_le (by positivity)
    have hk2 : s * 2 ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    refine ⟨k, hk_le, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hnum : s * 2 ^ n - 1 ≤ (k : ℝ) := by linarith
      have hdiv : (s * 2 ^ n - 1) / 2 ^ n ≤ (k : ℝ) / 2 ^ n :=
        div_le_div_of_nonneg_right hnum h2n.le
      rw [sub_div, mul_div_cancel_right₀ _ h2n.ne'] at hdiv
      linarith
    · have hdiv : (k : ℝ) / 2 ^ n ≤ s := (div_le_iff₀ h2n).mpr hk1
      linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n by positivity]
  choose k hk_le hk_dist using hdense
  have htend_k : Filter.Tendsto (fun n => (k n : ℝ) / 2 ^ n) Filter.atTop (nhds s) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hN0 : (1 : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have h2n_lt : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hinv : 1 / (2 ^ n : ℝ) < ε := by
      rw [div_lt_iff₀ h2n]; rw [div_lt_iff₀ hε] at hN0; nlinarith [h2n_lt]
    rw [Real.dist_eq]
    exact (hk_dist n).trans_lt hinv
  have hmem : ∀ n, ((k n : ℝ) / 2 ^ n) ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk_le n) (by positivity)⟩
  have hlim1 : Filter.Tendsto (fun n => γ ((k n : ℝ) / 2 ^ n)) Filter.atTop (nhds (γ s)) :=
    (hγ_cont s ⟨hs0, hs1⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      htend_k (Filter.Eventually.of_forall hmem))
  have hlim2 : Filter.Tendsto (fun n => seg x y ((k n : ℝ) / 2 ^ n)) Filter.atTop
      (nhds (seg x y s)) :=
    (hσ_cont s ⟨hs0, hs1⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      htend_k (Filter.Eventually.of_forall hmem))
  have heq_seq : (fun n => γ ((k n : ℝ) / 2 ^ n)) = fun n => seg x y ((k n : ℝ) / 2 ^ n) := by
    ext n; rw [hseg_eq n (k n) (hk_le n), hσ_eq n (k n) (hk_le n)]
  rw [heq_seq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### Section 2C (`geometry.md §4`): Sectors, Blowup, and Full `CAT(0)` `(8)`–`(9)` -/

private lemma pos_convex_comb {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < (1 - t) * a + t * b := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · linarith
  · have h1 : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) ha.le
    have h2 : 0 < t * b := mul_pos ht_pos hb
    linarith

private lemma sector_cosine_from_norm {X : Type*} [PseudoMetricSpace X]
    {a b : ℝ → X} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (N : (Fin 2 → ℝ) → ℝ) (hN0 : N 0 = 0) (hNneg : ∀ w, N (-w) = N w)
    (hNhom : ∀ (t : ℝ) (w : Fin 2 → ℝ), N (t • w) = |t| * N w)
    (hNtri : ∀ w₁ w₂, N (w₁ + w₂) ≤ N w₁ + N w₂)
    (hpar : ∀ x y : Fin 2 → ℝ, N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * N x ^ 2 + 2 * N y ^ 2)
    (hNe₀ : N ![1, 0] = A) (hNe₁ : N ![0, 1] = B)
    (hdist : ∀ T : ℝ, 0 ≤ T → dist (a T) (b 1) = N (T • ![1, 0] - ![0, 1])) :
    ∃ u : ℝ, |u| ≤ 1 ∧ ∀ T : ℝ, 0 ≤ T →
      dist (a T) (b 1) = Real.sqrt ((T * A) ^ 2 + B ^ 2 - 2 * T * A * B * u) := by
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  change N e₀ = A at hNe₀
  change N e₁ = B at hNe₁
  obtain ⟨hsym, hdiag, hadd, hsmul⟩ :=
    Geometry.parallelogram_implies_inner_product N hN0 hNhom hNtri hpar
  let Bfn : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y => (N (x + y) ^ 2 - N (x - y) ^ 2) / 4
  let u : ℝ := Bfn e₀ e₁ / (A * B)
  have hu_bd : |u| ≤ 1 := by
    have hplus : N (e₀ + e₁) ≤ A + B := (hNtri e₀ e₁).trans_eq (by rw [hNe₀, hNe₁])
    have hminus_lo : A - B ≤ N (e₀ - e₁) := by
      have := hNtri (e₀ - e₁) e₁; rw [sub_add_cancel, hNe₀, hNe₁] at this; linarith
    have hminus_hi : B - A ≤ N (e₀ - e₁) := by
      have := hNtri (e₁ - e₀) e₀
      rw [sub_add_cancel, ← neg_sub e₀ e₁, hNneg, hNe₀, hNe₁] at this; linarith
    have hminus_sq : (A - B) ^ 2 ≤ N (e₀ - e₁) ^ 2 := by
      rcases le_total A B with hab | hba
      · rw [← neg_sq (A - B), neg_sub]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hab) hminus_hi 2
      · exact pow_le_pow_left₀ (sub_nonneg.mpr hba) hminus_lo 2
    have hN0_e : 0 ≤ N (e₀ + e₁) := by
      have h0 : 0 ≤ 2 * N (e₀ + e₁) := by
        have := hNtri (e₀ + e₁) (-(e₀ + e₁))
        rw [add_neg_cancel, hN0, hNneg] at this; linarith
      linarith
    have hplus_sq : N (e₀ + e₁) ^ 2 ≤ (A + B) ^ 2 :=
      pow_le_pow_left₀ hN0_e hplus 2
    have hB_hi : Bfn e₀ e₁ ≤ A * B := by
      change (N (e₀ + e₁) ^ 2 - N (e₀ - e₁) ^ 2) / 4 ≤ A * B
      nlinarith [hplus_sq, hminus_sq]
    have hplus_lo : (A - B) ^ 2 ≤ N (e₀ + e₁) ^ 2 := by
      have h1 : A - B ≤ N (e₀ + e₁) := by
        have := hNtri (e₀ + e₁) (-e₁)
        rw [add_neg_cancel_right, hNneg, hNe₀, hNe₁] at this; linarith
      have h2 : B - A ≤ N (e₀ + e₁) := by
        have hab : e₀ + e₁ + (-e₀) = e₁ := by abel
        have htri := hNtri (e₀ + e₁) (-e₀)
        rw [hab, hNneg, hNe₀, hNe₁] at htri; linarith
      rcases le_total A B with hab | hba
      · rw [← neg_sq (A - B), neg_sub]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hab) h2 2
      · exact pow_le_pow_left₀ (sub_nonneg.mpr hba) h1 2
    have hminus_bd : N (e₀ - e₁) ^ 2 ≤ (A + B) ^ 2 := by
      have h1 : N (e₀ - e₁) ≤ A + B := by
        calc N (e₀ - e₁) = N (e₀ + (-e₁)) := by rw [sub_eq_add_neg]
          _ ≤ N e₀ + N (-e₁) := hNtri _ _
          _ = A + B := by rw [hNneg, hNe₀, hNe₁]
      have h0 : 0 ≤ N (e₀ - e₁) := by
        have := hNtri (e₀ - e₁) (-(e₀ - e₁))
        rw [add_neg_cancel, hN0, hNneg] at this; linarith
      exact pow_le_pow_left₀ h0 h1 2
    have hB_lo : -(A * B) ≤ Bfn e₀ e₁ := by
      change -(A * B) ≤ (N (e₀ + e₁) ^ 2 - N (e₀ - e₁) ^ 2) / 4
      nlinarith [hplus_lo, hminus_bd]
    rw [abs_le]
    have hAB : 0 < A * B := mul_pos hA hB
    exact ⟨by dsimp [u]; rw [le_div_iff₀ hAB]; linarith,
           by dsimp [u]; rw [div_le_iff₀ hAB]; linarith⟩
  refine ⟨u, hu_bd, fun T hT => ?_⟩
  have hdist_eq : dist (a T) (b 1) = N (T • e₀ - e₁) := hdist T hT
  have hsq : N (T • e₀ - e₁) ^ 2 = (T * A) ^ 2 + B ^ 2 - 2 * T * A * B * u := by
    have hsym' : ∀ x y, Bfn x y = Bfn y x := hsym
    have hdiag' : ∀ x, Bfn x x = N x ^ 2 := hdiag
    have hadd' : ∀ x₁ x₂ y, Bfn (x₁ + x₂) y = Bfn x₁ y + Bfn x₂ y := hadd
    have hsmul' : ∀ t x y, Bfn (t • x) y = t * Bfn x y := hsmul
    change _ = (T * A) ^ 2 + B ^ 2 - 2 * T * A * B * (Bfn e₀ e₁ / (A * B))
    rw [← hdiag' (T • e₀ - e₁)]
    have hlin : Bfn (T • e₀ - e₁) (T • e₀ - e₁) =
        T ^ 2 * Bfn e₀ e₀ + Bfn e₁ e₁ - 2 * T * Bfn e₀ e₁ := by
      have hsub1 : ∀ x y z, Bfn (x - y) z = Bfn x z - Bfn y z := fun x y z => by
        rw [sub_eq_add_neg, hadd', ← neg_one_smul ℝ y, hsmul']; ring
      have hsub2 : ∀ x y z, Bfn x (y - z) = Bfn x y - Bfn x z := fun x y z => by
        rw [hsym' x (y - z), hsub1, hsym' y x, hsym' z x]
      rw [hsub1, hsub2, hsub2]
      rw [hsmul' T e₀ (T • e₀), hsym' e₀ (T • e₀), hsmul' T e₀ e₀]
      rw [hsmul' T e₀ e₁, hsym' e₁ (T • e₀), hsmul' T e₀ e₁]
      ring
    rw [hlin, hdiag' e₀, hdiag' e₁, hNe₀, hNe₁]
    field_simp [hA.ne', hB.ne']
  have hN_nn : 0 ≤ N (T • e₀ - e₁) := by rw [← hdist_eq]; exact dist_nonneg
  rw [hdist_eq, ← Real.sqrt_sq hN_nn, hsq]

/-- Flat sector cosine formula for two constant-speed rays from a common origin
(`geometry.md §4`, Sectors). -/
lemma sector_cosine_formula {X : Type*} [MetricSpace X] [CompleteSpace X]
    (heq3 : MetricSatisfiesEq3 X) (mid : X → X → X) (seg : X → X → ℝ → X)
    (hseg_zero : ∀ a b : X, seg a b 0 = a)
    (hseg_one : ∀ a b : X, seg a b 1 = b)
    (hseg_dist : ∀ (a b : X) {s t : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      dist (seg a b s) (seg a b t) = |t - s| * dist a b)
    (hseg_convex : ∀ (a b c d : X) {s : ℝ}, 0 ≤ s → s ≤ 1 →
      dist (seg a b s) (seg c d s) ≤ (1 - s) * dist a c + s * dist b d)
    (huniq_mid : ∀ a b m : X, dist a m = dist a b / 2 → dist m b = dist a b / 2 →
      m = mid a b)
    {a b : ℝ → X} {A B c : ℝ} (h0 : a 0 = b 0) (hA : 0 < A) (hB : 0 < B) (hc : 0 ≤ c)
    (ha_dist : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → dist (a r) (a r') = A * |r - r'|)
    (hb_dist : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → dist (b r) (b r') = B * |r - r'|)
    (hab_dist : ∀ r : ℝ, 0 ≤ r → dist (a r) (b r) = c * r) :
    ∃ u : ℝ, |u| ≤ 1 ∧ ∀ T : ℝ, 0 ≤ T →
      dist (a T) (b 1) = Real.sqrt ((T * A) ^ 2 + B ^ 2 - 2 * T * A * B * u) := by
  have huniq_pt : ∀ {x y p : X} {s : ℝ}, 0 ≤ s → s ≤ 1 →
      dist x p = s * dist x y → dist p y = (1 - s) * dist x y → p = seg x y s :=
    fun hs0 hs1 hL hR =>
      geodesic_point_unique mid seg hseg_zero hseg_one hseg_dist huniq_mid hs0 hs1 hL hR
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hab_eq : ∀ r : ℝ, 0 ≤ r → a r = b r := fun r hr =>
      dist_eq_zero.mp ((hab_dist r hr).trans (zero_mul r))
    have hAB : A = B := by
      have h1 := ha_dist 0 1 le_rfl zero_le_one
      have h2 := hb_dist 0 1 le_rfl zero_le_one
      rw [h0, hab_eq 1 zero_le_one] at h1
      rw [zero_sub, abs_neg, abs_one, mul_one] at h1 h2
      linarith
    refine ⟨1, by norm_num, fun T hT => ?_⟩
    rw [← hab_eq 1 zero_le_one, ha_dist T 1 hT zero_le_one, ← hAB]
    have hsq : (T * A) ^ 2 + A ^ 2 - 2 * T * A * A * 1 = (A * (T - 1)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hA]
  let F : (Fin 2 → ℝ) → X := fun p =>
    if p 0 + p 1 = 0 then a 0 else seg (a (p 0 + p 1)) (b (p 0 + p 1)) (p 1 / (p 0 + p 1))
  let Q : (Fin 2 → ℝ) → Prop := fun p => 0 ≤ p 0 ∧ 0 ≤ p 1
  let Qint : (Fin 2 → ℝ) → Prop := fun p => 0 < p 0 ∧ 0 < p 1
  have hF_bd : ∀ p : Fin 2 → ℝ, Q p →
      dist (a (p 0 + p 1)) (F p) = c * p 1 ∧ dist (F p) (b (p 0 + p 1)) = c * p 0 := by
    intro p ⟨hp0, hp1⟩
    dsimp [F]
    split_ifs with hr
    · have hp0' : p 0 = 0 := by linarith
      have hp1' : p 1 = 0 := by linarith
      simp [hp0', hp1', h0]
    · have hr_pos : 0 < p 0 + p 1 := lt_of_le_of_ne (by linarith) (Ne.symm hr)
      have hθ0 : 0 ≤ p 1 / (p 0 + p 1) := div_nonneg hp1 hr_pos.le
      have hθ1 : p 1 / (p 0 + p 1) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
      have hL : dist (a (p 0 + p 1)) (seg (a (p 0 + p 1)) (b (p 0 + p 1)) (p 1 / (p 0 + p 1))) =
          c * p 1 := by
        calc dist (a (p 0 + p 1)) (seg (a (p 0 + p 1)) (b (p 0 + p 1)) (p 1 / (p 0 + p 1)))
          _ = dist (seg (a (p 0 + p 1)) (b (p 0 + p 1)) 0)
                (seg (a (p 0 + p 1)) (b (p 0 + p 1)) (p 1 / (p 0 + p 1))) := by rw [hseg_zero]
          _ = |p 1 / (p 0 + p 1) - 0| * dist (a (p 0 + p 1)) (b (p 0 + p 1)) :=
                hseg_dist _ _ le_rfl zero_le_one hθ0 hθ1
          _ = (p 1 / (p 0 + p 1)) * (c * (p 0 + p 1)) := by
                rw [sub_zero, abs_of_nonneg hθ0, hab_dist _ hr_pos.le]
          _ = c * p 1 := by field_simp [hr_pos.ne']
      have hR : dist (seg (a (p 0 + p 1)) (b (p 0 + p 1)) (p 1 / (p 0 + p 1))) (b (p 0 + p 1)) =
          c * p 0 := by
        calc dist (seg (a (p 0 + p 1)) (b (p 0 + p 1)) (p 1 / (p 0 + p 1))) (b (p 0 + p 1))
          _ = dist (seg (a (p 0 + p 1)) (b (p 0 + p 1)) (p 1 / (p 0 + p 1)))
                (seg (a (p 0 + p 1)) (b (p 0 + p 1)) 1) := by rw [hseg_one]
          _ = |1 - p 1 / (p 0 + p 1)| * dist (a (p 0 + p 1)) (b (p 0 + p 1)) :=
                hseg_dist _ _ hθ0 hθ1 zero_le_one le_rfl
          _ = (1 - p 1 / (p 0 + p 1)) * (c * (p 0 + p 1)) := by
                rw [abs_of_nonneg (sub_nonneg.mpr hθ1), hab_dist _ hr_pos.le]
          _ = c * p 0 := by field_simp [hr_pos.ne']; ring
      exact ⟨hL, hR⟩
  have ha_seg : ∀ r₁ r₂ t : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ t → t ≤ 1 →
      a ((1 - t) * r₁ + t * r₂) = seg (a r₁) (a r₂) t := by
    intro r₁ r₂ t hr₁ hr₂ ht0 ht1
    have hr : 0 ≤ (1 - t) * r₁ + t * r₂ := by nlinarith
    have hL : dist (a r₁) (a ((1 - t) * r₁ + t * r₂)) = t * dist (a r₁) (a r₂) := by
      rw [ha_dist r₁ _ hr₁ hr, ha_dist r₁ r₂ hr₁ hr₂]
      have hdiff : r₁ - ((1 - t) * r₁ + t * r₂) = t * (r₁ - r₂) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg ht0]; ring
    have hR : dist (a ((1 - t) * r₁ + t * r₂)) (a r₂) = (1 - t) * dist (a r₁) (a r₂) := by
      rw [ha_dist _ r₂ hr hr₂, ha_dist r₁ r₂ hr₁ hr₂]
      have hdiff : (1 - t) * r₁ + t * r₂ - r₂ = (1 - t) * (r₁ - r₂) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1)]; ring
    exact huniq_pt ht0 ht1 hL hR
  have hb_seg : ∀ r₁ r₂ t : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ t → t ≤ 1 →
      b ((1 - t) * r₁ + t * r₂) = seg (b r₁) (b r₂) t := by
    intro r₁ r₂ t hr₁ hr₂ ht0 ht1
    have hr : 0 ≤ (1 - t) * r₁ + t * r₂ := by nlinarith
    have hL : dist (b r₁) (b ((1 - t) * r₁ + t * r₂)) = t * dist (b r₁) (b r₂) := by
      rw [hb_dist r₁ _ hr₁ hr, hb_dist r₁ r₂ hr₁ hr₂]
      have hdiff : r₁ - ((1 - t) * r₁ + t * r₂) = t * (r₁ - r₂) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg ht0]; ring
    have hR : dist (b ((1 - t) * r₁ + t * r₂)) (b r₂) = (1 - t) * dist (b r₁) (b r₂) := by
      rw [hb_dist _ r₂ hr hr₂, hb_dist r₁ r₂ hr₁ hr₂]
      have hdiff : (1 - t) * r₁ + t * r₂ - r₂ = (1 - t) * (r₁ - r₂) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1)]; ring
    exact huniq_pt ht0 ht1 hL hR
  have hF_seg : ∀ p q : Fin 2 → ℝ, Q p → Q q → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      F ((1 - t) • p + t • q) = seg (F p) (F q) t := by
    intro p q hp hq t ht0 ht1
    let pq := (1 - t) • p + t • q
    have hpq0 : 0 ≤ pq 0 := by
      change 0 ≤ (1 - t) * p 0 + t * q 0; nlinarith [hp.1, hq.1]
    have hpq1 : 0 ≤ pq 1 := by
      change 0 ≤ (1 - t) * p 1 + t * q 1; nlinarith [hp.2, hq.2]
    let r₁ := p 0 + p 1
    let r₂ := q 0 + q 1
    let r := pq 0 + pq 1
    have hr₁ : 0 ≤ r₁ := by dsimp [r₁]; linarith [hp.1, hp.2]
    have hr₂ : 0 ≤ r₂ := by dsimp [r₂]; linarith [hq.1, hq.2]
    have hr_eq : r = (1 - t) * r₁ + t * r₂ := by
      change (1 - t) * p 0 + t * q 0 + ((1 - t) * p 1 + t * q 1) =
        (1 - t) * (p 0 + p 1) + t * (q 0 + q 1)
      ring
    have hr : 0 ≤ r := by linarith [hpq0, hpq1]
    by_cases hr0 : r = 0
    · have hpq_z0 : pq 0 = 0 := by linarith
      have hpq_z1 : pq 1 = 0 := by linarith
      have hM_L : dist (a 0) (seg (F p) (F q) t) ≤ c * pq 1 := by
        calc dist (a 0) (seg (F p) (F q) t)
          _ = dist (seg (a r₁) (a r₂) t) (seg (F p) (F q) t) := by
                rw [← ha_seg r₁ r₂ t hr₁ hr₂ ht0 ht1, ← hr_eq, hr0]
          _ ≤ (1 - t) * dist (a r₁) (F p) + t * dist (a r₂) (F q) :=
                hseg_convex (a r₁) (a r₂) (F p) (F q) ht0 ht1
          _ = (1 - t) * (c * p 1) + t * (c * q 1) := by
                rw [(hF_bd p hp).1, (hF_bd q hq).1]
          _ = c * pq 1 := by change (1 - t) * (c * p 1) + t * (c * q 1) =
                c * ((1 - t) * p 1 + t * q 1); ring
      rw [hpq_z1, mul_zero] at hM_L
      have hM_eq : seg (F p) (F q) t = a 0 := (dist_eq_zero.mp (le_antisymm hM_L dist_nonneg)).symm
      rw [hM_eq]
      dsimp [F]
      split_ifs with h
      · rfl
      · exact False.elim (h hr0)
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hL_le : dist (a r) (seg (F p) (F q) t) ≤ c * pq 1 := by
        calc dist (a r) (seg (F p) (F q) t)
          _ = dist (seg (a r₁) (a r₂) t) (seg (F p) (F q) t) := by
                rw [← ha_seg r₁ r₂ t hr₁ hr₂ ht0 ht1, ← hr_eq]
          _ ≤ (1 - t) * dist (a r₁) (F p) + t * dist (a r₂) (F q) :=
                hseg_convex (a r₁) (a r₂) (F p) (F q) ht0 ht1
          _ = (1 - t) * (c * p 1) + t * (c * q 1) := by
                rw [(hF_bd p hp).1, (hF_bd q hq).1]
          _ = c * pq 1 := by change (1 - t) * (c * p 1) + t * (c * q 1) =
                c * ((1 - t) * p 1 + t * q 1); ring
      have hR_le : dist (seg (F p) (F q) t) (b r) ≤ c * pq 0 := by
        calc dist (seg (F p) (F q) t) (b r)
          _ = dist (F p |> fun u => seg u (F q) t) (seg (b r₁) (b r₂) t) := by
                rw [← hb_seg r₁ r₂ t hr₁ hr₂ ht0 ht1, ← hr_eq]
          _ ≤ (1 - t) * dist (F p) (b r₁) + t * dist (F q) (b r₂) :=
                hseg_convex (F p) (F q) (b r₁) (b r₂) ht0 ht1
          _ = (1 - t) * (c * p 0) + t * (c * q 0) := by
                rw [(hF_bd p hp).2, (hF_bd q hq).2]
          _ = c * pq 0 := by change (1 - t) * (c * p 0) + t * (c * q 0) =
                c * ((1 - t) * p 0 + t * q 0); ring
      have htri : c * r ≤ dist (a r) (seg (F p) (F q) t) + dist (seg (F p) (F q) t) (b r) := by
        rw [← hab_dist r hr]; exact dist_triangle _ _ _
      have hsum : c * pq 1 + c * pq 0 = c * r := by dsimp [r]; ring
      have hL_eq : dist (a r) (seg (F p) (F q) t) = (pq 1 / r) * dist (a r) (b r) := by
        rw [hab_dist r hr, show (pq 1 / r) * (c * r) = c * pq 1 by field_simp [hr_pos.ne']]
        linarith
      have hR_eq : dist (seg (F p) (F q) t) (b r) = (1 - pq 1 / r) * dist (a r) (b r) := by
        rw [hab_dist r hr, show (1 - pq 1 / r) * (c * r) = c * pq 0 by
          have h1 : (1 - pq 1 / r) * (c * r) = c * (r - pq 1) := by
            field_simp [hr_pos.ne']
          rw [h1]; dsimp [r]; ring]
        linarith
      have hθ0 : 0 ≤ pq 1 / r := div_nonneg hpq1 hr
      have hθ1 : pq 1 / r ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [r]; linarith)
      have huniq := huniq_pt hθ0 hθ1 hL_eq hR_eq
      change F pq = seg (F p) (F q) t
      rw [huniq]
      dsimp [F]
      rw [if_neg hr0]
  have hF_lip : ∀ p q : Fin 2 → ℝ, Q p → Q q →
      dist (F p) (F q) ≤ (c + max A B) * (|p 0 - q 0| + |p 1 - q 1|) := by
    have hordered : ∀ p q : Fin 2 → ℝ, Q p → Q q → p 0 + p 1 ≤ q 0 + q 1 →
        dist (F p) (F q) ≤ (c + max A B) * (|p 0 - q 0| + |p 1 - q 1|) := by
      intro p q ⟨hp0, hp1⟩ ⟨hq0, hq1⟩ hle
      let r₁ := p 0 + p 1
      let r₂ := q 0 + q 1
      have hr₁ : 0 ≤ r₁ := by dsimp [r₁]; linarith
      have hr₂ : 0 ≤ r₂ := by dsimp [r₂]; linarith
      by_cases hr₁0 : r₁ = 0
      · have hpz0 : p 0 = 0 := by linarith
        have hpz1 : p 1 = 0 := by linarith
        have hFp : F p = a 0 := by dsimp [F]; rw [if_pos hr₁0]
        calc dist (F p) (F q)
          _ ≤ dist (a 0) (a r₂) + dist (a r₂) (F q) := by rw [hFp]; exact dist_triangle _ _ _
          _ = A * r₂ + c * q 1 := by
                rw [ha_dist 0 r₂ le_rfl hr₂, zero_sub, abs_neg, abs_of_nonneg hr₂,
                  (hF_bd q ⟨hq0, hq1⟩).1]
          _ ≤ max A B * (|p 0 - q 0| + |p 1 - q 1|) + c * (|p 0 - q 0| + |p 1 - q 1|) := by
                have hAmax : A ≤ max A B := le_max_left _ _
                have hq0a : q 0 = |p 0 - q 0| := by
                  rw [hpz0, zero_sub, abs_neg, abs_of_nonneg hq0]
                have hq1a : q 1 = |p 1 - q 1| := by
                  rw [hpz1, zero_sub, abs_neg, abs_of_nonneg hq1]
                have hr2a : r₂ = |p 0 - q 0| + |p 1 - q 1| := by dsimp [r₂]; linarith
                nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]
          _ = (c + max A B) * (|p 0 - q 0| + |p 1 - q 1|) := by ring
      · have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm hr₁0)
        have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hle
        have hFp : F p = seg (a r₁) (b r₁) (p 1 / r₁) := by dsimp [F]; rw [if_neg hr₁0]
        have hFq : F q = seg (a r₂) (b r₂) (q 1 / r₂) := by dsimp [F]; rw [if_neg hr₂_pos.ne']
        let θ₁ := p 1 / r₁
        let θ₂ := q 1 / r₂
        have hθ₁0 : 0 ≤ θ₁ := div_nonneg hp1 hr₁
        have hθ₁1 : θ₁ ≤ 1 := (div_le_one hr₁_pos).mpr (by dsimp [r₁]; linarith)
        have hθ₂0 : 0 ≤ θ₂ := div_nonneg hq1 hr₂
        have hθ₂1 : θ₂ ≤ 1 := (div_le_one hr₂_pos).mpr (by dsimp [r₂]; linarith)
        let mid_pt := seg (a r₁) (b r₁) θ₂
        have hd1 : dist (F p) mid_pt ≤ c * (|p 0 - q 0| + |p 1 - q 1|) := by
          rw [hFp, hseg_dist _ _ hθ₁0 hθ₁1 hθ₂0 hθ₂1, hab_dist r₁ hr₁]
          have hnum : θ₂ - θ₁ = (p 0 * (q 1 - p 1) + p 1 * (p 0 - q 0)) / (r₁ * r₂) := by
            dsimp [θ₁, θ₂]; field_simp [hr₁_pos.ne', hr₂_pos.ne']; dsimp [r₁, r₂]; ring
          have hmul : |θ₂ - θ₁| * (c * r₁) =
              c * |p 0 * (q 1 - p 1) + p 1 * (p 0 - q 0)| / r₂ := by
            rw [hnum, abs_div, abs_of_pos (mul_pos hr₁_pos hr₂_pos)]
            field_simp [hr₁_pos.ne', hr₂_pos.ne']
          rw [hmul]
          have htri : |p 0 * (q 1 - p 1) + p 1 * (p 0 - q 0)| ≤
              p 0 * |p 1 - q 1| + p 1 * |p 0 - q 0| := by
            calc |p 0 * (q 1 - p 1) + p 1 * (p 0 - q 0)|
              _ ≤ |p 0 * (q 1 - p 1)| + |p 1 * (p 0 - q 0)| := abs_add_le _ _
              _ = p 0 * |p 1 - q 1| + p 1 * |p 0 - q 0| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1, abs_sub_comm]
          have hbd1 : p 0 ≤ r₂ := by dsimp [r₁, r₂] at hle ⊢; linarith
          have hbd2 : p 1 ≤ r₂ := by dsimp [r₁, r₂] at hle ⊢; linarith
          have hquot : (p 0 * |p 1 - q 1| + p 1 * |p 0 - q 0|) / r₂ ≤
              |p 0 - q 0| + |p 1 - q 1| := by
            rw [div_le_iff₀ hr₂_pos]
            nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]
          calc c * |p 0 * (q 1 - p 1) + p 1 * (p 0 - q 0)| / r₂
            _ ≤ c * (p 0 * |p 1 - q 1| + p 1 * |p 0 - q 0|) / r₂ := by gcongr
            _ = c * ((p 0 * |p 1 - q 1| + p 1 * |p 0 - q 0|) / r₂) := by ring
            _ ≤ c * (|p 0 - q 0| + |p 1 - q 1|) := by gcongr
        have hd2 : dist mid_pt (F q) ≤ max A B * (|p 0 - q 0| + |p 1 - q 1|) := by
          rw [hFq]
          calc dist (seg (a r₁) (b r₁) θ₂) (seg (a r₂) (b r₂) θ₂)
            _ ≤ (1 - θ₂) * dist (a r₁) (a r₂) + θ₂ * dist (b r₁) (b r₂) :=
                  hseg_convex _ _ _ _ hθ₂0 hθ₂1
            _ = ((1 - θ₂) * A + θ₂ * B) * |r₁ - r₂| := by
                  rw [ha_dist r₁ r₂ hr₁ hr₂, hb_dist r₁ r₂ hr₁ hr₂]; ring
            _ ≤ max A B * (|p 0 - q 0| + |p 1 - q 1|) := by
                  have hABm : (1 - θ₂) * A + θ₂ * B ≤ max A B := by
                    nlinarith [le_max_left A B, le_max_right A B]
                  have hr_abs : |r₁ - r₂| ≤ |p 0 - q 0| + |p 1 - q 1| := by
                    have h : r₁ - r₂ = (p 0 - q 0) + (p 1 - q 1) := by dsimp [r₁, r₂]; ring
                    rw [h]; exact abs_add_le _ _
                  exact mul_le_mul hABm hr_abs (abs_nonneg _) (le_trans hA.le (le_max_left _ _))
        calc dist (F p) (F q) ≤ dist (F p) mid_pt + dist mid_pt (F q) := dist_triangle _ _ _
          _ ≤ (c + max A B) * (|p 0 - q 0| + |p 1 - q 1|) := by linarith
    intro p q hp hq
    rcases le_total (p 0 + p 1) (q 0 + q 1) with hle | hge
    · exact hordered p q hp hq hle
    · rw [dist_comm, abs_sub_comm (p 0) (q 0), abs_sub_comm (p 1) (q 1)]
      exact hordered q p hq hp hge
  let p₀ : Fin 2 → ℝ := ![1, 1]
  let δw : (Fin 2 → ℝ) → ℝ := fun w => 1 / (2 * (|w 0| + |w 1| + 1))
  let N : (Fin 2 → ℝ) → ℝ := fun w => dist (F p₀) (F (p₀ + δw w • w)) / δw w
  have hQint_sub_Q : ∀ p, Qint p → Q p := fun p ⟨h0, h1⟩ => ⟨h0.le, h1.le⟩
  have hp₀_int : Qint p₀ := ⟨by simp [p₀], by simp [p₀]⟩
  have hδw_pos : ∀ w, 0 < δw w := fun w => by dsimp [δw]; positivity
  have hδw_int : ∀ w, Qint (p₀ + δw w • w) := by
    intro w
    have hbd : ∀ i : Fin 2, |δw w * w i| ≤ 1 / 2 := fun i => by
      rw [abs_mul, abs_of_pos (hδw_pos w)]
      have hwi : |w i| ≤ |w 0| + |w 1| + 1 := by
        fin_cases i
        · change |w 0| ≤ |w 0| + |w 1| + 1; linarith [abs_nonneg (w 1)]
        · change |w 1| ≤ |w 0| + |w 1| + 1; linarith [abs_nonneg (w 0)]
      have hpos : 0 < |w 0| + |w 1| + 1 := by positivity
      dsimp [δw]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith [hwi]
    have hp₀0 : p₀ 0 = 1 := rfl
    have hp₀1 : p₀ 1 = 1 := rfl
    constructor
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp₀0]
      linarith [(abs_le.mp (hbd 0)).1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp₀1]
      linarith [(abs_le.mp (hbd 1)).1]
  have hrate_ray : ∀ p : Fin 2 → ℝ, Q p → ∀ (w : Fin 2 → ℝ) {t₁ t₂ : ℝ},
      0 < t₁ → 0 < t₂ → Q (p + t₁ • w) → Q (p + t₂ • w) →
      dist (F p) (F (p + t₁ • w)) / t₁ = dist (F p) (F (p + t₂ • w)) / t₂ := by
    have hle : ∀ p : Fin 2 → ℝ, Q p → ∀ (w : Fin 2 → ℝ) {t₁ t₂ : ℝ},
        0 < t₁ → t₁ ≤ t₂ → Q (p + t₁ • w) → Q (p + t₂ • w) →
        dist (F p) (F (p + t₁ • w)) / t₁ = dist (F p) (F (p + t₂ • w)) / t₂ := by
      intro p hp w t₁ t₂ ht₁ ht₁₂ hp₁ hp₂
      have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ ht₁₂
      have hconv : p + t₁ • w = (1 - t₁ / t₂) • p + (t₁ / t₂) • (p + t₂ • w) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [ht₂.ne']; ring
      have h0 : 0 ≤ t₁ / t₂ := div_nonneg ht₁.le ht₂.le
      have h1 : t₁ / t₂ ≤ 1 := (div_le_one ht₂).mpr ht₁₂
      have hd_eq : dist (F p) (F (p + t₁ • w)) = (t₁ / t₂) * dist (F p) (F (p + t₂ • w)) := by
        calc dist (F p) (F (p + t₁ • w))
          _ = dist (seg (F p) (F (p + t₂ • w)) 0)
                (seg (F p) (F (p + t₂ • w)) (t₁ / t₂)) := by
                rw [hseg_zero, ← hF_seg p (p + t₂ • w) hp hp₂ (t₁ / t₂) h0 h1, ← hconv]
          _ = |t₁ / t₂ - 0| * dist (F p) (F (p + t₂ • w)) :=
                hseg_dist _ _ le_rfl zero_le_one h0 h1
          _ = (t₁ / t₂) * dist (F p) (F (p + t₂ • w)) := by rw [sub_zero, abs_of_nonneg h0]
      rw [hd_eq]
      field_simp [ht₁.ne', ht₂.ne']
    intro p hp w t₁ t₂ ht₁ ht₂ hp₁ hp₂
    rcases le_total t₁ t₂ with h | h
    · exact hle p hp w ht₁ h hp₁ hp₂
    · exact (hle p hp w ht₂ h hp₂ hp₁).symm
  have hrate_ind : ∀ p q : Fin 2 → ℝ, Qint p → Qint q → ∀ (w : Fin 2 → ℝ) {tp tq : ℝ},
      0 < tp → 0 < tq → Qint (p + tp • w) → Qint (q + tq • w) →
      dist (F p) (F (p + tp • w)) / tp = dist (F q) (F (q + tq • w)) / tq := by
    have hle : ∀ p q : Fin 2 → ℝ, Qint p → Qint q → ∀ (w : Fin 2 → ℝ) {tp tq : ℝ},
        0 < tp → 0 < tq → Qint (p + tp • w) → Qint (q + tq • w) →
        dist (F q) (F (q + tq • w)) / tq ≤ dist (F p) (F (p + tp • w)) / tp := by
      intro p q hp hq w tp tq htp htq hp_w hq_w
      let α : ℝ := min (q 0 / (|q 0 - p 0| + 1)) (q 1 / (|q 1 - p 1| + 1)) / 2
      have hα : 0 < α := by dsimp [α]; exact div_pos (lt_min (div_pos hq.1 (by positivity))
        (div_pos hq.2 (by positivity))) zero_lt_two
      let z : Fin 2 → ℝ := q + α • (q - p)
      have hz_int : Qint z := by
        have h0 : α * |q 0 - p 0| ≤ q 0 / 2 := by
          have h1 : α ≤ q 0 / (|q 0 - p 0| + 1) / 2 := div_le_div_of_nonneg_right
            (min_le_left _ _) zero_le_two
          have hp0 : 0 < |q 0 - p 0| + 1 := by positivity
          calc α * |q 0 - p 0| ≤
              (q 0 / (|q 0 - p 0| + 1) / 2) * (|q 0 - p 0| + 1) :=
                mul_le_mul h1 (by linarith) (abs_nonneg _) (by have := hq.1; positivity)
            _ = q 0 / 2 := by field_simp [hp0.ne']
        have h1 : α * |q 1 - p 1| ≤ q 1 / 2 := by
          have h2 : α ≤ q 1 / (|q 1 - p 1| + 1) / 2 := div_le_div_of_nonneg_right
            (min_le_right _ _) zero_le_two
          have hp1 : 0 < |q 1 - p 1| + 1 := by positivity
          calc α * |q 1 - p 1| ≤
              (q 1 / (|q 1 - p 1| + 1) / 2) * (|q 1 - p 1| + 1) :=
                mul_le_mul h2 (by linarith) (abs_nonneg _) (by have := hq.2; positivity)
            _ = q 1 / 2 := by field_simp [hp1.ne']
        constructor
        · change 0 < q 0 + α * (q 0 - p 0)
          have hle0 : -(α * (q 0 - p 0)) ≤ α * |q 0 - p 0| := by
            rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hα.le
          linarith [hq.1, h0, hle0]
        · change 0 < q 1 + α * (q 1 - p 1)
          have hle1 : -(α * (q 1 - p 1)) ≤ α * |q 1 - p 1| := by
            rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hα.le
          linarith [hq.2, h1, hle1]
      let s : ℝ := 1 / (1 + α)
      have hs0 : 0 < s := by dsimp [s]; positivity
      have hs1 : s < 1 := by dsimp [s]; rw [div_lt_one (by linarith)]; linarith
      have h1ms : 1 - s = α / (1 + α) := by dsimp [s]; field_simp [show 1 + α ≠ 0 by linarith]; ring
      have hq_comb : q = (1 - s) • p + s • z := by
        ext i; change q i = (1 - s) * p i + s * (q i + α * (q i - p i))
        dsimp [s]; field_simp [show 1 + α ≠ 0 by linarith]; ring
      let t : ℝ := min tq ((1 - s) * tp) / 2
      have ht : 0 < t := by
        dsimp [t]; exact div_pos (lt_min htq (mul_pos (sub_pos.mpr hs1) htp)) zero_lt_two
      have ht_le_tq : t ≤ tq := by dsimp [t]; linarith [min_le_left tq ((1 - s) * tp)]
      have ht_le_tp : t / (1 - s) ≤ tp := by
        rw [div_le_iff₀ (sub_pos.mpr hs1)]
        dsimp [t]; linarith [min_le_right tq ((1 - s) * tp), mul_nonneg (sub_pos.mpr hs1).le htp.le]
      have hqt_int : Qint (q + t • w) := by
        have hqt_eq : q + t • w = (1 - t / tq) • q + (t / tq) • (q + tq • w) := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [htq.ne']; ring
        have h0 : 0 ≤ t / tq := div_nonneg ht.le htq.le
        have h1 : t / tq ≤ 1 := (div_le_one htq).mpr ht_le_tq
        rw [hqt_eq]
        exact ⟨pos_convex_comb h0 h1 hq.1 hq_w.1, pos_convex_comb h0 h1 hq.2 hq_w.2⟩
      have hpt_int : Qint (p + (t / (1 - s)) • w) := by
        let t' := t / (1 - s)
        have ht'_pos : 0 < t' := div_pos ht (sub_pos.mpr hs1)
        have hpt_eq : p + t' • w = (1 - t' / tp) • p + (t' / tp) • (p + tp • w) := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [htp.ne']; ring
        have h0 : 0 ≤ t' / tp := div_nonneg ht'_pos.le htp.le
        have h1 : t' / tp ≤ 1 := (div_le_one htp).mpr ht_le_tp
        change Qint (p + t' • w)
        rw [hpt_eq]
        exact ⟨pos_convex_comb h0 h1 hp.1 hp_w.1, pos_convex_comb h0 h1 hp.2 hp_w.2⟩
      have hqt_comb : q + t • w = (1 - s) • (p + (t / (1 - s)) • w) + s • z := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hq_comb]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [show 1 - s ≠ 0 by linarith]; ring
      have hseg1 := hF_seg p z (hQint_sub_Q p hp) (hQint_sub_Q z hz_int) s hs0.le hs1.le
      have hseg2 := hF_seg (p + (t / (1 - s)) • w) z (hQint_sub_Q _ hpt_int)
        (hQint_sub_Q z hz_int) s hs0.le hs1.le
      rw [← hq_comb] at hseg1
      rw [← hqt_comb] at hseg2
      have hdist_le : dist (F q) (F (q + t • w)) ≤
          (1 - s) * dist (F p) (F (p + (t / (1 - s)) • w)) := by
        calc dist (F q) (F (q + t • w))
          _ = dist (seg (F p) (F z) s) (seg (F (p + (t / (1 - s)) • w)) (F z) s) := by
                rw [hseg1, hseg2]
          _ ≤ (1 - s) * dist (F p) (F (p + (t / (1 - s)) • w)) + s * dist (F z) (F z) :=
                hseg_convex _ _ _ _ hs0.le hs1.le
          _ = (1 - s) * dist (F p) (F (p + (t / (1 - s)) • w)) := by
                rw [dist_self, mul_zero, add_zero]
      have hdiv : dist (F q) (F (q + t • w)) / t ≤
          dist (F p) (F (p + (t / (1 - s)) • w)) / (t / (1 - s)) := by
        calc dist (F q) (F (q + t • w)) / t
          _ ≤ ((1 - s) * dist (F p) (F (p + (t / (1 - s)) • w))) / t :=
                div_le_div_of_nonneg_right hdist_le ht.le
          _ = (dist (F p) (F (p + (t / (1 - s)) • w)) * (1 - s)) / t := by
                rw [mul_comm (1 - s)]
          _ = dist (F p) (F (p + (t / (1 - s)) • w)) / (t / (1 - s)) :=
                (div_div_eq_mul_div _ _ _).symm
      have hrq := hrate_ray q (hQint_sub_Q q hq) w ht htq (hQint_sub_Q _ hqt_int)
        (hQint_sub_Q _ hq_w)
      have hrp := hrate_ray p (hQint_sub_Q p hp) w (div_pos ht (sub_pos.mpr hs1)) htp
        (hQint_sub_Q _ hpt_int) (hQint_sub_Q _ hp_w)
      linarith [hdiv, hrq, hrp]
    intro p q hp hq w tp tq htp htq hp_w hq_w
    exact le_antisymm (hle q p hq hp w htq htp hq_w hp_w)
      (hle p q hp hq w htp htq hp_w hq_w)
  have hF_N : ∀ p q : Fin 2 → ℝ, Qint p → Qint q → dist (F p) (F q) = N (p - q) := by
    intro p q hp hq
    have hq_eq : q + (1 : ℝ) • (p - q) = p := by ext i; simp
    have h1 := hrate_ind q p₀ hq hp₀_int (p - q) one_pos (hδw_pos (p - q))
      (by rwa [hq_eq]) (hδw_int (p - q))
    rw [hq_eq, div_one, dist_comm] at h1
    exact h1
  have hN0 : N 0 = 0 := by
    dsimp [N]; rw [smul_zero, add_zero, dist_self, zero_div]
  have hNneg : ∀ w : Fin 2 → ℝ, N (-w) = N w := by
    intro w
    let d := min (δw w) (δw (-w)) / 2
    have hd : 0 < d := div_pos (lt_min (hδw_pos w) (hδw_pos (-w))) zero_lt_two
    have hd_w : d ≤ δw w := by
      dsimp [d]; linarith [min_le_left (δw w) (δw (-w)), (hδw_pos w).le]
    have hd_nw : d ≤ δw (-w) := by
      dsimp [d]; linarith [min_le_right (δw w) (δw (-w)), (hδw_pos (-w)).le]
    have hpw : Qint (p₀ + d • w) := by
      have hconv : p₀ + d • w = (1 - d / δw w) • p₀ + (d / δw w) • (p₀ + δw w • w) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [(hδw_pos w).ne']; ring
      have h0 : 0 ≤ d / δw w := div_nonneg hd.le (hδw_pos w).le
      have h1 : d / δw w ≤ 1 := (div_le_one (hδw_pos w)).mpr hd_w
      rw [hconv]
      exact ⟨pos_convex_comb h0 h1 hp₀_int.1 (hδw_int w).1,
        pos_convex_comb h0 h1 hp₀_int.2 (hδw_int w).2⟩
    have hpnw : Qint (p₀ + d • (-w)) := by
      have hconv : p₀ + d • (-w) =
          (1 - d / δw (-w)) • p₀ + (d / δw (-w)) • (p₀ + δw (-w) • (-w)) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [(hδw_pos (-w)).ne']; ring
      have h0 : 0 ≤ d / δw (-w) := div_nonneg hd.le (hδw_pos (-w)).le
      have h1 : d / δw (-w) ≤ 1 := (div_le_one (hδw_pos (-w))).mpr hd_nw
      rw [hconv]
      exact ⟨pos_convex_comb h0 h1 hp₀_int.1 (hδw_int (-w)).1,
        pos_convex_comb h0 h1 hp₀_int.2 (hδw_int (-w)).2⟩
    have hmid_pt : p₀ = (1 - (1 / 2 : ℝ)) • (p₀ + d • (-w)) + (1 / 2 : ℝ) • (p₀ + d • w) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hF_mid : F p₀ = seg (F (p₀ + d • (-w))) (F (p₀ + d • w)) (1 / 2) := by
      conv_lhs => rw [hmid_pt]
      exact hF_seg _ _ (hQint_sub_Q _ hpnw) (hQint_sub_Q _ hpw) (1 / 2) (by norm_num) (by norm_num)
    have hdist_eq : dist (F (p₀ + d • (-w))) (F p₀) = dist (F p₀) (F (p₀ + d • w)) := by
      have hL_d : dist (F (p₀ + d • (-w))) (F p₀) =
          (1 / 2 : ℝ) * dist (F (p₀ + d • (-w))) (F (p₀ + d • w)) := by
        calc dist (F (p₀ + d • (-w))) (F p₀)
          _ = dist (seg (F (p₀ + d • (-w))) (F (p₀ + d • w)) 0)
                (seg (F (p₀ + d • (-w))) (F (p₀ + d • w)) (1 / 2)) := by rw [hseg_zero, hF_mid]
          _ = |1 / 2 - 0| * dist (F (p₀ + d • (-w))) (F (p₀ + d • w)) :=
                hseg_dist _ _ le_rfl zero_le_one (by norm_num) (by norm_num)
          _ = (1 / 2 : ℝ) * dist (F (p₀ + d • (-w))) (F (p₀ + d • w)) := by
                rw [sub_zero, abs_of_nonneg (by norm_num)]
      have hR_d : dist (F p₀) (F (p₀ + d • w)) =
          (1 / 2 : ℝ) * dist (F (p₀ + d • (-w))) (F (p₀ + d • w)) := by
        calc dist (F p₀) (F (p₀ + d • w))
          _ = dist (seg (F (p₀ + d • (-w))) (F (p₀ + d • w)) (1 / 2))
                (seg (F (p₀ + d • (-w))) (F (p₀ + d • w)) 1) := by rw [hF_mid, hseg_one]
          _ = |1 - 1 / 2| * dist (F (p₀ + d • (-w))) (F (p₀ + d • w)) :=
                hseg_dist _ _ (by norm_num) (by norm_num) zero_le_one le_rfl
          _ = (1 / 2 : ℝ) * dist (F (p₀ + d • (-w))) (F (p₀ + d • w)) := by
                rw [abs_of_nonneg (by norm_num)]; norm_num
      linarith
    have h1 := hrate_ind p₀ p₀ hp₀_int hp₀_int (-w) hd (hδw_pos (-w)) hpnw (hδw_int (-w))
    have h2 := hrate_ind p₀ p₀ hp₀_int hp₀_int w hd (hδw_pos w) hpw (hδw_int w)
    rw [dist_comm (F (p₀ + d • (-w))) (F p₀)] at hdist_eq
    calc N (-w) = dist (F p₀) (F (p₀ + d • (-w))) / d := h1.symm
      _ = dist (F p₀) (F (p₀ + d • w)) / d := by rw [hdist_eq]
      _ = N w := h2
  have hNhom : ∀ (t : ℝ) (w : Fin 2 → ℝ), N (t • w) = |t| * N w := by
    have hpos : ∀ (t : ℝ) (w : Fin 2 → ℝ), 0 < t → N (t • w) = t * N w := by
      intro t w ht
      let d := min (δw (t • w)) (δw w / t) / 2
      have hd : 0 < d := div_pos (lt_min (hδw_pos _) (div_pos (hδw_pos w) ht)) zero_lt_two
      have hd1 : d ≤ δw (t • w) := by
        dsimp [d]; linarith [min_le_left (δw (t • w)) (δw w / t), (hδw_pos (t • w)).le]
      have hd2 : d * t ≤ δw w := by
        rw [← le_div_iff₀ ht]; dsimp [d]
        linarith [min_le_right (δw (t • w)) (δw w / t), (div_pos (hδw_pos w) ht).le]
      have hp1 : Qint (p₀ + d • (t • w)) := by
        have hconv : p₀ + d • (t • w) =
            (1 - d / δw (t • w)) • p₀ + (d / δw (t • w)) • (p₀ + δw (t • w) • (t • w)) := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [(hδw_pos (t • w)).ne']; ring
        have h0 : 0 ≤ d / δw (t • w) := div_nonneg hd.le (hδw_pos _).le
        have h1 : d / δw (t • w) ≤ 1 := (div_le_one (hδw_pos _)).mpr hd1
        rw [hconv]
        exact ⟨pos_convex_comb h0 h1 hp₀_int.1 (hδw_int (t • w)).1,
          pos_convex_comb h0 h1 hp₀_int.2 (hδw_int (t • w)).2⟩
      have hp2 : Qint (p₀ + (d * t) • w) := by
        have heq : p₀ + (d * t) • w = p₀ + d • (t • w) := by ext i; simp [mul_assoc]
        rwa [heq]
      have h1 := hrate_ind p₀ p₀ hp₀_int hp₀_int (t • w) hd (hδw_pos (t • w)) hp1 (hδw_int _)
      have h2 := hrate_ind p₀ p₀ hp₀_int hp₀_int w (mul_pos hd ht) (hδw_pos w) hp2 (hδw_int _)
      have heq : p₀ + (d * t) • w = p₀ + d • (t • w) := by ext i; simp [mul_assoc]
      calc N (t • w) = dist (F p₀) (F (p₀ + d • (t • w))) / d := h1.symm
        _ = dist (F p₀) (F (p₀ + (d * t) • w)) / d := by rw [← heq]
        _ = t * (dist (F p₀) (F (p₀ + (d * t) • w)) / (d * t)) := by
              field_simp [hd.ne', ht.ne']
        _ = t * N w := by rw [h2]
    intro t w
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hnt : 0 < -t := neg_pos.mpr ht
      have heq : t • w = (-t) • (-w) := by ext i; simp
      rw [heq, hpos (-t) (-w) hnt, hNneg w, abs_of_neg ht]
    · rw [zero_smul, hN0, abs_zero, zero_mul]
    · rw [hpos t w ht, abs_of_pos ht]
  have hNtri : ∀ w₁ w₂ : Fin 2 → ℝ, N (w₁ + w₂) ≤ N w₁ + N w₂ := by
    intro w₁ w₂
    let d := min (δw w₁) (δw (w₁ + w₂)) / 2
    have hd : 0 < d := div_pos (lt_min (hδw_pos w₁) (hδw_pos (w₁ + w₂))) zero_lt_two
    have hp1 : Qint (p₀ + d • w₁) := by
      have hd1 : d ≤ δw w₁ := by
        dsimp [d]; linarith [min_le_left (δw w₁) (δw (w₁ + w₂)), (hδw_pos w₁).le]
      have hconv : p₀ + d • w₁ = (1 - d / δw w₁) • p₀ + (d / δw w₁) • (p₀ + δw w₁ • w₁) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [(hδw_pos w₁).ne']; ring
      have h0 : 0 ≤ d / δw w₁ := div_nonneg hd.le (hδw_pos w₁).le
      have h1 : d / δw w₁ ≤ 1 := (div_le_one (hδw_pos w₁)).mpr hd1
      rw [hconv]
      exact ⟨pos_convex_comb h0 h1 hp₀_int.1 (hδw_int w₁).1,
        pos_convex_comb h0 h1 hp₀_int.2 (hδw_int w₁).2⟩
    have hp2 : Qint (p₀ + d • (w₁ + w₂)) := by
      have hd2 : d ≤ δw (w₁ + w₂) := by
        dsimp [d]; linarith [min_le_right (δw w₁) (δw (w₁ + w₂)), (hδw_pos (w₁ + w₂)).le]
      have hconv : p₀ + d • (w₁ + w₂) =
          (1 - d / δw (w₁ + w₂)) • p₀ + (d / δw (w₁ + w₂)) • (p₀ + δw (w₁ + w₂) • (w₁ + w₂)) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [(hδw_pos _).ne']; ring
      have h0 : 0 ≤ d / δw (w₁ + w₂) := div_nonneg hd.le (hδw_pos _).le
      have h1 : d / δw (w₁ + w₂) ≤ 1 := (div_le_one (hδw_pos _)).mpr hd2
      rw [hconv]
      exact ⟨pos_convex_comb h0 h1 hp₀_int.1 (hδw_int (w₁ + w₂)).1,
        pos_convex_comb h0 h1 hp₀_int.2 (hδw_int (w₁ + w₂)).2⟩
    have hdiff : (p₀ + d • (w₁ + w₂)) - (p₀ + d • w₁) = d • w₂ := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdiff1 : (p₀ + d • w₁) - p₀ = d • w₁ := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdiff2 : (p₀ + d • (w₁ + w₂)) - p₀ = d • (w₁ + w₂) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have htri := dist_triangle (F p₀) (F (p₀ + d • w₁)) (F (p₀ + d • (w₁ + w₂)))
    rw [dist_comm (F p₀) (F (p₀ + d • (w₁ + w₂))), hF_N _ _ hp2 hp₀_int, hdiff2,
      hNhom d (w₁ + w₂), dist_comm (F p₀) (F (p₀ + d • w₁)), hF_N _ _ hp1 hp₀_int, hdiff1,
      hNhom d w₁, dist_comm (F (p₀ + d • w₁)) (F (p₀ + d • (w₁ + w₂))),
      hF_N _ _ hp2 hp1, hdiff, hNhom d w₂, abs_of_pos hd] at htri
    nlinarith [htri, hd]
  have heq3_ball : ∀ (f : Fin 8 → Fin 2 → ℝ), (∀ i, f i ∈ Metric.ball p₀ (1 / 4)) →
      SatisfiesEq3 (fun i j => N (f i - f j)) := by
    intro f hf
    have hf_int : ∀ i, Qint (f i) := fun i => by
      have hbi : ‖f i - p₀‖ < 1 / 4 := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp (hf i)
      have hc0 : |f i 0 - 1| < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm (f i - p₀) 0) hbi
      have hc1 : |f i 1 - 1| < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm (f i - p₀) 1) hbi
      exact ⟨by linarith [(abs_lt.mp hc0).1], by linarith [(abs_lt.mp hc1).1]⟩
    have hfn : (fun i j => N (f i - f j)) = (fun i j => dist (F (f i)) (F (f j))) := by
      ext i j; exact (hF_N (f i) (f j) (hf_int i) (hf_int j)).symm
    rw [hfn]
    exact heq3 8 (fun i => F (f i))
  have hpar := normed_plane_eq3_implies_inner_product N hN0 hNhom hNtri
    (by norm_num : (0 : ℝ) < 1 / 4) heq3_ball
  have hF_Q : ∀ p q : Fin 2 → ℝ, Q p → Q q → dist (F p) (F q) = N (p - q) := by
    intro p q hp hq
    let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have heps : ∀ n, 0 < eps n := fun n => by dsimp [eps]; positivity
    have h_int : ∀ (r : Fin 2 → ℝ) (hr : Q r) (n : ℕ), Qint (r + eps n • p₀) := fun r hr n =>
      ⟨by change 0 < r 0 + eps n * 1; linarith [hr.1, heps n],
       by change 0 < r 1 + eps n * 1; linarith [hr.2, heps n]⟩
    have h_lim : Filter.Tendsto (fun n => dist (F (p + eps n • p₀)) (F (q + eps n • p₀)))
        Filter.atTop (nhds (dist (F p) (F q))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let K := c + max A B + 1
      have hK : 0 < K := by dsimp [K]; positivity
      obtain ⟨M, hM⟩ := exists_nat_gt (4 * K / ε)
      rw [Filter.eventually_atTop]
      refine ⟨M, fun n hn => ?_⟩
      have hn1 : 4 * K / ε < (n : ℝ) + 1 :=
        lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hn)
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have heps_lt : 4 * K * eps n < ε := by
        dsimp [eps]
        rw [div_lt_iff₀ hε] at hn1
        rw [mul_one_div, div_lt_iff₀ hn0]
        linarith
      have hdp : dist (F (p + eps n • p₀)) (F p) ≤ 2 * K * eps n := by
        have h1 := hF_lip (p + eps n • p₀) p (hQint_sub_Q _ (h_int p hp n)) hp
        have heq0 : |(p + eps n • p₀) 0 - p 0| = eps n := by
          simp [p₀, abs_of_pos (heps n)]
        have heq1 : |(p + eps n • p₀) 1 - p 1| = eps n := by
          simp [p₀, abs_of_pos (heps n)]
        rw [heq0, heq1] at h1
        have hKc : c + max A B ≤ K := by dsimp [K]; linarith
        nlinarith [heps n]
      have hdq : dist (F (q + eps n • p₀)) (F q) ≤ 2 * K * eps n := by
        have h1 := hF_lip (q + eps n • p₀) q (hQint_sub_Q _ (h_int q hq n)) hq
        have heq0 : |(q + eps n • p₀) 0 - q 0| = eps n := by
          simp [p₀, abs_of_pos (heps n)]
        have heq1 : |(q + eps n • p₀) 1 - q 1| = eps n := by
          simp [p₀, abs_of_pos (heps n)]
        rw [heq0, heq1] at h1
        have hKc : c + max A B ≤ K := by dsimp [K]; linarith
        nlinarith [heps n]
      have htri1 : dist (F (p + eps n • p₀)) (F (q + eps n • p₀)) - dist (F p) (F q) ≤
          4 * K * eps n := by
        have := dist_triangle4 (F (p + eps n • p₀)) (F p) (F q) (F (q + eps n • p₀))
        rw [dist_comm (F q) (F (q + eps n • p₀))] at this
        linarith
      have htri2 : dist (F p) (F q) - dist (F (p + eps n • p₀)) (F (q + eps n • p₀)) ≤
          4 * K * eps n := by
        have := dist_triangle4 (F p) (F (p + eps n • p₀)) (F (q + eps n • p₀)) (F q)
        rw [dist_comm (F p) (F (p + eps n • p₀))] at this
        linarith
      rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt heps_lt
    have hconst : (fun n => dist (F (p + eps n • p₀)) (F (q + eps n • p₀))) =
        fun _ => N (p - q) := by
      ext n
      rw [hF_N _ _ (h_int p hp n) (h_int q hq n)]
      congr 1; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hconst] at h_lim
    exact tendsto_nhds_unique h_lim tendsto_const_nhds
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have he₀Q : Q e₀ := ⟨by norm_num [e₀], by norm_num [e₀]⟩
  have he₁Q : Q e₁ := ⟨by norm_num [e₁], by norm_num [e₁]⟩
  have h0Q : Q 0 := ⟨le_rfl, le_rfl⟩
  have hNe₀ : N e₀ = A := by
    have h1 := hF_Q e₀ 0 he₀Q h0Q
    simp only [sub_zero] at h1
    have hFe₀ : F e₀ = a 1 := by
      dsimp [F, e₀]; norm_num [hseg_zero]
    have hF0 : F 0 = a 0 := by dsimp [F]; simp
    rw [← h1, hFe₀, hF0, ha_dist 1 0 zero_le_one le_rfl]
    simp [abs_one]
  have hNe₁ : N e₁ = B := by
    have h1 := hF_Q e₁ 0 he₁Q h0Q
    simp only [sub_zero] at h1
    have hFe₁ : F e₁ = b 1 := by
      dsimp [F, e₁]; norm_num [hseg_one]
    have hF0 : F 0 = a 0 := by dsimp [F]; simp
    rw [← h1, hFe₁, hF0, h0, hb_dist 1 0 zero_le_one le_rfl]
    simp [abs_one]
  have hdist : ∀ T : ℝ, 0 ≤ T → dist (a T) (b 1) = N (T • ![1, 0] - ![0, 1]) := by
    intro T hT
    have hTe₀ : Q (T • e₀) := ⟨by simp [e₀, hT], by simp [e₀]⟩
    have hFT : F (T • e₀) = a T := by
      by_cases hT0 : T = 0
      · subst hT0; simp [F, e₀]
      · dsimp [F, e₀]; simp [hT0, hseg_zero]
    have hF1 : F e₁ = b 1 := by dsimp [F, e₁]; norm_num [hseg_one]
    rw [← hFT, ← hF1]
    exact hF_Q (T • e₀) e₁ hTe₀ he₁Q
  exact sector_cosine_from_norm hA hB N hN0 hNneg hNhom hNtri hpar hNe₀ hNe₁ hdist

lemma satisfiesEq3_smul {V : Type*} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (hc : ℝ) (hc0 : 0 ≤ hc) (hd : SatisfiesEq3 d) : SatisfiesEq3 (fun u v => hc * d u v) := by
  intro D k S T himpl m hm
  rcases hc0.eq_or_lt with rfl | hc_pos
  · have hD0 : wireDot (fun u v => (0 : ℝ) * d u v) D = 0 := by simp [wireDot]
    have hT0 : treeLength (fun u v => (0 : ℝ) * d u v) T = 0 := by simp [treeLength]
    have hm0 : 0 ≤ m := by
      have h0 := hm ⟨0, himpl.1⟩
      have hS0 : wireDot (fun u v => (0 : ℝ) * d u v) (S ⟨0, himpl.1⟩) = 0 := by simp [wireDot]
      linarith
    rw [hD0, hT0, zero_mul, add_zero]
    exact hm0
  · have hwd : ∀ W, wireDot (fun u v => hc * d u v) W = hc * wireDot d W := fun W => by
      simp only [wireDot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    have htl : treeLength (fun u v => hc * d u v) T = hc * treeLength d T := by
      simp only [treeLength, Finset.mul_sum]
    have hm' : ∀ j : Fin k, wireDot d (S j) ≤ m / hc := fun j => by
      rw [le_div_iff₀ hc_pos, mul_comm, ← hwd (S j)]
      exact hm j
    have hres := hd D k S T himpl (m / hc) hm'
    rw [hwd D, htl]
    have hmul := mul_le_mul_of_nonneg_left hres hc_pos.le
    rw [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at hmul
    nlinarith [hmul]

/-- Recursive evaluation of blowup midpoint expressions into `X`. -/
noncomputable def blowupEval {X : Type*} (γ : Fin 3 → ℝ → X) (seg : X → X → ℝ → X) (j : ℕ) :
    MidExpr (Fin 3 × { r : ℚ // 0 ≤ r }) → X
  | .leaf (i, r) => γ i ((r.1 : ℝ) / ((j : ℝ) + 1))
  | .mid e₁ e₂ => seg (blowupEval γ seg j e₁) (blowupEval γ seg j e₂) (1 / 2)

/-- Inductive radius bound for `blowupEval`. -/
noncomputable def blowupRad (M : ℝ) : MidExpr (Fin 3 × { r : ℚ // 0 ≤ r }) → ℝ
  | .leaf (_, r) => (r.1 : ℝ) * M
  | .mid e₁ e₂ => (blowupRad M e₁ + blowupRad M e₂) / 2

/-- `CAT(0)` midpoint inequality `(8)` via blowup, sectors, and
`Geometry.sector_ray_angle_implies_cat0_midpoint` (`geometry.md §4`). -/
lemma blowup_cat0_midpoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hS1S2 : S1S2Hypotheses) (heq3 : MetricSatisfiesEq3 X) (mid : X → X → X)
    (seg : X → X → ℝ → X)
    (hseg_zero : ∀ a b : X, seg a b 0 = a)
    (hseg_one : ∀ a b : X, seg a b 1 = b)
    (hseg_dist : ∀ (a b : X) {s t : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      dist (seg a b s) (seg a b t) = |t - s| * dist a b)
    (hseg_convex : ∀ (a b c d : X) {s : ℝ}, 0 ≤ s → s ≤ 1 →
      dist (seg a b s) (seg c d s) ≤ (1 - s) * dist a c + s * dist b d)
    (huniq_mid : ∀ a b m : X, dist a m = dist a b / 2 → dist m b = dist a b / 2 →
      m = mid a b)
    (x y z : X) :
    2 * dist z (seg x y (1 / 2)) ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2 := by
  let o : X := seg x y (1 / 2)
  let A : ℝ := dist x y / 2
  let B : ℝ := dist o z
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; exact dist_nonneg
  have hox : dist o x = A := by
    calc dist o x = dist (seg x y 0) (seg x y (1 / 2)) := by rw [dist_comm, hseg_zero]
      _ = |(1 / 2 : ℝ) - 0| * dist x y :=
            hseg_dist x y le_rfl zero_le_one (by norm_num) (by norm_num)
      _ = A := by rw [sub_zero, abs_of_nonneg (by norm_num)]; dsimp [A]; ring
  have hoy : dist o y = A := by
    calc dist o y = dist (seg x y (1 / 2)) (seg x y 1) := by rw [hseg_one]
      _ = |1 - (1 / 2 : ℝ)| * dist x y :=
            hseg_dist x y (by norm_num) (by norm_num) zero_le_one le_rfl
      _ = A := by rw [abs_of_nonneg (by norm_num)]; dsimp [A]; ring
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · have hxy0 : dist x y = 0 := by dsimp [A] at hA_eq; linarith
    have hx_o : x = o := dist_eq_zero.mp (by rw [dist_comm, hox, ← hA_eq])
    have hy_o : y = o := dist_eq_zero.mp (by rw [dist_comm, hoy, ← hA_eq])
    change 2 * dist z o ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2
    rw [hxy0, hx_o, hy_o]
    ring_nf; rfl
  rcases hB0.eq_or_lt with hB_eq | hB_pos
  · have hzo : dist z o = 0 := by dsimp [B] at hB_eq; rw [dist_comm]; exact hB_eq.symm
    have hzx : dist z x = A := by
      have ho_eq : z = o := dist_eq_zero.mp hzo
      rw [ho_eq, hox]
    have hzy : dist z y = A := by
      have ho_eq : z = o := dist_eq_zero.mp hzo
      rw [ho_eq, hoy]
    change 2 * dist z o ^ 2 + dist x y ^ 2 / 2 ≤ _
    rw [hzo, hzx, hzy]
    dsimp [A]; ring_nf; rfl
  let γ : Fin 3 → ℝ → X := fun i s => match i with
    | 0 => seg o x (min 1 s)
    | 1 => seg o y (min 1 s)
    | 2 => seg o z (min 1 s)
  let spd : Fin 3 → ℝ := ![A, A, B]
  have hγ0 : ∀ i : Fin 3, γ i 0 = o := fun i => by
    fin_cases i <;> simp [γ, hseg_zero]
  have hγ_dist : ∀ (i : Fin 3) {s s' : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 →
      dist (γ i s) (γ i s') = spd i * |s - s'| := by
    intro i s s' hs0 hs1 hs'0 hs'1
    have hmin1 : min 1 s = s := min_eq_right hs1
    have hmin2 : min 1 s' = s' := min_eq_right hs'1
    fin_cases i <;> dsimp [γ, spd] <;>
      rw [hmin1, hmin2, hseg_dist _ _ hs0 hs1 hs'0 hs'1, abs_sub_comm s' s]
    · rw [hox, mul_comm]
    · rw [hoy, mul_comm]
    · dsimp [B]; ring
  have hγ01 : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → dist (γ 0 s) (γ 1 s) = 2 * A * s := by
    intro s hs0 hs1
    have hub : dist (γ 0 s) (γ 1 s) ≤ 2 * A * s := by
      calc dist (γ 0 s) (γ 1 s)
        _ ≤ dist (γ 0 s) (γ 0 0) + dist (γ 1 0) (γ 1 s) := by
              rw [hγ0 0, hγ0 1]; exact dist_triangle _ _ _
        _ = A * |s - 0| + A * |0 - s| := by
              rw [hγ_dist 0 hs0 hs1 le_rfl zero_le_one, hγ_dist 1 le_rfl zero_le_one hs0 hs1]
              rfl
        _ = 2 * A * s := by rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hs0]; ring
    have hlb : 2 * A * s ≤ dist (γ 0 s) (γ 1 s) := by
      have htri : dist x y ≤ dist x (γ 0 s) + dist (γ 0 s) (γ 1 s) + dist (γ 1 s) y := by
        linarith [dist_triangle x (γ 0 s) y, dist_triangle (γ 0 s) (γ 1 s) y]
      have hdx : dist x (γ 0 s) = (1 - s) * A := by
        have h1 : γ 0 1 = x := by simp [γ, hseg_one]
        rw [dist_comm, ← h1, hγ_dist 0 hs0 hs1 zero_le_one le_rfl,
          abs_of_nonpos (sub_nonpos.mpr hs1)]
        dsimp [spd]; ring
      have hdy : dist (γ 1 s) y = (1 - s) * A := by
        have h1 : γ 1 1 = y := by simp [γ, hseg_one]
        rw [← h1, hγ_dist 1 hs0 hs1 zero_le_one le_rfl,
          abs_of_nonpos (sub_nonpos.mpr hs1)]
        dsimp [spd]; ring
      rw [hdx, hdy] at htri
      dsimp [A] at htri ⊢
      linarith
    exact le_antisymm hub hlb
  have hmono : ∀ (i k : Fin 3) {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
      dist (γ i t₁) (γ k t₁) / t₁ ≤ dist (γ i t₂) (γ k t₂) / t₂ := by
    intro i k t₁ t₂ ht₁ ht₁₂ ht₂
    have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁ ht₁₂
    have hseg_i : γ i t₁ = seg o (γ i t₂) (t₁ / t₂) := by
      have h0 : 0 ≤ t₁ / t₂ := div_nonneg ht₁.le ht₂_pos.le
      have h1 : t₁ / t₂ ≤ 1 := (div_le_one ht₂_pos).mpr ht₁₂
      have hL : dist o (γ i t₁) = (t₁ / t₂) * dist o (γ i t₂) := by
        rw [← hγ0 i, hγ_dist i le_rfl zero_le_one ht₁.le (ht₁₂.trans ht₂),
          hγ_dist i le_rfl zero_le_one ht₂_pos.le ht₂]
        simp only [zero_sub, abs_neg, abs_of_nonneg ht₁.le, abs_of_nonneg ht₂_pos.le]
        field_simp [ht₂_pos.ne']
      have hR : dist (γ i t₁) (γ i t₂) = (1 - t₁ / t₂) * dist o (γ i t₂) := by
        rw [hγ_dist i ht₁.le (ht₁₂.trans ht₂) ht₂_pos.le ht₂, ← hγ0 i,
          hγ_dist i le_rfl zero_le_one ht₂_pos.le ht₂]
        simp only [zero_sub, abs_neg, abs_of_nonpos (sub_nonpos.mpr ht₁₂),
          abs_of_nonneg ht₂_pos.le]
        field_simp [ht₂_pos.ne']; ring
      exact geodesic_point_unique mid seg hseg_zero hseg_one hseg_dist huniq_mid h0 h1 hL hR
    have hseg_k : γ k t₁ = seg o (γ k t₂) (t₁ / t₂) := by
      have h0 : 0 ≤ t₁ / t₂ := div_nonneg ht₁.le ht₂_pos.le
      have h1 : t₁ / t₂ ≤ 1 := (div_le_one ht₂_pos).mpr ht₁₂
      have hL : dist o (γ k t₁) = (t₁ / t₂) * dist o (γ k t₂) := by
        rw [← hγ0 k, hγ_dist k le_rfl zero_le_one ht₁.le (ht₁₂.trans ht₂),
          hγ_dist k le_rfl zero_le_one ht₂_pos.le ht₂]
        simp only [zero_sub, abs_neg, abs_of_nonneg ht₁.le, abs_of_nonneg ht₂_pos.le]
        field_simp [ht₂_pos.ne']
      have hR : dist (γ k t₁) (γ k t₂) = (1 - t₁ / t₂) * dist o (γ k t₂) := by
        rw [hγ_dist k ht₁.le (ht₁₂.trans ht₂) ht₂_pos.le ht₂, ← hγ0 k,
          hγ_dist k le_rfl zero_le_one ht₂_pos.le ht₂]
        simp only [zero_sub, abs_neg, abs_of_nonpos (sub_nonpos.mpr ht₁₂),
          abs_of_nonneg ht₂_pos.le]
        field_simp [ht₂_pos.ne']; ring
      exact geodesic_point_unique mid seg hseg_zero hseg_one hseg_dist huniq_mid h0 h1 hL hR
    have h5 := hseg_convex o (γ i t₂) o (γ k t₂) (div_nonneg ht₁.le ht₂_pos.le)
      ((div_le_one ht₂_pos).mpr ht₁₂)
    rw [← hseg_i, ← hseg_k, dist_self, mul_zero, zero_add] at h5
    have h5m : dist (γ i t₁) (γ k t₁) * t₂ ≤ t₁ * dist (γ i t₂) (γ k t₂) := by
      rw [← le_div_iff₀ ht₂_pos]
      calc dist (γ i t₁) (γ k t₁) ≤ (t₁ / t₂) * dist (γ i t₂) (γ k t₂) := h5
        _ = (t₁ * dist (γ i t₂) (γ k t₂)) / t₂ := by ring
    rw [div_le_div_iff₀ ht₁ ht₂_pos]
    linarith
  let cRay : Fin 3 → Fin 3 → ℝ := fun i k =>
    sInf { v : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v = dist (γ i t) (γ k t) / t }
  have hcRay_tend : ∀ (i k : Fin 3) {r : ℝ}, 0 < r →
      Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 1) *
        dist (γ i (r / ((j : ℝ) + 1))) (γ k (r / ((j : ℝ) + 1))))
        Filter.atTop (nhds (cRay i k * r)) := by
    intro i k r hr
    let S := { v : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v = dist (γ i t) (γ k t) / t }
    have hSne : S.Nonempty := ⟨dist (γ i 1) (γ k 1) / 1, 1, one_pos, le_rfl, rfl⟩
    have hSbdd : BddBelow S := ⟨0, by rintro v ⟨t, ht, _, rfl⟩; positivity⟩
    have hc_def : cRay i k = sInf S := rfl
    have hratio : Filter.Tendsto (fun j : ℕ =>
        dist (γ i (r / ((j : ℝ) + 1))) (γ k (r / ((j : ℝ) + 1))) / (r / ((j : ℝ) + 1)))
        Filter.atTop (nhds (cRay i k)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨v, ⟨t₀, ht₀, ht₀1, rfl⟩, hv⟩ :=
        exists_lt_of_csInf_lt hSne (lt_add_of_pos_right _ hε)
      obtain ⟨J, hJ⟩ := exists_nat_gt (r / t₀)
      rw [Filter.eventually_atTop]
      refine ⟨J, fun j hj => ?_⟩
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hrt : r / ((j : ℝ) + 1) ≤ t₀ := by
        have hJ' : r / t₀ < (j : ℝ) + 1 :=
          lt_of_lt_of_le hJ (by exact_mod_cast Nat.le_succ_of_le hj)
        rw [div_lt_iff₀ ht₀] at hJ'
        rw [div_le_iff₀ hj1]
        linarith
      have hrj_pos : 0 < r / ((j : ℝ) + 1) := div_pos hr hj1
      have hmem : dist (γ i (r / ((j : ℝ) + 1))) (γ k (r / ((j : ℝ) + 1))) /
          (r / ((j : ℝ) + 1)) ∈ S := ⟨r / ((j : ℝ) + 1), hrj_pos, hrt.trans ht₀1, rfl⟩
      have hlo : cRay i k ≤ dist (γ i (r / ((j : ℝ) + 1))) (γ k (r / ((j : ℝ) + 1))) /
          (r / ((j : ℝ) + 1)) := csInf_le hSbdd hmem
      have hhi := hmono i k hrj_pos hrt ht₀1
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hmul : Filter.Tendsto (fun j : ℕ =>
        (dist (γ i (r / ((j : ℝ) + 1))) (γ k (r / ((j : ℝ) + 1))) / (r / ((j : ℝ) + 1))) * r)
        Filter.atTop (nhds (cRay i k * r)) := hratio.mul_const r
    refine hmul.congr' (Filter.Eventually.of_forall fun j => ?_)
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj1, hr.ne']
  let L := Fin 3 × { r : ℚ // 0 ≤ r }
  have : Countable L := inferInstance
  have : Countable (MidExpr L) := countable_midExpr L
  let eval : ℕ → MidExpr L → X := blowupEval γ seg
  let dj : ℕ → MidExpr L → MidExpr L → ℝ := fun j e₁ e₂ =>
    ((j : ℝ) + 1) * dist (eval j e₁) (eval j e₂)
  let rad : MidExpr L → ℝ := blowupRad (max A B)
  have hrad_bd : ∀ j : ℕ, ∀ e : MidExpr L, ((j : ℝ) + 1) * dist (eval j e) o ≤ rad e := by
    intro j e
    induction e with
    | leaf ir =>
      rcases ir with ⟨i, r⟩
      have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast r.2
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      let t := min 1 ((r.1 : ℝ) / ((j : ℝ) + 1))
      have ht0 : 0 ≤ t := le_min zero_le_one (div_nonneg hr0 hj1.le)
      have ht1 : t ≤ 1 := min_le_left _ _
      have hev : eval j (.leaf (i, r)) = γ i t := by
        dsimp [eval, blowupEval]
        fin_cases i <;> dsimp [γ] <;> rw [min_eq_right ht1]
      have hdist : dist (eval j (.leaf (i, r))) o = spd i * t := by
        rw [hev, ← hγ0 i, hγ_dist i ht0 ht1 le_rfl zero_le_one, sub_zero, abs_of_nonneg ht0]
      rw [hdist]
      have hspd : spd i ≤ max A B := by
        fin_cases i
        · exact le_max_left A B
        · exact le_max_left A B
        · exact le_max_right A B
      have ht_le : t ≤ (r.1 : ℝ) / ((j : ℝ) + 1) := min_le_right _ _
      change ((j : ℝ) + 1) * (spd i * t) ≤ (r.1 : ℝ) * max A B
      calc ((j : ℝ) + 1) * (spd i * t)
        _ ≤ ((j : ℝ) + 1) * (max A B * ((r.1 : ℝ) / ((j : ℝ) + 1))) := by gcongr
        _ = (r.1 : ℝ) * max A B := by field_simp [hj1.ne']
    | mid e₁ e₂ ih₁ ih₂ =>
      have h5 := hseg_convex (eval j e₁) (eval j e₂) o o (s := 1 / 2) (by norm_num) (by norm_num)
      have hsoo : seg o o (1 / 2) = o := by
        have h0 := hseg_dist o o (s := 0) (t := 1 / 2) le_rfl zero_le_one (by norm_num)
          (by norm_num)
        have hd : dist o (seg o o (1 / 2)) = 0 := by
          calc dist o (seg o o (1 / 2))
            _ = dist (seg o o 0) (seg o o (1 / 2)) := by rw [hseg_zero]
            _ = |1 / 2 - 0| * dist o o := h0
            _ = 0 := by rw [dist_self, mul_zero]
        exact (dist_eq_zero.mp hd).symm
      rw [hsoo] at h5
      change ((j : ℝ) + 1) * dist (seg (eval j e₁) (eval j e₂) (1 / 2)) o ≤ (rad e₁ + rad e₂) / 2
      nlinarith [h5, ih₁, ih₂, show (0 : ℝ) < (j : ℝ) + 1 by positivity]
  have hdj_bd : ∀ j (p : MidExpr L × MidExpr L),
      0 ≤ dj j p.1 p.2 ∧ dj j p.1 p.2 ≤ rad p.1 + rad p.2 := by
    intro j ⟨e₁, e₂⟩
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    refine ⟨mul_nonneg hj1.le dist_nonneg, ?_⟩
    have htri := dist_triangle (eval j e₁) o (eval j e₂)
    rw [dist_comm o (eval j e₂)] at htri
    nlinarith [hrad_bd j e₁, hrad_bd j e₂]
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := diag_subseq_countable
    (fun j (p : MidExpr L × MidExpr L) => dj j p.1 p.2)
    (fun _ => 0) (fun p => rad p.1 + rad p.2) hdj_bd
  choose dinf_fn hdinf_lim using hφ_lim
  let dinf : MidExpr L → MidExpr L → ℝ := fun e₁ e₂ => dinf_fn (e₁, e₂)
  have hdinf_tend : ∀ e₁ e₂, Filter.Tendsto (fun n => dj (φ n) e₁ e₂) Filter.atTop
      (nhds (dinf e₁ e₂)) := fun e₁ e₂ => hdinf_lim (e₁, e₂)
  have hdinf_0 : ∀ e, dinf e e = 0 := fun e => by
    have ht := hdinf_tend e e
    have hconst : (fun n => dj (φ n) e e) = fun _ => 0 := by ext n; simp [dj]
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hdinf_sym : ∀ e₁ e₂, dinf e₁ e₂ = dinf e₂ e₁ := fun e₁ e₂ => by
    have h1 := hdinf_tend e₁ e₂
    have h2 := hdinf_tend e₂ e₁
    have heq : (fun n => dj (φ n) e₁ e₂) = fun n => dj (φ n) e₂ e₁ := by
      ext n; simp [dj, dist_comm]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hdinf_tri : ∀ e₁ e₂ e₃, dinf e₁ e₃ ≤ dinf e₁ e₂ + dinf e₂ e₃ := fun e₁ e₂ e₃ => by
    refine le_of_tendsto_of_tendsto' (hdinf_tend e₁ e₃)
      ((hdinf_tend e₁ e₂).add (hdinf_tend e₂ e₃)) fun n => ?_
    have hj1 : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
    dsimp [dj]
    nlinarith [dist_triangle (eval (φ n) e₁) (eval (φ n) e₂) (eval (φ n) e₃)]
  let : PseudoMetricSpace (MidExpr L) := mkPseudoMetricSpace dinf hdinf_0 hdinf_sym hdinf_tri
  have heq3_expr : MetricSatisfiesEq3 (MidExpr L) := fun m f => by
    refine satisfiesEq3_tendsto (d := fun n a b => dj (φ n) (f a) (f b))
      (dlim := fun a b => dist (f a) (f b)) (fun a b => hdinf_tend (f a) (f b)) fun n => ?_
    refine satisfiesEq3_smul ((φ n : ℝ) + 1) (by positivity) (heq3 m (fun a => eval (φ n) (f a)))
  have hmidL_expr : ∀ e₁ e₂ : MidExpr L, dist e₁ (MidExpr.mid e₁ e₂) = dist e₁ e₂ / 2 := by
    intro e₁ e₂
    have h1 := hdinf_tend e₁ (MidExpr.mid e₁ e₂)
    have h2 := (hdinf_tend e₁ e₂).div_const 2
    have heq : (fun n => dj (φ n) e₁ (MidExpr.mid e₁ e₂)) = fun n => dj (φ n) e₁ e₂ / 2 := by
      ext n; dsimp [dj, eval, blowupEval]
      calc ((φ n : ℝ) + 1) *
            dist (eval (φ n) e₁) (seg (eval (φ n) e₁) (eval (φ n) e₂) (1 / 2))
        _ = ((φ n : ℝ) + 1) * dist (seg (eval (φ n) e₁) (eval (φ n) e₂) 0)
              (seg (eval (φ n) e₁) (eval (φ n) e₂) (1 / 2)) := by rw [hseg_zero]
        _ = ((φ n : ℝ) + 1) * (|1 / 2 - 0| * dist (eval (φ n) e₁) (eval (φ n) e₂)) := by
              rw [hseg_dist _ _ le_rfl zero_le_one (by norm_num) (by norm_num)]
        _ = ((φ n : ℝ) + 1) * dist (eval (φ n) e₁) (eval (φ n) e₂) / 2 := by
              rw [sub_zero, abs_of_nonneg (by norm_num)]; ring
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hmidR_expr : ∀ e₁ e₂ : MidExpr L, dist (MidExpr.mid e₁ e₂) e₂ = dist e₁ e₂ / 2 := by
    intro e₁ e₂
    have h1 := hdinf_tend (MidExpr.mid e₁ e₂) e₂
    have h2 := (hdinf_tend e₁ e₂).div_const 2
    have heq : (fun n => dj (φ n) (MidExpr.mid e₁ e₂) e₂) = fun n => dj (φ n) e₁ e₂ / 2 := by
      ext n; dsimp [dj, eval, blowupEval]
      calc ((φ n : ℝ) + 1) * dist (seg (eval (φ n) e₁) (eval (φ n) e₂) (1 / 2)) (eval (φ n) e₂)
        _ = ((φ n : ℝ) + 1) * dist (seg (eval (φ n) e₁) (eval (φ n) e₂) (1 / 2))
              (seg (eval (φ n) e₁) (eval (φ n) e₂) 1) := by rw [hseg_one]
        _ = ((φ n : ℝ) + 1) * (|1 - 1 / 2| * dist (eval (φ n) e₁) (eval (φ n) e₂)) := by
              rw [hseg_dist _ _ (by norm_num) (by norm_num) zero_le_one le_rfl]
        _ = ((φ n : ℝ) + 1) * dist (eval (φ n) e₁) (eval (φ n) e₂) / 2 := by
              rw [abs_of_nonneg (by norm_num)]; ring
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have heq4_expr : ∀ a b c d : MidExpr L,
      dist (MidExpr.mid a b) (MidExpr.mid c d) ≤ (dist a c + dist b d) / 2 := fun a b c d =>
    metricSatisfiesEq3_eq4 hS1S2 heq3_expr a b (MidExpr.mid a b) c d (MidExpr.mid c d)
      (hmidL_expr a b) (hmidR_expr a b) (hmidL_expr c d) (hmidR_expr c d)
  let W := UniformSpace.Completion (MidExpr L)
  have heq3_W : MetricSatisfiesEq3 W := completion_metricSatisfiesEq3 heq3_expr
  obtain ⟨midW, hmidW_coe, hmidW_L, hmidW_R, hmidW_4⟩ :=
    completion_midpoint_extension MidExpr.mid hmidL_expr hmidR_expr heq4_expr
  let segW : W → W → ℝ → W := dyadSeg midW
  have huniqW : ∀ a b m : W, dist a m = dist a b / 2 → dist m b = dist a b / 2 → m = midW a b :=
    fun a b m hm1 hm2 => dist_eq_zero.mp (le_antisymm (by
      have h := metricSatisfiesEq3_eq4 hS1S2 heq3_W a b m a b (midW a b)
        hm1 hm2 (hmidW_L a b) (hmidW_R a b)
      rw [dist_self, dist_self, add_zero, zero_div] at h
      exact h) dist_nonneg)
  have hd_leaf_same : ∀ (i : Fin 3) (q₁ q₂ : { r : ℚ // 0 ≤ r }),
      dist (MidExpr.leaf (i, q₁) : MidExpr L) (MidExpr.leaf (i, q₂)) =
        spd i * |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
    intro i q₁ q₂
    have ht1 := hdinf_tend (MidExpr.leaf (i, q₁)) (MidExpr.leaf (i, q₂))
    obtain ⟨J, hJ⟩ := exists_nat_gt (max (q₁.1 : ℝ) (q₂.1 : ℝ))
    have hev : ∀ᶠ n in Filter.atTop,
        dj (φ n) (MidExpr.leaf (i, q₁)) (MidExpr.leaf (i, q₂)) =
          spd i * |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
      rw [Filter.eventually_atTop]
      refine ⟨J, fun n hn => ?_⟩
      have hjn : max (q₁.1 : ℝ) (q₂.1 : ℝ) < (φ n : ℝ) + 1 := by
        have h1 : (J : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ_mono.id_le n)
        linarith [hJ]
      have hj1 : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
      have hq1_le : (q₁.1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 :=
        (div_le_one hj1).mpr ((le_max_left _ _).trans hjn.le)
      have hq2_le : (q₂.1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 :=
        (div_le_one hj1).mpr ((le_max_right _ _).trans hjn.le)
      have hq1_0 : 0 ≤ (q₁.1 : ℝ) / ((φ n : ℝ) + 1) := div_nonneg (by exact_mod_cast q₁.2) hj1.le
      have hq2_0 : 0 ≤ (q₂.1 : ℝ) / ((φ n : ℝ) + 1) := div_nonneg (by exact_mod_cast q₂.2) hj1.le
      dsimp [dj, eval, blowupEval]
      rw [hγ_dist i hq1_0 hq1_le hq2_0 hq2_le, ← sub_div, abs_div, abs_of_pos hj1]
      field_simp [hj1.ne']
    have hconst : Filter.Tendsto (fun _ : ℕ => spd i * |(q₁.1 : ℝ) - (q₂.1 : ℝ)|)
        Filter.atTop (nhds (spd i * |(q₁.1 : ℝ) - (q₂.1 : ℝ)|)) := tendsto_const_nhds
    exact tendsto_nhds_unique ht1 (hconst.congr' (hev.mono fun _ h => h.symm))
  have hd_leaf_pair : ∀ (i k : Fin 3) (q : { r : ℚ // 0 ≤ r }), 0 < (q.1 : ℝ) →
      dist (MidExpr.leaf (i, q) : MidExpr L) (MidExpr.leaf (k, q)) = cRay i k * (q.1 : ℝ) := by
    intro i k q hq
    have h1 := hdinf_tend (MidExpr.leaf (i, q)) (MidExpr.leaf (k, q))
    have h2 := (hcRay_tend i k hq).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  let qApp : ℝ → ℕ → { r : ℚ // 0 ≤ r } := fun r n =>
    ⟨(⌊r * 2 ^ n⌋₊ : ℚ) / 2 ^ n, by positivity⟩
  have : Nonempty W := ⟨((MidExpr.leaf (0, ⟨0, le_rfl⟩) : MidExpr L) : W)⟩
  let R : Fin 3 → ℝ → W := fun i r =>
    Filter.limUnder Filter.atTop (fun n => ((MidExpr.leaf (i, qApp r n) : MidExpr L) : W))
  have hR_tend : ∀ (i : Fin 3) {r : ℝ}, 0 ≤ r →
      Filter.Tendsto (fun n => ((MidExpr.leaf (i, qApp r n) : MidExpr L) : W))
        Filter.atTop (nhds (R i r)) := by
    intro i r hr
    have hc : CauchySeq (fun n => ((MidExpr.leaf (i, qApp r n) : MidExpr L) : W)) := by
      refine cauchySeq_of_le_geometric_two (C := 2 * spd i) fun n => ?_
      rw [UniformSpace.Completion.dist_eq, hd_leaf_same]
      have hspd0 : 0 ≤ spd i := by fin_cases i <;> simp [spd, hA0, hB0]
      have hq_diff : |((qApp r n).1 : ℝ) - ((qApp r (n + 1)).1 : ℝ)| ≤ (1 : ℝ) / 2 ^ n := by
        have h1 : ((qApp r n).1 : ℝ) ≤ r := by
          dsimp [qApp]; push_cast; rw [div_le_iff₀ (by positivity)]
          exact Nat.floor_le (by positivity)
        have h2 : r - 1 / 2 ^ n < ((qApp r n).1 : ℝ) := by
          dsimp [qApp]; push_cast
          have hlt := Nat.lt_floor_add_one (r * 2 ^ n)
          have h2n : (0 : ℝ) < 2 ^ n := by positivity
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2n]; linarith
        have h3 : ((qApp r (n + 1)).1 : ℝ) ≤ r := by
          dsimp [qApp]; push_cast; rw [div_le_iff₀ (by positivity)]
          exact Nat.floor_le (by positivity)
        have h4 : r - 1 / 2 ^ (n + 1) < ((qApp r (n + 1)).1 : ℝ) := by
          dsimp [qApp]; push_cast
          have hlt := Nat.lt_floor_add_one (r * 2 ^ (n + 1))
          have h2n : (0 : ℝ) < 2 ^ (n + 1) := by positivity
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2n]; linarith
        have h2np : (0 : ℝ) < 2 ^ n := by positivity
        have hhalf : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 / 2 ^ n := by
          rw [pow_succ]; exact div_le_div_of_nonneg_left zero_le_one h2np (by linarith)
        rw [abs_le]; constructor <;> linarith
      calc spd i * |((qApp r n).1 : ℝ) - ((qApp r (n + 1)).1 : ℝ)|
        _ ≤ spd i * (1 / 2 ^ n) := mul_le_mul_of_nonneg_left hq_diff hspd0
        _ = 2 * spd i / 2 / 2 ^ n := by ring
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
  have hR_rat : ∀ (i : Fin 3) {r : ℝ}, 0 ≤ r →
      Filter.Tendsto (fun n => ((qApp r n).1 : ℝ)) Filter.atTop (nhds r) := by
    intro i r hr
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have h2n_lt : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hN0 : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hinv : 1 / (2 ^ n : ℝ) < ε := by
      rw [div_lt_iff₀ h2n]; rw [div_lt_iff₀ hε] at hN0; nlinarith [h2n_lt]
    have h1 : ((qApp r n).1 : ℝ) ≤ r := by
      dsimp [qApp]; push_cast; rw [div_le_iff₀ h2n]; exact Nat.floor_le (by positivity)
    have h2 : r - 1 / 2 ^ n < ((qApp r n).1 : ℝ) := by
      dsimp [qApp]; push_cast
      have hlt := Nat.lt_floor_add_one (r * 2 ^ n)
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2n]; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hR0 : R 0 0 = R 2 0 ∧ R 1 0 = R 2 0 := by
    have h0q : ∀ i n, ((MidExpr.leaf (i, qApp 0 n) : MidExpr L) : W) =
        ((MidExpr.leaf (i, ⟨0, le_rfl⟩) : MidExpr L) : W) := fun i n => by
      simp [qApp]
    have h0_eq : ∀ i k : Fin 3,
        dist ((MidExpr.leaf (i, ⟨0, le_rfl⟩) : MidExpr L) : W)
          ((MidExpr.leaf (k, ⟨0, le_rfl⟩) : MidExpr L) : W) = 0 := fun i k => by
      rw [UniformSpace.Completion.dist_eq]
      have ht := hdinf_tend (MidExpr.leaf (i, ⟨0, le_rfl⟩)) (MidExpr.leaf (k, ⟨0, le_rfl⟩))
      have hconst : (fun n => dj (φ n) (MidExpr.leaf (i, ⟨0, le_rfl⟩))
          (MidExpr.leaf (k, ⟨0, le_rfl⟩))) = fun _ => 0 := by
        ext n; simp [dj, eval, blowupEval, hγ0]
      rw [hconst] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have heq0 : ∀ i, R i 0 = ((MidExpr.leaf (i, ⟨0, le_rfl⟩) : MidExpr L) : W) := fun i => by
      have ht := hR_tend i le_rfl
      simp_rw [h0q i] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    rw [heq0 0, heq0 1, heq0 2]
    exact ⟨dist_eq_zero.mp (h0_eq 0 2), dist_eq_zero.mp (h0_eq 1 2)⟩
  have hR_spd : ∀ (i : Fin 3) {r r' : ℝ}, 0 ≤ r → 0 ≤ r' →
      dist (R i r) (R i r') = spd i * |r - r'| := by
    intro i r r' hr hr'
    have h1 := (hR_tend i hr).dist (hR_tend i hr')
    have h2 : Filter.Tendsto (fun n => spd i * |((qApp r n).1 : ℝ) - ((qApp r' n).1 : ℝ)|)
        Filter.atTop (nhds (spd i * |r - r'|)) :=
      (((hR_rat i hr).sub (hR_rat i hr')).abs.const_mul (spd i))
    have heq : (fun n => dist ((MidExpr.leaf (i, qApp r n) : MidExpr L) : W)
        ((MidExpr.leaf (i, qApp r' n) : MidExpr L) : W)) =
        fun n => spd i * |((qApp r n).1 : ℝ) - ((qApp r' n).1 : ℝ)| := by
      ext n; rw [UniformSpace.Completion.dist_eq, hd_leaf_same]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hR_pair : ∀ (i k : Fin 3) {r : ℝ}, 0 ≤ r → dist (R i r) (R k r) = cRay i k * r := by
    intro i k r hr
    rcases hr.eq_or_lt with rfl | hr_pos
    · have hdist0 : dist (R i 0) (R k 0) = 0 := by
        rcases hR0 with ⟨h02, h12⟩
        fin_cases i <;> fin_cases k <;> simp [h02, h12]
      rw [hdist0, mul_zero]
    · have h1 := (hR_tend i hr).dist (hR_tend k hr)
      have h2 : Filter.Tendsto (fun n => cRay i k * ((qApp r n).1 : ℝ)) Filter.atTop
          (nhds (cRay i k * r)) := (hR_rat i hr).const_mul (cRay i k)
      have hev : ∀ᶠ n in Filter.atTop,
          dist ((MidExpr.leaf (i, qApp r n) : MidExpr L) : W)
            ((MidExpr.leaf (k, qApp r n) : MidExpr L) : W) = cRay i k * ((qApp r n).1 : ℝ) := by
        have hgt := (hR_rat i hr).eventually (eventually_gt_nhds hr_pos)
        refine hgt.mono fun n hn => ?_
        rw [UniformSpace.Completion.dist_eq, hd_leaf_pair i k (qApp r n) hn]
      exact tendsto_nhds_unique (h1.congr' hev) h2
  have hc01 : cRay 0 1 = 2 * A := by
    have h1 := hcRay_tend 0 1 one_pos
    have hev : ∀ᶠ j : ℕ in Filter.atTop,
        ((j : ℝ) + 1) * dist (γ 0 (1 / ((j : ℝ) + 1))) (γ 1 (1 / ((j : ℝ) + 1))) = 2 * A := by
      rw [Filter.eventually_atTop]
      refine ⟨0, fun j _ => ?_⟩
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hle : 1 / ((j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hj1.le
      rw [hγ01 (div_nonneg zero_le_one hj1.le) hle]
      field_simp [hj1.ne']
    have hconst : Filter.Tendsto (fun _ : ℕ => (2 * A : ℝ)) Filter.atTop (nhds (2 * A)) :=
      tendsto_const_nhds
    have := tendsto_nhds_unique h1 (hconst.congr' (hev.mono fun _ h => h.symm))
    linarith
  have hc02_nn : 0 ≤ cRay 0 2 := by
    have := hR_pair 0 2 zero_le_one
    linarith [dist_nonneg (x := R 0 1) (y := R 2 1)]
  have hc12_nn : 0 ≤ cRay 1 2 := by
    have := hR_pair 1 2 zero_le_one
    linarith [dist_nonneg (x := R 1 1) (y := R 2 1)]
  have hc02_le : cRay 0 2 ≤ dist x z := by
    have hS : BddBelow { v : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v = dist (γ 0 t) (γ 2 t) / t } :=
      ⟨0, by rintro v ⟨t, ht, _, rfl⟩; positivity⟩
    have hmem : dist (γ 0 1) (γ 2 1) / 1 ∈
        { v : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v = dist (γ 0 t) (γ 2 t) / t } :=
      ⟨1, one_pos, le_rfl, rfl⟩
    have hle := csInf_le hS hmem
    have h01 : γ 0 1 = x := by simp [γ, hseg_one]
    have h21 : γ 2 1 = z := by simp [γ, hseg_one]
    rw [h01, h21, div_one] at hle
    exact hle
  have hc12_le : cRay 1 2 ≤ dist y z := by
    have hS : BddBelow { v : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v = dist (γ 1 t) (γ 2 t) / t } :=
      ⟨0, by rintro v ⟨t, ht, _, rfl⟩; positivity⟩
    have hmem : dist (γ 1 1) (γ 2 1) / 1 ∈
        { v : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v = dist (γ 1 t) (γ 2 t) / t } :=
      ⟨1, one_pos, le_rfl, rfl⟩
    have hle := csInf_le hS hmem
    have h11 : γ 1 1 = y := by simp [γ, hseg_one]
    have h21 : γ 2 1 = z := by simp [γ, hseg_one]
    rw [h11, h21, div_one] at hle
    exact hle
  obtain ⟨u, hu_bd, hu_form⟩ := sector_cosine_formula heq3_W midW segW
    (dyadSeg_zero midW hmidW_L hmidW_R) (dyadSeg_one midW hmidW_L hmidW_R)
    (dyadSeg_dist midW hmidW_L hmidW_R) (dyadSeg_convex midW hmidW_L hmidW_R hmidW_4)
    huniqW hR0.1 hA_pos hB_pos hc02_nn
    (fun r r' hr hr' => hR_spd 0 hr hr') (fun r r' hr hr' => hR_spd 2 hr hr')
    (fun r hr => hR_pair 0 2 hr)
  obtain ⟨v, hv_bd, hv_form⟩ := sector_cosine_formula heq3_W midW segW
    (dyadSeg_zero midW hmidW_L hmidW_R) (dyadSeg_one midW hmidW_L hmidW_R)
    (dyadSeg_dist midW hmidW_L hmidW_R) (dyadSeg_convex midW hmidW_L hmidW_R hmidW_4)
    huniqW hR0.2 hA_pos hB_pos hc12_nn
    (fun r r' hr hr' => hR_spd 1 hr hr') (fun r r' hr hr' => hR_spd 2 hr hr')
    (fun r hr => hR_pair 1 2 hr)
  have hsum_T : ∀ T : ℝ, 0 < T →
      2 * T * A ≤ Real.sqrt ((T * A) ^ 2 + B ^ 2 - 2 * T * A * B * u) +
        Real.sqrt ((T * A) ^ 2 + B ^ 2 - 2 * T * A * B * v) := by
    intro T hT
    rw [← hu_form T hT.le, ← hv_form T hT.le]
    calc 2 * T * A = cRay 0 1 * T := by rw [hc01]; ring
      _ = dist (R 0 T) (R 1 T) := (hR_pair 0 1 hT.le).symm
      _ ≤ dist (R 0 T) (R 2 1) + dist (R 2 1) (R 1 T) := dist_triangle (R 0 T) (R 2 1) (R 1 T)
      _ = dist (R 0 T) (R 2 1) + dist (R 1 T) (R 2 1) := by rw [dist_comm (R 2 1) (R 1 T)]
  obtain ⟨_, h2AB⟩ := (Geometry.sector_ray_angle_implies_cat0_midpoint).1 hA_pos hB_pos
    hu_bd hv_bd hsum_T
  have h1u : dist (R 0 1) (R 2 1) ^ 2 = A ^ 2 + B ^ 2 - 2 * A * B * u := by
    rw [hu_form 1 zero_le_one, Real.sq_sqrt (by
      nlinarith [sq_nonneg (A - B), (abs_le.mp hu_bd).2, mul_pos hA_pos hB_pos])]
    ring
  have h1v : dist (R 1 1) (R 2 1) ^ 2 = A ^ 2 + B ^ 2 - 2 * A * B * v := by
    rw [hv_form 1 zero_le_one, Real.sq_sqrt (by
      nlinarith [sq_nonneg (A - B), (abs_le.mp hv_bd).2, mul_pos hA_pos hB_pos])]
    ring
  rw [← h1u, ← h1v, hR_pair 0 2 zero_le_one, hR_pair 1 2 zero_le_one, mul_one, mul_one] at h2AB
  have hc02_sq : cRay 0 2 ^ 2 ≤ dist z x ^ 2 := by
    rw [dist_comm z x]; exact pow_le_pow_left₀ hc02_nn hc02_le 2
  have hc12_sq : cRay 1 2 ^ 2 ≤ dist z y ^ 2 := by
    rw [dist_comm z y]; exact pow_le_pow_left₀ hc12_nn hc12_le 2
  have hA2 : A ^ 2 = dist x y ^ 2 / 4 := by dsimp [A]; ring
  have hB2 : B ^ 2 = dist z (seg x y (1 / 2)) ^ 2 := by
    dsimp [B, o]; rw [dist_comm]
  linarith [h2AB, hc02_sq, hc12_sq, hA2, hB2]

/-- Upgrade any complete metric space with midpoints and eq. `(3)` to a
`Geometry.Cat0GeodesicSpace` (`geometry.md §4`, eq. `(9)`). -/
@[instance_reducible]
noncomputable def completeMidpointEq3ToCat0 (X : Type*) [MetricSpace X] [CompleteSpace X]
    (hS1S2 : S1S2Hypotheses) (heq3 : MetricSatisfiesEq3 X) (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) :
    Geometry.Cat0GeodesicSpace X :=
  have heq4 : ∀ a b c d : X, dist (mid a b) (mid c d) ≤ (dist a c + dist b d) / 2 :=
    fun a b c d => metricSatisfiesEq3_eq4 hS1S2 heq3 a b (mid a b) c d (mid c d)
      (hL a b) (hR a b) (hL c d) (hR c d)
  have huniq : ∀ a b m : X, dist a m = dist a b / 2 → dist m b = dist a b / 2 → m = mid a b :=
    fun a b m hm1 hm2 => dist_eq_zero.mp (le_antisymm (by
      have h := metricSatisfiesEq3_eq4 hS1S2 heq3 a b m a b (mid a b)
        hm1 hm2 (hL a b) (hR a b)
      rw [dist_self, dist_self, add_zero, zero_div] at h
      exact h) dist_nonneg)
  { seg := dyadSeg mid
    seg_zero := dyadSeg_zero mid hL hR
    seg_one := dyadSeg_one mid hL hR
    seg_dist_left := fun x y {s} hs0 hs1 => dyadSeg_dist_left mid hL hR x y hs0 hs1
    seg_dist_right := fun x y {s} hs0 hs1 => dyadSeg_dist_right mid hL hR x y hs0 hs1
    seg_convex := fun x y z w {s} hs0 hs1 => dyadSeg_convex mid hL hR heq4 x y z w hs0 hs1
    cat0_ineq := by
      intro z x y s hs0 hs1
      let φ : ℝ → ℝ := fun t => dist z (dyadSeg mid x y t) ^ 2
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
        rw [Metric.continuousOn_iff]
        intro a ha ε hε
        let K := 2 * dist z x + 2 * dist x y + 1
        have hK : 0 < K := by
          have : 0 ≤ dist z x := dist_nonneg
          have : 0 ≤ dist x y := dist_nonneg
          dsimp [K]; positivity
        refine ⟨ε / (K * (dist x y + 1)), by positivity, fun b hb hba => ?_⟩
        have hda : dist z (dyadSeg mid x y a) ≤ dist z x + dist x y := by
          calc dist z (dyadSeg mid x y a)
            _ ≤ dist z x + dist x (dyadSeg mid x y a) := dist_triangle _ _ _
            _ = dist z x + a * dist x y := by
                  rw [dyadSeg_dist_left mid hL hR x y ha.1 ha.2]
            _ ≤ dist z x + 1 * dist x y := by
                  gcongr; exact ha.2
            _ = dist z x + dist x y := by ring
        have hdb : dist z (dyadSeg mid x y b) ≤ dist z x + dist x y := by
          calc dist z (dyadSeg mid x y b)
            _ ≤ dist z x + dist x (dyadSeg mid x y b) := dist_triangle _ _ _
            _ = dist z x + b * dist x y := by
                  rw [dyadSeg_dist_left mid hL hR x y hb.1 hb.2]
            _ ≤ dist z x + 1 * dist x y := by
                  gcongr; exact hb.2
            _ = dist z x + dist x y := by ring
        have hdiff : |dist z (dyadSeg mid x y b) - dist z (dyadSeg mid x y a)| ≤
            dist (dyadSeg mid x y b) (dyadSeg mid x y a) := by
          rw [abs_le]
          exact ⟨by linarith [dist_triangle z (dyadSeg mid x y b) (dyadSeg mid x y a)],
                 by linarith [dist_triangle z (dyadSeg mid x y a) (dyadSeg mid x y b),
                   dist_comm (dyadSeg mid x y a) (dyadSeg mid x y b)]⟩
        have hdist_ab : dist (dyadSeg mid x y b) (dyadSeg mid x y a) = |a - b| * dist x y :=
          dyadSeg_dist mid hL hR x y hb.1 hb.2 ha.1 ha.2
        have hsum_bd : dist z (dyadSeg mid x y b) + dist z (dyadSeg mid x y a) ≤ K := by
          dsimp [K]; linarith
        have hsq_diff : |φ b - φ a| ≤ K * (dist x y + 1) * |b - a| := by
          dsimp [φ]
          have hfac : dist z (dyadSeg mid x y b) ^ 2 - dist z (dyadSeg mid x y a) ^ 2 =
              (dist z (dyadSeg mid x y b) - dist z (dyadSeg mid x y a)) *
              (dist z (dyadSeg mid x y b) + dist z (dyadSeg mid x y a)) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
          calc |dist z (dyadSeg mid x y b) - dist z (dyadSeg mid x y a)| *
                (dist z (dyadSeg mid x y b) + dist z (dyadSeg mid x y a))
            _ ≤ (|a - b| * dist x y) * K :=
                  mul_le_mul (hdiff.trans_eq hdist_ab) hsum_bd
                    (add_nonneg dist_nonneg dist_nonneg) (by positivity)
            _ = K * dist x y * |b - a| := by rw [abs_sub_comm]; ring
            _ ≤ K * (dist x y + 1) * |b - a| := by gcongr; linarith
        rw [Real.dist_eq] at hba ⊢
        calc |φ b - φ a| ≤ K * (dist x y + 1) * |b - a| := hsq_diff
          _ < K * (dist x y + 1) * (ε / (K * (dist x y + 1))) :=
                mul_lt_mul_of_pos_left hba (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      have hmid_ineq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
          φ ((a + b) / 2) ≤ (φ a + φ b) / 2 - (b - a) ^ 2 * dist x y ^ 2 / 4 := by
        intro a b ha hab hb
        have hmid_eq : dyadSeg mid x y ((a + b) / 2) =
            dyadSeg mid (dyadSeg mid x y a) (dyadSeg mid x y b) (1 / 2) := by
          let m := dyadSeg mid (dyadSeg mid x y a) (dyadSeg mid x y b) (1 / 2)
          have hxm_le : dist x m ≤ ((a + b) / 2) * dist x y := by
            have h1 := dyadSeg_dist_left mid hL hR x y ha (hab.trans hb)
            have h2 := dyadSeg_dist_left mid hL hR (dyadSeg mid x y a) (dyadSeg mid x y b)
              (s := 1 / 2) (by norm_num) (by norm_num)
            have h3 := dyadSeg_dist mid hL hR x y ha (hab.trans hb) (ha.trans hab) hb
            rw [h3, abs_of_nonneg (sub_nonneg.mpr hab)] at h2
            calc dist x m
              _ ≤ dist x (dyadSeg mid x y a) + dist (dyadSeg mid x y a) m := dist_triangle _ _ _
              _ = a * dist x y + (1 / 2) * ((b - a) * dist x y) := by rw [h1, h2]
              _ = ((a + b) / 2) * dist x y := by ring
          have hmy_le : dist m y ≤ (1 - (a + b) / 2) * dist x y := by
            have h1 := dyadSeg_dist_right mid hL hR x y (ha.trans hab) hb
            have h2 := dyadSeg_dist_right mid hL hR (dyadSeg mid x y a) (dyadSeg mid x y b)
              (s := 1 / 2) (by norm_num) (by norm_num)
            have h3 := dyadSeg_dist mid hL hR x y ha (hab.trans hb) (ha.trans hab) hb
            rw [h3, abs_of_nonneg (sub_nonneg.mpr hab)] at h2
            calc dist m y
              _ ≤ dist m (dyadSeg mid x y b) + dist (dyadSeg mid x y b) y := dist_triangle _ _ _
              _ = (1 - 1 / 2) * ((b - a) * dist x y) + (1 - b) * dist x y := by rw [h2, h1]
              _ = (1 - (a + b) / 2) * dist x y := by ring
          have htri := dist_triangle x m y
          symm
          exact geodesic_point_unique mid (dyadSeg mid) (dyadSeg_zero mid hL hR)
            (dyadSeg_one mid hL hR) (dyadSeg_dist mid hL hR) huniq
            (by linarith) (by linarith) (by linarith) (by linarith)
        have h8 := blowup_cat0_midpoint hS1S2 heq3 mid (dyadSeg mid)
          (dyadSeg_zero mid hL hR) (dyadSeg_one mid hL hR) (dyadSeg_dist mid hL hR)
          (dyadSeg_convex mid hL hR heq4) huniq
          (dyadSeg mid x y a) (dyadSeg mid x y b) z
        rw [← hmid_eq, dyadSeg_dist mid hL hR x y ha (hab.trans hb) (ha.trans hab) hb,
          abs_of_nonneg (by linarith)] at h8
        dsimp [φ]
        linarith [h8]
      have hspec := (Geometry.sector_ray_angle_implies_cat0_midpoint).2 φ (dist x y)
        hφ_cont hmid_ineq s hs0 hs1
      dsimp [φ] at hspec
      rw [dyadSeg_zero mid hL hR, dyadSeg_one mid hL hR] at hspec
      exact hspec }

/-- Complete a pseudometric midpoint space obeying `(3)` into a `Geometry.Cat0GeodesicSpace`. -/
@[instance_reducible]
noncomputable def completionMidpointEq3ToCat0 (X₀ : Type*) [PseudoMetricSpace X₀]
    (hS1S2 : S1S2Hypotheses) (heq3 : MetricSatisfiesEq3 X₀) (mid₀ : X₀ → X₀ → X₀)
    (hL : ∀ a b : X₀, dist a (mid₀ a b) = dist a b / 2)
    (hR : ∀ a b : X₀, dist (mid₀ a b) b = dist a b / 2) :
    Geometry.Cat0GeodesicSpace (UniformSpace.Completion X₀) :=
  let heq4₀ : ∀ a b c d : X₀, dist (mid₀ a b) (mid₀ c d) ≤ (dist a c + dist b d) / 2 :=
    fun a b c d => metricSatisfiesEq3_eq4 hS1S2 heq3 a b (mid₀ a b) c d (mid₀ c d)
      (hL a b) (hR a b) (hL c d) (hR c d)
  let hExt := completion_midpoint_extension mid₀ hL hR heq4₀
  completeMidpointEq3ToCat0 (UniformSpace.Completion X₀) hS1S2
    (completion_metricSatisfiesEq3 heq3) hExt.choose
    hExt.choose_spec.2.1 hExt.choose_spec.2.2.1

end Cat0Section

end Superlinear.GeometryBridge
