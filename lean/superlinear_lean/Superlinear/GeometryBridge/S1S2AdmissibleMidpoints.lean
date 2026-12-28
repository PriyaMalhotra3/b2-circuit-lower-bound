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
public import Geometry.G1FermionAndMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Geometry Bridge §§1–2: Admissible Wire Metrics, Midpoints, and Geodesic Spaces

Formalizes `geometry.md §§1–2`:
1. Finite `F_2` binary wire tensor implementations (`D <- (S_1, ..., S_k)`), optimal cost `G(A)`,
   Fekete subadditive limit `g(x)`, compact dual polyhedron `Q`, Dual Claim via
   `Geometry.sublinear_extension_step` + `ε ‖d‖²` perturbation, Midpoint Extension, and
   Homogeneous Form `(3)`.
2. Operator clipping identity via `Geometry.fermion_car_anticommutation`,
   `Geometry.fermion_level_binomial_ratio`, and `Geometry.midpoint_clipping_recurrence` ->
   midpoint convexity `(4)` -> metric quotient, Cauchy completion, and geodesic convexity `(5)`.
-/

@[expose] public section

namespace Superlinear.GeometryBridge

open Finset

/-! ### Helper Bit-Packet Equivalences -/

/-- Equivalence splitting an `(a + b)`-bit index into `a`-bit and `b`-bit components. -/
def finPowAddEquiv (a b : ℕ) : Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b) :=
  (finCongr (pow_add 2 a b)).trans finProdFinEquiv.symm

/-- Equivalence splitting a `(∑ i : ι, w i)`-bit index into per-coordinate bit indices. -/
noncomputable def finPowSumEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ) :
    Fin (2 ^ (∑ i : ι, w i)) ≃ ((i : ι) → Fin (2 ^ w i)) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum])

/-- Equivalence splitting an `(n * w)`-bit index into `n` `w`-bit segments. -/
noncomputable def finPowMulEquiv (n w : ℕ) : Fin (2 ^ (n * w)) ≃ (Fin n → Fin (2 ^ w)) :=
  (finCongr (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])).trans
    (finPowSumEquiv (fun _ : Fin n => w))

/-! ### Finite `F_2` Wire Tensors and Supply Graphs (`geometry.md §1`) -/

/-- Unordered pairs of distinct sites on a finite site set `V`. -/
abbrev WirePair (V : Type*) :=
  { p : Sym2 V // ¬ p.IsDiag }

/-- Construct a `WirePair V` from two distinct sites `u ≠ v`. -/
def mkWirePair {V : Type*} {u v : V} (hne : u ≠ v) : WirePair V :=
  ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using hne⟩

/-- Two distinct members of a `WirePair` account for all its members. -/
theorem wirePair_ne_of_mem {V : Type*} (p : WirePair V) {u v : V}
    (hu : u ∈ p.1) (hv : v ∈ p.1) (huv : u ≠ v) :
    ∀ w ∈ p.1, w = u ∨ w = v := by
  intro w hw
  rcases Quot.exists_rep p.1 with ⟨⟨a, b⟩, hab⟩
  change s(a, b) = p.1 at hab
  rw [← hab] at hu hv hw
  simp only [Sym2.mem_iff] at hu hv hw
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact hw
  · exact hw.symm
  · exact absurd rfl huv

/-- Every `WirePair` has two distinct endpoints. -/
theorem wirePair_exists_endpoints {V : Type*} (p : WirePair V) :
    ∃ u v : V, u ≠ v ∧ p.1 = s(u, v) := by
  rcases Quot.exists_rep p.1 with ⟨⟨u, v⟩, huv⟩
  change s(u, v) = p.1 at huv
  refine ⟨u, v, ?_, huv.symm⟩
  have hnd := p.2
  rw [← huv, Sym2.mk_isDiag_iff] at hnd
  exact hnd

/-- Supply multigraph on finite site set `V` with nonnegative edge prices `l_e ≥ 0`. -/
structure SupplyGraph (V : Type*) where
  E : Type
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  ends : E → Sym2 V
  price : E → ℝ
  price_nonneg : ∀ e : E, 0 ≤ price e
  connected : ∀ u v : V,
    Relation.ReflTransGen (fun x y : V => ∃ e : E, x ∈ ends e ∧ y ∈ ends e) u v

attribute [instance] SupplyGraph.fintypeE SupplyGraph.decEqE

/-- Demanded bit-assignment at site `v` for width vector `D : WirePair V → ℕ`. -/
abbrev LocalDem (V : Type*) (D : WirePair V → ℕ) (v : V) : Type _ :=
  (p : WirePair V) → v ∈ p.1 → Fin (2 ^ D p)

/-- Global demanded bit-assignment over all pairs and their endpoints. -/
abbrev DemAssign (V : Type*) (D : WirePair V → ℕ) : Type _ :=
  (p : WirePair V) → (v : V) → v ∈ p.1 → Fin (2 ^ D p)

/-- Wire product equality array over `F_2`: outputs `1` iff every demanded pair has matching
values at both endpoints, and `0` otherwise. -/
noncomputable def wireArray (V : Type*) (D : WirePair V → ℕ) (x : DemAssign V D) : ZMod 2 :=
  letI := Classical.propDecidable
  if ∀ (p : WirePair V) (u v : V) (hu : u ∈ p.1) (hv : v ∈ p.1), x p u hu = x p v hv
  then 1 else 0

/-- Single summand term in a wire tensor implementation from supply graph `G`. -/
structure WireTerm {V : Type*} (G : SupplyGraph V) (D : WirePair V → ℕ) where
  sup : G.E → ℕ
  localMap : ∀ v : V, LocalDem V D v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup e)) → ZMod 2

/-- `F_2` array implemented by a single `WireTerm`, summed over shared supply labels. -/
def WireTerm.eval {V : Type*} [Fintype V] {G : SupplyGraph V} {D : WirePair V → ℕ}
    (T : WireTerm G D) (x : DemAssign V D) : ZMod 2 :=
  ∑ z : (e : G.E) → Fin (2 ^ T.sup e),
    ∏ v : V, T.localMap v (fun p hv => x p v hv) (fun e _ => z e)

/-- Exact finite `F_2` binary wire tensor implementation `D <- (S_1, ..., S_k)` (`k ≥ 1`)
from supply graph `G`. -/
structure WireImpl {V : Type*} [Fintype V] (G : SupplyGraph V) (D : WirePair V → ℕ) where
  k : ℕ
  k_pos : 0 < k
  terms : Fin k → WireTerm G D
  correct : ∀ x : DemAssign V D, ∑ j : Fin k, (terms j).eval x = wireArray V D x

/-- Complete simple wire supply graph on `V` with edge prices `l : WirePair V → ℝ`. -/
def completeSupplyGraph (V : Type) [Fintype V] [DecidableEq V]
    (l : WirePair V → ℝ) (hl : ∀ p : WirePair V, 0 ≤ l p) : SupplyGraph V where
  E := WirePair V
  ends p := p.1
  price := l
  price_nonneg := hl
  connected u v := by
    by_cases huv : u = v
    · subst huv; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        ⟨mkWirePair huv, Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩

/-- Symmetric distance evaluation on `WirePair V` from a symmetric matrix. -/
def pairDist {V : Type*} (distMat : V → V → ℝ) (hsymm : ∀ u v, distMat u v = distMat v u)
    (p : WirePair V) : ℝ :=
  Sym2.lift ⟨distMat, hsymm⟩ p.1

@[simp]
theorem pairDist_mkWirePair {V : Type*} (distMat : V → V → ℝ)
    (hsymm : ∀ u v, distMat u v = distMat v u) {u v : V} (hne : u ≠ v) :
    pairDist distMat hsymm (mkWirePair hne) = distMat u v :=
  rfl

/-- `IsCompleteWireImpl V D S` means `D <- (S_1, ..., S_k)` holds in the complete wire
formalism on `V` (`geometry.md §1`). -/
def IsCompleteWireImpl (V : Type) [Fintype V] [DecidableEq V]
    (D : WirePair V → ℕ) {k : ℕ} (S : Fin k → WirePair V → ℕ) : Prop :=
  ∃ I : WireImpl (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D,
    ∃ hI : I.k = k, ∀ j : Fin k, (I.terms (Fin.cast hI.symm j)).sup = S j

/-- Exact scalar log-sum-exp cost `log₂ ∑_j 2^(l · S_j)` of a `WireImpl`. -/
noncomputable def WireImpl.cost {V : Type} [Fintype V] {G : SupplyGraph V}
    {D : WirePair V → ℕ} (I : WireImpl G D) : ℝ :=
  Real.logb 2 (∑ j : Fin I.k, (2 : ℝ) ^ (∑ e : G.E, G.price e * ((I.terms j).sup e : ℝ)))

/-- Admissibility eq. (1) (`geometry.md §1`): nonnegative `d` satisfies
`d · D ≤ log₂ ∑_j 2^(d · S_j)` for every exact `F_2` wire identity `D <- (S_1, ..., S_k)`. -/
def IsAdmissibleWireCost (V : Type) [Fintype V] [DecidableEq V]
    (d : WirePair V → ℝ) : Prop :=
  (∀ p : WirePair V, 0 ≤ d p) ∧
    ∀ (D : WirePair V → ℕ) {k : ℕ} (S : Fin k → WirePair V → ℕ),
      IsCompleteWireImpl V D S →
      ∑ p : WirePair V, d p * (D p : ℝ) ≤
        Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ (∑ p : WirePair V, d p * (S j p : ℝ)))

/-- Predicate asserting a `Superlinear.AdmissibleWireMetric` satisfies eq. (1). -/
def IsAdmissibleMetric {V : Type} [Fintype V] [DecidableEq V]
    (M : Superlinear.AdmissibleWireMetric V) : Prop :=
  IsAdmissibleWireCost V (pairDist M.distMat M.symm)

/-! ### Basic Operations on Wire Implementations -/

/-- Cost of a `WireImpl` is always nonnegative. -/
theorem WireImpl.cost_nonneg {V : Type} [Fintype V] {G : SupplyGraph V}
    {D : WirePair V → ℕ} (I : WireImpl G D) : 0 ≤ I.cost := by
  unfold WireImpl.cost
  apply Real.logb_nonneg (by norm_num)
  have hj0 : Fin I.k := ⟨0, I.k_pos⟩
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (∑ e : G.E, G.price e * ((I.terms hj0).sup e : ℝ)) := by
    apply Real.one_le_rpow (by norm_num)
    exact Finset.sum_nonneg fun e _ => mul_nonneg (G.price_nonneg e) (Nat.cast_nonneg _)
  exact le_trans h1 (Finset.single_le_sum (f := fun j : Fin I.k =>
    (2 : ℝ) ^ (∑ e : G.E, G.price e * ((I.terms j).sup e : ℝ)))
    (fun j _ => by positivity) (Finset.mem_univ hj0))

/-- Trivial 1-term implementation of the zero demand vector with zero supplies and zero cost. -/
def wireImplZero {V : Type} [Fintype V] (G : SupplyGraph V) : WireImpl G 0 where
  k := 1
  k_pos := one_pos
  terms _ := ⟨0, fun _ _ _ => 1⟩
  correct x := by
    have hsum : (∑ z : (e : G.E) → Fin (2 ^ (0 : ℕ)), ∏ _v : V, (1 : ZMod 2)) = 1 := by
      have : Unique ((e : G.E) → Fin (2 ^ (0 : ℕ))) :=
        ⟨⟨fun _ => ⟨0, by norm_num⟩⟩, fun f => funext fun e =>
          Fin.ext (by have := (f e).isLt; norm_num at this; omega)⟩
      simp
    have hwa : wireArray V 0 x = 1 := by
      unfold wireArray
      rw [if_pos]
      intro p u v hu hv
      exact Fin.ext (by
        have h1 := (x p u hu).isLt
        have h2 := (x p v hv).isLt
        change (x p u hu).val < 2 ^ 0 at h1
        change (x p v hv).val < 2 ^ 0 at h2
        norm_num at h1 h2; omega)
    change ∑ _j : Fin 1, (∑ z : (e : G.E) → Fin (2 ^ (0 : ℕ)), ∏ _v : V, (1 : ZMod 2)) = _
    rw [Fin.sum_univ_one, hsum, hwa]

theorem wireImplZero_cost {V : Type} [Fintype V] (G : SupplyGraph V) :
    (wireImplZero G).cost = 0 := by
  unfold WireImpl.cost wireImplZero
  simp

theorem wireImplPin_correct {V : Type} [Fintype V] {G : SupplyGraph V}
    {A B : WirePair V → ℕ} (hAB : ∀ p : WirePair V, A p ≤ B p) (I : WireImpl G B)
    (x : DemAssign V A) :
    ∑ j : Fin I.k,
      ({ sup := (I.terms j).sup
         localMap := fun v xdem zsup =>
           (I.terms j).localMap v (fun p hv =>
             ⟨(xdem p hv).val,
               lt_of_lt_of_le (xdem p hv).isLt (Nat.pow_le_pow_right (by omega) (hAB p))⟩)
             zsup } : WireTerm G A).eval x = wireArray V A x := by
  let xB : DemAssign V B := fun p v hv =>
    ⟨(x p v hv).val,
      lt_of_lt_of_le (x p v hv).isLt (Nat.pow_le_pow_right (by omega) (hAB p))⟩
  have h1 : ∀ j : Fin I.k,
      ({ sup := (I.terms j).sup
         localMap := fun v xdem zsup =>
           (I.terms j).localMap v (fun p hv =>
             ⟨(xdem p hv).val,
               lt_of_lt_of_le (xdem p hv).isLt (Nat.pow_le_pow_right (by omega) (hAB p))⟩)
             zsup } : WireTerm G A).eval x = (I.terms j).eval xB := fun _ => rfl
  simp_rw [h1]
  rw [I.correct xB]
  unfold wireArray
  have hxB : ∀ p v hv, (xB p v hv).val = (x p v hv).val := fun _ _ _ => rfl
  have hiff : (∀ p u v hu hv, xB p u hu = xB p v hv) ↔
      (∀ p u v hu hv, x p u hu = x p v hv) := by
    constructor <;> intro h p u v hu hv
    · exact Fin.ext (by rw [← hxB p u hu, ← hxB p v hv]; exact congrArg Fin.val (h p u v hu hv))
    · exact Fin.ext (by rw [hxB p u hu, hxB p v hv]; exact congrArg Fin.val (h p u v hu hv))
  by_cases hA : ∀ p u v hu hv, x p u hu = x p v hv
  · rw [if_pos (hiff.mpr hA), if_pos hA]
  · rw [if_neg (fun h => hA (hiff.mp h)), if_neg hA]

/-- Pinning excess demanded bits to `0` preserves wire implementations and supply vectors. -/
def wireImplPin {V : Type} [Fintype V] {G : SupplyGraph V} {A B : WirePair V → ℕ}
    (hAB : ∀ p : WirePair V, A p ≤ B p) (I : WireImpl G B) : WireImpl G A where
  k := I.k
  k_pos := I.k_pos
  terms j :=
    { sup := (I.terms j).sup
      localMap := fun v xdem zsup =>
        (I.terms j).localMap v (fun p hv =>
          ⟨(xdem p hv).val,
            lt_of_lt_of_le (xdem p hv).isLt (Nat.pow_le_pow_right (by omega) (hAB p))⟩) zsup }
  correct := wireImplPin_correct hAB I

/-- Equivalence splitting a product of pairs over an index type into a pair of products. -/
def piProdEquiv {ι : Type*} (α β : ι → Type*) :
    ((i : ι) → α i × β i) ≃ ((i : ι) → α i) × ((i : ι) → β i) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Product of two `WireTerm`s on summed demands and summed supplies. -/
def wireTermConcat {V : Type} {G : SupplyGraph V} {A B : WirePair V → ℕ}
    (TA : WireTerm G A) (TB : WireTerm G B) : WireTerm G (A + B) where
  sup e := TA.sup e + TB.sup e
  localMap v xdem zsup :=
    let xA : LocalDem V A v := fun p hv => (finPowAddEquiv (A p) (B p) (xdem p hv)).1
    let xB : LocalDem V B v := fun p hv => (finPowAddEquiv (A p) (B p) (xdem p hv)).2
    let zA : (e : G.E) → v ∈ G.ends e → Fin (2 ^ TA.sup e) :=
      fun e he => (finPowAddEquiv _ _ (zsup e he)).1
    let zB : (e : G.E) → v ∈ G.ends e → Fin (2 ^ TB.sup e) :=
      fun e he => (finPowAddEquiv _ _ (zsup e he)).2
    TA.localMap v xA zA * TB.localMap v xB zB

theorem wireTermConcat_eval {V : Type} [Fintype V] {G : SupplyGraph V} {A B : WirePair V → ℕ}
    (TA : WireTerm G A) (TB : WireTerm G B) (x : DemAssign V (A + B)) :
    (wireTermConcat TA TB).eval x =
      TA.eval (fun p v hv => (finPowAddEquiv (A p) (B p) (x p v hv)).1) *
      TB.eval (fun p v hv => (finPowAddEquiv (A p) (B p) (x p v hv)).2) := by
  let xA : DemAssign V A := fun p v hv => (finPowAddEquiv (A p) (B p) (x p v hv)).1
  let xB : DemAssign V B := fun p v hv => (finPowAddEquiv (A p) (B p) (x p v hv)).2
  unfold WireTerm.eval
  let eZ : ((e : G.E) → Fin (2 ^ (TA.sup e + TB.sup e))) ≃
      ((e : G.E) → Fin (2 ^ TA.sup e)) × ((e : G.E) → Fin (2 ^ TB.sup e)) :=
    (Equiv.piCongrRight (fun e => finPowAddEquiv _ _)).trans (piProdEquiv _ _)
  change ∑ z : (e : G.E) → Fin (2 ^ (TA.sup e + TB.sup e)),
      ∏ v : V, (wireTermConcat TA TB).localMap v (fun p hv => x p v hv) (fun e _ => z e) = _
  trans (∑ p : ((e : G.E) → Fin (2 ^ TA.sup e)) × ((e : G.E) → Fin (2 ^ TB.sup e)),
      ∏ v : V, (wireTermConcat TA TB).localMap v (fun p hv => x p v hv) (fun e _ => eZ.symm p e))
  · exact (Fintype.sum_equiv eZ.symm _ _ (fun _ => rfl)).symm
  rw [Fintype.sum_prod_type]
  have hprod : ∀ (zA : (e : G.E) → Fin (2 ^ TA.sup e)) (zB : (e : G.E) → Fin (2 ^ TB.sup e)),
      (∏ v : V, (wireTermConcat TA TB).localMap v (fun p hv => x p v hv)
        (fun e _ => eZ.symm (zA, zB) e)) =
      (∏ v : V, TA.localMap v (fun p hv => xA p v hv) (fun e _ => zA e)) *
      (∏ v : V, TB.localMap v (fun p hv => xB p v hv) (fun e _ => zB e)) := by
    intro zA zB
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    change TA.localMap v (fun p hv => (finPowAddEquiv (A p) (B p) (x p v hv)).1)
        (fun e _ => (finPowAddEquiv _ _ (eZ.symm (zA, zB) e)).1) *
      TB.localMap v (fun p hv => (finPowAddEquiv (A p) (B p) (x p v hv)).2)
        (fun e _ => (finPowAddEquiv _ _ (eZ.symm (zA, zB) e)).2) = _
    have h1 : (fun e (_ : v ∈ G.ends e) =>
        (finPowAddEquiv (TA.sup e) (TB.sup e) (eZ.symm (zA, zB) e)).1) =
        fun e _ => zA e := by
      funext e _
      change (finPowAddEquiv _ _ ((finPowAddEquiv _ _).symm (zA e, zB e))).1 = zA e
      rw [Equiv.apply_symm_apply]
    have h2 : (fun e (_ : v ∈ G.ends e) =>
        (finPowAddEquiv (TA.sup e) (TB.sup e) (eZ.symm (zA, zB) e)).2) =
        fun e _ => zB e := by
      funext e _
      change (finPowAddEquiv _ _ ((finPowAddEquiv _ _).symm (zA e, zB e))).2 = zB e
      rw [Equiv.apply_symm_apply]
    rw [h1, h2]
  simp_rw [hprod]
  rw [← Finset.sum_mul_sum]

theorem wireImplConcat_correct {V : Type} [Fintype V] {G : SupplyGraph V}
    {A B : WirePair V → ℕ} (IA : WireImpl G A) (IB : WireImpl G B) (x : DemAssign V (A + B)) :
    ∑ j : Fin (IA.k * IB.k),
      (wireTermConcat (IA.terms (finProdFinEquiv.symm j).1)
        (IB.terms (finProdFinEquiv.symm j).2)).eval x = wireArray V (A + B) x := by
  let xA : DemAssign V A := fun p v hv => (finPowAddEquiv (A p) (B p) (x p v hv)).1
  let xB : DemAssign V B := fun p v hv => (finPowAddEquiv (A p) (B p) (x p v hv)).2
  have hsum : (∑ j : Fin (IA.k * IB.k),
      (wireTermConcat (IA.terms (finProdFinEquiv.symm j).1)
        (IB.terms (finProdFinEquiv.symm j).2)).eval x) =
      (∑ jA : Fin IA.k, (IA.terms jA).eval xA) *
      (∑ jB : Fin IB.k, (IB.terms jB).eval xB) := by
    have heq : (∑ j : Fin (IA.k * IB.k),
        (wireTermConcat (IA.terms (finProdFinEquiv.symm j).1)
          (IB.terms (finProdFinEquiv.symm j).2)).eval x) =
        ∑ p : Fin IA.k × Fin IB.k,
          (wireTermConcat (IA.terms p.1) (IB.terms p.2)).eval x :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun p => by
        simp only [Equiv.symm_apply_apply])).symm
    rw [heq, Fintype.sum_prod_type]
    simp_rw [wireTermConcat_eval]
    rw [← Finset.sum_mul_sum]
  rw [hsum, IA.correct xA, IB.correct xB]
  unfold wireArray
  have hiff : (∀ p u v hu hv, x p u hu = x p v hv) ↔
      (∀ p u v hu hv, xA p u hu = xA p v hv) ∧ (∀ p u v hu hv, xB p u hu = xB p v hv) := by
    constructor
    · intro h
      exact ⟨fun p u v hu hv => congrArg Prod.fst (congrArg (finPowAddEquiv (A p) (B p))
        (h p u v hu hv)),
        fun p u v hu hv => congrArg Prod.snd (congrArg (finPowAddEquiv (A p) (B p))
        (h p u v hu hv))⟩
    · rintro ⟨hA, hB⟩ p u v hu hv
      apply (finPowAddEquiv (A p) (B p)).injective
      exact Prod.ext (hA p u v hu hv) (hB p u v hu hv)
  by_cases hA : ∀ p u v hu hv, xA p u hu = xA p v hv <;>
    by_cases hB : ∀ p u v hu hv, xB p u hu = xB p v hv
  · rw [if_pos hA, if_pos hB, if_pos (hiff.mpr ⟨hA, hB⟩), mul_one]
  · rw [if_pos hA, if_neg hB, if_neg (fun h => hB (hiff.mp h).2), mul_zero]
  · rw [if_neg hA, if_pos hB, if_neg (fun h => hA (hiff.mp h).1), zero_mul]
  · rw [if_neg hA, if_neg hB, if_neg (fun h => hA (hiff.mp h).1), zero_mul]

/-- Concatenating two independent wire implementations yields an implementation of the sum
of demands with `k₁ * k₂` terms and summed supplies. -/
noncomputable def wireImplConcat {V : Type} [Fintype V] {G : SupplyGraph V}
    {A B : WirePair V → ℕ} (IA : WireImpl G A) (IB : WireImpl G B) :
    WireImpl G (A + B) where
  k := IA.k * IB.k
  k_pos := Nat.mul_pos IA.k_pos IB.k_pos
  terms j :=
    wireTermConcat (IA.terms (finProdFinEquiv.symm j).1)
      (IB.terms (finProdFinEquiv.symm j).2)
  correct := wireImplConcat_correct IA IB

theorem wireImplConcat_cost {V : Type} [Fintype V] {G : SupplyGraph V}
    {A B : WirePair V → ℕ} (IA : WireImpl G A) (IB : WireImpl G B) :
    (wireImplConcat IA IB).cost = IA.cost + IB.cost := by
  unfold WireImpl.cost wireImplConcat wireTermConcat
  dsimp only
  have hS : ∀ jA jB, ∑ e : G.E, G.price e * (((IA.terms jA).sup e + (IB.terms jB).sup e : ℕ) : ℝ) =
      (∑ e : G.E, G.price e * ((IA.terms jA).sup e : ℝ)) +
      (∑ e : G.E, G.price e * ((IB.terms jB).sup e : ℝ)) := by
    intro jA jB
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast; ring
  have hsum : ∑ j : Fin (IA.k * IB.k), (2 : ℝ) ^ (∑ e : G.E, G.price e *
        (((IA.terms (finProdFinEquiv.symm j).1).sup e +
          (IB.terms (finProdFinEquiv.symm j).2).sup e : ℕ) : ℝ)) =
      (∑ jA : Fin IA.k, (2 : ℝ) ^ (∑ e : G.E, G.price e * ((IA.terms jA).sup e : ℝ))) *
      (∑ jB : Fin IB.k, (2 : ℝ) ^ (∑ e : G.E, G.price e * ((IB.terms jB).sup e : ℝ))) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    simp_rw [hS, Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Finset.sum_mul_sum]
  rw [hsum, Real.logb_mul]
  · refine ne_of_gt (Finset.sum_pos (fun _ _ => by positivity) ⟨⟨0, IA.k_pos⟩, Finset.mem_univ _⟩)
  · refine ne_of_gt (Finset.sum_pos (fun _ _ => by positivity) ⟨⟨0, IB.k_pos⟩, Finset.mem_univ _⟩)

/-! ### Single-Edge, Transitive, Path, and Site-Identification Implementations -/

/-- Auxiliary 1-bit wire indicator at a single supply edge `e₀` implementing `Pi.single p 1`. -/
noncomputable def wireImplSingleEdge_term {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (e₀ : G.E) (p : WirePair V) (he₀ : G.ends e₀ = p.1) :
    WireTerm G (Pi.single p 1) where
  sup e := if e = e₀ then 1 else 0
  localMap v xdem zsup :=
    if hv : v ∈ p.1 then
      let ze0 := zsup e₀ (by rw [he₀]; exact hv)
      if (xdem p hv).val = ze0.val then 1 else 0
    else 1

theorem wireImplSingleEdge_correct {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (e₀ : G.E) (p : WirePair V) (he₀ : G.ends e₀ = p.1)
    (x : DemAssign V (Pi.single p 1)) :
    ∑ _j : Fin 1, (wireImplSingleEdge_term G e₀ p he₀).eval x =
      wireArray V (Pi.single p 1) x := by
  rw [Fin.sum_univ_one]
  unfold WireTerm.eval
  let eSing : ((e : G.E) → Fin (2 ^ (if e = e₀ then 1 else 0))) ≃ Fin 2 :=
    { toFun := fun f => ⟨(f e₀).val, by
      have h := (f e₀).isLt
      simpa using h⟩
      invFun := fun b e => if h : e = e₀ then
        ⟨b.val, by rw [if_pos h, pow_one]; exact b.isLt⟩
        else ⟨0, by rw [if_neg h, pow_zero]; omega⟩
      left_inv := fun f => funext fun e => by
        by_cases h : e = e₀
        · subst h; simp
        · simp only [dif_neg h]
          have ht : (f e).val < 1 := by simpa [h] using (f e).isLt
          exact Fin.ext (by simp; omega)
      right_inv := fun b => Fin.ext (by simp) }
  have hsum : (∑ z : (e : G.E) → Fin (2 ^ (if e = e₀ then 1 else 0)),
      ∏ v : V, (wireImplSingleEdge_term G e₀ p he₀).localMap v (fun q hv => x q v hv)
        (fun e _ => z e)) =
      ∑ b : Fin 2, ∏ v : V,
        (if hv : v ∈ p.1 then (if (x p v hv).val = b.val then (1 : ZMod 2) else 0) else 1) := by
    refine Fintype.sum_equiv eSing _ _ fun z => ?_
    refine Finset.prod_congr rfl fun v _ => ?_
    rfl
  change (∑ z : (e : G.E) → Fin (2 ^ (if e = e₀ then 1 else 0)),
      ∏ v : V, (wireImplSingleEdge_term G e₀ p he₀).localMap v (fun q hv => x q v hv)
        (fun e _ => z e)) = wireArray V (Pi.single p 1) x
  rw [hsum]
  rcases wirePair_exists_endpoints p with ⟨u, v₀, huv, hp⟩
  have hu : u ∈ p.1 := by rw [hp]; exact Sym2.mem_mk_left u v₀
  have hv₀ : v₀ ∈ p.1 := by rw [hp]; exact Sym2.mem_mk_right u v₀
  have hprod : ∀ b : Fin 2,
      (∏ w : V, if hw : w ∈ p.1 then
        (if (x p w hw).val = b.val then (1 : ZMod 2) else 0) else 1) =
      (if (x p u hu).val = b.val then (1 : ZMod 2) else 0) *
        (if (x p v₀ hv₀).val = b.val then (1 : ZMod 2) else 0) := by
    intro b
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), dif_pos hu]
    have hv_mem : v₀ ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v₀⟩
    rw [← Finset.mul_prod_erase _ _ hv_mem, dif_pos hv₀]
    have hrest : (∏ w ∈ (Finset.univ.erase u).erase v₀,
        if hw : w ∈ p.1 then (if (x p w hw).val = b.val then (1 : ZMod 2) else 0) else 1) = 1 := by
      refine Finset.prod_eq_one fun w hw => ?_
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have hwv : w ≠ v₀ := (Finset.mem_erase.mp hw).1
      have hnot : w ∉ p.1 := fun hm => by
        rcases wirePair_ne_of_mem p hu hv₀ huv w hm with rfl | rfl <;> contradiction
      rw [dif_neg hnot]
    rw [hrest, mul_one]
  simp_rw [hprod]
  rw [Fin.sum_univ_two]
  unfold wireArray
  have hxu : (x p u hu).val < 2 := by
    have := (x p u hu).isLt; simpa [Pi.single_eq_same] using this
  have hxv : (x p v₀ hv₀).val < 2 := by
    have := (x p v₀ hv₀).isLt; simpa [Pi.single_eq_same] using this
  have hall : (∀ q w₁ w₂ hw₁ hw₂, x q w₁ hw₁ = x q w₂ hw₂) ↔
      (x p u hu).val = (x p v₀ hv₀).val := by
    constructor
    · intro h; exact congrArg Fin.val (h p u v₀ hu hv₀)
    · intro heq q w₁ w₂ hw₁ hw₂
      by_cases hqp : q = p
      · subst hqp
        rcases wirePair_ne_of_mem q hu hv₀ huv w₁ hw₁ with rfl | rfl <;>
          rcases wirePair_ne_of_mem q hu hv₀ huv w₂ hw₂ with rfl | rfl
        · rfl
        · exact Fin.ext heq
        · exact Fin.ext heq.symm
        · rfl
      · exact Fin.ext (by
          have h1 : (x q w₁ hw₁).val < 1 := by simpa [hqp] using (x q w₁ hw₁).isLt
          have h2 : (x q w₂ hw₂).val < 1 := by simpa [hqp] using (x q w₂ hw₂).isLt
          omega)
  have h01 : ∀ n : ℕ, n < 2 → n = 0 ∨ n = 1 := fun n hn => by omega
  by_cases hval : (x p u hu).val = (x p v₀ hv₀).val
  · rw [if_pos (hall.mpr hval), hval]
    rcases h01 _ hxv with h | h <;> simp [h]
  · rw [if_neg (fun h => hval (hall.mp h))]
    rcases h01 _ hxu with h | h <;> rcases h01 _ hxv with k | k <;> simp_all

/-- Single supply edge `e₀` with `G.ends e₀ = p.1` implements `Pi.single p 1` in 1 term. -/
noncomputable def wireImplSingleEdge {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (e₀ : G.E) (p : WirePair V) (he₀ : G.ends e₀ = p.1) :
    WireImpl G (Pi.single p 1) where
  k := 1
  k_pos := one_pos
  terms _ := wireImplSingleEdge_term G e₀ p he₀
  correct := wireImplSingleEdge_correct G e₀ p he₀

theorem wireImplSingleEdge_sup {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (e₀ : G.E) (p : WirePair V) (he₀ : G.ends e₀ = p.1) :
    ((wireImplSingleEdge G e₀ p he₀).terms ⟨0, one_pos⟩).sup = fun e => if e = e₀ then 1 else 0 :=
  rfl

/-- Helper extracting the `u`-endpoint bit of a single `u-w` demanded wire. -/
def wireTransBitU {V : Type} [DecidableEq V] {u w : V} (huw : u ≠ w)
    (x : DemAssign V (Pi.single (mkWirePair huw) 1)) : Fin 2 :=
  ⟨(x (mkWirePair huw) u (Sym2.mem_mk_left u w)).val,
    lt_of_lt_of_eq (x (mkWirePair huw) u (Sym2.mem_mk_left u w)).isLt
      (by rw [Pi.single_eq_same, pow_one])⟩

/-- Helper extracting the `w`-endpoint bit of a single `u-w` demanded wire. -/
def wireTransBitW {V : Type} [DecidableEq V] {u w : V} (huw : u ≠ w)
    (x : DemAssign V (Pi.single (mkWirePair huw) 1)) : Fin 2 :=
  ⟨(x (mkWirePair huw) w (Sym2.mem_mk_right u w)).val,
    lt_of_lt_of_eq (x (mkWirePair huw) w (Sym2.mem_mk_right u w)).isLt
      (by rw [Pi.single_eq_same, pow_one])⟩

/-- Helper local demanded assignment on `u-v` given `v`-bit `t` and `u-w` assignment `x`. -/
def wireTransDem1 {V : Type} [DecidableEq V] {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (x : DemAssign V (Pi.single (mkWirePair huw) 1)) (t : Fin 2) :
    DemAssign V (Pi.single (mkWirePair huv) 1) :=
  fun q v' _ =>
    if hqp : q = mkWirePair huv then
      let b : Fin 2 := if v' = v then t else wireTransBitU huw x
      ⟨b.val, lt_of_lt_of_eq b.isLt (by rw [hqp, Pi.single_eq_same, pow_one])⟩
    else ⟨0, by rw [Pi.single_eq_of_ne hqp, pow_zero]; omega⟩

/-- Helper local demanded assignment on `v-w` given `v`-bit `t` and `u-w` assignment `x`. -/
def wireTransDem2 {V : Type} [DecidableEq V] {u v w : V} (hvw : v ≠ w) (huw : u ≠ w)
    (x : DemAssign V (Pi.single (mkWirePair huw) 1)) (t : Fin 2) :
    DemAssign V (Pi.single (mkWirePair hvw) 1) :=
  fun q v' _ =>
    if hqp : q = mkWirePair hvw then
      let b : Fin 2 := if v' = v then t else wireTransBitW huw x
      ⟨b.val, lt_of_lt_of_eq b.isLt (by rw [hqp, Pi.single_eq_same, pow_one])⟩
    else ⟨0, by rw [Pi.single_eq_of_ne hqp, pow_zero]; omega⟩

/-- Local `u-v` demand map extracted at site `v'` from `u-w` local demands and `v`-bit `t`. -/
def wireTransLocalDem1 {V : Type} [DecidableEq V] {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (v' : V) (xdem : LocalDem V (Pi.single (mkWirePair huw) 1) v') (t : Fin 2) :
    LocalDem V (Pi.single (mkWirePair huv) 1) v' :=
  fun q hq =>
    if hqp : q = mkWirePair huv then
      have hp₁ : 2 = 2 ^ (Pi.single (M := fun _ => ℕ) (mkWirePair huv) 1 q) := by
        rw [hqp, Pi.single_eq_same, pow_one]
      if hv' : v' = v then ⟨t.val, lt_of_lt_of_eq t.isLt hp₁⟩
      else
        have hv'u : v' = u := by
          rw [hqp] at hq
          rcases Sym2.mem_iff.mp hq with rfl | rfl
          · rfl
          · exact absurd rfl hv'
        have hq₃ : v' ∈ (mkWirePair huw).1 := by rw [hv'u]; exact Sym2.mem_mk_left u w
        have hp₃ : 2 ^ (Pi.single (M := fun _ => ℕ) (mkWirePair huw) 1 (mkWirePair huw)) = 2 := by
          rw [Pi.single_eq_same, pow_one]
        ⟨(xdem (mkWirePair huw) hq₃).val,
          lt_of_lt_of_eq (lt_of_lt_of_eq (xdem (mkWirePair huw) hq₃).isLt hp₃) hp₁⟩
    else ⟨0, by rw [Pi.single_eq_of_ne hqp, pow_zero]; omega⟩

/-- Local `v-w` demand map extracted at site `v'` from `u-w` local demands and `v`-bit `t`. -/
def wireTransLocalDem2 {V : Type} [DecidableEq V] {u v w : V} (hvw : v ≠ w) (huw : u ≠ w)
    (v' : V) (xdem : LocalDem V (Pi.single (mkWirePair huw) 1) v') (t : Fin 2) :
    LocalDem V (Pi.single (mkWirePair hvw) 1) v' :=
  fun q hq =>
    if hqp : q = mkWirePair hvw then
      have hp₂ : 2 = 2 ^ (Pi.single (M := fun _ => ℕ) (mkWirePair hvw) 1 q) := by
        rw [hqp, Pi.single_eq_same, pow_one]
      if hv' : v' = v then ⟨t.val, lt_of_lt_of_eq t.isLt hp₂⟩
      else
        have hv'w : v' = w := by
          rw [hqp] at hq
          rcases Sym2.mem_iff.mp hq with rfl | rfl
          · exact absurd rfl hv'
          · rfl
        have hq₃ : v' ∈ (mkWirePair huw).1 := by rw [hv'w]; exact Sym2.mem_mk_right u w
        have hp₃ : 2 ^ (Pi.single (M := fun _ => ℕ) (mkWirePair huw) 1 (mkWirePair huw)) = 2 := by
          rw [Pi.single_eq_same, pow_one]
        ⟨(xdem (mkWirePair huw) hq₃).val,
          lt_of_lt_of_eq (lt_of_lt_of_eq (xdem (mkWirePair huw) hq₃).isLt hp₃) hp₂⟩
    else ⟨0, by rw [Pi.single_eq_of_ne hqp, pow_zero]; omega⟩

/-- Composing two 1-bit wire implementations `u-v` and `v-w` by summing over the intermediate
bit at `v`, yielding a wire implementation of `u-w` with summed supplies. -/
noncomputable def wireImplTrans_term {V : Type} [Fintype V] [DecidableEq V]
    {G : SupplyGraph V} {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (T₁ : WireTerm G (Pi.single (mkWirePair huv) 1))
    (T₂ : WireTerm G (Pi.single (mkWirePair hvw) 1)) :
    WireTerm G (Pi.single (mkWirePair huw) 1) where
  sup e := T₁.sup e + T₂.sup e
  localMap v' xdem zsup :=
    let z₁ : (e : G.E) → v' ∈ G.ends e → Fin (2 ^ T₁.sup e) :=
      fun e he => (finPowAddEquiv _ _ (zsup e he)).1
    let z₂ : (e : G.E) → v' ∈ G.ends e → Fin (2 ^ T₂.sup e) :=
      fun e he => (finPowAddEquiv _ _ (zsup e he)).2
    if v' = v then
      ∑ t : Fin 2,
        T₁.localMap v' (wireTransLocalDem1 huv huw v' xdem t) z₁ *
        T₂.localMap v' (wireTransLocalDem2 hvw huw v' xdem t) z₂
    else
      T₁.localMap v' (wireTransLocalDem1 huv huw v' xdem ⟨0, by omega⟩) z₁ *
      T₂.localMap v' (wireTransLocalDem2 hvw huw v' xdem ⟨0, by omega⟩) z₂

theorem wireTransDem1_eq_local {V : Type} [DecidableEq V] {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (x : DemAssign V (Pi.single (mkWirePair huw) 1))
    (t s : Fin 2) (v' : V) (hEq : v' = v → t = s) :
    (fun q hq => wireTransDem1 huv huw x t q v' hq) =
      wireTransLocalDem1 huv huw v' (fun q hq => x q v' hq) s := by
  funext q hq
  apply Fin.ext
  by_cases hqp : q = mkWirePair huv
  · subst hqp
    dsimp only [wireTransDem1, wireTransLocalDem1]
    rw [dif_pos rfl, dif_pos rfl]
    by_cases hv' : v' = v
    · simp [hv', hEq hv']
    · simp only [hv', ↓reduceIte, ↓reduceDIte, Fin.val_mk, wireTransBitU]
      have hv'u : v' = u := by
        rcases Sym2.mem_iff.mp hq with rfl | rfl
        · rfl
        · exact absurd rfl hv'
      subst hv'u
      rfl
  · dsimp only [wireTransDem1, wireTransLocalDem1]
    rw [dif_neg hqp, dif_neg hqp]

theorem wireTransDem2_eq_local {V : Type} [DecidableEq V] {u v w : V}
    (hvw : v ≠ w) (huw : u ≠ w) (x : DemAssign V (Pi.single (mkWirePair huw) 1))
    (t s : Fin 2) (v' : V) (hEq : v' = v → t = s) :
    (fun q hq => wireTransDem2 hvw huw x t q v' hq) =
      wireTransLocalDem2 hvw huw v' (fun q hq => x q v' hq) s := by
  funext q hq
  apply Fin.ext
  by_cases hqp : q = mkWirePair hvw
  · subst hqp
    dsimp only [wireTransDem2, wireTransLocalDem2]
    rw [dif_pos rfl, dif_pos rfl]
    by_cases hv' : v' = v
    · simp [hv', hEq hv']
    · simp only [hv', ↓reduceIte, ↓reduceDIte, Fin.val_mk, wireTransBitW]
      have hv'w : v' = w := by
        rcases Sym2.mem_iff.mp hq with rfl | rfl
        · exact absurd rfl hv'
        · rfl
      subst hv'w
      rfl
  · dsimp only [wireTransDem2, wireTransLocalDem2]
    rw [dif_neg hqp, dif_neg hqp]

theorem wireImplTrans_term_eval {V : Type} [Fintype V] [DecidableEq V]
    {G : SupplyGraph V} {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (T₁ : WireTerm G (Pi.single (mkWirePair huv) 1))
    (T₂ : WireTerm G (Pi.single (mkWirePair hvw) 1))
    (x : DemAssign V (Pi.single (mkWirePair huw) 1)) :
    (wireImplTrans_term huv hvw huw T₁ T₂).eval x =
      ∑ t : Fin 2, T₁.eval (wireTransDem1 huv huw x t) *
        T₂.eval (wireTransDem2 hvw huw x t) := by
  unfold WireTerm.eval
  let eZ : ((e : G.E) → Fin (2 ^ (T₁.sup e + T₂.sup e))) ≃
      ((e : G.E) → Fin (2 ^ T₁.sup e)) × ((e : G.E) → Fin (2 ^ T₂.sup e)) :=
    (Equiv.piCongrRight (fun e => finPowAddEquiv _ _)).trans (piProdEquiv _ _)
  have hsumZ : (∑ z : (e : G.E) → Fin (2 ^ (T₁.sup e + T₂.sup e)),
      ∏ v' : V, (wireImplTrans_term huv hvw huw T₁ T₂).localMap v' (fun q hq => x q v' hq)
        (fun e _ => z e)) =
      ∑ pZ : ((e : G.E) → Fin (2 ^ T₁.sup e)) × ((e : G.E) → Fin (2 ^ T₂.sup e)),
        ∏ v' : V, (wireImplTrans_term huv hvw huw T₁ T₂).localMap v' (fun q hq => x q v' hq)
          (fun e _ => eZ.symm pZ e) :=
    (Fintype.sum_equiv eZ.symm _ _ (fun _ => rfl)).symm
  change (∑ z : (e : G.E) → Fin (2 ^ (T₁.sup e + T₂.sup e)), _) = _
  rw [hsumZ, Fintype.sum_prod_type]
  have hterm : ∀ (z₁ : (e : G.E) → Fin (2 ^ T₁.sup e))
      (z₂ : (e : G.E) → Fin (2 ^ T₂.sup e)),
      (∏ v' : V, (wireImplTrans_term huv hvw huw T₁ T₂).localMap v' (fun q hq => x q v' hq)
        (fun e _ => eZ.symm (z₁, z₂) e)) =
      ∑ t : Fin 2,
        (∏ v' : V, T₁.localMap v' (fun q hq => wireTransDem1 huv huw x t q v' hq)
          (fun e _ => z₁ e)) *
        (∏ v' : V, T₂.localMap v' (fun q hq => wireTransDem2 hvw huw x t q v' hq)
          (fun e _ => z₂ e)) := by
    intro z₁ z₂
    have hz1 : ∀ e, (finPowAddEquiv (T₁.sup e) (T₂.sup e) (eZ.symm (z₁, z₂) e)).1 = z₁ e := by
      intro e
      change (finPowAddEquiv _ _ ((finPowAddEquiv _ _).symm (z₁ e, z₂ e))).1 = z₁ e
      rw [Equiv.apply_symm_apply]
    have hz2 : ∀ e, (finPowAddEquiv (T₁.sup e) (T₂.sup e) (eZ.symm (z₁, z₂) e)).2 = z₂ e := by
      intro e
      change (finPowAddEquiv _ _ ((finPowAddEquiv _ _).symm (z₁ e, z₂ e))).2 = z₂ e
      rw [Equiv.apply_symm_apply]
    have hrest : ∀ (v' : V) (hv' : v' ≠ v) (t : Fin 2),
        (wireImplTrans_term huv hvw huw T₁ T₂).localMap v' (fun q hq => x q v' hq)
          (fun e _ => eZ.symm (z₁, z₂) e) =
        T₁.localMap v' (fun q hq => wireTransDem1 huv huw x t q v' hq) (fun e _ => z₁ e) *
        T₂.localMap v' (fun q hq => wireTransDem2 hvw huw x t q v' hq) (fun e _ => z₂ e) := by
      intro v' hv' t
      unfold wireImplTrans_term
      dsimp only
      rw [if_neg hv']
      rw [wireTransDem1_eq_local huv huw x t ⟨0, by omega⟩ v' (fun h => absurd h hv')]
      rw [wireTransDem2_eq_local hvw huw x t ⟨0, by omega⟩ v' (fun h => absurd h hv')]
      have hz1' : (fun e (_ : v' ∈ G.ends e) =>
          (finPowAddEquiv (T₁.sup e) (T₂.sup e) (eZ.symm (z₁, z₂) e)).1) = fun e _ => z₁ e :=
        funext fun e => funext fun _ => hz1 e
      have hz2' : (fun e (_ : v' ∈ G.ends e) =>
          (finPowAddEquiv (T₁.sup e) (T₂.sup e) (eZ.symm (z₁, z₂) e)).2) = fun e _ => z₂ e :=
        funext fun e => funext fun _ => hz2 e
      rw [hz1', hz2']
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    have hv_eq : (wireImplTrans_term huv hvw huw T₁ T₂).localMap v (fun q hq => x q v hq)
        (fun e _ => eZ.symm (z₁, z₂) e) =
        ∑ t : Fin 2,
          T₁.localMap v (fun q hq => wireTransDem1 huv huw x t q v hq) (fun e _ => z₁ e) *
          T₂.localMap v (fun q hq => wireTransDem2 hvw huw x t q v hq) (fun e _ => z₂ e) := by
      unfold wireImplTrans_term
      dsimp only
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [wireTransDem1_eq_local huv huw x t t v (fun _ => rfl)]
      rw [wireTransDem2_eq_local hvw huw x t t v (fun _ => rfl)]
      have hz1' : (fun e (_ : v ∈ G.ends e) =>
          (finPowAddEquiv (T₁.sup e) (T₂.sup e) (eZ.symm (z₁, z₂) e)).1) = fun e _ => z₁ e :=
        funext fun e => funext fun _ => hz1 e
      have hz2' : (fun e (_ : v ∈ G.ends e) =>
          (finPowAddEquiv (T₁.sup e) (T₂.sup e) (eZ.symm (z₁, z₂) e)).2) = fun e _ => z₂ e :=
        funext fun e => funext fun _ => hz2 e
      rw [hz1', hz2']
    rw [hv_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hprod_split : (∏ v' ∈ Finset.univ.erase v,
        (wireImplTrans_term huv hvw huw T₁ T₂).localMap v' (fun q hq => x q v' hq)
          (fun e _ => eZ.symm (z₁, z₂) e)) =
        (∏ v' ∈ Finset.univ.erase v, T₁.localMap v'
          (fun q hq => wireTransDem1 huv huw x t q v' hq) (fun e _ => z₁ e)) *
        (∏ v' ∈ Finset.univ.erase v, T₂.localMap v'
          (fun q hq => wireTransDem2 hvw huw x t q v' hq) (fun e _ => z₂ e)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v' hv' => hrest v' (Finset.mem_erase.mp hv').1 t
    rw [hprod_split, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    ring
  simp_rw [hterm]
  have hswap : (∑ z₁ : (e : G.E) → Fin (2 ^ T₁.sup e),
      ∑ z₂ : (e : G.E) → Fin (2 ^ T₂.sup e), ∑ t : Fin 2,
        (∏ v' : V, T₁.localMap v' (fun q hq => wireTransDem1 huv huw x t q v' hq)
          (fun e _ => z₁ e)) *
        (∏ v' : V, T₂.localMap v' (fun q hq => wireTransDem2 hvw huw x t q v' hq)
          (fun e _ => z₂ e))) =
      ∑ t : Fin 2, (∑ z₁ : (e : G.E) → Fin (2 ^ T₁.sup e),
        ∏ v' : V, T₁.localMap v' (fun q hq => wireTransDem1 huv huw x t q v' hq)
          (fun e _ => z₁ e)) *
        (∑ z₂ : (e : G.E) → Fin (2 ^ T₂.sup e),
          ∏ v' : V, T₂.localMap v' (fun q hq => wireTransDem2 hvw huw x t q v' hq)
            (fun e _ => z₂ e)) := by
    have hinner : ∀ z₁ : (e : G.E) → Fin (2 ^ T₁.sup e),
        (∑ z₂ : (e : G.E) → Fin (2 ^ T₂.sup e), ∑ t : Fin 2,
          (∏ v' : V, T₁.localMap v' (fun q hq => wireTransDem1 huv huw x t q v' hq)
            (fun e _ => z₁ e)) *
          (∏ v' : V, T₂.localMap v' (fun q hq => wireTransDem2 hvw huw x t q v' hq)
            (fun e _ => z₂ e))) =
        ∑ t : Fin 2, ∑ z₂ : (e : G.E) → Fin (2 ^ T₂.sup e),
          (∏ v' : V, T₁.localMap v' (fun q hq => wireTransDem1 huv huw x t q v' hq)
            (fun e _ => z₁ e)) *
          (∏ v' : V, T₂.localMap v' (fun q hq => wireTransDem2 hvw huw x t q v' hq)
            (fun e _ => z₂ e)) := fun _ => Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul_sum]
  exact hswap

/-- Composing two wire implementations `u-v` and `v-w` gives an implementation of `u-w`. -/
noncomputable def wireImplTrans {V : Type} [Fintype V] [DecidableEq V]
    {G : SupplyGraph V} {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (I₁ : WireImpl G (Pi.single (mkWirePair huv) 1))
    (I₂ : WireImpl G (Pi.single (mkWirePair hvw) 1)) :
    WireImpl G (Pi.single (mkWirePair huw) 1) where
  k := I₁.k * I₂.k
  k_pos := Nat.mul_pos I₁.k_pos I₂.k_pos
  terms j :=
    wireImplTrans_term huv hvw huw
      (I₁.terms (finProdFinEquiv.symm j).1) (I₂.terms (finProdFinEquiv.symm j).2)
  correct x := by
    let p₁ := mkWirePair huv
    let p₂ := mkWirePair hvw
    let p₃ := mkWirePair huw
    let xu := wireTransBitU huw x
    let xw := wireTransBitW huw x
    have hsum : (∑ j : Fin (I₁.k * I₂.k),
        (wireImplTrans_term huv hvw huw
          (I₁.terms (finProdFinEquiv.symm j).1)
          (I₂.terms (finProdFinEquiv.symm j).2)).eval x) =
        ∑ t : Fin 2,
          (∑ j₁ : Fin I₁.k, (I₁.terms j₁).eval (wireTransDem1 huv huw x t)) *
          (∑ j₂ : Fin I₂.k, (I₂.terms j₂).eval (wireTransDem2 hvw huw x t)) := by
      have heq : (∑ j : Fin (I₁.k * I₂.k),
          (wireImplTrans_term huv hvw huw
            (I₁.terms (finProdFinEquiv.symm j).1)
            (I₂.terms (finProdFinEquiv.symm j).2)).eval x) =
          ∑ pJ : Fin I₁.k × Fin I₂.k,
            (wireImplTrans_term huv hvw huw (I₁.terms pJ.1) (I₂.terms pJ.2)).eval x :=
        (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => by
          simp only [Equiv.symm_apply_apply])).symm
      rw [heq]
      simp_rw [wireImplTrans_term_eval]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum]
    change (∑ j : Fin (I₁.k * I₂.k), _) = wireArray V (Pi.single p₃ 1) x
    rw [hsum]
    have hc1 : ∀ t, ∑ j₁ : Fin I₁.k, (I₁.terms j₁).eval (wireTransDem1 huv huw x t) =
        wireArray V (Pi.single p₁ 1) (wireTransDem1 huv huw x t) :=
      fun t => I₁.correct (wireTransDem1 huv huw x t)
    have hc2 : ∀ t, ∑ j₂ : Fin I₂.k, (I₂.terms j₂).eval (wireTransDem2 hvw huw x t) =
        wireArray V (Pi.single p₂ 1) (wireTransDem2 hvw huw x t) :=
      fun t => I₂.correct (wireTransDem2 hvw huw x t)
    simp_rw [hc1, hc2]
    have hwa1 : ∀ t : Fin 2, wireArray V (Pi.single p₁ 1) (wireTransDem1 huv huw x t) =
        if xu = t then 1 else 0 := by
      intro t
      unfold wireArray
      have hu1 : u ∈ p₁.1 := Sym2.mem_mk_left u v
      have hv1 : v ∈ p₁.1 := Sym2.mem_mk_right u v
      have hiff : (∀ q w₁ w₂ hw₁ hw₂,
          wireTransDem1 huv huw x t q w₁ hw₁ = wireTransDem1 huv huw x t q w₂ hw₂) ↔
          xu = t := by
        constructor
        · intro h
          have heq := h p₁ u v hu1 hv1
          have hL : (wireTransDem1 huv huw x t p₁ u hu1).val = xu.val := by
            simp [wireTransDem1, p₁, xu, huv]
          have hR : (wireTransDem1 huv huw x t p₁ v hv1).val = t.val := by
            simp [wireTransDem1, p₁]
          exact Fin.ext (hL.symm.trans ((congrArg Fin.val heq).trans hR))
        · intro hxt q w₁ w₂ hw₁ hw₂
          by_cases hqp : q = p₁
          · subst hqp
            have hval : ∀ w' (hw' : w' ∈ p₁.1),
                (wireTransDem1 huv huw x t p₁ w' hw').val = t.val := by
              intro w' hw'
              by_cases hwv : w' = v
              · subst hwv; simp [wireTransDem1, p₁]
              · simp [wireTransDem1, p₁, hwv, hxt, xu]
            exact Fin.ext ((hval w₁ hw₁).trans (hval w₂ hw₂).symm)
          · have h0 : 2 ^ (Pi.single (M := fun _ => ℕ) p₁ 1 q) = 1 := by
              rw [Pi.single_eq_of_ne hqp, pow_zero]
            have h1 : (wireTransDem1 huv huw x t q w₁ hw₁).val < 1 :=
              lt_of_lt_of_eq (wireTransDem1 huv huw x t q w₁ hw₁).isLt h0
            have h2 : (wireTransDem1 huv huw x t q w₂ hw₂).val < 1 :=
              lt_of_lt_of_eq (wireTransDem1 huv huw x t q w₂ hw₂).isLt h0
            exact Fin.ext (by omega)
      by_cases hxt : xu = t
      · rw [if_pos (hiff.mpr hxt), if_pos hxt]
      · rw [if_neg (fun h => hxt (hiff.mp h)), if_neg hxt]
    have hwa2 : ∀ t : Fin 2, wireArray V (Pi.single p₂ 1) (wireTransDem2 hvw huw x t) =
        if xw = t then 1 else 0 := by
      intro t
      unfold wireArray
      have hv2 : v ∈ p₂.1 := Sym2.mem_mk_left v w
      have hw2 : w ∈ p₂.1 := Sym2.mem_mk_right v w
      have hiff : (∀ q w₁ w₂ hw₁ hw₂,
          wireTransDem2 hvw huw x t q w₁ hw₁ = wireTransDem2 hvw huw x t q w₂ hw₂) ↔
          xw = t := by
        constructor
        · intro h
          have heq := h p₂ w v hw2 hv2
          have hL : (wireTransDem2 hvw huw x t p₂ w hw2).val = xw.val := by
            simp [wireTransDem2, p₂, xw, hvw.symm]
          have hR : (wireTransDem2 hvw huw x t p₂ v hv2).val = t.val := by
            simp [wireTransDem2, p₂]
          exact Fin.ext (hL.symm.trans ((congrArg Fin.val heq).trans hR))
        · intro hxt q w₁ w₂ hw₁ hw₂
          by_cases hqp : q = p₂
          · subst hqp
            have hval : ∀ w' (hw' : w' ∈ p₂.1),
                (wireTransDem2 hvw huw x t p₂ w' hw').val = t.val := by
              intro w' hw'
              by_cases hwv : w' = v
              · subst hwv; simp [wireTransDem2, p₂]
              · simp [wireTransDem2, p₂, hwv, hxt, xw]
            exact Fin.ext ((hval w₁ hw₁).trans (hval w₂ hw₂).symm)
          · have h0 : 2 ^ (Pi.single (M := fun _ => ℕ) p₂ 1 q) = 1 := by
              rw [Pi.single_eq_of_ne hqp, pow_zero]
            have h1 : (wireTransDem2 hvw huw x t q w₁ hw₁).val < 1 :=
              lt_of_lt_of_eq (wireTransDem2 hvw huw x t q w₁ hw₁).isLt h0
            have h2 : (wireTransDem2 hvw huw x t q w₂ hw₂).val < 1 :=
              lt_of_lt_of_eq (wireTransDem2 hvw huw x t q w₂ hw₂).isLt h0
            exact Fin.ext (by omega)
      by_cases hxt : xw = t
      · rw [if_pos (hiff.mpr hxt), if_pos hxt]
      · rw [if_neg (fun h => hxt (hiff.mp h)), if_neg hxt]
    simp_rw [hwa1, hwa2]
    unfold wireArray
    have hu3 : u ∈ p₃.1 := Sym2.mem_mk_left u w
    have hw3 : w ∈ p₃.1 := Sym2.mem_mk_right u w
    have hiff3 : (∀ q w₁ w₂ hw₁ hw₂, x q w₁ hw₁ = x q w₂ hw₂) ↔ xu = xw := by
      constructor
      · intro h
        have hxuw : (x p₃ u hu3).val = (x p₃ w hw3).val := congrArg Fin.val (h p₃ u w hu3 hw3)
        exact Fin.ext hxuw
      · intro hxw q w₁ w₂ hw₁ hw₂
        by_cases hqp : q = p₃
        · subst hqp
          have hxu_eq : (x p₃ u hu3).val = xu.val := rfl
          have hxw_eq : (x p₃ w hw3).val = xw.val := rfl
          rcases wirePair_ne_of_mem p₃ hu3 hw3 huw w₁ hw₁ with rfl | rfl <;>
            rcases wirePair_ne_of_mem p₃ hu3 hw3 huw w₂ hw₂ with rfl | rfl
          · rfl
          · exact Fin.ext (hxu_eq.trans ((congrArg Fin.val hxw).trans hxw_eq.symm))
          · exact Fin.ext (hxw_eq.trans ((congrArg Fin.val hxw.symm).trans hxu_eq.symm))
          · rfl
        · have h0 : 2 ^ (Pi.single (M := fun _ => ℕ) p₃ 1 q) = 1 := by
            rw [Pi.single_eq_of_ne hqp, pow_zero]
          have h1 : (x q w₁ hw₁).val < 1 := lt_of_lt_of_eq (x q w₁ hw₁).isLt h0
          have h2 : (x q w₂ hw₂).val < 1 := lt_of_lt_of_eq (x q w₂ hw₂).isLt h0
          exact Fin.ext (by omega)
    have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
    rw [Fin.sum_univ_two]
    by_cases hxw : xu = xw
    · rw [if_pos (hiff3.mpr hxw), hxw]
      rcases h01 xw with h | h <;> simp [h]
    · rw [if_neg (fun h => hxw (hiff3.mp h))]
      rcases h01 xu with hu0 | hu1 <;> rcases h01 xw with hw0 | hw1
      · simp [hu0, hw0] at hxw ⊢
      · simp [hu0, hw1]
      · simp [hu1, hw0]
      · simp [hu1, hw1] at hxw ⊢

/-- Any connected supply graph `G` implements a 1-bit wire on any distinct pair `p`. -/
theorem wireImplPath {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (p : WirePair V) :
    ∃ I : WireImpl G (Pi.single p 1), I.k = 1 := by
  rcases wirePair_exists_endpoints p with ⟨u, v, huv, hp⟩
  have hconn := G.connected u v
  suffices h : ∀ y : V, Relation.ReflTransGen
      (fun a b : V => ∃ e : G.E, a ∈ G.ends e ∧ b ∈ G.ends e) u y →
      ∀ (huy : u ≠ y), ∃ I : WireImpl G (Pi.single (mkWirePair huy) 1), I.k = 1 by
    obtain ⟨I, hIk⟩ := h v hconn huv
    have hp' : mkWirePair huv = p := Subtype.ext hp.symm
    subst hp'
    exact ⟨I, hIk⟩
  intro y hy
  induction hy with
  | refl =>
    intro huy; exact absurd rfl huy
  | @tail b c _ hbc ih =>
    intro huc
    rcases hbc with ⟨e, hbe, hce⟩
    by_cases hbc_eq : b = c
    · subst hbc_eq; exact ih huc
    · have he_ends : G.ends e = (mkWirePair hbc_eq).1 := by
        rcases Quot.exists_rep (G.ends e) with ⟨⟨x, y⟩, hxy⟩
        change s(x, y) = G.ends e at hxy
        rw [← hxy] at hbe hce
        simp only [Sym2.mem_iff] at hbe hce
        rcases hbe with rfl | rfl <;> rcases hce with rfl | rfl
        · exact absurd rfl hbc_eq
        · exact hxy.symm
        · exact hxy.symm.trans Sym2.eq_swap
        · exact absurd rfl hbc_eq
      by_cases hub : u = b
      · subst hub
        have hpk : mkWirePair hbc_eq = mkWirePair huc := rfl
        refine ⟨hpk ▸ wireImplSingleEdge G e (mkWirePair hbc_eq) he_ends, ?_⟩
        cases hpk; rfl
      · obtain ⟨I₁, hI1⟩ := ih hub
        let I₂ := wireImplSingleEdge G e (mkWirePair hbc_eq) he_ends
        refine ⟨wireImplTrans hub hbc_eq huc I₁ I₂, ?_⟩
        simp [wireImplTrans, I₂, wireImplSingleEdge, hI1]

/-! ### Site-Identification Pushforward (`wireImpl_pushforward`) -/

/-- Pushforward wire capacity vector along any site map `φ : U → V`: sums widths of pairs in
`U` whose image under `φ` is `p' : WirePair V`. -/
noncomputable def pushCap {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) (A : WirePair U → ℕ) (p' : WirePair V) : ℕ :=
  ∑ p : {p : WirePair U // Sym2.map φ p.1 = p'.1}, A p.1

/-- Equivalence splitting a `Finset`-free subtype sum bit-packet into coordinates. -/
noncomputable def finPowSubtypeSumEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℕ) : Fin (2 ^ (∑ a : α, w a)) ≃ ((a : α) → Fin (2 ^ w a)) :=
  finPowSumEquiv w

theorem sym2_map_isDiag_iff_const {U V : Type*} (φ : U → V) (p : WirePair U) :
    (Sym2.map φ p.1).IsDiag ↔ ∃ v : V, ∀ u ∈ p.1, φ u = v := by
  rcases wirePair_exists_endpoints p with ⟨a, b, _, hab⟩
  rw [hab, Sym2.map_mk, Sym2.mk_isDiag_iff]
  constructor
  · intro h
    refine ⟨φ a, fun u hu => ?_⟩
    simp only [Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · rfl
    · exact h.symm
  · rintro ⟨v, hv⟩
    exact (hv a (Sym2.mem_mk_left a b)).trans (hv b (Sym2.mem_mk_right a b)).symm

/-- Local demand assignment on `U` at `u` (with `φ u = v`) induced by a local demand assignment
on `V` at `v`. Collapsed pairs receive `0`. -/
noncomputable def pushLocalDemLift {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) {D : WirePair U → ℕ}
    (v : V) (xdem' : LocalDem V (pushCap φ D) v) (u : U) (huv : φ u = v) :
    LocalDem U D u :=
  fun p hu =>
    if hnd : ¬ (Sym2.map φ p.1).IsDiag then
      let p' : WirePair V := ⟨Sym2.map φ p.1, hnd⟩
      have hv' : v ∈ p'.1 := by rw [← huv]; exact Sym2.mem_map.mpr ⟨u, hu, rfl⟩
      (finPowSumEquiv (fun q : {q : WirePair U // Sym2.map φ q.1 = p'.1} => D q.1)
        (xdem' p' hv')) ⟨p, rfl⟩
    else
      ⟨0, Nat.two_pow_pos (D p)⟩

/-- Global demand lift `DemAssign V (pushCap φ D) → DemAssign U D`. -/
noncomputable def pushDemLift {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) {D : WirePair U → ℕ}
    (x' : DemAssign V (pushCap φ D)) : DemAssign U D :=
  fun p u hu => pushLocalDemLift φ (φ u) (fun p' hv' => x' p' (φ u) hv') u rfl p hu

theorem pushDemLift_wireArray {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) (D : WirePair U → ℕ)
    (x' : DemAssign V (pushCap φ D)) :
    wireArray U D (pushDemLift φ x') = wireArray V (pushCap φ D) x' := by
  unfold wireArray
  have hiff : (∀ p u₁ u₂ hu₁ hu₂,
      pushDemLift φ x' p u₁ hu₁ = pushDemLift φ x' p u₂ hu₂) ↔
      (∀ p' v₁ v₂ hv₁ hv₂, x' p' v₁ hv₁ = x' p' v₂ hv₂) := by
    constructor
    · intro h p' v₁ v₂ hv₁ hv₂
      apply (finPowSumEquiv (fun q : {q : WirePair U // Sym2.map φ q.1 = p'.1} => D q.1)).injective
      funext q
      have hv1m : v₁ ∈ Sym2.map φ q.1.1 := by rw [q.2]; exact hv₁
      have hv2m : v₂ ∈ Sym2.map φ q.1.1 := by rw [q.2]; exact hv₂
      rcases Sym2.mem_map.mp hv1m with ⟨u₁, hu₁, rfl⟩
      rcases Sym2.mem_map.mp hv2m with ⟨u₂, hu₂, rfl⟩
      have hnd : ¬ (Sym2.map φ q.1.1).IsDiag := by rw [q.2]; exact p'.2
      have hu := h q.1 u₁ u₂ hu₁ hu₂
      dsimp only [pushDemLift, pushLocalDemLift] at hu
      rw [dif_pos hnd, dif_pos hnd] at hu
      let q₀ := q.1
      have hq₀ : Sym2.map φ q₀.1 = p'.1 := q.2
      have aux : ∀ (p'' : WirePair V) (hq'' : Sym2.map φ q₀.1 = p''.1)
          (hv1'' : φ u₁ ∈ p''.1) (hv2'' : φ u₂ ∈ p''.1),
          (finPowSumEquiv (fun r : {r : WirePair U // Sym2.map φ r.1 = p''.1} => D r.1)
            (x' p'' (φ u₁) hv1'')) ⟨q₀, hq''⟩ =
          (finPowSumEquiv (fun r : {r : WirePair U // Sym2.map φ r.1 = p''.1} => D r.1)
            (x' p'' (φ u₂) hv2'')) ⟨q₀, hq''⟩ := by
        intro p'' hq'' hv1'' hv2''
        have hp'' : (⟨Sym2.map φ q₀.1, hnd⟩ : WirePair V) = p'' := Subtype.ext hq''
        cases hp''
        exact hu
      exact aux p' hq₀ hv₁ hv₂
    · intro h p u₁ u₂ hu₁ hu₂
      dsimp only [pushDemLift, pushLocalDemLift]
      by_cases hnd : ¬ (Sym2.map φ p.1).IsDiag
      · rw [dif_pos hnd, dif_pos hnd]
        have heq := h ⟨Sym2.map φ p.1, hnd⟩ (φ u₁) (φ u₂)
          (Sym2.mem_map.mpr ⟨u₁, hu₁, rfl⟩) (Sym2.mem_map.mpr ⟨u₂, hu₂, rfl⟩)
        rw [heq]
      · rw [dif_neg hnd, dif_neg hnd]
  by_cases hV : ∀ p' v₁ v₂ hv₁ hv₂, x' p' v₁ hv₁ = x' p' v₂ hv₂
  · rw [if_pos (hiff.mpr hV), if_pos hV]
  · rw [if_neg (fun h => hV (hiff.mp h)), if_neg hV]

/-- Local supply lift on `U` at `u` (with `φ u = v`) from non-collapsed `V`-supplies and
collapsed fiber `v`-supplies. -/
noncomputable def pushLocalSupLift {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) {sup : WirePair U → ℕ} (v : V)
    (zsup' : LocalDem V (pushCap φ sup) v)
    (zdiag : (e : {e : WirePair U // (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) →
      Fin (2 ^ sup e.1))
    (u : U) (huv : φ u = v) : LocalDem U sup u :=
  fun e he =>
    if hnd : ¬ (Sym2.map φ e.1).IsDiag then
      let e' : WirePair V := ⟨Sym2.map φ e.1, hnd⟩
      have hv' : v ∈ e'.1 := by rw [← huv]; exact Sym2.mem_map.mpr ⟨u, he, rfl⟩
      (finPowSumEquiv (fun q : {q : WirePair U // Sym2.map φ q.1 = e'.1} => sup q.1)
        (zsup' e' hv')) ⟨e, rfl⟩
    else
      have hdiag : (Sym2.map φ e.1).IsDiag := Classical.not_not.mp hnd
      have hall : ∀ w ∈ e.1, φ w = v := by
        intro w hw
        rcases (sym2_map_isDiag_iff_const φ e).mp hdiag with ⟨v₀, hv₀⟩
        exact (hv₀ w hw).trans ((hv₀ u he).symm.trans huv)
      zdiag ⟨e, ⟨hdiag, hall⟩⟩

/-- Fiber target for a collapsed `WirePair U`. -/
noncomputable def diagTarget {U V : Type} (φ : U → V)
    (e : {e : WirePair U // (Sym2.map φ e.1).IsDiag}) : V :=
  φ (wirePair_exists_endpoints e.1).choose

theorem diagTarget_spec {U V : Type} (φ : U → V)
    (e : {e : WirePair U // (Sym2.map φ e.1).IsDiag}) :
    ∀ u ∈ e.1.1, φ u = diagTarget φ e := by
  have hc := (wirePair_exists_endpoints e.1).choose_spec
  rcases hc with ⟨b, _, heq⟩
  rcases (sym2_map_isDiag_iff_const φ e.1).mp e.2 with ⟨v₀, hv₀⟩
  intro u hu
  have hmem : (wirePair_exists_endpoints e.1).choose ∈
      s((wirePair_exists_endpoints e.1).choose, b) := Sym2.mem_mk_left _ _
  rw [← heq] at hmem
  have h1 : φ (wirePair_exists_endpoints e.1).choose = v₀ := hv₀ _ hmem
  exact (hv₀ u hu).trans h1.symm

/-- Equivalence splitting `U`-supply assignments into off-diagonal `V`-supplies and diagonal
per-fiber `V`-supplies. -/
noncomputable def pushSupEquiv {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) (sup : WirePair U → ℕ) :
    (((e' : WirePair V) → Fin (2 ^ pushCap φ sup e')) ×
      ((v : V) → (e : {e : WirePair U // (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) →
        Fin (2 ^ sup e.1))) ≃
      ((e : WirePair U) → Fin (2 ^ sup e)) := by
  let eND1 : ((e' : WirePair V) → Fin (2 ^ pushCap φ sup e')) ≃
      ((e' : WirePair V) → (e : {e : WirePair U // Sym2.map φ e.1 = e'.1}) → Fin (2 ^ sup e.1)) :=
    Equiv.piCongrRight fun e' =>
      finPowSumEquiv (fun e : {e : WirePair U // Sym2.map φ e.1 = e'.1} => sup e.1)
  let eSigND : (Σ e' : WirePair V, {e : WirePair U // Sym2.map φ e.1 = e'.1}) ≃
      {e : WirePair U // ¬ (Sym2.map φ e.1).IsDiag} :=
    { toFun := fun ⟨e', e, he⟩ => ⟨e, by rw [he]; exact e'.2⟩
      invFun := fun ⟨e, hnd⟩ => ⟨⟨Sym2.map φ e.1, hnd⟩, ⟨e, rfl⟩⟩
      left_inv := fun ⟨e', e, he⟩ => by
        rcases e' with ⟨val, hval⟩
        simp only at he
        subst he
        rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eND2 : ((e' : WirePair V) → (e : {e : WirePair U // Sym2.map φ e.1 = e'.1}) →
      Fin (2 ^ sup e.1)) ≃
      ((e : {e : WirePair U // ¬ (Sym2.map φ e.1).IsDiag}) → Fin (2 ^ sup e.1)) :=
    (Equiv.piCurry _).symm.trans (Equiv.piCongrLeft' _ eSigND)
  let eSigD : (Σ v : V, {e : WirePair U // (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) ≃
      {e : WirePair U // (Sym2.map φ e.1).IsDiag} :=
    { toFun := fun ⟨_, e, h⟩ => ⟨e, h.1⟩
      invFun := fun e => ⟨diagTarget φ e, e.1, e.2, diagTarget_spec φ e⟩
      left_inv := fun ⟨v, e, h⟩ => by
        have hveq : diagTarget φ ⟨e, h.1⟩ = v := by
          have hc := (wirePair_exists_endpoints e).choose_spec
          rcases hc with ⟨b, _, heq⟩
          have hmem : (wirePair_exists_endpoints e).choose ∈
              s((wirePair_exists_endpoints e).choose, b) := Sym2.mem_mk_left _ _
          rw [← heq] at hmem
          exact h.2 _ hmem
        have aux : ∀ (v' : V) (hv' : v' = v)
            (h' : (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v'),
            (⟨v', ⟨e, h'⟩⟩ : Σ w : V,
              {e : WirePair U // (Sym2.map φ e.1).IsDiag ∧ ∀ w' ∈ e.1, φ w' = w}) =
            ⟨v, ⟨e, h⟩⟩ := by
          intro v' hv' h'; subst hv'; rfl
        exact aux _ hveq _
      right_inv := fun ⟨_, _⟩ => rfl }
  let eD : ((v : V) → (e : {e : WirePair U // (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) →
      Fin (2 ^ sup e.1)) ≃
      ((e : {e : WirePair U // (Sym2.map φ e.1).IsDiag}) → Fin (2 ^ sup e.1)) :=
    (Equiv.piCurry _).symm.trans (Equiv.piCongrLeft' _ eSigD)
  let eAll : (((e : {e : WirePair U // ¬ (Sym2.map φ e.1).IsDiag}) → Fin (2 ^ sup e.1)) ×
      ((e : {e : WirePair U // (Sym2.map φ e.1).IsDiag}) → Fin (2 ^ sup e.1))) ≃
      ((e : WirePair U) → Fin (2 ^ sup e)) :=
    { toFun := fun ⟨fND, fD⟩ e =>
        if hnd : ¬ (Sym2.map φ e.1).IsDiag then fND ⟨e, hnd⟩
        else fD ⟨e, Classical.not_not.mp hnd⟩
      invFun := fun f => (fun e => f e.1, fun e => f e.1)
      left_inv := fun ⟨fND, fD⟩ => by
        ext ⟨e, h⟩ <;> simp [h]
      right_inv := fun f => by
        funext e; dsimp only; split_ifs <;> rfl }
  exact (Equiv.prodCongr (eND1.trans eND2) eD).trans eAll

/-- Pushforward of a `WireTerm` along `φ : U → V`. -/
noncomputable def pushTerm {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) {D : WirePair U → ℕ}
    (T : WireTerm (completeSupplyGraph U (fun _ => 0) (fun _ => le_rfl)) D) :
    WireTerm (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) (pushCap φ D) where
  sup := pushCap φ T.sup
  localMap v xdem' zsup' :=
    ∑ zdiag : (e : {e : WirePair U // (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) →
        Fin (2 ^ T.sup e.1),
      ∏ u : {u : U // φ u = v},
        T.localMap u.1 (pushLocalDemLift φ v xdem' u.1 u.2)
          (pushLocalSupLift φ v zsup' zdiag u.1 u.2)

theorem pushSupEquiv_apply {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) (sup : WirePair U → ℕ)
    (z' : (e' : WirePair V) → Fin (2 ^ pushCap φ sup e'))
    (zdiag : (v : V) → (e : {e : WirePair U // (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) →
      Fin (2 ^ sup e.1))
    (u : U) (e : WirePair U) (he : u ∈ e.1) :
    pushLocalSupLift φ (φ u) (fun e' _ => z' e') (zdiag (φ u)) u rfl e he =
      pushSupEquiv φ sup (z', zdiag) e := by
  dsimp only [pushLocalSupLift, pushSupEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.coe_fn_mk]
  by_cases hnd : ¬ (Sym2.map φ e.1).IsDiag
  · rw [dif_pos hnd, dif_pos hnd]
    rfl
  · rw [dif_neg hnd, dif_neg hnd]
    have hdiag : (Sym2.map φ e.1).IsDiag := Classical.not_not.mp hnd
    have hall : ∀ w ∈ e.1, φ w = φ u := by
      intro w hw
      rcases (sym2_map_isDiag_iff_const φ e).mp hdiag with ⟨v₀, hv₀⟩
      exact (hv₀ w hw).trans (hv₀ u he).symm
    have hdt : diagTarget φ ⟨e, hdiag⟩ = φ u := (diagTarget_spec φ ⟨e, hdiag⟩ u he).symm
    have aux : ∀ (v' : V) (hv' : φ u = v')
        (h' : (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v'),
        zdiag (φ u) ⟨e, ⟨hdiag, hall⟩⟩ = zdiag v' ⟨e, h'⟩ := by
      intro v' hv' h'; subst hv'; rfl
    dsimp only [Equiv.piCongrLeft'_apply, Equiv.symm_trans_apply, Equiv.piCurry]
    exact aux (diagTarget φ ⟨e, hdiag⟩) hdt.symm ⟨hdiag, diagTarget_spec φ ⟨e, hdiag⟩⟩

theorem pushTerm_eval {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) {D : WirePair U → ℕ}
    (T : WireTerm (completeSupplyGraph U (fun _ => 0) (fun _ => le_rfl)) D)
    (x' : DemAssign V (pushCap φ D)) :
    (pushTerm φ T).eval x' = T.eval (pushDemLift φ x') := by
  unfold WireTerm.eval
  dsimp only [pushTerm]
  have hprodsum : ∀ z' : (e' : WirePair V) → Fin (2 ^ pushCap φ T.sup e'),
      (∏ v : V, ∑ zdiag : (e : {e : WirePair U //
          (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) → Fin (2 ^ T.sup e.1),
        ∏ u : {u : U // φ u = v},
          T.localMap u.1 (pushLocalDemLift φ v (fun p' hv' => x' p' v hv') u.1 u.2)
            (pushLocalSupLift φ v (fun e' _ => z' e') zdiag u.1 u.2)) =
      ∑ zdiagAll : (v : V) → (e : {e : WirePair U //
          (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) → Fin (2 ^ T.sup e.1),
        ∏ v : V, ∏ u : {u : U // φ u = v},
          T.localMap u.1 (pushLocalDemLift φ v (fun p' hv' => x' p' v hv') u.1 u.2)
            (pushLocalSupLift φ v (fun e' _ => z' e') (zdiagAll v) u.1 u.2) := by
    intro z'
    exact Fintype.prod_sum (fun v zdiag =>
      ∏ u : {u : U // φ u = v},
        T.localMap u.1 (pushLocalDemLift φ v (fun p' hv' => x' p' v hv') u.1 u.2)
          (pushLocalSupLift φ v (fun e' _ => z' e') zdiag u.1 u.2))
  have hsum0 : (∑ z' : (e' : WirePair V) → Fin (2 ^ pushCap φ T.sup e'),
      ∏ v : V, ∑ zdiag : (e : {e : WirePair U //
          (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) → Fin (2 ^ T.sup e.1),
        ∏ u : {u : U // φ u = v},
          T.localMap u.1 (pushLocalDemLift φ v (fun p' hv' => x' p' v hv') u.1 u.2)
            (pushLocalSupLift φ v (fun e' _ => z' e') zdiag u.1 u.2)) =
      ∑ z' : (e' : WirePair V) → Fin (2 ^ pushCap φ T.sup e'),
      ∑ zdiagAll : (v : V) → (e : {e : WirePair U //
          (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) → Fin (2 ^ T.sup e.1),
        ∏ v : V, ∏ u : {u : U // φ u = v},
          T.localMap u.1 (pushLocalDemLift φ v (fun p' hv' => x' p' v hv') u.1 u.2)
            (pushLocalSupLift φ v (fun e' _ => z' e') (zdiagAll v) u.1 u.2) :=
    Finset.sum_congr rfl fun z' _ => hprodsum z'
  change (∑ z' : (e' : WirePair V) → Fin (2 ^ pushCap φ T.sup e'),
      ∏ v : V, ∑ zdiag : (e : {e : WirePair U //
          (Sym2.map φ e.1).IsDiag ∧ ∀ w ∈ e.1, φ w = v}) → Fin (2 ^ T.sup e.1),
        ∏ u : {u : U // φ u = v},
          T.localMap u.1 (pushLocalDemLift φ v (fun p' hv' => x' p' v hv') u.1 u.2)
            (pushLocalSupLift φ v (fun e' _ => z' e') zdiag u.1 u.2)) =
      ∑ z : (e : WirePair U) → Fin (2 ^ T.sup e),
        ∏ u : U, T.localMap u (fun q hu => pushDemLift φ x' q u hu) (fun e _ => z e)
  rw [hsum0, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (pushSupEquiv φ T.sup) _ _ fun p => ?_
  have hfib : (∏ v : V, ∏ u : {u : U // φ u = v},
      T.localMap u.1 (pushLocalDemLift φ v (fun p' hv' => x' p' v hv') u.1 u.2)
        (pushLocalSupLift φ v (fun e' _ => p.1 e') (p.2 v) u.1 u.2)) =
      ∏ u : U, T.localMap u (fun q hu => pushDemLift φ x' q u hu)
        (fun e _ => pushSupEquiv φ T.sup p e) := by
    have hcongr : (∏ v : V, ∏ u : {u : U // φ u = v},
        T.localMap u.1 (pushLocalDemLift φ v (fun p' hv' => x' p' v hv') u.1 u.2)
          (pushLocalSupLift φ v (fun e' _ => p.1 e') (p.2 v) u.1 u.2)) =
        ∏ v : V, ∏ u : {u : U // φ u = v},
          T.localMap u.1 (fun q hu => pushDemLift φ x' q u.1 hu)
            (fun e _ => pushSupEquiv φ T.sup p e) := by
      refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun ⟨u, huv⟩ _ => ?_
      cases huv
      have hsup : pushLocalSupLift φ (φ u) (fun e' _ => p.1 e') (p.2 (φ u)) u rfl =
          fun e _ => pushSupEquiv φ T.sup p e := by
        funext e he
        exact pushSupEquiv_apply φ T.sup p.1 p.2 u e he
      rw [hsup]
      rfl
    rw [hcongr]
    rw [← Fintype.prod_sigma']
    exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv φ) _ _ fun _ => rfl
  exact hfib

/-- Site-identification pushforward of complete wire implementations (`geometry.md §§1–2`). -/
theorem wireImpl_pushforward {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) {D : WirePair U → ℕ}
    {k : ℕ} {S : Fin k → WirePair U → ℕ}
    (himpl : IsCompleteWireImpl U D S) :
    IsCompleteWireImpl V (pushCap φ D) (fun j => pushCap φ (S j)) := by
  rcases himpl with ⟨I, hI, hsup⟩
  refine ⟨⟨I.k, I.k_pos, fun j => pushTerm φ (I.terms j), fun x' => ?_⟩, hI, fun j => ?_⟩
  · simp_rw [pushTerm_eval]
    rw [I.correct (pushDemLift φ x'), pushDemLift_wireArray]
  · dsimp only [pushTerm]; rw [hsup j]

/-- Pullback of an admissible wire cost along any map `φ : U → V` preserves admissibility. -/
theorem isAdmissibleWireCost_pullback {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U → V) {d : V → V → ℝ}
    (hsymm : ∀ v₁ v₂, d v₁ v₂ = d v₂ v₁) (hdiag : ∀ v, d v v = 0)
    (hadm : IsAdmissibleWireCost V (pairDist d hsymm)) :
    IsAdmissibleWireCost U (pairDist (fun u₁ u₂ => d (φ u₁) (φ u₂))
      (fun u₁ u₂ => hsymm (φ u₁) (φ u₂))) := by
  constructor
  · intro p
    rcases wirePair_exists_endpoints p with ⟨u₁, u₂, huv, hp⟩
    have hp' : p = mkWirePair huv := Subtype.ext hp
    rw [hp', pairDist_mkWirePair]
    by_cases hφ : φ u₁ = φ u₂
    · rw [hφ, hdiag]
    · have := hadm.1 (mkWirePair hφ)
      simpa [pairDist_mkWirePair] using this
  · intro D k S himpl
    have hpush := wireImpl_pushforward φ himpl
    have hdot : ∀ A : WirePair U → ℕ,
        (∑ p : WirePair U,
          pairDist (fun u₁ u₂ => d (φ u₁) (φ u₂)) (fun u₁ u₂ => hsymm (φ u₁) (φ u₂)) p *
            (A p : ℝ)) =
        ∑ p' : WirePair V, pairDist d hsymm p' * (pushCap φ A p' : ℝ) := by
      intro A
      have hsplit : ∀ p : WirePair U,
          pairDist (fun u₁ u₂ => d (φ u₁) (φ u₂)) (fun u₁ u₂ => hsymm (φ u₁) (φ u₂)) p *
            (A p : ℝ) =
          if hnd : ¬ (Sym2.map φ p.1).IsDiag then
            pairDist d hsymm ⟨Sym2.map φ p.1, hnd⟩ * (A p : ℝ)
          else 0 := by
        intro p
        rcases wirePair_exists_endpoints p with ⟨u₁, u₂, huv, hp⟩
        have hp' : p = mkWirePair huv := Subtype.ext hp
        rw [hp', pairDist_mkWirePair]
        by_cases hnd : ¬ (Sym2.map φ (mkWirePair huv).1).IsDiag
        · rw [dif_pos hnd]
          have hφ : φ u₁ ≠ φ u₂ := by
            intro h
            apply hnd
            change (Sym2.map φ s(u₁, u₂)).IsDiag
            rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
            exact h
          have hpeq : (⟨Sym2.map φ (mkWirePair huv).1, hnd⟩ : WirePair V) = mkWirePair hφ := by
            apply Subtype.ext
            change Sym2.map φ s(u₁, u₂) = s(φ u₁, φ u₂)
            exact Sym2.map_mk φ u₁ u₂
          rw [hpeq, pairDist_mkWirePair]
        · rw [dif_neg hnd]
          have hφ : φ u₁ = φ u₂ := by
            have hdiag' : (Sym2.map φ (mkWirePair huv).1).IsDiag := Classical.not_not.mp hnd
            change (Sym2.map φ s(u₁, u₂)).IsDiag at hdiag'
            rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag'
            exact hdiag'
          rw [hφ, hdiag, zero_mul]
      simp_rw [hsplit]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : WirePair U => ¬ (Sym2.map φ p.1).IsDiag)]
      have hzero : (∑ p ∈ Finset.univ.filter (fun p : WirePair U =>
          ¬ ¬ (Sym2.map φ p.1).IsDiag),
          if hnd : ¬ (Sym2.map φ p.1).IsDiag then
            pairDist d hsymm ⟨Sym2.map φ p.1, hnd⟩ * (A p : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
        exact dif_neg (not_not.mpr hp)
      rw [hzero, add_zero]
      have hnd_eq : (∑ p ∈ Finset.univ.filter (fun p : WirePair U =>
          ¬ (Sym2.map φ p.1).IsDiag),
          if hnd : ¬ (Sym2.map φ p.1).IsDiag then
            pairDist d hsymm ⟨Sym2.map φ p.1, hnd⟩ * (A p : ℝ) else 0) =
          ∑ p : {p : WirePair U // ¬ (Sym2.map φ p.1).IsDiag},
            pairDist d hsymm ⟨Sym2.map φ p.1.1, p.2⟩ * (A p.1 : ℝ) := by
        rw [Finset.sum_subtype (Finset.univ.filter (fun p : WirePair U =>
          ¬ (Sym2.map φ p.1).IsDiag))
          (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
        refine Finset.sum_congr rfl fun p _ => dif_pos p.2
      rw [hnd_eq]
      let eSigND : (Σ p' : WirePair V, {p : WirePair U // Sym2.map φ p.1 = p'.1}) ≃
          {p : WirePair U // ¬ (Sym2.map φ p.1).IsDiag} :=
        { toFun := fun ⟨p', p, hp⟩ => ⟨p, by rw [hp]; exact p'.2⟩
          invFun := fun ⟨p, hnd⟩ => ⟨⟨Sym2.map φ p.1, hnd⟩, ⟨p, rfl⟩⟩
          left_inv := fun ⟨p', p, hp⟩ => by cases p'; simp only at hp; subst hp; rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Fintype.sum_equiv eSigND _ _ (fun _ => rfl)]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p' _ => ?_
      dsimp only [pushCap]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [eSigND, Equiv.coe_fn_mk]
      have hpeq : (⟨Sym2.map φ p.1.1, by rw [p.2]; exact p'.2⟩ : WirePair V) = p' :=
        Subtype.ext p.2
      rw [hpeq]
    rw [hdot D]
    simp_rw [hdot]
    exact hadm.2 (pushCap φ D) (fun j => pushCap φ (S j)) hpush

/-! ### Link to `Superlinear.AdmissibleWireMetric` and Triangle Inequality -/

/-- Canonical orientation bijection `{ (u, v) // idx u < idx v } ≃ WirePair V`. -/
noncomputable def wirePairOrderedEquiv {V : Type} [Fintype V] [DecidableEq V]
    (idx : V ≃ Fin (Fintype.card V)) :
    {uv : V × V // idx uv.1 < idx uv.2} ≃ WirePair V where
  toFun := fun ⟨⟨u, v⟩, hlt⟩ =>
    mkWirePair (u := u) (v := v) (fun h => by subst h; exact lt_irrefl _ hlt)
  invFun p :=
    let u := (wirePair_exists_endpoints p).choose
    let v := (wirePair_exists_endpoints p).choose_spec.choose
    if h : idx u < idx v then ⟨(u, v), h⟩
    else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt h) (by
      intro heq
      have hne := (wirePair_exists_endpoints p).choose_spec.choose_spec.1
      exact hne (idx.injective heq.symm))⟩
  left_inv := by
    rintro ⟨⟨u₁, v₁⟩, h₁⟩
    apply Subtype.ext
    dsimp only
    let p : WirePair V :=
      mkWirePair (u := u₁) (v := v₁) (fun h => by subst h; exact lt_irrefl _ h₁)
    have hsp := (wirePair_exists_endpoints p).choose_spec.choose_spec.2
    have hp : s((wirePair_exists_endpoints p).choose,
        (wirePair_exists_endpoints p).choose_spec.choose) = s(u₁, v₁) := hsp.symm
    rw [Sym2.eq_iff] at hp
    split_ifs with hlt
    · rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exfalso
        have h1' : idx (wirePair_exists_endpoints p).choose = idx v₁ := congrArg idx ha
        have h2' : idx (wirePair_exists_endpoints p).choose_spec.choose = idx u₁ := congrArg idx hb
        rw [h1', h2'] at hlt
        exact absurd (lt_trans h₁ hlt) (lt_irrefl _)
    · rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exfalso
        have h1' : idx (wirePair_exists_endpoints p).choose = idx u₁ := congrArg idx ha
        have h2' : idx (wirePair_exists_endpoints p).choose_spec.choose = idx v₁ := congrArg idx hb
        apply hlt
        rw [h1', h2']
        exact h₁
      · exact Prod.ext hb ha
  right_inv := by
    intro p
    apply Subtype.ext
    dsimp only
    have hsp := (wirePair_exists_endpoints p).choose_spec.choose_spec.2
    split_ifs with hlt
    · exact hsp.symm
    · exact Sym2.eq_swap.trans hsp.symm

/-- Oriented ordered-pair capacity matrix representing `A : WirePair V → ℕ`. -/
noncomputable def orientCap {V : Type} [Fintype V] [DecidableEq V]
    (idx : V ≃ Fin (Fintype.card V)) (A : WirePair V → ℕ) (u v : V) : ℕ :=
  if h : idx u < idx v then
    A (wirePairOrderedEquiv idx ⟨(u, v), h⟩)
  else 0

theorem wireDot_orientCap {V : Type} [Fintype V] [DecidableEq V]
    (idx : V ≃ Fin (Fintype.card V)) (d : V → V → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (A : WirePair V → ℕ) :
    Superlinear.wireDot d (orientCap idx A) =
      ∑ p : WirePair V, pairDist d hsymm p * (A p : ℝ) := by
  classical
  unfold Superlinear.wireDot orientCap
  have hsum : (∑ u : V, ∑ v : V, d u v * ((if h : idx u < idx v then
        A (wirePairOrderedEquiv idx ⟨(u, v), h⟩) else 0 : ℕ) : ℝ)) =
      ∑ uv : V × V, if h : idx uv.1 < idx uv.2 then
        d uv.1 uv.2 * (A (wirePairOrderedEquiv idx ⟨uv, h⟩) : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hsum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun uv : V × V => idx uv.1 < idx uv.2)]
  have hzero : (∑ uv ∈ Finset.univ.filter (fun uv : V × V => ¬ idx uv.1 < idx uv.2),
      if h : idx uv.1 < idx uv.2 then
        d uv.1 uv.2 * (A (wirePairOrderedEquiv idx ⟨uv, h⟩) : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun uv huv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
    exact dif_neg huv
  rw [hzero, add_zero]
  have hmem : ∀ uv : V × V,
      uv ∈ Finset.univ.filter (fun uv : V × V => idx uv.1 < idx uv.2) ↔ idx uv.1 < idx uv.2 :=
    fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hsub : (∑ uv ∈ Finset.univ.filter (fun uv : V × V => idx uv.1 < idx uv.2),
      if h : idx uv.1 < idx uv.2 then
        d uv.1 uv.2 * (A (wirePairOrderedEquiv idx ⟨uv, h⟩) : ℝ) else 0) =
      ∑ uv : {uv : V × V // idx uv.1 < idx uv.2},
        if h : idx uv.1.1 < idx uv.1.2 then
          d uv.1.1 uv.1.2 * (A (wirePairOrderedEquiv idx ⟨uv.1, h⟩) : ℝ) else 0 :=
    Finset.sum_subtype (Finset.univ.filter (fun uv : V × V => idx uv.1 < idx uv.2))
      hmem (fun uv => if h : idx uv.1 < idx uv.2 then
        d uv.1 uv.2 * (A (wirePairOrderedEquiv idx ⟨uv, h⟩) : ℝ) else 0)
  rw [hsub]
  have hpos : (∑ uv : {uv : V × V // idx uv.1 < idx uv.2},
      if h : idx uv.1.1 < idx uv.1.2 then
        d uv.1.1 uv.1.2 * (A (wirePairOrderedEquiv idx ⟨uv.1, h⟩) : ℝ) else 0) =
      ∑ uv : {uv : V × V // idx uv.1 < idx uv.2},
        pairDist d hsymm (wirePairOrderedEquiv idx uv) *
          (A (wirePairOrderedEquiv idx uv) : ℝ) := by
    refine Finset.sum_congr rfl fun uv _ => ?_
    rcases uv with ⟨⟨u, v⟩, huv⟩
    dsimp only
    rw [dif_pos huv]
    rfl
  rw [hpos]
  exact Fintype.sum_equiv (wirePairOrderedEquiv idx) _ _ (fun _ => rfl)

/-- Extract `LocalDem V A y` from site-`y` legs of `Superlinear.wireArray (orientCap idx A)`. -/
noncomputable def localDemFromOrdered {V : Type} [Fintype V] [DecidableEq V]
    (idx : V ≃ Fin (Fintype.card V)) (A : WirePair V → ℕ) (y : V)
    (bLoc : (j : {j : Fin (Superlinear.wireArray (orientCap idx A)).numLegs //
        (Superlinear.wireArray (orientCap idx A)).loc j = y}) →
      Fin ((Superlinear.wireArray (orientCap idx A)).dim j.1)) : LocalDem V A y :=
  fun p hy =>
    let uv := (wirePairOrderedEquiv idx).symm p
    let e := (Fintype.equivFin (V × V × Bool)).symm
    let b : Bool := if y = uv.1.1 then false else true
    let j : Fin (Superlinear.wireArray (orientCap idx A)).numLegs := e.symm (uv.1.1, uv.1.2, b)
    have hj_loc : (Superlinear.wireArray (orientCap idx A)).loc j = y := by
      dsimp only [Superlinear.wireArray, j]
      rw [Equiv.apply_symm_apply]
      by_cases hy1 : y = uv.1.1
      · simp [b, hy1]
      · have hp_eq : s(uv.1.1, uv.1.2) = p.1 := by
          have := (wirePairOrderedEquiv idx).apply_symm_apply p
          exact congrArg Subtype.val this
        have hy_uv : y ∈ s(uv.1.1, uv.1.2) := by rw [hp_eq]; exact hy
        simp only [Sym2.mem_iff] at hy_uv
        rcases hy_uv with rfl | rfl
        · exact absurd rfl hy1
        · simp [b, hy1]
    have hj_dim : (Superlinear.wireArray (orientCap idx A)).dim j = 2 ^ A p := by
      dsimp only [Superlinear.wireArray, j]
      rw [Equiv.apply_symm_apply]
      dsimp only [orientCap]
      rw [dif_pos uv.2]
      have hpeq : wirePairOrderedEquiv idx ⟨(uv.1.1, uv.1.2), uv.2⟩ = p :=
        (wirePairOrderedEquiv idx).apply_symm_apply p
      rw [hpeq]
    ⟨(bLoc ⟨j, hj_loc⟩).val, lt_of_lt_of_eq (bLoc ⟨j, hj_loc⟩).isLt hj_dim⟩

/-- Global demand extraction from `Superlinear.wireArray (orientCap idx A)`. -/
noncomputable def demFromOrdered {V : Type} [Fintype V] [DecidableEq V]
    (idx : V ≃ Fin (Fintype.card V)) (A : WirePair V → ℕ)
    (b : (j : Fin (Superlinear.wireArray (orientCap idx A)).numLegs) →
      Fin ((Superlinear.wireArray (orientCap idx A)).dim j)) : DemAssign V A :=
  fun p y hy => localDemFromOrdered idx A y (fun j => b j.1) p hy

theorem wireArray_orientCap_eq {V : Type} [Fintype V] [DecidableEq V]
    (idx : V ≃ Fin (Fintype.card V)) (D : WirePair V → ℕ)
    (b : (j : Fin (Superlinear.wireArray (orientCap idx D)).numLegs) →
      Fin ((Superlinear.wireArray (orientCap idx D)).dim j)) :
    (Superlinear.wireArray (orientCap idx D)).entry b = wireArray V D (demFromOrdered idx D b) := by
  let e := (Fintype.equivFin (V × V × Bool)).symm
  dsimp only [Superlinear.wireArray, wireArray]
  have hiff : (∀ u v : V,
      (b (e.symm (u, v, false))).val = (b (e.symm (u, v, true))).val) ↔
      (∀ p u v hu hv, demFromOrdered idx D b p u hu = demFromOrdered idx D b p v hv) := by
    constructor
    · intro h p u v hu hv
      apply Fin.ext
      let uv := (wirePairOrderedEquiv idx).symm p
      have hp_eq : s(uv.1.1, uv.1.2) = p.1 :=
        congrArg Subtype.val ((wirePairOrderedEquiv idx).apply_symm_apply p)
      have huv_ne : uv.1.1 ≠ uv.1.2 := fun heq => by
        have := uv.2; rw [heq] at this; exact lt_irrefl _ this
      have hside : ∀ w (hw : w ∈ p.1),
          (demFromOrdered idx D b p w hw).val =
            (b (e.symm (uv.1.1, uv.1.2, false))).val := by
        intro w hw
        dsimp only [demFromOrdered, localDemFromOrdered, Fin.val_mk]
        have hw' : w ∈ s(uv.1.1, uv.1.2) := by rw [hp_eq]; exact hw
        rcases Sym2.mem_iff.mp hw' with rfl | rfl
        · rw [if_pos rfl]
        · rw [if_neg (Ne.symm huv_ne)]
          exact (h uv.1.1 uv.1.2).symm
      rw [hside u hu, hside v hv]
    · intro h u v
      by_cases huv : idx u < idx v
      · let p := wirePairOrderedEquiv idx ⟨(u, v), huv⟩
        have hu : u ∈ p.1 := Sym2.mem_mk_left u v
        have hv : v ∈ p.1 := Sym2.mem_mk_right u v
        have heq := congrArg Fin.val (h p u v hu hv)
        dsimp only [demFromOrdered, localDemFromOrdered, Fin.val_mk] at heq
        have huv_eq : (wirePairOrderedEquiv idx).symm p = ⟨(u, v), huv⟩ :=
          (wirePairOrderedEquiv idx).symm_apply_apply _
        have huv_ne : u ≠ v := fun he => by rw [he] at huv; exact lt_irrefl _ huv
        rw [huv_eq, if_pos rfl, if_neg (Ne.symm huv_ne)] at heq
        exact heq
      · have h0 : (Superlinear.wireArray (orientCap idx D)).dim (e.symm (u, v, false)) = 1 := by
          dsimp only [Superlinear.wireArray]
          rw [Equiv.apply_symm_apply]
          dsimp only [orientCap]
          rw [dif_neg huv, pow_zero]
        have h1 : (Superlinear.wireArray (orientCap idx D)).dim (e.symm (u, v, true)) = 1 := by
          dsimp only [Superlinear.wireArray]
          rw [Equiv.apply_symm_apply]
          dsimp only [orientCap]
          rw [dif_neg huv, pow_zero]
        have ha : (b (e.symm (u, v, false))).val < 1 :=
          lt_of_lt_of_eq (b (e.symm (u, v, false))).isLt h0
        have hb : (b (e.symm (u, v, true))).val < 1 :=
          lt_of_lt_of_eq (b (e.symm (u, v, true))).isLt h1
        omega
  by_cases hL : ∀ u v : V,
      (b (e.symm (u, v, false))).val = (b (e.symm (u, v, true))).val
  · rw [if_pos hL, if_pos (hiff.mp hL)]
  · rw [if_neg hL, if_neg (fun h => hL (hiff.mpr h))]

/-- Any `IsCompleteWireImpl` on unordered `WirePair V` induces `Superlinear.IsWireImpl` on
`orientCap`. -/
theorem isCompleteWireImpl_to_isWireImpl {V : Type} [Fintype V] [DecidableEq V]
    (idx : V ≃ Fin (Fintype.card V)) {D : WirePair V → ℕ} {k : ℕ} {S : Fin k → WirePair V → ℕ}
    (himpl : IsCompleteWireImpl V D S) :
    Superlinear.IsWireImpl (orientCap idx D) (fun j => orientCap idx (S j)) := by
  classical
  rcases himpl with ⟨I, hI, hsup⟩
  refine ⟨by rw [← hI]; exact I.k_pos,
    fun j b => (I.terms (Fin.cast hI.symm j)).eval (demFromOrdered idx D b), ?_, ?_⟩
  · intro j
    let T_S := Superlinear.wireArray (orientCap idx (S j))
    let T_D := Superlinear.wireArray (orientCap idx D)
    refine ⟨Finset.univ, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _, ?_⟩
    let M : (y : V) →
        (((i : {i : Fin T_D.numLegs // T_D.loc i = y}) → Fin (T_D.dim i.1)) →
         ((l : {l : Fin T_S.numLegs // T_S.loc l = y}) → Fin (T_S.dim l.1)) → ZMod 2) :=
      fun y bLoc aLoc =>
        (I.terms (Fin.cast hI.symm j)).localMap y (localDemFromOrdered idx D y bLoc)
          (fun p hy =>
            ⟨(localDemFromOrdered idx (S j) y aLoc p hy).val,
              lt_of_lt_of_eq (localDemFromOrdered idx (S j) y aLoc p hy).isLt
                (by rw [hsup j])⟩)
    refine ⟨M, fun b => ?_⟩
    let e := (Fintype.equivFin (V × V × Bool)).symm
    let Valid : ((l : Fin T_S.numLegs) → Fin (T_S.dim l)) → Prop :=
      fun a => ∀ u v : V, (a (e.symm (u, v, false))).val = (a (e.symm (u, v, true))).val
    have hsplit : (∑ a : (l : Fin T_S.numLegs) → Fin (T_S.dim l),
        T_S.entry a * ∏ y ∈ Finset.univ, M y (fun i => b i.1) (fun l => a l.1)) =
        ∑ a : {a : (l : Fin T_S.numLegs) → Fin (T_S.dim l) // Valid a},
          ∏ y : V, M y (fun i => b i.1) (fun l => a.1 l.1) := by
      have hterm : ∀ a : (l : Fin T_S.numLegs) → Fin (T_S.dim l),
          T_S.entry a * ∏ y ∈ Finset.univ, M y (fun i => b i.1) (fun l => a l.1) =
          if Valid a then ∏ y : V, M y (fun i => b i.1) (fun l => a l.1) else 0 := by
        intro a
        dsimp only [T_S, Superlinear.wireArray]
        by_cases ha : Valid a
        · rw [if_pos ha, if_pos ha, one_mul]
        · rw [if_neg ha, if_neg ha, zero_mul]
      simp_rw [hterm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Valid]
      have hz : (∑ a ∈ Finset.univ.filter (fun a => ¬ Valid a),
          if Valid a then ∏ y : V, M y (fun i => b i.1) (fun l => a l.1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact dif_neg ha
      have hmemV : ∀ a : (l : Fin T_S.numLegs) → Fin (T_S.dim l),
          a ∈ Finset.univ.filter Valid ↔ Valid a :=
        fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
      have hsubV : (∑ a ∈ Finset.univ.filter Valid,
          if Valid a then ∏ y : V, M y (fun i => b i.1) (fun l => a l.1) else 0) =
          ∑ a : {a : (l : Fin T_S.numLegs) → Fin (T_S.dim l) // Valid a},
            if Valid a.1 then ∏ y : V, M y (fun i => b i.1) (fun l => a.1 l.1) else 0 :=
        Finset.sum_subtype (Finset.univ.filter Valid) hmemV
          (fun a => if Valid a then ∏ y : V, M y (fun i => b i.1) (fun l => a l.1) else 0)
      rw [hz, add_zero, hsubV]
      refine Finset.sum_congr rfl fun a _ => dif_pos a.2
    rw [hsplit]
    let eZ : {a : (l : Fin T_S.numLegs) → Fin (T_S.dim l) // Valid a} ≃
        ((p : WirePair V) → Fin (2 ^ (I.terms (Fin.cast hI.symm j)).sup p)) :=
      { toFun := fun a p =>
          let uv := (wirePairOrderedEquiv idx).symm p
          have hdim : T_S.dim (e.symm (uv.1.1, uv.1.2, false)) =
              2 ^ (I.terms (Fin.cast hI.symm j)).sup p := by
            dsimp only [T_S, Superlinear.wireArray]
            rw [Equiv.apply_symm_apply]
            dsimp only [orientCap]
            rw [dif_pos uv.2, (wirePairOrderedEquiv idx).apply_symm_apply p, hsup j]
          ⟨(a.1 (e.symm (uv.1.1, uv.1.2, false))).val,
            lt_of_lt_of_eq (a.1 (e.symm (uv.1.1, uv.1.2, false))).isLt hdim⟩
        invFun := fun z =>
          ⟨fun l =>
            if huv : idx (e l).1 < idx (e l).2.1 then
              let p := wirePairOrderedEquiv idx ⟨((e l).1, (e l).2.1), huv⟩
              have hdim : 2 ^ (I.terms (Fin.cast hI.symm j)).sup p = T_S.dim l := by
                dsimp only [T_S, Superlinear.wireArray, orientCap]
                rw [dif_pos huv, hsup j]
              ⟨(z p).val, lt_of_lt_of_eq (z p).isLt hdim⟩
            else
              ⟨0, by
                dsimp only [T_S, Superlinear.wireArray, orientCap]
                rw [dif_neg huv, pow_zero]; omega⟩,
          fun u v => by
            dsimp only
            have hf : e (e.symm (u, v, false)) = (u, v, false) := Equiv.apply_symm_apply _ _
            have ht : e (e.symm (u, v, true)) = (u, v, true) := Equiv.apply_symm_apply _ _
            have hf1 : (e (e.symm (u, v, false))).1 = u := congrArg Prod.fst hf
            have hf2 : (e (e.symm (u, v, false))).2.1 = v := congrArg (fun x => x.2.1) hf
            have ht1 : (e (e.symm (u, v, true))).1 = u := congrArg Prod.fst ht
            have ht2 : (e (e.symm (u, v, true))).2.1 = v := congrArg (fun x => x.2.1) ht
            by_cases huv : idx u < idx v
            · have h1 : idx (e (e.symm (u, v, false))).1 <
                  idx (e (e.symm (u, v, false))).2.1 := by rw [hf1, hf2]; exact huv
              have h2 : idx (e (e.symm (u, v, true))).1 <
                  idx (e (e.symm (u, v, true))).2.1 := by rw [ht1, ht2]; exact huv
              rw [dif_pos h1, dif_pos h2]
              dsimp only [Fin.val_mk]
              have hp_eq : (⟨((e (e.symm (u, v, false))).1,
                    (e (e.symm (u, v, false))).2.1), h1⟩ :
                    {uv : V × V // idx uv.1 < idx uv.2}) =
                  ⟨((e (e.symm (u, v, true))).1, (e (e.symm (u, v, true))).2.1), h2⟩ :=
                Subtype.ext (Prod.ext (hf1.trans ht1.symm) (hf2.trans ht2.symm))
              rw [hp_eq]
            · have h1 : ¬ idx (e (e.symm (u, v, false))).1 <
                  idx (e (e.symm (u, v, false))).2.1 := by rw [hf1, hf2]; exact huv
              have h2 : ¬ idx (e (e.symm (u, v, true))).1 <
                  idx (e (e.symm (u, v, true))).2.1 := by rw [ht1, ht2]; exact huv
              rw [dif_neg h1, dif_neg h2]⟩
        left_inv := fun a => by
          apply Subtype.ext
          funext l
          apply Fin.ext
          have he : e (e.symm (e l)) = e l := Equiv.apply_symm_apply _ _
          by_cases huv : idx (e l).1 < idx (e l).2.1
          · dsimp only [Fin.val_mk, completeSupplyGraph]
            rw [dif_pos huv]
            dsimp only [Fin.val_mk]
            have hsym : (wirePairOrderedEquiv idx).symm
                (wirePairOrderedEquiv idx ⟨((e l).1, (e l).2.1), huv⟩) =
                ⟨((e l).1, (e l).2.1), huv⟩ :=
              (wirePairOrderedEquiv idx).symm_apply_apply _
            cases hb : (e l).2.2
            · have hl : e.symm ((e l).1, (e l).2.1, false) = l :=
                (Equiv.symm_apply_eq e).mpr (Prod.ext rfl (Prod.ext rfl hb.symm))
              rw [hsym]
              dsimp only
              rw [hl]
            · have hval := a.2 (e l).1 (e l).2.1
              have hl : e.symm ((e l).1, (e l).2.1, true) = l :=
                (Equiv.symm_apply_eq e).mpr (Prod.ext rfl (Prod.ext rfl hb.symm))
              rw [hl] at hval
              rw [hsym]
              dsimp only
              exact hval
          · dsimp only [Fin.val_mk, completeSupplyGraph]
            rw [dif_neg huv]
            have hdim : T_S.dim l = 1 := by
              dsimp only [T_S, Superlinear.wireArray, orientCap]
              rw [dif_neg huv, pow_zero]
            have hlt : (a.1 l).val < 1 := lt_of_lt_of_eq (a.1 l).isLt hdim
            omega
        right_inv := fun z => by
          funext p
          apply Fin.ext
          let uv := (wirePairOrderedEquiv idx).symm p
          have hf : e (e.symm (uv.1.1, uv.1.2, false)) = (uv.1.1, uv.1.2, false) :=
            Equiv.apply_symm_apply _ _
          have h1 : (e (e.symm (uv.1.1, uv.1.2, false))).1 = uv.1.1 := congrArg Prod.fst hf
          have h2 : (e (e.symm (uv.1.1, uv.1.2, false))).2.1 = uv.1.2 :=
            congrArg (fun x => x.2.1) hf
          have hlt : idx (e (e.symm (uv.1.1, uv.1.2, false))).1 <
              idx (e (e.symm (uv.1.1, uv.1.2, false))).2.1 := by
            rw [h1, h2]; exact uv.2
          dsimp only
          rw [dif_pos hlt]
          dsimp only [Fin.val_mk]
          have huv_eq : (⟨((e (e.symm (uv.1.1, uv.1.2, false))).1,
                (e (e.symm (uv.1.1, uv.1.2, false))).2.1), hlt⟩ :
                {uv : V × V // idx uv.1 < idx uv.2}) = uv :=
            Subtype.ext (Prod.ext h1 h2)
          rw [huv_eq, (wirePairOrderedEquiv idx).apply_symm_apply p] }
    unfold WireTerm.eval
    dsimp only
    refine Fintype.sum_equiv eZ.symm
      (fun z => ∏ v : V, (I.terms (Fin.cast hI.symm j)).localMap v
        (fun p hv => demFromOrdered idx D b p v hv) (fun e _ => z e))
      (fun a => ∏ y : V, M y (fun i => b i.1) (fun l => a.1 l.1))
      fun z => ?_
    refine Finset.prod_congr rfl fun y _ => ?_
    dsimp only [M]
    refine congrArg ((I.terms (Fin.cast hI.symm j)).localMap y
      (localDemFromOrdered idx D y (fun i => b i.1))) ?_
    funext p hy
    apply Fin.ext
    dsimp only [localDemFromOrdered, Fin.val_mk]
    let uv := (wirePairOrderedEquiv idx).symm p
    have hf : e (e.symm (uv.1.1, uv.1.2, if y = uv.1.1 then false else true)) =
        (uv.1.1, uv.1.2, if y = uv.1.1 then false else true) := Equiv.apply_symm_apply _ _
    have hu_eq : (e (e.symm (uv.1.1, uv.1.2,
        if y = uv.1.1 then false else true))).1 = uv.1.1 := congrArg Prod.fst hf
    have hv_eq : (e (e.symm (uv.1.1, uv.1.2,
        if y = uv.1.1 then false else true))).2.1 = uv.1.2 := congrArg (fun x => x.2.1) hf
    have hlt : idx (e (e.symm (uv.1.1, uv.1.2, if y = uv.1.1 then false else true))).1 <
        idx (e (e.symm (uv.1.1, uv.1.2, if y = uv.1.1 then false else true))).2.1 := by
      rw [hu_eq, hv_eq]; exact uv.2
    dsimp only [eZ, Equiv.coe_fn_symm_mk]
    rw [dif_pos hlt]
    dsimp only [Fin.val_mk]
    have huv_eq : (⟨((e (e.symm (uv.1.1, uv.1.2, if y = uv.1.1 then false else true))).1,
          (e (e.symm (uv.1.1, uv.1.2, if y = uv.1.1 then false else true))).2.1), hlt⟩ :
          {uv : V × V // idx uv.1 < idx uv.2}) = uv :=
      Subtype.ext (Prod.ext hu_eq hv_eq)
    rw [huv_eq, (wirePairOrderedEquiv idx).apply_symm_apply p]
  · intro b
    rw [wireArray_orientCap_eq idx D b, ← I.correct (demFromOrdered idx D b)]
    exact Fintype.sum_equiv (finCongr hI)
      (fun j : Fin I.k => (I.terms j).eval (demFromOrdered idx D b))
      (fun j : Fin k => (I.terms (Fin.cast hI.symm j)).eval (demFromOrdered idx D b))
      fun j => congrArg (fun x => (I.terms x).eval (demFromOrdered idx D b))
        (Fin.ext rfl)

/-- Every `Superlinear.AdmissibleWireMetric V` induces `IsAdmissibleMetric M` (`geometry.md §1`
eq. (1)) on `WirePair V`. -/
theorem admissibleWireMetric_to_isAdmissibleWireCost {V : Type} [Fintype V] [DecidableEq V]
    (M : Superlinear.AdmissibleWireMetric V) :
    IsAdmissibleMetric M := by
  refine ⟨fun p => ?_, fun D k S himpl => ?_⟩
  · rcases wirePair_exists_endpoints p with ⟨u, v, huv, hp⟩
    have hp' : p = mkWirePair huv := Subtype.ext hp
    rw [hp', pairDist_mkWirePair]
    exact M.nonneg u v
  · let idx := Fintype.equivFin V
    have hwire := isCompleteWireImpl_to_isWireImpl idx himpl
    have hadm := M.wire_admissible (orientCap idx D) k (fun j => orientCap idx (S j)) hwire
    rw [wireDot_orientCap idx M.distMat M.symm D] at hadm
    simp_rw [wireDot_orientCap idx M.distMat M.symm] at hadm
    exact hadm

/-- Symmetrized pair capacity matrix on `WirePair V` from ordered capacities `V → V → ℕ`. -/
noncomputable def symmCap {V : Type} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) (p : WirePair V) : ℕ :=
  ∑ uv : {uv : V × V // s(uv.1, uv.2) = p.1}, W uv.1.1 uv.1.2

theorem wireDot_symmCap {V : Type} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hsymm : ∀ u v, d u v = d v u) (hdiag : ∀ v, d v v = 0)
    (W : V → V → ℕ) :
    Superlinear.wireDot d W = ∑ p : WirePair V, pairDist d hsymm p * (symmCap W p : ℝ) := by
  classical
  unfold Superlinear.wireDot
  rw [← Fintype.sum_prod_type (f := fun uv : V × V => d uv.1 uv.2 * (W uv.1 uv.2 : ℝ))]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun uv : V × V => uv.1 ≠ uv.2)]
  have hzero : (∑ uv ∈ Finset.univ.filter (fun uv : V × V => ¬ uv.1 ≠ uv.2),
      d uv.1 uv.2 * (W uv.1 uv.2 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun uv huv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at huv
    rw [huv, hdiag, zero_mul]
  rw [hzero, add_zero]
  have hmem : ∀ uv : V × V, uv ∈ Finset.univ.filter (fun uv : V × V => uv.1 ≠ uv.2) ↔
      uv.1 ≠ uv.2 :=
    fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hsub : (∑ uv ∈ Finset.univ.filter (fun uv : V × V => uv.1 ≠ uv.2),
      d uv.1 uv.2 * (W uv.1 uv.2 : ℝ)) =
      ∑ uv : {uv : V × V // uv.1 ≠ uv.2}, d uv.1.1 uv.1.2 * (W uv.1.1 uv.1.2 : ℝ) :=
    Finset.sum_subtype (Finset.univ.filter (fun uv : V × V => uv.1 ≠ uv.2)) hmem
      (fun uv => d uv.1 uv.2 * (W uv.1 uv.2 : ℝ))
  rw [hsub]
  let eSig : (Σ p : WirePair V, {uv : V × V // s(uv.1, uv.2) = p.1}) ≃
      {uv : V × V // uv.1 ≠ uv.2} :=
    { toFun := fun ⟨p, uv, huv⟩ => ⟨uv, fun h => by
        have hd := p.2; rw [← huv, h, Sym2.mk_isDiag_iff] at hd; exact hd rfl⟩
      invFun := fun ⟨uv, huv⟩ => ⟨mkWirePair huv, uv, rfl⟩
      left_inv := fun ⟨p, uv, huv⟩ => by
        have hp : mkWirePair (u := uv.1) (v := uv.2) (fun h => by
            have hd := p.2; rw [← huv, h, Sym2.mk_isDiag_iff] at hd; exact hd rfl) = p :=
          Subtype.ext huv
        have aux : ∀ (p' : WirePair V) (hp' : p' = p) (huv' : s(uv.1, uv.2) = p'.1),
            (⟨p', ⟨uv, huv'⟩⟩ :
              Σ q : WirePair V, {w : V × V // s(w.1, w.2) = q.1}) = ⟨p, ⟨uv, huv⟩⟩ := by
          intro p' hp' _; subst hp'; rfl
        exact aux _ hp rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Fintype.sum_equiv eSig
    (fun x : Σ p : WirePair V, {uv : V × V // s(uv.1, uv.2) = p.1} =>
      d x.2.1.1 x.2.1.2 * (W x.2.1.1 x.2.1.2 : ℝ))
    (fun uv : {uv : V × V // uv.1 ≠ uv.2} => d uv.1.1 uv.1.2 * (W uv.1.1 uv.1.2 : ℝ))
    (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only [symmCap]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun uv _ => ?_
  have hd : pairDist d hsymm p = d uv.1.1 uv.1.2 := by
    have hne : uv.1.1 ≠ uv.1.2 := fun h => by
      have hdg := p.2; rw [← uv.2, h, Sym2.mk_isDiag_iff] at hdg; exact hdg rfl
    exact (congrArg (pairDist d hsymm) (Subtype.ext uv.2.symm)).trans
      (pairDist_mkWirePair d hsymm hne)
  rw [hd]

/-- Ordered-pair leg values at site `y` built from `LocalDem V (symmCap W) y` and diagonal
self-loop assignment `zdiag : Fin (2 ^ W y y)`. -/
noncomputable def orderedLocFromSymm {V : Type} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) (y : V) (xdem : LocalDem V (symmCap W) y)
    (zdiag : Fin (2 ^ W y y)) :
    (l : {l : Fin (Superlinear.wireArray W).numLegs // (Superlinear.wireArray W).loc l = y}) →
      Fin ((Superlinear.wireArray W).dim l.1) :=
  fun l =>
    let e := (Fintype.equivFin (V × V × Bool)).symm
    if hne : (e l.1).1 ≠ (e l.1).2.1 then
      let p : WirePair V := mkWirePair hne
      have hy : y ∈ p.1 := by
        have hloc : (if (e l.1).2.2 then (e l.1).2.1 else (e l.1).1) = y := l.2
        rw [← hloc]
        change (if (e l.1).2.2 then (e l.1).2.1 else (e l.1).1) ∈ s((e l.1).1, (e l.1).2.1)
        cases (e l.1).2.2 <;> simp [Sym2.mem_iff]
      have hdim : 2 ^ W (e l.1).1 (e l.1).2.1 = (Superlinear.wireArray W).dim l.1 := rfl
      let bit := (finPowSumEquiv (fun uv : {uv : V × V // s(uv.1, uv.2) = p.1} => W uv.1.1 uv.1.2)
        (xdem p hy)) ⟨((e l.1).1, (e l.1).2.1), rfl⟩
      ⟨bit.val, lt_of_lt_of_eq bit.isLt hdim⟩
    else
      have heq : (e l.1).1 = (e l.1).2.1 := Classical.not_not.mp hne
      have hy1 : (e l.1).1 = y := by
        have hloc : (if (e l.1).2.2 then (e l.1).2.1 else (e l.1).1) = y := l.2
        cases hbb : (e l.1).2.2
        · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hloc; exact hloc
        · simp only [hbb, ↓reduceIte] at hloc; exact heq.trans hloc
      have hdim : 2 ^ W y y = (Superlinear.wireArray W).dim l.1 := by
        dsimp only [Superlinear.wireArray]; rw [← heq, hy1]
      ⟨zdiag.val, lt_of_lt_of_eq zdiag.isLt hdim⟩

/-- Global ordered-pair assignment built from `DemAssign V (symmCap D)` (with `0` self-loops). -/
noncomputable def orderedFromSymm {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → ℕ) (x : DemAssign V (symmCap D)) :
    (l : Fin (Superlinear.wireArray D).numLegs) → Fin ((Superlinear.wireArray D).dim l) :=
  fun l =>
    let y := (Superlinear.wireArray D).loc l
    orderedLocFromSymm D y (fun p hy => x p y hy)
      ⟨0, Nat.two_pow_pos (D y y)⟩ ⟨l, rfl⟩

theorem orderedLocFromSymm_offDiag {V : Type} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) (xdem : ∀ y : V, LocalDem V (symmCap W) y)
    (zdiag : ∀ y : V, Fin (2 ^ W y y))
    {u v : V} (hne : u ≠ v) (p : WirePair V) (hp : s(u, v) = p.1) (b : Bool) :
    (orderedLocFromSymm W ((Superlinear.wireArray W).loc ((Fintype.equivFin (V × V × Bool))
        (u, v, b))) (xdem _) (zdiag _) ⟨(Fintype.equivFin (V × V × Bool)) (u, v, b), rfl⟩).val =
      ((finPowSumEquiv (fun w : {w : V × V // s(w.1, w.2) = p.1} => W w.1.1 w.1.2)
        (xdem (if b then v else u) p
          (by rw [← hp]; cases b <;> simp [Sym2.mem_iff]))) ⟨(u, v), hp⟩).val := by
  dsimp only [orderedLocFromSymm]
  have hf : (Fintype.equivFin (V × V × Bool)).symm
      ((Fintype.equivFin (V × V × Bool)) (u, v, b)) = (u, v, b) :=
    Equiv.apply_symm_apply _ _
  have hf1 : ((Fintype.equivFin (V × V × Bool)).symm
      ((Fintype.equivFin (V × V × Bool)) (u, v, b))).1 = u := congrArg Prod.fst hf
  have hf2 : ((Fintype.equivFin (V × V × Bool)).symm
      ((Fintype.equivFin (V × V × Bool)) (u, v, b))).2.1 = v := congrArg (fun p => p.2.1) hf
  have hne' : ((Fintype.equivFin (V × V × Bool)).symm
      ((Fintype.equivFin (V × V × Bool)) (u, v, b))).1 ≠
      ((Fintype.equivFin (V × V × Bool)).symm
        ((Fintype.equivFin (V × V × Bool)) (u, v, b))).2.1 := by
    rw [hf1, hf2]; exact hne
  rw [dif_pos hne']
  dsimp only [Fin.val_mk]
  have haux : ∀ (w₁ w₂ : V) (hw₁ : w₁ = u) (hw₂ : w₂ = v) (hne₀ : w₁ ≠ w₂)
      (hp₀ : s(w₁, w₂) = (mkWirePair hne₀).1) (p₀ : WirePair V) (hp₀' : mkWirePair hne₀ = p₀)
      (loc₀ : V) (hloc₀ : loc₀ = if b then v else u)
      (hm₀ : loc₀ ∈ p₀.1) (hm₁ : (if b then v else u) ∈ p.1),
      ((finPowSumEquiv (fun w : {w : V × V // s(w.1, w.2) = p₀.1} => W w.1.1 w.1.2)
        (xdem loc₀ p₀ hm₀)) ⟨(w₁, w₂), by rw [← hp₀']; exact hp₀⟩).val =
      ((finPowSumEquiv (fun w : {w : V × V // s(w.1, w.2) = p.1} => W w.1.1 w.1.2)
        (xdem (if b then v else u) p hm₁)) ⟨(u, v), hp⟩).val := by
    intro w₁ w₂ hw₁ hw₂ hne₀ hp₀ p₀ hp₀' loc₀ hloc₀ _ _
    subst hw₁ hw₂ hloc₀
    have hp_eq : p₀ = p := hp₀'.symm.trans (Subtype.ext hp)
    cases hp_eq
    rfl
  refine haux _ _ hf1 hf2 hne' rfl _ rfl _ ?_ _ _
  dsimp only [Superlinear.wireArray]
  rw [hf]

theorem orderedLocFromSymm_diag {V : Type} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) (xdem : ∀ y : V, LocalDem V (symmCap W) y)
    (zdiag : ∀ y : V, Fin (2 ^ W y y)) (u : V) (b : Bool) :
    (orderedLocFromSymm W ((Superlinear.wireArray W).loc ((Fintype.equivFin (V × V × Bool))
        (u, u, b))) (xdem _) (zdiag _) ⟨(Fintype.equivFin (V × V × Bool)) (u, u, b), rfl⟩).val =
      (zdiag u).val := by
  dsimp only [orderedLocFromSymm]
  have hf : (Fintype.equivFin (V × V × Bool)).symm
      ((Fintype.equivFin (V × V × Bool)) (u, u, b)) = (u, u, b) :=
    Equiv.apply_symm_apply _ _
  have hf1 : ((Fintype.equivFin (V × V × Bool)).symm
      ((Fintype.equivFin (V × V × Bool)) (u, u, b))).1 = u := congrArg Prod.fst hf
  have hf2 : ((Fintype.equivFin (V × V × Bool)).symm
      ((Fintype.equivFin (V × V × Bool)) (u, u, b))).2.1 = u := congrArg (fun p => p.2.1) hf
  have hne' : ¬ ((Fintype.equivFin (V × V × Bool)).symm
      ((Fintype.equivFin (V × V × Bool)) (u, u, b))).1 ≠
      ((Fintype.equivFin (V × V × Bool)).symm
        ((Fintype.equivFin (V × V × Bool)) (u, u, b))).2.1 := by
    rw [hf1, hf2]; exact not_not.mpr rfl
  rw [dif_neg hne']
  dsimp only [Fin.val_mk, Superlinear.wireArray]
  rw [hf]
  cases b <;> rfl

theorem wireArray_orderedFromSymm {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → ℕ) (x : DemAssign V (symmCap D)) :
    (Superlinear.wireArray D).entry (orderedFromSymm D x) = wireArray V (symmCap D) x := by
  let e := (Fintype.equivFin (V × V × Bool)).symm
  dsimp only [Superlinear.wireArray, wireArray]
  have hiff : (∀ u v : V,
      (orderedFromSymm D x (e.symm (u, v, false))).val =
        (orderedFromSymm D x (e.symm (u, v, true))).val) ↔
      (∀ p u v hu hv, x p u hu = x p v hv) := by
    constructor
    · intro h p u v hu hv
      apply (finPowSumEquiv (fun uv : {uv : V × V // s(uv.1, uv.2) = p.1} =>
        D uv.1.1 uv.1.2)).injective
      funext uv
      have hne : uv.1.1 ≠ uv.1.2 := fun he => by
        have hd := p.2; rw [← uv.2, he, Sym2.mk_isDiag_iff] at hd; exact hd rfl
      have h_uv := h uv.1.1 uv.1.2
      have hf := orderedLocFromSymm_offDiag D (fun y p hy => x p y hy)
        (fun y => ⟨0, Nat.two_pow_pos (D y y)⟩) hne p uv.2 false
      have ht := orderedLocFromSymm_offDiag D (fun y p hy => x p y hy)
        (fun y => ⟨0, Nat.two_pow_pos (D y y)⟩) hne p uv.2 true
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hf ht
      have huf : (finPowSumEquiv (fun w : {w : V × V // s(w.1, w.2) = p.1} => D w.1.1 w.1.2)
          (x p uv.1.1 (Eq.mp (congrArg (uv.1.1 ∈ ·) uv.2) (Sym2.mem_mk_left _ _)))) uv =
          (finPowSumEquiv (fun w : {w : V × V // s(w.1, w.2) = p.1} => D w.1.1 w.1.2)
          (x p uv.1.2 (Eq.mp (congrArg (uv.1.2 ∈ ·) uv.2) (Sym2.mem_mk_right _ _)))) uv := by
        apply Fin.ext
        exact hf.symm.trans (h_uv.trans ht)
      have hu_m : uv.1.1 ∈ p.1 := Eq.mp (congrArg (uv.1.1 ∈ ·) uv.2) (Sym2.mem_mk_left _ _)
      have hv_m : uv.1.2 ∈ p.1 := Eq.mp (congrArg (uv.1.2 ∈ ·) uv.2) (Sym2.mem_mk_right _ _)
      rcases wirePair_ne_of_mem p hu_m hv_m hne u hu with rfl | rfl <;>
        rcases wirePair_ne_of_mem p hu_m hv_m hne v hv with rfl | rfl
      · rfl
      · exact huf
      · exact huf.symm
      · rfl
    · intro h u v
      by_cases hne : u ≠ v
      · have hf := orderedLocFromSymm_offDiag D (fun y p hy => x p y hy)
          (fun y => ⟨0, Nat.two_pow_pos (D y y)⟩) hne (mkWirePair hne) rfl false
        have ht := orderedLocFromSymm_offDiag D (fun y p hy => x p y hy)
          (fun y => ⟨0, Nat.two_pow_pos (D y y)⟩) hne (mkWirePair hne) rfl true
        have heq := h (mkWirePair hne) u v (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v)
        dsimp only [Bool.false_eq_true, ↓reduceIte] at hf ht
        change (orderedFromSymm D x ((Fintype.equivFin (V × V × Bool)) (u, v, false))).val =
          (orderedFromSymm D x ((Fintype.equivFin (V × V × Bool)) (u, v, true))).val
        dsimp only [orderedFromSymm]
        rw [hf, ht]
        exact congrArg (fun a => ((finPowSumEquiv _ a) ⟨(u, v), rfl⟩).val) heq
      · have huv : u = v := Classical.not_not.mp hne
        subst huv
        have hf := orderedLocFromSymm_diag D (fun y p hy => x p y hy)
          (fun y => ⟨0, Nat.two_pow_pos (D y y)⟩) u false
        have ht := orderedLocFromSymm_diag D (fun y p hy => x p y hy)
          (fun y => ⟨0, Nat.two_pow_pos (D y y)⟩) u true
        exact hf.trans ht.symm
  by_cases hS : ∀ u v : V,
      (orderedFromSymm D x (e.symm (u, v, false))).val =
        (orderedFromSymm D x (e.symm (u, v, true))).val
  · rw [if_pos hS, if_pos (hiff.mp hS)]
  · rw [if_neg hS, if_neg (fun h => hS (hiff.mpr h))]

/-- Any `Superlinear.IsWireImpl` translates to `IsCompleteWireImpl` on symmetrized pairs. -/
theorem isWireImpl_to_isCompleteWireImpl {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → ℕ} {k : ℕ} {S : Fin k → V → V → ℕ}
    (hwire : Superlinear.IsWireImpl D S) :
    IsCompleteWireImpl V (symmCap D) (fun j => symmCap (S j)) := by
  classical
  rcases hwire with ⟨hk, ex, hloc, hsum⟩
  let G := completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)
  let e := (Fintype.equivFin (V × V × Bool)).symm
  have hterm : ∀ j : Fin k, ∃ T : WireTerm G (symmCap D),
      T.sup = symmCap (S j) ∧ ∀ x : DemAssign V (symmCap D),
        T.eval x = ex j (orderedFromSymm D x) := by
    intro j
    rcases hloc j with ⟨supp, hsuppS, _, M, hM⟩
    let T_S := Superlinear.wireArray (S j)
    let T_D := Superlinear.wireArray D
    have hsuppAll : ∀ y : V, y ∈ supp := by
      intro y
      have hloc_y : T_S.loc (e.symm (y, y, false)) = y := by
        simp [T_S, Superlinear.wireArray, e]
      rw [← hloc_y]
      exact hsuppS (e.symm (y, y, false))
    let localM : ∀ y : V, LocalDem V (symmCap D) y →
        ((p : WirePair V) → y ∈ p.1 → Fin (2 ^ symmCap (S j) p)) → ZMod 2 :=
      fun y xdem zsup =>
        ∑ zdiag : Fin (2 ^ S j y y),
          M y (orderedLocFromSymm D y xdem ⟨0, Nat.two_pow_pos (D y y)⟩)
            (orderedLocFromSymm (S j) y zsup zdiag)
    let T : WireTerm G (symmCap D) := ⟨symmCap (S j), localM⟩
    refine ⟨T, rfl, fun x => ?_⟩
    rw [hM (orderedFromSymm D x)]
    unfold WireTerm.eval
    dsimp only [T, localM]
    have hloc_cast : ∀ (y : V) (i : {l : Fin T_D.numLegs // T_D.loc l = y}),
        orderedLocFromSymm D y (fun p hy => x p y hy) ⟨0, Nat.two_pow_pos (D y y)⟩ i =
          orderedFromSymm D x i.1 := by
      intro y ⟨l, hl⟩
      have aux : ∀ (y' : V) (hl' : T_D.loc l = y'),
          orderedLocFromSymm D y' (fun p hy => x p y' hy) ⟨0, Nat.two_pow_pos (D y' y')⟩ ⟨l, hl'⟩ =
            orderedFromSymm D x l := by
        intro y' hl'; cases hl'; rfl
      exact aux y hl
    have hsplit : ∀ z : (p : WirePair V) → Fin (2 ^ symmCap (S j) p),
        (∏ y : V, ∑ zdiag : Fin (2 ^ S j y y),
          M y (orderedLocFromSymm D y (fun p hy => x p y hy) ⟨0, Nat.two_pow_pos (D y y)⟩)
            (orderedLocFromSymm (S j) y (fun p _ => z p) zdiag)) =
        ∑ zdiagAll : (y : V) → Fin (2 ^ S j y y),
          ∏ y ∈ supp,
            M y (fun i => orderedFromSymm D x i.1)
              (orderedLocFromSymm (S j) y (fun p _ => z p) (zdiagAll y)) := by
      intro z
      have h1 : (∏ y : V, ∑ zdiag : Fin (2 ^ S j y y),
          M y (orderedLocFromSymm D y (fun p hy => x p y hy) ⟨0, Nat.two_pow_pos (D y y)⟩)
            (orderedLocFromSymm (S j) y (fun p _ => z p) zdiag)) =
          ∑ zdiagAll : (y : V) → Fin (2 ^ S j y y), ∏ y : V,
            M y (orderedLocFromSymm D y (fun p hy => x p y hy) ⟨0, Nat.two_pow_pos (D y y)⟩)
              (orderedLocFromSymm (S j) y (fun p _ => z p) (zdiagAll y)) := by
        exact Fintype.prod_sum (fun y zdiag =>
          M y (orderedLocFromSymm D y (fun p hy => x p y hy) ⟨0, Nat.two_pow_pos (D y y)⟩)
            (orderedLocFromSymm (S j) y (fun p _ => z p) zdiag))
      rw [h1]
      refine Finset.sum_congr rfl fun zdiagAll _ => ?_
      have huniv : supp = Finset.univ := Finset.eq_univ_iff_forall.mpr hsuppAll
      rw [huniv]
      refine Finset.prod_congr rfl fun y _ => ?_
      congr 1
      funext i
      exact hloc_cast y i
    change ∑ z : (p : WirePair V) → Fin (2 ^ symmCap (S j) p),
        ∏ y : V, ∑ zdiag : Fin (2 ^ S j y y),
          M y (orderedLocFromSymm D y (fun p hy => x p y hy) ⟨0, Nat.two_pow_pos (D y y)⟩)
            (orderedLocFromSymm (S j) y (fun p _ => z p) zdiag) = _
    simp_rw [hsplit]
    rw [← Fintype.sum_prod_type']
    let Valid : ((l : Fin T_S.numLegs) → Fin (T_S.dim l)) → Prop :=
      fun a => ∀ u v : V, (a (e.symm (u, v, false))).val = (a (e.symm (u, v, true))).val
    have hRHS : (∑ a : (l : Fin T_S.numLegs) → Fin (T_S.dim l),
        T_S.entry a * ∏ y ∈ supp, M y (fun i => orderedFromSymm D x i.1) (fun l => a l.1)) =
        ∑ a : {a : (l : Fin T_S.numLegs) → Fin (T_S.dim l) // Valid a},
          ∏ y ∈ supp, M y (fun i => orderedFromSymm D x i.1) (fun l => a.1 l.1) := by
      have hht : ∀ a : (l : Fin T_S.numLegs) → Fin (T_S.dim l),
          T_S.entry a * ∏ y ∈ supp, M y (fun i => orderedFromSymm D x i.1) (fun l => a l.1) =
          if Valid a then
            ∏ y ∈ supp, M y (fun i => orderedFromSymm D x i.1) (fun l => a l.1) else 0 := by
        intro a
        dsimp only [T_S, Superlinear.wireArray]
        by_cases ha : Valid a
        · rw [if_pos ha, if_pos ha, one_mul]
        · rw [if_neg ha, if_neg ha, zero_mul]
      simp_rw [hht]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Valid]
      have hz : (∑ a ∈ Finset.univ.filter (fun a => ¬ Valid a),
          if Valid a then
            ∏ y ∈ supp, M y (fun i => orderedFromSymm D x i.1) (fun l => a l.1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact dif_neg ha
      have hmemV : ∀ a : (l : Fin T_S.numLegs) → Fin (T_S.dim l),
          a ∈ Finset.univ.filter Valid ↔ Valid a :=
        fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
      have hsubV : (∑ a ∈ Finset.univ.filter Valid,
          if Valid a then
            ∏ y ∈ supp, M y (fun i => orderedFromSymm D x i.1) (fun l => a l.1) else 0) =
          ∑ a : {a : (l : Fin T_S.numLegs) → Fin (T_S.dim l) // Valid a},
            if Valid a.1 then
              ∏ y ∈ supp, M y (fun i => orderedFromSymm D x i.1) (fun l => a.1 l.1) else 0 :=
        Finset.sum_subtype (Finset.univ.filter Valid) hmemV
          (fun a => if Valid a then
            ∏ y ∈ supp, M y (fun i => orderedFromSymm D x i.1) (fun l => a l.1) else 0)
      rw [hz, add_zero, hsubV]
      refine Finset.sum_congr rfl fun a _ => dif_pos a.2
    rw [hRHS]
    let eA : (((p : WirePair V) → Fin (2 ^ symmCap (S j) p)) ×
        ((y : V) → Fin (2 ^ S j y y))) ≃
        {a : (l : Fin T_S.numLegs) → Fin (T_S.dim l) // Valid a} :=
      { toFun := fun ⟨z, zdiag⟩ =>
          ⟨fun l =>
            let y := T_S.loc l
            orderedLocFromSymm (S j) y (fun p _ => z p) (zdiag y) ⟨l, rfl⟩,
          fun u v => by
            by_cases hne : u ≠ v
            · have hf := orderedLocFromSymm_offDiag (S j) (fun _ p _ => z p) zdiag hne
                (mkWirePair hne) rfl false
              have ht := orderedLocFromSymm_offDiag (S j) (fun _ p _ => z p) zdiag hne
                (mkWirePair hne) rfl true
              exact hf.trans ht.symm
            · have huv : u = v := Classical.not_not.mp hne
              subst huv
              have hf := orderedLocFromSymm_diag (S j) (fun _ p _ => z p) zdiag u false
              have ht := orderedLocFromSymm_diag (S j) (fun _ p _ => z p) zdiag u true
              exact hf.trans ht.symm⟩
        invFun := fun a =>
          (fun p => (finPowSumEquiv (fun uv : {uv : V × V // s(uv.1, uv.2) = p.1} =>
            S j uv.1.1 uv.1.2)).symm (fun uv =>
              have hdim : T_S.dim (e.symm (uv.1.1, uv.1.2, false)) =
                  2 ^ S j uv.1.1 uv.1.2 := by
                dsimp only [T_S, Superlinear.wireArray]; rw [Equiv.apply_symm_apply]
              ⟨(a.1 (e.symm (uv.1.1, uv.1.2, false))).val,
                lt_of_lt_of_eq (a.1 (e.symm (uv.1.1, uv.1.2, false))).isLt hdim⟩),
          fun y =>
            have hdim : T_S.dim (e.symm (y, y, false)) = 2 ^ S j y y := by
              dsimp only [T_S, Superlinear.wireArray]; rw [Equiv.apply_symm_apply]
            ⟨(a.1 (e.symm (y, y, false))).val,
              lt_of_lt_of_eq (a.1 (e.symm (y, y, false))).isLt hdim⟩)
        left_inv := fun ⟨z, zdiag⟩ => by
          apply Prod.ext
          · funext p
            dsimp only
            apply (finPowSumEquiv (fun uv : {uv : V × V // s(uv.1, uv.2) = p.1} =>
              S j uv.1.1 uv.1.2)).injective
            rw [Equiv.apply_symm_apply]
            funext uv
            apply Fin.ext
            have hne : uv.1.1 ≠ uv.1.2 := fun he => by
              have hd := p.2; rw [← uv.2, he, Sym2.mk_isDiag_iff] at hd; exact hd rfl
            dsimp only [Fin.val_mk, T_S, e, Equiv.symm_symm]
            exact orderedLocFromSymm_offDiag (S j) (fun _ q _ => z q) zdiag hne p uv.2 false
          · funext p
            apply Fin.ext
            dsimp only [Fin.val_mk, T_S, e, Equiv.symm_symm]
            exact orderedLocFromSymm_diag (S j) (fun _ q _ => z q) zdiag p false
        right_inv := fun a => by
          apply Subtype.ext
          funext l
          apply Fin.ext
          dsimp only [orderedLocFromSymm, Fin.val_mk]
          by_cases hne : (e l).1 ≠ (e l).2.1
          · rw [dif_pos hne]
            dsimp only [Fin.val_mk]
            rw [Equiv.apply_symm_apply]
            dsimp only [Fin.val_mk]
            cases hb : (e l).2.2
            · have hl : e.symm ((e l).1, (e l).2.1, false) = l := by
                apply e.injective; rw [Equiv.apply_symm_apply]; ext <;> simp [hb]
              rw [hl]
            · have hl : e.symm ((e l).1, (e l).2.1, true) = l := by
                apply e.injective; rw [Equiv.apply_symm_apply]; ext <;> simp [hb]
              have hval := a.2 (e l).1 (e l).2.1
              rw [hl] at hval; exact hval
          · rw [dif_neg hne]
            have heq : (e l).1 = (e l).2.1 := Classical.not_not.mp hne
            have hloc : T_S.loc l = (e l).1 := by
              dsimp only [T_S, Superlinear.wireArray]
              cases hb0 : (e l).2.2
              · change (if false = true then (e l).2.1 else (e l).1) = (e l).1
                rfl
              · change (if true = true then (e l).2.1 else (e l).1) = (e l).1
                exact heq.symm
            dsimp only [Fin.val_mk]
            rw [hloc]
            cases hb : (e l).2.2
            · have hl : e.symm ((e l).1, (e l).1, false) = l :=
                (Equiv.symm_apply_eq e).mpr (Prod.ext rfl (Prod.ext heq hb.symm))
              rw [hl]
            · have hl : e.symm ((e l).1, (e l).1, true) = l :=
                (Equiv.symm_apply_eq e).mpr (Prod.ext rfl (Prod.ext heq hb.symm))
              have hval := a.2 (e l).1 (e l).1
              rw [heq] at hl hval ⊢
              rw [hl] at hval; exact hval }
    refine Fintype.sum_equiv eA _ _ fun zz => ?_
    refine Finset.prod_congr rfl fun y _ => ?_
    congr 1
    funext l
    have aux : ∀ (y' : V) (hl' : T_S.loc l.1 = y'),
        orderedLocFromSymm (S j) y' (fun p _ => zz.1 p) (zz.2 y') ⟨l.1, hl'⟩ =
          orderedLocFromSymm (S j) (T_S.loc l.1) (fun p _ => zz.1 p) (zz.2 (T_S.loc l.1))
            ⟨l.1, rfl⟩ := by
      intro y' hl'; cases hl'; rfl
    exact aux y l.2
  choose terms hsup_t heval_t using hterm
  refine ⟨⟨k, hk, terms, fun x => ?_⟩, rfl, hsup_t⟩
  simp_rw [heval_t, ← hsum, wireArray_orderedFromSymm]

/-- An admissible wire cost `d` on `WirePair V` yields a `Superlinear.AdmissibleWireMetric V`
(triangle inequality via `wireImplTrans` and admissibility via `isWireImpl_to_isCompleteWireImpl`).
-/
theorem admissible_gives_metric {V : Type} [Fintype V] [DecidableEq V]
    {d : WirePair V → ℝ} (hadm : IsAdmissibleWireCost V d) :
    ∃ M : Superlinear.AdmissibleWireMetric V, pairDist M.distMat M.symm = d := by
  let distMat : V → V → ℝ := fun u v => if h : u = v then 0 else d (mkWirePair h)
  have hsymm : ∀ u v, distMat u v = distMat v u := by
    intro u v
    by_cases h : u = v
    · subst h; simp [distMat]
    · simp only [distMat, dif_neg h, dif_neg (Ne.symm h)]
      congr 1; apply Subtype.ext; exact Sym2.eq_swap
  have hpair : pairDist distMat hsymm = d := by
    funext p
    rcases wirePair_exists_endpoints p with ⟨u, v, huv, hp⟩
    have hp' : p = mkWirePair huv := Subtype.ext hp
    rw [hp', pairDist_mkWirePair]
    simp [distMat, huv]
  have htri : ∀ u v w : V, distMat u w ≤ distMat u v + distMat v w := by
    intro u v w
    by_cases huw : u = w
    · subst huw
      simp only [distMat, dif_pos rfl]
      by_cases huv : u = v
      · subst huv; simp
      · simp only [dif_neg huv, dif_neg (Ne.symm huv)]
        exact add_nonneg (hadm.1 _) (hadm.1 _)
    · by_cases huv : u = v
      · subst huv; simp [distMat, huw]
      · by_cases hvw : v = w
        · subst hvw; simp [distMat, huw]
        · let G := completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)
          let I₁ := wireImplSingleEdge G (mkWirePair huv) (mkWirePair huv) rfl
          let I₂ := wireImplSingleEdge G (mkWirePair hvw) (mkWirePair hvw) rfl
          let I := wireImplTrans huv hvw huw I₁ I₂
          have hIk : I.k = 1 := by simp [I, wireImplTrans, I₁, I₂, wireImplSingleEdge]
          let S : Fin 1 → WirePair V → ℕ := fun j => (I.terms (Fin.cast hIk.symm j)).sup
          have himpl : IsCompleteWireImpl V (Pi.single (mkWirePair huw) 1) S :=
            ⟨I, hIk, fun _ => rfl⟩
          have hineq := hadm.2 (Pi.single (mkWirePair huw) 1) S himpl
          have hL : (∑ p : WirePair V,
              d p * ((Pi.single (M := fun _ => ℕ) (mkWirePair huw) 1 p : ℕ) : ℝ)) =
              d (mkWirePair huw) := by
            rw [Finset.sum_eq_single (mkWirePair huw)]
            · simp
            · intro p _ hp; simp [Pi.single_eq_of_ne hp]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hS0 : S 0 = Pi.single (mkWirePair huv) 1 + Pi.single (mkWirePair hvw) 1 := by
            funext e
            change (wireImplSingleEdge_term G (mkWirePair huv) (mkWirePair huv) rfl).sup e +
              (wireImplSingleEdge_term G (mkWirePair hvw) (mkWirePair hvw) rfl).sup e =
              Pi.single (M := fun _ => ℕ) (mkWirePair huv) 1 e +
              Pi.single (M := fun _ => ℕ) (mkWirePair hvw) 1 e
            congr 1
            · by_cases h : e = mkWirePair huv
              · rw [h, Pi.single_eq_same]
                dsimp only [wireImplSingleEdge_term, G, completeSupplyGraph]
                rw [if_pos rfl]
              · rw [Pi.single_eq_of_ne h]
                dsimp only [wireImplSingleEdge_term, G, completeSupplyGraph]
                rw [if_neg h]
            · by_cases h : e = mkWirePair hvw
              · rw [h, Pi.single_eq_same]
                dsimp only [wireImplSingleEdge_term, G, completeSupplyGraph]
                rw [if_pos rfl]
              · rw [Pi.single_eq_of_ne h]
                dsimp only [wireImplSingleEdge_term, G, completeSupplyGraph]
                rw [if_neg h]
          have hR : (∑ p : WirePair V, d p * (S 0 p : ℝ)) =
              d (mkWirePair huv) + d (mkWirePair hvw) := by
            rw [hS0]
            have hsingle : ∀ q : WirePair V,
                (∑ p : WirePair V, d p * ((Pi.single (M := fun _ => ℕ) q 1 p : ℕ) : ℝ)) =
                  d q := by
              intro q
              rw [Finset.sum_eq_single q]
              · simp
              · intro p _ hp; simp [Pi.single_eq_of_ne hp]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib, hsingle]
          rw [hL, Fin.sum_univ_one, hR, Real.logb_rpow (by norm_num) (by norm_num)] at hineq
          simpa [distMat, huw, huv, hvw] using hineq
  refine ⟨⟨distMat, hsymm, fun v => dif_pos rfl, fun u v => ?_, htri, fun D k S hwire => ?_⟩, hpair⟩
  · by_cases huv : u = v
    · simp [distMat, huv]
    · simp only [distMat, dif_neg huv]; exact hadm.1 _
  · have himpl := isWireImpl_to_isCompleteWireImpl hwire
    have hadm' := hadm.2 (symmCap D) (fun j => symmCap (S j)) himpl
    rw [wireDot_symmCap distMat hsymm (fun v => dif_pos rfl) D]
    simp_rw [wireDot_symmCap distMat hsymm (fun v => dif_pos rfl), hpair]
    exact hadm'

/-! ### Optimal Cost `G(A)` and Fekete Subadditive Limit `g(x)` (`geometry.md §1`) -/

/-- Existence of a `WireImpl G (Pi.single p 1)` for any supply graph `G` and `p : WirePair V`. -/
theorem exists_wireImpl_pair_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (p : WirePair V) :
    Nonempty (WireImpl G (Pi.single p 1)) :=
  let ⟨I, _⟩ := wireImplPath G p
  ⟨I⟩

/-- Existence of a `WireImpl G (Pi.single p n)` for any `p : WirePair V` and `n : ℕ`. -/
theorem exists_wireImpl_pair_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (p : WirePair V) :
    ∀ n : ℕ, ∃ I : WireImpl G (Pi.single p n),
      I.cost ≤ (n : ℝ) * (Classical.choice (exists_wireImpl_pair_one G p)).cost := by
  intro n
  induction n with
  | zero =>
    have h0 : Pi.single (M := fun _ => ℕ) p 0 = 0 := by ext q; simp
    rw [h0]
    refine ⟨wireImplZero G, ?_⟩
    rw [wireImplZero_cost]
    simp
  | succ n ih =>
    rcases ih with ⟨In, hIn⟩
    let I1 := Classical.choice (exists_wireImpl_pair_one G p)
    have hle : ∀ q : WirePair V,
        Pi.single (M := fun _ => ℕ) p (n + 1) q ≤
          (Pi.single (M := fun _ => ℕ) p n + Pi.single (M := fun _ => ℕ) p 1) q := by
      intro q
      by_cases hq : q = p <;> simp [hq]
    refine ⟨wireImplPin hle (wireImplConcat In I1), ?_⟩
    change (wireImplConcat In I1).cost ≤ _
    rw [wireImplConcat_cost]
    push_cast
    linarith

/-- Every integer demand vector `A : WirePair V → ℕ` admits a `WireImpl G A` on any connected
supply graph `G`, with a linear cost bound. -/
theorem exists_wireImpl_linear_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (A : WirePair V → ℕ) :
    ∃ I : WireImpl G A,
      I.cost ≤ ∑ p : WirePair V,
        (A p : ℝ) * (Classical.choice (exists_wireImpl_pair_one G p)).cost := by
  have hsub : ∀ s : Finset (WirePair V),
      ∃ I : WireImpl G (fun p => if p ∈ s then A p else 0),
        I.cost ≤ ∑ p ∈ s,
          (A p : ℝ) * (Classical.choice (exists_wireImpl_pair_one G p)).cost := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun p : WirePair V => if p ∈ (∅ : Finset (WirePair V)) then A p else 0) = 0 :=
        rfl
      rw [h0]
      refine ⟨wireImplZero G, ?_⟩
      rw [wireImplZero_cost, Finset.sum_empty]
    | @insert a s ha ih =>
      rcases ih with ⟨Is, hIs⟩
      obtain ⟨Ia, hIa⟩ := exists_wireImpl_pair_mul G a (A a)
      have hle : ∀ p : WirePair V,
          (if p ∈ insert a s then A p else 0) ≤
            (Pi.single (M := fun _ => ℕ) a (A a) +
              fun q => if q ∈ s then A q else 0) p := by
        intro p
        by_cases hpa : p = a
        · subst hpa; simp [ha]
        · simp [hpa]
      refine ⟨wireImplPin hle (wireImplConcat Ia Is), ?_⟩
      change (wireImplConcat Ia Is).cost ≤ _
      rw [wireImplConcat_cost, Finset.sum_insert ha]
      linarith
  obtain ⟨I, hI⟩ := hsub Finset.univ
  have hle : ∀ p : WirePair V, A p ≤ if p ∈ (Finset.univ : Finset (WirePair V)) then A p else 0 :=
    fun p => by simp
  refine ⟨wireImplPin hle I, ?_⟩
  exact hI

/-- Optimal wire implementation cost `G(A)` for demand `A : WirePair V → ℕ` on supply graph `G`. -/
noncomputable def optimalCost {V : Type} [Fintype V]
    (G : SupplyGraph V) (A : WirePair V → ℕ) : ℝ :=
  sInf { c : ℝ | ∃ I : WireImpl G A, I.cost = c }

theorem optimalCost_nonempty {V : Type} [Fintype V]
    (G : SupplyGraph V) (A : WirePair V → ℕ) :
    { c : ℝ | ∃ I : WireImpl G A, I.cost = c }.Nonempty := by
  classical
  obtain ⟨I, _⟩ := exists_wireImpl_linear_bound G A
  exact ⟨I.cost, I, rfl⟩

theorem optimalCost_bddBelow {V : Type} [Fintype V]
    (G : SupplyGraph V) (A : WirePair V → ℕ) :
    BddBelow { c : ℝ | ∃ I : WireImpl G A, I.cost = c } :=
  ⟨0, fun _ ⟨I, hI⟩ => hI ▸ I.cost_nonneg⟩

theorem optimalCost_nonneg {V : Type} [Fintype V]
    (G : SupplyGraph V) (A : WirePair V → ℕ) :
    0 ≤ optimalCost G A :=
  le_csInf (optimalCost_nonempty G A) fun _ ⟨I, hI⟩ => hI ▸ I.cost_nonneg

theorem optimalCost_le_cost {V : Type} [Fintype V]
    {G : SupplyGraph V} {A : WirePair V → ℕ} (I : WireImpl G A) :
    optimalCost G A ≤ I.cost :=
  csInf_le (optimalCost_bddBelow G A) ⟨I, rfl⟩

theorem optimalCost_zero {V : Type} [Fintype V] (G : SupplyGraph V) :
    optimalCost G 0 = 0 :=
  le_antisymm (by simpa [wireImplZero_cost] using optimalCost_le_cost (wireImplZero G))
    (optimalCost_nonneg G 0)

theorem optimalCost_mono {V : Type} [Fintype V]
    (G : SupplyGraph V) {A B : WirePair V → ℕ} (hAB : ∀ p, A p ≤ B p) :
    optimalCost G A ≤ optimalCost G B := by
  apply le_csInf (optimalCost_nonempty G B)
  rintro _ ⟨IB, rfl⟩
  exact optimalCost_le_cost (wireImplPin hAB IB)

theorem optimalCost_subadd {V : Type} [Fintype V]
    (G : SupplyGraph V) (A B : WirePair V → ℕ) :
    optimalCost G (A + B) ≤ optimalCost G A + optimalCost G B := by
  have h1 : ∀ a ∈ { c : ℝ | ∃ IA : WireImpl G A, IA.cost = c },
      optimalCost G (A + B) - a ≤ optimalCost G B := by
    rintro _ ⟨IA, rfl⟩
    apply le_csInf (optimalCost_nonempty G B)
    rintro _ ⟨IB, rfl⟩
    rw [sub_le_iff_le_add]
    calc optimalCost G (A + B) ≤ (wireImplConcat IA IB).cost := optimalCost_le_cost _
      _ = IA.cost + IB.cost := wireImplConcat_cost IA IB
      _ = IB.cost + IA.cost := add_comm _ _
  have h2 : optimalCost G (A + B) - optimalCost G B ≤ optimalCost G A := by
    apply le_csInf (optimalCost_nonempty G A)
    intro a ha
    have := h1 a ha
    linarith
  linarith

theorem optimalCost_nsmul_le {V : Type} [Fintype V]
    (G : SupplyGraph V) (n : ℕ) (A : WirePair V → ℕ) :
    optimalCost G (n • A) ≤ (n : ℝ) * optimalCost G A := by
  induction n with
  | zero => simp [optimalCost_zero]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact le_trans (optimalCost_subadd G (n • A) A) (add_le_add ih le_rfl)

theorem optimalCost_linear_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (A : WirePair V → ℕ) :
    optimalCost G A ≤
      ∑ p : WirePair V, (A p : ℝ) * (Classical.choice (exists_wireImpl_pair_one G p)).cost := by
  obtain ⟨I, hI⟩ := exists_wireImpl_linear_bound G A
  exact le_trans (optimalCost_le_cost I) hI

/-- Subadditive Fekete limit for nonnegative functions `f : ℕ → ℝ` with `f (a + b) ≤ f a + f b`. -/
theorem fekete_tendsto (f : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ f n)
    (hsub : ∀ a b, f (a + b) ≤ f a + f b) :
    Filter.Tendsto (fun m : ℕ => f m / (m : ℝ)) Filter.atTop
      (nhds (⨅ k : ℕ+, f k / (k : ℝ))) := by
  let L : ℝ := ⨅ k : ℕ+, f k / (k : ℝ)
  have hbdd : BddBelow (Set.range fun k : ℕ+ => f k / (k : ℝ)) :=
    ⟨0, fun _ ⟨k, hk⟩ => hk ▸ div_nonneg (hnonneg k) (Nat.cast_nonneg _)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : L < L + ε / 2 := by linarith
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hlt
  let M : ℝ := ∑ r ∈ Finset.range k, f r
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ => hnonneg r
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max N0 1, fun m hm => ?_⟩
  have hm_pnat : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pnat
  have hL_le : L ≤ f m / (m : ℝ) := ciInf_le hbdd ⟨m, hm_pnat⟩
  let q := m / (k : ℕ)
  let r := m % (k : ℕ)
  have hmr : q * k + r = m := by
    simpa [q, r, mul_comm] using Nat.div_add_mod m k
  have hfq : ∀ j : ℕ, 0 < j → f (j * k) ≤ (j : ℝ) * f k := by
    intro j hj
    induction j with
    | zero => exact absurd rfl (Nat.ne_of_gt hj)
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · simp
      · rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
        exact le_trans (hsub (j * k) k) (add_le_add (ih hj') le_rfl)
  have hfr : f r ≤ M := by
    have hrk : r ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt m k.pos)
    exact Finset.single_le_sum (fun i _ => hnonneg i) hrk
  have hfm : f m ≤ (q : ℝ) * f k + M := by
    by_cases hq0 : q = 0
    · have hmr0 : m = r := by simpa [hq0] using hmr.symm
      rw [hq0, Nat.cast_zero, zero_mul, zero_add, hmr0]
      exact hfr
    · rw [← hmr]
      exact le_trans (hsub (q * k) r) (add_le_add (hfq q (Nat.pos_of_ne_zero hq0)) hfr)
  have hqk_le : (q : ℝ) * (k : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by rw [← hmr]; exact Nat.le_add_right _ r)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hterm1 : (q : ℝ) * f k / (m : ℝ) ≤ f k / (k : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hk_pos]
    calc (q : ℝ) * f k * (k : ℝ) = ((q : ℝ) * (k : ℝ)) * f k := by ring
      _ ≤ (m : ℝ) * f k := mul_le_mul_of_nonneg_right hqk_le (hnonneg k)
      _ = f k * (m : ℝ) := by ring
  have hMm : M / (m : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hm_pos]
    have hm_gt : 2 * M / ε < (m : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left N0 1) hm)
    have hmul := mul_lt_mul_of_pos_left hm_gt (half_pos hε)
    calc M = (ε / 2) * (2 * M / ε) := by field_simp
      _ < (ε / 2) * (m : ℝ) := hmul
  have hup : f m / (m : ℝ) < L + ε := by
    have h1 : f m / (m : ℝ) ≤ (q : ℝ) * f k / (m : ℝ) + M / (m : ℝ) := by
      calc f m / (m : ℝ) ≤ ((q : ℝ) * f k + M) / (m : ℝ) :=
            div_le_div_of_nonneg_right hfm (le_of_lt hm_pos)
        _ = (q : ℝ) * f k / (m : ℝ) + M / (m : ℝ) := add_div _ _ _
    linarith [hterm1, hMm, hk]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Coordinatewise positive part `(x_+)_e = max(x_e, 0)` on `WirePair V → ℝ`. -/
def posPart {V : Type} (x : WirePair V → ℝ) : WirePair V → ℝ :=
  fun p => max (x p) 0

/-- Fekete subadditive extension `g(x) = g(x_+)` (`geometry.md §1`) of optimal wire cost `G` on
supply graph `G` to all `x : WirePair V → ℝ`. -/
noncomputable def feketeCost {V : Type} [Fintype V]
    (G : SupplyGraph V) (x : WirePair V → ℝ) : ℝ :=
  ⨅ m : ℕ+, optimalCost G (fun p => Nat.ceil ((m : ℝ) * posPart x p)) / (m : ℝ)

theorem feketeCost_tendsto {V : Type} [Fintype V]
    (G : SupplyGraph V) (x : WirePair V → ℝ) :
    Filter.Tendsto
      (fun m : ℕ => optimalCost G (fun p => Nat.ceil ((m : ℝ) * posPart x p)) / (m : ℝ))
      Filter.atTop (nhds (feketeCost G x)) := by
  apply fekete_tendsto
  · intro n; exact optimalCost_nonneg G _
  · intro a b
    have hle : ∀ p : WirePair V,
        Nat.ceil (((a + b : ℕ) : ℝ) * posPart x p) ≤
          Nat.ceil ((a : ℝ) * posPart x p) + Nat.ceil ((b : ℝ) * posPart x p) := by
      intro p
      have hx : 0 ≤ posPart x p := le_max_right _ _
      rw [Nat.ceil_le]
      push_cast
      have ha : (a : ℝ) * posPart x p ≤ (Nat.ceil ((a : ℝ) * posPart x p) : ℝ) :=
        Nat.le_ceil _
      have hb : (b : ℝ) * posPart x p ≤ (Nat.ceil ((b : ℝ) * posPart x p) : ℝ) :=
        Nat.le_ceil _
      linarith
    exact le_trans (optimalCost_mono G hle) (optimalCost_subadd G _ _)

theorem feketeCost_nonneg {V : Type} [Fintype V]
    (G : SupplyGraph V) (x : WirePair V → ℝ) :
    0 ≤ feketeCost G x := by
  apply le_ciInf
  intro m
  exact div_nonneg (optimalCost_nonneg G _) (Nat.cast_nonneg _)

theorem feketeCost_le_div {V : Type} [Fintype V]
    (G : SupplyGraph V) (x : WirePair V → ℝ) (m : ℕ+) :
    feketeCost G x ≤ optimalCost G (fun p => Nat.ceil ((m : ℝ) * posPart x p)) / (m : ℝ) :=
  ciInf_le ⟨0, fun _ ⟨_, hk⟩ => hk ▸ div_nonneg (optimalCost_nonneg G _) (Nat.cast_nonneg _)⟩ m

theorem feketeCost_le_nat {V : Type} [Fintype V]
    (G : SupplyGraph V) (A : WirePair V → ℕ) :
    feketeCost G (fun p => (A p : ℝ)) ≤ optimalCost G A := by
  have h1 := feketeCost_le_div G (fun p => (A p : ℝ)) 1
  have hpos : (fun p : WirePair V =>
      Nat.ceil (((1 : ℕ+) : ℝ) * posPart (fun q => (A q : ℝ)) p)) = A := by
    ext p
    have h1r : ((1 : ℕ+) : ℝ) = 1 := by norm_num
    have hnn : (0 : ℝ) ≤ (A p : ℝ) := Nat.cast_nonneg _
    dsimp only [posPart]
    rw [h1r, one_mul, max_eq_left hnn, Nat.ceil_natCast]
  rw [hpos, show ((1 : ℕ+) : ℝ) = 1 by norm_num, div_one] at h1
  exact h1

theorem feketeCost_mono {V : Type} [Fintype V]
    (G : SupplyGraph V) {x y : WirePair V → ℝ} (hxy : ∀ p, x p ≤ y p) :
    feketeCost G x ≤ feketeCost G y := by
  apply le_ciInf
  intro m
  refine le_trans (feketeCost_le_div G x m) ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply optimalCost_mono
  intro p
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (max_le_max (hxy p) le_rfl) (Nat.cast_nonneg _))

theorem feketeCost_posPart {V : Type} [Fintype V]
    (G : SupplyGraph V) (x : WirePair V → ℝ) :
    feketeCost G x = feketeCost G (posPart x) := by
  unfold feketeCost
  have hpp : posPart (posPart x) = posPart x := by
    ext p; exact max_eq_left (le_max_right (x p) 0)
  simp_rw [hpp]

theorem feketeCost_subadd {V : Type} [Fintype V]
    (G : SupplyGraph V) (x y : WirePair V → ℝ) :
    feketeCost G (x + y) ≤ feketeCost G x + feketeCost G y := by
  have hadd : Filter.Tendsto (fun m : ℕ =>
      optimalCost G (fun p => Nat.ceil ((m : ℝ) * posPart x p)) / (m : ℝ) +
      optimalCost G (fun p => Nat.ceil ((m : ℝ) * posPart y p)) / (m : ℝ))
      Filter.atTop (nhds (feketeCost G x + feketeCost G y)) :=
    (feketeCost_tendsto G x).add (feketeCost_tendsto G y)
  apply le_of_tendsto_of_tendsto (feketeCost_tendsto G (x + y)) hadd
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hle : ∀ p : WirePair V,
      Nat.ceil ((m : ℝ) * posPart (x + y) p) ≤
        Nat.ceil ((m : ℝ) * posPart x p) + Nat.ceil ((m : ℝ) * posPart y p) := by
    intro p
    rw [Nat.ceil_le]
    push_cast
    have hxy : posPart (x + y) p ≤ posPart x p + posPart y p := by
      dsimp only [posPart, Pi.add_apply]
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have hm1 := mul_le_mul_of_nonneg_left hxy (le_of_lt hm_pos)
    have hx := Nat.le_ceil ((m : ℝ) * posPart x p)
    have hy := Nat.le_ceil ((m : ℝ) * posPart y p)
    linarith
  have hcost := le_trans (optimalCost_mono G hle) (optimalCost_subadd G _ _)
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcost (le_of_lt hm_pos)

theorem feketeCost_linear_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (x : WirePair V → ℝ) :
    feketeCost G x ≤
      ∑ p : WirePair V,
        posPart x p * (Classical.choice (exists_wireImpl_pair_one G p)).cost := by
  let c : WirePair V → ℝ := fun p => (Classical.choice (exists_wireImpl_pair_one G p)).cost
  have hc : ∀ p, 0 ≤ c p := fun p => (Classical.choice (exists_wireImpl_pair_one G p)).cost_nonneg
  let U : ℝ := ∑ p : WirePair V, c p
  have ht : Filter.Tendsto (fun m : ℕ => ∑ p : WirePair V, posPart x p * c p + U / (m : ℝ))
      Filter.atTop (nhds (∑ p : WirePair V, posPart x p * c p)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply le_of_tendsto_of_tendsto (feketeCost_tendsto G x) ht
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hopt := optimalCost_linear_bound G (fun p => (Nat.ceil ((m : ℝ) * posPart x p) : ℕ))
  have hceil : ∑ p : WirePair V, ((Nat.ceil ((m : ℝ) * posPart x p) : ℕ) : ℝ) * c p ≤
      (m : ℝ) * (∑ p : WirePair V, posPart x p * c p) + U := by
    have hsum : (m : ℝ) * (∑ p : WirePair V, posPart x p * c p) + U =
        ∑ p : WirePair V, ((m : ℝ) * posPart x p + 1) * c p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum]
    apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_right _ (hc p)
    have hlt : ((Nat.ceil ((m : ℝ) * posPart x p) : ℕ) : ℝ) < (m : ℝ) * posPart x p + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hm_pos) (le_max_right _ _))
    exact le_of_lt hlt
  rw [div_le_iff₀ hm_pos]
  calc optimalCost G (fun p => Nat.ceil ((m : ℝ) * posPart x p)) ≤ _ := hopt
    _ ≤ (m : ℝ) * (∑ p : WirePair V, posPart x p * c p) + U := hceil
    _ = (∑ p : WirePair V, posPart x p * c p + U / (m : ℝ)) * (m : ℝ) := by
        field_simp [ne_of_gt hm_pos]

theorem feketeCost_lipschitz {V : Type} [Fintype V] [DecidableEq V] (G : SupplyGraph V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : WirePair V → ℝ,
      |feketeCost G x - feketeCost G y| ≤ C * ∑ p : WirePair V, |x p - y p| := by
  let C : ℝ := ∑ p : WirePair V, (Classical.choice (exists_wireImpl_pair_one G p)).cost
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun p _ => (Classical.choice (exists_wireImpl_pair_one G p)).cost_nonneg
  refine ⟨C, hC, fun x y => ?_⟩
  have hdiff : ∀ a b : WirePair V → ℝ,
      feketeCost G a - feketeCost G b ≤ C * ∑ p : WirePair V, |a p - b p| := by
    intro a b
    have hsub := feketeCost_subadd G b (a - b)
    have hba : b + (a - b) = a := add_sub_cancel b a
    rw [hba] at hsub
    have hlin := feketeCost_linear_bound G (a - b)
    have hbd : ∑ p : WirePair V, posPart (a - b) p *
        (Classical.choice (exists_wireImpl_pair_one G p)).cost ≤
        C * ∑ p : WirePair V, |a p - b p| := by
      have hc_le : ∀ p : WirePair V,
          posPart (a - b) p ≤ ∑ q : WirePair V, |a q - b q| := by
        intro p
        have hpp : posPart (a - b) p ≤ |a p - b p| := by
          dsimp only [posPart, Pi.sub_apply]
          exact max_le (le_abs_self _) (abs_nonneg _)
        exact le_trans hpp
          (Finset.single_le_sum (fun q _ => abs_nonneg (a q - b q)) (Finset.mem_univ p))
      calc ∑ p : WirePair V, posPart (a - b) p *
            (Classical.choice (exists_wireImpl_pair_one G p)).cost
          ≤ ∑ p : WirePair V, (∑ q : WirePair V, |a q - b q|) *
              (Classical.choice (exists_wireImpl_pair_one G p)).cost := by
            apply Finset.sum_le_sum
            intro p _
            exact mul_le_mul_of_nonneg_right (hc_le p)
              (Classical.choice (exists_wireImpl_pair_one G p)).cost_nonneg
        _ = C * ∑ q : WirePair V, |a q - b q| := by
            rw [← Finset.mul_sum, mul_comm]
    linarith
  exact abs_le.mpr ⟨neg_le.mpr (by simpa [abs_sub_comm] using hdiff y x), hdiff x y⟩

theorem feketeCost_smul_nat {V : Type} [Fintype V]
    (G : SupplyGraph V) (n : ℕ) (x : WirePair V → ℝ) :
    feketeCost G ((n : ℝ) • x) = (n : ℝ) * feketeCost G x := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, zero_mul]
    have h0 := feketeCost_le_nat G (0 : WirePair V → ℕ)
    rw [optimalCost_zero] at h0
    have hz : (fun p : WirePair V => (((0 : WirePair V → ℕ) p) : ℝ)) = 0 := by
      ext p; simp
    rw [hz] at h0
    exact le_antisymm h0 (feketeCost_nonneg G 0)
  | succ n ih =>
    have hup : feketeCost G (((n + 1 : ℕ) : ℝ) • x) ≤ ((n + 1 : ℕ) : ℝ) * feketeCost G x := by
      rw [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul, ← ih]
      exact feketeCost_subadd G ((n : ℝ) • x) x
    by_cases hn : n = 0
    · subst hn; simp
    have hnpos : 0 < n + 1 := Nat.succ_pos n
    have hdown : ((n + 1 : ℕ) : ℝ) * feketeCost G x ≤ feketeCost G (((n + 1 : ℕ) : ℝ) • x) := by
      have hsub : Filter.Tendsto (fun m : ℕ =>
          ((n + 1 : ℕ) : ℝ) *
            (optimalCost G (fun p => Nat.ceil ((((m * (n + 1) : ℕ) : ℝ)) * posPart x p)) /
              ((m * (n + 1) : ℕ) : ℝ)))
          Filter.atTop (nhds (((n + 1 : ℕ) : ℝ) * feketeCost G x)) := by
        have hsub0 : Filter.Tendsto (fun m : ℕ =>
            optimalCost G (fun p => Nat.ceil ((((m * (n + 1) : ℕ) : ℝ)) * posPart x p)) /
              ((m * (n + 1) : ℕ) : ℝ))
            Filter.atTop (nhds (feketeCost G x)) :=
          (feketeCost_tendsto G x).comp (Filter.tendsto_atTop_atTop.mpr fun N =>
            ⟨N, fun m hm => le_trans hm (Nat.le_mul_of_pos_right m hnpos)⟩)
        exact hsub0.const_mul _
      have hrhs : Filter.Tendsto (fun m : ℕ =>
          optimalCost G (fun p => Nat.ceil ((m : ℝ) * posPart (((n + 1 : ℕ) : ℝ) • x) p)) /
            (m : ℝ))
          Filter.atTop (nhds (feketeCost G (((n + 1 : ℕ) : ℝ) • x))) :=
        feketeCost_tendsto G _
      apply le_of_tendsto_of_tendsto hsub hrhs
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hceil_eq : ∀ p : WirePair V,
          Nat.ceil ((((m * (n + 1) : ℕ) : ℝ)) * posPart x p) =
            Nat.ceil ((m : ℝ) * posPart (((n + 1 : ℕ) : ℝ) • x) p) := by
        intro p
        congr 1
        dsimp only [posPart, Pi.smul_apply, smul_eq_mul]
        rw [Nat.cast_mul, mul_assoc,
          mul_max_of_nonneg (x p) 0 (Nat.cast_nonneg (n + 1)), mul_zero]
      simp_rw [hceil_eq]
      have hdiv : ((n + 1 : ℕ) : ℝ) *
          (optimalCost G (fun p => Nat.ceil ((m : ℝ) * posPart (((n + 1 : ℕ) : ℝ) • x) p)) /
            ((m * (n + 1) : ℕ) : ℝ)) =
          optimalCost G (fun p => Nat.ceil ((m : ℝ) * posPart (((n + 1 : ℕ) : ℝ) • x) p)) /
            (m : ℝ) := by
        rw [Nat.cast_mul]
        field_simp [ne_of_gt hm_pos, (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnpos))]
      exact le_of_eq hdiv
    exact le_antisymm hup hdown

theorem feketeCost_smul {V : Type} [Fintype V]
    (G : SupplyGraph V) {t : ℝ} (ht : 0 ≤ t) (x : WirePair V → ℝ) :
    feketeCost G (t • x) = t * feketeCost G x := by
  classical
  have hrat : ∀ (a : ℕ) (b : ℕ+),
      feketeCost G (((a : ℝ) / (b : ℝ)) • x) = ((a : ℝ) / (b : ℝ)) * feketeCost G x := by
    intro a b
    have hb : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr b.pos
    have h1 := feketeCost_smul_nat G b (((a : ℝ) / (b : ℝ)) • x)
    have hsmul : ((b : ℕ) : ℝ) • (((a : ℝ) / (b : ℝ)) • x) = ((a : ℝ)) • x := by
      rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hb)]
    rw [hsmul, feketeCost_smul_nat] at h1
    have := h1.symm
    have heq : (a : ℝ) * feketeCost G x = (b : ℝ) * (((a : ℝ) / (b : ℝ)) * feketeCost G x) := by
      field_simp [ne_of_gt hb]
    nlinarith
  obtain ⟨C, _, hLip⟩ := feketeCost_lipschitz G
  let seq : ℕ → ℝ := fun n => ((Nat.floor (((n + 1 : ℕ) : ℝ) * t) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hseq_t : Filter.Tendsto seq Filter.atTop (nhds t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hfl1 : (Nat.floor (((n + 1 : ℕ) : ℝ) * t) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t :=
      Nat.floor_le (mul_nonneg (le_of_lt hn1) ht)
    have hfl2 : ((n + 1 : ℕ) : ℝ) * t < (Nat.floor (((n + 1 : ℕ) : ℝ) * t) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle : seq n ≤ t := by
      dsimp only [seq]
      rw [div_le_iff₀ hn1]
      linarith [hfl1]
    have hlt : t - seq n < 1 / ((n + 1 : ℕ) : ℝ) := by
      dsimp only [seq]
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn1]
      linarith [hfl2]
    have hinv : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hn1]
      have hNlt : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
      have h1lt : 1 / ε < ((n + 1 : ℕ) : ℝ) := lt_trans hN hNlt
      calc (1 : ℝ) = ε * (1 / ε) := by field_simp [ne_of_gt hε]
        _ < ε * ((n + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left h1lt hε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hL : Filter.Tendsto (fun n : ℕ => feketeCost G (seq n • x)) Filter.atTop
      (nhds (feketeCost G (t • x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let S := ∑ p : WirePair V, |x p|
    have hS : 0 ≤ S := Finset.sum_nonneg fun p _ => abs_nonneg _
    have hCS_pos : 0 < C * S + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_t (ε / (C * S + 1)) (div_pos hε hCS_pos)
    refine ⟨N, fun n hn => ?_⟩
    have hdist := hN n hn
    have hlip := hLip (seq n • x) (t • x)
    have hsum : ∑ p : WirePair V, |(seq n • x) p - (t • x) p| = |seq n - t| * S := by
      calc ∑ p : WirePair V, |seq n * x p - t * x p|
          = ∑ p : WirePair V, |seq n - t| * |x p| := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← sub_mul, abs_mul]
        _ = |seq n - t| * S := by rw [← Finset.mul_sum]
    rw [Real.dist_eq] at hdist ⊢
    calc |feketeCost G (seq n • x) - feketeCost G (t • x)|
        ≤ C * (|seq n - t| * S) := hsum ▸ hlip
      _ = |seq n - t| * (C * S) := by ring
      _ ≤ |seq n - t| * (C * S + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (C * S + 1)) * (C * S + 1) := mul_lt_mul_of_pos_right hdist hCS_pos
      _ = ε := by field_simp [ne_of_gt hCS_pos]
  have hR : Filter.Tendsto (fun n : ℕ => feketeCost G (seq n • x)) Filter.atTop
      (nhds (t * feketeCost G x)) := by
    have hfeq : ∀ n : ℕ, feketeCost G (seq n • x) = seq n * feketeCost G x := fun n =>
      hrat (Nat.floor (((n + 1 : ℕ) : ℝ) * t)) ⟨n + 1, Nat.succ_pos n⟩
    simp_rw [hfeq]
    exact hseq_t.mul_const _
  exact tendsto_nhds_unique hL hR

/-! ### Tensor Powers and Supply-Graph Composition -/

/-- `n`-fold tensor power of a `WireImpl G D`, implementing `n • D` with `I.k ^ n` terms. -/
noncomputable def wireImplPow {V : Type} [Fintype V] {G : SupplyGraph V} {D : WirePair V → ℕ}
    (I : WireImpl G D) : ∀ n : ℕ, WireImpl G (n • D)
  | 0 => wireImplPin (fun _ => by simp) (wireImplZero G)
  | n + 1 =>
    wireImplPin (fun p => le_of_eq (congrFun (succ_nsmul' D n) p))
      (wireImplConcat I (wireImplPow I n))

/-- Equivalence indexing the terms of `wireImplPow I n` by tuples `w : Fin n → Fin I.k` whose
supply vectors equal `∑ r : Fin n, (I.terms (w r)).sup`. -/
theorem wireImplPow_equiv {V : Type} [Fintype V] {G : SupplyGraph V} {D : WirePair V → ℕ}
    (I : WireImpl G D) :
    ∀ n : ℕ, ∃ e : Fin (wireImplPow I n).k ≃ (Fin n → Fin I.k),
      ∀ w : Fin n → Fin I.k,
        ((wireImplPow I n).terms (e.symm w)).sup = ∑ r : Fin n, (I.terms (w r)).sup
  | 0 => by
    have hcard : (wireImplPow I 0).k = 1 := rfl
    let e0 : Fin (wireImplPow I 0).k ≃ (Fin 0 → Fin I.k) :=
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => ⟨0, by rw [hcard]; exact one_pos⟩
        left_inv := fun j => Fin.ext (by have hj : j.val < 1 := hcard ▸ j.isLt; omega)
        right_inv := fun _ => funext fun i => Fin.elim0 i }
    refine ⟨e0, ?_⟩
    intro w
    change ((wireImplZero G).terms ⟨0, (wireImplZero G).k_pos⟩).sup = _
    simp [wireImplZero]
  | n + 1 => by
    obtain ⟨en, hn⟩ := wireImplPow_equiv I n
    let eConcat : Fin (I.k * (wireImplPow I n).k) ≃ Fin I.k × (Fin n → Fin I.k) :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) en)
    let eCons : Fin I.k × (Fin n → Fin I.k) ≃ (Fin (n + 1) → Fin I.k) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, Fin.tail w)
        left_inv := fun p => by dsimp only; exact Prod.ext (by simp) (by simp)
        right_inv := fun w => Fin.cons_self_tail w }
    refine ⟨eConcat.trans eCons, fun w => ?_⟩
    have hsymm : (eConcat.trans eCons).symm w =
        finProdFinEquiv (w 0, en.symm (Fin.tail w)) := by
      dsimp only [eConcat, eCons, Equiv.symm_trans_apply, Equiv.symm_symm]
      simp [Equiv.prodCongr_symm]
    change ((wireImplConcat I (wireImplPow I n)).terms ((eConcat.trans eCons).symm w)).sup = _
    rw [hsymm]
    dsimp only [wireImplConcat]
    rw [Equiv.symm_apply_apply]
    dsimp only [wireTermConcat]
    rw [hn (Fin.tail w), Fin.sum_univ_succ]
    rfl

/-- Constant demand assignment on `V` matching `(p : WirePair V) → Fin (2 ^ S p)` on both ends
of each pair. -/
def constDem {V : Type} {S : WirePair V → ℕ}
    (z : (p : WirePair V) → Fin (2 ^ S p)) : DemAssign V S :=
  fun p _ _ => z p

theorem constDem_injective {V : Type} {S : WirePair V → ℕ} :
    Function.Injective (constDem (V := V) (S := S)) := by
  intro z₁ z₂ h
  funext p
  rcases wirePair_exists_endpoints p with ⟨u, v, _, hp⟩
  have hu : u ∈ p.1 := by rw [hp]; exact Sym2.mem_mk_left u v
  exact congrFun (congrFun (congrFun h p) u) hu

theorem sum_constDem_eq_sum_demAssign {V : Type} [Fintype V] [DecidableEq V]
    (S : WirePair V → ℕ) (F : DemAssign V S → ZMod 2) :
    ∑ z : (p : WirePair V) → Fin (2 ^ S p), F (constDem z) =
      ∑ zdem : DemAssign V S, wireArray V S zdem * F zdem := by
  classical
  have hwa : ∀ zdem : DemAssign V S,
      wireArray V S zdem * F zdem =
        if zdem ∈ Set.range (constDem (V := V) (S := S)) then F zdem else 0 := by
    intro zdem
    unfold wireArray
    have hiff : (∀ p u v hu hv, zdem p u hu = zdem p v hv) ↔
        zdem ∈ Set.range (constDem (V := V) (S := S)) := by
      constructor
      · intro h
        let u (p : WirePair V) : V := (wirePair_exists_endpoints p).choose
        have hu (p : WirePair V) : u p ∈ p.1 :=
          (wirePair_exists_endpoints p).choose_spec.choose_spec.2.symm ▸ Sym2.mem_mk_left _ _
        refine ⟨fun p => zdem p (u p) (hu p), ?_⟩
        funext p v hv
        exact h p (u p) v (hu p) hv
      · rintro ⟨z, rfl⟩ p u v hu hv
        rfl
    by_cases h : ∀ p u v hu hv, zdem p u hu = zdem p v hv
    · rw [if_pos h, if_pos (hiff.mp h), one_mul]
    · rw [if_neg h, if_neg (fun hz => h (hiff.mpr hz)), zero_mul]
  simp_rw [hwa, ← Finset.sum_filter]
  refine Finset.sum_bij
    (s := (Finset.univ : Finset ((p : WirePair V) → Fin (2 ^ S p))))
    (t := Finset.univ.filter fun zdem : DemAssign V S =>
      zdem ∈ Set.range (constDem (V := V) (S := S)))
    (f := fun z => F (constDem z)) (g := F)
    (fun z _ => constDem z) ?_ (fun _ _ _ _ h => constDem_injective h)
    ?_ (fun _ _ => rfl)
  · intro z _
    simp
  · intro zdem hzdem
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_range, true_and] at hzdem
    rcases hzdem with ⟨z, rfl⟩
    exact ⟨z, Finset.mem_univ z, rfl⟩

/-- Swap equivalence `DemAssign V S ≃ ((v : V) → LocalDem V S v)`. -/
def demAssignLocalEquiv (V : Type) (S : WirePair V → ℕ) :
    DemAssign V S ≃ ((v : V) → LocalDem V S v) where
  toFun z v p hv := z p v hv
  invFun z p v hv := z v p hv
  left_inv _ := rfl
  right_inv _ := rfl

/-- Compose a complete-graph implementation `I` of `D` with arbitrary implementations `K j` on
supply graph `G` of each intermediate supply `(I.terms j).sup`, producing a `WireImpl G D`. -/
noncomputable def wireImpl_compose_complete {V : Type} [Fintype V] [DecidableEq V]
    {G : SupplyGraph V} {D : WirePair V → ℕ}
    (I : WireImpl (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D)
    (K : (j : Fin I.k) → WireImpl G (I.terms j).sup) :
    WireImpl G D :=
  let eIdx := (Fintype.equivFin ((j : Fin I.k) × Fin (K j).k)).symm
  { k := Fintype.card ((j : Fin I.k) × Fin (K j).k)
    k_pos := Fintype.card_pos_iff.mpr ⟨⟨⟨0, I.k_pos⟩, ⟨0, (K ⟨0, I.k_pos⟩).k_pos⟩⟩⟩
    terms := fun idx =>
      let jr := eIdx idx
      { sup := ((K jr.1).terms jr.2).sup
        localMap := fun v xdem ysup =>
          ∑ zloc : LocalDem V (I.terms jr.1).sup v,
            (I.terms jr.1).localMap v xdem zloc *
              ((K jr.1).terms jr.2).localMap v zloc ysup }
    correct := fun x => by
      have hre : (∑ idx : Fin (Fintype.card ((j : Fin I.k) × Fin (K j).k)),
          ({ sup := ((K (eIdx idx).1).terms (eIdx idx).2).sup
             localMap := fun v xdem ysup =>
               ∑ zloc : LocalDem V (I.terms (eIdx idx).1).sup v,
                 (I.terms (eIdx idx).1).localMap v xdem zloc *
                   ((K (eIdx idx).1).terms (eIdx idx).2).localMap v zloc ysup } :
            WireTerm G D).eval x) =
          ∑ jr : (j : Fin I.k) × Fin (K j).k,
            ∑ y : (e : G.E) → Fin (2 ^ ((K jr.1).terms jr.2).sup e),
              ∏ v : V, ∑ zloc : LocalDem V (I.terms jr.1).sup v,
                (I.terms jr.1).localMap v (fun p hv => x p v hv) zloc *
                  ((K jr.1).terms jr.2).localMap v zloc (fun e _ => y e) := by
        exact (Fintype.sum_equiv eIdx _ _ (fun _ => rfl))
      change (∑ idx : _, _) = wireArray V D x
      rw [hre, Fintype.sum_sigma]
      have hterm : ∀ (j : Fin I.k) (r : Fin (K j).k),
          (∑ y : (e : G.E) → Fin (2 ^ ((K j).terms r).sup e),
            ∏ v : V, ∑ zloc : LocalDem V (I.terms j).sup v,
              (I.terms j).localMap v (fun p hv => x p v hv) zloc *
                ((K j).terms r).localMap v zloc (fun e _ => y e)) =
          ∑ zdem : DemAssign V (I.terms j).sup,
            ((K j).terms r).eval zdem *
              ∏ v : V, (I.terms j).localMap v (fun p hv => x p v hv)
                (fun p hv => zdem p v hv) := by
        intro j r
        have hprod : ∀ y : (e : G.E) → Fin (2 ^ ((K j).terms r).sup e),
            (∏ v : V, ∑ zloc : LocalDem V (I.terms j).sup v,
              (I.terms j).localMap v (fun p hv => x p v hv) zloc *
                ((K j).terms r).localMap v zloc (fun e _ => y e)) =
            ∑ zdem : DemAssign V (I.terms j).sup,
              (∏ v : V, ((K j).terms r).localMap v (fun p hv => zdem p v hv) (fun e _ => y e)) *
                ∏ v : V, (I.terms j).localMap v (fun p hv => x p v hv)
                  (fun p hv => zdem p v hv) := by
          intro y
          rw [Fintype.prod_sum]
          rw [Fintype.sum_equiv (demAssignLocalEquiv V (I.terms j).sup).symm
            (fun zloc => ∏ v : V,
              (I.terms j).localMap v (fun p hv => x p v hv) (zloc v) *
                ((K j).terms r).localMap v (zloc v) (fun e _ => y e))
            (fun zdem =>
              (∏ v : V, ((K j).terms r).localMap v (fun p hv => zdem p v hv) (fun e _ => y e)) *
                ∏ v : V, (I.terms j).localMap v (fun p hv => x p v hv)
                  (fun p hv => zdem p v hv))
            (fun zloc => by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun v _ => mul_comm _ _)]
        simp_rw [hprod, Finset.sum_comm (s := Finset.univ)
          (t := Finset.univ (α := DemAssign V (I.terms j).sup))]
        refine Finset.sum_congr rfl fun zdem _ => ?_
        rw [← Finset.sum_mul]
        rfl
      simp_rw [hterm]
      have hj : ∀ j : Fin I.k,
          (∑ r : Fin (K j).k, ∑ zdem : DemAssign V (I.terms j).sup,
            ((K j).terms r).eval zdem *
              ∏ v : V, (I.terms j).localMap v (fun p hv => x p v hv)
                (fun p hv => zdem p v hv)) =
          (I.terms j).eval x := by
        intro j
        rw [Finset.sum_comm]
        have hK : ∀ zdem : DemAssign V (I.terms j).sup,
            (∑ r : Fin (K j).k, ((K j).terms r).eval zdem *
              ∏ v : V, (I.terms j).localMap v (fun p hv => x p v hv)
                (fun p hv => zdem p v hv)) =
            wireArray V (I.terms j).sup zdem *
              ∏ v : V, (I.terms j).localMap v (fun p hv => x p v hv)
                (fun p hv => zdem p v hv) := by
          intro zdem
          rw [← Finset.sum_mul, (K j).correct zdem]
        simp_rw [hK]
        rw [← sum_constDem_eq_sum_demAssign (I.terms j).sup
          (fun zdem => ∏ v : V, (I.terms j).localMap v (fun p hv => x p v hv)
            (fun p hv => zdem p v hv))]
        rfl
      simp_rw [hj]
      exact I.correct x }

theorem wireImpl_compose_complete_cost {V : Type} [Fintype V] [DecidableEq V]
    {G : SupplyGraph V} {D : WirePair V → ℕ}
    (I : WireImpl (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D)
    (K : (j : Fin I.k) → WireImpl G (I.terms j).sup) :
    (wireImpl_compose_complete I K).cost =
      Real.logb 2 (∑ j : Fin I.k, (2 : ℝ) ^ (K j).cost) := by
  unfold WireImpl.cost wireImpl_compose_complete
  congr 1
  let eIdx := (Fintype.equivFin ((j : Fin I.k) × Fin (K j).k)).symm
  calc ∑ idx : Fin (Fintype.card ((j : Fin I.k) × Fin (K j).k)),
        (2 : ℝ) ^ (∑ e : G.E, G.price e * (((K (eIdx idx).1).terms (eIdx idx).2).sup e : ℝ))
      = ∑ jr : (j : Fin I.k) × Fin (K j).k,
          (2 : ℝ) ^ (∑ e : G.E, G.price e * (((K jr.1).terms jr.2).sup e : ℝ)) :=
        Fintype.sum_equiv eIdx _ _ (fun _ => rfl)
    _ = ∑ j : Fin I.k, ∑ r : Fin (K j).k,
          (2 : ℝ) ^ (∑ e : G.E, G.price e * (((K j).terms r).sup e : ℝ)) :=
        Fintype.sum_sigma _
    _ = ∑ j : Fin I.k, (2 : ℝ) ^ (K j).cost := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpos : 0 < ∑ r : Fin (K j).k,
            (2 : ℝ) ^ (∑ e : G.E, G.price e * (((K j).terms r).sup e : ℝ)) := by
          have hr0 : Fin (K j).k := ⟨0, (K j).k_pos⟩
          exact Finset.sum_pos (fun _ _ => by positivity) ⟨hr0, Finset.mem_univ hr0⟩
        exact (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm

/-- Eq. (2) (`geometry.md §1`): Fekete subadditive limit `g` satisfies
`g(D) ≤ log₂ ∑_j 2^(g(S_j))` for every complete-graph wire implementation `D <- (S_1, ..., S_k)`. -/
theorem feketeCost_wireImpl_eq2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (D : WirePair V → ℕ) {k : ℕ} (S : Fin k → WirePair V → ℕ)
    (himpl : IsCompleteWireImpl V D S) :
    feketeCost G (fun p => (D p : ℝ)) ≤
      Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ feketeCost G (fun p => (S j p : ℝ))) := by
  rcases himpl with ⟨I, hI, hIS⟩
  have hk_pos : 0 < k := hI ▸ I.k_pos
  -- Choose `WireImpl G (S j)` once for each `j`
  choose J hJ using fun j : Fin k => exists_wireImpl_linear_bound G (S j)
  let C_tail : ℕ → ℝ := fun m => ∑ j : Fin k, (m : ℝ) * (J j).cost
  -- Show for `m : ℕ+` and `K j : WireImpl G ((m : ℕ) • S j)` that
  -- `g(D) ≤ log₂ ∑ 2^((K j).cost / m)`
  have hstep : ∀ (m : ℕ+) (K : (j : Fin k) → WireImpl G ((m : ℕ) • S j)),
      feketeCost G (fun p => (D p : ℝ)) ≤
        Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))) := by
    intro m K
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
    have hbound : ∀ n : ℕ, 0 < n →
        optimalCost G (n • D) / (n : ℝ) ≤
          C_tail m / (n : ℝ) + Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      let In := wireImplPow I n
      obtain ⟨en, hen⟩ := wireImplPow_equiv I n
      -- Build a `WireImpl G ((In.terms i).sup)` for each `i : Fin In.k`
      have htermImpl : ∀ i : Fin In.k, ∃ Ki : WireImpl G (In.terms i).sup,
          Ki.cost ≤ ∑ j : Fin k,
            (((Finset.univ.filter fun r : Fin n => Fin.cast hI (en i r) = j).card / (m : ℕ) : ℕ) :
              ℝ) * (K j).cost + C_tail m := by
        intro i
        let w : Fin n → Fin k := fun r => Fin.cast hI (en i r)
        let ν : Fin k → ℕ := fun j => (Finset.univ.filter fun r : Fin n => w r = j).card
        have hi_symm : In.terms i = In.terms (en.symm (en i)) := by rw [Equiv.symm_apply_apply]
        have hsup_eq : (In.terms i).sup = ∑ j : Fin k, ν j • S j := by
          ext p
          have h1 : (In.terms i).sup p = ∑ r : Fin n, (I.terms (en i r)).sup p := by
            have h0 : (In.terms i).sup = ∑ r : Fin n, (I.terms (en i r)).sup := by
              rw [← hen (en i)]
              exact congrArg WireTerm.sup hi_symm
            simpa [Finset.sum_apply] using congrFun h0 p
          rw [h1]
          have hIr : ∀ r : Fin n, (I.terms (en i r)).sup p = S (w r) p := fun r =>
            congrFun (by simpa [w] using hIS (Fin.cast hI (en i r))) p
          simp_rw [hIr]
          have hfib : (∑ r : Fin n, S (w r) p) =
              ∑ j : Fin k, ∑ _r ∈ Finset.univ.filter (fun r => w r = j), S j p := by
            calc ∑ r : Fin n, S (w r) p
                = ∑ r : Fin n, ∑ j : Fin k, (if w r = j then S (w r) p else 0) :=
                  Finset.sum_congr rfl fun r _ => by simp
              _ = ∑ j : Fin k, ∑ r : Fin n, (if w r = j then S (w r) p else 0) := Finset.sum_comm
              _ = ∑ j : Fin k, ∑ r ∈ Finset.univ.filter (fun r => w r = j), S (w r) p :=
                  Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
              _ = ∑ j : Fin k, ∑ _r ∈ Finset.univ.filter (fun r => w r = j), S j p :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => by
                    rw [(Finset.mem_filter.mp hr).2]
          rw [hfib]
          simp_rw [Finset.sum_const, nsmul_eq_mul]
          exact (Finset.sum_apply p Finset.univ (fun j : Fin k => ν j • S j)).symm
        have hparts : ∀ j : Fin k,
            ν j • S j = (ν j / (m : ℕ)) • ((m : ℕ) • S j) + (ν j % (m : ℕ)) • S j := by
          intro j
          rw [← mul_smul, ← add_smul, mul_comm (ν j / (m : ℕ)) (m : ℕ), Nat.div_add_mod]
        have hsplit : (In.terms i).sup =
            (∑ j : Fin k, (ν j / (m : ℕ)) • ((m : ℕ) • S j)) +
            (∑ j : Fin k, (ν j % (m : ℕ)) • S j) := by
          rw [hsup_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => hparts j
        have hfin_pow : ∀ {A : WirePair V → ℕ} (L : WireImpl G A) (c : ℕ),
            ∃ Lc : WireImpl G (c • A), Lc.cost = (c : ℝ) * L.cost := by
          intro A L c
          induction c with
          | zero =>
            have hz : (0 : ℕ) • A = 0 := zero_nsmul A
            rw [hz]
            refine ⟨wireImplZero G, ?_⟩
            rw [wireImplZero_cost, Nat.cast_zero, zero_mul]
          | succ c ih =>
            rcases ih with ⟨Lc, hLc⟩
            refine ⟨wireImplPin (fun p => le_of_eq (congrFun (succ_nsmul A c) p))
              (wireImplConcat Lc L), ?_⟩
            change (wireImplConcat Lc L).cost = _
            rw [wireImplConcat_cost, hLc, Nat.cast_succ, add_mul, one_mul]
        have hfin_sum : ∀ {B : Fin k → WirePair V → ℕ} (L : (j : Fin k) → WireImpl G (B j)),
            ∃ Ls : WireImpl G (∑ j : Fin k, B j), Ls.cost ≤ ∑ j : Fin k, (L j).cost := by
          intro B L
          have hind : ∀ s : Finset (Fin k),
              ∃ Ls : WireImpl G (∑ j ∈ s, B j), Ls.cost ≤ ∑ j ∈ s, (L j).cost := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty]
              refine ⟨wireImplZero G, ?_⟩
              rw [wireImplZero_cost, Finset.sum_empty]
            | @insert a s ha ih =>
              rcases ih with ⟨Ls, hLs⟩
              refine ⟨wireImplPin (fun p => le_of_eq (by rw [Finset.sum_insert ha]))
                (wireImplConcat (L a) Ls), ?_⟩
              change (wireImplConcat (L a) Ls).cost ≤ _
              rw [wireImplConcat_cost, Finset.sum_insert ha]
              linarith
          exact hind Finset.univ
        choose K1 hK1 using fun j : Fin k => hfin_pow (K j) (ν j / (m : ℕ))
        choose K2 hK2 using fun j : Fin k => hfin_pow (J j) (ν j % (m : ℕ))
        obtain ⟨L1, hL1⟩ := hfin_sum K1
        obtain ⟨L2, hL2⟩ := hfin_sum K2
        refine ⟨wireImplPin (fun p => le_of_eq (congrFun hsplit p)) (wireImplConcat L1 L2), ?_⟩
        change (wireImplConcat L1 L2).cost ≤ _
        rw [wireImplConcat_cost]
        have hL1' : L1.cost ≤ ∑ j : Fin k, ((ν j / (m : ℕ) : ℕ) : ℝ) * (K j).cost := by
          simpa [hK1] using hL1
        have hL2' : L2.cost ≤ C_tail m := by
          refine le_trans hL2 ?_
          simp_rw [hK2]
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast le_of_lt (Nat.mod_lt (ν j) m.pos)) (J j).cost_nonneg
        linarith
      choose Ki hKi using htermImpl
      let comp := wireImpl_compose_complete In Ki
      have hcomp_le : optimalCost G (n • D) ≤ comp.cost := optimalCost_le_cost comp
      have hKi_bound : ∀ i : Fin In.k,
          (Ki i).cost ≤
            C_tail m + ∑ r : Fin n, (K (Fin.cast hI (en i r))).cost / (m : ℝ) := by
        intro i
        let w : Fin n → Fin k := fun r => Fin.cast hI (en i r)
        let ν : Fin k → ℕ := fun j => (Finset.univ.filter fun r : Fin n => w r = j).card
        have hdiv : ∀ j : Fin k,
            ((ν j / (m : ℕ) : ℕ) : ℝ) * (K j).cost ≤
              (ν j : ℝ) * ((K j).cost / (m : ℝ)) := by
          intro j
          have hqm : ((ν j / (m : ℕ) : ℕ) : ℝ) ≤ (ν j : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hm_pos]
            exact_mod_cast Nat.div_mul_le_self (ν j) (m : ℕ)
          have h0 : ((ν j / (m : ℕ) : ℕ) : ℝ) * (K j).cost ≤
              ((ν j : ℝ) / (m : ℝ)) * (K j).cost :=
            mul_le_mul_of_nonneg_right hqm (K j).cost_nonneg
          linarith [show ((ν j : ℝ) / (m : ℝ)) * (K j).cost =
            (ν j : ℝ) * ((K j).cost / (m : ℝ)) by ring]
        have hsum_j : (∑ j : Fin k, ((ν j / (m : ℕ) : ℕ) : ℝ) * (K j).cost) ≤
            ∑ j : Fin k, (ν j : ℝ) * ((K j).cost / (m : ℝ)) :=
          Finset.sum_le_sum fun j _ => hdiv j
        have hfib : (∑ r : Fin n, (K (w r)).cost / (m : ℝ)) =
            ∑ j : Fin k, (ν j : ℝ) * ((K j).cost / (m : ℝ)) := by
          have h1 : (∑ r : Fin n, (K (w r)).cost / (m : ℝ)) =
              ∑ j : Fin k, ∑ _r ∈ Finset.univ.filter (fun r => w r = j),
                (K j).cost / (m : ℝ) := by
              calc ∑ r : Fin n, (K (w r)).cost / (m : ℝ)
                  = ∑ r : Fin n, ∑ j : Fin k,
                      (if w r = j then (K (w r)).cost / (m : ℝ) else 0) :=
                    Finset.sum_congr rfl fun r _ => by simp
                _ = ∑ j : Fin k, ∑ r : Fin n,
                      (if w r = j then (K (w r)).cost / (m : ℝ) else 0) := Finset.sum_comm
                _ = ∑ j : Fin k, ∑ r ∈ Finset.univ.filter (fun r => w r = j),
                      (K (w r)).cost / (m : ℝ) :=
                    Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
                _ = ∑ j : Fin k, ∑ _r ∈ Finset.univ.filter (fun r => w r = j),
                      (K j).cost / (m : ℝ) :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => by
                      rw [(Finset.mem_filter.mp hr).2]
          rw [h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
        linarith [hKi i]
      have hsum_rpow : (∑ i : Fin In.k, (2 : ℝ) ^ (Ki i).cost) ≤
          (2 : ℝ) ^ C_tail m * (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))) ^ n := by
        have h1 : (∑ i : Fin In.k, (2 : ℝ) ^ (Ki i).cost) ≤
            ∑ i : Fin In.k,
              (2 : ℝ) ^ (C_tail m + ∑ r : Fin n, (K (Fin.cast hI (en i r))).cost / (m : ℝ)) := by
          apply Finset.sum_le_sum
          intro i _
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hKi_bound i)
        have h2 : (∑ i : Fin In.k,
              (2 : ℝ) ^ (C_tail m + ∑ r : Fin n, (K (Fin.cast hI (en i r))).cost / (m : ℝ))) =
            (2 : ℝ) ^ C_tail m * ∑ w : Fin n → Fin k,
              ∏ r : Fin n, (2 : ℝ) ^ ((K (w r)).cost / (m : ℝ)) := by
          let eTotal : Fin In.k ≃ (Fin n → Fin k) :=
            en.trans (Equiv.piCongrRight fun _ => finCongr hI)
          rw [Fintype.sum_equiv eTotal
            (fun i => (2 : ℝ) ^ (C_tail m + ∑ r : Fin n, (K (Fin.cast hI (en i r))).cost / (m : ℝ)))
            (fun w => (2 : ℝ) ^ (C_tail m + ∑ r : Fin n, (K (w r)).cost / (m : ℝ)))
            (fun _ => rfl)]
          simp_rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.mul_sum]
        have h3 : (∑ w : Fin n → Fin k, ∏ r : Fin n, (2 : ℝ) ^ ((K (w r)).cost / (m : ℝ))) =
            (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))) ^ n := by
          rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin k) => (2 : ℝ) ^ ((K j).cost / (m : ℝ)))]
          simp
        calc ∑ i : Fin In.k, (2 : ℝ) ^ (Ki i).cost
            ≤ _ := h1
          _ = (2 : ℝ) ^ C_tail m *
                ∑ w : Fin n → Fin k, ∏ r : Fin n, (2 : ℝ) ^ ((K (w r)).cost / (m : ℝ)) := h2
          _ = (2 : ℝ) ^ C_tail m * (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))) ^ n := by
              rw [h3]
      have hcomp_cost : comp.cost ≤
          C_tail m + (n : ℝ) * Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))) := by
        rw [wireImpl_compose_complete_cost]
        have hsum_pos : 0 < ∑ i : Fin In.k, (2 : ℝ) ^ (Ki i).cost := by
          have hi0 : Fin In.k := ⟨0, In.k_pos⟩
          exact Finset.sum_pos (fun _ _ => by positivity) ⟨hi0, Finset.mem_univ hi0⟩
        have hbase_pos : 0 < ∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ)) := by
          have hj0 : Fin k := ⟨0, hk_pos⟩
          exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
        have hlog_mono := Real.logb_le_logb_of_le (b := 2) (by norm_num) hsum_pos hsum_rpow
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hlog_mono
        exact hlog_mono
      rw [div_le_iff₀ hn_pos]
      calc optimalCost G (n • D) ≤ comp.cost := hcomp_le
        _ ≤ C_tail m + (n : ℝ) * Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))) :=
            hcomp_cost
        _ = (C_tail m / (n : ℝ) +
              Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ)))) * (n : ℝ) := by
            field_simp [ne_of_gt hn_pos]
    have hL : Filter.Tendsto (fun n : ℕ => optimalCost G (n • D) / (n : ℝ)) Filter.atTop
        (nhds (feketeCost G (fun p => (D p : ℝ)))) := by
      have hceil_eq : ∀ n : ℕ,
          (fun p : WirePair V => Nat.ceil ((n : ℝ) * posPart (fun q => (D q : ℝ)) p)) =
            n • D := by
        intro n
        ext p
        have hnn : (0 : ℝ) ≤ (D p : ℝ) := Nat.cast_nonneg _
        dsimp only [posPart]
        rw [max_eq_left hnn, ← Nat.cast_mul, Nat.ceil_natCast]; rfl
      simpa [hceil_eq] using feketeCost_tendsto G (fun p => (D p : ℝ))
    have hR : Filter.Tendsto (fun n : ℕ =>
        C_tail m / (n : ℝ) + Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))))
        Filter.atTop (nhds (Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))))) := by
      simpa using ((tendsto_const_nhds (x := C_tail m)).div_atTop
        tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x := Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ)))))
    apply le_of_tendsto_of_tendsto hL hR
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact hbound n hn
  -- Now let `m → ∞` using `optimalCost G (m • S j) / m → g(S j)`
  have hRHS : Filter.Tendsto (fun m : ℕ =>
      Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ (optimalCost G (m • S j) / (m : ℝ))))
      Filter.atTop
      (nhds (Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ feketeCost G (fun p => (S j p : ℝ))))) := by
    have hsum_tendsto : Filter.Tendsto (fun m : ℕ =>
        ∑ j : Fin k, (2 : ℝ) ^ (optimalCost G (m • S j) / (m : ℝ)))
        Filter.atTop (nhds (∑ j : Fin k, (2 : ℝ) ^ feketeCost G (fun p => (S j p : ℝ)))) := by
      refine tendsto_finsetSum Finset.univ fun j _ => ?_
      have hj : Filter.Tendsto (fun m : ℕ => optimalCost G (m • S j) / (m : ℝ))
          Filter.atTop (nhds (feketeCost G (fun p => (S j p : ℝ)))) := by
        have hceil_eq : ∀ m : ℕ,
            (fun p : WirePair V => Nat.ceil ((m : ℝ) * posPart (fun q => (S j q : ℝ)) p)) =
              m • S j := by
          intro m
          ext p
          have hnn : (0 : ℝ) ≤ (S j p : ℝ) := Nat.cast_nonneg _
          dsimp only [posPart]
          rw [max_eq_left hnn, ← Nat.cast_mul, Nat.ceil_natCast]; rfl
        simpa [hceil_eq] using feketeCost_tendsto G (fun p => (S j p : ℝ))
      simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hj)
    have hlim_pos : ∑ j : Fin k, (2 : ℝ) ^ feketeCost G (fun p => (S j p : ℝ)) ≠ 0 := by
      have hj0 : Fin k := ⟨0, hk_pos⟩
      exact ne_of_gt (Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩)
    exact ((Real.continuousAt_log hlim_pos).div_const _).tendsto.comp hsum_tendsto
  -- Sandwich for every `ε > 0` using `ε / 2` on both bounds
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hRHS (ε / 2) (half_pos hε)
  let m : ℕ+ := ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  have hlog_m := hN (max N 1) (le_max_left _ _)
  have hclose : ∀ δ > 0, ∃ K : (j : Fin k) → WireImpl G ((m : ℕ) • S j),
      ∀ j : Fin k, (K j).cost ≤ optimalCost G ((m : ℕ) • S j) + δ := by
    intro δ hδ
    have hex : ∀ j : Fin k, ∃ Kj : WireImpl G ((m : ℕ) • S j),
        Kj.cost ≤ optimalCost G ((m : ℕ) • S j) + δ := by
      intro j
      have hlt : optimalCost G ((m : ℕ) • S j) < optimalCost G ((m : ℕ) • S j) + δ :=
        lt_add_of_pos_right _ hδ
      obtain ⟨c, ⟨Kj, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (optimalCost_nonempty G _) hlt
      exact ⟨Kj, le_of_lt hc⟩
    exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  obtain ⟨K, hK⟩ := hclose ((m : ℝ) * (ε / 2)) (mul_pos hm_pos (half_pos hε))
  have h1 := hstep m K
  have h2 : Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ))) ≤
      Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ (optimalCost G ((m : ℕ) • S j) / (m : ℝ))) + ε / 2 := by
    have hsum_le : ∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ)) ≤
        (2 : ℝ) ^ (ε / 2) *
          ∑ j : Fin k, (2 : ℝ) ^ (optimalCost G ((m : ℕ) • S j) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [div_le_iff₀ hm_pos]
      linarith [hK j, show (ε / 2 + optimalCost G ((m : ℕ) • S j) / (m : ℝ)) * (m : ℝ) =
        optimalCost G ((m : ℕ) • S j) + (m : ℝ) * (ε / 2) by
          field_simp [ne_of_gt hm_pos]; ring]
    have hpos_L : 0 < ∑ j : Fin k, (2 : ℝ) ^ ((K j).cost / (m : ℝ)) := by
      have hj0 : Fin k := ⟨0, hk_pos⟩
      exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_L hsum_le
    have hpos_R : 0 < ∑ j : Fin k, (2 : ℝ) ^ (optimalCost G ((m : ℕ) • S j) / (m : ℝ)) := by
      have hj0 : Fin k := ⟨0, hk_pos⟩
      exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
    rw [Real.logb_mul (by positivity) (ne_of_gt hpos_R),
      Real.logb_rpow (by norm_num) (by norm_num), add_comm] at hlog
    exact hlog
  rw [Real.dist_eq, abs_lt] at hlog_m
  have hm_val : (m : ℕ) = max N 1 := rfl
  rw [← hm_val] at hlog_m
  linarith

/-! ### Shifted Eq. (2), Compact Dual Polyhedron `Q`, and Dual Claim (`geometry.md §1`) -/

/-- Single term of `wireImplSelf A`. -/
noncomputable def wireTermSelf {V : Type} [Fintype V] [DecidableEq V] (A : WirePair V → ℕ) :
    WireTerm (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) A where
  sup := A
  localMap v xdem zsup :=
    letI := Classical.propDecidable
    if ∀ (p : WirePair V) (hv : v ∈ p.1), xdem p hv = zsup p hv then 1 else 0

theorem wireTermSelf_eval {V : Type} [Fintype V] [DecidableEq V]
    (A : WirePair V → ℕ) (x : DemAssign V A) :
    (wireTermSelf A).eval x = wireArray V A x := by
  classical
  unfold WireTerm.eval wireTermSelf
  dsimp only
  have hprod : ∀ z : (p : WirePair V) → Fin (2 ^ A p),
      (∏ v : V, (letI := Classical.propDecidable
        if ∀ (p : WirePair V) (hv : v ∈ p.1), x p v hv = z p then (1 : ZMod 2) else 0)) =
      if ∀ (p : WirePair V) (v : V) (hv : v ∈ p.1), x p v hv = z p then 1 else 0 := by
    intro z
    by_cases hz : ∀ p v hv, x p v hv = z p
    · rw [if_pos hz]
      refine Finset.prod_eq_one fun v _ => ?_
      exact if_pos (fun p hv => hz p v hv)
    · rw [if_neg hz]
      push Not at hz
      rcases hz with ⟨p₀, v₀, hv₀, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      exact if_neg fun h => hne (h p₀ hv₀)
  have heq : (∑ z : (e : (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)).E) →
        Fin (2 ^ A e),
      ∏ v : V, (letI := Classical.propDecidable
        if ∀ (p : WirePair V) (hv : v ∈ p.1), x p v hv = z p then (1 : ZMod 2) else 0)) =
      ∑ z : (p : WirePair V) → Fin (2 ^ A p),
        if ∀ (p : WirePair V) (v : V) (hv : v ∈ p.1), x p v hv = z p then 1 else 0 :=
    Finset.sum_congr rfl fun z _ => hprod z
  rw [heq]
  unfold wireArray
  by_cases hmatch : ∀ p u v hu hv, x p u hu = x p v hv
  · rw [if_pos hmatch]
    let u0 (p : WirePair V) : V := (wirePair_exists_endpoints p).choose
    have hu0 (p : WirePair V) : u0 p ∈ p.1 :=
      (wirePair_exists_endpoints p).choose_spec.choose_spec.2.symm ▸ Sym2.mem_mk_left _ _
    let z0 : (p : WirePair V) → Fin (2 ^ A p) := fun p => x p (u0 p) (hu0 p)
    have hz0 : ∀ p v hv, x p v hv = z0 p := fun p v hv => hmatch p v (u0 p) hv (hu0 p)
    rw [Finset.sum_eq_single z0]
    · exact if_pos hz0
    · intro z _ hne
      rw [if_neg]
      intro hz
      apply hne
      funext p
      exact (hz p (u0 p) (hu0 p)).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hmatch]
    refine Finset.sum_eq_zero fun z _ => if_neg fun hz => hmatch fun p u v hu hv => ?_
    exact (hz p u hu).trans (hz p v hv).symm

/-- Trivial 1-term complete-graph implementation `A <- (A)` of any integer demand vector `A`. -/
noncomputable def wireImplSelf {V : Type} [Fintype V] [DecidableEq V]
    (A : WirePair V → ℕ) :
    WireImpl (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) A where
  k := 1
  k_pos := one_pos
  terms _ := wireTermSelf A
  correct x := by rw [Fin.sum_univ_one]; exact wireTermSelf_eval A x

/-- Shifted eq. (2) (`geometry.md §1`): for every nonnegative real vector `v` and exact complete
wire identity `D <- (S_1, ..., S_k)`, `g(v + D) ≤ log₂ ∑_j 2^(g(v + S_j))`. -/
theorem feketeCost_wireImpl_shifted_eq2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (v : WirePair V → ℝ) (hv : ∀ p, 0 ≤ v p)
    (D : WirePair V → ℕ) {k : ℕ} (S : Fin k → WirePair V → ℕ)
    (himpl : IsCompleteWireImpl V D S) :
    feketeCost G (v + fun p => (D p : ℝ)) ≤
      Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ feketeCost G (v + fun p => (S j p : ℝ))) := by
  rcases himpl with ⟨I, hI, hIS⟩
  have hk_pos : 0 < k := hI ▸ I.k_pos
  let rhs := Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ feketeCost G (v + fun p => (S j p : ℝ)))
  apply le_of_forall_pos_le_add
  intro ε hε
  -- For `δ = ε / 2`, find `M` after which `G(⌈m(v + S_j)⌉) ≤ m (g(v + S_j) + δ)` for all `j`
  have hM_exists : ∃ M : ℕ, 1 ≤ M ∧ ∀ (j : Fin k) (m : ℕ), M ≤ m →
      optimalCost G (fun p => Nat.ceil ((m : ℝ) * (v p + (S j p : ℝ)))) ≤
        (m : ℝ) * (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2) := by
    have hj_bound : ∀ j : Fin k, ∃ Mj : ℕ, 1 ≤ Mj ∧ ∀ m : ℕ, Mj ≤ m →
        optimalCost G (fun p => Nat.ceil ((m : ℝ) * (v p + (S j p : ℝ)))) ≤
          (m : ℝ) * (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2) := by
      intro j
      have ht := feketeCost_tendsto G (v + fun p => (S j p : ℝ))
      have hadd : ∀ p, (v + fun q => (S j q : ℝ)) p = v p + (S j p : ℝ) := fun _ => rfl
      have hpp : posPart (v + fun p => (S j p : ℝ)) = v + fun p => (S j p : ℝ) := by
        ext p
        exact max_eq_left (add_nonneg (hv p) (Nat.cast_nonneg _))
      simp_rw [hpp, hadd] at ht
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (half_pos hε)
      refine ⟨max N 1, le_max_right _ _, fun m hm => ?_⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hm))
      have hd := hN m (le_trans (le_max_left _ _) hm)
      rw [Real.dist_eq, abs_lt] at hd
      rw [← div_le_iff₀' hm_pos]
      linarith
    choose Mf hMf using hj_bound
    refine ⟨(Finset.univ.sup Mf) + 1, by omega, fun j m hm => ?_⟩
    exact (hMf j).2 m (le_trans (le_trans (Finset.le_sup (Finset.mem_univ j)) (Nat.le_succ _)) hm)
  obtain ⟨M, _, hM⟩ := hM_exists
  -- Uniform finite overhead `C0` covering `m < M` and sub-1 tolerances
  let C0 : ℝ :=
    (k : ℝ) * (1 + ∑ j : Fin k, ∑ m ∈ Finset.range M,
      optimalCost G (fun p => Nat.ceil ((m : ℝ) * (v p + (S j p : ℝ)))))
  have hC0_nonneg : 0 ≤ C0 := by
    apply mul_nonneg (Nat.cast_nonneg _)
    apply add_nonneg zero_le_one
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun m _ => optimalCost_nonneg G _
  have hbound : ∀ n : ℕ, 0 < n →
      optimalCost G (fun p => Nat.ceil ((n : ℝ) * (v p + (D p : ℝ)))) / (n : ℝ) ≤
        C0 / (n : ℝ) + ε / 2 + rhs := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let nv : WirePair V → ℕ := fun p => Nat.ceil ((n : ℝ) * v p)
    have hD_split : (fun p => Nat.ceil ((n : ℝ) * (v p + (D p : ℝ)))) = nv + n • D := by
      ext p
      have hnn : 0 ≤ (n : ℝ) * v p := mul_nonneg (le_of_lt hn_pos) (hv p)
      have hadd_nat : Nat.ceil ((n : ℝ) * v p + ((n * D p : ℕ) : ℝ)) =
          Nat.ceil ((n : ℝ) * v p) + n * D p := by
        apply le_antisymm
        · rw [Nat.ceil_le]
          push_cast
          linarith [Nat.le_ceil ((n : ℝ) * v p)]
        · have hle := Nat.le_ceil ((n : ℝ) * v p + ((n * D p : ℕ) : ℝ))
          have hk : ((n * D p : ℕ) : ℝ) ≤
              (Nat.ceil ((n : ℝ) * v p + ((n * D p : ℕ) : ℝ)) : ℝ) := le_trans (by linarith) hle
          have hc : Nat.ceil ((n : ℝ) * v p) ≤
              Nat.ceil ((n : ℝ) * v p + ((n * D p : ℕ) : ℝ)) - n * D p := by
            rw [Nat.ceil_le, Nat.cast_sub (Nat.cast_le.mp hk)]
            linarith
          exact Nat.add_le_of_le_sub (Nat.cast_le.mp hk) hc
      rw [mul_add, ← Nat.cast_mul, hadd_nat]
      rfl
    let In := wireImplConcat (wireImplSelf nv) (wireImplPow I n)
    obtain ⟨en, hen⟩ := wireImplPow_equiv I n
    let eIn : Fin In.k ≃ (Fin n → Fin k) :=
      (finProdFinEquiv.symm.trans
        ({ toFun := fun p => p.2
           invFun := fun j => (⟨0, one_pos⟩, j)
           left_inv := fun p => Prod.ext (Fin.ext (Nat.lt_one_iff.mp p.1.isLt).symm) rfl
           right_inv := fun _ => rfl } : Fin 1 × Fin (wireImplPow I n).k ≃
             Fin (wireImplPow I n).k)).trans
        (en.trans (Equiv.piCongrRight fun _ => finCongr hI))
    have hIn_sup : ∀ i : Fin In.k,
        (In.terms i).sup = nv + ∑ r : Fin n, S (eIn i r) := by
      intro i
      ext (p : WirePair V)
      dsimp only [In, wireImplConcat, eIn, Equiv.trans_apply, Equiv.coe_fn_symm_mk]
      let q := finProdFinEquiv.symm i
      have hq1 : q.1 = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp q.1.isLt)
      have hq2 : ((wireImplPow I n).terms q.2).sup = ∑ r : Fin n, (I.terms (en q.2 r)).sup := by
        have hsym := congrArg (fun j => ((wireImplPow I n).terms j).sup) (en.symm_apply_apply q.2)
        rw [hen (en q.2)] at hsym
        exact hsym.symm
      change ((wireImplSelf nv).terms q.1).sup p + ((wireImplPow I n).terms q.2).sup p = _
      rw [hq1, hq2]
      have hself : ((wireImplSelf nv).terms ⟨0, one_pos⟩).sup p = nv p := rfl
      rw [hself]
      have hIr : ∀ r : Fin n, (I.terms (en q.2 r)).sup p = S (eIn i r) p := fun r => by
        have h := congrFun (hIS (Fin.cast hI (en q.2 r))) p
        have hc : I.terms (Fin.cast hI.symm (Fin.cast hI (en q.2 r))) = I.terms (en q.2 r) :=
          congrArg I.terms (Fin.ext rfl)
        rw [hc] at h
        exact h
      change nv p + (∑ r : Fin n, (I.terms (en q.2 r)).sup) p =
        nv p + (∑ r : Fin n, S (eIn i r)) p
      have hs1 : (∑ r : Fin n, (I.terms (en q.2 r)).sup) p =
          ∑ r : Fin n, (I.terms (en q.2 r)).sup p :=
        Finset.sum_apply p Finset.univ (fun r => (I.terms (en q.2 r)).sup)
      have hs2 : (∑ r : Fin n, S (eIn i r)) p = ∑ r : Fin n, S (eIn i r) p :=
        Finset.sum_apply p Finset.univ (fun r => S (eIn i r))
      rw [hs1, hs2]
      congr 1
      exact Finset.sum_congr rfl fun r _ => hIr r
    -- For each `i`, construct `Ki : WireImpl G ((In.terms i).sup)` from multiplicity groups
    have hterm : ∀ i : Fin In.k, ∃ Ki : WireImpl G (In.terms i).sup,
        Ki.cost ≤ C0 + ∑ r : Fin n, (feketeCost G (v + fun p => (S (eIn i r) p : ℝ)) + ε / 2) := by
      intro i
      let w : Fin n → Fin k := eIn i
      let ν : Fin k → ℕ := fun j => (Finset.univ.filter fun r : Fin n => w r = j).card
      have hν_sum : ∑ j : Fin k, ν j = n := by
        have h1 : ∀ r : Fin n, (∑ j : Fin k, if w r = j then (1 : ℕ) else 0) = 1 :=
          fun r => by simp
        have hcard : ∀ j : Fin k, ν j = ∑ r : Fin n, (if w r = j then (1 : ℕ) else 0) :=
          fun j => by simp only [ν, Finset.card_eq_sum_ones, Finset.sum_filter]
        simp_rw [hcard]
        rw [Finset.sum_comm]
        simp_rw [h1]
        simp
      have hA_le : ∀ p : WirePair V,
          (In.terms i).sup p ≤
            ∑ j : Fin k, Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ))) := by
        intro p
        rw [hIn_sup i]
        dsimp only [Pi.add_apply, nv]
        have hfibS : (∑ r : Fin n, S (w r) p) = ∑ j : Fin k, ν j * S j p := by
          calc ∑ r : Fin n, S (w r) p
              = ∑ r : Fin n, ∑ j : Fin k, (if w r = j then S (w r) p else 0) :=
                Finset.sum_congr rfl fun r _ => by simp
            _ = ∑ j : Fin k, ∑ r : Fin n, (if w r = j then S (w r) p else 0) := Finset.sum_comm
            _ = ∑ j : Fin k, ∑ r ∈ Finset.univ.filter (fun r => w r = j), S (w r) p :=
                Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
            _ = ∑ j : Fin k, ∑ _r ∈ Finset.univ.filter (fun r => w r = j), S j p :=
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => by
                  rw [(Finset.mem_filter.mp hr).2]
            _ = ∑ j : Fin k, ν j * S j p :=
                Finset.sum_congr rfl fun j _ => by rw [Finset.sum_const, nsmul_eq_mul]; rfl
        rw [Finset.sum_apply, hfibS]
        have hnv : (Nat.ceil ((n : ℝ) * v p) : ℝ) < (n : ℝ) * v p + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hn_pos) (hv p))
        have hrhs_le : (n : ℝ) * v p + ∑ j : Fin k, (ν j : ℝ) * (S j p : ℝ) ≤
            ∑ j : Fin k, (Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ))) : ℝ) := by
          have hsum_v : (n : ℝ) * v p = ∑ j : Fin k, (ν j : ℝ) * v p := by
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast hν_sum.symm
          rw [hsum_v, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro j _
          rw [← mul_add]
          exact Nat.le_ceil _
        -- `Nat.ceil (n * v p) + ∑ ν j * S j p = Nat.ceil (n * v p + ∑ ν j * S j p)`
        -- so it suffices that `n * v p + ∑ ν j * S j p ≤ ∑ Nat.ceil (ν j * (v p + S j p))`.
        have hceil_int : (Nat.ceil ((n : ℝ) * v p) : ℕ) + ∑ j : Fin k, ν j * S j p ≤
            ∑ j : Fin k, Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ))) := by
          have hle_real : (n : ℝ) * v p + ((∑ j : Fin k, ν j * S j p : ℕ) : ℝ) ≤
              ((∑ j : Fin k, Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ))) : ℕ) : ℝ) := by
            push_cast
            exact hrhs_le
          have hc := Nat.ceil_le.mpr hle_real
          have hnn : 0 ≤ (n : ℝ) * v p := mul_nonneg (le_of_lt hn_pos) (hv p)
          have hadd_nat : Nat.ceil ((n : ℝ) * v p) + ∑ j : Fin k, ν j * S j p ≤
              Nat.ceil ((n : ℝ) * v p + ((∑ j : Fin k, ν j * S j p : ℕ) : ℝ)) := by
            have hle' := Nat.le_ceil ((n : ℝ) * v p + ((∑ j : Fin k, ν j * S j p : ℕ) : ℝ))
            have hk' : ((∑ j : Fin k, ν j * S j p : ℕ) : ℝ) ≤
                (Nat.ceil ((n : ℝ) * v p + ((∑ j : Fin k, ν j * S j p : ℕ) : ℝ)) : ℝ) :=
              le_trans (by linarith) hle'
            have hsub : Nat.ceil ((n : ℝ) * v p) ≤
                Nat.ceil ((n : ℝ) * v p + ((∑ j : Fin k, ν j * S j p : ℕ) : ℝ)) -
                  ∑ j : Fin k, ν j * S j p := by
              rw [Nat.ceil_le, Nat.cast_sub (Nat.cast_le.mp hk')]
              linarith
            exact Nat.add_le_of_le_sub (Nat.cast_le.mp hk') hsub
          exact le_trans hadd_nat hc
        exact hceil_int
      -- Choose `L j` implementing `fun p => Nat.ceil ((ν j : ℝ) * (v p + S j p))` within `1 / k`
      have hLj : ∀ j : Fin k,
          ∃ L : WireImpl G (fun p => Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ)))),
            L.cost ≤
              optimalCost G (fun p => Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ)))) +
                1 / (k : ℝ) := by
        intro j
        have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        have hlt := lt_add_of_pos_right
          (optimalCost G (fun p => Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ)))))
          (one_div_pos.mpr hk_real)
        obtain ⟨c, ⟨L, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (optimalCost_nonempty G _) hlt
        exact ⟨L, le_of_lt hc⟩
      choose L hL using hLj
      have hfin_sum : ∀ {B : Fin k → WirePair V → ℕ} (F : (j : Fin k) → WireImpl G (B j)),
          ∃ Ls : WireImpl G (∑ j : Fin k, B j), Ls.cost ≤ ∑ j : Fin k, (F j).cost := by
        intro B F
        have hind : ∀ s : Finset (Fin k),
            ∃ Ls : WireImpl G (∑ j ∈ s, B j), Ls.cost ≤ ∑ j ∈ s, (F j).cost := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty]
            refine ⟨wireImplZero G, ?_⟩
            rw [wireImplZero_cost, Finset.sum_empty]
          | @insert a s ha ih =>
            rcases ih with ⟨Ls, hLs⟩
            refine ⟨wireImplPin (fun p => le_of_eq (by rw [Finset.sum_insert ha]))
              (wireImplConcat (F a) Ls), ?_⟩
            change (wireImplConcat (F a) Ls).cost ≤ _
            rw [wireImplConcat_cost, Finset.sum_insert ha]
            linarith
        exact hind Finset.univ
      obtain ⟨Lsum, hLsum⟩ := hfin_sum L
      have hA_le' : ∀ p : WirePair V,
          (In.terms i).sup p ≤
            (∑ j : Fin k, fun q : WirePair V => Nat.ceil ((ν j : ℝ) * (v q + (S j q : ℝ)))) p :=
        fun p => le_trans (hA_le p) (by rw [Finset.sum_apply])
      refine ⟨wireImplPin hA_le' Lsum, ?_⟩
      change Lsum.cost ≤ _
      have hL_tot : Lsum.cost ≤ (∑ j : Fin k,
          optimalCost G (fun p => Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ))))) + 1 := by
        refine le_trans hLsum ?_
        calc ∑ j : Fin k, (L j).cost
            ≤ ∑ j : Fin k, (optimalCost G _ + 1 / (k : ℝ)) := Finset.sum_le_sum fun j _ => hL j
          _ = (∑ j : Fin k, optimalCost G _) + (k : ℝ) * (1 / (k : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
          _ = (∑ j : Fin k, optimalCost G _) + 1 := by
              congr 1
              have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
              field_simp [hk0]
      have hopt_j : ∀ j : Fin k,
          optimalCost G (fun p => Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ)))) ≤
            (ν j : ℝ) * (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2) +
              ∑ m ∈ Finset.range M,
                optimalCost G (fun p => Nat.ceil ((m : ℝ) * (v p + (S j p : ℝ)))) := by
        intro j
        by_cases hMle : M ≤ ν j
        · have h1 := hM j (ν j) hMle
          have h2 : 0 ≤ ∑ m ∈ Finset.range M,
              optimalCost G (fun p => Nat.ceil ((m : ℝ) * (v p + (S j p : ℝ)))) :=
            Finset.sum_nonneg fun m _ => optimalCost_nonneg G _
          linarith
        · have hltM : ν j ∈ Finset.range M := Finset.mem_range.mpr (by omega)
          have h1 := Finset.single_le_sum (f := fun m : ℕ =>
            optimalCost G (fun p => Nat.ceil ((m : ℝ) * (v p + (S j p : ℝ)))))
            (fun m _ => optimalCost_nonneg G _) hltM
          have h2 : 0 ≤ (ν j : ℝ) * (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2) :=
            mul_nonneg (Nat.cast_nonneg _)
              (add_nonneg (feketeCost_nonneg G _) (le_of_lt (half_pos hε)))
          linarith
      have hsum_j : (∑ j : Fin k,
            optimalCost G (fun p => Nat.ceil ((ν j : ℝ) * (v p + (S j p : ℝ))))) + 1 ≤
          C0 + ∑ j : Fin k, (ν j : ℝ) * (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2) := by
        have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
          fun j _ => hopt_j j
        rw [Finset.sum_add_distrib] at hsum1
        have hC_ge : 1 + ∑ j : Fin k, ∑ m ∈ Finset.range M,
            optimalCost G (fun p => Nat.ceil ((m : ℝ) * (v p + (S j p : ℝ)))) ≤ C0 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          dsimp only [C0]
          exact le_mul_of_one_le_left
            (add_nonneg zero_le_one
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => optimalCost_nonneg G _))
            hk1
        linarith
      have hfib_g : (∑ r : Fin n, (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2)) =
          ∑ j : Fin k, (ν j : ℝ) * (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2) := by
        have h1 : (∑ r : Fin n, (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2)) =
            ∑ j : Fin k, ∑ _r ∈ Finset.univ.filter (fun r => w r = j),
              (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2) := by
          calc ∑ r : Fin n, (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2)
              = ∑ r : Fin n, ∑ j : Fin k,
                  (if w r = j then (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2) else 0) :=
                Finset.sum_congr rfl fun r _ => by simp
            _ = ∑ j : Fin k, ∑ r : Fin n,
                  (if w r = j then (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2) else 0) :=
                Finset.sum_comm
            _ = ∑ j : Fin k, ∑ r ∈ Finset.univ.filter (fun r => w r = j),
                  (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2) :=
                Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
            _ = ∑ j : Fin k, ∑ _r ∈ Finset.univ.filter (fun r => w r = j),
                  (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2) :=
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => by
                  rw [(Finset.mem_filter.mp hr).2]
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    choose Ki hKi using hterm
    let comp := wireImpl_compose_complete In Ki
    have hcomp_le :
        optimalCost G (fun p => Nat.ceil ((n : ℝ) * (v p + (D p : ℝ)))) ≤ comp.cost := by
      rw [hD_split]
      exact optimalCost_le_cost comp
    have hsum_rpow : (∑ i : Fin In.k, (2 : ℝ) ^ (Ki i).cost) ≤
        (2 : ℝ) ^ C0 *
          (∑ j : Fin k, (2 : ℝ) ^ (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2)) ^ n := by
      have h1 : (∑ i : Fin In.k, (2 : ℝ) ^ (Ki i).cost) ≤
          ∑ i : Fin In.k, (2 : ℝ) ^ (C0 +
            ∑ r : Fin n, (feketeCost G (v + fun p => (S (eIn i r) p : ℝ)) + ε / 2)) :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_le (by norm_num) (hKi i)
      have h2 : (∑ i : Fin In.k, (2 : ℝ) ^ (C0 +
            ∑ r : Fin n, (feketeCost G (v + fun p => (S (eIn i r) p : ℝ)) + ε / 2))) =
          (2 : ℝ) ^ C0 * ∑ w : Fin n → Fin k,
            ∏ r : Fin n, (2 : ℝ) ^ (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2) := by
        rw [Fintype.sum_equiv eIn
          (fun i => (2 : ℝ) ^ (C0 +
            ∑ r : Fin n, (feketeCost G (v + fun p => (S (eIn i r) p : ℝ)) + ε / 2)))
          (fun w => (2 : ℝ) ^ (C0 +
            ∑ r : Fin n, (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2)))
          (fun _ => rfl)]
        have hr : ∀ w : Fin n → Fin k,
            (2 : ℝ) ^ (C0 + ∑ r : Fin n,
              (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2)) =
            (2 : ℝ) ^ C0 * ∏ r : Fin n,
              (2 : ℝ) ^ (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2) := by
          intro w
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
        simp_rw [hr, ← Finset.mul_sum]
      have h3 : (∑ w : Fin n → Fin k,
            ∏ r : Fin n, (2 : ℝ) ^ (feketeCost G (v + fun p => (S (w r) p : ℝ)) + ε / 2)) =
          (∑ j : Fin k, (2 : ℝ) ^ (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2)) ^ n := by
        rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin k) =>
          (2 : ℝ) ^ (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2))]
        simp
      calc ∑ i : Fin In.k, (2 : ℝ) ^ (Ki i).cost ≤ _ := h1
        _ = (2 : ℝ) ^ C0 * _ := h2
        _ = (2 : ℝ) ^ C0 * _ ^ n := by rw [h3]
    have hcomp_cost : comp.cost ≤ C0 + (n : ℝ) * (ε / 2 + rhs) := by
      rw [wireImpl_compose_complete_cost]
      have hsum_pos : 0 < ∑ i : Fin In.k, (2 : ℝ) ^ (Ki i).cost := by
        have hi0 : Fin In.k := ⟨0, In.k_pos⟩
        exact Finset.sum_pos (fun _ _ => by positivity) ⟨hi0, Finset.mem_univ hi0⟩
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hsum_pos hsum_rpow
      have hbase_pos : 0 <
          ∑ j : Fin k, (2 : ℝ) ^ (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2) := by
        have hj0 : Fin k := ⟨0, hk_pos⟩
        exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
      rw [Real.logb_mul (by positivity) (ne_of_gt (pow_pos hbase_pos n)),
        Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hlog
      have hshift : Real.logb 2
          (∑ j : Fin k, (2 : ℝ) ^ (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2)) =
          ε / 2 + rhs := by
        have hfac : (∑ j : Fin k, (2 : ℝ) ^ (feketeCost G (v + fun p => (S j p : ℝ)) + ε / 2)) =
            (2 : ℝ) ^ (ε / 2) *
              ∑ j : Fin k, (2 : ℝ) ^ feketeCost G (v + fun p => (S j p : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm]
        have hrpos : 0 < ∑ j : Fin k, (2 : ℝ) ^ feketeCost G (v + fun p => (S j p : ℝ)) := by
          have hj0 : Fin k := ⟨0, hk_pos⟩
          exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
        rw [hfac, Real.logb_mul (by positivity) (ne_of_gt hrpos),
          Real.logb_rpow (by norm_num) (by norm_num)]
      rw [hshift] at hlog
      exact hlog
    rw [div_le_iff₀ hn_pos]
    calc optimalCost G _ ≤ comp.cost := hcomp_le
      _ ≤ C0 + (n : ℝ) * (ε / 2 + rhs) := hcomp_cost
      _ = (C0 / (n : ℝ) + ε / 2 + rhs) * (n : ℝ) := by field_simp [ne_of_gt hn_pos]; ring
  have hL : Filter.Tendsto (fun n : ℕ =>
      optimalCost G (fun p => Nat.ceil ((n : ℝ) * (v p + (D p : ℝ)))) / (n : ℝ))
      Filter.atTop (nhds (feketeCost G (v + fun p => (D p : ℝ)))) := by
    have ht := feketeCost_tendsto G (v + fun p => (D p : ℝ))
    have hpp : posPart (v + fun p => (D p : ℝ)) = v + fun p => (D p : ℝ) := by
      ext p
      exact max_eq_left (add_nonneg (hv p) (Nat.cast_nonneg _))
    have hadd_D : ∀ p, (v + fun q => (D q : ℝ)) p = v p + (D p : ℝ) := fun _ => rfl
    simp_rw [hpp, hadd_D] at ht
    exact ht
  have hR : Filter.Tendsto (fun n : ℕ => C0 / (n : ℝ) + ε / 2 + rhs) Filter.atTop
      (nhds (ε / 2 + rhs)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => C0 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (h0.add (tendsto_const_nhds (x := ε / 2))).add (tendsto_const_nhds (x := rhs))
  have hlim : feketeCost G (v + fun p => (D p : ℝ)) ≤ ε / 2 + rhs := by
    apply le_of_tendsto_of_tendsto hL hR
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact hbound n hn
  linarith

/-- Compact dual polyhedron `Q = { p : p · z ≤ g(z) for all z }` (`geometry.md §1`). -/
def dualPolyhedron {V : Type} [Fintype V] [DecidableEq V] (G : SupplyGraph V) :
    Set (WirePair V → ℝ) :=
  { p : WirePair V → ℝ | ∀ z : WirePair V → ℝ, (∑ e : WirePair V, p e * z e) ≤ feketeCost G z }

theorem dualPolyhedron_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SupplyGraph V)
    {p : WirePair V → ℝ} (hp : p ∈ dualPolyhedron G) (e : WirePair V) :
    0 ≤ p e := by
  have h := hp (-Pi.single (M := fun _ => ℝ) e 1)
  have hsum : (∑ q : WirePair V, p q * (-Pi.single (M := fun _ => ℝ) e 1 q)) = -p e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro q _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpp : posPart (-Pi.single (M := fun _ => ℝ) e 1) = 0 := by
    ext q
    by_cases hq : q = e <;> simp [posPart, hq]
  have h0 : feketeCost G (-Pi.single (M := fun _ => ℝ) e 1) = 0 := by
    rw [feketeCost_posPart, hpp]
    have hnat := feketeCost_le_nat G (0 : WirePair V → ℕ)
    rw [optimalCost_zero] at hnat
    have hz : (fun p : WirePair V => (((0 : WirePair V → ℕ) p) : ℝ)) = 0 := by ext p; simp
    rw [hz] at hnat
    exact le_antisymm hnat (feketeCost_nonneg G 0)
  have h' : (∑ q : WirePair V, p q * (-Pi.single (M := fun _ => ℝ) e 1 q)) ≤
      feketeCost G (-Pi.single (M := fun _ => ℝ) e 1) := h
  linarith

theorem dualPolyhedron_le_cost {V : Type} [Fintype V] [DecidableEq V] (G : SupplyGraph V)
    {p : WirePair V → ℝ} (hp : p ∈ dualPolyhedron G) (e : WirePair V) :
    p e ≤ (Classical.choice (exists_wireImpl_pair_one G e)).cost := by
  have h := hp (Pi.single (M := fun _ => ℝ) e 1)
  have hsum : (∑ q : WirePair V, p q * Pi.single (M := fun _ => ℝ) e 1 q) = p e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro q _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlin := feketeCost_linear_bound G (Pi.single (M := fun _ => ℝ) e 1)
  have hlin_eq : (∑ q : WirePair V,
      posPart (Pi.single (M := fun _ => ℝ) e 1) q *
        (Classical.choice (exists_wireImpl_pair_one G q)).cost) =
      (Classical.choice (exists_wireImpl_pair_one G e)).cost := by
    rw [Finset.sum_eq_single e]
    · simp [posPart]
    · intro q _ hne; simp [posPart, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  linarith

theorem isClosed_dualPolyhedron {V : Type} [Fintype V] [DecidableEq V] (G : SupplyGraph V) :
    IsClosed (dualPolyhedron G) := by
  have heq : dualPolyhedron G =
      ⋂ z : WirePair V → ℝ, { p : WirePair V → ℝ | ∑ e : WirePair V, p e * z e ≤ feketeCost G z } :=
    Set.ext fun p => by simp [dualPolyhedron]
  rw [heq]
  apply isClosed_iInter
  intro z
  have hcont : Continuous (fun p : WirePair V → ℝ => ∑ e : WirePair V, p e * z e) :=
    continuous_finsetSum Finset.univ fun e _ => (continuous_apply e).mul continuous_const
  exact isClosed_Iic.preimage hcont

theorem isCompact_dualPolyhedron {V : Type} [Fintype V] [DecidableEq V] (G : SupplyGraph V) :
    IsCompact (dualPolyhedron G) := by
  let C : WirePair V → ℝ := fun e => (Classical.choice (exists_wireImpl_pair_one G e)).cost
  have hsub : dualPolyhedron G ⊆ Set.pi Set.univ (fun e => Set.Icc (0 : ℝ) (C e)) := by
    intro p hp e _
    exact ⟨dualPolyhedron_nonneg G hp e, dualPolyhedron_le_cost G hp e⟩
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun e => isCompact_Icc) (isClosed_dualPolyhedron G) hsub

/-- Supporting linear functional theorem (`geometry.md §1`): for every `x : WirePair V → ℝ`,
using `Geometry.sublinear_extension_step` one dimension at a time yields `p ∈ dualPolyhedron G`
with `p · x = g(x)`. -/
theorem dual_linear_support {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (x : WirePair V → ℝ) :
    ∃ p ∈ dualPolyhedron G, (∑ e : WirePair V, p e * x e) = feketeCost G x := by
  let E := WirePair V → ℝ
  have hx_init : ∃ (W₀ : Submodule ℝ E) (f₀ : W₀ →ₗ[ℝ] ℝ),
      x ∈ W₀ ∧ (∀ h : x ∈ W₀, f₀ ⟨x, h⟩ = feketeCost G x) ∧
      (∀ y : W₀, f₀ y ≤ feketeCost G y.1) := by
    by_cases hx : x = 0
    · refine ⟨⊥, 0, hx ▸ Submodule.zero_mem _, fun _ => ?_, fun y => ?_⟩
      · have h0 : feketeCost G 0 = 0 := by
          have hn := feketeCost_le_nat G (0 : WirePair V → ℕ)
          rw [optimalCost_zero] at hn
          have hz : (fun p : WirePair V => (((0 : WirePair V → ℕ) p) : ℝ)) = 0 := by ext p; simp
          rw [hz] at hn
          exact le_antisymm hn (feketeCost_nonneg G 0)
        simp [hx, h0]
      · exact feketeCost_nonneg G y.1
    · obtain ⟨e₀, he₀⟩ : ∃ e₀ : WirePair V, x e₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      let W₀ : Submodule ℝ E := Submodule.span ℝ {x}
      let f₀ : W₀ →ₗ[ℝ] ℝ :=
        { toFun := fun y => (y.1 e₀ / x e₀) * feketeCost G x
          map_add' := fun y₁ y₂ => by
            rw [Submodule.coe_add, Pi.add_apply, add_div, add_mul]
          map_smul' := fun c y => by
            rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
            simp only [RingHom.id_apply]
            ring }
      refine ⟨W₀, f₀, Submodule.subset_span (Set.mem_singleton x), fun _ => ?_, fun y => ?_⟩
      · change (x e₀ / x e₀) * feketeCost G x = feketeCost G x
        rw [div_self he₀, one_mul]
      · rcases Submodule.mem_span_singleton.mp y.2 with ⟨c, hc⟩
        have hyc : y.1 e₀ / x e₀ = c := by
          have h1 : y.1 e₀ = c * x e₀ := congrFun hc.symm e₀
          rw [h1, mul_div_cancel_right₀ c he₀]
        have hf : f₀ y = c * feketeCost G x := by
          change (y.1 e₀ / x e₀) * feketeCost G x = _
          rw [hyc]
        rw [hf, ← hc]
        rcases le_total 0 c with hc0 | hc0
        · rw [feketeCost_smul G hc0 x]
        · have hleft : c * feketeCost G x ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hc0 (feketeCost_nonneg G x)
          exact le_trans hleft (feketeCost_nonneg G _)
  rcases hx_init with ⟨W₀, f₀, hxW₀, hfx₀, hdom₀⟩
  have hext : ∀ s : Finset (WirePair V),
      ∃ (W : Submodule ℝ E) (f : W →ₗ[ℝ] ℝ),
        (∃ h : x ∈ W, f ⟨x, h⟩ = feketeCost G x) ∧
        (∀ e ∈ s, Pi.single e (1 : ℝ) ∈ W) ∧
        (∀ y : W, f y ≤ feketeCost G y.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨W₀, f₀, ⟨hxW₀, hfx₀ hxW₀⟩, fun _ h => absurd h (by simp), hdom₀⟩
    | @insert a s ha ih =>
      rcases ih with ⟨W, f, ⟨hxW, hfx⟩, hmem, hdom⟩
      let w : E := Pi.single a (1 : ℝ)
      by_cases hw : w ∈ W
      · refine ⟨W, f, ⟨hxW, hfx⟩, fun e he => ?_, hdom⟩
        rcases Finset.mem_insert.mp he with rfl | hes
        · exact hw
        · exact hmem e hes
      · obtain ⟨_, c, hc⟩ := Geometry.sublinear_extension_step
          (feketeCost G) (feketeCost_subadd G) (fun t z ht => feketeCost_smul G ht z)
          W f hdom w
        let W' : Submodule ℝ E := W ⊔ Submodule.span ℝ {w}
        have hdecomp : ∀ z ∈ W', ∃! yt : W × ℝ, yt.1.1 + yt.2 • w = z := by
          intro z hz
          rcases Submodule.mem_sup.mp hz with ⟨y, hy, v, hv, hyvz⟩
          rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
          refine ⟨(⟨y, hy⟩, t), hyvz, ?_⟩
          rintro ⟨y', t'⟩ hyt'
          have hsub : (t' - t) • w = y - y'.1 := by
            rw [sub_smul]
            calc t' • w - t • w = (y'.1 + t' • w) - y'.1 - t • w := by abel
              _ = (y + t • w) - y'.1 - t • w := by rw [hyt'.trans hyvz.symm]
              _ = y - y'.1 := by abel
          have ht_eq : t' = t := by
            by_contra hne
            have hne0 : t' - t ≠ 0 := sub_ne_zero.mpr hne
            have hw_mem : w ∈ W := by
              have hw_eq : w = (t' - t)⁻¹ • (y - y'.1) := by
                rw [← hsub, smul_smul, inv_mul_cancel₀ hne0, one_smul]
              rw [hw_eq]
              exact Submodule.smul_mem W _ (Submodule.sub_mem W hy y'.2)
            exact hw hw_mem
          subst ht_eq
          have hy_eq : y' = ⟨y, hy⟩ := by
            apply Subtype.ext
            exact add_right_cancel (hyt'.trans hyvz.symm)
          exact Prod.ext hy_eq rfl
        let pick : W' → W × ℝ := fun z => (hdecomp z.1 z.2).choose
        have hpick_eq : ∀ z : W', (pick z).1.1 + (pick z).2 • w = z.1 :=
          fun z => (hdecomp z.1 z.2).choose_spec.1
        have hpick_uniq : ∀ (z : W') (y : W) (t : ℝ),
            y.1 + t • w = z.1 → pick z = (y, t) :=
          fun z y t h => ((hdecomp z.1 z.2).choose_spec.2 (y, t) h).symm
        let f' : W' →ₗ[ℝ] ℝ :=
          { toFun := fun z => f (pick z).1 + (pick z).2 * c
            map_add' := fun z₁ z₂ => by
              have hsum : ((pick z₁).1 + (pick z₂).1).1 +
                  ((pick z₁).2 + (pick z₂).2) • w = (z₁ + z₂).1 := by
                rw [Submodule.coe_add, Submodule.coe_add, add_smul]
                calc (pick z₁).1.1 + (pick z₂).1.1 +
                      ((pick z₁).2 • w + (pick z₂).2 • w)
                    = ((pick z₁).1.1 + (pick z₁).2 • w) +
                        ((pick z₂).1.1 + (pick z₂).2 • w) := by abel
                  _ = z₁.1 + z₂.1 := by rw [hpick_eq z₁, hpick_eq z₂]
              have hp := hpick_uniq (z₁ + z₂) ((pick z₁).1 + (pick z₂).1)
                ((pick z₁).2 + (pick z₂).2) hsum
              rw [hp, map_add]
              ring
            map_smul' := fun r z => by
              have hsm : (r • (pick z).1).1 + (r * (pick z).2) • w = (r • z).1 := by
                rw [Submodule.coe_smul, mul_smul, ← smul_add, hpick_eq z]
                rfl
              have hp := hpick_uniq (r • z) (r • (pick z).1) (r * (pick z).2) hsm
              rw [hp, map_smul, smul_eq_mul]
              simp only [RingHom.id_apply]
              ring }
        have hW_le : W ≤ W' := le_sup_left
        have hxW' : x ∈ W' := hW_le hxW
        refine ⟨W', f', ⟨hxW', ?_⟩, fun e he => ?_, fun z => ?_⟩
        · have hp := hpick_uniq ⟨x, hxW'⟩ ⟨x, hxW⟩ 0 (by simp)
          change f (pick ⟨x, hxW'⟩).1 + (pick ⟨x, hxW'⟩).2 * c = feketeCost G x
          rw [hp]
          simpa using hfx
        · rcases Finset.mem_insert.mp he with rfl | hes
          · exact le_sup_right (a := W) (b := Submodule.span ℝ {w})
              (Submodule.subset_span (Set.mem_singleton w))
          · exact hW_le (hmem e hes)
        · change f (pick z).1 + (pick z).2 * c ≤ feketeCost G z.1
          rw [← hpick_eq z]
          exact hc (pick z).1 (pick z).2
  obtain ⟨W, f, ⟨hxW, hfx⟩, hmem, hdom⟩ := hext Finset.univ
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z = ∑ e : WirePair V, z e • Pi.single e (1 : ℝ) := by
      ext q
      rw [Finset.sum_apply, Finset.sum_eq_single q]
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      · intro e _ hne
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hz]
    exact W.sum_mem fun e _ => W.smul_mem _ (hmem e (Finset.mem_univ e))
  have hsingle_mem : ∀ e : WirePair V, Pi.single e (1 : ℝ) ∈ W :=
    fun e => hmem e (Finset.mem_univ e)
  let p : WirePair V → ℝ := fun e => f ⟨Pi.single e (1 : ℝ), hsingle_mem e⟩
  have hfeq : ∀ z : E, ∀ hz : z ∈ W, f ⟨z, hz⟩ = ∑ e : WirePair V, p e * z e := by
    intro z hz
    have hz_sum : (⟨z, hz⟩ : W) = ∑ e : WirePair V, z e • ⟨Pi.single e (1 : ℝ), hsingle_mem e⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      ext q
      have hcoe : ∀ (e : WirePair V),
          ((z e • ⟨Pi.single e (1 : ℝ), hsingle_mem e⟩ : W) : E) q =
            z e * Pi.single (M := fun _ => ℝ) e 1 q := fun e => by
        rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_apply]
      simp_rw [hcoe]
      rw [Finset.sum_eq_single q]
      · simp
      · intro e _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hz_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨p, fun z => ?_, ?_⟩
  · have hzW : z ∈ W := hW_top ▸ Submodule.mem_top
    rw [← hfeq z hzW]
    exact hdom ⟨z, hzW⟩
  · rw [← hfeq x hxW]
    exact hfx

theorem dualPolyhedron_nonempty {V : Type} [Fintype V] [DecidableEq V] (G : SupplyGraph V) :
    (dualPolyhedron G).Nonempty :=
  let ⟨p, hp, _⟩ := dual_linear_support G 0
  ⟨p, hp⟩

/-- Dual Claim (`geometry.md §1`): for every nonnegative demand `x ≥ 0` on a connected supply
graph `G`, there exists `d ∈ dualPolyhedron G` that is admissible (`IsAdmissibleWireCost V d`)
and achieves `d · x = g(x)`. -/
theorem dual_claim {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (x : WirePair V → ℝ) (hx : ∀ e, 0 ≤ x e) :
    ∃ d ∈ dualPolyhedron G, IsAdmissibleWireCost V d ∧
      (∑ e : WirePair V, d e * x e) = feketeCost G x := by
  have hQne := dualPolyhedron_nonempty G
  have hQcpt := isCompact_dualPolyhedron G
  -- For each `ε > 0`, maximize `p · x + ε ‖p‖²` over `dualPolyhedron G`
  have heps : ∀ ε : ℝ, 0 < ε → ∃ d ∈ dualPolyhedron G,
      IsAdmissibleWireCost V d ∧
        feketeCost G x - ε * ∑ e : WirePair V, (d e) ^ 2 ≤ ∑ e : WirePair V, d e * x e := by
    intro ε hε
    let obj : (WirePair V → ℝ) → ℝ :=
      fun p => (∑ e : WirePair V, p e * x e) + ε * ∑ e : WirePair V, (p e) ^ 2
    have hcont : Continuous obj :=
      (continuous_finsetSum Finset.univ fun e _ => (continuous_apply e).mul continuous_const).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun e _ =>
          (continuous_apply e).pow 2))
    obtain ⟨d, hdQ, hdmax⟩ := hQcpt.exists_isMaxOn hQne hcont.continuousOn
    let u : WirePair V → ℝ := fun e => x e + 2 * ε * d e
    have hu_nn : ∀ e, 0 ≤ u e := fun e =>
      add_nonneg (hx e) (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hε))
        (dualPolyhedron_nonneg G hdQ e))
    have hmargin : ∀ p ∈ dualPolyhedron G,
        (∑ e : WirePair V, p e * u e) + ε * ∑ e : WirePair V, (p e - d e) ^ 2 ≤
          ∑ e : WirePair V, d e * u e := by
      intro p hpQ
      have hmax : obj p ≤ obj d := hdmax hpQ
      have hdiff : 0 ≤ obj d - obj p := sub_nonneg.mpr hmax
      have halg : (∑ e : WirePair V, d e * u e) -
          ((∑ e : WirePair V, p e * u e) + ε * ∑ e : WirePair V, (p e - d e) ^ 2) =
          obj d - obj p := by
        dsimp only [obj, u]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      linarith
    have hdu : (∑ e : WirePair V, d e * u e) = feketeCost G u := by
      obtain ⟨pstar, hpstarQ, hpstar⟩ := dual_linear_support G u
      have h1 := hmargin pstar hpstarQ
      have hsq : 0 ≤ ε * ∑ e : WirePair V, (pstar e - d e) ^ 2 :=
        mul_nonneg (le_of_lt hε) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 := hdQ u
      linarith
    -- Support sandwich for `u`
    have hsand_upper : ∀ (n : ℕ+) (z : WirePair V → ℝ),
        feketeCost G ((n : ℝ) • u + z) - (n : ℝ) * feketeCost G u ≤
          (∑ e : WirePair V, d e * z e) + (∑ e : WirePair V, (z e) ^ 2) / (4 * (n : ℝ) * ε) := by
      intro n z
      obtain ⟨p, hpQ, hp⟩ := dual_linear_support G ((n : ℝ) • u + z)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hm := mul_le_mul_of_nonneg_left (hmargin p hpQ) (le_of_lt hn_pos)
      have hsq_e : ∀ e : WirePair V,
          (p e - d e) * z e - (n : ℝ) * ε * (p e - d e) ^ 2 ≤ (z e) ^ 2 / (4 * (n : ℝ) * ε) := by
        intro e
        have hpos : 0 < 4 * (n : ℝ) * ε := by positivity
        rw [le_div_iff₀ hpos]
        have hsq : 0 ≤ (z e - 2 * (n : ℝ) * ε * (p e - d e)) ^ 2 := sq_nonneg _
        nlinarith [hsq]
      have hsplit : feketeCost G ((n : ℝ) • u + z) - (n : ℝ) * feketeCost G u =
          (n : ℝ) * (∑ e : WirePair V, p e * u e - ∑ e : WirePair V, d e * u e) +
            (∑ e : WirePair V, d e * z e) +
            (∑ e : WirePair V, (p e - d e) * z e) := by
        rw [← hp, ← hdu]
        have hlin_p : (∑ e : WirePair V, p e * ((n : ℝ) • u + z) e) =
            (n : ℝ) * (∑ e : WirePair V, p e * u e) + ∑ e : WirePair V, p e * z e := by
          have hpt : ∀ e : WirePair V,
              p e * ((n : ℝ) • u + z) e = (n : ℝ) * (p e * u e) + p e * z e := fun e => by
            change p e * ((n : ℝ) * u e + z e) = _
            ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hlin_d : (∑ e : WirePair V, d e * z e) + ∑ e : WirePair V, (p e - d e) * z e =
            ∑ e : WirePair V, p e * z e := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        linarith
      have hsum_sq : ∑ e : WirePair V, ((p e - d e) * z e - (n : ℝ) * ε * (p e - d e) ^ 2) ≤
          (∑ e : WirePair V, (z e) ^ 2) / (4 * (n : ℝ) * ε) := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum fun e _ => hsq_e e
      have hsum_split : (∑ e : WirePair V, ((p e - d e) * z e - (n : ℝ) * ε * (p e - d e) ^ 2)) =
          (∑ e : WirePair V, (p e - d e) * z e) -
            (n : ℝ) * ε * (∑ e : WirePair V, (p e - d e) ^ 2) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum]
      linarith
    have hsand_lower : ∀ (n : ℕ+) (z : WirePair V → ℝ),
        ∑ e : WirePair V, d e * z e ≤
          feketeCost G ((n : ℝ) • u + z) - (n : ℝ) * feketeCost G u := by
      intro n z
      have hQ := hdQ ((n : ℝ) • u + z)
      have heq : (∑ e : WirePair V, d e * ((n : ℝ) • u + z) e) -
            (n : ℝ) * (∑ e : WirePair V, d e * u e) =
          ∑ e : WirePair V, d e * z e := by
        have hlin_d : (∑ e : WirePair V, d e * ((n : ℝ) • u + z) e) =
            (n : ℝ) * (∑ e : WirePair V, d e * u e) + ∑ e : WirePair V, d e * z e := by
          have hpt : ∀ e : WirePair V,
              d e * ((n : ℝ) • u + z) e = (n : ℝ) * (d e * u e) + d e * z e := fun e => by
            change d e * ((n : ℝ) * u e + z e) = _
            ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
      rw [hdu] at heq
      linarith [hQ, heq]
    -- Prove `IsAdmissibleWireCost V d`
    refine ⟨d, hdQ, ⟨dualPolyhedron_nonneg G hdQ, fun D k S himpl => ?_⟩, ?_⟩
    · rcases himpl with ⟨I, hI, _⟩
      have hk_pos : 0 < k := hI ▸ I.k_pos
      have hineq_n : ∀ n : ℕ+,
          ∑ e : WirePair V, d e * (D e : ℝ) ≤
            Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ (
              (∑ e : WirePair V, d e * (S j e : ℝ)) +
                (∑ e : WirePair V, (S j e : ℝ) ^ 2) / (4 * (n : ℝ) * ε))) := by
        intro n
        have hn_nn : ∀ e, 0 ≤ ((n : ℝ) • u) e := fun e => mul_nonneg (Nat.cast_nonneg _) (hu_nn e)
        have h2 := feketeCost_wireImpl_shifted_eq2 G ((n : ℝ) • u) hn_nn D S ⟨I, hI, ‹_›⟩
        have hL := hsand_lower n (fun e => (D e : ℝ))
        have hR : ∀ j : Fin k,
            feketeCost G ((n : ℝ) • u + fun e => (S j e : ℝ)) - (n : ℝ) * feketeCost G u ≤
              (∑ e : WirePair V, d e * (S j e : ℝ)) +
                (∑ e : WirePair V, (S j e : ℝ) ^ 2) / (4 * (n : ℝ) * ε) :=
          fun j => hsand_upper n (fun e => (S j e : ℝ))
        have hsum_le : ∑ j : Fin k, (2 : ℝ) ^ feketeCost G ((n : ℝ) • u + fun e => (S j e : ℝ)) ≤
            (2 : ℝ) ^ ((n : ℝ) * feketeCost G u) *
              ∑ j : Fin k, (2 : ℝ) ^ ((∑ e : WirePair V, d e * (S j e : ℝ)) +
                (∑ e : WirePair V, (S j e : ℝ) ^ 2) / (4 * (n : ℝ) * ε)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hR j])
        have hpos_L : 0 < ∑ j : Fin k,
            (2 : ℝ) ^ feketeCost G ((n : ℝ) • u + fun e => (S j e : ℝ)) := by
          have hj0 : Fin k := ⟨0, hk_pos⟩
          exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
        have hpos_R : 0 < ∑ j : Fin k, (2 : ℝ) ^ ((∑ e : WirePair V, d e * (S j e : ℝ)) +
            (∑ e : WirePair V, (S j e : ℝ) ^ 2) / (4 * (n : ℝ) * ε)) := by
          have hj0 : Fin k := ⟨0, hk_pos⟩
          exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
        have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_L hsum_le
        rw [Real.logb_mul (by positivity) (ne_of_gt hpos_R),
          Real.logb_rpow (by norm_num) (by norm_num)] at hlog
        linarith
      -- Let `n → ∞`
      have hRHS_tend : Filter.Tendsto (fun n : ℕ =>
          Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ (
            (∑ e : WirePair V, d e * (S j e : ℝ)) +
              (∑ e : WirePair V, (S j e : ℝ) ^ 2) / (4 * ((n + 1 : ℕ) : ℝ) * ε))))
          Filter.atTop
          (nhds (Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ (∑ e : WirePair V, d e * (S j e : ℝ))))) := by
        have hsum_tend : Filter.Tendsto (fun n : ℕ =>
            ∑ j : Fin k, (2 : ℝ) ^ (
              (∑ e : WirePair V, d e * (S j e : ℝ)) +
                (∑ e : WirePair V, (S j e : ℝ) ^ 2) / (4 * ((n + 1 : ℕ) : ℝ) * ε)))
            Filter.atTop
            (nhds (∑ j : Fin k, (2 : ℝ) ^ (∑ e : WirePair V, d e * (S j e : ℝ)))) := by
          refine tendsto_finsetSum Finset.univ fun j _ => ?_
          have hexp : Filter.Tendsto (fun n : ℕ =>
              (∑ e : WirePair V, d e * (S j e : ℝ)) +
                (∑ e : WirePair V, (S j e : ℝ) ^ 2) / (4 * ((n + 1 : ℕ) : ℝ) * ε))
              Filter.atTop (nhds (∑ e : WirePair V, d e * (S j e : ℝ))) := by
            have h0 : Filter.Tendsto (fun n : ℕ =>
                ((∑ e : WirePair V, (S j e : ℝ) ^ 2) / (4 * ε)) / ((n + 1 : ℕ) : ℝ))
                Filter.atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
            have h0' : Filter.Tendsto (fun n : ℕ =>
                (∑ e : WirePair V, (S j e : ℝ) ^ 2) / (4 * ((n + 1 : ℕ) : ℝ) * ε))
                Filter.atTop (nhds 0) := by
              convert h0 using 1
              ext n; ring
            simpa using tendsto_const_nhds.add h0'
          simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hexp)
        have hpos_lim : ∑ j : Fin k, (2 : ℝ) ^ (∑ e : WirePair V, d e * (S j e : ℝ)) ≠ 0 := by
          have hj0 : Fin k := ⟨0, hk_pos⟩
          exact ne_of_gt (Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩)
        exact ((Real.continuousAt_log hpos_lim).div_const _).tendsto.comp hsum_tend
      refine ge_of_tendsto hRHS_tend ?_
      filter_upwards with n
      exact hineq_n ⟨n + 1, Nat.succ_pos n⟩
    · -- `g(x) - ε ‖d‖² ≤ d · x`? Wait: `g(x) = p₀ · x`, and `p₀ · x + ε ‖p₀‖² ≤ d · x + ε ‖d‖²`!
      -- Wait: `(d · x) ≥ g(x) + ε (‖p₀‖² - ‖d‖²) ≥ g(x) - ε ‖d‖²` since `‖p₀‖² ≥ 0`!
      obtain ⟨p0, hp0Q, hp0x⟩ := dual_linear_support G x
      have hmax : obj p0 ≤ obj d := hdmax hp0Q
      have hsq : 0 ≤ ε * ∑ e : WirePair V, (p0 e) ^ 2 :=
        mul_nonneg (le_of_lt hε) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [obj] at hmax
      linarith
  -- Choose `ε_m = 1 / (m + 1)` and extract a limit point in compact `dualPolyhedron G`
  choose dseq hdseqQ hdseqAdm hdseqSup using
    fun m : ℕ => heps (1 / ((m + 1 : ℕ) : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)))
  obtain ⟨d, hdQ, φ, hφ, hd_tend⟩ := hQcpt.tendsto_subseq hdseqQ
  refine ⟨d, hdQ, ⟨dualPolyhedron_nonneg G hdQ, fun D k S himpl => ?_⟩, ?_⟩
  · rcases himpl with ⟨I, hI, hIS⟩
    have hk_pos : 0 < k := hI ▸ I.k_pos
    have hL : Filter.Tendsto (fun m : ℕ => ∑ e : WirePair V, dseq (φ m) e * (D e : ℝ))
        Filter.atTop (nhds (∑ e : WirePair V, d e * (D e : ℝ))) :=
      tendsto_finsetSum Finset.univ fun e _ =>
        ((continuous_apply e).continuousAt.tendsto.comp hd_tend).mul_const _
    have hR : Filter.Tendsto (fun m : ℕ =>
        Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ (∑ e : WirePair V, dseq (φ m) e * (S j e : ℝ))))
        Filter.atTop
        (nhds (Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ (∑ e : WirePair V, d e * (S j e : ℝ))))) := by
      have hsum : Filter.Tendsto (fun m : ℕ =>
          ∑ j : Fin k, (2 : ℝ) ^ (∑ e : WirePair V, dseq (φ m) e * (S j e : ℝ)))
          Filter.atTop (nhds (∑ j : Fin k, (2 : ℝ) ^ (∑ e : WirePair V, d e * (S j e : ℝ)))) := by
        refine tendsto_finsetSum Finset.univ fun j _ => ?_
        have hexp : Filter.Tendsto (fun m : ℕ => ∑ e : WirePair V, dseq (φ m) e * (S j e : ℝ))
            Filter.atTop (nhds (∑ e : WirePair V, d e * (S j e : ℝ))) :=
          tendsto_finsetSum Finset.univ fun e _ =>
            ((continuous_apply e).continuousAt.tendsto.comp hd_tend).mul_const _
        simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hexp)
      have hpos : ∑ j : Fin k, (2 : ℝ) ^ (∑ e : WirePair V, d e * (S j e : ℝ)) ≠ 0 := by
        have hj0 : Fin k := ⟨0, hk_pos⟩
        exact ne_of_gt (Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩)
      exact ((Real.continuousAt_log hpos).div_const _).tendsto.comp hsum
    apply le_of_tendsto_of_tendsto hL hR
    filter_upwards with m
    exact (hdseqAdm (φ m)).2 D S ⟨I, hI, hIS⟩
  · apply le_antisymm (hdQ x)
    have hL : Filter.Tendsto (fun m : ℕ =>
        feketeCost G x -
          (1 / ((φ m + 1 : ℕ) : ℝ)) * ∑ e : WirePair V, (dseq (φ m) e) ^ 2)
        Filter.atTop (nhds (feketeCost G x)) := by
      have hinv : Filter.Tendsto (fun m : ℕ => 1 / ((φ m + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
            ((Filter.tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
      have hnorm : Filter.Tendsto (fun m : ℕ => ∑ e : WirePair V, (dseq (φ m) e) ^ 2)
          Filter.atTop (nhds (∑ e : WirePair V, (d e) ^ 2)) :=
        tendsto_finsetSum Finset.univ fun e _ =>
          ((continuous_apply e).continuousAt.tendsto.comp hd_tend).pow 2
      simpa using tendsto_const_nhds.sub (hinv.mul hnorm)
    have hR : Filter.Tendsto (fun m : ℕ => ∑ e : WirePair V, dseq (φ m) e * x e)
        Filter.atTop (nhds (∑ e : WirePair V, d e * x e)) :=
      tendsto_finsetSum Finset.univ fun e _ =>
        ((continuous_apply e).continuousAt.tendsto.comp hd_tend).mul_const _
    apply le_of_tendsto_of_tendsto hL hR
    filter_upwards with m
    exact hdseqSup (φ m)

/-- Every `d ∈ dualPolyhedron G` is bounded on any edge `e : G.E` with distinct endpoints
by `G.price e` (`geometry.md §1`). -/
theorem dualPolyhedron_edge_le {V : Type} [Fintype V] [DecidableEq V] (G : SupplyGraph V)
    {d : WirePair V → ℝ} (hd : d ∈ dualPolyhedron G) (e : G.E) {u v : V} (huv : u ≠ v)
    (he : G.ends e = (mkWirePair huv).1) :
    d (mkWirePair huv) ≤ G.price e := by
  have h1 := hd (Pi.single (M := fun _ => ℝ) (mkWirePair huv) 1)
  have hsum : (∑ q : WirePair V, d q * Pi.single (M := fun _ => ℝ) (mkWirePair huv) 1 q) =
      d (mkWirePair huv) := by
    rw [Finset.sum_eq_single (mkWirePair huv)]
    · simp
    · intro q _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let hsing := wireImplSingleEdge G e (mkWirePair huv) he
  have hcost : hsing.cost = G.price e := by
    dsimp only [hsing]
    unfold WireImpl.cost wireImplSingleEdge wireImplSingleEdge_term
    have hsub : (∑ j : Fin 1,
        (2 : ℝ) ^ (∑ e' : G.E, G.price e' * (((if e' = e then 1 else 0 : ℕ) : ℝ)))) =
        (2 : ℝ) ^ G.price e := by
      rw [Fin.sum_univ_one]
      congr 1
      have hite : ∀ e' : G.E,
          G.price e' * (((if e' = e then 1 else 0 : ℕ) : ℝ)) =
            if e' = e then G.price e else 0 := by
        intro e'
        by_cases h : e' = e <;> simp [h]
      simp_rw [hite]
      simp
    rw [hsub, Real.logb_rpow (by norm_num) (by norm_num)]
  have hle : feketeCost G (Pi.single (M := fun _ => ℝ) (mkWirePair huv) 1) ≤ G.price e := by
    have hnat := feketeCost_le_nat G (Pi.single (M := fun _ => ℕ) (mkWirePair huv) 1)
    have heq : (fun p : WirePair V =>
        ((Pi.single (M := fun _ => ℕ) (mkWirePair huv) 1 p) : ℝ)) =
        Pi.single (M := fun _ => ℝ) (mkWirePair huv) 1 := by
      ext p; by_cases h : p = mkWirePair huv <;> simp [h]
    rw [heq] at hnat
    exact le_trans hnat (hcost ▸ optimalCost_le_cost hsing)
  linarith

theorem dualPolyhedron_pair_le {V : Type} [Fintype V] [DecidableEq V] (G : SupplyGraph V)
    {d : WirePair V → ℝ} (hd : d ∈ dualPolyhedron G) (e : G.E) (p : WirePair V)
    (he : G.ends e = p.1) :
    d p ≤ G.price e := by
  rcases wirePair_exists_endpoints p with ⟨u, v, huv, hp⟩
  have hp' : p = mkWirePair huv := Subtype.ext hp
  subst hp'
  exact dualPolyhedron_edge_le G hd e huv he

/-! ### Midpoint Extension (`geometry.md §1`) -/

/-- Canonical symmetric distance matrix on `V` induced by a wire cost `d : WirePair V → ℝ`. -/
noncomputable def pairDistMatrix {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (u v : V) : ℝ :=
  if h : u = v then 0 else d (mkWirePair h)

theorem pairDistMatrix_symm {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (u v : V) :
    pairDistMatrix d u v = pairDistMatrix d v u := by
  by_cases huv : u = v
  · subst huv; simp [pairDistMatrix]
  · have hvu : v ≠ u := Ne.symm huv
    simp only [pairDistMatrix, dif_neg huv, dif_neg hvu]
    congr 1
    exact Subtype.ext Sym2.eq_swap

theorem pairDistMatrix_diag {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (v : V) :
    pairDistMatrix d v v = 0 :=
  dif_pos rfl

@[simp]
theorem pairDist_pairDistMatrix {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (p : WirePair V) :
    pairDist (pairDistMatrix d) (pairDistMatrix_symm d) p = d p := by
  rcases wirePair_exists_endpoints p with ⟨u, v, huv, hp⟩
  have hp' : p = mkWirePair huv := Subtype.ext hp
  subst hp'
  rw [pairDist_mkWirePair, pairDistMatrix, dif_neg huv]

/-- Midpoint extension for distinct endpoints `A ≠ B` (`geometry.md §1`): adjoins `none` to
`Option V`, preserving admissibility and old edge costs while setting `d'(A, none) = d'(B, none) =
d(A, B) / 2`. -/
theorem midpoint_extension_ne {V : Type} [Fintype V] [DecidableEq V]
    (d : WirePair V → ℝ) (hadm : IsAdmissibleWireCost V d)
    {A B : V} (hAB : A ≠ B) :
    ∃ d' : WirePair (Option V) → ℝ,
      IsAdmissibleWireCost (Option V) d' ∧
      (∀ (u v : V) (huv : u ≠ v),
        d' (mkWirePair (fun h => huv (Option.some.inj h))) = d (mkWirePair huv)) ∧
      d' (mkWirePair (by simp : some A ≠ none)) = d (mkWirePair hAB) / 2 ∧
      d' (mkWirePair (by simp : some B ≠ none)) = d (mkWirePair hAB) / 2 := by
  classical
  let pAB : WirePair V := mkWirePair hAB
  let pAM : WirePair (Option V) := mkWirePair (by simp : some A ≠ none)
  let pBM : WirePair (Option V) := mkWirePair (by simp : some B ≠ none)
  have hpAB_ne : pAM ≠ pBM := by
    intro h
    have hval := congrArg Subtype.val h
    change s(some A, (none : Option V)) = s(some B, none) at hval
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hAB (Option.some.inj ha)
    · exact Option.some_ne_none A ha
  let G' : SupplyGraph (Option V) :=
    { E := WirePair V ⊕ Bool
      ends := Sum.elim (fun p => Sym2.map some p.1)
        (fun b => if b then s(some B, none) else s(some A, none))
      price := Sum.elim d (fun _ => d pAB / 2)
      price_nonneg := by
        rintro (p | b)
        · exact hadm.1 p
        · exact div_nonneg (hadm.1 pAB) zero_le_two
      connected := fun o₁ o₂ => by
        have hsome_A : ∀ u : V,
            Relation.ReflTransGen
              (fun x y : Option V => ∃ e : WirePair V ⊕ Bool,
                x ∈ Sum.elim (fun p : WirePair V => Sym2.map some p.1)
                  (fun b => if b then s(some B, none) else s(some A, none)) e ∧
                y ∈ Sum.elim (fun p : WirePair V => Sym2.map some p.1)
                  (fun b => if b then s(some B, none) else s(some A, none)) e)
              (some u) (some A) := by
          intro u
          by_cases huA : u = A
          · subst huA; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨Sum.inl (mkWirePair huA),
              Sym2.mem_map.mpr ⟨u, Sym2.mem_mk_left u A, rfl⟩,
              Sym2.mem_map.mpr ⟨A, Sym2.mem_mk_right u A, rfl⟩⟩
        have hA_none :
            Relation.ReflTransGen
              (fun x y : Option V => ∃ e : WirePair V ⊕ Bool,
                x ∈ Sum.elim (fun p : WirePair V => Sym2.map some p.1)
                  (fun b => if b then s(some B, none) else s(some A, none)) e ∧
                y ∈ Sum.elim (fun p : WirePair V => Sym2.map some p.1)
                  (fun b => if b then s(some B, none) else s(some A, none)) e)
              (some A) none :=
          Relation.ReflTransGen.single ⟨Sum.inr false,
            Sym2.mem_mk_left (some A) none, Sym2.mem_mk_right (some A) none⟩
        have hnone_A :
            Relation.ReflTransGen
              (fun x y : Option V => ∃ e : WirePair V ⊕ Bool,
                x ∈ Sum.elim (fun p : WirePair V => Sym2.map some p.1)
                  (fun b => if b then s(some B, none) else s(some A, none)) e ∧
                y ∈ Sum.elim (fun p : WirePair V => Sym2.map some p.1)
                  (fun b => if b then s(some B, none) else s(some A, none)) e)
              none (some A) :=
          Relation.ReflTransGen.single ⟨Sum.inr false,
            Sym2.mem_mk_right (some A) none, Sym2.mem_mk_left (some A) none⟩
        have hA_some : ∀ v : V,
            Relation.ReflTransGen
              (fun x y : Option V => ∃ e : WirePair V ⊕ Bool,
                x ∈ Sum.elim (fun p : WirePair V => Sym2.map some p.1)
                  (fun b => if b then s(some B, none) else s(some A, none)) e ∧
                y ∈ Sum.elim (fun p : WirePair V => Sym2.map some p.1)
                  (fun b => if b then s(some B, none) else s(some A, none)) e)
              (some A) (some v) := by
          intro v
          by_cases hvA : v = A
          · subst hvA; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨Sum.inl (mkWirePair (Ne.symm hvA)),
              Sym2.mem_map.mpr ⟨A, Sym2.mem_mk_left A v, rfl⟩,
              Sym2.mem_map.mpr ⟨v, Sym2.mem_mk_right A v, rfl⟩⟩
        rcases o₁ with _ | u <;> rcases o₂ with _ | v
        · exact Relation.ReflTransGen.refl
        · exact hnone_A.trans (hA_some v)
        · exact (hsome_A u).trans hA_none
        · exact (hsome_A u).trans (hA_some v) }
  let liftPair : WirePair V → WirePair (Option V) := fun p =>
    ⟨Sym2.map some p.1, by
      rcases wirePair_exists_endpoints p with ⟨u, v, huv, hp⟩
      rw [hp, Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact fun h => huv (Option.some.inj h)⟩
  have hlift_inj : Function.Injective liftPair := by
    intro p₁ p₂ h
    rcases wirePair_exists_endpoints p₁ with ⟨u₁, v₁, huv₁, hp₁⟩
    rcases wirePair_exists_endpoints p₂ with ⟨u₂, v₂, huv₂, hp₂⟩
    have heq := congrArg Subtype.val h
    change Sym2.map some p₁.1 = Sym2.map some p₂.1 at heq
    rw [hp₁, hp₂, Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
    apply Subtype.ext
    rw [hp₁, hp₂]
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Option.some.inj ha, Option.some.inj hb]
    · rw [Option.some.inj ha, Option.some.inj hb, Sym2.eq_swap]
  have hlift_ne_AM : ∀ p : WirePair V, liftPair p ≠ pAM := by
    intro p h
    have hn : (none : Option V) ∈ (liftPair p).1 := by
      rw [h]; exact Sym2.mem_mk_right (some A) none
    rcases Sym2.mem_map.mp hn with ⟨w, _, hc⟩
    exact Option.some_ne_none w hc
  have hlift_ne_BM : ∀ p : WirePair V, liftPair p ≠ pBM := by
    intro p h
    have hn : (none : Option V) ∈ (liftPair p).1 := by
      rw [h]; exact Sym2.mem_mk_right (some B) none
    rcases Sym2.mem_map.mp hn with ⟨w, _, hc⟩
    exact Option.some_ne_none w hc
  let x0_nat : WirePair (Option V) → ℕ := fun q =>
    if (∃ p : WirePair V, liftPair p = q) ∨ q = pAM ∨ q = pBM then 1 else 0
  let x0 : WirePair (Option V) → ℝ := fun q => (x0_nat q : ℝ)
  let L0 : ℝ := (∑ p : WirePair V, d p) + d pAB
  have hx0_nn : ∀ q, 0 ≤ x0 q := fun q => Nat.cast_nonneg _
  have hx0_dot : ∀ f : WirePair (Option V) → ℝ,
      (∑ q : WirePair (Option V), f q * x0 q) =
        (∑ p : WirePair V, f (liftPair p)) + f pAM + f pBM := by
    intro f
    have hsplit : ∀ q : WirePair (Option V),
        f q * x0 q =
          (if q ∈ Finset.univ.image liftPair then f q else 0) +
          (if q = pAM then f q else 0) +
          (if q = pBM then f q else 0) := by
      intro q
      by_cases h1 : q ∈ Finset.univ.image liftPair
      · rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
        have hx0_p : x0 (liftPair p) = 1 := by
          dsimp only [x0, x0_nat]
          rw [if_pos (Or.inl ⟨p, rfl⟩), Nat.cast_one]
        rw [hx0_p, mul_one, if_pos h1, if_neg (hlift_ne_AM p), if_neg (hlift_ne_BM p),
          add_zero, add_zero]
      · have h1' : ¬ ∃ p : WirePair V, liftPair p = q := by
          rintro ⟨p, rfl⟩; exact h1 (Finset.mem_image_of_mem liftPair (Finset.mem_univ p))
        by_cases h2 : q = pAM
        · subst h2
          have hx0_a : x0 pAM = 1 := by
            dsimp only [x0, x0_nat]
            rw [if_pos (Or.inr (Or.inl rfl)), Nat.cast_one]
          rw [hx0_a, mul_one, if_neg h1, if_pos rfl, if_neg hpAB_ne, zero_add, add_zero]
        · by_cases h3 : q = pBM
          · subst h3
            have hx0_b : x0 pBM = 1 := by
              dsimp only [x0, x0_nat]
              rw [if_pos (Or.inr (Or.inr rfl)), Nat.cast_one]
            rw [hx0_b, mul_one, if_neg h1, if_neg h2, if_pos rfl, zero_add, zero_add]
          · have hx0_0 : x0 q = 0 := by
              dsimp only [x0, x0_nat]
              rw [if_neg (fun h => h.elim h1' (fun h' => h'.elim h2 h3)),
                Nat.cast_zero]
            rw [hx0_0, mul_zero, if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image (fun p₁ _ p₂ _ h => hlift_inj h)]
    simp
  -- Upper bound: `feketeCost G' x0 ≤ L0`
  have hUpper : feketeCost G' x0 ≤ L0 := by
    obtain ⟨p, hpQ, hp_eq⟩ := dual_linear_support G' x0
    have hl : ∀ q : WirePair V, p (liftPair q) ≤ d q := fun q =>
      dualPolyhedron_pair_le G' hpQ (Sum.inl q) (liftPair q) rfl
    have hAM : p pAM ≤ d pAB / 2 :=
      dualPolyhedron_pair_le G' hpQ (Sum.inr false) pAM rfl
    have hBM : p pBM ≤ d pAB / 2 :=
      dualPolyhedron_pair_le G' hpQ (Sum.inr true) pBM rfl
    rw [← hp_eq, hx0_dot p]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (WirePair V))) fun q _ => hl q
    dsimp only [L0]
    linarith
  -- Lower bound: for every `n : ℕ+` and `I' : WireImpl G' ((n : ℕ) • x0_nat)`, `n * L0 ≤ I'.cost`
  have hLower_step : ∀ (n : ℕ+) (I' : WireImpl G' ((n : ℕ) • x0_nat)),
      (n : ℝ) * L0 ≤ I'.cost := by
    intro n I'
    let D_V : WirePair V → ℕ := fun p => (n : ℕ) + if p = pAB then (n : ℕ) else 0
    have hD_sum : ∑ p : WirePair V, d p * (D_V p : ℝ) = (n : ℝ) * L0 := by
      have hsplit : ∀ p : WirePair V, d p * (D_V p : ℝ) =
          (n : ℝ) * d p + (if p = pAB then (n : ℝ) * d pAB else 0) := by
        intro p
        by_cases hp : p = pAB <;> simp [D_V, hp] <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [L0, mul_add]
    have hAB_mem_A : some A ∈ pAM.1 := Sym2.mem_mk_left (some A) none
    have hAB_mem_B : some B ∈ pBM.1 := Sym2.mem_mk_left (some B) none
    have hM_mem_A : (none : Option V) ∈ pAM.1 := Sym2.mem_mk_right (some A) none
    have hM_mem_B : (none : Option V) ∈ pBM.1 := Sym2.mem_mk_right (some B) none
    have hA_in_pAB : A ∈ pAB.1 := Sym2.mem_mk_left A B
    have hB_in_pAB : B ∈ pAB.1 := Sym2.mem_mk_right A B
    -- Extract old and extra bit-packets from `LocalDem V D_V v`
    let getOld : ∀ {v : V}, LocalDem V D_V v → (p : WirePair V) → v ∈ p.1 → Fin (2 ^ (n : ℕ)) :=
      fun xdem p hv =>
        if hp : p = pAB then
          let hlen : D_V p = (n : ℕ) + (n : ℕ) := by simp [D_V, hp]
          (finPowAddEquiv (n : ℕ) (n : ℕ) (Fin.cast (congrArg (2 ^ ·) hlen) (xdem p hv))).1
        else
          let hlen : D_V p = (n : ℕ) := by simp [D_V, hp]
          Fin.cast (congrArg (2 ^ ·) hlen) (xdem p hv)
    let getExtra : ∀ {v : V}, LocalDem V D_V v → v ∈ pAB.1 → Fin (2 ^ (n : ℕ)) :=
      fun xdem hv =>
        let hlen : D_V pAB = (n : ℕ) + (n : ℕ) := by simp [D_V]
        (finPowAddEquiv (n : ℕ) (n : ℕ) (Fin.cast (congrArg (2 ^ ·) hlen) (xdem pAB hv))).2
    -- Build lifted local demand at `some v` (independent of `t`)
    -- and at `none` (depends only on `t`)
    let liftLocalSome : ∀ {v : V}, LocalDem V D_V v →
        LocalDem (Option V) ((n : ℕ) • x0_nat) (some v) :=
      fun {v} xdem q hq =>
        if h1 : ∃ p : WirePair V, liftPair p = q then
          let p := h1.choose
          have hp_eq : liftPair p = q := h1.choose_spec
          have hv_mem : v ∈ p.1 := by
            have hs : some v ∈ Sym2.map some p.1 := by
              change some v ∈ (liftPair p).1; rw [hp_eq]; exact hq
            rcases Sym2.mem_map.mp hs with ⟨v', hv', hvv'⟩
            exact Option.some.inj hvv' ▸ hv'
          have hw : ((n : ℕ) • x0_nat) q = (n : ℕ) := by
            dsimp only [Pi.smul_apply, smul_eq_mul, x0_nat]
            rw [if_pos (Or.inl h1), mul_one]
          Fin.cast (congrArg (2 ^ ·) hw.symm) (getOld xdem p hv_mem)
        else if h2 : q = pAM then
          have hvA : v = A := by
            rw [h2] at hq
            rcases Sym2.mem_iff.mp hq with h | h
            · exact Option.some.inj h
            · exact absurd h (by simp)
          have hw : ((n : ℕ) • x0_nat) q = (n : ℕ) := by
            dsimp only [Pi.smul_apply, smul_eq_mul, x0_nat]
            rw [if_pos (Or.inr (Or.inl h2)), mul_one]
          Fin.cast (congrArg (2 ^ ·) hw.symm) (getExtra xdem (hvA ▸ hA_in_pAB))
        else if h3 : q = pBM then
          have hvB : v = B := by
            rw [h3] at hq
            rcases Sym2.mem_iff.mp hq with h | h
            · exact Option.some.inj h
            · exact absurd h (by simp)
          have hw : ((n : ℕ) • x0_nat) q = (n : ℕ) := by
            dsimp only [Pi.smul_apply, smul_eq_mul, x0_nat]
            rw [if_pos (Or.inr (Or.inr h3)), mul_one]
          Fin.cast (congrArg (2 ^ ·) hw.symm) (getExtra xdem (hvB ▸ hB_in_pAB))
        else
          have hw : ((n : ℕ) • x0_nat) q = 0 := by
            dsimp only [Pi.smul_apply, smul_eq_mul, x0_nat]
            rw [if_neg (fun h => h.elim h1 (fun h' => h'.elim h2 h3)),
              mul_zero]
          Fin.cast (congrArg (2 ^ ·) hw.symm) ⟨0, by simp⟩
    let liftLocalNone (t : Fin (2 ^ (n : ℕ))) :
        LocalDem (Option V) ((n : ℕ) • x0_nat) none :=
      fun q hq =>
        if h2 : q = pAM then
          have hw : ((n : ℕ) • x0_nat) q = (n : ℕ) := by
            dsimp only [Pi.smul_apply, smul_eq_mul, x0_nat]
            rw [if_pos (Or.inr (Or.inl h2)), mul_one]
          Fin.cast (congrArg (2 ^ ·) hw.symm) t
        else if h3 : q = pBM then
          have hw : ((n : ℕ) • x0_nat) q = (n : ℕ) := by
            dsimp only [Pi.smul_apply, smul_eq_mul, x0_nat]
            rw [if_pos (Or.inr (Or.inr h3)), mul_one]
          Fin.cast (congrArg (2 ^ ·) hw.symm) t
        else
          have h1 : ¬ ∃ p : WirePair V, liftPair p = q := by
            rintro ⟨p, rfl⟩
            rcases Sym2.mem_map.mp hq with ⟨w, _, hc⟩
            exact Option.some_ne_none w hc
          have hw : ((n : ℕ) • x0_nat) q = 0 := by
            dsimp only [Pi.smul_apply, smul_eq_mul, x0_nat]
            rw [if_neg (fun h => h.elim h1 (fun h' => h'.elim h2 h3)),
              mul_zero]
          Fin.cast (congrArg (2 ^ ·) hw.symm) ⟨0, by simp⟩
    let xLift (xV : DemAssign V D_V) (t : Fin (2 ^ (n : ℕ))) :
        DemAssign (Option V) ((n : ℕ) • x0_nat) :=
      fun q o ho => match o with
        | some v => liftLocalSome (fun p hp => xV p v hp) q ho
        | none => liftLocalNone t q ho
    have hnotAM : ¬ ∃ p : WirePair V, liftPair p = pAM := fun ⟨p, h⟩ => hlift_ne_AM p h
    have hnotBM : ¬ ∃ p : WirePair V, liftPair p = pBM := fun ⟨p, h⟩ => hlift_ne_BM p h
    have hLiftSome_pair : ∀ (v : V) (xdem : LocalDem V D_V v) (p : WirePair V) (hv : v ∈ p.1)
        (hmem : some v ∈ (liftPair p).1),
        (liftLocalSome xdem (liftPair p) hmem).val =
          (getOld xdem p hv).val := by
      intro v xdem p hv hmem
      have hl : ∃ p' : WirePair V, liftPair p' = liftPair p := ⟨p, rfl⟩
      dsimp only [liftLocalSome]
      rw [dif_pos hl]
      have hch : hl.choose = p := hlift_inj hl.choose_spec
      have hgetOld_congr : ∀ {p₁ p₂ : WirePair V} (hp : p₁ = p₂)
          (hv₁ : v ∈ p₁.1) (hv₂ : v ∈ p₂.1),
          (getOld xdem p₁ hv₁).val = (getOld xdem p₂ hv₂).val := by
        rintro p₁ p₂ rfl hv₁ hv₂; rfl
      simp only [Fin.val_cast]
      exact hgetOld_congr hch _ hv
    have hLiftSome_AM : ∀ (xdem : LocalDem V D_V A) (hmem : some A ∈ pAM.1),
        (liftLocalSome xdem pAM hmem).val = (getExtra xdem hA_in_pAB).val := by
      intro xdem hmem
      dsimp only [liftLocalSome]
      rw [dif_neg hnotAM, dif_pos rfl]
      rfl
    have hLiftSome_BM : ∀ (xdem : LocalDem V D_V B) (hmem : some B ∈ pBM.1),
        (liftLocalSome xdem pBM hmem).val = (getExtra xdem hB_in_pAB).val := by
      intro xdem hmem
      dsimp only [liftLocalSome]
      rw [dif_neg hnotBM, dif_neg hpAB_ne.symm, dif_pos rfl]
      rfl
    have hLiftNone_AM : ∀ t (hmem : none ∈ pAM.1),
        (liftLocalNone t pAM hmem).val = t.val := fun t hmem => by
      dsimp only [liftLocalNone]; rw [dif_pos rfl]; rfl
    have hLiftNone_BM : ∀ t (hmem : none ∈ pBM.1),
        (liftLocalNone t pBM hmem).val = t.val := fun t hmem => by
      dsimp only [liftLocalNone]; rw [dif_neg hpAB_ne.symm, dif_pos rfl]; rfl
    -- Prove `∑ t, wireArray (Option V) _ (xLift xV t) = wireArray V D_V xV`
    have hwa_sum : ∀ xV : DemAssign V D_V,
        (∑ t : Fin (2 ^ (n : ℕ)), wireArray (Option V) ((n : ℕ) • x0_nat) (xLift xV t)) =
          wireArray V D_V xV := by
      intro xV
      let xA := getExtra (fun p hp => xV p A hp) hA_in_pAB
      let xB := getExtra (fun p hp => xV p B hp) hB_in_pAB
      have hiff : ∀ t : Fin (2 ^ (n : ℕ)),
          (∀ q o₁ o₂ ho₁ ho₂, xLift xV t q o₁ ho₁ = xLift xV t q o₂ ho₂) ↔
            ((∀ p u v hu hv, xV p u hu = xV p v hv) ∧ xA = t ∧ xB = t) := by
        intro t
        constructor
        · intro h
          have hAM_eq : xA = t := by
            have he := congrArg Fin.val (h pAM (some A) none hAB_mem_A hM_mem_A)
            have hL := hLiftSome_AM (fun p hp => xV p A hp) hAB_mem_A
            have hR := hLiftNone_AM t hM_mem_A
            exact Fin.ext (hL.symm.trans (he.trans hR))
          have hBM_eq : xB = t := by
            have he := congrArg Fin.val (h pBM (some B) none hAB_mem_B hM_mem_B)
            have hL := hLiftSome_BM (fun p hp => xV p B hp) hAB_mem_B
            have hR := hLiftNone_BM t hM_mem_B
            exact Fin.ext (hL.symm.trans (he.trans hR))
          refine ⟨fun p u v hu hv => ?_, hAM_eq, hBM_eq⟩
          have he := congrArg Fin.val
            (h (liftPair p) (some u) (some v)
              (Sym2.mem_map.mpr ⟨u, hu, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩))
          have hold_eq : getOld (fun q hq => xV q u hq) p hu =
              getOld (fun q hq => xV q v hq) p hv := by
            have hL := hLiftSome_pair u (fun q hq => xV q u hq) p hu
              (Sym2.mem_map.mpr ⟨u, hu, rfl⟩)
            have hR := hLiftSome_pair v (fun q hq => xV q v hq) p hv
              (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
            exact Fin.ext (hL.symm.trans (he.trans hR))
          by_cases hp : p = pAB
          · subst hp
            have hex : getExtra (fun q hq => xV q u hq) hu =
                getExtra (fun q hq => xV q v hq) hv := by
              rcases wirePair_ne_of_mem pAB hA_in_pAB hB_in_pAB hAB u hu with rfl | rfl <;>
                rcases wirePair_ne_of_mem pAB hA_in_pAB hB_in_pAB hAB v hv with rfl | rfl
              · rfl
              · exact hAM_eq.trans hBM_eq.symm
              · exact hBM_eq.trans hAM_eq.symm
              · rfl
            have h1 := congrArg (finPowAddEquiv (n : ℕ) (n : ℕ)).symm
              (Prod.ext (by simpa [getOld] using hold_eq) hex)
            dsimp only [getOld, dif_pos rfl, getExtra] at h1
            have hu1 := Fin.ext (congrArg Fin.val (by
              have := congrArg (Fin.cast (congrArg (2 ^ ·)
                (show (n : ℕ) + (n : ℕ) = D_V pAB by simp [D_V]))) h1
              simpa [Equiv.symm_apply_apply] using this))
            exact hu1
          · apply Fin.ext
            have hv1 := congrArg Fin.val hold_eq
            simpa [getOld, hp] using hv1
        · rintro ⟨hV, hAt, hBt⟩ q o₁ o₂ ho₁ ho₂
          by_cases h1 : ∃ p : WirePair V, liftPair p = q
          · rcases h1 with ⟨p, rfl⟩
            rcases o₁ with _ | u <;> rcases o₂ with _ | v
            · rcases Sym2.mem_map.mp ho₁ with ⟨w, _, hc⟩
              exact absurd hc (Option.some_ne_none w)
            · rcases Sym2.mem_map.mp ho₁ with ⟨w, _, hc⟩
              exact absurd hc (Option.some_ne_none w)
            · rcases Sym2.mem_map.mp ho₂ with ⟨w, _, hc⟩
              exact absurd hc (Option.some_ne_none w)
            · apply Fin.ext
              have hvu : u ∈ p.1 := by
                rcases Sym2.mem_map.mp ho₁ with ⟨u', hu', h⟩
                exact Option.some.inj h ▸ hu'
              have hvv : v ∈ p.1 := by
                rcases Sym2.mem_map.mp ho₂ with ⟨v', hv', h⟩
                exact Option.some.inj h ▸ hv'
              have hVuv := hV p u v hvu hvv
              have h_old : getOld (fun q hq => xV q u hq) p hvu =
                  getOld (fun q hq => xV q v hq) p hvv := by
                by_cases hp : p = pAB <;> simp [getOld, hp, hVuv]
              have hL := hLiftSome_pair u (fun q hq => xV q u hq) p hvu ho₁
              have hR := hLiftSome_pair v (fun q hq => xV q v hq) p hvv ho₂
              exact hL.trans ((congrArg Fin.val h_old).trans hR.symm)
          · by_cases h2 : q = pAM
            · subst h2
              have getval : ∀ (o : Option V) (ho : o ∈ pAM.1),
                  (xLift xV t pAM o ho).val = t.val := by
                intro o ho
                rcases o with _ | v
                · exact hLiftNone_AM t ho
                · have hvA : v = A := by
                    rcases Sym2.mem_iff.mp ho with h | h
                    · exact Option.some.inj h
                    · exact absurd h (by simp)
                  have ho' : some A ∈ pAM.1 := hvA ▸ ho
                  have hstep : (xLift xV t pAM (some v) ho).val =
                      (xLift xV t pAM (some A) ho').val := by
                    have hcon : ∀ {u₁ u₂ : V} (hu : u₁ = u₂) (h1 : some u₁ ∈ pAM.1)
                        (h2 : some u₂ ∈ pAM.1),
                        (xLift xV t pAM (some u₁) h1).val =
                        (xLift xV t pAM (some u₂) h2).val := by
                      rintro u u rfl h1 h2; rfl
                    exact hcon hvA ho ho'
                  exact hstep.trans
                    ((hLiftSome_AM (fun q hq => xV q A hq) ho').trans (congrArg Fin.val hAt))
              exact Fin.ext ((getval o₁ ho₁).trans (getval o₂ ho₂).symm)
            · by_cases h3 : q = pBM
              · subst h3
                have getval : ∀ (o : Option V) (ho : o ∈ pBM.1),
                    (xLift xV t pBM o ho).val = t.val := by
                  intro o ho
                  rcases o with _ | v
                  · exact hLiftNone_BM t ho
                  · have hvB : v = B := by
                      rcases Sym2.mem_iff.mp ho with h | h
                      · exact Option.some.inj h
                      · exact absurd h (by simp)
                    have ho' : some B ∈ pBM.1 := hvB ▸ ho
                    have hstep : (xLift xV t pBM (some v) ho).val =
                        (xLift xV t pBM (some B) ho').val := by
                      have hcon : ∀ {u₁ u₂ : V} (hu : u₁ = u₂) (h1 : some u₁ ∈ pBM.1)
                          (h2 : some u₂ ∈ pBM.1),
                          (xLift xV t pBM (some u₁) h1).val =
                          (xLift xV t pBM (some u₂) h2).val := by
                        rintro u u rfl h1 h2; rfl
                      exact hcon hvB ho ho'
                    exact hstep.trans
                      ((hLiftSome_BM (fun q hq => xV q B hq) ho').trans (congrArg Fin.val hBt))
                exact Fin.ext ((getval o₁ ho₁).trans (getval o₂ ho₂).symm)
              · have hw : ((n : ℕ) • x0_nat) q = 0 := by
                  dsimp only [Pi.smul_apply, smul_eq_mul, x0_nat]
                  rw [if_neg (fun h => h.elim h1 (fun h' => h'.elim h2 h3)),
                    mul_zero]
                have hlt1 : (xLift xV t q o₁ ho₁).val < 1 := by
                  simpa [hw] using (xLift xV t q o₁ ho₁).isLt
                have hlt2 : (xLift xV t q o₂ ho₂).val < 1 := by
                  simpa [hw] using (xLift xV t q o₂ ho₂).isLt
                exact Fin.ext (by omega)
      have hwa_t : ∀ t : Fin (2 ^ (n : ℕ)),
          wireArray (Option V) ((n : ℕ) • x0_nat) (xLift xV t) =
            if (∀ p u v hu hv, xV p u hu = xV p v hv) ∧ xA = t ∧ xB = t then 1 else 0 := by
        intro t
        unfold wireArray
        by_cases ht : ∀ q o₁ o₂ ho₁ ho₂, xLift xV t q o₁ ho₁ = xLift xV t q o₂ ho₂
        · rw [if_pos ht, if_pos ((hiff t).mp ht)]
        · rw [if_neg ht, if_neg fun h => ht ((hiff t).mpr h)]
      simp_rw [hwa_t]
      unfold wireArray
      by_cases hV : ∀ p u v hu hv, xV p u hu = xV p v hv
      · rw [if_pos hV]
        have hxAB : xA = xB := by
          have h1 := hV pAB A B hA_in_pAB hB_in_pAB
          simp [xA, xB, getExtra, h1]
        rw [Finset.sum_eq_single xA]
        · rw [if_pos ⟨hV, rfl, hxAB.symm⟩]
        · intro t _ hne
          rw [if_neg]
          rintro ⟨_, hAt, _⟩
          exact hne hAt.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hV]
        exact Finset.sum_eq_zero fun t _ => if_neg fun ⟨h, _⟩ => hV h
    -- Construct factored `WireImpl` on `V` for `D_V` from `I'`
    let K_none (j : Fin I'.k)
        (uA : Fin (2 ^ (I'.terms j).sup (Sum.inr false)))
        (uB : Fin (2 ^ (I'.terms j).sup (Sum.inr true))) : ZMod 2 :=
      ∑ t : Fin (2 ^ (n : ℕ)),
        (I'.terms j).localMap none (liftLocalNone t) (fun e _ => match e with
          | Sum.inl _ => ⟨0, by simp⟩
          | Sum.inr false => uA
          | Sum.inr true => uB)
    let termV (j : Fin I'.k) :
        WireTerm (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D_V :=
      let a := (I'.terms j).sup (Sum.inr false)
      let b := (I'.terms j).sup (Sum.inr true)
      { sup := fun (p : WirePair V) =>
          (I'.terms j).sup (Sum.inl p) + if p = pAB then min a b else 0
        localMap := fun v xdem zsup =>
          let zOld : (p : WirePair V) → v ∈ p.1 → Fin (2 ^ (I'.terms j).sup (Sum.inl p)) :=
            fun p hv => (finPowAddEquiv _ _ (zsup p hv)).1
          let zBase : (e : G'.E) → some v ∈ G'.ends e → Fin (2 ^ (I'.terms j).sup e) :=
            fun e he => match e with
              | Sum.inl p =>
                have hv : v ∈ p.1 := by
                  rcases Sym2.mem_map.mp he with ⟨v', hv', hvv'⟩
                  exact Option.some.inj hvv' ▸ hv'
                zOld p hv
              | Sum.inr false => ⟨0, Nat.two_pow_pos _⟩
              | Sum.inr true => ⟨0, Nat.two_pow_pos _⟩
          if hab : a ≤ b then
            if hvA : v = A then
              let wA : Fin (2 ^ a) :=
                Fin.cast (congrArg (2 ^ ·) (by rw [if_pos rfl, Nat.min_eq_left hab]))
                  (finPowAddEquiv _ _ (zsup pAB (hvA ▸ hA_in_pAB))).2
              (I'.terms j).localMap (some v) (liftLocalSome xdem) (fun e he => match e with
                | Sum.inl p => zBase (Sum.inl p) he
                | Sum.inr false => wA
                | Sum.inr true => ⟨0, Nat.two_pow_pos _⟩)
            else if hvB : v = B then
              let wB : Fin (2 ^ a) :=
                Fin.cast (congrArg (2 ^ ·) (by rw [if_pos rfl, Nat.min_eq_left hab]))
                  (finPowAddEquiv _ _ (zsup pAB (hvB ▸ hB_in_pAB))).2
              ∑ uB : Fin (2 ^ b),
                K_none j wB uB *
                  (I'.terms j).localMap (some v) (liftLocalSome xdem) (fun e he => match e with
                    | Sum.inl p => zBase (Sum.inl p) he
                    | Sum.inr false => ⟨0, Nat.two_pow_pos _⟩
                    | Sum.inr true => uB)
            else
              (I'.terms j).localMap (some v) (liftLocalSome xdem) zBase
          else
            let hba : b ≤ a := le_of_not_ge hab
            if hvA : v = A then
              let wA : Fin (2 ^ b) :=
                Fin.cast (congrArg (2 ^ ·) (by rw [if_pos rfl, Nat.min_eq_right hba]))
                  (finPowAddEquiv _ _ (zsup pAB (hvA ▸ hA_in_pAB))).2
              ∑ uA : Fin (2 ^ a),
                K_none j uA wA *
                  (I'.terms j).localMap (some v) (liftLocalSome xdem) (fun e he => match e with
                    | Sum.inl p => zBase (Sum.inl p) he
                    | Sum.inr false => uA
                    | Sum.inr true => ⟨0, Nat.two_pow_pos _⟩)
            else if hvB : v = B then
              let wB : Fin (2 ^ b) :=
                Fin.cast (congrArg (2 ^ ·) (by rw [if_pos rfl, Nat.min_eq_right hba]))
                  (finPowAddEquiv _ _ (zsup pAB (hvB ▸ hB_in_pAB))).2
              (I'.terms j).localMap (some v) (liftLocalSome xdem) (fun e he => match e with
                | Sum.inl p => zBase (Sum.inl p) he
                | Sum.inr false => ⟨0, Nat.two_pow_pos _⟩
                | Sum.inr true => wB)
            else
              (I'.terms j).localMap (some v) (liftLocalSome xdem) zBase }
    have hterm_eval : ∀ (j : Fin I'.k) (xV : DemAssign V D_V),
        (termV j).eval xV = ∑ t : Fin (2 ^ (n : ℕ)), (I'.terms j).eval (xLift xV t) := by
      intro j xV
      let a := (I'.terms j).sup (Sum.inr false)
      let b := (I'.terms j).sup (Sum.inr true)
      -- Split global supply `z : (p : WirePair V) → Fin (2 ^ (S_old p + ...))`
      -- into `(zOld, w)` where `w : Fin (2 ^ min a b)`
      let e1 : ((p : WirePair V) → Fin (2 ^ (termV j).sup p)) ≃
          ((p : WirePair V) → Fin (2 ^ (I'.terms j).sup (Sum.inl p))) ×
          ((p : WirePair V) → Fin (2 ^ (if p = pAB then min a b else 0))) :=
        (Equiv.piCongrRight fun p => finPowAddEquiv ((I'.terms j).sup (Sum.inl p))
          (if p = pAB then min a b else 0)).trans
          (piProdEquiv (fun p => Fin (2 ^ (I'.terms j).sup (Sum.inl p)))
            (fun p => Fin (2 ^ (if p = pAB then min a b else 0))))
      let e2 : ((p : WirePair V) → Fin (2 ^ (if p = pAB then min a b else 0))) ≃
          Fin (2 ^ min a b) :=
        { toFun := fun g => Fin.cast (by simp) (g pAB)
          invFun := fun w p =>
            if hp : p = pAB then Fin.cast (by simp [hp]) w else ⟨0, by simp [hp]⟩
          left_inv := fun g => by
            funext p
            dsimp only
            by_cases hp : p = pAB
            · subst hp; simp
            · rw [dif_neg hp]
              apply Fin.ext
              have hlt' : (g p).val < 1 := by simpa [hp] using (g p).isLt
              dsimp only
              exact (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hlt')).symm
          right_inv := fun w => by simp }
      let eZ : ((p : WirePair V) → Fin (2 ^ (termV j).sup p)) ≃
          ((p : WirePair V) → Fin (2 ^ (I'.terms j).sup (Sum.inl p))) × Fin (2 ^ min a b) :=
        e1.trans (Equiv.prodCongr (Equiv.refl _) e2)
      let eZ' : ((e : G'.E) → Fin (2 ^ (I'.terms j).sup e)) ≃
          (((p : WirePair V) → Fin (2 ^ (I'.terms j).sup (Sum.inl p))) × Fin (2 ^ a)) ×
            Fin (2 ^ b) :=
        { toFun := fun z' => ((fun p => z' (Sum.inl p), z' (Sum.inr false)), z' (Sum.inr true))
          invFun := fun p e => match e with
            | Sum.inl q => p.1.1 q
            | Sum.inr false => p.1.2
            | Sum.inr true => p.2
          left_inv := fun z' => by funext e; rcases e with q | (_ | _) <;> rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      let Lsite : Option V →
          ((p : WirePair V) → Fin (2 ^ (I'.terms j).sup (Sum.inl p))) →
          Fin (2 ^ a) → Fin (2 ^ b) → Fin (2 ^ (n : ℕ)) → ZMod 2 :=
        fun o zOld uA uB t => match o with
          | none => (I'.terms j).localMap none (liftLocalNone t) (fun e _ => match e with
              | Sum.inl _ => ⟨0, by simp⟩
              | Sum.inr false => uA
              | Sum.inr true => uB)
          | some v => (I'.terms j).localMap (some v) (liftLocalSome fun p hp => xV p v hp)
              (fun e he => match e with
                | Sum.inl p =>
                  have hv : v ∈ p.1 := by
                    rcases Sym2.mem_map.mp he with ⟨v', hv', hvv'⟩
                    exact Option.some.inj hvv' ▸ hv'
                  zOld p
                | Sum.inr false => uA
                | Sum.inr true => uB)
      have hRHS_eq : (∑ t : Fin (2 ^ (n : ℕ)), (I'.terms j).eval (xLift xV t)) =
          ∑ zOld : (p : WirePair V) → Fin (2 ^ (I'.terms j).sup (Sum.inl p)),
            ∑ uA : Fin (2 ^ a), ∑ uB : Fin (2 ^ b),
              K_none j uA uB *
                ∏ v : V, Lsite (some v) zOld uA uB ⟨0, by simp⟩ := by
        have hstep : ∀ t : Fin (2 ^ (n : ℕ)),
            (I'.terms j).eval (xLift xV t) =
              ∑ zOld : (p : WirePair V) → Fin (2 ^ (I'.terms j).sup (Sum.inl p)),
                ∑ uA : Fin (2 ^ a), ∑ uB : Fin (2 ^ b),
                  Lsite none zOld uA uB t *
                    ∏ v : V, Lsite (some v) zOld uA uB t := by
          intro t
          unfold WireTerm.eval
          rw [Fintype.sum_equiv eZ' _ (fun p =>
              Lsite none p.1.1 p.1.2 p.2 t *
                ∏ v : V, Lsite (some v) p.1.1 p.1.2 p.2 t) (fun z' => by
            rw [Fintype.prod_option]
            congr 1
            · dsimp only [Lsite, eZ', Equiv.coe_fn_mk, xLift]
              refine congrArg _ ?_
              funext e he
              rcases e with p | (_ | _)
              · rcases Sym2.mem_map.mp he with ⟨w, _, hc⟩
                exact absurd hc (Option.some_ne_none w)
              · rfl
              · rfl
            · refine Finset.prod_congr rfl fun v _ => ?_
              dsimp only [Lsite, eZ', Equiv.coe_fn_mk, xLift]
              refine congrArg _ ?_
              funext e he
              rcases e with p | (_ | _) <;> rfl)]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun zOld _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun uA _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun uB _ => ?_
        have hconst : ∀ t : Fin (2 ^ (n : ℕ)),
            (∏ v : V, Lsite (some v) zOld uA uB t) =
              ∏ v : V, Lsite (some v) zOld uA uB ⟨0, by simp⟩ := fun _ => rfl
        simp_rw [hconst, ← Finset.sum_mul]
        rfl
      rw [hRHS_eq]
      unfold WireTerm.eval
      change (∑ z : (p : WirePair V) → Fin (2 ^ (termV j).sup p),
          ∏ v : V, (termV j).localMap v (fun q hq => xV q v hq) (fun q _ => z q)) = _
      rw [Fintype.sum_equiv eZ
          (fun z => ∏ v : V, (termV j).localMap v (fun q hq => xV q v hq) (fun q _ => z q))
          (fun p => ∏ v : V, (termV j).localMap v (fun q hq => xV q v hq)
            (fun q _ => eZ.symm p q)) (fun z => by
          refine Finset.prod_congr rfl fun v _ => congrArg _ (funext fun q => funext fun _ => ?_)
          exact (congrFun (eZ.symm_apply_apply z) q).symm)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun zOld _ => ?_
      have hRest : ∀ (v : V) (hvA : v ≠ A) (hvB : v ≠ B)
          (w : Fin (2 ^ min a b)) (uA : Fin (2 ^ a)) (uB : Fin (2 ^ b)),
          (termV j).localMap v (fun q hq => xV q v hq) (fun q _ => eZ.symm (zOld, w) q) =
            Lsite (some v) zOld uA uB ⟨0, by simp⟩ := by
        intro v hvA hvB w uA uB
        have hzOld_eq : ∀ (q : WirePair V),
            (finPowAddEquiv ((I'.terms j).sup (Sum.inl q)) (if q = pAB then min a b else 0)
              (eZ.symm (zOld, w) q)).1 = zOld q := by
          intro q
          have h1 : (e1 (eZ.symm (zOld, w))).1 q = zOld q := by
            have hez : eZ.symm (zOld, w) = e1.symm (zOld, e2.symm w) := rfl
            rw [hez, e1.apply_symm_apply]
          dsimp only [e1, Equiv.trans_apply, piProdEquiv, Equiv.coe_fn_mk] at h1
          rw [Equiv.piCongrRight_apply] at h1
          exact h1
        dsimp only [termV, Lsite]
        by_cases hab : a ≤ b
        · rw [dif_pos hab, dif_neg hvA, dif_neg hvB]
          refine congrArg _ ?_
          funext e he
          rcases e with q | (_ | _)
          · exact hzOld_eq q
          · exfalso
            change some v ∈ s(some A, (none : Option V)) at he
            rw [Sym2.mem_iff] at he
            rcases he with h | h
            · exact hvA (Option.some.inj h)
            · exact Option.some_ne_none _ h
          · exfalso
            change some v ∈ s(some B, (none : Option V)) at he
            rw [Sym2.mem_iff] at he
            rcases he with h | h
            · exact hvB (Option.some.inj h)
            · exact Option.some_ne_none _ h
        · rw [dif_neg hab, dif_neg hvA, dif_neg hvB]
          refine congrArg _ ?_
          funext e he
          rcases e with q | (_ | _)
          · exact hzOld_eq q
          · exfalso
            change some v ∈ s(some A, (none : Option V)) at he
            rw [Sym2.mem_iff] at he
            rcases he with h | h
            · exact hvA (Option.some.inj h)
            · exact Option.some_ne_none _ h
          · exfalso
            change some v ∈ s(some B, (none : Option V)) at he
            rw [Sym2.mem_iff] at he
            rcases he with h | h
            · exact hvB (Option.some.inj h)
            · exact Option.some_ne_none _ h
      have hAB_prod : ∀ (f : V → ZMod 2),
          (∏ v : V, f v) =
            f A * (f B * ∏ v ∈ (Finset.univ.erase A).erase B, f v) := by
        intro f
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ A)]
        congr 1
        exact (Finset.mul_prod_erase (Finset.univ.erase A) f
          (Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ B⟩)).symm
      have hw_pAB : ∀ (w : Fin (2 ^ min a b)),
          (finPowAddEquiv ((I'.terms j).sup (Sum.inl pAB)) (if pAB = pAB then min a b else 0)
            (eZ.symm (zOld, w) pAB)).2 = Fin.cast (by simp) w := by
        intro w
        have hez : eZ.symm (zOld, w) = e1.symm (zOld, e2.symm w) := rfl
        have h2 : (e1 (eZ.symm (zOld, w))).2 pAB = e2.symm w pAB := by
          rw [hez, e1.apply_symm_apply]
        dsimp only [e1, Equiv.trans_apply, piProdEquiv, Equiv.coe_fn_mk] at h2
        rw [Equiv.piCongrRight_apply] at h2
        change ((finPowAddEquiv ((I'.terms j).sup (Sum.inl pAB)) (if pAB = pAB then min a b else 0))
            (eZ.symm (zOld, w) pAB)).2 = e2.symm w pAB at h2
        rw [h2]
        simp [e2]
      have hzOld_eq_gen : ∀ (v : V) (w : Fin (2 ^ min a b)) (q : WirePair V),
          (finPowAddEquiv ((I'.terms j).sup (Sum.inl q)) (if q = pAB then min a b else 0)
            (eZ.symm (zOld, w) q)).1 = zOld q := by
        intro v w q
        have hez : eZ.symm (zOld, w) = e1.symm (zOld, e2.symm w) := rfl
        have h1 : (e1 (eZ.symm (zOld, w))).1 q = zOld q := by
          rw [hez, e1.apply_symm_apply]
        dsimp only [e1, Equiv.trans_apply, piProdEquiv, Equiv.coe_fn_mk] at h1
        rw [Equiv.piCongrRight_apply] at h1
        exact h1
      by_cases hab : a ≤ b
      · let ew : Fin (2 ^ min a b) ≃ Fin (2 ^ a) :=
          finCongr (congrArg (2 ^ ·) (Nat.min_eq_left hab))
        rw [Fintype.sum_equiv ew _ (fun uA : Fin (2 ^ a) =>
            ∑ uB : Fin (2 ^ b), K_none j uA uB *
              ∏ v : V, Lsite (some v) zOld uA uB ⟨0, by simp⟩) (fun w => ?_)]
        rw [hAB_prod]
        have hA_eq : (termV j).localMap A (fun q hq => xV q A hq)
            (fun q _ => eZ.symm (zOld, w) q) = Lsite (some A) zOld (ew w) 0 ⟨0, by simp⟩ := by
          dsimp only [termV, Lsite]
          rw [dif_pos hab, dif_pos rfl]
          refine congrArg _ ?_
          funext e he
          rcases e with q | (_ | _)
          · exact hzOld_eq_gen A w q
          · dsimp only [ew]
            rw [hw_pAB w]
            apply Fin.ext
            simp
          · exfalso
            change some A ∈ s(some B, (none : Option V)) at he
            rw [Sym2.mem_iff] at he
            rcases he with h | h
            · exact hAB (Option.some.inj h)
            · exact Option.some_ne_none _ h
        have hB_eq : (termV j).localMap B (fun q hq => xV q B hq)
            (fun q _ => eZ.symm (zOld, w) q) =
            ∑ uB : Fin (2 ^ b), K_none j (ew w) uB *
              Lsite (some B) zOld (ew w) uB ⟨0, by simp⟩ := by
          dsimp only [termV, Lsite]
          rw [dif_pos hab, dif_neg hAB.symm, dif_pos rfl]
          refine Finset.sum_congr rfl fun uB _ => ?_
          congr 1
          · dsimp only [ew]
            rw [hw_pAB w]
            exact congrArg (fun x => K_none j x uB) (Fin.ext (by simp))
          · refine congrArg _ ?_
            funext e he
            rcases e with q | (_ | _)
            · exact hzOld_eq_gen B w q
            · exfalso
              change some B ∈ s(some A, (none : Option V)) at he
              rw [Sym2.mem_iff] at he
              rcases he with h | h
              · exact hAB.symm (Option.some.inj h)
              · exact Option.some_ne_none _ h
            · rfl
        rw [hA_eq, hB_eq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun uB _ => ?_
        have hA_ind : Lsite (some A) zOld (ew w) 0 ⟨0, by simp⟩ =
            Lsite (some A) zOld (ew w) uB ⟨0, by simp⟩ := by
          dsimp only [Lsite]
          refine congrArg _ ?_
          funext e he
          rcases e with q | (_ | _)
          · rfl
          · rfl
          · exfalso
            change some A ∈ s(some B, (none : Option V)) at he
            rw [Sym2.mem_iff] at he
            rcases he with h | h
            · exact hAB (Option.some.inj h)
            · exact Option.some_ne_none _ h
        have hRest_eq : (∏ v ∈ (Finset.univ.erase A).erase B,
              (termV j).localMap v (fun q hq => xV q v hq) (fun q _ => eZ.symm (zOld, w) q)) =
            ∏ v ∈ (Finset.univ.erase A).erase B, Lsite (some v) zOld (ew w) uB ⟨0, by simp⟩ := by
          refine Finset.prod_congr rfl fun v hv => ?_
          have hvB : v ≠ B := (Finset.mem_erase.mp hv).1
          have hvA : v ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          exact hRest v hvA hvB w (ew w) uB
        rw [hA_ind, hRest_eq, hAB_prod (fun v => Lsite (some v) zOld (ew w) uB ⟨0, by simp⟩)]
        ring
      · have hba : b ≤ a := le_of_not_ge hab
        let ew : Fin (2 ^ min a b) ≃ Fin (2 ^ b) :=
          finCongr (congrArg (2 ^ ·) (Nat.min_eq_right hba))
        rw [Finset.sum_comm]
        rw [Fintype.sum_equiv ew _ (fun uB : Fin (2 ^ b) =>
            ∑ uA : Fin (2 ^ a), K_none j uA uB *
              ∏ v : V, Lsite (some v) zOld uA uB ⟨0, by simp⟩) (fun w => ?_)]
        rw [hAB_prod]
        have hA_eq : (termV j).localMap A (fun q hq => xV q A hq)
            (fun q _ => eZ.symm (zOld, w) q) =
            ∑ uA : Fin (2 ^ a), K_none j uA (ew w) *
              Lsite (some A) zOld uA (ew w) ⟨0, by simp⟩ := by
          dsimp only [termV, Lsite]
          rw [dif_neg hab, dif_pos rfl]
          refine Finset.sum_congr rfl fun uA _ => ?_
          congr 1
          · dsimp only [ew]
            rw [hw_pAB w]
            exact congrArg (K_none j uA) (Fin.ext (by simp))
          · refine congrArg _ ?_
            funext e he
            rcases e with q | (_ | _)
            · exact hzOld_eq_gen A w q
            · rfl
            · exfalso
              change some A ∈ s(some B, (none : Option V)) at he
              rw [Sym2.mem_iff] at he
              rcases he with h | h
              · exact hAB (Option.some.inj h)
              · exact Option.some_ne_none _ h
        have hB_eq : (termV j).localMap B (fun q hq => xV q B hq)
            (fun q _ => eZ.symm (zOld, w) q) = Lsite (some B) zOld 0 (ew w) ⟨0, by simp⟩ := by
          dsimp only [termV, Lsite]
          rw [dif_neg hab, dif_neg hAB.symm, dif_pos rfl]
          refine congrArg _ ?_
          funext e he
          rcases e with q | (_ | _)
          · exact hzOld_eq_gen B w q
          · exfalso
            change some B ∈ s(some A, (none : Option V)) at he
            rw [Sym2.mem_iff] at he
            rcases he with h | h
            · exact hAB.symm (Option.some.inj h)
            · exact Option.some_ne_none _ h
          · dsimp only [ew]
            rw [hw_pAB w]
            apply Fin.ext
            simp
        rw [hA_eq, hB_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun uA _ => ?_
        have hB_ind : Lsite (some B) zOld 0 (ew w) ⟨0, by simp⟩ =
            Lsite (some B) zOld uA (ew w) ⟨0, by simp⟩ := by
          dsimp only [Lsite]
          refine congrArg _ ?_
          funext e he
          rcases e with q | (_ | _)
          · rfl
          · exfalso
            change some B ∈ s(some A, (none : Option V)) at he
            rw [Sym2.mem_iff] at he
            rcases he with h | h
            · exact hAB.symm (Option.some.inj h)
            · exact Option.some_ne_none _ h
          · rfl
        have hRest_eq : (∏ v ∈ (Finset.univ.erase A).erase B,
              (termV j).localMap v (fun q hq => xV q v hq) (fun q _ => eZ.symm (zOld, w) q)) =
            ∏ v ∈ (Finset.univ.erase A).erase B, Lsite (some v) zOld uA (ew w) ⟨0, by simp⟩ := by
          refine Finset.prod_congr rfl fun v hv => ?_
          have hvB : v ≠ B := (Finset.mem_erase.mp hv).1
          have hvA : v ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          exact hRest v hvA hvB w uA (ew w)
        rw [hB_ind, hRest_eq, hAB_prod (fun v => Lsite (some v) zOld uA (ew w) ⟨0, by simp⟩)]
        ring
    let implV : WireImpl (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D_V :=
      { k := I'.k
        k_pos := I'.k_pos
        terms := termV
        correct := fun xV => by
          simp_rw [hterm_eval]
          rw [Finset.sum_comm]
          simp_rw [I'.correct]
          exact hwa_sum xV }
    have hadm_V := hadm.2 D_V (fun j => (termV j).sup) ⟨implV, rfl, fun _ => rfl⟩
    rw [hD_sum] at hadm_V
    have hlog_le : Real.logb 2 (∑ j : Fin I'.k, (2 : ℝ) ^ (∑ p : WirePair V,
        d p * ((termV j).sup p : ℝ))) ≤ I'.cost := by
      unfold WireImpl.cost
      have hpos : 0 < ∑ j : Fin I'.k, (2 : ℝ) ^ (∑ p : WirePair V,
          d p * ((termV j).sup p : ℝ)) := by
        have hj0 : Fin I'.k := ⟨0, I'.k_pos⟩
        exact Finset.sum_pos (fun _ _ => by positivity) ⟨hj0, Finset.mem_univ hj0⟩
      apply Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos
      refine Finset.sum_le_sum fun j _ => ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      -- Compare `∑ p, d p * ((termV j).sup p)` vs `∑ e, G'.price e * ((I'.terms j).sup e)`
      have hLHS : ∑ p : WirePair V, d p * ((termV j).sup p : ℝ) =
          (∑ p : WirePair V, d p * ((I'.terms j).sup (Sum.inl p) : ℝ)) +
            d pAB * ((min ((I'.terms j).sup (Sum.inr false))
              ((I'.terms j).sup (Sum.inr true)) : ℕ) : ℝ) := by
        have hsplit : ∀ p : WirePair V, d p * ((termV j).sup p : ℝ) =
            d p * ((I'.terms j).sup (Sum.inl p) : ℝ) +
              (if p = pAB then d pAB * ((min ((I'.terms j).sup (Sum.inr false))
                ((I'.terms j).sup (Sum.inr true)) : ℕ) : ℝ) else 0) := by
          intro p
          have hsup : (termV j).sup p = (I'.terms j).sup (Sum.inl p) +
              if p = pAB then min ((I'.terms j).sup (Sum.inr false))
                ((I'.terms j).sup (Sum.inr true)) else 0 := rfl
          rw [hsup]
          by_cases hp : p = pAB
          · subst hp; simp [Nat.cast_add]; ring
          · simp [hp]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
      have hRHS : ∑ e : G'.E, G'.price e * ((I'.terms j).sup e : ℝ) =
          (∑ p : WirePair V, d p * ((I'.terms j).sup (Sum.inl p) : ℝ)) +
            (d pAB / 2) * (((I'.terms j).sup (Sum.inr false) : ℕ) : ℝ) +
            (d pAB / 2) * (((I'.terms j).sup (Sum.inr true) : ℕ) : ℝ) := by
        change ∑ e : WirePair V ⊕ Bool, G'.price e * ((I'.terms j).sup e : ℝ) = _
        rw [Fintype.sum_sum_type, Fintype.sum_bool]
        dsimp only [G', Sum.elim_inl, Sum.elim_inr]
        ring
      have hmin : ((min ((I'.terms j).sup (Sum.inr false))
            ((I'.terms j).sup (Sum.inr true)) : ℕ) : ℝ) ≤
          ((((I'.terms j).sup (Sum.inr false) : ℕ) : ℝ) +
            (((I'.terms j).sup (Sum.inr true) : ℕ) : ℝ)) / 2 := by
        rcases min_cases ((I'.terms j).sup (Sum.inr false)) ((I'.terms j).sup (Sum.inr true)) with
          ⟨h, hm⟩ | ⟨h, hm⟩ <;> rw [h]
        · have : (((I'.terms j).sup (Sum.inr false) : ℕ) : ℝ) ≤
              ((I'.terms j).sup (Sum.inr true) : ℕ) := by exact_mod_cast hm
          linarith
        · have : (((I'.terms j).sup (Sum.inr true) : ℕ) : ℝ) ≤
              ((I'.terms j).sup (Sum.inr false) : ℕ) := by exact_mod_cast le_of_lt hm
          linarith
      have hmul := mul_le_mul_of_nonneg_left hmin (hadm.1 pAB)
      linarith
    exact le_trans hadm_V hlog_le
  -- Let `n → ∞` to obtain `L0 ≤ feketeCost G' x0`
  have hLower : L0 ≤ feketeCost G' x0 := by
    have hL : Filter.Tendsto (fun n : ℕ =>
        optimalCost G' (fun q => Nat.ceil ((n : ℝ) * x0 q)) / (n : ℝ))
        Filter.atTop (nhds (feketeCost G' x0)) := by
      have ht := feketeCost_tendsto G' x0
      have hpp : posPart x0 = x0 := by ext q; exact max_eq_left (hx0_nn q)
      simpa [hpp] using ht
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hL
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hceil_eq : (fun q : WirePair (Option V) => Nat.ceil ((n : ℝ) * x0 q)) =
        n • x0_nat := by
      ext q
      dsimp only [x0, Pi.smul_apply, smul_eq_mul]
      rw [← Nat.cast_mul, Nat.ceil_natCast]
    rw [hceil_eq, le_div_iff₀ hn_pos, mul_comm]
    apply le_csInf (optimalCost_nonempty G' (n • x0_nat))
    rintro _ ⟨I', rfl⟩
    exact hLower_step ⟨n, hn⟩ I'
  have hG'_eq : feketeCost G' x0 = L0 := le_antisymm hUpper hLower
  -- Apply Dual Claim to `(G', x0)` to get admissible `d'` achieving `L0`
  obtain ⟨d', hd'Q, hd'Adm, hd'Sup⟩ := dual_claim G' x0 hx0_nn
  rw [hG'_eq, hx0_dot d'] at hd'Sup
  have hl : ∀ q : WirePair V, d' (liftPair q) ≤ d q := fun q =>
    dualPolyhedron_pair_le G' hd'Q (Sum.inl q) (liftPair q) rfl
  have hAM : d' pAM ≤ d pAB / 2 :=
    dualPolyhedron_pair_le G' hd'Q (Sum.inr false) pAM rfl
  have hBM : d' pBM ≤ d pAB / 2 :=
    dualPolyhedron_pair_le G' hd'Q (Sum.inr true) pBM rfl
  have hsum_eq : ∑ q : WirePair V, d' (liftPair q) = ∑ q : WirePair V, d q := by
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (WirePair V))) fun q _ => hl q
    dsimp only [L0] at hd'Sup
    linarith
  have hAM_eq : d' pAM = d pAB / 2 := by
    dsimp only [L0] at hd'Sup
    linarith
  have hBM_eq : d' pBM = d pAB / 2 := by
    dsimp only [L0] at hd'Sup
    linarith
  have hl_eq : ∀ q : WirePair V, d' (liftPair q) = d q := by
    intro q
    by_contra hne
    have hlt : d' (liftPair q) < d q := lt_of_le_of_ne (hl q) hne
    have hsum_lt : ∑ q' : WirePair V, d' (liftPair q') < ∑ q' : WirePair V, d q' :=
      Finset.sum_lt_sum (fun q' _ => hl q') ⟨q, Finset.mem_univ q, hlt⟩
    linarith
  refine ⟨d', hd'Adm, fun u v huv => ?_, hAM_eq, hBM_eq⟩
  have heq : mkWirePair (fun h => huv (Option.some.inj h)) = liftPair (mkWirePair huv) := by
    apply Subtype.ext
    change s(some u, some v) = Sym2.map some s(u, v)
    exact (Sym2.map_mk some u v).symm
  rw [heq]
  exact hl_eq (mkWirePair huv)

/-- General midpoint extension (`geometry.md §1`) for any pair `A, B : V` (including `A = B`). -/
theorem midpoint_extension {V : Type} [Fintype V] [DecidableEq V]
    (d : WirePair V → ℝ) (hadm : IsAdmissibleWireCost V d) (A B : V) :
    ∃ d' : WirePair (Option V) → ℝ,
      IsAdmissibleWireCost (Option V) d' ∧
      (∀ (u v : V) (huv : u ≠ v),
        d' (mkWirePair (fun h => huv (Option.some.inj h))) = d (mkWirePair huv)) ∧
      d' (mkWirePair (by simp : some A ≠ none)) = pairDistMatrix d A B / 2 ∧
      d' (mkWirePair (by simp : some B ≠ none)) = pairDistMatrix d A B / 2 := by
  by_cases hAB : A = B
  · subst hAB
    let φ : Option V → V := fun o => o.getD A
    have hmat_adm :
        IsAdmissibleWireCost V (pairDist (pairDistMatrix d) (pairDistMatrix_symm d)) := by
      have heq : pairDist (pairDistMatrix d) (pairDistMatrix_symm d) = d :=
        funext (pairDist_pairDistMatrix d)
      rwa [heq]
    let d' : WirePair (Option V) → ℝ :=
      pairDist (fun o₁ o₂ => pairDistMatrix d (φ o₁) (φ o₂))
        (fun o₁ o₂ => pairDistMatrix_symm d (φ o₁) (φ o₂))
    have hadm' := isAdmissibleWireCost_pullback φ (pairDistMatrix_symm d)
      (pairDistMatrix_diag d) hmat_adm
    refine ⟨d', hadm', fun u v huv => ?_, ?_, ?_⟩
    · dsimp only [d']
      rw [pairDist_mkWirePair]
      simp [φ, pairDistMatrix, huv]
    · dsimp only [d']
      rw [pairDist_mkWirePair]
      simp [φ, pairDistMatrix]
    · dsimp only [d']
      rw [pairDist_mkWirePair]
      simp [φ, pairDistMatrix]
  · obtain ⟨d', hadm', hold, hAM, hBM⟩ := midpoint_extension_ne d hadm hAB
    refine ⟨d', hadm', hold, ?_, ?_⟩
    · simpa [pairDistMatrix, dif_neg hAB] using hAM
    · simpa [pairDistMatrix, dif_neg hAB] using hBM

/-! ### Part 2C: Homogeneous Form `(3)` (`geometry.md` §1) -/

/-- Canonical distance on `Sym2 V` extending `d : WirePair V → ℝ` with zero on the diagonal. -/
noncomputable def sym2Dist {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨pairDistMatrix d, pairDistMatrix_symm d⟩ e

lemma sym2Dist_mk {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (u v : V) :
    sym2Dist d s(u, v) = pairDistMatrix d u v :=
  rfl

lemma sym2Dist_diag {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (v : V) :
    sym2Dist d s(v, v) = 0 := by
  simpa [sym2Dist] using pairDistMatrix_diag d v

lemma sym2Dist_wirePair {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (p : WirePair V) :
    sym2Dist d p.1 = d p := by
  obtain ⟨u, v, huv, hp⟩ := wirePair_exists_endpoints p
  rw [hp, sym2Dist_mk, pairDistMatrix, dif_neg huv]
  congr 1
  exact Subtype.ext hp.symm

lemma sym2Dist_nonneg {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (hd : ∀ p, 0 ≤ d p)
    (e : Sym2 V) :
    0 ≤ sym2Dist d e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [sym2Dist_mk]
    dsimp only [pairDistMatrix]
    split_ifs
    · exact le_rfl
    · exact hd _

lemma sym2_eq_diag_of_mem_isDiag {α : Type*} {s : Sym2 α} {v : α}
    (hv : v ∈ s) (hd : s.IsDiag) : s = s(v, v) := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hd
    subst hd
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> rfl

/-- Homogeneous form `(3)` (`geometry.md §1`) for `d : WirePair V → ℝ`. -/
def HomogeneousAdmissible (V : Type) [Fintype V] [DecidableEq V] (d : WirePair V → ℝ) : Prop :=
  (∀ p, 0 ≤ d p) ∧
  ∀ (G : SupplyGraph V) (_ : ∀ e : G.E, sym2Dist d (G.ends e) ≤ G.price e)
    (D : WirePair V → ℕ) (I : WireImpl G D) (M : ℝ),
    (∀ j : Fin I.k, (∑ e : G.E, G.price e * ((I.terms j).sup e : ℝ)) ≤ M) →
    (∑ p : WirePair V, d p * (D p : ℝ)) ≤
      M + (∑ e : G.E, G.price e) * Real.logb 2 (I.k : ℝ)

/-- Push any `WireImpl G D` onto `completeSupplyGraph V`, collapsing diagonal edges at their
unique vertex and summing non-diagonal parallel edges over `WirePair V`. -/
noncomputable def wireImpl_pushToComplete {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (D : WirePair V → ℕ) (I : WireImpl G D) :
    { I_c : WireImpl (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D //
      ∃ h : I_c.k = I.k,
        ∀ (j : Fin I_c.k) (p : WirePair V),
          (I_c.terms j).sup p =
            ∑ e ∈ @Finset.univ G.E G.fintypeE,
              if G.ends e = p.1 then (I.terms (Fin.cast h j)).sup e else 0 } := by
  classical
  letI := G.fintypeE
  letI := G.decEqE
  let DiagAt (v : V) := { e : G.E // G.ends e = s(v, v) }
  let termC (j : Fin I.k) :
      WireTerm (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)) D :=
    { sup := fun p => ∑ e : {e : G.E // G.ends e = p.1}, (I.terms j).sup e.1
      localMap := fun v xdem zsup =>
        ∑ zd : (e : DiagAt v) → Fin (2 ^ (I.terms j).sup e.1),
          (I.terms j).localMap v xdem (fun e he =>
            if hd : (G.ends e).IsDiag then
              have hdiag : G.ends e = s(v, v) := sym2_eq_diag_of_mem_isDiag he hd
              zd ⟨e, hdiag⟩
            else
              let p : WirePair V := ⟨G.ends e, hd⟩
              let hv : v ∈ p.1 := he
              (finPowSumEquiv (fun e' : {e' : G.E // G.ends e' = p.1} =>
                (I.terms j).sup e'.1) (zsup p hv)) ⟨e, rfl⟩) }
  have hterm_eval : ∀ (j : Fin I.k) (x : DemAssign V D),
      (termC j).eval x = (I.terms j).eval x := by
    intro j x
    unfold WireTerm.eval
    let NonDiagE := { e : G.E // ¬ (G.ends e).IsDiag }
    let eNonDiag :
        ((p : WirePair V) → Fin (2 ^ (termC j).sup p)) ≃
        ((e : NonDiagE) → Fin (2 ^ (I.terms j).sup e.1)) :=
      { toFun := fun z e =>
          let p : WirePair V := ⟨G.ends e.1, e.2⟩
          (finPowSumEquiv (fun e' : {e' : G.E // G.ends e' = p.1} =>
            (I.terms j).sup e'.1) (z p)) ⟨e.1, rfl⟩
        invFun := fun zn p =>
          (finPowSumEquiv (fun e' : {e' : G.E // G.ends e' = p.1} =>
            (I.terms j).sup e'.1)).symm (fun e' => zn ⟨e'.1, fun h => p.2 (e'.2 ▸ h)⟩)
        left_inv := fun z => by
          funext p
          dsimp only
          have hfun : (fun e' : {e' : G.E // G.ends e' = p.1} =>
              (finPowSumEquiv (fun e'' : {e'' : G.E // G.ends e'' = (⟨G.ends e'.1,
                fun h => p.2 (e'.2 ▸ h)⟩ : WirePair V).1} => (I.terms j).sup e''.1)
                (z ⟨G.ends e'.1, fun h => p.2 (e'.2 ▸ h)⟩)) ⟨e'.1, rfl⟩) =
              finPowSumEquiv (fun e' : {e' : G.E // G.ends e' = p.1} =>
                (I.terms j).sup e'.1) (z p) := by
            funext e'
            rcases e' with ⟨e1, he1⟩
            dsimp only
            have hcon : ∀ (p₁ p₂ : WirePair V) (hp : p₁ = p₂) (he1' : G.ends e1 = p₁.1)
                (he2' : G.ends e1 = p₂.1),
                (finPowSumEquiv (fun e'' : {e'' : G.E // G.ends e'' = p₁.1} =>
                  (I.terms j).sup e''.1) (z p₁)) ⟨e1, he1'⟩ =
                (finPowSumEquiv (fun e'' : {e'' : G.E // G.ends e'' = p₂.1} =>
                  (I.terms j).sup e''.1) (z p₂)) ⟨e1, he2'⟩ := by
              rintro p₁ p₂ rfl h1 h2; rfl
            exact hcon _ p (Subtype.ext he1) rfl he1
          rw [hfun, Equiv.symm_apply_apply]
        right_inv := fun zn => by
          funext e
          rcases e with ⟨e1, he1⟩
          dsimp only
          rw [Equiv.apply_symm_apply] }
    have hstep1 : (∑ z : (p : (completeSupplyGraph V (fun _ => 0) (fun _ => le_rfl)).E) →
          Fin (2 ^ (termC j).sup p),
          ∏ v : V, (termC j).localMap v (fun p hv => x p v hv) (fun p _ => z p)) =
        ∑ zn : (e : NonDiagE) → Fin (2 ^ (I.terms j).sup e.1),
          ∑ zd : (v : V) → (e : DiagAt v) → Fin (2 ^ (I.terms j).sup e.1),
            ∏ v : V, (I.terms j).localMap v (fun p hv => x p v hv) (fun e he =>
              if hd : (G.ends e).IsDiag then
                zd v ⟨e, sym2_eq_diag_of_mem_isDiag he hd⟩
              else
                zn ⟨e, hd⟩) := by
      change (∑ z : (p : WirePair V) → Fin (2 ^ (termC j).sup p),
          ∏ v : V, (termC j).localMap v (fun p hv => x p v hv) (fun p _ => z p)) = _
      rw [Fintype.sum_equiv eNonDiag
        (fun z => ∏ v : V, (termC j).localMap v (fun p hv => x p v hv) (fun p _ => z p))
        (fun zn => ∏ v : V, ∑ zd_v : (e : DiagAt v) → Fin (2 ^ (I.terms j).sup e.1),
          (I.terms j).localMap v (fun p hv => x p v hv) (fun e he =>
            if hd : (G.ends e).IsDiag then
              zd_v ⟨e, sym2_eq_diag_of_mem_isDiag he hd⟩
            else
              zn ⟨e, hd⟩)) (fun z => by
        refine Finset.prod_congr rfl fun v _ => ?_
        dsimp only [termC]
        refine Finset.sum_congr rfl fun zd_v _ => ?_
        refine congrArg _ (funext fun e => funext fun he => ?_)
        split_ifs with hd
        · rfl
        · dsimp only [eNonDiag]; rfl)]
      refine Finset.sum_congr rfl fun zn _ => ?_
      rw [Fintype.prod_sum]
    rw [hstep1, ← Fintype.sum_prod_type']
    have diagWitness : ∀ (e : G.E) (hd : (G.ends e).IsDiag),
        ∃ v : V, G.ends e = s(v, v) := fun e hd => by
      rcases (G.ends e).exists_rep with ⟨⟨a, b⟩, hab⟩
      have hab' : G.ends e = s(a, b) := hab.symm
      rw [hab', Sym2.mk_isDiag_iff] at hd
      exact ⟨a, hab'.trans (hd ▸ rfl)⟩
    let eAll :
        (((e : NonDiagE) → Fin (2 ^ (I.terms j).sup e.1)) ×
         ((v : V) → (e : DiagAt v) → Fin (2 ^ (I.terms j).sup e.1))) ≃
        ((e : G.E) → Fin (2 ^ (I.terms j).sup e)) :=
      { toFun := fun p e =>
          if hd : (G.ends e).IsDiag then
            let v := (diagWitness e hd).choose
            p.2 v ⟨e, (diagWitness e hd).choose_spec⟩
          else
            p.1 ⟨e, hd⟩
        invFun := fun z =>
          (fun e => z e.1, fun v e => z e.1)
        left_inv := fun ⟨zn, zd⟩ => Prod.ext
          (funext fun x => by dsimp only; rw [dif_neg x.2])
          (funext fun v => funext fun e => by
            dsimp only
            have hd : (G.ends e.1).IsDiag := by
              rw [e.2]
              exact Sym2.mk_isDiag_iff.mpr rfl
            rw [dif_pos hd]
            have hv : (diagWitness e.1 hd).choose = v := by
              have h1 : s((diagWitness e.1 hd).choose, (diagWitness e.1 hd).choose) = s(v, v) :=
                (diagWitness e.1 hd).choose_spec.symm.trans e.2
              rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
            have hcon : ∀ (v₁ v₂ : V) (hv : v₁ = v₂) (h1 : G.ends e.1 = s(v₁, v₁))
                (h2 : G.ends e.1 = s(v₂, v₂)),
                zd v₁ ⟨e.1, h1⟩ = zd v₂ ⟨e.1, h2⟩ := by
              rintro v₁ v₂ rfl h1 h2; rfl
            exact hcon _ v hv _ e.2)
        right_inv := fun z => by
          funext e
          dsimp only
          split_ifs <;> rfl }
    refine Fintype.sum_equiv eAll _ _ (fun ⟨zn, zd⟩ => ?_)
    refine Finset.prod_congr rfl fun v _ => ?_
    refine congrArg _ (funext fun e => funext fun he => ?_)
    split_ifs with hd
    · dsimp only [eAll, Equiv.coe_fn_mk]
      rw [dif_pos hd]
      have hv : (diagWitness e hd).choose = v := by
        have h1 : s((diagWitness e hd).choose, (diagWitness e hd).choose) = s(v, v) :=
          (diagWitness e hd).choose_spec.symm.trans (sym2_eq_diag_of_mem_isDiag he hd)
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hcon : ∀ (v₁ v₂ : V) (hv : v₁ = v₂) (h1 : G.ends e = s(v₁, v₁))
          (h2 : G.ends e = s(v₂, v₂)),
          zd v₁ ⟨e, h1⟩ = zd v₂ ⟨e, h2⟩ := by
        rintro v₁ v₂ rfl h1 h2; rfl
      exact (hcon _ v hv _ _).symm
    · dsimp only [eAll, Equiv.coe_fn_mk]
      rw [dif_neg hd]
  refine ⟨{ k := I.k, k_pos := I.k_pos, terms := termC, correct := fun x => ?_ }, rfl,
    fun j p => ?_⟩
  · simp_rw [hterm_eval]
    exact I.correct x
  · dsimp only [termC]
    symm
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun e : G.E => G.ends e = p.1)
      (by intro e; simp) (fun e => (I.terms (Fin.cast rfl j)).sup e)).trans
      (Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => by simp) _ _ (fun _ => rfl))

/-- Loop-free subgraph of a `SupplyGraph V` obtained by removing diagonal self-loops. -/
noncomputable def loopFreeGraph {V : Type} [DecidableEq V] (G : SupplyGraph V) : SupplyGraph V :=
  letI := G.fintypeE
  letI := G.decEqE
  { E := { e : G.E // ¬ (G.ends e).IsDiag }
    fintypeE := inferInstance
    decEqE := inferInstance
    ends := fun e => G.ends e.1
    price := fun e => G.price e.1
    price_nonneg := fun e => G.price_nonneg e.1
    connected := fun u v => by
      have hconn := G.connected u v
      induction hconn with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        rcases hstep with ⟨e, hxb, hyb⟩
        by_cases hbc : b = c
        · subst hbc; exact ih
        · have hnd : ¬ (G.ends e).IsDiag := fun hd => by
            rw [sym2_eq_diag_of_mem_isDiag hxb hd, Sym2.mem_iff] at hyb
            rcases hyb with h | h <;> exact hbc h.symm
          exact Relation.ReflTransGen.tail ih ⟨⟨e, hnd⟩, hxb, hyb⟩ }

/-- Eliminate diagonal edges from a `SupplyGraph V` while preserving connectedness and
transforming any `WireImpl G D` to an implementation on `loopFreeGraph G`. -/
noncomputable def wireImpl_elimDiag {V : Type} [Fintype V] [DecidableEq V]
    (G : SupplyGraph V) (D : WirePair V → ℕ) (I : WireImpl G D) :
    { I' : WireImpl (loopFreeGraph G) D //
      ∃ h : I'.k = I.k,
        ∀ (j : Fin I'.k) (e : (loopFreeGraph G).E),
          (I'.terms j).sup e = (I.terms (Fin.cast h j)).sup e.1 } := by
  classical
  letI := G.fintypeE
  letI := G.decEqE
  let G' := loopFreeGraph G
  let DiagAt (v : V) := { e : G.E // G.ends e = s(v, v) }
  let term' (j : Fin I.k) : WireTerm G' D :=
    { sup := fun e => (I.terms j).sup e.1
      localMap := fun v xdem zsup =>
        ∑ zd : (e : DiagAt v) → Fin (2 ^ (I.terms j).sup e.1),
          (I.terms j).localMap v xdem (fun e he =>
            if hd : (G.ends e).IsDiag then
              zd ⟨e, sym2_eq_diag_of_mem_isDiag he hd⟩
            else
              zsup ⟨e, hd⟩ he) }
  have hterm_eval : ∀ (j : Fin I.k) (x : DemAssign V D),
      (term' j).eval x = (I.terms j).eval x := by
    intro j x
    unfold WireTerm.eval
    have hstep1 : (∑ z : (e : G'.E) → Fin (2 ^ (term' j).sup e),
          ∏ v : V, (term' j).localMap v (fun p hv => x p v hv) (fun e _ => z e)) =
        ∑ z : (e : G'.E) → Fin (2 ^ (I.terms j).sup e.1),
          ∑ zd : (v : V) → (e : DiagAt v) → Fin (2 ^ (I.terms j).sup e.1),
            ∏ v : V, (I.terms j).localMap v (fun p hv => x p v hv) (fun e he =>
              if hd : (G.ends e).IsDiag then
                zd v ⟨e, sym2_eq_diag_of_mem_isDiag he hd⟩
              else
                z ⟨e, hd⟩) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [term']
      rw [Fintype.prod_sum]
    rw [hstep1, ← Fintype.sum_prod_type']
    have diagWitness : ∀ (e : G.E) (hd : (G.ends e).IsDiag),
        ∃ v : V, G.ends e = s(v, v) := fun e hd => by
      rcases (G.ends e).exists_rep with ⟨⟨a, b⟩, hab⟩
      have hab' : G.ends e = s(a, b) := hab.symm
      rw [hab', Sym2.mk_isDiag_iff] at hd
      exact ⟨a, hab'.trans (hd ▸ rfl)⟩
    let eAll :
        (((e : G'.E) → Fin (2 ^ (I.terms j).sup e.1)) ×
         ((v : V) → (e : DiagAt v) → Fin (2 ^ (I.terms j).sup e.1))) ≃
        ((e : G.E) → Fin (2 ^ (I.terms j).sup e)) :=
      { toFun := fun p e =>
          if hd : (G.ends e).IsDiag then
            let v := (diagWitness e hd).choose
            p.2 v ⟨e, (diagWitness e hd).choose_spec⟩
          else
            p.1 ⟨e, hd⟩
        invFun := fun z => (fun e => z e.1, fun _ e => z e.1)
        left_inv := fun ⟨zn, zd⟩ => Prod.ext
          (funext fun ⟨e, he⟩ => by dsimp only; rw [dif_neg he])
          (funext fun v => funext fun e => by
            dsimp only
            have hd : (G.ends e.1).IsDiag := by
              rw [e.2]; exact Sym2.mk_isDiag_iff.mpr rfl
            rw [dif_pos hd]
            have hv : (diagWitness e.1 hd).choose = v := by
              have h1 : s((diagWitness e.1 hd).choose, (diagWitness e.1 hd).choose) = s(v, v) :=
                (diagWitness e.1 hd).choose_spec.symm.trans e.2
              rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
            have hcon : ∀ (v₁ v₂ : V) (hv : v₁ = v₂) (h1 : G.ends e.1 = s(v₁, v₁))
                (h2 : G.ends e.1 = s(v₂, v₂)),
                zd v₁ ⟨e.1, h1⟩ = zd v₂ ⟨e.1, h2⟩ := by
              rintro v₁ v₂ rfl h1 h2; rfl
            exact hcon _ v hv _ e.2)
        right_inv := fun z => by
          funext e; dsimp only; split_ifs <;> rfl }
    refine Fintype.sum_equiv eAll _ _ (fun ⟨zn, zd⟩ => ?_)
    refine Finset.prod_congr rfl fun v _ => ?_
    refine congrArg _ (funext fun e => funext fun he => ?_)
    split_ifs with hd
    · dsimp only [eAll, Equiv.coe_fn_mk]
      rw [dif_pos hd]
      have hv : (diagWitness e hd).choose = v := by
        have h1 : s((diagWitness e hd).choose, (diagWitness e hd).choose) = s(v, v) :=
          (diagWitness e hd).choose_spec.symm.trans (sym2_eq_diag_of_mem_isDiag he hd)
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hcon : ∀ (v₁ v₂ : V) (hv : v₁ = v₂) (h1 : G.ends e = s(v₁, v₁))
          (h2 : G.ends e = s(v₂, v₂)),
          zd v₁ ⟨e, h1⟩ = zd v₂ ⟨e, h2⟩ := by
        rintro v₁ v₂ rfl h1 h2; rfl
      exact (hcon _ v hv _ _).symm
    · dsimp only [eAll, Equiv.coe_fn_mk]
      rw [dif_neg hd]
  let I' : WireImpl G' D :=
    { k := I.k
      k_pos := I.k_pos
      terms := term'
      correct := fun x => by simp_rw [hterm_eval]; exact I.correct x }
  exact ⟨I', rfl, fun _ _ => rfl⟩

/-- Elementary bound `(Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1` for `1 ≤ m`. -/
lemma nat_clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  by_cases h0 : Nat.clog 2 m = 0
  · rw [h0, Nat.cast_zero]
    have hlog : 0 ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
    linarith
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hlt : 2 ^ r < m := by
      by_contra hle
      have hle' : m ≤ 2 ^ r := Nat.le_of_not_lt hle
      have hclog : Nat.clog 2 m ≤ r := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle'
      omega
    have hltR : (2 : ℝ) ^ (r : ℝ) < (m : ℝ) := by
      exact_mod_cast hlt
    have hr_lt : (r : ℝ) < Real.logb 2 (m : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero (by omega))]
      exact hltR
    rw [hr, Nat.cast_succ]
    linarith

/-- Homogeneous form `(3)` (`geometry.md §1`): for any connected wire graph `G` dominating
`sym2Dist d` of total length `L = ∑ e, G.price e`, any `I : WireImpl G D` obeys
`d · D ≤ M + L * log₂ k` whenever `∀ j, G.price · S_j ≤ M`. -/
theorem homogeneous_form_eq3 {V : Type} [Fintype V] [DecidableEq V]
    (d : WirePair V → ℝ) (hadm : IsAdmissibleWireCost V d)
    (G : SupplyGraph V) (hprice : ∀ e : G.E, sym2Dist d (G.ends e) ≤ G.price e)
    (D : WirePair V → ℕ) (I : WireImpl G D) (M : ℝ)
    (hM : ∀ j : Fin I.k, (∑ e : G.E, G.price e * ((I.terms j).sup e : ℝ)) ≤ M) :
    (∑ p : WirePair V, d p * (D p : ℝ)) ≤
      M + (∑ e : G.E, G.price e) * Real.logb 2 (I.k : ℝ) := by
  classical
  let L : ℝ := ∑ e : G.E, G.price e
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun e _ => G.price_nonneg e
  have hM_nn : 0 ≤ M := by
    have hj0 : Fin I.k := ⟨0, I.k_pos⟩
    have h0 : 0 ≤ ∑ e : G.E, G.price e * ((I.terms hj0).sup e : ℝ) :=
      Finset.sum_nonneg fun e _ => mul_nonneg (G.price_nonneg e) (Nat.cast_nonneg _)
    exact le_trans h0 (hM hj0)
  have hlogk_nn : 0 ≤ Real.logb 2 (I.k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast I.k_pos)
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hEmpty : IsEmpty (WirePair V) := ⟨fun p => by
      obtain ⟨u, v, huv, _⟩ := wirePair_exists_endpoints p
      exact huv (Subsingleton.elim u v)⟩
    simp only [Fintype.sum_empty]
    nlinarith
  by_cases hk1 : I.k = 1
  · obtain ⟨I_c, hk_eq, hsup_eq⟩ := wireImpl_pushToComplete G D I
    have hadm_c := hadm.2 D (fun j => (I_c.terms j).sup) ⟨I_c, rfl, fun _ => rfl⟩
    have hj0 : ∀ j : Fin I_c.k, j = ⟨0, I_c.k_pos⟩ := fun j =>
      Fin.ext (by have := j.isLt; omega)
    have hsum_single : (∑ j : Fin I_c.k, (2 : ℝ) ^ (∑ p : WirePair V,
        d p * ((I_c.terms j).sup p : ℝ))) =
        (2 : ℝ) ^ (∑ p : WirePair V, d p * ((I_c.terms ⟨0, I_c.k_pos⟩).sup p : ℝ)) := by
      rw [Finset.sum_eq_single ⟨0, I_c.k_pos⟩]
      · intro j _ hne; exact absurd (hj0 j) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_single, Real.logb_rpow (by norm_num) (by norm_num)] at hadm_c
    have hsup0 : (∑ p : WirePair V, d p * ((I_c.terms ⟨0, I_c.k_pos⟩).sup p : ℝ)) ≤
        ∑ e : G.E, G.price e * ((I.terms ⟨0, I.k_pos⟩).sup e : ℝ) := by
      simp_rw [hsup_eq ⟨0, I_c.k_pos⟩]
      let j0 : Fin I.k := Fin.cast hk_eq ⟨0, I_c.k_pos⟩
      have hj0_eq : j0 = ⟨0, I.k_pos⟩ := Fin.ext rfl
      rw [← hj0_eq]
      have hrewrite : ∀ p : WirePair V, d p * ((∑ e ∈ @Finset.univ G.E G.fintypeE,
            if G.ends e = p.1 then (I.terms j0).sup e else 0 : ℕ) : ℝ) =
          ∑ e : G.E, if G.ends e = p.1 then sym2Dist d (G.ends e) * ((I.terms j0).sup e : ℝ)
            else 0 := by
        intro p
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with he
        · rw [← sym2Dist_wirePair d p, he]
        · rw [Nat.cast_zero, mul_zero]
      change (∑ p : WirePair V, d p * ((∑ e ∈ @Finset.univ G.E G.fintypeE,
          if G.ends e = p.1 then (I.terms j0).sup e else 0 : ℕ) : ℝ)) ≤ _
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hd : (G.ends e).IsDiag
      · have hzero : ∀ p : WirePair V, G.ends e ≠ p.1 := fun p he => p.2 (he ▸ hd)
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
        exact mul_nonneg (G.price_nonneg e) (Nat.cast_nonneg _)
      · let pe : WirePair V := ⟨G.ends e, hd⟩
        rw [Finset.sum_eq_single pe]
        · rw [if_pos rfl]
          exact mul_le_mul_of_nonneg_right (hprice e) (Nat.cast_nonneg _)
        · intro p _ hne
          rw [if_neg fun he => hne (Subtype.ext he.symm)]
        · intro h; exact absurd (Finset.mem_univ pe) h
    have hM0 := hM ⟨0, I.k_pos⟩
    have hlog1 : Real.logb 2 (I.k : ℝ) = 0 := by rw [hk1, Nat.cast_one, Real.logb_one]
    rw [hlog1, mul_zero, add_zero]
    exact le_trans hadm_c (le_trans hsup0 hM0)
  have hk2 : 2 ≤ I.k := by have := I.k_pos; omega
  let G' := loopFreeGraph G
  obtain ⟨I', hk_eq, hsup'⟩ := wireImpl_elimDiag G D I
  let instG'E : Fintype G'.E := G'.fintypeE
  let instG'D : DecidableEq G'.E := G'.decEqE
  have hG'price : ∀ e : G'.E, sym2Dist d (G'.ends e) ≤ G'.price e := fun e => hprice e.1
  have hL' : ∑ e : G'.E, G'.price e ≤ L := by
    let instGE : Fintype G.E := G.fintypeE
    have hsub : (∑ e : G'.E, G'.price e) =
        ∑ e ∈ Finset.univ.filter (fun e : G.E => ¬ (G.ends e).IsDiag), G.price e := by
      have hp : ∀ e : G.E,
          e ∈ Finset.univ.filter (fun e : G.E => ¬ (G.ends e).IsDiag) ↔ ¬ (G.ends e).IsDiag :=
        fun e => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))
      have h1 := @Finset.sum_subtype G.E ℝ _ (fun x => ¬ (G.ends x).IsDiag) G'.fintypeE
        (Finset.univ.filter fun e : G.E => ¬ (G.ends e).IsDiag) hp G.price
      exact h1.symm
    rw [hsub]
    exact Finset.sum_le_univ_sum_of_nonneg G.price_nonneg
  have hM' : ∀ j : Fin I'.k, (∑ e : G'.E, G'.price e * ((I'.terms j).sup e : ℝ)) ≤ M := by
    intro j
    let instGE : Fintype G.E := G.fintypeE
    let j0 : Fin I.k := Fin.cast hk_eq j
    have hsum : ∑ e : G'.E, G'.price e * ((I'.terms j).sup e : ℝ) =
        ∑ e ∈ Finset.univ.filter (fun e : G.E => ¬ (G.ends e).IsDiag),
          G.price e * ((I.terms j0).sup e : ℝ) := by
      have hp : ∀ e : G.E,
          e ∈ Finset.univ.filter (fun e : G.E => ¬ (G.ends e).IsDiag) ↔ ¬ (G.ends e).IsDiag :=
        fun e => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))
      have h1 := @Finset.sum_subtype G.E ℝ _ (fun x => ¬ (G.ends x).IsDiag) G'.fintypeE
        (Finset.univ.filter fun e : G.E => ¬ (G.ends e).IsDiag) hp
        (fun e => G.price e * ((I.terms j0).sup e : ℝ))
      have h2 : ∑ e : G'.E, G'.price e * ((I'.terms j).sup e : ℝ) =
          ∑ e : G'.E, G.price e.1 * ((I.terms j0).sup e.1 : ℝ) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hsup' j e]
        rfl
      exact h2.trans h1.symm
    rw [hsum]
    refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun e =>
      mul_nonneg (G.price_nonneg e) (Nat.cast_nonneg _)) (hM j0)
  have hexEdge : ∀ v : V, ∃ e : G'.E, v ∈ G'.ends e := by
    intro v
    obtain ⟨v', hv'⟩ := exists_ne v
    have hconn := G'.connected v v'
    cases Relation.ReflTransGen.cases_head hconn with
    | inl heq => exact absurd heq.symm hv'
    | inr hstep =>
      rcases hstep with ⟨u, ⟨e, hve, _⟩, _⟩
      exact ⟨e, hve⟩
  let k := I'.k
  have hk_pos : 0 < k := I'.k_pos
  have hk2' : 2 ≤ k := by rw [show k = I.k from hk_eq]; exact hk2
  let L' : ℝ := ∑ e : G'.E, G'.price e
  have hL'_nn : 0 ≤ L' := Finset.sum_nonneg fun e _ => G'.price_nonneg e
  have hstep_m : ∀ m : ℕ, 1 ≤ m →
      (∑ p : WirePair V, d p * (D p : ℝ)) ≤
        M + L' * Real.logb 2 (k : ℝ) +
          (k * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + L') / ((m * m : ℕ) : ℝ) := by
    intro m hm
    let n : ℕ := m * m
    have hn_pos : 0 < n := Nat.mul_pos hm hm
    let TypeVec := { c : Fin k → Fin (n + 1) // ∑ j : Fin k, (c j).val = n }
    have hTV_nonempty : Nonempty TypeVec := by
      refine ⟨fun j => if j = ⟨0, hk_pos⟩ then ⟨n, Nat.lt_succ_self n⟩ else ⟨0, Nat.zero_lt_succ n⟩,
        ?_⟩
      rw [Finset.sum_eq_single ⟨0, hk_pos⟩]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hTV_card : Fintype.card TypeVec ≤ (n + 1) ^ k := by
      have hinj : Function.Injective (Subtype.val : TypeVec → (Fin k → Fin (n + 1))) :=
        Subtype.val_injective
      calc Fintype.card TypeVec
          ≤ Fintype.card (Fin k → Fin (n + 1)) := Fintype.card_le_of_injective _ hinj
        _ = (n + 1) ^ k := by simp
    let wordType (w : Fin n → Fin k) : TypeVec :=
      ⟨fun j => ⟨(Finset.univ.filter fun i => w i = j).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩,
        by
          have hpart : (∑ j : Fin k, (Finset.univ.filter fun i => w i = j).card) =
              (Finset.univ : Finset (Fin n)).card := by
            rw [← Finset.card_biUnion (fun a _ b _ hab =>
              Finset.disjoint_filter.mpr fun i _ ha hb => hab (ha.symm.trans hb))]
            congr 1
            ext i
            simp
          simpa using hpart⟩
    let b : ℕ := Nat.clog 2 (k ^ n)
    let eWord : (Fin n → Fin k) ≃ Fin (k ^ n) :=
      (Fintype.equivFin (Fin n → Fin k)).trans (finCongr (by simp))
    have hkn_le : k ^ n ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) (k ^ n)
    let decodeSel (c : Fin (2 ^ b)) : Option (Fin n → Fin k) :=
      if hc : c.val < k ^ n then some (eWord.symm ⟨c.val, hc⟩) else none
    let encodeSel (w : Fin n → Fin k) : Fin (2 ^ b) :=
      ⟨(eWord w).val, lt_of_lt_of_le (eWord w).isLt hkn_le⟩
    have hdec_enc : ∀ w, decodeSel (encodeSel w) = some w := fun w => by
      dsimp only [decodeSel, encodeSel]
      rw [dif_pos (eWord w).isLt]
      simp
    have hdec_inj : ∀ c w₁ w₂, decodeSel c = some w₁ → decodeSel c = some w₂ → w₁ = w₂ :=
      fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)
    have henc_inj : Function.Injective encodeSel := fun w₁ w₂ h => by
      have h1 := hdec_enc w₁
      have h2 := hdec_enc w₂
      rw [h] at h1
      exact Option.some.inj (h1.symm.trans h2)
    let supNu (ν : TypeVec) (e : G'.E) : ℕ :=
      b + ∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e
    let slotEquiv (w : Fin n → Fin k) {ν : TypeVec} (hw : wordType w = ν) (j : Fin k) :
        { i : Fin n // w i = j } ≃ Fin (ν.1 j).val :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype]
        exact congrArg (fun tv : TypeVec => (tv.1 j).val) hw)
    let dataEquiv (w : Fin n → Fin k) {ν : TypeVec} (hw : wordType w = ν) (e : G'.E) :
        Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e) ≃
          ((i : Fin n) → Fin (2 ^ (I'.terms (w i)).sup e)) :=
      (finPowSumEquiv (fun j : Fin k => (ν.1 j).val * (I'.terms j).sup e)).trans
        ((Equiv.piCongrRight fun j => finPowMulEquiv (ν.1 j).val ((I'.terms j).sup e)).trans
          { toFun := fun g i => g (w i) (slotEquiv w hw (w i) ⟨i, rfl⟩)
            invFun := fun h j t =>
              let idx := (slotEquiv w hw j).symm t
              Fin.cast (congrArg (fun j' => 2 ^ (I'.terms j').sup e) idx.2) (h idx.1)
            left_inv := fun g => by
              funext j t
              dsimp only
              have hidx : slotEquiv w hw j ((slotEquiv w hw j).symm t) = t :=
                (slotEquiv w hw j).apply_symm_apply t
              generalize (slotEquiv w hw j).symm t = idx at hidx ⊢
              rcases idx with ⟨i, hi⟩
              have inv_eq : ∀ (j' : Fin k) (hi' : w i = j') (t' : Fin (ν.1 j').val),
                  slotEquiv w hw j' ⟨i, hi'⟩ = t' →
                  Fin.cast (congrArg (fun j'' => 2 ^ (I'.terms j'').sup e) hi')
                    (g (w i) (slotEquiv w hw (w i) ⟨i, rfl⟩)) = g j' t' := by
                rintro j' rfl t' ht'
                rw [ht']
                rfl
              exact inv_eq j hi t hidx
            right_inv := fun h => by
              funext i
              dsimp only
              have hidx : (slotEquiv w hw (w i)).symm (slotEquiv w hw (w i) ⟨i, rfl⟩) =
                  ⟨i, rfl⟩ :=
                (slotEquiv w hw (w i)).symm_apply_apply ⟨i, rfl⟩
              have right_eq : ∀ (idx : { i' : Fin n // w i' = w i }),
                  idx = ⟨i, rfl⟩ →
                  Fin.cast (congrArg (fun j' => 2 ^ (I'.terms j').sup e) idx.2)
                    (h idx.1) = h i := by
                intro idx heq
                rcases idx with ⟨i', hi'⟩
                simp only [Subtype.mk.injEq] at heq
                subst heq
                rfl
              exact right_eq _ hidx })
    let splitDem (v : V) (xdem : LocalDem V (n • D) v) (i : Fin n) : LocalDem V D v :=
      fun p hv => ((finPowMulEquiv n (D p))
        (Fin.cast (congrArg (2 ^ ·) (by simp [Pi.smul_apply, smul_eq_mul])) (xdem p hv))) i
    let splitAssign (x : DemAssign V (n • D)) (i : Fin n) : DemAssign V D :=
      fun p v hv => splitDem v (fun q hq => x q v hq) i p hv
    let termNu (ν : TypeVec) : WireTerm G' (n • D) :=
      { sup := supNu ν
        localMap := fun v xdem zsup =>
          let splitZ (e : G'.E) (he : v ∈ G'.ends e) :=
            finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e) (zsup e he)
          let e0 := (hexEdge v).choose
          let he0 := (hexEdge v).choose_spec
          let c0 := (splitZ e0 he0).1
          if _ : ∀ e he, (splitZ e he).1 = c0 then
            match decodeSel c0 with
            | some w =>
              if hw : wordType w = ν then
                ∏ i : Fin n, (I'.terms (w i)).localMap v (splitDem v xdem i)
                  (fun e he => dataEquiv w hw e (splitZ e he).2 i)
              else 0
            | none => 0
          else 0 }
    have htermNu_eval : ∀ (ν : TypeVec) (x : DemAssign V (n • D)),
        (termNu ν).eval x =
          ∑ w : Fin n → Fin k, if wordType w = ν then
            ∏ i : Fin n, (I'.terms (w i)).eval (splitAssign x i) else 0 := by
      intro ν x
      conv_lhs => unfold WireTerm.eval
      let eZ : ((e : G'.E) → Fin (2 ^ supNu ν e)) ≃
          ((e : G'.E) → Fin (2 ^ b)) ×
            ((e : G'.E) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e)) :=
        (Equiv.piCongrRight fun e =>
          finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e)).trans
          (piProdEquiv (fun _ => Fin (2 ^ b))
            (fun e => Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e)))
      rw [Fintype.sum_equiv eZ
        (fun z => ∏ v : V, (termNu ν).localMap v (fun q hq => x q v hq) (fun e _ => z e))
        (fun p => ∏ v : V, (termNu ν).localMap v (fun q hq => x q v hq)
          (fun e _ => eZ.symm p e))
        (fun z => Finset.prod_congr rfl fun v _ => congrArg _ (funext fun e => funext fun _ =>
          (congrFun (eZ.symm_apply_apply z) e).symm))]
      rw [Fintype.sum_prod_type]
      have hsel_split : ∀ (sel : G'.E → Fin (2 ^ b))
          (data : (e : G'.E) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e))
          (e : G'.E),
          finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e)
            (eZ.symm (sel, data) e) = (sel e, data e) := fun sel data e => by
        have h1 := eZ.apply_symm_apply (sel, data)
        have h2 : (eZ (eZ.symm (sel, data))).1 e = sel e := congrFun (congrArg Prod.fst h1) e
        have h3 : (eZ (eZ.symm (sel, data))).2 e = data e := congrFun (congrArg Prod.snd h1) e
        exact Prod.ext (Fin.ext (congrArg Fin.val h2)) (Fin.ext (congrArg Fin.val h3))
      have hgood : ∀ (w : Fin n → Fin k) (hw : wordType w = ν),
          (∑ data : (e : G'.E) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e),
            ∏ v : V, (termNu ν).localMap v (fun q hq => x q v hq)
              (fun e _ => eZ.symm (fun _ => encodeSel w, data) e)) =
          ∏ i : Fin n, (I'.terms (w i)).eval (splitAssign x i) := by
        intro w hw
        have hloc : ∀ (data : (e : G'.E) →
              Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e)) (v : V),
            (termNu ν).localMap v (fun q hq => x q v hq)
              (fun e _ => eZ.symm (fun _ => encodeSel w, data) e) =
            ∏ i : Fin n, (I'.terms (w i)).localMap v (splitDem v (fun q hq => x q v hq) i)
              (fun e _ => dataEquiv w hw e (data e) i) := by
          intro data v
          dsimp only [termNu]
          have hsel : ∀ e : G'.E,
              (finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e)
                (eZ.symm (fun _ => encodeSel w, data) e)).1 = encodeSel w := fun e => by
            rw [hsel_split]
          have hconst : ∀ (e : G'.E) (_ : v ∈ G'.ends e),
              (finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e)
                (eZ.symm (fun _ => encodeSel w, data) e)).1 =
              (finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup (hexEdge v).choose)
                (eZ.symm (fun _ => encodeSel w, data) (hexEdge v).choose)).1 :=
            fun e _ => (hsel e).trans (hsel _).symm
          rw [dif_pos hconst]
          have hc0 : (finPowAddEquiv b
              (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup (hexEdge v).choose)
              (eZ.symm (fun _ => encodeSel w, data) (hexEdge v).choose)).1 = encodeSel w :=
            hsel _
          rw [hc0, hdec_enc w]
          dsimp only
          rw [dif_pos hw]
          refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
          funext e he
          rw [hsel_split]
        simp_rw [hloc]
        let eData :
            ((e : G'.E) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e)) ≃
            ((i : Fin n) → (e : G'.E) → Fin (2 ^ (I'.terms (w i)).sup e)) :=
          (Equiv.piCongrRight fun e => dataEquiv w hw e).trans (Equiv.piComm _)
        rw [Fintype.sum_equiv eData
          (fun data => ∏ v : V, ∏ i : Fin n,
            (I'.terms (w i)).localMap v (splitDem v (fun q hq => x q v hq) i)
              (fun e _ => dataEquiv w hw e (data e) i))
          (fun z => ∏ i : Fin n, ∏ v : V,
            (I'.terms (w i)).localMap v (splitDem v (fun q hq => x q v hq) i)
              (fun e _ => z i e))
          (fun data => by rw [Finset.prod_comm]; rfl)]
        exact (Fintype.prod_sum (fun (i : Fin n) (z_i : (e : G'.E) →
          Fin (2 ^ (I'.terms (w i)).sup e)) => ∏ v : V,
            (I'.terms (w i)).localMap v (splitDem v (fun q hq => x q v hq) i)
              (fun e _ => z_i e))).symm
      have hbad : ∀ sel : G'.E → Fin (2 ^ b),
          (¬ ∃ w : Fin n → Fin k, wordType w = ν ∧ ∀ e, sel e = encodeSel w) →
          (∑ data : (e : G'.E) → Fin (2 ^ ∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e),
            ∏ v : V, (termNu ν).localMap v (fun q hq => x q v hq)
              (fun e _ => eZ.symm (sel, data) e)) = 0 := by
        intro sel hnot
        refine Finset.sum_eq_zero fun data _ => ?_
        by_contra hprod_ne
        have hloc_ne : ∀ v : V, (termNu ν).localMap v (fun q hq => x q v hq)
            (fun e _ => eZ.symm (sel, data) e) ≠ 0 := by
          intro v hv0
          apply hprod_ne
          exact Finset.prod_eq_zero (Finset.mem_univ v) hv0
        have hconst_all : ∀ (v : V) (e : G'.E), v ∈ G'.ends e →
            sel e = sel (hexEdge v).choose := by
          intro v e he
          have hv := hloc_ne v
          dsimp only [termNu] at hv
          by_cases hcon : ∀ (e' : G'.E) (_ : v ∈ G'.ends e'),
              (finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e')
                (eZ.symm (sel, data) e')).1 =
              (finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup (hexEdge v).choose)
                (eZ.symm (sel, data) (hexEdge v).choose)).1
          · have h1 := hcon e he
            rw [hsel_split, hsel_split] at h1
            exact h1
          · exact absurd (dif_neg hcon) hv
        have hconst_vert : ∀ u v : V, sel (hexEdge u).choose = sel (hexEdge v).choose := by
          intro u v
          have hconn := G'.connected u v
          induction hconn with
          | refl => rfl
          | @tail b_v c_v _ hstep ih =>
            rcases hstep with ⟨e, hb_mem, hc_mem⟩
            exact ih.trans ((hconst_all b_v e hb_mem).symm.trans (hconst_all c_v e hc_mem))
        obtain ⟨v0⟩ := hnontriv.to_nonempty
        let c0 := sel (hexEdge v0).choose
        have hsel_eq : ∀ e : G'.E, sel e = c0 := by
          intro e
          rcases (G'.ends e).exists_rep with ⟨⟨u, v⟩, huv⟩
          have hu : u ∈ G'.ends e := huv ▸ Sym2.mem_mk_left u v
          exact (hconst_all u e hu).trans (hconst_vert u v0)
        have hv0 := hloc_ne v0
        dsimp only [termNu] at hv0
        have hc0_eq : (finPowAddEquiv b
            (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup (hexEdge v0).choose)
            (eZ.symm (sel, data) (hexEdge v0).choose)).1 = c0 := by
          rw [hsel_split]
        have hcon0 : ∀ (e : G'.E) (he : v0 ∈ G'.ends e),
            (finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup e)
              (eZ.symm (sel, data) e)).1 =
            (finPowAddEquiv b (∑ j : Fin k, (ν.1 j).val * (I'.terms j).sup (hexEdge v0).choose)
              (eZ.symm (sel, data) (hexEdge v0).choose)).1 := fun e _ => by
          rw [hsel_split, hsel_split]; exact hconst_all v0 e (by assumption)
        rw [dif_pos hcon0, hc0_eq] at hv0
        cases hdec : decodeSel c0 with
        | none => rw [hdec] at hv0; exact hv0 rfl
        | some w =>
          rw [hdec] at hv0
          dsimp only at hv0
          by_cases hw : wordType w = ν
          · apply hnot
            refine ⟨w, hw, fun e => (hsel_eq e).trans ?_⟩
            have hc_enc : c0 = encodeSel w := by
              dsimp only [decodeSel] at hdec
              split_ifs at hdec with hlt
              have hw_eq : eWord.symm ⟨c0.val, hlt⟩ = w := Option.some.inj hdec
              rw [← hw_eq]
              apply Fin.ext
              simp [encodeSel]
            exact hc_enc
          · rw [dif_neg hw] at hv0
            exact hv0 rfl
      let S : Finset (Fin n → Fin k) := Finset.univ.filter fun w => wordType w = ν
      have hRHS_f : (∑ w : Fin n → Fin k, if wordType w = ν then
            ∏ i : Fin n, (I'.terms (w i)).eval (splitAssign x i) else 0) =
          ∑ w ∈ S, ∏ i : Fin n, (I'.terms (w i)).eval (splitAssign x i) := by
        rw [Finset.sum_filter]
      rw [hRHS_f]
      obtain ⟨v0⟩ := hnontriv.to_nonempty
      let e0 : G'.E := (hexEdge v0).choose
      let fSel : (Fin n → Fin k) → (G'.E → Fin (2 ^ b)) := fun w _ => encodeSel w
      have hfSel_inj : Function.Injective fSel := fun w₁ w₂ h =>
        henc_inj (congrFun h e0)
      have hsub : Finset.image fSel S ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun sel _ hnot => by
        apply hbad sel
        rintro ⟨w, hw, hsel⟩
        apply hnot
        refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, ?_⟩
        funext e
        exact (hsel e).symm)]
      rw [Finset.sum_image (fun w₁ _ w₂ _ h => hfSel_inj h)]
      refine Finset.sum_congr rfl fun w hw => ?_
      exact hgood w (Finset.mem_filter.mp hw).2
    let eTV := Fintype.equivFin TypeVec
    have hk_n_pos : 0 < Fintype.card TypeVec := Fintype.card_pos_iff.mpr hTV_nonempty
    let In : WireImpl G' (n • D) :=
      { k := Fintype.card TypeVec
        k_pos := hk_n_pos
        terms := fun idx => termNu (eTV.symm idx)
        correct := fun x => by
          simp_rw [htermNu_eval]
          rw [Fintype.sum_equiv eTV.symm _ (fun ν => ∑ w : Fin n → Fin k,
            if wordType w = ν then ∏ i : Fin n, (I'.terms (w i)).eval (splitAssign x i)
            else 0) (fun _ => rfl)]
          rw [Finset.sum_comm]
          have hsum_w : ∀ w : Fin n → Fin k,
              (∑ ν : TypeVec, if wordType w = ν then
                ∏ i : Fin n, (I'.terms (w i)).eval (splitAssign x i) else 0) =
              ∏ i : Fin n, (I'.terms (w i)).eval (splitAssign x i) := fun w => by
            rw [Finset.sum_eq_single (wordType w)]
            · exact if_pos rfl
            · intro ν _ hne; exact if_neg hne.symm
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hsum_w]
          rw [← Fintype.prod_sum (fun i j => (I'.terms j).eval (splitAssign x i))]
          simp_rw [I'.correct]
          unfold wireArray
          have hwa_iff : (∀ (i : Fin n) (p : WirePair V) (u v : V) (hu : u ∈ p.1) (hv : v ∈ p.1),
              splitAssign x i p u hu = splitAssign x i p v hv) ↔
              (∀ (p : WirePair V) (u v : V) (hu : u ∈ p.1) (hv : v ∈ p.1),
                x p u hu = x p v hv) := by
            constructor
            · intro h p u v hu hv
              have hlen : ((n • D) p) = n * D p := by simp [Pi.smul_apply, smul_eq_mul]
              have heq : Fin.cast (congrArg (2 ^ ·) hlen) (x p u hu) =
                  Fin.cast (congrArg (2 ^ ·) hlen) (x p v hv) := by
                apply (finPowMulEquiv n (D p)).injective
                funext i
                exact h i p u v hu hv
              exact Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val heq)
            · intro h i p u v hu hv
              dsimp only [splitAssign, splitDem]
              rw [h p u v hu hv]
          by_cases hX : ∀ (p : WirePair V) (u v : V) (hu : u ∈ p.1) (hv : v ∈ p.1),
              x p u hu = x p v hv
          · rw [if_pos hX]
            have hXi := hwa_iff.mpr hX
            refine Finset.prod_eq_one fun i _ => ?_
            exact if_pos (hXi i)
          · rw [if_neg hX]
            have hnot : ∃ i : Fin n, ¬ ∀ (p : WirePair V) (u v : V) (hu : u ∈ p.1) (hv : v ∈ p.1),
                splitAssign x i p u hu = splitAssign x i p v hv := by
              by_contra hAll
              push Not at hAll
              exact hX (hwa_iff.mp hAll)
            rcases hnot with ⟨i0, hi0⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0) }
    obtain ⟨Ic, hkc, hsupc⟩ := wireImpl_pushToComplete G' (n • D) In
    have hadm_c := hadm.2 (n • D) (fun idx => (Ic.terms idx).sup) ⟨Ic, rfl, fun _ => rfl⟩
    have hLHS_n : (∑ p : WirePair V, d p * (((n • D) p : ℕ) : ℝ)) =
        (n : ℝ) * (∑ p : WirePair V, d p * (D p : ℝ)) := by
      simp_rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have hkn_pos : 1 ≤ k ^ n := Nat.one_le_pow n k hk_pos
    have hb_le : (b : ℝ) ≤ (n : ℝ) * Real.logb 2 (k : ℝ) + 1 := by
      have h := nat_clog_two_le_logb_add_one hkn_pos
      have hlog : Real.logb 2 ((k ^ n : ℕ) : ℝ) = (n : ℝ) * Real.logb 2 (k : ℝ) := by
        rw [Nat.cast_pow, Real.logb_pow]
      linarith
    have hsup_idx : ∀ idx : Fin Ic.k,
        (∑ p : WirePair V, d p * ((Ic.terms idx).sup p : ℝ)) ≤
          (n : ℝ) * M + (n : ℝ) * L' * Real.logb 2 (k : ℝ) + L' := by
      intro idx
      let idx' : Fin In.k := Fin.cast hkc idx
      let ν : TypeVec := eTV.symm idx'
      have hpush : (∑ p : WirePair V, d p * ((Ic.terms idx).sup p : ℝ)) ≤
          ∑ e : G'.E, G'.price e * ((In.terms idx').sup e : ℝ) := by
        simp_rw [hsupc idx]
        have hrewrite : ∀ p : WirePair V, d p * ((∑ e ∈ @Finset.univ G'.E G'.fintypeE,
              if G'.ends e = p.1 then (In.terms (Fin.cast hkc idx)).sup e else 0 : ℕ) : ℝ) =
            ∑ e : G'.E, if G'.ends e = p.1 then
              sym2Dist d (G'.ends e) * ((In.terms idx').sup e : ℝ) else 0 := by
          intro p
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr (by ext; simp) fun e _ => ?_
          split_ifs with he
          · rw [← sym2Dist_wirePair d p, he]
          · rw [Nat.cast_zero, mul_zero]
        simp_rw [hrewrite]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun e _ => ?_
        have hnd : ¬ (G'.ends e).IsDiag := e.2
        let pe : WirePair V := ⟨G'.ends e, hnd⟩
        rw [Finset.sum_eq_single pe]
        · rw [if_pos rfl]
          exact mul_le_mul_of_nonneg_right (hG'price e) (Nat.cast_nonneg _)
        · intro p _ hne
          rw [if_neg fun he => hne (Subtype.ext he.symm)]
        · intro h; exact absurd (Finset.mem_univ pe) h
      have hterm_bd : (∑ e : G'.E, G'.price e * ((In.terms idx').sup e : ℝ)) =
          L' * (b : ℝ) + ∑ j : Fin k, ((ν.1 j).val : ℝ) *
            (∑ e : G'.E, G'.price e * ((I'.terms j).sup e : ℝ)) := by
        have hsup_ν : ∀ e : G'.E, ((In.terms idx').sup e : ℝ) =
            (b : ℝ) + ∑ j : Fin k, ((ν.1 j).val : ℝ) * ((I'.terms j).sup e : ℝ) := fun e => by
          change (supNu ν e : ℝ) = _
          dsimp only [supNu]
          push_cast
          rfl
        simp_rw [hsup_ν, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr (by ext; simp) fun e _ => by ring
      have hsum_ν : (∑ j : Fin k, ((ν.1 j).val : ℝ)) = (n : ℝ) := by
        have := ν.2
        exact_mod_cast this
      have hM_sum : (∑ j : Fin k, ((ν.1 j).val : ℝ) *
            (∑ e : G'.E, G'.price e * ((I'.terms j).sup e : ℝ))) ≤ (n : ℝ) * M := by
        calc ∑ j : Fin k, ((ν.1 j).val : ℝ) *
              (∑ e : G'.E, G'.price e * ((I'.terms j).sup e : ℝ))
            ≤ ∑ j : Fin k, ((ν.1 j).val : ℝ) * M :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hM' j) (Nat.cast_nonneg _)
          _ = (∑ j : Fin k, ((ν.1 j).val : ℝ)) * M := (Finset.sum_mul _ _ _).symm
          _ = (n : ℝ) * M := by rw [hsum_ν]
      have hL_bd : L' * (b : ℝ) ≤ L' * ((n : ℝ) * Real.logb 2 (k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hb_le hL'_nn
      linarith
    let C : ℝ := (n : ℝ) * M + (n : ℝ) * L' * Real.logb 2 (k : ℝ) + L'
    have hsum_pow : (∑ idx : Fin Ic.k, (2 : ℝ) ^ (∑ p : WirePair V,
          d p * ((Ic.terms idx).sup p : ℝ))) ≤ ((n + 1 : ℝ) ^ k) * (2 : ℝ) ^ C := by
      have h1 : (∑ idx : Fin Ic.k, (2 : ℝ) ^ (∑ p : WirePair V,
            d p * ((Ic.terms idx).sup p : ℝ))) ≤ ∑ _ : Fin Ic.k, (2 : ℝ) ^ C :=
        Finset.sum_le_sum fun idx _ => Real.rpow_le_rpow_of_exponent_le (by norm_num) (hsup_idx idx)
      have hcardR : (Ic.k : ℝ) ≤ (n + 1 : ℝ) ^ k := by
        have hkIc : Ic.k = Fintype.card TypeVec := hkc
        rw [hkIc]
        exact_mod_cast hTV_card
      calc ∑ idx : Fin Ic.k, (2 : ℝ) ^ (∑ p : WirePair V, d p * ((Ic.terms idx).sup p : ℝ))
          ≤ (Ic.k : ℝ) * (2 : ℝ) ^ C := by simpa using h1
        _ ≤ ((n + 1 : ℝ) ^ k) * (2 : ℝ) ^ C :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
    have hpos_sum : 0 < ∑ idx : Fin Ic.k, (2 : ℝ) ^ (∑ p : WirePair V,
        d p * ((Ic.terms idx).sup p : ℝ)) := by
      have h0 : Fin Ic.k := ⟨0, Ic.k_pos⟩
      exact Finset.sum_pos (fun _ _ => by positivity) ⟨h0, Finset.mem_univ h0⟩
    have hlog_le : (n : ℝ) * (∑ p : WirePair V, d p * (D p : ℝ)) ≤
        (k : ℝ) * Real.logb 2 ((n : ℝ) + 1) + C := by
      rw [← hLHS_n]
      refine le_trans hadm_c ?_
      refine le_trans (Real.logb_le_logb_of_le (by norm_num) hpos_sum hsum_pow) ?_
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num)]
      have hpow : Real.logb 2 ((n + 1 : ℝ) ^ k) = (k : ℝ) * Real.logb 2 ((n : ℝ) + 1) := by
        rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
      rw [hpow]
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    rw [← le_div_iff₀' hn_posR] at hlog_le
    dsimp only [C] at hlog_le
    have heq_rhs : ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1) +
        ((n : ℝ) * M + (n : ℝ) * L' * Real.logb 2 (k : ℝ) + L')) / (n : ℝ) =
        M + L' * Real.logb 2 (k : ℝ) +
          (k * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + L') / ((m * m : ℕ) : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
      dsimp only [n]
      push_cast
      field_simp [hne]
      ring
    rwa [heq_rhs] at hlog_le
  -- Let `m → ∞` using `Real.log y ≤ 2 * √y`
  have hlog_bound : ∀ m : ℕ, 1 ≤ m →
      Real.logb 2 (((m * m : ℕ) : ℝ) + 1) ≤ (4 / Real.log 2) * (m : ℝ) := by
    intro m hm
    let y : ℝ := ((m * m : ℕ) : ℝ) + 1
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hy_pos : 0 < y := by positivity
    have hsq_le : Real.sqrt y ≤ 2 * (m : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      dsimp only [y]
      push_cast
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hlog_y : Real.log y = 2 * Real.log (Real.sqrt y) := by
      conv_lhs => rw [← Real.sq_sqrt (le_of_lt hy_pos)]
      rw [Real.log_pow]
      norm_num
    have hlog_sqrt : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have : (4 / Real.log 2) * (m : ℝ) * Real.log 2 = 4 * (m : ℝ) := by
      field_simp [ne_of_gt hlog2_pos]
    rw [this]
    linarith
  have hMainL' : (∑ p : WirePair V, d p * (D p : ℝ)) ≤ M + L' * Real.logb 2 (k : ℝ) := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    let A : ℝ := (k : ℝ) * (4 / Real.log 2) + L'
    have hA_nn : 0 ≤ A := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (A / ε + 1)
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) ≤ A / ε := div_nonneg hA_nn (le_of_lt hε)
      have hmR : (1 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast le_of_lt hmR
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hAm : A / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hm_posR]
      have h1 : A / ε < (m : ℝ) := by linarith
      rwa [div_lt_iff₀ hε, mul_comm] at h1
    have hstep := hstep_m m hm1
    have hrem : ((k : ℝ) * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + L') /
        ((m * m : ℕ) : ℝ) ≤ A / (m : ℝ) := by
      have hm2_pos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by
        push_cast; exact mul_pos hm_posR hm_posR
      have hnum : (k : ℝ) * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + L' ≤ A * (m : ℝ) := by
        have hk_b := mul_le_mul_of_nonneg_left (hlog_bound m hm1) (Nat.cast_nonneg k)
        have hL'_m : L' ≤ L' * (m : ℝ) := le_mul_of_one_le_right hL'_nn (by exact_mod_cast hm1)
        dsimp only [A]
        linarith
      calc ((k : ℝ) * Real.logb 2 (((m * m : ℕ) : ℝ) + 1) + L') / ((m * m : ℕ) : ℝ)
          ≤ (A * (m : ℝ)) / ((m : ℝ) * (m : ℝ)) := by
            push_cast at hnum hm2_pos ⊢
            exact div_le_div_of_nonneg_right hnum (le_of_lt hm2_pos)
        _ = A / (m : ℝ) := by
            have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
            field_simp [hne]
    linarith
  have hlogk'_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hk_pos)
  have hL_term : L' * Real.logb 2 (k : ℝ) ≤ L * Real.logb 2 (I.k : ℝ) := by
    have heq : (k : ℝ) = (I.k : ℝ) := by simp [k, hk_eq]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hL' (heq ▸ hlogk'_nn)
  linarith

/-- Every `IsAdmissibleWireCost` metric satisfies the homogeneous form `(3)`. -/
theorem IsAdmissibleWireCost.homogeneousAdmissible {V : Type} [Fintype V] [DecidableEq V]
    {d : WirePair V → ℝ} (hadm : IsAdmissibleWireCost V d) : HomogeneousAdmissible V d :=
  ⟨hadm.1, homogeneous_form_eq3 d hadm⟩

/-- Homogeneous form `(3)` under arbitrary site maps `φ : U → V` (supporting coincident
locations `φ u = φ v`). -/
theorem homogeneous_form_eq3_map {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (d : WirePair V → ℝ) (hadm : IsAdmissibleWireCost V d) (φ : U → V)
    (G : SupplyGraph U) (hprice : ∀ e : G.E, sym2Dist d (Sym2.map φ (G.ends e)) ≤ G.price e)
    (D : WirePair U → ℕ) (I : WireImpl G D) (M : ℝ)
    (hM : ∀ j : Fin I.k, (∑ e : G.E, G.price e * ((I.terms j).sup e : ℝ)) ≤ M) :
    (∑ p : WirePair U, sym2Dist d (Sym2.map φ p.1) * (D p : ℝ)) ≤
      M + (∑ e : G.E, G.price e) * Real.logb 2 (I.k : ℝ) := by
  classical
  let dU : WirePair U → ℝ :=
    pairDist (fun x y => pairDistMatrix d (φ x) (φ y))
      (fun x y => pairDistMatrix_symm d (φ x) (φ y))
  have hmat_adm :
      IsAdmissibleWireCost V (pairDist (pairDistMatrix d) (pairDistMatrix_symm d)) := by
    have heq : pairDist (pairDistMatrix d) (pairDistMatrix_symm d) = d :=
      funext (pairDist_pairDistMatrix d)
    rwa [heq]
  have hadmU : IsAdmissibleWireCost U dU :=
    isAdmissibleWireCost_pullback φ (pairDistMatrix_symm d) (pairDistMatrix_diag d) hmat_adm
  have hdU_eq : ∀ s : Sym2 U, sym2Dist dU s = sym2Dist d (Sym2.map φ s) := by
    intro s
    induction s using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, sym2Dist_mk, sym2Dist_mk]
      by_cases hxy : x = y
      · subst hxy; simp [pairDistMatrix_diag]
      · rw [pairDistMatrix, dif_neg hxy]
        dsimp only [dU]
        rw [pairDist_mkWirePair]
  have hpriceU : ∀ e : G.E, sym2Dist dU (G.ends e) ≤ G.price e := fun e => by
    rw [hdU_eq]; exact hprice e
  have h := homogeneous_form_eq3 dU hadmU G hpriceU D I M hM
  have hlhs : (∑ p : WirePair U, sym2Dist d (Sym2.map φ p.1) * (D p : ℝ)) =
      ∑ p : WirePair U, dU p * (D p : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hdU_eq p.1, sym2Dist_wirePair]
  rwa [hlhs]

/-! ### `geometry.md §2`: Operator Clipping and Midpoint Convexity `(4)` -/

section MidpointConvexity

/-- Sum of `d q * pushCap φ w q` over `WirePair V` equals the pulled-back sum over `WirePair U`. -/
theorem sum_sym2Dist_pushCap {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (d : WirePair V → ℝ) (φ : U → V) (w : WirePair U → ℕ) :
    (∑ q : WirePair V, d q * (pushCap φ w q : ℝ)) =
      ∑ p : WirePair U, sym2Dist d (Sym2.map φ p.1) * (w p : ℝ) := by
  classical
  have hL : (∑ q : WirePair V, d q * (pushCap φ w q : ℝ)) =
      ∑ q : WirePair V, ∑ p : WirePair U,
        if Sym2.map φ p.1 = q.1 then d q * (w p : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [pushCap]
    rw [Nat.cast_sum, Finset.mul_sum]
    have hsub : (∑ i : {p : WirePair U // Sym2.map φ p.1 = q.1}, d q * (w i.1 : ℝ)) =
        ∑ p ∈ Finset.univ.filter (fun p : WirePair U => Sym2.map φ p.1 = q.1),
          d q * (w p : ℝ) := by
      let eSub : {p : WirePair U // Sym2.map φ p.1 = q.1} ≃
          {p : WirePair U // p ∈ Finset.univ.filter (fun p : WirePair U =>
            Sym2.map φ p.1 = q.1)} :=
        Equiv.subtypeEquiv (Equiv.refl _) (by simp)
      exact (Fintype.sum_equiv eSub _ _ fun _ => rfl).trans
        (Finset.sum_coe_sort (Finset.univ.filter (fun p : WirePair U =>
          Sym2.map φ p.1 = q.1)) (fun p => d q * (w p : ℝ)))
    rw [hsub, Finset.sum_filter]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases p with ⟨s, hs⟩
  by_cases hdiag : (Sym2.map φ s).IsDiag
  · have hzero : ∀ q : WirePair V, ¬ (Sym2.map φ s = q.1) := fun q hq => q.2 (hq ▸ hdiag)
    simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
    induction s using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
      change (0 : ℝ) = sym2Dist d (Sym2.map φ s(u, v)) * (w ⟨s(u, v), hs⟩ : ℝ)
      rw [Sym2.map_mk, hdiag, sym2Dist_diag, zero_mul]
  · let q0 : WirePair V := ⟨Sym2.map φ s, hdiag⟩
    rw [Finset.sum_eq_single q0]
    · rw [if_pos rfl, ← sym2Dist_wirePair d q0]
    · intro q _ hq
      rw [if_neg]
      intro heq
      exact hq (Subtype.ext heq.symm)
    · intro hmem
      exact absurd (Finset.mem_univ q0) hmem

/-- Pushforward form of `(3)` directly from `HomogeneousAdmissible V d` along any map `φ : U → V`,
with `∑ q : WirePair V, d q` as the log-term coefficient. -/
theorem homogeneous_form_eq3_push_of_homogeneous {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (d : WirePair V → ℝ) (hadm : HomogeneousAdmissible V d) (φ : U → V)
    (G : SupplyGraph U) (hprice : ∀ e : G.E, sym2Dist d (Sym2.map φ (G.ends e)) ≤ G.price e)
    (D : WirePair U → ℕ) (I : WireImpl G D) (M : ℝ)
    (hM : ∀ j : Fin I.k, (∑ e : G.E, G.price e * ((I.terms j).sup e : ℝ)) ≤ M) :
    (∑ p : WirePair U, sym2Dist d (Sym2.map φ p.1) * (D p : ℝ)) ≤
      M + (∑ q : WirePair V, d q) * Real.logb 2 (I.k : ℝ) := by
  classical
  obtain ⟨Ic, hkc, hsupc⟩ := wireImpl_pushToComplete G D I
  let Gv : SupplyGraph V := completeSupplyGraph V d hadm.1
  have hGv_price : ∀ e : Gv.E, sym2Dist d (Gv.ends e) ≤ Gv.price e := fun e => by
    let q : WirePair V := e
    change sym2Dist d q.1 ≤ d q
    rw [sym2Dist_wirePair]
  let Iv : WireImpl Gv (pushCap φ D) :=
    { k := Ic.k
      k_pos := Ic.k_pos
      terms := fun j =>
        { sup := (pushTerm φ (Ic.terms j)).sup
          localMap := (pushTerm φ (Ic.terms j)).localMap }
      correct := fun x' => by
        have hsum : (∑ j : Fin Ic.k,
            ({ sup := (pushTerm φ (Ic.terms j)).sup
               localMap := (pushTerm φ (Ic.terms j)).localMap } :
              WireTerm Gv (pushCap φ D)).eval x') =
            ∑ j : Fin Ic.k, (pushTerm φ (Ic.terms j)).eval x' := by
          refine Finset.sum_congr rfl fun j _ => rfl
        rw [hsum]
        have hpt : (∑ j : Fin Ic.k, (pushTerm φ (Ic.terms j)).eval x') =
            ∑ j : Fin Ic.k, (Ic.terms j).eval (pushDemLift φ x') := by
          refine Finset.sum_congr rfl fun j _ => pushTerm_eval φ (Ic.terms j) x'
        rw [hpt, Ic.correct (pushDemLift φ x'), pushDemLift_wireArray] }
  have hMv : ∀ j : Fin Iv.k, (∑ e : Gv.E, Gv.price e * ((Iv.terms j).sup e : ℝ)) ≤ M := by
    intro j
    let supW : WirePair U → ℕ := (Ic.terms j).sup
    have heq : (∑ e : Gv.E, Gv.price e * ((Iv.terms j).sup e : ℝ)) =
        ∑ q : WirePair V, d q * (pushCap φ supW q : ℝ) := rfl
    rw [heq, sum_sym2Dist_pushCap]
    let j0 : Fin I.k := Fin.cast hkc j
    have hsup_le : (∑ p : WirePair U, sym2Dist d (Sym2.map φ p.1) * (supW p : ℝ)) ≤
        ∑ e : G.E, G.price e * ((I.terms j0).sup e : ℝ) := by
      have hp_eq : ∀ p : WirePair U, (supW p : ℝ) =
          ∑ e : G.E, if G.ends e = p.1 then ((I.terms j0).sup e : ℝ) else 0 := by
        intro p
        change ((Ic.terms j).sup p : ℝ) = _
        rw [hsupc j p]
        push_cast
        rfl
      have h1 : (∑ p : WirePair U, sym2Dist d (Sym2.map φ p.1) * (supW p : ℝ)) =
          ∑ p : WirePair U, ∑ e : G.E,
            if G.ends e = p.1 then sym2Dist d (Sym2.map φ p.1) * ((I.terms j0).sup e : ℝ)
            else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hp_eq p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      rw [h1, Finset.sum_comm]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hdiag : (G.ends e).IsDiag
      · have hzero : ∀ p : WirePair U, ¬ (G.ends e = p.1) := fun p hp => p.2 (hp ▸ hdiag)
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
        exact mul_nonneg (G.price_nonneg e) (Nat.cast_nonneg _)
      · let p0 : WirePair U := ⟨G.ends e, hdiag⟩
        rw [Finset.sum_eq_single p0]
        · rw [if_pos rfl]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact hprice e
        · intro p _ hp
          rw [if_neg]
          intro heq
          exact hp (Subtype.ext heq.symm)
        · intro hmem
          exact absurd (Finset.mem_univ p0) hmem
    exact hsup_le.trans (hM j0)
  have h3 := hadm.2 Gv hGv_price (pushCap φ D) Iv M hMv
  have hSum_price : (∑ e : Gv.E, Gv.price e) = ∑ q : WirePair V, d q := rfl
  change (∑ q : WirePair V, d q * (pushCap φ D q : ℝ)) ≤
      M + (∑ e : Gv.E, Gv.price e) * Real.logb 2 (Iv.k : ℝ) at h3
  rw [hSum_price, show Iv.k = I.k from hkc, sum_sym2Dist_pushCap] at h3
  exact h3

theorem nat_log_two_le_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hle : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    simpa [Real.rpow_natCast] using hpow
  exact (Real.le_logb_iff_rpow_le (by norm_num) hn_pos).mpr hle

theorem real_logb_sub_one_lt_nat_log_two {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) - 1 < (Nat.log 2 n : ℝ) := by
  have hlt : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hrpow : (n : ℝ) < (2 : ℝ) ^ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hlt
  have hlog : Real.logb 2 (n : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) hn_pos).mpr hrpow
  push_cast at hlog
  linarith

/-- Fermion level selection and bit-width bounds for `Q = 2 ^ m` and `|s| ≤ m`. -/
theorem fermion_level_widths {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : |s| ≤ (m : ℝ)) :
    let Q : ℕ := 2 ^ m
    ∃ b : ℕ, 1 ≤ b ∧ b < Q ∧
      Nat.log 2 (Q.choose b) ≤ Q ∧
      ((Nat.clog 2 (Q.choose (b + 1)) : ℝ) - (Nat.log 2 (Q.choose b) : ℝ) ≤ s + 2) ∧
      ((Nat.clog 2 (Q.choose (b - 1)) : ℝ) - (Nat.log 2 (Q.choose b) : ℝ) ≤ -s + 2) := by
  intro Q
  have hQ : 2 ≤ Q := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    simpa [Q] using this
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hQ)
  obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp hs
  have ht1 : 1 / (Q : ℝ) ≤ (2 : ℝ) ^ s := by
    have hQeq : (Q : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
      simp [Q, Real.rpow_natCast]
    rw [hQeq, one_div, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_lo
  have ht2 : (2 : ℝ) ^ s ≤ (Q : ℝ) := by
    have hQeq : (Q : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
      simp [Q, Real.rpow_natCast]
    rw [hQeq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_hi
  obtain ⟨b, hb1, hbQ, hbp, hbm⟩ := Geometry.fermion_level_binomial_ratio hQ ht1 ht2
  refine ⟨b, hb1, hbQ, ?_, ?_, ?_⟩
  · have hch_le : Q.choose b ≤ 2 ^ Q := by
      calc
        Q.choose b ≤ ∑ r ∈ Finset.range (Q + 1), Q.choose r :=
          Finset.single_le_sum (fun r _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ Q := by rw [Nat.sum_range_choose]
    calc
      Nat.log 2 (Q.choose b) ≤ Nat.log 2 (2 ^ Q) := Nat.log_mono_right hch_le
      _ = Q := Nat.log_pow (by decide) Q
  · have hR0_pos : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
    have hRp_pos : 1 ≤ Q.choose (b + 1) := Nat.choose_pos (by omega)
    have hR0_r : (0 : ℝ) < (Q.choose b : ℝ) := by exact_mod_cast hR0_pos
    have hRp_r : (0 : ℝ) < (Q.choose (b + 1) : ℝ) := by exact_mod_cast hRp_pos
    have hclog := nat_clog_two_le_logb_add_one hRp_pos
    have hlog := real_logb_sub_one_lt_nat_log_two hR0_pos
    have hdiv : Real.logb 2 ((Q.choose (b + 1) : ℝ) / (Q.choose b : ℝ)) ≤ s := by
      calc
        Real.logb 2 ((Q.choose (b + 1) : ℝ) / (Q.choose b : ℝ))
            ≤ Real.logb 2 ((2 : ℝ) ^ s) :=
          Real.logb_le_logb_of_le (by norm_num) (div_pos hRp_r hR0_r) hbp
        _ = s := Real.logb_rpow (by norm_num) (by norm_num)
    rw [Real.logb_div hRp_r.ne' hR0_r.ne'] at hdiv
    linarith
  · have hR0_pos : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
    have hRm_pos : 1 ≤ Q.choose (b - 1) := Nat.choose_pos (by omega)
    have hR0_r : (0 : ℝ) < (Q.choose b : ℝ) := by exact_mod_cast hR0_pos
    have hRm_r : (0 : ℝ) < (Q.choose (b - 1) : ℝ) := by exact_mod_cast hRm_pos
    have hclog := nat_clog_two_le_logb_add_one hRm_pos
    have hlog := real_logb_sub_one_lt_nat_log_two hR0_pos
    have hdiv : Real.logb 2 ((Q.choose (b - 1) : ℝ) / (Q.choose b : ℝ)) ≤ -s := by
      calc
        Real.logb 2 ((Q.choose (b - 1) : ℝ) / (Q.choose b : ℝ))
            ≤ Real.logb 2 ((2 : ℝ) ^ (-s)) := by
          rw [Real.rpow_neg (by norm_num), ← one_div]
          exact Real.logb_le_logb_of_le (by norm_num) (div_pos hRm_r hR0_r) hbm
        _ = -s := Real.logb_rpow (by norm_num) (by norm_num)
    rw [Real.logb_div hRm_r.ne' hR0_r.ne'] at hdiv
    linarith

/-- Subsets of `Finset.range Q` of cardinality `b`. -/
def cardSub (Q b : ℕ) : Finset (Finset ℕ) :=
  (Finset.range Q).powersetCard b

theorem card_cardSub (Q b : ℕ) : (cardSub Q b).card = Nat.choose Q b := by
  simp [cardSub]

/-- Matrix element `(D_j L_i)_{β, α}` over `ZMod 2`. -/
def plusOp (i j : ℕ) (α β : Finset ℕ) : ZMod 2 :=
  if i ∉ α ∧ j ∉ β ∧ insert i α = insert j β then 1 else 0

/-- Matrix element `(L_i D_j)_{β, α}` over `ZMod 2`. -/
def minusOp (i j : ℕ) (α β : Finset ℕ) : ZMod 2 :=
  if j ∈ α ∧ i ∈ β ∧ α.erase j = β.erase i then 1 else 0

/-- Fermion CAR identity (`Geometry.fermion_car_anticommutation`) on indicator states `α, β`. -/
theorem plusOp_add_minusOp (i j : ℕ) (α β : Finset ℕ) :
    plusOp i j α β + minusOp i j α β = if i = j ∧ α = β then 1 else 0 := by
  let f : Finset ℕ → ZMod 2 := fun S => if S = α then 1 else 0
  have hcar := congrFun (Geometry.fermion_car_anticommutation.2.2 i j f) β
  have h1 : Geometry.deleteOp j (Geometry.insertOp i f) β = plusOp i j α β := by
    dsimp only [Geometry.deleteOp, Geometry.insertOp, plusOp, f]
    by_cases hj : j ∈ β
    · rw [if_pos hj, if_neg (fun h => h.2.1 hj)]
    · rw [if_neg hj]
      by_cases hij : i = j
      · subst hij
        have hmem : i ∈ insert i β := Finset.mem_insert_self i β
        rw [if_pos hmem, Finset.erase_insert hj]
        by_cases hαβ : α = β
        · subst hαβ
          rw [if_pos rfl, if_pos ⟨hj, hj, rfl⟩]
        · rw [if_neg (Ne.symm hαβ), if_neg]
          rintro ⟨hiα, _, heq⟩
          exact hαβ (by
            have := congrArg (fun S => S.erase i) heq
            simpa [Finset.erase_insert hiα, Finset.erase_insert hj] using this)
      · by_cases hiβ : i ∈ β
        · have hmem : i ∈ insert j β := Finset.mem_insert_of_mem hiβ
          rw [if_pos hmem]
          by_cases hEq : (insert j β).erase i = α
          · have hiα : i ∉ α := hEq ▸ Finset.notMem_erase i (insert j β)
            have hins : insert i α = insert j β := by rw [← hEq, Finset.insert_erase hmem]
            rw [if_pos hEq, if_pos ⟨hiα, hj, hins⟩]
          · rw [if_neg hEq, if_neg]
            rintro ⟨hiα, _, hins⟩
            apply hEq
            rw [← hins, Finset.erase_insert hiα]
        · have hnot : i ∉ insert j β := fun h => by
            rcases Finset.mem_insert.mp h with rfl | hmem
            · exact hij rfl
            · exact hiβ hmem
          rw [if_neg hnot, if_neg]
          rintro ⟨_, _, hins⟩
          have : i ∈ insert j β := hins ▸ Finset.mem_insert_self i α
          exact hnot this
  have h2 : Geometry.insertOp i (Geometry.deleteOp j f) β = minusOp i j α β := by
    dsimp only [Geometry.insertOp, Geometry.deleteOp, minusOp, f]
    by_cases hi : i ∈ β
    · rw [if_pos hi]
      by_cases hij : j = i
      · subst hij
        rw [if_neg (Finset.notMem_erase j β), Finset.insert_erase hi]
        by_cases hαβ : α = β
        · subst hαβ
          rw [if_pos rfl, if_pos ⟨hi, hi, rfl⟩]
        · rw [if_neg (Ne.symm hαβ), if_neg]
          rintro ⟨hjα, _, heq⟩
          exact hαβ (by
            have := congrArg (insert j) heq
            simpa [Finset.insert_erase hjα, Finset.insert_erase hi] using this)
      · by_cases hjβ : j ∈ β
        · have hj_er : j ∈ β.erase i := Finset.mem_erase.mpr ⟨hij, hjβ⟩
          rw [if_pos hj_er, if_neg]
          rintro ⟨hjα, _, heq⟩
          have hj_in : j ∈ α.erase j := heq ▸ hj_er
          exact Finset.notMem_erase j α hj_in
        · have hj_er : j ∉ β.erase i := fun h => hjβ (Finset.mem_of_mem_erase h)
          rw [if_neg hj_er]
          by_cases hEq : insert j (β.erase i) = α
          · have hjα : j ∈ α := hEq ▸ Finset.mem_insert_self j (β.erase i)
            have her : α.erase j = β.erase i := by
              rw [← hEq, Finset.erase_insert hj_er]
            rw [if_pos hEq, if_pos ⟨hjα, hi, her⟩]
          · rw [if_neg hEq, if_neg]
            rintro ⟨hjα, _, her⟩
            apply hEq
            rw [← her, Finset.insert_erase hjα]
    · rw [if_neg hi, if_neg (fun h => hi h.2.1)]
  rw [← h1, ← h2]
  have hcar' : (Geometry.deleteOp j (Geometry.insertOp i f) +
      Geometry.insertOp i (Geometry.deleteOp j f)) β = (if i = j then f else 0) β := hcar
  dsimp only [Pi.add_apply] at hcar'
  rw [hcar']
  by_cases hij : i = j <;> by_cases hαβ : α = β <;> simp [f, hij, hαβ, eq_comm]

theorem plusOp_unique {i j j' : ℕ} {α β : Finset ℕ}
    (h1 : plusOp i j α β = 1) (h2 : plusOp i j' α β = 1) : j = j' := by
  simp only [plusOp] at h1 h2
  split_ifs at h1 with ha1
  swap; · exact absurd h1 (by decide)
  split_ifs at h2 with ha2
  swap; · exact absurd h2 (by decide)
  rcases ha1 with ⟨_, hj, heq1⟩
  rcases ha2 with ⟨_, hj', heq2⟩
  have hmem : j ∈ insert j' β := by
    rw [← heq2, heq1]
    exact Finset.mem_insert_self j β
  exact (Finset.mem_insert.mp hmem).resolve_right hj

theorem minusOp_unique {i j j' : ℕ} {α β : Finset ℕ}
    (h1 : minusOp i j α β = 1) (h2 : minusOp i j' α β = 1) : j = j' := by
  simp only [minusOp] at h1 h2
  split_ifs at h1 with ha1
  swap; · exact absurd h1 (by decide)
  split_ifs at h2 with ha2
  swap; · exact absurd h2 (by decide)
  rcases ha1 with ⟨hj, _, heq1⟩
  rcases ha2 with ⟨hj', _, heq2⟩
  by_contra hne
  have hmem : j ∈ α.erase j' := Finset.mem_erase.mpr ⟨hne, hj⟩
  rw [heq2, ← heq1] at hmem
  exact Finset.notMem_erase j α hmem

noncomputable def plusExists (Q : ℕ) (i : Fin Q) (α β : Finset ℕ) : Bool :=
  by classical exact decide (∃ j : Fin Q, plusOp i.val j.val α β = 1)

noncomputable def plusWitness (Q : ℕ) (hQ : 0 < Q) (i : Fin Q) (α β : Finset ℕ) : Fin Q :=
  by
    classical
    exact if h : ∃ j : Fin Q, plusOp i.val j.val α β = 1 then Classical.choose h else ⟨0, hQ⟩

theorem plusWitness_eq {Q : ℕ} (hQ : 0 < Q) {i j : Fin Q} {α β : Finset ℕ}
    (h : plusOp i.val j.val α β = 1) :
    plusExists Q i α β = true ∧ plusWitness Q hQ i α β = j := by
  classical
  have hex : ∃ j' : Fin Q, plusOp i.val j'.val α β = 1 := ⟨j, h⟩
  refine ⟨decide_eq_true hex, ?_⟩
  simp only [plusWitness, dif_pos hex]
  exact Fin.ext (plusOp_unique (Classical.choose_spec hex) h)

theorem plusWitness_spec {Q : ℕ} (hQ : 0 < Q) {i : Fin Q} {α β : Finset ℕ}
    (hex : plusExists Q i α β = true) :
    plusOp i.val (plusWitness Q hQ i α β).val α β = 1 := by
  classical
  have hex' : ∃ j' : Fin Q, plusOp i.val j'.val α β = 1 := of_decide_eq_true hex
  simp only [plusWitness, dif_pos hex']
  exact Classical.choose_spec hex'

noncomputable def minusExists (Q : ℕ) (i : Fin Q) (α β : Finset ℕ) : Bool :=
  by classical exact decide (∃ j : Fin Q, minusOp i.val j.val α β = 1)

noncomputable def minusWitness (Q : ℕ) (hQ : 0 < Q) (i : Fin Q) (α β : Finset ℕ) : Fin Q :=
  by
    classical
    exact if h : ∃ j : Fin Q, minusOp i.val j.val α β = 1 then Classical.choose h else ⟨0, hQ⟩

theorem minusWitness_eq {Q : ℕ} (hQ : 0 < Q) {i j : Fin Q} {α β : Finset ℕ}
    (h : minusOp i.val j.val α β = 1) :
    minusExists Q i α β = true ∧ minusWitness Q hQ i α β = j := by
  classical
  have hex : ∃ j' : Fin Q, minusOp i.val j'.val α β = 1 := ⟨j, h⟩
  refine ⟨decide_eq_true hex, ?_⟩
  simp only [minusWitness, dif_pos hex]
  exact Fin.ext (minusOp_unique (Classical.choose_spec hex) h)

theorem minusWitness_spec {Q : ℕ} (hQ : 0 < Q) {i : Fin Q} {α β : Finset ℕ}
    (hex : minusExists Q i α β = true) :
    minusOp i.val (minusWitness Q hQ i α β).val α β = 1 := by
  classical
  have hex' : ∃ j' : Fin Q, minusOp i.val j'.val α β = 1 := of_decide_eq_true hex
  simp only [minusWitness, dif_pos hex']
  exact Classical.choose_spec hex'

/-- Nonempty finite bundle of `WireTerm`s on `G` with demand `D`. -/
structure TermsBundle {V : Type} [Fintype V] (G : SupplyGraph V) (D : WirePair V → ℕ) where
  k : ℕ
  k_pos : 0 < k
  terms : Fin k → WireTerm G D

def TermsBundle.eval {V : Type} [Fintype V] {G : SupplyGraph V} {D : WirePair V → ℕ}
    (B : TermsBundle G D) (x : DemAssign V D) : ZMod 2 :=
  ∑ j : Fin B.k, (B.terms j).eval x

def TermsBundle.add {V : Type} [Fintype V] {G : SupplyGraph V} {D : WirePair V → ℕ}
    (B₁ B₂ : TermsBundle G D) : TermsBundle G D where
  k := B₁.k + B₂.k
  k_pos := Nat.add_pos_left B₁.k_pos B₂.k
  terms := Fin.append B₁.terms B₂.terms

theorem TermsBundle.add_eval {V : Type} [Fintype V] {G : SupplyGraph V} {D : WirePair V → ℕ}
    (B₁ B₂ : TermsBundle G D) (x : DemAssign V D) :
    (B₁.add B₂).eval x = B₁.eval x + B₂.eval x := by
  rw [TermsBundle.eval, TermsBundle.add, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    change (Fin.append B₁.terms B₂.terms (Fin.castAdd B₂.k j)).eval x = (B₁.terms j).eval x
    rw [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    change (Fin.append B₁.terms B₂.terms (Fin.natAdd B₁.k j)).eval x = (B₂.terms j).eval x
    rw [Fin.append_right]

/-- Six-site configuration `{A₀, A₁, U, B₀, B₁, V}` as `Fin 6`. -/
def siteA (a : Fin 2) : Fin 6 := if a = 0 then 0 else 1
def siteB (b : Fin 2) : Fin 6 := if b = 0 then 3 else 4
def siteU : Fin 6 := 2
def siteV : Fin 6 := 5

theorem siteA_ne_siteB (a b : Fin 2) : siteA a ≠ siteB b := by
  fin_cases a <;> fin_cases b <;> decide

theorem siteA_ne_siteU (a : Fin 2) : siteA a ≠ siteU := by
  fin_cases a <;> decide

theorem siteA_ne_siteV (a : Fin 2) : siteA a ≠ siteV := by
  fin_cases a <;> decide

theorem siteB_ne_siteU (b : Fin 2) : siteB b ≠ siteU := by
  fin_cases b <;> decide

theorem siteB_ne_siteV (b : Fin 2) : siteB b ≠ siteV := by
  fin_cases b <;> decide

theorem siteU_ne_siteV : siteU ≠ siteV := by decide

theorem siteA_inj : Function.Injective siteA := by
  intro a₁ a₂ h
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all [siteA]

theorem siteB_inj : Function.Injective siteB := by
  intro b₁ b₂ h
  fin_cases b₁ <;> fin_cases b₂ <;> simp_all [siteB]

def pairAA : WirePair (Fin 6) := mkWirePair (by decide : siteA 0 ≠ siteA 1)
def pairBB : WirePair (Fin 6) := mkWirePair (by decide : siteB 0 ≠ siteB 1)
def pairAU (a : Fin 2) : WirePair (Fin 6) := mkWirePair (siteA_ne_siteU a)
def pairBV (b : Fin 2) : WirePair (Fin 6) := mkWirePair (siteB_ne_siteV b)
def pairUV : WirePair (Fin 6) := mkWirePair siteU_ne_siteV
def pairAB (a b : Fin 2) : WirePair (Fin 6) := mkWirePair (siteA_ne_siteB a b)
def pairAV (a : Fin 2) : WirePair (Fin 6) := mkWirePair (siteA_ne_siteV a)

def D_leaf (m Q : ℕ) (a b : Fin 2) (r : ℕ) : WirePair (Fin 6) → ℕ :=
  fun p => if p = pairAB a b then m else if p = pairAA then Q * r else 0

def D_mid (m Q : ℕ) (a : Fin 2) (r : ℕ) : WirePair (Fin 6) → ℕ :=
  fun p => if p = pairAV a then m else if p = pairAA then Q * r else if p = pairBB then Q else 0

def D_top (m Q : ℕ) (r : ℕ) : WirePair (Fin 6) → ℕ :=
  fun p =>
    if p = pairUV then m else if p = pairAA then Q * (r + 1) else if p = pairBB then Q else 0

/-- Fermion level encoding for `Q = 2 ^ m` bits (`geometry.md §2`). -/
structure LevelEnc (m : ℕ) where
  b : ℕ
  hb1 : 1 ≤ b
  hbQ : b < 2 ^ m
  W0 : ℕ
  Wp : ℕ
  Wm : ℕ
  hW0_le : W0 ≤ 2 ^ m
  hW0_pow : 2 ^ W0 ≤ (2 ^ m).choose b
  hWp_ge : (2 ^ m).choose (b + 1) ≤ 2 ^ Wp
  hWm_ge : (2 ^ m).choose (b - 1) ≤ 2 ^ Wm
  enc0 : Fin (2 ^ W0) → {S : Finset ℕ // S ∈ cardSub (2 ^ m) b}
  enc0_inj : Function.Injective enc0
  encP : {S : Finset ℕ // S ∈ cardSub (2 ^ m) (b + 1)} → Fin (2 ^ Wp)
  encP_inj : Function.Injective encP
  encM : {S : Finset ℕ // S ∈ cardSub (2 ^ m) (b - 1)} → Fin (2 ^ Wm)
  encM_inj : Function.Injective encM

noncomputable def mkLevelEnc {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : |s| ≤ (m : ℝ)) :
    {L : LevelEnc m //
      ((L.Wp : ℝ) - (L.W0 : ℝ) ≤ s + 2) ∧
      ((L.Wm : ℝ) - (L.W0 : ℝ) ≤ -s + 2)} := by
  classical
  have h := fermion_level_widths hm hs
  let b : ℕ := h.choose
  have hb_spec := h.choose_spec
  have hb1 : 1 ≤ b := hb_spec.1
  have hbQ : b < 2 ^ m := hb_spec.2.1
  have hW0_le : Nat.log 2 ((2 ^ m).choose b) ≤ 2 ^ m := hb_spec.2.2.1
  have hp_bd := hb_spec.2.2.2.1
  have hm_bd := hb_spec.2.2.2.2
  let W0 := Nat.log 2 ((2 ^ m).choose b)
  let Wp := Nat.clog 2 ((2 ^ m).choose (b + 1))
  let Wm := Nat.clog 2 ((2 ^ m).choose (b - 1))
  have hR0_pos : 0 < (2 ^ m).choose b := Nat.choose_pos (by omega)
  have hW0_pow : 2 ^ W0 ≤ (2 ^ m).choose b := Nat.pow_log_le_self 2 hR0_pos.ne'
  have hWp_ge : (2 ^ m).choose (b + 1) ≤ 2 ^ Wp := Nat.le_pow_clog (by decide) _
  have hWm_ge : (2 ^ m).choose (b - 1) ≤ 2 ^ Wm := Nat.le_pow_clog (by decide) _
  let e0 : {S : Finset ℕ // S ∈ cardSub (2 ^ m) b} ≃ Fin ((2 ^ m).choose b) :=
    Fintype.equivFinOfCardEq (by simp [card_cardSub])
  let eP : {S : Finset ℕ // S ∈ cardSub (2 ^ m) (b + 1)} ≃ Fin ((2 ^ m).choose (b + 1)) :=
    Fintype.equivFinOfCardEq (by simp [card_cardSub])
  let eM : {S : Finset ℕ // S ∈ cardSub (2 ^ m) (b - 1)} ≃ Fin ((2 ^ m).choose (b - 1)) :=
    Fintype.equivFinOfCardEq (by simp [card_cardSub])
  let enc0 : Fin (2 ^ W0) → {S : Finset ℕ // S ∈ cardSub (2 ^ m) b} :=
    fun x => e0.symm (Fin.castLE hW0_pow x)
  have enc0_inj : Function.Injective enc0 := fun x y hxy => by
    have h1 := e0.symm.injective hxy
    exact Fin.castLE_injective hW0_pow h1
  let encP : {S : Finset ℕ // S ∈ cardSub (2 ^ m) (b + 1)} → Fin (2 ^ Wp) :=
    fun S => Fin.castLE hWp_ge (eP S)
  have encP_inj : Function.Injective encP := fun S₁ S₂ hS =>
    eP.injective (Fin.castLE_injective hWp_ge hS)
  let encM : {S : Finset ℕ // S ∈ cardSub (2 ^ m) (b - 1)} → Fin (2 ^ Wm) :=
    fun S => Fin.castLE hWm_ge (eM S)
  have encM_inj : Function.Injective encM := fun S₁ S₂ hS =>
    eM.injective (Fin.castLE_injective hWm_ge hS)
  exact ⟨⟨b, hb1, hbQ, W0, Wp, Wm, hW0_le, hW0_pow, hWp_ge, hWm_ge,
    enc0, enc0_inj, encP, encP_inj, encM, encM_inj⟩, hp_bd, hm_bd⟩

def splitQBits {m : ℕ} (L : LevelEnc m) :
    Fin (2 ^ (2 ^ m)) ≃ Fin (2 ^ L.W0) × Fin (2 ^ (2 ^ m - L.W0)) :=
  (finCongr (by rw [add_tsub_cancel_of_le L.hW0_le])).trans
    (finPowAddEquiv L.W0 (2 ^ m - L.W0))

noncomputable def plusGammaExists {m : ℕ} (L : LevelEnc m) (g : Fin (2 ^ L.Wp))
    (β : Fin (2 ^ L.W0)) : Bool := by
  classical
  exact decide (∃ j : Fin (2 ^ m),
    ∃ h : j.val ∉ (L.enc0 β).1 ∧ insert j.val (L.enc0 β).1 ∈ cardSub (2 ^ m) (L.b + 1),
      L.encP ⟨insert j.val (L.enc0 β).1, h.2⟩ = g)

noncomputable def plusGammaWitness {m : ℕ} (L : LevelEnc m) (g : Fin (2 ^ L.Wp))
    (β : Fin (2 ^ L.W0)) : Fin (2 ^ m) := by
  classical
  exact if h : ∃ j : Fin (2 ^ m),
      ∃ hmem : j.val ∉ (L.enc0 β).1 ∧ insert j.val (L.enc0 β).1 ∈ cardSub (2 ^ m) (L.b + 1),
        L.encP ⟨insert j.val (L.enc0 β).1, hmem.2⟩ = g
    then Classical.choose h else ⟨0, pow_pos (by decide) m⟩

theorem insert_cardSub_of_notMem {Q b i : ℕ} (hi : i < Q) {α : Finset ℕ}
    (hα : α ∈ cardSub Q b) (hnot : i ∉ α) :
    insert i α ∈ cardSub Q (b + 1) := by
  simp only [cardSub, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_range] at hα ⊢
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hxα
    · exact hi
    · exact hα.1 hxα
  · rw [Finset.card_insert_of_notMem hnot, hα.2]

theorem erase_cardSub_of_mem {Q b i : ℕ} {α : Finset ℕ}
    (hα : α ∈ cardSub Q b) (hmem : i ∈ α) :
    α.erase i ∈ cardSub Q (b - 1) := by
  simp only [cardSub, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_range] at hα ⊢
  refine ⟨fun x hx => hα.1 (Finset.mem_of_mem_erase hx), ?_⟩
  rw [Finset.card_erase_of_mem hmem, hα.2]

theorem plusGammaWitness_eq {m : ℕ} (L : LevelEnc m) {g : Fin (2 ^ L.Wp)}
    {β : Fin (2 ^ L.W0)} {j : Fin (2 ^ m)} (hj : j.val ∉ (L.enc0 β).1)
    (hmem : insert j.val (L.enc0 β).1 ∈ cardSub (2 ^ m) (L.b + 1))
    (hg : L.encP ⟨insert j.val (L.enc0 β).1, hmem⟩ = g) :
    plusGammaExists L g β = true ∧ plusGammaWitness L g β = j := by
  classical
  have hex : ∃ j' : Fin (2 ^ m),
      ∃ hm' : j'.val ∉ (L.enc0 β).1 ∧ insert j'.val (L.enc0 β).1 ∈ cardSub (2 ^ m) (L.b + 1),
        L.encP ⟨insert j'.val (L.enc0 β).1, hm'.2⟩ = g := ⟨j, ⟨hj, hmem⟩, hg⟩
  refine ⟨decide_eq_true hex, ?_⟩
  simp only [plusGammaWitness, dif_pos hex]
  rcases Classical.choose_spec hex with ⟨⟨hj', hm'⟩, hg'⟩
  have hsub := congrArg Subtype.val (L.encP_inj (hg'.trans hg.symm))
  dsimp only at hsub
  have hmemj : (Classical.choose hex).val ∈ insert j.val (L.enc0 β).1 := by
    rw [← hsub]
    exact Finset.mem_insert_self _ _
  exact Fin.ext ((Finset.mem_insert.mp hmemj).resolve_right hj')

theorem plusGammaWitness_spec {m : ℕ} (L : LevelEnc m) {g : Fin (2 ^ L.Wp)}
    {β : Fin (2 ^ L.W0)} (hex : plusGammaExists L g β = true) :
    ∃ hm : (plusGammaWitness L g β).val ∉ (L.enc0 β).1 ∧
        insert (plusGammaWitness L g β).val (L.enc0 β).1 ∈ cardSub (2 ^ m) (L.b + 1),
      L.encP ⟨insert (plusGammaWitness L g β).val (L.enc0 β).1, hm.2⟩ = g := by
  classical
  have hex' := of_decide_eq_true hex
  simp only [plusGammaWitness, dif_pos hex']
  exact Classical.choose_spec hex'

noncomputable def minusGammaExists {m : ℕ} (L : LevelEnc m) (g : Fin (2 ^ L.Wm))
    (β : Fin (2 ^ L.W0)) : Bool := by
  classical
  exact decide (∃ j : Fin (2 ^ m),
    ∃ h : j.val ∈ (L.enc0 β).1 ∧ (L.enc0 β).1.erase j.val ∈ cardSub (2 ^ m) (L.b - 1),
      L.encM ⟨(L.enc0 β).1.erase j.val, h.2⟩ = g)

noncomputable def minusGammaWitness {m : ℕ} (L : LevelEnc m) (g : Fin (2 ^ L.Wm))
    (β : Fin (2 ^ L.W0)) : Fin (2 ^ m) := by
  classical
  exact if h : ∃ j : Fin (2 ^ m),
      ∃ hmem : j.val ∈ (L.enc0 β).1 ∧ (L.enc0 β).1.erase j.val ∈ cardSub (2 ^ m) (L.b - 1),
        L.encM ⟨(L.enc0 β).1.erase j.val, hmem.2⟩ = g
    then Classical.choose h else ⟨0, pow_pos (by decide) m⟩

theorem minusGammaWitness_eq {m : ℕ} (L : LevelEnc m) {g : Fin (2 ^ L.Wm)}
    {β : Fin (2 ^ L.W0)} {j : Fin (2 ^ m)} (hj : j.val ∈ (L.enc0 β).1)
    (hmem : (L.enc0 β).1.erase j.val ∈ cardSub (2 ^ m) (L.b - 1))
    (hg : L.encM ⟨(L.enc0 β).1.erase j.val, hmem⟩ = g) :
    minusGammaExists L g β = true ∧ minusGammaWitness L g β = j := by
  classical
  have hex : ∃ j' : Fin (2 ^ m),
      ∃ hm' : j'.val ∈ (L.enc0 β).1 ∧ (L.enc0 β).1.erase j'.val ∈ cardSub (2 ^ m) (L.b - 1),
        L.encM ⟨(L.enc0 β).1.erase j'.val, hm'.2⟩ = g := ⟨j, ⟨hj, hmem⟩, hg⟩
  refine ⟨decide_eq_true hex, ?_⟩
  simp only [minusGammaWitness, dif_pos hex]
  rcases Classical.choose_spec hex with ⟨⟨hj', hm'⟩, hg'⟩
  have hsub := congrArg Subtype.val (L.encM_inj (hg'.trans hg.symm))
  dsimp only at hsub
  by_contra hne
  have hne' : (Classical.choose hex).val ≠ j.val := fun h => hne (Fin.ext h)
  have hmem' : (Classical.choose hex).val ∈ (L.enc0 β).1.erase j.val :=
    Finset.mem_erase.mpr ⟨hne', hj'⟩
  rw [← hsub] at hmem'
  exact Finset.notMem_erase _ _ hmem'

theorem minusGammaWitness_spec {m : ℕ} (L : LevelEnc m) {g : Fin (2 ^ L.Wm)}
    {β : Fin (2 ^ L.W0)} (hex : minusGammaExists L g β = true) :
    ∃ hm : (minusGammaWitness L g β).val ∈ (L.enc0 β).1 ∧
        (L.enc0 β).1.erase (minusGammaWitness L g β).val ∈ cardSub (2 ^ m) (L.b - 1),
      L.encM ⟨(L.enc0 β).1.erase (minusGammaWitness L g β).val, hm.2⟩ = g := by
  classical
  have hex' := of_decide_eq_true hex
  simp only [minusGammaWitness, dif_pos hex']
  exact Classical.choose_spec hex'

/-- Wraps a `WireTerm G D_in` with extra edge supplies `sup1`, vertex factors `loc1`, and a
local demand map `demMap`. -/
def wrapTerm {V : Type} [Fintype V] {G : SupplyGraph V} {D_in D_out : WirePair V → ℕ}
    (T : WireTerm G D_in) (sup1 : G.E → ℕ)
    (loc1 : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      ZMod 2)
    (demMap : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      LocalDem V D_in v) : WireTerm G D_out where
  sup := fun e => sup1 e + T.sup e
  localMap := fun v xd zs =>
    let z1 : (e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e) := fun e he =>
      (finPowAddEquiv (sup1 e) (T.sup e) (zs e he)).1
    let z2 : (e : G.E) → v ∈ G.ends e → Fin (2 ^ T.sup e) := fun e he =>
      (finPowAddEquiv (sup1 e) (T.sup e) (zs e he)).2
    loc1 v xd z1 * T.localMap v (demMap v xd z1) z2

def wrapBundle {V : Type} [Fintype V] {G : SupplyGraph V} {D_in D_out : WirePair V → ℕ}
    (B : TermsBundle G D_in) (sup1 : G.E → ℕ)
    (loc1 : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      ZMod 2)
    (demMap : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      LocalDem V D_in v) : TermsBundle G D_out where
  k := B.k
  k_pos := B.k_pos
  terms := fun j => wrapTerm (B.terms j) sup1 loc1 demMap

theorem wrapTerm_eval {V : Type} [Fintype V] {G : SupplyGraph V} {D_in D_out : WirePair V → ℕ}
    (T : WireTerm G D_in) (sup1 : G.E → ℕ)
    (loc1 : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      ZMod 2)
    (demMap : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      LocalDem V D_in v)
    (x : DemAssign V D_out)
    (demGlobal : ((e : G.E) → Fin (2 ^ sup1 e)) → DemAssign V D_in)
    (hdem : ∀ z1 v p hv, demMap v (fun q hq => x q v hq) (fun e _ => z1 e) p hv =
      demGlobal z1 p v hv) :
    (wrapTerm T sup1 loc1 demMap).eval x =
      ∑ z1 : ((e : G.E) → Fin (2 ^ sup1 e)),
        (∏ v : V, loc1 v (fun p hv => x p v hv) (fun e _ => z1 e)) *
          T.eval (demGlobal z1) := by
  classical
  let eSup : ((e : G.E) → Fin (2 ^ (sup1 e + T.sup e))) ≃
      ((e : G.E) → Fin (2 ^ sup1 e)) × ((e : G.E) → Fin (2 ^ T.sup e)) :=
    (Equiv.piCongrRight (fun e => finPowAddEquiv (sup1 e) (T.sup e))).trans (piProdEquiv _ _)
  have h1 : (wrapTerm T sup1 loc1 demMap).eval x =
      ∑ p : ((e : G.E) → Fin (2 ^ sup1 e)) × ((e : G.E) → Fin (2 ^ T.sup e)),
        ∏ v : V, loc1 v (fun q hq => x q v hq) (fun e _ => p.1 e) *
          T.localMap v (demMap v (fun q hq => x q v hq) (fun e _ => p.1 e))
            (fun e _ => p.2 e) := by
    refine Fintype.sum_equiv eSup _ _ fun z => ?_
    refine Finset.prod_congr rfl fun v _ => ?_
    rfl
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z1 _ => ?_
  have hprod : ∀ z2 : ((e : G.E) → Fin (2 ^ T.sup e)),
      (∏ v : V, loc1 v (fun q hq => x q v hq) (fun e _ => z1 e) *
        T.localMap v (demMap v (fun q hq => x q v hq) (fun e _ => z1 e))
          (fun e _ => z2 e)) =
      (∏ v : V, loc1 v (fun q hq => x q v hq) (fun e _ => z1 e)) *
        (∏ v : V, T.localMap v (fun p hv => demGlobal z1 p v hv) (fun e _ => z2 e)) := by
    intro z2
    rw [Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    ext p hv
    exact Fin.ext_iff.mp (hdem z1 v p hv)
  simp_rw [hprod, ← Finset.mul_sum]
  rfl

theorem wrapBundle_eval {V : Type} [Fintype V] {G : SupplyGraph V} {D_in D_out : WirePair V → ℕ}
    (B : TermsBundle G D_in) (sup1 : G.E → ℕ)
    (loc1 : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      ZMod 2)
    (demMap : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      LocalDem V D_in v)
    (x : DemAssign V D_out)
    (demGlobal : ((e : G.E) → Fin (2 ^ sup1 e)) → DemAssign V D_in)
    (hdem : ∀ z1 v p hv, demMap v (fun q hq => x q v hq) (fun e _ => z1 e) p hv =
      demGlobal z1 p v hv) :
    (wrapBundle B sup1 loc1 demMap).eval x =
      ∑ z1 : ((e : G.E) → Fin (2 ^ sup1 e)),
        (∏ v : V, loc1 v (fun p hv => x p v hv) (fun e _ => z1 e)) *
          B.eval (demGlobal z1) := by
  simp only [TermsBundle.eval, wrapBundle]
  have hterm : ∀ j : Fin B.k,
      (wrapTerm (B.terms j) sup1 loc1 demMap).eval x =
        ∑ z1 : ((e : G.E) → Fin (2 ^ sup1 e)),
          (∏ v : V, loc1 v (fun p hv => x p v hv) (fun e _ => z1 e)) *
            (B.terms j).eval (demGlobal z1) := fun j =>
    wrapTerm_eval (B.terms j) sup1 loc1 demMap x demGlobal hdem
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z1 _ => ?_
  rw [← Finset.mul_sum]
  rfl

noncomputable def G6 {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (hd : ∀ p, 0 ≤ d p)
    (φ : Fin 6 → V) : SupplyGraph (Fin 6) :=
  completeSupplyGraph (Fin 6) (fun e => sym2Dist d (Sym2.map φ e.1))
    (fun _ => sym2Dist_nonneg d hd _)

theorem pairAA_mem_iff (v : Fin 6) : v ∈ pairAA.1 ↔ v = siteA 0 ∨ v = siteA 1 := by
  fin_cases v <;> decide

theorem pairBB_mem_iff (v : Fin 6) : v ∈ pairBB.1 ↔ v = siteB 0 ∨ v = siteB 1 := by
  fin_cases v <;> decide

theorem pairAU_mem_iff (a : Fin 2) (v : Fin 6) :
    v ∈ (pairAU a).1 ↔ v = siteA a ∨ v = siteU := by
  fin_cases a <;> fin_cases v <;> decide

theorem pairBV_mem_iff (b : Fin 2) (v : Fin 6) :
    v ∈ (pairBV b).1 ↔ v = siteB b ∨ v = siteV := by
  fin_cases b <;> fin_cases v <;> decide

theorem pairAB_mem_iff (a b : Fin 2) (v : Fin 6) :
    v ∈ (pairAB a b).1 ↔ v = siteA a ∨ v = siteB b := by
  fin_cases a <;> fin_cases b <;> fin_cases v <;> decide

theorem pairAV_mem_iff (a : Fin 2) (v : Fin 6) :
    v ∈ (pairAV a).1 ↔ v = siteA a ∨ v = siteV := by
  fin_cases a <;> fin_cases v <;> decide

theorem pairUV_mem_iff (v : Fin 6) : v ∈ pairUV.1 ↔ v = siteU ∨ v = siteV := by
  fin_cases v <;> decide

noncomputable def oneEdgeSupEquiv {V : Type} [DecidableEq V] {G : SupplyGraph V}
    (e0 : G.E) (w0 : ℕ) :
    ((e : G.E) → Fin (2 ^ (if e = e0 then w0 else 0))) ≃ Fin (2 ^ w0) where
  toFun z := Fin.cast (by simp) (z e0)
  invFun a e := if h : e = e0 then Fin.cast (by simp [h]) a else ⟨0, pow_pos (by decide) _⟩
  left_inv z := by
    funext e
    dsimp only
    by_cases h : e = e0
    · subst h; simp
    · rw [dif_neg h]
      apply Fin.ext
      have hlt : (z e).val < 2 ^ 0 :=
        lt_of_lt_of_le (z e).isLt (le_of_eq (by rw [if_neg h]))
      rw [Nat.pow_zero] at hlt
      exact (Nat.lt_one_iff.mp hlt).symm
  right_inv a := by simp

theorem oneEdgeSupEquiv_symm_self {V : Type} [DecidableEq V] {G : SupplyGraph V}
    (e0 : G.E) (w0 : ℕ) (a : Fin (2 ^ w0)) :
    Fin.cast (by simp) ((oneEdgeSupEquiv e0 w0).symm a e0) = a := by
  simp [oneEdgeSupEquiv]

noncomputable def twoEdgeSupEquiv {V : Type} [DecidableEq V] {G : SupplyGraph V}
    (e0 e1 : G.E) (hne : e0 ≠ e1) (w0 w1 : ℕ) :
    ((e : G.E) → Fin (2 ^ (if e = e0 then w0 else if e = e1 then w1 else 0))) ≃
      Fin (2 ^ w0) × Fin (2 ^ w1) where
  toFun z := (Fin.cast (by simp) (z e0), Fin.cast (by simp [hne.symm]) (z e1))
  invFun a e :=
    if h0 : e = e0 then Fin.cast (by rw [if_pos h0]) a.1
    else if h1 : e = e1 then Fin.cast (by rw [if_neg h0, if_pos h1]) a.2
    else ⟨0, pow_pos (by decide) _⟩
  left_inv z := by
    funext e
    dsimp only
    by_cases h0 : e = e0
    · subst h0; simp
    · by_cases h1 : e = e1
      · subst h1; simp [h0]
      · rw [dif_neg h0, dif_neg h1]
        apply Fin.ext
        have hlt : (z e).val < 2 ^ 0 :=
          lt_of_lt_of_le (z e).isLt (le_of_eq (by rw [if_neg h0, if_neg h1]))
        rw [Nat.pow_zero] at hlt
        exact (Nat.lt_one_iff.mp hlt).symm
  right_inv a := by
    ext
    · simp
    · dsimp only
      rw [dif_neg hne.symm, dif_pos rfl]
      simp

def mkZeroFin (n : ℕ) : Fin (2 ^ n) := ⟨0, pow_pos (by decide) n⟩

abbrev readPairDem {V : Type} [DecidableEq V] {D : WirePair V → ℕ} {v : V}
    (xd : LocalDem V D v) (p : WirePair V) (hv : v ∈ p.1) (w : ℕ) (hw : D p = w) :
    Fin (2 ^ w) :=
  Fin.cast (by rw [hw]) (xd p hv)

/-- Cost sum helper for `wrapBundle`. -/
theorem wrapBundle_price_le {V : Type} [Fintype V] {G : SupplyGraph V} {D_in D_out : WirePair V → ℕ}
    (B : TermsBundle G D_in) (sup1 : G.E → ℕ)
    (loc1 : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      ZMod 2)
    (demMap : ∀ v : V, LocalDem V D_out v → ((e : G.E) → v ∈ G.ends e → Fin (2 ^ sup1 e)) →
      LocalDem V D_in v)
    {M1 M2 : ℝ} (h1 : (∑ e : G.E, G.price e * (sup1 e : ℝ)) ≤ M1)
    (h2 : ∀ j : Fin B.k, (∑ e : G.E, G.price e * ((B.terms j).sup e : ℝ)) ≤ M2)
    (j : Fin (wrapBundle B sup1 loc1 demMap).k) :
    (∑ e : G.E, G.price e * (((wrapBundle B sup1 loc1 demMap).terms j).sup e : ℝ)) ≤ M1 + M2 := by
  have heq : (∑ e : G.E, G.price e *
        (((wrapBundle B sup1 loc1 demMap).terms j).sup e : ℝ)) =
      (∑ e : G.E, G.price e * (sup1 e : ℝ)) +
        (∑ e : G.E, G.price e * ((B.terms j).sup e : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    change G.price e * ((sup1 e + (B.terms j).sup e : ℕ) : ℝ) = _
    push_cast
    ring
  rw [heq]
  exact add_le_add h1 (h2 j)

theorem pairAA_ne_pairAB (a b : Fin 2) : pairAA ≠ pairAB a b := by
  fin_cases a <;> fin_cases b <;> intro h <;>
    have h' := congrArg Subtype.val h <;> revert h' <;> decide

theorem pairBB_ne_pairAB (a b : Fin 2) : pairBB ≠ pairAB a b := by
  fin_cases a <;> fin_cases b <;> intro h <;>
    have h' := congrArg Subtype.val h <;> revert h' <;> decide

theorem pairAA_ne_pairAV (a : Fin 2) : pairAA ≠ pairAV a := by
  fin_cases a <;> intro h <;> have h' := congrArg Subtype.val h <;> revert h' <;> decide

theorem pairBB_ne_pairAV (a : Fin 2) : pairBB ≠ pairAV a := by
  fin_cases a <;> intro h <;> have h' := congrArg Subtype.val h <;> revert h' <;> decide

theorem pairAA_ne_pairBB : pairAA ≠ pairBB := by
  intro h; have h' := congrArg Subtype.val h; revert h'; decide

theorem pairAA_ne_pairUV : pairAA ≠ pairUV := by
  intro h; have h' := congrArg Subtype.val h; revert h'; decide

theorem pairBB_ne_pairUV : pairBB ≠ pairUV := by
  intro h; have h' := congrArg Subtype.val h; revert h'; decide

theorem pairAU_ne : pairAU 0 ≠ pairAU 1 := by
  intro h; have h' := congrArg Subtype.val h; revert h'; decide

theorem pairBV_ne : pairBV 0 ≠ pairBV 1 := by
  intro h; have h' := congrArg Subtype.val h; revert h'; decide

theorem pairAB_mem_left (a b : Fin 2) : siteA a ∈ (pairAB a b).1 :=
  (pairAB_mem_iff a b (siteA a)).mpr (Or.inl rfl)

theorem pairAB_mem_right (a b : Fin 2) : siteB b ∈ (pairAB a b).1 :=
  (pairAB_mem_iff a b (siteB b)).mpr (Or.inr rfl)

theorem pairAV_mem_left (a : Fin 2) : siteA a ∈ (pairAV a).1 :=
  (pairAV_mem_iff a (siteA a)).mpr (Or.inl rfl)

theorem pairAV_mem_right (a : Fin 2) : siteV ∈ (pairAV a).1 :=
  (pairAV_mem_iff a siteV).mpr (Or.inr rfl)

theorem pairAA_mem_left : siteA 0 ∈ pairAA.1 := (pairAA_mem_iff (siteA 0)).mpr (Or.inl rfl)
theorem pairAA_mem_right : siteA 1 ∈ pairAA.1 := (pairAA_mem_iff (siteA 1)).mpr (Or.inr rfl)
theorem pairBB_mem_left : siteB 0 ∈ pairBB.1 := (pairBB_mem_iff (siteB 0)).mpr (Or.inl rfl)
theorem pairBB_mem_right : siteB 1 ∈ pairBB.1 := (pairBB_mem_iff (siteB 1)).mpr (Or.inr rfl)
theorem pairUV_mem_left : siteU ∈ pairUV.1 := (pairUV_mem_iff siteU).mpr (Or.inl rfl)
theorem pairUV_mem_right : siteV ∈ pairUV.1 := (pairUV_mem_iff siteV).mpr (Or.inr rfl)

def F_plus {m r : ℕ} (L : LevelEnc m)
    (F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2) :
    Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * (r + 1))) → Fin (2 ^ (2 ^ m * (r + 1))) →
      ZMod 2 :=
  fun i j α_vec β_vec =>
    let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec
    let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec
    let qα := splitQBits L sα.2
    let qβ := splitQBits L sβ.2
    if qα.2 = qβ.2 then
      ∑ i' : Fin (2 ^ m),
        plusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 * F i' j sα.1 sβ.1
    else 0

def F_minus {m r : ℕ} (L : LevelEnc m)
    (F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2) :
    Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * (r + 1))) → Fin (2 ^ (2 ^ m * (r + 1))) →
      ZMod 2 :=
  fun i j α_vec β_vec =>
    let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec
    let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec
    let qα := splitQBits L sα.2
    let qβ := splitQBits L sβ.2
    if qα.2 = qβ.2 then
      ∑ i' : Fin (2 ^ m),
        minusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 * F i' j sα.1 sβ.1
    else 0

theorem F_plus_add_F_minus {m r : ℕ} (L : LevelEnc m)
    (F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2)
    (i j : Fin (2 ^ m)) (α_vec β_vec : Fin (2 ^ (2 ^ m * (r + 1)))) :
    F_plus L F i j α_vec β_vec + F_minus L F i j α_vec β_vec =
      let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec
      let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec
      if sα.2 = sβ.2 then F i j sα.1 sβ.1 else 0 := by
  dsimp only [F_plus, F_minus]
  set sα := finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec
  set sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec
  set qα := splitQBits L sα.2
  set qβ := splitQBits L sβ.2
  by_cases hpad : qα.2 = qβ.2
  · rw [if_pos hpad, if_pos hpad, ← Finset.sum_add_distrib]
    have hpt : ∀ i' : Fin (2 ^ m),
        (plusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 * F i' j sα.1 sβ.1 +
          minusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 * F i' j sα.1 sβ.1) =
        (if i = i' ∧ qα.1 = qβ.1 then 1 else 0) * F i' j sα.1 sβ.1 := by
      intro i'
      rw [← add_mul, plusOp_add_minusOp]
      congr 1
      have h1 : (i.val = i'.val ∧ (L.enc0 qα.1).1 = (L.enc0 qβ.1).1) ↔ (i = i' ∧ qα.1 = qβ.1) := by
        constructor
        · rintro ⟨hi, hα⟩
          exact ⟨Fin.ext hi, L.enc0_inj (Subtype.ext hα)⟩
        · rintro ⟨rfl, hq⟩
          exact ⟨rfl, congrArg (fun x => (L.enc0 x).1) hq⟩
      by_cases h : i.val = i'.val ∧ (L.enc0 qα.1).1 = (L.enc0 qβ.1).1
      · rw [if_pos h, if_pos (h1.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (h1.mpr h'))]
    simp_rw [hpt]
    by_cases h0 : qα.1 = qβ.1
    · have hs : sα.2 = sβ.2 := (splitQBits L).injective (Prod.ext h0 hpad)
      rw [if_pos hs, Finset.sum_eq_single i]
      · simp [h0]
      · intro i' _ hi'; simp [hi'.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have hs : sα.2 ≠ sβ.2 := fun h => h0 (congrArg Prod.fst (congrArg (splitQBits L) h))
      rw [if_neg hs]
      simp [h0]
  · rw [if_neg hpad, if_neg hpad, add_zero]
    have hs : sα.2 ≠ sβ.2 := fun h => hpad (congrArg Prod.snd (congrArg (splitQBits L) h))
    rw [if_neg hs]

/-- Exact leaf-to-leaf demand mapping for `k`-step transitions `(a', b) ↦ (a, b)`. -/
def stepLeafDemMap {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m r : ℕ} (a a' b : Fin 2) (sup1 : (G6 d hd φ).E → ℕ)
    (j' : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) a b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → Fin (2 ^ m)) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) a b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) →
      LocalDem (Fin 6) (D_leaf m (2 ^ m) a' b r) v :=
  fun v xd z1 q hq =>
    if hqAB : q = pairAB a' b then
      if hvA : v = siteA a' then
        Fin.cast (by simp [D_leaf, hqAB]) (j' v xd z1)
      else
        have hvb : v = siteB b :=
          (pairAB_mem_iff a' b v).mp (hqAB ▸ hq) |>.resolve_left hvA
        have hmem_old : v ∈ (pairAB a b).1 := (pairAB_mem_iff a b v).mpr (Or.inr hvb)
        Fin.cast (by simp [D_leaf, hqAB])
          (readPairDem xd (pairAB a b) hmem_old m (by simp [D_leaf]))
    else if hqAA : q = pairAA then
      have hvAA : v ∈ pairAA.1 := hqAA ▸ hq
      let split := finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem xd pairAA hvAA (2 ^ m * (r + 1))
          (by simp [D_leaf, pairAA_ne_pairAB a b]))
      Fin.cast (by simp [D_leaf, hqAA, pairAA_ne_pairAB a' b]) split.1
    else
      mkZeroFin _

noncomputable def stepLeafDemGlobal {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (a a' b : Fin 2)
    (sup1 : (G6 d hd φ).E → ℕ)
    (j' : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) a b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → Fin (2 ^ m))
    (x : DemAssign (Fin 6) (D_leaf m (2 ^ m) a b (r + 1)))
    (z1 : (e : (G6 d hd φ).E) → Fin (2 ^ sup1 e)) :
    DemAssign (Fin 6) (D_leaf m (2 ^ m) a' b r) :=
  fun q v hv => stepLeafDemMap a a' b sup1 j' v (fun p hp => x p v hp) (fun e _ => z1 e) q hv

def BundlePriceLe {V : Type} [Fintype V] {G : SupplyGraph V} {D : WirePair V → ℕ}
    (B : TermsBundle G D) (M : ℝ) : Prop :=
  ∀ j : Fin B.k, (∑ e : G.E, G.price e * ((B.terms j).sup e : ℝ)) ≤ M

def ImplementsLeaf {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m r : ℕ} (a b : Fin 2)
    (F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a b r)) : Prop :=
  ∀ x : DemAssign (Fin 6) (D_leaf m (2 ^ m) a b r),
    B.eval x = F
      (Fin.cast (by simp [D_leaf]) (x (pairAB a b) (siteA a) (pairAB_mem_left a b)))
      (Fin.cast (by simp [D_leaf]) (x (pairAB a b) (siteB b) (pairAB_mem_right a b)))
      (Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a b])
        (x pairAA (siteA 0) pairAA_mem_left))
      (Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a b])
        (x pairAA (siteA 1) pairAA_mem_right))

noncomputable def supPairAA {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (hd : ∀ p, 0 ≤ d p)
    (φ : Fin 6 → V) (w : ℕ) : (G6 d hd φ).E → ℕ :=
  let eAA : (G6 d hd φ).E := pairAA
  fun e => if e = eAA then w else 0

theorem supPairAA_eq {V : Type} [DecidableEq V] (d : WirePair V → ℝ) (hd : ∀ p, 0 ≤ d p)
    (φ : Fin 6 → V) (w : ℕ) :
    supPairAA d hd φ w (pairAA : (G6 d hd φ).E) = w := by
  dsimp only [supPairAA]
  exact if_pos rfl

/-- Evaluates a single-edge `pairAA` wrap of `stepLeafDemMap` when `B` implements `F`. -/
theorem stepLeaf_wrap_eval {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m r w_AA : ℕ} {a a' b : Fin 2}
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a' b r)) (hB : ImplementsLeaf a' b F B)
    (loc0 : LocalDem (Fin 6) (D_leaf m (2 ^ m) a b (r + 1)) (siteA 0) → Fin (2 ^ w_AA) → ZMod 2)
    (loc1 : LocalDem (Fin 6) (D_leaf m (2 ^ m) a b (r + 1)) (siteA 1) → Fin (2 ^ w_AA) → ZMod 2)
    (j' : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) a b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supPairAA d hd φ w_AA e)) → Fin (2 ^ m))
    (x : DemAssign (Fin 6) (D_leaf m (2 ^ m) a b (r + 1))) :
    let eAA : (G6 d hd φ).E := pairAA
    let sup1 : (G6 d hd φ).E → ℕ := supPairAA d hd φ w_AA
    let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) a b (r + 1)) v →
        ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
      fun v xd z1 =>
        if hv0 : v = siteA 0 then
          loc0 (hv0 ▸ xd) (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ w_AA))
            (z1 eAA (hv0 ▸ pairAA_mem_left)))
        else if hv1 : v = siteA 1 then
          loc1 (hv1 ▸ xd) (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ w_AA))
            (z1 eAA (hv1 ▸ pairAA_mem_right)))
        else 1
    (wrapBundle B sup1 gLoc (stepLeafDemMap a a' b sup1 j')).eval x =
      ∑ z : Fin (2 ^ w_AA),
        loc0 (fun p hp => x p (siteA 0) hp) z * loc1 (fun p hp => x p (siteA 1) hp) z *
          F (let z1 := (oneEdgeSupEquiv (G := G6 d hd φ) eAA w_AA).symm z;
              j' (siteA a') (fun p hp => x p (siteA a') hp) (fun e _ => z1 e))
            (Fin.cast (by simp [D_leaf]) (x (pairAB a b) (siteB b) (pairAB_mem_right a b)))
            (finPowAddEquiv (2 ^ m * r) (2 ^ m)
              (Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a b, Nat.mul_succ])
                (x pairAA (siteA 0) pairAA_mem_left))).1
            (finPowAddEquiv (2 ^ m * r) (2 ^ m)
              (Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a b, Nat.mul_succ])
                (x pairAA (siteA 1) pairAA_mem_right))).1 := by
  intro eAA sup1 gLoc
  rw [wrapBundle_eval B sup1 gLoc (stepLeafDemMap a a' b sup1 j') x
    (stepLeafDemGlobal a a' b sup1 j' x) (fun _ _ _ _ => rfl)]
  refine Fintype.sum_equiv (oneEdgeSupEquiv (G := G6 d hd φ) eAA w_AA) _ _ fun z1 => ?_
  have hprod : (∏ v : Fin 6, gLoc v (fun p hv => x p v hv) (fun e _ => z1 e)) =
      loc0 (fun p hp => x p (siteA 0) hp) (oneEdgeSupEquiv (G := G6 d hd φ) eAA w_AA z1) *
        loc1 (fun p hp => x p (siteA 1) hp) (oneEdgeSupEquiv (G := G6 d hd φ) eAA w_AA z1) := by
    have h6 : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
    rw [h6]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    have hg0 : gLoc 0 (fun p hv => x p 0 hv) (fun e _ => z1 e) =
        loc0 (fun p hp => x p (siteA 0) hp) (oneEdgeSupEquiv (G := G6 d hd φ) eAA w_AA z1) := by
      dsimp only [gLoc]
      exact dif_pos (rfl : (0 : Fin 6) = siteA 0)
    have hg1 : gLoc 1 (fun p hv => x p 1 hv) (fun e _ => z1 e) =
        loc1 (fun p hp => x p (siteA 1) hp) (oneEdgeSupEquiv (G := G6 d hd φ) eAA w_AA z1) := by
      dsimp only [gLoc]
      exact (dif_neg (by decide : (1 : Fin 6) ≠ siteA 0)).trans
        (dif_pos (rfl : (1 : Fin 6) = siteA 1))
    have hg2 : gLoc 2 (fun p hv => x p 2 hv) (fun e _ => z1 e) = 1 :=
      (dif_neg (by decide : (2 : Fin 6) ≠ siteA 0)).trans
        (dif_neg (by decide : (2 : Fin 6) ≠ siteA 1))
    have hg3 : gLoc 3 (fun p hv => x p 3 hv) (fun e _ => z1 e) = 1 :=
      (dif_neg (by decide : (3 : Fin 6) ≠ siteA 0)).trans
        (dif_neg (by decide : (3 : Fin 6) ≠ siteA 1))
    have hg4 : gLoc 4 (fun p hv => x p 4 hv) (fun e _ => z1 e) = 1 :=
      (dif_neg (by decide : (4 : Fin 6) ≠ siteA 0)).trans
        (dif_neg (by decide : (4 : Fin 6) ≠ siteA 1))
    have hg5 : gLoc 5 (fun p hv => x p 5 hv) (fun e _ => z1 e) = 1 :=
      (dif_neg (by decide : (5 : Fin 6) ≠ siteA 0)).trans
        (dif_neg (by decide : (5 : Fin 6) ≠ siteA 1))
    rw [hg0, hg1, hg2, hg3, hg4, hg5, mul_one, mul_one, mul_one, mul_one]
  rw [hprod, hB (stepLeafDemGlobal a a' b sup1 j' x z1)]
  have hz : (oneEdgeSupEquiv (G := G6 d hd φ) eAA w_AA).symm
      (oneEdgeSupEquiv (G := G6 d hd φ) eAA w_AA z1) = z1 :=
    (oneEdgeSupEquiv (G := G6 d hd φ) eAA w_AA).left_inv z1
  rw [hz]
  have ha1 : Fin.cast (by simp [D_leaf])
      (stepLeafDemGlobal a a' b sup1 j' x z1 (pairAB a' b) (siteA a') (pairAB_mem_left a' b)) =
      j' (siteA a') (fun p hp => x p (siteA a') hp) (fun e _ => z1 e) := by
    apply Fin.ext
    dsimp only [stepLeafDemGlobal, stepLeafDemMap]
    split_ifs <;> simp_all
  have ha2 : Fin.cast (by simp [D_leaf])
      (stepLeafDemGlobal a a' b sup1 j' x z1 (pairAB a' b) (siteB b) (pairAB_mem_right a' b)) =
      (Fin.cast (by simp [D_leaf]) (x (pairAB a b) (siteB b) (pairAB_mem_right a b)) :
        Fin (2 ^ m)) := by
    have hne1 : siteB b ≠ siteA a' := (siteA_ne_siteB a' b).symm
    have hne2 : pairAB a' b ≠ pairAA := (pairAA_ne_pairAB a' b).symm
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [stepLeafDemGlobal, stepLeafDemMap]
    split_ifs <;> simp_all
  have ha3 : Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a' b])
      (stepLeafDemGlobal a a' b sup1 j' x z1 pairAA (siteA 0) pairAA_mem_left) =
      (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a b, Nat.mul_succ])
          (x pairAA (siteA 0) pairAA_mem_left))).1 := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [stepLeafDemGlobal, stepLeafDemMap]
    rw [dif_neg (pairAA_ne_pairAB a' b), dif_pos rfl]
    simp only [Fin.val_cast]
  have ha4 : Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a' b])
      (stepLeafDemGlobal a a' b sup1 j' x z1 pairAA (siteA 1) pairAA_mem_right) =
      (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a b, Nat.mul_succ])
          (x pairAA (siteA 1) pairAA_mem_right))).1 := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [stepLeafDemGlobal, stepLeafDemMap]
    rw [dif_neg (pairAA_ne_pairAB a' b), dif_pos rfl]
    simp only [Fin.val_cast]
  rw [ha1, ha2, ha3, ha4]

theorem F_plus_eq_witness {m r : ℕ} (L : LevelEnc m)
    (F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2)
    (i j : Fin (2 ^ m)) (α_vec β_vec : Fin (2 ^ (2 ^ m * (r + 1)))) :
    let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec
    let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec
    let qα := splitQBits L sα.2
    let qβ := splitQBits L sβ.2
    F_plus L F i j α_vec β_vec =
      if qα.2 = qβ.2 then
        if plusExists (2 ^ m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1 then
          F (plusWitness (2 ^ m) (pow_pos (by decide) m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1)
            j sα.1 sβ.1
        else 0
      else 0 := by
  intro sα sβ qα qβ
  dsimp only [F_plus]
  by_cases hpad : qα.2 = qβ.2
  · rw [if_pos hpad, if_pos hpad]
    by_cases hex : plusExists (2 ^ m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = true
    · rw [if_pos hex]
      let j0 := plusWitness (2 ^ m) (pow_pos (by decide) m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1
      rw [Finset.sum_eq_single j0]
      · rw [plusWitness_spec (pow_pos (by decide) m) hex, one_mul]
      · intro i' _ hi'
        have hne0 : plusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
          dsimp only [plusOp]
          split_ifs with hp
          · exfalso
            have hw := @plusWitness_eq (2 ^ m) (pow_pos (by decide) m) i i'
              (L.enc0 qα.1).1 (L.enc0 qβ.1).1 (by simp [plusOp, hp])
            exact hi' hw.2.symm
          · rfl
        rw [hne0, zero_mul]
      · intro hj0; exact absurd (Finset.mem_univ j0) hj0
    · rw [if_neg hex]
      refine Finset.sum_eq_zero fun i' _ => ?_
      have hne0 : plusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
        dsimp only [plusOp]
        split_ifs with hp
        · exfalso
          have hw := @plusWitness_eq (2 ^ m) (pow_pos (by decide) m) i i'
            (L.enc0 qα.1).1 (L.enc0 qβ.1).1 (by simp [plusOp, hp])
          exact hex hw.1
        · rfl
      rw [hne0, zero_mul]
  · rw [if_neg hpad, if_neg hpad]

theorem F_minus_eq_witness {m r : ℕ} (L : LevelEnc m)
    (F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2)
    (i j : Fin (2 ^ m)) (α_vec β_vec : Fin (2 ^ (2 ^ m * (r + 1)))) :
    let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec
    let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec
    let qα := splitQBits L sα.2
    let qβ := splitQBits L sβ.2
    F_minus L F i j α_vec β_vec =
      if qα.2 = qβ.2 then
        if minusExists (2 ^ m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1 then
          F (minusWitness (2 ^ m) (pow_pos (by decide) m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1)
            j sα.1 sβ.1
        else 0
      else 0 := by
  intro sα sβ qα qβ
  dsimp only [F_minus]
  by_cases hpad : qα.2 = qβ.2
  · rw [if_pos hpad, if_pos hpad]
    by_cases hex : minusExists (2 ^ m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = true
    · rw [if_pos hex]
      let j0 := minusWitness (2 ^ m) (pow_pos (by decide) m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1
      rw [Finset.sum_eq_single j0]
      · rw [minusWitness_spec (pow_pos (by decide) m) hex, one_mul]
      · intro i' _ hi'
        have hne0 : minusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
          dsimp only [minusOp]
          split_ifs with hp
          · exfalso
            have hw := @minusWitness_eq (2 ^ m) (pow_pos (by decide) m) i i'
              (L.enc0 qα.1).1 (L.enc0 qβ.1).1 (by simp [minusOp, hp])
            exact hi' hw.2.symm
          · rfl
        rw [hne0, zero_mul]
      · intro hj0; exact absurd (Finset.mem_univ j0) hj0
    · rw [if_neg hex]
      refine Finset.sum_eq_zero fun i' _ => ?_
      have hne0 : minusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
        dsimp only [minusOp]
        split_ifs with hp
        · exfalso
          have hw := @minusWitness_eq (2 ^ m) (pow_pos (by decide) m) i i'
            (L.enc0 qα.1).1 (L.enc0 qβ.1).1 (by simp [minusOp, hp])
          exact hex hw.1
        · rfl
      rw [hne0, zero_mul]
  · rw [if_neg hpad, if_neg hpad]

noncomputable def stepPlusSame1_loc0 {m r : ℕ} (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) (siteA 0)) (z : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_left (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 1 b]))).2
  if z = α_new then 1 else 0

noncomputable def stepPlusSame1_loc1 {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) (siteA 1)) (z : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_right (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 1 b]))).2
  let qα := splitQBits L z
  let qβ := splitQBits L β_new
  let i := readPairDem xd (pairAB 1 b) (pairAB_mem_left 1 b) m (by simp [D_leaf])
  if qα.2 = qβ.2 then
    if plusExists (2 ^ m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = true then 1 else 0
  else 0

noncomputable def stepPlusSame1_j' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supPairAA d hd φ (2 ^ m) e)) → Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv1 : v = siteA 1 then
      let eAA : (G6 d hd φ).E := pairAA
      let z := Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
        (z1 eAA (hv1 ▸ pairAA_mem_right))
      let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem (hv1 ▸ xd) pairAA pairAA_mem_right (2 ^ m * (r + 1))
          (by simp [D_leaf, pairAA_ne_pairAB 1 b]))).2
      let qα := splitQBits L z
      let qβ := splitQBits L β_new
      let i := readPairDem (hv1 ▸ xd) (pairAB 1 b) (pairAB_mem_left 1 b) m (by simp [D_leaf])
      plusWitness (2 ^ m) (pow_pos (by decide) m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1
    else mkZeroFin m

noncomputable def stepPlusSame1 {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b r)) :
    TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b (r + 1)) :=
  let eAA : (G6 d hd φ).E := pairAA
  let sup1 : (G6 d hd φ).E → ℕ := supPairAA d hd φ (2 ^ m)
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if hv0 : v = siteA 0 then
        stepPlusSame1_loc0 b (hv0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
            (z1 eAA (hv0 ▸ pairAA_mem_left)))
      else if hv1 : v = siteA 1 then
        stepPlusSame1_loc1 L b (hv1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
            (z1 eAA (hv1 ▸ pairAA_mem_right)))
      else 1
  wrapBundle B sup1 gLoc (stepLeafDemMap 1 1 b sup1 (stepPlusSame1_j' L b))

theorem stepPlusSame1_impl {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b r)) (hB : ImplementsLeaf 1 b F B) :
    ImplementsLeaf 1 b (F_plus L F) (stepPlusSame1 L b B) := by
  intro x
  refine (stepLeaf_wrap_eval B hB (stepPlusSame1_loc0 b) (stepPlusSame1_loc1 L b)
    (stepPlusSame1_j' L b) x).trans ?_
  set α_vec : Fin (2 ^ (2 ^ m * r + 2 ^ m)) :=
    Fin.cast (by simp [D_leaf, pairAA_ne_pairAB 1 b, Nat.mul_succ])
      (x pairAA (siteA 0) pairAA_mem_left)
  set α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec).2
  rw [Finset.sum_eq_single α_new]
  · have hloc0 : stepPlusSame1_loc0 b (fun p hp => x p (siteA 0) hp) α_new = 1 := by
      dsimp only [stepPlusSame1_loc0, readPairDem]
      exact if_pos rfl
    rw [hloc0, one_mul, F_plus_eq_witness]
    dsimp only [stepPlusSame1_loc1, stepPlusSame1_j']
    rw [dif_pos rfl]
    split_ifs with h1 h2
    · rw [one_mul]
      congr 1
    · rw [zero_mul]
    · rw [zero_mul]
  · intro z _ hz
    have h0 : stepPlusSame1_loc0 b (fun p hp => x p (siteA 0) hp) z = 0 := by
      dsimp only [stepPlusSame1_loc0, readPairDem]
      exact if_neg hz
    rw [h0, zero_mul, zero_mul]
  · intro hz; exact absurd (Finset.mem_univ α_new) hz

theorem stepPlusSame1_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b r)) {M : ℝ} (hB : BundlePriceLe B M) :
    BundlePriceLe (stepPlusSame1 L b B)
      ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1) + M) := by
  intro j
  refine wrapBundle_price_le B _ _ _ ?_ hB j
  let eAA : (G6 d hd φ).E := pairAA
  rw [Finset.sum_eq_single eAA]
  · change sym2Dist d (Sym2.map φ eAA.1) *
        ((supPairAA d hd φ (2 ^ m) eAA : ℕ) : ℝ) ≤ _
    rw [supPairAA_eq d hd φ (2 ^ m)]
    push_cast
    rw [mul_comm]
  · intro e _ he
    have h0 : supPairAA d hd φ (2 ^ m) e = 0 := if_neg he
    change sym2Dist d (Sym2.map φ e.1) * ((supPairAA d hd φ (2 ^ m) e : ℕ) : ℝ) = 0
    rw [h0, Nat.cast_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ eAA) hmem

noncomputable def stepPlusSame0_loc0 {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) (siteA 0)) (z : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_left (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 0 b]))).2
  let qα := splitQBits L α_new
  let qβ := splitQBits L z
  let i := readPairDem xd (pairAB 0 b) (pairAB_mem_left 0 b) m (by simp [D_leaf])
  if qα.2 = qβ.2 then
    if plusExists (2 ^ m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = true then 1 else 0
  else 0

noncomputable def stepPlusSame0_loc1 {m r : ℕ} (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) (siteA 1)) (z : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_right (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 0 b]))).2
  if z = β_new then 1 else 0

noncomputable def stepPlusSame0_j' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supPairAA d hd φ (2 ^ m) e)) → Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv0 : v = siteA 0 then
      let eAA : (G6 d hd φ).E := pairAA
      let z := Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
        (z1 eAA (hv0 ▸ pairAA_mem_left))
      let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem (hv0 ▸ xd) pairAA pairAA_mem_left (2 ^ m * (r + 1))
          (by simp [D_leaf, pairAA_ne_pairAB 0 b]))).2
      let qα := splitQBits L α_new
      let qβ := splitQBits L z
      let i := readPairDem (hv0 ▸ xd) (pairAB 0 b) (pairAB_mem_left 0 b) m (by simp [D_leaf])
      plusWitness (2 ^ m) (pow_pos (by decide) m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1
    else mkZeroFin m

noncomputable def stepPlusSame0 {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b r)) :
    TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b (r + 1)) :=
  let eAA : (G6 d hd φ).E := pairAA
  let sup1 : (G6 d hd φ).E → ℕ := supPairAA d hd φ (2 ^ m)
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if hv0 : v = siteA 0 then
        stepPlusSame0_loc0 L b (hv0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
            (z1 eAA (hv0 ▸ pairAA_mem_left)))
      else if hv1 : v = siteA 1 then
        stepPlusSame0_loc1 b (hv1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
            (z1 eAA (hv1 ▸ pairAA_mem_right)))
      else 1
  wrapBundle B sup1 gLoc (stepLeafDemMap 0 0 b sup1 (stepPlusSame0_j' L b))

theorem stepPlusSame0_impl {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b r)) (hB : ImplementsLeaf 0 b F B) :
    ImplementsLeaf 0 b (F_plus L F) (stepPlusSame0 L b B) := by
  intro x
  refine (stepLeaf_wrap_eval B hB (stepPlusSame0_loc0 L b) (stepPlusSame0_loc1 b)
    (stepPlusSame0_j' L b) x).trans ?_
  set β_vec : Fin (2 ^ (2 ^ m * r + 2 ^ m)) :=
    Fin.cast (by simp [D_leaf, pairAA_ne_pairAB 0 b, Nat.mul_succ])
      (x pairAA (siteA 1) pairAA_mem_right)
  set β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec).2
  rw [Finset.sum_eq_single β_new]
  · have hloc1 : stepPlusSame0_loc1 b (fun p hp => x p (siteA 1) hp) β_new = 1 := by
      dsimp only [stepPlusSame0_loc1, readPairDem]
      exact if_pos rfl
    rw [hloc1, mul_one, F_plus_eq_witness]
    dsimp only [stepPlusSame0_loc0, stepPlusSame0_j']
    rw [dif_pos rfl]
    split_ifs with h1 h2
    · rw [one_mul]
      congr 1
    · rw [zero_mul]
    · rw [zero_mul]
  · intro z _ hz
    have h1 : stepPlusSame0_loc1 b (fun p hp => x p (siteA 1) hp) z = 0 := by
      dsimp only [stepPlusSame0_loc1, readPairDem]
      exact if_neg hz
    rw [h1, mul_zero, zero_mul]
  · intro hz; exact absurd (Finset.mem_univ β_new) hz

theorem stepPlusSame0_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b r)) {M : ℝ} (hB : BundlePriceLe B M) :
    BundlePriceLe (stepPlusSame0 L b B)
      ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1) + M) := by
  intro j
  refine wrapBundle_price_le B _ _ _ ?_ hB j
  let eAA : (G6 d hd φ).E := pairAA
  rw [Finset.sum_eq_single eAA]
  · change sym2Dist d (Sym2.map φ eAA.1) *
        ((supPairAA d hd φ (2 ^ m) eAA : ℕ) : ℝ) ≤ _
    rw [supPairAA_eq d hd φ (2 ^ m)]
    push_cast
    rw [mul_comm]
  · intro e _ he
    have h0 : supPairAA d hd φ (2 ^ m) e = 0 := if_neg he
    change sym2Dist d (Sym2.map φ e.1) * ((supPairAA d hd φ (2 ^ m) e : ℕ) : ℝ) = 0
    rw [h0, Nat.cast_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ eAA) hmem

noncomputable def stepPlusCross_loc0 {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) (siteA 0))
    (z : Fin (2 ^ (L.Wp + (2 ^ m - L.W0)))) : ZMod 2 :=
  let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_left (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 0 b]))).2
  let qα := splitQBits L α_new
  let i := readPairDem xd (pairAB 0 b) (pairAB_mem_left 0 b) m (by simp [D_leaf])
  let zp := finPowAddEquiv L.Wp (2 ^ m - L.W0) z
  if hi : i.val ∉ (L.enc0 qα.1).1 then
    if zp.2 = qα.2 then
      if zp.1 = L.encP ⟨insert i.val (L.enc0 qα.1).1,
          insert_cardSub_of_notMem i.isLt (L.enc0 qα.1).2 hi⟩ then 1 else 0
    else 0
  else 0

noncomputable def stepPlusCross_loc1 {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) (siteA 1))
    (z : Fin (2 ^ (L.Wp + (2 ^ m - L.W0)))) : ZMod 2 :=
  let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_right (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 0 b]))).2
  let qβ := splitQBits L β_new
  let zp := finPowAddEquiv L.Wp (2 ^ m - L.W0) z
  if zp.2 = qβ.2 then
    if plusGammaExists L zp.1 qβ.1 = true then 1 else 0
  else 0

noncomputable def stepPlusCross_j' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supPairAA d hd φ (L.Wp + (2 ^ m - L.W0)) e)) → Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv1 : v = siteA 1 then
      let eAA : (G6 d hd φ).E := pairAA
      let z := Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (L.Wp + (2 ^ m - L.W0))))
        (z1 eAA (hv1 ▸ pairAA_mem_right))
      let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem (hv1 ▸ xd) pairAA pairAA_mem_right (2 ^ m * (r + 1))
          (by simp [D_leaf, pairAA_ne_pairAB 0 b]))).2
      let qβ := splitQBits L β_new
      let zp := finPowAddEquiv L.Wp (2 ^ m - L.W0) z
      plusGammaWitness L zp.1 qβ.1
    else mkZeroFin m

noncomputable def stepPlusCross {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b r)) :
    TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b (r + 1)) :=
  let eAA : (G6 d hd φ).E := pairAA
  let wAA := L.Wp + (2 ^ m - L.W0)
  let sup1 : (G6 d hd φ).E → ℕ := supPairAA d hd φ wAA
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if hv0 : v = siteA 0 then
        stepPlusCross_loc0 L b (hv0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ wAA))
            (z1 eAA (hv0 ▸ pairAA_mem_left)))
      else if hv1 : v = siteA 1 then
        stepPlusCross_loc1 L b (hv1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ wAA))
            (z1 eAA (hv1 ▸ pairAA_mem_right)))
      else 1
  wrapBundle B sup1 gLoc (stepLeafDemMap 0 1 b sup1 (stepPlusCross_j' L b))

theorem stepPlusCross_impl {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b r)) (hB : ImplementsLeaf 1 b F B) :
    ImplementsLeaf 0 b (F_plus L F) (stepPlusCross L b B) := by
  intro x
  refine (stepLeaf_wrap_eval B hB (stepPlusCross_loc0 L b) (stepPlusCross_loc1 L b)
    (stepPlusCross_j' L b) x).trans ?_
  set α_vec : Fin (2 ^ (2 ^ m * r + 2 ^ m)) :=
    Fin.cast (by simp [D_leaf, pairAA_ne_pairAB 0 b, Nat.mul_succ])
      (x pairAA (siteA 0) pairAA_mem_left)
  set α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec).2
  set qα := splitQBits L α_new
  set β_vec : Fin (2 ^ (2 ^ m * r + 2 ^ m)) :=
    Fin.cast (by simp [D_leaf, pairAA_ne_pairAB 0 b, Nat.mul_succ])
      (x pairAA (siteA 1) pairAA_mem_right)
  set β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec).2
  set qβ := splitQBits L β_new
  set i0 : Fin (2 ^ m) :=
    Fin.cast (by simp [D_leaf]) (x (pairAB 0 b) (siteA 0) (pairAB_mem_left 0 b))
  by_cases hi : i0.val ∉ (L.enc0 qα.1).1
  · let g0 := L.encP ⟨insert i0.val (L.enc0 qα.1).1,
        insert_cardSub_of_notMem i0.isLt (L.enc0 qα.1).2 hi⟩
    let z0 := (finPowAddEquiv L.Wp (2 ^ m - L.W0)).symm (g0, qα.2)
    rw [Finset.sum_eq_single z0]
    · have hloc0 : stepPlusCross_loc0 L b (fun p hp => x p (siteA 0) hp) z0 = 1 := by
        dsimp only [stepPlusCross_loc0]
        rw [dif_pos hi]
        have hz : finPowAddEquiv L.Wp (2 ^ m - L.W0) z0 = (g0, qα.2) :=
          (finPowAddEquiv L.Wp (2 ^ m - L.W0)).apply_symm_apply _
        rw [if_pos (by simp [hz]; rfl), if_pos (by simp [hz]; rfl)]
      rw [hloc0, one_mul, F_plus_eq_witness]
      have hz : finPowAddEquiv L.Wp (2 ^ m - L.W0) z0 = (g0, qα.2) :=
        (finPowAddEquiv L.Wp (2 ^ m - L.W0)).apply_symm_apply _
      dsimp only [stepPlusCross_loc1, stepPlusCross_j']
      rw [dif_pos rfl]
      have heq' : Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (L.Wp + (2 ^ m - L.W0))))
          ((oneEdgeSupEquiv (G := G6 d hd φ) pairAA (L.Wp + (2 ^ m - L.W0))).symm z0
            pairAA) = z0 :=
        oneEdgeSupEquiv_symm_self (G := G6 d hd φ) pairAA (L.Wp + (2 ^ m - L.W0)) z0
      rw [heq']
      by_cases hpad : qα.2 = qβ.2
      · have hpad' : (finPowAddEquiv L.Wp (2 ^ m - L.W0) z0).2 = qβ.2 := by
          rw [hz]; exact hpad
        rw [if_pos hpad', if_pos hpad]
        by_cases hg : plusGammaExists L (finPowAddEquiv L.Wp (2 ^ m - L.W0) z0).1 qβ.1 = true
        · rw [if_pos hg, one_mul]
          have hg0 : plusGammaExists L g0 qβ.1 = true := by simpa [hz] using hg
          obtain ⟨⟨hjβ, _⟩, henc⟩ := plusGammaWitness_spec L hg0
          let jw := plusGammaWitness L g0 qβ.1
          have hins : insert jw.val (L.enc0 qβ.1).1 = insert i0.val (L.enc0 qα.1).1 :=
            congrArg Subtype.val (L.encP_inj henc)
          have hplus : plusOp i0.val jw.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 1 :=
            if_pos ⟨hi, hjβ, hins.symm⟩
          have hpw := @plusWitness_eq (2 ^ m) (pow_pos (by decide) m) i0 jw
            (L.enc0 qα.1).1 (L.enc0 qβ.1).1 hplus
          rw [if_pos hpw.1, hpw.2, hz]
        · rw [if_neg hg, zero_mul]
          have hex : ¬ (plusExists (2 ^ m) i0 (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = true) := by
            intro hex
            have hspec := plusWitness_spec (pow_pos (by decide) m) hex
            let jw := plusWitness (2 ^ m) (pow_pos (by decide) m) i0
              (L.enc0 qα.1).1 (L.enc0 qβ.1).1
            simp only [plusOp] at hspec
            split_ifs at hspec with hp
            swap; · exact absurd hspec (by decide)
            have hmem' : insert jw.val (L.enc0 qβ.1).1 ∈ cardSub (2 ^ m) (L.b + 1) :=
              insert_cardSub_of_notMem jw.isLt (L.enc0 qβ.1).2 hp.2.1
            have henc : L.encP ⟨insert jw.val (L.enc0 qβ.1).1, hmem'⟩ = g0 := by
              congr 1; exact Subtype.ext hp.2.2.symm
            have hge := (plusGammaWitness_eq L hp.2.1 hmem' henc).1
            rw [hz] at hg
            exact hg hge
          rw [if_neg hex]
      · have hpad' : (finPowAddEquiv L.Wp (2 ^ m - L.W0) z0).2 ≠ qβ.2 := by
          rw [hz]; exact hpad
        rw [if_neg hpad', if_neg hpad, zero_mul]
    · intro z _ hz
      have hloc0 : stepPlusCross_loc0 L b (fun p hp => x p (siteA 0) hp) z = 0 := by
        dsimp only [stepPlusCross_loc0]
        rw [dif_pos hi]
        by_cases h2 : (finPowAddEquiv L.Wp (2 ^ m - L.W0) z).2 = qα.2
        · have h1 : (finPowAddEquiv L.Wp (2 ^ m - L.W0) z).1 ≠ g0 := by
            intro heq
            apply hz
            apply (finPowAddEquiv L.Wp (2 ^ m - L.W0)).injective
            rw [(finPowAddEquiv L.Wp (2 ^ m - L.W0)).apply_symm_apply]
            exact Prod.ext heq h2
          rw [if_pos h2, if_neg h1]
        · rw [if_neg h2]
      rw [hloc0, zero_mul, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ z0) hz
  · rw [Finset.sum_eq_zero fun z _ => by
      have hloc0 : stepPlusCross_loc0 L b (fun p hp => x p (siteA 0) hp) z = 0 := by
        dsimp only [stepPlusCross_loc0]
        exact dif_neg hi
      rw [hloc0, zero_mul, zero_mul], F_plus]
    split_ifs
    · refine (Finset.sum_eq_zero fun i' _ => ?_).symm
      have h0 : plusOp i0.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
        dsimp only [plusOp]
        exact if_neg (fun h => hi h.1)
      rw [h0, zero_mul]
    · rfl

theorem stepPlusCross_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b r)) {M : ℝ} (hB : BundlePriceLe B M) :
    BundlePriceLe (stepPlusCross L b B)
      (((L.Wp + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ pairAA.1) + M) := by
  intro j
  refine wrapBundle_price_le B _ _ _ ?_ hB j
  let eAA : (G6 d hd φ).E := pairAA
  rw [Finset.sum_eq_single eAA]
  · change sym2Dist d (Sym2.map φ eAA.1) *
        ((supPairAA d hd φ (L.Wp + (2 ^ m - L.W0)) eAA : ℕ) : ℝ) ≤ _
    rw [supPairAA_eq d hd φ (L.Wp + (2 ^ m - L.W0))]
    rw [mul_comm]
  · intro e _ he
    have h0 : supPairAA d hd φ (L.Wp + (2 ^ m - L.W0)) e = 0 := if_neg he
    change sym2Dist d (Sym2.map φ e.1) *
        ((supPairAA d hd φ (L.Wp + (2 ^ m - L.W0)) e : ℕ) : ℝ) = 0
    rw [h0, Nat.cast_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ eAA) hmem

noncomputable def stepMinusSame0_loc0 {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) (siteA 0)) (z : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_left (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 0 b]))).2
  let qα := splitQBits L α_new
  let qβ := splitQBits L z
  let i := readPairDem xd (pairAB 0 b) (pairAB_mem_left 0 b) m (by simp [D_leaf])
  if qα.2 = qβ.2 then
    if minusExists (2 ^ m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = true then 1 else 0
  else 0

noncomputable def stepMinusSame0_loc1 {m r : ℕ} (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) (siteA 1)) (z : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_right (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 0 b]))).2
  if z = β_new then 1 else 0

noncomputable def stepMinusSame0_j' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supPairAA d hd φ (2 ^ m) e)) → Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv0 : v = siteA 0 then
      let eAA : (G6 d hd φ).E := pairAA
      let z := Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
        (z1 eAA (hv0 ▸ pairAA_mem_left))
      let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem (hv0 ▸ xd) pairAA pairAA_mem_left (2 ^ m * (r + 1))
          (by simp [D_leaf, pairAA_ne_pairAB 0 b]))).2
      let qα := splitQBits L α_new
      let qβ := splitQBits L z
      let i := readPairDem (hv0 ▸ xd) (pairAB 0 b) (pairAB_mem_left 0 b) m (by simp [D_leaf])
      minusWitness (2 ^ m) (pow_pos (by decide) m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1
    else mkZeroFin m

noncomputable def stepMinusSame0 {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b r)) :
    TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b (r + 1)) :=
  let eAA : (G6 d hd φ).E := pairAA
  let sup1 : (G6 d hd φ).E → ℕ := supPairAA d hd φ (2 ^ m)
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 0 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if hv0 : v = siteA 0 then
        stepMinusSame0_loc0 L b (hv0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
            (z1 eAA (hv0 ▸ pairAA_mem_left)))
      else if hv1 : v = siteA 1 then
        stepMinusSame0_loc1 b (hv1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
            (z1 eAA (hv1 ▸ pairAA_mem_right)))
      else 1
  wrapBundle B sup1 gLoc (stepLeafDemMap 0 0 b sup1 (stepMinusSame0_j' L b))

theorem stepMinusSame0_impl {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b r)) (hB : ImplementsLeaf 0 b F B) :
    ImplementsLeaf 0 b (F_minus L F) (stepMinusSame0 L b B) := by
  intro x
  refine (stepLeaf_wrap_eval B hB (stepMinusSame0_loc0 L b) (stepMinusSame0_loc1 b)
    (stepMinusSame0_j' L b) x).trans ?_
  set β_vec : Fin (2 ^ (2 ^ m * r + 2 ^ m)) :=
    Fin.cast (by simp [D_leaf, pairAA_ne_pairAB 0 b, Nat.mul_succ])
      (x pairAA (siteA 1) pairAA_mem_right)
  set β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec).2
  rw [Finset.sum_eq_single β_new]
  · have hloc1 : stepMinusSame0_loc1 b (fun p hp => x p (siteA 1) hp) β_new = 1 := by
      dsimp only [stepMinusSame0_loc1, readPairDem]
      exact if_pos rfl
    rw [hloc1, mul_one, F_minus_eq_witness]
    dsimp only [stepMinusSame0_loc0, stepMinusSame0_j']
    rw [dif_pos rfl]
    split_ifs with h1 h2
    · rw [one_mul]
      congr 1
    · rw [zero_mul]
    · rw [zero_mul]
  · intro z _ hz
    have h1 : stepMinusSame0_loc1 b (fun p hp => x p (siteA 1) hp) z = 0 := by
      dsimp only [stepMinusSame0_loc1, readPairDem]
      exact if_neg hz
    rw [h1, mul_zero, zero_mul]
  · intro hz; exact absurd (Finset.mem_univ β_new) hz

theorem stepMinusSame0_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b r)) {M : ℝ} (hB : BundlePriceLe B M) :
    BundlePriceLe (stepMinusSame0 L b B)
      ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1) + M) := by
  intro j
  refine wrapBundle_price_le B _ _ _ ?_ hB j
  let eAA : (G6 d hd φ).E := pairAA
  rw [Finset.sum_eq_single eAA]
  · change sym2Dist d (Sym2.map φ eAA.1) *
        ((supPairAA d hd φ (2 ^ m) eAA : ℕ) : ℝ) ≤ _
    rw [supPairAA_eq d hd φ (2 ^ m)]
    push_cast
    rw [mul_comm]
  · intro e _ he
    have h0 : supPairAA d hd φ (2 ^ m) e = 0 := if_neg he
    change sym2Dist d (Sym2.map φ e.1) * ((supPairAA d hd φ (2 ^ m) e : ℕ) : ℝ) = 0
    rw [h0, Nat.cast_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ eAA) hmem

noncomputable def stepMinusSame1_loc0 {m r : ℕ} (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) (siteA 0)) (z : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_left (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 1 b]))).2
  if z = α_new then 1 else 0

noncomputable def stepMinusSame1_loc1 {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) (siteA 1)) (z : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_right (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 1 b]))).2
  let qα := splitQBits L z
  let qβ := splitQBits L β_new
  let i := readPairDem xd (pairAB 1 b) (pairAB_mem_left 1 b) m (by simp [D_leaf])
  if qα.2 = qβ.2 then
    if minusExists (2 ^ m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = true then 1 else 0
  else 0

noncomputable def stepMinusSame1_j' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supPairAA d hd φ (2 ^ m) e)) → Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv1 : v = siteA 1 then
      let eAA : (G6 d hd φ).E := pairAA
      let z := Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
        (z1 eAA (hv1 ▸ pairAA_mem_right))
      let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem (hv1 ▸ xd) pairAA pairAA_mem_right (2 ^ m * (r + 1))
          (by simp [D_leaf, pairAA_ne_pairAB 1 b]))).2
      let qα := splitQBits L z
      let qβ := splitQBits L β_new
      let i := readPairDem (hv1 ▸ xd) (pairAB 1 b) (pairAB_mem_left 1 b) m (by simp [D_leaf])
      minusWitness (2 ^ m) (pow_pos (by decide) m) i (L.enc0 qα.1).1 (L.enc0 qβ.1).1
    else mkZeroFin m

noncomputable def stepMinusSame1 {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b r)) :
    TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b (r + 1)) :=
  let eAA : (G6 d hd φ).E := pairAA
  let sup1 : (G6 d hd φ).E → ℕ := supPairAA d hd φ (2 ^ m)
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if hv0 : v = siteA 0 then
        stepMinusSame1_loc0 b (hv0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
            (z1 eAA (hv0 ▸ pairAA_mem_left)))
      else if hv1 : v = siteA 1 then
        stepMinusSame1_loc1 L b (hv1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (2 ^ m)))
            (z1 eAA (hv1 ▸ pairAA_mem_right)))
      else 1
  wrapBundle B sup1 gLoc (stepLeafDemMap 1 1 b sup1 (stepMinusSame1_j' L b))

theorem stepMinusSame1_impl {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b r)) (hB : ImplementsLeaf 1 b F B) :
    ImplementsLeaf 1 b (F_minus L F) (stepMinusSame1 L b B) := by
  intro x
  refine (stepLeaf_wrap_eval B hB (stepMinusSame1_loc0 b) (stepMinusSame1_loc1 L b)
    (stepMinusSame1_j' L b) x).trans ?_
  set α_vec : Fin (2 ^ (2 ^ m * r + 2 ^ m)) :=
    Fin.cast (by simp [D_leaf, pairAA_ne_pairAB 1 b, Nat.mul_succ])
      (x pairAA (siteA 0) pairAA_mem_left)
  set α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec).2
  rw [Finset.sum_eq_single α_new]
  · have hloc0 : stepMinusSame1_loc0 b (fun p hp => x p (siteA 0) hp) α_new = 1 := by
      dsimp only [stepMinusSame1_loc0, readPairDem]
      exact if_pos rfl
    rw [hloc0, one_mul, F_minus_eq_witness]
    dsimp only [stepMinusSame1_loc1, stepMinusSame1_j']
    rw [dif_pos rfl]
    split_ifs with h1 h2
    · rw [one_mul]
      congr 1
    · rw [zero_mul]
    · rw [zero_mul]
  · intro z _ hz
    have h0 : stepMinusSame1_loc0 b (fun p hp => x p (siteA 0) hp) z = 0 := by
      dsimp only [stepMinusSame1_loc0, readPairDem]
      exact if_neg hz
    rw [h0, zero_mul, zero_mul]
  · intro hz; exact absurd (Finset.mem_univ α_new) hz

theorem stepMinusSame1_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b r)) {M : ℝ} (hB : BundlePriceLe B M) :
    BundlePriceLe (stepMinusSame1 L b B)
      ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1) + M) := by
  intro j
  refine wrapBundle_price_le B _ _ _ ?_ hB j
  let eAA : (G6 d hd φ).E := pairAA
  rw [Finset.sum_eq_single eAA]
  · change sym2Dist d (Sym2.map φ eAA.1) *
        ((supPairAA d hd φ (2 ^ m) eAA : ℕ) : ℝ) ≤ _
    rw [supPairAA_eq d hd φ (2 ^ m)]
    push_cast
    rw [mul_comm]
  · intro e _ he
    have h0 : supPairAA d hd φ (2 ^ m) e = 0 := if_neg he
    change sym2Dist d (Sym2.map φ e.1) * ((supPairAA d hd φ (2 ^ m) e : ℕ) : ℝ) = 0
    rw [h0, Nat.cast_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ eAA) hmem

noncomputable def stepMinusCross_loc0 {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) (siteA 0))
    (z : Fin (2 ^ (L.Wm + (2 ^ m - L.W0)))) : ZMod 2 :=
  let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_left (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 1 b]))).2
  let qα := splitQBits L α_new
  let zp := finPowAddEquiv L.Wm (2 ^ m - L.W0) z
  if zp.2 = qα.2 then
    if minusGammaExists L zp.1 qα.1 = true then 1 else 0
  else 0

noncomputable def stepMinusCross_loc1 {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (xd : LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) (siteA 1))
    (z : Fin (2 ^ (L.Wm + (2 ^ m - L.W0)))) : ZMod 2 :=
  let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_right (2 ^ m * (r + 1))
      (by simp [D_leaf, pairAA_ne_pairAB 1 b]))).2
  let qβ := splitQBits L β_new
  let i := readPairDem xd (pairAB 1 b) (pairAB_mem_left 1 b) m (by simp [D_leaf])
  let zp := finPowAddEquiv L.Wm (2 ^ m - L.W0) z
  if hi : i.val ∈ (L.enc0 qβ.1).1 then
    if zp.2 = qβ.2 then
      if zp.1 = L.encM ⟨(L.enc0 qβ.1).1.erase i.val,
          erase_cardSub_of_mem (L.enc0 qβ.1).2 hi⟩ then 1 else 0
    else 0
  else 0

noncomputable def stepMinusCross_j' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supPairAA d hd φ (L.Wm + (2 ^ m - L.W0)) e)) → Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv0 : v = siteA 0 then
      let eAA : (G6 d hd φ).E := pairAA
      let z := Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (L.Wm + (2 ^ m - L.W0))))
        (z1 eAA (hv0 ▸ pairAA_mem_left))
      let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem (hv0 ▸ xd) pairAA pairAA_mem_left (2 ^ m * (r + 1))
          (by simp [D_leaf, pairAA_ne_pairAB 1 b]))).2
      let qα := splitQBits L α_new
      let zp := finPowAddEquiv L.Wm (2 ^ m - L.W0) z
      minusGammaWitness L zp.1 qα.1
    else mkZeroFin m

noncomputable def stepMinusCross {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b r)) :
    TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 1 b (r + 1)) :=
  let eAA : (G6 d hd φ).E := pairAA
  let wAA := L.Wm + (2 ^ m - L.W0)
  let sup1 : (G6 d hd φ).E → ℕ := supPairAA d hd φ wAA
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_leaf m (2 ^ m) 1 b (r + 1)) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if hv0 : v = siteA 0 then
        stepMinusCross_loc0 L b (hv0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ wAA))
            (z1 eAA (hv0 ▸ pairAA_mem_left)))
      else if hv1 : v = siteA 1 then
        stepMinusCross_loc1 L b (hv1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ wAA))
            (z1 eAA (hv1 ▸ pairAA_mem_right)))
      else 1
  wrapBundle B sup1 gLoc (stepLeafDemMap 1 0 b sup1 (stepMinusCross_j' L b))

theorem stepMinusCross_impl {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b r)) (hB : ImplementsLeaf 0 b F B) :
    ImplementsLeaf 1 b (F_minus L F) (stepMinusCross L b B) := by
  intro x
  refine (stepLeaf_wrap_eval B hB (stepMinusCross_loc0 L b) (stepMinusCross_loc1 L b)
    (stepMinusCross_j' L b) x).trans ?_
  set α_vec : Fin (2 ^ (2 ^ m * r + 2 ^ m)) :=
    Fin.cast (by simp [D_leaf, pairAA_ne_pairAB 1 b, Nat.mul_succ])
      (x pairAA (siteA 0) pairAA_mem_left)
  set α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m) α_vec).2
  set qα := splitQBits L α_new
  set β_vec : Fin (2 ^ (2 ^ m * r + 2 ^ m)) :=
    Fin.cast (by simp [D_leaf, pairAA_ne_pairAB 1 b, Nat.mul_succ])
      (x pairAA (siteA 1) pairAA_mem_right)
  set β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m) β_vec).2
  set qβ := splitQBits L β_new
  set i0 : Fin (2 ^ m) :=
    Fin.cast (by simp [D_leaf]) (x (pairAB 1 b) (siteA 1) (pairAB_mem_left 1 b))
  by_cases hi : i0.val ∈ (L.enc0 qβ.1).1
  · let g0 := L.encM ⟨(L.enc0 qβ.1).1.erase i0.val,
        erase_cardSub_of_mem (L.enc0 qβ.1).2 hi⟩
    let z0 := (finPowAddEquiv L.Wm (2 ^ m - L.W0)).symm (g0, qβ.2)
    rw [Finset.sum_eq_single z0]
    · have hloc1 : stepMinusCross_loc1 L b (fun p hp => x p (siteA 1) hp) z0 = 1 := by
        dsimp only [stepMinusCross_loc1]
        rw [dif_pos hi]
        have hz : finPowAddEquiv L.Wm (2 ^ m - L.W0) z0 = (g0, qβ.2) :=
          (finPowAddEquiv L.Wm (2 ^ m - L.W0)).apply_symm_apply _
        rw [if_pos (by simp [hz]; rfl), if_pos (by simp [hz]; rfl)]
      rw [hloc1, mul_one, F_minus_eq_witness]
      have hz : finPowAddEquiv L.Wm (2 ^ m - L.W0) z0 = (g0, qβ.2) :=
        (finPowAddEquiv L.Wm (2 ^ m - L.W0)).apply_symm_apply _
      dsimp only [stepMinusCross_loc0, stepMinusCross_j']
      rw [dif_pos rfl]
      have heq' : Fin.cast (congrArg (2 ^ ·) (supPairAA_eq d hd φ (L.Wm + (2 ^ m - L.W0))))
          ((oneEdgeSupEquiv (G := G6 d hd φ) pairAA (L.Wm + (2 ^ m - L.W0))).symm z0
            pairAA) = z0 :=
        oneEdgeSupEquiv_symm_self (G := G6 d hd φ) pairAA (L.Wm + (2 ^ m - L.W0)) z0
      rw [heq']
      by_cases hpad : qα.2 = qβ.2
      · have hpad' : (finPowAddEquiv L.Wm (2 ^ m - L.W0) z0).2 = qα.2 := by
          rw [hz]; exact hpad.symm
        rw [if_pos hpad', if_pos hpad]
        by_cases hg : minusGammaExists L (finPowAddEquiv L.Wm (2 ^ m - L.W0) z0).1 qα.1 = true
        · rw [if_pos hg, one_mul]
          have hg0 : minusGammaExists L g0 qα.1 = true := by simpa [hz] using hg
          obtain ⟨⟨hjα, _⟩, henc⟩ := minusGammaWitness_spec L hg0
          let jw := minusGammaWitness L g0 qα.1
          have her : (L.enc0 qα.1).1.erase jw.val = (L.enc0 qβ.1).1.erase i0.val :=
            congrArg Subtype.val (L.encM_inj henc)
          have hminus : minusOp i0.val jw.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 1 :=
            if_pos ⟨hjα, hi, her⟩
          have hmw := @minusWitness_eq (2 ^ m) (pow_pos (by decide) m) i0 jw
            (L.enc0 qα.1).1 (L.enc0 qβ.1).1 hminus
          rw [if_pos hmw.1, hmw.2, hz]
        · rw [if_neg hg, zero_mul]
          have hex : ¬ (minusExists (2 ^ m) i0 (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = true) := by
            intro hex
            have hspec := minusWitness_spec (pow_pos (by decide) m) hex
            let jw := minusWitness (2 ^ m) (pow_pos (by decide) m) i0
              (L.enc0 qα.1).1 (L.enc0 qβ.1).1
            simp only [minusOp] at hspec
            split_ifs at hspec with hp
            swap; · exact absurd hspec (by decide)
            have hmem' : (L.enc0 qα.1).1.erase jw.val ∈ cardSub (2 ^ m) (L.b - 1) :=
              erase_cardSub_of_mem (L.enc0 qα.1).2 hp.1
            have henc : L.encM ⟨(L.enc0 qα.1).1.erase jw.val, hmem'⟩ = g0 := by
              congr 1; exact Subtype.ext hp.2.2
            have hge := (minusGammaWitness_eq L hp.1 hmem' henc).1
            rw [hz] at hg
            exact hg hge
          rw [if_neg hex]
      · have hpad' : (finPowAddEquiv L.Wm (2 ^ m - L.W0) z0).2 ≠ qα.2 := by
          rw [hz]; exact fun h => hpad h.symm
        rw [if_neg hpad', if_neg hpad, zero_mul]
    · intro z _ hz
      have hloc1 : stepMinusCross_loc1 L b (fun p hp => x p (siteA 1) hp) z = 0 := by
        dsimp only [stepMinusCross_loc1]
        rw [dif_pos hi]
        by_cases h2 : (finPowAddEquiv L.Wm (2 ^ m - L.W0) z).2 = qβ.2
        · have h1 : (finPowAddEquiv L.Wm (2 ^ m - L.W0) z).1 ≠ g0 := by
            intro heq
            apply hz
            apply (finPowAddEquiv L.Wm (2 ^ m - L.W0)).injective
            rw [(finPowAddEquiv L.Wm (2 ^ m - L.W0)).apply_symm_apply]
            exact Prod.ext heq h2
          rw [if_pos h2, if_neg h1]
        · rw [if_neg h2]
      rw [hloc1, mul_zero, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ z0) hz
  · rw [Finset.sum_eq_zero fun z _ => by
      have hloc1 : stepMinusCross_loc1 L b (fun p hp => x p (siteA 1) hp) z = 0 := by
        dsimp only [stepMinusCross_loc1]
        exact dif_neg hi
      rw [hloc1, mul_zero, zero_mul], F_minus]
    split_ifs
    · refine (Finset.sum_eq_zero fun i' _ => ?_).symm
      have h0 : minusOp i0.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
        dsimp only [minusOp]
        exact if_neg (fun h => hi h.2.1)
      rw [h0, zero_mul]
    · rfl

theorem stepMinusCross_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (b : Fin 2)
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) 0 b r)) {M : ℝ} (hB : BundlePriceLe B M) :
    BundlePriceLe (stepMinusCross L b B)
      (((L.Wm + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ pairAA.1) + M) := by
  intro j
  refine wrapBundle_price_le B _ _ _ ?_ hB j
  let eAA : (G6 d hd φ).E := pairAA
  rw [Finset.sum_eq_single eAA]
  · change sym2Dist d (Sym2.map φ eAA.1) *
        ((supPairAA d hd φ (L.Wm + (2 ^ m - L.W0)) eAA : ℕ) : ℝ) ≤ _
    rw [supPairAA_eq d hd φ (L.Wm + (2 ^ m - L.W0))]
    rw [mul_comm]
  · intro e _ he
    have h0 : supPairAA d hd φ (L.Wm + (2 ^ m - L.W0)) e = 0 := if_neg he
    change sym2Dist d (Sym2.map φ e.1) *
        ((supPairAA d hd φ (L.Wm + (2 ^ m - L.W0)) e : ℕ) : ℝ) = 0
    rw [h0, Nat.cast_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ eAA) hmem

/-- Base `r = 0` single-wire term of `F₀ i j _ _ = [i = j]` on `(A_a, B_b)`. -/
noncomputable def baseLeafTerm {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} (m : ℕ) (a b : Fin 2) :
    WireTerm (G6 d hd φ) (D_leaf m (2 ^ m) a b 0) :=
  let eAB : (G6 d hd φ).E := pairAB a b
  { sup := fun e => if e = eAB then m else 0
    localMap := fun v xd zs =>
      if hva : v = siteA a then
        if Fin.cast (by rw [if_pos rfl]) (zs eAB (hva ▸ pairAB_mem_left a b)) =
            readPairDem (hva ▸ xd) (pairAB a b) (pairAB_mem_left a b) m (by simp [D_leaf]) then
          1
        else 0
      else if hvb : v = siteB b then
        if Fin.cast (by rw [if_pos rfl]) (zs eAB (hvb ▸ pairAB_mem_right a b)) =
            readPairDem (hvb ▸ xd) (pairAB a b) (pairAB_mem_right a b) m (by simp [D_leaf]) then
          1
        else 0
      else 1 }

/-- Base `r = 0` single-wire implementation of `F₀ i j _ _ = [i = j]` on `(A_a, B_b)`. -/
noncomputable def baseLeafBundle {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} (m : ℕ) (a b : Fin 2) :
    TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a b 0) where
  k := 1
  k_pos := Nat.zero_lt_one
  terms := fun _ => baseLeafTerm m a b

theorem baseLeafBundle_impl {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} (m : ℕ) (a b : Fin 2) :
    ImplementsLeaf a b
      (fun (i j : Fin (2 ^ m)) (_ _ : Fin (2 ^ (2 ^ m * 0))) => if i = j then 1 else 0)
      (baseLeafBundle (d := d) (hd := hd) (φ := φ) m a b) := by
  intro x
  change (∑ _ : Fin 1, (baseLeafTerm (d := d) (hd := hd) (φ := φ) m a b).eval x) = _
  rw [Fin.sum_univ_one]
  let eAB : (G6 d hd φ).E := pairAB a b
  have heq : (baseLeafTerm (d := d) (hd := hd) (φ := φ) m a b).eval x =
      ∑ z : Fin (2 ^ m),
        (if z = Fin.cast (by simp [D_leaf]) (x (pairAB a b) (siteA a) (pairAB_mem_left a b))
          then (1 : ZMod 2) else 0) *
        (if z = Fin.cast (by simp [D_leaf]) (x (pairAB a b) (siteB b) (pairAB_mem_right a b))
          then (1 : ZMod 2) else 0) := by
    refine Fintype.sum_equiv (oneEdgeSupEquiv (G := G6 d hd φ) eAB m) _ _ fun z => ?_
    have h6 : (Finset.univ : Finset (Fin 6)) =
        {siteA a, siteB b, siteA (1 - a), siteB (1 - b), siteU, siteV} := by
      fin_cases a <;> fin_cases b <;> decide
    change (∏ v : Fin 6, _) = _
    rw [h6]
    have hnd1 : siteA a ∉ ({siteB b, siteA (1 - a), siteB (1 - b), siteU, siteV} :
        Finset (Fin 6)) := by fin_cases a <;> fin_cases b <;> decide
    have hnd2 : siteB b ∉ ({siteA (1 - a), siteB (1 - b), siteU, siteV} :
        Finset (Fin 6)) := by fin_cases a <;> fin_cases b <;> decide
    have hnd3 : siteA (1 - a) ∉ ({siteB (1 - b), siteU, siteV} :
        Finset (Fin 6)) := by fin_cases a <;> fin_cases b <;> decide
    have hnd4 : siteB (1 - b) ∉ ({siteU, siteV} : Finset (Fin 6)) := by
      fin_cases a <;> fin_cases b <;> decide
    have hnd5 : siteU ∉ ({siteV} : Finset (Fin 6)) := by decide
    have ha'_neA : siteA (1 - a) ≠ siteA a := by fin_cases a <;> decide
    have ha'_neB : siteA (1 - a) ≠ siteB b := by fin_cases a <;> fin_cases b <;> decide
    have hb'_neA : siteB (1 - b) ≠ siteA a := by fin_cases a <;> fin_cases b <;> decide
    have hb'_neB : siteB (1 - b) ≠ siteB b := by fin_cases b <;> decide
    have hu_neA : siteU ≠ siteA a := (siteA_ne_siteU a).symm
    have hu_neB : siteU ≠ siteB b := (siteB_ne_siteU b).symm
    have hv_neA : siteV ≠ siteA a := (siteA_ne_siteV a).symm
    have hv_neB : siteV ≠ siteB b := (siteB_ne_siteV b).symm
    rw [Finset.prod_insert hnd1, Finset.prod_insert hnd2, Finset.prod_insert hnd3,
      Finset.prod_insert hnd4, Finset.prod_insert hnd5, Finset.prod_singleton]
    dsimp only [baseLeafTerm]
    rw [dif_pos rfl, dif_neg (siteA_ne_siteB a b).symm, dif_pos rfl,
      dif_neg ha'_neA, dif_neg ha'_neB, dif_neg hb'_neA, dif_neg hb'_neB,
      dif_neg hu_neA, dif_neg hu_neB, dif_neg hv_neA, dif_neg hv_neB]
    simp only [mul_one, oneEdgeSupEquiv, readPairDem]
    rfl
  refine heq.trans ?_
  set i : Fin (2 ^ m) :=
    Fin.cast (by simp [D_leaf]) (x (pairAB a b) (siteA a) (pairAB_mem_left a b))
  set j : Fin (2 ^ m) :=
    Fin.cast (by simp [D_leaf]) (x (pairAB a b) (siteB b) (pairAB_mem_right a b))
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, one_mul, eq_comm]
  · intro z _ hz
    rw [if_neg hz, zero_mul]
  · intro hz; exact absurd (Finset.mem_univ i) hz

theorem baseLeafBundle_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} (m : ℕ) (a b : Fin 2) :
    BundlePriceLe (baseLeafBundle (d := d) (hd := hd) (φ := φ) m a b)
      ((m : ℝ) * sym2Dist d (Sym2.map φ (pairAB a b).1)) := by
  intro _
  let eAB : (G6 d hd φ).E := pairAB a b
  rw [Finset.sum_eq_single eAB]
  · change sym2Dist d (Sym2.map φ eAB.1) * ((if eAB = eAB then m else 0 : ℕ) : ℝ) ≤ _
    rw [if_pos rfl, mul_comm]
  · intro e _ he
    change sym2Dist d (Sym2.map φ e.1) * ((if e = eAB then m else 0 : ℕ) : ℝ) = 0
    rw [if_neg he, Nat.cast_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ eAB) hmem

theorem pairAU_mem_left (a : Fin 2) : siteA a ∈ (pairAU a).1 :=
  (pairAU_mem_iff a (siteA a)).mpr (Or.inl rfl)

theorem pairAU_mem_right (a : Fin 2) : siteU ∈ (pairAU a).1 :=
  (pairAU_mem_iff a siteU).mpr (Or.inr rfl)

theorem pairBV_mem_left (b : Fin 2) : siteB b ∈ (pairBV b).1 :=
  (pairBV_mem_iff b (siteB b)).mpr (Or.inl rfl)

theorem pairBV_mem_right (b : Fin 2) : siteV ∈ (pairBV b).1 :=
  (pairBV_mem_iff b siteV).mpr (Or.inr rfl)

def supTwoEdges {V : Type} [DecidableEq V] {G : SupplyGraph V}
    (e0 e1 : G.E) (w0 w1 : ℕ) : G.E → ℕ :=
  fun e => if e = e0 then w0 else if e = e1 then w1 else 0

theorem sum_supTwoEdges {V : Type} [DecidableEq V] {G : SupplyGraph V}
    [Fintype G.E] (e0 e1 : G.E) (hne : e0 ≠ e1) (w0 w1 : ℕ) :
    (∑ e : G.E, G.price e * (supTwoEdges e0 e1 w0 w1 e : ℝ)) =
      G.price e0 * (w0 : ℝ) + G.price e1 * (w1 : ℝ) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e1⟩)]
  have h0 : supTwoEdges e0 e1 w0 w1 e0 = w0 := if_pos rfl
  have h1 : supTwoEdges e0 e1 w0 w1 e1 = w1 := by
    dsimp only [supTwoEdges]
    rw [if_neg hne.symm, if_pos rfl]
  have hrest : (∑ e ∈ (Finset.univ.erase e0).erase e1,
      G.price e * (supTwoEdges e0 e1 w0 w1 e : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have he1 : e ≠ e1 := (Finset.mem_erase.mp he).1
    have he0 : e ≠ e0 := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
    have hs : supTwoEdges e0 e1 w0 w1 e = 0 := by
      dsimp only [supTwoEdges]
      rw [if_neg he0, if_neg he1]
    rw [hs, Nat.cast_zero, mul_zero]
  rw [h0, h1, hrest, add_zero]

theorem supTwoEdges_left {V : Type} [DecidableEq V] {G : SupplyGraph V}
    (e0 e1 : G.E) (w0 w1 : ℕ) : supTwoEdges e0 e1 w0 w1 e0 = w0 := by
  dsimp only [supTwoEdges]
  exact if_pos rfl

theorem supTwoEdges_right {V : Type} [DecidableEq V] {G : SupplyGraph V}
    (e0 e1 : G.E) (hne : e0 ≠ e1) (w0 w1 : ℕ) : supTwoEdges e0 e1 w0 w1 e1 = w1 := by
  dsimp only [supTwoEdges]
  rw [if_neg hne.symm, if_pos rfl]

theorem twoEdgeSupEquiv_symm_left {V : Type} [DecidableEq V] {G : SupplyGraph V}
    (e0 e1 : G.E) (hne : e0 ≠ e1) (w0 w1 : ℕ) (a : Fin (2 ^ w0) × Fin (2 ^ w1)) :
    Fin.cast (by simp)
      ((twoEdgeSupEquiv e0 e1 hne w0 w1).symm a e0) = a.1 := by
  simp [twoEdgeSupEquiv]

theorem twoEdgeSupEquiv_symm_right {V : Type} [DecidableEq V] {G : SupplyGraph V}
    (e0 e1 : G.E) (hne : e0 ≠ e1) (w0 w1 : ℕ) (a : Fin (2 ^ w0) × Fin (2 ^ w1)) :
    Fin.cast (by simp [hne.symm])
      ((twoEdgeSupEquiv e0 e1 hne w0 w1).symm a e1) = a.2 := by
  simp [twoEdgeSupEquiv, hne.symm]

def ImplementsMid {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m r : ℕ} (a : Fin 2)
    (F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2)
    (B : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) a r)) : Prop :=
  ∀ x : DemAssign (Fin 6) (D_mid m (2 ^ m) a r),
    B.eval x =
      (if (Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
            (x pairBB (siteB 0) pairBB_mem_left) : Fin (2 ^ (2 ^ m))) =
          Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
            (x pairBB (siteB 1) pairBB_mem_right) then 1 else 0) *
      F (Fin.cast (by simp [D_mid]) (x (pairAV a) (siteA a) (pairAV_mem_left a)))
        (Fin.cast (by simp [D_mid]) (x (pairAV a) siteV (pairAV_mem_right a)))
        (Fin.cast (by simp [D_mid, pairAA_ne_pairAV a])
          (x pairAA (siteA 0) pairAA_mem_left))
        (Fin.cast (by simp [D_mid, pairAA_ne_pairAV a])
          (x pairAA (siteA 1) pairAA_mem_right))

def ImplementsTop {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m r : ℕ}
    (F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2)
    (B : TermsBundle (G6 d hd φ) (D_top m (2 ^ m) r)) : Prop :=
  ∀ x : DemAssign (Fin 6) (D_top m (2 ^ m) r),
    let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
        (x pairAA (siteA 0) pairAA_mem_left))
    let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
        (x pairAA (siteA 1) pairAA_mem_right))
    B.eval x =
      (if (Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
            (x pairBB (siteB 0) pairBB_mem_left) : Fin (2 ^ (2 ^ m))) =
          Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
            (x pairBB (siteB 1) pairBB_mem_right) then 1 else 0) *
      (if sα.2 = sβ.2 then 1 else 0) *
      F (Fin.cast (by simp [D_top]) (x pairUV siteU pairUV_mem_left))
        (Fin.cast (by simp [D_top]) (x pairUV siteV pairUV_mem_right))
        sα.1 sβ.1

def splitVDemMap {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m r : ℕ} (a b : Fin 2) (sup1 : (G6 d hd φ).E → ℕ)
    (j' : ∀ v : Fin 6, LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → Fin (2 ^ m)) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) →
      LocalDem (Fin 6) (D_leaf m (2 ^ m) a b r) v :=
  fun v xd z1 q hq =>
    if hqAB : q = pairAB a b then
      if hvA : v = siteA a then
        Fin.cast (by simp [D_leaf, hqAB])
          (readPairDem xd (pairAV a) (hvA ▸ pairAV_mem_left a) m (by simp [D_mid]))
      else
        Fin.cast (by simp [D_leaf, hqAB]) (j' v xd z1)
    else if hqAA : q = pairAA then
      Fin.cast (by simp [D_leaf, hqAA, pairAA_ne_pairAB a b])
        (readPairDem xd pairAA (hqAA ▸ hq) (2 ^ m * r)
          (by simp [D_mid, pairAA_ne_pairAV a]))
    else mkZeroFin _

noncomputable def splitVDemGlobal {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (a b : Fin 2)
    (sup1 : (G6 d hd φ).E → ℕ)
    (j' : ∀ v : Fin 6, LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → Fin (2 ^ m))
    (x : DemAssign (Fin 6) (D_mid m (2 ^ m) a r))
    (z1 : (e : (G6 d hd φ).E) → Fin (2 ^ sup1 e)) :
    DemAssign (Fin 6) (D_leaf m (2 ^ m) a b r) :=
  fun q v hv => splitVDemMap a b sup1 j' v (fun p hp => x p v hp) (fun e _ => z1 e) q hv

theorem splitV_wrap_eval {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m r w0 w1 : ℕ} (a b : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a b r)) (hB : ImplementsLeaf a b F B)
    (locB0 : LocalDem (Fin 6) (D_mid m (2 ^ m) a r) (siteB 0) →
      Fin (2 ^ w0) → ZMod 2)
    (locB1 : LocalDem (Fin 6) (D_mid m (2 ^ m) a r) (siteB 1) →
      Fin (2 ^ w1) → ZMod 2)
    (locV : LocalDem (Fin 6) (D_mid m (2 ^ m) a r) siteV →
      Fin (2 ^ w0) → Fin (2 ^ w1) → ZMod 2)
    (j' : ∀ v : Fin 6, LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supTwoEdges (G := G6 d hd φ) (pairBV 0) (pairBV 1) w0 w1 e)) →
      Fin (2 ^ m))
    (x : DemAssign (Fin 6) (D_mid m (2 ^ m) a r)) :
    let e0 : (G6 d hd φ).E := pairBV 0
    let e1 : (G6 d hd φ).E := pairBV 1
    let sup1 : (G6 d hd φ).E → ℕ := supTwoEdges e0 e1 w0 w1
    let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v →
        ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
      fun v xd z1 =>
        if h0 : v = siteB 0 then
          locB0 (h0 ▸ xd)
            (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
              (z1 e0 (h0 ▸ pairBV_mem_left 0)))
        else if h1 : v = siteB 1 then
          locB1 (h1 ▸ xd)
            (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairBV_ne w0 w1))
              (z1 e1 (h1 ▸ pairBV_mem_left 1)))
        else if hv : v = siteV then
          locV (hv ▸ xd)
            (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
              (z1 e0 (hv ▸ pairBV_mem_right 0)))
            (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairBV_ne w0 w1))
              (z1 e1 (hv ▸ pairBV_mem_right 1)))
        else 1
    (wrapBundle B sup1 gLoc (splitVDemMap a b sup1 j')).eval x =
      ∑ z : Fin (2 ^ w0) × Fin (2 ^ w1),
        locB0 (fun p hp => x p (siteB 0) hp) z.1 *
        locB1 (fun p hp => x p (siteB 1) hp) z.2 *
        locV (fun p hp => x p siteV hp) z.1 z.2 *
        F (Fin.cast (by simp [D_mid]) (x (pairAV a) (siteA a) (pairAV_mem_left a)))
          (let z1 := (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairBV_ne w0 w1).symm z;
            j' (siteB b) (fun p hp => x p (siteB b) hp) (fun e _ => z1 e))
          (Fin.cast (by simp [D_mid, pairAA_ne_pairAV a])
            (x pairAA (siteA 0) pairAA_mem_left))
          (Fin.cast (by simp [D_mid, pairAA_ne_pairAV a])
            (x pairAA (siteA 1) pairAA_mem_right)) := by
  intro e0 e1 sup1 gLoc
  rw [wrapBundle_eval B sup1 gLoc (splitVDemMap a b sup1 j') x
    (splitVDemGlobal a b sup1 j' x) (fun _ _ _ _ => rfl)]
  refine Fintype.sum_equiv
    (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairBV_ne w0 w1) _ _ fun z1 => ?_
  have hprod : (∏ v : Fin 6, gLoc v (fun p hv => x p v hv) (fun e _ => z1 e)) =
      locB0 (fun p hp => x p (siteB 0) hp)
        (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairBV_ne w0 w1 z1).1 *
      locB1 (fun p hp => x p (siteB 1) hp)
        (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairBV_ne w0 w1 z1).2 *
      locV (fun p hp => x p siteV hp)
        (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairBV_ne w0 w1 z1).1
        (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairBV_ne w0 w1 z1).2 := by
    have h6 : (Finset.univ : Finset (Fin 6)) =
        {siteB 0, siteB 1, siteV, siteA 0, siteA 1, siteU} := by decide
    rw [h6, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [gLoc]
    rw [dif_pos rfl,
      dif_neg (by decide : siteB 1 ≠ siteB 0), dif_pos rfl,
      dif_neg (by decide : siteV ≠ siteB 0),
      dif_neg (by decide : siteV ≠ siteB 1), dif_pos rfl,
      dif_neg (by decide : siteA 0 ≠ siteB 0),
      dif_neg (by decide : siteA 0 ≠ siteB 1),
      dif_neg (by decide : siteA 0 ≠ siteV),
      dif_neg (by decide : siteA 1 ≠ siteB 0),
      dif_neg (by decide : siteA 1 ≠ siteB 1),
      dif_neg (by decide : siteA 1 ≠ siteV),
      dif_neg (by decide : siteU ≠ siteB 0),
      dif_neg (by decide : siteU ≠ siteB 1),
      dif_neg (by decide : siteU ≠ siteV),
      mul_one, mul_one, mul_one, mul_assoc]
    rfl
  rw [hprod, hB (splitVDemGlobal a b sup1 j' x z1)]
  have hz : (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairBV_ne w0 w1).symm
      (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairBV_ne w0 w1 z1) = z1 :=
    (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairBV_ne w0 w1).left_inv z1
  rw [hz]
  have ha1 : Fin.cast (by simp [D_leaf])
      (splitVDemGlobal a b sup1 j' x z1 (pairAB a b) (siteA a) (pairAB_mem_left a b)) =
      (Fin.cast (by simp [D_mid]) (x (pairAV a) (siteA a) (pairAV_mem_left a)) : Fin (2 ^ m)) := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitVDemGlobal, splitVDemMap, readPairDem]
    rw [dif_pos rfl, dif_pos rfl]
    simp only [Fin.val_cast]
  have ha2 : Fin.cast (by simp [D_leaf])
      (splitVDemGlobal a b sup1 j' x z1 (pairAB a b) (siteB b) (pairAB_mem_right a b)) =
      j' (siteB b) (fun p hp => x p (siteB b) hp) (fun e _ => z1 e) := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitVDemGlobal, splitVDemMap]
    rw [dif_pos rfl, dif_neg (siteA_ne_siteB a b).symm]
    simp only [Fin.val_cast]
  have ha3 : Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a b])
      (splitVDemGlobal a b sup1 j' x z1 pairAA (siteA 0) pairAA_mem_left) =
      (Fin.cast (by simp [D_mid, pairAA_ne_pairAV a])
        (x pairAA (siteA 0) pairAA_mem_left) : Fin (2 ^ (2 ^ m * r))) := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitVDemGlobal, splitVDemMap, readPairDem]
    rw [dif_neg (pairAA_ne_pairAB a b), dif_pos rfl]
    simp only [Fin.val_cast]
  have ha4 : Fin.cast (by simp [D_leaf, pairAA_ne_pairAB a b])
      (splitVDemGlobal a b sup1 j' x z1 pairAA (siteA 1) pairAA_mem_right) =
      (Fin.cast (by simp [D_mid, pairAA_ne_pairAV a])
        (x pairAA (siteA 1) pairAA_mem_right) : Fin (2 ^ (2 ^ m * r))) := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitVDemGlobal, splitVDemMap, readPairDem]
    rw [dif_neg (pairAA_ne_pairAB a b), dif_pos rfl]
    simp only [Fin.val_cast]
  rw [ha1, ha2, ha3, ha4]

noncomputable def splitV_plus_locB0 {m r : ℕ} (a : Fin 2)
    (xd : LocalDem (Fin 6) (D_mid m (2 ^ m) a r) (siteB 0)) (z0 : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let γ₀ := readPairDem xd pairBB pairBB_mem_left (2 ^ m)
    (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
  if z0 = γ₀ then 1 else 0

noncomputable def splitV_plus_locB1 {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (xd : LocalDem (Fin 6) (D_mid m (2 ^ m) a r) (siteB 1))
    (z1 : Fin (2 ^ (L.Wp + (2 ^ m - L.W0)))) : ZMod 2 :=
  let γ₁ := readPairDem xd pairBB pairBB_mem_right (2 ^ m)
    (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
  let q₁ := splitQBits L γ₁
  let zp := finPowAddEquiv L.Wp (2 ^ m - L.W0) z1
  if zp.2 = q₁.2 then
    if plusGammaExists L zp.1 q₁.1 = true then 1 else 0
  else 0

noncomputable def splitV_plus_locV {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (xd : LocalDem (Fin 6) (D_mid m (2 ^ m) a r) siteV)
    (z0 : Fin (2 ^ (2 ^ m))) (z1 : Fin (2 ^ (L.Wp + (2 ^ m - L.W0)))) : ZMod 2 :=
  let j := readPairDem xd (pairAV a) (pairAV_mem_right a) m (by simp [D_mid])
  let q₀ := splitQBits L z0
  let zp := finPowAddEquiv L.Wp (2 ^ m - L.W0) z1
  if hj : j.val ∉ (L.enc0 q₀.1).1 then
    if zp.2 = q₀.2 then
      if zp.1 = L.encP ⟨insert j.val (L.enc0 q₀.1).1,
          insert_cardSub_of_notMem j.isLt (L.enc0 q₀.1).2 hj⟩ then 1 else 0
    else 0
  else 0

noncomputable def splitV_plus_j' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supTwoEdges (G := G6 d hd φ)
          (pairBV 0) (pairBV 1) (2 ^ m) (L.Wp + (2 ^ m - L.W0)) e)) →
      Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv1 : v = siteB 1 then
      let e0 : (G6 d hd φ).E := pairBV 0
      let e1 : (G6 d hd φ).E := pairBV 1
      let z := Fin.cast (congrArg (2 ^ ·)
          (supTwoEdges_right e0 e1 pairBV_ne (2 ^ m) (L.Wp + (2 ^ m - L.W0))))
        (z1 e1 (hv1 ▸ pairBV_mem_left 1))
      let γ₁ := readPairDem (hv1 ▸ xd) pairBB pairBB_mem_right (2 ^ m)
        (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
      let q₁ := splitQBits L γ₁
      let zp := finPowAddEquiv L.Wp (2 ^ m - L.W0) z
      plusGammaWitness L zp.1 q₁.1
    else mkZeroFin m

noncomputable def splitV_plus {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (B1 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 1 r)) :
    TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) a r) :=
  let e0 : (G6 d hd φ).E := pairBV 0
  let e1 : (G6 d hd φ).E := pairBV 1
  let w0 := 2 ^ m
  let w1 := L.Wp + (2 ^ m - L.W0)
  let sup1 : (G6 d hd φ).E → ℕ := supTwoEdges e0 e1 w0 w1
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if h0 : v = siteB 0 then
        splitV_plus_locB0 a (h0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
            (z1 e0 (h0 ▸ pairBV_mem_left 0)))
      else if h1 : v = siteB 1 then
        splitV_plus_locB1 L a (h1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairBV_ne w0 w1))
            (z1 e1 (h1 ▸ pairBV_mem_left 1)))
      else if hv : v = siteV then
        splitV_plus_locV L a (hv ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
            (z1 e0 (hv ▸ pairBV_mem_right 0)))
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairBV_ne w0 w1))
            (z1 e1 (hv ▸ pairBV_mem_right 1)))
      else 1
  wrapBundle B1 sup1 gLoc (splitVDemMap a 1 sup1 (splitV_plus_j' L a))

theorem splitV_plus_eval {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B1 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 1 r)) (hB1 : ImplementsLeaf a 1 F B1)
    (x : DemAssign (Fin 6) (D_mid m (2 ^ m) a r)) :
    let γ₀ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
        (x pairBB (siteB 0) pairBB_mem_left)
    let γ₁ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
        (x pairBB (siteB 1) pairBB_mem_right)
    let i : Fin (2 ^ m) :=
      Fin.cast (by simp [D_mid]) (x (pairAV a) (siteA a) (pairAV_mem_left a))
    let j : Fin (2 ^ m) :=
      Fin.cast (by simp [D_mid]) (x (pairAV a) siteV (pairAV_mem_right a))
    let α : Fin (2 ^ (2 ^ m * r)) :=
      Fin.cast (by simp [D_mid, pairAA_ne_pairAV a]) (x pairAA (siteA 0) pairAA_mem_left)
    let β : Fin (2 ^ (2 ^ m * r)) :=
      Fin.cast (by simp [D_mid, pairAA_ne_pairAV a]) (x pairAA (siteA 1) pairAA_mem_right)
    let q₀ := splitQBits L γ₀
    let q₁ := splitQBits L γ₁
    (splitV_plus L a B1).eval x =
      if q₀.2 = q₁.2 then
        ∑ j' : Fin (2 ^ m),
          plusOp j.val j'.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 * F i j' α β
      else 0 := by
  intro γ₀ γ₁ i j α β q₀ q₁
  refine (splitV_wrap_eval a 1 B1 hB1 (splitV_plus_locB0 a) (splitV_plus_locB1 L a)
    (splitV_plus_locV L a) (splitV_plus_j' L a) x).trans ?_
  by_cases hj : j.val ∉ (L.enc0 q₀.1).1
  · let g0 := L.encP ⟨insert j.val (L.enc0 q₀.1).1,
        insert_cardSub_of_notMem j.isLt (L.enc0 q₀.1).2 hj⟩
    let z1_0 := (finPowAddEquiv L.Wp (2 ^ m - L.W0)).symm (g0, q₀.2)
    rw [Finset.sum_eq_single (γ₀, z1_0)]
    · have hB0 : splitV_plus_locB0 a (fun p hp => x p (siteB 0) hp) γ₀ = 1 := by
        dsimp only [splitV_plus_locB0, readPairDem]
        exact if_pos rfl
      have hV : splitV_plus_locV L a (fun p hp => x p siteV hp) γ₀ z1_0 = 1 := by
        dsimp only [splitV_plus_locV, readPairDem]
        rw [dif_pos hj]
        have hz : finPowAddEquiv L.Wp (2 ^ m - L.W0) z1_0 = (g0, q₀.2) :=
          (finPowAddEquiv L.Wp (2 ^ m - L.W0)).apply_symm_apply _
        rw [hz, if_pos rfl, if_pos rfl]
      rw [hB0, hV, one_mul, mul_one]
      have hz1 : finPowAddEquiv L.Wp (2 ^ m - L.W0) z1_0 = (g0, q₀.2) :=
        (finPowAddEquiv L.Wp (2 ^ m - L.W0)).apply_symm_apply _
      have hj'_eq : (splitV_plus_j' L a (siteB 1) (fun p hp => x p (siteB 1) hp) fun e _ =>
          (twoEdgeSupEquiv (G := G6 d hd φ) (pairBV 0) (pairBV 1) pairBV_ne
            (2 ^ m) (L.Wp + (2 ^ m - L.W0))).symm (γ₀, z1_0) e) =
          plusGammaWitness L g0 q₁.1 := by
        dsimp only [splitV_plus_j']
        rw [dif_pos rfl]
        have hrr : Fin.cast (congrArg (2 ^ ·)
            (supTwoEdges_right (G := G6 d hd φ) (pairBV 0) (pairBV 1) pairBV_ne
              (2 ^ m) (L.Wp + (2 ^ m - L.W0))))
            ((twoEdgeSupEquiv (G := G6 d hd φ) (pairBV 0) (pairBV 1) pairBV_ne
              (2 ^ m) (L.Wp + (2 ^ m - L.W0))).symm (γ₀, z1_0) (pairBV 1)) = z1_0 :=
          twoEdgeSupEquiv_symm_right _ _ pairBV_ne _ _ (γ₀, z1_0)
        rw [hrr, hz1]
      rw [hj'_eq]
      dsimp only [splitV_plus_locB1, readPairDem]
      rw [hz1]
      change (if q₀.2 = q₁.2 then if plusGammaExists L g0 q₁.1 = true then 1 else 0 else 0) *
          F i (plusGammaWitness L g0 q₁.1) α β = _
      by_cases hpad : q₀.2 = q₁.2
      · rw [if_pos hpad, if_pos hpad]
        by_cases hex : plusGammaExists L g0 q₁.1 = true
        · rw [if_pos hex, one_mul]
          obtain ⟨⟨hj'_not, hm'⟩, hg'⟩ := plusGammaWitness_spec L hex
          let j' := plusGammaWitness L g0 q₁.1
          have hins : insert j.val (L.enc0 q₀.1).1 = insert j'.val (L.enc0 q₁.1).1 :=
            congrArg Subtype.val (L.encP_inj (hg'.symm))
          rw [Finset.sum_eq_single j']
          · have hp : plusOp j.val j'.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 = 1 :=
              if_pos ⟨hj, hj'_not, hins⟩
            rw [hp, one_mul]
          · intro j2 _ hj2
            have hp0 : plusOp j.val j2.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 = 0 := by
              dsimp only [plusOp]
              refine if_neg fun ⟨_, hj2_not, heq2⟩ => hj2 (Fin.ext ?_)
              have hm2 := insert_cardSub_of_notMem j2.isLt (L.enc0 q₁.1).2 hj2_not
              have hsub : (⟨insert j2.val (L.enc0 q₁.1).1, hm2⟩ :
                  {S : Finset ℕ // S ∈ cardSub (2 ^ m) (L.b + 1)}) =
                  ⟨insert j'.val (L.enc0 q₁.1).1, hm'⟩ :=
                Subtype.ext (heq2.symm.trans hins)
              have h2eq : j2.val ∈ insert j'.val (L.enc0 q₁.1).1 := by
                rw [← heq2.symm.trans hins]; exact Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp h2eq with hjeq | hj2_in
              · exact hjeq
              · exact absurd hj2_in hj2_not
            rw [hp0, zero_mul]
          · intro hj'; exact absurd (Finset.mem_univ _) hj'
        · rw [if_neg hex, zero_mul]
          refine (Finset.sum_eq_zero fun j2 _ => ?_).symm
          have hp0 : plusOp j.val j2.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 = 0 := by
            dsimp only [plusOp]
            refine if_neg fun ⟨_, hj2_not, heq2⟩ => ?_
            have hm2 := insert_cardSub_of_notMem j2.isLt (L.enc0 q₁.1).2 hj2_not
            have hsub : (⟨insert j2.val (L.enc0 q₁.1).1, hm2⟩ :
                {S : Finset ℕ // S ∈ cardSub (2 ^ m) (L.b + 1)}) =
                ⟨insert j.val (L.enc0 q₀.1).1,
                  insert_cardSub_of_notMem j.isLt (L.enc0 q₀.1).2 hj⟩ :=
              Subtype.ext heq2.symm
            have hg2 : L.encP ⟨insert j2.val (L.enc0 q₁.1).1, hm2⟩ = g0 :=
              congrArg L.encP hsub
            exact absurd (plusGammaWitness_eq L hj2_not hm2 hg2).1 hex
          rw [hp0, zero_mul]
      · rw [if_neg hpad, if_neg hpad, zero_mul]
    · intro z _ hz
      by_cases hz0 : z.1 = γ₀
      · have hz1 : z.2 ≠ z1_0 := fun h => hz (Prod.ext hz0 h)
        have hV : splitV_plus_locV L a (fun p hp => x p siteV hp) z.1 z.2 = 0 := by
          dsimp only [splitV_plus_locV, readPairDem]
          rw [hz0, dif_pos hj]
          by_cases h2 : (finPowAddEquiv L.Wp (2 ^ m - L.W0) z.2).2 = q₀.2
          · have h1 : (finPowAddEquiv L.Wp (2 ^ m - L.W0) z.2).1 ≠ g0 := by
              intro heq
              apply hz1
              apply (finPowAddEquiv L.Wp (2 ^ m - L.W0)).injective
              rw [(finPowAddEquiv L.Wp (2 ^ m - L.W0)).apply_symm_apply]
              exact Prod.ext heq h2
            rw [if_pos h2, if_neg h1]
          · rw [if_neg h2]
        rw [hV, mul_zero, zero_mul]
      · have hB0 : splitV_plus_locB0 a (fun p hp => x p (siteB 0) hp) z.1 = 0 := by
          dsimp only [splitV_plus_locB0, readPairDem]
          exact if_neg hz0
        rw [hB0, zero_mul, zero_mul, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ _) hz
  · rw [Finset.sum_eq_zero fun z _ => by
      by_cases hz0 : z.1 = γ₀
      · have hV : splitV_plus_locV L a (fun p hp => x p siteV hp) z.1 z.2 = 0 := by
          dsimp only [splitV_plus_locV]
          rw [hz0]
          exact dif_neg hj
        rw [hV, mul_zero, zero_mul]
      · have hB0 : splitV_plus_locB0 a (fun p hp => x p (siteB 0) hp) z.1 = 0 := by
          dsimp only [splitV_plus_locB0, readPairDem]
          exact if_neg hz0
        rw [hB0, zero_mul, zero_mul, zero_mul]]
    split_ifs
    · refine (Finset.sum_eq_zero fun j2 _ => ?_).symm
      have hp0 : plusOp j.val j2.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 = 0 := by
        dsimp only [plusOp]
        exact if_neg fun h => hj h.1
      rw [hp0, zero_mul]
    · rfl

theorem splitV_plus_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (B1 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 1 r)) {M : ℝ} (hB1 : BundlePriceLe B1 M) :
    BundlePriceLe (splitV_plus L a B1)
      ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairBV 0).1) +
        ((L.Wp + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairBV 1).1) + M) := by
  intro j
  refine wrapBundle_price_le B1 _ _ _ ?_ hB1 j
  let e0 : (G6 d hd φ).E := pairBV 0
  let e1 : (G6 d hd φ).E := pairBV 1
  change (∑ e : (G6 d hd φ).E, (G6 d hd φ).price e *
      (supTwoEdges e0 e1 (2 ^ m) (L.Wp + (2 ^ m - L.W0)) e : ℝ)) ≤ _
  rw [sum_supTwoEdges e0 e1 pairBV_ne]
  dsimp only [e0, e1, G6, completeSupplyGraph]
  push_cast
  exact le_of_eq (by ring)

noncomputable def splitV_minus_locB0 {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (xd : LocalDem (Fin 6) (D_mid m (2 ^ m) a r) (siteB 0))
    (z0 : Fin (2 ^ (L.Wm + (2 ^ m - L.W0)))) : ZMod 2 :=
  let γ₀ := readPairDem xd pairBB pairBB_mem_left (2 ^ m)
    (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
  let q₀ := splitQBits L γ₀
  let zp := finPowAddEquiv L.Wm (2 ^ m - L.W0) z0
  if zp.2 = q₀.2 then
    if minusGammaExists L zp.1 q₀.1 = true then 1 else 0
  else 0

noncomputable def splitV_minus_locB1 {m r : ℕ} (a : Fin 2)
    (xd : LocalDem (Fin 6) (D_mid m (2 ^ m) a r) (siteB 1)) (z1 : Fin (2 ^ (2 ^ m))) :
    ZMod 2 :=
  let γ₁ := readPairDem xd pairBB pairBB_mem_right (2 ^ m)
    (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
  if z1 = γ₁ then 1 else 0

noncomputable def splitV_minus_locV {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (xd : LocalDem (Fin 6) (D_mid m (2 ^ m) a r) siteV)
    (z0 : Fin (2 ^ (L.Wm + (2 ^ m - L.W0)))) (z1 : Fin (2 ^ (2 ^ m))) : ZMod 2 :=
  let j := readPairDem xd (pairAV a) (pairAV_mem_right a) m (by simp [D_mid])
  let q₁ := splitQBits L z1
  let zp := finPowAddEquiv L.Wm (2 ^ m - L.W0) z0
  if hj : j.val ∈ (L.enc0 q₁.1).1 then
    if zp.2 = q₁.2 then
      if zp.1 = L.encM ⟨(L.enc0 q₁.1).1.erase j.val,
          erase_cardSub_of_mem (L.enc0 q₁.1).2 hj⟩ then 1 else 0
    else 0
  else 0

noncomputable def splitV_minus_j' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supTwoEdges (G := G6 d hd φ)
          (pairBV 0) (pairBV 1) (L.Wm + (2 ^ m - L.W0)) (2 ^ m) e)) →
      Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv0 : v = siteB 0 then
      let e0 : (G6 d hd φ).E := pairBV 0
      let e1 : (G6 d hd φ).E := pairBV 1
      let z := Fin.cast (congrArg (2 ^ ·)
          (supTwoEdges_left e0 e1 (L.Wm + (2 ^ m - L.W0)) (2 ^ m)))
        (z1 e0 (hv0 ▸ pairBV_mem_left 0))
      let γ₀ := readPairDem (hv0 ▸ xd) pairBB pairBB_mem_left (2 ^ m)
        (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
      let q₀ := splitQBits L γ₀
      let zp := finPowAddEquiv L.Wm (2 ^ m - L.W0) z
      minusGammaWitness L zp.1 q₀.1
    else mkZeroFin m

noncomputable def splitV_minus {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (B0 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 0 r)) :
    TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) a r) :=
  let e0 : (G6 d hd φ).E := pairBV 0
  let e1 : (G6 d hd φ).E := pairBV 1
  let w0 := L.Wm + (2 ^ m - L.W0)
  let w1 := 2 ^ m
  let sup1 : (G6 d hd φ).E → ℕ := supTwoEdges e0 e1 w0 w1
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if h0 : v = siteB 0 then
        splitV_minus_locB0 L a (h0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
            (z1 e0 (h0 ▸ pairBV_mem_left 0)))
      else if h1 : v = siteB 1 then
        splitV_minus_locB1 a (h1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairBV_ne w0 w1))
            (z1 e1 (h1 ▸ pairBV_mem_left 1)))
      else if hv : v = siteV then
        splitV_minus_locV L a (hv ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
            (z1 e0 (hv ▸ pairBV_mem_right 0)))
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairBV_ne w0 w1))
            (z1 e1 (hv ▸ pairBV_mem_right 1)))
      else 1
  wrapBundle B0 sup1 gLoc (splitVDemMap a 0 sup1 (splitV_minus_j' L a))

theorem splitV_minus_eval {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B0 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 0 r)) (hB0 : ImplementsLeaf a 0 F B0)
    (x : DemAssign (Fin 6) (D_mid m (2 ^ m) a r)) :
    let γ₀ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
        (x pairBB (siteB 0) pairBB_mem_left)
    let γ₁ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
        (x pairBB (siteB 1) pairBB_mem_right)
    let i : Fin (2 ^ m) :=
      Fin.cast (by simp [D_mid]) (x (pairAV a) (siteA a) (pairAV_mem_left a))
    let j : Fin (2 ^ m) :=
      Fin.cast (by simp [D_mid]) (x (pairAV a) siteV (pairAV_mem_right a))
    let α : Fin (2 ^ (2 ^ m * r)) :=
      Fin.cast (by simp [D_mid, pairAA_ne_pairAV a]) (x pairAA (siteA 0) pairAA_mem_left)
    let β : Fin (2 ^ (2 ^ m * r)) :=
      Fin.cast (by simp [D_mid, pairAA_ne_pairAV a]) (x pairAA (siteA 1) pairAA_mem_right)
    let q₀ := splitQBits L γ₀
    let q₁ := splitQBits L γ₁
    (splitV_minus L a B0).eval x =
      if q₀.2 = q₁.2 then
        ∑ j' : Fin (2 ^ m),
          minusOp j.val j'.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 * F i j' α β
      else 0 := by
  intro γ₀ γ₁ i j α β q₀ q₁
  refine (splitV_wrap_eval a 0 B0 hB0 (splitV_minus_locB0 L a) (splitV_minus_locB1 a)
    (splitV_minus_locV L a) (splitV_minus_j' L a) x).trans ?_
  by_cases hj : j.val ∈ (L.enc0 q₁.1).1
  · let g0 := L.encM ⟨(L.enc0 q₁.1).1.erase j.val,
        erase_cardSub_of_mem (L.enc0 q₁.1).2 hj⟩
    let z0_0 := (finPowAddEquiv L.Wm (2 ^ m - L.W0)).symm (g0, q₁.2)
    rw [Finset.sum_eq_single (z0_0, γ₁)]
    · have hB1 : splitV_minus_locB1 a (fun p hp => x p (siteB 1) hp) γ₁ = 1 := by
        dsimp only [splitV_minus_locB1, readPairDem]
        exact if_pos rfl
      have hV : splitV_minus_locV L a (fun p hp => x p siteV hp) z0_0 γ₁ = 1 := by
        dsimp only [splitV_minus_locV, readPairDem]
        rw [dif_pos hj]
        have hz : finPowAddEquiv L.Wm (2 ^ m - L.W0) z0_0 = (g0, q₁.2) :=
          (finPowAddEquiv L.Wm (2 ^ m - L.W0)).apply_symm_apply _
        rw [hz, if_pos rfl, if_pos rfl]
      rw [hB1, hV, mul_one, mul_one]
      have hz0 : finPowAddEquiv L.Wm (2 ^ m - L.W0) z0_0 = (g0, q₁.2) :=
        (finPowAddEquiv L.Wm (2 ^ m - L.W0)).apply_symm_apply _
      have hj'_eq : (splitV_minus_j' L a (siteB 0) (fun p hp => x p (siteB 0) hp) fun e _ =>
          (twoEdgeSupEquiv (G := G6 d hd φ) (pairBV 0) (pairBV 1) pairBV_ne
            (L.Wm + (2 ^ m - L.W0)) (2 ^ m)).symm (z0_0, γ₁) e) =
          minusGammaWitness L g0 q₀.1 := by
        dsimp only [splitV_minus_j']
        rw [dif_pos rfl]
        have hll : Fin.cast (congrArg (2 ^ ·)
            (supTwoEdges_left (G := G6 d hd φ) (pairBV 0) (pairBV 1)
              (L.Wm + (2 ^ m - L.W0)) (2 ^ m)))
            ((twoEdgeSupEquiv (G := G6 d hd φ) (pairBV 0) (pairBV 1) pairBV_ne
              (L.Wm + (2 ^ m - L.W0)) (2 ^ m)).symm (z0_0, γ₁) (pairBV 0)) = z0_0 :=
          twoEdgeSupEquiv_symm_left _ _ pairBV_ne _ _ (z0_0, γ₁)
        rw [hll, hz0]
      rw [hj'_eq]
      dsimp only [splitV_minus_locB0, readPairDem]
      rw [hz0]
      change (if q₁.2 = q₀.2 then if minusGammaExists L g0 q₀.1 = true then 1 else 0 else 0) *
          F i (minusGammaWitness L g0 q₀.1) α β = _
      by_cases hpad : q₀.2 = q₁.2
      · rw [if_pos hpad.symm, if_pos hpad]
        by_cases hex : minusGammaExists L g0 q₀.1 = true
        · rw [if_pos hex, one_mul]
          obtain ⟨⟨hj'_mem, hm'⟩, hg'⟩ := minusGammaWitness_spec L hex
          let j' := minusGammaWitness L g0 q₀.1
          have her : (L.enc0 q₁.1).1.erase j.val = (L.enc0 q₀.1).1.erase j'.val :=
            congrArg Subtype.val (L.encM_inj (hg'.symm))
          rw [Finset.sum_eq_single j']
          · have hm : minusOp j.val j'.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 = 1 :=
              if_pos ⟨hj'_mem, hj, her.symm⟩
            rw [hm, one_mul]
          · intro j2 _ hj2
            have hm0 : minusOp j.val j2.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 = 0 := by
              dsimp only [minusOp]
              refine if_neg fun ⟨hj2_mem, _, heq2⟩ => hj2 (Fin.ext ?_)
              have hsub : (L.enc0 q₀.1).1.erase j2.val = (L.enc0 q₀.1).1.erase j'.val :=
                heq2.trans her
              have hj2_not : j2.val ∉ (L.enc0 q₀.1).1.erase j'.val :=
                hsub ▸ Finset.notMem_erase j2.val (L.enc0 q₀.1).1
              by_contra hne
              exact hj2_not (Finset.mem_erase.mpr ⟨hne, hj2_mem⟩)
            rw [hm0, zero_mul]
          · intro hj'; exact absurd (Finset.mem_univ _) hj'
        · rw [if_neg hex, zero_mul]
          refine (Finset.sum_eq_zero fun j2 _ => ?_).symm
          have hm0 : minusOp j.val j2.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 = 0 := by
            dsimp only [minusOp]
            refine if_neg fun ⟨hj2_mem, _, heq2⟩ => ?_
            have hm2 := erase_cardSub_of_mem (L.enc0 q₀.1).2 hj2_mem
            have hsub : (⟨(L.enc0 q₀.1).1.erase j2.val, hm2⟩ :
                {S : Finset ℕ // S ∈ cardSub (2 ^ m) (L.b - 1)}) =
                ⟨(L.enc0 q₁.1).1.erase j.val,
                  erase_cardSub_of_mem (L.enc0 q₁.1).2 hj⟩ :=
              Subtype.ext heq2
            have hg2 : L.encM ⟨(L.enc0 q₀.1).1.erase j2.val, hm2⟩ = g0 :=
              congrArg L.encM hsub
            exact absurd (minusGammaWitness_eq L hj2_mem hm2 hg2).1 hex
          rw [hm0, zero_mul]
      · rw [if_neg (Ne.symm hpad), if_neg hpad, zero_mul]
    · intro z _ hz
      by_cases hz1 : z.2 = γ₁
      · have hz0 : z.1 ≠ z0_0 := fun h => hz (Prod.ext h hz1)
        have hV : splitV_minus_locV L a (fun p hp => x p siteV hp) z.1 z.2 = 0 := by
          dsimp only [splitV_minus_locV, readPairDem]
          rw [hz1, dif_pos hj]
          by_cases h2 : (finPowAddEquiv L.Wm (2 ^ m - L.W0) z.1).2 = q₁.2
          · have h1 : (finPowAddEquiv L.Wm (2 ^ m - L.W0) z.1).1 ≠ g0 := by
              intro heq
              apply hz0
              apply (finPowAddEquiv L.Wm (2 ^ m - L.W0)).injective
              rw [(finPowAddEquiv L.Wm (2 ^ m - L.W0)).apply_symm_apply]
              exact Prod.ext heq h2
            rw [if_pos h2, if_neg h1]
          · rw [if_neg h2]
        rw [hV, mul_zero, zero_mul]
      · have hB1 : splitV_minus_locB1 a (fun p hp => x p (siteB 1) hp) z.2 = 0 := by
          dsimp only [splitV_minus_locB1, readPairDem]
          exact if_neg hz1
        rw [hB1, mul_zero, zero_mul, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ _) hz
  · rw [Finset.sum_eq_zero fun z _ => by
      by_cases hz1 : z.2 = γ₁
      · have hV : splitV_minus_locV L a (fun p hp => x p siteV hp) z.1 z.2 = 0 := by
          dsimp only [splitV_minus_locV]
          rw [hz1]
          exact dif_neg hj
        rw [hV, mul_zero, zero_mul]
      · have hB1 : splitV_minus_locB1 a (fun p hp => x p (siteB 1) hp) z.2 = 0 := by
          dsimp only [splitV_minus_locB1, readPairDem]
          exact if_neg hz1
        rw [hB1, mul_zero, zero_mul, zero_mul]]
    split_ifs
    · refine (Finset.sum_eq_zero fun j2 _ => ?_).symm
      have hm0 : minusOp j.val j2.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 = 0 := by
        dsimp only [minusOp]
        exact if_neg fun h => hj h.2.1
      rw [hm0, zero_mul]
    · rfl

theorem splitV_minus_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (B0 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 0 r)) {M : ℝ} (hB0 : BundlePriceLe B0 M) :
    BundlePriceLe (splitV_minus L a B0)
      (((L.Wm + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairBV 0).1) +
        (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairBV 1).1) + M) := by
  intro j
  refine wrapBundle_price_le B0 _ _ _ ?_ hB0 j
  let e0 : (G6 d hd φ).E := pairBV 0
  let e1 : (G6 d hd φ).E := pairBV 1
  change (∑ e : (G6 d hd φ).E, (G6 d hd φ).price e *
      (supTwoEdges e0 e1 (L.Wm + (2 ^ m - L.W0)) (2 ^ m) e : ℝ)) ≤ _
  rw [sum_supTwoEdges e0 e1 pairBV_ne]
  dsimp only [e0, e1, G6, completeSupplyGraph]
  push_cast
  exact le_of_eq (by ring)

noncomputable def splitV {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (B0 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 0 r))
    (B1 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 1 r)) :
    TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) a r) :=
  (splitV_plus L a B1).add (splitV_minus L a B0)

theorem splitV_impl {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B0 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 0 r)) (hB0 : ImplementsLeaf a 0 F B0)
    (B1 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 1 r)) (hB1 : ImplementsLeaf a 1 F B1) :
    ImplementsMid a F (splitV L a B0 B1) := by
  intro x
  rw [splitV, TermsBundle.add_eval, splitV_plus_eval L a B1 hB1 x,
    splitV_minus_eval L a B0 hB0 x]
  set γ₀ : Fin (2 ^ (2 ^ m)) :=
    Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
      (x pairBB (siteB 0) pairBB_mem_left)
  set γ₁ : Fin (2 ^ (2 ^ m)) :=
    Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
      (x pairBB (siteB 1) pairBB_mem_right)
  set i : Fin (2 ^ m) :=
    Fin.cast (by simp [D_mid]) (x (pairAV a) (siteA a) (pairAV_mem_left a))
  set j : Fin (2 ^ m) :=
    Fin.cast (by simp [D_mid]) (x (pairAV a) siteV (pairAV_mem_right a))
  set α : Fin (2 ^ (2 ^ m * r)) :=
    Fin.cast (by simp [D_mid, pairAA_ne_pairAV a]) (x pairAA (siteA 0) pairAA_mem_left)
  set β : Fin (2 ^ (2 ^ m * r)) :=
    Fin.cast (by simp [D_mid, pairAA_ne_pairAV a]) (x pairAA (siteA 1) pairAA_mem_right)
  set q₀ := splitQBits L γ₀
  set q₁ := splitQBits L γ₁
  by_cases hpad : q₀.2 = q₁.2
  · simp_rw [if_pos hpad]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j' : Fin (2 ^ m),
        (plusOp j.val j'.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 * F i j' α β +
          minusOp j.val j'.val (L.enc0 q₀.1).1 (L.enc0 q₁.1).1 * F i j' α β) =
        (if j = j' ∧ q₀.1 = q₁.1 then 1 else 0) * F i j' α β := by
      intro j'
      rw [← add_mul, plusOp_add_minusOp]
      congr 1
      have h1 : (j.val = j'.val ∧ (L.enc0 q₀.1).1 = (L.enc0 q₁.1).1) ↔ (j = j' ∧ q₀.1 = q₁.1) := by
        constructor
        · rintro ⟨hj, hq⟩; exact ⟨Fin.ext hj, L.enc0_inj (Subtype.ext hq)⟩
        · rintro ⟨rfl, hq⟩; exact ⟨rfl, congrArg (fun x => (L.enc0 x).1) hq⟩
      by_cases h : j.val = j'.val ∧ (L.enc0 q₀.1).1 = (L.enc0 q₁.1).1
      · rw [if_pos h, if_pos (h1.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (h1.mpr h'))]
    simp_rw [hpt]
    by_cases h0 : q₀.1 = q₁.1
    · have hγ : γ₀ = γ₁ := (splitQBits L).injective (Prod.ext h0 hpad)
      rw [if_pos hγ, one_mul, Finset.sum_eq_single j]
      · simp [h0]
      · intro j' _ hj'; simp [hj'.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · have hγ : γ₀ ≠ γ₁ := fun h => h0 (congrArg Prod.fst (congrArg (splitQBits L) h))
      rw [if_neg hγ, zero_mul]
      simp [h0]
  · simp_rw [if_neg hpad]
    rw [add_zero]
    have hγ : γ₀ ≠ γ₁ := fun h => hpad (congrArg Prod.snd (congrArg (splitQBits L) h))
    rw [if_neg hγ, zero_mul]

theorem splitV_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) (a : Fin 2)
    (B0 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 0 r))
    (B1 : TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a 1 r))
    {M0 M1 M : ℝ} (h0 : BundlePriceLe B0 M0) (h1 : BundlePriceLe B1 M1)
    (hP : (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairBV 0).1) +
        ((L.Wp + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairBV 1).1) + M1 ≤ M)
    (hM : ((L.Wm + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairBV 0).1) +
        (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairBV 1).1) + M0 ≤ M) :
    BundlePriceLe (splitV L a B0 B1) M := by
  intro j
  exact Fin.addCases (m := (splitV_plus L a B1).k) (n := (splitV_minus L a B0).k)
    (fun j1 => by
      have ht : ((splitV L a B0 B1).terms (Fin.castAdd _ j1)) =
          (splitV_plus L a B1).terms j1 := Fin.append_left _ _ j1
      change (∑ e, (G6 d hd φ).price e *
          (((splitV L a B0 B1).terms (Fin.castAdd _ j1)).sup e : ℝ)) ≤ M
      rw [ht]
      exact (splitV_plus_price L a B1 h1 j1).trans hP)
    (fun j0 => by
      have ht : ((splitV L a B0 B1).terms (Fin.natAdd _ j0)) =
          (splitV_minus L a B0).terms j0 := Fin.append_right _ _ j0
      change (∑ e, (G6 d hd φ).price e *
          (((splitV L a B0 B1).terms (Fin.natAdd _ j0)).sup e : ℝ)) ≤ M
      rw [ht]
      exact (splitV_minus_price L a B0 h0 j0).trans hM)
    (j : Fin ((splitV_plus L a B1).k + (splitV_minus L a B0).k))

def splitUDemMap {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m r : ℕ} (a : Fin 2) (sup1 : (G6 d hd φ).E → ℕ)
    (i' : ∀ v : Fin 6, LocalDem (Fin 6) (D_top m (2 ^ m) r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → Fin (2 ^ m)) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_top m (2 ^ m) r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) →
      LocalDem (Fin 6) (D_mid m (2 ^ m) a r) v :=
  fun v xd z1 q hq =>
    if hqAV : q = pairAV a then
      if hvA : v = siteA a then
        Fin.cast (by simp [D_mid, hqAV]) (i' v xd z1)
      else
        Fin.cast (by simp [D_mid, hqAV])
          (readPairDem xd pairUV (by
            have hvV : v = siteV := (pairAV_mem_iff a v).mp (hqAV ▸ hq) |>.resolve_left hvA
            exact hvV ▸ pairUV_mem_right) m (by simp [D_top]))
    else if hqAA : q = pairAA then
      let split := finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem xd pairAA (hqAA ▸ hq) (2 ^ m * (r + 1))
          (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ]))
      Fin.cast (by simp [D_mid, hqAA, pairAA_ne_pairAV a]) split.1
    else if hqBB : q = pairBB then
      Fin.cast (by simp [D_mid, hqBB, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
        (readPairDem xd pairBB (hqBB ▸ hq) (2 ^ m)
          (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm]))
    else mkZeroFin _

noncomputable def splitUDemGlobal {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (a : Fin 2)
    (sup1 : (G6 d hd φ).E → ℕ)
    (i' : ∀ v : Fin 6, LocalDem (Fin 6) (D_top m (2 ^ m) r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → Fin (2 ^ m))
    (x : DemAssign (Fin 6) (D_top m (2 ^ m) r))
    (z1 : (e : (G6 d hd φ).E) → Fin (2 ^ sup1 e)) :
    DemAssign (Fin 6) (D_mid m (2 ^ m) a r) :=
  fun q v hv => splitUDemMap a sup1 i' v (fun p hp => x p v hp) (fun e _ => z1 e) q hv

theorem splitU_wrap_eval {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m r w0 w1 : ℕ} (a : Fin 2)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) a r)) (hB : ImplementsMid a F B)
    (locA0 : LocalDem (Fin 6) (D_top m (2 ^ m) r) (siteA 0) →
      Fin (2 ^ w0) → ZMod 2)
    (locA1 : LocalDem (Fin 6) (D_top m (2 ^ m) r) (siteA 1) →
      Fin (2 ^ w1) → ZMod 2)
    (locU : LocalDem (Fin 6) (D_top m (2 ^ m) r) siteU →
      Fin (2 ^ w0) → Fin (2 ^ w1) → ZMod 2)
    (i' : ∀ v : Fin 6, LocalDem (Fin 6) (D_top m (2 ^ m) r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supTwoEdges (G := G6 d hd φ) (pairAU 0) (pairAU 1) w0 w1 e)) →
      Fin (2 ^ m))
    (x : DemAssign (Fin 6) (D_top m (2 ^ m) r)) :
    let e0 : (G6 d hd φ).E := pairAU 0
    let e1 : (G6 d hd φ).E := pairAU 1
    let sup1 : (G6 d hd φ).E → ℕ := supTwoEdges e0 e1 w0 w1
    let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_top m (2 ^ m) r) v →
        ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
      fun v xd z1 =>
        if h0 : v = siteA 0 then
          locA0 (h0 ▸ xd)
            (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
              (z1 e0 (h0 ▸ pairAU_mem_left 0)))
        else if h1 : v = siteA 1 then
          locA1 (h1 ▸ xd)
            (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairAU_ne w0 w1))
              (z1 e1 (h1 ▸ pairAU_mem_left 1)))
        else if hu : v = siteU then
          locU (hu ▸ xd)
            (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
              (z1 e0 (hu ▸ pairAU_mem_right 0)))
            (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairAU_ne w0 w1))
              (z1 e1 (hu ▸ pairAU_mem_right 1)))
        else 1
    let γ₀ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
        (x pairBB (siteB 0) pairBB_mem_left)
    let γ₁ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
        (x pairBB (siteB 1) pairBB_mem_right)
    let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
        (x pairAA (siteA 0) pairAA_mem_left))
    let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
        (x pairAA (siteA 1) pairAA_mem_right))
    (wrapBundle B sup1 gLoc (splitUDemMap a sup1 i')).eval x =
      (if γ₀ = γ₁ then 1 else 0) *
      ∑ z : Fin (2 ^ w0) × Fin (2 ^ w1),
        locA0 (fun p hp => x p (siteA 0) hp) z.1 *
        locA1 (fun p hp => x p (siteA 1) hp) z.2 *
        locU (fun p hp => x p siteU hp) z.1 z.2 *
        F (let z1 := (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairAU_ne w0 w1).symm z;
            i' (siteA a) (fun p hp => x p (siteA a) hp) (fun e _ => z1 e))
          (Fin.cast (by simp [D_top]) (x pairUV siteV pairUV_mem_right))
          sα.1 sβ.1 := by
  intro e0 e1 sup1 gLoc γ₀ γ₁ sα sβ
  rw [wrapBundle_eval B sup1 gLoc (splitUDemMap a sup1 i') x
    (splitUDemGlobal a sup1 i' x) (fun _ _ _ _ => rfl), Finset.mul_sum]
  refine Fintype.sum_equiv
    (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairAU_ne w0 w1) _ _ fun z1 => ?_
  have hprod : (∏ v : Fin 6, gLoc v (fun p hv => x p v hv) (fun e _ => z1 e)) =
      locA0 (fun p hp => x p (siteA 0) hp)
        (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairAU_ne w0 w1 z1).1 *
      locA1 (fun p hp => x p (siteA 1) hp)
        (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairAU_ne w0 w1 z1).2 *
      locU (fun p hp => x p siteU hp)
        (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairAU_ne w0 w1 z1).1
        (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairAU_ne w0 w1 z1).2 := by
    have h6 : (Finset.univ : Finset (Fin 6)) =
        {siteA 0, siteA 1, siteU, siteB 0, siteB 1, siteV} := by decide
    rw [h6, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [gLoc]
    rw [dif_pos rfl,
      dif_neg (by decide : siteA 1 ≠ siteA 0), dif_pos rfl,
      dif_neg (by decide : siteU ≠ siteA 0),
      dif_neg (by decide : siteU ≠ siteA 1), dif_pos rfl,
      dif_neg (by decide : siteB 0 ≠ siteA 0),
      dif_neg (by decide : siteB 0 ≠ siteA 1),
      dif_neg (by decide : siteB 0 ≠ siteU),
      dif_neg (by decide : siteB 1 ≠ siteA 0),
      dif_neg (by decide : siteB 1 ≠ siteA 1),
      dif_neg (by decide : siteB 1 ≠ siteU),
      dif_neg (by decide : siteV ≠ siteA 0),
      dif_neg (by decide : siteV ≠ siteA 1),
      dif_neg (by decide : siteV ≠ siteU),
      mul_one, mul_one, mul_one, mul_assoc]
    rfl
  rw [hprod, hB (splitUDemGlobal a sup1 i' x z1)]
  have hz : (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairAU_ne w0 w1).symm
      (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairAU_ne w0 w1 z1) = z1 :=
    (twoEdgeSupEquiv (G := G6 d hd φ) e0 e1 pairAU_ne w0 w1).left_inv z1
  rw [hz]
  have hB0 : Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
      (splitUDemGlobal a sup1 i' x z1 pairBB (siteB 0) pairBB_mem_left) = γ₀ := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitUDemGlobal, splitUDemMap, readPairDem]
    rw [dif_neg (pairBB_ne_pairAV a), dif_neg pairAA_ne_pairBB.symm, dif_pos rfl,
      Fin.val_cast, Fin.val_cast]
  have hB1 : Fin.cast (by simp [D_mid, pairAA_ne_pairBB.symm, pairBB_ne_pairAV a])
      (splitUDemGlobal a sup1 i' x z1 pairBB (siteB 1) pairBB_mem_right) = γ₁ := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitUDemGlobal, splitUDemMap, readPairDem]
    rw [dif_neg (pairBB_ne_pairAV a), dif_neg pairAA_ne_pairBB.symm, dif_pos rfl,
      Fin.val_cast, Fin.val_cast]
  have hA : Fin.cast (by simp [D_mid])
      (splitUDemGlobal a sup1 i' x z1 (pairAV a) (siteA a) (pairAV_mem_left a)) =
      i' (siteA a) (fun p hp => x p (siteA a) hp) (fun e _ => z1 e) := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitUDemGlobal, splitUDemMap]
    rw [dif_pos rfl, dif_pos rfl, Fin.val_cast]
  have hV : Fin.cast (by simp [D_mid])
      (splitUDemGlobal a sup1 i' x z1 (pairAV a) siteV (pairAV_mem_right a)) =
      (Fin.cast (by simp [D_top]) (x pairUV siteV pairUV_mem_right) : Fin (2 ^ m)) := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitUDemGlobal, splitUDemMap, readPairDem]
    rw [dif_pos rfl, dif_neg (siteA_ne_siteV a).symm]
    simp only [Fin.val_cast]
  have hA0 : Fin.cast (by simp [D_mid, pairAA_ne_pairAV a])
      (splitUDemGlobal a sup1 i' x z1 pairAA (siteA 0) pairAA_mem_left) = sα.1 := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitUDemGlobal, splitUDemMap, readPairDem]
    rw [dif_neg (pairAA_ne_pairAV a), dif_pos rfl, Fin.val_cast]
  have hA1 : Fin.cast (by simp [D_mid, pairAA_ne_pairAV a])
      (splitUDemGlobal a sup1 i' x z1 pairAA (siteA 1) pairAA_mem_right) = sβ.1 := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp only [splitUDemGlobal, splitUDemMap, readPairDem]
    rw [dif_neg (pairAA_ne_pairAV a), dif_pos rfl, Fin.val_cast]
  rw [hB0, hB1, hA, hV, hA0, hA1]
  ring

noncomputable def splitU_plus_locA0 {m r : ℕ}
    (xd : LocalDem (Fin 6) (D_top m (2 ^ m) r) (siteA 0)) (z0 : Fin (2 ^ (2 ^ m))) : ZMod 2 :=
  let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_left (2 ^ m * (r + 1))
      (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ]))).2
  if z0 = α_new then 1 else 0

noncomputable def splitU_plus_locA1 {m r : ℕ} (L : LevelEnc m)
    (xd : LocalDem (Fin 6) (D_top m (2 ^ m) r) (siteA 1))
    (z1 : Fin (2 ^ (L.Wp + (2 ^ m - L.W0)))) : ZMod 2 :=
  let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_right (2 ^ m * (r + 1))
      (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ]))).2
  let qβ := splitQBits L β_new
  let zp := finPowAddEquiv L.Wp (2 ^ m - L.W0) z1
  if zp.2 = qβ.2 then
    if plusGammaExists L zp.1 qβ.1 = true then 1 else 0
  else 0

noncomputable def splitU_plus_locU {m r : ℕ} (L : LevelEnc m)
    (xd : LocalDem (Fin 6) (D_top m (2 ^ m) r) siteU)
    (z0 : Fin (2 ^ (2 ^ m))) (z1 : Fin (2 ^ (L.Wp + (2 ^ m - L.W0)))) : ZMod 2 :=
  let i := readPairDem xd pairUV pairUV_mem_left m (by simp [D_top])
  let qα := splitQBits L z0
  let zp := finPowAddEquiv L.Wp (2 ^ m - L.W0) z1
  if hi : i.val ∉ (L.enc0 qα.1).1 then
    if zp.2 = qα.2 then
      if zp.1 = L.encP ⟨insert i.val (L.enc0 qα.1).1,
          insert_cardSub_of_notMem i.isLt (L.enc0 qα.1).2 hi⟩ then 1 else 0
    else 0
  else 0

noncomputable def splitU_plus_i' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_top m (2 ^ m) r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supTwoEdges (G := G6 d hd φ)
          (pairAU 0) (pairAU 1) (2 ^ m) (L.Wp + (2 ^ m - L.W0)) e)) →
      Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv1 : v = siteA 1 then
      let e0 : (G6 d hd φ).E := pairAU 0
      let e1 : (G6 d hd φ).E := pairAU 1
      let z := Fin.cast (congrArg (2 ^ ·)
          (supTwoEdges_right e0 e1 pairAU_ne (2 ^ m) (L.Wp + (2 ^ m - L.W0))))
        (z1 e1 (hv1 ▸ pairAU_mem_left 1))
      let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem (hv1 ▸ xd) pairAA pairAA_mem_right (2 ^ m * (r + 1))
          (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ]))).2
      let qβ := splitQBits L β_new
      let zp := finPowAddEquiv L.Wp (2 ^ m - L.W0) z
      plusGammaWitness L zp.1 qβ.1
    else mkZeroFin m

noncomputable def splitU_plus {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m)
    (B1 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 1 r)) :
    TermsBundle (G6 d hd φ) (D_top m (2 ^ m) r) :=
  let e0 : (G6 d hd φ).E := pairAU 0
  let e1 : (G6 d hd φ).E := pairAU 1
  let w0 := 2 ^ m
  let w1 := L.Wp + (2 ^ m - L.W0)
  let sup1 : (G6 d hd φ).E → ℕ := supTwoEdges e0 e1 w0 w1
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_top m (2 ^ m) r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if h0 : v = siteA 0 then
        splitU_plus_locA0 (h0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
            (z1 e0 (h0 ▸ pairAU_mem_left 0)))
      else if h1 : v = siteA 1 then
        splitU_plus_locA1 L (h1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairAU_ne w0 w1))
            (z1 e1 (h1 ▸ pairAU_mem_left 1)))
      else if hu : v = siteU then
        splitU_plus_locU L (hu ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
            (z1 e0 (hu ▸ pairAU_mem_right 0)))
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairAU_ne w0 w1))
            (z1 e1 (hu ▸ pairAU_mem_right 1)))
      else 1
  wrapBundle B1 sup1 gLoc (splitUDemMap 1 sup1 (splitU_plus_i' L))

theorem splitU_plus_eval {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B1 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 1 r)) (hB1 : ImplementsMid 1 F B1)
    (x : DemAssign (Fin 6) (D_top m (2 ^ m) r)) :
    let γ₀ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
        (x pairBB (siteB 0) pairBB_mem_left)
    let γ₁ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
        (x pairBB (siteB 1) pairBB_mem_right)
    let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
        (x pairAA (siteA 0) pairAA_mem_left))
    let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
        (x pairAA (siteA 1) pairAA_mem_right))
    let i : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteU pairUV_mem_left)
    let j : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteV pairUV_mem_right)
    let qα := splitQBits L sα.2
    let qβ := splitQBits L sβ.2
    (splitU_plus L B1).eval x =
      (if γ₀ = γ₁ then 1 else 0) *
      (if qα.2 = qβ.2 then
        ∑ i' : Fin (2 ^ m),
          plusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 * F i' j sα.1 sβ.1
      else 0) := by
  intro γ₀ γ₁ sα sβ i j qα qβ
  refine (splitU_wrap_eval 1 B1 hB1 splitU_plus_locA0 (splitU_plus_locA1 L)
    (splitU_plus_locU L) (splitU_plus_i' L) x).trans ?_
  congr 1
  by_cases hi : i.val ∉ (L.enc0 qα.1).1
  · let g0 := L.encP ⟨insert i.val (L.enc0 qα.1).1,
        insert_cardSub_of_notMem i.isLt (L.enc0 qα.1).2 hi⟩
    let z1_0 := (finPowAddEquiv L.Wp (2 ^ m - L.W0)).symm (g0, qα.2)
    rw [Finset.sum_eq_single (sα.2, z1_0)]
    · have hA0 : splitU_plus_locA0 (fun p hp => x p (siteA 0) hp) sα.2 = 1 := by
        dsimp only [splitU_plus_locA0, readPairDem]
        exact if_pos rfl
      have hU : splitU_plus_locU L (fun p hp => x p siteU hp) sα.2 z1_0 = 1 := by
        dsimp only [splitU_plus_locU, readPairDem]
        rw [dif_pos hi]
        have hz : finPowAddEquiv L.Wp (2 ^ m - L.W0) z1_0 = (g0, qα.2) :=
          (finPowAddEquiv L.Wp (2 ^ m - L.W0)).apply_symm_apply _
        rw [hz, if_pos rfl, if_pos rfl]
      rw [hA0, hU, one_mul, mul_one]
      have hz1 : finPowAddEquiv L.Wp (2 ^ m - L.W0) z1_0 = (g0, qα.2) :=
        (finPowAddEquiv L.Wp (2 ^ m - L.W0)).apply_symm_apply _
      have hi'_eq : (splitU_plus_i' L (siteA 1) (fun p hp => x p (siteA 1) hp) fun e _ =>
          (twoEdgeSupEquiv (G := G6 d hd φ) (pairAU 0) (pairAU 1) pairAU_ne
            (2 ^ m) (L.Wp + (2 ^ m - L.W0))).symm (sα.2, z1_0) e) =
          plusGammaWitness L g0 qβ.1 := by
        dsimp only [splitU_plus_i']
        rw [dif_pos rfl]
        have hrr : Fin.cast (congrArg (2 ^ ·)
            (supTwoEdges_right (G := G6 d hd φ) (pairAU 0) (pairAU 1) pairAU_ne
              (2 ^ m) (L.Wp + (2 ^ m - L.W0))))
            ((twoEdgeSupEquiv (G := G6 d hd φ) (pairAU 0) (pairAU 1) pairAU_ne
              (2 ^ m) (L.Wp + (2 ^ m - L.W0))).symm (sα.2, z1_0) (pairAU 1)) = z1_0 :=
          twoEdgeSupEquiv_symm_right _ _ pairAU_ne _ _ (sα.2, z1_0)
        rw [hrr, hz1]
      rw [hi'_eq]
      dsimp only [splitU_plus_locA1, readPairDem]
      rw [hz1]
      change (if qα.2 = qβ.2 then if plusGammaExists L g0 qβ.1 = true then 1 else 0 else 0) *
          F (plusGammaWitness L g0 qβ.1) j sα.1 sβ.1 = _
      by_cases hpad : qα.2 = qβ.2
      · rw [if_pos hpad, if_pos hpad]
        by_cases hex : plusGammaExists L g0 qβ.1 = true
        · rw [if_pos hex, one_mul]
          obtain ⟨⟨hi'_not, hm'⟩, hg'⟩ := plusGammaWitness_spec L hex
          let i' := plusGammaWitness L g0 qβ.1
          have hins : insert i.val (L.enc0 qα.1).1 = insert i'.val (L.enc0 qβ.1).1 :=
            congrArg Subtype.val (L.encP_inj (hg'.symm))
          rw [Finset.sum_eq_single i']
          · have hp : plusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 1 :=
              if_pos ⟨hi, hi'_not, hins⟩
            rw [hp, one_mul]
          · intro i2 _ hi2
            have hp0 : plusOp i.val i2.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
              dsimp only [plusOp]
              refine if_neg fun ⟨_, hi2_not, heq2⟩ => hi2 (Fin.ext ?_)
              have h2eq : i2.val ∈ insert i'.val (L.enc0 qβ.1).1 := by
                rw [← heq2.symm.trans hins]; exact Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp h2eq with hieq | hi2_in
              · exact hieq
              · exact absurd hi2_in hi2_not
            rw [hp0, zero_mul]
          · intro hi'; exact absurd (Finset.mem_univ _) hi'
        · rw [if_neg hex, zero_mul]
          refine (Finset.sum_eq_zero fun i2 _ => ?_).symm
          have hp0 : plusOp i.val i2.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
            dsimp only [plusOp]
            refine if_neg fun ⟨_, hi2_not, heq2⟩ => ?_
            have hm2 := insert_cardSub_of_notMem i2.isLt (L.enc0 qβ.1).2 hi2_not
            have hsub : (⟨insert i2.val (L.enc0 qβ.1).1, hm2⟩ :
                {S : Finset ℕ // S ∈ cardSub (2 ^ m) (L.b + 1)}) =
                ⟨insert i.val (L.enc0 qα.1).1,
                  insert_cardSub_of_notMem i.isLt (L.enc0 qα.1).2 hi⟩ :=
              Subtype.ext heq2.symm
            have hg2 : L.encP ⟨insert i2.val (L.enc0 qβ.1).1, hm2⟩ = g0 :=
              congrArg L.encP hsub
            exact absurd (plusGammaWitness_eq L hi2_not hm2 hg2).1 hex
          rw [hp0, zero_mul]
      · rw [if_neg hpad, if_neg hpad, zero_mul]
    · intro z _ hz
      by_cases hz0 : z.1 = sα.2
      · have hz1 : z.2 ≠ z1_0 := fun h => hz (Prod.ext hz0 h)
        have hU : splitU_plus_locU L (fun p hp => x p siteU hp) z.1 z.2 = 0 := by
          dsimp only [splitU_plus_locU, readPairDem]
          rw [hz0, dif_pos hi]
          by_cases h2 : (finPowAddEquiv L.Wp (2 ^ m - L.W0) z.2).2 = qα.2
          · have h1 : (finPowAddEquiv L.Wp (2 ^ m - L.W0) z.2).1 ≠ g0 := by
              intro heq
              apply hz1
              apply (finPowAddEquiv L.Wp (2 ^ m - L.W0)).injective
              rw [(finPowAddEquiv L.Wp (2 ^ m - L.W0)).apply_symm_apply]
              exact Prod.ext heq h2
            rw [if_pos h2, if_neg h1]
          · rw [if_neg h2]
        rw [hU, mul_zero, zero_mul]
      · have hA0 : splitU_plus_locA0 (fun p hp => x p (siteA 0) hp) z.1 = 0 := by
          dsimp only [splitU_plus_locA0, readPairDem]
          exact if_neg hz0
        rw [hA0, zero_mul, zero_mul, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ _) hz
  · rw [Finset.sum_eq_zero fun z _ => by
      by_cases hz0 : z.1 = sα.2
      · have hU : splitU_plus_locU L (fun p hp => x p siteU hp) z.1 z.2 = 0 := by
          dsimp only [splitU_plus_locU]
          rw [hz0]
          exact dif_neg hi
        rw [hU, mul_zero, zero_mul]
      · have hA0 : splitU_plus_locA0 (fun p hp => x p (siteA 0) hp) z.1 = 0 := by
          dsimp only [splitU_plus_locA0, readPairDem]
          exact if_neg hz0
        rw [hA0, zero_mul, zero_mul, zero_mul]]
    split_ifs
    · refine (Finset.sum_eq_zero fun i2 _ => ?_).symm
      have hp0 : plusOp i.val i2.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
        dsimp only [plusOp]
        exact if_neg fun h => hi h.1
      rw [hp0, zero_mul]
    · rfl

theorem splitU_plus_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m)
    (B1 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 1 r)) {M : ℝ} (hB1 : BundlePriceLe B1 M) :
    BundlePriceLe (splitU_plus L B1)
      ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairAU 0).1) +
        ((L.Wp + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairAU 1).1) + M) := by
  intro j
  refine wrapBundle_price_le B1 _ _ _ ?_ hB1 j
  let e0 : (G6 d hd φ).E := pairAU 0
  let e1 : (G6 d hd φ).E := pairAU 1
  change (∑ e : (G6 d hd φ).E, (G6 d hd φ).price e *
      (supTwoEdges e0 e1 (2 ^ m) (L.Wp + (2 ^ m - L.W0)) e : ℝ)) ≤ _
  rw [sum_supTwoEdges e0 e1 pairAU_ne]
  dsimp only [e0, e1, G6, completeSupplyGraph]
  push_cast
  exact le_of_eq (by ring)

noncomputable def splitU_minus_locA0 {m r : ℕ} (L : LevelEnc m)
    (xd : LocalDem (Fin 6) (D_top m (2 ^ m) r) (siteA 0))
    (z0 : Fin (2 ^ (L.Wm + (2 ^ m - L.W0)))) : ZMod 2 :=
  let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_left (2 ^ m * (r + 1))
      (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ]))).2
  let qα := splitQBits L α_new
  let zp := finPowAddEquiv L.Wm (2 ^ m - L.W0) z0
  if zp.2 = qα.2 then
    if minusGammaExists L zp.1 qα.1 = true then 1 else 0
  else 0

noncomputable def splitU_minus_locA1 {m r : ℕ}
    (xd : LocalDem (Fin 6) (D_top m (2 ^ m) r) (siteA 1)) (z1 : Fin (2 ^ (2 ^ m))) : ZMod 2 :=
  let β_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (readPairDem xd pairAA pairAA_mem_right (2 ^ m * (r + 1))
      (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ]))).2
  if z1 = β_new then 1 else 0

noncomputable def splitU_minus_locU {m r : ℕ} (L : LevelEnc m)
    (xd : LocalDem (Fin 6) (D_top m (2 ^ m) r) siteU)
    (z0 : Fin (2 ^ (L.Wm + (2 ^ m - L.W0)))) (z1 : Fin (2 ^ (2 ^ m))) : ZMod 2 :=
  let i := readPairDem xd pairUV pairUV_mem_left m (by simp [D_top])
  let qβ := splitQBits L z1
  let zp := finPowAddEquiv L.Wm (2 ^ m - L.W0) z0
  if hi : i.val ∈ (L.enc0 qβ.1).1 then
    if zp.2 = qβ.2 then
      if zp.1 = L.encM ⟨(L.enc0 qβ.1).1.erase i.val,
          erase_cardSub_of_mem (L.enc0 qβ.1).2 hi⟩ then 1 else 0
    else 0
  else 0

noncomputable def splitU_minus_i' {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m) :
    ∀ v : Fin 6, LocalDem (Fin 6) (D_top m (2 ^ m) r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e →
        Fin (2 ^ supTwoEdges (G := G6 d hd φ)
          (pairAU 0) (pairAU 1) (L.Wm + (2 ^ m - L.W0)) (2 ^ m) e)) →
      Fin (2 ^ m) :=
  fun v xd z1 =>
    if hv0 : v = siteA 0 then
      let e0 : (G6 d hd φ).E := pairAU 0
      let e1 : (G6 d hd φ).E := pairAU 1
      let z := Fin.cast (congrArg (2 ^ ·)
          (supTwoEdges_left e0 e1 (L.Wm + (2 ^ m - L.W0)) (2 ^ m)))
        (z1 e0 (hv0 ▸ pairAU_mem_left 0))
      let α_new := (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (readPairDem (hv0 ▸ xd) pairAA pairAA_mem_left (2 ^ m * (r + 1))
          (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ]))).2
      let qα := splitQBits L α_new
      let zp := finPowAddEquiv L.Wm (2 ^ m - L.W0) z
      minusGammaWitness L zp.1 qα.1
    else mkZeroFin m

noncomputable def splitU_minus {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m)
    (B0 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 0 r)) :
    TermsBundle (G6 d hd φ) (D_top m (2 ^ m) r) :=
  let e0 : (G6 d hd φ).E := pairAU 0
  let e1 : (G6 d hd φ).E := pairAU 1
  let w0 := L.Wm + (2 ^ m - L.W0)
  let w1 := 2 ^ m
  let sup1 : (G6 d hd φ).E → ℕ := supTwoEdges e0 e1 w0 w1
  let gLoc : ∀ v : Fin 6, LocalDem (Fin 6) (D_top m (2 ^ m) r) v →
      ((e : (G6 d hd φ).E) → v ∈ (G6 d hd φ).ends e → Fin (2 ^ sup1 e)) → ZMod 2 :=
    fun v xd z1 =>
      if h0 : v = siteA 0 then
        splitU_minus_locA0 L (h0 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
            (z1 e0 (h0 ▸ pairAU_mem_left 0)))
      else if h1 : v = siteA 1 then
        splitU_minus_locA1 (h1 ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairAU_ne w0 w1))
            (z1 e1 (h1 ▸ pairAU_mem_left 1)))
      else if hu : v = siteU then
        splitU_minus_locU L (hu ▸ xd)
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_left e0 e1 w0 w1))
            (z1 e0 (hu ▸ pairAU_mem_right 0)))
          (Fin.cast (congrArg (2 ^ ·) (supTwoEdges_right e0 e1 pairAU_ne w0 w1))
            (z1 e1 (hu ▸ pairAU_mem_right 1)))
      else 1
  wrapBundle B0 sup1 gLoc (splitUDemMap 0 sup1 (splitU_minus_i' L))

theorem splitU_minus_eval {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B0 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 0 r)) (hB0 : ImplementsMid 0 F B0)
    (x : DemAssign (Fin 6) (D_top m (2 ^ m) r)) :
    let γ₀ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
        (x pairBB (siteB 0) pairBB_mem_left)
    let γ₁ : Fin (2 ^ (2 ^ m)) :=
      Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
        (x pairBB (siteB 1) pairBB_mem_right)
    let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
        (x pairAA (siteA 0) pairAA_mem_left))
    let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
        (x pairAA (siteA 1) pairAA_mem_right))
    let i : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteU pairUV_mem_left)
    let j : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteV pairUV_mem_right)
    let qα := splitQBits L sα.2
    let qβ := splitQBits L sβ.2
    (splitU_minus L B0).eval x =
      (if γ₀ = γ₁ then 1 else 0) *
      (if qα.2 = qβ.2 then
        ∑ i' : Fin (2 ^ m),
          minusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 * F i' j sα.1 sβ.1
      else 0) := by
  intro γ₀ γ₁ sα sβ i j qα qβ
  refine (splitU_wrap_eval 0 B0 hB0 (splitU_minus_locA0 L) splitU_minus_locA1
    (splitU_minus_locU L) (splitU_minus_i' L) x).trans ?_
  congr 1
  by_cases hi : i.val ∈ (L.enc0 qβ.1).1
  · let g0 := L.encM ⟨(L.enc0 qβ.1).1.erase i.val,
        erase_cardSub_of_mem (L.enc0 qβ.1).2 hi⟩
    let z0_0 := (finPowAddEquiv L.Wm (2 ^ m - L.W0)).symm (g0, qβ.2)
    rw [Finset.sum_eq_single (z0_0, sβ.2)]
    · have hA1 : splitU_minus_locA1 (fun p hp => x p (siteA 1) hp) sβ.2 = 1 := by
        dsimp only [splitU_minus_locA1, readPairDem]
        exact if_pos rfl
      have hU : splitU_minus_locU L (fun p hp => x p siteU hp) z0_0 sβ.2 = 1 := by
        dsimp only [splitU_minus_locU, readPairDem]
        rw [dif_pos hi]
        have hz : finPowAddEquiv L.Wm (2 ^ m - L.W0) z0_0 = (g0, qβ.2) :=
          (finPowAddEquiv L.Wm (2 ^ m - L.W0)).apply_symm_apply _
        rw [hz, if_pos rfl, if_pos rfl]
      rw [hA1, hU, mul_one, mul_one]
      have hz0 : finPowAddEquiv L.Wm (2 ^ m - L.W0) z0_0 = (g0, qβ.2) :=
        (finPowAddEquiv L.Wm (2 ^ m - L.W0)).apply_symm_apply _
      have hi'_eq : (splitU_minus_i' L (siteA 0) (fun p hp => x p (siteA 0) hp) fun e _ =>
          (twoEdgeSupEquiv (G := G6 d hd φ) (pairAU 0) (pairAU 1) pairAU_ne
            (L.Wm + (2 ^ m - L.W0)) (2 ^ m)).symm (z0_0, sβ.2) e) =
          minusGammaWitness L g0 qα.1 := by
        dsimp only [splitU_minus_i']
        rw [dif_pos rfl]
        have hll : Fin.cast (congrArg (2 ^ ·)
            (supTwoEdges_left (G := G6 d hd φ) (pairAU 0) (pairAU 1)
              (L.Wm + (2 ^ m - L.W0)) (2 ^ m)))
            ((twoEdgeSupEquiv (G := G6 d hd φ) (pairAU 0) (pairAU 1) pairAU_ne
              (L.Wm + (2 ^ m - L.W0)) (2 ^ m)).symm (z0_0, sβ.2) (pairAU 0)) = z0_0 :=
          twoEdgeSupEquiv_symm_left _ _ pairAU_ne _ _ (z0_0, sβ.2)
        rw [hll, hz0]
      rw [hi'_eq]
      dsimp only [splitU_minus_locA0, readPairDem]
      rw [hz0]
      change (if qβ.2 = qα.2 then if minusGammaExists L g0 qα.1 = true then 1 else 0 else 0) *
          F (minusGammaWitness L g0 qα.1) j sα.1 sβ.1 = _
      by_cases hpad : qα.2 = qβ.2
      · rw [if_pos hpad.symm, if_pos hpad]
        by_cases hex : minusGammaExists L g0 qα.1 = true
        · rw [if_pos hex, one_mul]
          obtain ⟨⟨hi'_mem, hm'⟩, hg'⟩ := minusGammaWitness_spec L hex
          let i' := minusGammaWitness L g0 qα.1
          have her : (L.enc0 qβ.1).1.erase i.val = (L.enc0 qα.1).1.erase i'.val :=
            congrArg Subtype.val (L.encM_inj (hg'.symm))
          rw [Finset.sum_eq_single i']
          · have hm : minusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 1 :=
              if_pos ⟨hi'_mem, hi, her.symm⟩
            rw [hm, one_mul]
          · intro i2 _ hi2
            have hm0 : minusOp i.val i2.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
              dsimp only [minusOp]
              refine if_neg fun ⟨hi2_mem, _, heq2⟩ => hi2 (Fin.ext ?_)
              have hsub : (L.enc0 qα.1).1.erase i2.val = (L.enc0 qα.1).1.erase i'.val :=
                heq2.trans her
              have hi2_not : i2.val ∉ (L.enc0 qα.1).1.erase i'.val :=
                hsub ▸ Finset.notMem_erase i2.val (L.enc0 qα.1).1
              by_contra hne
              exact hi2_not (Finset.mem_erase.mpr ⟨hne, hi2_mem⟩)
            rw [hm0, zero_mul]
          · intro hi'; exact absurd (Finset.mem_univ _) hi'
        · rw [if_neg hex, zero_mul]
          refine (Finset.sum_eq_zero fun i2 _ => ?_).symm
          have hm0 : minusOp i.val i2.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
            dsimp only [minusOp]
            refine if_neg fun ⟨hi2_mem, _, heq2⟩ => ?_
            have hm2 := erase_cardSub_of_mem (L.enc0 qα.1).2 hi2_mem
            have hsub : (⟨(L.enc0 qα.1).1.erase i2.val, hm2⟩ :
                {S : Finset ℕ // S ∈ cardSub (2 ^ m) (L.b - 1)}) =
                ⟨(L.enc0 qβ.1).1.erase i.val,
                  erase_cardSub_of_mem (L.enc0 qβ.1).2 hi⟩ :=
              Subtype.ext heq2
            have hg2 : L.encM ⟨(L.enc0 qα.1).1.erase i2.val, hm2⟩ = g0 :=
              congrArg L.encM hsub
            exact absurd (minusGammaWitness_eq L hi2_mem hm2 hg2).1 hex
          rw [hm0, zero_mul]
      · rw [if_neg (Ne.symm hpad), if_neg hpad, zero_mul]
    · intro z _ hz
      by_cases hz1 : z.2 = sβ.2
      · have hz0 : z.1 ≠ z0_0 := fun h => hz (Prod.ext h hz1)
        have hU : splitU_minus_locU L (fun p hp => x p siteU hp) z.1 z.2 = 0 := by
          dsimp only [splitU_minus_locU, readPairDem]
          rw [hz1, dif_pos hi]
          by_cases h2 : (finPowAddEquiv L.Wm (2 ^ m - L.W0) z.1).2 = qβ.2
          · have h1 : (finPowAddEquiv L.Wm (2 ^ m - L.W0) z.1).1 ≠ g0 := by
              intro heq
              apply hz0
              apply (finPowAddEquiv L.Wm (2 ^ m - L.W0)).injective
              rw [(finPowAddEquiv L.Wm (2 ^ m - L.W0)).apply_symm_apply]
              exact Prod.ext heq h2
            rw [if_pos h2, if_neg h1]
          · rw [if_neg h2]
        rw [hU, mul_zero, zero_mul]
      · have hA1 : splitU_minus_locA1 (fun p hp => x p (siteA 1) hp) z.2 = 0 := by
          dsimp only [splitU_minus_locA1, readPairDem]
          exact if_neg hz1
        rw [hA1, mul_zero, zero_mul, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ _) hz
  · rw [Finset.sum_eq_zero fun z _ => by
      by_cases hz1 : z.2 = sβ.2
      · have hU : splitU_minus_locU L (fun p hp => x p siteU hp) z.1 z.2 = 0 := by
          dsimp only [splitU_minus_locU]
          rw [hz1]
          exact dif_neg hi
        rw [hU, mul_zero, zero_mul]
      · have hA1 : splitU_minus_locA1 (fun p hp => x p (siteA 1) hp) z.2 = 0 := by
          dsimp only [splitU_minus_locA1, readPairDem]
          exact if_neg hz1
        rw [hA1, mul_zero, zero_mul, zero_mul]]
    split_ifs
    · refine (Finset.sum_eq_zero fun i2 _ => ?_).symm
      have hm0 : minusOp i.val i2.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 = 0 := by
        dsimp only [minusOp]
        exact if_neg fun h => hi h.2.1
      rw [hm0, zero_mul]
    · rfl

theorem splitU_minus_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m)
    (B0 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 0 r)) {M : ℝ} (hB0 : BundlePriceLe B0 M) :
    BundlePriceLe (splitU_minus L B0)
      (((L.Wm + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairAU 0).1) +
        (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairAU 1).1) + M) := by
  intro j
  refine wrapBundle_price_le B0 _ _ _ ?_ hB0 j
  let e0 : (G6 d hd φ).E := pairAU 0
  let e1 : (G6 d hd φ).E := pairAU 1
  change (∑ e : (G6 d hd φ).E, (G6 d hd φ).price e *
      (supTwoEdges e0 e1 (L.Wm + (2 ^ m - L.W0)) (2 ^ m) e : ℝ)) ≤ _
  rw [sum_supTwoEdges e0 e1 pairAU_ne]
  dsimp only [e0, e1, G6, completeSupplyGraph]
  push_cast
  exact le_of_eq (by ring)

noncomputable def splitU {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m)
    (B0 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 0 r))
    (B1 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 1 r)) :
    TermsBundle (G6 d hd φ) (D_top m (2 ^ m) r) :=
  (splitU_plus L B1).add (splitU_minus L B0)

theorem splitU_impl {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B0 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 0 r)) (hB0 : ImplementsMid 0 F B0)
    (B1 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 1 r)) (hB1 : ImplementsMid 1 F B1) :
    ImplementsTop F (splitU L B0 B1) := by
  intro x
  rw [splitU, TermsBundle.add_eval, splitU_plus_eval L B1 hB1 x,
    splitU_minus_eval L B0 hB0 x, ← mul_add]
  dsimp only
  rw [mul_assoc]
  congr 1
  set sα := finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
      (x pairAA (siteA 0) pairAA_mem_left))
  set sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m)
    (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
      (x pairAA (siteA 1) pairAA_mem_right))
  set i : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteU pairUV_mem_left)
  set j : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteV pairUV_mem_right)
  set qα := splitQBits L sα.2
  set qβ := splitQBits L sβ.2
  by_cases hpad : qα.2 = qβ.2
  · simp_rw [if_pos hpad]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i' : Fin (2 ^ m),
        (plusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 * F i' j sα.1 sβ.1 +
          minusOp i.val i'.val (L.enc0 qα.1).1 (L.enc0 qβ.1).1 * F i' j sα.1 sβ.1) =
        (if i = i' ∧ qα.1 = qβ.1 then 1 else 0) * F i' j sα.1 sβ.1 := by
      intro i'
      rw [← add_mul, plusOp_add_minusOp]
      congr 1
      have h1 : (i.val = i'.val ∧ (L.enc0 qα.1).1 = (L.enc0 qβ.1).1) ↔ (i = i' ∧ qα.1 = qβ.1) := by
        constructor
        · rintro ⟨hi, hq⟩; exact ⟨Fin.ext hi, L.enc0_inj (Subtype.ext hq)⟩
        · rintro ⟨rfl, hq⟩; exact ⟨rfl, congrArg (fun x => (L.enc0 x).1) hq⟩
      by_cases h : i.val = i'.val ∧ (L.enc0 qα.1).1 = (L.enc0 qβ.1).1
      · rw [if_pos h, if_pos (h1.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (h1.mpr h'))]
    simp_rw [hpt]
    by_cases h0 : qα.1 = qβ.1
    · have hs : sα.2 = sβ.2 := (splitQBits L).injective (Prod.ext h0 hpad)
      rw [if_pos hs, one_mul, Finset.sum_eq_single i]
      · simp [h0]
      · intro i' _ hi'; simp [hi'.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have hs : sα.2 ≠ sβ.2 := fun h => h0 (congrArg Prod.fst (congrArg (splitQBits L) h))
      rw [if_neg hs, zero_mul]
      simp [h0]
  · simp_rw [if_neg hpad]
    rw [add_zero]
    have hs : sα.2 ≠ sβ.2 := fun h => hpad (congrArg Prod.snd (congrArg (splitQBits L) h))
    rw [if_neg hs, zero_mul]

theorem splitU_price {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (L : LevelEnc m)
    (B0 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 0 r))
    (B1 : TermsBundle (G6 d hd φ) (D_mid m (2 ^ m) 1 r))
    {M0 M1 M : ℝ} (h0 : BundlePriceLe B0 M0) (h1 : BundlePriceLe B1 M1)
    (hP : (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairAU 0).1) +
        ((L.Wp + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairAU 1).1) + M1 ≤ M)
    (hM : ((L.Wm + (2 ^ m - L.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairAU 0).1) +
        (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairAU 1).1) + M0 ≤ M) :
    BundlePriceLe (splitU L B0 B1) M := by
  intro j
  exact Fin.addCases (m := (splitU_plus L B1).k) (n := (splitU_minus L B0).k)
    (fun j1 => by
      have ht : ((splitU L B0 B1).terms (Fin.castAdd _ j1)) =
          (splitU_plus L B1).terms j1 := Fin.append_left _ _ j1
      change (∑ e, (G6 d hd φ).price e *
          (((splitU L B0 B1).terms (Fin.castAdd _ j1)).sup e : ℝ)) ≤ M
      rw [ht]
      exact (splitU_plus_price L B1 h1 j1).trans hP)
    (fun j0 => by
      have ht : ((splitU L B0 B1).terms (Fin.natAdd _ j0)) =
          (splitU_minus L B0).terms j0 := Fin.append_right _ _ j0
      change (∑ e, (G6 d hd φ).price e *
          (((splitU L B0 B1).terms (Fin.natAdd _ j0)).sup e : ℝ)) ≤ M
      rw [ht]
      exact (splitU_minus_price L B0 h0 j0).trans hM)
    (j : Fin ((splitU_plus L B1).k + (splitU_minus L B0).k))

def prefixTail (m r tot : ℕ) (hle : r ≤ tot)
    (x : Fin (2 ^ (2 ^ m * (tot + 1)))) :
    Fin (2 ^ (2 ^ m * r)) × Fin (2 ^ (2 ^ m * (tot + 1 - r))) :=
  finPowAddEquiv (2 ^ m * r) (2 ^ m * (tot + 1 - r))
    (Fin.cast (congrArg (2 ^ ·) (by rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)])) x)

theorem prefixTail_self (m r : ℕ) (x : Fin (2 ^ (2 ^ m * (r + 1)))) :
    let s := finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (congrArg (2 ^ ·) (Nat.mul_succ (2 ^ m) r)) x)
    (prefixTail m r r le_rfl x).1 = s.1 ∧
      (prefixTail m r r le_rfl x).2 =
        Fin.cast (congrArg (2 ^ ·) (by simp)) s.2 := by
  dsimp only [prefixTail, finPowAddEquiv, finProdFinEquiv]
  refine ⟨?_, ?_⟩
  · apply Fin.ext
    simp
  · apply Fin.ext
    simp

theorem prefixTail_step (m r tot : ℕ) (hle : r + 1 ≤ tot)
    (x y : Fin (2 ^ (2 ^ m * (tot + 1)))) :
    let sα := finPowAddEquiv (2 ^ m * r) (2 ^ m) (prefixTail m (r + 1) tot hle x).1
    let sβ := finPowAddEquiv (2 ^ m * r) (2 ^ m) (prefixTail m (r + 1) tot hle y).1
    sα.1 = (prefixTail m r tot (by omega) x).1 ∧
    sβ.1 = (prefixTail m r tot (by omega) y).1 ∧
    ((prefixTail m (r + 1) tot hle x).2 = (prefixTail m (r + 1) tot hle y).2 ∧ sα.2 = sβ.2 ↔
      (prefixTail m r tot (by omega) x).2 = (prefixTail m r tot (by omega) y).2) := by
  have hdiv : ∀ (a b : ℕ) (z : Fin (2 ^ (a + b))),
      ((finPowAddEquiv a b z).1).val = z.val / 2 ^ b := fun a b z => by
    simp only [finPowAddEquiv, finProdFinEquiv, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
      finCongr_apply, Fin.divNat, Fin.val_cast]
  have hmod : ∀ (a b : ℕ) (z : Fin (2 ^ (a + b))),
      ((finPowAddEquiv a b z).2).val = z.val % 2 ^ b := fun a b z => by
    simp only [finPowAddEquiv, finProdFinEquiv, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
      finCongr_apply, Fin.modNat, Fin.val_cast]
  dsimp only [prefixTail]
  set D := 2 ^ (2 ^ m * (tot - r))
  set B := 2 ^ (2 ^ m)
  have hB : 2 ^ (2 ^ m) = B := rfl
  have hDB : 2 ^ (2 ^ m * (tot + 1 - r)) = D * B := by
    have hmul : 2 ^ m * (tot + 1 - r) = 2 ^ m * (tot - r) + 2 ^ m := by
      have hsub : tot + 1 - r = (tot - r) + 1 := by omega
      rw [hsub, Nat.mul_succ]
    rw [hmul, pow_add]
  have hDr : 2 ^ (2 ^ m * (tot + 1 - (r + 1))) = D := by
    have hsub : tot + 1 - (r + 1) = tot - r := by omega
    rw [hsub]
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    simp only [hdiv, Fin.val_cast]
    rw [hDr, hDB, hB, Nat.div_div_eq_div_mul, mul_comm D B]
  · apply Fin.ext
    simp only [hdiv, Fin.val_cast]
    rw [hDr, hDB, hB, Nat.div_div_eq_div_mul, mul_comm D B]
  · simp only [Fin.ext_iff, hmod, hdiv, Fin.val_cast]
    rw [hDr, hDB, hB]
    have hsplit : ∀ z : ℕ, z % (D * B) = D * ((z / D) % B) + z % D := by
      intro z
      have hD_pos : 0 < D := pow_pos (by decide) _
      have hB_pos : 0 < B := pow_pos (by decide) _
      have h1 : B * ((z / D) / B) + (z / D) % B = z / D := Nat.div_add_mod (z / D) B
      have h2 : D * (z / D) + z % D = z := Nat.div_add_mod z D
      have h3 : z = (D * B) * ((z / D) / B) + (D * ((z / D) % B) + z % D) := by
        calc z = D * (z / D) + z % D := h2.symm
          _ = D * (B * ((z / D) / B) + (z / D) % B) + z % D := by
              conv_lhs => rw [← h1]
          _ = (D * B) * ((z / D) / B) + (D * ((z / D) % B) + z % D) := by ring
      have hlt : D * ((z / D) % B) + z % D < D * B := by
        have hmb : (z / D) % B + 1 ≤ B := Nat.mod_lt _ hB_pos
        have hmd : z % D < D := Nat.mod_lt _ hD_pos
        calc D * ((z / D) % B) + z % D
            < D * ((z / D) % B) + D := by omega
          _ = D * ((z / D) % B + 1) := by ring
          _ ≤ D * B := Nat.mul_le_mul_left D hmb
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hx := hsplit x.val
    have hy := hsplit y.val
    constructor
    · rintro ⟨hmod, hdiv⟩
      rw [hx, hy, hmod, hdiv]
    · intro hfull
      have hD_pos : 0 < D := pow_pos (by decide) _
      have hx' := hx ▸ hfull
      have hmod : x.val % D = y.val % D := by
        have := congrArg (· % D) (hx'.trans hy)
        simpa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ hD_pos)] using this
      refine ⟨hmod, ?_⟩
      have := congrArg (fun z => (z - x.val % D) / D) (hx'.trans hy)
      have hl : (D * ((x.val / D) % B) + x.val % D - x.val % D) / D = (x.val / D) % B := by
        rw [Nat.add_sub_cancel, Nat.mul_div_right _ hD_pos]
      have hr : (D * ((y.val / D) % B) + y.val % D - x.val % D) / D = (y.val / D) % B := by
        rw [← hmod, Nat.add_sub_cancel, Nat.mul_div_right _ hD_pos]
      exact hl.symm.trans (this.trans hr)

def ImplementsTopPrefix {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} {m : ℕ} (r tot : ℕ) (hle : r ≤ tot)
    (F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2)
    (B : TermsBundle (G6 d hd φ) (D_top m (2 ^ m) tot)) : Prop :=
  ∀ x : DemAssign (Fin 6) (D_top m (2 ^ m) tot),
    let pα := prefixTail m r tot hle
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 0) pairAA_mem_left))
    let pβ := prefixTail m r tot hle
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 1) pairAA_mem_right))
    B.eval x =
      (if (Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
            (x pairBB (siteB 0) pairBB_mem_left) : Fin (2 ^ (2 ^ m))) =
          Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
            (x pairBB (siteB 1) pairBB_mem_right) then 1 else 0) *
      (if pα.2 = pβ.2 then 1 else 0) *
      F (Fin.cast (by simp [D_top]) (x pairUV siteU pairUV_mem_left))
        (Fin.cast (by simp [D_top]) (x pairUV siteV pairUV_mem_right))
        pα.1 pβ.1

theorem implementsTopPrefix_of_implementsTop {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ}
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    {B : TermsBundle (G6 d hd φ) (D_top m (2 ^ m) r)}
    (hB : ImplementsTop F B) : ImplementsTopPrefix r r le_rfl F B := by
  intro x
  refine (hB x).trans ?_
  have hα := prefixTail_self m r
    (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 0) pairAA_mem_left))
  have hβ := prefixTail_self m r
    (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 1) pairAA_mem_right))
  have heq :
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 0) pairAA_mem_left)) =
      Fin.cast (congrArg (2 ^ ·) (Nat.mul_succ (2 ^ m) r).symm)
        (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
          (x pairAA (siteA 0) pairAA_mem_left)) := by
    apply Fin.ext; simp
  have heq' :
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 1) pairAA_mem_right)) =
      Fin.cast (congrArg (2 ^ ·) (Nat.mul_succ (2 ^ m) r).symm)
        (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
          (x pairAA (siteA 1) pairAA_mem_right)) := by
    apply Fin.ext; simp
  rw [hα.1, hβ.1]
  have h2 : ((prefixTail m r r le_rfl
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 0) pairAA_mem_left))).2 =
      (prefixTail m r r le_rfl
        (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 1) pairAA_mem_right))).2) ↔
      ((finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
          (x pairAA (siteA 0) pairAA_mem_left))).2 =
      (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
          (x pairAA (siteA 1) pairAA_mem_right))).2) := by
    rw [hα.2, hβ.2]
    exact Fin.cast_inj _
  by_cases hcond : (finPowAddEquiv (2 ^ m * r) (2 ^ m)
      (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
        (x pairAA (siteA 0) pairAA_mem_left))).2 =
      (finPowAddEquiv (2 ^ m * r) (2 ^ m)
        (Fin.cast (by simp [D_top, pairAA_ne_pairUV, Nat.mul_succ])
          (x pairAA (siteA 1) pairAA_mem_right))).2
  · rw [if_pos hcond, if_pos (h2.mpr hcond)]; rfl
  · rw [if_neg hcond, if_neg (fun h => hcond (h2.mp h))]; rfl

theorem implementsTopPrefix_add {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r tot : ℕ} (hle : r + 1 ≤ tot)
    (L : LevelEnc m)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B0 B1 : TermsBundle (G6 d hd φ) (D_top m (2 ^ m) tot))
    (h0 : ImplementsTopPrefix (r + 1) tot hle (F_plus L F) B0)
    (h1 : ImplementsTopPrefix (r + 1) tot hle (F_minus L F) B1) :
    ImplementsTopPrefix r tot (by omega) F (B0.add B1) := by
  intro x
  rw [TermsBundle.add_eval, h0 x, h1 x]
  simp_rw [mul_assoc]
  rw [← mul_add]
  congr 1
  set α_full : Fin (2 ^ (2 ^ m * (tot + 1))) :=
    Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 0) pairAA_mem_left)
  set β_full : Fin (2 ^ (2 ^ m * (tot + 1))) :=
    Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 1) pairAA_mem_right)
  set p1α := prefixTail m (r + 1) tot hle α_full
  set p1β := prefixTail m (r + 1) tot hle β_full
  set i : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteU pairUV_mem_left)
  set j : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteV pairUV_mem_right)
  have hstep := prefixTail_step m r tot hle α_full β_full
  rw [← mul_add, F_plus_add_F_minus]
  have h1 : (finPowAddEquiv (2 ^ m * r) (2 ^ m) p1α.1).1 =
      (prefixTail m r tot (by omega) α_full).1 := hstep.1
  have h2 : (finPowAddEquiv (2 ^ m * r) (2 ^ m) p1β.1).1 =
      (prefixTail m r tot (by omega) β_full).1 := hstep.2.1
  change (if p1α.2 = p1β.2 then 1 else 0) *
      (if (finPowAddEquiv (2 ^ m * r) (2 ^ m) p1α.1).2 =
          (finPowAddEquiv (2 ^ m * r) (2 ^ m) p1β.1).2 then
        F i j (finPowAddEquiv (2 ^ m * r) (2 ^ m) p1α.1).1
          (finPowAddEquiv (2 ^ m * r) (2 ^ m) p1β.1).1 else 0) =
      (if (prefixTail m r tot (by omega) α_full).2 =
          (prefixTail m r tot (by omega) β_full).2 then 1 else 0) *
        F i j (prefixTail m r tot (by omega) α_full).1
          (prefixTail m r tot (by omega) β_full).1
  rw [h1, h2]
  by_cases htail : p1α.2 = p1β.2
  · rw [if_pos htail, one_mul]
    by_cases hblk : (finPowAddEquiv (2 ^ m * r) (2 ^ m) p1α.1).2 =
        (finPowAddEquiv (2 ^ m * r) (2 ^ m) p1β.1).2
    · rw [if_pos hblk, if_pos (hstep.2.2.mp ⟨htail, hblk⟩), one_mul]
    · rw [if_neg hblk, if_neg (fun h => hblk (hstep.2.2.mpr h).2), zero_mul]
  · rw [if_neg htail, zero_mul, if_neg (fun h => htail (hstep.2.2.mpr h).1), zero_mul]

noncomputable def buildBase {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m r : ℕ} (hm : 1 ≤ m)
    {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
    (B : ∀ a b : Fin 2, TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a b r))
    (hB : ∀ a b : Fin 2, ImplementsLeaf a b F (B a b))
    (z : Fin 2 → Fin 2 → ℝ) (err : ℝ) {K : ℕ}
    (hk : ∀ a b : Fin 2, (B a b).k ≤ K)
    (hPrice : ∀ a b : Fin 2,
      BundlePriceLe (B a b)
        (z a b + (r : ℝ) * ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1)) + err))
    (hp0 : sym2Dist d (Sym2.map φ (pairAU 0).1) ≤ sym2Dist d (Sym2.map φ pairAA.1) / 2)
    (hp1 : sym2Dist d (Sym2.map φ (pairAU 1).1) ≤ sym2Dist d (Sym2.map φ pairAA.1) / 2)
    (hq0 : sym2Dist d (Sym2.map φ (pairBV 0).1) ≤ sym2Dist d (Sym2.map φ pairBB.1) / 2)
    (hq1 : sym2Dist d (Sym2.map φ (pairBV 1).1) ≤ sym2Dist d (Sym2.map φ pairBB.1) / 2)
    (hRow : ∀ a : Fin 2, |z a 0 - z a 1| ≤ (m : ℝ) * sym2Dist d (Sym2.map φ pairBB.1))
    (hCol : ∀ b : Fin 2, |z 0 b - z 1 b| ≤ (m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1)) :
    Σ' Btop : TermsBundle (G6 d hd φ) (D_top m (2 ^ m) r),
      ImplementsTop F Btop ∧
      Btop.k ≤ 4 * K ∧
      BundlePriceLe Btop
        ((z 0 0 + z 0 1 + z 1 0 + z 1 1) / 4 +
          ((r + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1)) +
          (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairBB.1) +
          sym2Dist d (Sym2.map φ pairAA.1) +
          sym2Dist d (Sym2.map φ pairBB.1) + err) := by
  let p := sym2Dist d (Sym2.map φ pairAA.1)
  let q := sym2Dist d (Sym2.map φ pairBB.1)
  have hp_nonneg : 0 ≤ p := sym2Dist_nonneg d hd _
  have hq_nonneg : 0 ≤ q := sym2Dist_nonneg d hd _
  let sV : Fin 2 → ℝ := fun a => if q = 0 then 0 else (z a 0 - z a 1) / q
  have hsV : ∀ a : Fin 2, |sV a| ≤ (m : ℝ) := fun a => by
    dsimp only [sV]
    by_cases hq : q = 0
    · rw [if_pos hq, abs_zero]; exact Nat.cast_nonneg m
    · rw [if_neg hq, abs_div, abs_of_pos (lt_of_le_of_ne hq_nonneg (Ne.symm hq))]
      exact (div_le_iff₀ (lt_of_le_of_ne hq_nonneg (Ne.symm hq))).mpr (hRow a)
  have hsVq : ∀ a : Fin 2, sV a * q = z a 0 - z a 1 := fun a => by
    dsimp only [sV]
    by_cases hq : q = 0
    · rw [if_pos hq, zero_mul]
      have h0 : |z a 0 - z a 1| ≤ (m : ℝ) * q := hRow a
      rw [hq, mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
      linarith
    · rw [if_neg hq, div_mul_cancel₀ _ hq]
  let LV0 := mkLevelEnc hm (hsV 0)
  let LV1 := mkLevelEnc hm (hsV 1)
  let cRow : ℝ := ((z 0 0 + z 0 1) - (z 1 0 + z 1 1)) / 2
  have hcRow : |cRow| ≤ (m : ℝ) * p := by
    have h0 := abs_le.mp (hCol 0)
    have h1 := abs_le.mp (hCol 1)
    rw [abs_le]
    constructor <;> dsimp only [cRow] <;> linarith
  let sU : ℝ := if p = 0 then 0 else cRow / p
  have hsU : |sU| ≤ (m : ℝ) := by
    dsimp only [sU]
    by_cases hp : p = 0
    · rw [if_pos hp, abs_zero]; exact Nat.cast_nonneg m
    · rw [if_neg hp, abs_div, abs_of_pos (lt_of_le_of_ne hp_nonneg (Ne.symm hp))]
      exact (div_le_iff₀ (lt_of_le_of_ne hp_nonneg (Ne.symm hp))).mpr hcRow
  have hsUp : sU * p = cRow := by
    dsimp only [sU]
    by_cases hp : p = 0
    · rw [if_pos hp, zero_mul]
      have h0 := hcRow
      rw [hp, mul_zero, abs_nonpos_iff] at h0
      exact h0.symm
    · rw [if_neg hp, div_mul_cancel₀ _ hp]
  let LU := mkLevelEnc hm hsU
  let Bmid0 := splitV LV0.1 0 (B 0 0) (B 0 1)
  let Bmid1 := splitV LV1.1 1 (B 1 0) (B 1 1)
  have hmid0_impl : ImplementsMid 0 F Bmid0 := splitV_impl LV0.1 0 (B 0 0) (hB 0 0) (B 0 1) (hB 0 1)
  have hmid1_impl : ImplementsMid 1 F Bmid1 := splitV_impl LV1.1 1 (B 1 0) (hB 1 0) (B 1 1) (hB 1 1)
  have hmid_price : ∀ (a : Fin 2) (LV : {L : LevelEnc m //
      ((L.Wp : ℝ) - (L.W0 : ℝ) ≤ sV a + 2) ∧ ((L.Wm : ℝ) - (L.W0 : ℝ) ≤ -sV a + 2)}),
      BundlePriceLe (splitV LV.1 a (B a 0) (B a 1))
        ((z a 0 + z a 1) / 2 + (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err) := by
    intro a LV
    have hWp : ((LV.1.Wp + (2 ^ m - LV.1.W0) : ℕ) : ℝ) ≤ (2 ^ m : ℝ) + sV a + 2 := by
      have h1 : (LV.1.W0 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast LV.1.hW0_le
      rw [Nat.cast_add, Nat.cast_sub LV.1.hW0_le, Nat.cast_pow, Nat.cast_ofNat]
      linarith [LV.2.1]
    have hWm : ((LV.1.Wm + (2 ^ m - LV.1.W0) : ℕ) : ℝ) ≤ (2 ^ m : ℝ) - sV a + 2 := by
      have h1 : (LV.1.W0 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast LV.1.hW0_le
      rw [Nat.cast_add, Nat.cast_sub LV.1.hW0_le, Nat.cast_pow, Nat.cast_ofNat]
      linarith [LV.2.2]
    have hq0_nonneg : 0 ≤ sym2Dist d (Sym2.map φ (pairBV 0).1) := sym2Dist_nonneg d hd _
    have hq1_nonneg : 0 ≤ sym2Dist d (Sym2.map φ (pairBV 1).1) := sym2Dist_nonneg d hd _
    have hQpos : (0 : ℝ) ≤ (2 ^ m : ℝ) := by positivity
    have hWp_pos : (0 : ℝ) ≤ ((LV.1.Wp + (2 ^ m - LV.1.W0) : ℕ) : ℝ) := by positivity
    have hWm_pos : (0 : ℝ) ≤ ((LV.1.Wm + (2 ^ m - LV.1.W0) : ℕ) : ℝ) := by positivity
    refine splitV_price LV.1 a (B a 0) (B a 1) (hPrice a 0) (hPrice a 1) ?_ ?_
    · calc (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairBV 0).1) +
            ((LV.1.Wp + (2 ^ m - LV.1.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairBV 1).1) +
            (z a 1 + (r : ℝ) * ((2 ^ m : ℝ) * p) + err)
          ≤ (2 ^ m : ℝ) * (q / 2) + ((LV.1.Wp + (2 ^ m - LV.1.W0) : ℕ) : ℝ) * (q / 2) +
            (z a 1 + (r : ℝ) * ((2 ^ m : ℝ) * p) + err) := by gcongr
        _ ≤ (2 ^ m : ℝ) * (q / 2) + ((2 ^ m : ℝ) + sV a + 2) * (q / 2) +
            (z a 1 + (r : ℝ) * ((2 ^ m : ℝ) * p) + err) := by gcongr
        _ = (2 ^ m : ℝ) * q + (sV a * q) / 2 + q + z a 1 + (r : ℝ) * ((2 ^ m : ℝ) * p) + err := by
            ring
        _ = (z a 0 + z a 1) / 2 + (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err := by
            rw [hsVq a]; ring
    · calc ((LV.1.Wm + (2 ^ m - LV.1.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairBV 0).1) +
            (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairBV 1).1) +
            (z a 0 + (r : ℝ) * ((2 ^ m : ℝ) * p) + err)
          ≤ ((LV.1.Wm + (2 ^ m - LV.1.W0) : ℕ) : ℝ) * (q / 2) + (2 ^ m : ℝ) * (q / 2) +
            (z a 0 + (r : ℝ) * ((2 ^ m : ℝ) * p) + err) := by gcongr
        _ ≤ ((2 ^ m : ℝ) - sV a + 2) * (q / 2) + (2 ^ m : ℝ) * (q / 2) +
            (z a 0 + (r : ℝ) * ((2 ^ m : ℝ) * p) + err) := by gcongr
        _ = (2 ^ m : ℝ) * q - (sV a * q) / 2 + q + z a 0 + (r : ℝ) * ((2 ^ m : ℝ) * p) + err := by
            ring
        _ = (z a 0 + z a 1) / 2 + (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err := by
            rw [hsVq a]; ring
  let Btop := splitU LU.1 Bmid0 Bmid1
  refine ⟨Btop, splitU_impl LU.1 Bmid0 hmid0_impl Bmid1 hmid1_impl, ?_, ?_⟩
  · change (B 1 1).k + (B 1 0).k + ((B 0 1).k + (B 0 0).k) ≤ 4 * K
    have h11 := hk 1 1; have h10 := hk 1 0; have h01 := hk 0 1; have h00 := hk 0 0
    omega
  · have hWp : ((LU.1.Wp + (2 ^ m - LU.1.W0) : ℕ) : ℝ) ≤ (2 ^ m : ℝ) + sU + 2 := by
      have h1 : (LU.1.W0 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast LU.1.hW0_le
      rw [Nat.cast_add, Nat.cast_sub LU.1.hW0_le, Nat.cast_pow, Nat.cast_ofNat]
      linarith [LU.2.1]
    have hWm : ((LU.1.Wm + (2 ^ m - LU.1.W0) : ℕ) : ℝ) ≤ (2 ^ m : ℝ) - sU + 2 := by
      have h1 : (LU.1.W0 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast LU.1.hW0_le
      rw [Nat.cast_add, Nat.cast_sub LU.1.hW0_le, Nat.cast_pow, Nat.cast_ofNat]
      linarith [LU.2.2]
    have hQpos : (0 : ℝ) ≤ (2 ^ m : ℝ) := by positivity
    have hWp_pos : (0 : ℝ) ≤ ((LU.1.Wp + (2 ^ m - LU.1.W0) : ℕ) : ℝ) := by positivity
    have hWm_pos : (0 : ℝ) ≤ ((LU.1.Wm + (2 ^ m - LU.1.W0) : ℕ) : ℝ) := by positivity
    refine splitU_price LU.1 Bmid0 Bmid1 (hmid_price 0 LV0) (hmid_price 1 LV1) ?_ ?_
    · calc (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairAU 0).1) +
            ((LU.1.Wp + (2 ^ m - LU.1.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairAU 1).1) +
            ((z 1 0 + z 1 1) / 2 + (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err)
          ≤ (2 ^ m : ℝ) * (p / 2) + ((LU.1.Wp + (2 ^ m - LU.1.W0) : ℕ) : ℝ) * (p / 2) +
            ((z 1 0 + z 1 1) / 2 + (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err) := by
            gcongr
        _ ≤ (2 ^ m : ℝ) * (p / 2) + ((2 ^ m : ℝ) + sU + 2) * (p / 2) +
            ((z 1 0 + z 1 1) / 2 + (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err) := by
            gcongr
        _ = (2 ^ m : ℝ) * p + (sU * p) / 2 + p + (z 1 0 + z 1 1) / 2 +
            (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err := by ring
        _ = (z 0 0 + z 0 1 + z 1 0 + z 1 1) / 4 +
            ((r + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (2 ^ m : ℝ) * q + p + q + err := by
            rw [hsUp]; push_cast; dsimp only [cRow]; ring
    · calc ((LU.1.Wm + (2 ^ m - LU.1.W0) : ℕ) : ℝ) * sym2Dist d (Sym2.map φ (pairAU 0).1) +
            (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ (pairAU 1).1) +
            ((z 0 0 + z 0 1) / 2 + (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err)
          ≤ ((LU.1.Wm + (2 ^ m - LU.1.W0) : ℕ) : ℝ) * (p / 2) + (2 ^ m : ℝ) * (p / 2) +
            ((z 0 0 + z 0 1) / 2 + (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err) := by
            gcongr
        _ ≤ ((2 ^ m : ℝ) - sU + 2) * (p / 2) + (2 ^ m : ℝ) * (p / 2) +
            ((z 0 0 + z 0 1) / 2 + (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err) := by
            gcongr
        _ = (2 ^ m : ℝ) * p - (sU * p) / 2 + p + (z 0 0 + z 0 1) / 2 +
            (2 ^ m : ℝ) * q + q + (r : ℝ) * ((2 ^ m : ℝ) * p) + err := by ring
        _ = (z 0 0 + z 0 1 + z 1 0 + z 1 1) / 4 +
            ((r + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (2 ^ m : ℝ) * q + p + q + err := by
            rw [hsUp]; push_cast; dsimp only [cRow]; ring

noncomputable def buildClip {V : Type} [DecidableEq V] {d : WirePair V → ℝ}
    {hd : ∀ p, 0 ≤ d p} {φ : Fin 6 → V} {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k r tot : ℕ) (htot : r + k = tot),
      ∀ {F : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ (2 ^ m * r)) → Fin (2 ^ (2 ^ m * r)) → ZMod 2}
        (B : ∀ a b : Fin 2, TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a b r)),
        (∀ a b : Fin 2, ImplementsLeaf a b F (B a b)) →
        ∀ (z : Fin 2 → Fin 2 → ℝ) (err : ℝ) {K : ℕ},
          (∀ a b : Fin 2, (B a b).k ≤ K) →
          (∀ a b : Fin 2,
            BundlePriceLe (B a b)
              (z a b + (r : ℝ) * ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1)) + err)) →
          sym2Dist d (Sym2.map φ (pairAU 0).1) ≤ sym2Dist d (Sym2.map φ pairAA.1) / 2 →
          sym2Dist d (Sym2.map φ (pairAU 1).1) ≤ sym2Dist d (Sym2.map φ pairAA.1) / 2 →
          sym2Dist d (Sym2.map φ (pairBV 0).1) ≤ sym2Dist d (Sym2.map φ pairBB.1) / 2 →
          sym2Dist d (Sym2.map φ (pairBV 1).1) ≤ sym2Dist d (Sym2.map φ pairBB.1) / 2 →
          (∀ a : Fin 2, |z a 0 - z a 1| ≤ (m : ℝ) * sym2Dist d (Sym2.map φ pairBB.1)) →
          (∀ b : Fin 2, |z 0 b - z 1 b| ≤ (m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1)) →
          Σ' Btop : TermsBundle (G6 d hd φ) (D_top m (2 ^ m) tot),
            ImplementsTopPrefix r tot (Nat.le.intro htot) F Btop ∧
            Btop.k ≤ 2 ^ (k + 2) * K ∧
            BundlePriceLe Btop
              ((z 0 0 + z 1 1) / 2 +
                |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / (4 * 2 ^ k) +
                ((tot + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairAA.1)) +
                (2 ^ m : ℝ) * sym2Dist d (Sym2.map φ pairBB.1) +
                (2 * (k : ℝ) + 1) * sym2Dist d (Sym2.map φ pairAA.1) +
                sym2Dist d (Sym2.map φ pairBB.1) + err)
  | 0, r, tot, htot, F, B, hB, z, err, K, hk, hPrice, hp0, hp1, hq0, hq1, hRow, hCol => by
    have hrt : r = tot := by omega
    subst hrt
    obtain ⟨Btop, himpl, hkb, hpb⟩ :=
      buildBase hm B hB z err hk hPrice hp0 hp1 hq0 hq1 hRow hCol
    refine ⟨Btop, implementsTopPrefix_of_implementsTop himpl, by simpa using hkb, ?_⟩
    intro j
    have hmu : (z 0 0 + z 0 1 + z 1 0 + z 1 1) / 4 ≤
        (z 0 0 + z 1 1) / 2 + |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / (4 * 2 ^ 0) := by
      have hab := neg_le_abs ((z 0 0 - z 1 0) - (z 0 1 - z 1 1))
      simp only [pow_zero, mul_one]
      linarith
    have hj := hpb j
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pow_zero]
    linarith
  | k + 1, r, tot, htot, F, B, hB, z, err, K, hk, hPrice, hp0, hp1, hq0, hq1, hRow, hCol => by
    let p := sym2Dist d (Sym2.map φ pairAA.1)
    let q := sym2Dist d (Sym2.map φ pairBB.1)
    have hp_nonneg : 0 ≤ p := sym2Dist_nonneg d hd _
    have hrec := Geometry.midpoint_clipping_recurrence z hRow
    let c : ℝ := ((z 0 0 - z 1 0) + (z 0 1 - z 1 1)) / 2
    let child0 : Fin 2 → Fin 2 → ℝ := fun a b => if a = 0 then min (z 0 b) (z 1 b + c) else z 1 b
    let child1 : Fin 2 → Fin 2 → ℝ := fun a b => if a = 0 then z 0 b else min (z 1 b) (z 0 b - c)
    have hc_le : |c| ≤ (m : ℝ) * p := by
      have h0 := abs_le.mp (hCol 0)
      have h1 := abs_le.mp (hCol 1)
      rw [abs_le]
      constructor <;> dsimp only [c] <;> linarith
    let s : ℝ := if p = 0 then 0 else c / p
    have hs : |s| ≤ (m : ℝ) := by
      dsimp only [s]
      by_cases hp : p = 0
      · rw [if_pos hp, abs_zero]; exact Nat.cast_nonneg m
      · rw [if_neg hp, abs_div, abs_of_pos (lt_of_le_of_ne hp_nonneg (Ne.symm hp))]
        exact (div_le_iff₀ (lt_of_le_of_ne hp_nonneg (Ne.symm hp))).mpr hc_le
    have hsp : s * p = c := by
      dsimp only [s]
      by_cases hp : p = 0
      · rw [if_pos hp, zero_mul]
        have h0 := hc_le
        rw [hp, mul_zero, abs_nonpos_iff] at h0
        exact h0.symm
      · rw [if_neg hp, div_mul_cancel₀ _ hp]
    let Lenc := mkLevelEnc hm hs
    let L := Lenc.1
    have hWp : ((L.Wp + (2 ^ m - L.W0) : ℕ) : ℝ) * p ≤ (2 ^ m : ℝ) * p + c + 2 * p := by
      have h1 : ((L.Wp + (2 ^ m - L.W0) : ℕ) : ℝ) ≤ (2 ^ m : ℝ) + s + 2 := by
        have hle : (L.W0 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast L.hW0_le
        rw [Nat.cast_add, Nat.cast_sub L.hW0_le, Nat.cast_pow, Nat.cast_ofNat]
        linarith [Lenc.2.1]
      calc ((L.Wp + (2 ^ m - L.W0) : ℕ) : ℝ) * p ≤ ((2 ^ m : ℝ) + s + 2) * p :=
            mul_le_mul_of_nonneg_right h1 hp_nonneg
        _ = (2 ^ m : ℝ) * p + s * p + 2 * p := by ring
        _ = (2 ^ m : ℝ) * p + c + 2 * p := by rw [hsp]
    have hWm : ((L.Wm + (2 ^ m - L.W0) : ℕ) : ℝ) * p ≤ (2 ^ m : ℝ) * p - c + 2 * p := by
      have h1 : ((L.Wm + (2 ^ m - L.W0) : ℕ) : ℝ) ≤ (2 ^ m : ℝ) - s + 2 := by
        have hle : (L.W0 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast L.hW0_le
        rw [Nat.cast_add, Nat.cast_sub L.hW0_le, Nat.cast_pow, Nat.cast_ofNat]
        linarith [Lenc.2.2]
      calc ((L.Wm + (2 ^ m - L.W0) : ℕ) : ℝ) * p ≤ ((2 ^ m : ℝ) - s + 2) * p :=
            mul_le_mul_of_nonneg_right h1 hp_nonneg
        _ = (2 ^ m : ℝ) * p - s * p + 2 * p := by ring
        _ = (2 ^ m : ℝ) * p - c + 2 * p := by rw [hsp]
    let B0 : ∀ a b : Fin 2, TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a b (r + 1)) :=
      fun a b =>
        if ha : a = 0 then
          ha ▸ if z 0 b ≤ z 1 b + c then stepPlusSame0 L b (B 0 b) else stepPlusCross L b (B 1 b)
        else
          have ha1 : a = 1 := by fin_cases a <;> simp_all
          ha1 ▸ stepPlusSame1 L b (B 1 b)
    have hB0_impl : ∀ a b : Fin 2, ImplementsLeaf a b (F_plus L F) (B0 a b) := by
      intro a b
      fin_cases a
      · change ImplementsLeaf 0 b (F_plus L F)
          (if z 0 b ≤ z 1 b + c then stepPlusSame0 L b (B 0 b) else stepPlusCross L b (B 1 b))
        split_ifs
        · exact stepPlusSame0_impl L b (B 0 b) (hB 0 b)
        · exact stepPlusCross_impl L b (B 1 b) (hB 1 b)
      · change ImplementsLeaf 1 b (F_plus L F) (stepPlusSame1 L b (B 1 b))
        exact stepPlusSame1_impl L b (B 1 b) (hB 1 b)
    have hk0 : ∀ a b : Fin 2, (B0 a b).k ≤ K := by
      intro a b
      fin_cases a
      · change (if z 0 b ≤ z 1 b + c then stepPlusSame0 L b (B 0 b)
          else stepPlusCross L b (B 1 b)).k ≤ K
        split_ifs
        · exact hk 0 b
        · exact hk 1 b
      · change (stepPlusSame1 L b (B 1 b)).k ≤ K
        exact hk 1 b
    have hP0 : ∀ a b : Fin 2, BundlePriceLe (B0 a b)
        (child0 a b + ((r + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (err + 2 * p)) := by
      intro a b
      fin_cases a
      · change BundlePriceLe
          (if z 0 b ≤ z 1 b + c then stepPlusSame0 L b (B 0 b) else stepPlusCross L b (B 1 b))
          (child0 0 b + ((r + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (err + 2 * p))
        by_cases hle : z 0 b ≤ z 1 b + c
        · rw [if_pos hle]
          intro j
          have hj := stepPlusSame0_price L b (B 0 b) (hPrice 0 b) j
          have hch : child0 0 b = z 0 b := by dsimp [child0]; exact min_eq_left hle
          rw [hch]
          push_cast
          linarith
        · rw [if_neg hle]
          intro j
          have hj := stepPlusCross_price L b (B 1 b) (hPrice 1 b) j
          have hch : child0 0 b = z 1 b + c := by
            dsimp [child0]; exact min_eq_right (le_of_not_ge hle)
          rw [hch]
          push_cast
          linarith
      · change BundlePriceLe (stepPlusSame1 L b (B 1 b))
          (child0 1 b + ((r + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (err + 2 * p))
        intro j
        have hj := stepPlusSame1_price L b (B 1 b) (hPrice 1 b) j
        have hch : child0 1 b = z 1 b := by dsimp [child0]
        rw [hch]
        push_cast
        linarith
    have hCol0 : ∀ b : Fin 2, |child0 0 b - child0 1 b| ≤ (m : ℝ) * p := by
      intro b
      dsimp only [child0]
      rw [if_pos rfl, if_neg (by decide : ¬ (1 : Fin 2) = 0)]
      have hcb := abs_le.mp (hCol b)
      have hcc := abs_le.mp hc_le
      rw [abs_le]
      rcases min_cases (z 0 b) (z 1 b + c) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
        rw [hmin] <;> constructor <;> linarith
    have hRow0 : ∀ a : Fin 2, |child0 a 0 - child0 a 1| ≤ (m : ℝ) * q :=
      fun a => (hrec.2.1 a).1
    let B1 : ∀ a b : Fin 2, TermsBundle (G6 d hd φ) (D_leaf m (2 ^ m) a b (r + 1)) :=
      fun a b =>
        if ha : a = 0 then
          ha ▸ stepMinusSame0 L b (B 0 b)
        else
          have ha1 : a = 1 := by fin_cases a <;> simp_all
          ha1 ▸ if z 1 b ≤ z 0 b - c then stepMinusSame1 L b (B 1 b) else stepMinusCross L b (B 0 b)
    have hB1_impl : ∀ a b : Fin 2, ImplementsLeaf a b (F_minus L F) (B1 a b) := by
      intro a b
      fin_cases a
      · change ImplementsLeaf 0 b (F_minus L F) (stepMinusSame0 L b (B 0 b))
        exact stepMinusSame0_impl L b (B 0 b) (hB 0 b)
      · change ImplementsLeaf 1 b (F_minus L F)
          (if z 1 b ≤ z 0 b - c then stepMinusSame1 L b (B 1 b) else stepMinusCross L b (B 0 b))
        split_ifs
        · exact stepMinusSame1_impl L b (B 1 b) (hB 1 b)
        · exact stepMinusCross_impl L b (B 0 b) (hB 0 b)
    have hk1 : ∀ a b : Fin 2, (B1 a b).k ≤ K := by
      intro a b
      fin_cases a
      · change (stepMinusSame0 L b (B 0 b)).k ≤ K
        exact hk 0 b
      · change (if z 1 b ≤ z 0 b - c then stepMinusSame1 L b (B 1 b)
          else stepMinusCross L b (B 0 b)).k ≤ K
        split_ifs
        · exact hk 1 b
        · exact hk 0 b
    have hP1 : ∀ a b : Fin 2, BundlePriceLe (B1 a b)
        (child1 a b + ((r + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (err + 2 * p)) := by
      intro a b
      fin_cases a
      · change BundlePriceLe (stepMinusSame0 L b (B 0 b))
          (child1 0 b + ((r + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (err + 2 * p))
        intro j
        have hj := stepMinusSame0_price L b (B 0 b) (hPrice 0 b) j
        have hch : child1 0 b = z 0 b := by dsimp [child1]
        rw [hch]
        push_cast
        linarith
      · change BundlePriceLe
          (if z 1 b ≤ z 0 b - c then stepMinusSame1 L b (B 1 b) else stepMinusCross L b (B 0 b))
          (child1 1 b + ((r + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (err + 2 * p))
        by_cases hle : z 1 b ≤ z 0 b - c
        · rw [if_pos hle]
          intro j
          have hj := stepMinusSame1_price L b (B 1 b) (hPrice 1 b) j
          have hch : child1 1 b = z 1 b := by
            dsimp [child1]; exact min_eq_left hle
          rw [hch]
          push_cast
          linarith
        · rw [if_neg hle]
          intro j
          have hj := stepMinusCross_price L b (B 0 b) (hPrice 0 b) j
          have hch : child1 1 b = z 0 b - c := by
            dsimp [child1]
            exact min_eq_right (by linarith)
          rw [hch]
          push_cast
          linarith
    have hCol1 : ∀ b : Fin 2, |child1 0 b - child1 1 b| ≤ (m : ℝ) * p := by
      intro b
      dsimp only [child1]
      rw [if_pos rfl, if_neg (by decide : ¬ (1 : Fin 2) = 0)]
      have hcb := abs_le.mp (hCol b)
      have hcc := abs_le.mp hc_le
      rw [abs_le]
      rcases min_cases (z 1 b) (z 0 b - c) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
        rw [hmin] <;> constructor <;> linarith
    have hRow1 : ∀ a : Fin 2, |child1 a 0 - child1 a 1| ≤ (m : ℝ) * q :=
      fun a => (hrec.2.1 a).2
    obtain ⟨Btop0, himpl0, hkb0, hpb0⟩ := buildClip hm k (r + 1) tot (by omega) B0 hB0_impl
      child0 (err + 2 * p) hk0 hP0 hp0 hp1 hq0 hq1 hRow0 hCol0
    obtain ⟨Btop1, himpl1, hkb1, hpb1⟩ := buildClip hm k (r + 1) tot (by omega) B1 hB1_impl
      child1 (err + 2 * p) hk1 hP1 hp0 hp1 hq0 hq1 hRow1 hCol1
    refine ⟨Btop0.add Btop1, implementsTopPrefix_add (by omega) L Btop0 Btop1 himpl0 himpl1, ?_, ?_⟩
    · change Btop0.k + Btop1.k ≤ 2 ^ (k + 1 + 2) * K
      have hpow : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 ^ (k + 2) := by
        have h : k + 1 + 2 = (k + 2) + 1 := by omega
        rw [h, pow_succ, mul_two]
      rw [hpow, add_mul]
      exact Nat.add_le_add hkb0 hkb1
    · have hbd0 : (child0 0 0 + child0 1 1) / 2 +
            |(child0 0 0 - child0 1 0) - (child0 0 1 - child0 1 1)| / (4 * 2 ^ k) +
            ((tot + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (2 ^ m : ℝ) * q +
            (2 * (k : ℝ) + 1) * p + q + (err + 2 * p) ≤
          (z 0 0 + z 1 1) / 2 + |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / (4 * 2 ^ (k + 1)) +
            ((tot + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (2 ^ m : ℝ) * q +
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * p + q + err := by
        have h00 := (hrec.1 0 0).1
        have h11 := (hrec.1 1 1).1
        have hdiff := hrec.2.2.1
        have hdiv : |(child0 0 0 - child0 1 0) - (child0 0 1 - child0 1 1)| / (4 * 2 ^ k) ≤
            |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / (4 * 2 ^ (k + 1)) := by
          have hden : (0 : ℝ) < 4 * 2 ^ k := by positivity
          calc |(child0 0 0 - child0 1 0) - (child0 0 1 - child0 1 1)| / (4 * 2 ^ k)
              ≤ (|(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / 2) / (4 * 2 ^ k) :=
                div_le_div_of_nonneg_right hdiff hden.le
            _ = |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / (4 * 2 ^ (k + 1)) := by
                rw [pow_succ]; ring
        push_cast
        linarith
      have hbd1 : (child1 0 0 + child1 1 1) / 2 +
            |(child1 0 0 - child1 1 0) - (child1 0 1 - child1 1 1)| / (4 * 2 ^ k) +
            ((tot + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (2 ^ m : ℝ) * q +
            (2 * (k : ℝ) + 1) * p + q + (err + 2 * p) ≤
          (z 0 0 + z 1 1) / 2 + |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / (4 * 2 ^ (k + 1)) +
            ((tot + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (2 ^ m : ℝ) * q +
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * p + q + err := by
        have h00 := (hrec.1 0 0).2
        have h11 := (hrec.1 1 1).2
        have hdiff := hrec.2.2.2.1
        have hdiv : |(child1 0 0 - child1 1 0) - (child1 0 1 - child1 1 1)| / (4 * 2 ^ k) ≤
            |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / (4 * 2 ^ (k + 1)) := by
          have hden : (0 : ℝ) < 4 * 2 ^ k := by positivity
          calc |(child1 0 0 - child1 1 0) - (child1 0 1 - child1 1 1)| / (4 * 2 ^ k)
              ≤ (|(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / 2) / (4 * 2 ^ k) :=
                div_le_div_of_nonneg_right hdiff hden.le
            _ = |(z 0 0 - z 1 0) - (z 0 1 - z 1 1)| / (4 * 2 ^ (k + 1)) := by
                rw [pow_succ]; ring
        push_cast
        linarith
      intro j
      exact Fin.addCases (m := Btop0.k) (n := Btop1.k)
        (fun j0 => by
          have ht : (Btop0.add Btop1).terms (Fin.castAdd _ j0) = Btop0.terms j0 :=
            Fin.append_left _ _ j0
          change (∑ e, (G6 d hd φ).price e *
              (((Btop0.add Btop1).terms (Fin.castAdd _ j0)).sup e : ℝ)) ≤ _
          rw [ht]
          exact (hpb0 j0).trans hbd0)
        (fun j1 => by
          have ht : (Btop0.add Btop1).terms (Fin.natAdd _ j1) = Btop1.terms j1 :=
            Fin.append_right _ _ j1
          change (∑ e, (G6 d hd φ).price e *
              (((Btop0.add Btop1).terms (Fin.natAdd _ j1)).sup e : ℝ)) ≤ _
          rw [ht]
          exact (hpb1 j1).trans hbd1)
        (j : Fin (Btop0.k + Btop1.k))

theorem D_top_wireArray {V : Type} [DecidableEq V] {d : WirePair V → ℝ} {hd : ∀ p, 0 ≤ d p}
    {φ : Fin 6 → V} (m k : ℕ) (B : TermsBundle (G6 d hd φ) (D_top m (2 ^ m) k))
    (hB : ImplementsTopPrefix (m := m) 0 k (Nat.zero_le k)
      (fun (i j : Fin (2 ^ m)) (_ _ : Fin (2 ^ (2 ^ m * 0))) => if i = j then 1 else 0) B) :
    ∀ x : DemAssign (Fin 6) (D_top m (2 ^ m) k),
      B.eval x = wireArray (Fin 6) (D_top m (2 ^ m) k) x := by
  intro x
  dsimp only [ImplementsTopPrefix] at hB
  rw [hB x, wireArray]
  set γ₀ : Fin (2 ^ (2 ^ m)) :=
    Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
      (x pairBB (siteB 0) pairBB_mem_left)
  set γ₁ : Fin (2 ^ (2 ^ m)) :=
    Fin.cast (by simp [D_top, pairBB_ne_pairUV, pairAA_ne_pairBB.symm])
      (x pairBB (siteB 1) pairBB_mem_right)
  set i : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteU pairUV_mem_left)
  set j : Fin (2 ^ m) := Fin.cast (by simp [D_top]) (x pairUV siteV pairUV_mem_right)
  set pα := prefixTail m 0 k (Nat.zero_le k)
    (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 0) pairAA_mem_left))
  set pβ := prefixTail m 0 k (Nat.zero_le k)
    (Fin.cast (by simp [D_top, pairAA_ne_pairUV]) (x pairAA (siteA 1) pairAA_mem_right))
  have hp_iff : pα.2 = pβ.2 ↔
      x pairAA (siteA 0) pairAA_mem_left = x pairAA (siteA 1) pairAA_mem_right := by
    have heq2 : ∀ z : Fin (2 ^ (2 ^ m * (k + 1))),
        (prefixTail m 0 k (Nat.zero_le k) z).2 = Fin.cast (by simp) z := by
      intro z
      have hmod : ∀ (a b : ℕ) (w : Fin (2 ^ (a + b))),
          ((finPowAddEquiv a b w).2).val = w.val % 2 ^ b := fun a b w => by
        simp only [finPowAddEquiv, finProdFinEquiv, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
          finCongr_apply, Fin.modNat, Fin.val_cast]
      apply Fin.ext
      dsimp only [prefixTail]
      rw [hmod, Fin.val_cast, Fin.val_cast]
      exact Nat.mod_eq_of_lt (by rw [Nat.sub_zero]; exact z.isLt)
    dsimp only [pα, pβ]
    rw [heq2, heq2]
    simp only [Fin.ext_iff, Fin.val_cast]
  have hiff : (γ₀ = γ₁ ∧ pα.2 = pβ.2 ∧ i = j) ↔
      (∀ (p : WirePair (Fin 6)) (u v : Fin 6) (hu : u ∈ p.1) (hv : v ∈ p.1),
        x p u hu = x p v hv) := by
    constructor
    · rintro ⟨hγ, hαβ, hij⟩ p u v hu hv
      have hγ' : x pairBB (siteB 0) pairBB_mem_left = x pairBB (siteB 1) pairBB_mem_right := by
        apply Fin.ext
        simpa [Fin.ext_iff, γ₀, γ₁] using hγ
      have hαβ' : x pairAA (siteA 0) pairAA_mem_left = x pairAA (siteA 1) pairAA_mem_right := by
        apply Fin.ext
        simpa [Fin.ext_iff] using hp_iff.mp hαβ
      have hij' : x pairUV siteU pairUV_mem_left = x pairUV siteV pairUV_mem_right := by
        apply Fin.ext
        simpa [Fin.ext_iff, i, j] using hij
      by_cases hpUV : p = pairUV
      · subst hpUV
        rcases (pairUV_mem_iff u).mp hu with rfl | rfl <;>
          rcases (pairUV_mem_iff v).mp hv with rfl | rfl
        · rfl
        · exact hij'
        · exact hij'.symm
        · rfl
      · by_cases hpAA : p = pairAA
        · subst hpAA
          rcases (pairAA_mem_iff u).mp hu with rfl | rfl <;>
            rcases (pairAA_mem_iff v).mp hv with rfl | rfl
          · rfl
          · exact hαβ'
          · exact hαβ'.symm
          · rfl
        · by_cases hpBB : p = pairBB
          · subst hpBB
            rcases (pairBB_mem_iff u).mp hu with rfl | rfl <;>
              rcases (pairBB_mem_iff v).mp hv with rfl | rfl
            · rfl
            · exact hγ'
            · exact hγ'.symm
            · rfl
          · have hD0 : D_top m (2 ^ m) k p = 0 := by
              dsimp only [D_top]; rw [if_neg hpUV, if_neg hpAA, if_neg hpBB]
            apply Fin.ext
            have hu0 : (x p u hu).val < 1 := by simpa [hD0] using (x p u hu).isLt
            have hv0 : (x p v hv).val < 1 := by simpa [hD0] using (x p v hv).isLt
            omega
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · apply Fin.ext; simp only [Fin.val_cast, γ₀, γ₁]
        exact congrArg Fin.val (hall pairBB (siteB 0) (siteB 1) pairBB_mem_left pairBB_mem_right)
      · exact hp_iff.mpr (Fin.ext (congrArg Fin.val
          (hall pairAA (siteA 0) (siteA 1) pairAA_mem_left pairAA_mem_right)))
      · apply Fin.ext; simp only [Fin.val_cast, i, j]
        exact congrArg Fin.val (hall pairUV siteU siteV pairUV_mem_left pairUV_mem_right)
  change (if γ₀ = γ₁ then 1 else 0) * (if pα.2 = pβ.2 then 1 else 0) * (if i = j then 1 else 0) = _
  by_cases h1 : γ₀ = γ₁ <;> by_cases h2 : pα.2 = pβ.2 <;> by_cases h3 : i = j
  · rw [if_pos h1, if_pos h2, if_pos h3, if_pos (hiff.mp ⟨h1, h2, h3⟩)]; norm_num
  · rw [if_pos h1, if_pos h2, if_neg h3, if_neg (fun h => h3 (hiff.mpr h).2.2)]; norm_num
  · rw [if_pos h1, if_neg h2, if_pos h3, if_neg (fun h => h2 (hiff.mpr h).2.1)]; norm_num
  · rw [if_pos h1, if_neg h2, if_neg h3, if_neg (fun h => h2 (hiff.mpr h).2.1)]; norm_num
  · rw [if_neg h1, if_pos h2, if_pos h3, if_neg (fun h => h1 (hiff.mpr h).1)]; norm_num
  · rw [if_neg h1, if_pos h2, if_neg h3, if_neg (fun h => h1 (hiff.mpr h).1)]; norm_num
  · rw [if_neg h1, if_neg h2, if_pos h3, if_neg (fun h => h1 (hiff.mpr h).1)]; norm_num
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg (fun h => h1 (hiff.mpr h).1)]; norm_num

theorem homogeneousAdmissible_tri {V : Type} [Fintype V] [DecidableEq V]
    (d : WirePair V → ℝ) (hadm : HomogeneousAdmissible V d) (x y w : V) :
    sym2Dist d s(x, w) ≤ sym2Dist d s(x, y) + sym2Dist d s(y, w) := by
  by_cases hxw : x = w
  · subst hxw
    rw [sym2Dist_diag]
    exact add_nonneg (sym2Dist_nonneg d hadm.1 _) (sym2Dist_nonneg d hadm.1 _)
  · by_cases hxy : x = y
    · subst hxy
      rw [sym2Dist_diag, zero_add]
    · by_cases hyw : y = w
      · subst hyw
        rw [sym2Dist_diag, add_zero]
      · let G := completeSupplyGraph V d hadm.1
        let pxw : WirePair V := mkWirePair hxw
        let pxy : WirePair V := mkWirePair hxy
        let pyw : WirePair V := mkWirePair hyw
        have hne_pair : pxy ≠ pyw := by
          intro heq
          have hs := congrArg Subtype.val heq
          dsimp only [pxy, pyw, mkWirePair] at hs
          rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxy h1
          · exact hxw h1
        have hne_sym : pyw.1 ≠ pxy.1 := fun h => hne_pair (Subtype.ext h).symm
        let D : WirePair V → ℕ := fun p => if p = pxw then 1 else 0
        let T : WireTerm G D :=
          { sup := fun e => if e.1 = pxy.1 then 1 else if e.1 = pyw.1 then 1 else 0
            localMap := fun v xd zs =>
              if hvx : v = x then
                if (Fin.cast (by simp [D]) (xd pxw (hvx ▸ Sym2.mem_mk_left x w)) : Fin 2) =
                    Fin.cast (by simp) (zs pxy (hvx ▸ Sym2.mem_mk_left x y)) then 1 else 0
              else if hvw : v = w then
                if (Fin.cast (by simp [D]) (xd pxw (hvw ▸ Sym2.mem_mk_right x w)) : Fin 2) =
                    Fin.cast (by rw [if_neg hne_sym, if_pos rfl]; norm_num)
                      (zs pyw (hvw ▸ Sym2.mem_mk_right y w))
                then 1 else 0
              else if hvy : v = y then
                if (Fin.cast (by simp) (zs pxy (hvy ▸ Sym2.mem_mk_right x y)) : Fin 2) =
                    Fin.cast (by rw [if_neg hne_sym, if_pos rfl]; norm_num)
                      (zs pyw (hvy ▸ Sym2.mem_mk_left y w))
                then 1 else 0
              else 1 }
        let I : WireImpl G D :=
          { k := 1
            k_pos := Nat.zero_lt_one
            terms := fun _ => T
            correct := fun xd => by
              classical
              rw [Fin.sum_univ_one]
              let e2 : ((e : G.E) → Fin (2 ^ T.sup e)) ≃ Fin 2 × Fin 2 :=
                { toFun := fun z =>
                    (Fin.cast (by dsimp only [T]; rw [if_pos rfl]; norm_num) (z pxy),
                      Fin.cast
                        (by dsimp only [T]; rw [if_neg hne_sym, if_pos rfl]; norm_num) (z pyw))
                  invFun := fun a e =>
                    if h1 : e.1 = pxy.1 then
                      Fin.cast (by dsimp only [T]; rw [if_pos h1]; norm_num) a.1
                    else if h2 : e.1 = pyw.1 then
                      Fin.cast (by dsimp only [T]; rw [if_neg h1, if_pos h2]; norm_num) a.2
                    else ⟨0, pow_pos (by decide) _⟩
                  left_inv := fun z => by
                    funext e
                    dsimp only
                    by_cases h1 : e.1 = pxy.1
                    · have h1' : e = pxy := Subtype.ext h1
                      subst h1'; simp
                    · by_cases h2 : e.1 = pyw.1
                      · have h2' : e = pyw := Subtype.ext h2
                        subst h2'; simp [h1]
                      · rw [dif_neg h1, dif_neg h2]
                        apply Fin.ext
                        have h0 : T.sup e = 0 := by dsimp [T]; rw [if_neg h1, if_neg h2]
                        have hlt : (z e).val < 1 := by simpa [h0] using (z e).isLt
                        exact (Nat.lt_one_iff.mp hlt).symm
                  right_inv := fun a => by
                    ext
                    · simp
                    · dsimp only
                      rw [dif_neg hne_sym, dif_pos rfl]
                      simp }
              rw [WireTerm.eval, Fintype.sum_equiv e2 _ (fun ab =>
                (if Fin.cast (by simp [D]) (xd pxw x (Sym2.mem_mk_left x w)) = ab.1
                  then (1 : ZMod 2) else 0) *
                (if Fin.cast (by simp [D]) (xd pxw w (Sym2.mem_mk_right x w)) = ab.2
                  then 1 else 0) *
                (if ab.1 = ab.2 then 1 else 0)) (fun z => by
                  have h3 : (Finset.univ : Finset V) =
                      insert x (insert w (insert y
                        (((Finset.univ.erase x).erase w).erase y))) := by
                    ext v; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
                      ne_eq, and_true, true_iff]; tauto
                  rw [h3]
                  rw [Finset.prod_insert (by simp [hxw, hxy]),
                    Finset.prod_insert (by simp [hxy, hyw, eq_comm]),
                    Finset.prod_insert (by simp [hxy, hyw, eq_comm])]
                  have hrest : (∏ v ∈ (((Finset.univ : Finset V).erase x).erase w).erase y,
                      T.localMap v (fun p hv => xd p v hv) (fun e _ => z e)) = 1 := by
                    refine Finset.prod_eq_one fun v hv => ?_
                    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                    have hvw : v ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
                    have hvx : v ≠ x :=
                      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).1
                    dsimp only [T]
                    rw [dif_neg hvx, dif_neg hvw, dif_neg hvy]
                  rw [hrest, mul_one]
                  dsimp only [T, e2]
                  rw [dif_pos rfl, dif_neg (Ne.symm hxw), dif_pos rfl,
                    dif_neg (Ne.symm hxy), dif_neg hyw, dif_pos rfl, mul_assoc]
                  rfl)]
              set bx : Fin 2 := Fin.cast (by simp [D]) (xd pxw x (Sym2.mem_mk_left x w))
              set bw : Fin 2 := Fin.cast (by simp [D]) (xd pxw w (Sym2.mem_mk_right x w))
              rw [Fintype.sum_prod_type, Finset.sum_eq_single bx]
              · rw [Finset.sum_eq_single bx]
                · dsimp only
                  rw [if_pos rfl, one_mul, mul_one, wireArray]
                  by_cases hbxw : bx = bw
                  · rw [if_pos hbxw.symm, if_pos]
                    intro p u v hu hv
                    by_cases hp : p = pxw
                    · subst hp
                      rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
                        rcases Sym2.mem_iff.mp hv with rfl | rfl
                      · rfl
                      · simpa [bx, bw] using hbxw
                      · simpa [bx, bw] using hbxw.symm
                      · rfl
                    · have hD0 : D p = 0 := if_neg hp
                      apply Fin.ext
                      have hu0 : (xd p u hu).val < 1 := by simpa [hD0] using (xd p u hu).isLt
                      have hv0 : (xd p v hv).val < 1 := by simpa [hD0] using (xd p v hv).isLt
                      omega
                  · rw [if_neg (Ne.symm hbxw), if_neg]
                    intro hall
                    apply hbxw
                    apply Fin.ext
                    simpa [bx, bw] using
                      congrArg Fin.val
                        (hall pxw x w (Sym2.mem_mk_left x w) (Sym2.mem_mk_right x w))
                · intro b _ hb; simp [hb.symm]
                · intro hb; exact absurd (Finset.mem_univ bx) hb
              · intro a _ ha; simp [ha.symm]
              · intro ha; exact absurd (Finset.mem_univ bx) ha }
        have hM : ∀ j : Fin I.k,
            (∑ e : G.E, G.price e * ((I.terms j).sup e : ℝ)) ≤ d pxy + d pyw := by
          intro j
          let ep : G.E := pxy
          let eq : G.E := pyw
          have hne_pair : ep ≠ eq := hne_pair
          have hsub : (∑ e ∈ Finset.univ, G.price e * ((I.terms j).sup e : ℝ)) =
              d pxy + d pyw := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ep)]
            rw [← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ eq⟩)]
            have hrest : (∑ e ∈ (Finset.univ.erase ep).erase eq,
                G.price e * ((I.terms j).sup e : ℝ)) = 0 := by
              refine Finset.sum_eq_zero fun e he => ?_
              have h1 : e ≠ eq := (Finset.mem_erase.mp he).1
              have h2 : e ≠ ep := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
              have hs : (I.terms j).sup e = 0 := by
                dsimp [I, T]
                rw [if_neg (fun h => h2 (Subtype.ext h)), if_neg (fun h => h1 (Subtype.ext h))]
              rw [hs, Nat.cast_zero, mul_zero]
            rw [hrest, add_zero]
            dsimp only [I, T, G, completeSupplyGraph, ep, eq]
            rw [if_pos rfl, if_neg hne_sym, if_pos rfl]
            simp
          exact le_of_eq hsub
        have h3 := hadm.2 G (fun e => by
          exact le_of_eq (sym2Dist_wirePair d (e : WirePair V))) D I (d pxy + d pyw) hM
        have hD_sum : (∑ p : WirePair V, d p * (D p : ℝ)) = d pxw := by
          rw [Finset.sum_eq_single pxw]
          · have : D pxw = 1 := if_pos rfl
            rw [this, Nat.cast_one, mul_one]
          · intro p _ hp
            have : D p = 0 := if_neg hp
            rw [this, Nat.cast_zero, mul_zero]
          · intro hp; exact absurd (Finset.mem_univ pxw) hp
        have hlog1 : Real.logb 2 ((I.k : ℕ) : ℝ) = 0 := by simp [I]
        rw [hD_sum, hlog1, mul_zero, add_zero] at h3
        simpa [pxw, pxy, pyw, sym2Dist_mk, pairDistMatrix, dif_neg hxw, dif_neg hxy, dif_neg hyw]
          using h3

/-- Midpoint convexity inequality `(4)` (`geometry.md §2`) for any `HomogeneousAdmissible`
finite configuration. -/
theorem midpoint_ineq_eq4 {V : Type} [Fintype V] [DecidableEq V]
    (d : WirePair V → ℝ) (hadm : HomogeneousAdmissible V d)
    (A₀ A₁ U B₀ B₁ Vp : V)
    (hUA₀ : sym2Dist d s(A₀, U) ≤ sym2Dist d s(A₀, A₁) / 2)
    (hUA₁ : sym2Dist d s(A₁, U) ≤ sym2Dist d s(A₀, A₁) / 2)
    (hVB₀ : sym2Dist d s(B₀, Vp) ≤ sym2Dist d s(B₀, B₁) / 2)
    (hVB₁ : sym2Dist d s(B₁, Vp) ≤ sym2Dist d s(B₀, B₁) / 2) :
    sym2Dist d s(U, Vp) ≤ (sym2Dist d s(A₀, B₀) + sym2Dist d s(A₁, B₁)) / 2 := by
  let φ : Fin 6 → V := ![A₀, A₁, U, B₀, B₁, Vp]
  have hφ_A : ∀ a : Fin 2, φ (siteA a) = if a = 0 then A₀ else A₁ := fun a => by
    fin_cases a <;> rfl
  have hφ_B : ∀ b : Fin 2, φ (siteB b) = if b = 0 then B₀ else B₁ := fun b => by
    fin_cases b <;> rfl
  have hφ_U : φ siteU = U := rfl
  have hφ_V : φ siteV = Vp := rfl
  let p := sym2Dist d (Sym2.map φ pairAA.1)
  let q := sym2Dist d (Sym2.map φ pairBB.1)
  have hp_eq : p = sym2Dist d s(A₀, A₁) := rfl
  have hq_eq : q = sym2Dist d s(B₀, B₁) := rfl
  have hp0 : sym2Dist d (Sym2.map φ (pairAU 0).1) ≤ p / 2 := by
    change sym2Dist d s(A₀, U) ≤ p / 2; rw [hp_eq]; exact hUA₀
  have hp1 : sym2Dist d (Sym2.map φ (pairAU 1).1) ≤ p / 2 := by
    change sym2Dist d s(A₁, U) ≤ p / 2; rw [hp_eq]; exact hUA₁
  have hq0 : sym2Dist d (Sym2.map φ (pairBV 0).1) ≤ q / 2 := by
    change sym2Dist d s(B₀, Vp) ≤ q / 2; rw [hq_eq]; exact hVB₀
  have hq1 : sym2Dist d (Sym2.map φ (pairBV 1).1) ≤ q / 2 := by
    change sym2Dist d s(B₁, Vp) ≤ q / 2; rw [hq_eq]; exact hVB₁
  have htri : ∀ x y w : V, |sym2Dist d s(x, w) - sym2Dist d s(y, w)| ≤ sym2Dist d s(x, y) := by
    intro x y w
    rw [abs_le]
    have h1 := homogeneousAdmissible_tri d hadm x y w
    have h2 := homogeneousAdmissible_tri d hadm y x w
    have hs1 : sym2Dist d s(y, x) = sym2Dist d s(x, y) := by rw [Sym2.eq_swap]
    have hs2 : sym2Dist d s(x, w) = sym2Dist d s(w, x) := by rw [Sym2.eq_swap]
    have hs3 : sym2Dist d s(y, w) = sym2Dist d s(w, y) := by rw [Sym2.eq_swap]
    constructor <;> linarith
  have hbound : ∀ (k m : ℕ), 1 ≤ m →
      sym2Dist d s(U, Vp) ≤
        (sym2Dist d s(A₀, B₀) + sym2Dist d s(A₁, B₁)) / 2 +
          p / (2 ^ (k + 1)) +
          ((2 * (k : ℝ) + 1) * p + q + (∑ vq : WirePair V, d vq) * ((k + 2 : ℕ) : ℝ)) /
            (m : ℝ) := by
    intro k m hm
    let Bbase : ∀ a b : Fin 2, TermsBundle (G6 d hadm.1 φ) (D_leaf m (2 ^ m) a b 0) :=
      fun a b => baseLeafBundle m a b
    let z0 : Fin 2 → Fin 2 → ℝ := fun a b => (m : ℝ) * sym2Dist d (Sym2.map φ (pairAB a b).1)
    have hz_row : ∀ a : Fin 2, |z0 a 0 - z0 a 1| ≤ (m : ℝ) * q := by
      intro a
      dsimp only [z0]
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
      have hsub : |sym2Dist d s(φ (siteA a), φ (siteB 0)) -
          sym2Dist d s(φ (siteA a), φ (siteB 1))| ≤ sym2Dist d s(φ (siteB 0), φ (siteB 1)) := by
        simpa only [Sym2.eq_swap] using htri (φ (siteB 0)) (φ (siteB 1)) (φ (siteA a))
      change |sym2Dist d s(φ (siteA a), φ (siteB 0)) -
          sym2Dist d s(φ (siteA a), φ (siteB 1))| ≤ sym2Dist d s(φ (siteB 0), φ (siteB 1))
      exact hsub
    have hz_col : ∀ b : Fin 2, |z0 0 b - z0 1 b| ≤ (m : ℝ) * p := by
      intro b
      dsimp only [z0]
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
      change |sym2Dist d s(φ (siteA 0), φ (siteB b)) -
          sym2Dist d s(φ (siteA 1), φ (siteB b))| ≤ sym2Dist d s(φ (siteA 0), φ (siteA 1))
      exact htri (φ (siteA 0)) (φ (siteA 1)) (φ (siteB b))
    obtain ⟨Btop, himpl, hkb, hpb⟩ := buildClip hm k 0 k (Nat.zero_add k) Bbase
      (fun a b => baseLeafBundle_impl m a b) z0 0 (fun _ _ => le_rfl)
      (fun a b => by simpa [z0] using baseLeafBundle_price (d := d) (hd := hadm.1) (φ := φ) m a b)
      hp0 hp1 hq0 hq1 hz_row hz_col
    let I : WireImpl (G6 d hadm.1 φ) (D_top m (2 ^ m) k) :=
      { k := Btop.k
        k_pos := Btop.k_pos
        terms := Btop.terms
        correct := D_top_wireArray m k Btop himpl }
    have hlog_le : Real.logb 2 (I.k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      have hk_r : (I.k : ℝ) ≤ (2 ^ (k + 2) : ℝ) := by exact_mod_cast (by simpa using hkb)
      have hpos : (0 : ℝ) < (I.k : ℝ) := by exact_mod_cast I.k_pos
      calc Real.logb 2 (I.k : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (k + 2)) := by
            exact_mod_cast Real.logb_le_logb_of_le (by norm_num) hpos (by simpa using hk_r)
        _ = ((k + 2 : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    have hC_nonneg : 0 ≤ ∑ vq : WirePair V, d vq :=
      Finset.sum_nonneg fun vq _ => hadm.1 vq
    have hM_bound := homogeneous_form_eq3_push_of_homogeneous d hadm φ (G6 d hadm.1 φ)
      (fun _ => le_rfl) (D_top m (2 ^ m) k) I _ hpb
    have hdem_eq : (∑ e : WirePair (Fin 6),
          sym2Dist d (Sym2.map φ e.1) * (D_top m (2 ^ m) k e : ℝ)) =
        (m : ℝ) * sym2Dist d s(U, Vp) +
          ((k + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ) * p) + (2 ^ m : ℝ) * q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pairUV)]
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨pairAA_ne_pairUV, Finset.mem_univ pairAA⟩)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨pairAA_ne_pairBB.symm,
        Finset.mem_erase.mpr ⟨pairBB_ne_pairUV, Finset.mem_univ pairBB⟩⟩)]
      have hrest : (∑ e ∈ ((Finset.univ.erase pairUV).erase pairAA).erase pairBB,
          sym2Dist d (Sym2.map φ e.1) * (D_top m (2 ^ m) k e : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have h1 : e ≠ pairBB := (Finset.mem_erase.mp he).1
        have h2 : e ≠ pairAA := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        have h3 : e ≠ pairUV :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2).1
        have hD : D_top m (2 ^ m) k e = 0 := by
          dsimp only [D_top]; rw [if_neg h3, if_neg h2, if_neg h1]
        rw [hD, Nat.cast_zero, mul_zero]
      have hdUV : D_top m (2 ^ m) k pairUV = m := if_pos rfl
      have hdAA : D_top m (2 ^ m) k pairAA = 2 ^ m * (k + 1) := by
        dsimp only [D_top]; rw [if_neg pairAA_ne_pairUV, if_pos rfl]
      have hdBB : D_top m (2 ^ m) k pairBB = 2 ^ m := by
        dsimp only [D_top]; rw [if_neg pairBB_ne_pairUV, if_neg pairAA_ne_pairBB.symm, if_pos rfl]
      rw [hrest, hdUV, hdAA, hdBB, add_zero]
      have hUV_eq : sym2Dist d (Sym2.map φ pairUV.1) = sym2Dist d s(U, Vp) := rfl
      push_cast
      rw [hUV_eq]
      dsimp only [p, q]
      ring
    have hz_cross : |(z0 0 0 - z0 1 0) - (z0 0 1 - z0 1 1)| ≤ 2 * ((m : ℝ) * p) := by
      have h0 := abs_le.mp (hz_col 0)
      have h1 := abs_le.mp (hz_col 1)
      rw [abs_le]
      constructor <;> linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have htotal : (m : ℝ) * sym2Dist d s(U, Vp) ≤
        (m : ℝ) * ((sym2Dist d s(A₀, B₀) + sym2Dist d s(A₁, B₁)) / 2) +
          (m : ℝ) * (p / (2 ^ (k + 1))) +
          ((2 * (k : ℝ) + 1) * p + q + (∑ vq : WirePair V, d vq) * ((k + 2 : ℕ) : ℝ)) := by
      have h1 : (z0 0 0 + z0 1 1) / 2 =
          (m : ℝ) * ((sym2Dist d s(A₀, B₀) + sym2Dist d s(A₁, B₁)) / 2) := by
        dsimp only [z0]
        have he0 : sym2Dist d (Sym2.map φ (pairAB 0 0).1) = sym2Dist d s(A₀, B₀) := rfl
        have he1 : sym2Dist d (Sym2.map φ (pairAB 1 1).1) = sym2Dist d s(A₁, B₁) := rfl
        rw [he0, he1]; ring
      have h2 : |(z0 0 0 - z0 1 0) - (z0 0 1 - z0 1 1)| / (4 * 2 ^ k) ≤
          (m : ℝ) * (p / (2 ^ (k + 1))) := by
        have hden : (0 : ℝ) < 4 * 2 ^ k := by positivity
        calc |(z0 0 0 - z0 1 0) - (z0 0 1 - z0 1 1)| / (4 * 2 ^ k)
            ≤ (2 * ((m : ℝ) * p)) / (4 * 2 ^ k) := div_le_div_of_nonneg_right hz_cross hden.le
          _ = (m : ℝ) * (p / (2 ^ (k + 1))) := by rw [pow_succ]; ring
      have h3 : (∑ vq : WirePair V, d vq) * Real.logb 2 (I.k : ℝ) ≤
          (∑ vq : WirePair V, d vq) * ((k + 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le hC_nonneg
      push_cast at hM_bound hdem_eq h1 h2 h3 ⊢
      linarith [hM_bound, hdem_eq, h1, h2, h3]
    rw [← le_div_iff₀' hm_pos] at htotal
    calc sym2Dist d s(U, Vp)
        ≤ ((m : ℝ) * ((sym2Dist d s(A₀, B₀) + sym2Dist d s(A₁, B₁)) / 2) +
            (m : ℝ) * (p / (2 ^ (k + 1))) +
            ((2 * (k : ℝ) + 1) * p + q + (∑ vq : WirePair V, d vq) * ((k + 2 : ℕ) : ℝ))) /
            (m : ℝ) := htotal
      _ = (sym2Dist d s(A₀, B₀) + sym2Dist d s(A₁, B₁)) / 2 +
            p / (2 ^ (k + 1)) +
            ((2 * (k : ℝ) + 1) * p + q + (∑ vq : WirePair V, d vq) * ((k + 2 : ℕ) : ℝ)) /
              (m : ℝ) := by
          field_simp [hm_pos.ne']
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p / (2 ^ (k + 1)) ≤ ε / 2 := by
    by_cases hp0' : p = 0
    · exact ⟨0, by rw [hp0', zero_div]; linarith⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / (2 * p) by
        exact div_pos hε (mul_pos (by norm_num)
          (lt_of_le_of_ne (sym2Dist_nonneg d hadm.1 _) (Ne.symm hp0'))))
      refine ⟨k, ?_⟩
      have hk1 : (1 : ℝ) / (2 ^ (k + 1)) ≤ 1 / ((k : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
      have hdiv : p / (2 ^ (k + 1)) ≤ p * (ε / (2 * p)) := by
        calc p / (2 ^ (k + 1)) = p * (1 / (2 ^ (k + 1))) := by ring
          _ ≤ p * (1 / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hk1 (sym2Dist_nonneg d hadm.1 _)
          _ ≤ p * (ε / (2 * p)) :=
            mul_le_mul_of_nonneg_left hk.le (sym2Dist_nonneg d hadm.1 _)
      have hpe : p * (ε / (2 * p)) = ε / 2 := by field_simp [hp0']
      linarith
  let num : ℝ := (2 * (k : ℝ) + 1) * p + q + (∑ vq : WirePair V, d vq) * ((k + 2 : ℕ) : ℝ)
  have hnum : 0 ≤ num := by
    have hC_nonneg : 0 ≤ ∑ vq : WirePair V, d vq := Finset.sum_nonneg fun vq _ => hadm.1 vq
    have hp_nn : 0 ≤ p := sym2Dist_nonneg d hadm.1 _
    have hq_nn : 0 ≤ q := sym2Dist_nonneg d hadm.1 _
    dsimp only [num]
    positivity
  obtain ⟨m, hm1, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ num / (m : ℝ) ≤ ε / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / (2 * (num + 1)) by positivity)
    refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
    have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast
    calc num / ((n : ℝ) + 1) ≤ (num + 1) * (1 / ((n : ℝ) + 1)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
      _ ≤ (num + 1) * (ε / (2 * (num + 1))) :=
          mul_le_mul_of_nonneg_left hn.le (by linarith)
      _ = ε / 2 := by field_simp
  linarith [hbound k m hm1]

end MidpointConvexity

/-! ### `geometry.md §2` Part B: Countable Midpoint Tower, Quotient, Completion, and `(5)` -/

section GeodesicCompletion

/-- Surjective pairing `ℕ × ℕ → ℕ` using squares, with self-contained left/right bounds. -/
def pairSq (a b : ℕ) : ℕ :=
  (a + b + 1) * (a + b + 1) + a

/-- Left-inverse unpairing `ℕ → ℕ × ℕ` with both components `≤ k`. -/
def unpairSq (k : ℕ) : ℕ × ℕ :=
  let s := Nat.sqrt k
  let a := k - s * s
  (a, s - 1 - a)

theorem unpairSq_fst_le (k : ℕ) : (unpairSq k).1 ≤ k :=
  Nat.sub_le _ _

theorem unpairSq_snd_le (k : ℕ) : (unpairSq k).2 ≤ k := by
  dsimp only [unpairSq]
  have h1 : Nat.sqrt k ≤ Nat.sqrt k * Nat.sqrt k := Nat.le_mul_self _
  have h2 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  omega

theorem unpairSq_pairSq (a b : ℕ) : unpairSq (pairSq a b) = (a, b) := by
  dsimp only [unpairSq, pairSq]
  set s := a + b + 1
  have hlo : s * s ≤ s * s + a := Nat.le_add_right _ _
  have hhi : s * s + a < (s + 1) ^ 2 := by
    have ha : a < s := by omega
    rw [sq]; nlinarith
  have hge : s ≤ Nat.sqrt (s * s + a) := Nat.le_sqrt.mpr hlo
  have hlt : Nat.sqrt (s * s + a) < s + 1 := Nat.sqrt_lt'.mpr hhi
  have hsq : Nat.sqrt (s * s + a) = s := by omega
  rw [hsq, Nat.add_sub_cancel_left]
  congr 1
  dsimp only [s]
  omega

/-- Stage `n` type obtained by adjoining `n` midpoints to `V`. -/
def MidStage (V : Type) : ℕ → Type
  | 0 => V
  | n + 1 => Option (MidStage V n)

instance instFintypeMidStage (V : Type) [Fintype V] : ∀ n : ℕ, Fintype (MidStage V n)
  | 0 => inferInstanceAs (Fintype V)
  | n + 1 =>
    letI := instFintypeMidStage V n
    inferInstanceAs (Fintype (Option (MidStage V n)))

instance instDecidableEqMidStage (V : Type) [DecidableEq V] :
    ∀ n : ℕ, DecidableEq (MidStage V n)
  | 0 => inferInstanceAs (DecidableEq V)
  | n + 1 =>
    letI := instDecidableEqMidStage V n
    inferInstanceAs (DecidableEq (Option (MidStage V n)))

/-- Lift an element of stage `m` into stage `n` for `m ≤ n`. -/
def liftLe {V : Type} : ∀ (m n : ℕ), m ≤ n → MidStage V m → MidStage V n
  | m, 0, hle, x =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hle
    hm ▸ x
  | m, n + 1, hle, x =>
    if hm : m = n + 1 then hm ▸ x else some (liftLe m n (by omega) x)

theorem liftLe_self {V : Type} (m : ℕ) (hle : m ≤ m) (x : MidStage V m) :
    liftLe m m hle x = x := by
  cases m with
  | zero => rfl
  | succ m => dsimp only [liftLe]; exact dif_pos rfl

theorem liftLe_succ_of_le {V : Type} {m n : ℕ} (hle : m ≤ n) (x : MidStage V m) :
    liftLe m (n + 1) (by omega) x = some (liftLe m n hle x) := by
  dsimp only [liftLe]
  exact dif_neg (by omega)

theorem liftLe_injective {V : Type} :
    ∀ (m n : ℕ) (hle : m ≤ n), Function.Injective (liftLe (V := V) m n hle)
  | m, 0, hle => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hle
    intro x y hxy
    exact hxy
  | m, n + 1, hle => by
    by_cases hm : m = n + 1
    · subst hm
      intro x y hxy
      simpa [liftLe_self] using hxy
    · intro x y hxy
      have h' : m ≤ n := by omega
      rw [liftLe_succ_of_le h', liftLe_succ_of_le h'] at hxy
      exact liftLe_injective m n h' (Option.some.inj hxy)

theorem liftLe_trans {V : Type} :
    ∀ (m n k : ℕ) (h1 : m ≤ n) (h2 : n ≤ k) (x : MidStage V m),
      liftLe n k h2 (liftLe m n h1 x) = liftLe m k (le_trans h1 h2) x
  | m, n, 0, h1, h2, x => by
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h2
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h1
    rfl
  | m, n, k + 1, h1, h2, x => by
    by_cases hnk : n = k + 1
    · subst hnk; rw [liftLe_self]
    · have hnk' : n ≤ k := by omega
      have hmk' : m ≤ k := le_trans h1 hnk'
      rw [liftLe_succ_of_le hnk', liftLe_succ_of_le hmk', liftLe_trans m n k h1 hnk' x]

/-- Stage of birth of an element in `V ⊕ ℕ`. -/
def birthStage {V : Type} : V ⊕ ℕ → ℕ
  | Sum.inl _ => 0
  | Sum.inr k => k + 1

/-- Embed `x : V ⊕ ℕ` into `MidStage V n` whenever `birthStage x ≤ n`. -/
def embedStage {V : Type} : ∀ (x : V ⊕ ℕ) (n : ℕ), birthStage x ≤ n → MidStage V n
  | Sum.inl v, n, hle => liftLe 0 n hle v
  | Sum.inr k, n, hle => liftLe (k + 1) n hle (none : MidStage V (k + 1))

theorem embedStage_injective {V : Type} (n : ℕ) {x y : V ⊕ ℕ}
    (hx : birthStage x ≤ n) (hy : birthStage y ≤ n)
    (heq : embedStage x n hx = embedStage y n hy) : x = y := by
  induction n with
  | zero =>
    cases x with
    | inl vx =>
      cases y with
      | inl vy =>
        have hv : vx = vy := by dsimp only [embedStage, liftLe] at heq; exact heq
        rw [hv]
      | inr ky => simp [birthStage] at hy
    | inr kx => simp [birthStage] at hx
  | succ n ih =>
    cases x with
    | inl vx =>
      cases y with
      | inl vy =>
        dsimp only [birthStage] at hx
        congr 1
        exact liftLe_injective 0 (n + 1) hx heq
      | inr ky =>
        dsimp only [birthStage] at hx hy
        by_cases hky : ky = n
        · subst hky
          have h0 : 0 ≤ ky := Nat.zero_le ky
          dsimp only [embedStage] at heq
          erw [liftLe_succ_of_le h0, liftLe_self] at heq
          exact absurd heq (Option.some_ne_none _)
        · have hky' : ky + 1 ≤ n := by omega
          dsimp only [embedStage] at heq
          erw [liftLe_succ_of_le (Nat.zero_le n), liftLe_succ_of_le hky'] at heq
          have := ih (Nat.zero_le n) hky' (Option.some.inj heq)
          exact absurd this (by simp)
    | inr kx =>
      cases y with
      | inl vy =>
        dsimp only [birthStage] at hx hy
        by_cases hkx : kx = n
        · subst hkx
          dsimp only [embedStage] at heq
          erw [liftLe_self, liftLe_succ_of_le (Nat.zero_le kx)] at heq
          exact absurd heq.symm (Option.some_ne_none _)
        · have hkx' : kx + 1 ≤ n := by omega
          dsimp only [embedStage] at heq
          erw [liftLe_succ_of_le hkx', liftLe_succ_of_le (Nat.zero_le n)] at heq
          have := ih hkx' (Nat.zero_le n) (Option.some.inj heq)
          exact absurd this (by simp)
      | inr ky =>
        dsimp only [birthStage] at hx hy
        by_cases hkx : kx = n <;> by_cases hky : ky = n
        · rw [hkx, hky]
        · subst hkx
          have hky' : ky + 1 ≤ kx := by omega
          dsimp only [embedStage] at heq
          erw [liftLe_self, liftLe_succ_of_le hky'] at heq
          exact absurd heq.symm (Option.some_ne_none _)
        · subst hky
          have hkx' : kx + 1 ≤ ky := by omega
          dsimp only [embedStage] at heq
          erw [liftLe_succ_of_le hkx', liftLe_self] at heq
          exact absurd heq (Option.some_ne_none _)
        · have hkx' : kx + 1 ≤ n := by omega
          have hky' : ky + 1 ≤ n := by omega
          dsimp only [embedStage] at heq
          erw [liftLe_succ_of_le hkx', liftLe_succ_of_le hky'] at heq
          exact ih hkx' hky' (Option.some.inj heq)

theorem embedStage_liftLe {V : Type} (x : V ⊕ ℕ) {m n : ℕ} (hm : birthStage x ≤ m) (hmn : m ≤ n) :
    liftLe m n hmn (embedStage x m hm) = embedStage x n (le_trans hm hmn) := by
  cases x with
  | inl v => exact liftLe_trans 0 m n hm hmn v
  | inr k => exact liftLe_trans (k + 1) m n hm hmn none

/-- Bijection `V ⊕ ℕ ≃ ℕ` when `V` is finite, putting `V` in `< Fintype.card V`. -/
noncomputable def codeSum {V : Type} [Fintype V] : V ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun v => (Fintype.equivFin V v).val) (fun k => Fintype.card V + k)
  invFun c :=
    if h : c < Fintype.card V then Sum.inl ((Fintype.equivFin V).symm ⟨c, h⟩)
    else Sum.inr (c - Fintype.card V)
  left_inv x := by
    cases x with
    | inl v =>
      dsimp only [Sum.elim]
      rw [dif_pos (Fintype.equivFin V v).isLt]
      simp
    | inr k =>
      dsimp only [Sum.elim]
      rw [dif_neg (by omega), Nat.add_sub_cancel_left]
  right_inv c := by
    by_cases h : c < Fintype.card V
    · dsimp only; rw [dif_pos h]; simp
    · dsimp only; rw [dif_neg h, Sum.elim_inr]; omega

theorem birthStage_codeSum_symm_le {V : Type} [Fintype V] [Nonempty V] (c : ℕ) :
    birthStage (codeSum (V := V).symm c) ≤ c := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  dsimp only [codeSum, Equiv.coe_fn_symm_mk]
  by_cases h : c < Fintype.card V
  · rw [dif_pos h]; exact Nat.zero_le c
  · rw [dif_neg h]; dsimp only [birthStage]; omega

/-- Admissible stage state at round `n`. -/
structure StageState (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) where
  d : WirePair (MidStage V n) → ℝ
  adm : IsAdmissibleWireCost (MidStage V n) d

theorem isAdmissibleWireCost_changeInst {α : Type} (iF₁ iF₂ : Fintype α)
    (iD₁ iD₂ : DecidableEq α) (d : WirePair α → ℝ)
    (h : @IsAdmissibleWireCost α iF₁ iD₁ d) :
    @IsAdmissibleWireCost α iF₂ iD₂ d := by
  cases Subsingleton.elim iF₁ iF₂
  cases Subsingleton.elim iD₁ iD₂
  exact h

/-- Build the tower of admissible finite wire metrics for all stages `n : ℕ`. -/
noncomputable def towerState {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) : ∀ n : ℕ, StageState V n
  | 0 =>
    ⟨pairDist M.distMat M.symm,
      isAdmissibleWireCost_changeInst _ _ _ _ _
        (admissibleWireMetric_to_isAdmissibleWireCost M)⟩
  | n + 1 =>
    let st := towerState M n
    let ab := unpairSq n
    let A := embedStage (codeSum (V := V).symm ab.1) n
      (le_trans (birthStage_codeSum_symm_le ab.1) (unpairSq_fst_le n))
    let B := embedStage (codeSum (V := V).symm ab.2) n
      (le_trans (birthStage_codeSum_symm_le ab.2) (unpairSq_snd_le n))
    let hex := midpoint_extension st.d st.adm A B
    ⟨Classical.choose hex,
      isAdmissibleWireCost_changeInst _ _ _ _ _ (Classical.choose_spec hex).1⟩

theorem towerState_succ_old {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (n : ℕ) (u v : MidStage V n) (huv : u ≠ v) :
    (towerState M (n + 1)).d (mkWirePair (fun h => huv (Option.some.inj h))) =
      (towerState M n).d (mkWirePair huv) := by
  dsimp only [towerState]
  exact (Classical.choose_spec (midpoint_extension (towerState M n).d (towerState M n).adm
    _ _)).2.1 u v huv

theorem towerState_succ_mid_left {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (n : ℕ) :
    let st := towerState M n
    let ab := unpairSq n
    let A := embedStage (codeSum (V := V).symm ab.1) n
      (le_trans (birthStage_codeSum_symm_le ab.1) (unpairSq_fst_le n))
    let B := embedStage (codeSum (V := V).symm ab.2) n
      (le_trans (birthStage_codeSum_symm_le ab.2) (unpairSq_snd_le n))
    (towerState M (n + 1)).d (mkWirePair (Option.some_ne_none A)) =
      pairDistMatrix st.d A B / 2 := by
  dsimp only [towerState]
  exact (Classical.choose_spec (midpoint_extension (towerState M n).d (towerState M n).adm
    _ _)).2.2.1

theorem towerState_succ_mid_right {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (n : ℕ) :
    let st := towerState M n
    let ab := unpairSq n
    let A := embedStage (codeSum (V := V).symm ab.1) n
      (le_trans (birthStage_codeSum_symm_le ab.1) (unpairSq_fst_le n))
    let B := embedStage (codeSum (V := V).symm ab.2) n
      (le_trans (birthStage_codeSum_symm_le ab.2) (unpairSq_snd_le n))
    (towerState M (n + 1)).d (mkWirePair (Option.some_ne_none B)) =
      pairDistMatrix st.d A B / 2 := by
  dsimp only [towerState]
  exact (Classical.choose_spec (midpoint_extension (towerState M n).d (towerState M n).adm
    _ _)).2.2.2

theorem towerState_lift_sym2Dist {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) :
    ∀ (m n : ℕ) (hle : m ≤ n) (u v : MidStage V m),
      sym2Dist (towerState M n).d s(liftLe m n hle u, liftLe m n hle v) =
        sym2Dist (towerState M m).d s(u, v)
  | m, 0, hle, u, v => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hle
    rfl
  | m, n + 1, hle, u, v => by
    by_cases hm : m = n + 1
    · subst hm; rw [liftLe_self, liftLe_self]
    · have h' : m ≤ n := by omega
      rw [liftLe_succ_of_le h', liftLe_succ_of_le h']
      have ih := towerState_lift_sym2Dist M m n h' u v
      rw [← ih]
      set u' := liftLe m n h' u
      set v' := liftLe m n h' v
      by_cases huv : u' = v'
      · rw [huv]
        erw [sym2Dist_diag, sym2Dist_diag]
      · conv_lhs => erw [sym2Dist_mk, pairDistMatrix, dif_neg (fun h => huv (Option.some.inj h))]
        conv_rhs => rw [sym2Dist_mk, pairDistMatrix, dif_neg huv]
        exact towerState_succ_old M n u' v' huv

/-- Wrapper type carrying the countable midpoint-extended pseudometric on `V ⊕ ℕ`. -/
structure MidTower (V : Type) where
  val : V ⊕ ℕ

/-- Countable midpoint operation on `MidTower V`. -/
noncomputable def midRaw {V : Type} [Fintype V] (x y : MidTower V) : MidTower V :=
  ⟨Sum.inr (pairSq (codeSum x.val) (codeSum y.val))⟩

/-- Stable distance on `MidTower V` evaluated at `max (birthStage x) (birthStage y)`. -/
noncomputable def midTowerDist {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (x y : MidTower V) : ℝ :=
  let N := max (birthStage x.val) (birthStage y.val)
  sym2Dist (towerState M N).d
    s(embedStage x.val N (le_max_left _ _), embedStage y.val N (le_max_right _ _))

theorem midTowerDist_eq_at {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (x y : MidTower V) (K : ℕ)
    (hx : birthStage x.val ≤ K) (hy : birthStage y.val ≤ K) :
    midTowerDist M x y =
      sym2Dist (towerState M K).d s(embedStage x.val K hx, embedStage y.val K hy) := by
  dsimp only [midTowerDist]
  set N := max (birthStage x.val) (birthStage y.val)
  have hNK : N ≤ K := max_le hx hy
  have h1 := towerState_lift_sym2Dist M N K hNK
    (embedStage x.val N (le_max_left _ _)) (embedStage y.val N (le_max_right _ _))
  rw [embedStage_liftLe x.val _ hNK, embedStage_liftLe y.val _ hNK] at h1
  exact h1.symm

theorem midTowerDist_self {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (x : MidTower V) :
    midTowerDist M x x = 0 := by
  dsimp only [midTowerDist]
  exact sym2Dist_diag _ _

theorem midTowerDist_comm {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (x y : MidTower V) :
    midTowerDist M x y = midTowerDist M y x := by
  let K := max (birthStage x.val) (birthStage y.val)
  rw [midTowerDist_eq_at M x y K (le_max_left _ _) (le_max_right _ _)]
  rw [midTowerDist_eq_at M y x K (le_max_right _ _) (le_max_left _ _)]
  rw [Sym2.eq_swap]

theorem midTowerDist_nonneg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (x y : MidTower V) :
    0 ≤ midTowerDist M x y := by
  dsimp only [midTowerDist]
  exact sym2Dist_nonneg _ (towerState M _).adm.1 _

theorem midTowerDist_triangle {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (x y z : MidTower V) :
    midTowerDist M x z ≤ midTowerDist M x y + midTowerDist M y z := by
  let K := max (birthStage x.val) (max (birthStage y.val) (birthStage z.val))
  have hx : birthStage x.val ≤ K := le_max_left _ _
  have hy : birthStage y.val ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hz : birthStage z.val ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [midTowerDist_eq_at M x z K hx hz, midTowerDist_eq_at M x y K hx hy,
    midTowerDist_eq_at M y z K hy hz]
  exact homogeneousAdmissible_tri (towerState M K).d (towerState M K).adm.homogeneousAdmissible
    (embedStage x.val K hx) (embedStage y.val K hy) (embedStage z.val K hz)

theorem midTowerDist_inl {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (u v : V) :
    midTowerDist M ⟨Sum.inl u⟩ ⟨Sum.inl v⟩ = M.distMat u v := by
  rw [midTowerDist_eq_at M ⟨Sum.inl u⟩ ⟨Sum.inl v⟩ 0 (le_refl 0) (le_refl 0)]
  by_cases huv : u = v
  · subst huv; erw [sym2Dist_diag, M.diag_zero]
  · have hne : embedStage (Sum.inl u) 0 (le_refl 0) ≠ embedStage (Sum.inl v) 0 (le_refl 0) := huv
    rw [sym2Dist_mk, pairDistMatrix, dif_neg hne]
    exact pairDist_mkWirePair M.distMat M.symm hne

theorem midTowerDist_mid_left {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (x y : MidTower V) :
    midTowerDist M x (midRaw x y) = midTowerDist M x y / 2 := by
  let n := pairSq (codeSum x.val) (codeSum y.val)
  have hx : birthStage x.val ≤ n := by
    calc birthStage x.val = birthStage (codeSum (V := V).symm (codeSum x.val)) := by simp
      _ ≤ codeSum x.val := birthStage_codeSum_symm_le _
      _ ≤ n := by simpa [n] using (by
          have := unpairSq_fst_le n
          simpa [n, unpairSq_pairSq] using this)
  have hy : birthStage y.val ≤ n := by
    calc birthStage y.val = birthStage (codeSum (V := V).symm (codeSum y.val)) := by simp
      _ ≤ codeSum y.val := birthStage_codeSum_symm_le _
      _ ≤ n := by simpa [n] using (by
          have := unpairSq_snd_le n
          simpa [n, unpairSq_pairSq] using this)
  have hx1 : birthStage x.val ≤ n + 1 := Nat.le_succ_of_le hx
  have hm1 : birthStage (midRaw x y).val ≤ n + 1 := le_rfl
  rw [midTowerDist_eq_at M x (midRaw x y) (n + 1) hx1 hm1]
  rw [midTowerDist_eq_at M x y n hx hy]
  have hml : (towerState M (n + 1)).d
      (mkWirePair (Option.some_ne_none (embedStage x.val n hx))) =
      pairDistMatrix (towerState M n).d (embedStage x.val n hx) (embedStage y.val n hy) / 2 := by
    simpa [n, unpairSq_pairSq, Equiv.symm_apply_apply] using towerState_succ_mid_left M n
  have heq_x : embedStage x.val (n + 1) hx1 = some (embedStage x.val n hx) := by
    rw [← embedStage_liftLe x.val hx (Nat.le_succ n), liftLe_succ_of_le (le_refl n), liftLe_self]
  have heq_m : embedStage (midRaw x y).val (n + 1) hm1 = (none : MidStage V (n + 1)) := by
    dsimp only [midRaw, embedStage]; exact liftLe_self (n + 1) (le_refl _) none
  conv_lhs =>
    rw [heq_x, heq_m]
    erw [sym2Dist_mk, pairDistMatrix, dif_neg (Option.some_ne_none _)]
  exact hml

theorem midTowerDist_mid_right {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (x y : MidTower V) :
    midTowerDist M (midRaw x y) y = midTowerDist M x y / 2 := by
  let n := pairSq (codeSum x.val) (codeSum y.val)
  have hx : birthStage x.val ≤ n := by
    calc birthStage x.val = birthStage (codeSum (V := V).symm (codeSum x.val)) := by simp
      _ ≤ codeSum x.val := birthStage_codeSum_symm_le _
      _ ≤ n := by
          have := unpairSq_fst_le n
          simpa [n, unpairSq_pairSq] using this
  have hy : birthStage y.val ≤ n := by
    calc birthStage y.val = birthStage (codeSum (V := V).symm (codeSum y.val)) := by simp
      _ ≤ codeSum y.val := birthStage_codeSum_symm_le _
      _ ≤ n := by
          have := unpairSq_snd_le n
          simpa [n, unpairSq_pairSq] using this
  have hy1 : birthStage y.val ≤ n + 1 := Nat.le_succ_of_le hy
  have hm1 : birthStage (midRaw x y).val ≤ n + 1 := le_rfl
  rw [midTowerDist_eq_at M (midRaw x y) y (n + 1) hm1 hy1]
  rw [midTowerDist_eq_at M x y n hx hy]
  have hmr : (towerState M (n + 1)).d
      (mkWirePair (Option.some_ne_none (embedStage y.val n hy))) =
      pairDistMatrix (towerState M n).d (embedStage x.val n hx) (embedStage y.val n hy) / 2 := by
    simpa [n, unpairSq_pairSq, Equiv.symm_apply_apply] using towerState_succ_mid_right M n
  have heq_y : embedStage y.val (n + 1) hy1 = some (embedStage y.val n hy) := by
    rw [← embedStage_liftLe y.val hy (Nat.le_succ n), liftLe_succ_of_le (le_refl n), liftLe_self]
  have heq_m : embedStage (midRaw x y).val (n + 1) hm1 = (none : MidStage V (n + 1)) := by
    dsimp only [midRaw, embedStage]; exact liftLe_self (n + 1) (le_refl _) none
  conv_lhs =>
    rw [Sym2.eq_swap, heq_y, heq_m]
    erw [sym2Dist_mk, pairDistMatrix, dif_neg (Option.some_ne_none _)]
  exact hmr

theorem midTowerDist_eq4 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) (A₀ A₁ B₀ B₁ : MidTower V) :
    midTowerDist M (midRaw A₀ A₁) (midRaw B₀ B₁) ≤
      (midTowerDist M A₀ B₀ + midTowerDist M A₁ B₁) / 2 := by
  let U := midRaw A₀ A₁
  let Vp := midRaw B₀ B₁
  let K := max (max (birthStage A₀.val) (birthStage A₁.val))
    (max (birthStage U.val) (max (birthStage B₀.val) (max (birthStage B₁.val) (birthStage Vp.val))))
  have hA₀ : birthStage A₀.val ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA₁ : birthStage A₁.val ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hU : birthStage U.val ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB₀ : birthStage B₀.val ≤ K :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hB₁ : birthStage B₁.val ≤ K :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hVp : birthStage Vp.val ≤ K :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hUA₀ : sym2Dist (towerState M K).d s(embedStage A₀.val K hA₀, embedStage U.val K hU) ≤
      sym2Dist (towerState M K).d s(embedStage A₀.val K hA₀, embedStage A₁.val K hA₁) / 2 := by
    rw [← midTowerDist_eq_at M A₀ U K hA₀ hU, ← midTowerDist_eq_at M A₀ A₁ K hA₀ hA₁]
    exact le_of_eq (midTowerDist_mid_left M A₀ A₁)
  have hUA₁ : sym2Dist (towerState M K).d s(embedStage A₁.val K hA₁, embedStage U.val K hU) ≤
      sym2Dist (towerState M K).d s(embedStage A₀.val K hA₀, embedStage A₁.val K hA₁) / 2 := by
    rw [← midTowerDist_eq_at M A₁ U K hA₁ hU, ← midTowerDist_eq_at M A₀ A₁ K hA₀ hA₁]
    rw [midTowerDist_comm M A₁ U]
    exact le_of_eq (midTowerDist_mid_right M A₀ A₁)
  have hVB₀ : sym2Dist (towerState M K).d s(embedStage B₀.val K hB₀, embedStage Vp.val K hVp) ≤
      sym2Dist (towerState M K).d s(embedStage B₀.val K hB₀, embedStage B₁.val K hB₁) / 2 := by
    rw [← midTowerDist_eq_at M B₀ Vp K hB₀ hVp, ← midTowerDist_eq_at M B₀ B₁ K hB₀ hB₁]
    exact le_of_eq (midTowerDist_mid_left M B₀ B₁)
  have hVB₁ : sym2Dist (towerState M K).d s(embedStage B₁.val K hB₁, embedStage Vp.val K hVp) ≤
      sym2Dist (towerState M K).d s(embedStage B₀.val K hB₀, embedStage B₁.val K hB₁) / 2 := by
    rw [← midTowerDist_eq_at M B₁ Vp K hB₁ hVp, ← midTowerDist_eq_at M B₀ B₁ K hB₀ hB₁]
    rw [midTowerDist_comm M B₁ Vp]
    exact le_of_eq (midTowerDist_mid_right M B₀ B₁)
  have h4 := midpoint_ineq_eq4 (towerState M K).d (towerState M K).adm.homogeneousAdmissible
    (embedStage A₀.val K hA₀) (embedStage A₁.val K hA₁) (embedStage U.val K hU)
    (embedStage B₀.val K hB₀) (embedStage B₁.val K hB₁) (embedStage Vp.val K hVp)
    hUA₀ hUA₁ hVB₀ hVB₁
  rw [← midTowerDist_eq_at M U Vp K hU hVp, ← midTowerDist_eq_at M A₀ B₀ K hA₀ hB₀,
    ← midTowerDist_eq_at M A₁ B₁ K hA₁ hB₁] at h4
  exact h4

/-- Pseudo-metric tower wrapper parameterized by `M : Superlinear.AdmissibleWireMetric V`. -/
structure AdmissibleTowerPt {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Superlinear.AdmissibleWireMetric V) where
  pt : MidTower V

@[instance_reducible]
noncomputable def admissibleTowerPseudoMetric {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Superlinear.AdmissibleWireMetric V) :
    PseudoMetricSpace (AdmissibleTowerPt M) where
  dist x y := midTowerDist M x.pt y.pt
  dist_self x := midTowerDist_self M x.pt
  dist_comm x y := midTowerDist_comm M x.pt y.pt
  dist_triangle x y z := midTowerDist_triangle M x.pt y.pt z.pt

/-- Completed geodesic space `X` from `AdmissibleWireMetric V`, with isometric embedding,
midpoint operation `(4)`, and dyadic geodesic interpolation `(5)` (`geometry.md §2`). -/
structure AdmissibleGeodesicBridge {V : Type} [Fintype V] [DecidableEq V]
    (M : Superlinear.AdmissibleWireMetric V) where
  Carrier : Type
  [metric : MetricSpace Carrier]
  complete : CompleteSpace Carrier
  emb : V → Carrier
  emb_dist : ∀ u v : V, @dist Carrier metric.toDist (emb u) (emb v) = M.distMat u v
  mid : Carrier → Carrier → Carrier
  mid_dist_left : ∀ x y : Carrier,
    @dist Carrier metric.toDist x (mid x y) = @dist Carrier metric.toDist x y / 2
  mid_dist_right : ∀ x y : Carrier,
    @dist Carrier metric.toDist (mid x y) y = @dist Carrier metric.toDist x y / 2
  mid_eq4 : ∀ A₀ A₁ B₀ B₁ : Carrier,
    @dist Carrier metric.toDist (mid A₀ A₁) (mid B₀ B₁) ≤
      (@dist Carrier metric.toDist A₀ B₀ + @dist Carrier metric.toDist A₁ B₁) / 2
  seg : Carrier → Carrier → ℝ → Carrier
  seg_zero : ∀ x y : Carrier, seg x y 0 = x
  seg_one : ∀ x y : Carrier, seg x y 1 = y
  seg_dist_left : ∀ (x y : Carrier) {s : ℝ}, 0 ≤ s → s ≤ 1 →
    @dist Carrier metric.toDist x (seg x y s) = s * @dist Carrier metric.toDist x y
  seg_dist_right : ∀ (x y : Carrier) {s : ℝ}, 0 ≤ s → s ≤ 1 →
    @dist Carrier metric.toDist (seg x y s) y = (1 - s) * @dist Carrier metric.toDist x y
  seg_convex : ∀ (x y z w : Carrier) {s : ℝ}, 0 ≤ s → s ≤ 1 →
    @dist Carrier metric.toDist (seg x y s) (seg z w s) ≤
      (1 - s) * @dist Carrier metric.toDist x z + s * @dist Carrier metric.toDist y w

/-- Construct `Geometry.Cat0GeodesicSpace` once the remaining `cat0_ineq` (`geometry.md §§3–4`)
is supplied on `AdmissibleGeodesicBridge.Carrier`. -/
@[instance_reducible]
def AdmissibleGeodesicBridge.toCat0GeodesicSpace {V : Type} [Fintype V] [DecidableEq V]
    {M : Superlinear.AdmissibleWireMetric V} (B : AdmissibleGeodesicBridge M)
    (hcat0 : ∀ (z x y : B.Carrier) {s : ℝ}, 0 ≤ s → s ≤ 1 →
      @dist B.Carrier B.metric.toDist z (B.seg x y s) ^ 2 ≤
        (1 - s) * @dist B.Carrier B.metric.toDist z x ^ 2 +
          s * @dist B.Carrier B.metric.toDist z y ^ 2 -
          s * (1 - s) * @dist B.Carrier B.metric.toDist x y ^ 2) :
    Geometry.Cat0GeodesicSpace B.Carrier where
  toPseudoMetricSpace := B.metric.toPseudoMetricSpace
  seg := B.seg
  seg_zero := B.seg_zero
  seg_one := B.seg_one
  seg_dist_left := B.seg_dist_left
  seg_dist_right := B.seg_dist_right
  seg_convex := B.seg_convex
  cat0_ineq := hcat0

/-- Dyadic bisection state `(a_n, b_n, t_n)` for constructing geodesic segments `(5)`. -/
noncomputable def bisectState {X : Type*} (mid : X → X → X) (x y : X) (s : ℝ) : ℕ → X × X × ℝ
  | 0 => (x, y, max 0 (min 1 s))
  | n + 1 =>
    let st := bisectState mid x y s n
    if st.2.2 ≤ 1 / 2 then (st.1, mid st.1 st.2.1, 2 * st.2.2)
    else (mid st.1 st.2.1, st.2.1, 2 * st.2.2 - 1)

/-- Dyadic interval bounds `(u_n, v_n)` tracking `[k/2^n, (k+1)/2^n] ∋ s`. -/
noncomputable def bisectBounds (s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 =>
    let b := bisectBounds s n
    if (bisectState (fun _ a => a) () () s n).2.2 ≤ 1 / 2 then (b.1, (b.1 + b.2) / 2)
    else ((b.1 + b.2) / 2, b.2)

theorem bisectState_rem_eq {X : Type*} (mid : X → X → X) (x y : X) (s : ℝ) :
    ∀ n : ℕ, (bisectState mid x y s n).2.2 = (bisectState (fun _ a => a) () () s n).2.2
  | 0 => rfl
  | n + 1 => by
    dsimp only [bisectState]
    rw [bisectState_rem_eq mid x y s n]
    split_ifs <;> rfl

theorem bisectBounds_mem {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ n : ℕ,
      let b := bisectBounds s n
      let t := (bisectState (fun _ a => a) () () s n).2.2
      0 ≤ t ∧ t ≤ 1 ∧ b.2 - b.1 = 1 / (2 ^ n : ℝ) ∧
        s = b.1 + t * (b.2 - b.1) ∧ b.1 ≤ s ∧ s ≤ b.2
  | 0 => by
    dsimp only [bisectBounds, bisectState]
    have hclamp : max 0 (min 1 s) = s := by
      rw [min_eq_right hs1, max_eq_right hs0]
    simp [hs0, hs1]
  | n + 1 => by
    have ih := bisectBounds_mem hs0 hs1 n
    rcases ih with ⟨ht0, ht1, hlen, hs_eq, hle1, hle2⟩
    dsimp only [bisectBounds, bisectState]
    by_cases ht : (bisectState (fun _ a => a) () () s n).2.2 ≤ 1 / 2
    · rw [if_pos ht, if_pos ht]
      refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [pow_succ, ← div_div, ← hlen]; ring
      · conv_lhs => rw [hs_eq]
        dsimp only; ring
      · exact hle1
      · have : s ≤ (bisectBounds s n).1 +
            (1 / 2) * ((bisectBounds s n).2 - (bisectBounds s n).1) := by
          conv_lhs => rw [hs_eq]
          nlinarith [ht, hlen]
        dsimp only; linarith
    · rw [if_neg ht, if_neg ht]
      refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [pow_succ, ← div_div, ← hlen]; ring
      · conv_lhs => rw [hs_eq]
        dsimp only; ring
      · have : (bisectBounds s n).1 +
            (1 / 2) * ((bisectBounds s n).2 - (bisectBounds s n).1) ≤ s := by
          conv_rhs => rw [hs_eq]
          nlinarith [lt_of_not_ge ht, hlen]
        dsimp only; linarith
      · exact hle2

theorem bisectState_dist_ab {X : Type*} [MetricSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) (s : ℝ) :
    ∀ n : ℕ,
      dist (bisectState mid x y s n).1 (bisectState mid x y s n).2.1 =
        dist x y / (2 ^ n : ℝ)
  | 0 => by simp [bisectState]
  | n + 1 => by
    have ih := bisectState_dist_ab mid hL hR x y s n
    dsimp only [bisectState]
    split_ifs
    · rw [hL, ih, pow_succ]; ring
    · rw [hR, ih, pow_succ]; ring

theorem bisectState_step_dist {X : Type*} [MetricSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) (s : ℝ) (n : ℕ) :
    dist (bisectState mid x y s n).1 (bisectState mid x y (s) (n + 1)).1 ≤
      dist x y * (1 / 2) ^ (n + 1) := by
  have hab := bisectState_dist_ab mid hL hR x y s n
  dsimp only [bisectState]
  split_ifs
  · rw [dist_self]
    positivity
  · rw [hL, hab, pow_succ, one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact le_of_eq (by ring)

theorem bisectState_left_right_bound {X : Type*} [MetricSpace X] (mid : X → X → X)
    (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ n : ℕ,
      dist x (bisectState mid x y s n).1 ≤ (bisectBounds s n).1 * dist x y ∧
      dist (bisectState mid x y s n).2.1 y ≤ (1 - (bisectBounds s n).2) * dist x y
  | 0 => by simp [bisectState, bisectBounds]
  | n + 1 => by
    have ih := bisectState_left_right_bound mid hL hR x y hs0 hs1 n
    have hb := bisectBounds_mem hs0 hs1 n
    have hab := bisectState_dist_ab mid hL hR x y s n
    dsimp only [bisectBounds, bisectState]
    rw [bisectState_rem_eq mid x y s n]
    by_cases ht : (bisectState (fun _ a => a) () () s n).2.2 ≤ 1 / 2
    · rw [if_pos ht, if_pos ht]
      refine ⟨ih.1, ?_⟩
      have hlen : (bisectBounds s n).2 - (bisectBounds s n).1 = 1 / (2 ^ n : ℝ) := hb.2.2.1
      calc dist (mid (bisectState mid x y s n).1 (bisectState mid x y s n).2.1) y
          ≤ dist (mid (bisectState mid x y s n).1 (bisectState mid x y s n).2.1)
              (bisectState mid x y s n).2.1 +
            dist (bisectState mid x y s n).2.1 y := dist_triangle _ _ _
        _ = dist (bisectState mid x y s n).1 (bisectState mid x y s n).2.1 / 2 +
            dist (bisectState mid x y s n).2.1 y := by rw [hR]
        _ ≤ (dist x y / (2 ^ n : ℝ)) / 2 + (1 - (bisectBounds s n).2) * dist x y := by
            rw [hab]; exact add_le_add le_rfl ih.2
        _ = (1 / (2 ^ n : ℝ)) / 2 * dist x y + (1 - (bisectBounds s n).2) * dist x y := by
            ring
        _ = ((bisectBounds s n).2 - (bisectBounds s n).1) / 2 * dist x y +
            (1 - (bisectBounds s n).2) * dist x y := by rw [hlen]
        _ = (1 - ((bisectBounds s n).1 + (bisectBounds s n).2) / 2) * dist x y := by ring
    · rw [if_neg ht, if_neg ht]
      refine ⟨?_, ih.2⟩
      have hlen : (bisectBounds s n).2 - (bisectBounds s n).1 = 1 / (2 ^ n : ℝ) := hb.2.2.1
      calc dist x (mid (bisectState mid x y s n).1 (bisectState mid x y s n).2.1)
          ≤ dist x (bisectState mid x y s n).1 +
            dist (bisectState mid x y s n).1
              (mid (bisectState mid x y s n).1 (bisectState mid x y s n).2.1) :=
            dist_triangle _ _ _
        _ = dist x (bisectState mid x y s n).1 +
            dist (bisectState mid x y s n).1 (bisectState mid x y s n).2.1 / 2 := by rw [hL]
        _ ≤ (bisectBounds s n).1 * dist x y + (dist x y / (2 ^ n : ℝ)) / 2 := by
            rw [hab]; exact add_le_add ih.1 le_rfl
        _ = (bisectBounds s n).1 * dist x y + (1 / (2 ^ n : ℝ)) / 2 * dist x y := by ring
        _ = (bisectBounds s n).1 * dist x y +
            ((bisectBounds s n).2 - (bisectBounds s n).1) / 2 * dist x y := by rw [hlen]
        _ = ((bisectBounds s n).1 + (bisectBounds s n).2) / 2 * dist x y := by ring

theorem bisectState_convex {X : Type*} [MetricSpace X] (mid : X → X → X)
    (heq4 : ∀ a b c d : X, dist (mid a b) (mid c d) ≤ (dist a c + dist b d) / 2)
    (x y z w : X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ n : ℕ,
      dist (bisectState mid x y s n).1 (bisectState mid z w s n).1 ≤
        (1 - (bisectBounds s n).1) * dist x z + (bisectBounds s n).1 * dist y w ∧
      dist (bisectState mid x y s n).2.1 (bisectState mid z w s n).2.1 ≤
        (1 - (bisectBounds s n).2) * dist x z + (bisectBounds s n).2 * dist y w
  | 0 => by simp [bisectState, bisectBounds]
  | n + 1 => by
    have ih := bisectState_convex mid heq4 x y z w hs0 hs1 n
    dsimp only [bisectBounds, bisectState]
    rw [bisectState_rem_eq mid x y s n, bisectState_rem_eq mid z w s n]
    by_cases ht : (bisectState (fun _ a => a) () () s n).2.2 ≤ 1 / 2
    · rw [if_pos ht, if_pos ht, if_pos ht]
      refine ⟨ih.1, ?_⟩
      calc dist (mid (bisectState mid x y s n).1 (bisectState mid x y s n).2.1)
              (mid (bisectState mid z w s n).1 (bisectState mid z w s n).2.1)
          ≤ (dist (bisectState mid x y s n).1 (bisectState mid z w s n).1 +
              dist (bisectState mid x y s n).2.1 (bisectState mid z w s n).2.1) / 2 :=
            heq4 _ _ _ _
        _ ≤ (((1 - (bisectBounds s n).1) * dist x z + (bisectBounds s n).1 * dist y w) +
              ((1 - (bisectBounds s n).2) * dist x z + (bisectBounds s n).2 * dist y w)) / 2 := by
            linarith [ih.1, ih.2]
        _ = (1 - ((bisectBounds s n).1 + (bisectBounds s n).2) / 2) * dist x z +
              ((bisectBounds s n).1 + (bisectBounds s n).2) / 2 * dist y w := by ring
    · rw [if_neg ht, if_neg ht, if_neg ht]
      refine ⟨?_, ih.2⟩
      calc dist (mid (bisectState mid x y s n).1 (bisectState mid x y s n).2.1)
              (mid (bisectState mid z w s n).1 (bisectState mid z w s n).2.1)
          ≤ (dist (bisectState mid x y s n).1 (bisectState mid z w s n).1 +
              dist (bisectState mid x y s n).2.1 (bisectState mid z w s n).2.1) / 2 :=
            heq4 _ _ _ _
        _ ≤ (((1 - (bisectBounds s n).1) * dist x z + (bisectBounds s n).1 * dist y w) +
              ((1 - (bisectBounds s n).2) * dist x z + (bisectBounds s n).2 * dist y w)) / 2 := by
            linarith [ih.1, ih.2]
        _ = (1 - ((bisectBounds s n).1 + (bisectBounds s n).2) / 2) * dist x z +
              ((bisectBounds s n).1 + (bisectBounds s n).2) / 2 * dist y w := by ring

/-- Dyadic geodesic limit segment `[x, y]_s` on any complete midpoint space obeying `(4)`. -/
noncomputable def bisectSeg {X : Type*} [MetricSpace X] [Nonempty X] (mid : X → X → X)
    (x y : X) (s : ℝ) : X :=
  Filter.limUnder Filter.atTop fun n => (bisectState mid x y s n).1

theorem bisectSeg_tendsto {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (mid : X → X → X) (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) (s : ℝ) :
    Filter.Tendsto (fun n => (bisectState mid x y s n).1) Filter.atTop
      (nhds (bisectSeg mid x y s)) := by
  have hcau : CauchySeq (fun n => (bisectState mid x y s n).1) :=
    cauchySeq_of_le_geometric (1 / 2) (dist x y / 2) (by norm_num) fun n => by
      have h := bisectState_step_dist mid hL hR x y s n
      rw [pow_succ, ← mul_assoc] at h
      calc dist (bisectState mid x y s n).1 (bisectState mid x y s (n + 1)).1
          ≤ dist x y * (1 / 2) ^ n * (1 / 2) := h
        _ = (dist x y / 2) * (1 / 2) ^ n := by ring
  exact hcau.tendsto_limUnder

theorem bisectSeg_zero {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (mid : X → X → X) (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) :
    bisectSeg mid x y 0 = x := by
  have hconst : ∀ n : ℕ, (bisectState mid x y 0 n).1 = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hrem : (bisectState mid x y 0 n).2.2 = 0 := by
        clear ih
        induction n with
        | zero => simp [bisectState]
        | succ k ihk =>
          dsimp only [bisectState]
          rw [ihk, if_pos (by norm_num)]
          norm_num
      dsimp only [bisectState]
      rw [hrem, if_pos (by norm_num), ih]
  have ht := bisectSeg_tendsto mid hL hR x y 0
  simp_rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem bisectSeg_one {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (mid : X → X → X) (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2) (x y : X) :
    bisectSeg mid x y 1 = y := by
  have hconst2 : ∀ n : ℕ, (bisectState mid x y 1 n).2 = (y, 1) := by
    intro n
    induction n with
    | zero => simp [bisectState]
    | succ n ih =>
      dsimp only [bisectState]
      rw [ih]
      dsimp only
      rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      ext <;> norm_num
  have hdist : Filter.Tendsto (fun n : ℕ => dist (bisectState mid x y 1 n).1 y)
      Filter.atTop (nhds 0) := by
    have heq : ∀ n : ℕ, dist (bisectState mid x y 1 n).1 y = dist x y * (1 / 2 : ℝ) ^ n := by
      intro n
      have h2 := congrArg Prod.fst (hconst2 n)
      dsimp only at h2
      calc dist (bisectState mid x y 1 n).1 y
          = dist (bisectState mid x y 1 n).1 (bisectState mid x y 1 n).2.1 := by rw [h2]
        _ = dist x y / (2 ^ n : ℝ) := bisectState_dist_ab mid hL hR x y 1 n
        _ = dist x y * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
    simp_rw [heq]
    simpa using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)))
  have ht_y : Filter.Tendsto (fun n => (bisectState mid x y 1 n).1) Filter.atTop (nhds y) :=
    tendsto_iff_dist_tendsto_zero.mpr hdist
  exact tendsto_nhds_unique (bisectSeg_tendsto mid hL hR x y 1) ht_y

theorem bisectBounds_fst_tendsto {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Filter.Tendsto (fun n => (bisectBounds s n).1) Filter.atTop (nhds s) := by
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hpow
  have hb := bisectBounds_mem hs0 hs1 n
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb.2.2.2.2.1)]
  have : s - (bisectBounds s n).1 ≤ (bisectBounds s n).2 - (bisectBounds s n).1 := by
    linarith [hb.2.2.2.2.2]
  rw [hb.2.2.1] at this
  simpa using this

theorem bisectSeg_dist_left_right {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (mid : X → X → X) (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2)
    (x y : X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist x (bisectSeg mid x y s) = s * dist x y ∧
    dist (bisectSeg mid x y s) y = (1 - s) * dist x y := by
  have ht := bisectSeg_tendsto mid hL hR x y s
  have hu := bisectBounds_fst_tendsto hs0 hs1
  have hleL : dist x (bisectSeg mid x y s) ≤ s * dist x y := by
    have htL : Filter.Tendsto (fun n => dist x (bisectState mid x y s n).1)
        Filter.atTop (nhds (dist x (bisectSeg mid x y s))) :=
      (continuous_const.dist continuous_id).tendsto _ |>.comp ht
    have hlimR : Filter.Tendsto (fun n => (bisectBounds s n).1 * dist x y)
        Filter.atTop (nhds (s * dist x y)) :=
      hu.mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' htL hlimR fun n =>
      (bisectState_left_right_bound mid hL hR x y hs0 hs1 n).1
  have hleR : dist (bisectSeg mid x y s) y ≤ (1 - s) * dist x y := by
    have htR : Filter.Tendsto (fun n => dist (bisectState mid x y s n).1 y)
        Filter.atTop (nhds (dist (bisectSeg mid x y s) y)) :=
      (continuous_id.dist continuous_const).tendsto _ |>.comp ht
    have hlimR : Filter.Tendsto
        (fun n => (1 - (bisectBounds s n).1) * dist x y)
        Filter.atTop (nhds ((1 - s) * dist x y)) :=
      (tendsto_const_nhds.sub hu).mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto' htR hlimR fun n => ?_
    have hb := bisectBounds_mem hs0 hs1 n
    have hab := bisectState_dist_ab mid hL hR x y s n
    have hlr := (bisectState_left_right_bound mid hL hR x y hs0 hs1 n).2
    calc dist (bisectState mid x y s n).1 y
        ≤ dist (bisectState mid x y s n).1 (bisectState mid x y s n).2.1 +
          dist (bisectState mid x y s n).2.1 y := dist_triangle _ _ _
      _ ≤ dist x y / (2 ^ n : ℝ) + (1 - (bisectBounds s n).2) * dist x y := by
          rw [hab]; exact add_le_add le_rfl hlr
      _ = (1 / (2 ^ n : ℝ)) * dist x y + (1 - (bisectBounds s n).2) * dist x y := by ring
      _ = ((bisectBounds s n).2 - (bisectBounds s n).1) * dist x y +
          (1 - (bisectBounds s n).2) * dist x y := by rw [hb.2.2.1]
      _ = (1 - (bisectBounds s n).1) * dist x y := by ring
  have htri : dist x y ≤ dist x (bisectSeg mid x y s) + dist (bisectSeg mid x y s) y :=
    dist_triangle _ _ _
  constructor <;> linarith

theorem bisectSeg_convex {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (mid : X → X → X) (hL : ∀ a b : X, dist a (mid a b) = dist a b / 2)
    (hR : ∀ a b : X, dist (mid a b) b = dist a b / 2)
    (heq4 : ∀ a b c d : X, dist (mid a b) (mid c d) ≤ (dist a c + dist b d) / 2)
    (x y z w : X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist (bisectSeg mid x y s) (bisectSeg mid z w s) ≤
      (1 - s) * dist x z + s * dist y w := by
  have htxy := bisectSeg_tendsto mid hL hR x y s
  have htzw := bisectSeg_tendsto mid hL hR z w s
  have hu := bisectBounds_fst_tendsto hs0 hs1
  have hlimL : Filter.Tendsto
      (fun n => dist (bisectState mid x y s n).1 (bisectState mid z w s n).1)
      Filter.atTop (nhds (dist (bisectSeg mid x y s) (bisectSeg mid z w s))) :=
    (htxy.dist htzw)
  have hlimR : Filter.Tendsto
      (fun n => (1 - (bisectBounds s n).1) * dist x z + (bisectBounds s n).1 * dist y w)
      Filter.atTop (nhds ((1 - s) * dist x z + s * dist y w)) :=
    ((tendsto_const_nhds.sub hu).mul tendsto_const_nhds).add (hu.mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto' hlimL hlimR fun n =>
    (bisectState_convex mid heq4 x y z w hs0 hs1 n).1

/-- Construct the completed geodesic midpoint space `AdmissibleGeodesicBridge M` (`geometry.md §2`)
for any finite `AdmissibleWireMetric V`. -/
noncomputable def admissibleWireMetric_geodesicMidpointSpace {V : Type} [Fintype V] [DecidableEq V]
    (M : Superlinear.AdmissibleWireMetric V) : AdmissibleGeodesicBridge M := by
  by_cases hV : Nonempty V
  · letI : Nonempty V := hV
    letI : Nonempty (AdmissibleTowerPt M) := ⟨{ pt := { val := Sum.inr 0 } }⟩
    letI : PseudoMetricSpace (AdmissibleTowerPt M) := admissibleTowerPseudoMetric M
    let X := UniformSpace.Completion (AdmissibleTowerPt M)
    letI : Nonempty X := ⟨(({ pt := { val := Sum.inr 0 } } : AdmissibleTowerPt M) : X)⟩
    let mid0 : AdmissibleTowerPt M → AdmissibleTowerPt M → AdmissibleTowerPt M :=
      fun x y => ⟨midRaw x.pt y.pt⟩
    have hmid_eq4 : ∀ x₁ y₁ x₂ y₂ : AdmissibleTowerPt M,
        dist (mid0 x₁ y₁) (mid0 x₂ y₂) ≤ (dist x₁ x₂ + dist y₁ y₂) / 2 :=
      fun x₁ y₁ x₂ y₂ => midTowerDist_eq4 M x₁.pt y₁.pt x₂.pt y₂.pt
    have huc : UniformContinuous₂ mid0 := by
      rw [UniformContinuous₂, Metric.uniformContinuous_iff]
      intro ε hε
      refine ⟨ε, hε, fun p q hpq => ?_⟩
      have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      have h2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      have hle : dist (mid0 p.1 p.2) (mid0 q.1 q.2) ≤ dist p q := by
        calc dist (mid0 p.1 p.2) (mid0 q.1 q.2) ≤ (dist p.1 q.1 + dist p.2 q.2) / 2 :=
              hmid_eq4 p.1 p.2 q.1 q.2
          _ ≤ (dist p q + dist p q) / 2 := by linarith
          _ = dist p q := by ring
      exact lt_of_le_of_lt hle hpq
    let midX : X → X → X := UniformSpace.Completion.map₂ mid0
    have hmap_coe : ∀ a b : AdmissibleTowerPt M,
        midX (a : X) (b : X) = (mid0 a b : X) :=
      fun a b => UniformSpace.Completion.map₂_coe_coe a b mid0 huc
    have hcont_mid : Continuous (fun p : X × X => midX p.1 p.2) :=
      UniformSpace.Completion.continuous_map₂ continuous_fst continuous_snd
    have hmid_L : ∀ x y : X, dist x (midX x y) = dist x y / 2 := by
      intro x y
      refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
      · exact isClosed_eq (continuous_fst.dist hcont_mid)
          ((continuous_fst.dist continuous_snd).div_const 2)
      · rw [hmap_coe, UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
        exact midTowerDist_mid_left M a.pt b.pt
    have hmid_R : ∀ x y : X, dist (midX x y) y = dist x y / 2 := by
      intro x y
      refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
      · exact isClosed_eq (hcont_mid.dist continuous_snd)
          ((continuous_fst.dist continuous_snd).div_const 2)
      · rw [hmap_coe, UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
        exact midTowerDist_mid_right M a.pt b.pt
    have hmid_eq4_X : ∀ a₀ a₁ b₀ b₁ : X,
        dist (midX a₀ a₁) (midX b₀ b₁) ≤ (dist a₀ b₀ + dist a₁ b₁) / 2 := by
      intro a₀ a₁ b₀ b₁
      refine UniformSpace.Completion.induction_on₂ a₀ a₁ ?_ fun a₀' a₁' => ?_
      · exact isClosed_le (hcont_mid.dist continuous_const)
          (((continuous_fst.dist continuous_const).add
            (continuous_snd.dist continuous_const)).div_const 2)
      · refine UniformSpace.Completion.induction_on₂ b₀ b₁ ?_ fun b₀' b₁' => ?_
        · exact isClosed_le (continuous_const.dist hcont_mid)
            (((continuous_const.dist continuous_fst).add
              (continuous_const.dist continuous_snd)).div_const 2)
        · rw [hmap_coe, hmap_coe, UniformSpace.Completion.dist_eq,
            UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
          exact hmid_eq4 a₀' a₁' b₀' b₁'
    refine
      { Carrier := X
        metric := inferInstance
        complete := inferInstance
        emb := fun v => (({ pt := { val := Sum.inl v } } : AdmissibleTowerPt M) : X)
        emb_dist := fun u v => by
          rw [UniformSpace.Completion.dist_eq]
          exact midTowerDist_inl M u v
        mid := midX
        mid_dist_left := hmid_L
        mid_dist_right := hmid_R
        mid_eq4 := hmid_eq4_X
        seg := bisectSeg midX
        seg_zero := bisectSeg_zero midX hmid_L hmid_R
        seg_one := bisectSeg_one midX hmid_L hmid_R
        seg_dist_left := fun x y {s} hs0 hs1 =>
          (bisectSeg_dist_left_right midX hmid_L hmid_R x y hs0 hs1).1
        seg_dist_right := fun x y {s} hs0 hs1 =>
          (bisectSeg_dist_left_right midX hmid_L hmid_R x y hs0 hs1).2
        seg_convex := fun x y z w {s} hs0 hs1 =>
          bisectSeg_convex midX hmid_L hmid_R hmid_eq4_X x y z w hs0 hs1 }
  · have hemp : IsEmpty V := not_nonempty_iff.mp hV
    refine
      { Carrier := PUnit
        metric := inferInstance
        complete := inferInstance
        emb := fun v => hemp.elim v
        emb_dist := fun u _ => hemp.elim u
        mid := fun _ _ => PUnit.unit
        mid_dist_left := fun _ _ => by simp
        mid_dist_right := fun _ _ => by simp
        mid_eq4 := fun _ _ _ _ => by simp
        seg := fun _ _ _ => PUnit.unit
        seg_zero := fun ⟨⟩ ⟨⟩ => rfl
        seg_one := fun ⟨⟩ ⟨⟩ => rfl
        seg_dist_left := fun _ _ _ _ => by simp
        seg_dist_right := fun _ _ _ _ => by simp
        seg_convex := fun _ _ _ _ _ _ => by simp }

end GeodesicCompletion

/-! ### Public Exports Linking `Superlinear.AdmissibleWireMetric` to `§1–§2` -/

/-- Public homogeneous inequality `(3)` for any `Superlinear.AdmissibleWireMetric`. -/
theorem admissibleWireMetric_homogeneous_eq3 {V : Type} [Fintype V] [DecidableEq V]
    (M : Superlinear.AdmissibleWireMetric V) :
    HomogeneousAdmissible V (pairDist M.distMat M.symm) :=
  (admissibleWireMetric_to_isAdmissibleWireCost M).homogeneousAdmissible

/-- Public midpoint convexity inequality `(4)` for any `Superlinear.AdmissibleWireMetric`. -/
theorem admissibleWireMetric_midpoint_eq4 {V : Type} [Fintype V] [DecidableEq V]
    (M : Superlinear.AdmissibleWireMetric V) (A₀ A₁ U B₀ B₁ Vp : V)
    (hUA₀ : M.distMat A₀ U ≤ M.distMat A₀ A₁ / 2)
    (hUA₁ : M.distMat A₁ U ≤ M.distMat A₀ A₁ / 2)
    (hVB₀ : M.distMat B₀ Vp ≤ M.distMat B₀ B₁ / 2)
    (hVB₁ : M.distMat B₁ Vp ≤ M.distMat B₀ B₁ / 2) :
    M.distMat U Vp ≤ (M.distMat A₀ B₀ + M.distMat A₁ B₁) / 2 := by
  have hadm := admissibleWireMetric_homogeneous_eq3 M
  have hmem : ∀ a b : V, sym2Dist (pairDist M.distMat M.symm) s(a, b) = M.distMat a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [sym2Dist_diag, M.diag_zero]
    · rw [sym2Dist_mk, pairDistMatrix, dif_neg hab, pairDist_mkWirePair]
  have h4 := midpoint_ineq_eq4 (pairDist M.distMat M.symm) hadm A₀ A₁ U B₀ B₁ Vp
    (by simpa [hmem] using hUA₀) (by simpa [hmem] using hUA₁)
    (by simpa [hmem] using hVB₀) (by simpa [hmem] using hVB₁)
  simpa [hmem] using h4

end Superlinear.GeometryBridge
