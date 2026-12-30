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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Basic

/-!
# Shared Definitions for Model Transfer (`T1–T3`)

Core finite-probability, character-sum, pairwise-hash (`T2`), and characteristic-2
quadratic-curve local decoding (`T3`) definitions matching `proof.md` §§`T1–T3`.
-/

@[expose] public section

namespace ModelTransfer

/-! ### Finite probability and `±1` encodings -/

/-- Uniform expectation of `f` over a finite type `α`. -/
noncomputable def uniformAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x : α, f x) / (Fintype.card α : ℝ)

/-- Uniform probability of a predicate `P` over a finite type `α`. -/
noncomputable def uniformProb {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
  letI := Classical.propDecidable
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)

/-- Sign encoding `Bool → {1, -1}` sending `false ↦ 1`, `true ↦ -1`. -/
def pmOne (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Sign encoding `ZMod 2 → {1, -1}` sending `0 ↦ 1`, `1 ↦ -1`. -/
def pmOneZ2 (x : ZMod 2) : ℝ :=
  if x = 0 then 1 else -1

/-- Canonical `{0, 1}` embedding of `ZMod 2` into any ring/field. -/
def zmod2ToField {F : Type*} [Zero F] [One F] (x : ZMod 2) : F :=
  if x = 0 then 0 else 1

lemma pmOne_xor (a b : Bool) : pmOne (xor a b) = pmOne a * pmOne b := by
  cases a <;> cases b <;> simp [pmOne]

/-- Every element of `ZMod 2` equals `0` or `1`. -/
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

lemma pmOneZ2_add (x y : ZMod 2) : pmOneZ2 (x + y) = pmOneZ2 x * pmOneZ2 y := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    simp [pmOneZ2, h10, h11]

lemma pmOneZ2_neg (x : ZMod 2) : pmOneZ2 (-x) = pmOneZ2 x := by
  have hn1 : -(1 : ZMod 2) = 1 := by decide
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [pmOneZ2, hn1]

/-! ### T1 correlation score -/

/-- Correlation magnitude `c(y, v) = |q⁻¹ ∑_{u ∈ F} (-1)^{U(y, u) + λ(uv)}|`. -/
noncomputable def corrScore {F : Type*} [Field F] [Fintype F] {α : Type*}
    (lam : F →+ ZMod 2) (U : α → F → Bool) (y : α) (v : F) : ℝ :=
  |(∑ u : F, pmOne (U y u) * pmOneZ2 (lam (u * v))) / (Fintype.card F : ℝ)|

/-! ### T2 training tests, triangular hashes, and polynomial address coupling -/

/-- Training check `T_j(p)`: program `p` predicts all `wT` training labels at given addresses. -/
def TrainingPass {D a wT : ℕ} (E : (Fin D → ZMod 2) → (Fin a → Bool) → Bool)
    (addrs : Fin wT → (Fin a → Bool)) (lbls : Fin wT → Bool) (p : Fin D → ZMod 2) : Prop :=
  ∀ t : Fin wT, E p (addrs t) = lbls t

/-- Suffix polynomial evaluation `∑_{r = j + 1}^{D - 1} p_r γ^{r - j - 1}` in `F`. -/
def hashTailSum {F : Type*} [Field F] {D : ℕ} (j : Fin D) (γ : F)
    (p : Fin D → ZMod 2) : F :=
  ∑ r : Fin D, if j.val < r.val then zmod2ToField (p r) * γ ^ (r.val - j.val - 1) else 0

/-- Hash check `H_j(p)`: `p_j + λ(β * ∑_{r > j} p_r γ^{r - j - 1}) = e` in `ZMod 2`. -/
def HashPass {F : Type*} [Field F] {D : ℕ} (lam : F →+ ZMod 2)
    (j : Fin D) (γ β : F) (e : ZMod 2) (p : Fin D → ZMod 2) : Prop :=
  p j + lam (β * hashTailSum j γ p) = e

/-- Block-indexed hash check (`H_{D+1} = False`). -/
def BlockHash {F : Type*} [Field F] {D : ℕ} (lam : F →+ ZMod 2)
    (j : Fin (D + 1)) (hparam : F × F × ZMod 2) (p : Fin D → ZMod 2) : Prop :=
  if h : j.val < D then HashPass lam ⟨j.val, h⟩ hparam.fst hparam.snd.fst hparam.snd.snd p
  else False

/-- Existential hybrid predicate `B_i^* = [∃ p, H_0, ..., H_{i-1}, T_i, ..., T_D pass]`. -/
def BStar {F : Type*} [Field F] {D a wT : ℕ} (lam : F →+ ZMod 2)
    (E : (Fin D → ZMod 2) → (Fin a → Bool) → Bool)
    (addrs : Fin (D + 1) → Fin wT → (Fin a → Bool))
    (trainLbls : Fin (D + 1) → Fin wT → Bool)
    (hashParams : Fin (D + 1) → F × F × ZMod 2)
    (i : Fin (D + 2)) : Prop :=
  ∃ p : Fin D → ZMod 2,
    (∀ j : Fin (D + 1), j.val < i.val → BlockHash lam j (hashParams j) p) ∧
    (∀ j : Fin (D + 1), i.val ≤ j.val → TrainingPass E (addrs j) (trainLbls j) p)

/-- Indicator difference `W_j = B_j^* - B_{j+1}^*` (using 0-based `j : Fin (D + 1)`). -/
noncomputable def WBlock {F : Type*} [Field F] {D a wT : ℕ} (lam : F →+ ZMod 2)
    (E : (Fin D → ZMod 2) → (Fin a → Bool) → Bool)
    (addrs : Fin (D + 1) → Fin wT → (Fin a → Bool))
    (trainLbls : Fin (D + 1) → Fin wT → Bool)
    (hashParams : Fin (D + 1) → F × F × ZMod 2)
    (j : Fin (D + 1)) : ℝ :=
  letI := Classical.propDecidable
  (if BStar lam E addrs trainLbls hashParams j.castSucc then (1 : ℝ) else 0) -
    (if BStar lam E addrs trainLbls hashParams j.succ then (1 : ℝ) else 0)

/-- Address obtained by evaluating a polynomial `π` across `a` rows of array `A`. -/
def evalPolyAddr {FQ : Type*} [CommSemiring FQ] {a : ℕ}
    (rowIdx : Fin a → FQ) (A : Fin a → FQ → Bool) (π : Polynomial FQ) : Fin a → Bool :=
  fun r => A r (π.eval (rowIdx r))

/-- Set of rows where two address polynomials collide in `FQ`. -/
def commonRows {FQ : Type*} [CommSemiring FQ] [DecidableEq FQ] {a : ℕ}
    (rowIdx : Fin a → FQ) (π₁ π₂ : Polynomial FQ) : Finset (Fin a) :=
  Finset.univ.filter (fun r => π₁.eval (rowIdx r) = π₂.eval (rowIdx r))

/-- Array `A` with the cells along `π₀` replaced by `y`. -/
def substPolyAddr {FQ : Type*} [CommSemiring FQ] [DecidableEq FQ] {a : ℕ}
    (rowIdx : Fin a → FQ) (A : Fin a → FQ → Bool) (π₀ : Polynomial FQ)
    (y : Fin a → Bool) : Fin a → FQ → Bool :=
  fun r c => if c = π₀.eval (rowIdx r) then y r else A r c

/-- Hybrid block label assignment along `(j, t)`: block `j` uses `rPref` before `t`,
forced bit `c` at `t`, and genuine `f`-labels after `t` and on all blocks `j' ≠ j`. -/
def hybridLbls {FQ : Type*} [CommSemiring FQ] [DecidableEq FQ] {D a w : ℕ}
    (f : (Fin a → Bool) → Bool) (rowIdx : Fin a → FQ) (Aext : Fin a → FQ → Bool)
    (π : Fin (D + 1) → Fin w → Polynomial FQ)
    (j : Fin (D + 1)) (t : Fin w) (rPref : Fin t.val → Bool) (c : Bool)
    (y : Fin a → Bool) : Fin (D + 1) → Fin w → Bool :=
  let A' := substPolyAddr rowIdx Aext (π j t) y
  fun j' s =>
    if j' = j then
      if hlt : s.val < t.val then rPref ⟨s.val, hlt⟩
      else if s = t then c
      else f (evalPolyAddr rowIdx A' (π j' s))
    else f (evalPolyAddr rowIdx A' (π j' s))

/-! ### T3 quadratic curve local decoding -/

/-- Quadratic curve `Y(t) = x + t V₁ + t^2 V₂` in `F^b`. -/
def curveY {F : Type*} [CommRing F] {b : ℕ}
    (x V₁ V₂ : Fin b → F) (t : F) : Fin b → F :=
  fun i => x i + t * V₁ i + t ^ 2 * V₂ i

/-- Anchored quadratic coefficient `V₂ = (Z - x - A V₁) / A^2`. -/
def curveV2 {F : Type*} [Field F] {b : ℕ}
    (x Z V₁ : Fin b → F) (A : F) : Fin b → F :=
  fun i => (Z i - x i - A * V₁ i) / A ^ 2

/-- Positive density `q⁻² ∑_{t, u} tildeU(t, u)` along a curve certificate. -/
noncomputable def curveDensity {F : Type*} [Field F] [Fintype F]
    (tildeU : F → F → Bool) : ℝ :=
  uniformAvg (fun p : F × F => if tildeU p.fst p.snd then (1 : ℝ) else 0)

/-- Curve correlation score `q⁻¹ ∑_t |q⁻¹ ∑_u (-1)^{tildeU(t, u) + λ(u G(t))}|`. -/
noncomputable def curveScore {F : Type*} [Field F] [Fintype F]
    (lam : F →+ ZMod 2) (tildeU : F → F → Bool) (G : Polynomial F) : ℝ :=
  uniformAvg (fun t : F =>
    |(∑ u : F, pmOne (tildeU t u) * pmOneZ2 (lam (u * G.eval t))) / (Fintype.card F : ℝ)|)

/-- Passing condition `(T5)` for a local-decoding certificate `(G, tildeU)` claiming `v`. -/
def PassesT5 {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (lam : F →+ ZMod 2) (P : MvPolynomial (Fin b) F) (U : (Fin b → F) → F → Bool)
    (x Z V₁ : Fin b → F) (A : F) (muHat rho delta : ℝ)
    (v : F) (G : Polynomial F) (tildeU : F → F → Bool) : Prop :=
  G.natDegree ≤ 2 * b ∧
  G.eval 0 = v ∧
  G.eval A = MvPolynomial.eval Z P ∧
  (∀ t u : F, tildeU t u = true → U (curveY x V₁ (curveV2 x Z V₁ A) t) u = true) ∧
  curveDensity tildeU ≥ muHat - rho ∧
  curveScore lam tildeU G ≥ delta / 2

end ModelTransfer
