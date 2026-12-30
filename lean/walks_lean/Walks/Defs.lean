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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Shared Definitions for Walks, `CAT(0)` Barycenters, and Entropy (`walks.md` & `proof.md §E`)

Defines `CAT(0)` midpoint geodesic spaces, weighted barycenters, Markov kernel walk energies,
`F_2` gate normal forms, Behrend no-3-AP digit-sphere classes, tree Green-function parameters,
Shannon/binary entropy, oriented turn potentials, word reduction, and empty-run eligibility.
-/

@[expose] public section

namespace Walks

/-! ### `CAT(0)` midpoint spaces and barycenters (`walks.md §§3–5`) -/

/-- Pseudometric space with geodesic interpolation `seg` obeying convexity (`(5)`) and `CAT(0)`
squared-distance inequality (`(9)`). -/
class Cat0GeodesicSpace (X : Type*) extends PseudoMetricSpace X where
  seg : X → X → ℝ → X
  seg_zero : ∀ x y : X, seg x y 0 = x
  seg_one : ∀ x y : X, seg x y 1 = y
  seg_dist_left : ∀ (x y : X) {s : ℝ}, 0 ≤ s → s ≤ 1 → dist x (seg x y s) = s * dist x y
  seg_dist_right : ∀ (x y : X) {s : ℝ}, 0 ≤ s → s ≤ 1 → dist (seg x y s) y = (1 - s) * dist x y
  seg_convex : ∀ (x y z w : X) {s : ℝ}, 0 ≤ s → s ≤ 1 →
    dist (seg x y s) (seg z w s) ≤ (1 - s) * dist x z + s * dist y w
  cat0_ineq : ∀ (z x y : X) {s : ℝ}, 0 ≤ s → s ≤ 1 →
    dist z (seg x y s) ^ 2 ≤
      (1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2

/-- Weighted `CAT(0)` barycenter minimizing `∑ i, w i * dist z (x i) ^ 2`. -/
def IsWeightedBarycenter {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (w : ι → ℝ) (x : ι → X) (b : X) : Prop :=
  ∀ z : X, ∑ i : ι, w i * dist b (x i) ^ 2 ≤ ∑ i : ι, w i * dist z (x i) ^ 2

/-- Normalized Markov kernel Dirichlet energy `|V|⁻¹ ∑ i j, K i j * dist(x i, x j)^2`. -/
noncomputable def kernelEnergy {X V : Type*} [PseudoMetricSpace X] [Fintype V]
    (K : V → V → ℝ) (x : V → X) : ℝ :=
  (∑ i : V, ∑ j : V, K i j * dist (x i) (x j) ^ 2) / (Fintype.card V : ℝ)

/-- Mean squared displacement `|V|⁻¹ ∑ i, dist(x i, y i)^2`. -/
noncomputable def meanSqDist {X V : Type*} [PseudoMetricSpace X] [Fintype V]
    (x y : V → X) : ℝ :=
  (∑ i : V, dist (x i) (y i) ^ 2) / (Fintype.card V : ℝ)

/-- Symmetric stochastic matrix predicate. -/
def IsSymStoch {V : Type*} [Fintype V] (K : V → V → ℝ) : Prop :=
  (∀ i j : V, 0 ≤ K i j) ∧ (∀ i j : V, K i j = K j i) ∧ (∀ i : V, ∑ j : V, K i j = 1)

/-- Doubly stochastic matrix predicate. -/
def IsDoublyStoch {V : Type*} [Fintype V] (K : V → V → ℝ) : Prop :=
  (∀ i j : V, 0 ≤ K i j) ∧ (∀ i : V, ∑ j : V, K i j = 1) ∧ (∀ j : V, ∑ i : V, K i j = 1)

/-! ### Boolean gate normal form and Behrend sphere (`walks.md §1`) -/

/-- General 2-input `F_2` quadratic Boolean gate `a + bx + cy + dxy`. -/
def boolGateVal (a b c d x y : ZMod 2) : ZMod 2 :=
  a + b * x + c * y + d * x * y

/-- 3-qubit `W`-state indicator tensor `e₁e₀e₀ + e₀e₁e₀ + e₀e₀e₁`. -/
def wTensor (i j k : ZMod 2) : ZMod 2 :=
  if (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1) then 1 else 0

/-- Base-`2l` integer value of an `l`-digit vector in `{0, ..., l - 1}^l`. -/
def digitVecToNat (l : ℕ) (v : Fin l → Fin l) : ℕ :=
  ∑ i : Fin l, (v i).val * (2 * l) ^ i.val

/-- Sum of squared digits `∑ i, v_i^2`. -/
def digitSqSum (l : ℕ) (v : Fin l → Fin l) : ℕ :=
  ∑ i : Fin l, (v i).val ^ 2

/-- Constant-radius Behrend class `{v ∈ {0, ..., l - 1}^l | ∑ v_i^2 = s}`. -/
def behrendClass (l s : ℕ) : Finset (Fin l → Fin l) :=
  Finset.univ.filter (fun v => digitSqSum l v = s)

/-! ### Explicit constants and cubic-core Green parameters (`walks.md §§5–6`) -/

/-- Circuit lower-bound constant `c = 14911 / 42381`. -/
def cBound : ℚ :=
  14911 / 42381

/-- Target walk constant `γ = 65011 / 72427`. -/
def gammaBound : ℚ :=
  65011 / 72427

/-- Hidden-edge conductance `λ(r) = 3r / ((1 - r)(2 - r))`. -/
noncomputable def lambdaParam (r : ℝ) : ℝ :=
  3 * r / ((1 - r) * (2 - r))

/-- Positive-return weight `h₀(r) = (2 + r) / 3`. -/
noncomputable def h0Param (r : ℝ) : ℝ :=
  (2 + r) / 3

/-- Return-energy multiplier `g(r) = 81r / ((1 + r)(2 + r)^2)`. -/
noncomputable def gParam (r : ℝ) : ℝ :=
  81 * r / ((1 + r) * (2 + r) ^ 2)

/-! ### Entropy, potentials, word reduction, and empty-run eligibility (`proof.md §E`) -/

/-- Discrete Shannon entropy `∑ a_i log₂(1 / a_i)` in bits. -/
noncomputable def binEntropy {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  ∑ i : ι, if a i = 0 then 0 else a i * Real.logb 2 (1 / a i)

/-- Cross-entropy `∑ a_i log₂(1 / b_i)` in bits. -/
noncomputable def crossEntropy {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  ∑ i : ι, if a i = 0 then 0 else a i * Real.logb 2 (1 / b i)

/-- Binary entropy function `H₂(p) = -p log₂ p - (1 - p) log₂(1 - p)`. -/
noncomputable def h2 (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

/-- Excursion tie-breaking potential `V = (0, 50, 79)` (`walks.md §6`). -/
def potentialV : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 50
  | ⟨2, _⟩ => 79

/-- Charge potential `D = (0, 7, 11)` (`walks.md §6`). -/
def potentialD : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 11

/-- Recursive alternating potential score starting at sign `sgn`. -/
def signedScoreAux (P : Fin 3 → ℤ) (sgn : ℤ) : List (Fin 3) → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => sgn * (P b - P a) + signedScoreAux P (-sgn) (b :: rest)

/-- Signed excursion potential score (`walks.md §6`). -/
def signedScore (P : Fin 3 → ℤ) (w : List (Fin 3)) : ℤ :=
  signedScoreAux P 1 w

/-- Single turn token `(sign, nonzero displacement mod 3)` (`walks.md §6`). -/
abbrev Turn := Bool × {d : ZMod 3 // d ≠ 0}

/-- Stack step merging adjacent equal-sign turns and cancelling inverse sums mod `3`. -/
def pushTurn (stk : List Turn) (t : Turn) : List Turn :=
  match stk with
  | [] => [t]
  | (s, d) :: rest =>
    if s = t.1 then
      if h : d.val + t.2.val = 0 then rest
      else (s, ⟨d.val + t.2.val, h⟩) :: rest
    else t :: (s, d) :: rest

/-- Confluent stack reduction of a turn word (`walks.md §6`, `proof.md §W`). -/
def reduceWord (w : List Turn) : List Turn :=
  (w.foldl pushTurn []).reverse

/-- Alternating-sign condition for a reduced turn word. -/
def IsAlternating : List Turn → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.1 ≠ b.1 ∧ IsAlternating (b :: rest)

/-- Total color displacement `∑ d_j` in `ZMod 3`. -/
def wordDisp (w : List Turn) : ZMod 3 :=
  (w.map (fun t => t.2.val)).sum

/-- Charge score accumulated along a turn word starting at color `c`. -/
def turnScore (P : ZMod 3 → ℤ) : ZMod 3 → List Turn → ℤ
  | _, [] => 0
  | c, (s, d) :: rest =>
    (if s then -1 else 1) * (P (c + d.val) - P c) + turnScore P (c + d.val) rest

/-- Eligible interior empty run `A_k = {k ≥ 2, isEmpty k, ¬isEmpty(k-2..k+1)}` (`proof.md §E`). -/
def EligibleEmpty (isEmpty : ℕ → Bool) (k : ℕ) : Prop :=
  2 ≤ k ∧ isEmpty k = true ∧ isEmpty (k - 2) = false ∧ isEmpty (k - 1) = false ∧
    isEmpty (k + 1) = false

end Walks
