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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Shared Definitions for Compression and Diagonalization (`compression.md` & `proof.md §Diag`)

Defines `CAT(0)` midpoint geodesic spaces, weighted supply/demand norms, Kraft prefix sums,
deficit stub lists, wire energies, nearly-equal integral splits, `F_2` linear forms,
the `126/127` contraction factor, bitonic sorting networks, cyclic intervals, and `XOR` masks.
-/

@[expose] public section

namespace Compression

/-! ### `CAT(0)` midpoint geodesic spaces (`geometry.md §§2, 4`) -/

/-- A pseudometric space equipped with a constant-speed geodesic segment `seg x y s` (`s ∈ [0, 1]`)
satisfying convexity (`geometry.md` (5)) and the `CAT(0)` squared-distance inequality (`(9)`). -/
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

/-! ### Supply norms, Kraft prefix sums, and deficit stubs (`compression.md §§1–2`) -/

/-- Weighted supply squared norm `∑ e, v(e)^2 / q(e)`. -/
noncomputable def weightedNormSq {E : Type*} [Fintype E] (q v : E → ℝ) : ℝ :=
  ∑ e : E, v e ^ 2 / q e

/-- Weighted supply norm `sqrt(∑ e, v(e)^2 / q(e))`. -/
noncomputable def weightedNorm {E : Type*} [Fintype E] (q v : E → ℝ) : ℝ :=
  Real.sqrt (weightedNormSq q v)

/-- Standard Euclidean inner product `∑ e, l(e) * v(e)` over edges. -/
def innerProd {E : Type*} [Fintype E] (l v : E → ℝ) : ℝ :=
  ∑ e : E, l e * v e

/-- Kraft sum `∑ j, 2^(-lens j)` for code lengths `lens`. -/
noncomputable def kraftSum {ι : Type*} [Fintype ι] (lens : ι → ℕ) : ℝ :=
  ∑ j : ι, ((2 : ℝ)⁻¹) ^ lens j

/-- Normalized scalar branch cost `log₂ ∑ j, 2^(l · S_j / ∑ l)`. -/
noncomputable def scalarCost {ι E : Type*} [Fintype ι] [Fintype E]
    (l : E → ℝ) (S : ι → E → ℝ) : ℝ :=
  Real.logb 2 (∑ j : ι, (2 : ℝ) ^ (innerProd l (S j) / ∑ e : E, l e))

/-- Concatenated list of deficit stubs in vertex order (`compression.md §2`). -/
def deficitStubList {D : ℕ} (deficits : Fin D → ℕ) : List (Fin D) :=
  (List.finRange D).flatMap (fun v => List.replicate (deficits v) v)

/-! ### Wire energy, nearly-equal splitting, and packing (`compression.md §§3–7`) -/

/-- Total wire energy `∑ f, b(f)^2 / p`. -/
noncomputable def wireEnergy {ι : Type*} [Fintype ι] (p : ℝ) (b : ι → ℝ) : ℝ :=
  ∑ f : ι, b f ^ 2 / p

/-- Nearly-equal split of integer `b` into `l` parts: first `b % l` parts get `+1`. -/
def nearlyEqualSplit (b l : ℕ) (i : Fin l) : ℕ :=
  b / l + if i.val < b % l then 1 else 0

/-- Dot product over `ZMod 2`. -/
def f2Dot {k : ℕ} (a u : Fin k → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, a i * u i

/-- Single packing-step contraction ratio `ρ₀ = (63 / 32) / (2 * (1 - 1 / 128)) = 126 / 127`. -/
noncomputable def rho0 : ℝ :=
  (63 / 32 : ℝ) / (2 * (1 - 1 / 128 : ℝ))

/-! ### Bitonic sorting network and diagonalization `XOR` masks (`proof.md §Diag 2`) -/

/-- One compare-exchange layer at span `2^(spanBit + 1)` and stride `2^strideBit`. -/
def bitonicLayer {α : Type*} [LinearOrder α] {k : ℕ} (spanBit strideBit : ℕ)
    (h : strideBit < k) (v : Fin (2 ^ k) → α) : Fin (2 ^ k) → α :=
  fun r =>
    let mate : Fin (2 ^ k) :=
      ⟨r.val ^^^ 2 ^ strideBit,
        Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by omega) h)⟩
    let asc : Bool := !r.val.testBit (spanBit + 1)
    let isLow : Bool := !r.val.testBit strideBit
    if isLow == asc then min (v r) (v mate) else max (v r) (v mate)

/-- Bitonic merge passes through strides `2^j, 2^(j - 1), ..., 1` within span `2^(spanBit + 1)`. -/
def bitonicMerge {α : Type*} [LinearOrder α] {k : ℕ} (spanBit : ℕ) (hspan : spanBit < k) :
    (j : ℕ) → j ≤ spanBit → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α)
  | 0, hj, v => bitonicLayer spanBit 0 (Nat.lt_of_le_of_lt hj hspan) v
  | j + 1, hj, v =>
    bitonicMerge spanBit hspan j (Nat.le_of_lt hj)
      (bitonicLayer spanBit (j + 1) (Nat.lt_of_le_of_lt hj hspan) v)

/-- Recursive bitonic sort prefix over spans `2^1, ..., 2^m`. -/
def bitonicSortPrefix {α : Type*} [LinearOrder α] {k : ℕ} :
    (m : ℕ) → m ≤ k → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α)
  | 0, _, v => v
  | m + 1, hm, v =>
    bitonicMerge m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm) m (le_refl m)
      (bitonicSortPrefix m (Nat.le_of_lt hm) v)

/-- Full bitonic sorting network on `2^k` elements (`k * (k + 1) / 2` compare-exchange layers). -/
def bitonicSort {α : Type*} [LinearOrder α] {k : ℕ} (v : Fin (2 ^ k) → α) : Fin (2 ^ k) → α :=
  bitonicSortPrefix k (le_refl k) v

/-- Exact layer count `k * (k + 1) / 2` of `bitonicSort` on `2^k` rows. -/
def bitonicLayerCount (k : ℕ) : ℕ :=
  k * (k + 1) / 2

/-- Predicate holding when `b : Fin n → Bool` has its `true` entries in one cyclic interval. -/
def IsCyclicInterval {n : ℕ} (b : Fin n → Bool) : Prop :=
  ∃ s w : ℕ, w ≤ n ∧ ∀ i : Fin n, b i = true ↔ (i.val + s) % n < w

/-- Set of `2L - 1` nonzero `XOR` communication masks (`proof.md §Diag 2 §P`). -/
def diagMasks (L : ℕ) : Finset ℕ :=
  (Finset.range L).image (fun j => 2 ^ j) ∪
    (Finset.range L).image (fun j => 2 ^ (j + 1) - 1)

end Compression
