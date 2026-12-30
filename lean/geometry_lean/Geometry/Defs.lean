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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Shared Definitions for Free-Fermion Geometry, Cones, and Operators (`geometry.md §§1–7`)

Defines free-fermion creation/annihilation operators, compound Pascal/Hankel matrices over
`ZMod 2`, partition function energies, `CAT(0)` geodesic spaces and cones, admissible probability
measures, and the 4-dimensional base Markov operator algebra `(G, H, T, R)`.
-/

@[expose] public section

namespace Geometry

/-! ### Free-fermion operators and Pascal/Hankel matrices (`geometry.md §§2–3`) -/

/-- Fermion mode creation operator `c_i` acting on subset indicator vectors over `ZMod 2`. -/
def insertOp (i : ℕ) (f : Finset ℕ → ZMod 2) : Finset ℕ → ZMod 2 :=
  fun S => if i ∈ S then f (S.erase i) else 0

/-- Fermion mode annihilation operator `a_j` acting on subset indicator vectors over `ZMod 2`. -/
def deleteOp (j : ℕ) (f : Finset ℕ → ZMod 2) : Finset ℕ → ZMod 2 :=
  fun S => if j ∈ S then 0 else f (insert j S)

/-- Lower-triangular Pascal matrix `(choose i j) mod 2` (`geometry.md §3`). -/
def pascalMat (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  fun i j => ((Nat.choose i.val j.val : ℕ) : ZMod 2)

/-- Hankel binomial matrix `(choose (i + j) i) mod 2` (`geometry.md §3`). -/
def binomMat (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  fun i j => ((Nat.choose (i.val + j.val) i.val : ℕ) : ZMod 2)

/-- Strictly increasing `k`-tuples in `Fin m` indexing compound minors. -/
abbrev IncTuple (m k : ℕ) :=
  {f : Fin k → Fin m // StrictMono f}

/-- `k`-th compound Pascal matrix `∧^k P` over `ZMod 2`. -/
def compoundPascal (m k : ℕ) : Matrix (IncTuple m k) (IncTuple m k) (ZMod 2) :=
  fun I J => ((pascalMat m).submatrix I.1 J.1).det

/-- `k`-th compound Hankel matrix `C_{IJ} = det [choose (i + j) i]` over `ZMod 2`. -/
def compoundBinom (m k : ℕ) : Matrix (IncTuple m k) (IncTuple m k) (ZMod 2) :=
  fun I J => ((binomMat m).submatrix I.1 J.1).det

/-- Half-integer mode energy `h(I) = ∑ i ∈ I, (i + 1 / 2)` (`geometry.md §3`). -/
noncomputable def fermionEnergy (I : Finset ℕ) : ℝ :=
  ∑ i ∈ I, ((i : ℝ) + 1 / 2)

/-- Truncated free-fermion partition function `Z_N(λ) = ∏_{i < N} (1 + e^{-λ(i + 1/2)})`. -/
noncomputable def fermionPartFn (N : ℕ) (lam : ℝ) : ℝ :=
  ∏ i ∈ Finset.range N, (1 + Real.exp (-lam * ((i : ℝ) + 1 / 2)))

/-! ### `CAT(0)` geodesic spaces, cones, and admissible forms (`geometry.md §§4, 6`) -/

/-- Pseudometric space with geodesic interpolation `seg` obeying `(5)` and `CAT(0)` `(9)`. -/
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

/-- Metric cone over a `CAT(0)` geodesic space with tip `0`, positive dilations, and homogeneous
inner product (`geometry.md §6 §C`). -/
class Cat0Cone (X : Type*) extends Cat0GeodesicSpace X where
  tip : X
  csmul : ℝ → X → X
  csmul_zero : ∀ x : X, csmul 0 x = tip
  csmul_one : ∀ x : X, csmul 1 x = x
  csmul_mul : ∀ {s t : ℝ} (x : X), 0 ≤ s → 0 ≤ t → csmul s (csmul t x) = csmul (s * t) x
  dist_csmul : ∀ {t : ℝ} (x y : X), 0 ≤ t → dist (csmul t x) (csmul t y) = t * dist x y
  coneK_csmul_left : ∀ {t : ℝ} (U V : X), 0 ≤ t →
    (dist tip (csmul t U) ^ 2 + dist tip V ^ 2 - dist (csmul t U) V ^ 2) / 2 =
      t * ((dist tip U ^ 2 + dist tip V ^ 2 - dist U V ^ 2) / 2)

/-- Cone inner product `K(U, V) = (‖U‖² + ‖V‖² - d(U, V)²) / 2` (`geometry.md §6 §C`). -/
noncomputable def coneK {X : Type*} [Cat0Cone X] (U V : X) : ℝ :=
  (dist Cat0Cone.tip U ^ 2 + dist Cat0Cone.tip V ^ 2 - dist U V ^ 2) / 2

/-- Cone sum `U ⊕ V = 2 [U, V]_{1/2}` (`geometry.md §6 §C`). -/
noncomputable def coneAdd {X : Type*} [Cat0Cone X] (U V : X) : X :=
  Cat0Cone.csmul 2 (Cat0GeodesicSpace.seg U V (1 / 2))

/-- Weighted `CAT(0)` barycenter minimizing `∑ i, w i * dist z (x i) ^ 2`. -/
def IsWeightedBarycenter {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (w : ι → ℝ) (x : ι → X) (b : X) : Prop :=
  ∀ z : X, ∑ i : ι, w i * dist b (x i) ^ 2 ≤ ∑ i : ι, w i * dist z (x i) ^ 2

/-- Probability vector `p` admissible for quadratic form `D` (`geometry.md §6 §S`). -/
def IsAdmissibleProb {ι : Type*} [Fintype ι] (μ : ι → ℝ) (D : ι → ι → ℝ) (p : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ p i) ∧ (∑ i : ι, p i = 1) ∧
    ∀ k : ι → ℝ, ∑ i : ι, p i * k i = 0 → ∑ i : ι, ∑ j : ι, μ i * D i j * k i * k j ≤ 0

/-! ### Four-dimensional base Markov operator algebra `(G, H, T, R)` (`geometry.md §7 Ops`) -/

/-- Linear combination `g G + h H + t T + r R` in the 4D base Markov algebra. -/
@[ext]
structure BaseOp where
  g : ℝ
  h : ℝ
  t : ℝ
  r : ℝ

namespace BaseOp

/-- Zero operator in the 4D base algebra. -/
def zero : BaseOp :=
  ⟨0, 0, 0, 0⟩

/-- Addition in the 4D base algebra. -/
def add (x y : BaseOp) : BaseOp :=
  ⟨x.g + y.g, x.h + y.h, x.t + y.t, x.r + y.r⟩

/-- Subtraction in the 4D base algebra. -/
def sub (x y : BaseOp) : BaseOp :=
  ⟨x.g - y.g, x.h - y.h, x.t - y.t, x.r - y.r⟩

/-- Scalar multiplication in the 4D base algebra. -/
def smul (c : ℝ) (x : BaseOp) : BaseOp :=
  ⟨c * x.g, c * x.h, c * x.t, c * x.r⟩

/-- Exact composition table: `G²=G, GH=HG=H, H²=(G+H)/2`, likewise `(T, R)`, cross `0`. -/
noncomputable def mul (x y : BaseOp) : BaseOp :=
  ⟨x.g * y.g + x.h * y.h / 2,
   x.g * y.h + x.h * y.g + x.h * y.h / 2,
   x.t * y.t + x.r * y.r / 2,
   x.t * y.r + x.r * y.t + x.r * y.r / 2⟩

end BaseOp

/-- Basis generator `G` (same-slot unsigned resampling). -/
def opG : BaseOp := ⟨1, 0, 0, 0⟩

/-- Basis generator `H` (other-slot unsigned resampling). -/
def opH : BaseOp := ⟨0, 1, 0, 0⟩

/-- Basis generator `T` (same-slot signed resampling). -/
def opT : BaseOp := ⟨0, 0, 1, 0⟩

/-- Basis generator `R` (other-slot signed resampling). -/
def opR : BaseOp := ⟨0, 0, 0, 1⟩

/-- Markov generator `M₁ = G + T`. -/
def opM1 : BaseOp := opG.add opT

/-- Markov generator `M₂ = G - T`. -/
def opM2 : BaseOp := opG.sub opT

/-- Markov generator `M₃ = H + R`. -/
def opM3 : BaseOp := opH.add opR

/-- Markov generator `M₄ = H - R`. -/
def opM4 : BaseOp := opH.sub opR

end Geometry
