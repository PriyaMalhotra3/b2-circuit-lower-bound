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

public import Superlinear.Spec
public import ModelTransfer.Circuits
public import Geometry.Defs
public import Walks.Defs
public import Compression.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Shared Stage-3 Bridge Interfaces (`geometry.md`, `walks.md`, `compression.md`, `proof.md`)

Defines the exact mathematical interfaces linking all four formalization pillars to the headline
superlinear `B_2` lower-bound theorem:
- Placed multilinear `F_2` tensors (`PlacedTensor`), products, and local images (`geometry.md §5.1`)
- Admissible `F_2` wire metrics (`AdmissibleWireMetric`, `geometry.md §1` eq. (1))
- Complete `CAT(0)` test spaces with scale-1 tensor prices (`TestSpace`, `geometry.md §5.1` (10))
- Degree-4 comparison graph families (`ComparisonFamily`)
- Explicit intermediate languages (`ShiftTableTest`, `DiagH`, `TransferB`)
- Bridge propositions (`GeometryBridgeProp`, `WalksBridgeProp`, `CompressionDiagBridgeProp`,
  `TransferBridgeProp`, `ProgramsFitInLProp`)
-/

@[expose] public section

namespace Superlinear

/-- Canonical bridge between `Geometry.Cat0GeodesicSpace` and `Walks.Cat0GeodesicSpace`. -/
@[instance_reducible]
def geomToWalksCat0 {X : Type*} (h : Geometry.Cat0GeodesicSpace X) :
    Walks.Cat0GeodesicSpace X where
  toPseudoMetricSpace := h.toPseudoMetricSpace
  seg := h.seg
  seg_zero := h.seg_zero
  seg_one := h.seg_one
  seg_dist_left := h.seg_dist_left
  seg_dist_right := h.seg_dist_right
  seg_convex := h.seg_convex
  cat0_ineq := h.cat0_ineq

/-- Canonical bridge between `Geometry.Cat0GeodesicSpace` and `Compression.Cat0GeodesicSpace`. -/
@[instance_reducible]
def geomToCompCat0 {X : Type*} (h : Geometry.Cat0GeodesicSpace X) :
    Compression.Cat0GeodesicSpace X where
  toPseudoMetricSpace := h.toPseudoMetricSpace
  seg := h.seg
  seg_zero := h.seg_zero
  seg_one := h.seg_one
  seg_dist_left := h.seg_dist_left
  seg_dist_right := h.seg_dist_right
  seg_convex := h.seg_convex
  cat0_ineq := h.cat0_ineq

/-! ### Finite `F_2` Tensor Arrays and Scale-1 Tensor Prices (`geometry.md` §§1, 5.1) -/

/-- A nonzero multilinear `F_2` tensor with `numLegs` legs placed at points `loc` in `Y`,
supporting coincident sites automatically (`geometry.md §5.1`). -/
structure PlacedTensor (Y : Type*) where
  numLegs : ℕ
  loc : Fin numLegs → Y
  dim : Fin numLegs → ℕ
  dim_pos : ∀ i : Fin numLegs, 0 < dim i
  entry : ((i : Fin numLegs) → Fin (dim i)) → ZMod 2
  nonZero : ∃ a, entry a ≠ 0

/-- The nonzero scalar unit tensor `1` with zero legs. -/
def scalarOne (Y : Type*) : PlacedTensor Y where
  numLegs := 0
  loc := Fin.elim0
  dim := Fin.elim0
  dim_pos := fun i => Fin.elim0 i
  entry := fun _ => 1
  nonZero := ⟨fun i => Fin.elim0 i, by decide⟩

/-- A finite binary wire array demanding `w` shared bits between endpoints `u` and `v`. -/
def wireTensor {Y : Type*} (u v : Y) (w : ℕ) : PlacedTensor Y where
  numLegs := 2
  loc := ![u, v]
  dim := fun _ => 2 ^ w
  dim_pos := fun _ => Nat.two_pow_pos w
  entry := fun a =>
    if (a 0).val = (a 1).val then 1 else 0
  nonZero := ⟨fun _ => ⟨0, Nat.two_pow_pos w⟩, by simp⟩

/-- A `k`-leg truth/equality tensor on `k` (possibly coincident) sites of dimension `2^t`. -/
def kLegTensor {Y : Type*} {k : ℕ} (xs : Fin k → Y) (t : ℕ)
    (A : (Fin k → Fin (2 ^ t)) → ZMod 2) (hA : ∃ a, A a ≠ 0) : PlacedTensor Y where
  numLegs := k
  loc := xs
  dim := fun _ => 2 ^ t
  dim_pos := fun _ => Nat.two_pow_pos t
  entry := A
  nonZero := hA

/-- Tensor product `T₁ ⊗ T₂` appending legs cleanly without casts on indices. -/
def tensorProd {Y : Type*} (T₁ T₂ : PlacedTensor Y) : PlacedTensor Y where
  numLegs := T₁.numLegs + T₂.numLegs
  loc := Fin.append T₁.loc T₂.loc
  dim := Fin.append T₁.dim T₂.dim
  dim_pos := fun i =>
    Fin.addCases
      (fun i₁ => by simpa [Fin.append_left] using T₁.dim_pos i₁)
      (fun i₂ => by simpa [Fin.append_right] using T₂.dim_pos i₂) i
  entry := fun a =>
    let a₁ : (i : Fin T₁.numLegs) → Fin (T₁.dim i) := fun i =>
      ⟨(a (Fin.castAdd T₂.numLegs i)).val, by
        simpa [Fin.append_left] using (a (Fin.castAdd T₂.numLegs i)).isLt⟩
    let a₂ : (j : Fin T₂.numLegs) → Fin (T₂.dim j) := fun j =>
      ⟨(a (Fin.natAdd T₁.numLegs j)).val, by
        simpa [Fin.append_right] using (a (Fin.natAdd T₁.numLegs j)).isLt⟩
    T₁.entry a₁ * T₂.entry a₂
  nonZero := by
    rcases T₁.nonZero with ⟨a₁, ha₁⟩
    rcases T₂.nonZero with ⟨a₂, ha₂⟩
    let a : (i : Fin (T₁.numLegs + T₂.numLegs)) → Fin (Fin.append T₁.dim T₂.dim i) :=
      Fin.addCases
        (fun i₁ => ⟨(a₁ i₁).val, by simp [Fin.append_left]⟩)
        (fun i₂ => ⟨(a₂ i₂).val, by simp [Fin.append_right]⟩)
    refine ⟨a, ?_⟩
    have h₁ : (fun i : Fin T₁.numLegs =>
        (⟨(a (Fin.castAdd T₂.numLegs i)).val, by
          simpa [Fin.append_left] using (a (Fin.castAdd T₂.numLegs i)).isLt⟩ : Fin (T₁.dim i))) =
        a₁ := by
      funext i
      ext
      simp [a, Fin.addCases_left]
    have h₂ : (fun j : Fin T₂.numLegs =>
        (⟨(a (Fin.natAdd T₁.numLegs j)).val, by
          simpa [Fin.append_right] using (a (Fin.natAdd T₁.numLegs j)).isLt⟩ : Fin (T₂.dim j))) =
        a₂ := by
      funext j
      ext
      simp [a, Fin.addCases_right]
    simp only [h₁, h₂]
    exact mul_ne_zero ha₁ ha₂

/-- Local `F_2`-linear map image predicate grouping all legs at each site (`geometry.md §5.1`). -/
def LocalImageEntry {Y : Type*} (T : PlacedTensor Y) (numLegs' : ℕ) (loc' : Fin numLegs' → Y)
    (dim' : Fin numLegs' → ℕ) (e' : ((j : Fin numLegs') → Fin (dim' j)) → ZMod 2) : Prop :=
  ∃ supp : Finset Y, (∀ i, T.loc i ∈ supp) ∧ (∀ j, loc' j ∈ supp) ∧
    ∃ M : (y : Y) →
      (((j : {j : Fin numLegs' // loc' j = y}) → Fin (dim' j.val)) →
        ((i : {i : Fin T.numLegs // T.loc i = y}) → Fin (T.dim i.val)) → ZMod 2),
      ∀ b, e' b = ∑ a, T.entry a * ∏ y ∈ supp, M y (fun j => b j.val) (fun i => a i.val)

/-- Two placed tensors satisfy `IsLocalImage T₁ T₂` when `T₂` is a local linear image of `T₁`. -/
def IsLocalImage {Y : Type*} (T₁ T₂ : PlacedTensor Y) : Prop :=
  LocalImageEntry T₁ T₂.numLegs T₂.loc T₂.dim T₂.entry

/-- Ordered-pair wire array tensor on `[V]` with width `W u v` between `u` and `v`. -/
noncomputable def wireArray {V : Type*} [Fintype V] (W : V → V → ℕ) : PlacedTensor V :=
  let e := (Fintype.equivFin (V × V × Bool)).symm
  { numLegs := Fintype.card (V × V × Bool)
    loc := fun i => if (e i).2.2 then (e i).2.1 else (e i).1
    dim := fun i => 2 ^ W (e i).1 (e i).2.1
    dim_pos := fun i => Nat.two_pow_pos (W (e i).1 (e i).2.1)
    entry := fun a =>
      letI := Classical.propDecidable
      if ∀ u v : V,
          (a (e.symm (u, v, false))).val = (a (e.symm (u, v, true))).val then 1 else 0
    nonZero := by
      classical
      refine ⟨fun i => ⟨0, Nat.two_pow_pos (W (e i).1 (e i).2.1)⟩, ?_⟩
      simp }

/-- Exact wire implementation `D <- (S_1, ..., S_k)` on `V` (`geometry.md §1`). -/
def IsWireImpl {V : Type*} [Fintype V] (D : V → V → ℕ) {k : ℕ} (S : Fin k → V → V → ℕ) :
    Prop :=
  1 ≤ k ∧
  ∃ e : Fin k → (((i : Fin (wireArray D).numLegs) → Fin ((wireArray D).dim i)) → ZMod 2),
    (∀ j, LocalImageEntry (wireArray (S j)) (wireArray D).numLegs (wireArray D).loc
      (wireArray D).dim (e j)) ∧
    (∀ a, (wireArray D).entry a = ∑ j : Fin k, e j a)

/-- Wire cost inner product `d · W = ∑_{u, v} d(u, v) W(u, v)` (`geometry.md §1`). -/
def wireDot {V : Type*} [Fintype V] (d : V → V → ℝ) (W : V → V → ℕ) : ℝ :=
  ∑ u : V, ∑ v : V, d u v * (W u v : ℝ)

/-- Exact wire demand-supply admissible metric (`geometry.md §1`, eq. (1)). -/
structure AdmissibleWireMetric (V : Type*) [Fintype V] [DecidableEq V] where
  distMat : V → V → ℝ
  symm : ∀ u v : V, distMat u v = distMat v u
  diag_zero : ∀ v : V, distMat v v = 0
  nonneg : ∀ u v : V, 0 ≤ distMat u v
  tri : ∀ u v w : V, distMat u w ≤ distMat u v + distMat v w
  wire_admissible : ∀ (D : V → V → ℕ) (k : ℕ) (S : Fin k → V → V → ℕ),
    IsWireImpl D S →
    wireDot distMat D ≤ Real.logb 2 (∑ j : Fin k, (2 : ℝ) ^ wireDot distMat (S j))

/-- A complete `CAT(0)` test space `Y` equipped with a scale-1 tensor price `P` obeying additivity,
local-map monotonicity, log-sum `(10)`, and wire-metric compatibility (`geometry.md §5.1`). -/
structure TestSpace where
  Carrier : Type
  [cat0 : Geometry.Cat0GeodesicSpace Carrier]
  complete : CompleteSpace Carrier
  price : PlacedTensor Carrier → ℝ
  price_nonneg : ∀ T, 0 ≤ price T
  price_scalarOne : price (scalarOne Carrier) = 0
  price_tensorProd : ∀ T₁ T₂, price (tensorProd T₁ T₂) = price T₁ + price T₂
  price_localImage : ∀ T₁ T₂, IsLocalImage T₁ T₂ → price T₂ ≤ price T₁
  price_sum : ∀ {m n : ℕ}, 1 ≤ m → ∀ (loc : Fin n → Carrier) (dim : Fin n → ℕ)
    (hdim : ∀ i, 0 < dim i)
    (entries : Fin m → ((i : Fin n) → Fin (dim i)) → ZMod 2)
    (hE : ∀ j, ∃ a, entries j a ≠ 0)
    (hSum : ∃ a, (∑ j : Fin m, entries j a) ≠ 0),
    price ⟨n, loc, dim, hdim, fun a => ∑ j : Fin m, entries j a, hSum⟩ ≤
      Real.logb 2 (∑ j : Fin m, (2 : ℝ) ^ price ⟨n, loc, dim, hdim, entries j, hE j⟩)
  wire_dist : ∀ (u v : Carrier),
    price (wireTensor u v 1) = @dist Carrier cat0.toPseudoMetricSpace.toDist u v

/-- Normalized multi-site rank rate `R_t` (`geometry.md §5.2`) and infimal center sum `J_Y(x)`
(`geometry.md §5`). -/
noncomputable def J_centerSum (T : TestSpace) {k : ℕ} (x : Fin k → T.Carrier) : ℝ :=
  letI := T.cat0.toPseudoMetricSpace
  ⨅ z : T.Carrier, ∑ i : Fin k, dist z (x i)

/-! ### Degree-4 Graphs and Comparison Families (`walks.md` Preamble & §4) -/

/-- A finite 4-regular directed/undirected symmetric walk `K` on `M` vertices (each row sums to `1`
with weights in `(1/4) ℕ` corresponding to degree-4 arc counts). -/
structure Deg4Graph (M : ℕ) where
  adjCount : Fin M → Fin M → ℕ
  symm : ∀ i j : Fin M, adjCount i j = adjCount j i
  row_sum_four : ∀ i : Fin M, ∑ j : Fin M, adjCount i j = 4
  connected : ∀ S : Finset (Fin M), S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j ∉ S, 0 < adjCount i j

/-- Transition kernel `K(i, j) = adjCount i j / 4`. -/
noncomputable def Deg4Graph.kernel {M : ℕ} (G : Deg4Graph M) (i j : Fin M) : ℝ :=
  (G.adjCount i j : ℝ) / 4

/-- Unconditional normalized vertex variance `V(x) = E_{i, j} dist(x i, x j)^2` (`walks.md`
Preamble). -/
noncomputable def independentPairVar (T : TestSpace) {M : ℕ} (x : Fin M → T.Carrier) : ℝ :=
  letI := T.cat0.toPseudoMetricSpace
  if M = 0 then 0
  else (∑ i : Fin M, ∑ j : Fin M, dist (x i) (x j) ^ 2) / ((M : ℝ) ^ 2)

/-- Kernel Dirichlet energy `E_K(x) = E_{i, j ~ K_i} dist(x i, x j)^2` (`walks.md` Preamble). -/
noncomputable def Deg4Graph.energy {M : ℕ} (G : Deg4Graph M) (T : TestSpace)
    (x : Fin M → T.Carrier) : ℝ :=
  letI := T.cat0.toPseudoMetricSpace
  if M = 0 then 0
  else (∑ i : Fin M, ∑ j : Fin M, G.kernel i j * dist (x i) (x j) ^ 2) / (M : ℝ)

/-- Comparison family (`walks.md` Claim): connected degree-4 graphs of unbounded power-of-2 orders
`D` sharing a single finite comparison constant `Γ` across all placements in all `TestSpace`s. -/
def ComparisonFamily : Prop :=
  ∃ Γ : ℝ, 0 < Γ ∧ ∀ D₀ : ℕ, ∃ k : ℕ, D₀ ≤ 2 ^ k ∧
    ∃ G : Deg4Graph (2 ^ k), ∀ (T : TestSpace) (x : Fin (2 ^ k) → T.Carrier),
      independentPairVar T x ≤ Γ * G.energy T x

/-! ### Explicit Test, Diagonalization, and Transfer Languages -/

/-- `walks.md §1` shift-table test language on `M` data bits (fixed parameters `k, t, b`).
For valid inputs: parses `k` banks of `m` `b`-bit blocks, `m` truth tables of size `D = 2^(kt)`,
and `k` shifts `< m`, accepting iff every row `i < m` and chunk `a < b / t` passes.
For Stage-3 bridge modularity, we define the canonical parser cleanly on `Fin M → Bool`. -/
def ShiftTableTest (k t b M : ℕ) (x : Fin M → Bool) : Bool :=
  if M < 4 ∨ t = 0 ∨ k = 0 ∨ b = 0 then false
  else
    let h := Nat.clog 2 M
    let D := 2 ^ (k * t)
    let m := (M - k * h) / (k * b + D)
    if m < 2 then false
    else
      let readBits : ℕ → ℕ → ℕ := fun off len =>
        readBigEndian len (fun idx => if hidx : idx < M then x ⟨idx, hidx⟩ else false) off
      let shOffset := k * m * b + m * D
      let shiftsValid := (List.finRange k).all fun j =>
        readBits (shOffset + j.val * h) h < m
      if !shiftsValid then false
      else
        let R_b := b / t
        (List.finRange m).all fun i =>
          (List.finRange R_b).all fun a =>
            let addr := (List.finRange k).foldl (fun acc j =>
              let sj := readBits (shOffset + j.val * h) h
              let blk := (i.val + sj) % m
              let blkOff := (j.val * m + blk) * b + a.val * t
              acc * (2 ^ t) + readBits blkOff t) 0
            let tblBitOff := k * m * b + i.val * D + addr
            if hbit : tblBitOff < M then x ⟨tblBitOff, hbit⟩ else false

/-- Explicit interface handles for `DiagH` (`proof.md §Diag`) and `TransferB` (`proof.md §T4`),
to be instantiated with the full 16-register RAM + bitonic sort + `Q_k` and `T4` verifier
constructions as the Computation Bridge closes. -/
structure ComputationLangs where
  diagH : (M : ℕ) → (Fin (M / 2) → Bool) → Bool
  transferB : (M : ℕ) → (Fin M → Bool) → Bool
  prog1Prefix : (k t b : ℕ) → List Bool
  prog2Prefix : List Bool

/-! ### Exact Stage-3 Bridge Propositions -/

/-- Pillar 4 + `geometry.md` §§1-5 Bridge: finite admissible metrics embed into `TestSpace`s, and
the compactness rank-rate threshold `(11)` holds uniformly across all `TestSpace`s (with
coincident-site grouping via `kLegTensor x t A hA`). -/
def GeometryBridgeProp : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (d : AdmissibleWireMetric V),
    ∃ T : TestSpace, ∃ emb : V → T.Carrier,
      ∀ u v : V,
        @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist (emb u) (emb v) = d.distMat u v) ∧
  (∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 < ε → ε < 1 →
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ (T : TestSpace) (x : Fin k → T.Carrier) (t : ℕ), t₀ ≤ t →
      ∃ (A : (Fin k → Fin (2 ^ t)) → ZMod 2) (hA : ∃ a, A a ≠ 0),
        (1 - ε) * J_centerSum T x ≤ T.price (kLegTensor x t A hA) / (t : ℝ))

/-- Pillar 3 + `walks.md` §§1-5 Bridge (at clean constant `c_walk = 11 / 100` avoiding Python TCB):
Assuming `GeometryBridgeProp`, there exist fixed `k, t, b` (`k ≥ 9, t ≥ 1, b ≥ 3, t ∣ b`) such that
if `ShiftTableTest k t b M` has `B2SizeLe` at most `(11 / 100) * M * √(log₂ M)` for arbitrarily
large `M`, then a `ComparisonFamily` exists. -/
def WalksBridgeProp : Prop :=
  GeometryBridgeProp →
  ∃ k t b : ℕ, 9 ≤ k ∧ 1 ≤ t ∧ 3 ≤ b ∧ t ∣ b ∧
    ((∀ M₀ : ℕ, ∃ M ≥ M₀,
      ModelTransfer.B2SizeLe (ShiftTableTest k t b M)
        (Nat.floor ((11 / 100 : ℝ) * (M : ℝ) * Real.sqrt (Real.logb 2 M)))) →
      ComparisonFamily)

/-- Pillar 2 + `compression.md` + `proof.md §Diag` Bridge:
Given explicit `diagH` in `L`, a `ComparisonFamily` yields `ν > 0` such that `diagH M` cannot be
computed by `B_2` circuits of size `≤ ⌊(M / 2)^(1 + ν)⌋` for all sufficiently large `M`. -/
def CompressionDiagBridgeProp (L : ComputationLangs) : Prop :=
  ComparisonFamily →
  ∃ ν : ℝ, 0 < ν ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀,
    ¬ ModelTransfer.B2SizeLe (L.diagH M)
      (Nat.floor (((M / 2 : ℕ) : ℝ) ^ ((1 : ℝ) + ν)))

/-- Pillar 1 + `proof.md §§T1-T5` Bridge:
`transferB` transfers bounded `B_2` complexity `s ≤ ⌊M^(3/2)⌋` to `diagH M` with at most `+1`
extra gate (`s + 1`). -/
def TransferBridgeProp (L : ComputationLangs) : Prop :=
  ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ s : ℕ,
    s ≤ Nat.floor ((M : ℝ) ^ ((3 : ℝ) / 2)) →
    ModelTransfer.B2SizeLe (L.transferB M) s →
    ModelTransfer.B2SizeLe (L.diagH M) (s + 1)

/-- `proof.md ## Lang + ## T` Clock & Compilation Bridge:
For large `N`, fixing Program 1 bits in `L_NP N` yields `ShiftTableTest k t b (dataLen N)`, and
fixing Program 2 bits in `L_NP N` yields `transferB (dataLen N)`. -/
def ProgramsFitInLProp (L : ComputationLangs) : Prop :=
  (∀ k t b : ℕ, 9 ≤ k → 1 ≤ t → 3 ≤ b → t ∣ b →
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ s : ℕ,
      ModelTransfer.B2SizeLe (L_NP N) s →
      ModelTransfer.B2SizeLe (ShiftTableTest k t b (dataLen N)) (s + 1)) ∧
  (∃ N₂ : ℕ, ∀ N ≥ N₂, ∀ s : ℕ,
    ModelTransfer.B2SizeLe (L_NP N) s →
    ModelTransfer.B2SizeLe (L.transferB (dataLen N)) (s + 1))

end Superlinear
