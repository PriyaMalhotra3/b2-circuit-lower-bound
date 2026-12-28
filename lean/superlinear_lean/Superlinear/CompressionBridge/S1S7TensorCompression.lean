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
public import Compression
public import Geometry.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Order.Basic

/-!
# Compression Bridge (`compression.md` §§1–7)

Formalizes the tensor-compression pipeline from `compression.md` §§1–7 on top of the
`Compression.*` theorems:
1. §1: From admissible inequality `(15)` (`H ≥ 0`) and the `geometry.md` §1 dual claim to
   finite adaptive prefix-code tree realizations `(16)` for any `H' > H`.
2. §2: Six-site replacement (`H = 31 / 16`, `H' = 63 / 32`) via `six_site_cat0_bound_31_16`,
   and degree-`D` matrix replacement `(17)` from `Superlinear.ComparisonFamily` and
   `deficit_stub_pairing_valid`.
3. §§3–7: Lane-shifted base graphs, greedy `2d + 1` coloring, `F_2` thick/thin split,
   greedy tag offsets, `126 / 127` single-step packing contraction, degree-`D` restoration,
   and `s_0`-step / `t`-block iteration `(18)`–`(19)`.
-/

@[expose] public section

namespace Superlinear
namespace CompressionBridge

/-! ### §1: Exact `F_2` Wire Implementations, Kraft Prefix Codes, and Adaptive Trees -/

/-- A finite connected supply-demand network for `F_2` binary wire realization. -/
structure WireNetworkSpec where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  E : Type
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  I : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  supSrc : E → V
  supDst : E → V
  demSrc : I → V
  demDst : I → V
  q : E → ℝ
  hq : ∀ e : E, 0 < q e
  p : I → ℝ
  hp : ∀ i : I, 0 < p i
  nonemptyE : Nonempty E
  connected : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    ∃ e : E, (supSrc e ∈ S ∧ supDst e ∉ S) ∨ (supDst e ∈ S ∧ supSrc e ∉ S)

attribute [instance] WireNetworkSpec.fintypeV WireNetworkSpec.decEqV
attribute [instance] WireNetworkSpec.fintypeE WireNetworkSpec.decEqE
attribute [instance] WireNetworkSpec.fintypeI WireNetworkSpec.decEqI

/-- Endpoint assignments on all demanded wires of `N` at widths `d`. -/
abbrev DemAssign (N : WireNetworkSpec) (d : N.I → ℕ) : Type :=
  ((i : N.I) → Fin (d i) → ZMod 2) × ((i : N.I) → Fin (d i) → ZMod 2)

/-- Endpoint assignments on all supply wires of `N` at widths `S`. -/
abbrev SupAssign (N : WireNetworkSpec) (S : N.E → ℕ) : Type :=
  (e : N.E) → (Fin (S e) → ZMod 2) × (Fin (S e) → ZMod 2)

/-- Shared supply assignment putting identical bits on both ends of each supply edge. -/
def sharedSup {N : WireNetworkSpec} {S : N.E → ℕ}
    (s : (e : N.E) → Fin (S e) → ZMod 2) : SupAssign N S :=
  fun e => (s e, s e)

/-- Exact demanded equality indicator product `∏ i, [u i = w i]` over `ZMod 2`. -/
def demEqProd (N : WireNetworkSpec) (d : N.I → ℕ)
    (u w : (i : N.I) → Fin (d i) → ZMod 2) : ZMod 2 :=
  ∏ i : N.I, if u i = w i then 1 else 0

/-- Exact `F_2` binary wire implementation `d ← (S_1, ..., S_m)` on `N`. -/
structure WireImpl (N : WireNetworkSpec) (d : N.I → ℕ) where
  ι : Type
  [fintypeι : Fintype ι]
  [decEqι : DecidableEq ι]
  nonemptyι : Nonempty ι
  S : ι → N.E → ℕ
  F : (j : ι) → N.V → DemAssign N d → SupAssign N (S j) → ZMod 2
  localDem : ∀ j v u₁ w₁ u₂ w₂ s,
    (∀ i, N.demSrc i = v → u₁ i = u₂ i) →
    (∀ i, N.demDst i = v → w₁ i = w₂ i) →
    F j v (u₁, w₁) s = F j v (u₂, w₂) s
  localSup : ∀ j v de s₁ s₂,
    (∀ e, N.supSrc e = v → (s₁ e).1 = (s₂ e).1) →
    (∀ e, N.supDst e = v → (s₁ e).2 = (s₂ e).2) →
    F j v de s₁ = F j v de s₂
  exact : ∀ u w : (i : N.I) → Fin (d i) → ZMod 2,
    demEqProd N d u w =
      ∑ j : ι, ∑ s : ((e : N.E) → Fin (S j e) → ZMod 2),
        ∏ v : N.V, F j v (u, w) (sharedSup s)

attribute [instance] WireImpl.fintypeι WireImpl.decEqι

/-- A metric `d` on `N.V` is `WireAdmissible` if every exact `WireImpl` obeys `geometry.md` (1). -/
def WireAdmissible (N : WireNetworkSpec) (d : AdmissibleWireMetric N.V) : Prop :=
  ∀ (dem : N.I → ℕ) (impl : WireImpl N dem),
    ∑ i : N.I, (dem i : ℝ) * d.distMat (N.demSrc i) (N.demDst i) ≤
      Real.logb 2 (∑ j : impl.ι, (2 : ℝ) ^
        (∑ e : N.E, (impl.S j e : ℝ) * d.distMat (N.supSrc e) (N.supDst e)))

/-- `geometry.md` §1 Dual Claim and `TestSpace` embedding interface for a network `N`. -/
structure WireGeometryAssumptions (N : WireNetworkSpec) : Prop where
  embedTestSpace : ∀ d : AdmissibleWireMetric N.V, WireAdmissible N d →
    ∃ T : TestSpace, ∃ emb : N.V → T.Carrier,
      ∀ u v : N.V,
        @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist (emb u) (emb v) = d.distMat u v
  dualClaim : ∀ (w : N.E → ℝ) (x : N.I → ℝ),
    (∀ e, 0 ≤ w e) → (∑ e : N.E, w e = 1) → (∀ i, 0 ≤ x i) →
    ∃ d : AdmissibleWireMetric N.V, WireAdmissible N d ∧
      (∀ e : N.E, d.distMat (N.supSrc e) (N.supDst e) ≤ w e) ∧
      ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        ∃ (dem : N.I → ℕ) (impl : WireImpl N dem),
          (∀ i : N.I, (m : ℝ) * x i ≤ (dem i : ℝ)) ∧
          Compression.scalarCost w (fun j e => (impl.S j e : ℝ)) ≤
            (m : ℝ) * (∑ i : N.I, x i * d.distMat (N.demSrc i) (N.demDst i) + ε)

/-- Inequality `(15)` on `N` with constant `H ≥ 0` over all wire-admissible metrics. -/
def AdmissibleIneq15 (N : WireNetworkSpec) (H : ℝ) : Prop :=
  ∀ d : AdmissibleWireMetric N.V, WireAdmissible N d →
    ∑ i : N.I, N.p i * d.distMat (N.demSrc i) (N.demDst i) ^ 2 ≤
      H * ∑ e : N.E, N.q e * d.distMat (N.supSrc e) (N.supDst e) ^ 2

/-- Pinning excess demand bits down from `d` to `d' ≤ d` preserves exactness and supply `S`. -/
noncomputable def WireImpl.pinDemand {N : WireNetworkSpec} {d d' : N.I → ℕ}
    (hle : ∀ i, d' i ≤ d i) (impl : WireImpl N d) : WireImpl N d' where
  ι := impl.ι
  nonemptyι := impl.nonemptyι
  S := impl.S
  F j v de se :=
    let pad : ((i : N.I) → Fin (d' i) → ZMod 2) → ((i : N.I) → Fin (d i) → ZMod 2) :=
      fun u i k => if hk : k.val < d' i then u i ⟨k.val, hk⟩ else 0
    impl.F j v (pad de.1, pad de.2) se
  localDem j v u₁ w₁ u₂ w₂ s hu hw := by
    apply impl.localDem
    · intro i hi
      funext k
      simp only [hu i hi]
    · intro i hi
      funext k
      simp only [hw i hi]
  localSup j v de s₁ s₂ hs hd := impl.localSup j v _ s₁ s₂ hs hd
  exact u w := by
    let pad : ((i : N.I) → Fin (d' i) → ZMod 2) → ((i : N.I) → Fin (d i) → ZMod 2) :=
      fun f i k => if hk : k.val < d' i then f i ⟨k.val, hk⟩ else 0
    have heq : demEqProd N d' u w = demEqProd N d (pad u) (pad w) := by
      unfold demEqProd
      refine Finset.prod_congr rfl fun i _ => ?_
      have hiff : u i = w i ↔ pad u i = pad w i := by
        constructor
        · intro h; funext k; simp only [pad, h]
        · intro h; funext k
          have hk : k.val < d i := Nat.lt_of_lt_of_le k.isLt (hle i)
          have h1 := congr_fun h ⟨k.val, hk⟩
          simpa [pad, k.isLt] using h1
      by_cases h : u i = w i
      · simp [h, hiff.mp h]
      · have h' : pad u i ≠ pad w i := fun hc => h (hiff.mpr hc)
        simp [h, h']
    rw [heq]
    exact impl.exact (pad u) (pad w)

/-- Zero-demand `WireImpl` using a single branch and zero supply wires. -/
def WireImpl.zero (N : WireNetworkSpec) : WireImpl N (fun _ => 0) where
  ι := Unit
  nonemptyι := ⟨()⟩
  S _ _ := 0
  F _ _ _ _ := 1
  localDem _ _ _ _ _ _ _ _ _ := rfl
  localSup _ _ _ _ _ _ _ := rfl
  exact u w := by
    have hu : u = w := by funext i k; exact Fin.elim0 k
    simp [demEqProd, hu]

/-- Split a bit vector of length `m + n` into its length-`m` prefix and length-`n` suffix. -/
def splitFinAdd {m n : ℕ} (f : Fin (m + n) → ZMod 2) :
    (Fin m → ZMod 2) × (Fin n → ZMod 2) :=
  (fun i => f (Fin.castAdd n i), fun j => f (Fin.natAdd m j))

/-- Concatenate a length-`m` bit vector and a length-`n` bit vector. -/
def joinFinAdd {m n : ℕ} (a : Fin m → ZMod 2) (b : Fin n → ZMod 2) :
    Fin (m + n) → ZMod 2 :=
  fun k => if hk : k.val < m then a ⟨k.val, hk⟩ else b ⟨k.val - m, by omega⟩

lemma splitFinAdd_join {m n : ℕ} (a : Fin m → ZMod 2) (b : Fin n → ZMod 2) :
    splitFinAdd (joinFinAdd a b) = (a, b) := by
  ext i
  · simp [splitFinAdd, joinFinAdd]
  · simp [splitFinAdd, joinFinAdd]

lemma joinFinAdd_split {m n : ℕ} (f : Fin (m + n) → ZMod 2) :
    joinFinAdd (splitFinAdd f).1 (splitFinAdd f).2 = f := by
  funext k
  by_cases hk : k.val < m
  · simp [joinFinAdd, splitFinAdd, hk]
  · simp only [joinFinAdd, splitFinAdd, hk, ↓reduceDIte]
    congr 1
    ext
    simp [Fin.natAdd]
    omega

/-- Tensor product of two `WireImpl`s implementing `d₁ + d₂` with summed supplies `S₁ + S₂`. -/
noncomputable def WireImpl.prod {N : WireNetworkSpec} {d₁ d₂ : N.I → ℕ}
    (impl₁ : WireImpl N d₁) (impl₂ : WireImpl N d₂) :
    WireImpl N (fun i => d₁ i + d₂ i) where
  ι := impl₁.ι × impl₂.ι
  nonemptyι := ⟨(impl₁.nonemptyι.some, impl₂.nonemptyι.some)⟩
  S j e := impl₁.S j.1 e + impl₂.S j.2 e
  F j v de se :=
    let u₁ := fun i => (splitFinAdd (de.1 i)).1
    let u₂ := fun i => (splitFinAdd (de.1 i)).2
    let w₁ := fun i => (splitFinAdd (de.2 i)).1
    let w₂ := fun i => (splitFinAdd (de.2 i)).2
    let s₁ := fun e => ((splitFinAdd (se e).1).1, (splitFinAdd (se e).2).1)
    let s₂ := fun e => ((splitFinAdd (se e).1).2, (splitFinAdd (se e).2).2)
    impl₁.F j.1 v (u₁, w₁) s₁ * impl₂.F j.2 v (u₂, w₂) s₂
  localDem j v u₁ w₁ u₂ w₂ s hu hw := by
    dsimp only
    congr 1
    · apply impl₁.localDem
      · intro i hi; simp [splitFinAdd, hu i hi]
      · intro i hi; simp [splitFinAdd, hw i hi]
    · apply impl₂.localDem
      · intro i hi; simp [splitFinAdd, hu i hi]
      · intro i hi; simp [splitFinAdd, hw i hi]
  localSup j v de s₁ s₂ hs hd := by
    dsimp only
    congr 1
    · apply impl₁.localSup
      · intro e he; simp [splitFinAdd, hs e he]
      · intro e he; simp [splitFinAdd, hd e he]
    · apply impl₂.localSup
      · intro e he; simp [splitFinAdd, hs e he]
      · intro e he; simp [splitFinAdd, hd e he]
  exact u w := by
    let u₁ := fun i => (splitFinAdd (u i)).1
    let u₂ := fun i => (splitFinAdd (u i)).2
    let w₁ := fun i => (splitFinAdd (w i)).1
    let w₂ := fun i => (splitFinAdd (w i)).2
    have hdem : demEqProd N (fun i => d₁ i + d₂ i) u w =
        demEqProd N d₁ u₁ w₁ * demEqProd N d₂ u₂ w₂ := by
      unfold demEqProd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hiff : u i = w i ↔ u₁ i = w₁ i ∧ u₂ i = w₂ i := by
        constructor
        · intro h; simp [u₁, u₂, w₁, w₂, h]
        · rintro ⟨h1, h2⟩
          rw [← joinFinAdd_split (u i), ← joinFinAdd_split (w i)]
          change joinFinAdd (u₁ i) (u₂ i) = joinFinAdd (w₁ i) (w₂ i)
          rw [h1, h2]
      by_cases h : u i = w i
      · have h' := hiff.mp h
        simp [h, h'.1, h'.2]
      · have h' : ¬ (u₁ i = w₁ i ∧ u₂ i = w₂ i) := fun hc => h (hiff.mpr hc)
        by_cases h1 : u₁ i = w₁ i
        · have h2 : u₂ i ≠ w₂ i := fun hc => h' ⟨h1, hc⟩
          simp [h, h1, h2]
        · simp [h, h1]
    rw [hdem, impl₁.exact u₁ w₁, impl₂.exact u₂ w₂]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    let eSup : ((e : N.E) → Fin (impl₁.S j₁ e + impl₂.S j₂ e) → ZMod 2) ≃
        ((e : N.E) → Fin (impl₁.S j₁ e) → ZMod 2) ×
        ((e : N.E) → Fin (impl₂.S j₂ e) → ZMod 2) :=
      { toFun := fun s => (fun e => (splitFinAdd (s e)).1, fun e => (splitFinAdd (s e)).2)
        invFun := fun p e => joinFinAdd (p.1 e) (p.2 e)
        left_inv := fun s => funext fun e => joinFinAdd_split (s e)
        right_inv := fun p => Prod.ext
          (funext fun e => (congrArg Prod.fst (splitFinAdd_join (p.1 e) (p.2 e))))
          (funext fun e => (congrArg Prod.snd (splitFinAdd_join (p.1 e) (p.2 e)))) }
    rw [Fintype.sum_equiv eSup _ (fun p =>
      (∏ v : N.V, impl₁.F j₁ v (u₁, w₁) (sharedSup p.1)) *
        (∏ v : N.V, impl₂.F j₂ v (u₂, w₂) (sharedSup p.2)))]
    · rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum]
    · intro s
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp only [eSup, Equiv.coe_fn_mk]
      rfl

/-- Iterated `m`-fold tensor power of a `WireImpl`, implementing `m * d`. -/
noncomputable def WireImpl.pow {N : WireNetworkSpec} {d : N.I → ℕ}
    (impl : WireImpl N d) : (m : ℕ) → WireImpl N (fun i => m * d i)
  | 0 => by
    simpa [zero_mul] using WireImpl.zero N
  | m + 1 => by
    have h := WireImpl.prod (WireImpl.pow impl m) impl
    refine
      { ι := h.ι
        nonemptyι := h.nonemptyι
        S := h.S
        F := fun j v de se =>
          let castF : ((i : N.I) → Fin ((m + 1) * d i) → ZMod 2) →
              ((i : N.I) → Fin (m * d i + d i) → ZMod 2) :=
            fun u i => u i ∘ Fin.cast (by ring)
          h.F j v (castF de.1, castF de.2) se
        localDem := fun j v u₁ w₁ u₂ w₂ s hu hw => by
          apply h.localDem
          · intro i hi; funext k; exact congr_fun (hu i hi) _
          · intro i hi; funext k; exact congr_fun (hw i hi) _
        localSup := fun j v de s₁ s₂ hs hd => h.localSup j v _ s₁ s₂ hs hd
        exact := fun u w => by
          let castF : ((i : N.I) → Fin ((m + 1) * d i) → ZMod 2) →
              ((i : N.I) → Fin (m * d i + d i) → ZMod 2) :=
            fun f i => f i ∘ Fin.cast (by ring)
          have hdem : demEqProd N (fun i => (m + 1) * d i) u w =
              demEqProd N (fun i => m * d i + d i) (castF u) (castF w) := by
            unfold demEqProd
            refine Finset.prod_congr rfl fun i _ => ?_
            have hiff : u i = w i ↔ castF u i = castF w i := by
              constructor
              · intro he; funext k; simp [castF, he]
              · intro he; funext k
                have := congr_fun he (Fin.cast (by ring) k)
                simpa [castF] using this
            by_cases h : u i = w i
            · simp [h, hiff.mp h]
            · have h' : castF u i ≠ castF w i := fun hc => h (hiff.mpr hc)
              simp [h, h']
          rw [hdem]
          exact h.exact (castF u) (castF w) }

/-! #### Explicit Prefix-Free Code Construction from Kraft's Inequality -/

/-- Big-endian `len`-bit representation of natural number `n`. -/
def natToBits (len n : ℕ) : List Bool :=
  (List.range len).map fun i => n.testBit (len - 1 - i)

lemma natToBits_length (len n : ℕ) : (natToBits len n).length = len := by
  simp [natToBits]

lemma testBit_div_two_pow_eq (n a b k : ℕ) (hk : k < a) :
    (n / 2 ^ b).testBit (a - 1 - k) = n.testBit (a + b - 1 - k) := by
  rw [Nat.testBit_div_two_pow]
  congr 1
  omega

lemma natToBits_prefix_of_div {s₁ s₂ n₁ n₂ : ℕ} (hs : s₁ ≤ s₂)
    (hn : n₁ = n₂ / 2 ^ (s₂ - s₁)) :
    natToBits s₁ n₁ <+: natToBits s₂ n₂ := by
  rw [List.prefix_iff_getElem]
  refine ⟨by simp [natToBits_length, hs], fun i hi => ?_⟩
  simp only [natToBits_length] at hi
  simp only [natToBits, List.getElem_map, List.getElem_range, hn]
  have hsub : s₂ - 1 - i = s₁ + (s₂ - s₁) - 1 - i := by omega
  rw [hsub, testBit_div_two_pow_eq n₂ s₁ (s₂ - s₁) i hi]

lemma natToBits_inj {s n₁ n₂ : ℕ} (h1 : n₁ < 2 ^ s) (h2 : n₂ < 2 ^ s)
    (heq : natToBits s n₁ = natToBits s n₂) : n₁ = n₂ := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < s
  · have hget := congr_arg (fun l : List Bool => l[s - 1 - k]?) heq
    have hi : s - 1 - k < s := by omega
    simp only [natToBits, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.some.injEq] at hget
    have he : s - 1 - (s - 1 - k) = k := by omega
    rwa [he] at hget
  · have hk1 : n₁ < 2 ^ k := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hk2 : n₂ < 2 ^ k := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hk1, Nat.testBit_lt_two_pow hk2]

lemma natToBits_not_prefix_of_ne_div {s₁ s₂ n₁ n₂ : ℕ} (hs : s₁ ≤ s₂)
    (h1 : n₁ < 2 ^ s₁) (h2 : n₂ < 2 ^ s₂) (hne : n₁ ≠ n₂ / 2 ^ (s₂ - s₁)) :
    ¬ (natToBits s₁ n₁ <+: natToBits s₂ n₂) := by
  intro hp
  have hp' := natToBits_prefix_of_div hs (rfl : n₂ / 2 ^ (s₂ - s₁) = n₂ / 2 ^ (s₂ - s₁))
  have heq : natToBits s₁ n₁ = natToBits s₁ (n₂ / 2 ^ (s₂ - s₁)) := by
    apply List.ext_getElem
    · simp [natToBits_length]
    · intro i hi1 hi2
      have hlen1 : i < (natToBits s₁ n₁).length := hi1
      have hlen2 : i < (natToBits s₁ (n₂ / 2 ^ (s₂ - s₁))).length := hi2
      rw [hp.getElem hlen1, hp'.getElem hlen2]
  have hdiv : n₂ / 2 ^ (s₂ - s₁) < 2 ^ s₁ := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
    have hadd : s₁ + (s₂ - s₁) = s₂ := Nat.add_sub_of_le hs
    rwa [hadd]
  exact hne (natToBits_inj h1 hdiv heq)

/-- Explicit prefix-free binary codewords from Kraft's inequality `kraftSum s ≤ 1`. -/
theorem kraft_prefix_code_exists {ι : Type*} [Fintype ι]
    (s : ι → ℕ) (hkraft : Compression.kraftSum s ≤ 1) :
    ∃ code : ι → List Bool,
      (∀ j : ι, (code j).length = s j) ∧
      (∀ j₁ j₂ : ι, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)) := by
  classical
  let L : ℕ := Finset.univ.sup s
  have hL : ∀ j : ι, s j ≤ L := fun j => Finset.le_sup (Finset.mem_univ j)
  have hsum_real : (∑ j : ι, ((2 : ℕ) ^ (L - s j) : ℝ)) ≤ (2 : ℝ) ^ L := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ L := by positivity
    have hmul := mul_le_mul_of_nonneg_left hkraft hpos
    rw [mul_one, Compression.kraftSum, Finset.mul_sum] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : s j ≤ L := hL j
    have h2L : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - s j) * (2 : ℝ) ^ s j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [h2L, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    push_cast
    rfl
  have hsum_nat : ∑ j : ι, 2 ^ (L - s j) ≤ 2 ^ L := by exact_mod_cast hsum_real
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let r : Fin n → Fin n → Prop := fun a b =>
    s (e.symm a) < s (e.symm b) ∨ (s (e.symm a) = s (e.symm b) ∧ a ≤ b)
  have hr_trans : ∀ a b c, r a b → r b c → r a c := by
    intro a b c hab hbc
    rcases hab with h1 | ⟨h1, ha⟩ <;> rcases hbc with h2 | ⟨h2, hb⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, le_trans ha hb⟩
  have hr_anti : ∀ a b, r a b → r b a → a = b := by
    intro a b hab hba
    rcases hab with h1 | ⟨h1, ha⟩ <;> rcases hba with h2 | ⟨h2, hb⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
    · rw [h1] at h2; exact absurd h2 (lt_irrefl _)
    · exact le_antisymm ha hb
  have hr_tot : ∀ a b, r a b ∨ r b a := by
    intro a b
    rcases lt_trichotomy (s (e.symm a)) (s (e.symm b)) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)
  have : IsTrans (Fin n) r := ⟨hr_trans⟩
  have : Std.Antisymm r := ⟨hr_anti⟩
  have : Std.Total r := ⟨hr_tot⟩
  let ord : List (Fin n) := (Finset.univ : Finset (Fin n)).sort r
  have hord_nodup : ord.Nodup := (Finset.univ : Finset (Fin n)).sort_nodup r
  have hord_mem : ∀ a : Fin n, a ∈ ord := fun a => (Finset.mem_sort r).mpr (Finset.mem_univ a)
  have hord_pw : ord.Pairwise r := Finset.pairwise_sort _ r
  let weight : Fin n → ℕ := fun a => 2 ^ (L - s (e.symm a))
  have hsum_ord : (ord.map weight).sum ≤ 2 ^ L := by
    have hperm : List.Perm ord (Finset.univ : Finset (Fin n)).toList := by
      refine List.perm_iff_count.mpr fun a => ?_
      have hm1 : a ∈ ord := hord_mem a
      have hm2 : a ∈ (Finset.univ : Finset (Fin n)).toList :=
        Finset.mem_toList.mpr (Finset.mem_univ a)
      rw [List.count_eq_one_of_mem hord_nodup hm1,
        List.count_eq_one_of_mem (Finset.nodup_toList _) hm2]
    rw [(hperm.map weight).sum_eq]
    have hsum_fin : (∑ a : Fin n, weight a) = ∑ j : ι, 2 ^ (L - s j) :=
      Fintype.sum_equiv e.symm _ _ fun _ => rfl
    have hsum_list : (List.map weight (Finset.univ : Finset (Fin n)).toList).sum =
        ∑ a : Fin n, weight a := by
      have aux : ∀ s : Finset (Fin n), (s.toList.map weight).sum = ∑ a ∈ s, weight a := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hp : List.Perm (insert a s).toList (a :: s.toList) := by
            refine List.perm_iff_count.mpr fun x => ?_
            have h1 : (insert a s).toList.Nodup := Finset.nodup_toList _
            have h2 : (a :: s.toList).Nodup :=
              List.nodup_cons.mpr ⟨by simp [ha], Finset.nodup_toList _⟩
            by_cases hx : x ∈ insert a s
            · have hx' : x ∈ a :: s.toList := by simpa using hx
              rw [List.count_eq_one_of_mem h1 (Finset.mem_toList.mpr hx),
                List.count_eq_one_of_mem h2 hx']
            · have hx' : x ∉ a :: s.toList := by simpa using hx
              rw [List.count_eq_zero_of_not_mem (by simpa using hx),
                List.count_eq_zero_of_not_mem hx']
          rw [(hp.map weight).sum_eq, List.map_cons, List.sum_cons, ih]
      exact aux Finset.univ
    linarith
  let startPos : ℕ → ℕ := fun k => ((ord.take k).map weight).sum
  let idxOf : Fin n → ℕ := fun a => ord.idxOf a
  have hidx_lt : ∀ a : Fin n, idxOf a < ord.length :=
    fun a => List.idxOf_lt_length_iff.mpr (hord_mem a)
  have hord_idx : ∀ a : Fin n, ord[idxOf a]'(hidx_lt a) = a :=
    fun a => List.getElem_idxOf (hidx_lt a)
  have hidx_inj : ∀ a b : Fin n, a ≠ b → idxOf a ≠ idxOf b := by
    intro a b hab heq
    apply hab
    rw [← hord_idx a, ← hord_idx b]
    congr 1
  have hmono_s : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < ord.length) (hk₂ : k₂ < ord.length),
      k₁ < k₂ → s (e.symm ord[k₁]) ≤ s (e.symm ord[k₂]) := by
    intro k₁ k₂ hk₁ hk₂ hlt
    have hpw := List.pairwise_iff_getElem.mp hord_pw k₁ k₂ hk₁ hk₂ hlt
    rcases hpw with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hdvd_take : ∀ {k : ℕ} (hk : k < ord.length),
      weight ord[k] ∣ startPos k := by
    intro k hk
    dsimp only [startPos]
    have hsub : ∀ x ∈ (ord.take k).map weight, weight ord[k] ∣ x := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨b, hb, rfl⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hb
      have hm_take : m < min k ord.length := by simpa [List.length_take] using hm
      have hm_ord : m < ord.length := lt_of_lt_of_le hm_take (min_le_right _ _)
      have hmk : m < k := lt_of_lt_of_le hm_take (min_le_left _ _)
      have hs_le := hmono_s hm_ord hk hmk
      have heq_get : (ord.take k)[m]'hm = ord[m]'hm_ord := List.getElem_take
      rw [heq_get]
      have h1 := hL (e.symm ord[k])
      have h2 := hL (e.symm ord[m])
      exact Nat.pow_dvd_pow 2 (by omega)
    exact List.dvd_sum hsub
  have hpos_add : ∀ {k : ℕ} (hk : k < ord.length),
      startPos k + weight ord[k] ≤ (ord.map weight).sum := by
    intro k hk
    have htake : (ord.take (k + 1)).map weight =
        (ord.take k).map weight ++ [weight ord[k]] := by
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton]
    have hsum1 : startPos k + weight ord[k] = ((ord.take (k + 1)).map weight).sum := by
      rw [htake, List.sum_append, List.sum_singleton]
    rw [hsum1]
    have hpref : (ord.take (k + 1)).map weight <+: ord.map weight :=
      (List.take_prefix (k + 1) ord).map weight
    obtain ⟨t, ht⟩ := hpref
    rw [← ht, List.sum_append]
    exact Nat.le_add_right _ _
  have hpos_le : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < ord.length) (hk₂ : k₂ < ord.length),
      k₁ < k₂ → startPos k₁ + weight ord[k₁] ≤ startPos k₂ := by
    intro k₁ k₂ hk₁ hk₂ hlt
    have htake : (ord.take (k₁ + 1)).map weight =
        (ord.take k₁).map weight ++ [weight ord[k₁]] := by
      rw [List.take_succ_eq_append_getElem hk₁, List.map_append, List.map_singleton]
    have hsum1 : startPos k₁ + weight ord[k₁] = ((ord.take (k₁ + 1)).map weight).sum := by
      rw [htake, List.sum_append, List.sum_singleton]
    rw [hsum1]
    have hpref : ord.take (k₁ + 1) <+: ord.take k₂ := by
      have heq : ord.take (k₁ + 1) = (ord.take k₂).take (k₁ + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [heq]
      exact List.take_prefix _ _
    obtain ⟨t, ht⟩ := hpref.map weight
    change ((ord.take (k₁ + 1)).map weight).sum ≤ ((ord.take k₂).map weight).sum
    rw [← ht, List.sum_append]
    exact Nat.le_add_right _ _
  let codeNat : Fin n → ℕ := fun a => startPos (idxOf a) / weight a
  have hcode_lt : ∀ a : Fin n, codeNat a < 2 ^ s (e.symm a) := by
    intro a
    dsimp only [codeNat]
    have hk := hidx_lt a
    have ha_eq : ord[idxOf a]'hk = a := hord_idx a
    have hpa := hpos_add hk
    rw [ha_eq] at hpa
    have hle : startPos (idxOf a) + weight a ≤ 2 ^ L := le_trans hpa hsum_ord
    have hdvd : weight a ∣ startPos (idxOf a) := by
      simpa only [hord_idx] using hdvd_take hk
    have hwpos : 0 < weight a := Nat.two_pow_pos _
    rw [Nat.div_lt_iff_lt_mul hwpos]
    have hmul_eq : 2 ^ s (e.symm a) * weight a = 2 ^ L := by
      dsimp only [weight]
      rw [← pow_add, Nat.add_sub_of_le (hL (e.symm a))]
    rw [hmul_eq]
    obtain ⟨q, hq⟩ := hdvd
    rw [hq] at hle ⊢
    have hq_mul : (q + 1) * weight a ≤ 2 ^ L := by linarith
    have hw_add : weight a * q + weight a = (q + 1) * weight a := by ring
    omega
  let code : ι → List Bool := fun j => natToBits (s j) (codeNat (e j))
  refine ⟨code, fun j => natToBits_length (s j) _, fun j₁ j₂ hj => ?_⟩
  have hene : e j₁ ≠ e j₂ := fun hc => hj (e.injective hc)
  have hkne : idxOf (e j₁) ≠ idxOf (e j₂) := hidx_inj (e j₁) (e j₂) hene
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · have hk1 := hidx_lt (e j₁)
    have hk2 := hidx_lt (e j₂)
    have hs12 : s j₁ ≤ s j₂ := by
      have h := hmono_s hk1 hk2 hlt
      simpa [hord_idx] using h
    have h1 := hcode_lt (e j₁)
    have h2 := hcode_lt (e j₂)
    simp only [Equiv.symm_apply_apply] at h1 h2
    have hne : codeNat (e j₁) ≠ codeNat (e j₂) / 2 ^ (s j₂ - s j₁) := by
      have hpl := hpos_le hk1 hk2 hlt
      rw [hord_idx (e j₁)] at hpl
      have hdvd1 : weight (e j₁) ∣ startPos (idxOf (e j₁)) := by
        simpa only [hord_idx] using hdvd_take hk1
      have hdvd2 : weight (e j₂) ∣ startPos (idxOf (e j₂)) := by
        simpa only [hord_idx] using hdvd_take hk2
      have hw1 : 0 < weight (e j₁) := Nat.two_pow_pos _
      have hdiv_le : codeNat (e j₁) + 1 ≤ startPos (idxOf (e j₂)) / weight (e j₁) := by
        rw [Nat.le_div_iff_mul_le hw1]
        obtain ⟨q, hq⟩ := hdvd1
        have hq' : codeNat (e j₁) = q := by
          dsimp only [codeNat]
          rw [hq, Nat.mul_div_cancel_left _ hw1]
        rw [hq, ← hq'] at hpl
        linarith
      have hdiv_eq : startPos (idxOf (e j₂)) / weight (e j₁) =
          codeNat (e j₂) / 2 ^ (s j₂ - s j₁) := by
        obtain ⟨q₂, hq₂⟩ := hdvd2
        have hq₂' : codeNat (e j₂) = q₂ := by
          dsimp only [codeNat]
          rw [hq₂, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        rw [hq₂', hq₂]
        dsimp only [weight]
        simp only [Equiv.symm_apply_apply]
        have heq_pow : 2 ^ (L - s j₁) = 2 ^ (L - s j₂) * 2 ^ (s j₂ - s j₁) := by
          rw [← pow_add]
          congr 1
          have := hL j₁
          have := hL j₂
          omega
        rw [heq_pow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      omega
    exact natToBits_not_prefix_of_ne_div hs12 h1 h2 hne
  · have hk1 := hidx_lt (e j₁)
    have hk2 := hidx_lt (e j₂)
    have hs21 : s j₂ ≤ s j₁ := by
      have h := hmono_s hk2 hk1 hgt
      simpa [hord_idx] using h
    intro hp
    have hlen := hp.length_le
    simp only [code, natToBits_length] at hlen
    have hs_eq : s j₁ = s j₂ := le_antisymm hlen hs21
    have h1 := hcode_lt (e j₁)
    have h2 := hcode_lt (e j₂)
    simp only [Equiv.symm_apply_apply] at h1 h2
    have hne_c : codeNat (e j₂) ≠ codeNat (e j₁) := by
      have hpl := hpos_le hk2 hk1 hgt
      rw [hord_idx (e j₂)] at hpl
      have hw1 : weight (e j₁) = weight (e j₂) := by
        dsimp only [weight]
        simp only [Equiv.symm_apply_apply, hs_eq]
      have hdvd1 : weight (e j₁) ∣ startPos (idxOf (e j₁)) := by
        simpa only [hord_idx] using hdvd_take hk1
      have hdvd2 : weight (e j₂) ∣ startPos (idxOf (e j₂)) := by
        simpa only [hord_idx] using hdvd_take hk2
      obtain ⟨q₁, hq₁⟩ := hdvd1
      obtain ⟨q₂, hq₂⟩ := hdvd2
      have h1' : codeNat (e j₁) = q₁ := by
        dsimp only [codeNat]
        rw [hq₁, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      have h2' : codeNat (e j₂) = q₂ := by
        dsimp only [codeNat]
        rw [hq₂, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      rw [h1', h2']
      rw [hq₁, hq₂, hw1] at hpl
      have hw2pos : 0 < weight (e j₂) := Nat.two_pow_pos _
      intro heq
      rw [heq] at hpl
      omega
    have heq_list : code j₁ = code j₂ := by
      apply hp.eq_of_length
      simp [code, natToBits_length, hs_eq]
    have h2' : codeNat (e j₂) < 2 ^ s j₁ := hs_eq ▸ h2
    have heq_nat : codeNat (e j₁) = codeNat (e j₂) :=
      natToBits_inj h1 h2' (by simpa [code, hs_eq] using heq_list)
    exact hne_c heq_nat.symm

/-! #### Adaptive Prefix-Code Tree and `(16)` Realization (`compression.md` §1) -/

lemma stepDemCast (depth w : ℕ) : (depth + 1) * w = depth * w + w := by
  ring

/-- Adaptive prefix-code tree of depth `depth` on wire network `N`. -/
inductive AdaptiveTree (N : WireNetworkSpec) (d : N.I → ℕ) : ℕ → Type 1
  | leaf : AdaptiveTree N d 0
  | node {depth : ℕ} (impl : WireImpl N d) (s : impl.ι → ℕ)
      (code : impl.ι → List Bool)
      (hcode_len : ∀ j, (code j).length = s j)
      (hcode_pf : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂))
      (children : impl.ι → AdaptiveTree N d depth) :
      AdaptiveTree N d (depth + 1)

/-- Root-to-leaf paths in an `AdaptiveTree`. -/
inductive TreeLeaf {N : WireNetworkSpec} {d : N.I → ℕ} :
    {depth : ℕ} → AdaptiveTree N d depth → Type 1
  | leaf : TreeLeaf AdaptiveTree.leaf
  | step {depth : ℕ} {impl : WireImpl N d} {s : impl.ι → ℕ}
      {code : impl.ι → List Bool} {hlen : ∀ j, (code j).length = s j}
      {hpf : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)}
      {children : impl.ι → AdaptiveTree N d depth}
      (j : impl.ι) (sub : TreeLeaf (children j)) :
      TreeLeaf (AdaptiveTree.node impl s code hlen hpf children)

/-- Equivalence for leaf type at `AdaptiveTree.leaf`. -/
def treeLeafLeafEquiv {N : WireNetworkSpec} {d : N.I → ℕ} :
    TreeLeaf (AdaptiveTree.leaf (N := N) (d := d)) ≃ PUnit.{2} where
  toFun _ := PUnit.unit
  invFun _ := TreeLeaf.leaf
  left_inv L := by cases L; rfl
  right_inv _ := rfl

/-- Equivalence for leaf type at `AdaptiveTree.node`. -/
def treeLeafNodeEquiv {N : WireNetworkSpec} {d : N.I → ℕ} {depth : ℕ}
    (impl : WireImpl N d) (s : impl.ι → ℕ) (code : impl.ι → List Bool)
    (hlen : ∀ j, (code j).length = s j)
    (hpf : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂))
    (children : impl.ι → AdaptiveTree N d depth) :
    TreeLeaf (AdaptiveTree.node impl s code hlen hpf children) ≃
      Σ j : impl.ι, TreeLeaf (children j) where
  toFun
    | TreeLeaf.step j sub => ⟨j, sub⟩
  invFun
    | ⟨j, sub⟩ => TreeLeaf.step j sub
  left_inv L := by cases L; rfl
  right_inv p := by rcases p with ⟨j, sub⟩; rfl

instance treeLeafFintype {N : WireNetworkSpec} {d : N.I → ℕ} :
    {depth : ℕ} → (T : AdaptiveTree N d depth) → Fintype (TreeLeaf T)
  | 0, AdaptiveTree.leaf => Fintype.ofEquiv PUnit.{2} treeLeafLeafEquiv.symm
  | _ + 1, AdaptiveTree.node impl s code hlen hpf children =>
      letI : Fintype impl.ι := impl.fintypeι
      letI : ∀ j, Fintype (TreeLeaf (children j)) := fun j => treeLeafFintype (children j)
      Fintype.ofEquiv (Σ j : impl.ι, TreeLeaf (children j))
        (treeLeafNodeEquiv impl s code hlen hpf children).symm

instance treeLeafDecidableEq {N : WireNetworkSpec} {d : N.I → ℕ} :
    {depth : ℕ} → (T : AdaptiveTree N d depth) → DecidableEq (TreeLeaf T)
  | 0, AdaptiveTree.leaf => Equiv.decidableEq treeLeafLeafEquiv
  | _ + 1, AdaptiveTree.node impl s code hlen hpf children =>
      letI : DecidableEq impl.ι := impl.decEqι
      letI : ∀ j, DecidableEq (TreeLeaf (children j)) :=
        fun j => treeLeafDecidableEq (children j)
      Equiv.decidableEq (treeLeafNodeEquiv impl s code hlen hpf children)

/-- Concatenated selector codeword along a leaf path `L`. -/
def TreeLeaf.selCode {N : WireNetworkSpec} {d : N.I → ℕ} :
    {depth : ℕ} → {T : AdaptiveTree N d depth} → TreeLeaf T → List Bool
  | _, _, TreeLeaf.leaf => []
  | _, _, @TreeLeaf.step _ _ _ _ _ code _ _ _ j sub =>
      code j ++ TreeLeaf.selCode sub

/-- Sum of payload widths along a leaf path `L`. -/
def TreeLeaf.payWidths {N : WireNetworkSpec} {d : N.I → ℕ} :
    {depth : ℕ} → {T : AdaptiveTree N d depth} → TreeLeaf T → N.E → ℕ
  | _, _, TreeLeaf.leaf => fun _ => 0
  | _, _, @TreeLeaf.step _ _ _ impl _ _ _ _ _ j sub =>
      fun e => impl.S j e + TreeLeaf.payWidths sub e

/-- Total charged widths (`selLen + payWidths`) along a leaf path `L`. -/
def TreeLeaf.totalWidths {N : WireNetworkSpec} {d : N.I → ℕ}
    {depth : ℕ} {T : AdaptiveTree N d depth} (L : TreeLeaf T) (e : N.E) : ℕ :=
  (TreeLeaf.selCode L).length + TreeLeaf.payWidths L e

/-- Prefix-free unique decodability of `TreeLeaf.selCode`. -/
theorem TreeLeaf.selCode_unique_prefix {N : WireNetworkSpec} {d : N.I → ℕ} :
    ∀ {depth : ℕ} (T : AdaptiveTree N d depth)
      (L₁ L₂ : TreeLeaf T) (r₁ r₂ : List Bool),
      TreeLeaf.selCode L₁ ++ r₁ = TreeLeaf.selCode L₂ ++ r₂ →
      L₁ = L₂ ∧ r₁ = r₂
  | 0, AdaptiveTree.leaf, TreeLeaf.leaf, TreeLeaf.leaf, r₁, r₂, h =>
      ⟨rfl, by simpa [TreeLeaf.selCode] using h⟩
  | _ + 1, AdaptiveTree.node _ _ code _ hpf children,
      TreeLeaf.step j₁ s₁, TreeLeaf.step j₂ s₂, r₁, r₂, h => by
      simp only [TreeLeaf.selCode, List.append_assoc] at h
      have hpre : code j₁ <+: code j₂ ∨ code j₂ <+: code j₁ := by
        rw [List.append_eq_append_iff] at h
        rcases h with ⟨a, ha, _⟩ | ⟨a, ha, _⟩
        · exact Or.inl ⟨a, ha.symm⟩
        · exact Or.inr ⟨a, ha.symm⟩
      have hj : j₁ = j₂ := by
        by_contra hne
        rcases hpre with hp | hp
        · exact hpf j₁ j₂ hne hp
        · exact hpf j₂ j₁ (Ne.symm hne) hp
      subst hj
      have h' := List.append_cancel_left h
      obtain ⟨hs, hr⟩ := TreeLeaf.selCode_unique_prefix (children j₁) s₁ s₂ r₁ r₂ h'
      subst hs
      exact ⟨rfl, hr⟩

/-- Product of step-by-step local factors along leaf path `L` of an `AdaptiveTree`. -/
def TreeLeaf.evalPay {N : WireNetworkSpec} {d : N.I → ℕ} :
    {depth : ℕ} → {T : AdaptiveTree N d depth} →
    (L : TreeLeaf T) → N.V → DemAssign N (fun i => depth * d i) →
    SupAssign N (TreeLeaf.payWidths L) → ZMod 2
  | _, _, TreeLeaf.leaf => fun _ _ _ => 1
  | depth + 1, _, @TreeLeaf.step _ _ _ impl _ _ _ _ _ j sub => fun v₀ de se =>
      impl.F j v₀
        (fun i => (splitFinAdd (de.1 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2,
         fun i => (splitFinAdd (de.2 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2)
        (fun e => ((splitFinAdd (se e).1).1, (splitFinAdd (se e).2).1)) *
      TreeLeaf.evalPay sub v₀
        (fun i => (splitFinAdd (de.1 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1,
         fun i => (splitFinAdd (de.2 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1)
        (fun e => ((splitFinAdd (se e).1).2, (splitFinAdd (se e).2).2))

lemma TreeLeaf.payWidths_step {N : WireNetworkSpec} {d : N.I → ℕ} {depth : ℕ}
    {impl : WireImpl N d} {s : impl.ι → ℕ} {code : impl.ι → List Bool}
    {hlen : ∀ j, (code j).length = s j}
    {hpf : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)}
    {children : impl.ι → AdaptiveTree N d depth}
    (j : impl.ι) (sub : TreeLeaf (children j)) (e : N.E) :
    TreeLeaf.payWidths
        (@TreeLeaf.step N d depth impl s code hlen hpf children j sub) e =
      impl.S j e + TreeLeaf.payWidths sub e := rfl

lemma TreeLeaf.evalPay_step {N : WireNetworkSpec} {d : N.I → ℕ} {depth : ℕ}
    {impl : WireImpl N d} {s : impl.ι → ℕ} {code : impl.ι → List Bool}
    {hlen : ∀ j, (code j).length = s j}
    {hpf : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)}
    {children : impl.ι → AdaptiveTree N d depth}
    (j : impl.ι) (sub : TreeLeaf (children j))
    (v₀ : N.V) (de : DemAssign N (fun i => (depth + 1) * d i))
    (se : SupAssign N (fun e => impl.S j e + TreeLeaf.payWidths sub e)) :
    TreeLeaf.evalPay
        (@TreeLeaf.step N d depth impl s code hlen hpf children j sub) v₀ de se =
      impl.F j v₀
        (fun i => (splitFinAdd (de.1 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2,
         fun i => (splitFinAdd (de.2 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2)
        (fun e => ((splitFinAdd (se e).1).1, (splitFinAdd (se e).2).1)) *
      TreeLeaf.evalPay sub v₀
        (fun i => (splitFinAdd (de.1 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1,
         fun i => (splitFinAdd (de.2 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1)
        (fun e => ((splitFinAdd (se e).1).2, (splitFinAdd (se e).2).2)) := rfl

lemma TreeLeaf.evalPay_localDem {N : WireNetworkSpec} {d : N.I → ℕ} :
    ∀ {depth : ℕ} {T : AdaptiveTree N d depth} (L : TreeLeaf T)
      (v₀ : N.V) (u₁ w₁ u₂ w₂ : (i : N.I) → Fin (depth * d i) → ZMod 2)
      (s : SupAssign N (TreeLeaf.payWidths L)),
      (∀ i, N.demSrc i = v₀ → u₁ i = u₂ i) →
      (∀ i, N.demDst i = v₀ → w₁ i = w₂ i) →
      TreeLeaf.evalPay L v₀ (u₁, w₁) s = TreeLeaf.evalPay L v₀ (u₂, w₂) s
  | _, _, TreeLeaf.leaf, _, _, _, _, _, _, _, _ => rfl
  | depth + 1, _, @TreeLeaf.step _ _ _ impl _ _ _ _ _ j sub,
      v₀, u₁, w₁, u₂, w₂, s, hu, hw => by
      let s' : SupAssign N (fun e => impl.S j e + TreeLeaf.payWidths sub e) :=
        fun e => ((s e).1 ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm,
          (s e).2 ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm)
      have hs : s = s' := rfl
      rw [hs, TreeLeaf.evalPay_step, TreeLeaf.evalPay_step]
      have h1 : impl.F j v₀
          (fun i => (splitFinAdd (u₁ i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2,
           fun i => (splitFinAdd (w₁ i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2)
          (fun e => ((splitFinAdd (s' e).1).1, (splitFinAdd (s' e).2).1)) =
          impl.F j v₀
          (fun i => (splitFinAdd (u₂ i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2,
           fun i => (splitFinAdd (w₂ i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2)
          (fun e => ((splitFinAdd (s' e).1).1, (splitFinAdd (s' e).2).1)) := by
        apply impl.localDem
        · intro i hi; simp [splitFinAdd, hu i hi]
        · intro i hi; simp [splitFinAdd, hw i hi]
      have h2 : TreeLeaf.evalPay sub v₀
          (fun i => (splitFinAdd (u₁ i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1,
           fun i => (splitFinAdd (w₁ i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1)
          (fun e => ((splitFinAdd (s' e).1).2, (splitFinAdd (s' e).2).2)) =
          TreeLeaf.evalPay sub v₀
          (fun i => (splitFinAdd (u₂ i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1,
           fun i => (splitFinAdd (w₂ i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1)
          (fun e => ((splitFinAdd (s' e).1).2, (splitFinAdd (s' e).2).2)) := by
        apply TreeLeaf.evalPay_localDem
        · intro i hi; simp [splitFinAdd, hu i hi]
        · intro i hi; simp [splitFinAdd, hw i hi]
      rw [h1, h2]

lemma TreeLeaf.evalPay_localSup {N : WireNetworkSpec} {d : N.I → ℕ} :
    ∀ {depth : ℕ} {T : AdaptiveTree N d depth} (L : TreeLeaf T)
      (v₀ : N.V) (de : DemAssign N (fun i => depth * d i))
      (s₁ s₂ : SupAssign N (TreeLeaf.payWidths L)),
      (∀ e, N.supSrc e = v₀ → (s₁ e).1 = (s₂ e).1) →
      (∀ e, N.supDst e = v₀ → (s₁ e).2 = (s₂ e).2) →
      TreeLeaf.evalPay L v₀ de s₁ = TreeLeaf.evalPay L v₀ de s₂
  | _, _, TreeLeaf.leaf, _, _, _, _, _, _ => rfl
  | depth + 1, _, @TreeLeaf.step _ _ _ impl _ _ _ _ _ j sub,
      v₀, de, s₁, s₂, hs, hd => by
      let s₁' : SupAssign N (fun e => impl.S j e + TreeLeaf.payWidths sub e) :=
        fun e => ((s₁ e).1 ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm,
          (s₁ e).2 ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm)
      let s₂' : SupAssign N (fun e => impl.S j e + TreeLeaf.payWidths sub e) :=
        fun e => ((s₂ e).1 ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm,
          (s₂ e).2 ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm)
      have hs₁ : s₁ = s₁' := rfl
      have hs₂ : s₂ = s₂' := rfl
      rw [hs₁, hs₂, TreeLeaf.evalPay_step, TreeLeaf.evalPay_step]
      have h1 : impl.F j v₀
          (fun i => (splitFinAdd (de.1 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2,
           fun i => (splitFinAdd (de.2 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2)
          (fun e => ((splitFinAdd (s₁' e).1).1, (splitFinAdd (s₁' e).2).1)) =
          impl.F j v₀
          (fun i => (splitFinAdd (de.1 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2,
           fun i => (splitFinAdd (de.2 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2)
          (fun e => ((splitFinAdd (s₂' e).1).1, (splitFinAdd (s₂' e).2).1)) := by
        apply impl.localSup
        · intro e he; simp [s₁', s₂', splitFinAdd, hs e he]
        · intro e he; simp [s₁', s₂', splitFinAdd, hd e he]
      have h2 : TreeLeaf.evalPay sub v₀
          (fun i => (splitFinAdd (de.1 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1,
           fun i => (splitFinAdd (de.2 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1)
          (fun e => ((splitFinAdd (s₁' e).1).2, (splitFinAdd (s₁' e).2).2)) =
          TreeLeaf.evalPay sub v₀
          (fun i => (splitFinAdd (de.1 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1,
           fun i => (splitFinAdd (de.2 i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1)
          (fun e => ((splitFinAdd (s₂' e).1).2, (splitFinAdd (s₂' e).2).2)) := by
        apply TreeLeaf.evalPay_localSup
        · intro e he; simp [s₁', s₂', splitFinAdd, hs e he]
        · intro e he; simp [s₁', s₂', splitFinAdd, hd e he]
      rw [h1, h2]

private lemma TreeLeaf.payWidths_leaf_eq {N : WireNetworkSpec} {d : N.I → ℕ}
    (e : N.E) : TreeLeaf.payWidths (@TreeLeaf.leaf N d) e = 0 := rfl

/-- Sum over all leaves and payload strings of an `AdaptiveTree` equals `demEqProd`. -/
theorem AdaptiveTree.exact {N : WireNetworkSpec} {d : N.I → ℕ} :
    ∀ {depth : ℕ} (T : AdaptiveTree N d depth)
      (u w : (i : N.I) → Fin (depth * d i) → ZMod 2),
      demEqProd N (fun i => depth * d i) u w =
        ∑ L : TreeLeaf T, ∑ pay : ((e : N.E) → Fin (TreeLeaf.payWidths L e) → ZMod 2),
          ∏ v₀ : N.V, TreeLeaf.evalPay L v₀ (u, w) (sharedSup pay)
  | 0, AdaptiveTree.leaf, u, w => by
      have hu : u = w := by funext i k; exact Fin.elim0 (k.cast (zero_mul _))
      have hsing : (∑ L : TreeLeaf (AdaptiveTree.leaf (N := N) (d := d)),
          ∑ pay : ((e : N.E) → Fin (TreeLeaf.payWidths L e) → ZMod 2),
            ∏ v₀ : N.V, TreeLeaf.evalPay L v₀ (u, w) (sharedSup pay)) = 1 := by
        rw [Fintype.sum_equiv treeLeafLeafEquiv _ (fun _ => 1) (fun L => by
          cases L
          let e0 : ((e : N.E) →
              Fin (TreeLeaf.payWidths (@TreeLeaf.leaf N d) e) → ZMod 2) ≃ PUnit.{1} :=
            { toFun := fun _ => PUnit.unit
              invFun := fun _ e k => Fin.elim0 (Fin.cast (TreeLeaf.payWidths_leaf_eq e) k)
              left_inv := fun _ => funext fun e => funext fun k =>
                Fin.elim0 (Fin.cast (TreeLeaf.payWidths_leaf_eq e) k)
              right_inv := fun ⟨⟩ => rfl }
          rw [Fintype.sum_equiv e0 _ (fun _ => 1) (fun _ => by
            simp [TreeLeaf.evalPay])]
          exact Fintype.sum_unique (fun _ : PUnit.{1} => (1 : ZMod 2)))]
        exact Fintype.sum_unique (fun _ : PUnit.{2} => (1 : ZMod 2))
      rw [hsing]
      simp [demEqProd, hu]
  | depth + 1, AdaptiveTree.node impl s code hlen hpf children, u, w => by
      let u1 : (i : N.I) → Fin (depth * d i) → ZMod 2 :=
        fun i => (splitFinAdd (u i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1
      let u2 : (i : N.I) → Fin (d i) → ZMod 2 :=
        fun i => (splitFinAdd (u i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2
      let w1 : (i : N.I) → Fin (depth * d i) → ZMod 2 :=
        fun i => (splitFinAdd (w i ∘ Fin.cast (stepDemCast depth (d i)).symm)).1
      let w2 : (i : N.I) → Fin (d i) → ZMod 2 :=
        fun i => (splitFinAdd (w i ∘ Fin.cast (stepDemCast depth (d i)).symm)).2
      have hdem : demEqProd N (fun i => (depth + 1) * d i) u w =
          demEqProd N (fun i => depth * d i) u1 w1 * demEqProd N d u2 w2 := by
        unfold demEqProd
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hiff : u i = w i ↔ u1 i = w1 i ∧ u2 i = w2 i := by
          constructor
          · intro h; simp [u1, u2, w1, w2, h]
          · rintro ⟨h1, h2⟩
            funext k
            let k' : Fin (depth * d i + d i) := Fin.cast (stepDemCast depth (d i)) k
            have hcast : u i ∘ Fin.cast (stepDemCast depth (d i)).symm =
                w i ∘ Fin.cast (stepDemCast depth (d i)).symm := by
              rw [← joinFinAdd_split (u i ∘ Fin.cast (stepDemCast depth (d i)).symm),
                ← joinFinAdd_split (w i ∘ Fin.cast (stepDemCast depth (d i)).symm)]
              change joinFinAdd (u1 i) (u2 i) = joinFinAdd (w1 i) (w2 i)
              rw [h1, h2]
            have := congr_fun hcast k'
            simpa [k'] using this
        by_cases h : u i = w i
        · simp [h, (hiff.mp h).1, (hiff.mp h).2]
        · have h' : ¬ (u1 i = w1 i ∧ u2 i = w2 i) := fun hc => h (hiff.mpr hc)
          by_cases h1 : u1 i = w1 i
          · have h2 : u2 i ≠ w2 i := fun hc => h' ⟨h1, hc⟩
            simp [h, h1, h2]
          · simp [h, h1]
      rw [hdem, impl.exact u2 w2]
      let L0 (j : impl.ι) (sub : TreeLeaf (children j)) :
          TreeLeaf (AdaptiveTree.node impl s code hlen hpf children) := TreeLeaf.step j sub
      rw [Fintype.sum_equiv (treeLeafNodeEquiv impl s code hlen hpf children) _
        (fun p : Σ j : impl.ι, TreeLeaf (children j) =>
          ∑ pay : ((e : N.E) →
            Fin (TreeLeaf.payWidths (L0 p.1 p.2) e) → ZMod 2),
            ∏ v₀ : N.V, TreeLeaf.evalPay (L0 p.1 p.2) v₀ (u, w) (sharedSup pay))
        (fun L => by cases L; rfl)]
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [AdaptiveTree.exact (children j) u1 w1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun sub _ => ?_
      rw [Finset.mul_sum]
      let ePay : ((e : N.E) → Fin (TreeLeaf.payWidths (L0 j sub) e) → ZMod 2) ≃
          ((e : N.E) → Fin (impl.S j e) → ZMod 2) ×
          ((e : N.E) → Fin (TreeLeaf.payWidths sub e) → ZMod 2) :=
        { toFun := fun f =>
            (fun e => (splitFinAdd (f e ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm)).1,
             fun e => (splitFinAdd (f e ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm)).2)
          invFun := fun p e => joinFinAdd (p.1 e) (p.2 e) ∘
            Fin.cast (TreeLeaf.payWidths_step j sub e)
          left_inv := fun f => funext fun e => funext fun k => by
            have := congr_fun (joinFinAdd_split
              (f e ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm))
              (Fin.cast (TreeLeaf.payWidths_step j sub e) k)
            simpa using this
          right_inv := fun p => Prod.ext
            (funext fun e => congrArg Prod.fst (splitFinAdd_join (p.1 e) (p.2 e)))
            (funext fun e => congrArg Prod.snd (splitFinAdd_join (p.1 e) (p.2 e))) }
      have hsub_eq : (∑ pay : ((e : N.E) →
            Fin (TreeLeaf.payWidths (L0 j sub) e) → ZMod 2),
            ∏ v₀ : N.V, TreeLeaf.evalPay (L0 j sub) v₀ (u, w) (sharedSup pay)) =
          ∑ p : ((e : N.E) → Fin (impl.S j e) → ZMod 2) ×
              ((e : N.E) → Fin (TreeLeaf.payWidths sub e) → ZMod 2),
            (∏ v₀ : N.V, impl.F j v₀ (u2, w2) (sharedSup p.1)) *
              (∏ v₀ : N.V, TreeLeaf.evalPay sub v₀ (u1, w1) (sharedSup p.2)) := by
        refine Fintype.sum_equiv ePay _ _ fun se => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v₀ _ => ?_
        let se' : SupAssign N (fun e => impl.S j e + TreeLeaf.payWidths sub e) :=
          fun e => ((sharedSup se e).1 ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm,
            (sharedSup se e).2 ∘ Fin.cast (TreeLeaf.payWidths_step j sub e).symm)
        have hse : sharedSup se = se' := rfl
        rw [hse, TreeLeaf.evalPay_step]
        rfl
      rw [hsub_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₂ _ => mul_comm _ _

/-- Accumulated supply vector at step `k` along a leaf path `L` starting from `v`. -/
def TreeLeaf.pathVec {N : WireNetworkSpec} {d : N.I → ℕ} :
    {depth : ℕ} → {T : AdaptiveTree N d depth} →
    TreeLeaf T → (N.E → ℕ) → ℕ → N.E → ℕ
  | _, _, TreeLeaf.leaf, v, _ => v
  | _, _, @TreeLeaf.step _ _ _ _ _ _ _ _ _ _ _, v, 0 => v
  | _, _, @TreeLeaf.step _ _ _ impl s _ _ _ _ j sub, v, k + 1 =>
      TreeLeaf.pathVec sub (fun e => v e + (impl.S j e + s j)) k

@[simp] lemma TreeLeaf.pathVec_zero {N : WireNetworkSpec} {d : N.I → ℕ} :
    ∀ {depth : ℕ} {T : AdaptiveTree N d depth} (L : TreeLeaf T) (v : N.E → ℕ) (e : N.E),
      TreeLeaf.pathVec L v 0 e = v e
  | _, _, TreeLeaf.leaf, _, _ => rfl
  | _, _, TreeLeaf.step _ _, _, _ => rfl

lemma TreeLeaf.pathVec_end {N : WireNetworkSpec} {d : N.I → ℕ} :
    ∀ {depth : ℕ} {T : AdaptiveTree N d depth} (L : TreeLeaf T) (v : N.E → ℕ) (e : N.E),
      TreeLeaf.pathVec L v depth e = v e + TreeLeaf.totalWidths L e
  | 0, AdaptiveTree.leaf, TreeLeaf.leaf, v, e => by
      simp [TreeLeaf.pathVec, TreeLeaf.totalWidths, TreeLeaf.selCode, TreeLeaf.payWidths]
  | depth + 1, AdaptiveTree.node impl s code hlen _ _, TreeLeaf.step j sub, v, e => by
      have ih := TreeLeaf.pathVec_end sub (fun e' => v e' + (impl.S j e' + s j)) e
      simp only [TreeLeaf.pathVec, TreeLeaf.totalWidths, TreeLeaf.selCode,
        TreeLeaf.payWidths, List.length_append, hlen j] at ih ⊢
      omega

/-- Local-branch step bound predicate for an `AdaptiveTree` starting from `v`. -/
def AdaptiveTree.ObeysStepBound {N : WireNetworkSpec} {d : N.I → ℕ}
    (M R₁ B₀ : ℝ) : {depth : ℕ} → (N.E → ℕ) → AdaptiveTree N d depth → Prop
  | 0, _, AdaptiveTree.leaf => True
  | _ + 1, v, AdaptiveTree.node impl s _ _ _ children =>
      (∀ j : impl.ι,
        let c : N.E → ℝ := fun e => (impl.S j e + s j : ℕ)
        Compression.weightedNorm N.q c ≤ M * B₀ ∧
          ∑ e : N.E, (v e : ℝ) * c e / N.q e ≤
            M * R₁ * Compression.weightedNorm N.q (fun e => (v e : ℝ))) ∧
      (∀ j : impl.ι, AdaptiveTree.ObeysStepBound M R₁ B₀
        (fun e => v e + (impl.S j e + s j)) (children j))

/-- Any `AdaptiveTree` obeying the step bounds from `v = 0` satisfies the `Compression` norm
bound `‖totalWidths L‖ ≤ M (depth * R₁ + B₀ √depth)` at every leaf. -/
theorem AdaptiveTree.norm_bound {N : WireNetworkSpec} {d : N.I → ℕ}
    {M R₁ B₀ : ℝ} (hM : 0 < M) (hR₁ : 0 ≤ R₁) (hB₀ : 0 ≤ B₀)
    {depth : ℕ} (T : AdaptiveTree N d depth)
    (hT : AdaptiveTree.ObeysStepBound M R₁ B₀ (fun _ => 0) T) (L : TreeLeaf T) :
    Compression.weightedNorm N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
      M * ((depth : ℝ) * R₁ + B₀ * Real.sqrt depth) := by
  let extendVec : ℕ → N.E → ℝ := fun k e =>
    if k ≤ depth then (TreeLeaf.pathVec L (fun _ => 0) k e : ℝ)
    else (TreeLeaf.pathVec L (fun _ => 0) depth e : ℝ)
  have helper : ∀ {dp : ℕ} (T' : AdaptiveTree N d dp) (L' : TreeLeaf T') (v : N.E → ℕ)
      (m : ℕ), m < dp → AdaptiveTree.ObeysStepBound M R₁ B₀ v T' →
      let c : N.E → ℝ := fun e =>
        (TreeLeaf.pathVec L' v (m + 1) e : ℝ) - (TreeLeaf.pathVec L' v m e : ℝ)
      Compression.weightedNorm N.q c ≤ M * B₀ ∧
        ∑ e : N.E, (TreeLeaf.pathVec L' v m e : ℝ) * c e / N.q e ≤
          M * R₁ * Compression.weightedNorm N.q (fun e => (TreeLeaf.pathVec L' v m e : ℝ)) := by
    intro dp
    induction dp with
    | zero => intro _ _ _ m hm; omega
    | succ dp ih =>
      intro T' L' v m hm hbd
      cases T' with
      | node impl s code hlen hpf children =>
        cases L' with
        | step j sub =>
          rcases hbd with ⟨hhere, hchild⟩
          cases m with
          | zero =>
            let L0 : TreeLeaf (AdaptiveTree.node impl s code hlen hpf children) :=
              TreeLeaf.step j sub
            have hceq : (fun e => (TreeLeaf.pathVec L0 v 1 e : ℝ) -
                (TreeLeaf.pathVec L0 v 0 e : ℝ)) =
                fun e => ((impl.S j e + s j : ℕ) : ℝ) := by
              funext e
              simp only [L0, TreeLeaf.pathVec, TreeLeaf.pathVec_zero]
              push_cast
              ring
            simpa [hceq, L0, TreeLeaf.pathVec] using hhere j
          | succ m' =>
            exact ih (children j) sub (fun e => v e + (impl.S j e + s j)) m' (by omega) (hchild j)
  have hstep : ∀ k : ℕ,
      let c : N.E → ℝ := fun e => extendVec (k + 1) e - extendVec k e
      Compression.weightedNorm N.q c ≤ M * B₀ ∧
        ∑ e : N.E, extendVec k e * c e / N.q e ≤
          M * R₁ * Compression.weightedNorm N.q (extendVec k) := by
    intro k
    by_cases hk : k < depth
    · simpa [extendVec, hk, show k ≤ depth from hk.le] using helper T L (fun _ => 0) k hk hT
    · have hk1 : ¬ (k + 1 ≤ depth) := by omega
      have hcz : (fun e => extendVec (k + 1) e - extendVec k e) = 0 := by
        funext e
        by_cases hkd : k ≤ depth
        · have heq : k = depth := by omega
          subst heq
          simp [extendVec]
        · simp [extendVec, hkd, hk1]
      rw [hcz]
      have hzero : Compression.weightedNorm N.q (0 : N.E → ℝ) = 0 := by
        simp [Compression.weightedNorm, Compression.weightedNormSq]
      refine ⟨by rw [hzero]; positivity, ?_⟩
      have hnn : 0 ≤ Compression.weightedNorm N.q (extendVec k) := Real.sqrt_nonneg _
      simp only [Pi.zero_apply, mul_zero, zero_div, Finset.sum_const_zero]
      positivity
  have hv0 : extendVec 0 = 0 := by
    funext e
    simp [extendVec, TreeLeaf.pathVec_zero]
  have hbd :=
    (Compression.adaptive_concat_norm_bound N.q N.hq hM hR₁ hB₀ extendVec hv0 hstep).2 depth
  have hend : extendVec depth = fun e => (TreeLeaf.totalWidths L e : ℝ) := by
    funext e
    simp only [extendVec, le_refl, ↓reduceIte, TreeLeaf.pathVec_end, zero_add]
  rwa [hend] at hbd

/-- Triangle inequality for `Compression.weightedNorm`. -/
lemma weightedNorm_add_le {E : Type*} [Fintype E] (q : E → ℝ) (hq : ∀ e, 0 < q e)
    (u v : E → ℝ) :
    Compression.weightedNorm q (fun e => u e + v e) ≤
      Compression.weightedNorm q u + Compression.weightedNorm q v := by
  have hnu : 0 ≤ Compression.weightedNorm q u := Real.sqrt_nonneg _
  have hnv : 0 ≤ Compression.weightedNorm q v := Real.sqrt_nonneg _
  rw [Compression.weightedNorm, Real.sqrt_le_left (add_nonneg hnu hnv)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
    (fun e => u e / Real.sqrt (q e)) (fun e => v e / Real.sqrt (q e))
  have hsu : ∑ e : E, (u e / Real.sqrt (q e)) ^ 2 = Compression.weightedNormSq q u := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_pow, Real.sq_sqrt (hq e).le]
  have hsv : ∑ e : E, (v e / Real.sqrt (q e)) ^ 2 = Compression.weightedNormSq q v := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_pow, Real.sq_sqrt (hq e).le]
  have hsuv : ∑ e : E, u e / Real.sqrt (q e) * (v e / Real.sqrt (q e)) =
      ∑ e : E, u e * v e / q e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_mul_div_comm, ← Real.sqrt_mul (hq e).le, Real.sqrt_mul_self (hq e).le]
  rw [hsu, hsv, hsuv] at hcs
  have hprod_sq : (∑ e : E, u e * v e / q e) ^ 2 ≤
      (Compression.weightedNorm q u * Compression.weightedNorm q v) ^ 2 := by
    rw [mul_pow, Compression.weightedNorm, Compression.weightedNorm]
    simp only [Compression.weightedNormSq,
      Real.sq_sqrt (Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hq e).le)]
    exact hcs
  have hprod : ∑ e : E, u e * v e / q e ≤
      Compression.weightedNorm q u * Compression.weightedNorm q v :=
    le_of_sq_le_sq hprod_sq (mul_nonneg hnu hnv)
  have hexp : Compression.weightedNormSq q (fun e => u e + v e) =
      Compression.weightedNormSq q u + 2 * ∑ e : E, u e * v e / q e +
        Compression.weightedNormSq q v := by
    simp only [Compression.weightedNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  have hsq1 : Compression.weightedNorm q u ^ 2 = Compression.weightedNormSq q u :=
    Real.sq_sqrt (Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hq e).le)
  have hsq2 : Compression.weightedNorm q v ^ 2 = Compression.weightedNormSq q v :=
    Real.sq_sqrt (Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hq e).le)
  nlinarith

private lemma weightedNorm_sq {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ a : α, 0 < w a) (x : α → ℝ) :
    (Compression.weightedNorm w x) ^ 2 = Compression.weightedNormSq w x :=
  Real.sq_sqrt (Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hw a).le)

/-- Every vertex in a connected `WireNetworkSpec` has at least one incident supply edge. -/
lemma WireNetworkSpec.every_vertex_has_edge (N : WireNetworkSpec) (v : N.V) :
    ∃ e : N.E, N.supSrc e = v ∨ N.supDst e = v := by
  by_cases huniv : ({v} : Finset N.V) = Finset.univ
  · obtain ⟨e⟩ := N.nonemptyE
    refine ⟨e, Or.inl ?_⟩
    have hv : N.supSrc e ∈ ({v} : Finset N.V) := huniv ▸ Finset.mem_univ _
    exact Finset.mem_singleton.mp hv
  · obtain ⟨e, he⟩ := N.connected {v} (Finset.singleton_nonempty v) huniv
    rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨e, Or.inl (Finset.mem_singleton.mp h1)⟩
    · exact ⟨e, Or.inr (Finset.mem_singleton.mp h1)⟩

/-- If an edge quantity agrees across all edges incident to every vertex, it is constant. -/
lemma WireNetworkSpec.connected_const_of_adj_eq {N : WireNetworkSpec} {α : Type*}
    (f : N.E → α)
    (hadj : ∀ v : N.V, ∀ e₁ e₂ : N.E,
      (N.supSrc e₁ = v ∨ N.supDst e₁ = v) →
      (N.supSrc e₂ = v ∨ N.supDst e₂ = v) → f e₁ = f e₂) :
    ∃ c : α, ∀ e : N.E, f e = c := by
  classical
  obtain ⟨e₀⟩ := N.nonemptyE
  refine ⟨f e₀, fun e => ?_⟩
  let S : Finset N.V := Finset.univ.filter fun v =>
    ∃ e' : N.E, (N.supSrc e' = v ∨ N.supDst e' = v) ∧ f e' = f e₀
  have hS_ne : S.Nonempty := ⟨N.supSrc e₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, e₀, Or.inl rfl, rfl⟩⟩
  have hS_univ : S = Finset.univ := by
    by_contra hne
    obtain ⟨eb, heb⟩ := N.connected S hS_ne hne
    rcases heb with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · obtain ⟨e', he', hf'⟩ := (Finset.mem_filter.mp hu).2
      have hfe : f eb = f e₀ := (hadj (N.supSrc eb) eb e' (Or.inl rfl) he').trans hf'
      exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eb, Or.inr rfl, hfe⟩)
    · obtain ⟨e', he', hf'⟩ := (Finset.mem_filter.mp hu).2
      have hfe : f eb = f e₀ := (hadj (N.supDst eb) eb e' (Or.inr rfl) he').trans hf'
      exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eb, Or.inl rfl, hfe⟩)
  have hsrc : N.supSrc e ∈ S := hS_univ ▸ Finset.mem_univ _
  obtain ⟨e', he', hf'⟩ := (Finset.mem_filter.mp hsrc).2
  exact (hadj (N.supSrc e) e e' (Or.inl rfl) he').trans hf'

/-- Exact `F_2` outer-tuple realization obeying `(16)` (`compression.md` §1). -/
structure OuterWireRealization (N : WireNetworkSpec) (a : N.I → ℕ) (H' C₀ : ℝ) where
  B_bnd : ℕ
  admitted : Finset (ℕ × (N.E → ℕ))
  bnd_bound : ∀ ι ∈ admitted, ι.1 ≤ B_bnd ∧ ∀ e : N.E, ι.2 e ≤ B_bnd
  energy_bound : ∀ ι ∈ admitted,
    Compression.weightedNormSq N.q (fun e => (ι.1 + ι.2 e : ℝ)) ≤
      H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + C₀
  K : (ι : ℕ × (N.E → ℕ)) → N.V → DemAssign N a → SupAssign N (fun e => ι.1 + ι.2 e) → ZMod 2
  localDem : ∀ ι v u₁ w₁ u₂ w₂ s,
    (∀ i, N.demSrc i = v → u₁ i = u₂ i) →
    (∀ i, N.demDst i = v → w₁ i = w₂ i) →
    K ι v (u₁, w₁) s = K ι v (u₂, w₂) s
  localSup : ∀ ι v de s₁ s₂,
    (∀ e, N.supSrc e = v → (s₁ e).1 = (s₂ e).1) →
    (∀ e, N.supDst e = v → (s₁ e).2 = (s₂ e).2) →
    K ι v de s₁ = K ι v de s₂
  exact : ∀ u w : (i : N.I) → Fin (a i) → ZMod 2,
    demEqProd N a u w =
      ∑ ι ∈ admitted, ∑ s : ((e : N.E) → Fin (ι.1 + ι.2 e) → ZMod 2),
        ∏ v : N.V, K ι v (u, w) (sharedSup s)

/-- First `sLen` bits of an incident supply edge at vertex `v`. -/
noncomputable def selEndAt {N : WireNetworkSpec} {sLen : ℕ} {pay : N.E → ℕ}
    (v : N.V) (se : SupAssign N (fun e => sLen + pay e)) (e : N.E) : Fin sLen → ZMod 2 :=
  if N.supSrc e = v then (splitFinAdd (se e).1).1 else (splitFinAdd (se e).2).1

lemma selEndAt_shared {N : WireNetworkSpec} {sLen : ℕ} {pay : N.E → ℕ}
    (v : N.V) (s : (e : N.E) → Fin (sLen + pay e) → ZMod 2) (e : N.E) :
    selEndAt v (sharedSup s) e = (splitFinAdd (s e)).1 := by
  unfold selEndAt sharedSup
  split_ifs <;> rfl

/-- Convert an `AdaptiveTree` whose leaves satisfy `(16)` into an `OuterWireRealization`. -/
noncomputable def adaptiveTree_to_outerRealization {N : WireNetworkSpec} {d : N.I → ℕ}
    {depth : ℕ} (T : AdaptiveTree N d depth)
    {a : N.I → ℕ} (hle : ∀ i, a i ≤ depth * d i)
    {H' C₀ : ℝ}
    (hbd : ∀ L : TreeLeaf T,
      Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
        H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + C₀) :
    OuterWireRealization N a H' C₀ := by
  classical
  let leafTuples : Finset (ℕ × (N.E → ℕ)) :=
    Finset.univ.image fun L : TreeLeaf T =>
      ((TreeLeaf.selCode L).length, TreeLeaf.payWidths L)
  let B_bnd : ℕ := leafTuples.sup fun ι => max ι.1 (Finset.univ.sup ι.2)
  let pad : ((i : N.I) → Fin (a i) → ZMod 2) →
      ((i : N.I) → Fin (depth * d i) → ZMod 2) :=
    fun u i k => if hk : k.val < a i then u i ⟨k.val, hk⟩ else 0
  let castPay : {pay₁ pay₂ : N.E → ℕ} → (pay₁ = pay₂) →
      SupAssign N pay₁ → SupAssign N pay₂ :=
    fun h s e =>
      ((s e).1 ∘ Fin.cast (congrFun h e).symm,
       (s e).2 ∘ Fin.cast (congrFun h e).symm)
  let K : (ι : ℕ × (N.E → ℕ)) → N.V → DemAssign N a →
      SupAssign N (fun e => ι.1 + ι.2 e) → ZMod 2 :=
    fun ι v de se =>
      let e_v := (N.every_vertex_has_edge v).choose
      let sel_v := selEndAt v se e_v
      if hAgree :
          (∀ e : N.E, N.supSrc e = v → (splitFinAdd (se e).1).1 = sel_v) ∧
          (∀ e : N.E, N.supDst e = v → (splitFinAdd (se e).2).1 = sel_v) then
        if hLeaf : ∃ L : TreeLeaf T,
            TreeLeaf.selCode L = List.ofFn (fun k => decide (sel_v k = 1)) ∧
            TreeLeaf.payWidths L = ι.2 then
          let L := hLeaf.choose
          let payS : SupAssign N (TreeLeaf.payWidths L) :=
            castPay hLeaf.choose_spec.2.symm
              (fun e => ((splitFinAdd (se e).1).2, (splitFinAdd (se e).2).2))
          TreeLeaf.evalPay L v (pad de.1, pad de.2) payS
        else 0
      else 0
  refine
    { B_bnd := B_bnd
      admitted := leafTuples
      bnd_bound := fun ι hι => by
        have hle1 : max ι.1 (Finset.univ.sup ι.2) ≤ B_bnd :=
          Finset.le_sup (f := fun ι : ℕ × (N.E → ℕ) => max ι.1 (Finset.univ.sup ι.2)) hι
        refine ⟨le_trans (le_max_left _ _) hle1, fun e => ?_⟩
        exact le_trans (Finset.le_sup (f := ι.2) (Finset.mem_univ e))
          (le_trans (le_max_right _ _) hle1)
      energy_bound := fun ι hι => by
        obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hι
        simpa [TreeLeaf.totalWidths] using hbd L
      K := K
      localDem := fun ι v u₁ w₁ u₂ w₂ s hu hw => by
        dsimp only [K]
        split_ifs with hAgree hLeaf
        · apply TreeLeaf.evalPay_localDem
          · intro i hi; funext k; simp only [pad, hu i hi]
          · intro i hi; funext k; simp only [pad, hw i hi]
        · rfl
        · rfl
      localSup := fun ι v de s₁ s₂ hs hd => by
        dsimp only [K]
        have he_v : selEndAt v s₁ (N.every_vertex_has_edge v).choose =
            selEndAt v s₂ (N.every_vertex_has_edge v).choose := by
          unfold selEndAt
          rcases (N.every_vertex_has_edge v).choose_spec with hsrc | hdst
          · simp [hsrc, hs _ hsrc]
          · by_cases hsrc : N.supSrc (N.every_vertex_has_edge v).choose = v
            · simp [hsrc, hs _ hsrc]
            · simp [hsrc, hd _ hdst]
        have hAgr_iff :
            ((∀ e, N.supSrc e = v → (splitFinAdd (s₁ e).1).1 =
                selEndAt v s₁ (N.every_vertex_has_edge v).choose) ∧
              (∀ e, N.supDst e = v → (splitFinAdd (s₁ e).2).1 =
                selEndAt v s₁ (N.every_vertex_has_edge v).choose)) ↔
            ((∀ e, N.supSrc e = v → (splitFinAdd (s₂ e).1).1 =
                selEndAt v s₂ (N.every_vertex_has_edge v).choose) ∧
              (∀ e, N.supDst e = v → (splitFinAdd (s₂ e).2).1 =
                selEndAt v s₂ (N.every_vertex_has_edge v).choose)) := by
          rw [he_v]
          constructor <;> rintro ⟨ha, hb⟩ <;> refine ⟨fun e he => ?_, fun e he => ?_⟩
          · rw [← hs e he]; exact ha e he
          · rw [← hd e he]; exact hb e he
          · rw [hs e he]; exact ha e he
          · rw [hd e he]; exact hb e he
        by_cases h1 :
            (∀ e, N.supSrc e = v → (splitFinAdd (s₁ e).1).1 =
              selEndAt v s₁ (N.every_vertex_has_edge v).choose) ∧
            (∀ e, N.supDst e = v → (splitFinAdd (s₁ e).2).1 =
              selEndAt v s₁ (N.every_vertex_has_edge v).choose)
        · have h2 := hAgr_iff.mp h1
          rw [dif_pos h1, dif_pos h2]
          have hL_iff :
              (∃ L : TreeLeaf T,
                TreeLeaf.selCode L = List.ofFn (fun k =>
                  decide (selEndAt v s₁ (N.every_vertex_has_edge v).choose k = 1)) ∧
                TreeLeaf.payWidths L = ι.2) ↔
              (∃ L : TreeLeaf T,
                TreeLeaf.selCode L = List.ofFn (fun k =>
                  decide (selEndAt v s₂ (N.every_vertex_has_edge v).choose k = 1)) ∧
                TreeLeaf.payWidths L = ι.2) := by
            rw [he_v]
          by_cases hL1 : ∃ L : TreeLeaf T,
              TreeLeaf.selCode L = List.ofFn (fun k =>
                decide (selEndAt v s₁ (N.every_vertex_has_edge v).choose k = 1)) ∧
              TreeLeaf.payWidths L = ι.2
          · have hL2 := hL_iff.mp hL1
            rw [dif_pos hL1, dif_pos hL2]
            have hchoose : hL1.choose = hL2.choose := by
              have hc1 := hL1.choose_spec.1
              have hc2 := hL2.choose_spec.1
              have hfn : List.ofFn (fun k =>
                    decide (selEndAt v s₁ (N.every_vertex_has_edge v).choose k = 1)) =
                  List.ofFn (fun k =>
                    decide (selEndAt v s₂ (N.every_vertex_has_edge v).choose k = 1)) :=
                congrArg (fun f => List.ofFn (fun k => decide (f k = 1))) he_v
              have heq := hc1.trans (hfn.trans hc2.symm)
              have hlen_eq : TreeLeaf.selCode hL1.choose ++ [] =
                  TreeLeaf.selCode hL2.choose ++ [] := by simpa using heq
              exact (TreeLeaf.selCode_unique_prefix T hL1.choose hL2.choose [] [] hlen_eq).1
            revert hL1 hL2
            intro hL1 hL2 hchoose
            have heval_eq : ∀ {L₁ L₂ : TreeLeaf T} (hLL : L₁ = L₂)
                (p₁ : SupAssign N (TreeLeaf.payWidths L₁))
                (p₂ : SupAssign N (TreeLeaf.payWidths L₂)),
                (∀ e, N.supSrc e = v → (p₁ e).1 ∘ Fin.cast (by subst hLL; rfl) = (p₂ e).1) →
                (∀ e, N.supDst e = v → (p₁ e).2 ∘ Fin.cast (by subst hLL; rfl) = (p₂ e).2) →
                TreeLeaf.evalPay L₁ v (pad de.1, pad de.2) p₁ =
                  TreeLeaf.evalPay L₂ v (pad de.1, pad de.2) p₂ := by
              intro L₁ L₂ hLL p₁ p₂ hps hpd
              subst hLL
              apply TreeLeaf.evalPay_localSup
              · intro e he; simpa using hps e he
              · intro e he; simpa using hpd e he
            apply heval_eq hchoose
            · intro e he; funext k; simp [castPay, splitFinAdd, hs e he]
            · intro e he; funext k; simp [castPay, splitFinAdd, hd e he]
          · have hL2 : ¬ ∃ L : TreeLeaf T,
                TreeLeaf.selCode L = List.ofFn (fun k =>
                  decide (selEndAt v s₂ (N.every_vertex_has_edge v).choose k = 1)) ∧
                TreeLeaf.payWidths L = ι.2 := fun hc => hL1 (hL_iff.mpr hc)
            rw [dif_neg hL1, dif_neg hL2]
        · have h2 : ¬ ((∀ e, N.supSrc e = v → (splitFinAdd (s₂ e).1).1 =
              selEndAt v s₂ (N.every_vertex_has_edge v).choose) ∧
            (∀ e, N.supDst e = v → (splitFinAdd (s₂ e).2).1 =
              selEndAt v s₂ (N.every_vertex_has_edge v).choose)) :=
            fun hc => h1 (hAgr_iff.mpr hc)
          rw [dif_neg h1, dif_neg h2]
      exact := fun u w => by
        have hdem : demEqProd N a u w = demEqProd N (fun i => depth * d i) (pad u) (pad w) := by
          unfold demEqProd
          refine Finset.prod_congr rfl fun i _ => ?_
          have hiff : u i = w i ↔ pad u i = pad w i := by
            constructor
            · intro h; funext k; simp only [pad, h]
            · intro h; funext k
              have hk : k.val < depth * d i := Nat.lt_of_lt_of_le k.isLt (hle i)
              have h1 := congr_fun h ⟨k.val, hk⟩
              simpa [pad, k.isLt] using h1
          by_cases h : u i = w i
          · simp [h, hiff.mp h]
          · have h' : pad u i ≠ pad w i := fun hc => h (hiff.mpr hc)
            simp [h, h']
        rw [hdem, AdaptiveTree.exact T (pad u) (pad w)]
        let decodePair : (ι : ℕ × (N.E → ℕ)) →
            ((e : N.E) → Fin (ι.1 + ι.2 e) → ZMod 2) → Option (TreeLeaf T) :=
          fun ι s =>
            if hconst : ∃ sel₀ : Fin ι.1 → ZMod 2,
                ∀ e : N.E, (splitFinAdd (s e)).1 = sel₀ then
              let sel₀ := hconst.choose
              if hL : ∃ L : TreeLeaf T,
                  TreeLeaf.selCode L = List.ofFn (fun k => decide (sel₀ k = 1)) ∧
                  TreeLeaf.payWidths L = ι.2 then
                some hL.choose
              else none
            else none
        have hprod_eq : ∀ (ι : ℕ × (N.E → ℕ))
            (s : (e : N.E) → Fin (ι.1 + ι.2 e) → ZMod 2),
            (∏ v : N.V, K ι v (u, w) (sharedSup s)) =
              match decodePair ι s with
              | none => 0
              | some L =>
                if hpay : TreeLeaf.payWidths L = ι.2 then
                  ∏ v : N.V, TreeLeaf.evalPay L v (pad u, pad w)
                    (sharedSup (fun e => (splitFinAdd (s e)).2 ∘ Fin.cast (congrFun hpay e)))
                else 0 := by
          intro ι s
          by_cases hAgrAll : ∀ v : N.V,
              (∀ e : N.E, N.supSrc e = v → (splitFinAdd (s e)).1 =
                (splitFinAdd (s (N.every_vertex_has_edge v).choose)).1) ∧
              (∀ e : N.E, N.supDst e = v → (splitFinAdd (s e)).1 =
                (splitFinAdd (s (N.every_vertex_has_edge v).choose)).1)
          · have hadj : ∀ v : N.V, ∀ e₁ e₂ : N.E,
                (N.supSrc e₁ = v ∨ N.supDst e₁ = v) →
                (N.supSrc e₂ = v ∨ N.supDst e₂ = v) →
                (splitFinAdd (s e₁)).1 = (splitFinAdd (s e₂)).1 := by
              intro v e₁ e₂ h1 h2
              have hv := hAgrAll v
              have g1 : (splitFinAdd (s e₁)).1 =
                  (splitFinAdd (s (N.every_vertex_has_edge v).choose)).1 := by
                rcases h1 with hs | hd
                · exact hv.1 e₁ hs
                · exact hv.2 e₁ hd
              have g2 : (splitFinAdd (s e₂)).1 =
                  (splitFinAdd (s (N.every_vertex_has_edge v).choose)).1 := by
                rcases h2 with hs | hd
                · exact hv.1 e₂ hs
                · exact hv.2 e₂ hd
              exact g1.trans g2.symm
            obtain ⟨sel₀, hsel₀⟩ := N.connected_const_of_adj_eq
              (fun e => (splitFinAdd (s e)).1) hadj
            have hconst : ∃ sel' : Fin ι.1 → ZMod 2,
                ∀ e : N.E, (splitFinAdd (s e)).1 = sel' := ⟨sel₀, hsel₀⟩
            have hsel_eq : hconst.choose = sel₀ := by
              obtain ⟨e₀⟩ := N.nonemptyE
              exact (hconst.choose_spec e₀).symm.trans (hsel₀ e₀)
            by_cases hL : ∃ L : TreeLeaf T,
                TreeLeaf.selCode L = List.ofFn (fun k => decide (sel₀ k = 1)) ∧
                TreeLeaf.payWidths L = ι.2
            · have hL' : ∃ L : TreeLeaf T,
                  TreeLeaf.selCode L = List.ofFn (fun k => decide (hconst.choose k = 1)) ∧
                  TreeLeaf.payWidths L = ι.2 := by rwa [hsel_eq]
              have hLchoose : hL'.choose = hL.choose := by
                have hc1 := hL'.choose_spec.1
                have hc2 := hL.choose_spec.1
                have hfn : List.ofFn (fun k => decide (hconst.choose k = 1)) =
                    List.ofFn (fun k => decide (sel₀ k = 1)) :=
                  congrArg (fun f => List.ofFn (fun k => decide (f k = 1))) hsel_eq
                have heq : TreeLeaf.selCode hL'.choose ++ [] =
                    TreeLeaf.selCode hL.choose ++ [] := by
                  simpa using hc1.trans (hfn.trans hc2.symm)
                exact (TreeLeaf.selCode_unique_prefix T hL'.choose hL.choose [] [] heq).1
              simp only [decodePair, dif_pos hconst, dif_pos hL']
              rw [hLchoose]
              have hpay : TreeLeaf.payWidths hL.choose = ι.2 := hL.choose_spec.2
              rw [dif_pos hpay]
              refine Finset.prod_congr rfl fun v _ => ?_
              have hvAgr :
                  (∀ e : N.E, N.supSrc e = v → (splitFinAdd (sharedSup s e).1).1 =
                    selEndAt v (sharedSup s) (N.every_vertex_has_edge v).choose) ∧
                  (∀ e : N.E, N.supDst e = v → (splitFinAdd (sharedSup s e).2).1 =
                    selEndAt v (sharedSup s) (N.every_vertex_has_edge v).choose) := by
                simp only [sharedSup, selEndAt_shared]
                exact hAgrAll v
              have hsel_v : selEndAt v (sharedSup s) (N.every_vertex_has_edge v).choose = sel₀ := by
                rw [selEndAt_shared, hsel₀]
              have hLv : ∃ L : TreeLeaf T,
                  TreeLeaf.selCode L = List.ofFn (fun k =>
                    decide (selEndAt v (sharedSup s) (N.every_vertex_has_edge v).choose k = 1)) ∧
                  TreeLeaf.payWidths L = ι.2 := by rwa [hsel_v]
              have hLv_choose : hLv.choose = hL.choose := by
                have hc1 := hLv.choose_spec.1
                have hc2 := hL.choose_spec.1
                have hfn : List.ofFn (fun k =>
                      decide (selEndAt v (sharedSup s) (N.every_vertex_has_edge v).choose k = 1)) =
                    List.ofFn (fun k => decide (sel₀ k = 1)) :=
                  congrArg (fun f => List.ofFn (fun k => decide (f k = 1))) hsel_v
                have heq : TreeLeaf.selCode hLv.choose ++ [] =
                    TreeLeaf.selCode hL.choose ++ [] := by
                  simpa using hc1.trans (hfn.trans hc2.symm)
                exact (TreeLeaf.selCode_unique_prefix T hLv.choose hL.choose [] [] heq).1
              dsimp only [K]
              rw [dif_pos hvAgr, dif_pos hLv]
              revert hLv
              intro hLv hLv_choose
              have heval_eq : ∀ {L₁ L₂ : TreeLeaf T} (hLL : L₁ = L₂)
                  (p₁ : SupAssign N (TreeLeaf.payWidths L₁))
                  (p₂ : SupAssign N (TreeLeaf.payWidths L₂)),
                  (∀ e, (p₁ e).1 ∘ Fin.cast (by subst hLL; rfl) = (p₂ e).1 ∧
                    (p₁ e).2 ∘ Fin.cast (by subst hLL; rfl) = (p₂ e).2) →
                  TreeLeaf.evalPay L₁ v (pad u, pad w) p₁ =
                    TreeLeaf.evalPay L₂ v (pad u, pad w) p₂ := by
                intro L₁ L₂ hLL p₁ p₂ hp
                subst hLL
                have hp' : p₁ = p₂ := funext fun e => Prod.ext (hp e).1 (hp e).2
                rw [hp']
              apply heval_eq hLv_choose
              intro e
              exact ⟨by funext k; simp [castPay, sharedSup],
                by funext k; simp [castPay, sharedSup]⟩
            · have hL' : ¬ ∃ L : TreeLeaf T,
                  TreeLeaf.selCode L = List.ofFn (fun k => decide (hconst.choose k = 1)) ∧
                  TreeLeaf.payWidths L = ι.2 := by rwa [hsel_eq]
              simp only [decodePair, dif_pos hconst, dif_neg hL']
              obtain ⟨e₀⟩ := N.nonemptyE
              let v₀ := N.supSrc e₀
              refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
              have hvAgr :
                  (∀ e : N.E, N.supSrc e = v₀ → (splitFinAdd (sharedSup s e).1).1 =
                    selEndAt v₀ (sharedSup s) (N.every_vertex_has_edge v₀).choose) ∧
                  (∀ e : N.E, N.supDst e = v₀ → (splitFinAdd (sharedSup s e).2).1 =
                    selEndAt v₀ (sharedSup s) (N.every_vertex_has_edge v₀).choose) := by
                simp only [sharedSup, selEndAt_shared]
                exact hAgrAll v₀
              have hsel_v :
                  selEndAt v₀ (sharedSup s) (N.every_vertex_has_edge v₀).choose = sel₀ := by
                rw [selEndAt_shared, hsel₀]
              have hLv : ¬ ∃ L : TreeLeaf T,
                  TreeLeaf.selCode L = List.ofFn (fun k =>
                    decide (selEndAt v₀ (sharedSup s)
                      (N.every_vertex_has_edge v₀).choose k = 1)) ∧
                  TreeLeaf.payWidths L = ι.2 := by
                rwa [hsel_v]
              dsimp only [K]
              rw [dif_pos hvAgr, dif_neg hLv]
          · obtain ⟨v₀, hv₀⟩ := not_forall.mp hAgrAll
            have hnotConst : ¬ ∃ sel₀ : Fin ι.1 → ZMod 2,
                ∀ e : N.E, (splitFinAdd (s e)).1 = sel₀ := by
              rintro ⟨sel₀, hsel₀⟩
              apply hv₀
              refine ⟨fun e _ => (hsel₀ e).trans (hsel₀ _).symm,
                fun e _ => (hsel₀ e).trans (hsel₀ _).symm⟩
            simp only [decodePair, dif_neg hnotConst]
            refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
            have hnotV : ¬ (
                (∀ e : N.E, N.supSrc e = v₀ → (splitFinAdd (sharedSup s e).1).1 =
                  selEndAt v₀ (sharedSup s) (N.every_vertex_has_edge v₀).choose) ∧
                (∀ e : N.E, N.supDst e = v₀ → (splitFinAdd (sharedSup s e).2).1 =
                  selEndAt v₀ (sharedSup s) (N.every_vertex_has_edge v₀).choose)) := by
              simp only [sharedSup, selEndAt_shared]
              exact hv₀
            dsimp only [K]
            rw [dif_neg hnotV]
        have hre : (∑ ι ∈ leafTuples,
              ∑ s : ((e : N.E) → Fin (ι.1 + ι.2 e) → ZMod 2),
                ∏ v : N.V, K ι v (u, w) (sharedSup s)) =
            ∑ L : TreeLeaf T, ∑ pay : ((e : N.E) → Fin (TreeLeaf.payWidths L e) → ZMod 2),
              ∏ v : N.V, TreeLeaf.evalPay L v (pad u, pad w) (sharedSup pay) := by
          rw [← Finset.sum_coe_sort leafTuples, ← Fintype.sum_sigma', ← Fintype.sum_sigma']
          let S_valid : Finset (Σ ι : leafTuples, (e : N.E) → Fin (ι.1.1 + ι.1.2 e) → ZMod 2) :=
            Finset.univ.filter fun x => (decodePair x.1.1 x.2).isSome
          have hzero : ∀ x : Σ ι : leafTuples, (e : N.E) → Fin (ι.1.1 + ι.1.2 e) → ZMod 2,
              x ∉ S_valid → (∏ v : N.V, K x.1.1 v (u, w) (sharedSup x.2)) = 0 := by
            intro x hx
            rw [Finset.mem_filter, not_and] at hx
            have hnone : decodePair x.1.1 x.2 = none :=
              Option.not_isSome_iff_eq_none.mp (hx (Finset.mem_univ x))
            rw [hprod_eq, hnone]
          rw [← Finset.sum_subset (Finset.subset_univ S_valid) fun x _ hx => hzero x hx]
          let enc : (Σ L : TreeLeaf T, (e : N.E) → Fin (TreeLeaf.payWidths L e) → ZMod 2) →
              (Σ ι : leafTuples, (e : N.E) → Fin (ι.1.1 + ι.1.2 e) → ZMod 2) :=
            fun ⟨L, pay⟩ =>
              let ι : ℕ × (N.E → ℕ) := ((TreeLeaf.selCode L).length, TreeLeaf.payWidths L)
              have hmem : ι ∈ leafTuples := Finset.mem_image_of_mem _ (Finset.mem_univ L)
              let sel : Fin ι.1 → ZMod 2 := fun k => if (TreeLeaf.selCode L)[k.val] then 1 else 0
              ⟨⟨ι, hmem⟩, fun e => joinFinAdd sel (pay e)⟩
          have henc_val : ∀ y, enc y ∈ S_valid ∧
              (∏ v : N.V, K (enc y).1.1 v (u, w) (sharedSup (enc y).2)) =
                (∏ v : N.V, TreeLeaf.evalPay y.1 v (pad u, pad w) (sharedSup y.2)) := by
            rintro ⟨L, pay⟩
            let sel : Fin (TreeLeaf.selCode L).length → ZMod 2 :=
              fun k => if (TreeLeaf.selCode L)[k.val] then 1 else 0
            have hconst : ∃ sel₀ : Fin (TreeLeaf.selCode L).length → ZMod 2,
                ∀ e : N.E, (splitFinAdd (joinFinAdd sel (pay e))).1 = sel₀ :=
              ⟨sel, fun e => congrArg Prod.fst (splitFinAdd_join sel (pay e))⟩
            have hsel_eq : hconst.choose = sel := by
              obtain ⟨e₀⟩ := N.nonemptyE
              exact (hconst.choose_spec e₀).symm.trans
                (congrArg Prod.fst (splitFinAdd_join sel (pay e₀)))
            have hlist : TreeLeaf.selCode L = List.ofFn (fun k => decide (sel k = 1)) := by
              apply List.ext_getElem (by simp)
              intro k hk1 hk2
              simp only [List.getElem_ofFn, sel]
              have hb : ∀ b : Bool, b = decide ((if b = true then (1 : ZMod 2) else 0) = 1) := by
                decide
              exact hb _
            have hL : ∃ L' : TreeLeaf T,
                TreeLeaf.selCode L' = List.ofFn (fun k => decide (hconst.choose k = 1)) ∧
                TreeLeaf.payWidths L' = TreeLeaf.payWidths L :=
              ⟨L, hsel_eq.symm ▸ hlist, rfl⟩
            have hLchoose : hL.choose = L := by
              have hc := hL.choose_spec.1
              have hfn : List.ofFn (fun k => decide (hconst.choose k = 1)) =
                  List.ofFn (fun k => decide (sel k = 1)) :=
                congrArg (fun f => List.ofFn (fun k => decide (f k = 1))) hsel_eq
              have heq : TreeLeaf.selCode hL.choose ++ [] =
                  TreeLeaf.selCode L ++ [] := by
                simpa using hc.trans (hfn.trans hlist.symm)
              exact (TreeLeaf.selCode_unique_prefix T hL.choose L [] [] heq).1
            have hdec : decodePair (enc ⟨L, pay⟩).1.1 (enc ⟨L, pay⟩).2 = some L := by
              dsimp only [decodePair, enc]
              rw [dif_pos hconst, dif_pos hL, hLchoose]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hdec]⟩, ?_⟩
            rw [hprod_eq, hdec]
            dsimp only
            rw [dif_pos (by simp [enc])]
            refine Finset.prod_congr rfl fun v _ => ?_
            apply TreeLeaf.evalPay_localSup
            · intro e _; simp [enc, sharedSup, splitFinAdd_join]
            · intro e _; simp [enc, sharedSup, splitFinAdd_join]
          have hz2 : ∀ z : ZMod 2, (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by
            decide
          have hdec_spec : ∀ (x : Σ ι : leafTuples, (e : N.E) → Fin (ι.1.1 + ι.1.2 e) → ZMod 2)
              (L : TreeLeaf T), decodePair x.1.1 x.2 = some L →
                (TreeLeaf.selCode L).length = x.1.1.1 ∧
                  TreeLeaf.payWidths L = x.1.1.2 ∧
                  ∀ (e : N.E) (k : Fin x.1.1.1) (hk : k.val < (TreeLeaf.selCode L).length),
                    (splitFinAdd (x.2 e)).1 k = if (TreeLeaf.selCode L)[k.val] then 1 else 0 := by
            intro x L hdec
            dsimp only [decodePair] at hdec
            by_cases h1 : ∃ sel₀ : Fin x.1.1.1 → ZMod 2, ∀ e : N.E, (splitFinAdd (x.2 e)).1 = sel₀
            · rw [dif_pos h1] at hdec
              by_cases h2 : ∃ L' : TreeLeaf T,
                  TreeLeaf.selCode L' = List.ofFn (fun k => decide (h1.choose k = 1)) ∧
                  TreeLeaf.payWidths L' = x.1.1.2
              · rw [dif_pos h2] at hdec
                cases hdec
                refine ⟨by rw [h2.choose_spec.1, List.length_ofFn], h2.choose_spec.2,
                  fun e k _ => ?_⟩
                rw [h1.choose_spec e]
                simp only [h2.choose_spec.1, List.getElem_ofFn, hz2]
              · rw [dif_neg h2] at hdec; cases hdec
            · rw [dif_neg h1] at hdec; cases hdec
          refine (Finset.sum_bij' (fun y _ => enc y)
            (fun x hx =>
              let L := Option.get _ (Finset.mem_filter.mp hx).2
              have hsp := hdec_spec x L (Option.some_get _).symm
              ⟨L, fun e => (splitFinAdd (x.2 e)).2 ∘ Fin.cast (congrFun hsp.2.1 e)⟩)
            ?_ ?_ ?_ ?_ ?_).symm
          · intro y _; exact (henc_val y).1
          · intro x _; exact Finset.mem_univ _
          · rintro ⟨L, pay⟩ _
            have hy := (henc_val ⟨L, pay⟩).1
            set x := enc ⟨L, pay⟩
            have hdec : decodePair x.1.1 x.2 = some L := by
              have hc : ∃ sel₀ : Fin (TreeLeaf.selCode L).length → ZMod 2,
                  ∀ e : N.E, (splitFinAdd (x.2 e)).1 = sel₀ :=
                ⟨fun k => if (TreeLeaf.selCode L)[k.val] then 1 else 0,
                  fun e => by
                    dsimp only [x, enc]
                    exact congrArg Prod.fst (splitFinAdd_join _ _)⟩
              have hsel_eq : hc.choose = fun k => if (TreeLeaf.selCode L)[k.val] then 1 else 0 := by
                obtain ⟨e₀⟩ := N.nonemptyE
                have he0 := (hc.choose_spec e₀).symm
                dsimp only [x, enc] at he0
                exact he0.trans (congrArg Prod.fst (splitFinAdd_join _ _))
              have hlist : TreeLeaf.selCode L = List.ofFn (fun k => decide (hc.choose k = 1)) := by
                apply List.ext_getElem (by simp)
                intro k hk1 hk2
                simp only [List.getElem_ofFn, hsel_eq]
                have hb : ∀ b : Bool, b = decide ((if b = true then (1 : ZMod 2) else 0) = 1) := by
                  decide
                exact hb _
              have hL : ∃ L' : TreeLeaf T,
                  TreeLeaf.selCode L' = List.ofFn (fun k => decide (hc.choose k = 1)) ∧
                  TreeLeaf.payWidths L' = TreeLeaf.payWidths L := ⟨L, hlist, rfl⟩
              have hLchoose : hL.choose = L := by
                have hc1 := hL.choose_spec.1
                exact (TreeLeaf.selCode_unique_prefix T hL.choose L [] []
                  (by simpa using hc1.trans hlist.symm)).1
              dsimp only [decodePair]
              rw [dif_pos hc]
              dsimp only [x, enc]
              rw [dif_pos hL, hLchoose]
            have hget : Option.get _ (Finset.mem_filter.mp hy).2 = L := by
              rw [← Option.some_inj, Option.some_get, hdec]
            refine Sigma.ext_iff.mpr ⟨hget, ?_⟩
            refine Function.hfunext rfl fun e e' he => ?_
            subst he
            refine Function.hfunext
              (congrArg (fun L₀ : TreeLeaf T => Fin (L₀.payWidths e)) hget)
              fun k₁ k₂ hk => ?_
            have hke : k₁.val = k₂.val :=
              (Fin.heq_ext_iff
                (congrArg (fun L₀ : TreeLeaf T => L₀.payWidths e) hget)).mp hk
            simp only [Function.comp_apply]
            dsimp only [x, enc]
            rw [splitFinAdd_join]
            dsimp only
            congr 1
            exact Fin.ext hke
          · intro x hx
            set L := Option.get _ (Finset.mem_filter.mp hx).2
            have hsp := hdec_spec x L (Option.some_get _).symm
            have h1 : (enc ⟨L, fun e => (splitFinAdd (x.2 e)).2 ∘
                Fin.cast (congrFun hsp.2.1 e)⟩).1 = x.1 := by
              ext1
              exact Prod.ext hsp.1 hsp.2.1
            apply Sigma.ext h1
            refine Function.hfunext rfl fun e e' he => ?_
            subst he
            have hne : (enc ⟨L, fun e => (splitFinAdd (x.2 e)).2 ∘
                Fin.cast (congrFun hsp.2.1 e)⟩).1.1.1 +
                (enc ⟨L, fun e => (splitFinAdd (x.2 e)).2 ∘
                  Fin.cast (congrFun hsp.2.1 e)⟩).1.1.2 e = x.1.1.1 + x.1.1.2 e := by rw [h1]
            refine Function.hfunext (congrArg Fin hne) fun k₁ k₂ hk => ?_
            have hkval : k₁.val = k₂.val := (Fin.heq_ext_iff hne).mp hk
            dsimp only [enc, joinFinAdd]
            by_cases hlt : k₁.val < (TreeLeaf.selCode L).length
            · have hlt2 : k₂.val < x.1.1.1 := by omega
              rw [dif_pos hlt]
              have hsel := hsp.2.2 e ⟨k₂.val, hlt2⟩ (by omega)
              simp only [splitFinAdd, Fin.castAdd_mk] at hsel
              have hidx : (TreeLeaf.selCode L)[k₁.val] =
                  (TreeLeaf.selCode L)[k₂.val]'(by omega) := by congr 1
              rw [hidx, ← hsel]
            · have hge2 : ¬ k₂.val < x.1.1.1 := by omega
              rw [dif_neg hlt]
              simp only [splitFinAdd, Function.comp_apply, Fin.cast_mk, Fin.natAdd_mk]
              have hidx : x.1.1.1 + (k₁.val - (TreeLeaf.selCode L).length) = k₂.val := by
                have := hsp.1; omega
              exact heq_of_eq (congrArg (x.2 e) (Fin.ext hidx))
          · intro y _; exact (henc_val y).2.symm
        exact hre.symm }

/-! #### Compact Net Cover and Realization `(16)` from Admissible Inequality `(15)` -/

/-- Uniform positive-quadrant grid cover for vectors of `weightedNorm q u ≤ 1`. -/
private lemma weightedNorm_grid_cover {α : Type*} [Fintype α]
    (q : α → ℝ) (hq : ∀ a : α, 0 < q a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∃ center : (α → Fin K) → (α → ℝ),
      (∀ g a, 0 ≤ center g a) ∧
      (∀ g, Compression.weightedNorm q (center g) ≤ 1) ∧
      (∀ u : α → ℝ, (∀ a, 0 ≤ u a) → Compression.weightedNorm q u ≤ 1 →
        ∃ g : α → Fin K, ∀ a, u a ≤ center g a + δ * Real.sqrt (q a)) := by
  classical
  let K : ℕ := Nat.ceil (1 / δ) + 1
  let raw : (α → Fin K) → (α → ℝ) := fun g a => (g a : ℝ) * δ * Real.sqrt (q a)
  let center : (α → Fin K) → (α → ℝ) :=
    fun g => if Compression.weightedNorm q (raw g) ≤ 1 then raw g else 0
  refine ⟨K, Nat.succ_pos _, center, ?_, ?_, ?_⟩
  · intro g a
    dsimp only [center]
    split_ifs
    · dsimp only [raw]; positivity
    · rfl
  · intro g
    dsimp only [center]
    split_ifs with h
    · exact h
    · simp [Compression.weightedNorm, Compression.weightedNormSq]
  · intro u hu0 hu1
    have hu_sq : Compression.weightedNormSq q u ≤ 1 := by
      have hsq : (Compression.weightedNorm q u) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hu1 2
      have hnn : 0 ≤ Compression.weightedNormSq q u :=
        Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hq a).le
      rw [Compression.weightedNorm, Real.sq_sqrt hnn] at hsq
      linarith
    have hu_coord : ∀ a : α, u a ≤ Real.sqrt (q a) := by
      intro a
      have hle : (u a) ^ 2 / q a ≤ Compression.weightedNormSq q u :=
        Finset.single_le_sum (f := fun b => (u b) ^ 2 / q b)
          (fun b _ => div_nonneg (sq_nonneg _) (hq b).le) (Finset.mem_univ a)
      have hmul : (u a) ^ 2 ≤ q a := (div_le_one (hq a)).mp (le_trans hle hu_sq)
      exact Real.le_sqrt_of_sq_le hmul
    have hk_lt : ∀ a : α, Nat.floor (u a / (δ * Real.sqrt (q a))) < K := by
      intro a
      have hsq_pos : 0 < δ * Real.sqrt (q a) := mul_pos hδ (Real.sqrt_pos.mpr (hq a))
      have hle1 : u a / (δ * Real.sqrt (q a)) ≤ 1 / δ := by
        rw [div_le_div_iff₀ hsq_pos hδ]
        nlinarith [hu_coord a]
      have hfl : (Nat.floor (u a / (δ * Real.sqrt (q a))) : ℝ) ≤ 1 / δ :=
        le_trans (Nat.floor_le (div_nonneg (hu0 a) hsq_pos.le)) hle1
      have hceil : (Nat.floor (u a / (δ * Real.sqrt (q a))) : ℝ) < (K : ℝ) := by
        have hc := Nat.le_ceil (1 / δ)
        have hK : (K : ℝ) = (Nat.ceil (1 / δ) : ℝ) + 1 := by simp [K]
        linarith
      exact_mod_cast hceil
    let g : α → Fin K := fun a => ⟨Nat.floor (u a / (δ * Real.sqrt (q a))), hk_lt a⟩
    have hraw_le : ∀ a : α, raw g a ≤ u a := by
      intro a
      have hsq_pos : 0 < δ * Real.sqrt (q a) := mul_pos hδ (Real.sqrt_pos.mpr (hq a))
      have hfl : (g a : ℝ) ≤ u a / (δ * Real.sqrt (q a)) :=
        Nat.floor_le (div_nonneg (hu0 a) hsq_pos.le)
      have := (le_div_iff₀ hsq_pos).mp hfl
      simpa [raw, mul_assoc] using this
    have hraw_norm : Compression.weightedNorm q (raw g) ≤ 1 := by
      rw [Compression.weightedNorm, Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [one_pow]
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) hu_sq
      refine div_le_div_of_nonneg_right ?_ (hq a).le
      exact pow_le_pow_left₀ (by dsimp only [raw]; positivity) (hraw_le a) 2
    refine ⟨g, fun a => ?_⟩
    have hcen : center g = raw g := if_pos hraw_norm
    rw [hcen]
    have hsq_pos : 0 < δ * Real.sqrt (q a) := mul_pos hδ (Real.sqrt_pos.mpr (hq a))
    have hlt := Nat.lt_floor_add_one (u a / (δ * Real.sqrt (q a)))
    have hmul := (div_lt_iff₀ hsq_pos).mp hlt
    have hlt' : u a < raw g a + δ * Real.sqrt (q a) := by
      dsimp only [raw, g]
      linarith
    exact hlt'.le

/-- Weighted Cauchy-Schwarz inequality in the form `∑ x_a y_a ≤ ‖x‖_w √(∑ w_a y_a^2)`. -/
private lemma cauchy_weighted_inner_le {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ a : α, 0 < w a) (x y : α → ℝ) :
    ∑ a : α, x a * y a ≤
      Compression.weightedNorm w x * Real.sqrt (∑ a : α, w a * y a ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => x a / Real.sqrt (w a)) (fun a => Real.sqrt (w a) * y a)
  have hprod : ∑ a : α, x a / Real.sqrt (w a) * (Real.sqrt (w a) * y a) =
      ∑ a : α, x a * y a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs : Real.sqrt (w a) ≠ 0 := (Real.sqrt_pos.mpr (hw a)).ne'
    field_simp [hs]
  have h1 : ∑ a : α, (x a / Real.sqrt (w a)) ^ 2 = Compression.weightedNormSq w x := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_pow, Real.sq_sqrt (hw a).le]
  have h2 : ∑ a : α, (Real.sqrt (w a) * y a) ^ 2 = ∑ a : α, w a * y a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw a).le]
  rw [hprod, h1, h2] at hcs
  have hmul : (∑ a : α, x a * y a) ^ 2 ≤
      (Compression.weightedNorm w x * Real.sqrt (∑ a : α, w a * y a ^ 2)) ^ 2 := by
    have hnn : 0 ≤ Compression.weightedNormSq w x :=
      Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hw a).le
    rw [mul_pow, Compression.weightedNorm, Real.sq_sqrt hnn,
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (sq_nonneg _))]
    exact hcs
  exact Real.le_sqrt_of_sq_le hmul |> fun h =>
    le_trans h (le_of_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

/-- Build an `AdaptiveTree` recursively from a per-node branch oracle. -/
private noncomputable def buildAdaptiveTreeFromOracle
    {N : WireNetworkSpec} {d : N.I → ℕ} {M R₁ B₀ : ℝ}
    (oracle : (v : N.E → ℕ) →
      Σ impl : WireImpl N d, Σ s : impl.ι → ℕ,
        Σ code : impl.ι → List Bool,
          PLift ((∀ j, (code j).length = s j) ∧
            (∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)) ∧
            (∀ j, Compression.weightedNorm N.q (fun e => (impl.S j e + s j : ℕ)) ≤ M * B₀ ∧
              ∑ e : N.E, (v e : ℝ) * (impl.S j e + s j : ℕ) / N.q e ≤
                M * R₁ * Compression.weightedNorm N.q (fun e => (v e : ℝ))))) :
    (depth : ℕ) → (v : N.E → ℕ) → AdaptiveTree N d depth
  | 0, _ => AdaptiveTree.leaf
  | depth + 1, v =>
      let w := oracle v
      AdaptiveTree.node w.1 w.2.1 w.2.2.1 w.2.2.2.down.1 w.2.2.2.down.2.1
        fun j => buildAdaptiveTreeFromOracle oracle depth (fun e => v e + (w.1.S j e + w.2.1 j))

private lemma buildAdaptiveTreeFromOracle_obeys
    {N : WireNetworkSpec} {d : N.I → ℕ} {M R₁ B₀ : ℝ}
    (oracle : (v : N.E → ℕ) →
      Σ impl : WireImpl N d, Σ s : impl.ι → ℕ,
        Σ code : impl.ι → List Bool,
          PLift ((∀ j, (code j).length = s j) ∧
            (∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)) ∧
            (∀ j, Compression.weightedNorm N.q (fun e => (impl.S j e + s j : ℕ)) ≤ M * B₀ ∧
              ∑ e : N.E, (v e : ℝ) * (impl.S j e + s j : ℕ) / N.q e ≤
                M * R₁ * Compression.weightedNorm N.q (fun e => (v e : ℝ))))) :
    ∀ (depth : ℕ) (v : N.E → ℕ),
      AdaptiveTree.ObeysStepBound M R₁ B₀ v (buildAdaptiveTreeFromOracle oracle depth v)
  | 0, _ => trivial
  | depth + 1, v => by
      dsimp only [buildAdaptiveTreeFromOracle, AdaptiveTree.ObeysStepBound]
      exact ⟨(oracle v).2.2.2.down.2.2,
        fun j => buildAdaptiveTreeFromOracle_obeys oracle depth _⟩

/-- `compression.md` §1: From an admissible quadratic inequality `(15)` (`H ≥ 0`) and
`WireGeometryAssumptions N` to a finite outer-tuple `F_2` realization `(16)` for any `H' > H`. -/
theorem compression_s1_adaptive_realization_eq16
    (N : WireNetworkSpec) (hgeom : WireGeometryAssumptions N)
    {H H' : ℝ} (hH0 : 0 ≤ H) (hHH' : H < H')
    (h15 : AdmissibleIneq15 N H) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ a : N.I → ℕ, Nonempty (OuterWireRealization N a H' C₀) := by
  classical
  by_cases hI : Nonempty N.I
  · have hsqrt_lt : Real.sqrt H < Real.sqrt H' := Real.sqrt_lt_sqrt hH0 hHH'
    let R₁ : ℝ := (2 * Real.sqrt H + Real.sqrt H') / 3
    let R₂ : ℝ := (Real.sqrt H + 2 * Real.sqrt H') / 3
    have hR₁_pos : Real.sqrt H < R₁ := by dsimp only [R₁]; linarith
    have hR₁₀ : 0 ≤ R₁ := le_trans (Real.sqrt_nonneg _) hR₁_pos.le
    have hR₁₂ : R₁ < R₂ := by dsimp only [R₁, R₂]; linarith
    have hR₂_lt : R₂ < Real.sqrt H' := by dsimp only [R₂]; linarith
    have hH'pos : 0 < H' := lt_of_le_of_lt hH0 hHH'
    have hR₂_sq : R₂ ^ 2 < H' := by
      have h1 : R₂ ^ 2 < (Real.sqrt H') ^ 2 :=
        pow_lt_pow_left₀ hR₂_lt (le_trans hR₁₀ hR₁₂.le) (by norm_num)
      rwa [Real.sq_sqrt hH'pos.le] at h1
    let S_err : ℝ := R₁ - Real.sqrt H
    have hS_err : 0 < S_err := sub_pos.mpr hR₁_pos
    have : Nonempty N.E := N.nonemptyE
    have : Nonempty N.I := hI
    let nE : ℝ := Fintype.card N.E
    let nI : ℝ := Fintype.card N.I
    have hnE : 1 ≤ nE := Nat.one_le_cast.mpr (Fintype.card_pos (α := N.E))
    have hnI : 1 ≤ nI := Nat.one_le_cast.mpr (Fintype.card_pos (α := N.I))
    let denom_δ : ℝ := 2 * ((Real.sqrt nE + Real.sqrt nI + Real.sqrt nE * Real.sqrt nI) *
      Real.sqrt H + 1)
    have hdenom_pos : 0 < denom_δ := by dsimp only [denom_δ]; positivity
    let δ : ℝ := min (1 / 2) (S_err / denom_δ)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hS_err hdenom_pos)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_err : δ ≤ S_err / denom_δ := min_le_right _ _
    obtain ⟨KE, hKEpos, centerE, hE0, hEnorm, hEcov⟩ :=
      weightedNorm_grid_cover N.q N.hq hδ_pos
    obtain ⟨KI, hKIpos, centerI, hI0, hInorm, hIcov⟩ :=
      weightedNorm_grid_cover N.p N.hp hδ_pos
    have : Nonempty (Fin KE) := ⟨⟨0, hKEpos⟩⟩
    have : Nonempty (Fin KI) := ⟨⟨0, hKIpos⟩⟩
    let vE : (N.E → Fin KE) → (N.E → ℝ) := fun g e => centerE g e + δ * Real.sqrt (N.q e)
    let w_raw : (N.E → Fin KE) → (N.E → ℝ) := fun g e => vE g e / N.q e
    have hvE_norm : ∀ g, Compression.weightedNorm N.q (vE g) ≤ 1 + δ * Real.sqrt nE := by
      intro g
      have htri := weightedNorm_add_le N.q N.hq (centerE g) (fun e => δ * Real.sqrt (N.q e))
      have hsq : Compression.weightedNormSq N.q (fun e => δ * Real.sqrt (N.q e)) =
          nE * δ ^ 2 := by
        simp only [Compression.weightedNormSq, mul_pow, Real.sq_sqrt (N.hq _).le]
        have h1 : ∑ e : N.E, δ ^ 2 * N.q e / N.q e = ∑ _ : N.E, δ ^ 2 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have hq := (N.hq e).ne'
          field_simp [hq]
        rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have hwn : Compression.weightedNorm N.q (fun e => δ * Real.sqrt (N.q e)) =
          δ * Real.sqrt nE := by
        rw [Compression.weightedNorm, hsq, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hδ_pos.le]
        ring
      linarith [hEnorm g]
    have hw_raw_pos : ∀ g e, 0 < w_raw g e := by
      intro g e
      have h1 : 0 ≤ centerE g e := hE0 g e
      have h2 : 0 < δ * Real.sqrt (N.q e) := mul_pos hδ_pos (Real.sqrt_pos.mpr (N.hq e))
      dsimp only [w_raw, vE]
      exact div_pos (by linarith) (N.hq e)
    let L_w : (N.E → Fin KE) → ℝ := fun g => ∑ e : N.E, w_raw g e
    have hL_w_pos : ∀ g, 0 < L_w g := fun g =>
      Finset.sum_pos (fun e _ => hw_raw_pos g e) Finset.univ_nonempty
    let w_norm : (N.E → Fin KE) → (N.E → ℝ) := fun g e => w_raw g e / L_w g
    have hw_norm_nonneg : ∀ g e, 0 ≤ w_norm g e :=
      fun g e => div_nonneg (hw_raw_pos g e).le (hL_w_pos g).le
    have hw_norm_sum : ∀ g, ∑ e : N.E, w_norm g e = 1 := by
      intro g
      dsimp only [w_norm]
      rw [← Finset.sum_div, div_self (hL_w_pos g).ne']
    let yI : (N.I → Fin KI) → (N.I → ℝ) := fun g i => centerI g i + δ * Real.sqrt (N.p i)
    have hyI_nonneg : ∀ g i, 0 ≤ yI g i := fun g i =>
      add_nonneg (hI0 g i) (mul_nonneg hδ_pos.le (Real.sqrt_nonneg _))
    have hyI_pos : ∀ g i, δ * Real.sqrt (N.p i) ≤ yI g i :=
      fun g i => le_add_of_nonneg_left (hI0 g i)
    have hyI_norm : ∀ g, Compression.weightedNorm N.p (yI g) ≤ 1 + δ * Real.sqrt nI := by
      intro g
      have htri := weightedNorm_add_le N.p N.hp (centerI g) (fun i => δ * Real.sqrt (N.p i))
      have hsq : Compression.weightedNormSq N.p (fun i => δ * Real.sqrt (N.p i)) =
          nI * δ ^ 2 := by
        simp only [Compression.weightedNormSq, mul_pow, Real.sq_sqrt (N.hp _).le]
        have h1 : ∑ i : N.I, δ ^ 2 * N.p i / N.p i = ∑ _ : N.I, δ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hp := (N.hp i).ne'
          field_simp [hp]
        rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have hwn : Compression.weightedNorm N.p (fun i => δ * Real.sqrt (N.p i)) =
          δ * Real.sqrt nI := by
        rw [Compression.weightedNorm, hsq, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hδ_pos.le]
        ring
      linarith [hInorm g]
    let K₀ : ℕ :=
      Nat.ceil (Finset.univ.sup' Finset.univ_nonempty (fun i : N.I => 1 / (δ * Real.sqrt (N.p i))))
        + 1
    have hK₀_ge : ∀ g i, (1 : ℝ) ≤ (K₀ : ℝ) * yI g i := by
      intro g i
      have hsp : 0 < δ * Real.sqrt (N.p i) := mul_pos hδ_pos (Real.sqrt_pos.mpr (N.hp i))
      have hle : 1 / (δ * Real.sqrt (N.p i)) ≤ (K₀ : ℝ) := by
        refine le_trans (Finset.le_sup' (fun i : N.I => 1 / (δ * Real.sqrt (N.p i)))
          (Finset.mem_univ i)) ?_
        have := Nat.le_ceil
          (Finset.univ.sup' Finset.univ_nonempty (fun i : N.I => 1 / (δ * Real.sqrt (N.p i))))
        have hK : (K₀ : ℝ) = (Nat.ceil (Finset.univ.sup' Finset.univ_nonempty
            (fun i : N.I => (1 : ℝ) / (δ * Real.sqrt (N.p i)))) : ℝ) + 1 := by simp [K₀]
        linarith
      have h1 : 1 ≤ (K₀ : ℝ) * (δ * Real.sqrt (N.p i)) := (div_le_iff₀ hsp).mp hle
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hyI_pos g i) (Nat.cast_nonneg _))
    let pairDual := fun p : (N.E → Fin KE) × (N.I → Fin KI) =>
      hgeom.dualClaim (w_norm p.1) (yI p.2)
        (hw_norm_nonneg p.1) (hw_norm_sum p.1) (hyI_nonneg p.2)
    let m₀_of : (N.E → Fin KE) × (N.I → Fin KI) → ℕ := fun p =>
      ((pairDual p).choose_spec.2.2 (δ / (2 * L_w p.1))
        (div_pos hδ_pos (mul_pos (by norm_num) (hL_w_pos p.1)))).choose
    let M₀ : ℕ := Finset.univ.sup m₀_of
    let L_max : ℝ := Finset.univ.sup' Finset.univ_nonempty L_w
    let baseSlope : ℝ := Real.sqrt H * (1 + δ * Real.sqrt nE) * (1 + δ * Real.sqrt nI) + δ / 2
    have hbase_le : baseSlope ≤ Real.sqrt H + S_err / 2 := by
      have h1 : (1 + δ * Real.sqrt nE) * (1 + δ * Real.sqrt nI) =
          1 + δ * (Real.sqrt nE + Real.sqrt nI) + δ ^ 2 * (Real.sqrt nE * Real.sqrt nI) := by
        ring
      have hδsq : δ ^ 2 ≤ δ := by nlinarith
      have h2 : δ ^ 2 * (Real.sqrt nE * Real.sqrt nI) ≤ δ * (Real.sqrt nE * Real.sqrt nI) :=
        mul_le_mul_of_nonneg_right hδsq (by positivity)
      have h3 : (1 + δ * Real.sqrt nE) * (1 + δ * Real.sqrt nI) ≤
          1 + δ * (Real.sqrt nE + Real.sqrt nI + Real.sqrt nE * Real.sqrt nI) := by
        linarith
      have h4 : Real.sqrt H * (1 + δ * Real.sqrt nE) * (1 + δ * Real.sqrt nI) ≤
          Real.sqrt H + δ * ((Real.sqrt nE + Real.sqrt nI + Real.sqrt nE * Real.sqrt nI) *
            Real.sqrt H) := by
        have := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg H)
        linarith
      have h5 : δ * ((Real.sqrt nE + Real.sqrt nI + Real.sqrt nE * Real.sqrt nI) *
          Real.sqrt H + 1) ≤ S_err / 2 := by
        have := mul_le_mul_of_nonneg_right hδ_le_err (by positivity :
          0 ≤ (Real.sqrt nE + Real.sqrt nI + Real.sqrt nE * Real.sqrt nI) * Real.sqrt H + 1)
        have hcalc : (S_err / denom_δ) *
            ((Real.sqrt nE + Real.sqrt nI + Real.sqrt nE * Real.sqrt nI) * Real.sqrt H + 1) =
            S_err / 2 := by
          dsimp only [denom_δ]
          have hpos : (Real.sqrt nE + Real.sqrt nI + Real.sqrt nE * Real.sqrt nI) *
              Real.sqrt H + 1 ≠ 0 := by positivity
          field_simp [hpos]
        linarith
      dsimp only [baseSlope]
      linarith
    have hgap : S_err / 2 ≤ R₁ - baseSlope := by
      dsimp only [S_err] at *; linarith
    have hgap_pos : 0 < R₁ - baseSlope := lt_of_lt_of_le (half_pos hS_err) hgap
    let M_nat : ℕ := max (max M₀ 1)
      (Nat.ceil (((K₀ : ℝ) * baseSlope + L_max) / (R₁ - baseSlope)) + 1)
    have hM_ge1 : 1 ≤ M_nat := le_trans (le_max_right _ _) (le_max_left _ _)
    have hM_pos : (0 : ℝ) < (M_nat : ℝ) := by exact_mod_cast hM_ge1
    have hM_budget : ∀ gE : N.E → Fin KE,
        ((M_nat + K₀ : ℕ) : ℝ) * baseSlope + L_w gE ≤ (M_nat : ℝ) * R₁ := by
      intro gE
      have hLw : L_w gE ≤ L_max := Finset.le_sup' L_w (Finset.mem_univ gE)
      have hM_ceil : ((K₀ : ℝ) * baseSlope + L_max) / (R₁ - baseSlope) ≤ (M_nat : ℝ) := by
        refine le_trans (Nat.le_ceil _) ?_
        have hle : Nat.ceil (((K₀ : ℝ) * baseSlope + L_max) / (R₁ - baseSlope)) ≤ M_nat :=
          le_trans (Nat.le_succ _) (le_max_right _ _)
        exact_mod_cast hle
      have hmul : (K₀ : ℝ) * baseSlope + L_max ≤ (M_nat : ℝ) * (R₁ - baseSlope) :=
        (div_le_iff₀ hgap_pos).mp hM_ceil
      have hcast : ((M_nat + K₀ : ℕ) : ℝ) = (M_nat : ℝ) + (K₀ : ℝ) := by push_cast; ring
      rw [hcast]
      linarith
    let B₀ : ℝ := Real.sqrt nE * R₁ / δ
    have hB₀_nonneg : 0 ≤ B₀ := by dsimp only [B₀]; positivity
    let stepPkg := fun p : (N.E → Fin KE) × (N.I → Fin KI) =>
      let dp := pairDual p
      let d_met := dp.choose
      have h_adm : WireAdmissible N d_met := dp.choose_spec.1
      have h_sup : ∀ e, d_met.distMat (N.supSrc e) (N.supDst e) ≤ w_norm p.1 e :=
        dp.choose_spec.2.1
      let ε_pair := δ / (2 * L_w p.1)
      have hε : 0 < ε_pair := div_pos hδ_pos (mul_pos (by norm_num) (hL_w_pos p.1))
      have hm₀ : m₀_of p ≤ M_nat + K₀ :=
        le_trans (Finset.le_sup (Finset.mem_univ p))
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (Nat.le_add_right _ _)))
      let ex := (dp.choose_spec.2.2 ε_pair hε).choose_spec (M_nat + K₀) hm₀
      let dem := ex.choose
      let impl_raw := ex.choose_spec.choose
      have hdem_ge : ∀ i, ((M_nat + K₀ : ℕ) : ℝ) * yI p.2 i ≤ (dem i : ℝ) :=
        ex.choose_spec.choose_spec.1
      have hsc_le : Compression.scalarCost (w_norm p.1) (fun j e => (impl_raw.S j e : ℝ)) ≤
          ((M_nat + K₀ : ℕ) : ℝ) *
            (∑ i : N.I, yI p.2 i * d_met.distMat (N.demSrc i) (N.demDst i) + ε_pair) :=
        ex.choose_spec.choose_spec.2
      let d_vec : N.I → ℕ := fun i => Nat.ceil ((M_nat : ℝ) * yI p.2 i)
      have hd_le_dem : ∀ i, d_vec i ≤ dem i := by
        intro i
        have h1 : (M_nat : ℝ) * yI p.2 i + 1 ≤ ((M_nat + K₀ : ℕ) : ℝ) * yI p.2 i := by
          have hcast : ((M_nat + K₀ : ℕ) : ℝ) = (M_nat : ℝ) + (K₀ : ℝ) := by push_cast; ring
          rw [hcast, add_mul]
          linarith [hK₀_ge p.2 i]
        have hlt : (d_vec i : ℝ) < (M_nat : ℝ) * yI p.2 i + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg hM_pos.le (hyI_nonneg p.2 i))
        have hreal : (d_vec i : ℝ) ≤ (dem i : ℝ) := le_trans hlt.le (le_trans h1 (hdem_ge i))
        exact_mod_cast hreal
      let impl : WireImpl N d_vec := WireImpl.pinDemand hd_le_dem impl_raw
      let F_sc := Compression.scalarCost (w_norm p.1) (fun j e => (impl.S j e : ℝ))
      let s : impl.ι → ℕ := fun j =>
        Nat.ceil (F_sc - Compression.innerProd (w_norm p.1) (fun e => (impl.S j e : ℝ)) /
          ∑ e : N.E, w_norm p.1 e)
      have hk_ex := Compression.prefix_code_kraft_and_charged_cost impl.nonemptyι (w_norm p.1)
        (by rw [hw_norm_sum p.1]; norm_num) (fun j e => (impl.S j e : ℝ))
      have hkraft : Compression.kraftSum s ≤ 1 := hk_ex.1
      have hcode_ex := kraft_prefix_code_exists s hkraft
      let code := hcode_ex.choose
      have hlen : ∀ j, (code j).length = s j := hcode_ex.choose_spec.1
      have hpf : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂) := hcode_ex.choose_spec.2
      have h_ineq15 :
          ∑ i : N.I, N.p i * (L_w p.1 * d_met.distMat (N.demSrc i) (N.demDst i)) ^ 2 ≤
            H * (1 + δ * Real.sqrt nE) ^ 2 := by
        have h1 : ∑ i : N.I, N.p i * (L_w p.1 * d_met.distMat (N.demSrc i) (N.demDst i)) ^ 2 =
            (L_w p.1) ^ 2 * ∑ i : N.I, N.p i * d_met.distMat (N.demSrc i) (N.demDst i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ e : N.E, N.q e * (L_w p.1 * d_met.distMat (N.supSrc e) (N.supDst e)) ^ 2 ≤
            Compression.weightedNormSq N.q (vE p.1) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hle_w : L_w p.1 * d_met.distMat (N.supSrc e) (N.supDst e) ≤ vE p.1 e / N.q e := by
            have := mul_le_mul_of_nonneg_left (h_sup e) (hL_w_pos p.1).le
            dsimp only [w_norm, w_raw] at this
            rwa [mul_div_cancel₀ _ (hL_w_pos p.1).ne'] at this
          have hnn : 0 ≤ L_w p.1 * d_met.distMat (N.supSrc e) (N.supDst e) :=
            mul_nonneg (hL_w_pos p.1).le (d_met.nonneg _ _)
          have hsq : (L_w p.1 * d_met.distMat (N.supSrc e) (N.supDst e)) ^ 2 ≤
              (vE p.1 e / N.q e) ^ 2 := pow_le_pow_left₀ hnn hle_w 2
          have hmul := mul_le_mul_of_nonneg_left hsq (N.hq e).le
          have hqne := (N.hq e).ne'
          refine le_trans hmul (le_of_eq ?_)
          field_simp [hqne]
        have h3 : Compression.weightedNormSq N.q (vE p.1) ≤ (1 + δ * Real.sqrt nE) ^ 2 := by
          have hsq : (Compression.weightedNorm N.q (vE p.1)) ^ 2 ≤ (1 + δ * Real.sqrt nE) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (hvE_norm p.1) 2
          have hnn : 0 ≤ Compression.weightedNormSq N.q (vE p.1) :=
            Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (N.hq e).le
          rw [Compression.weightedNorm, Real.sq_sqrt hnn] at hsq
          exact hsq
        have h2' : (L_w p.1) ^ 2 *
            ∑ e : N.E, N.q e * d_met.distMat (N.supSrc e) (N.supDst e) ^ 2 ≤
            (1 + δ * Real.sqrt nE) ^ 2 := by
          have heq : (L_w p.1) ^ 2 *
              ∑ e : N.E, N.q e * d_met.distMat (N.supSrc e) (N.supDst e) ^ 2 =
              ∑ e : N.E, N.q e * (L_w p.1 * d_met.distMat (N.supSrc e) (N.supDst e)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
          rw [heq]
          exact le_trans h2 h3
        rw [h1]
        have h15_d := mul_le_mul_of_nonneg_left (h15 d_met h_adm) (sq_nonneg (L_w p.1))
        have hH_mul : (L_w p.1) ^ 2 *
            (H * ∑ e : N.E, N.q e * d_met.distMat (N.supSrc e) (N.supDst e) ^ 2) =
            H * ((L_w p.1) ^ 2 *
              ∑ e : N.E, N.q e * d_met.distMat (N.supSrc e) (N.supDst e) ^ 2) := by ring
        rw [hH_mul] at h15_d
        exact le_trans h15_d (mul_le_mul_of_nonneg_left h2' hH0)
      have hcauchy : L_w p.1 * ∑ i : N.I, yI p.2 i * d_met.distMat (N.demSrc i) (N.demDst i) ≤
          Real.sqrt H * (1 + δ * Real.sqrt nE) * (1 + δ * Real.sqrt nI) := by
        have hcs := cauchy_weighted_inner_le N.p N.hp (yI p.2)
          (fun i => L_w p.1 * d_met.distMat (N.demSrc i) (N.demDst i))
        have hlhs : L_w p.1 * ∑ i : N.I, yI p.2 i * d_met.distMat (N.demSrc i) (N.demDst i) =
            ∑ i : N.I, yI p.2 i * (L_w p.1 * d_met.distMat (N.demSrc i) (N.demDst i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hrhs : Real.sqrt (∑ i : N.I, N.p i *
              (L_w p.1 * d_met.distMat (N.demSrc i) (N.demDst i)) ^ 2) ≤
            Real.sqrt H * (1 + δ * Real.sqrt nE) := by
          refine le_trans (Real.sqrt_le_sqrt h_ineq15) ?_
          rw [Real.sqrt_mul hH0, Real.sqrt_sq (by positivity)]
        rw [hlhs]
        calc
          ∑ i : N.I, yI p.2 i * (L_w p.1 * d_met.distMat (N.demSrc i) (N.demDst i))
              ≤ Compression.weightedNorm N.p (yI p.2) *
                  Real.sqrt (∑ i : N.I, N.p i *
                    (L_w p.1 * d_met.distMat (N.demSrc i) (N.demDst i)) ^ 2) := hcs
          _ ≤ (1 + δ * Real.sqrt nI) * (Real.sqrt H * (1 + δ * Real.sqrt nE)) :=
                mul_le_mul (hyI_norm p.2) hrhs (Real.sqrt_nonneg _) (by positivity)
          _ = Real.sqrt H * (1 + δ * Real.sqrt nE) * (1 + δ * Real.sqrt nI) := by ring
      have hcost : ∀ j : impl.ι,
          Compression.innerProd (w_raw p.1) (fun e => (impl.S j e + s j : ℕ)) ≤
            (M_nat : ℝ) * R₁ := by
        intro j
        have hkj := hk_ex.2 j
        dsimp only at hkj
        rw [hw_norm_sum p.1, mul_one] at hkj
        have hs_eq : (fun j e => (impl.S j e : ℝ)) = (fun j e => (impl_raw.S j e : ℝ)) := rfl
        have hinner_norm : Compression.innerProd (w_norm p.1) (fun e => (impl.S j e + s j : ℕ)) ≤
            ((M_nat + K₀ : ℕ) : ℝ) *
              (∑ i : N.I, yI p.2 i * d_met.distMat (N.demSrc i) (N.demDst i) + ε_pair) + 1 := by
          have h1 : Compression.innerProd (w_norm p.1) (fun e => (impl.S j e + s j : ℕ)) =
              Compression.innerProd (w_norm p.1) (fun e => (impl.S j e : ℝ) + (s j : ℝ)) := by
            simp only [Compression.innerProd, Nat.cast_add]
          rw [h1]
          have hsc1 : Compression.scalarCost (w_norm p.1) (fun j e => (impl.S j e : ℝ)) + 1 ≤
              ((M_nat + K₀ : ℕ) : ℝ) *
                (∑ i : N.I, yI p.2 i * d_met.distMat (N.demSrc i) (N.demDst i) + ε_pair) + 1 :=
            add_le_add_left hsc_le 1
          have hinner_sc : Compression.innerProd (w_norm p.1)
              (fun e => (impl.S j e : ℝ) + (s j : ℝ)) ≤
              Compression.scalarCost (w_norm p.1) (fun j e => (impl.S j e : ℝ)) + 1 := by
            dsimp only [s, F_sc]
            rw [hw_norm_sum p.1, div_one]
            simpa [Compression.scalarCost, Compression.innerProd] using hkj
          exact le_trans hinner_sc hsc1
        have hmul := mul_le_mul_of_nonneg_left hinner_norm (hL_w_pos p.1).le
        have hraw_eq : L_w p.1 *
            Compression.innerProd (w_norm p.1) (fun e => (impl.S j e + s j : ℕ)) =
            Compression.innerProd (w_raw p.1) (fun e => (impl.S j e + s j : ℕ)) := by
          simp only [Compression.innerProd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          dsimp only [w_norm]
          have hne := (hL_w_pos p.1).ne'
          field_simp [hne]
        have hL_eps : L_w p.1 * ε_pair = δ / 2 := by
          dsimp only [ε_pair]
          have hne := (hL_w_pos p.1).ne'
          field_simp [hne]
        have hrhs_eq : L_w p.1 * (((M_nat + K₀ : ℕ) : ℝ) *
              (∑ i : N.I, yI p.2 i * d_met.distMat (N.demSrc i) (N.demDst i) + ε_pair) + 1) =
            ((M_nat + K₀ : ℕ) : ℝ) *
              (L_w p.1 * ∑ i : N.I, yI p.2 i * d_met.distMat (N.demSrc i) (N.demDst i) +
                L_w p.1 * ε_pair) + L_w p.1 := by ring
        rw [hraw_eq, hrhs_eq, hL_eps] at hmul
        have hbase_step : L_w p.1 *
            ∑ i : N.I, yI p.2 i * d_met.distMat (N.demSrc i) (N.demDst i) + δ / 2 ≤ baseSlope := by
          dsimp only [baseSlope]
          linarith [hcauchy]
        have hmul2 : ((M_nat + K₀ : ℕ) : ℝ) *
              (L_w p.1 * ∑ i : N.I, yI p.2 i * d_met.distMat (N.demSrc i) (N.demDst i) + δ / 2) +
              L_w p.1 ≤
            ((M_nat + K₀ : ℕ) : ℝ) * baseSlope + L_w p.1 := by
          have h3 := mul_le_mul_of_nonneg_left hbase_step (Nat.cast_nonneg (M_nat + K₀))
          linarith
        exact le_trans hmul (le_trans hmul2 (hM_budget p.1))
      have hnorm_c : ∀ j : impl.ι,
          Compression.weightedNorm N.q (fun e => (impl.S j e + s j : ℕ)) ≤ (M_nat : ℝ) * B₀ := by
        intro j
        have hcoord : ∀ e : N.E, ((impl.S j e + s j : ℕ) : ℝ) ^ 2 / N.q e ≤
            ((M_nat : ℝ) * R₁ / δ) ^ 2 := by
          intro e
          have hpos_sq : 0 < Real.sqrt (N.q e) := Real.sqrt_pos.mpr (N.hq e)
          have hterm : (δ / Real.sqrt (N.q e)) * ((impl.S j e + s j : ℕ) : ℝ) ≤
              w_raw p.1 e * ((impl.S j e + s j : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            dsimp only [w_raw, vE]
            have h1 : δ * Real.sqrt (N.q e) ≤ centerE p.1 e + δ * Real.sqrt (N.q e) :=
              le_add_of_nonneg_left (hE0 p.1 e)
            have h2 := div_le_div_of_nonneg_right h1 (N.hq e).le
            refine le_trans (le_of_eq ?_) h2
            rw [div_eq_div_iff hpos_sq.ne' (N.hq e).ne', mul_assoc, Real.mul_self_sqrt (N.hq e).le]
          have hsum_le : w_raw p.1 e * ((impl.S j e + s j : ℕ) : ℝ) ≤
              Compression.innerProd (w_raw p.1) (fun e => (impl.S j e + s j : ℕ)) :=
            Finset.single_le_sum (f := fun e' => w_raw p.1 e' * ((impl.S j e' + s j : ℕ) : ℝ))
              (fun e' _ => mul_nonneg (hw_raw_pos p.1 e').le (Nat.cast_nonneg _))
              (Finset.mem_univ e)
          have hdiv : ((impl.S j e + s j : ℕ) : ℝ) / Real.sqrt (N.q e) ≤
              (M_nat : ℝ) * R₁ / δ := by
            have h3 := le_trans hterm (le_trans hsum_le (hcost j))
            have h3' : ((impl.S j e + s j : ℕ) : ℝ) / Real.sqrt (N.q e) * δ ≤ (M_nat : ℝ) * R₁ :=
              le_trans (le_of_eq (by ring)) h3
            exact (le_div_iff₀ hδ_pos).mpr h3'
          have hsq := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hpos_sq.le) hdiv 2
          rwa [div_pow, Real.sq_sqrt (N.hq e).le] at hsq
        have hsum : Compression.weightedNormSq N.q (fun e => (impl.S j e + s j : ℕ)) ≤
            nE * ((M_nat : ℝ) * R₁ / δ) ^ 2 := by
          calc
            Compression.weightedNormSq N.q (fun e => (impl.S j e + s j : ℕ))
                ≤ ∑ _ : N.E, ((M_nat : ℝ) * R₁ / δ) ^ 2 := Finset.sum_le_sum fun e _ => hcoord e
            _ = nE * ((M_nat : ℝ) * R₁ / δ) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc
          Compression.weightedNorm N.q (fun e => (impl.S j e + s j : ℕ))
              ≤ Real.sqrt (nE * ((M_nat : ℝ) * R₁ / δ) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = (M_nat : ℝ) * B₀ := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
                dsimp only [B₀]
                ring
      (⟨d_vec, impl, s, code, ⟨⟨hlen, hpf, fun j => ⟨hnorm_c j, hcost j⟩⟩⟩⟩ :
        Σ d_v : N.I → ℕ, Σ impl : WireImpl N d_v, Σ s : impl.ι → ℕ, Σ code : impl.ι → List Bool,
          PLift ((∀ j, (code j).length = s j) ∧
            (∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)) ∧
            (∀ j, Compression.weightedNorm N.q (fun e => (impl.S j e + s j : ℕ)) ≤
                (M_nat : ℝ) * B₀ ∧
              Compression.innerProd (w_raw p.1) (fun e => (impl.S j e + s j : ℕ)) ≤
                (M_nat : ℝ) * R₁)) )
    obtain ⟨⟨j₀, hj₀_ge1, hj₀_le⟩, h_all_j₀⟩ :=
      Compression.adaptive_complete_square_eq16 hM_pos hR₁₀ hR₁₂ hB₀_nonneg hR₂_sq
    obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ := h_all_j₀ j₀
    refine ⟨C₀, hC₀_nn, fun a => ?_⟩
    let m_a : ℝ := Compression.weightedNorm N.p (fun i => (a i : ℝ))
    have hm_a_nn : 0 ≤ m_a := Real.sqrt_nonneg _
    let x_a : N.I → ℝ := fun i => if m_a = 0 then 0 else (a i : ℝ) / m_a
    have hx_a_nn : ∀ i, 0 ≤ x_a i := fun i => by
      dsimp only [x_a]; split_ifs <;> positivity
    have hx_a_norm : Compression.weightedNorm N.p x_a ≤ 1 := by
      dsimp only [x_a]
      by_cases hm0 : m_a = 0
      · simp [hm0, Compression.weightedNorm, Compression.weightedNormSq]
      · have hpos : 0 < m_a := lt_of_le_of_ne hm_a_nn (Ne.symm hm0)
        simp only [hm0, ↓reduceIte]
        have hsq : Compression.weightedNormSq N.p (fun i => (a i : ℝ) / m_a) = 1 := by
          simp only [Compression.weightedNormSq]
          have h1 : (∑ i : N.I, ((a i : ℝ) / m_a) ^ 2 / N.p i) =
              Compression.weightedNormSq N.p (fun i => (a i : ℝ)) / m_a ^ 2 := by
            rw [Compression.weightedNormSq, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1]
          have hm_sq : m_a ^ 2 = Compression.weightedNormSq N.p (fun i => (a i : ℝ)) :=
            weightedNorm_sq N.p N.hp (fun i => (a i : ℝ))
          rw [← hm_sq, div_self (pow_ne_zero 2 hpos.ne')]
        rw [Compression.weightedNorm, hsq, Real.sqrt_one]
    obtain ⟨gI, hgI⟩ := hIcov x_a hx_a_nn hx_a_norm
    let pkg_of := fun gE : N.E → Fin KE => stepPkg (gE, gI)
    let d_a : N.I → ℕ := (pkg_of (fun _ => ⟨0, hKEpos⟩)).1
    have hd_a_eq : ∀ gE, (pkg_of gE).1 = d_a := fun gE => rfl
    let oracle : (v : N.E → ℕ) →
        Σ impl : WireImpl N d_a, Σ s : impl.ι → ℕ, Σ code : impl.ι → List Bool,
          PLift ((∀ j, (code j).length = s j) ∧
            (∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)) ∧
            (∀ j, Compression.weightedNorm N.q (fun e => (impl.S j e + s j : ℕ)) ≤
                (M_nat : ℝ) * B₀ ∧
              ∑ e : N.E, (v e : ℝ) * (impl.S j e + s j : ℕ) / N.q e ≤
                (M_nat : ℝ) * R₁ * Compression.weightedNorm N.q (fun e => (v e : ℝ)))) :=
      fun v =>
        let normV := Compression.weightedNorm N.q (fun e => (v e : ℝ))
        if hv0 : normV = 0 then
          let P := pkg_of (fun _ => ⟨0, hKEpos⟩)
          ⟨P.2.1, P.2.2.1, P.2.2.2.1, ⟨P.2.2.2.2.down.1, P.2.2.2.2.down.2.1, fun j => by
            refine ⟨(P.2.2.2.2.down.2.2 j).1, ?_⟩
            have hv_zero : ∀ e : N.E, v e = 0 := by
              intro e
              have hsq : Compression.weightedNormSq N.q (fun e => (v e : ℝ)) = 0 := by
                have h2 := congrArg (· ^ 2) hv0
                rw [zero_pow (by norm_num)] at h2
                dsimp only [normV] at h2
                rwa [weightedNorm_sq N.q N.hq] at h2
              have hle : ((v e : ℝ)) ^ 2 / N.q e ≤ 0 := hsq ▸
                Finset.single_le_sum (f := fun e' => ((v e' : ℝ)) ^ 2 / N.q e')
                  (fun e' _ => div_nonneg (sq_nonneg _) (N.hq e').le) (Finset.mem_univ e)
              have hnn : 0 ≤ ((v e : ℝ)) ^ 2 / N.q e := div_nonneg (sq_nonneg _) (N.hq e).le
              have heq0 : ((v e : ℝ)) ^ 2 / N.q e = 0 := le_antisymm hle hnn
              rw [div_eq_zero_iff] at heq0
              rcases heq0 with hsq0 | hq0
              · exact_mod_cast sq_eq_zero_iff.mp hsq0
              · exact absurd hq0 (N.hq e).ne'
            simp [hv_zero, Compression.weightedNorm, Compression.weightedNormSq]⟩⟩
        else
          have hnorm_pos : 0 < normV := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv0)
          let u : N.E → ℝ := fun e => (v e : ℝ) / normV
          have hu_nn : ∀ e, 0 ≤ u e := fun e => div_nonneg (Nat.cast_nonneg _) hnorm_pos.le
          have hu_norm : Compression.weightedNorm N.q u ≤ 1 := by
            have hsq : Compression.weightedNormSq N.q u = 1 := by
              simp only [Compression.weightedNormSq, u]
              have h1 : (∑ e : N.E, ((v e : ℝ) / normV) ^ 2 / N.q e) =
                  Compression.weightedNormSq N.q (fun e => (v e : ℝ)) / normV ^ 2 := by
                rw [Compression.weightedNormSq, Finset.sum_div]
                refine Finset.sum_congr rfl fun e _ => by ring
              have hnsq : normV ^ 2 = Compression.weightedNormSq N.q (fun e => (v e : ℝ)) :=
                weightedNorm_sq N.q N.hq (fun e => (v e : ℝ))
              rw [h1, ← hnsq, div_self (pow_ne_zero 2 hnorm_pos.ne')]
            rw [Compression.weightedNorm, hsq, Real.sqrt_one]
          let gE := (hEcov u hu_nn hu_norm).choose
          have hgE := (hEcov u hu_nn hu_norm).choose_spec
          let P := pkg_of gE
          ⟨P.2.1, P.2.2.1, P.2.2.2.1, ⟨P.2.2.2.2.down.1, P.2.2.2.2.down.2.1, fun j => by
            refine ⟨(P.2.2.2.2.down.2.2 j).1, ?_⟩
            have hsum_u : ∑ e : N.E, u e * ((P.2.1.S j e + P.2.2.1 j : ℕ) : ℝ) / N.q e ≤
                Compression.innerProd (w_raw gE) (fun e => (P.2.1.S j e + P.2.2.1 j : ℕ)) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have h1 : u e / N.q e ≤ w_raw gE e :=
                div_le_div_of_nonneg_right (hgE e) (N.hq e).le
              have h2 := mul_le_mul_of_nonneg_right h1
                (Nat.cast_nonneg (P.2.1.S j e + P.2.2.1 j))
              simpa [mul_div_assoc, mul_comm] using h2
            have hmul := mul_le_mul_of_nonneg_left
              (le_trans hsum_u (P.2.2.2.2.down.2.2 j).2) hnorm_pos.le
            have hlhs : normV * ∑ e : N.E, u e * ((P.2.1.S j e + P.2.2.1 j : ℕ) : ℝ) / N.q e =
                ∑ e : N.E, (v e : ℝ) * ((P.2.1.S j e + P.2.2.1 j : ℕ) : ℝ) / N.q e := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              dsimp only [u]
              have hne := hnorm_pos.ne'
              field_simp [hne]
            rw [hlhs] at hmul
            linarith⟩⟩
    let k_blk : ℕ := Nat.ceil (m_a / ((j₀ : ℝ) * (M_nat : ℝ)))
    let depth : ℕ := k_blk * j₀
    let T := buildAdaptiveTreeFromOracle oracle depth (fun _ => 0)
    have hT_obeys : AdaptiveTree.ObeysStepBound (M_nat : ℝ) R₁ B₀ (fun _ => 0) T :=
      buildAdaptiveTreeFromOracle_obeys oracle depth (fun _ => 0)
    have hle : ∀ i : N.I, a i ≤ depth * d_a i := by
      intro i
      by_cases hm0 : m_a = 0
      · have ha0 : a i = 0 := by
          have hsq : Compression.weightedNormSq N.p (fun i' => (a i' : ℝ)) = 0 := by
            have h2 := congrArg (· ^ 2) hm0
            rw [zero_pow (by norm_num)] at h2
            dsimp only [m_a] at h2
            rwa [weightedNorm_sq N.p N.hp] at h2
          have hle0 : ((a i : ℝ)) ^ 2 / N.p i ≤ 0 := hsq ▸
            Finset.single_le_sum (f := fun i' => ((a i' : ℝ)) ^ 2 / N.p i')
              (fun i' _ => div_nonneg (sq_nonneg _) (N.hp i').le) (Finset.mem_univ i)
          have hnn : 0 ≤ ((a i : ℝ)) ^ 2 / N.p i := div_nonneg (sq_nonneg _) (N.hp i).le
          have heq0 : ((a i : ℝ)) ^ 2 / N.p i = 0 := le_antisymm hle0 hnn
          rw [div_eq_zero_iff] at heq0
          rcases heq0 with hsq0 | hp0
          · exact_mod_cast sq_eq_zero_iff.mp hsq0
          · exact absurd hp0 (N.hp i).ne'
        simp [ha0]
      · have hm_pos : 0 < m_a := lt_of_le_of_ne hm_a_nn (Ne.symm hm0)
        have hax : (a i : ℝ) = m_a * x_a i := by
          dsimp only [x_a]
          rw [if_neg hm0, mul_div_cancel₀ _ hm_pos.ne']
        have hxy : x_a i ≤ yI gI i := hgI i
        have hjM_pos : (0 : ℝ) < (j₀ : ℝ) * (M_nat : ℝ) := by positivity
        have hk_ge : m_a ≤ (depth : ℝ) * (M_nat : ℝ) := by
          have hc := Nat.le_ceil (m_a / ((j₀ : ℝ) * (M_nat : ℝ)))
          have hmul := (div_le_iff₀ hjM_pos).mp hc
          have hcast : (depth : ℝ) = (k_blk : ℝ) * (j₀ : ℝ) := by simp [depth]
          rw [hcast]
          linarith
        have hd_ge : (M_nat : ℝ) * yI gI i ≤ (d_a i : ℝ) := Nat.le_ceil _
        have hreal : (a i : ℝ) ≤ (depth : ℝ) * (d_a i : ℝ) := by
          calc
            (a i : ℝ) = m_a * x_a i := hax
            _ ≤ m_a * yI gI i := mul_le_mul_of_nonneg_left hxy hm_a_nn
            _ ≤ ((depth : ℝ) * (M_nat : ℝ)) * yI gI i :=
                  mul_le_mul_of_nonneg_right hk_ge (hyI_nonneg gI i)
            _ = (depth : ℝ) * ((M_nat : ℝ) * yI gI i) := by ring
            _ ≤ (depth : ℝ) * (d_a i : ℝ) := mul_le_mul_of_nonneg_left hd_ge (Nat.cast_nonneg _)
        exact_mod_cast hreal
    have hbd : ∀ L : TreeLeaf T,
        Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
          H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + C₀ := by
      intro L
      have hnb := AdaptiveTree.norm_bound hM_pos hR₁₀ hB₀_nonneg T hT_obeys L
      have hbound_norm : Compression.weightedNorm N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
          R₂ * (m_a + (j₀ : ℝ) * (M_nat : ℝ)) := by
        by_cases hk0 : k_blk = 0
        · have hd0 : depth = 0 := by simp [depth, hk0]
          have h1 : (M_nat : ℝ) * ((depth : ℝ) * R₁ + B₀ * Real.sqrt depth) = 0 := by
            simp [hd0]
          have h2 : Compression.weightedNorm N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤ 0 :=
            h1 ▸ hnb
          exact le_trans h2 (mul_nonneg (le_trans hR₁₀ hR₁₂.le) (by positivity))
        · have hk1 : (1 : ℝ) ≤ (k_blk : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
          have hsqk : Real.sqrt (k_blk : ℝ) ≤ (k_blk : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith [hk1]
          have hdepth_cast : (depth : ℝ) = (k_blk : ℝ) * (j₀ : ℝ) := by simp [depth]
          have hsqrt : Real.sqrt (depth : ℝ) ≤ (k_blk : ℝ) * Real.sqrt (j₀ : ℝ) := by
            rw [hdepth_cast, Real.sqrt_mul (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_right hsqk (Real.sqrt_nonneg _)
          have hinner : (depth : ℝ) * R₁ + B₀ * Real.sqrt depth ≤
              (k_blk : ℝ) * ((j₀ : ℝ) * R₁ + B₀ * Real.sqrt j₀) := by
            have h1 : B₀ * Real.sqrt depth ≤ B₀ * ((k_blk : ℝ) * Real.sqrt j₀) :=
              mul_le_mul_of_nonneg_left hsqrt hB₀_nonneg
            rw [hdepth_cast] at h1 ⊢
            linarith
          have hstep1 : (M_nat : ℝ) * ((depth : ℝ) * R₁ + B₀ * Real.sqrt depth) ≤
              (k_blk : ℝ) * ((M_nat : ℝ) * ((j₀ : ℝ) * R₁ + B₀ * Real.sqrt j₀)) := by
            have hmul := mul_le_mul_of_nonneg_left hinner hM_pos.le
            linarith
          have hstep2 : (k_blk : ℝ) * ((M_nat : ℝ) * ((j₀ : ℝ) * R₁ + B₀ * Real.sqrt j₀)) ≤
              (k_blk : ℝ) * ((j₀ : ℝ) * (M_nat : ℝ) * R₂) :=
            mul_le_mul_of_nonneg_left hj₀_le (Nat.cast_nonneg _)
          have hk_upper : (k_blk : ℝ) < m_a / ((j₀ : ℝ) * (M_nat : ℝ)) + 1 :=
            Nat.ceil_lt_add_one (div_nonneg hm_a_nn (by positivity))
          have hjM_pos : (0 : ℝ) < (j₀ : ℝ) * (M_nat : ℝ) := by positivity
          have hk_mul : (k_blk : ℝ) * ((j₀ : ℝ) * (M_nat : ℝ)) ≤ m_a + (j₀ : ℝ) * (M_nat : ℝ) := by
            have hlt := mul_lt_mul_of_pos_right hk_upper hjM_pos
            rw [add_mul, div_mul_cancel₀ _ hjM_pos.ne', one_mul] at hlt
            exact hlt.le
          have hstep3 : (k_blk : ℝ) * ((j₀ : ℝ) * (M_nat : ℝ) * R₂) ≤
              R₂ * (m_a + (j₀ : ℝ) * (M_nat : ℝ)) := by
            have heq : (k_blk : ℝ) * ((j₀ : ℝ) * (M_nat : ℝ) * R₂) =
                R₂ * ((k_blk : ℝ) * ((j₀ : ℝ) * (M_nat : ℝ))) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_left hk_mul (le_trans hR₁₀ hR₁₂.le)
          exact le_trans hnb (le_trans hstep1 (le_trans hstep2 hstep3))
      have hsq : Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
          (R₂ * (m_a + (j₀ : ℝ) * (M_nat : ℝ))) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound_norm 2
        have hnn : 0 ≤ Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) :=
          Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (N.hq e).le
        rwa [Real.sq_sqrt hnn] at h1
      have hmsq : m_a ^ 2 = ∑ i : N.I, (a i : ℝ) ^ 2 / N.p i :=
        weightedNorm_sq N.p N.hp (fun i => (a i : ℝ))
      have hfin := hC₀_bd m_a hm_a_nn
      rw [hmsq] at hfin
      exact le_trans hsq hfin
    exact ⟨adaptiveTree_to_outerRealization T hle hbd⟩
  · refine ⟨0, le_rfl, fun a => ?_⟩
    have hle : ∀ i : N.I, a i ≤ 0 * (0 : ℕ) := fun i => (not_nonempty_iff.mp hI).elim i
    have hbd : ∀ L : TreeLeaf (AdaptiveTree.leaf (N := N) (d := fun _ => 0)),
        Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
          H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + 0 := by
      intro L
      cases L
      have hz : (fun e => (TreeLeaf.totalWidths
          (@TreeLeaf.leaf N (fun _ => 0)) e : ℝ)) = 0 := by
        funext e
        simp [TreeLeaf.totalWidths, TreeLeaf.selCode, TreeLeaf.payWidths]
      rw [hz]
      have h0 : Compression.weightedNormSq N.q (0 : N.E → ℝ) = 0 := by
        simp [Compression.weightedNormSq]
      rw [h0]
      have : IsEmpty N.I := not_nonempty_iff.mp hI
      simp
    exact ⟨adaptiveTree_to_outerRealization AdaptiveTree.leaf hle hbd⟩

/-! ### §2: Six-Site Replacement (`H = 31 / 16`) and Degree-`D` Matrix Replacement `(17)` -/

/-- Six-site supply-demand network (`compression.md` §2): vertices `{A,B,C,D,M,N}`,
8 supply edges `{AC,BC,AM,BN,CM,CN,DM,DN}`, and 2 demand pairs `{AB,CD}`. -/
noncomputable def six_site_net : WireNetworkSpec where
  V := Fin 6
  E := Fin 8
  I := Fin 2
  supSrc := ![0, 1, 0, 1, 2, 2, 3, 3]
  supDst := ![2, 2, 4, 5, 4, 5, 4, 5]
  demSrc := ![0, 2]
  demDst := ![1, 3]
  q := ![(16 / 31) * (1 / 2), (16 / 31) * (1 / 2),
         (16 / 31) * (1 / 4), (16 / 31) * (1 / 4),
         (16 / 31) * (5 / 6), (16 / 31) * (5 / 6),
         (16 / 31) * 1, (16 / 31) * 1]
  hq e := by fin_cases e <;> norm_num
  p := ![1 / 3, 1]
  hp i := by fin_cases i <;> norm_num
  nonemptyE := ⟨0⟩
  connected S hS hSu := by
    by_cases h2 : (2 : Fin 6) ∈ S
    · by_cases h0 : (0 : Fin 6) ∈ S
      · by_cases h1 : (1 : Fin 6) ∈ S
        · by_cases h4 : (4 : Fin 6) ∈ S
          · by_cases h5 : (5 : Fin 6) ∈ S
            · have h3 : (3 : Fin 6) ∉ S := by
                intro h3
                apply hSu
                ext x
                simp only [Finset.mem_univ, iff_true]
                fin_cases x <;> assumption
              exact ⟨6, Or.inr ⟨h4, h3⟩⟩
            · exact ⟨5, Or.inl ⟨h2, h5⟩⟩
          · exact ⟨4, Or.inl ⟨h2, h4⟩⟩
        · exact ⟨1, Or.inr ⟨h2, h1⟩⟩
      · exact ⟨0, Or.inr ⟨h2, h0⟩⟩
    · by_cases h0 : (0 : Fin 6) ∈ S
      · exact ⟨0, Or.inl ⟨h0, h2⟩⟩
      · by_cases h1 : (1 : Fin 6) ∈ S
        · exact ⟨1, Or.inl ⟨h1, h2⟩⟩
        · by_cases h4 : (4 : Fin 6) ∈ S
          · exact ⟨4, Or.inr ⟨h4, h2⟩⟩
          · by_cases h5 : (5 : Fin 6) ∈ S
            · exact ⟨5, Or.inr ⟨h5, h2⟩⟩
            · obtain ⟨x, hx⟩ := hS
              have h3 : (3 : Fin 6) ∈ S := by
                fin_cases x
                · exact absurd hx h0
                · exact absurd hx h1
                · exact absurd hx h2
                · exact hx
                · exact absurd hx h4
                · exact absurd hx h5
              exact ⟨6, Or.inl ⟨h3, h4⟩⟩

/-- Admissible inequality `(15)` with `H = 31 / 16` on `six_site_net` via
`Compression.six_site_cat0_bound_31_16`. -/
theorem six_site_cat0_admissible_15 (hgeom : WireGeometryAssumptions six_site_net) :
    AdmissibleIneq15 six_site_net (31 / 16) := by
  intro d hadm
  obtain ⟨T, emb, hemb⟩ := hgeom.embedTestSpace d hadm
  let c0 : Compression.Cat0GeodesicSpace T.Carrier := geomToCompCat0 T.cat0
  let emb' : Fin 6 → T.Carrier := emb
  let d0 : Fin 6 → Fin 6 → ℝ := fun u v => d.distMat u v
  have h6 := @Compression.six_site_cat0_bound_31_16 T.Carrier c0
    (emb' 0) (emb' 1) (emb' 2) (emb' 3) (emb' 4) (emb' 5)
  have hd : ∀ u v : Fin 6,
      @dist T.Carrier
        (@Compression.Cat0GeodesicSpace.toPseudoMetricSpace T.Carrier c0).toDist
        (emb' u) (emb' v) = d0 u v := fun u v => hemb u v
  simp only [hd] at h6
  have hI : (∑ i : six_site_net.I, six_site_net.p i *
        d.distMat (six_site_net.demSrc i) (six_site_net.demDst i) ^ 2) =
      ∑ i : Fin 2, six_site_net.p i *
        d0 (six_site_net.demSrc i) (six_site_net.demDst i) ^ 2 :=
    Fintype.sum_equiv (Equiv.refl (Fin 2)) _ _ fun _ => rfl
  have hE : (∑ e : six_site_net.E, six_site_net.q e *
        d.distMat (six_site_net.supSrc e) (six_site_net.supDst e) ^ 2) =
      ∑ e : Fin 8, six_site_net.q e *
        d0 (six_site_net.supSrc e) (six_site_net.supDst e) ^ 2 :=
    Fintype.sum_equiv (Equiv.refl (Fin 8)) _ _ fun _ => rfl
  rw [hI, hE]
  simp only [six_site_net, Fin.sum_univ_two, Fin.sum_univ_eight, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have he : ∀ u v : Fin 6, d0 v u = d0 u v := fun u v => d.symm v u
  linarith [h6, he 0 1, he 2 3, he 0 2, he 1 2, he 0 4, he 1 5, he 2 4, he 2 5, he 3 4, he 3 5]

/-- `compression.md` §2: Finite adaptive `F_2` outer realization `(16)` on `six_site_net`
at `H' = 63 / 32`. -/
theorem six_site_realization_eq16 (hgeom : WireGeometryAssumptions six_site_net) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ a : six_site_net.I → ℕ, Nonempty (OuterWireRealization six_site_net a (63 / 32) C₀) :=
  compression_s1_adaptive_realization_eq16 six_site_net hgeom (by norm_num) (by norm_num)
    (six_site_cat0_admissible_15 hgeom)

/-- Degree-`D` comparison network (`compression.md` §2): `D` vertices, multiplicity-`G.adjCount i j`
directed supply edges with unit weights `q = 1`, and all ordered pairs `Fin D × Fin D` with
unit demand weights `p = 1`. -/
noncomputable def deg4_matrix_net {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) :
    WireNetworkSpec where
  V := Fin D
  E := { a : Fin D × Fin D × Fin 4 // a.2.2.val < G.adjCount a.1 a.2.1 }
  I := Fin D × Fin D
  supSrc e := e.1.1
  supDst e := e.1.2.1
  demSrc p := p.1
  demDst p := p.2
  q _ := 1
  hq _ := by norm_num
  p _ := 1
  hp _ := by norm_num
  nonemptyE := by
    have hsum : ∑ j : Fin D, G.adjCount ⟨0, hD⟩ j = 4 := G.row_sum_four ⟨0, hD⟩
    have hex : ∃ j : Fin D, 0 < G.adjCount ⟨0, hD⟩ j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin D, G.adjCount ⟨0, hD⟩ j = 0 :=
        Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
      omega
    obtain ⟨j, hj⟩ := hex
    exact ⟨⟨(⟨0, hD⟩, j, ⟨0, by norm_num⟩), hj⟩⟩
  connected S hS hSu := by
    obtain ⟨i, hiS, j, hjS, hij⟩ := G.connected S hS hSu
    exact ⟨⟨(i, j, ⟨0, by norm_num⟩), hij⟩, Or.inl ⟨hiS, hjS⟩⟩

/-- Sum over the supply edges of `deg4_matrix_net G hD` equals the `G.adjCount`-weighted sum. -/
lemma deg4_matrix_edge_sum {D : ℕ} (G : Deg4Graph D) (hD : 0 < D) (f : Fin D → Fin D → ℝ) :
    ∑ e : (deg4_matrix_net G hD).E,
        f ((deg4_matrix_net G hD).supSrc e) ((deg4_matrix_net G hD).supDst e) =
      ∑ i : Fin D, ∑ j : Fin D, (G.adjCount i j : ℝ) * f i j := by
  classical
  let S_E : Finset (Fin D × Fin D × Fin 4) :=
    Finset.univ.filter fun a : Fin D × Fin D × Fin 4 => a.2.2.val < G.adjCount a.1 a.2.1
  let eqE : (deg4_matrix_net G hD).E ≃ S_E :=
    { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_eq : (∑ e : (deg4_matrix_net G hD).E,
        f ((deg4_matrix_net G hD).supSrc e) ((deg4_matrix_net G hD).supDst e)) =
      ∑ a : S_E, f a.1.1 a.1.2.1 :=
    Fintype.sum_equiv eqE _ _ (fun _ => rfl)
  rw [h_eq, Finset.sum_coe_sort S_E (fun a => f a.1 a.2.1)]
  have hprod : ∑ a ∈ S_E, f a.1 a.2.1 =
      ∑ i : Fin D, ∑ j : Fin D, ∑ r : Fin 4,
        if r.val < G.adjCount i j then f i j else 0 := by
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hprod]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hle4 : G.adjCount i j ≤ 4 := by
    calc
      G.adjCount i j ≤ ∑ j' : Fin D, G.adjCount i j' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = 4 := G.row_sum_four i
  have hcard : (Finset.univ.filter fun r : Fin 4 => r.val < G.adjCount i j).card =
      G.adjCount i j := by
    let S : Finset (Fin 4) := Finset.univ.filter fun r : Fin 4 => r.val < G.adjCount i j
    have hmap : S.image (Fin.val) = Finset.range (G.adjCount i j) := by
      ext m
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hle4⟩, hm, rfl⟩
    have hinj : Set.InjOn Fin.val (S : Set (Fin 4)) := fun a _ b _ h => Fin.ext h
    rw [← Finset.card_image_of_injOn hinj, hmap, Finset.card_range]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]

/-- Admissible inequality `(15)` with `H = Γ * D / 4` on `deg4_matrix_net G hD`. -/
theorem deg4_matrix_admissible_15 {D : ℕ} (G : Deg4Graph D) (hD : 0 < D)
    {Γ : ℝ} (hΓ : 0 < Γ)
    (hcomp : ∀ (T : TestSpace) (x : Fin D → T.Carrier),
      independentPairVar T x ≤ Γ * G.energy T x)
    (hgeom : WireGeometryAssumptions (deg4_matrix_net G hD)) :
    AdmissibleIneq15 (deg4_matrix_net G hD) (Γ * (D : ℝ) / 4) := by
  intro d hadm
  obtain ⟨T, emb, hemb⟩ := hgeom.embedTestSpace d hadm
  let emb' : Fin D → T.Carrier := emb
  let d0 : Fin D → Fin D → ℝ := fun i j => d.distMat i j
  have hemb' : ∀ i j : Fin D,
      @dist T.Carrier T.cat0.toPseudoMetricSpace.toDist (emb' i) (emb' j) = d0 i j :=
    fun i j => hemb i j
  have hc := hcomp T emb'
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD_ne0 : D ≠ 0 := hD.ne'
  have hD_real_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  have hind : independentPairVar T emb' =
      (∑ i : Fin D, ∑ j : Fin D, d0 i j ^ 2) / ((D : ℝ) ^ 2) := by
    simp only [independentPairVar, hD_ne0, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hemb' i j]
  have hener : G.energy T emb' =
      (∑ i : Fin D, ∑ j : Fin D, ((G.adjCount i j : ℝ) / 4) * d0 i j ^ 2) / (D : ℝ) := by
    simp only [Deg4Graph.energy, Deg4Graph.kernel, hD_ne0, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hemb' i j]
  rw [hind, hener] at hc
  have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg (D : ℝ))
  have hlhs : ((∑ i : Fin D, ∑ j : Fin D, d0 i j ^ 2) / (D : ℝ) ^ 2) * (D : ℝ) ^ 2 =
      ∑ p : (deg4_matrix_net G hD).I, (deg4_matrix_net G hD).p p *
        d.distMat ((deg4_matrix_net G hD).demSrc p) ((deg4_matrix_net G hD).demDst p) ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD_real_ne)]
    rw [show (∑ i : Fin D, ∑ j : Fin D, d0 i j ^ 2) =
        ∑ p : Fin D × Fin D, d0 p.1 p.2 ^ 2 from
      (Fintype.sum_prod_type (fun p : Fin D × Fin D => d0 p.1 p.2 ^ 2)).symm]
    refine (Fintype.sum_equiv (Equiv.refl (Fin D × Fin D)) _ _ fun p => ?_).symm
    simp [deg4_matrix_net, d0]
  have hrhs : (Γ * ((∑ i : Fin D, ∑ j : Fin D,
        ((G.adjCount i j : ℝ) / 4) * d0 i j ^ 2) / (D : ℝ))) * (D : ℝ) ^ 2 =
      (Γ * (D : ℝ) / 4) * ∑ e : (deg4_matrix_net G hD).E,
        (deg4_matrix_net G hD).q e *
          d.distMat ((deg4_matrix_net G hD).supSrc e) ((deg4_matrix_net G hD).supDst e) ^ 2 := by
    have hes := deg4_matrix_edge_sum G hD (fun i j => d0 i j ^ 2)
    have hq1 : ∑ e : (deg4_matrix_net G hD).E, (deg4_matrix_net G hD).q e *
          d.distMat ((deg4_matrix_net G hD).supSrc e) ((deg4_matrix_net G hD).supDst e) ^ 2 =
        ∑ i : Fin D, ∑ j : Fin D, (G.adjCount i j : ℝ) * d0 i j ^ 2 := by
      rw [← hes]
      refine Finset.sum_congr rfl fun e _ => ?_
      change (1 : ℝ) * d0 ((deg4_matrix_net G hD).supSrc e)
          ((deg4_matrix_net G hD).supDst e) ^ 2 = _
      rw [one_mul]
    rw [hq1]
    have hdiv : (∑ i : Fin D, ∑ j : Fin D, ((G.adjCount i j : ℝ) / 4) * d0 i j ^ 2) =
        (∑ i : Fin D, ∑ j : Fin D, (G.adjCount i j : ℝ) * d0 i j ^ 2) / 4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiv]
    field_simp [hD_real_ne]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- `compression.md` §2 `(17)`: Finite adaptive `F_2` outer realization on `deg4_matrix_net G hD`
at `H' = Γ * D / 2`. -/
theorem deg4_matrix_realization_eq17 {D : ℕ} (G : Deg4Graph D) (hD : 0 < D)
    {Γ : ℝ} (hΓ : 0 < Γ)
    (hcomp : ∀ (T : TestSpace) (x : Fin D → T.Carrier),
      independentPairVar T x ≤ Γ * G.energy T x)
    (hgeom : WireGeometryAssumptions (deg4_matrix_net G hD)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ a : (deg4_matrix_net G hD).I → ℕ,
        Nonempty (OuterWireRealization (deg4_matrix_net G hD) a (Γ * (D : ℝ) / 2) C₀) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hH0 : 0 ≤ Γ * (D : ℝ) / 4 := by positivity
  have hHH' : Γ * (D : ℝ) / 4 < Γ * (D : ℝ) / 2 := by
    have : 0 < Γ * (D : ℝ) := mul_pos hΓ hD_pos
    linarith
  exact compression_s1_adaptive_realization_eq16 (deg4_matrix_net G hD) hgeom hH0 hHH'
    (deg4_matrix_admissible_15 G hD hΓ hcomp hgeom)

/-- `compression.md` §2: Degree-`D` stub pairing for two copies padded to uniform degree `63`
(with `D ≥ 4` and deficits `d' v ∈ [47, 63]`) via `Compression.deficit_stub_pairing_valid`. -/
theorem deg4_two_copies_padded_63 {D m : ℕ} (hD : 4 ≤ D) (d' : Fin D → ℕ)
    (hd : ∀ v : Fin D, 47 ≤ d' v ∧ d' v ≤ 63) (hsum : ∑ v : Fin D, d' v = 2 * m) :
    ∃ L : List (Fin D),
      L.length = 2 * m ∧
      (∀ v : Fin D, L.count v = d' v) ∧
      ∀ i : ℕ, (hi : i + m < L.length) → L[i]'(by omega) ≠ L[i + m]'hi := by
  have htriv := Compression.deficit_stub_pairing_valid (D := 1) (m := 0) (fun _ => 0)
    (by simp) (fun _ => le_rfl)
  have hmax : ∀ v : Fin D, d' v ≤ m := htriv.2.2.2 d' hD hd hsum
  have hp := Compression.deficit_stub_pairing_valid d' hsum hmax
  refine ⟨Compression.deficitStubList d', hp.1, hp.2.1, fun i hi => ?_⟩
  have hilt : i < m := by omega
  have hi1 : i < (Compression.deficitStubList d').length := by omega
  exact hp.2.2.1 ⟨i, hilt⟩ hi1 hi

/-! ### §§3–5: Base Graphs, Wire Energy, `2d + 1` Coloring, `F_2` Split, `126 / 127` Contraction -/

/-- Base loopless multigraph wire network for `compression.md` §§3–6 with bounded vertex degree. -/
structure BaseGraphNetwork where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  E : Type
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  src : E → V
  dst : E → V
  loopless : ∀ e : E, src e ≠ dst e
  w : E → ℕ
  p : E → ℝ
  hp : ∀ e : E, 0 < p e
  d : ℕ
  deg_le : ∀ v : V, (Finset.univ.filter fun e : E => src e = v ∨ dst e = v).card ≤ d

attribute [instance] BaseGraphNetwork.fintypeV BaseGraphNetwork.decEqV
attribute [instance] BaseGraphNetwork.fintypeE BaseGraphNetwork.decEqE

/-- Quadratic weighted wire energy `L_c = ∑ e, w(e)^2 / p(e)` (`compression.md` §3). -/
noncomputable def BaseGraphNetwork.wireEnergy (G : BaseGraphNetwork) : ℝ :=
  ∑ e : G.E, (G.w e : ℝ) ^ 2 / G.p e

lemma BaseGraphNetwork.wireEnergy_nonneg (G : BaseGraphNetwork) : 0 ≤ G.wireEnergy :=
  Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (G.hp e).le

/-- Cauchy-Schwarz wire-energy concatenation bound via
`Compression.wire_energy_cauchy_and_concat`. -/
theorem wire_energy_concat_bound {ι : Type*} [Fintype ι] (p b : ι → ℝ)
    (hp : ∀ i : ι, 0 < p i) (hsum : 0 < ∑ i : ι, p i) :
    (∑ i : ι, b i) ^ 2 / (∑ i : ι, p i) ≤ ∑ i : ι, b i ^ 2 / p i :=
  (Compression.wire_energy_cauchy_and_concat (ι := ι)).2 p b hp hsum

/-- Uniform-weight wire energy bound when `∑ f, 1` fits unit `p` via
`Compression.wire_energy_cauchy_and_concat`. -/
theorem wire_energy_uniform_bound {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p)
    (hcard : (Fintype.card ι : ℝ) * p = 1) (b : ι → ℝ) :
    (∑ f : ι, b f) ^ 2 ≤ Compression.wireEnergy p b :=
  (Compression.wire_energy_cauchy_and_concat (ι := ι)).1 p b hp hcard

/-- Nearly equal split energy bound via `Compression.nearly_equal_split_sq_sum`. -/
theorem nearly_equal_split_energy (b l : ℕ) (hl : 1 ≤ l) :
    (∑ i : Fin l, Compression.nearlyEqualSplit b l i = b) ∧
    (∑ i : Fin l, ((Compression.nearlyEqualSplit b l i : ℝ)) ^ 2 ≤
      (b : ℝ) ^ 2 / (l : ℝ) + (l : ℝ) / 4) :=
  ⟨(Compression.nearly_equal_split_sq_sum hl).1,
   (Compression.nearly_equal_split_sq_sum hl).2.2⟩

/-- `compression.md` §3: Greedy `(2d + 1)` edge coloring of any loopless multigraph of degree `≤ d`,
separating all edges sharing an endpoint. -/
theorem greedy_2d_plus_1_coloring (G : BaseGraphNetwork) :
    ∃ col : G.E → Fin (2 * G.d + 1),
      ∀ e₁ e₂ : G.E, e₁ ≠ e₂ →
        (G.src e₁ = G.src e₂ ∨ G.src e₁ = G.dst e₂ ∨
         G.dst e₁ = G.src e₂ ∨ G.dst e₁ = G.dst e₂) →
        col e₁ ≠ col e₂ := by
  classical
  let adj : G.E → G.E → Prop := fun e₁ e₂ =>
    G.src e₁ = G.src e₂ ∨ G.src e₁ = G.dst e₂ ∨ G.dst e₁ = G.src e₂ ∨ G.dst e₁ = G.dst e₂
  have hadj_sym : ∀ e₁ e₂, adj e₁ e₂ → adj e₂ e₁ := by
    intro e₁ e₂ h
    rcases h with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inr h.symm))
  have hS : ∀ S : Finset G.E, ∃ col : G.E → Fin (2 * G.d + 1),
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → adj e₁ e₂ → col e₁ ≠ col e₂ := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert e S he ih =>
      obtain ⟨col, hcol⟩ := ih
      let S_adj : Finset G.E := S.filter fun e' => adj e e'
      let incSrc : Finset G.E :=
        (Finset.univ.filter fun e' : G.E => G.src e' = G.src e ∨ G.dst e' = G.src e).erase e
      let incDst : Finset G.E :=
        (Finset.univ.filter fun e' : G.E => G.src e' = G.dst e ∨ G.dst e' = G.dst e).erase e
      have hsub : S_adj ⊆ incSrc ∪ incDst := by
        intro e' he'
        rw [Finset.mem_filter] at he'
        rcases he' with ⟨he'S, hadj⟩
        have hne : e' ≠ e := fun h => he (h ▸ he'S)
        rw [Finset.mem_union]
        rcases hadj with h | h | h | h
        · exact Or.inl (Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h.symm⟩⟩)
        · exact Or.inl (Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h.symm⟩⟩)
        · exact Or.inr (Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h.symm⟩⟩)
        · exact Or.inr (Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h.symm⟩⟩)
      have he_src : e ∈ Finset.univ.filter fun e' : G.E =>
          G.src e' = G.src e ∨ G.dst e' = G.src e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      have he_dst : e ∈ Finset.univ.filter fun e' : G.E =>
          G.src e' = G.dst e ∨ G.dst e' = G.dst e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
      have hd_pos : 1 ≤ G.d :=
        le_trans (Finset.card_pos.mpr ⟨e, he_src⟩) (G.deg_le (G.src e))
      have hc1 : incSrc.card ≤ G.d - 1 := by
        have h1 : incSrc.card = (Finset.univ.filter fun e' : G.E =>
            G.src e' = G.src e ∨ G.dst e' = G.src e).card - 1 :=
          Finset.card_erase_of_mem he_src
        have h2 := G.deg_le (G.src e)
        omega
      have hc2 : incDst.card ≤ G.d - 1 := by
        have h1 : incDst.card = (Finset.univ.filter fun e' : G.E =>
            G.src e' = G.dst e ∨ G.dst e' = G.dst e).card - 1 :=
          Finset.card_erase_of_mem he_dst
        have h2 := G.deg_le (G.dst e)
        omega
      have hcard_adj : (S_adj.image col).card < 2 * G.d + 1 := by
        calc
          (S_adj.image col).card ≤ S_adj.card := Finset.card_image_le
          _ ≤ (incSrc ∪ incDst).card := Finset.card_le_card hsub
          _ ≤ incSrc.card + incDst.card := Finset.card_union_le _ _
          _ ≤ (G.d - 1) + (G.d - 1) := Nat.add_le_add hc1 hc2
          _ < 2 * G.d + 1 := by omega
      have hfree : (Finset.univ \ S_adj.image col).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub_u : Finset.univ ⊆ S_adj.image col := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub_u
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨c, hc⟩ := hfree
      have hc_not : c ∉ S_adj.image col := (Finset.mem_sdiff.mp hc).2
      refine ⟨Function.update col e c, ?_⟩
      intro e₁ he₁ e₂ he₂ hne hadj12
      rcases Finset.mem_insert.mp he₁ with rfl | h1S <;>
        rcases Finset.mem_insert.mp he₂ with rfl | h2S
      · exact absurd rfl hne
      · have hne2 : e₂ ≠ e₁ := hne.symm
        rw [Function.update_self, Function.update_of_ne hne2]
        intro heq
        exact hc_not (Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨h2S, hadj12⟩, heq.symm⟩)
      · rw [Function.update_of_ne hne, Function.update_self]
        intro heq
        exact hc_not (Finset.mem_image.mpr
          ⟨e₁, Finset.mem_filter.mpr ⟨h1S, hadj_sym e₁ e₂ hadj12⟩, heq⟩)
      · have hne1 : e₁ ≠ e := fun h => he (h ▸ h1S)
        have hne2 : e₂ ≠ e := fun h => he (h ▸ h2S)
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hcol e₁ h1S e₂ h2S hne hadj12
  obtain ⟨col, hcol⟩ := hS Finset.univ
  exact ⟨col, fun e₁ e₂ hne hadj => hcol e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _) hne hadj⟩

/-- `compression.md` §4: Pairwise `1/4`-equidistribution of distinct nonzero `F_2` linear forms
used to split thick/thin parity masks. -/
theorem f2_thick_thin_split {k : ℕ} (a₁ a₂ τ : Fin k → ZMod 2)
    (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (hne : a₁ ≠ a₂) (b₁ b₂ : ZMod 2) :
    4 * (Finset.univ.filter (fun u : Fin k → ZMod 2 =>
      (∑ i : Fin k, a₁ i * u i = b₁) ∧
      (∑ i : Fin k, a₂ i * (u i + τ i) = b₂))).card = 2 ^ k := by
  simpa [Compression.f2Dot] using
    Compression.f2_linear_forms_balanced_pairs a₁ a₂ τ h1 h2 hne b₁ b₂

/-- `compression.md` §4–5: Greedy additive tag offset assignment avoiding `2d(d+1)` self
conflicts and `(d+1)^2` pairwise conflicts when `2d((d+1)+(d+1)^2) < |Tag|`. -/
theorem greedy_tag_offsets {n d : ℕ} {Tag : Type*} [AddCommGroup Tag] [Fintype Tag]
    (nbrs : Fin n → Finset (Fin n)) (hirr : ∀ x : Fin n, x ∉ nbrs x)
    (hsym : ∀ x y : Fin n, y ∈ nbrs x → x ∈ nbrs y)
    (selfForb : Fin n → Finset Tag) (pairForb : Fin n → Fin n → Finset Tag)
    (hpairsym : ∀ x y : Fin n, pairForb x y = pairForb y x)
    (hdeg : ∀ x : Fin n, (nbrs x).card ≤ 2 * d)
    (hself : ∀ x : Fin n, (selfForb x).card ≤ 2 * d * (d + 1))
    (hpair : ∀ x y : Fin n, (pairForb x y).card ≤ (d + 1) ^ 2)
    (hTag : 2 * d * ((d + 1) + (d + 1) ^ 2) < Fintype.card Tag) :
    ∃ phi : Fin n → Tag,
      (∀ x : Fin n, phi x ∉ selfForb x) ∧
      (∀ x y : Fin n, y ∈ nbrs x → phi x + phi y ∉ pairForb x y) := by
  have hpos : 0 < Fintype.card Tag := lt_of_le_of_lt (Nat.zero_le _) hTag
  have htriv := Compression.greedy_tag_offset_existence (n := n) (d := d) (Tag := Tag)
    (fun _ => ∅) (by simp) (by simp) (fun _ => ∅) (fun _ _ => ∅) (fun _ _ => rfl)
    (fun _ => by simpa using hpos)
  have hcard := htriv.2 nbrs selfForb pairForb hdeg hself hpair hTag
  exact (Compression.greedy_tag_offset_existence (d := d) nbrs hirr hsym selfForb pairForb
    hpairsym hcard).1

/-- Endpoint assignments on all supply wires of a `BaseGraphNetwork`. -/
abbrev SupOnBase (G : BaseGraphNetwork) : Type :=
  (e : G.E) → (Fin (G.w e) → ZMod 2) × (Fin (G.w e) → ZMod 2)

/-- Shared supply assignment putting identical bits on both ends of each base edge. -/
def sharedSupOnBase {G : BaseGraphNetwork}
    (s : (e : G.E) → Fin (G.w e) → ZMod 2) : SupOnBase G :=
  fun e => (s e, s e)

/-- Exact `(18)` local-factor contraction partition of `demEqProd N₀ a` into an indexed family
of loopless `BaseGraphNetwork` states with vertex-local `ZMod 2` predicates. -/
structure ContractionStep (N₀ : WireNetworkSpec) (a : N₀.I → ℕ) where
  Index : Type
  [fintypeIndex : Fintype Index]
  [decEqIndex : DecidableEq Index]
  graph : Index → BaseGraphNetwork
  host : (ι : Index) → N₀.V → (graph ι).V
  host_inj : ∀ ι : Index, Function.Injective (host ι)
  F : (ι : Index) → (graph ι).V → DemAssign N₀ a → SupOnBase (graph ι) → ZMod 2
  localDem : ∀ ι v u₁ w₁ u₂ w₂ s,
    (∀ i, host ι (N₀.demSrc i) = v → u₁ i = u₂ i) →
    (∀ i, host ι (N₀.demDst i) = v → w₁ i = w₂ i) →
    F ι v (u₁, w₁) s = F ι v (u₂, w₂) s
  localSup : ∀ ι v de s₁ s₂,
    (∀ e, (graph ι).src e = v → (s₁ e).1 = (s₂ e).1) →
    (∀ e, (graph ι).dst e = v → (s₁ e).2 = (s₂ e).2) →
    F ι v de s₁ = F ι v de s₂
  exact : ∀ u w : (i : N₀.I) → Fin (a i) → ZMod 2,
    demEqProd N₀ a u w =
      ∑ ι : Index, ∑ s : ((e : (graph ι).E) → Fin ((graph ι).w e) → ZMod 2),
        ∏ v : (graph ι).V, F ι v (u, w) (sharedSupOnBase s)

attribute [instance] ContractionStep.fintypeIndex ContractionStep.decEqIndex

/-- Convert an `OuterWireRealization N₀ a H' C₀` into a loopless `ContractionStep N₀ a`
by absorbing any self-loop supply edges locally into vertex factors, preserving `(18)` and
bounding `wireEnergy` by `H' * ∑ i, (a i)^2 / N₀.p i + C₀`. -/
noncomputable def OuterWireRealization.toContractionStep {N₀ : WireNetworkSpec}
    {a : N₀.I → ℕ} {H' C₀ : ℝ} (R : OuterWireRealization N₀ a H' C₀) :
    Σ cs : ContractionStep N₀ a,
      PLift (∀ ι : cs.Index,
        (cs.graph ι).wireEnergy ≤ H' * (∑ i : N₀.I, (a i : ℝ) ^ 2 / N₀.p i) + C₀) := by
  classical
  let nonloopE := { e : N₀.E // N₀.supSrc e ≠ N₀.supDst e }
  let loopE := { e : N₀.E // N₀.supSrc e = N₀.supDst e }
  let baseOf : R.admitted → BaseGraphNetwork := fun ι =>
    { V := N₀.V
      E := nonloopE
      src := fun e => N₀.supSrc e.1
      dst := fun e => N₀.supDst e.1
      loopless := fun e => e.2
      w := fun e => ι.1.1 + ι.1.2 e.1
      p := fun e => N₀.q e.1
      hp := fun e => N₀.hq e.1
      d := Fintype.card nonloopE
      deg_le := fun _ => Finset.card_filter_le _ _ }
  let combineSup : (ι : R.admitted) → SupOnBase (baseOf ι) →
      ((e : loopE) → Fin (ι.1.1 + ι.1.2 e.1) → ZMod 2) →
      SupAssign N₀ (fun e => ι.1.1 + ι.1.2 e) :=
    fun ι snl sl e =>
      if h : N₀.supSrc e ≠ N₀.supDst e then snl ⟨e, h⟩
      else
        let he : N₀.supSrc e = N₀.supDst e := not_not.mp h
        (sl ⟨e, he⟩, sl ⟨e, he⟩)
  let F_base : (ι : R.admitted) → N₀.V → DemAssign N₀ a → SupOnBase (baseOf ι) → ZMod 2 :=
    fun ι v de snl =>
      ∑ slv : ((e : { e : loopE // N₀.supSrc e.1 = v }) →
          Fin (ι.1.1 + ι.1.2 e.1.1) → ZMod 2),
        let sl : (e : loopE) → Fin (ι.1.1 + ι.1.2 e.1) → ZMod 2 := fun e =>
          if hv : N₀.supSrc e.1 = v then slv ⟨e, hv⟩ else fun _ => 0
        R.K ι.1 v de (combineSup ι snl sl)
  let cs : ContractionStep N₀ a :=
    { Index := R.admitted
      graph := baseOf
      host := fun _ v => v
      host_inj := fun _ _ _ h => h
      F := F_base
      localDem := fun ι v u₁ w₁ u₂ w₂ s hu hw => by
        dsimp only [F_base]
        refine Finset.sum_congr rfl fun slv _ => ?_
        exact R.localDem ι.1 v u₁ w₁ u₂ w₂ _ hu hw
      localSup := fun ι v de s₁ s₂ hs hd => by
        dsimp only [F_base]
        refine Finset.sum_congr rfl fun slv _ => ?_
        apply R.localSup
        · intro e he
          dsimp only [combineSup]
          by_cases hnl : N₀.supSrc e ≠ N₀.supDst e
          · rw [dif_pos hnl, dif_pos hnl]
            exact hs ⟨e, hnl⟩ he
          · rw [dif_neg hnl, dif_neg hnl]
        · intro e he
          dsimp only [combineSup]
          by_cases hnl : N₀.supSrc e ≠ N₀.supDst e
          · rw [dif_pos hnl, dif_pos hnl]
            exact hd ⟨e, hnl⟩ he
          · rw [dif_neg hnl, dif_neg hnl]
      exact := fun u w => by
        rw [R.exact u w, ← Finset.sum_coe_sort R.admitted]
        refine Finset.sum_congr rfl fun ι _ => ?_
        let eLoop : ((e : loopE) → Fin (ι.1.1 + ι.1.2 e.1) → ZMod 2) ≃
            ((v : N₀.V) → (e : { e : loopE // N₀.supSrc e.1 = v }) →
              Fin (ι.1.1 + ι.1.2 e.1.1) → ZMod 2) :=
          { toFun := fun sl v e => sl e.1
            invFun := fun slv e => slv (N₀.supSrc e.1) ⟨e, rfl⟩
            left_inv := fun sl => rfl
            right_inv := fun slv => funext fun v => funext fun e => by
              rcases e with ⟨e, hv⟩
              subst hv
              rfl }
        let eSplit : ((e : N₀.E) → Fin (ι.1.1 + ι.1.2 e) → ZMod 2) ≃
            ((e : nonloopE) → Fin (ι.1.1 + ι.1.2 e.1) → ZMod 2) ×
            ((v : N₀.V) → (e : { e : loopE // N₀.supSrc e.1 = v }) →
              Fin (ι.1.1 + ι.1.2 e.1.1) → ZMod 2) :=
          { toFun := fun s => (fun e => s e.1, fun v e => s e.1.1)
            invFun := fun p e =>
              if h : N₀.supSrc e ≠ N₀.supDst e then p.1 ⟨e, h⟩
              else p.2 (N₀.supSrc e) ⟨⟨e, not_not.mp h⟩, rfl⟩
            left_inv := fun s => funext fun e => by
              by_cases h : N₀.supSrc e ≠ N₀.supDst e <;> simp [h]
            right_inv := fun p => Prod.ext
              (funext fun ⟨e, he⟩ => dif_pos he)
              (funext fun v => funext fun ⟨⟨e, he⟩, hv⟩ => by
                have hne : ¬ (N₀.supSrc e ≠ N₀.supDst e) := not_not.mpr he
                dsimp only
                rw [dif_neg hne]
                subst hv
                rfl) }
        rw [Fintype.sum_equiv eSplit _ (fun p =>
          ∏ v : N₀.V,
            let sl : (e : loopE) → Fin (ι.1.1 + ι.1.2 e.1) → ZMod 2 := fun e =>
              p.2 (N₀.supSrc e.1) ⟨e, rfl⟩
            R.K ι.1 v (u, w) (combineSup ι (sharedSupOnBase p.1) sl))]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun snl _ => ?_
          rw [Fintype.prod_sum (fun (v : N₀.V)
              (slv : (e : { e : loopE // N₀.supSrc e.1 = v }) →
                Fin (ι.1.1 + ι.1.2 e.1.1) → ZMod 2) =>
            let sl : (e : loopE) → Fin (ι.1.1 + ι.1.2 e.1) → ZMod 2 := fun e =>
              if hv : N₀.supSrc e.1 = v then slv ⟨e, hv⟩ else fun _ => 0
            R.K ι.1 v (u, w) (combineSup ι (sharedSupOnBase snl) sl))]
          refine Finset.sum_congr rfl fun slv _ => ?_
          refine Finset.prod_congr rfl fun v _ => ?_
          apply R.localSup
          · intro e he
            dsimp only [combineSup, sharedSupOnBase]
            by_cases hnl : N₀.supSrc e ≠ N₀.supDst e
            · rw [dif_pos hnl, dif_pos hnl]
            · rw [dif_neg hnl, dif_neg hnl]
              dsimp only
              rw [dif_pos he]
              have hEqv : ∀ (v' : N₀.V) (hv' : N₀.supSrc e = v'),
                  slv (N₀.supSrc e) ⟨⟨e, not_not.mp hnl⟩, rfl⟩ =
                    slv v' ⟨⟨e, not_not.mp hnl⟩, hv'⟩ := fun v' hv' => by subst hv'; rfl
              exact hEqv v he
          · intro e he
            dsimp only [combineSup, sharedSupOnBase]
            by_cases hnl : N₀.supSrc e ≠ N₀.supDst e
            · rw [dif_pos hnl, dif_pos hnl]
            · have he_loop : N₀.supSrc e = N₀.supDst e := not_not.mp hnl
              have hsrc_v : N₀.supSrc e = v := he_loop.trans he
              rw [dif_neg hnl, dif_neg hnl]
              dsimp only
              rw [dif_pos hsrc_v]
              have hEqv : ∀ (v' : N₀.V) (hv' : N₀.supSrc e = v'),
                  slv (N₀.supSrc e) ⟨⟨e, not_not.mp hnl⟩, rfl⟩ =
                    slv v' ⟨⟨e, not_not.mp hnl⟩, hv'⟩ := fun v' hv' => by subst hv'; rfl
              exact hEqv v hsrc_v
        · intro s
          refine Finset.prod_congr rfl fun v _ => ?_
          apply R.localSup
          · intro e _; dsimp only [eSplit, combineSup, sharedSupOnBase]; split_ifs <;> rfl
          · intro e _; dsimp only [eSplit, combineSup, sharedSupOnBase]; split_ifs <;> rfl }
  refine ⟨cs, ⟨fun ι => ?_⟩⟩
  have hsub : (baseOf ι).wireEnergy ≤
      Compression.weightedNormSq N₀.q (fun e => (ι.1.1 + ι.1.2 e : ℝ)) := by
    let S_nl : Finset N₀.E := Finset.univ.filter fun e : N₀.E => N₀.supSrc e ≠ N₀.supDst e
    let eqNL : (baseOf ι).E ≃ S_nl :=
      { toFun := fun e => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
        invFun := fun e => ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h_eq : (baseOf ι).wireEnergy =
        ∑ e : S_nl, ((ι.1.1 + ι.1.2 e.1 : ℕ) : ℝ) ^ 2 / N₀.q e.1 :=
      Fintype.sum_equiv eqNL _ _ fun _ => rfl
    rw [h_eq, Finset.sum_coe_sort S_nl (fun e => ((ι.1.1 + ι.1.2 e : ℕ) : ℝ) ^ 2 / N₀.q e),
      Compression.weightedNormSq]
    simp only [Nat.cast_add]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun e _ _ => div_nonneg (sq_nonneg _) (N₀.hq e).le
  exact le_trans hsub (R.energy_bound ι.1 ι.2)

/-- `compression.md` §5: Exact single-step `126 / 127` packing contraction and parallel-arc
quantized energy split bound via `Compression.packing_contraction_126_127`. -/
theorem six_site_packing_step :
    (Compression.rho0 = 126 / 127) ∧
    (∀ {Lc E_sup S₁ S₂ Lc_new err₁ err₂ : ℝ},
      E_sup ≤ (63 / 32 : ℝ) * Lc + err₁ → S₁ + S₂ = E_sup →
      Lc_new ≤ min S₁ S₂ / (1 - 1 / 128 : ℝ) + err₂ →
      Lc_new ≤ Compression.rho0 * Lc + (64 / 127 : ℝ) * err₁ + err₂) ∧
    (∀ {l_e v : ℕ} {p q_e p' ζ : ℝ},
      1 ≤ l_e → 0 < p → 0 < q_e → 0 < p' → ζ < 1 →
      (1 - ζ) * (p * q_e) ≤ (l_e : ℝ) * p' →
      ∑ i : Fin l_e, ((Compression.nearlyEqualSplit v l_e i : ℝ)) ^ 2 / p' ≤
        (v : ℝ) ^ 2 / ((1 - ζ) * p * q_e) + (l_e : ℝ) / (4 * p')) :=
  Compression.packing_contraction_126_127

/-- Quantized six-site edge-pair replacement energy bound on a `BaseGraphNetwork`:
given `b₁, b₂` on a pair of base edges, `six_site_realization_eq16` (`H' = 63 / 32`, `C₀`),
nearly equal parallel-arc splits of multiplicity `l e ≥ 1`, and balanced thick/thin split
`S₁ + S₂ = E_sup`, the new wire energy satisfies
`Lc_new ≤ (126 / 127) * Lc + (64 / 127) * err₁ + err₂`. -/
theorem six_site_quantized_step_energy
    {Lc E_sup S₁ S₂ Lc_new err₁ err₂ : ℝ}
    (hEsup : E_sup ≤ (63 / 32 : ℝ) * Lc + err₁)
    (hSsum : S₁ + S₂ = E_sup)
    (hnew : Lc_new ≤ min S₁ S₂ / (1 - 1 / 128 : ℝ) + err₂) :
    Lc_new ≤ (126 / 127 : ℝ) * Lc + (64 / 127 : ℝ) * err₁ + err₂ := by
  have ⟨hrho, hpack, _⟩ := six_site_packing_step
  rw [← hrho]
  exact hpack hEsup hSsum hnew

/-! ### §§6–7: Degree-`D` Restoration, `s_0`-Block Step, and `t`-Block Iteration `(18)`–`(19)` -/

/-- Convenience constructor building `WireGeometryAssumptions N` from `GeometryBridgeProp`
and the `geometry.md` §1 dual claim on `N`. -/
theorem wireGeometryAssumptions_of_bridge {N : WireNetworkSpec}
    (hbridge : GeometryBridgeProp)
    (hdual : ∀ (w : N.E → ℝ) (x : N.I → ℝ),
      (∀ e, 0 ≤ w e) → (∑ e : N.E, w e = 1) → (∀ i, 0 ≤ x i) →
      ∃ d : AdmissibleWireMetric N.V, WireAdmissible N d ∧
        (∀ e : N.E, d.distMat (N.supSrc e) (N.supDst e) ≤ w e) ∧
        ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
          ∃ (dem : N.I → ℕ) (impl : WireImpl N dem),
            (∀ i : N.I, (m : ℝ) * x i ≤ (dem i : ℝ)) ∧
            Compression.scalarCost w (fun j e => (impl.S j e : ℝ)) ≤
              (m : ℝ) * (∑ i : N.I, x i * d.distMat (N.demSrc i) (N.demDst i) + ε)) :
    WireGeometryAssumptions N where
  embedTestSpace d _ := hbridge.1 N.V d
  dualClaim := hdual

/-- `compression.md` §6: Degree-`D` restoration overhead constant `C_* = d₀ * (1 + 2 * K_*)`
with `d₀ = 64`. -/
noncomputable def restorationConstant (Kstar : ℝ) : ℝ :=
  (64 : ℝ) * (1 + 2 * Kstar)

lemma restorationConstant_pos {Kstar : ℝ} (hK : 0 ≤ Kstar) :
    0 < restorationConstant Kstar := by
  dsimp only [restorationConstant]
  positivity

/-- `compression.md` §6: Single `s₀`-step block restoration inequality.
If `s₀` packing steps contract `L_mid` by `rho0 ^ s₀` with additive error `err_s₀`,
and degree-`D` restoration maps `Lc` to `L_mid ≤ C_* * Lc + err_mid` with
`C_* * rho0 ^ s₀ ≤ 1 / 4`, then `L_next ≤ Lc / 4 + (rho0 ^ s₀ * err_mid + err_s₀)`. -/
theorem degD_restoration_step {Cstar Lc L_mid L_next err_mid err_s₀ : ℝ} {s₀ : ℕ}
    (_hC_nn : 0 ≤ Cstar) (hLc_nn : 0 ≤ Lc)
    (hdec : Cstar * Compression.rho0 ^ s₀ ≤ 1 / 4)
    (hmid : L_mid ≤ Cstar * Lc + err_mid)
    (hpack : L_next ≤ Compression.rho0 ^ s₀ * L_mid + err_s₀) :
    L_next ≤ Lc / 4 + (Compression.rho0 ^ s₀ * err_mid + err_s₀) := by
  have hrho_nn : 0 ≤ Compression.rho0 := by
    rw [six_site_packing_step.1]
    norm_num
  have hpow_nn : 0 ≤ Compression.rho0 ^ s₀ := pow_nonneg hrho_nn s₀
  have h1 : Compression.rho0 ^ s₀ * L_mid ≤
      (Cstar * Compression.rho0 ^ s₀) * Lc + Compression.rho0 ^ s₀ * err_mid := by
    have hmul := mul_le_mul_of_nonneg_left hmid hpow_nn
    linarith
  have h2 : (Cstar * Compression.rho0 ^ s₀) * Lc ≤ (1 / 4 : ℝ) * Lc :=
    mul_le_mul_of_nonneg_right hdec hLc_nn
  have h3 : (1 / 4 : ℝ) * Lc = Lc / 4 := by ring
  linarith

/-- `compression.md` §7: Choosing `s₀ ≥ 1` such that `C_* * ρ₀^{s₀} ≤ 1 / 4` via
`Compression.block_iteration_geometric_decay_eq19`. -/
theorem s₀_block_step {Cstar : ℝ} (hCstar : 0 < Cstar) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ Cstar * Compression.rho0 ^ s₀ ≤ 1 / 4 :=
  Compression.block_iteration_geometric_decay_eq19.1 Cstar hCstar

/-- `compression.md` §7 `(19)`: Geometric decay across `t` blocks of `s₀` steps each,
yielding `√(Lc t) ≤ 2⁻¹^t P₀ (d₀ W₀ + √(4 c / (1 - 4 / κ^2)))` via
`Compression.block_iteration_geometric_decay_eq19`. -/
theorem t_block_iteration {P₀ κ c d₀ W₀ : ℝ} (Lc : ℕ → ℝ)
    (hP₀ : 0 ≤ P₀) (hκ : 2 < κ) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hW₀ : 0 ≤ W₀)
    (hnn : ∀ i : ℕ, 0 ≤ Lc i)
    (hstep : ∀ i : ℕ, Lc (i + 1) ≤ Lc i / 4 + c * (P₀ / κ ^ i) ^ 2)
    (hinit : Lc 0 ≤ (P₀ * d₀ * W₀) ^ 2) :
    ∀ t : ℕ, Real.sqrt (Lc t) ≤
      (2 : ℝ)⁻¹ ^ t * P₀ * (d₀ * W₀ + Real.sqrt (4 * c / (1 - 4 / κ ^ 2))) :=
  (Compression.block_iteration_geometric_decay_eq19.2 Lc hP₀ hκ hc hd₀ hW₀ hnn hstep).2.2 hinit

/-- `compression.md` §7 `(18)` & `Diag` parity contradiction hook via
`Compression.contraction_partition_exact_and_diag_contradiction`. -/
theorem contraction_partition_eq18_and_diag_hook
    {V W I Z : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype Z]
    [DecidableEq V] [DecidableEq W]
    {Arg : V → Type*} [∀ v, Fintype (Arg v)]
    (F : (v : V) → Arg v → ZMod 2) (π : I → V → W)
    (K : (ι : I) → (w : W) → ((v : {v : V // π ι v = w}) → Arg v.val) → Z → ZMod 2)
    (EqProd : ((v : V) → Arg v) → ZMod 2)
    (hEq : ∀ a, EqProd a = ∑ ι : I, ∑ z : Z, ∏ w : W, K ι w (fun v => a v.val) z) :
    (∑ a : (v : V) → Arg v, (∏ v : V, F v (a v)) * EqProd a =
      ∑ ι : I, ∑ z : Z, ∏ w : W, ∑ a_w : (v : {v : V // π ι v = w}) → Arg v.val,
        (∏ v : {v : V // π ι v = w}, F v.val (a_w v)) * K ι w a_w z) ∧
    (∀ Z_eval Z_comp : ZMod 2, Z_eval = 1 + Z_comp → Z_comp = Z_eval → False) :=
  Compression.contraction_partition_exact_and_diag_contradiction F π K EqProd hEq

/-- Top-level `compression.md` §§1–7 bridge theorem:
From `Superlinear.ComparisonFamily` and `WireGeometryAssumptions`, for any minimum degree bound
`D₀`, contraction factor `κ > 2`, and per-step overhead `K_* ≥ 0`, we obtain:
1. A degree-4 comparison graph `G : Deg4Graph D` (`D = 2^k ≥ max D₀ 4`, constant `Γ > 0`);
2. A degree-`D` `ContractionStep (deg4_matrix_net G hD) a` for every demand profile `a`
   satisfying `(17)`–`(18)` (`Lc 0 ≤ (Γ * D / 2) ∑ a^2 + C₀`);
3. Validated two-copy degree-`63` stub pairing (`Compression.deficit_stub_pairing_valid`);
4. Single-step `126 / 127` six-site packing contraction and `s₀`-step block restoration
   (`C_* * ρ₀^{s₀} ≤ 1 / 4`, `d₀ = 64`);
5. For any `s₀`-block trajectory `Lc : ℕ → ℝ` starting at `Lc 0 ≤ (P₀ * 64 * W₀)^2`,
   the exact `(19)` geometric decay bound `√(Lc t) ≤ 2⁻¹^t P₀ (64 W₀ + √(4 c / (1 - 4/κ^2)))`
   ready for `Diag`. -/
theorem compression_t_block_contraction_from_comparison_family
    (hcomp : ComparisonFamily)
    (hgeom : ∀ N : WireNetworkSpec, WireGeometryAssumptions N)
    (D₀ : ℕ) {κ Kstar c_err : ℝ} (hκ : 2 < κ) (hKstar : 0 ≤ Kstar) (hc_err : 0 ≤ c_err) :
    ∃ (Γ : ℝ) (k D : ℕ) (hD : 0 < D) (G : Deg4Graph D) (C₀ Cstar : ℝ) (s₀ : ℕ),
      0 < Γ ∧ D = 2 ^ k ∧ max D₀ 4 ≤ D ∧ 0 ≤ C₀ ∧
      0 < Cstar ∧ 1 ≤ s₀ ∧ Cstar * Compression.rho0 ^ s₀ ≤ 1 / 4 ∧
      (∀ (a : (deg4_matrix_net G hD).I → ℕ),
        ∃ cs : ContractionStep (deg4_matrix_net G hD) a,
          ∀ ι : cs.Index,
            (cs.graph ι).wireEnergy ≤
              (Γ * (D : ℝ) / 2) * (∑ i : (deg4_matrix_net G hD).I, (a i : ℝ) ^ 2) + C₀) ∧
      (∀ {m : ℕ} (d' : Fin D → ℕ),
        (∀ v : Fin D, 47 ≤ d' v ∧ d' v ≤ 63) → ∑ v : Fin D, d' v = 2 * m →
        ∃ L : List (Fin D), L.length = 2 * m ∧ (∀ v : Fin D, L.count v = d' v) ∧
          ∀ i : ℕ, (hi : i + m < L.length) → L[i]'(by omega) ≠ L[i + m]'hi) ∧
      (∀ {P₀ W₀ : ℝ} (Lc : ℕ → ℝ),
        0 ≤ P₀ → 0 ≤ W₀ → (∀ i : ℕ, 0 ≤ Lc i) →
        (∀ i : ℕ, Lc (i + 1) ≤ Lc i / 4 + c_err * (P₀ / κ ^ i) ^ 2) →
        Lc 0 ≤ (P₀ * 64 * W₀) ^ 2 →
        ∀ t : ℕ, Real.sqrt (Lc t) ≤
          (2 : ℝ)⁻¹ ^ t * P₀ * (64 * W₀ + Real.sqrt (4 * c_err / (1 - 4 / κ ^ 2)))) := by
  obtain ⟨Γ, hΓ, hG⟩ := hcomp
  obtain ⟨k, hkD, G, hEG⟩ := hG (max D₀ 4)
  let D : ℕ := 2 ^ k
  have hD4 : 4 ≤ D := le_trans (le_max_right D₀ 4) hkD
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) hD4
  obtain ⟨C₀, hC₀, hreal⟩ := deg4_matrix_realization_eq17 G hD hΓ hEG (hgeom (deg4_matrix_net G hD))
  let Cstar : ℝ := restorationConstant Kstar
  have hCstar : 0 < Cstar := restorationConstant_pos hKstar
  obtain ⟨s₀, hs₀, hs₀_dec⟩ := s₀_block_step hCstar
  refine ⟨Γ, k, D, hD, G, C₀, Cstar, s₀, hΓ, rfl, hkD, hC₀, hCstar, hs₀, hs₀_dec, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨R⟩ := hreal a
    obtain ⟨cs, ⟨hcs⟩⟩ := R.toContractionStep
    refine ⟨cs, fun ι => ?_⟩
    have hp1 : ∀ i : (deg4_matrix_net G hD).I, (deg4_matrix_net G hD).p i = 1 := fun _ => rfl
    have hDcast : (D : ℝ) = (2 : ℝ) ^ k := by dsimp [D]; norm_cast
    simpa [hp1, hDcast] using hcs ι
  · intro m d' hd hsum
    exact deg4_two_copies_padded_63 hD4 d' hd hsum
  · intro P₀ W₀ Lc hP₀ hW₀ hnn hstep hinit t
    exact t_block_iteration Lc hP₀ hκ hc_err (by norm_num) hW₀ hnn hstep hinit t

end CompressionBridge
end Superlinear
