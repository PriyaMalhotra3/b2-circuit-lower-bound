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

public import Superlinear.CompressionBridge.LaneLocalCircuits
public import Superlinear.CompressionBridge.SymProgOps

/-!
# Compact Symbolic Factors Under Slice-Wired Local Data (`compression.md §8`)

* `SymFactors sh F lib trie`: local factor families of shape `sh` represented by `SymbolicTermProg`s
  sharing `(lib, trie)` under AND-semantics (`parityAnd`).
* `SymWiredLocalData D lib trie`: a local-kernel move `D : LocalData sh sh'` whose local sums `T`
  are bit-encoded, whose argument maps are piecewise-contiguous `SliceMap`s, and whose kernels are
  `SymbolicTermProg`s wired by `SliceMap`s.
* `SymWiredLocalData.applySym` and `SymWiredLocalData.comp`: applying moves to `SymFactors` via
  `SymbolicTermProg.conjSym` and composing wired moves via `SliceMap.comp`, with explicit bounds on
  `ops.length`, `numHid`, and slice counts.
* Instances for `LocalData.id`, `ofEquiv`, `mergeLocal`, `coarsenLocal`, `refineLocal`,
  `flipLocal`, `padZeroLocal`, `dropZeroLocal`, `toLaneLocal`, and a generic `substLocal`
  constructor.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Shared library/trie invariants, empty kernel, and hidden-selector condition -/

/-- Well-formedness of a shared library and prefix trie. -/
def LibTrieOK (lib : List TermCircuit) (trie : List PrefixTrieNode) : Prop :=
  (∀ c ∈ lib, c.WellFormed ∧ c.numHid = 0) ∧
    (∀ node ∈ trie, match node with
      | .leaf cktIdx => cktIdx < lib.length
      | .branch zIdx oIdx => zIdx < trie.length ∧ oIdx < trie.length)

theorem SymbolicTermProg.WellFormed.libTrieOK {p : SymbolicTermProg} (h : p.WellFormed) :
    LibTrieOK p.lib p.trie :=
  ⟨h.1, h.2.1⟩

/-- Empty-ops program (constant `true` / parity `1`) over a shared `(lib, trie)`. -/
def emptySymProg (n : ℕ) (lib : List TermCircuit) (trie : List PrefixTrieNode) :
    SymbolicTermProg where
  numIn := n
  numHid := 0
  lib := lib
  trie := trie
  ops := []

theorem emptySymProg_wellFormed {n : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (h : LibTrieOK lib trie) : (emptySymProg n lib trie).WellFormed :=
  ⟨h.1, h.2, fun _ hop => by simp [emptySymProg] at hop⟩

theorem emptySymProg_parityAnd (n : ℕ) (lib : List TermCircuit) (trie : List PrefixTrieNode)
    (x : Fin n → Bool) : (emptySymProg n lib trie).parityAnd x = 1 := by
  unfold SymbolicTermProg.parityAnd SymbolicTermProg.evalAnd
  simp only [emptySymProg, List.all_nil, ↓reduceIte]
  exact Fintype.sum_unique _

/-- An op's `s1Repeat` selector (if nonempty) lies in the hidden-bit region `[nIn, nIn + nHid)`. -/
def SymOp.SelHid (nIn nHid : ℕ) : SymOp → Prop
  | .repeatBlock .. => True
  | .s1Repeat _ selOff selLen _ _ =>
    selLen = 0 ∨ (nIn ≤ selOff ∧ selOff + selLen ≤ nIn + nHid)

theorem SymOp.SelHid.selIn {σ : SliceMap} {nIn nHid : ℕ} {op : SymOp}
    (h : op.SelHid nIn nHid) : op.SelIn σ nIn nHid := by
  cases op with
  | repeatBlock => trivial
  | s1Repeat =>
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem SymOp.remap_argsLen (μ : SliceMap) (op : SymOp) :
    ∀ op' ∈ op.remap μ, op'.argsLen = op.argsLen := by
  cases op with
  | repeatBlock count isXor cktIdx args =>
    intro op' hop'
    simp only [SymOp.remap, List.mem_map] at hop'
    obtain ⟨pc, _, rfl⟩ := hop'
    simp [SymOp.argsLen, SliceMap.remapArgs]
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    intro op' hop'
    simp only [SymOp.remap, List.mem_map] at hop'
    obtain ⟨pc, _, rfl⟩ := hop'
    simp [SymOp.argsLen, SliceMap.remapArgs]

theorem SymOp.remap_isAnd_selHid {σ : SliceMap} {nIn nHid N τ hOff H : ℕ}
    (hσ : σ.InputMap nIn (N + τ)) (hH : hOff + nHid ≤ H) (op : SymOp)
    (hand : op.IsAnd) (hsel : op.SelHid nIn nHid) :
    ∀ op' ∈ op.remap (σ.withHid nIn nHid (N + τ + hOff)), op'.IsAnd ∧ op'.SelHid N (τ + H) := by
  cases op with
  | repeatBlock count isXor cktIdx args =>
    intro op' hop'
    simp only [SymOp.remap, List.mem_map] at hop'
    obtain ⟨pc, _, rfl⟩ := hop'
    exact ⟨hand, trivial⟩
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    intro op' hop'
    simp only [SymOp.remap, List.mem_map] at hop'
    obtain ⟨pc, _, rfl⟩ := hop'
    refine ⟨trivial, ?_⟩
    rcases hsel with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · by_cases hpos : selLen = 0
      · exact Or.inl hpos
      · right
        rw [SliceMap.withHid_apply_ge hσ nHid (N + τ + hOff) h1 (by omega)]
        omega

theorem conjSym_wellFormed_of_libTrieOK (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {k : ℕ} (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap)
    (hlt : LibTrieOK lib trie) (hlib : ∀ i, (p i).lib = lib ∧ (p i).trie = trie)
    (hσ : ∀ i, (σ i).InputMap (p i).numIn (N + τ)) (hwf : ∀ i, (p i).WellFormed)
    (hsel : ∀ i, ∀ op ∈ (p i).ops, op.SelIn (σ i) (p i).numIn (p i).numHid) :
    (SymbolicTermProg.conjSym N τ lib trie p σ).WellFormed :=
  ⟨hlt.1, hlt.2, conjSymOps_wellFormed N τ lib trie _ k p σ 0 hlib hσ hwf hsel (by omega)⟩

theorem conjSymOps_isAnd_selHid (N τ : ℕ) (H : ℕ) : ∀ (k : ℕ) (p : Fin k → SymbolicTermProg)
    (σ : Fin k → SliceMap) (hOff : ℕ), (∀ i, (σ i).InputMap (p i).numIn (N + τ)) →
    (∀ i, ∀ op ∈ (p i).ops, op.IsAnd ∧ op.SelHid (p i).numIn (p i).numHid) →
    hOff + ∑ i, (p i).numHid ≤ H →
    ∀ op ∈ conjSymOps N τ k p σ hOff, op.IsAnd ∧ op.SelHid N (τ + H)
  | 0, _, _, _, _, _, _, op, hop => by simp [conjSymOps] at hop
  | k + 1, p, σ, hOff, hσ, hops, hH, op, hop => by
    rw [Fin.sum_univ_succ] at hH
    rw [conjSymOps, List.mem_append, List.mem_flatMap] at hop
    rcases hop with ⟨op0, hop0, hop⟩ | hop
    · exact SymOp.remap_isAnd_selHid (hσ 0) (by omega) op0 (hops 0 op0 hop0).1
        (hops 0 op0 hop0).2 op hop
    · exact conjSymOps_isAnd_selHid N τ H k (fun i => p i.succ) (fun i => σ i.succ)
        (hOff + (p 0).numHid) (fun i => hσ i.succ) (fun i => hops i.succ) (by omega) op hop

theorem conjSymOps_argsLen_le (N τ A : ℕ) : ∀ (k : ℕ) (p : Fin k → SymbolicTermProg)
    (σ : Fin k → SliceMap) (hOff : ℕ), (∀ i, ∀ op ∈ (p i).ops, op.argsLen ≤ A) →
    ∀ op ∈ conjSymOps N τ k p σ hOff, op.argsLen ≤ A
  | 0, _, _, _, _, op, hop => by simp [conjSymOps] at hop
  | k + 1, p, σ, hOff, hA, op, hop => by
    rw [conjSymOps, List.mem_append, List.mem_flatMap] at hop
    rcases hop with ⟨op0, hop0, hop⟩ | hop
    · rw [SymOp.remap_argsLen _ op0 op hop]
      exact hA 0 op0 hop0
    · exact conjSymOps_argsLen_le N τ A k (fun i => p i.succ) (fun i => σ i.succ)
        (hOff + (p 0).numHid) (fun i => hA i.succ) op hop

/-! ### Fintype-indexed conjunction of symbolic programs -/

/-- `SymbolicTermProg.conjSym` over a finite index type (reindexed through `Fintype.equivFin`). -/
noncomputable def SymbolicTermProg.conjSymF (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {ι : Type} [Fintype ι] (p : ι → SymbolicTermProg)
    (σ : ι → SliceMap) : SymbolicTermProg :=
  SymbolicTermProg.conjSym N τ lib trie (fun i => p ((Fintype.equivFin ι).symm i))
    (fun i => σ ((Fintype.equivFin ι).symm i))

section conjSymF

variable (N τ : ℕ) (lib : List TermCircuit) (trie : List PrefixTrieNode) {ι : Type} [Fintype ι]
  (p : ι → SymbolicTermProg) (σ : ι → SliceMap)

theorem SymbolicTermProg.conjSymF_numIn :
    (SymbolicTermProg.conjSymF N τ lib trie p σ).numIn = N := rfl

theorem SymbolicTermProg.conjSymF_numHid :
    (SymbolicTermProg.conjSymF N τ lib trie p σ).numHid = τ + ∑ i, (p i).numHid := by
  change τ + ∑ i, (p ((Fintype.equivFin ι).symm i)).numHid = _
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => (p i).numHid)]

theorem SymbolicTermProg.conjSymF_lib :
    (SymbolicTermProg.conjSymF N τ lib trie p σ).lib = lib := rfl

theorem SymbolicTermProg.conjSymF_trie :
    (SymbolicTermProg.conjSymF N τ lib trie p σ).trie = trie := rfl

theorem SymbolicTermProg.conjSymF_wellFormed (hlt : LibTrieOK lib trie)
    (hlib : ∀ i, (p i).lib = lib ∧ (p i).trie = trie)
    (hσ : ∀ i, (σ i).InputMap (p i).numIn (N + τ)) (hwf : ∀ i, (p i).WellFormed)
    (hsel : ∀ i, ∀ op ∈ (p i).ops, op.SelIn (σ i) (p i).numIn (p i).numHid) :
    (SymbolicTermProg.conjSymF N τ lib trie p σ).WellFormed :=
  conjSym_wellFormed_of_libTrieOK N τ lib trie _ _ hlt (fun _ => hlib _) (fun _ => hσ _)
    (fun _ => hwf _) (fun _ => hsel _)

theorem SymbolicTermProg.conjSymF_selHid (hσ : ∀ i, (σ i).InputMap (p i).numIn (N + τ))
    (hops : ∀ i, ∀ op ∈ (p i).ops, op.IsAnd ∧ op.SelHid (p i).numIn (p i).numHid) :
    ∀ op ∈ (SymbolicTermProg.conjSymF N τ lib trie p σ).ops,
      op.IsAnd ∧ op.SelHid (SymbolicTermProg.conjSymF N τ lib trie p σ).numIn
        (SymbolicTermProg.conjSymF N τ lib trie p σ).numHid :=
  conjSymOps_isAnd_selHid N τ
    (∑ i : Fin (Fintype.card ι), (p ((Fintype.equivFin ι).symm i)).numHid) _ _ _ 0
    (fun _ => hσ _) (fun _ => hops _) (Nat.zero_add _).le

theorem SymbolicTermProg.conjSymF_parityAnd
    (hlib : ∀ i, (p i).lib = lib ∧ (p i).trie = trie)
    (hσ : ∀ i, (σ i).InputMap (p i).numIn (N + τ)) (hwf : ∀ i, (p i).WellFormed)
    (hops : ∀ i, ∀ op ∈ (p i).ops, op.IsAnd ∧ op.SelIn (σ i) (p i).numIn (p i).numHid)
    (x : Fin N → Bool) :
    (SymbolicTermProg.conjSymF N τ lib trie p σ).parityAnd x =
      ∑ t : Fin τ → Bool, ∏ i, (p i).parityAnd (fun j => Fin.append x t ((hσ i).toFin j)) :=
  (SymbolicTermProg.conjSym_parityAnd N τ lib trie _ _ (fun _ => hlib _) (fun _ => hσ _)
    (fun _ => hwf _) (fun _ => hops _) x).trans
    (Finset.sum_congr rfl fun t _ => Equiv.prod_comp (Fintype.equivFin ι).symm
      (fun i => (p i).parityAnd (fun j => Fin.append x t ((hσ i).toFin j))))

theorem SymbolicTermProg.conjSymF_ops_length_le :
    (SymbolicTermProg.conjSymF N τ lib trie p σ).ops.length ≤
      ∑ i, ((p i).ops.map fun op => 1 + op.argsLen * ((σ i).length + 1)).sum := by
  have h := SymbolicTermProg.conjSym_ops_length_le N τ lib trie
    (fun i => p ((Fintype.equivFin ι).symm i)) (fun i => σ ((Fintype.equivFin ι).symm i))
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm
    (fun i => ((p i).ops.map fun op => 1 + op.argsLen * ((σ i).length + 1)).sum)] at h
  exact h

theorem SymbolicTermProg.conjSymF_argsLen_le (A : ℕ)
    (hA : ∀ i, ∀ op ∈ (p i).ops, op.argsLen ≤ A) :
    ∀ op ∈ (SymbolicTermProg.conjSymF N τ lib trie p σ).ops, op.argsLen ≤ A :=
  conjSymOps_argsLen_le N τ A _ _ _ 0 (fun _ => hA _)

end conjSymF

/-! ### `SliceMap` builders and composition -/

namespace SliceMap

/-- All source intervals lie below `n`. -/
def SrcLe (μ : SliceMap) (n : ℕ) : Prop := ∀ s ∈ μ, s.srcOff + s.len ≤ n

theorem InputMap.mono {σ : SliceMap} {n M M' : ℕ} (h : σ.InputMap n M) (hM : M ≤ M') :
    σ.InputMap n M' :=
  ⟨h.1, h.2.1, fun s hs => (h.2.2.1 s hs).trans hM, h.2.2.2⟩

theorem empty_inputMap (M : ℕ) : SliceMap.InputMap [] 0 M :=
  ⟨List.Pairwise.nil, fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ hs => by simp at hs, fun _ hs => by simp at hs⟩

/-- Identity slice map on `[0, n)` (one slice). -/
def id (n : ℕ) : SliceMap := [⟨0, 0, n⟩]

theorem id_length (n : ℕ) : (SliceMap.id n).length = 1 := rfl

theorem id_inputMap {n M : ℕ} (h : n ≤ M) : (SliceMap.id n).InputMap n M := by
  unfold SliceMap.id
  refine ⟨List.pairwise_singleton _ _,
    fun i hi => ⟨⟨0, 0, n⟩, List.mem_singleton_self _, ⟨Nat.zero_le _, by simp [hi]⟩⟩,
    fun s hs => ?_, fun s hs => ?_⟩
  · rw [List.mem_singleton] at hs; subst hs; simpa using h
  · rw [List.mem_singleton] at hs; subst hs; simp

theorem id_apply {n : ℕ} {i : ℕ} (hi : i < n) : (SliceMap.id n).apply i = i := by
  unfold SliceMap.id
  have h := apply_of_mem (List.pairwise_singleton _ _)
    (List.mem_singleton_self (⟨0, 0, n⟩ : Slice)) (i := i) ⟨Nat.zero_le _, by simp [hi]⟩
  simpa using h

/-- Singleton slice `[0, len) ↦ [dst, dst + len)`. -/
def single (dst len : ℕ) : SliceMap := [⟨0, dst, len⟩]

theorem single_length (dst len : ℕ) : (SliceMap.single dst len).length = 1 := rfl

theorem single_inputMap {dst len M : ℕ} (h : dst + len ≤ M) :
    (SliceMap.single dst len).InputMap len M := by
  unfold SliceMap.single
  refine ⟨List.pairwise_singleton _ _,
    fun i hi => ⟨⟨0, dst, len⟩, List.mem_singleton_self _, ⟨Nat.zero_le _, by simp [hi]⟩⟩,
    fun s hs => ?_, fun s hs => ?_⟩
  · rw [List.mem_singleton] at hs; subst hs; exact h
  · rw [List.mem_singleton] at hs; subst hs; simp

theorem single_apply {dst len i : ℕ} (hi : i < len) :
    (SliceMap.single dst len).apply i = dst + i := by
  unfold SliceMap.single
  have h := apply_of_mem (List.pairwise_singleton _ _)
    (List.mem_singleton_self (⟨0, dst, len⟩ : Slice)) (i := i) ⟨Nat.zero_le _, by simp [hi]⟩
  simpa using h

end SliceMap

/-- Intersection of two slices (`s₁` followed by `s₂`). -/
def Slice.comp? (s₁ s₂ : Slice) : Option Slice :=
  let lo := max s₁.dstOff s₂.srcOff
  let hi := min (s₁.dstOff + s₁.len) (s₂.srcOff + s₂.len)
  if lo < hi then
    some ⟨s₁.srcOff + (lo - s₁.dstOff), s₂.dstOff + (lo - s₂.srcOff), hi - lo⟩
  else
    none

theorem Slice.comp?_mem_iff {s₁ s₂ s : Slice} (h : s₁.comp? s₂ = some s) (i : ℕ) :
    s.Mem i ↔ s₁.Mem i ∧ s₂.Mem (s₁.dstOff + (i - s₁.srcOff)) := by
  unfold Slice.comp? at h
  dsimp only at h
  split_ifs at h with hlt
  · cases h
    simp only [Slice.Mem]
    constructor
    · intro ⟨h1, h2⟩
      have hlo : s₁.dstOff ≤ max s₁.dstOff s₂.srcOff := le_max_left _ _
      have hlo2 : s₂.srcOff ≤ max s₁.dstOff s₂.srcOff := le_max_right _ _
      have hhi1 : min (s₁.dstOff + s₁.len) (s₂.srcOff + s₂.len) ≤ s₁.dstOff + s₁.len :=
        min_le_left _ _
      have hhi2 : min (s₁.dstOff + s₁.len) (s₂.srcOff + s₂.len) ≤ s₂.srcOff + s₂.len :=
        min_le_right _ _
      omega
    · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      omega

theorem Slice.comp?_exists {s₁ s₂ : Slice} {i : ℕ} (h1 : s₁.Mem i)
    (h2 : s₂.Mem (s₁.dstOff + (i - s₁.srcOff))) : ∃ s, s₁.comp? s₂ = some s ∧ s.Mem i := by
  have hlt : max s₁.dstOff s₂.srcOff < min (s₁.dstOff + s₁.len) (s₂.srcOff + s₂.len) := by
    have := h1.1; have := h1.2; have := h2.1; have := h2.2
    omega
  let lo := max s₁.dstOff s₂.srcOff
  let hi := min (s₁.dstOff + s₁.len) (s₂.srcOff + s₂.len)
  have hc : s₁.comp? s₂ = some ⟨s₁.srcOff + (lo - s₁.dstOff), s₂.dstOff + (lo - s₂.srcOff),
      hi - lo⟩ := by
    unfold Slice.comp?
    dsimp only
    exact if_pos hlt
  refine ⟨_, hc, (Slice.comp?_mem_iff hc i).2 ⟨h1, h2⟩⟩

theorem Slice.comp?_bounds {s₁ s₂ s : Slice} (h : s₁.comp? s₂ = some s) :
    s.srcOff + s.len ≤ s₁.srcOff + s₁.len ∧ s.dstOff + s.len ≤ s₂.dstOff + s₂.len := by
  unfold Slice.comp? at h
  dsimp only at h
  split_ifs at h with hlt
  cases h
  dsimp only
  have := le_max_left s₁.dstOff s₂.srcOff
  have := le_max_right s₁.dstOff s₂.srcOff
  have := min_le_left (s₁.dstOff + s₁.len) (s₂.srcOff + s₂.len)
  have := min_le_right (s₁.dstOff + s₁.len) (s₂.srcOff + s₂.len)
  omega

theorem Slice.comp?_apply {s₁ s₂ s : Slice} (h : s₁.comp? s₂ = some s) {i : ℕ} (hi : s.Mem i) :
    s.dstOff + (i - s.srcOff) = s₂.dstOff + (s₁.dstOff + (i - s₁.srcOff) - s₂.srcOff) := by
  unfold Slice.comp? at h
  dsimp only at h
  split_ifs at h with hlt
  cases h
  simp only [Slice.Mem] at hi
  dsimp only at hi ⊢
  have := le_max_left s₁.dstOff s₂.srcOff
  have := le_max_right s₁.dstOff s₂.srcOff
  omega

namespace SliceMap

/-- Composition of two slice maps (`μ₁` followed by `μ₂`). -/
def comp (μ₁ μ₂ : SliceMap) : SliceMap :=
  μ₁.flatMap fun s₁ => μ₂.filterMap (Slice.comp? s₁)

theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length ≤ l.length
  | [] => le_rfl
  | a :: l => by
    rw [List.filterMap_cons, List.length_cons]
    cases f a with
    | none => exact (length_filterMap_le f l).trans (Nat.le_succ _)
    | some _ =>
      rw [List.length_cons]
      exact Nat.succ_le_succ (length_filterMap_le f l)

theorem comp_length_le (μ₁ μ₂ : SliceMap) : (μ₁.comp μ₂).length ≤ μ₁.length * μ₂.length := by
  unfold comp
  induction μ₁ with
  | nil => simp
  | cons s₁ μ₁ ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := length_filterMap_le (Slice.comp? s₁) μ₂
    omega

theorem mem_comp_iff {μ₁ μ₂ : SliceMap} {s : Slice} :
    s ∈ μ₁.comp μ₂ ↔ ∃ s₁ ∈ μ₁, ∃ s₂ ∈ μ₂, s₁.comp? s₂ = some s := by
  simp only [comp, List.mem_flatMap, List.mem_filterMap]

theorem comp_disjoint_inner (s₁ : Slice) : ∀ {μ₂ : SliceMap}, μ₂.Disjoint →
    SliceMap.Disjoint (μ₂.filterMap (Slice.comp? s₁))
  | [], _ => List.Pairwise.nil
  | s₂ :: μ₂, hμ₂ => by
    rw [Disjoint, List.pairwise_cons] at hμ₂
    rw [List.filterMap_cons]
    cases hc : s₁.comp? s₂ with
    | none => exact comp_disjoint_inner s₁ hμ₂.2
    | some s =>
      rw [Disjoint, List.pairwise_cons]
      refine ⟨fun s' hs' i hsi hs'i => ?_, comp_disjoint_inner s₁ hμ₂.2⟩
      obtain ⟨s₂', hs₂', hc'⟩ := List.mem_filterMap.1 hs'
      have h1 := ((Slice.comp?_mem_iff hc i).1 hsi).2
      have h2 := ((Slice.comp?_mem_iff hc' i).1 hs'i).2
      exact hμ₂.1 s₂' hs₂' _ h1 h2

theorem pairwise_append' {α : Type} {R : α → α → Prop} {l₁ l₂ : List α}
    (h1 : l₁.Pairwise R) (h2 : l₂.Pairwise R) (h12 : ∀ a ∈ l₁, ∀ b ∈ l₂, R a b) :
    (l₁ ++ l₂).Pairwise R :=
  List.pairwise_append.2 ⟨h1, h2, h12⟩

theorem comp_disjoint : ∀ {μ₁ μ₂ : SliceMap}, μ₁.Disjoint → μ₂.Disjoint → (μ₁.comp μ₂).Disjoint
  | [], _, _, _ => List.Pairwise.nil
  | s₁ :: μ₁, μ₂, hμ₁, hμ₂ => by
    rw [Disjoint, List.pairwise_cons] at hμ₁
    rw [comp, List.flatMap_cons]
    refine pairwise_append' (comp_disjoint_inner s₁ hμ₂) (comp_disjoint hμ₁.2 hμ₂) ?_
    intro s hs s' hs' i hsi hs'i
    obtain ⟨s₂, -, hc⟩ := List.mem_filterMap.1 hs
    obtain ⟨s₁', hs₁', s₂', -, hc'⟩ := mem_comp_iff.1 hs'
    have h1 := ((Slice.comp?_mem_iff hc i).1 hsi).1
    have h2 := ((Slice.comp?_mem_iff hc' i).1 hs'i).1
    exact hμ₁.1 s₁' hs₁' i h1 h2

theorem comp_inputMap {μ₁ μ₂ : SliceMap} {n₁ n₂ M : ℕ}
    (h₁ : μ₁.InputMap n₁ n₂) (h₂ : μ₂.InputMap n₂ M) : (μ₁.comp μ₂).InputMap n₁ M := by
  refine ⟨comp_disjoint h₁.1 h₂.1, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨s₁, hs₁, h1⟩ := h₁.2.1 i hi
    have hj : s₁.dstOff + (i - s₁.srcOff) < n₂ := by
      have := h₁.2.2.1 s₁ hs₁
      have := h1.1
      have := h1.2
      omega
    obtain ⟨s₂, hs₂, h2⟩ := h₂.2.1 _ hj
    obtain ⟨s, hc, hs⟩ := Slice.comp?_exists h1 h2
    exact ⟨s, mem_comp_iff.2 ⟨s₁, hs₁, s₂, hs₂, hc⟩, hs⟩
  · intro s hs
    obtain ⟨s₁, -, s₂, hs₂, hc⟩ := mem_comp_iff.1 hs
    exact (Slice.comp?_bounds hc).2.trans (h₂.2.2.1 s₂ hs₂)
  · intro s hs
    obtain ⟨s₁, hs₁, s₂, -, hc⟩ := mem_comp_iff.1 hs
    exact (Slice.comp?_bounds hc).1.trans (h₁.2.2.2 s₁ hs₁)

theorem comp_apply {μ₁ μ₂ : SliceMap} {n₁ n₂ M : ℕ}
    (h₁ : μ₁.InputMap n₁ n₂) (h₂ : μ₂.InputMap n₂ M) {i : ℕ} (hi : i < n₁) :
    (μ₁.comp μ₂).apply i = μ₂.apply (μ₁.apply i) := by
  obtain ⟨s₁, hs₁, h1⟩ := h₁.2.1 i hi
  have hj : s₁.dstOff + (i - s₁.srcOff) < n₂ := by
    have := h₁.2.2.1 s₁ hs₁
    have := h1.1
    have := h1.2
    omega
  obtain ⟨s₂, hs₂, h2⟩ := h₂.2.1 _ hj
  obtain ⟨s, hc, hs⟩ := Slice.comp?_exists h1 h2
  rw [apply_of_mem (comp_disjoint h₁.1 h₂.1) (mem_comp_iff.2 ⟨s₁, hs₁, s₂, hs₂, hc⟩) hs,
    apply_of_mem h₁.1 hs₁ h1, apply_of_mem h₂.1 hs₂ h2]
  exact Slice.comp?_apply hc hs

/-! ### Blockwise slice-map builder -/

/-- List of values of `f` over a finite type in `Fintype.equivFin` order. -/
noncomputable def listOfFintype {α β : Type} [Fintype α] (f : α → β) : List β :=
  List.ofFn fun i : Fin (Fintype.card α) => f ((Fintype.equivFin α).symm i)

theorem mem_listOfFintype {α β : Type} [Fintype α] {f : α → β} {b : β} :
    b ∈ listOfFintype f ↔ ∃ a : α, f a = b := by
  unfold listOfFintype
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨Fintype.equivFin α a, by simp⟩

theorem sum_map_length_listOfFintype {α β : Type} [Fintype α] (f : α → List β) :
    ((listOfFintype f).map List.length).sum = ∑ a, (f a).length := by
  unfold listOfFintype
  rw [List.map_ofFn, List.sum_ofFn]
  exact (Equiv.sum_comp (Fintype.equivFin α).symm (fun a => (f a).length)).trans rfl

theorem flatten_disjoint : ∀ {L : List SliceMap},
    (∀ μ ∈ L, μ.Disjoint) →
    (L.Pairwise fun μ₁ μ₂ => ∀ s₁ ∈ μ₁, ∀ s₂ ∈ μ₂, ∀ i, s₁.Mem i → ¬ s₂.Mem i) →
    SliceMap.Disjoint L.flatten
  | [], _, _ => List.Pairwise.nil
  | μ :: L, hμ, hL => by
    rw [List.pairwise_cons] at hL
    rw [List.flatten_cons]
    refine pairwise_append' (hμ μ (List.mem_cons_self ..))
      (flatten_disjoint (fun ν hν => hμ ν (List.mem_cons_of_mem _ hν)) hL.2) ?_
    intro s₁ hs₁ s₂ hs₂ i h1 h2
    obtain ⟨ν, hν, hs₂'⟩ := List.mem_flatten.1 hs₂
    exact hL.1 ν hν s₁ hs₁ s₂ hs₂' i h1 h2

/-- Shift the source offset of a slice by `off`. -/
def shiftSrc (off : ℕ) (s : Slice) : Slice := ⟨off + s.srcOff, s.dstOff, s.len⟩

theorem shiftSrc_mem_iff (off : ℕ) (s : Slice) (i : ℕ) :
    (shiftSrc off s).Mem i ↔ off ≤ i ∧ s.Mem (i - off) := by
  simp only [shiftSrc, Slice.Mem]
  omega

/-- Slice map built from sub-maps `sub a` placed at pairwise disjoint blocks
`[off a, off a + w a)`. -/
noncomputable def blockSliceMap (α : Type) [Fintype α] (off : α → ℕ) (sub : α → SliceMap) :
    SliceMap :=
  (listOfFintype fun a => (sub a).map (shiftSrc (off a))).flatten

theorem blockSliceMap_length (α : Type) [Fintype α] (off : α → ℕ) (sub : α → SliceMap) :
    (blockSliceMap α off sub).length = ∑ a, (sub a).length := by
  unfold blockSliceMap
  rw [List.length_flatten, ← sum_map_length_listOfFintype]
  congr 1
  unfold listOfFintype
  rw [List.map_ofFn, List.map_ofFn]
  congr 1
  funext i
  exact List.length_map _

theorem blockSliceMap_disjoint {α : Type} [Fintype α] (w off : α → ℕ) (sub : α → SliceMap)
    (hsub : ∀ a, (sub a).Disjoint) (hsrc : ∀ a, (sub a).SrcLe (w a))
    (hdis : ∀ a b, a ≠ b → ∀ i, off a ≤ i → i < off a + w a → ¬ (off b ≤ i ∧ i < off b + w b)) :
    (blockSliceMap α off sub).Disjoint := by
  refine flatten_disjoint ?_ ?_
  · intro μ hμ
    obtain ⟨a, rfl⟩ := mem_listOfFintype.1 hμ
    have hda := hsub a
    have hsc := hsrc a
    revert hda hsc
    generalize sub a = ls
    intro hda hsc
    induction ls with
    | nil => exact List.Pairwise.nil
    | cons s l ih =>
      rw [SliceMap.Disjoint, List.pairwise_cons] at hda
      rw [List.map_cons, SliceMap.Disjoint, List.pairwise_cons]
      refine ⟨fun s' hs' i h1 h2 => ?_, ih hda.2 (fun t ht => hsc t (List.mem_cons_of_mem _ ht))⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs'
      rw [shiftSrc_mem_iff] at h1 h2
      exact hda.1 t ht _ h1.2 h2.2
  · unfold listOfFintype
    rw [List.pairwise_ofFn]
    intro i j hij μ₁ h1 μ₂ h2
    obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.1 h1
    obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.1 h2
    intro k hk1 hk2
    rw [shiftSrc_mem_iff] at hk1 hk2
    have ha := hsrc _ s₁ hs₁
    have hb := hsrc _ s₂ hs₂
    have hne : (Fintype.equivFin α).symm i ≠ (Fintype.equivFin α).symm j :=
      fun he => Fin.ne_of_lt hij ((Fintype.equivFin α).symm.injective he)
    exact hdis _ _ hne k hk1.1 (by have := hk1.2.2; omega) ⟨hk2.1, by have := hk2.2.2; omega⟩

theorem blockSliceMap_inputMap {α : Type} [Fintype α] (w off : α → ℕ) (sub : α → SliceMap)
    {n M : ℕ} (hsub : ∀ a, (sub a).InputMap (w a) M)
    (hdis : ∀ a b, a ≠ b → ∀ i, off a ≤ i → i < off a + w a → ¬ (off b ≤ i ∧ i < off b + w b))
    (hcov : ∀ i < n, ∃ a, off a ≤ i ∧ i < off a + w a)
    (hbd : ∀ a, off a + w a ≤ n) :
    (blockSliceMap α off sub).InputMap n M := by
  refine ⟨blockSliceMap_disjoint w off sub (fun a => (hsub a).1) (fun a => (hsub a).2.2.2) hdis,
    ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha1, ha2⟩ := hcov i hi
    obtain ⟨s, hs, hsm⟩ := (hsub a).2.1 (i - off a) (by omega)
    refine ⟨shiftSrc (off a) s, ?_, (shiftSrc_mem_iff _ _ _).2 ⟨ha1, hsm⟩⟩
    exact List.mem_flatten.2 ⟨_, mem_listOfFintype.2 ⟨a, rfl⟩, List.mem_map.2 ⟨s, hs, rfl⟩⟩
  · intro s hs
    obtain ⟨μ, hμ, hs⟩ := List.mem_flatten.1 hs
    obtain ⟨a, rfl⟩ := mem_listOfFintype.1 hμ
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact (hsub a).2.2.1 t ht
  · intro s hs
    obtain ⟨μ, hμ, hs⟩ := List.mem_flatten.1 hs
    obtain ⟨a, rfl⟩ := mem_listOfFintype.1 hμ
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    have h1 := (hsub a).2.2.2 t ht
    have h2 := hbd a
    simp only [shiftSrc]
    omega

theorem blockSliceMap_apply {α : Type} [Fintype α] (w off : α → ℕ) (sub : α → SliceMap)
    {M : ℕ} (hsub : ∀ a, (sub a).InputMap (w a) M)
    (hdis : ∀ a b, a ≠ b → ∀ i, off a ≤ i → i < off a + w a → ¬ (off b ≤ i ∧ i < off b + w b))
    (a : α) {l : ℕ} (hl : l < w a) :
    (blockSliceMap α off sub).apply (off a + l) = (sub a).apply l := by
  have hd := blockSliceMap_disjoint w off sub (fun a => (hsub a).1) (fun a => (hsub a).2.2.2) hdis
  obtain ⟨s, hs, hsm⟩ := (hsub a).2.1 l hl
  have hmem : shiftSrc (off a) s ∈ blockSliceMap α off sub :=
    List.mem_flatten.2 ⟨_, mem_listOfFintype.2 ⟨a, rfl⟩, List.mem_map.2 ⟨s, hs, rfl⟩⟩
  have hsm' : (shiftSrc (off a) s).Mem (off a + l) := by
    rw [shiftSrc_mem_iff]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    simpa [Nat.add_sub_cancel_left] using hsm
  rw [apply_of_mem hd hmem hsm', apply_of_mem (hsub a).1 hs hsm]
  simp only [shiftSrc]
  omega

end SliceMap

/-! ### Arc-blockwise slice maps on an `FGShape` -/

namespace FGShape

section ArcBlocks

variable (sh : FGShape) (v : sh.Pos)

/-- Widths of the incident arc ends at `v`. -/
def incWidth : ({e : sh.Arc // sh.src e = v} ⊕ {e : sh.Arc // sh.dst e = v}) → ℕ
  | .inl e => sh.b e.1
  | .inr e => sh.b e.1

/-- Bit offsets of the incident arc ends at `v` in `[0, sh.nBits v)`. -/
noncomputable def incOff :
    ({e : sh.Arc // sh.src e = v} ⊕ {e : sh.Arc // sh.dst e = v}) → ℕ
  | .inl e => sh.outOff v e
  | .inr e => sh.inOff v e

theorem incOff_disjoint (a b : {e : sh.Arc // sh.src e = v} ⊕ {e : sh.Arc // sh.dst e = v})
    (hab : a ≠ b) (i : ℕ) (ha1 : sh.incOff v a ≤ i) (ha2 : i < sh.incOff v a + sh.incWidth v a) :
    ¬ (sh.incOff v b ≤ i ∧ i < sh.incOff v b + sh.incWidth v b) := by
  intro ⟨hb1, hb2⟩
  have hval : ∀ c (hc1 : sh.incOff v c ≤ i) (hc2 : i < sh.incOff v c + sh.incWidth v c),
      ∃ q : sh.BitIdx v, (sh.bitIdxEquiv v q : ℕ) = i ∧
        (match q with | .inl p => Sum.inl p.1 | .inr p => Sum.inr p.1) = c := by
    intro c hc1 hc2
    cases c with
    | inl e =>
      dsimp only [incOff, incWidth] at hc1 hc2
      refine ⟨Sum.inl ⟨e, ⟨i - sh.outOff v e, by omega⟩⟩, ?_, rfl⟩
      rw [sh.bitIdxEquiv_inl]
      change sh.outOff v e + (i - sh.outOff v e) = i
      omega
    | inr e =>
      dsimp only [incOff, incWidth] at hc1 hc2
      refine ⟨Sum.inr ⟨e, ⟨i - sh.inOff v e, by omega⟩⟩, ?_, rfl⟩
      rw [sh.bitIdxEquiv_inr]
      change sh.inOff v e + (i - sh.inOff v e) = i
      omega
  obtain ⟨qa, hqa, hqa'⟩ := hval a ha1 ha2
  obtain ⟨qb, hqb, hqb'⟩ := hval b hb1 hb2
  have heq : qa = qb := (sh.bitIdxEquiv v).injective (Fin.ext (hqa.trans hqb.symm))
  rw [← hqa', ← hqb', heq] at hab
  exact hab rfl

theorem incOff_covers (i : ℕ) (hi : i < sh.nBits v) :
    ∃ a, sh.incOff v a ≤ i ∧ i < sh.incOff v a + sh.incWidth v a := by
  cases hq : (sh.bitIdxEquiv v).symm ⟨i, hi⟩ with
  | inl p =>
    refine ⟨.inl p.1, ?_⟩
    have hv : (sh.bitIdxEquiv v (Sum.inl p) : ℕ) = i := by
      rw [← hq, Equiv.apply_symm_apply]
    rw [sh.bitIdxEquiv_inl] at hv
    simp only [incOff, incWidth]
    omega
  | inr p =>
    refine ⟨.inr p.1, ?_⟩
    have hv : (sh.bitIdxEquiv v (Sum.inr p) : ℕ) = i := by
      rw [← hq, Equiv.apply_symm_apply]
    rw [sh.bitIdxEquiv_inr] at hv
    simp only [incOff, incWidth]
    omega

theorem incOff_add_le (a : {e : sh.Arc // sh.src e = v} ⊕ {e : sh.Arc // sh.dst e = v}) :
    sh.incOff v a + sh.incWidth v a ≤ sh.nBits v := by
  cases a with
  | inl e =>
    have := sh.outOff_add_le v e
    change sh.outOff v e + sh.b e.1 ≤ sh.nBits v
    unfold nBits at *
    omega
  | inr e =>
    change sh.inOff v e + sh.b e.1 ≤ sh.nBits v
    exact sh.inOff_add_le v e

/-- Slice map at `v` built from per-arc sub-maps `subOut`, `subIn`. -/
noncomputable def arcSliceMap
    (subOut : {e : sh.Arc // sh.src e = v} → SliceMap)
    (subIn : {e : sh.Arc // sh.dst e = v} → SliceMap) : SliceMap :=
  SliceMap.blockSliceMap _ (sh.incOff v) (Sum.elim subOut subIn)

theorem arcSliceMap_length
    (subOut : {e : sh.Arc // sh.src e = v} → SliceMap)
    (subIn : {e : sh.Arc // sh.dst e = v} → SliceMap) :
    (sh.arcSliceMap v subOut subIn).length =
      ∑ e, (subOut e).length + ∑ e, (subIn e).length := by
  unfold arcSliceMap
  rw [SliceMap.blockSliceMap_length, Fintype.sum_sum_type]
  rfl

theorem arcSliceMap_inputMap
    (subOut : {e : sh.Arc // sh.src e = v} → SliceMap)
    (subIn : {e : sh.Arc // sh.dst e = v} → SliceMap) {M : ℕ}
    (hOut : ∀ e, (subOut e).InputMap (sh.b e.1) M)
    (hIn : ∀ e, (subIn e).InputMap (sh.b e.1) M) :
    (sh.arcSliceMap v subOut subIn).InputMap (sh.nBits v) M :=
  SliceMap.blockSliceMap_inputMap (sh.incWidth v) (sh.incOff v) (Sum.elim subOut subIn)
    (Sum.rec hOut hIn) (sh.incOff_disjoint v) (sh.incOff_covers v) (sh.incOff_add_le v)

theorem arcSliceMap_apply_out
    (subOut : {e : sh.Arc // sh.src e = v} → SliceMap)
    (subIn : {e : sh.Arc // sh.dst e = v} → SliceMap) {M : ℕ}
    (hOut : ∀ e, (subOut e).InputMap (sh.b e.1) M)
    (hIn : ∀ e, (subIn e).InputMap (sh.b e.1) M)
    (e : {e : sh.Arc // sh.src e = v}) {l : ℕ} (hl : l < sh.b e.1) :
    (sh.arcSliceMap v subOut subIn).apply (sh.outOff v e + l) = (subOut e).apply l :=
  SliceMap.blockSliceMap_apply (sh.incWidth v) (sh.incOff v) (Sum.elim subOut subIn)
    (Sum.rec hOut hIn) (sh.incOff_disjoint v) (.inl e) hl

theorem arcSliceMap_apply_in
    (subOut : {e : sh.Arc // sh.src e = v} → SliceMap)
    (subIn : {e : sh.Arc // sh.dst e = v} → SliceMap) {M : ℕ}
    (hOut : ∀ e, (subOut e).InputMap (sh.b e.1) M)
    (hIn : ∀ e, (subIn e).InputMap (sh.b e.1) M)
    (e : {e : sh.Arc // sh.dst e = v}) {l : ℕ} (hl : l < sh.b e.1) :
    (sh.arcSliceMap v subOut subIn).apply (sh.inOff v e + l) = (subIn e).apply l :=
  SliceMap.blockSliceMap_apply (sh.incWidth v) (sh.incOff v) (Sum.elim subOut subIn)
    (Sum.rec hOut hIn) (sh.incOff_disjoint v) (.inr e) hl

end ArcBlocks

/-! ### Bit-encoding helpers -/

theorem enc_out (sh : FGShape) (w : sh.Pos) (x : sh.OutLab w) (y : sh.InLab w)
    (e : {e : sh.Arc // sh.src e = w}) (l : Fin (sh.b e.1)) :
    sh.enc w (x, y) (sh.bitIdxEquiv w (Sum.inl ⟨e, l⟩)) = zmod2Bool (x e l) := by
  rw [enc_apply, Equiv.symm_apply_apply]
  rfl

theorem enc_in (sh : FGShape) (w : sh.Pos) (x : sh.OutLab w) (y : sh.InLab w)
    (e : {e : sh.Arc // sh.dst e = w}) (l : Fin (sh.b e.1)) :
    sh.enc w (x, y) (sh.bitIdxEquiv w (Sum.inr ⟨e, l⟩)) = zmod2Bool (y e l) := by
  rw [enc_apply, Equiv.symm_apply_apply]
  rfl

theorem enc_cast {sh : FGShape} {a c : sh.Pos} (h : a = c) (x : sh.OutLab a) (y : sh.InLab a)
    (j : Fin (sh.nBits c)) :
    sh.enc c (sh.castOut h x, sh.castIn h y) j =
      sh.enc a (x, y) (Fin.cast (congrArg sh.nBits h.symm) j) := by
  subst h
  rfl

theorem enc_outOff (sh : FGShape) (w : sh.Pos) (x : sh.OutLab w) (y : sh.InLab w)
    (e : {e : sh.Arc // sh.src e = w}) (l : Fin (sh.b e.1))
    (h : sh.outOff w e + l < sh.nBits w) :
    sh.enc w (x, y) ⟨sh.outOff w e + l, h⟩ = zmod2Bool (x e l) := by
  have he : (⟨sh.outOff w e + l, h⟩ : Fin (sh.nBits w)) =
      sh.bitIdxEquiv w (Sum.inl ⟨e, l⟩) :=
    Fin.ext (sh.bitIdxEquiv_inl w e l).symm
  rw [he, sh.enc_out]

theorem enc_inOff (sh : FGShape) (w : sh.Pos) (x : sh.OutLab w) (y : sh.InLab w)
    (e : {e : sh.Arc // sh.dst e = w}) (l : Fin (sh.b e.1))
    (h : sh.inOff w e + l < sh.nBits w) :
    sh.enc w (x, y) ⟨sh.inOff w e + l, h⟩ = zmod2Bool (y e l) := by
  have he : (⟨sh.inOff w e + l, h⟩ : Fin (sh.nBits w)) =
      sh.bitIdxEquiv w (Sum.inr ⟨e, l⟩) :=
    Fin.ext (sh.bitIdxEquiv_inr w e l).symm
  rw [he, sh.enc_in]

theorem enc_outOff_eq (sh : FGShape) (w : sh.Pos) (x : sh.OutLab w) (y : sh.InLab w)
    (e : {e : sh.Arc // sh.src e = w}) (l : Fin (sh.b e.1))
    {k : ℕ} (hk : k = sh.outOff w e + l) (hlt : k < sh.nBits w) :
    sh.enc w (x, y) ⟨k, hlt⟩ = zmod2Bool (x e l) := by
  have h' : (⟨k, hlt⟩ : Fin (sh.nBits w)) = ⟨sh.outOff w e + l, hk ▸ hlt⟩ := Fin.ext hk
  rw [h', sh.enc_outOff]

theorem enc_inOff_eq (sh : FGShape) (w : sh.Pos) (x : sh.OutLab w) (y : sh.InLab w)
    (e : {e : sh.Arc // sh.dst e = w}) (l : Fin (sh.b e.1))
    {k : ℕ} (hk : k = sh.inOff w e + l) (hlt : k < sh.nBits w) :
    sh.enc w (x, y) ⟨k, hlt⟩ = zmod2Bool (y e l) := by
  have h' : (⟨k, hlt⟩ : Fin (sh.nBits w)) = ⟨sh.inOff w e + l, hk ▸ hlt⟩ := Fin.ext hk
  rw [h', sh.enc_inOff]

end FGShape

theorem toFin_eq_castAdd {μ : SliceMap} {n n' τ : ℕ} (hm : μ.InputMap n (n' + τ))
    {j : Fin n} {k : ℕ} (hk : μ.apply j = k) (hlt : k < n') :
    hm.toFin j = Fin.castAdd τ ⟨k, hlt⟩ := Fin.ext hk

theorem toFin_eq_natAdd {μ : SliceMap} {n n' τ : ℕ} (hm : μ.InputMap n (n' + τ))
    {j : Fin n} {k : ℕ} (hk : μ.apply j = n' + k) (hlt : k < τ) :
    hm.toFin j = Fin.natAdd n' ⟨k, hlt⟩ := Fin.ext hk

/-- Contiguous bitwise encoding of a dependent `ZMod 2` bit family over `α`. -/
noncomputable def blockBoolEquiv {α : Type} [Fintype α] (b : α → ℕ) :
    ((a : α) → Fin (b a) → ZMod 2) ≃ (Fin (∑ a, b a) → Bool) :=
  (Equiv.piCurry fun _ _ => ZMod 2).symm.trans (Equiv.arrowCongr (blockEquiv b) zmod2Bool)

theorem blockBoolEquiv_apply {α : Type} [Fintype α] (b : α → ℕ)
    (f : (a : α) → Fin (b a) → ZMod 2) (a : α) (l : Fin (b a))
    (h : blockOff b a + l < ∑ a, b a) :
    blockBoolEquiv b f ⟨blockOff b a + l, h⟩ = zmod2Bool (f a l) := by
  have he : (⟨blockOff b a + l, h⟩ : Fin (∑ a, b a)) = blockEquiv b ⟨a, l⟩ :=
    Fin.ext (blockEquiv_val b a l).symm
  rw [he]
  change zmod2Bool ((Equiv.piCurry fun _ _ => ZMod 2).symm f
    ((blockEquiv b).symm (blockEquiv b ⟨a, l⟩))) = zmod2Bool (f a l)
  rw [Equiv.symm_apply_apply]
  rfl

/-! ### Symbolic factors and slice-wired local data -/

/-- Factors `F` of shape `sh` realized by `SymbolicTermProg`s sharing `(lib, trie)` under
AND-semantics (`parityAnd`). -/
structure SymFactors (sh : FGShape) (F : sh.Factors) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) where
  p : sh.Pos → SymbolicTermProg
  lib_eq : ∀ w, (p w).lib = lib
  trie_eq : ∀ w, (p w).trie = trie
  wf : ∀ w, (p w).WellFormed
  numIn : ∀ w, (p w).numIn = sh.nBits w
  ops_ok : ∀ w, ∀ op ∈ (p w).ops, op.IsAnd ∧ op.SelHid (p w).numIn (p w).numHid
  parity : ∀ w (x : sh.OutLab w) (y : sh.InLab w),
    (p w).parityAnd (fun j => sh.enc w (x, y) (Fin.cast (numIn w) j)) = F w x y

/-- Transport of symbolic factors along an equality of factor families. -/
def SymFactors.congr {sh : FGShape} {F F' : sh.Factors} {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (h : F = F') (C : SymFactors sh F lib trie) :
    SymFactors sh F' lib trie where
  p := C.p
  lib_eq := C.lib_eq
  trie_eq := C.trie_eq
  wf := C.wf
  numIn := C.numIn
  ops_ok := C.ops_ok
  parity w x y := (C.parity w x y).trans (by rw [h])

/-- Parity of `C.p w` with respect to `SymbolicTermProg.parity` (under Directive A). -/
theorem SymFactors.parity_eq {sh : FGShape} {F : sh.Factors} {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (C : SymFactors sh F lib trie)
    (w : sh.Pos) (x : sh.OutLab w) (y : sh.InLab w) :
    (C.p w).parity (fun j => sh.enc w (x, y) (Fin.cast (C.numIn w) j)) = F w x y :=
  ((C.p w).parity_eq_parityAnd _).trans (C.parity w x y)

/-- A local-kernel move `D` whose local sums `T` are bit-encoded, whose argument maps are
piecewise-contiguous `SliceMap`s, and whose kernels are `SymbolicTermProg`s wired by `SliceMap`s. -/
structure SymWiredLocalData {sh sh' : FGShape} (D : LocalData sh sh')
    (lib : List TermCircuit) (trie : List PrefixTrieNode) where
  τ : sh'.Pos → ℕ
  encT : ∀ w, D.T w ≃ (Fin (τ w) → Bool)
  μ : ∀ w, {v : sh.Pos // D.π v = w} → SliceMap
  μ_map : ∀ w v, (μ w v).InputMap (sh.nBits v.1) (sh'.nBits w + τ w)
  wire : ∀ w (v : {v : sh.Pos // D.π v = w}) (x : sh'.OutLab w) (y : sh'.InLab w) (t : D.T w)
    (j : Fin (sh.nBits v.1)),
    sh.enc v.1 (D.argOut w v x y t, D.argIn w v x y t) j =
      Fin.append (sh'.enc w (x, y)) (encT w t) ((μ_map w v).toFin j)
  pK : sh'.Pos → SymbolicTermProg
  pK_lib : ∀ w, (pK w).lib = lib
  pK_trie : ∀ w, (pK w).trie = trie
  pK_wf : ∀ w, (pK w).WellFormed
  pK_ops : ∀ w, ∀ op ∈ (pK w).ops, op.IsAnd ∧ op.SelHid (pK w).numIn (pK w).numHid
  κ : sh'.Pos → SliceMap
  κ_map : ∀ w, (κ w).InputMap (pK w).numIn (sh'.nBits w + τ w)
  pK_parity : ∀ w (x : sh'.OutLab w) (y : sh'.InLab w) (t : D.T w),
    (pK w).parityAnd (fun j => Fin.append (sh'.enc w (x, y)) (encT w t) ((κ_map w).toFin j)) =
      D.K w x y t

namespace SymWiredLocalData

variable {sh sh' sh'' : FGShape} {lib : List TermCircuit} {trie : List PrefixTrieNode}

/-! ### Applying slice-wired local data to symbolic factors -/

section apply

variable {D : LocalData sh sh'} (W : SymWiredLocalData D lib trie)
  {F : sh.Factors} (C : SymFactors sh F lib trie)

/-- Sub-programs at `w`: the kernel (`none`) and the fiber programs (`some v`). -/
def applyFam (w : sh'.Pos) : Option {v : sh.Pos // D.π v = w} → SymbolicTermProg
  | none => W.pK w
  | some v => C.p v.1

/-- Slice maps of the sub-programs at `w` into `(new bits, t bits)`. -/
def applySlice (w : sh'.Pos) : Option {v : sh.Pos // D.π v = w} → SliceMap
  | none => W.κ w
  | some v => W.μ w v

theorem applySlice_map (w : sh'.Pos) :
    ∀ o, (W.applySlice w o).InputMap (W.applyFam C w o).numIn (sh'.nBits w + W.τ w)
  | none => W.κ_map w
  | some v => by
    rw [applyFam, C.numIn v.1]
    exact W.μ_map w v

theorem applyFam_lib (w : sh'.Pos) :
    ∀ o, (W.applyFam C w o).lib = lib ∧ (W.applyFam C w o).trie = trie
  | none => ⟨W.pK_lib w, W.pK_trie w⟩
  | some v => ⟨C.lib_eq v.1, C.trie_eq v.1⟩

theorem applyFam_wf (w : sh'.Pos) : ∀ o, (W.applyFam C w o).WellFormed
  | none => W.pK_wf w
  | some v => C.wf v.1

theorem applyFam_ops (w : sh'.Pos) :
    ∀ o, ∀ op ∈ (W.applyFam C w o).ops,
      op.IsAnd ∧ op.SelHid (W.applyFam C w o).numIn (W.applyFam C w o).numHid
  | none => W.pK_ops w
  | some v => C.ops_ok v.1

theorem applySym_parity (w : sh'.Pos) (x : sh'.OutLab w) (y : sh'.InLab w) :
    (SymbolicTermProg.conjSymF (sh'.nBits w) (W.τ w) lib trie (W.applyFam C w)
        (W.applySlice w)).parityAnd (sh'.enc w (x, y)) = D.apply F w x y := by
  rw [SymbolicTermProg.conjSymF_parityAnd _ _ _ _ _ _ (W.applyFam_lib C w) (W.applySlice_map C w)
    (W.applyFam_wf C w) (fun o op hop => ⟨(W.applyFam_ops C w o op hop).1,
      (W.applyFam_ops C w o op hop).2.selIn⟩)]
  unfold LocalData.apply
  rw [← (W.encT w).symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_option]
  congr 1
  · have h := W.pK_parity w x y ((W.encT w).symm s)
    rw [Equiv.apply_symm_apply] at h
    exact h
  · refine Finset.prod_congr rfl fun v _ => ?_
    change (C.p v.1).parityAnd (fun j => Fin.append (sh'.enc w (x, y)) s
      ((W.applySlice_map C w (some v)).toFin j)) = _
    rw [← C.parity v.1]
    congr 1
    funext j
    have h := W.wire w v x y ((W.encT w).symm s) (Fin.cast (C.numIn v.1) j)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Apply a slice-wired move `W` to symbolic factors `C`. -/
noncomputable def applySym : SymFactors sh' (D.apply F) lib trie where
  p w := SymbolicTermProg.conjSymF (sh'.nBits w) (W.τ w) lib trie (W.applyFam C w)
    (W.applySlice w)
  lib_eq _ := rfl
  trie_eq _ := rfl
  wf w := by
    have hlt := (W.pK_wf w).libTrieOK
    rw [W.pK_lib w, W.pK_trie w] at hlt
    exact SymbolicTermProg.conjSymF_wellFormed _ _ _ _ _ _ hlt
      (W.applyFam_lib C w) (W.applySlice_map C w) (W.applyFam_wf C w)
      (fun o op hop => (W.applyFam_ops C w o op hop).2.selIn)
  numIn _ := rfl
  ops_ok w := SymbolicTermProg.conjSymF_selHid _ _ _ _ _ _ (W.applySlice_map C w)
    (W.applyFam_ops C w)
  parity w x y := W.applySym_parity C w x y

theorem applySym_numHid (w : sh'.Pos) :
    ((W.applySym C).p w).numHid =
      W.τ w + (W.pK w).numHid + ∑ v : {v : sh.Pos // D.π v = w}, (C.p v.1).numHid := by
  change (SymbolicTermProg.conjSymF (sh'.nBits w) (W.τ w) lib trie (W.applyFam C w)
    (W.applySlice w)).numHid = _
  rw [SymbolicTermProg.conjSymF_numHid, Fintype.sum_option]
  simp only [applyFam]
  omega

theorem applySym_ops_length_le (w : sh'.Pos) :
    ((W.applySym C).p w).ops.length ≤
      ((W.pK w).ops.map fun op => 1 + op.argsLen * ((W.κ w).length + 1)).sum +
        ∑ v : {v : sh.Pos // D.π v = w},
          ((C.p v.1).ops.map fun op => 1 + op.argsLen * ((W.μ w v).length + 1)).sum := by
  have h := SymbolicTermProg.conjSymF_ops_length_le (sh'.nBits w) (W.τ w) lib trie
    (W.applyFam C w) (W.applySlice w)
  rw [Fintype.sum_option] at h
  exact h

theorem applySym_argsLen_le (A : ℕ) (hK : ∀ w, ∀ op ∈ (W.pK w).ops, op.argsLen ≤ A)
    (hC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ A) (w : sh'.Pos) :
    ∀ op ∈ ((W.applySym C).p w).ops, op.argsLen ≤ A := by
  refine SymbolicTermProg.conjSymF_argsLen_le _ _ _ _ _ _ A fun o => ?_
  cases o with
  | none => exact hK w
  | some v => exact hC v.1

theorem sum_map_le_mul_length {α : Type} (l : List α) (f : α → ℕ) (A L : ℕ)
    (hA : ∀ a ∈ l, f a ≤ A) :
    (l.map fun a => 1 + f a * (L + 1)).sum ≤ l.length * (1 + A * (L + 1)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 : 1 + f a * (L + 1) ≤ 1 + A * (L + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (hA a (List.mem_cons_self ..))) 1
    have h2 := ih fun b hb => hA b (List.mem_cons_of_mem _ hb)
    omega

theorem applySym_ops_length_le_uniform (A Lκ Lμ : ℕ)
    (hK : ∀ w, ∀ op ∈ (W.pK w).ops, op.argsLen ≤ A)
    (hC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ A)
    (hκ : ∀ w, (W.κ w).length ≤ Lκ) (hμ : ∀ w v, (W.μ w v).length ≤ Lμ) (w : sh'.Pos) :
    ((W.applySym C).p w).ops.length ≤
      (W.pK w).ops.length * (1 + A * (Lκ + 1)) +
        ∑ v : {v : sh.Pos // D.π v = w}, (C.p v.1).ops.length * (1 + A * (Lμ + 1)) := by
  have h0 := W.applySym_ops_length_le C w
  have h1 : ((W.pK w).ops.map fun op => 1 + op.argsLen * ((W.κ w).length + 1)).sum ≤
      (W.pK w).ops.length * (1 + A * (Lκ + 1)) :=
    (sum_map_le _ _ (fun op : SymOp => 1 + op.argsLen * (Lκ + 1)) fun op _ =>
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hκ w) 1)) 1).trans
      (sum_map_le_mul_length (W.pK w).ops SymOp.argsLen A Lκ (hK w))
  have h2 : ∑ v : {v : sh.Pos // D.π v = w},
      ((C.p v.1).ops.map fun op => 1 + op.argsLen * ((W.μ w v).length + 1)).sum ≤
      ∑ v : {v : sh.Pos // D.π v = w}, (C.p v.1).ops.length * (1 + A * (Lμ + 1)) :=
    Finset.sum_le_sum fun v _ =>
      (sum_map_le _ _ (fun op : SymOp => 1 + op.argsLen * (Lμ + 1)) fun op _ =>
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hμ w v) 1)) 1).trans
        (sum_map_le_mul_length (C.p v.1).ops SymOp.argsLen A Lμ (hC v.1))
  omega

end apply

/-! ### Composition of slice-wired local data -/

section comp

variable {D₁ : LocalData sh sh'} {D₂ : LocalData sh' sh''}

/-- Hidden bits of the first moves over `w`. -/
abbrev compS (W₁ : SymWiredLocalData D₁ lib trie) (D₂ : LocalData sh' sh'') (w : sh''.Pos) : ℕ :=
  ∑ u : {u : sh'.Pos // D₂.π u = w}, W₁.τ u.1

/-- Hidden bits of the composed move: those of `D₂`, then the blocks of `D₁` over `w`. -/
abbrev compTau (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) : ℕ := W₂.τ w + compS W₁ D₂ w

/-- Contiguous block encoding of the local sums of `D₁.comp D₂` at `w`. -/
noncomputable def compEncT (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos) :
    (D₁.comp D₂).T w ≃ (Fin (compTau W₁ W₂ w) → Bool) :=
  (Equiv.prodCongr (W₂.encT w)
    ((Equiv.piCongrRight fun u : {u : sh'.Pos // D₂.π u = w} => W₁.encT u.1).trans
      ((Equiv.piCurry fun _ _ => Bool).symm.trans
        (Equiv.arrowCongr (blockEquiv fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1)
          (Equiv.refl Bool))))).trans
    (Fin.appendEquiv (W₂.τ w) (compS W₁ D₂ w))

theorem compEncT_left (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) (t : (D₁.comp D₂).T w) (i : Fin (W₂.τ w)) :
    compEncT W₁ W₂ w t (Fin.castAdd (compS W₁ D₂ w) i) = W₂.encT w t.1 i := by
  change Fin.append (W₂.encT w t.1) _ (Fin.castAdd (compS W₁ D₂ w) i) = _
  rw [Fin.append_left]

theorem compEncT_right (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) (t : (D₁.comp D₂).T w) (u : {u : sh'.Pos // D₂.π u = w})
    (l : Fin (W₁.τ u.1))
    (hl : blockOff (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) u + l < compS W₁ D₂ w) :
    compEncT W₁ W₂ w t (Fin.natAdd (W₂.τ w) ⟨blockOff _ u + l, hl⟩) = W₁.encT u.1 (t.2 u) l := by
  have he : (⟨blockOff (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) u + l, hl⟩ :
      Fin (compS W₁ D₂ w)) =
      blockEquiv (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) ⟨u, l⟩ := by
    apply Fin.ext
    exact (blockEquiv_val (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) u l).symm
  change Fin.append (W₂.encT w t.1) _ (Fin.natAdd (W₂.τ w) _) = _
  rw [Fin.append_right, he]
  change (Equiv.piCurry fun _ _ => Bool).symm (fun u => W₁.encT u.1 (t.2 u))
    ((blockEquiv _).symm (blockEquiv _ ⟨u, l⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Slice map embedding `(intermediate bits of u, t₁ bits of u)` into `(new bits, composed t)`. -/
noncomputable def compMidSlice (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos) (u : {u : sh'.Pos // D₂.π u = w}) :
    SliceMap :=
  (W₂.μ w u).withHid (sh'.nBits u.1) (W₁.τ u.1)
    (sh''.nBits w + W₂.τ w + blockOff (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) u)

theorem compMidSlice_length (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos) (u : {u : sh'.Pos // D₂.π u = w}) :
    (compMidSlice W₁ W₂ w u).length = (W₂.μ w u).length + 1 := by
  simp [compMidSlice, SliceMap.withHid]

theorem compMidSlice_map (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos) (u : {u : sh'.Pos // D₂.π u = w}) :
    (compMidSlice W₁ W₂ w u).InputMap (sh'.nBits u.1 + W₁.τ u.1)
      (sh''.nBits w + compTau W₁ W₂ w) := by
  have hbo := blockOff_add_le (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) u
  unfold compTau compS
  refine ⟨SliceMap.withHid_disjoint (W₂.μ_map w u) _ _,
    SliceMap.withHid_covers (W₂.μ_map w u) _ _,
    SliceMap.withHid_dstLe (W₂.μ_map w u) _ _ (by omega) (by omega), ?_⟩
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact ((W₂.μ_map w u).2.2.2 s hs).trans (Nat.le_add_right _ _)
  · rw [List.mem_singleton] at hs
    subst hs
    rfl

theorem compMidSlice_spec (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos) (u : {u : sh'.Pos // D₂.π u = w})
    (x : sh''.OutLab w) (y : sh''.InLab w) (t : (D₁.comp D₂).T w)
    (k : Fin (sh'.nBits u.1 + W₁.τ u.1)) :
    Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)
        ((compMidSlice_map W₁ W₂ w u).toFin k) =
      Fin.append (sh'.enc u.1 (D₂.argOut w u x y t.1, D₂.argIn w u x y t.1))
        (W₁.encT u.1 (t.2 u)) k := by
  induction k using Fin.addCases with
  | left i =>
    have hlt : (compMidSlice_map W₁ W₂ w u).toFin (Fin.castAdd (W₁.τ u.1) i) =
        Fin.cast (Nat.add_assoc _ _ _)
          (Fin.castAdd (compS W₁ D₂ w) ((W₂.μ_map w u).toFin i)) :=
      Fin.ext (SliceMap.withHid_apply_lt (W₂.μ_map w u) (W₁.τ u.1) _ i.isLt)
    rw [hlt, Fin.append_left]
    have key : ∀ (m : Fin (sh''.nBits w + W₂.τ w)),
        Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)
            (Fin.cast (Nat.add_assoc _ _ _) (Fin.castAdd (compS W₁ D₂ w) m)) =
          Fin.append (sh''.enc w (x, y)) (W₂.encT w t.1) m := by
      intro m
      induction m using Fin.addCases with
      | left a =>
        have e : Fin.cast (Nat.add_assoc (sh''.nBits w) (W₂.τ w) (compS W₁ D₂ w))
            (Fin.castAdd (compS W₁ D₂ w) (Fin.castAdd (W₂.τ w) a)) =
            Fin.castAdd (compTau W₁ W₂ w) a := Fin.ext rfl
        rw [e, Fin.append_left, Fin.append_left]
      | right b =>
        have e : Fin.cast (Nat.add_assoc (sh''.nBits w) (W₂.τ w) (compS W₁ D₂ w))
            (Fin.castAdd (compS W₁ D₂ w) (Fin.natAdd (sh''.nBits w) b)) =
            Fin.natAdd (sh''.nBits w) (Fin.castAdd (compS W₁ D₂ w) b) := Fin.ext rfl
        rw [e, Fin.append_right, Fin.append_right, compEncT_left]
    rw [key, ← W₂.wire w u x y t.1 i]
  | right l =>
    have hbo := blockOff_add_le (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) u
    have hl' : blockOff (fun u : {u : sh'.Pos // D₂.π u = w} => W₁.τ u.1) u + l <
        compS W₁ D₂ w := by
      have := l.isLt
      unfold compS
      omega
    have hge : (compMidSlice_map W₁ W₂ w u).toFin (Fin.natAdd (sh'.nBits u.1) l) =
        Fin.natAdd (sh''.nBits w) (Fin.natAdd (W₂.τ w) ⟨blockOff _ u + l, hl'⟩) := by
      apply Fin.ext
      change (compMidSlice W₁ W₂ w u).apply (sh'.nBits u.1 + l) =
        sh''.nBits w + (W₂.τ w + (blockOff _ u + l))
      rw [compMidSlice, SliceMap.withHid_apply_ge (W₂.μ_map w u) _ _ (Nat.le_add_right _ _)
        (by have := l.isLt; omega)]
      omega
    rw [hge, Fin.append_right, compEncT_right, Fin.append_right]

/-- Composed slice map for `v` over `w`. -/
noncomputable def compSlice (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos)
    (v : {v : sh.Pos // (D₁.comp D₂).π v = w}) : SliceMap :=
  (W₁.μ (D₁.π v.1) ⟨v.1, rfl⟩).comp (compMidSlice W₁ W₂ w ⟨D₁.π v.1, v.2⟩)

theorem compSlice_map (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) (v : {v : sh.Pos // (D₁.comp D₂).π v = w}) :
    (compSlice W₁ W₂ w v).InputMap (sh.nBits v.1) (sh''.nBits w + compTau W₁ W₂ w) :=
  SliceMap.comp_inputMap (W₁.μ_map (D₁.π v.1) ⟨v.1, rfl⟩)
    (compMidSlice_map W₁ W₂ w ⟨D₁.π v.1, v.2⟩)

theorem compSlice_length_le (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos)
    (v : {v : sh.Pos // (D₁.comp D₂).π v = w}) :
    (compSlice W₁ W₂ w v).length ≤
      (W₁.μ (D₁.π v.1) ⟨v.1, rfl⟩).length * ((W₂.μ w ⟨D₁.π v.1, v.2⟩).length + 1) :=
  (SliceMap.comp_length_le _ _).trans (le_of_eq (by rw [compMidSlice_length]))

theorem comp_wire (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) (v : {v : sh.Pos // (D₁.comp D₂).π v = w}) (x : sh''.OutLab w)
    (y : sh''.InLab w) (t : (D₁.comp D₂).T w) (j : Fin (sh.nBits v.1)) :
    sh.enc v.1 ((D₁.comp D₂).argOut w v x y t, (D₁.comp D₂).argIn w v x y t) j =
      Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t) ((compSlice_map W₁ W₂ w v).toFin j) := by
  have hpi : D₂.π (D₁.π v.1) = w := v.2
  have he : (compSlice_map W₁ W₂ w v).toFin j =
      (compMidSlice_map W₁ W₂ w ⟨D₁.π v.1, hpi⟩).toFin
        ((W₁.μ_map (D₁.π v.1) ⟨v.1, rfl⟩).toFin j) :=
    Fin.ext (SliceMap.comp_apply (W₁.μ_map (D₁.π v.1) ⟨v.1, rfl⟩)
      (compMidSlice_map W₁ W₂ w ⟨D₁.π v.1, hpi⟩) j.isLt)
  change sh.enc v.1 ((D₁.comp D₂).argOut w v x y t, (D₁.comp D₂).argIn w v x y t) j =
    Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)
      ((compSlice_map W₁ W₂ w v).toFin j)
  rw [he, compMidSlice_spec W₁ W₂ w ⟨D₁.π v.1, hpi⟩ x y t
    ((W₁.μ_map (D₁.π v.1) ⟨v.1, rfl⟩).toFin j)]
  exact W₁.wire (D₁.π v.1) ⟨v.1, rfl⟩ (D₂.argOut w ⟨D₁.π v.1, hpi⟩ x y t.1)
    (D₂.argIn w ⟨D₁.π v.1, hpi⟩ x y t.1) (t.2 ⟨D₁.π v.1, hpi⟩) j

/-- Kernel sub-programs of the composed move at `w`. -/
def compFamK (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) : Option {u : sh'.Pos // D₂.π u = w} → SymbolicTermProg
  | none => W₂.pK w
  | some u => W₁.pK u.1

/-- Slice maps wiring the composed kernel sub-programs into `(new bits, composed t)`. -/
noncomputable def compSliceK (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos) :
    Option {u : sh'.Pos // D₂.π u = w} → SliceMap
  | none => W₂.κ w
  | some u => (W₁.κ u.1).comp (compMidSlice W₁ W₂ w u)

theorem compSliceK_map (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) :
    ∀ o, (compSliceK W₁ W₂ w o).InputMap (compFamK W₁ W₂ w o).numIn
      (sh''.nBits w + compTau W₁ W₂ w + 0)
  | none => (W₂.κ_map w).mono (by unfold compTau compS; omega)
  | some u => SliceMap.comp_inputMap (W₁.κ_map u.1)
      ((compMidSlice_map W₁ W₂ w u).mono (Nat.le_add_right _ _))

theorem compFamK_lib (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) :
    ∀ o, (compFamK W₁ W₂ w o).lib = lib ∧ (compFamK W₁ W₂ w o).trie = trie
  | none => ⟨W₂.pK_lib w, W₂.pK_trie w⟩
  | some u => ⟨W₁.pK_lib u.1, W₁.pK_trie u.1⟩

theorem compFamK_wf (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) : ∀ o, (compFamK W₁ W₂ w o).WellFormed
  | none => W₂.pK_wf w
  | some u => W₁.pK_wf u.1

theorem compFamK_ops (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) :
    ∀ o, ∀ op ∈ (compFamK W₁ W₂ w o).ops,
      op.IsAnd ∧ op.SelHid (compFamK W₁ W₂ w o).numIn (compFamK W₁ W₂ w o).numHid
  | none => W₂.pK_ops w
  | some u => W₁.pK_ops u.1

/-- Kernel program of `W₁.comp W₂` at `w`. -/
noncomputable def compK (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) : SymbolicTermProg :=
  SymbolicTermProg.conjSymF (sh''.nBits w + compTau W₁ W₂ w) 0 lib trie
    (compFamK W₁ W₂ w) (compSliceK W₁ W₂ w)

theorem compK_parity (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) (x : sh''.OutLab w) (y : sh''.InLab w) (t : (D₁.comp D₂).T w) :
    (compK W₁ W₂ w).parityAnd (fun j => Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)
        ((SliceMap.id_inputMap le_rfl).toFin j)) =
      (D₁.comp D₂).K w x y t := by
  dsimp only [LocalData.comp] at t
  change (SymbolicTermProg.conjSymF (sh''.nBits w + compTau W₁ W₂ w) 0 lib trie
    (compFamK W₁ W₂ w) (compSliceK W₁ W₂ w)).parityAnd
      (fun j : Fin (sh''.nBits w + compTau W₁ W₂ w) =>
        Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)
          ((SliceMap.id_inputMap le_rfl).toFin j)) = _
  rw [SymbolicTermProg.conjSymF_parityAnd _ _ _ _ _ _ (compFamK_lib W₁ W₂ w)
    (compSliceK_map W₁ W₂ w) (compFamK_wf W₁ W₂ w)
    (fun o op hop => ⟨(compFamK_ops W₁ W₂ w o op hop).1,
      (compFamK_ops W₁ W₂ w o op hop).2.selIn⟩)]
  rw [Fintype.sum_unique, Fintype.prod_option]
  change _ = D₂.K w x y t.1 * ∏ u : {u : sh'.Pos // D₂.π u = w},
    D₁.K u.1 (D₂.argOut w u x y t.1) (D₂.argIn w u x y t.1) (t.2 u)
  congr 1
  · rw [← W₂.pK_parity w x y t.1]
    congr 1
    funext j
    have he1 : (SliceMap.id_inputMap (n := sh''.nBits w + compTau W₁ W₂ w) le_rfl).toFin
        (Fin.castAdd 0 ((compSliceK_map W₁ W₂ w none).toFin j)) =
        Fin.cast (Nat.add_assoc _ _ _)
          (Fin.castAdd (compS W₁ D₂ w) ((W₂.κ_map w).toFin j)) := by
      apply Fin.ext
      change (SliceMap.id _).apply (SliceMap.apply (W₂.κ w) j) = (W₂.κ w).apply j
      have hlt : (W₂.κ w).apply j < sh''.nBits w + compTau W₁ W₂ w :=
        (SliceMap.apply_lt (W₂.κ_map w).2.2.1 ((W₂.κ_map w).2.1 j j.isLt)).trans_le
          (by unfold compTau compS; omega)
      rw [SliceMap.id_apply hlt]
    have h0 : ∀ (z0 : Fin 0 → Bool), Fin.append
        (fun j => Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)
          ((SliceMap.id_inputMap le_rfl).toFin j))
        z0 ((compSliceK_map W₁ W₂ w none).toFin j) =
        Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)
          (Fin.cast (Nat.add_assoc _ _ _)
            (Fin.castAdd (compS W₁ D₂ w) ((W₂.κ_map w).toFin j))) := by
      intro z0
      rw [sp_fin_append_lt _ _ ((compSliceK_map W₁ W₂ w none).toFin j).isLt]
      exact congrArg (Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)) he1
    rw [h0]
    generalize (W₂.κ_map w).toFin j = m
    induction m using Fin.addCases with
    | left a =>
      have e : Fin.cast (Nat.add_assoc (sh''.nBits w) (W₂.τ w) (compS W₁ D₂ w))
          (Fin.castAdd (compS W₁ D₂ w) (Fin.castAdd (W₂.τ w) a)) =
          Fin.castAdd (compTau W₁ W₂ w) a := Fin.ext rfl
      rw [e, Fin.append_left, Fin.append_left]
    | right b =>
      have e : Fin.cast (Nat.add_assoc (sh''.nBits w) (W₂.τ w) (compS W₁ D₂ w))
          (Fin.castAdd (compS W₁ D₂ w) (Fin.natAdd (sh''.nBits w) b)) =
          Fin.natAdd (sh''.nBits w) (Fin.castAdd (compS W₁ D₂ w) b) := Fin.ext rfl
      rw [e, Fin.append_right, Fin.append_right]
      exact compEncT_left W₁ W₂ w t b
  · refine Finset.prod_congr rfl fun u _ => ?_
    rw [← W₁.pK_parity u.1 _ _ (t.2 u)]
    congr 1
    funext j
    have he1 : (SliceMap.id_inputMap (n := sh''.nBits w + compTau W₁ W₂ w) le_rfl).toFin
        (Fin.castAdd 0 ((compSliceK_map W₁ W₂ w (some u)).toFin j)) =
        (compMidSlice_map W₁ W₂ w u).toFin ((W₁.κ_map u.1).toFin j) := by
      apply Fin.ext
      change (SliceMap.id _).apply ((compSliceK W₁ W₂ w (some u)).apply j) =
        (compMidSlice W₁ W₂ w u).apply ((W₁.κ u.1).apply j)
      have hlt : (compSliceK W₁ W₂ w (some u)).apply j < sh''.nBits w + compTau W₁ W₂ w :=
        SliceMap.apply_lt (compSliceK_map W₁ W₂ w (some u)).2.2.1
          ((compSliceK_map W₁ W₂ w (some u)).2.1 j j.isLt)
      rw [SliceMap.id_apply hlt]
      exact SliceMap.comp_apply (W₁.κ_map u.1) (compMidSlice_map W₁ W₂ w u) j.isLt
    have h0 : ∀ (z0 : Fin 0 → Bool), Fin.append
        (fun j => Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)
          ((SliceMap.id_inputMap le_rfl).toFin j))
        z0 ((compSliceK_map W₁ W₂ w (some u)).toFin j) =
        Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)
          ((compMidSlice_map W₁ W₂ w u).toFin ((W₁.κ_map u.1).toFin j)) := by
      intro z0
      rw [sp_fin_append_lt _ _ ((compSliceK_map W₁ W₂ w (some u)).toFin j).isLt]
      exact congrArg (Fin.append (sh''.enc w (x, y)) (compEncT W₁ W₂ w t)) he1
    rw [h0]
    exact compMidSlice_spec W₁ W₂ w u x y t ((W₁.κ_map u.1).toFin j)

/-- Composition of slice-wired local data, matching `LocalData.comp`. -/
noncomputable def comp (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie) :
    SymWiredLocalData (D₁.comp D₂) lib trie where
  τ := compTau W₁ W₂
  encT := compEncT W₁ W₂
  μ := compSlice W₁ W₂
  μ_map := compSlice_map W₁ W₂
  wire := comp_wire W₁ W₂
  pK := compK W₁ W₂
  pK_lib _ := rfl
  pK_trie _ := rfl
  pK_wf w := by
    have hlt := (W₂.pK_wf w).libTrieOK
    rw [W₂.pK_lib w, W₂.pK_trie w] at hlt
    exact SymbolicTermProg.conjSymF_wellFormed _ _ _ _ _ _ hlt
      (compFamK_lib W₁ W₂ w) (compSliceK_map W₁ W₂ w) (compFamK_wf W₁ W₂ w)
      (fun o op hop => (compFamK_ops W₁ W₂ w o op hop).2.selIn)
  pK_ops w := SymbolicTermProg.conjSymF_selHid _ _ _ _ _ _ (compSliceK_map W₁ W₂ w)
    (compFamK_ops W₁ W₂ w)
  κ w := SliceMap.id (sh''.nBits w + compTau W₁ W₂ w)
  κ_map _ := SliceMap.id_inputMap le_rfl
  pK_parity := compK_parity W₁ W₂

theorem comp_tau (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) :
    (W₁.comp W₂).τ w = W₂.τ w + ∑ u : {u : sh'.Pos // D₂.π u = w}, W₁.τ u.1 := rfl

theorem comp_κ_length (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) : ((W₁.comp W₂).κ w).length = 1 := rfl

theorem comp_μ_length_le (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) (v : {v : sh.Pos // (D₁.comp D₂).π v = w}) :
    ((W₁.comp W₂).μ w v).length ≤
      (W₁.μ (D₁.π v.1) ⟨v.1, rfl⟩).length * ((W₂.μ w ⟨D₁.π v.1, v.2⟩).length + 1) :=
  compSlice_length_le W₁ W₂ w v

theorem comp_pK_numHid (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie)
    (w : sh''.Pos) :
    ((W₁.comp W₂).pK w).numHid =
      (W₂.pK w).numHid + ∑ u : {u : sh'.Pos // D₂.π u = w}, (W₁.pK u.1).numHid := by
  change (compK W₁ W₂ w).numHid = _
  unfold compK
  rw [SymbolicTermProg.conjSymF_numHid, Fintype.sum_option, Nat.zero_add]
  rfl

theorem comp_pK_ops_length_le (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos) :
    ((W₁.comp W₂).pK w).ops.length ≤
      ((W₂.pK w).ops.map fun op => 1 + op.argsLen * ((W₂.κ w).length + 1)).sum +
        ∑ u : {u : sh'.Pos // D₂.π u = w}, ((W₁.pK u.1).ops.map fun op =>
          1 + op.argsLen * ((W₁.κ u.1).length * ((W₂.μ w u).length + 1) + 1)).sum := by
  change (compK W₁ W₂ w).ops.length ≤ _
  unfold compK
  have h := SymbolicTermProg.conjSymF_ops_length_le (sh''.nBits w + compTau W₁ W₂ w) 0 lib trie
    (compFamK W₁ W₂ w) (compSliceK W₁ W₂ w)
  rw [Fintype.sum_option] at h
  have h2 : ∑ u : {u : sh'.Pos // D₂.π u = w},
      ((W₁.pK u.1).ops.map fun op =>
        1 + op.argsLen * ((compSliceK W₁ W₂ w (some u)).length + 1)).sum ≤
      ∑ u : {u : sh'.Pos // D₂.π u = w}, ((W₁.pK u.1).ops.map fun op =>
        1 + op.argsLen * ((W₁.κ u.1).length * ((W₂.μ w u).length + 1) + 1)).sum := by
    refine Finset.sum_le_sum fun u _ => sum_map_le _ _ _ fun op _ => ?_
    have hl : (compSliceK W₁ W₂ w (some u)).length ≤
        (W₁.κ u.1).length * ((W₂.μ w u).length + 1) :=
      (SliceMap.comp_length_le _ _).trans (le_of_eq (by rw [compMidSlice_length]))
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl 1)) 1
  exact h.trans (Nat.add_le_add_left h2 _)

theorem comp_pK_argsLen_le (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) (A : ℕ)
    (h₁ : ∀ u, ∀ op ∈ (W₁.pK u).ops, op.argsLen ≤ A)
    (h₂ : ∀ w, ∀ op ∈ (W₂.pK w).ops, op.argsLen ≤ A) (w : sh''.Pos) :
    ∀ op ∈ ((W₁.comp W₂).pK w).ops, op.argsLen ≤ A := by
  refine SymbolicTermProg.conjSymF_argsLen_le _ _ _ _ _ _ A fun o => ?_
  cases o with
  | none => exact h₂ w
  | some u => exact h₁ u.1

/-- Apply a two-step composition of slice-wired moves to symbolic factors. -/
noncomputable def applySymComp (W₁ : SymWiredLocalData D₁ lib trie)
    (W₂ : SymWiredLocalData D₂ lib trie) {F : sh.Factors} (C : SymFactors sh F lib trie) :
    SymFactors sh'' (D₂.apply (D₁.apply F)) lib trie :=
  ((W₁.comp W₂).applySym C).congr (LocalData.apply_comp D₁ D₂ F)

end comp

/-! ### Additional blockwise slice-map and concatenation helpers -/

section ConcatHelpers

theorem labelBlockEquiv_val {ι : Type} [Fintype ι] (w : ι → ℕ) (i : ι) (j : Fin (w i)) :
    (FGState.labelBlockEquiv w ⟨i, j⟩ : ℕ) = blockOff w i + j := by
  change ((finSigmaFinEquiv (FGState.labelSigmaReindex (Fintype.equivFin ι) w ⟨i, j⟩) :
    Fin (∑ k, w ((Fintype.equivFin ι).symm k))) : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  rfl

theorem concatLabelEquiv_apply {ι : Type} [Fintype ι] (w : ι → ℕ) {N : ℕ} (h : N = ∑ i, w i)
    (u : Fin N → ZMod 2) (i : ι) (j : Fin (w i)) (hij : blockOff w i + j < N) :
    FGState.concatLabelEquiv w h u i j = u ⟨blockOff w i + j, hij⟩ := by
  have he : ((FGState.labelBlockEquiv w).trans (finCongr h.symm) ⟨i, j⟩ : Fin N) =
      ⟨blockOff w i + j, hij⟩ := Fin.ext (labelBlockEquiv_val w i j)
  rw [← he]
  rfl

theorem concatLabelEquiv_symm_apply {ι : Type} [Fintype ι] (w : ι → ℕ) {N : ℕ}
    (h : N = ∑ i, w i) (s : (i : ι) → Fin (w i) → ZMod 2) (i : ι) (j : Fin (w i))
    (hij : blockOff w i + j < N) :
    (FGState.concatLabelEquiv w h).symm s ⟨blockOff w i + j, hij⟩ = s i j := by
  rw [← concatLabelEquiv_apply w h ((FGState.concatLabelEquiv w h).symm s) i j hij,
    Equiv.apply_symm_apply]

theorem blockOff_disjoint {α : Type} [Fintype α] (b : α → ℕ) (a c : α) (hac : a ≠ c) (i : ℕ)
    (ha1 : blockOff b a ≤ i) (ha2 : i < blockOff b a + b a) :
    ¬ (blockOff b c ≤ i ∧ i < blockOff b c + b c) := by
  intro ⟨hc1, hc2⟩
  have h1 : (blockEquiv b ⟨a, ⟨i - blockOff b a, by omega⟩⟩ : ℕ) = i := by
    rw [blockEquiv_val]
    change blockOff b a + (i - blockOff b a) = i
    omega
  have h2 : (blockEquiv b ⟨c, ⟨i - blockOff b c, by omega⟩⟩ : ℕ) = i := by
    rw [blockEquiv_val]
    change blockOff b c + (i - blockOff b c) = i
    omega
  have heq := (blockEquiv b).injective (Fin.ext (h1.trans h2.symm))
  cases heq
  exact hac rfl

theorem blockOff_covers {α : Type} [Fintype α] (b : α → ℕ) {N : ℕ} (hN : N = ∑ a, b a)
    (i : ℕ) (hi : i < N) : ∃ a, blockOff b a ≤ i ∧ i < blockOff b a + b a := by
  obtain ⟨⟨a, l⟩, hq⟩ : ∃ q, (blockEquiv b).symm ⟨i, hN ▸ hi⟩ = q := ⟨_, rfl⟩
  have hv : (blockEquiv b ⟨a, l⟩ : ℕ) = i := by
    rw [← hq, Equiv.apply_symm_apply]
  rw [blockEquiv_val] at hv
  exact ⟨a, by omega, by have := l.isLt; omega⟩

theorem blockOff_blockSliceMap_inputMap {α : Type} [Fintype α] (b : α → ℕ) {N M : ℕ}
    (hN : N = ∑ a, b a) (sub : α → SliceMap) (hsub : ∀ a, (sub a).InputMap (b a) M) :
    (SliceMap.blockSliceMap α (blockOff b) sub).InputMap N M :=
  SliceMap.blockSliceMap_inputMap b (blockOff b) sub hsub (blockOff_disjoint b)
    (blockOff_covers b hN) fun a => hN ▸ blockOff_add_le b a

theorem blockOff_blockSliceMap_apply {α : Type} [Fintype α] (b : α → ℕ) {M : ℕ}
    (sub : α → SliceMap) (hsub : ∀ a, (sub a).InputMap (b a) M) (a : α) {l : ℕ}
    (hl : l < b a) :
    (SliceMap.blockSliceMap α (blockOff b) sub).apply (blockOff b a + l) = (sub a).apply l :=
  SliceMap.blockSliceMap_apply b (blockOff b) sub hsub (blockOff_disjoint b) a hl

end ConcatHelpers

/-! ### Generic `ofEquiv`, `id`, and arc-blockwise `ofArcEquiv` constructors -/

section BasicMoves

/-- Slice-wired local data for `LocalData.ofEquiv` given a per-position `SliceMap`. -/
noncomputable def ofEquiv {sh sh' : FGShape} (e : sh.Pos ≃ sh'.Pos)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.InLab (e.symm w))
    (hlt : LibTrieOK lib trie) (μ₀ : sh'.Pos → SliceMap)
    (hμ₀ : ∀ w, (μ₀ w).InputMap (sh.nBits (e.symm w)) (sh'.nBits w))
    (hwire : ∀ w x y (j : Fin (sh.nBits (e.symm w))),
      sh.enc (e.symm w) (aOut w x y, aIn w x y) j =
        sh'.enc w (x, y) ((hμ₀ w).toFin j)) :
    SymWiredLocalData (LocalData.ofEquiv e aOut aIn) lib trie where
  τ _ := 0
  encT _ :=
    { toFun := fun _ _ => false
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => i.elim0 }
  μ w _ := μ₀ w
  μ_map w v := by
    rcases v with ⟨v, hv⟩
    have hve : v = e.symm w := e.eq_symm_apply.mpr hv
    subst hve
    exact (hμ₀ w).mono (Nat.le_add_right (sh'.nBits w) 0)
  wire w v x y t j := by
    rcases v with ⟨v, hv⟩
    have hve : v = e.symm w := e.eq_symm_apply.mpr hv
    subst hve
    let j' : Fin (sh.nBits (e.symm w)) := j
    have h1 := hwire w x y j'
    change sh.enc (e.symm w)
        (sh.castOut (e.symm_apply_eq.mpr hv.symm) (aOut w x y),
         sh.castIn (e.symm_apply_eq.mpr hv.symm) (aIn w x y)) j' = _
    rw [FGShape.enc_cast (e.symm_apply_eq.mpr hv.symm)]
    have hc : Fin.cast (congrArg sh.nBits (e.symm_apply_eq.mpr hv.symm).symm) j' = j' := rfl
    rw [hc, h1]
    change _ = Fin.append (sh'.enc w (x, y)) _ (Fin.castAdd 0 ((hμ₀ w).toFin j'))
    rw [Fin.append_left]
  pK _ := emptySymProg 0 lib trie
  pK_lib _ := rfl
  pK_trie _ := rfl
  pK_wf _ := emptySymProg_wellFormed hlt
  pK_ops _ _ hop := by simp [emptySymProg] at hop
  κ _ := []
  κ_map w := SliceMap.empty_inputMap _
  pK_parity _ _ _ _ := emptySymProg_parityAnd _ _ _ _

/-- Arc-blockwise specialization of `ofEquiv`. -/
noncomputable def ofArcEquiv {sh sh' : FGShape} (e : sh.Pos ≃ sh'.Pos)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.InLab (e.symm w))
    (hlt : LibTrieOK lib trie)
    (subOut : ∀ w, {a : sh.Arc // sh.src a = e.symm w} → SliceMap)
    (subIn : ∀ w, {a : sh.Arc // sh.dst a = e.symm w} → SliceMap)
    (hOut : ∀ w a, (subOut w a).InputMap (sh.b a.1) (sh'.nBits w))
    (hIn : ∀ w a, (subIn w a).InputMap (sh.b a.1) (sh'.nBits w))
    (hwireOut : ∀ w x y a (l : Fin (sh.b a.1)),
      zmod2Bool (aOut w x y a l) = sh'.enc w (x, y)
        ⟨(subOut w a).apply l, SliceMap.apply_lt (hOut w a).2.2.1 ((hOut w a).2.1 l l.isLt)⟩)
    (hwireIn : ∀ w x y a (l : Fin (sh.b a.1)),
      zmod2Bool (aIn w x y a l) = sh'.enc w (x, y)
        ⟨(subIn w a).apply l, SliceMap.apply_lt (hIn w a).2.2.1 ((hIn w a).2.1 l l.isLt)⟩) :
    SymWiredLocalData (LocalData.ofEquiv e aOut aIn) lib trie :=
  ofEquiv e aOut aIn hlt
    (fun w => sh.arcSliceMap (e.symm w) (subOut w) (subIn w))
    (fun w => sh.arcSliceMap_inputMap (e.symm w) (subOut w) (subIn w) (hOut w) (hIn w))
    fun w x y j => by
      cases hq : (sh.bitIdxEquiv (e.symm w)).symm j with
      | inl p =>
        rcases p with ⟨a, l⟩
        have hj : (sh.bitIdxEquiv (e.symm w) (Sum.inl ⟨a, l⟩) : ℕ) = (j : ℕ) := by
          rw [← hq, Equiv.apply_symm_apply]
        have hj' : j = sh.bitIdxEquiv (e.symm w) (Sum.inl ⟨a, l⟩) := Fin.ext hj.symm
        rw [hj', sh.enc_out, hwireOut w x y a l]
        refine congrArg (sh'.enc w (x, y)) (Fin.ext ?_)
        change _ = (sh.arcSliceMap (e.symm w) (subOut w) (subIn w)).apply
          (sh.bitIdxEquiv (e.symm w) (Sum.inl ⟨a, l⟩))
        rw [sh.bitIdxEquiv_inl, sh.arcSliceMap_apply_out _ _ _ (hOut w) (hIn w) a l.isLt]
      | inr p =>
        rcases p with ⟨a, l⟩
        have hj : (sh.bitIdxEquiv (e.symm w) (Sum.inr ⟨a, l⟩) : ℕ) = (j : ℕ) := by
          rw [← hq, Equiv.apply_symm_apply]
        have hj' : j = sh.bitIdxEquiv (e.symm w) (Sum.inr ⟨a, l⟩) := Fin.ext hj.symm
        rw [hj', sh.enc_in, hwireIn w x y a l]
        refine congrArg (sh'.enc w (x, y)) (Fin.ext ?_)
        change _ = (sh.arcSliceMap (e.symm w) (subOut w) (subIn w)).apply
          (sh.bitIdxEquiv (e.symm w) (Sum.inr ⟨a, l⟩))
        rw [sh.bitIdxEquiv_inr, sh.arcSliceMap_apply_in _ _ _ (hOut w) (hIn w) a l.isLt]

theorem ofArcEquiv_μ_length {sh sh' : FGShape} (e : sh.Pos ≃ sh'.Pos)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.InLab (e.symm w))
    (hlt : LibTrieOK lib trie)
    (subOut : ∀ w, {a : sh.Arc // sh.src a = e.symm w} → SliceMap)
    (subIn : ∀ w, {a : sh.Arc // sh.dst a = e.symm w} → SliceMap)
    (hOut : ∀ w a, (subOut w a).InputMap (sh.b a.1) (sh'.nBits w))
    (hIn : ∀ w a, (subIn w a).InputMap (sh.b a.1) (sh'.nBits w))
    (hwireOut : ∀ w x y a (l : Fin (sh.b a.1)),
      zmod2Bool (aOut w x y a l) = sh'.enc w (x, y)
        ⟨(subOut w a).apply l, SliceMap.apply_lt (hOut w a).2.2.1 ((hOut w a).2.1 l l.isLt)⟩)
    (hwireIn : ∀ w x y a (l : Fin (sh.b a.1)),
      zmod2Bool (aIn w x y a l) = sh'.enc w (x, y)
        ⟨(subIn w a).apply l, SliceMap.apply_lt (hIn w a).2.2.1 ((hIn w a).2.1 l l.isLt)⟩)
    (w : sh'.Pos) (v : {v : sh.Pos // (LocalData.ofEquiv e aOut aIn).π v = w}) :
    ((ofArcEquiv e aOut aIn hlt subOut subIn hOut hIn hwireOut hwireIn).μ w v).length =
      ∑ a, (subOut w a).length + ∑ a, (subIn w a).length :=
  sh.arcSliceMap_length (e.symm w) (subOut w) (subIn w)

/-- Slice-wired local data for `LocalData.id` (one slice per position, zero kernel ops). -/
noncomputable def id (sh : FGShape) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (LocalData.id sh) lib trie :=
  @ofEquiv lib trie sh sh (Equiv.refl sh.Pos) (fun _ x _ => x) (fun _ _ y => y) hlt
    (fun w => SliceMap.id (sh.nBits w)) (fun _ => SliceMap.id_inputMap le_rfl)
    fun w x y j => congrArg (sh.enc w (x, y)) (Fin.ext (SliceMap.id_apply j.isLt).symm)

theorem id_μ_length (sh : FGShape) (hlt : LibTrieOK lib trie) (w : sh.Pos)
    (v : {v : sh.Pos // (LocalData.id sh).π v = w}) :
    ((id sh hlt).μ w v).length = 1 := rfl

theorem id_κ_length (sh : FGShape) (hlt : LibTrieOK lib trie) (w : sh.Pos) :
    ((id sh hlt).κ w).length = 0 := rfl

theorem id_pK_ops (sh : FGShape) (hlt : LibTrieOK lib trie) (w : sh.Pos) :
    ((id sh hlt).pK w).ops = [] := rfl

end BasicMoves

end SymWiredLocalData

namespace SymWiredLocalData

variable {lib : List TermCircuit} {trie : List PrefixTrieNode}

/-! ### `mergeLocal` -/

section Merge

variable (sh : FGShape) {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')

/-- Internal arcs hosted at `w'`. -/
abbrev MergeHostArc (w' : P') : Type :=
  {e : sh.dummy.IntArc π // π (sh.dummy.src e.1) = w'}

/-- Total internal-arc bits hosted at `w'`. -/
def mergeTau (w' : P') : ℕ :=
  ∑ e : MergeHostArc sh π w', sh.b e.1.1

/-- Internal-arc block encoding of `HostLabels π w'`. -/
noncomputable def mergeEncT (w' : P') :
    sh.dummy.HostLabels π w' ≃ (Fin (mergeTau sh π w') → Bool) :=
  blockBoolEquiv (fun e : MergeHostArc sh π w' => sh.b e.1.1)

/-- Sub-slice for an outgoing arc of `v` under `mergeLocal`. -/
noncomputable def mergeSubOut (w' : P') (v : {v : sh.Pos // π v = w'})
    (e : {e : sh.Arc // sh.src e = v.1}) : SliceMap :=
  if h : π (sh.src e.1) = π (sh.dst e.1) then
    SliceMap.single ((sh.mergeShape π).nBits w' +
      blockOff (fun e : MergeHostArc sh π w' => sh.b e.1.1)
        ⟨⟨e.1, h⟩, by change π (sh.src e.1) = w'; rw [e.2]; exact v.2⟩)
      (sh.b e.1)
  else
    SliceMap.single ((sh.mergeShape π).outOff w'
      ⟨⟨e.1, h⟩, by change π (sh.src e.1) = w'; rw [e.2]; exact v.2⟩)
      (sh.b e.1)

/-- Sub-slice for an incoming arc of `v` under `mergeLocal`. -/
noncomputable def mergeSubIn (w' : P') (v : {v : sh.Pos // π v = w'})
    (e : {e : sh.Arc // sh.dst e = v.1}) : SliceMap :=
  if h : π (sh.src e.1) = π (sh.dst e.1) then
    SliceMap.single ((sh.mergeShape π).nBits w' +
      blockOff (fun e : MergeHostArc sh π w' => sh.b e.1.1)
        ⟨⟨e.1, h⟩, by change π (sh.src e.1) = w'; rw [h, e.2]; exact v.2⟩) (sh.b e.1)
  else
    SliceMap.single ((sh.mergeShape π).inOff w'
      ⟨⟨e.1, h⟩, by change π (sh.dst e.1) = w'; rw [e.2]; exact v.2⟩)
      (sh.b e.1)

theorem mergeSubOut_length (w' : P') (v : {v : sh.Pos // π v = w'})
    (e : {e : sh.Arc // sh.src e = v.1}) : (mergeSubOut sh π w' v e).length = 1 := by
  unfold mergeSubOut
  split_ifs <;> rfl

theorem mergeSubIn_length (w' : P') (v : {v : sh.Pos // π v = w'})
    (e : {e : sh.Arc // sh.dst e = v.1}) : (mergeSubIn sh π w' v e).length = 1 := by
  unfold mergeSubIn
  split_ifs <;> rfl

theorem mergeSubOut_map (w' : P') (v : {v : sh.Pos // π v = w'})
    (e : {e : sh.Arc // sh.src e = v.1}) :
    (mergeSubOut sh π w' v e).InputMap (sh.b e.1)
      ((sh.mergeShape π).nBits w' + mergeTau sh π w') := by
  unfold mergeSubOut
  split_ifs with h
  · have hb := blockOff_add_le (fun e : MergeHostArc sh π w' => sh.b e.1.1)
      ⟨⟨e.1, h⟩, by change π (sh.src e.1) = w'; rw [e.2]; exact v.2⟩
    dsimp only at hb
    exact SliceMap.single_inputMap (by unfold mergeTau; omega)
  · have ho := (sh.mergeShape π).outOff_add_le w'
      ⟨⟨e.1, h⟩, by change π (sh.src e.1) = w'; rw [e.2]; exact v.2⟩
    change _ + sh.b e.1 ≤ _ at ho
    unfold FGShape.nBits
    exact SliceMap.single_inputMap (by omega)

theorem mergeSubIn_map (w' : P') (v : {v : sh.Pos // π v = w'})
    (e : {e : sh.Arc // sh.dst e = v.1}) :
    (mergeSubIn sh π w' v e).InputMap (sh.b e.1)
      ((sh.mergeShape π).nBits w' + mergeTau sh π w') := by
  unfold mergeSubIn
  split_ifs with h
  · have hb := blockOff_add_le (fun e : MergeHostArc sh π w' => sh.b e.1.1)
      ⟨⟨e.1, h⟩, by change π (sh.src e.1) = w'; rw [h, e.2]; exact v.2⟩
    dsimp only at hb
    exact SliceMap.single_inputMap (by unfold mergeTau; omega)
  · have hi := (sh.mergeShape π).inOff_add_le w'
      ⟨⟨e.1, h⟩, by change π (sh.dst e.1) = w'; rw [e.2]; exact v.2⟩
    change _ + sh.b e.1 ≤ (sh.mergeShape π).nBits w' at hi
    exact SliceMap.single_inputMap (by omega)

/-- Slice-wired local data for `mergeLocal π`: one slice per incident arc of `v`, zero kernel
ops. -/
noncomputable def merge (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (sh.mergeLocal π) lib trie where
  τ := mergeTau sh π
  encT := mergeEncT sh π
  μ w' v := sh.arcSliceMap v.1 (mergeSubOut sh π w' v) (mergeSubIn sh π w' v)
  μ_map w' v := sh.arcSliceMap_inputMap v.1 (mergeSubOut sh π w' v) (mergeSubIn sh π w' v)
    (mergeSubOut_map sh π w' v) (mergeSubIn_map sh π w' v)
  wire w' v x y t j := by
    cases hq : (sh.bitIdxEquiv v.1).symm j with
    | inl p =>
      rcases p with ⟨e, l⟩
      have hj : j = sh.bitIdxEquiv v.1 (Sum.inl ⟨e, l⟩) :=
        Fin.ext (by rw [← hq, Equiv.apply_symm_apply])
      have hlhs : sh.enc v.1 ((sh.mergeLocal π).argOut w' v x y t,
          (sh.mergeLocal π).argIn w' v x y t) j =
          zmod2Bool (sh.dummy.mergeOutArg π v x t e l) := by
        rw [hj, sh.enc_out]; rfl
      rw [hlhs]
      have hap : (sh.arcSliceMap v.1 (mergeSubOut sh π w' v) (mergeSubIn sh π w' v)).apply j =
          (mergeSubOut sh π w' v e).apply l := by
        have hv : (j : ℕ) = sh.outOff v.1 e + l := by rw [hj, sh.bitIdxEquiv_inl]
        rw [hv, sh.arcSliceMap_apply_out _ _ _ (mergeSubOut_map sh π w' v)
          (mergeSubIn_map sh π w' v) e l.isLt]
      unfold FGState.mergeOutArg
      by_cases h : π (sh.src e.1) = π (sh.dst e.1)
      · rw [dif_pos h]
        have hpi : π (sh.dummy.src e.1) = w' := by
          change π (sh.src e.1) = w'; rw [e.2]; exact v.2
        have hbo : blockOff (fun e : MergeHostArc sh π w' => sh.b e.1.1)
            ⟨⟨e.1, h⟩, hpi⟩ + l < mergeTau sh π w' := by
          have hb := blockOff_add_le (fun e : MergeHostArc sh π w' => sh.b e.1.1)
            ⟨⟨e.1, h⟩, hpi⟩
          dsimp only at hb
          have := l.isLt
          unfold mergeTau at *
          omega
        have hap' : (sh.arcSliceMap v.1 (mergeSubOut sh π w' v) (mergeSubIn sh π w' v)).apply j =
            (sh.mergeShape π).nBits w' +
              (blockOff (fun e : MergeHostArc sh π w' => sh.b e.1.1) ⟨⟨e.1, h⟩, hpi⟩ + l) := by
          rw [hap]
          unfold mergeSubOut
          rw [dif_pos h, SliceMap.single_apply l.isLt]
          omega
        rw [toFin_eq_natAdd _ hap' hbo, Fin.append_right]
        exact (blockBoolEquiv_apply (fun e : MergeHostArc sh π w' => sh.b e.1.1)
          t ⟨⟨e.1, h⟩, hpi⟩ l hbo).symm
      · rw [dif_neg h]
        have hpi : (sh.mergeShape π).src ⟨e.1, h⟩ = w' := by
          change π (sh.src e.1) = w'; rw [e.2]; exact v.2
        have ho : (sh.mergeShape π).outOff w' ⟨⟨e.1, h⟩, hpi⟩ + l <
            (sh.mergeShape π).nBits w' := by
          have hoo := (sh.mergeShape π).outOff_add_le w' ⟨⟨e.1, h⟩, hpi⟩
          change _ + sh.b e.1 ≤ _ at hoo
          have := l.isLt
          unfold FGShape.nBits
          omega
        have hap' : (sh.arcSliceMap v.1 (mergeSubOut sh π w' v) (mergeSubIn sh π w' v)).apply j =
            (sh.mergeShape π).outOff w' ⟨⟨e.1, h⟩, hpi⟩ + l := by
          rw [hap]
          unfold mergeSubOut
          rw [dif_neg h, SliceMap.single_apply l.isLt]
        let e' : {a : (sh.mergeShape π).Arc // (sh.mergeShape π).src a = w'} := ⟨⟨e.1, h⟩, hpi⟩
        let l' : Fin ((sh.mergeShape π).b e'.1) := l
        rw [toFin_eq_castAdd _ hap' ho, Fin.append_left]
        exact ((sh.mergeShape π).enc_outOff_eq w' x y e' l' rfl ho).symm
    | inr p =>
      rcases p with ⟨e, l⟩
      have hj : j = sh.bitIdxEquiv v.1 (Sum.inr ⟨e, l⟩) :=
        Fin.ext (by rw [← hq, Equiv.apply_symm_apply])
      have hlhs : sh.enc v.1 ((sh.mergeLocal π).argOut w' v x y t,
          (sh.mergeLocal π).argIn w' v x y t) j =
          zmod2Bool (sh.dummy.mergeInArg π v y t e l) := by
        rw [hj, sh.enc_in]; rfl
      rw [hlhs]
      have hap : (sh.arcSliceMap v.1 (mergeSubOut sh π w' v) (mergeSubIn sh π w' v)).apply j =
          (mergeSubIn sh π w' v e).apply l := by
        have hv : (j : ℕ) = sh.inOff v.1 e + l := by rw [hj, sh.bitIdxEquiv_inr]
        rw [hv, sh.arcSliceMap_apply_in _ _ _ (mergeSubOut_map sh π w' v)
          (mergeSubIn_map sh π w' v) e l.isLt]
      unfold FGState.mergeInArg
      by_cases h : π (sh.src e.1) = π (sh.dst e.1)
      · rw [dif_pos h]
        have hpi : π (sh.dummy.src e.1) = w' := by
          change π (sh.src e.1) = w'; rw [h, e.2]; exact v.2
        have hbo : blockOff (fun e : MergeHostArc sh π w' => sh.b e.1.1)
            ⟨⟨e.1, h⟩, hpi⟩ + l < mergeTau sh π w' := by
          have hb := blockOff_add_le (fun e : MergeHostArc sh π w' => sh.b e.1.1)
            ⟨⟨e.1, h⟩, hpi⟩
          dsimp only at hb
          have := l.isLt
          unfold mergeTau at *
          omega
        have hap' : (sh.arcSliceMap v.1 (mergeSubOut sh π w' v) (mergeSubIn sh π w' v)).apply j =
            (sh.mergeShape π).nBits w' +
              (blockOff (fun e : MergeHostArc sh π w' => sh.b e.1.1) ⟨⟨e.1, h⟩, hpi⟩ + l) := by
          rw [hap]
          unfold mergeSubIn
          rw [dif_pos h, SliceMap.single_apply l.isLt]
          omega
        rw [toFin_eq_natAdd _ hap' hbo, Fin.append_right]
        exact (blockBoolEquiv_apply (fun e : MergeHostArc sh π w' => sh.b e.1.1)
          t ⟨⟨e.1, h⟩, hpi⟩ l hbo).symm
      · rw [dif_neg h]
        have hpi : (sh.mergeShape π).dst ⟨e.1, h⟩ = w' := by
          change π (sh.dst e.1) = w'; rw [e.2]; exact v.2
        have hi : (sh.mergeShape π).inOff w' ⟨⟨e.1, h⟩, hpi⟩ + l <
            (sh.mergeShape π).nBits w' := by
          have hii := (sh.mergeShape π).inOff_add_le w' ⟨⟨e.1, h⟩, hpi⟩
          change _ + sh.b e.1 ≤ (sh.mergeShape π).nBits w' at hii
          have := l.isLt
          omega
        have hap' : (sh.arcSliceMap v.1 (mergeSubOut sh π w' v) (mergeSubIn sh π w' v)).apply j =
            (sh.mergeShape π).inOff w' ⟨⟨e.1, h⟩, hpi⟩ + l := by
          rw [hap]
          unfold mergeSubIn
          rw [dif_neg h, SliceMap.single_apply l.isLt]
        let e' : {a : (sh.mergeShape π).Arc // (sh.mergeShape π).dst a = w'} := ⟨⟨e.1, h⟩, hpi⟩
        let l' : Fin ((sh.mergeShape π).b e'.1) := l
        rw [toFin_eq_castAdd _ hap' hi, Fin.append_left]
        exact ((sh.mergeShape π).enc_inOff_eq w' x y e' l' rfl hi).symm
  pK _ := emptySymProg 0 lib trie
  pK_lib _ := rfl
  pK_trie _ := rfl
  pK_wf _ := emptySymProg_wellFormed hlt
  pK_ops _ _ hop := by simp [emptySymProg] at hop
  κ _ := []
  κ_map w' := SliceMap.empty_inputMap _
  pK_parity _ _ _ _ := emptySymProg_parityAnd _ _ _ _

theorem merge_μ_length (hlt : LibTrieOK lib trie) (w' : P')
    (v : {v : sh.Pos // (sh.mergeLocal π).π v = w'}) :
    ((merge sh π hlt).μ w' v).length =
      Fintype.card {e : sh.Arc // sh.src e = v.1} +
        Fintype.card {e : sh.Arc // sh.dst e = v.1} := by
  change (sh.arcSliceMap v.1 (mergeSubOut sh π w' v) (mergeSubIn sh π w' v)).length = _
  rw [sh.arcSliceMap_length]
  have h1 : ∀ e, (mergeSubOut sh π w' v e).length = 1 := fun e => mergeSubOut_length sh π w' v e
  have h2 : ∀ e, (mergeSubIn sh π w' v e).length = 1 := fun e => mergeSubIn_length sh π w' v e
  simp [h1, h2]

theorem merge_κ_length (hlt : LibTrieOK lib trie) (w' : P') :
    ((merge sh π hlt).κ w').length = 0 := rfl

theorem merge_pK_ops (hlt : LibTrieOK lib trie) (w' : P') :
    ((merge sh π hlt).pK w').ops = [] := rfl

end Merge

/-! ### Generic moves: `coarsenLocal`, `refineLocal`, `flipLocal`, `padZeroLocal`, `dropZeroLocal`,
`toLaneLocal` -/

section RegroupAndSimple

variable (sh : FGShape)

/-- Slice-wired local data for `coarsenLocal` with `concatLabelEquiv` (one slice per incident
arc, zero kernel ops). -/
noncomputable def coarsen {C : Type} [Fintype C] [DecidableEq C] (g : sh.Arc → C)
    (csrc cdst : C → sh.Pos) (hsrc : ∀ e, sh.src e = csrc (g e))
    (hdst : ∀ e, sh.dst e = cdst (g e)) (bC : C → ℕ)
    (hsum : ∀ c, bC c = ∑ e : {e : sh.Arc // g e = c}, sh.b e.1) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (sh.coarsenLocal g csrc cdst hsrc hdst bC
      fun c => FGState.concatLabelEquiv (fun e : {e : sh.Arc // g e = c} => sh.b e.1) (hsum c))
      lib trie :=
  @ofArcEquiv lib trie sh (sh.coarsenShape csrc cdst bC) (Equiv.refl sh.Pos)
    (sh.coarsenOut g csrc cdst hsrc bC
      fun c => FGState.concatLabelEquiv _ (hsum c))
    (sh.coarsenIn g csrc cdst hdst bC
      fun c => FGState.concatLabelEquiv _ (hsum c))
    hlt
    (fun w e => SliceMap.single
      ((sh.coarsenShape csrc cdst bC).outOff w ⟨g e.1, (hsrc e.1).symm.trans e.2⟩ +
        blockOff (fun f : {f : sh.Arc // g f = g e.1} => sh.b f.1) ⟨e.1, rfl⟩)
      (sh.b e.1))
    (fun w e => SliceMap.single
      ((sh.coarsenShape csrc cdst bC).inOff w ⟨g e.1, (hdst e.1).symm.trans e.2⟩ +
        blockOff (fun f : {f : sh.Arc // g f = g e.1} => sh.b f.1) ⟨e.1, rfl⟩)
      (sh.b e.1))
    (fun w e => SliceMap.single_inputMap (by
      have h1 := blockOff_add_le (fun f : {f : sh.Arc // g f = g e.1} => sh.b f.1) ⟨e.1, rfl⟩
      have h2 := (sh.coarsenShape csrc cdst bC).outOff_add_le w
        ⟨g e.1, (hsrc e.1).symm.trans e.2⟩
      have h3 := hsum (g e.1)
      change _ + bC (g e.1) ≤ _ at h2
      dsimp only at h1
      unfold FGShape.nBits
      omega))
    (fun w e => SliceMap.single_inputMap (by
      have h1 := blockOff_add_le (fun f : {f : sh.Arc // g f = g e.1} => sh.b f.1) ⟨e.1, rfl⟩
      have h2 := (sh.coarsenShape csrc cdst bC).inOff_add_le w
        ⟨g e.1, (hdst e.1).symm.trans e.2⟩
      have h3 := hsum (g e.1)
      change _ + bC (g e.1) ≤ (sh.coarsenShape csrc cdst bC).nBits w at h2
      dsimp only at h1
      omega))
    (fun w x y e l => by
      let bG : {f : sh.Arc // g f = g e.1} → ℕ := fun f => sh.b f.1
      have hbo : blockOff bG ⟨e.1, rfl⟩ + l < bC (g e.1) := by
        have h1 := blockOff_add_le bG ⟨e.1, rfl⟩
        have h3 := hsum (g e.1)
        have := l.isLt
        dsimp only [bG] at h1 ⊢
        omega
      let e' : {c : (sh.coarsenShape csrc cdst bC).Arc //
          (sh.coarsenShape csrc cdst bC).src c = w} :=
        ⟨g e.1, (hsrc e.1).symm.trans e.2⟩
      let l' : Fin ((sh.coarsenShape csrc cdst bC).b e'.1) := ⟨blockOff bG ⟨e.1, rfl⟩ + l, hbo⟩
      rw [(sh.coarsenShape csrc cdst bC).enc_outOff_eq w x y e' l'
        (by rw [SliceMap.single_apply l.isLt]; exact Nat.add_assoc _ _ _)]
      unfold FGShape.coarsenOut
      exact congrArg zmod2Bool
        (concatLabelEquiv_apply _ (hsum (g e.1)) _ ⟨e.1, rfl⟩ l hbo))
    (fun w x y e l => by
      let bG : {f : sh.Arc // g f = g e.1} → ℕ := fun f => sh.b f.1
      have hbo : blockOff bG ⟨e.1, rfl⟩ + l < bC (g e.1) := by
        have h1 := blockOff_add_le bG ⟨e.1, rfl⟩
        have h3 := hsum (g e.1)
        have := l.isLt
        dsimp only [bG] at h1 ⊢
        omega
      let e' : {c : (sh.coarsenShape csrc cdst bC).Arc //
          (sh.coarsenShape csrc cdst bC).dst c = w} :=
        ⟨g e.1, (hdst e.1).symm.trans e.2⟩
      let l' : Fin ((sh.coarsenShape csrc cdst bC).b e'.1) := ⟨blockOff bG ⟨e.1, rfl⟩ + l, hbo⟩
      rw [(sh.coarsenShape csrc cdst bC).enc_inOff_eq w x y e' l'
        (by rw [SliceMap.single_apply l.isLt]; exact Nat.add_assoc _ _ _)]
      unfold FGShape.coarsenIn
      exact congrArg zmod2Bool
        (concatLabelEquiv_apply _ (hsum (g e.1)) _ ⟨e.1, rfl⟩ l hbo))

theorem coarsen_μ_length {C : Type} [Fintype C] [DecidableEq C] (g : sh.Arc → C)
    (csrc cdst : C → sh.Pos) (hsrc : ∀ e, sh.src e = csrc (g e))
    (hdst : ∀ e, sh.dst e = cdst (g e)) (bC : C → ℕ)
    (hsum : ∀ c, bC c = ∑ e : {e : sh.Arc // g e = c}, sh.b e.1) (hlt : LibTrieOK lib trie)
    (w : sh.Pos) (v : {_v : sh.Pos // _ = w}) :
    ((coarsen sh g csrc cdst hsrc hdst bC hsum hlt).μ w v).length =
      Fintype.card {e : sh.Arc // sh.src e = w} +
        Fintype.card {e : sh.Arc // sh.dst e = w} := by
  refine (sh.arcSliceMap_length ((Equiv.refl sh.Pos).symm w) _ _).trans ?_
  change ∑ e : {e : sh.Arc // sh.src e = w}, _ +
    ∑ e : {e : sh.Arc // sh.dst e = w}, _ = _
  simp [SliceMap.single_length]

/-- Slice-wired local data for `refineLocal` with `concatLabelEquiv` (one slice per fiber
member incident to `w`, zero kernel ops). -/
noncomputable def refine {A : Type} [Fintype A] [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ)
    (hsum : ∀ c, sh.b c = ∑ e : {e : A // g e = c}, bA e.1) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (sh.refineLocal g bA
      fun c => FGState.concatLabelEquiv (fun e : {e : A // g e = c} => bA e.1) (hsum c))
      lib trie :=
  @ofArcEquiv lib trie sh (sh.refineShape g bA) (Equiv.refl sh.Pos)
    (sh.refineOut g bA fun c => FGState.concatLabelEquiv _ (hsum c))
    (sh.refineIn g bA fun c => FGState.concatLabelEquiv _ (hsum c))
    hlt
    (fun w c => SliceMap.blockSliceMap {e : A // g e = c.1}
      (blockOff fun e : {e : A // g e = c.1} => bA e.1) fun e =>
        SliceMap.single ((sh.refineShape g bA).outOff w ⟨e.1, (congrArg sh.src e.2).trans c.2⟩)
          (bA e.1))
    (fun w c => SliceMap.blockSliceMap {e : A // g e = c.1}
      (blockOff fun e : {e : A // g e = c.1} => bA e.1) fun e =>
        SliceMap.single ((sh.refineShape g bA).inOff w ⟨e.1, (congrArg sh.dst e.2).trans c.2⟩)
          (bA e.1))
    (fun w c => blockOff_blockSliceMap_inputMap _ (hsum c.1) _ fun e =>
      SliceMap.single_inputMap (by
        have h := (sh.refineShape g bA).outOff_add_le w ⟨e.1, (congrArg sh.src e.2).trans c.2⟩
        change _ + bA e.1 ≤ _ at h
        unfold FGShape.nBits
        omega))
    (fun w c => blockOff_blockSliceMap_inputMap _ (hsum c.1) _ fun e =>
      SliceMap.single_inputMap (by
        have h := (sh.refineShape g bA).inOff_add_le w ⟨e.1, (congrArg sh.dst e.2).trans c.2⟩
        change _ + bA e.1 ≤ (sh.refineShape g bA).nBits w at h
        exact h))
    (fun w x y c l => by
      obtain ⟨⟨e, l'⟩, hq⟩ : ∃ q,
          (FGState.labelBlockEquiv (fun e : {e : A // g e = c.1} => bA e.1)).symm
            (Fin.cast (hsum c.1) l) = q := ⟨_, rfl⟩
      have hlval : (l : ℕ) = blockOff (fun e : {e : A // g e = c.1} => bA e.1) e + l' := by
        have h1 : (Fin.cast (hsum c.1) l : Fin (∑ e : {e : A // g e = c.1}, bA e.1)) =
            FGState.labelBlockEquiv (fun e : {e : A // g e = c.1} => bA e.1) ⟨e, l'⟩ := by
          rw [← hq, Equiv.apply_symm_apply]
        have := congrArg Fin.val h1
        rw [labelBlockEquiv_val] at this
        exact this
      have hl' : l = ⟨blockOff (fun e : {e : A // g e = c.1} => bA e.1) e + l',
          by rw [← hlval]; exact l.isLt⟩ := Fin.ext hlval
      let e' : {a : (sh.refineShape g bA).Arc // (sh.refineShape g bA).src a = w} :=
        ⟨e.1, (congrArg sh.src e.2).trans c.2⟩
      have hap : (SliceMap.blockSliceMap {e : A // g e = c.1}
          (blockOff fun e : {e : A // g e = c.1} => bA e.1) fun e =>
            SliceMap.single ((sh.refineShape g bA).outOff w
              ⟨e.1, (congrArg sh.src e.2).trans c.2⟩) (bA e.1)).apply l =
          (sh.refineShape g bA).outOff w e' + l' := by
        rw [hlval, blockOff_blockSliceMap_apply (M := (sh.refineShape g bA).nBits w)
          (fun e : {e : A // g e = c.1} => bA e.1) _ (fun e => SliceMap.single_inputMap (by
            have h := (sh.refineShape g bA).outOff_add_le w
              ⟨e.1, (congrArg sh.src e.2).trans c.2⟩
            change _ + bA e.1 ≤ _ at h
            unfold FGShape.nBits
            omega)) e l'.isLt, SliceMap.single_apply l'.isLt]
      rw [(sh.refineShape g bA).enc_outOff_eq w x y e' l' hap]
      unfold FGShape.refineOut
      rw [hl', concatLabelEquiv_symm_apply _ (hsum c.1)])
    (fun w x y c l => by
      obtain ⟨⟨e, l'⟩, hq⟩ : ∃ q,
          (FGState.labelBlockEquiv (fun e : {e : A // g e = c.1} => bA e.1)).symm
            (Fin.cast (hsum c.1) l) = q := ⟨_, rfl⟩
      have hlval : (l : ℕ) = blockOff (fun e : {e : A // g e = c.1} => bA e.1) e + l' := by
        have h1 : (Fin.cast (hsum c.1) l : Fin (∑ e : {e : A // g e = c.1}, bA e.1)) =
            FGState.labelBlockEquiv (fun e : {e : A // g e = c.1} => bA e.1) ⟨e, l'⟩ := by
          rw [← hq, Equiv.apply_symm_apply]
        have := congrArg Fin.val h1
        rw [labelBlockEquiv_val] at this
        exact this
      have hl' : l = ⟨blockOff (fun e : {e : A // g e = c.1} => bA e.1) e + l',
          by rw [← hlval]; exact l.isLt⟩ := Fin.ext hlval
      let e' : {a : (sh.refineShape g bA).Arc // (sh.refineShape g bA).dst a = w} :=
        ⟨e.1, (congrArg sh.dst e.2).trans c.2⟩
      have hap : (SliceMap.blockSliceMap {e : A // g e = c.1}
          (blockOff fun e : {e : A // g e = c.1} => bA e.1) fun e =>
            SliceMap.single ((sh.refineShape g bA).inOff w
              ⟨e.1, (congrArg sh.dst e.2).trans c.2⟩) (bA e.1)).apply l =
          (sh.refineShape g bA).inOff w e' + l' := by
        rw [hlval, blockOff_blockSliceMap_apply (M := (sh.refineShape g bA).nBits w)
          (fun e : {e : A // g e = c.1} => bA e.1) _ (fun e => SliceMap.single_inputMap (by
            have h := (sh.refineShape g bA).inOff_add_le w
              ⟨e.1, (congrArg sh.dst e.2).trans c.2⟩
            change _ + bA e.1 ≤ (sh.refineShape g bA).nBits w at h
            exact h)) e l'.isLt, SliceMap.single_apply l'.isLt]
      rw [(sh.refineShape g bA).enc_inOff_eq w x y e' l' hap]
      unfold FGShape.refineIn
      rw [hl', concatLabelEquiv_symm_apply _ (hsum c.1)])

theorem refine_μ_length {A : Type} [Fintype A] [DecidableEq A] (g : A → sh.Arc) (bA : A → ℕ)
    (hsum : ∀ c, sh.b c = ∑ e : {e : A // g e = c}, bA e.1) (hlt : LibTrieOK lib trie)
    (w : sh.Pos) (_v : {_v : sh.Pos // _ = w}) :
    ((refine sh g bA hsum hlt).μ w _v).length =
      Fintype.card {e : A // sh.src (g e) = w} +
        Fintype.card {e : A // sh.dst (g e) = w} := by
  refine (sh.arcSliceMap_length ((Equiv.refl sh.Pos).symm w) _ _).trans ?_
  change ∑ c : {c : sh.Arc // sh.src c = w}, _ +
    ∑ c : {c : sh.Arc // sh.dst c = w}, _ = _
  have h1 : ∑ c : {c : sh.Arc // sh.src c = w}, Fintype.card {e : A // g e = c.1} =
      Fintype.card {e : A // sh.src (g e) = w} := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun ⟨c, e⟩ => ⟨e.1, (congrArg sh.src e.2).trans c.2⟩
        invFun := fun ⟨e, he⟩ => ⟨⟨g e, he⟩, ⟨e, rfl⟩⟩
        left_inv := fun ⟨⟨c, hc⟩, ⟨e, he⟩⟩ => by dsimp only at he; cases he; rfl
        right_inv := fun ⟨e, he⟩ => rfl }
  have h2 : ∑ c : {c : sh.Arc // sh.dst c = w}, Fintype.card {e : A // g e = c.1} =
      Fintype.card {e : A // sh.dst (g e) = w} := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun ⟨c, e⟩ => ⟨e.1, (congrArg sh.dst e.2).trans c.2⟩
        invFun := fun ⟨e, he⟩ => ⟨⟨g e, he⟩, ⟨e, rfl⟩⟩
        left_inv := fun ⟨⟨c, hc⟩, ⟨e, he⟩⟩ => by dsimp only at he; cases he; rfl
        right_inv := fun ⟨e, he⟩ => rfl }
  simp only [SliceMap.blockSliceMap_length, SliceMap.single_length, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_univ]
  rw [h1, h2]

/-- Slice-wired local data for `flipLocal` (one slice per incident arc, zero kernel ops). -/
noncomputable def flip (rev : sh.Arc → Prop) [DecidablePred rev] (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (sh.flipLocal rev) lib trie :=
  @ofArcEquiv lib trie sh (sh.flipShape rev) (Equiv.refl sh.Pos)
    (sh.flipOut rev) (sh.flipIn rev) hlt
    (fun w e => if h : rev e.1 then
      SliceMap.single ((sh.flipShape rev).inOff w
        ⟨e.1, by change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_pos h]; exact e.2⟩)
        (sh.b e.1)
    else
      SliceMap.single ((sh.flipShape rev).outOff w
        ⟨e.1, by change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_neg h]; exact e.2⟩)
        (sh.b e.1))
    (fun w e => if h : rev e.1 then
      SliceMap.single ((sh.flipShape rev).outOff w
        ⟨e.1, by change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_pos h]; exact e.2⟩)
        (sh.b e.1)
    else
      SliceMap.single ((sh.flipShape rev).inOff w
        ⟨e.1, by change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_neg h]; exact e.2⟩)
        (sh.b e.1))
    (fun w e => by
      dsimp only
      split_ifs with h
      · have hi := (sh.flipShape rev).inOff_add_le w ⟨e.1, by
          change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_pos h]; exact e.2⟩
        change _ + sh.b e.1 ≤ (sh.flipShape rev).nBits w at hi
        exact SliceMap.single_inputMap hi
      · have ho := (sh.flipShape rev).outOff_add_le w
          ⟨e.1, by
            change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_neg h]; exact e.2⟩
        change _ + sh.b e.1 ≤ _ at ho
        unfold FGShape.nBits
        exact SliceMap.single_inputMap (by omega))
    (fun w e => by
      dsimp only
      split_ifs with h
      · have ho := (sh.flipShape rev).outOff_add_le w
          ⟨e.1, by
            change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_pos h]; exact e.2⟩
        change _ + sh.b e.1 ≤ _ at ho
        unfold FGShape.nBits
        exact SliceMap.single_inputMap (by omega)
      · have hi := (sh.flipShape rev).inOff_add_le w ⟨e.1, by
          change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_neg h]; exact e.2⟩
        change _ + sh.b e.1 ≤ (sh.flipShape rev).nBits w at hi
        exact SliceMap.single_inputMap hi)
    (fun w x y e l => by
      unfold FGShape.flipOut
      dsimp only
      by_cases h : rev e.1
      · rw [dif_pos h]
        let e' : {a : (sh.flipShape rev).Arc // (sh.flipShape rev).dst a = w} :=
          ⟨e.1, by
            change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_pos h]; exact e.2⟩
        let l' : Fin ((sh.flipShape rev).b e'.1) := l
        exact ((sh.flipShape rev).enc_inOff_eq w x y e' l'
          (by rw [dif_pos h, SliceMap.single_apply l.isLt]) _).symm
      · rw [dif_neg h]
        let e' : {a : (sh.flipShape rev).Arc // (sh.flipShape rev).src a = w} :=
          ⟨e.1, by
            change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_neg h]; exact e.2⟩
        let l' : Fin ((sh.flipShape rev).b e'.1) := l
        exact ((sh.flipShape rev).enc_outOff_eq w x y e' l'
          (by rw [dif_neg h, SliceMap.single_apply l.isLt]) _).symm)
    (fun w x y e l => by
      unfold FGShape.flipIn
      dsimp only
      by_cases h : rev e.1
      · rw [dif_pos h]
        let e' : {a : (sh.flipShape rev).Arc // (sh.flipShape rev).src a = w} :=
          ⟨e.1, by
            change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_pos h]; exact e.2⟩
        let l' : Fin ((sh.flipShape rev).b e'.1) := l
        exact ((sh.flipShape rev).enc_outOff_eq w x y e' l'
          (by rw [dif_pos h, SliceMap.single_apply l.isLt]) _).symm
      · rw [dif_neg h]
        let e' : {a : (sh.flipShape rev).Arc // (sh.flipShape rev).dst a = w} :=
          ⟨e.1, by
            change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_neg h]; exact e.2⟩
        let l' : Fin ((sh.flipShape rev).b e'.1) := l
        exact ((sh.flipShape rev).enc_inOff_eq w x y e' l'
          (by rw [dif_neg h, SliceMap.single_apply l.isLt]) _).symm)

theorem flip_μ_length (rev : sh.Arc → Prop) [DecidablePred rev] (hlt : LibTrieOK lib trie)
    (w : sh.Pos) (v : {_v : sh.Pos // _ = w}) :
    ((flip sh rev hlt).μ w v).length =
      Fintype.card {e : sh.Arc // sh.src e = w} +
        Fintype.card {e : sh.Arc // sh.dst e = w} := by
  refine (sh.arcSliceMap_length ((Equiv.refl sh.Pos).symm w) _ _).trans ?_
  change ∑ e : {e : sh.Arc // sh.src e = w}, _ +
    ∑ e : {e : sh.Arc // sh.dst e = w}, _ = _
  have h1 : ∀ e : {e : sh.Arc // sh.src e = w}, (if h : rev e.1 then
      SliceMap.single ((sh.flipShape rev).inOff w ⟨e.1, by
        change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_pos h]; exact e.2⟩)
        (sh.b e.1)
    else
      SliceMap.single ((sh.flipShape rev).outOff w ⟨e.1, by
        change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_neg h]; exact e.2⟩)
        (sh.b e.1)).length = 1 := by
    intro e; split_ifs <;> rfl
  have h2 : ∀ e : {e : sh.Arc // sh.dst e = w}, (if h : rev e.1 then
      SliceMap.single ((sh.flipShape rev).outOff w ⟨e.1, by
        change (if rev e.1 then sh.dst e.1 else sh.src e.1) = w; rw [if_pos h]; exact e.2⟩)
        (sh.b e.1)
    else
      SliceMap.single ((sh.flipShape rev).inOff w ⟨e.1, by
        change (if rev e.1 then sh.src e.1 else sh.dst e.1) = w; rw [if_neg h]; exact e.2⟩)
        (sh.b e.1)).length = 1 := by
    intro e; split_ifs <;> rfl
  simp [h1, h2]

/-- Slice-wired local data for `padZeroLocal` (one slice per old incident arc, zero kernel ops). -/
noncomputable def padZero (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → sh.Pos)
    (hlt : LibTrieOK lib trie) : SymWiredLocalData (sh.padZeroLocal Z zsrc zdst) lib trie :=
  @ofArcEquiv lib trie sh (sh.padZeroShape Z zsrc zdst) (Equiv.refl sh.Pos)
    (sh.padZeroOut Z zsrc zdst) (sh.padZeroIn Z zsrc zdst) hlt
    (fun w e => SliceMap.single ((sh.padZeroShape Z zsrc zdst).outOff w ⟨Sum.inl e.1, e.2⟩)
      (sh.b e.1))
    (fun w e => SliceMap.single ((sh.padZeroShape Z zsrc zdst).inOff w ⟨Sum.inl e.1, e.2⟩)
      (sh.b e.1))
    (fun w e => SliceMap.single_inputMap (by
      have h := (sh.padZeroShape Z zsrc zdst).outOff_add_le w ⟨Sum.inl e.1, e.2⟩
      change _ + sh.b e.1 ≤ _ at h
      unfold FGShape.nBits
      omega))
    (fun w e => SliceMap.single_inputMap (by
      have h := (sh.padZeroShape Z zsrc zdst).inOff_add_le w ⟨Sum.inl e.1, e.2⟩
      change _ + sh.b e.1 ≤ (sh.padZeroShape Z zsrc zdst).nBits w at h
      exact h))
    (fun w x y e l => by
      let e' : {a : (sh.padZeroShape Z zsrc zdst).Arc //
          (sh.padZeroShape Z zsrc zdst).src a = w} := ⟨Sum.inl e.1, e.2⟩
      let l' : Fin ((sh.padZeroShape Z zsrc zdst).b e'.1) := l
      exact ((sh.padZeroShape Z zsrc zdst).enc_outOff_eq w x y e' l'
        (SliceMap.single_apply l.isLt) _).symm)
    (fun w x y e l => by
      let e' : {a : (sh.padZeroShape Z zsrc zdst).Arc //
          (sh.padZeroShape Z zsrc zdst).dst a = w} := ⟨Sum.inl e.1, e.2⟩
      let l' : Fin ((sh.padZeroShape Z zsrc zdst).b e'.1) := l
      exact ((sh.padZeroShape Z zsrc zdst).enc_inOff_eq w x y e' l'
        (SliceMap.single_apply l.isLt) _).symm)

theorem padZero_μ_length (Z : Type) [Fintype Z] [DecidableEq Z] (zsrc zdst : Z → sh.Pos)
    (hlt : LibTrieOK lib trie) (w : sh.Pos) (v : {_v : sh.Pos // _ = w}) :
    ((padZero sh Z zsrc zdst hlt).μ w v).length =
      Fintype.card {e : sh.Arc // sh.src e = w} +
        Fintype.card {e : sh.Arc // sh.dst e = w} := by
  refine (sh.arcSliceMap_length ((Equiv.refl sh.Pos).symm w) _ _).trans ?_
  change ∑ e : {e : sh.Arc // sh.src e = w}, _ +
    ∑ e : {e : sh.Arc // sh.dst e = w}, _ = _
  simp [SliceMap.single_length]

/-- Slice-wired local data for `dropZeroLocal` (at most one slice per incident arc, zero kernel
ops). -/
noncomputable def dropZero (keep : sh.Arc → Prop) [DecidablePred keep]
    (hz : ∀ e, ¬ keep e → sh.b e = 0) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (sh.dropZeroLocal keep hz) lib trie :=
  @ofArcEquiv lib trie sh (sh.dropZeroShape keep) (Equiv.refl sh.Pos)
    (sh.dropZeroOut keep hz) (sh.dropZeroIn keep hz) hlt
    (fun w e => if h : keep e.1 then
      SliceMap.single ((sh.dropZeroShape keep).outOff w ⟨⟨e.1, h⟩, e.2⟩) (sh.b e.1)
    else [])
    (fun w e => if h : keep e.1 then
      SliceMap.single ((sh.dropZeroShape keep).inOff w ⟨⟨e.1, h⟩, e.2⟩) (sh.b e.1)
    else [])
    (fun w e => by
      dsimp only
      split_ifs with h
      · have ho := (sh.dropZeroShape keep).outOff_add_le w ⟨⟨e.1, h⟩, e.2⟩
        change _ + sh.b e.1 ≤ _ at ho
        unfold FGShape.nBits
        exact SliceMap.single_inputMap (by omega)
      · rw [hz e.1 h]
        exact SliceMap.empty_inputMap _)
    (fun w e => by
      dsimp only
      split_ifs with h
      · have hi := (sh.dropZeroShape keep).inOff_add_le w ⟨⟨e.1, h⟩, e.2⟩
        change _ + sh.b e.1 ≤ (sh.dropZeroShape keep).nBits w at hi
        exact SliceMap.single_inputMap hi
      · rw [hz e.1 h]
        exact SliceMap.empty_inputMap _)
    (fun w x y e l => by
      unfold FGShape.dropZeroOut
      dsimp only
      by_cases h : keep e.1
      · rw [dif_pos h]
        let e' : {a : (sh.dropZeroShape keep).Arc // (sh.dropZeroShape keep).src a = w} :=
          ⟨⟨e.1, h⟩, e.2⟩
        let l' : Fin ((sh.dropZeroShape keep).b e'.1) := l
        exact ((sh.dropZeroShape keep).enc_outOff_eq w x y e' l'
          (by rw [dif_pos h, SliceMap.single_apply l.isLt]) _).symm
      · exact absurd (Fin.cast (hz e.1 h) l).isLt (Nat.not_lt_zero _))
    (fun w x y e l => by
      unfold FGShape.dropZeroIn
      dsimp only
      by_cases h : keep e.1
      · rw [dif_pos h]
        let e' : {a : (sh.dropZeroShape keep).Arc // (sh.dropZeroShape keep).dst a = w} :=
          ⟨⟨e.1, h⟩, e.2⟩
        let l' : Fin ((sh.dropZeroShape keep).b e'.1) := l
        exact ((sh.dropZeroShape keep).enc_inOff_eq w x y e' l'
          (by rw [dif_pos h, SliceMap.single_apply l.isLt]) _).symm
      · exact absurd (Fin.cast (hz e.1 h) l).isLt (Nat.not_lt_zero _))

theorem dropZero_μ_length_le (keep : sh.Arc → Prop) [DecidablePred keep]
    (hz : ∀ e, ¬ keep e → sh.b e = 0) (hlt : LibTrieOK lib trie)
    (w : sh.Pos) (v : {_v : sh.Pos // _ = w}) :
    ((dropZero sh keep hz hlt).μ w v).length ≤
      Fintype.card {e : sh.Arc // sh.src e = w} +
        Fintype.card {e : sh.Arc // sh.dst e = w} := by
  refine le_trans (le_of_eq (sh.arcSliceMap_length ((Equiv.refl sh.Pos).symm w) _ _)) ?_
  change ∑ e : {e : sh.Arc // sh.src e = w}, _ +
    ∑ e : {e : sh.Arc // sh.dst e = w}, _ ≤ _
  dsimp only
  have h1 : ∀ e : {e : sh.Arc // sh.src e = w}, (if h : keep e.1 then
      SliceMap.single ((sh.dropZeroShape keep).outOff w ⟨⟨e.1, h⟩, e.2⟩) (sh.b e.1)
    else []).length ≤ 1 := by intro e; split_ifs <;> simp [SliceMap.single_length]
  have h2 : ∀ e : {e : sh.Arc // sh.dst e = w}, (if h : keep e.1 then
      SliceMap.single ((sh.dropZeroShape keep).inOff w ⟨⟨e.1, h⟩, e.2⟩) (sh.b e.1)
    else []).length ≤ 1 := by intro e; split_ifs <;> simp [SliceMap.single_length]
  have s1 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h1 e
  have s2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h2 e
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at s1 s2
  omega

/-- Slice-wired local data for `toLaneLocal` (one slice per incident arc, zero kernel ops). -/
noncomputable def toLane (G : LaneBaseGraph) (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
    (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (sh.src e))
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (sh.dst e)) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (sh.toLaneLocal G ePos eArc hsrc hdst) lib trie :=
  ofArcEquiv ePos (sh.toLaneOut G ePos eArc hsrc) (sh.toLaneIn G ePos eArc hdst) hlt
    (fun w e => SliceMap.single
      ((sh.toLaneShape G eArc).outOff w (G.outSlotEquiv w (eArc e.1).1.2)) (sh.b e.1))
    (fun w e => SliceMap.single
      ((sh.toLaneShape G eArc).inOff w (G.inSlotEquiv w (G.inSlot (eArc e.1).1))) (sh.b e.1))
    (fun w e => SliceMap.single_inputMap (by
      have heq := sh.dummy.toLane_out_eq G ePos eArc hsrc e
      have ho := (sh.toLaneShape G eArc).outOff_add_le w (G.outSlotEquiv w (eArc e.1).1.2)
      change (sh.toLaneShape G eArc).outOff w _ + sh.b (eArc.symm (G.outArc w _)) ≤ _ at ho
      rw [heq] at ho
      unfold FGShape.nBits at *
      omega))
    (fun w e => SliceMap.single_inputMap (by
      have heq := sh.dummy.toLane_in_eq G ePos eArc hdst e
      have hi := (sh.toLaneShape G eArc).inOff_add_le w
        (G.inSlotEquiv w (G.inSlot (eArc e.1).1))
      change (sh.toLaneShape G eArc).inOff w _ +
        sh.b (eArc.symm (G.inArc w (G.inSlot (eArc e.1).1))) ≤ _ at hi
      rw [heq] at hi
      exact hi))
    (fun w x y e l => by
      have heq := sh.dummy.toLane_out_eq G ePos eArc hsrc e
      let e' := G.outSlotEquiv w (eArc e.1).1.2
      let l' : Fin ((sh.toLaneShape G eArc).b e'.1) := Fin.cast (congrArg sh.b heq).symm l
      simp only [SliceMap.single_apply l.isLt]
      change zmod2Bool (sh.toLaneOut G ePos eArc hsrc w x y e l) =
        (sh.toLaneShape G eArc).enc w (x, y) ⟨(sh.toLaneShape G eArc).outOff w e' + l', _⟩
      rw [(sh.toLaneShape G eArc).enc_outOff w x y e' l']
      rfl)
    (fun w x y e l => by
      have heq := sh.dummy.toLane_in_eq G ePos eArc hdst e
      let e' := G.inSlotEquiv w (G.inSlot (eArc e.1).1)
      let l' : Fin ((sh.toLaneShape G eArc).b e'.1) := Fin.cast (congrArg sh.b heq).symm l
      simp only [SliceMap.single_apply l.isLt]
      change zmod2Bool (sh.toLaneIn G ePos eArc hdst w x y e l) =
        (sh.toLaneShape G eArc).enc w (x, y) ⟨(sh.toLaneShape G eArc).inOff w e' + l', _⟩
      rw [(sh.toLaneShape G eArc).enc_inOff w x y e' l']
      rfl)

theorem toLane_μ_length (G : LaneBaseGraph) (ePos : sh.Pos ≃ G.Pos) (eArc : sh.Arc ≃ G.Arc)
    (hsrc : ∀ e, G.arcSrc (eArc e) = ePos (sh.src e))
    (hdst : ∀ e, G.arcDst (eArc e) = ePos (sh.dst e)) (hlt : LibTrieOK lib trie)
    (w : G.Pos) (v : {v : sh.Pos // (sh.toLaneLocal G ePos eArc hsrc hdst).π v = w}) :
    ((toLane sh G ePos eArc hsrc hdst hlt).μ w v).length =
      Fintype.card {e : sh.Arc // sh.src e = ePos.symm w} +
        Fintype.card {e : sh.Arc // sh.dst e = ePos.symm w} := by
  change (sh.arcSliceMap (ePos.symm w) _ _).length = _
  rw [sh.arcSliceMap_length]
  simp [SliceMap.single_length]

end RegroupAndSimple

/-! ### Generic `substLocal` constructor -/

section Subst

variable (sh : FGShape) {L : LocalRealization} (P : FGState.DemandPlacement sh.dummy L) (ι : L.Idx)

/-- Number of local demand-source bits at `p`. -/
def substUWidth (p : sh.Pos) : ℕ :=
  ∑ i : {i : L.I // P.site (L.demSrc i) = p}, L.a i.1

/-- Number of local demand-target bits at `p`. -/
def substWWidth (p : sh.Pos) : ℕ :=
  ∑ i : {i : L.I // P.site (L.demDst i) = p}, L.a i.1

/-- Number of local demand hidden bits at `p` under `substLocal`. -/
def substTau (p : sh.Pos) : ℕ := substUWidth sh P p + substWWidth sh P p

/-- Contiguous block encoding of `P.LocU p × P.LocW p`. -/
noncomputable def substEncT (p : sh.Pos) :
    (P.LocU p × P.LocW p) ≃ (Fin (substTau sh P p) → Bool) :=
  (Equiv.prodCongr
    (blockBoolEquiv fun i : {i : L.I // P.site (L.demSrc i) = p} => L.a i.1)
    (blockBoolEquiv fun i : {i : L.I // P.site (L.demDst i) = p} => L.a i.1)).trans
    (Fin.appendEquiv (substUWidth sh P p) (substWWidth sh P p))

/-- Wire offset of demand-source bit block `i` in `(new bits at p, t bits at p)`. -/
noncomputable def substUOff (p : sh.Pos) (i : {i : L.I // P.site (L.demSrc i) = p}) : ℕ :=
  (sh.substShape P ι).nBits p +
    blockOff (fun i : {i : L.I // P.site (L.demSrc i) = p} => L.a i.1) i

/-- Wire offset of demand-target bit block `i` in `(new bits at p, t bits at p)`. -/
noncomputable def substWOff (p : sh.Pos) (i : {i : L.I // P.site (L.demDst i) = p}) : ℕ :=
  (sh.substShape P ι).nBits p + substUWidth sh P p +
    blockOff (fun i : {i : L.I // P.site (L.demDst i) = p} => L.a i.1) i

theorem substUOff_add_le (p : sh.Pos) (i : {i : L.I // P.site (L.demSrc i) = p}) :
    substUOff sh P ι p i + L.a i.1 ≤ (sh.substShape P ι).nBits p + substTau sh P p := by
  have := blockOff_add_le (fun i : {i : L.I // P.site (L.demSrc i) = p} => L.a i.1) i
  unfold substUOff substTau substUWidth
  omega

theorem substWOff_add_le (p : sh.Pos) (i : {i : L.I // P.site (L.demDst i) = p}) :
    substWOff sh P ι p i + L.a i.1 ≤ (sh.substShape P ι).nBits p + substTau sh P p := by
  have := blockOff_add_le (fun i : {i : L.I // P.site (L.demDst i) = p} => L.a i.1) i
  unfold substWOff substTau substWWidth
  omega

theorem append_substEncT_u (p : sh.Pos) (x : (sh.substShape P ι).OutLab p)
    (y : (sh.substShape P ι).InLab p) (t : P.LocU p × P.LocW p)
    (i : {i : L.I // P.site (L.demSrc i) = p}) (l : Fin (L.a i.1))
    (h : substUOff sh P ι p i + l < (sh.substShape P ι).nBits p + substTau sh P p) :
    Fin.append ((sh.substShape P ι).enc p (x, y)) (substEncT sh P p t)
        ⟨substUOff sh P ι p i + l, h⟩ =
      zmod2Bool (t.1 i l) := by
  have hbo : blockOff (fun i : {i : L.I // P.site (L.demSrc i) = p} => L.a i.1) i + l <
      substUWidth sh P p := by
    have := blockOff_add_le (fun i : {i : L.I // P.site (L.demSrc i) = p} => L.a i.1) i
    have := l.isLt
    unfold substUWidth
    omega
  have he : (⟨substUOff sh P ι p i + l, h⟩ :
      Fin ((sh.substShape P ι).nBits p + (substUWidth sh P p + substWWidth sh P p))) =
      Fin.natAdd ((sh.substShape P ι).nBits p)
        (Fin.castAdd (substWWidth sh P p) ⟨blockOff _ i + l, hbo⟩) := by
    apply Fin.ext
    change substUOff sh P ι p i + l = (sh.substShape P ι).nBits p + (blockOff _ i + l)
    unfold substUOff
    exact Nat.add_assoc _ _ _
  change Fin.append ((sh.substShape P ι).enc p (x, y))
    (fun k : Fin (substUWidth sh P p + substWWidth sh P p) => substEncT sh P p t k)
    ⟨substUOff sh P ι p i + l, h⟩ = _
  rw [he, Fin.append_right]
  change Fin.append _ _ (Fin.castAdd (substWWidth sh P p) ⟨blockOff _ i + l, hbo⟩) = _
  rw [Fin.append_left]
  exact blockBoolEquiv_apply (fun i : {i : L.I // P.site (L.demSrc i) = p} => L.a i.1)
    t.1 i l hbo

theorem append_substEncT_w (p : sh.Pos) (x : (sh.substShape P ι).OutLab p)
    (y : (sh.substShape P ι).InLab p) (t : P.LocU p × P.LocW p)
    (i : {i : L.I // P.site (L.demDst i) = p}) (l : Fin (L.a i.1))
    (h : substWOff sh P ι p i + l < (sh.substShape P ι).nBits p + substTau sh P p) :
    Fin.append ((sh.substShape P ι).enc p (x, y)) (substEncT sh P p t)
        ⟨substWOff sh P ι p i + l, h⟩ =
      zmod2Bool (t.2 i l) := by
  have hbo : blockOff (fun i : {i : L.I // P.site (L.demDst i) = p} => L.a i.1) i + l <
      substWWidth sh P p := by
    have := blockOff_add_le (fun i : {i : L.I // P.site (L.demDst i) = p} => L.a i.1) i
    have := l.isLt
    unfold substWWidth
    omega
  have he : (⟨substWOff sh P ι p i + l, h⟩ :
      Fin ((sh.substShape P ι).nBits p + (substUWidth sh P p + substWWidth sh P p))) =
      Fin.natAdd ((sh.substShape P ι).nBits p)
        (Fin.natAdd (substUWidth sh P p) ⟨blockOff _ i + l, hbo⟩) := by
    ext
    change substWOff sh P ι p i + l =
      (sh.substShape P ι).nBits p + (substUWidth sh P p + (blockOff _ i + l))
    unfold substWOff
    omega
  change Fin.append ((sh.substShape P ι).enc p (x, y))
    (fun k : Fin (substUWidth sh P p + substWWidth sh P p) => substEncT sh P p t k)
    ⟨substWOff sh P ι p i + l, h⟩ = _
  rw [he, Fin.append_right]
  change Fin.append _ _ (Fin.natAdd (substUWidth sh P p) ⟨blockOff _ i + l, hbo⟩) = _
  rw [Fin.append_right]
  exact blockBoolEquiv_apply (fun i : {i : L.I // P.site (L.demDst i) = p} => L.a i.1)
    t.2 i l hbo

/-- Sub-slice for an old outgoing arc `e` at `p` under `substLocal`. -/
noncomputable def substSubOut (p : sh.Pos) (e : {e : sh.Arc // sh.src e = p}) : SliceMap :=
  if h : ∃ i, P.arcOf i = e.1 then
    SliceMap.single
      (substUOff sh P ι p ⟨h.choose, (P.site_demSrc h.choose).trans
        (by change sh.src (P.arcOf h.choose) = p; rw [h.choose_spec]; exact e.2)⟩)
      (sh.b e.1)
  else
    SliceMap.single ((sh.substShape P ι).outOff p ⟨Sum.inl ⟨e.1, h⟩, e.2⟩) (sh.b e.1)

/-- Sub-slice for an old incoming arc `e` at `p` under `substLocal`. -/
noncomputable def substSubIn (p : sh.Pos) (e : {e : sh.Arc // sh.dst e = p}) : SliceMap :=
  if h : ∃ i, P.arcOf i = e.1 then
    SliceMap.single
      (substWOff sh P ι p ⟨h.choose, (P.site_demDst h.choose).trans
        (by change sh.dst (P.arcOf h.choose) = p; rw [h.choose_spec]; exact e.2)⟩)
      (sh.b e.1)
  else
    SliceMap.single ((sh.substShape P ι).inOff p ⟨Sum.inl ⟨e.1, h⟩, e.2⟩) (sh.b e.1)

theorem substSubOut_map (p : sh.Pos) (e : {e : sh.Arc // sh.src e = p}) :
    (substSubOut sh P ι p e).InputMap (sh.b e.1)
      ((sh.substShape P ι).nBits p + substTau sh P p) := by
  unfold substSubOut
  split_ifs with h
  · have hsite : P.site (L.demSrc h.choose) = p :=
      (P.site_demSrc h.choose).trans
        (by change sh.src (P.arcOf h.choose) = p; rw [h.choose_spec]; exact e.2)
    have hb := substUOff_add_le sh P ι p ⟨h.choose, hsite⟩
    have hw : sh.b e.1 = L.a h.choose :=
      (congrArg sh.b h.choose_spec).symm.trans (P.width h.choose)
    dsimp only at hb
    exact SliceMap.single_inputMap (by omega)
  · have ho := (sh.substShape P ι).outOff_add_le p ⟨Sum.inl ⟨e.1, h⟩, e.2⟩
    change _ + sh.b e.1 ≤ _ at ho
    unfold FGShape.nBits
    exact SliceMap.single_inputMap (by omega)

theorem substSubIn_map (p : sh.Pos) (e : {e : sh.Arc // sh.dst e = p}) :
    (substSubIn sh P ι p e).InputMap (sh.b e.1)
      ((sh.substShape P ι).nBits p + substTau sh P p) := by
  unfold substSubIn
  split_ifs with h
  · have hsite : P.site (L.demDst h.choose) = p :=
      (P.site_demDst h.choose).trans
        (by change sh.dst (P.arcOf h.choose) = p; rw [h.choose_spec]; exact e.2)
    have hb := substWOff_add_le sh P ι p ⟨h.choose, hsite⟩
    have hw : sh.b e.1 = L.a h.choose :=
      (congrArg sh.b h.choose_spec).symm.trans (P.width h.choose)
    dsimp only at hb
    exact SliceMap.single_inputMap (by omega)
  · have hi := (sh.substShape P ι).inOff_add_le p ⟨Sum.inl ⟨e.1, h⟩, e.2⟩
    change _ + sh.b e.1 ≤ (sh.substShape P ι).nBits p at hi
    exact SliceMap.single_inputMap (by omega)

/-- Generic slice-wired local data constructor for `FGShape.substLocal P ι` taking per-site
kernel programs `pV` and their slice maps `κV` into `(new bits at p, local demand bits at p)`. -/
noncomputable def subst (hlt : LibTrieOK lib trie)
    (pV : ∀ p, {v : L.V // P.site v = p} → SymbolicTermProg)
    (κV : ∀ p, {v : L.V // P.site v = p} → SliceMap)
    (hpV_lib : ∀ p v, (pV p v).lib = lib ∧ (pV p v).trie = trie)
    (hpV_wf : ∀ p v, (pV p v).WellFormed)
    (hpV_ops : ∀ p v, ∀ op ∈ (pV p v).ops,
      op.IsAnd ∧ op.SelHid (pV p v).numIn (pV p v).numHid)
    (hκV : ∀ p v, (κV p v).InputMap (pV p v).numIn ((sh.substShape P ι).nBits p + substTau sh P p))
    (hpV_parity : ∀ p v (x : (sh.substShape P ι).OutLab p) (y : (sh.substShape P ι).InLab p)
      (t : P.LocU p × P.LocW p),
      (pV p v).parityAnd (fun j => Fin.append ((sh.substShape P ι).enc p (x, y))
        (substEncT sh P p t) ((hκV p v).toFin j)) =
        L.K ι v.1 (P.extU p t.1) (P.extW p t.2) (P.supArgs ι p v x y)) :
    SymWiredLocalData (sh.substLocal P ι) lib trie where
  τ := substTau sh P
  encT := substEncT sh P
  μ p _ := sh.arcSliceMap p (substSubOut sh P ι p) (substSubIn sh P ι p)
  μ_map p v := by
    have hv : v.1 = p := v.2
    rw [hv]
    exact sh.arcSliceMap_inputMap p (substSubOut sh P ι p) (substSubIn sh P ι p)
      (substSubOut_map sh P ι p) (substSubIn_map sh P ι p)
  wire p v x y t j := by
    rcases v with ⟨v, hv⟩
    have hv' : v = p := hv
    subst hv'
    cases hq : (sh.bitIdxEquiv v).symm j with
    | inl q =>
      rcases q with ⟨e, l⟩
      have hj : j = sh.bitIdxEquiv v (Sum.inl ⟨e, l⟩) :=
        Fin.ext (by rw [← hq, Equiv.apply_symm_apply])
      have hlhs : sh.enc v ((sh.substLocal P ι).argOut v ⟨v, hv⟩ x y t,
          (sh.substLocal P ι).argIn v ⟨v, hv⟩ x y t) j =
          zmod2Bool (sh.castOut rfl
            (fun e => P.readOld (P.tOut ι v x) (P.extU v t.1) e.1) e l) := by
        rw [hj, sh.enc_out]; rfl
      rw [hlhs]
      have hap : (sh.arcSliceMap v (substSubOut sh P ι v) (substSubIn sh P ι v)).apply j =
          (substSubOut sh P ι v e).apply l := by
        have hval : (j : ℕ) = sh.outOff v e + l := by rw [hj, sh.bitIdxEquiv_inl]
        rw [hval, sh.arcSliceMap_apply_out _ _ _ (substSubOut_map sh P ι v)
          (substSubIn_map sh P ι v) e l.isLt]
      unfold FGShape.castOut
      dsimp only
      by_cases hd : ∃ i, P.arcOf i = e.1
      · have hro : P.readOld (P.tOut ι v x) (P.extU v t.1) e.1 =
            FGState.castStr ((P.width hd.choose).symm.trans (congrArg sh.b hd.choose_spec))
              (P.extU v t.1 hd.choose) := by
          unfold FGState.DemandPlacement.readOld
          exact dif_pos hd
        rw [hro]
        let i : {i : L.I // P.site (L.demSrc i) = v} :=
          ⟨hd.choose, (P.site_demSrc hd.choose).trans
            (by change sh.src (P.arcOf hd.choose) = v; rw [hd.choose_spec]; exact e.2)⟩
        have hwi : sh.b e.1 = L.a i.1 :=
          (congrArg sh.b hd.choose_spec).symm.trans (P.width hd.choose)
        let l' : Fin (L.a i.1) := Fin.cast hwi l
        have hcast : FGState.castStr ((P.width hd.choose).symm.trans (congrArg sh.b hd.choose_spec))
            (P.extU v t.1 hd.choose) l = t.1 i l' := by
          change P.extU v t.1 hd.choose _ = _
          rw [P.extU_apply_of v t.1 hd.choose i.2]
        rw [hcast]
        have hfin : ∀ hm : (sh.arcSliceMap v (substSubOut sh P ι v)
            (substSubIn sh P ι v)).InputMap (sh.nBits v)
            ((sh.substShape P ι).nBits v + substTau sh P v),
            hm.toFin j =
            ⟨substUOff sh P ι v i + l', by
              have := substUOff_add_le sh P ι v i; have := l'.isLt; omega⟩ := by
          intro hm
          apply Fin.ext
          change (sh.arcSliceMap v _ _).apply j = _
          rw [hap]
          unfold substSubOut
          rw [dif_pos hd, SliceMap.single_apply l.isLt]
          change substUOff sh P ι v i + (l : ℕ) = substUOff sh P ι v i + l'
          simp [l']
        rw [hfin]
        exact (append_substEncT_u sh P ι v x y t i l' _).symm
      · have hro : P.readOld (P.tOut ι v x) (P.extU v t.1) e.1 =
            x ⟨Sum.inl ⟨e.1, hd⟩, e.2⟩ := by
          rw [P.readOld_of_not _ _ hd, P.tOut_apply_of ι v x ⟨e.1, hd⟩ e.2]; rfl
        rw [hro]
        let e' : {a : (sh.substShape P ι).Arc // (sh.substShape P ι).src a = v} :=
          ⟨Sum.inl ⟨e.1, hd⟩, e.2⟩
        let l' : Fin ((sh.substShape P ι).b e'.1) := l
        have ho : (sh.substShape P ι).outOff v e' + l' < (sh.substShape P ι).nBits v := by
          have ho0 := (sh.substShape P ι).outOff_add_le v e'
          change _ + sh.b e.1 ≤ _ at ho0
          have hl0 := l.isLt
          unfold FGShape.nBits
          omega
        have hap' : (sh.arcSliceMap v (substSubOut sh P ι v) (substSubIn sh P ι v)).apply j =
            (sh.substShape P ι).outOff v e' + l' := by
          rw [hap]
          unfold substSubOut
          rw [dif_neg hd, SliceMap.single_apply l.isLt]
        rw [toFin_eq_castAdd _ hap' ho, Fin.append_left]
        exact ((sh.substShape P ι).enc_outOff_eq v x y e' l' rfl ho).symm
    | inr q =>
      rcases q with ⟨e, l⟩
      have hj : j = sh.bitIdxEquiv v (Sum.inr ⟨e, l⟩) :=
        Fin.ext (by rw [← hq, Equiv.apply_symm_apply])
      have hlhs : sh.enc v ((sh.substLocal P ι).argOut v ⟨v, hv⟩ x y t,
          (sh.substLocal P ι).argIn v ⟨v, hv⟩ x y t) j =
          zmod2Bool (sh.castIn rfl
            (fun e => P.readOld (P.tIn ι v y) (P.extW v t.2) e.1) e l) := by
        rw [hj, sh.enc_in]; rfl
      rw [hlhs]
      have hap : (sh.arcSliceMap v (substSubOut sh P ι v) (substSubIn sh P ι v)).apply j =
          (substSubIn sh P ι v e).apply l := by
        have hval : (j : ℕ) = sh.inOff v e + l := by rw [hj, sh.bitIdxEquiv_inr]
        rw [hval, sh.arcSliceMap_apply_in _ _ _ (substSubOut_map sh P ι v)
          (substSubIn_map sh P ι v) e l.isLt]
      unfold FGShape.castIn
      dsimp only
      by_cases hd : ∃ i, P.arcOf i = e.1
      · have hro : P.readOld (P.tIn ι v y) (P.extW v t.2) e.1 =
            FGState.castStr ((P.width hd.choose).symm.trans (congrArg sh.b hd.choose_spec))
              (P.extW v t.2 hd.choose) := by
          unfold FGState.DemandPlacement.readOld
          exact dif_pos hd
        rw [hro]
        let i : {i : L.I // P.site (L.demDst i) = v} :=
          ⟨hd.choose, (P.site_demDst hd.choose).trans
            (by change sh.dst (P.arcOf hd.choose) = v; rw [hd.choose_spec]; exact e.2)⟩
        have hwi : sh.b e.1 = L.a i.1 :=
          (congrArg sh.b hd.choose_spec).symm.trans (P.width hd.choose)
        let l' : Fin (L.a i.1) := Fin.cast hwi l
        have hcast : FGState.castStr ((P.width hd.choose).symm.trans (congrArg sh.b hd.choose_spec))
            (P.extW v t.2 hd.choose) l = t.2 i l' := by
          change P.extW v t.2 hd.choose _ = _
          rw [P.extW_apply_of v t.2 hd.choose i.2]
        rw [hcast]
        have hfin : ∀ hm : (sh.arcSliceMap v (substSubOut sh P ι v)
            (substSubIn sh P ι v)).InputMap (sh.nBits v)
            ((sh.substShape P ι).nBits v + substTau sh P v),
            hm.toFin j =
            ⟨substWOff sh P ι v i + l', by
              have := substWOff_add_le sh P ι v i; have := l'.isLt; omega⟩ := by
          intro hm
          apply Fin.ext
          change (sh.arcSliceMap v _ _).apply j = _
          rw [hap]
          unfold substSubIn
          rw [dif_pos hd, SliceMap.single_apply l.isLt]
          change substWOff sh P ι v i + (l : ℕ) = substWOff sh P ι v i + l'
          simp [l']
        rw [hfin]
        exact (append_substEncT_w sh P ι v x y t i l' _).symm
      · have hro : P.readOld (P.tIn ι v y) (P.extW v t.2) e.1 =
            y ⟨Sum.inl ⟨e.1, hd⟩, e.2⟩ := by
          rw [P.readOld_of_not _ _ hd, P.tIn_apply_of ι v y ⟨e.1, hd⟩ e.2]; rfl
        rw [hro]
        let e' : {a : (sh.substShape P ι).Arc // (sh.substShape P ι).dst a = v} :=
          ⟨Sum.inl ⟨e.1, hd⟩, e.2⟩
        let l' : Fin ((sh.substShape P ι).b e'.1) := l
        have hi : (sh.substShape P ι).inOff v e' + l' < (sh.substShape P ι).nBits v := by
          have hi0 := (sh.substShape P ι).inOff_add_le v e'
          change _ + sh.b e.1 ≤ (sh.substShape P ι).nBits v at hi0
          have hl0 := l.isLt
          omega
        have hap' : (sh.arcSliceMap v (substSubOut sh P ι v) (substSubIn sh P ι v)).apply j =
            (sh.substShape P ι).inOff v e' + l' := by
          rw [hap]
          unfold substSubIn
          rw [dif_neg hd, SliceMap.single_apply l.isLt]
        rw [toFin_eq_castAdd _ hap' hi, Fin.append_left]
        exact ((sh.substShape P ι).enc_inOff_eq v x y e' l' rfl hi).symm
  pK p := SymbolicTermProg.conjSymF ((sh.substShape P ι).nBits p + substTau sh P p) 0 lib trie
    (pV p) (κV p)
  pK_lib _ := rfl
  pK_trie _ := rfl
  pK_wf p := SymbolicTermProg.conjSymF_wellFormed _ _ _ _ _ _ hlt (hpV_lib p)
    (fun v => (hκV p v).mono (Nat.le_add_right _ _)) (hpV_wf p)
    (fun v op hop => (hpV_ops p v op hop).2.selIn)
  pK_ops p := SymbolicTermProg.conjSymF_selHid _ _ _ _ _ _
    (fun v => (hκV p v).mono (Nat.le_add_right _ _)) (hpV_ops p)
  κ p := SliceMap.id ((sh.substShape P ι).nBits p + substTau sh P p)
  κ_map _ := SliceMap.id_inputMap le_rfl
  pK_parity p x y t := by
    change (SymbolicTermProg.conjSymF ((sh.substShape P ι).nBits p + substTau sh P p) 0 lib trie
      (pV p) (κV p)).parityAnd (fun j : Fin ((sh.substShape P ι).nBits p + substTau sh P p) =>
        Fin.append ((sh.substShape P ι).enc p (x, y)) (substEncT sh P p t)
          ((SliceMap.id_inputMap le_rfl).toFin j)) = _
    rw [SymbolicTermProg.conjSymF_parityAnd _ _ _ _ _ _ (hpV_lib p)
      (fun v => (hκV p v).mono (Nat.le_add_right _ _)) (hpV_wf p)
      (fun v op hop => ⟨(hpV_ops p v op hop).1, (hpV_ops p v op hop).2.selIn⟩),
      Fintype.sum_unique]
    change _ = FGShape.substK sh P ι p x y t
    unfold FGShape.substK
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← hpV_parity p v x y t]
    congr 1
    funext j
    have hlt' : ((hκV p v).mono (Nat.le_add_right _ 0)).toFin j <
        (sh.substShape P ι).nBits p + substTau sh P p :=
      (hκV p v).toFin j |>.isLt
    rw [sp_fin_append_lt _ _ hlt']
    congr 1
    apply Fin.ext
    change (SliceMap.id _).apply ((κV p v).apply j) = (κV p v).apply j
    exact SliceMap.id_apply hlt'

theorem subst_μ_length (hlt : LibTrieOK lib trie)
    (pV : ∀ p, {v : L.V // P.site v = p} → SymbolicTermProg)
    (κV : ∀ p, {v : L.V // P.site v = p} → SliceMap)
    (hpV_lib : ∀ p v, (pV p v).lib = lib ∧ (pV p v).trie = trie)
    (hpV_wf : ∀ p v, (pV p v).WellFormed)
    (hpV_ops : ∀ p v, ∀ op ∈ (pV p v).ops,
      op.IsAnd ∧ op.SelHid (pV p v).numIn (pV p v).numHid)
    (hκV : ∀ p v, (κV p v).InputMap (pV p v).numIn ((sh.substShape P ι).nBits p + substTau sh P p))
    (hpV_parity : ∀ p v (x : (sh.substShape P ι).OutLab p) (y : (sh.substShape P ι).InLab p)
      (t : P.LocU p × P.LocW p),
      (pV p v).parityAnd (fun j => Fin.append ((sh.substShape P ι).enc p (x, y))
        (substEncT sh P p t) ((hκV p v).toFin j)) =
        L.K ι v.1 (P.extU p t.1) (P.extW p t.2) (P.supArgs ι p v x y))
    (p : sh.Pos) (v : {v : sh.Pos // (sh.substLocal P ι).π v = p}) :
    ((subst sh P ι hlt pV κV hpV_lib hpV_wf hpV_ops hκV hpV_parity).μ p v).length =
      Fintype.card {e : sh.Arc // sh.src e = p} +
        Fintype.card {e : sh.Arc // sh.dst e = p} := by
  change (sh.arcSliceMap p (substSubOut sh P ι p) (substSubIn sh P ι p)).length = _
  rw [sh.arcSliceMap_length]
  have h1 : ∀ e, (substSubOut sh P ι p e).length = 1 := fun e => by
    unfold substSubOut; split_ifs <;> rfl
  have h2 : ∀ e, (substSubIn sh P ι p e).length = 1 := fun e => by
    unfold substSubIn; split_ifs <;> rfl
  simp [h1, h2]

theorem subst_pK_numHid (hlt : LibTrieOK lib trie)
    (pV : ∀ p, {v : L.V // P.site v = p} → SymbolicTermProg)
    (κV : ∀ p, {v : L.V // P.site v = p} → SliceMap)
    (hpV_lib : ∀ p v, (pV p v).lib = lib ∧ (pV p v).trie = trie)
    (hpV_wf : ∀ p v, (pV p v).WellFormed)
    (hpV_ops : ∀ p v, ∀ op ∈ (pV p v).ops,
      op.IsAnd ∧ op.SelHid (pV p v).numIn (pV p v).numHid)
    (hκV : ∀ p v, (κV p v).InputMap (pV p v).numIn ((sh.substShape P ι).nBits p + substTau sh P p))
    (hpV_parity : ∀ p v (x : (sh.substShape P ι).OutLab p) (y : (sh.substShape P ι).InLab p)
      (t : P.LocU p × P.LocW p),
      (pV p v).parityAnd (fun j => Fin.append ((sh.substShape P ι).enc p (x, y))
        (substEncT sh P p t) ((hκV p v).toFin j)) =
        L.K ι v.1 (P.extU p t.1) (P.extW p t.2) (P.supArgs ι p v x y)) (p : sh.Pos) :
    ((subst sh P ι hlt pV κV hpV_lib hpV_wf hpV_ops hκV hpV_parity).pK p).numHid =
      ∑ v : {v : L.V // P.site v = p}, (pV p v).numHid := by
  change (SymbolicTermProg.conjSymF _ 0 lib trie (pV p) (κV p)).numHid = _
  rw [SymbolicTermProg.conjSymF_numHid, Nat.zero_add]

theorem subst_pK_ops_length_le (hlt : LibTrieOK lib trie)
    (pV : ∀ p, {v : L.V // P.site v = p} → SymbolicTermProg)
    (κV : ∀ p, {v : L.V // P.site v = p} → SliceMap)
    (hpV_lib : ∀ p v, (pV p v).lib = lib ∧ (pV p v).trie = trie)
    (hpV_wf : ∀ p v, (pV p v).WellFormed)
    (hpV_ops : ∀ p v, ∀ op ∈ (pV p v).ops,
      op.IsAnd ∧ op.SelHid (pV p v).numIn (pV p v).numHid)
    (hκV : ∀ p v, (κV p v).InputMap (pV p v).numIn ((sh.substShape P ι).nBits p + substTau sh P p))
    (hpV_parity : ∀ p v (x : (sh.substShape P ι).OutLab p) (y : (sh.substShape P ι).InLab p)
      (t : P.LocU p × P.LocW p),
      (pV p v).parityAnd (fun j => Fin.append ((sh.substShape P ι).enc p (x, y))
        (substEncT sh P p t) ((hκV p v).toFin j)) =
        L.K ι v.1 (P.extU p t.1) (P.extW p t.2) (P.supArgs ι p v x y)) (p : sh.Pos) :
    ((subst sh P ι hlt pV κV hpV_lib hpV_wf hpV_ops hκV hpV_parity).pK p).ops.length ≤
      ∑ v : {v : L.V // P.site v = p},
        ((pV p v).ops.map fun op => 1 + op.argsLen * ((κV p v).length + 1)).sum :=
  SymbolicTermProg.conjSymF_ops_length_le _ 0 lib trie (pV p) (κV p)

end Subst

/-- Kernel parity with respect to `SymbolicTermProg.parity` (under Directive A). -/
theorem pK_parity_eq {sh sh' : FGShape} {D : LocalData sh sh'} {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (W : SymWiredLocalData D lib trie)
    (w : sh'.Pos) (x : sh'.OutLab w) (y : sh'.InLab w) (t : D.T w) :
    (W.pK w).parity
        (fun j => Fin.append (sh'.enc w (x, y)) (W.encT w t) ((W.κ_map w).toFin j)) =
      D.K w x y t :=
  ((W.pK w).parity_eq_parityAnd _).trans (W.pK_parity w x y t)

end SymWiredLocalData

end Superlinear.CompressionBridge
