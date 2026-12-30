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

public import Superlinear.CompressionBridge.LaneSymLocal
public import Superlinear.CompressionBridge.LaneLocalChain

/-!
# Symbolic Width Steps: Library Shifting, `maxCount`, and History Composition (`compression.md §8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Library and trie index shifting -/

section ShiftLib

/-- Shift library circuit and branch-target indices of a `PrefixTrieNode`. -/
def PrefixTrieNode.shiftLib (libOff trieOff : ℕ) : PrefixTrieNode → PrefixTrieNode
  | .leaf cktIdx => .leaf (libOff + cktIdx)
  | .branch zIdx oIdx => .branch (trieOff + zIdx) (trieOff + oIdx)

/-- Shift library circuit and trie-root indices of a `SymOp`. -/
def SymOp.shiftLib (libOff trieOff : ℕ) : SymOp → SymOp
  | .repeatBlock count isXor cktIdx args => .repeatBlock count isXor (libOff + cktIdx) args
  | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
    .s1Repeat (trieOff + trieRoot) selOff selLen qRep argSpecs

/-- Shift a `SymbolicTermProg` into a larger shared `(lib', trie')` at offsets
`(libOff, trieOff)`. -/
def SymbolicTermProg.shiftLib (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (p : SymbolicTermProg) : SymbolicTermProg where
  numIn := p.numIn
  numHid := p.numHid
  lib := lib'
  trie := trie'
  ops := p.ops.map (SymOp.shiftLib libOff trieOff)

theorem SymOp.shiftLib_argsLen (libOff trieOff : ℕ) (op : SymOp) :
    (op.shiftLib libOff trieOff).argsLen = op.argsLen := by
  cases op <;> rfl

theorem SymOp.shiftLib_repCount (libOff trieOff : ℕ) (op : SymOp) :
    (op.shiftLib libOff trieOff).repCount = op.repCount := by
  cases op <;> rfl

theorem SymOp.shiftLib_isAnd (libOff trieOff : ℕ) (op : SymOp) :
    (op.shiftLib libOff trieOff).IsAnd ↔ op.IsAnd := by
  cases op <;> simp [SymOp.shiftLib, SymOp.IsAnd]

theorem SymOp.shiftLib_selHid (libOff trieOff nIn nHid : ℕ) (op : SymOp) :
    (op.shiftLib libOff trieOff).SelHid nIn nHid ↔ op.SelHid nIn nHid := by
  cases op <;> simp [SymOp.shiftLib, SymOp.SelHid]

theorem SymbolicTermProg.shiftLib_numIn (lib' : List TermCircuit)
    (trie' : List PrefixTrieNode) (libOff trieOff : ℕ) (p : SymbolicTermProg) :
    (p.shiftLib lib' trie' libOff trieOff).numIn = p.numIn := rfl

theorem SymbolicTermProg.shiftLib_numHid (lib' : List TermCircuit)
    (trie' : List PrefixTrieNode) (libOff trieOff : ℕ) (p : SymbolicTermProg) :
    (p.shiftLib lib' trie' libOff trieOff).numHid = p.numHid := rfl

theorem SymbolicTermProg.shiftLib_lib (lib' : List TermCircuit)
    (trie' : List PrefixTrieNode) (libOff trieOff : ℕ) (p : SymbolicTermProg) :
    (p.shiftLib lib' trie' libOff trieOff).lib = lib' := rfl

theorem SymbolicTermProg.shiftLib_trie (lib' : List TermCircuit)
    (trie' : List PrefixTrieNode) (libOff trieOff : ℕ) (p : SymbolicTermProg) :
    (p.shiftLib lib' trie' libOff trieOff).trie = trie' := rfl

theorem SymbolicTermProg.shiftLib_ops_length (lib' : List TermCircuit)
    (trie' : List PrefixTrieNode) (libOff trieOff : ℕ) (p : SymbolicTermProg) :
    (p.shiftLib lib' trie' libOff trieOff).ops.length = p.ops.length :=
  List.length_map _

theorem foldl_max_shiftLib (libOff trieOff : ℕ) : ∀ (l : List SymOp) (init : ℕ),
    (l.map (SymOp.shiftLib libOff trieOff)).foldl (fun acc op => max acc op.repCount) init =
      l.foldl (fun acc op => max acc op.repCount) init
  | [], _ => rfl
  | op :: l, init => by
    simp only [List.map_cons, List.foldl_cons, SymOp.shiftLib_repCount]
    exact foldl_max_shiftLib libOff trieOff l _

theorem SymbolicTermProg.shiftLib_maxCount (lib' : List TermCircuit)
    (trie' : List PrefixTrieNode) (libOff trieOff : ℕ) (p : SymbolicTermProg) :
    (p.shiftLib lib' trie' libOff trieOff).maxCount = p.maxCount :=
  foldl_max_shiftLib libOff trieOff p.ops 0

theorem TrieResolves.shiftLib (lib lib' : List TermCircuit) (trie trie' : List PrefixTrieNode)
    (libOff trieOff expIn : ℕ)
    (hLib : ∀ i (hi : i < lib.length), lib'[libOff + i]? = some lib[i])
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff)) :
    ∀ (rem root : ℕ), TrieResolves lib trie expIn rem root →
      TrieResolves lib' trie' expIn rem (trieOff + root)
  | 0, root, h => by
    obtain ⟨cktIdx, hlt, hroot, hIn⟩ := h
    have hltNode : root < trie.length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.1 hge)] at hroot
      cases hroot
    have hnode' := hTrie root hltNode
    rw [List.getElem?_eq_getElem hltNode] at hroot
    have hEq := Option.some.inj hroot
    rw [hEq, PrefixTrieNode.shiftLib] at hnode'
    have hlib' := hLib cktIdx hlt
    have hlt' : libOff + cktIdx < lib'.length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.1 hge)] at hlib'
      cases hlib'
    refine ⟨libOff + cktIdx, hlt', hnode', ?_⟩
    rw [List.getElem?_eq_getElem hlt'] at hlib'
    rw [Option.some.inj hlib']
    exact hIn
  | rem + 1, root, h => by
    rw [TrieResolves] at h ⊢
    cases hroot : trie[root]? with
    | none =>
      rw [hroot] at h
      exact h.elim
    | some node =>
      rw [hroot] at h
      have hltNode : root < trie.length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.1 hge)] at hroot
        cases hroot
      have hnode' := hTrie root hltNode
      rw [List.getElem?_eq_getElem hltNode] at hroot
      have hEq := Option.some.inj hroot
      rw [hEq] at hnode'
      rw [hnode']
      cases node with
      | leaf cktIdx =>
        obtain ⟨hlt, hIn⟩ := h
        have hlib' := hLib cktIdx hlt
        have hlt' : libOff + cktIdx < lib'.length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.1 hge)] at hlib'
          cases hlib'
        refine ⟨hlt', ?_⟩
        rw [List.getElem?_eq_getElem hlt'] at hlib'
        rw [Option.some.inj hlib']
        exact hIn
      | branch zIdx oIdx =>
        exact ⟨TrieResolves.shiftLib lib lib' trie trie' libOff trieOff expIn hLib hTrie
          rem zIdx h.1,
          TrieResolves.shiftLib lib lib' trie trie' libOff trieOff expIn hLib hTrie rem oIdx h.2⟩

theorem SymOp.shiftLib_wellFormed (lib lib' : List TermCircuit) (trie trie' : List PrefixTrieNode)
    (libOff trieOff nIn nHid : ℕ)
    (hLib : ∀ i (hi : i < lib.length), lib'[libOff + i]? = some lib[i])
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff))
    (op : SymOp) (hwf : op.WellFormed nIn nHid lib trie) :
    (op.shiftLib libOff trieOff).WellFormed nIn nHid lib' trie' := by
  cases op with
  | repeatBlock count isXor cktIdx args =>
    obtain ⟨hlt, hlen, hargs⟩ := hwf
    have hlib' := hLib cktIdx hlt
    have hlt' : libOff + cktIdx < lib'.length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.1 hge)] at hlib'
      cases hlib'
    refine ⟨hlt', ?_, hargs⟩
    rw [List.getElem?_eq_getElem hlt'] at hlib'
    rw [Option.some.inj hlib']
    exact hlen
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    obtain ⟨htlt, hsel, hres, hargs⟩ := hwf
    have hnode' := hTrie trieRoot htlt
    have htlt' : trieOff + trieRoot < trie'.length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.1 hge)] at hnode'
      cases hnode'
    exact ⟨htlt', hsel,
      TrieResolves.shiftLib lib lib' trie trie' libOff trieOff argSpecs.length hLib hTrie
        selLen trieRoot hres, hargs⟩

theorem SymbolicTermProg.shiftLib_wellFormed (lib' : List TermCircuit)
    (trie' : List PrefixTrieNode) (libOff trieOff : ℕ) (p : SymbolicTermProg)
    (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < p.lib.length), lib'[libOff + i]? = some p.lib[i])
    (hTrie : ∀ i (hi : i < p.trie.length),
      trie'[trieOff + i]? = some (p.trie[i].shiftLib libOff trieOff))
    (hwf : p.WellFormed) : (p.shiftLib lib' trie' libOff trieOff).WellFormed := by
  refine ⟨hlt'.1, hlt'.2, fun op' hop' => ?_⟩
  simp only [SymbolicTermProg.shiftLib, List.mem_map] at hop'
  obtain ⟨op, hop, rfl⟩ := hop'
  exact op.shiftLib_wellFormed p.lib lib' p.trie trie' libOff trieOff p.numIn p.numHid
    hLib hTrie (hwf.2.2 op hop)

theorem evalTrie_shiftLib (lib lib' : List TermCircuit) (trie trie' : List PrefixTrieNode)
    (libOff trieOff expIn : ℕ)
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff)) :
    ∀ (bits : List Bool) (root : ℕ), TrieResolves lib trie expIn bits.length root →
      ∃ cktIdx < lib.length,
        evalTrie trie root bits = cktIdx ∧ evalTrie trie' (trieOff + root) bits = libOff + cktIdx
  | [], root, h => by
    obtain ⟨cktIdx, hlt, hroot, _⟩ := h
    have hltNode : root < trie.length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.1 hge)] at hroot
      cases hroot
    have hnode' := hTrie root hltNode
    rw [List.getElem?_eq_getElem hltNode] at hroot
    have hEq := Option.some.inj hroot
    refine ⟨cktIdx, hlt, ?_, ?_⟩
    · rw [evalTrie, List.getElem?_eq_getElem hltNode, hEq]
    · rw [evalTrie, hnode', hEq]
      rfl
  | b :: rest, root, h => by
    rw [List.length_cons, TrieResolves] at h
    cases hroot : trie[root]? with
    | none =>
      rw [hroot] at h
      exact h.elim
    | some node =>
      rw [hroot] at h
      have hltNode : root < trie.length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.1 hge)] at hroot
        cases hroot
      have hnode' := hTrie root hltNode
      rw [List.getElem?_eq_getElem hltNode] at hroot
      have hEq := Option.some.inj hroot
      cases node with
      | leaf cktIdx =>
        refine ⟨cktIdx, h.1, ?_, ?_⟩
        · rw [evalTrie, List.getElem?_eq_getElem hltNode, hEq]
        · rw [evalTrie, hnode', hEq]
          rfl
      | branch zIdx oIdx =>
        have hsub : TrieResolves lib trie expIn rest.length (if b then oIdx else zIdx) := by
          cases b <;> [exact h.1; exact h.2]
        obtain ⟨cktIdx, hlt, h1, h2⟩ :=
          evalTrie_shiftLib lib lib' trie trie' libOff trieOff expIn hTrie rest _ hsub
        refine ⟨cktIdx, hlt, ?_, ?_⟩
        · rw [evalTrie, List.getElem?_eq_getElem hltNode, hEq]
          exact h1
        · rw [evalTrie, hnode', hEq]
          change evalTrie trie' (if b then trieOff + oIdx else trieOff + zIdx) rest = _
          rw [show (if b then trieOff + oIdx else trieOff + zIdx) =
            trieOff + (if b then oIdx else zIdx) by split_ifs <;> rfl]
          exact h2

theorem SymOp.shiftLib_evalAnd (lib lib' : List TermCircuit) (trie trie' : List PrefixTrieNode)
    (libOff trieOff nIn nHid : ℕ)
    (hLib : ∀ i (hi : i < lib.length), lib'[libOff + i]? = some lib[i])
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff))
    (w : List Bool) (op : SymOp) (hwf : op.WellFormed nIn nHid lib trie) :
    (op.shiftLib libOff trieOff).evalAnd lib' trie' w = op.evalAnd lib trie w := by
  cases op with
  | repeatBlock count isXor cktIdx args =>
    obtain ⟨hlt, _⟩ := hwf
    have hlib' := hLib cktIdx hlt
    rw [SymOp.shiftLib, SymOp.evalAnd, SymOp.evalAnd, evalRepeat, evalRepeat, hlib',
      List.getElem?_eq_getElem hlt]
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    obtain ⟨_, _, hres, _⟩ := hwf
    let selBits := List.ofFn fun j : Fin selLen => w.getD (selOff + j.val) false
    obtain ⟨cktIdx, hlt, h1, h2⟩ := evalTrie_shiftLib lib lib' trie trie' libOff trieOff
      argSpecs.length hTrie selBits trieRoot (by simpa [selBits] using hres)
    have hlib' := hLib cktIdx hlt
    simp only [SymOp.shiftLib, SymOp.evalAnd]
    change evalRepeat lib' w qRep false (evalTrie trie' (trieOff + trieRoot) selBits) argSpecs =
      evalRepeat lib w qRep false (evalTrie trie trieRoot selBits) argSpecs
    rw [h1, h2, evalRepeat, evalRepeat, hlib', List.getElem?_eq_getElem hlt]

theorem SymOp.shiftLib_eval (lib lib' : List TermCircuit) (trie trie' : List PrefixTrieNode)
    (libOff trieOff nIn nHid : ℕ)
    (hLib : ∀ i (hi : i < lib.length), lib'[libOff + i]? = some lib[i])
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff))
    (w : List Bool) (op : SymOp) (hwf : op.WellFormed nIn nHid lib trie) :
    (op.shiftLib libOff trieOff).eval lib' trie' w = op.eval lib trie w := by
  rw [SymOp.eval_eq_evalAnd, SymOp.eval_eq_evalAnd]
  exact op.shiftLib_evalAnd lib lib' trie trie' libOff trieOff nIn nHid hLib hTrie w hwf

theorem SymbolicTermProg.shiftLib_evalAnd (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (p : SymbolicTermProg)
    (hLib : ∀ i (hi : i < p.lib.length), lib'[libOff + i]? = some p.lib[i])
    (hTrie : ∀ i (hi : i < p.trie.length),
      trie'[trieOff + i]? = some (p.trie[i].shiftLib libOff trieOff))
    (hwf : p.WellFormed) (x : Fin p.numIn → Bool) (z : Fin p.numHid → Bool) :
    (p.shiftLib lib' trie' libOff trieOff).evalAnd x z = p.evalAnd x z := by
  unfold SymbolicTermProg.evalAnd
  change (p.ops.map (SymOp.shiftLib libOff trieOff)).all
    (fun op => op.evalAnd lib' trie' (List.ofFn x ++ List.ofFn z)) = _
  rw [List.all_map]
  exact all_congr' fun op hop => op.shiftLib_evalAnd p.lib lib' p.trie trie' libOff trieOff
    p.numIn p.numHid hLib hTrie _ (hwf.2.2 op hop)

theorem SymbolicTermProg.shiftLib_eval (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (p : SymbolicTermProg)
    (hLib : ∀ i (hi : i < p.lib.length), lib'[libOff + i]? = some p.lib[i])
    (hTrie : ∀ i (hi : i < p.trie.length),
      trie'[trieOff + i]? = some (p.trie[i].shiftLib libOff trieOff))
    (hwf : p.WellFormed) (x : Fin p.numIn → Bool) (z : Fin p.numHid → Bool) :
    (p.shiftLib lib' trie' libOff trieOff).eval x z = p.eval x z := by
  have h1 := SymbolicTermProg.eval_eq_evalAnd (p.shiftLib lib' trie' libOff trieOff) x z
  have h2 := SymbolicTermProg.eval_eq_evalAnd p x z
  exact h1.trans ((p.shiftLib_evalAnd lib' trie' libOff trieOff hLib hTrie hwf x z).trans h2.symm)

theorem SymbolicTermProg.shiftLib_parityAnd (lib' : List TermCircuit)
    (trie' : List PrefixTrieNode) (libOff trieOff : ℕ) (p : SymbolicTermProg)
    (hLib : ∀ i (hi : i < p.lib.length), lib'[libOff + i]? = some p.lib[i])
    (hTrie : ∀ i (hi : i < p.trie.length),
      trie'[trieOff + i]? = some (p.trie[i].shiftLib libOff trieOff))
    (hwf : p.WellFormed) (x : Fin p.numIn → Bool) :
    (p.shiftLib lib' trie' libOff trieOff).parityAnd x = p.parityAnd x := by
  unfold SymbolicTermProg.parityAnd
  refine Finset.sum_congr rfl fun z _ => ?_
  have hev := p.shiftLib_evalAnd lib' trie' libOff trieOff hLib hTrie hwf x z
  change (if (p.shiftLib lib' trie' libOff trieOff).evalAnd x z = true then 1 else 0) =
    if p.evalAnd x z = true then 1 else 0
  rw [hev]

theorem SymbolicTermProg.shiftLib_parity (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (p : SymbolicTermProg)
    (hLib : ∀ i (hi : i < p.lib.length), lib'[libOff + i]? = some p.lib[i])
    (hTrie : ∀ i (hi : i < p.trie.length),
      trie'[trieOff + i]? = some (p.trie[i].shiftLib libOff trieOff))
    (hwf : p.WellFormed) (x : Fin p.numIn → Bool) :
    (p.shiftLib lib' trie' libOff trieOff).parity x = p.parity x := by
  have h1 := SymbolicTermProg.parity_eq_parityAnd (p.shiftLib lib' trie' libOff trieOff) x
  have h2 := SymbolicTermProg.parity_eq_parityAnd p x
  exact h1.trans
    ((p.shiftLib_parityAnd lib' trie' libOff trieOff hLib hTrie hwf x).trans h2.symm)

/-- Shift the shared `(lib, trie)` of `SymFactors` into `(lib', trie')`. -/
def SymFactors.shiftLib {sh : FGShape} {F : sh.Factors} {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (C : SymFactors sh F lib trie)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOff trieOff : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < lib.length), lib'[libOff + i]? = some lib[i])
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff)) :
    SymFactors sh F lib' trie' where
  p w := (C.p w).shiftLib lib' trie' libOff trieOff
  lib_eq _ := rfl
  trie_eq _ := rfl
  wf w := (C.p w).shiftLib_wellFormed lib' trie' libOff trieOff hlt'
    (fun i hi => by simpa only [C.lib_eq w] using hLib i (C.lib_eq w ▸ hi))
    (fun i hi => by simpa only [C.trie_eq w] using hTrie i (C.trie_eq w ▸ hi)) (C.wf w)
  numIn w := C.numIn w
  ops_ok w op' hop' := by
    simp only [SymbolicTermProg.shiftLib, List.mem_map] at hop'
    obtain ⟨op, hop, rfl⟩ := hop'
    have hok := C.ops_ok w op hop
    exact ⟨(op.shiftLib_isAnd libOff trieOff).2 hok.1,
      (op.shiftLib_selHid libOff trieOff _ _).2 hok.2⟩
  parity w x y := by
    have hp := SymbolicTermProg.shiftLib_parityAnd lib' trie' libOff trieOff (C.p w)
      (fun i hi => by simpa only [C.lib_eq w] using hLib i (C.lib_eq w ▸ hi))
      (fun i hi => by simpa only [C.trie_eq w] using hTrie i (C.trie_eq w ▸ hi))
      (C.wf w) (fun j => sh.enc w (x, y) (Fin.cast (C.numIn w) j))
    exact hp.trans (C.parity w x y)

/-- Shift the shared `(lib, trie)` of `SymWiredLocalData` into `(lib', trie')`. -/
def SymWiredLocalData.shiftLib {sh sh' : FGShape} {D : LocalData sh sh'}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (W : SymWiredLocalData D lib trie)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOff trieOff : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < lib.length), lib'[libOff + i]? = some lib[i])
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff)) :
    SymWiredLocalData D lib' trie' where
  τ := W.τ
  encT := W.encT
  μ := W.μ
  μ_map := W.μ_map
  wire := W.wire
  pK w := (W.pK w).shiftLib lib' trie' libOff trieOff
  pK_lib _ := rfl
  pK_trie _ := rfl
  pK_wf w := (W.pK w).shiftLib_wellFormed lib' trie' libOff trieOff hlt'
    (fun i hi => by simpa only [W.pK_lib w] using hLib i (W.pK_lib w ▸ hi))
    (fun i hi => by simpa only [W.pK_trie w] using hTrie i (W.pK_trie w ▸ hi)) (W.pK_wf w)
  pK_ops w op' hop' := by
    simp only [SymbolicTermProg.shiftLib, List.mem_map] at hop'
    obtain ⟨op, hop, rfl⟩ := hop'
    have hok := W.pK_ops w op hop
    exact ⟨(op.shiftLib_isAnd libOff trieOff).2 hok.1,
      (op.shiftLib_selHid libOff trieOff _ _).2 hok.2⟩
  κ := W.κ
  κ_map := W.κ_map
  pK_parity w x y t := by
    have hp := SymbolicTermProg.shiftLib_parityAnd lib' trie' libOff trieOff (W.pK w)
      (fun i hi => by simpa only [W.pK_lib w] using hLib i (W.pK_lib w ▸ hi))
      (fun i hi => by simpa only [W.pK_trie w] using hTrie i (W.pK_trie w ▸ hi))
      (W.pK_wf w) (fun j => Fin.append (sh'.enc w (x, y)) (W.encT w t) ((W.κ_map w).toFin j))
    exact hp.trans (W.pK_parity w x y t)

end ShiftLib

/-! ### `maxCount` bounds and fiber cardinality -/

section MaxCountAndFiber

theorem runs_snd_le (μ : SliceMap) (args : List (ℕ × ℕ)) :
    ∀ (fuel r0 m : ℕ) {pc : ℕ × ℕ}, pc ∈ μ.runs args fuel r0 m → pc.2 ≤ m
  | 0, _, _, _, h => by simp [SliceMap.runs] at h
  | fuel + 1, r0, m, pc, h => by
    rw [SliceMap.runs] at h
    split_ifs at h with hm
    · simp at h
    · have hrl : max 1 (μ.runLen args r0 m) ≤ m :=
        max_le (by omega) (μ.runLen_le args r0 m)
      rcases List.mem_cons.1 h with rfl | h
      · exact hrl
      · exact (runs_snd_le μ args fuel _ _ h).trans (Nat.sub_le m _)

theorem remap_repCount_le (μ : SliceMap) (op op' : SymOp) (h : op' ∈ op.remap μ) :
    op'.repCount ≤ op.repCount := by
  cases op with
  | repeatBlock count isXor cktIdx args =>
    simp only [SymOp.remap, List.mem_map] at h
    obtain ⟨pc, hpc, rfl⟩ := h
    exact runs_snd_le μ args count 0 count hpc
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    simp only [SymOp.remap, List.mem_map] at h
    obtain ⟨pc, hpc, rfl⟩ := h
    exact runs_snd_le μ argSpecs qRep 0 qRep hpc

theorem foldl_max_le {α : Type} (f : α → ℕ) : ∀ (l : List α) (init B : ℕ),
    init ≤ B → (∀ a ∈ l, f a ≤ B) → l.foldl (fun acc a => max acc (f a)) init ≤ B
  | [], _, _, hi, _ => hi
  | a :: l, init, B, hi, hl =>
    foldl_max_le f l (max init (f a)) B (max_le hi (hl a (List.mem_cons_self ..)))
      fun b hb => hl b (List.mem_cons_of_mem _ hb)

theorem init_le_foldl_max {α : Type} (f : α → ℕ) : ∀ (l : List α) (init : ℕ),
    init ≤ l.foldl (fun acc a => max acc (f a)) init
  | [], _ => le_rfl
  | a :: l, init => (le_max_left init (f a)).trans (init_le_foldl_max f l _)

theorem mem_le_foldl_max {α : Type} (f : α → ℕ) : ∀ (l : List α) (init : ℕ) {a : α},
    a ∈ l → f a ≤ l.foldl (fun acc b => max acc (f b)) init
  | [], _, _, ha => by simp at ha
  | b :: l, init, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (le_max_right init (f a)).trans (init_le_foldl_max f l _)
    · exact mem_le_foldl_max f l _ ha

theorem repCount_le_maxCount (p : SymbolicTermProg) {op : SymOp} (hop : op ∈ p.ops) :
    op.repCount ≤ p.maxCount :=
  mem_le_foldl_max SymOp.repCount p.ops 0 hop

theorem conjSymOps_repCount_le (N τ M : ℕ) : ∀ (k : ℕ) (p : Fin k → SymbolicTermProg)
    (σ : Fin k → SliceMap) (hOff : ℕ), (∀ i, (p i).maxCount ≤ M) →
    ∀ op ∈ conjSymOps N τ k p σ hOff, op.repCount ≤ M
  | 0, _, _, _, _, _, hop => by simp [conjSymOps] at hop
  | k + 1, p, σ, hOff, hM, op, hop => by
    rw [conjSymOps, List.mem_append, List.mem_flatMap] at hop
    rcases hop with ⟨op0, hop0, hop⟩ | hop
    · exact (remap_repCount_le _ op0 op hop).trans ((repCount_le_maxCount (p 0) hop0).trans (hM 0))
    · exact conjSymOps_repCount_le N τ M k (fun i => p i.succ) (fun i => σ i.succ)
        (hOff + (p 0).numHid) (fun i => hM i.succ) op hop

theorem SymbolicTermProg.conjSym_maxCount_le (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {k : ℕ} (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap) :
    (SymbolicTermProg.conjSym N τ lib trie p σ).maxCount ≤
      Finset.univ.sup fun i => (p i).maxCount :=
  foldl_max_le SymOp.repCount _ 0 _ (Nat.zero_le _)
    (conjSymOps_repCount_le N τ _ k p σ 0 fun i =>
      Finset.le_sup (f := fun i => (p i).maxCount) (Finset.mem_univ i))

theorem SymbolicTermProg.conjSymF_maxCount_le (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {ι : Type} [Fintype ι] (p : ι → SymbolicTermProg)
    (σ : ι → SliceMap) :
    (SymbolicTermProg.conjSymF N τ lib trie p σ).maxCount ≤
      Finset.univ.sup fun i => (p i).maxCount := by
  refine (SymbolicTermProg.conjSym_maxCount_le N τ lib trie
    (fun i => p ((Fintype.equivFin ι).symm i))
    (fun i => σ ((Fintype.equivFin ι).symm i))).trans ?_
  exact Finset.sup_le fun i _ =>
    Finset.le_sup (f := fun i => (p i).maxCount) (Finset.mem_univ ((Fintype.equivFin ι).symm i))

theorem SymWiredLocalData.applySym_maxCount_le {sh sh' : FGShape} {D : LocalData sh sh'}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (W : SymWiredLocalData D lib trie)
    {F : sh.Factors} (C : SymFactors sh F lib trie) (w : sh'.Pos) :
    ((W.applySym C).p w).maxCount ≤ max (W.pK w).maxCount
      (Finset.univ.sup fun v : {v : sh.Pos // D.π v = w} => (C.p v.1).maxCount) := by
  refine (SymbolicTermProg.conjSymF_maxCount_le (sh'.nBits w) (W.τ w) lib trie
    (W.applyFam C w) (W.applySlice w)).trans ?_
  refine Finset.sup_le fun o _ => ?_
  cases o with
  | none => exact le_max_left _ _
  | some v =>
    exact (Finset.le_sup (f := fun v : {v : sh.Pos // D.π v = w} => (C.p v.1).maxCount)
      (Finset.mem_univ v)).trans (le_max_right (W.pK w).maxCount _)

theorem SymWiredLocalData.comp_pK_maxCount_le {sh sh' sh'' : FGShape} {D₁ : LocalData sh sh'}
    {D₂ : LocalData sh' sh''} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (W₁ : SymWiredLocalData D₁ lib trie) (W₂ : SymWiredLocalData D₂ lib trie) (w : sh''.Pos) :
    ((W₁.comp W₂).pK w).maxCount ≤ max (W₂.pK w).maxCount
      (Finset.univ.sup fun u : {u : sh'.Pos // D₂.π u = w} => (W₁.pK u.1).maxCount) := by
  change (compK W₁ W₂ w).maxCount ≤ _
  unfold compK
  refine (SymbolicTermProg.conjSymF_maxCount_le (sh''.nBits w + compTau W₁ W₂ w) 0
    lib trie (compFamK W₁ W₂ w) (compSliceK W₁ W₂ w)).trans ?_
  refine Finset.sup_le fun o _ => ?_
  cases o with
  | none => exact le_max_left _ _
  | some u =>
    exact (Finset.le_sup (f := fun u : {u : sh'.Pos // D₂.π u = w} => (W₁.pK u.1).maxCount)
      (Finset.mem_univ u)).trans (le_max_right (W₂.pK w).maxCount _)

theorem LocalData.comp_fiberCard {sh sh' sh'' : FGShape}
    (D₁ : LocalData sh sh') (D₂ : LocalData sh' sh'') (w : sh''.Pos) :
    Fintype.card {v : sh.Pos // (D₁.comp D₂).π v = w} =
      ∑ u : {u : sh'.Pos // D₂.π u = w}, Fintype.card {v : sh.Pos // D₁.π v = u.1} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (compFiberEquiv D₁ D₂ w).symm

end MaxCountAndFiber

/-! ### `SymWidthStep` and `WHistory.symFactors` -/

/-- Symbolic realization of a `WidthStep` over a fixed `(lib, trie)`, independent of factors. -/
structure SymWidthStep {P Q : LaneBaseGraph → Prop} (τ : WidthStep P Q)
    (lib : List TermCircuit) (trie : List PrefixTrieNode) where
  symLoc : ∀ G hG b ι, SymWiredLocalData (τ.loc G hG b ι) lib trie

namespace SymWidthStep

variable {lib : List TermCircuit} {trie : List PrefixTrieNode}

/-- Composition of symbolic width steps, matching `WidthStep.comp`. -/
noncomputable def comp {P Q R : LaneBaseGraph → Prop} {τ₁ : WidthStep P Q} {τ₂ : WidthStep Q R}
    (S₁ : SymWidthStep τ₁ lib trie) (S₂ : SymWidthStep τ₂ lib trie)
    (hρ₂ : 0 ≤ τ₂.ρ) (hκ₁ : 1 ≤ τ₁.κ) :
    SymWidthStep (τ₁.comp τ₂ hρ₂ hκ₁) lib trie where
  symLoc G hG b ι := (S₁.symLoc G hG b ι.1).comp (S₂.symLoc _ (τ₁.next G hG b ι.1) _ ι.2)

/-- Weakening of a symbolic width step along shape implications. -/
def weaken {P Q P' Q' : LaneBaseGraph → Prop} {τ : WidthStep P Q}
    (S : SymWidthStep τ lib trie) (hP : ∀ G, P' G → P G) (hQ : ∀ G, Q G → Q' G) :
    SymWidthStep (τ.weaken hP hQ) lib trie where
  symLoc G hG b ι := S.symLoc G (hP G hG) b ι

/-- Transport of a symbolic width step along an equality of width steps. -/
def ofEq {P Q : LaneBaseGraph → Prop} {τ₁ τ₂ : WidthStep P Q} (h : τ₁ = τ₂)
    (S : SymWidthStep τ₁ lib trie) : SymWidthStep τ₂ lib trie :=
  h ▸ S

/-- Shift the shared `(lib, trie)` of a symbolic width step. -/
def shiftLib {P Q : LaneBaseGraph → Prop} {τ : WidthStep P Q} (S : SymWidthStep τ lib trie)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOff trieOff : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < lib.length), lib'[libOff + i]? = some lib[i])
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff)) :
    SymWidthStep τ lib' trie' where
  symLoc G hG b ι := (S.symLoc G hG b ι).shiftLib lib' trie' libOff trieOff hlt' hLib hTrie

/-- Symbolic realization of `WidthStep.idStep`. -/
noncomputable def idStep (P : LaneBaseGraph → Prop) (hlt : LibTrieOK lib trie) :
    SymWidthStep (WidthStep.idStep P) lib trie where
  symLoc G _ b _ := SymWiredLocalData.id (laneShape G b) hlt

end SymWidthStep

/-- Truncated chain of symbolic width steps matching `truncWidth`. -/
noncomputable def truncSymWidth {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {N : ℕ}
    {τ : (k : ℕ) → k < N → WidthStep (Shp k) (Shp (k + 1))}
    (S : ∀ k h, SymWidthStep (τ k h) lib trie) (hlt : LibTrieOK lib trie) (k : ℕ) :
    SymWidthStep (truncWidth τ k) lib trie :=
  if h : k < N then
    ((S k h).weaken
      (fun G hG => by unfold truncShape at hG; rwa [min_eq_left h.le] at hG)
      (fun G hG => by unfold truncShape; rwa [min_eq_left (by omega)])).ofEq
      (by unfold truncWidth; rw [dif_pos h])
  else
    ((SymWidthStep.idStep (Shp N) hlt).weaken
      (fun G hG => by unfold truncShape at hG; rwa [min_eq_right (by omega)] at hG)
      (fun G hG => by unfold truncShape; rwa [min_eq_right (by omega)])).ofEq
      (by unfold truncWidth; rw [dif_neg h])

/-- Step-by-step symbolic compilation along a width history `h` from initial `SymFactors C`. -/
noncomputable def WHistory.symFactors {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))} :
    ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ} {F : LaneFactors G b}
      (h : WHistory τ n k G hG b) (_σ : ∀ m, SymWidthStep (τ m) lib trie)
      (_C : SymFactors (laneShape G b) (laneToFG F) lib trie),
      SymFactors (laneShape (h.terminal τ).1 (h.terminal τ).2)
        ((h.local τ).apply (laneToFG F)) lib trie
  | 0, _, _, _, _, _, _, _, C => C.congr (LocalData.apply_id _).symm
  | n + 1, k, G, hG, b, F, h, σ, C =>
    let C₁ : SymFactors (laneShape ((τ k).graph G hG b h.1) ((τ k).b' G hG b h.1))
        (laneToFG (laneOfFG (((τ k).loc G hG b h.1).apply (laneToFG F)))) lib trie :=
      (((σ k).symLoc G hG b h.1).applySym C).congr (laneToFG_laneOfFG _).symm
    let C₂ := WHistory.symFactors (n := n) (k := k + 1) h.2 σ C₁
    C₂.congr (by
      rw [laneToFG_laneOfFG]
      exact (LocalData.apply_comp ((τ k).loc G hG b h.1) (h.2.local τ) (laneToFG F)).symm)

theorem WHistory.symFactors_zero_p {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))}
    {k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ} {F : LaneFactors G b}
    (h : WHistory τ 0 k G hG b) (σ : ∀ m, SymWidthStep (τ m) lib trie)
    (C : SymFactors (laneShape G b) (laneToFG F) lib trie) (w : (h.terminal τ).1.Pos) :
    ((h.symFactors σ C).p w) = C.p w := rfl

theorem WHistory.symFactors_succ_p {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))}
    {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ} {F : LaneFactors G b}
    (h : WHistory τ (n + 1) k G hG b) (σ : ∀ m, SymWidthStep (τ m) lib trie)
    (C : SymFactors (laneShape G b) (laneToFG F) lib trie)
    (w : (h.terminal τ).1.Pos) :
    ((h.symFactors σ C).p w) =
      ((h.2.symFactors σ ((((σ k).symLoc G hG b h.1).applySym C).congr
        (laneToFG_laneOfFG _).symm)).p w) := rfl

/-! ### Uniform step and history bounds -/

section UniformBounds

/-- Maximum arc width of a width function `b` on `G`. -/
def maxWidth {G : LaneBaseGraph} (b : G.Arc → ℕ) : ℕ :=
  Finset.univ.sup b

theorem maxWidth_le_iff {G : LaneBaseGraph} (b : G.Arc → ℕ) (W : ℕ) :
    maxWidth b ≤ W ↔ ∀ f, b f ≤ W :=
  ⟨fun h f => (Finset.le_sup (Finset.mem_univ f)).trans h,
   fun h => Finset.sup_le fun f _ => h f⟩

/-- `clog 2 (a * b + 2) ≤ clog 2 a + clog 2 b + 2` for all `a b`. -/
theorem clog_mul_add_le (a b : ℕ) : Nat.clog 2 (a * b + 2) ≤ Nat.clog 2 a + Nat.clog 2 b + 2 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have ha : a ≤ 2 ^ Nat.clog 2 a := Nat.le_pow_clog (by norm_num) a
  have hb : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by norm_num) b
  have hpow : 1 ≤ 2 ^ (Nat.clog 2 a + Nat.clog 2 b) := Nat.one_le_pow _ _ (by norm_num)
  calc a * b + 2 ≤ 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul ha hb) 2
    _ = 2 ^ (Nat.clog 2 a + Nat.clog 2 b) + 2 := by rw [← pow_add]
    _ ≤ 2 ^ (Nat.clog 2 a + Nat.clog 2 b) + 2 * 2 ^ (Nat.clog 2 a + Nat.clog 2 b) := by omega
    _ ≤ 4 * 2 ^ (Nat.clog 2 a + Nat.clog 2 b) := by omega
    _ = 2 ^ (Nat.clog 2 a + Nat.clog 2 b + 2) := by ring

/-- Uniform step-level symbolic size bounds for `(τ, S)`. -/
structure StepSymBound {P Q : LaneBaseGraph → Prop} (τ : WidthStep P Q)
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (S : SymWidthStep τ lib trie)
    (Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ) : Prop where
  fiber_le : ∀ G hG b ι w,
    Fintype.card {v : (laneShape G b).Pos // (τ.loc G hG b ι).π v = w} ≤ Fτ
  μ_len_le : ∀ G hG b ι w v, ((S.symLoc G hG b ι).μ w v).length ≤ Lμ
  κ_len_le : ∀ G hG b ι w, ((S.symLoc G hG b ι).κ w).length ≤ Kκ
  pK_ops_le : ∀ G hG b ι w, ((S.symLoc G hG b ι).pK w).ops.length ≤ Kops
  pK_argsLen_le : ∀ G hG b ι w, ∀ op ∈ ((S.symLoc G hG b ι).pK w).ops, op.argsLen ≤ A
  hid_le : ∀ G hG b ι w,
    (S.symLoc G hG b ι).τ w + ((S.symLoc G hG b ι).pK w).numHid ≤
      Hc * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)
  maxCount_le : ∀ G hG b ι w,
    ((S.symLoc G hG b ι).pK w).maxCount ≤
      Mc * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)
  width_le : ∀ G hG b ι, maxWidth (τ.b' G hG b ι) + 1 ≤ Wstep * (maxWidth b + 1)

theorem StepSymBound.mono {P Q : LaneBaseGraph → Prop} {τ : WidthStep P Q}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} {S : SymWidthStep τ lib trie}
    {Fτ Lμ Kκ Kops A Hc Mc Wstep Fτ' Lμ' Kκ' Kops' A' Hc' Mc' Wstep' : ℕ}
    (h : StepSymBound τ S Fτ Lμ Kκ Kops A Hc Mc Wstep)
    (hF : Fτ ≤ Fτ') (hL : Lμ ≤ Lμ') (hK : Kκ ≤ Kκ') (hO : Kops ≤ Kops') (hA : A ≤ A')
    (hH : Hc ≤ Hc') (hM : Mc ≤ Mc') (hW : Wstep ≤ Wstep') :
    StepSymBound τ S Fτ' Lμ' Kκ' Kops' A' Hc' Mc' Wstep' where
  fiber_le G hG b ι w := (h.fiber_le G hG b ι w).trans hF
  μ_len_le G hG b ι w v := (h.μ_len_le G hG b ι w v).trans hL
  κ_len_le G hG b ι w := (h.κ_len_le G hG b ι w).trans hK
  pK_ops_le G hG b ι w := (h.pK_ops_le G hG b ι w).trans hO
  pK_argsLen_le G hG b ι w op hop := (h.pK_argsLen_le G hG b ι w op hop).trans hA
  hid_le G hG b ι w := (h.hid_le G hG b ι w).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hH))
  maxCount_le G hG b ι w := (h.maxCount_le G hG b ι w).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM))
  width_le G hG b ι := (h.width_le G hG b ι).trans (Nat.mul_le_mul_right _ hW)

theorem StepSymBound.weaken {P Q P' Q' : LaneBaseGraph → Prop} {τ : WidthStep P Q}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} {S : SymWidthStep τ lib trie}
    {Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ}
    (hB : StepSymBound τ S Fτ Lμ Kκ Kops A Hc Mc Wstep)
    (hP : ∀ G, P' G → P G) (hQ : ∀ G, Q G → Q' G) :
    StepSymBound (τ.weaken hP hQ) (S.weaken hP hQ) Fτ Lμ Kκ Kops A Hc Mc Wstep where
  fiber_le G hG b ι w := hB.fiber_le G (hP G hG) b ι w
  μ_len_le G hG b ι w v := hB.μ_len_le G (hP G hG) b ι w v
  κ_len_le G hG b ι w := hB.κ_len_le G (hP G hG) b ι w
  pK_ops_le G hG b ι w := hB.pK_ops_le G (hP G hG) b ι w
  pK_argsLen_le G hG b ι w op hop := hB.pK_argsLen_le G (hP G hG) b ι w op hop
  hid_le G hG b ι w := hB.hid_le G (hP G hG) b ι w
  maxCount_le G hG b ι w := hB.maxCount_le G (hP G hG) b ι w
  width_le G hG b ι := hB.width_le G (hP G hG) b ι

theorem StepSymBound.ofEq {P Q : LaneBaseGraph → Prop} {τ₁ τ₂ : WidthStep P Q}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} {S : SymWidthStep τ₁ lib trie}
    {Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ} (h : τ₁ = τ₂)
    (hB : StepSymBound τ₁ S Fτ Lμ Kκ Kops A Hc Mc Wstep) :
    StepSymBound τ₂ (S.ofEq h) Fτ Lμ Kκ Kops A Hc Mc Wstep := by
  subst h
  exact hB

theorem card_fiber_equiv {α β : Type} [Fintype α] [DecidableEq β] (e : α ≃ β) (w : β) :
    Fintype.card {v : α // e v = w} = 1 :=
  Fintype.card_eq_one_iff.2 ⟨⟨e.symm w, e.apply_symm_apply w⟩,
    fun x => Subtype.ext (e.injective (x.2.trans (e.apply_symm_apply w).symm))⟩

private theorem idStep_fiber_le (P : LaneBaseGraph → Prop)
    (G : LaneBaseGraph) (_hG : P G) (b : G.Arc → ℕ) (_ι : (WidthStep.idStep P).Idx G _hG b)
    (w : (laneShape ((WidthStep.idStep P).graph G _hG b _ι)
      ((WidthStep.idStep P).b' G _hG b _ι)).Pos) :
    Fintype.card {v : (laneShape G b).Pos // ((WidthStep.idStep P).loc G _hG b _ι).π v = w} ≤
      1 := by
  let w' : (laneShape G b).Pos := w
  change Fintype.card {v : (laneShape G b).Pos // (LocalData.id (laneShape G b)).π v = w'} ≤ 1
  exact le_of_eq (card_fiber_equiv (Equiv.refl (laneShape G b).Pos) w')

private theorem idStep_pK_ops_nil (P : LaneBaseGraph → Prop) {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (hlt : LibTrieOK lib trie)
    (G : LaneBaseGraph) (hG : P G) (b : G.Arc → ℕ) (ι : (WidthStep.idStep P).Idx G hG b)
    (w : (laneShape ((WidthStep.idStep P).graph G hG b ι)
      ((WidthStep.idStep P).b' G hG b ι)).Pos) :
    (((SymWidthStep.idStep P hlt).symLoc G hG b ι).pK w).ops = [] :=
  SymWiredLocalData.id_pK_ops (laneShape G b) hlt w

theorem StepSymBound.idStep (P : LaneBaseGraph → Prop) {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (hlt : LibTrieOK lib trie) :
    StepSymBound (WidthStep.idStep P) (SymWidthStep.idStep P hlt) 1 1 0 0 0 0 0 1 where
  fiber_le G hG b ι w := idStep_fiber_le P G hG b ι w
  μ_len_le G _ b _ w v := le_of_eq (SymWiredLocalData.id_μ_length (laneShape G b) hlt w v)
  κ_len_le G _ b _ w := le_of_eq (SymWiredLocalData.id_κ_length (laneShape G b) hlt w)
  pK_ops_le G hG b ι w := by
    rw [idStep_pK_ops_nil P hlt G hG b ι w]
    rfl
  pK_argsLen_le G hG b ι w op hop := by
    rw [idStep_pK_ops_nil P hlt G hG b ι w] at hop
    simp at hop
  hid_le G _ b _ w := Nat.zero_le _
  maxCount_le G hG b ι w := by
    unfold SymbolicTermProg.maxCount
    rw [idStep_pK_ops_nil P hlt G hG b ι w]
    simp
  width_le G _ b _ := by
    change maxWidth b + 1 ≤ 1 * (maxWidth b + 1)
    omega

theorem truncSymWidth_bound {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {N : ℕ}
    {τ : (k : ℕ) → k < N → WidthStep (Shp k) (Shp (k + 1))}
    {S : ∀ k h, SymWidthStep (τ k h) lib trie}
    {Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ}
    (hB : ∀ k h, StepSymBound (τ k h) (S k h) (max Fτ 1) (max Lμ 1) Kκ Kops A Hc Mc (max Wstep 1))
    (hlt : LibTrieOK lib trie) (k : ℕ) :
    StepSymBound (truncWidth τ k) (truncSymWidth S hlt k)
      (max Fτ 1) (max Lμ 1) Kκ Kops A Hc Mc (max Wstep 1) := by
  unfold truncSymWidth
  split_ifs with h
  · exact StepSymBound.ofEq (by unfold truncWidth; rw [dif_pos h])
      ((hB k h).weaken
        (fun G hG => by unfold truncShape at hG; rwa [min_eq_left h.le] at hG)
        (fun G hG => by unfold truncShape; rwa [min_eq_left (by omega)]))
  · exact StepSymBound.ofEq (by unfold truncWidth; rw [dif_neg h])
      (((StepSymBound.idStep (Shp N) hlt).weaken
        (fun G hG => by unfold truncShape at hG; rwa [min_eq_right (by omega)] at hG)
        (fun G hG => by unfold truncShape; rwa [min_eq_right (by omega)])).mono
        (le_max_right _ _) (le_max_right _ _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) (le_max_right _ _))

/-- Per-step multiplicative constant for `ops.length` in `WHistory.symFactors`. -/
def symOpsMult (Fτ Lμ Kκ Kops A : ℕ) : ℕ :=
  Kops * (1 + A * (Kκ + 1)) + Fτ * (1 + A * (Lμ + 1)) + 1

/-- Per-step multiplicative constant for `numHid` in `WHistory.symFactors`. -/
def symHidMult (Fτ Hc Wstep : ℕ) : ℕ :=
  max Fτ (Hc + Wstep ^ 2)

theorem WHistory.terminal_maxWidth_le {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))}
    {σ : ∀ m, SymWidthStep (τ m) lib trie}
    {Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ}
    (hB : ∀ m, StepSymBound (τ m) (σ m) Fτ Lμ Kκ Kops A Hc Mc Wstep) :
    ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ}
      (h : WHistory τ n k G hG b) {W₀ : ℕ} (_hW : ∀ f, b f ≤ W₀),
      maxWidth (h.terminal τ).2 + 1 ≤ Wstep ^ n * (W₀ + 1)
  | 0, _, _, _, b, _, W₀, hW => by
    change maxWidth b + 1 ≤ 1 * (W₀ + 1)
    have hmw := (maxWidth_le_iff b W₀).2 hW
    omega
  | n + 1, k, G, hG, b, h, W₀, hW => by
    have hb1 : maxWidth ((τ k).b' G hG b h.1) + 1 ≤ Wstep * (W₀ + 1) := by
      have h1 := (hB k).width_le G hG b h.1
      have hmw := (maxWidth_le_iff b W₀).2 hW
      exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    have hmem : ∀ f, (τ k).b' G hG b h.1 f ≤ Wstep * (W₀ + 1) - 1 := fun f => by
      have hf := (maxWidth_le_iff ((τ k).b' G hG b h.1) _).1 le_rfl f
      omega
    have hih := WHistory.terminal_maxWidth_le hB h.2 (W₀ := Wstep * (W₀ + 1) - 1) hmem
    have hpos : 1 ≤ Wstep * (W₀ + 1) := le_trans (Nat.succ_pos _) hb1
    have hsub : Wstep * (W₀ + 1) - 1 + 1 = Wstep * (W₀ + 1) := by omega
    rw [hsub] at hih
    refine hih.trans (le_of_eq ?_)
    rw [pow_succ, mul_assoc]

theorem WHistory.symFactors_argsLen_le {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))}
    (σ : ∀ m, SymWidthStep (τ m) lib trie) {Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ}
    (hB : ∀ m, StepSymBound (τ m) (σ m) Fτ Lμ Kκ Kops A Hc Mc Wstep) :
    ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ} {F : LaneFactors G b}
      (h : WHistory τ n k G hG b) (C : SymFactors (laneShape G b) (laneToFG F) lib trie)
      {initArgs : ℕ} (_hArgs : ∀ w, ∀ op ∈ (C.p w).ops, op.argsLen ≤ initArgs)
      (w : (h.terminal τ).1.Pos) (op : SymOp) (_hop : op ∈ ((h.symFactors σ C).p w).ops),
      op.argsLen ≤ max initArgs A
  | 0, _, _, _, _, _, h, C, _, hArgs, w, op, hop => by
    rw [h.symFactors_zero_p σ C w] at hop
    exact (hArgs w op hop).trans (le_max_left _ _)
  | n + 1, k, G, hG, b, F, h, C, initArgs, hArgs, w, op, hop => by
    rw [h.symFactors_succ_p σ C w] at hop
    let C₁ := (((σ k).symLoc G hG b h.1).applySym C).congr (laneToFG_laneOfFG _).symm
    have hArgs₁ : ∀ w', ∀ op' ∈ (C₁.p w').ops, op'.argsLen ≤ max initArgs A := fun w' =>
      SymWiredLocalData.applySym_argsLen_le ((σ k).symLoc G hG b h.1) C (max initArgs A)
        (fun w'' op' hop' => ((hB k).pK_argsLen_le G hG b h.1 w'' op' hop').trans
          (le_max_right _ _))
        (fun v op' hop' => (hArgs v op' hop').trans (le_max_left _ _)) w'
    have hih := WHistory.symFactors_argsLen_le σ hB h.2 C₁ hArgs₁ w op hop
    simpa [max_assoc] using hih

theorem WHistory.symFactors_ops_length_le {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))}
    (σ : ∀ m, SymWidthStep (τ m) lib trie) {Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ}
    (hB : ∀ m, StepSymBound (τ m) (σ m) Fτ Lμ Kκ Kops A Hc Mc Wstep) :
    ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ} {F : LaneFactors G b}
      (h : WHistory τ n k G hG b) (C : SymFactors (laneShape G b) (laneToFG F) lib trie)
      {initOps initArgs : ℕ} (_hOps : ∀ w, (C.p w).ops.length ≤ initOps)
      (_hArgs : ∀ w, ∀ op ∈ (C.p w).ops, op.argsLen ≤ initArgs)
      (w : (h.terminal τ).1.Pos),
      ((h.symFactors σ C).p w).ops.length ≤
        (symOpsMult Fτ Lμ Kκ Kops (max initArgs A)) ^ n * (initOps + 1)
  | 0, _, _, _, _, _, h, C, initOps, _, hOps, _, w => by
    rw [h.symFactors_zero_p, pow_zero, one_mul]
    exact (hOps w).trans (Nat.le_succ _)
  | n + 1, k, G, hG, b, F, h, C, initOps, initArgs, hOps, hArgs, w => by
    rw [h.symFactors_succ_p]
    let C₁ := (((σ k).symLoc G hG b h.1).applySym C).congr (laneToFG_laneOfFG _).symm
    let A' := max initArgs A
    let initOps₁ := Kops * (1 + A' * (Kκ + 1)) + Fτ * initOps * (1 + A' * (Lμ + 1))
    have hArgs₁ : ∀ w', ∀ op' ∈ (C₁.p w').ops, op'.argsLen ≤ A' := fun w' =>
      SymWiredLocalData.applySym_argsLen_le ((σ k).symLoc G hG b h.1) C A'
        (fun w'' op' hop' => ((hB k).pK_argsLen_le G hG b h.1 w'' op' hop').trans
          (le_max_right _ _))
        (fun v op' hop' => (hArgs v op' hop').trans (le_max_left _ _)) w'
    have hOps₁ : ∀ w', (C₁.p w').ops.length ≤ initOps₁ := fun w' => by
      have hu := SymWiredLocalData.applySym_ops_length_le_uniform ((σ k).symLoc G hG b h.1) C
        A' Kκ Lμ
        (fun w'' op' hop' => ((hB k).pK_argsLen_le G hG b h.1 w'' op' hop').trans
          (le_max_right _ _))
        (fun v op' hop' => (hArgs v op' hop').trans (le_max_left _ _))
        (fun w'' => (hB k).κ_len_le G hG b h.1 w'')
        (fun w'' v => (hB k).μ_len_le G hG b h.1 w'' v) w'
      have hK : ((σ k).symLoc G hG b h.1 |>.pK w').ops.length * (1 + A' * (Kκ + 1)) ≤
          Kops * (1 + A' * (Kκ + 1)) :=
        Nat.mul_le_mul_right _ ((hB k).pK_ops_le G hG b h.1 w')
      have hsum : (∑ v : {v : (laneShape G b).Pos // ((τ k).loc G hG b h.1).π v = w'},
            (C.p v.1).ops.length * (1 + A' * (Lμ + 1))) ≤
          Fτ * initOps * (1 + A' * (Lμ + 1)) := by
        calc _ ≤ ∑ _v : {v : (laneShape G b).Pos // ((τ k).loc G hG b h.1).π v = w'},
              initOps * (1 + A' * (Lμ + 1)) :=
            Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hOps v.1)
          _ = Fintype.card {v : (laneShape G b).Pos // ((τ k).loc G hG b h.1).π v = w'} *
              (initOps * (1 + A' * (Lμ + 1))) := by
            simp [Finset.sum_const, smul_eq_mul]
          _ ≤ Fτ * (initOps * (1 + A' * (Lμ + 1))) :=
            Nat.mul_le_mul_right _ ((hB k).fiber_le G hG b h.1 w')
          _ = Fτ * initOps * (1 + A' * (Lμ + 1)) := by ring
      exact hu.trans (Nat.add_le_add hK hsum)
    have hih := WHistory.symFactors_ops_length_le σ hB h.2 C₁ hOps₁ hArgs₁ w
    have hAeq : max A' A = A' := max_eq_left (le_max_right _ _)
    rw [hAeq] at hih
    have hstep : initOps₁ + 1 ≤ symOpsMult Fτ Lμ Kκ Kops A' * (initOps + 1) := by
      dsimp only [initOps₁, symOpsMult]
      have h1 : Fτ * initOps * (1 + A' * (Lμ + 1)) ≤
          (Kops * (1 + A' * (Kκ + 1)) + Fτ * (1 + A' * (Lμ + 1)) + 1) * initOps := by
        calc Fτ * initOps * (1 + A' * (Lμ + 1))
            = (Fτ * (1 + A' * (Lμ + 1))) * initOps := by ring
          _ ≤ (Kops * (1 + A' * (Kκ + 1)) + Fτ * (1 + A' * (Lμ + 1)) + 1) * initOps :=
            Nat.mul_le_mul_right _ (by omega)
      calc Kops * (1 + A' * (Kκ + 1)) + Fτ * initOps * (1 + A' * (Lμ + 1)) + 1
          = Fτ * initOps * (1 + A' * (Lμ + 1)) + (Kops * (1 + A' * (Kκ + 1)) + 1) := by ring
        _ ≤ (Kops * (1 + A' * (Kκ + 1)) + Fτ * (1 + A' * (Lμ + 1)) + 1) * initOps +
              (Kops * (1 + A' * (Kκ + 1)) + Fτ * (1 + A' * (Lμ + 1)) + 1) :=
            Nat.add_le_add h1 (by omega)
        _ = (Kops * (1 + A' * (Kκ + 1)) + Fτ * (1 + A' * (Lμ + 1)) + 1) * (initOps + 1) := by ring
    calc ((h.2.symFactors σ C₁).p w).ops.length
        ≤ symOpsMult Fτ Lμ Kκ Kops A' ^ n * (initOps₁ + 1) := hih
      _ ≤ symOpsMult Fτ Lμ Kκ Kops A' ^ n * (symOpsMult Fτ Lμ Kκ Kops A' * (initOps + 1)) :=
        Nat.mul_le_mul_left _ hstep
      _ = symOpsMult Fτ Lμ Kκ Kops A' ^ (n + 1) * (initOps + 1) := by
        rw [pow_succ, mul_assoc]

theorem WHistory.symFactors_numHid_le {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))}
    (σ : ∀ m, SymWidthStep (τ m) lib trie) {Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ}
    (hB : ∀ m, StepSymBound (τ m) (σ m) Fτ Lμ Kκ Kops A Hc Mc Wstep) :
    ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ} {F : LaneFactors G b}
      (h : WHistory τ n k G hG b) (C : SymFactors (laneShape G b) (laneToFG F) lib trie)
      {W₀ initHid : ℕ} (_hW : ∀ f, b f ≤ W₀) (_hHid : ∀ w, (C.p w).numHid ≤ initHid)
      (w : (h.terminal τ).1.Pos),
      ((h.symFactors σ C).p w).numHid ≤ (symHidMult Fτ Hc Wstep) ^ n * (initHid +
        (W₀ + 1) ^ 2 * (n * (Nat.clog 2 Wstep + 2) + Nat.clog 2 (W₀ + 2) + 2))
  | 0, _, _, _, _, _, h, C, W₀, initHid, _, hHid, w => by
    rw [h.symFactors_zero_p, pow_zero, one_mul]
    exact (hHid w).trans (Nat.le_add_right _ _)
  | n + 1, k, G, hG, b, F, h, C, W₀, initHid, hW, hHid, w => by
    rw [h.symFactors_succ_p]
    let C₁ := (((σ k).symLoc G hG b h.1).applySym C).congr (laneToFG_laneOfFG _).symm
    let L₀ := Nat.clog 2 (W₀ + 2) + 2
    let Bstep := Nat.clog 2 Wstep + 2
    let initHid₁ := Fτ * initHid + Hc * (W₀ + 1) ^ 2 * L₀
    have hmw : maxWidth b ≤ W₀ := (maxWidth_le_iff b W₀).2 hW
    have hHid₁ : ∀ w', (C₁.p w').numHid ≤ initHid₁ := fun w' => by
      have hn := SymWiredLocalData.applySym_numHid ((σ k).symLoc G hG b h.1) C w'
      have hK : ((σ k).symLoc G hG b h.1).τ w' + ((σ k).symLoc G hG b h.1 |>.pK w').numHid ≤
          Hc * (W₀ + 1) ^ 2 * L₀ := by
        refine ((hB k).hid_le G hG b h.1 w').trans ?_
        exact Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
          (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 2)
      have hsum : (∑ v : {v : (laneShape G b).Pos // ((τ k).loc G hG b h.1).π v = w'},
            (C.p v.1).numHid) ≤ Fτ * initHid := by
        calc _ ≤ ∑ _v : {v : (laneShape G b).Pos // ((τ k).loc G hG b h.1).π v = w'},
              initHid := Finset.sum_le_sum fun v _ => hHid v.1
          _ = Fintype.card {v : (laneShape G b).Pos // ((τ k).loc G hG b h.1).π v = w'} *
              initHid := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ Fτ * initHid := Nat.mul_le_mul_right _ ((hB k).fiber_le G hG b h.1 w')
      change ((((σ k).symLoc G hG b h.1).applySym C).p w').numHid ≤ _
      omega
    have hb1 : maxWidth ((τ k).b' G hG b h.1) + 1 ≤ Wstep * (W₀ + 1) :=
      ((hB k).width_le G hG b h.1).trans (Nat.mul_le_mul_left _ (by omega))
    have hW₁ : ∀ f, (τ k).b' G hG b h.1 f ≤ Wstep * (W₀ + 1) - 1 := fun f => by
      have hf := (maxWidth_le_iff ((τ k).b' G hG b h.1) _).1 le_rfl f
      omega
    have hih := WHistory.symFactors_numHid_le σ hB h.2 C₁ hW₁ hHid₁ w
    have hpos : 1 ≤ Wstep * (W₀ + 1) := le_trans (Nat.succ_pos _) hb1
    have hsub₁ : Wstep * (W₀ + 1) - 1 + 1 = Wstep * (W₀ + 1) := by omega
    have hsub₂ : Wstep * (W₀ + 1) - 1 + 2 = Wstep * (W₀ + 1) + 1 := by omega
    rw [hsub₁, hsub₂] at hih
    have hlog : Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2 ≤ Bstep + L₀ := by
      have h1 : Wstep * (W₀ + 1) + 1 ≤ Wstep * (W₀ + 2) + 2 := by
        have h2 : Wstep * (W₀ + 1) ≤ Wstep * (W₀ + 2) := Nat.mul_le_mul_left Wstep (by omega)
        omega
      have h2 := (Nat.clog_mono_right 2 h1).trans (clog_mul_add_le Wstep (W₀ + 2))
      dsimp only [Bstep, L₀]
      omega
    have hChidF : Fτ ≤ symHidMult Fτ Hc Wstep := le_max_left _ _
    have hChidH : Hc + Wstep ^ 2 ≤ symHidMult Fτ Hc Wstep := le_max_right _ _
    have hbig : initHid₁ + (Wstep * (W₀ + 1)) ^ 2 *
          (n * Bstep + (Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2)) ≤
        symHidMult Fτ Hc Wstep *
          (initHid + (W₀ + 1) ^ 2 * ((n + 1) * Bstep + L₀)) := by
      have hpart1 : Fτ * initHid ≤ symHidMult Fτ Hc Wstep * initHid :=
        Nat.mul_le_mul_right _ hChidF
      have hpart2 : Hc * (W₀ + 1) ^ 2 * L₀ + (Wstep * (W₀ + 1)) ^ 2 *
            (n * Bstep + (Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2)) ≤
          symHidMult Fτ Hc Wstep * ((W₀ + 1) ^ 2 * ((n + 1) * Bstep + L₀)) := by
        have hlt1 : L₀ ≤ (n + 1) * Bstep + L₀ := Nat.le_add_left _ _
        have hlt2 : n * Bstep + (Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2) ≤
            (n + 1) * Bstep + L₀ := by
          rw [add_mul, one_mul]
          omega
        calc Hc * (W₀ + 1) ^ 2 * L₀ + (Wstep * (W₀ + 1)) ^ 2 *
              (n * Bstep + (Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2))
            ≤ Hc * ((W₀ + 1) ^ 2 * ((n + 1) * Bstep + L₀)) +
              Wstep ^ 2 * ((W₀ + 1) ^ 2 * ((n + 1) * Bstep + L₀)) := by
              refine Nat.add_le_add ?_ ?_
              · rw [mul_assoc Hc ((W₀ + 1) ^ 2) L₀]
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlt1)
              · rw [mul_pow, mul_assoc (Wstep ^ 2) ((W₀ + 1) ^ 2)]
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlt2)
          _ = (Hc + Wstep ^ 2) * ((W₀ + 1) ^ 2 * ((n + 1) * Bstep + L₀)) := by ring
          _ ≤ symHidMult Fτ Hc Wstep * ((W₀ + 1) ^ 2 * ((n + 1) * Bstep + L₀)) :=
              Nat.mul_le_mul_right _ hChidH
      calc initHid₁ + (Wstep * (W₀ + 1)) ^ 2 *
              (n * Bstep + (Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2))
          = Fτ * initHid + (Hc * (W₀ + 1) ^ 2 * L₀ + (Wstep * (W₀ + 1)) ^ 2 *
              (n * Bstep + (Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2))) := by
            dsimp only [initHid₁]; ring
        _ ≤ symHidMult Fτ Hc Wstep * initHid +
              symHidMult Fτ Hc Wstep * ((W₀ + 1) ^ 2 * ((n + 1) * Bstep + L₀)) :=
            Nat.add_le_add hpart1 hpart2
        _ = symHidMult Fτ Hc Wstep *
              (initHid + (W₀ + 1) ^ 2 * ((n + 1) * Bstep + L₀)) := by ring
    calc ((h.2.symFactors σ C₁).p w).numHid
        ≤ symHidMult Fτ Hc Wstep ^ n * (initHid₁ + (Wstep * (W₀ + 1)) ^ 2 *
            (n * (Nat.clog 2 Wstep + 2) + (Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2))) := by
          simpa [add_assoc] using hih
      _ ≤ symHidMult Fτ Hc Wstep ^ n *
            (symHidMult Fτ Hc Wstep * (initHid + (W₀ + 1) ^ 2 * ((n + 1) * Bstep + L₀))) :=
          Nat.mul_le_mul_left _ hbig
      _ = symHidMult Fτ Hc Wstep ^ (n + 1) *
            (initHid + (W₀ + 1) ^ 2 * ((n + 1) * Bstep + Nat.clog 2 (W₀ + 2) + 2)) := by
          rw [pow_succ, mul_assoc]
          dsimp only [Bstep, L₀]
          ring

theorem WHistory.symFactors_maxCount_le {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {Shp : ℕ → LaneBaseGraph → Prop} {τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))}
    (σ : ∀ m, SymWidthStep (τ m) lib trie) {Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ}
    (hB : ∀ m, StepSymBound (τ m) (σ m) Fτ Lμ Kκ Kops A Hc Mc Wstep) :
    ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ} {F : LaneFactors G b}
      (h : WHistory τ n k G hG b) (C : SymFactors (laneShape G b) (laneToFG F) lib trie)
      {W₀ initCount : ℕ} (_hW : ∀ f, b f ≤ W₀) (_hCnt : ∀ w, (C.p w).maxCount ≤ initCount)
      (w : (h.terminal τ).1.Pos),
      ((h.symFactors σ C).p w).maxCount ≤ max initCount (Mc * (Wstep ^ n * (W₀ + 1)) ^ 2 *
        (n * (Nat.clog 2 Wstep + 2) + Nat.clog 2 (W₀ + 2) + 2))
  | 0, _, _, _, _, _, h, C, _, initCount, _, hCnt, w => by
    rw [h.symFactors_zero_p]
    exact (hCnt w).trans (le_max_left _ _)
  | n + 1, k, G, hG, b, F, h, C, W₀, initCount, hW, hCnt, w => by
    rw [h.symFactors_succ_p]
    let C₁ := (((σ k).symLoc G hG b h.1).applySym C).congr (laneToFG_laneOfFG _).symm
    let L₀ := Nat.clog 2 (W₀ + 2) + 2
    let Bstep := Nat.clog 2 Wstep + 2
    let stepTerm := Mc * (W₀ + 1) ^ 2 * L₀
    let initCount₁ := max initCount stepTerm
    have hmw : maxWidth b ≤ W₀ := (maxWidth_le_iff b W₀).2 hW
    have hCnt₁ : ∀ w', (C₁.p w').maxCount ≤ initCount₁ := fun w' => by
      have hm := SymWiredLocalData.applySym_maxCount_le ((σ k).symLoc G hG b h.1) C w'
      have hK : ((σ k).symLoc G hG b h.1 |>.pK w').maxCount ≤ stepTerm := by
        refine ((hB k).maxCount_le G hG b h.1 w').trans ?_
        exact Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
          (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 2)
      have hsup : (Finset.univ.sup fun v :
          {v : (laneShape G b).Pos // ((τ k).loc G hG b h.1).π v = w'} => (C.p v.1).maxCount) ≤
          initCount := Finset.sup_le fun v _ => hCnt v.1
      change ((((σ k).symLoc G hG b h.1).applySym C).p w').maxCount ≤ _
      exact hm.trans (max_le_max hK hsup |>.trans (le_of_eq (max_comm _ _)))
    have hb1 : maxWidth ((τ k).b' G hG b h.1) + 1 ≤ Wstep * (W₀ + 1) :=
      ((hB k).width_le G hG b h.1).trans (Nat.mul_le_mul_left _ (by omega))
    have hW₁ : ∀ f, (τ k).b' G hG b h.1 f ≤ Wstep * (W₀ + 1) - 1 := fun f => by
      have hf := (maxWidth_le_iff ((τ k).b' G hG b h.1) _).1 le_rfl f
      omega
    have hih := WHistory.symFactors_maxCount_le σ hB h.2 C₁ hW₁ hCnt₁ w
    have hpos : 1 ≤ Wstep * (W₀ + 1) := le_trans (Nat.succ_pos _) hb1
    have hWstep : 1 ≤ Wstep := Nat.pos_of_mul_pos_right hpos
    have hsub₁ : Wstep * (W₀ + 1) - 1 + 1 = Wstep * (W₀ + 1) := by omega
    have hsub₂ : Wstep * (W₀ + 1) - 1 + 2 = Wstep * (W₀ + 1) + 1 := by omega
    rw [hsub₁, hsub₂] at hih
    have hlog : Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2 ≤ Bstep + L₀ := by
      have h1 : Wstep * (W₀ + 1) + 1 ≤ Wstep * (W₀ + 2) + 2 := by
        have h2 : Wstep * (W₀ + 1) ≤ Wstep * (W₀ + 2) := Nat.mul_le_mul_left Wstep (by omega)
        omega
      have h2 := (Nat.clog_mono_right 2 h1).trans (clog_mul_add_le Wstep (W₀ + 2))
      dsimp only [Bstep, L₀]
      omega
    let rhs := Mc * (Wstep ^ (n + 1) * (W₀ + 1)) ^ 2 * ((n + 1) * Bstep + L₀)
    have hStepLe : stepTerm ≤ rhs := by
      have hp : W₀ + 1 ≤ Wstep ^ (n + 1) * (W₀ + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos hWstep)
      have hl : L₀ ≤ (n + 1) * Bstep + L₀ := Nat.le_add_left _ _
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2)) hl
    have hTailLe : Mc * (Wstep ^ n * (Wstep * (W₀ + 1))) ^ 2 *
          (n * Bstep + (Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2)) ≤ rhs := by
      have hpow : Wstep ^ n * (Wstep * (W₀ + 1)) = Wstep ^ (n + 1) * (W₀ + 1) := by
        rw [← mul_assoc, ← pow_succ]
      rw [hpow]
      refine Nat.mul_le_mul_left _ ?_
      rw [add_mul, one_mul]
      omega
    calc ((h.2.symFactors σ C₁).p w).maxCount
        ≤ max initCount₁ (Mc * (Wstep ^ n * (Wstep * (W₀ + 1))) ^ 2 *
            (n * Bstep + (Nat.clog 2 (Wstep * (W₀ + 1) + 1) + 2))) := by
          simpa [Bstep, add_assoc] using hih
      _ ≤ max initCount rhs := max_le (max_le (le_max_left _ _) (hStepLe.trans (le_max_right _ _)))
          (hTailLe.trans (le_max_right _ _))
      _ = max initCount (Mc * (Wstep ^ (n + 1) * (W₀ + 1)) ^ 2 *
            ((n + 1) * (Nat.clog 2 Wstep + 2) + Nat.clog 2 (W₀ + 2) + 2)) := by
          simp only [rhs, Bstep, L₀, add_assoc]

end UniformBounds

/-! ### Symbolic degree-raising width step (`raiseWidthStep`) -/

section RaiseSym

/-- Left factor of `raiseSymWidthStep` (`SymWiredLocalData.refine`). -/
noncomputable def raiseSymW₁ {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (G : LaneBaseGraph) (r : ℕ) (b : G.Arc → ℕ) (hr : 1 ≤ r) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData ((laneShape G b).refineLocal (raiseOld G r)
      (raiseWidth G r ⟨b, fun _ _ _ => 0⟩) (raiseEnc G r b hr)) lib trie :=
  SymWiredLocalData.refine (laneShape G b) (raiseOld G r) (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)
    (sum_fiber_raise G r ⟨b, fun _ _ _ => 0⟩ hr) hlt

/-- Right factor of `raiseSymWidthStep` (`SymWiredLocalData.toLane`). -/
noncomputable def raiseSymW₂ {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (G : LaneBaseGraph) (r : ℕ) (b : G.Arc → ℕ) (hr : 1 ≤ r) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData ((raiseShape G r b).toLaneLocal (raiseGraph G r) (Equiv.refl _)
      (Equiv.refl _) (raise_src G r ⟨b, fun _ _ _ => 0⟩ hr)
      (raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr)) lib trie :=
  SymWiredLocalData.toLane (raiseShape G r b) (raiseGraph G r) (Equiv.refl _) (Equiv.refl _)
    (raise_src G r ⟨b, fun _ _ _ => 0⟩ hr) (raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr) hlt

/-- Symbolic realization of `raiseWidthStep m n L hmn` from `refine` and `toLane`. -/
noncomputable def raiseSymWidthStep (m n L : ℕ) (hmn : m ≤ n) {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (hlt : LibTrieOK lib trie) :
    SymWidthStep (raiseWidthStep m n L hmn) lib trie where
  symLoc G _ b _ :=
    (raiseSymW₁ G (2 ^ (n - m)) b Nat.one_le_two_pow hlt).comp
      (raiseSymW₂ G (2 ^ (n - m)) b Nat.one_le_two_pow hlt)

theorem card_arcSrc_eq {G : LaneBaseGraph} (w : G.Pos) :
    Fintype.card {e : G.Arc // G.arcSrc e = w} = G.d :=
  (Fintype.card_congr (G.outSlotEquiv w).symm).trans (Fintype.card_fin G.d)

theorem card_arcDst_eq {G : LaneBaseGraph} (w : G.Pos) :
    Fintype.card {e : G.Arc // G.arcDst e = w} = G.d :=
  (Fintype.card_congr (G.inSlotEquiv w).symm).trans (Fintype.card_fin G.d)

private theorem nearlyEqualSplit_le (b l : ℕ) (i : Fin l) :
    Compression.nearlyEqualSplit b l i ≤ b := by
  unfold Compression.nearlyEqualSplit
  split_ifs with h
  · have h1 := Nat.div_add_mod b l
    have hl : 1 ≤ l := by have := i.isLt; omega
    have h2 : b / l ≤ l * (b / l) := Nat.le_mul_of_pos_left _ hl
    omega
  · rw [Nat.add_zero]
    exact Nat.div_le_self b l

private theorem raiseSymWidthStep_fiber_le (m n L : ℕ) (hmn : m ≤ n)
    (G : LaneBaseGraph) (hG : G.d = 2 ^ m ∧ G.L = L) (b : G.Arc → ℕ)
    (ι : (raiseWidthStep m n L hmn).Idx G hG b)
    (w : (laneShape ((raiseWidthStep m n L hmn).graph G hG b ι)
      ((raiseWidthStep m n L hmn).b' G hG b ι)).Pos) :
    Fintype.card {v : (laneShape G b).Pos // ((raiseWidthStep m n L hmn).loc G hG b ι).π v = w} ≤
      1 := by
  let r := 2 ^ (n - m)
  let hr : 1 ≤ r := Nat.one_le_two_pow
  let b' := raiseWidth G r ⟨b, fun _ _ _ => 0⟩
  let D₁ := (laneShape G b).refineLocal (raiseOld G r) b' (raiseEnc G r b hr)
  let D₂ := (raiseShape G r b).toLaneLocal (raiseGraph G r) (Equiv.refl _) (Equiv.refl _)
    (raise_src G r ⟨b, fun _ _ _ => 0⟩ hr) (raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr)
  let w' : (laneShape (raiseGraph G r) b').Pos := w
  have hcard := LocalData.comp_fiberCard D₁ D₂ w'
  have h2 : Fintype.card {u : (raiseShape G r b).Pos // D₂.π u = w'} = 1 :=
    card_fiber_equiv (Equiv.refl (raiseShape G r b).Pos) w'
  have h1 : ∀ u : {u : (raiseShape G r b).Pos // D₂.π u = w'},
      Fintype.card {v : (laneShape G b).Pos // D₁.π v = u.1} = 1 :=
    fun u => card_fiber_equiv (Equiv.refl (laneShape G b).Pos) u.1
  change Fintype.card {v : (laneShape G b).Pos // (D₁.comp D₂).π v = w'} ≤ 1
  rw [hcard]
  simp [h1, h2]

private theorem raiseSymWidthStep_μ_len_le (m n L : ℕ) (hmn : m ≤ n) {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (hlt : LibTrieOK lib trie)
    (G : LaneBaseGraph) (hG : G.d = 2 ^ m ∧ G.L = L) (b : G.Arc → ℕ)
    (ι : (raiseWidthStep m n L hmn).Idx G hG b)
    (w : (laneShape ((raiseWidthStep m n L hmn).graph G hG b ι)
      ((raiseWidthStep m n L hmn).b' G hG b ι)).Pos)
    (v : {v : (laneShape G b).Pos // ((raiseWidthStep m n L hmn).loc G hG b ι).π v = w}) :
    (((raiseSymWidthStep m n L hmn hlt).symLoc G hG b ι).μ w v).length ≤
      2 * 2 ^ n * (2 * 2 ^ n + 1) := by
  let r := 2 ^ (n - m)
  let hr : 1 ≤ r := Nat.one_le_two_pow
  let b' := raiseWidth G r ⟨b, fun _ _ _ => 0⟩
  let D₁ := (laneShape G b).refineLocal (raiseOld G r) b' (raiseEnc G r b hr)
  let W₁ := raiseSymW₁ G r b hr hlt
  let W₂ := raiseSymW₂ G r b hr hlt
  let w' : (laneShape (raiseGraph G r) b').Pos := w
  let v' : {v : (laneShape G b).Pos // ((D₁.comp _).π v = w')} := v
  have hc := SymWiredLocalData.comp_μ_length_le W₁ W₂ w' v'
  have hd : (raiseGraph G r).d = 2 ^ n := by
    change G.d * 2 ^ (n - m) = 2 ^ n
    rw [hG.1, ← pow_add, Nat.add_sub_of_le hmn]
  let p₁ : (laneShape G b).Pos := D₁.π v'.1
  let p₂ : (raiseGraph G r).Pos := D₁.π v'.1
  have hlen₁ : (W₁.μ (D₁.π v'.1) ⟨v'.1, rfl⟩).length = 2 * 2 ^ n := by
    have hs : Fintype.card {e : (raiseGraph G r).Arc //
        (laneShape G b).src (raiseOld G r e) = p₁} = (raiseGraph G r).d := by
      have heq : ∀ e : (raiseGraph G r).Arc,
          ((laneShape G b).src (raiseOld G r e) = p₁) ↔ ((raiseGraph G r).arcSrc e = p₂) :=
        fun e => by
          have hrs := raise_src G r ⟨b, fun _ _ _ => 0⟩ hr e
          change (raiseGraph G r).arcSrc e = (raiseShape G r b).src e at hrs
          change G.arcSrc (raiseOld G r e) = p₁ ↔ (raiseGraph G r).arcSrc e = p₂
          rw [hrs]
          rfl
      exact (Fintype.card_congr (Equiv.subtypeEquivRight heq)).trans (card_arcSrc_eq p₂)
    have ht : Fintype.card {e : (raiseGraph G r).Arc //
        (laneShape G b).dst (raiseOld G r e) = p₁} = (raiseGraph G r).d := by
      have heq : ∀ e : (raiseGraph G r).Arc,
          ((laneShape G b).dst (raiseOld G r e) = p₁) ↔ ((raiseGraph G r).arcDst e = p₂) :=
        fun e => by
          have hrd := raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr e
          change (raiseGraph G r).arcDst e = (raiseShape G r b).dst e at hrd
          change G.arcDst (raiseOld G r e) = p₁ ↔ (raiseGraph G r).arcDst e = p₂
          rw [hrd]
          rfl
      exact (Fintype.card_congr (Equiv.subtypeEquivRight heq)).trans (card_arcDst_eq p₂)
    calc (W₁.μ (D₁.π v'.1) ⟨v'.1, rfl⟩).length
        = Fintype.card {e : (raiseGraph G r).Arc //
            (laneShape G b).src (raiseOld G r e) = p₁} +
          Fintype.card {e : (raiseGraph G r).Arc //
            (laneShape G b).dst (raiseOld G r e) = p₁} :=
          SymWiredLocalData.refine_μ_length (laneShape G b) (raiseOld G r) b'
            (sum_fiber_raise G r ⟨b, fun _ _ _ => 0⟩ hr) hlt (D₁.π v'.1) ⟨v'.1, rfl⟩
      _ = (raiseGraph G r).d + (raiseGraph G r).d := by rw [hs, ht]
      _ = 2 * 2 ^ n := by rw [hd]; omega
  let q₁ : (raiseShape G r b).Pos := w'
  let q₂ : (raiseGraph G r).Pos := w'
  have hlen₂ : (W₂.μ w' ⟨D₁.π v'.1, v'.2⟩).length = 2 * 2 ^ n := by
    have hs : Fintype.card {e : (raiseShape G r b).Arc //
        (raiseShape G r b).src e = q₁} = (raiseGraph G r).d := by
      have heq : ∀ e : (raiseShape G r b).Arc,
          ((raiseShape G r b).src e = q₁) ↔ ((raiseGraph G r).arcSrc e = q₂) := fun e => by
        rw [raise_src G r ⟨b, fun _ _ _ => 0⟩ hr e]
        rfl
      exact (Fintype.card_congr (Equiv.subtypeEquivRight heq)).trans (card_arcSrc_eq q₂)
    have ht : Fintype.card {e : (raiseShape G r b).Arc //
        (raiseShape G r b).dst e = q₁} = (raiseGraph G r).d := by
      have heq : ∀ e : (raiseShape G r b).Arc,
          ((raiseShape G r b).dst e = q₁) ↔ ((raiseGraph G r).arcDst e = q₂) := fun e => by
        rw [raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr e]
        rfl
      exact (Fintype.card_congr (Equiv.subtypeEquivRight heq)).trans (card_arcDst_eq q₂)
    calc (W₂.μ w' ⟨D₁.π v'.1, v'.2⟩).length
        = Fintype.card {e : (raiseShape G r b).Arc // (raiseShape G r b).src e = q₁} +
          Fintype.card {e : (raiseShape G r b).Arc // (raiseShape G r b).dst e = q₁} :=
          SymWiredLocalData.toLane_μ_length (raiseShape G r b) (raiseGraph G r)
            (Equiv.refl _) (Equiv.refl _) (raise_src G r ⟨b, fun _ _ _ => 0⟩ hr)
            (raise_dst G r ⟨b, fun _ _ _ => 0⟩ hr) hlt w' ⟨D₁.π v'.1, v'.2⟩
      _ = (raiseGraph G r).d + (raiseGraph G r).d := by rw [hs, ht]
      _ = 2 * 2 ^ n := by rw [hd]; omega
  change ((W₁.comp W₂).μ w' v').length ≤ 2 * 2 ^ n * (2 * 2 ^ n + 1)
  rw [hlen₁, hlen₂] at hc
  exact hc

private theorem raiseSymWidthStep_pK_ops_nil (m n L : ℕ) (hmn : m ≤ n) {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (hlt : LibTrieOK lib trie)
    (G : LaneBaseGraph) (hG : G.d = 2 ^ m ∧ G.L = L) (b : G.Arc → ℕ)
    (ι : (raiseWidthStep m n L hmn).Idx G hG b)
    (w : (laneShape ((raiseWidthStep m n L hmn).graph G hG b ι)
      ((raiseWidthStep m n L hmn).b' G hG b ι)).Pos) :
    (((raiseSymWidthStep m n L hmn hlt).symLoc G hG b ι).pK w).ops = [] := by
  let r := 2 ^ (n - m)
  let W₁ := raiseSymW₁ G r b Nat.one_le_two_pow hlt
  let W₂ := raiseSymW₂ G r b Nat.one_le_two_pow hlt
  let w' : (laneShape (raiseGraph G r) (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)).Pos := w
  have hzero : ((W₁.comp W₂).pK w').ops.length ≤ 0 := by
    refine (SymWiredLocalData.comp_pK_ops_length_le W₁ W₂ w').trans (le_of_eq ?_)
    have h1 : ∀ u, (W₁.pK u).ops = [] := fun _ => rfl
    have h2 : (W₂.pK w').ops = [] := rfl
    simp [h1, h2]
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hzero)

private theorem raiseSymWidthStep_hid_zero (m n L : ℕ) (hmn : m ≤ n) {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (hlt : LibTrieOK lib trie)
    (G : LaneBaseGraph) (hG : G.d = 2 ^ m ∧ G.L = L) (b : G.Arc → ℕ)
    (ι : (raiseWidthStep m n L hmn).Idx G hG b)
    (w : (laneShape ((raiseWidthStep m n L hmn).graph G hG b ι)
      ((raiseWidthStep m n L hmn).b' G hG b ι)).Pos) :
    ((raiseSymWidthStep m n L hmn hlt).symLoc G hG b ι).τ w +
      (((raiseSymWidthStep m n L hmn hlt).symLoc G hG b ι).pK w).numHid = 0 := by
  let r := 2 ^ (n - m)
  let W₁ := raiseSymW₁ G r b Nat.one_le_two_pow hlt
  let W₂ := raiseSymW₂ G r b Nat.one_le_two_pow hlt
  let w' : (laneShape (raiseGraph G r) (raiseWidth G r ⟨b, fun _ _ _ => 0⟩)).Pos := w
  have hτ : (W₁.comp W₂).τ w' = 0 := by
    rw [SymWiredLocalData.comp_tau]
    have h1 : ∀ u, W₁.τ u = 0 := fun _ => rfl
    have h2 : W₂.τ w' = 0 := rfl
    simp [h1, h2]
  have hH : ((W₁.comp W₂).pK w').numHid = 0 := by
    rw [SymWiredLocalData.comp_pK_numHid]
    have h1 : ∀ u, (W₁.pK u).numHid = 0 := fun _ => rfl
    have h2 : (W₂.pK w').numHid = 0 := rfl
    simp [h1, h2]
  change (W₁.comp W₂).τ w' + ((W₁.comp W₂).pK w').numHid = 0
  rw [hτ, hH]

theorem raiseSymWidthStep_bound (m n L : ℕ) (hmn : m ≤ n) {lib : List TermCircuit}
    {trie : List PrefixTrieNode} (hlt : LibTrieOK lib trie) :
    StepSymBound (raiseWidthStep m n L hmn) (raiseSymWidthStep m n L hmn hlt)
      1 (2 * 2 ^ n * (2 * 2 ^ n + 1)) 1 0 0 0 0 1 where
  fiber_le G hG b ι w := raiseSymWidthStep_fiber_le m n L hmn G hG b ι w
  μ_len_le G hG b ι w v := raiseSymWidthStep_μ_len_le m n L hmn hlt G hG b ι w v
  κ_len_le G _ b _ w := le_of_eq (SymWiredLocalData.comp_κ_length
    (raiseSymW₁ G (2 ^ (n - m)) b Nat.one_le_two_pow hlt)
    (raiseSymW₂ G (2 ^ (n - m)) b Nat.one_le_two_pow hlt) w)
  pK_ops_le G hG b ι w := by
    rw [raiseSymWidthStep_pK_ops_nil m n L hmn hlt G hG b ι w]
    rfl
  pK_argsLen_le G hG b ι w op hop := by
    rw [raiseSymWidthStep_pK_ops_nil m n L hmn hlt G hG b ι w] at hop
    simp at hop
  hid_le G hG b ι w := by
    rw [raiseSymWidthStep_hid_zero m n L hmn hlt G hG b ι w]
    exact Nat.zero_le _
  maxCount_le G hG b ι w := by
    unfold SymbolicTermProg.maxCount
    rw [raiseSymWidthStep_pK_ops_nil m n L hmn hlt G hG b ι w]
    simp
  width_le G hG b ι := by
    have hle : maxWidth ((raiseWidthStep m n L hmn).b' G hG b ι) ≤ maxWidth b := by
      rw [maxWidth_le_iff]
      intro f
      exact (nearlyEqualSplit_le _ _ _).trans ((maxWidth_le_iff b (maxWidth b)).1 le_rfl _)
    omega

end RaiseSym

end Superlinear.CompressionBridge
