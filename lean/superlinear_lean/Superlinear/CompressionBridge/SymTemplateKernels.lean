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

public import Superlinear.CompressionBridge.SymS1Bounds
public import Superlinear.CompressionBridge.SymS1Canon
public import Superlinear.CompressionBridge.SymS1Level

/-!
# Symbolic Template Kernels for Six-Site and Degree-4 Realizations (`compression.md §§1, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ## Compact symbolic outer realizations -/

/-- Finite `F_2` outer-tuple realization obeying `(16)` whose vertex factors `K ι v` are compact
`SymbolicTermProg`s over a FIXED library `lib`/trie `trie` (independent of `a`), with `O(1)`
AND-type `repeatBlock` ops, `O((maxDem + 1)² log maxDem)` hidden bits and repetition counts, and
an empty trie. -/
structure SymOuterWireRealization (N : WireNetworkSpec) (a : N.I → ℕ) (H' C₀ : ℝ) (Csym : ℕ)
    (lib : List TermCircuit) (trie : List PrefixTrieNode)
    extends OuterWireRealization N a H' C₀ where
  Kprog : (ℕ × (N.E → ℕ)) → N.V → SymbolicTermProg
  Kprog_lib : ∀ ι v, (Kprog ι v).lib = lib
  Kprog_trie : ∀ ι v, (Kprog ι v).trie = trie
  Kprog_wf : ∀ ι ∈ admitted, ∀ v : N.V, (Kprog ι v).WellFormed
  Kprog_numIn : ∀ ι ∈ admitted, ∀ v : N.V, (Kprog ι v).numIn = incNumIn N a ι v
  Kprog_ops_le : ∀ ι ∈ admitted, ∀ v : N.V, (Kprog ι v).ops.length ≤ Csym
  Kprog_ops_shape : ∀ ι ∈ admitted, ∀ v : N.V, ∀ op ∈ (Kprog ι v).ops,
    ∃ c i args, op = SymOp.repeatBlock c false i args
  Kprog_args_le : ∀ ι ∈ admitted, ∀ v : N.V, ∀ op ∈ (Kprog ι v).ops, op.argsLen ≤ Csym
  Kprog_hid_le : ∀ ι ∈ admitted, ∀ v : N.V,
    (Kprog ι v).numHid ≤ Csym * (maxDem N a + 1) ^ 2 * (Nat.clog 2 (maxDem N a + 2) + 2)
  Kprog_count_le : ∀ ι ∈ admitted, ∀ v : N.V,
    (Kprog ι v).maxCount ≤ Csym * (maxDem N a + 1) ^ 2 * (Nat.clog 2 (maxDem N a + 2) + 2)
  lib_wf : ∀ c ∈ lib, c.WellFormed ∧ c.numHid = 0
  lib_length_le : lib.length ≤ Csym
  lib_gates_le : (lib.map fun c => c.gates.length).sum ≤ Csym
  lib_wires_le : ∀ c ∈ lib, c.numIn + c.gates.length ≤ Csym
  trie_nil : trie = []
  Kprog_parity : ∀ ι (hι : ι ∈ admitted) (v : N.V) (de : DemAssign N a)
      (se : SupAssign N (fun e => ι.1 + ι.2 e)),
    (Kprog ι v).parity (packIncAssign N v a ι de se ∘ Fin.cast (Kprog_numIn ι hι v)) =
      K ι v de se

namespace S1Inst

variable {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'} (I : S1Inst T)

lemma fieldsOK_of_levels {D : PathStreams N} {v₀ : N.E → ℕ} {σ₀ : ℕ} {o₀ : N.E → ℕ}
    {rec : ℕ → RecVals N} (hL : LevelsOK T I.gI D I.v v₀ σ₀ o₀ I.depth rec) :
    I.FieldsOK rec := fun t ht => by
  obtain ⟨j, -, hjn, hs, hS, hinc, -⟩ := hL t ht
  have h1 := I.P.hW.1 (ratTemplatePickGE T (recV v₀ I.depth rec (t + 1)), I.gI) j
  have h2 := fun e => I.P.hW.2.1 (ratTemplatePickGE T (recV v₀ I.depth rec (t + 1)), I.gI) j e
  refine ⟨?_, ?_, fun e => ?_, fun e => ?_⟩
  · rw [hjn]; exact lt_of_lt_of_le (Fintype.equivFin _ j).2 (I.P.hbj _)
  · rw [hs]; exact lt_of_le_of_lt h1 I.P.hbs
  · rw [hS e]; exact lt_of_le_of_lt (h2 e) I.P.hbS
  · rw [hinc e]; have := I.P.hib; have := h2 e; omega

lemma levelsOK_congr {D : PathStreams N} {rec rec' : ℕ → RecVals N}
    (h : ∀ t < I.depth, rec t = rec' t) (hL : LevelsOK T I.gI D I.v 0 0 0 I.depth rec) :
    LevelsOK T I.gI D I.v 0 0 0 I.depth rec' := fun t ht => by
  have h' : ∀ t', t + 1 ≤ t' → t' < I.depth → rec t' = rec' t' := fun t' _ h2 => h t' h2
  have := hL t ht
  rwa [recV_congr h', recσ_congr h', recO_congr h', h t ht] at this

lemma finalOK_congr {D : PathStreams N} {rec rec' : ℕ → RecVals N}
    (h : ∀ t < I.depth, rec t = rec' t) (hF : FinalOK D 0 0 I.depth rec) :
    FinalOK D 0 0 I.depth rec' := by
  have h' : ∀ t', 0 ≤ t' → t' < I.depth → rec t' = rec' t' := fun t' _ h2 => h t' h2
  obtain ⟨h1, h2⟩ := hF
  exact ⟨by rw [← recσ_congr h']; exact h1, fun e => by rw [← recO_congr h']; exact h2 e⟩

open Classical in
/-- Parity of the kernel program: `1` iff the selectors agree and `kval = 1`. -/
theorem prog_parity (G : I.Good) (de : DemAssign N I.a)
    (se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)) :
    I.prog.parity (packIncAssign N I.v I.a I.ι de se) =
      if I.Agree se ∧ kval T I.gI (I.D de se) I.v I.depth 0 0 0 = 1 then 1 else 0 := by
  classical
  set x : Fin I.nIn → Bool := packIncAssign N I.v I.a I.ι de se with hx
  have hin : ∀ z : Fin I.numHid → Bool, I.InputIs (wiresOf x z) de se :=
    fun z k hk => wiresOf_getD_in x z k hk
  have hev : ∀ z : Fin I.numHid → Bool,
      I.prog.eval x z = true ↔ FCons.Holds I.s1Cons (wiresOf x z) :=
    fun z => progOfFCons_eval I.s1Cons_tagged x z
  by_cases hΦ : I.Agree se ∧ kval T I.gI (I.D de se) I.v I.depth 0 0 0 = 1
  · obtain ⟨rec, hL, hF⟩ := levels_of_kval_eq_one T I.gI (I.D de se) I.v I.depth 0 0 0 hΦ.2
    refine parity_eq_of_forced I.prog x (I.canonZ x rec) _ fun z => ?_
    rw [hev z]
    constructor
    · intro h
      obtain ⟨hR, hL', -, -⟩ := I.forward G (hin z) h
      refine ⟨?_, hΦ⟩
      rw [I.hid_eq_canonZ x z hR.cnt hR.sel hR.pay hR.pad hR.zero]
      exact I.canonZ_congr x (levels_unique T I.gI hL' hL)
    · rintro ⟨rfl, -⟩
      have hFk := I.fieldsOK_of_levels hL
      have hrec : ∀ t < I.depth, rec t = I.recOf (wiresOf x (I.canonZ x rec)) t :=
        fun t ht => (I.recOf_canon x rec hFk t ht).symm
      exact I.backward G (hin _)
        ⟨I.canon_cnt x rec, I.canon_sel x rec hFk, I.canon_pay x rec hFk, I.canon_pad x rec,
          I.canon_zero x rec⟩
        (I.levelsOK_congr hrec hL) (I.finalOK_congr hrec hF) hΦ.1
  · refine parity_eq_of_forced I.prog x (fun _ => false) _ fun z => ?_
    rw [hev z]
    constructor
    · intro h
      obtain ⟨-, hL, hF, hA⟩ := I.forward G (hin z) h
      exact absurd ⟨hA, kval_eq_one_of_levels T I.gI _ I.v _ _ _ _ _ hL hF⟩ hΦ
    · rintro ⟨-, h⟩
      exact absurd h hΦ

/-- The kernel program computes the `S1` kernel `K` of `ratTemplateTree T gI depth 0`. -/
theorem prog_parity_eq_K (G : I.Good) {Hh C₀ : ℝ}
    (hbd : ∀ L : TreeLeaf (ratTemplateTree T I.gI I.depth 0),
      Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
        Hh * (∑ i : N.I, (I.a i : ℝ) ^ 2 / N.p i) + C₀)
    (de : DemAssign N I.a) (se : SupAssign N (fun e => I.ι.1 + I.ι.2 e)) :
    I.prog.parity (packIncAssign N I.v I.a I.ι de se) =
      (adaptiveTree_to_outerRealization (ratTemplateTree T I.gI I.depth 0) G.hle hbd).K
        I.ι I.v de se := by
  rw [I.prog_parity G de se, ratTemplate_K_eq_kval T I.gI I.a I.depth G.hle hbd I.ι I.v de se]
  have hz : ∀ y : ZMod 2, y ≠ 1 → y = 0 := by decide
  by_cases hA : I.Agree se
  · have hA' := hA
    simp only [Agree] at hA'
    rw [if_pos hA']
    by_cases hk : kval T I.gI (I.D de se) I.v I.depth 0 0 0 = 1
    · rw [if_pos ⟨hA, hk⟩]
      exact hk.symm
    · rw [if_neg (fun h => hk h.2)]
      exact (hz _ hk).symm
  · have hA' := hA
    simp only [Agree] at hA'
    rw [if_neg hA', if_neg (fun h => hA h.1)]

end S1Inst

end Superlinear.CompressionBridge
