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

public import Superlinear.CompressionBridge.LaneSymRest
public import Superlinear.CompressionBridge.LaneSymPack
public import Superlinear.CompressionBridge.SymS1Realize
public import Superlinear.CompressionBridge.LaneWidthBounds

/-!
# Compact Symbolic Terminal Programs for `t`-Block Lane Compression (`compression.md §§3–8`)

Connects `LaneBlockParams` / `B.wchain` (`LaneLocalChain`) with `SymOuterWireRealization`
(`SymS1Realize`), `packSymWidthStep` (`LaneSymPack`), and `raiseRestSymWidthStep` (`LaneSymRest`):

* `combLib` & `LibTrieOK_combLib`: fixed shared library `initLib ++ compileLib basicLib ++ lib₆ ++
  libD` and unchanged trie `initTrie`, with explicit bounds on length, total gates, and max wires.
* `LaneSymBlockParams` & `exists_laneSymBlockParams`: extends `LaneBlockParams` with symbolic
  six-site and degree-4 realizations whose underlying `OuterWireRealization`s match `R_fn` and `Rz`.
* `LaneSymBlockParams.sym_block_compression`: compiles any initial `SymFactors` at `(G₀, binit)`
  across `t` compression blocks (`t * (B.s₀ + 1)` steps), yielding at every terminal `(h, w)` a
  well-formed AND-only `SymbolicTermProg` realizing `((h.local _).apply (laneToFG Finit)) w` with
  `ops.length ≤ C_sym_ops^t * (initOps + 1)`, `argsLen ≤ max initArgs A_sym`,
  `numHid ≤ C_sym_hid^t * (initHid + (W₀ + 1)^2 * (t * B_blk + clog 2 (W₀ + 2) + 2))`,
  `maxCount ≤ max initCount (C_sym_mc * W_blk^(2t) * (W₀ + 1)^2 * ...)`, unified `C₂_sym`
  bounds matching `DiagScheduleBounds`, `(h.terminal _).1.d = 64`, `.L = Lfin`,
  `.numPos * B.κblk^t = G₀.numPos`, `(18)` (`closedValue_eq_sum_local`, `eqProd_eq_sum`), and `(19)`
  (`wtotalWidth_le`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### List, trie, and `StepSymBound.shiftLib` helpers -/

section Helpers

private lemma list_getElem?_left {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂)[i]? = some l₁[i] := by
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private lemma list_getElem?_right {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₂.length) :
    (l₁ ++ l₂)[l₁.length + i]? = some l₂[i] := by
  rw [List.getElem?_append_right (Nat.le_add_right l₁.length i),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]

private lemma prefixTrieNode_shiftLib_zero (n : PrefixTrieNode) :
    n.shiftLib 0 0 = n := by
  cases n <;> simp [PrefixTrieNode.shiftLib]

private lemma le_foldl_max_wires_chain (cs : List TermCircuit) (acc : ℕ) :
    acc ≤ cs.foldl (fun a c => max a (c.numIn + c.gates.length)) acc ∧
      ∀ c ∈ cs, c.numIn + c.gates.length ≤
        cs.foldl (fun a c => max a (c.numIn + c.gates.length)) acc := by
  induction cs generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons x xs ih =>
    have hstep := ih (max acc (x.numIn + x.gates.length))
    refine ⟨le_trans (le_max_left _ _) hstep.1, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact le_trans (le_max_right _ _) hstep.1
    · exact hstep.2 c hxs

/-- Lift `StepSymBound` along `SymWidthStep.shiftLib`. -/
theorem StepSymBound.shiftLib {P Q : LaneBaseGraph → Prop} {τ : WidthStep P Q}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} {S : SymWidthStep τ lib trie}
    {Fτ Lμ Kκ Kops A Hc Mc Wstep : ℕ}
    (hB : StepSymBound τ S Fτ Lμ Kκ Kops A Hc Mc Wstep)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOff trieOff : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < lib.length), lib'[libOff + i]? = some lib[i])
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff)) :
    StepSymBound τ (S.shiftLib lib' trie' libOff trieOff hlt' hLib hTrie)
      Fτ Lμ Kκ Kops A Hc Mc Wstep where
  fiber_le := hB.fiber_le
  μ_len_le := hB.μ_len_le
  κ_len_le := hB.κ_len_le
  pK_ops_le G hG b ι w := by
    change (((S.symLoc G hG b ι).pK w).shiftLib lib' trie' libOff trieOff).ops.length ≤ Kops
    rw [SymbolicTermProg.shiftLib_ops_length]
    exact hB.pK_ops_le G hG b ι w
  pK_argsLen_le G hG b ι w op hop := by
    change op ∈ (((S.symLoc G hG b ι).pK w).shiftLib lib' trie' libOff trieOff).ops at hop
    simp only [SymbolicTermProg.shiftLib, List.mem_map] at hop
    obtain ⟨op₀, hop₀, rfl⟩ := hop
    rw [SymOp.shiftLib_argsLen]
    exact hB.pK_argsLen_le G hG b ι w op₀ hop₀
  hid_le := hB.hid_le
  maxCount_le G hG b ι w := by
    change (((S.symLoc G hG b ι).pK w).shiftLib lib' trie' libOff trieOff).maxCount ≤ _
    rw [SymbolicTermProg.shiftLib_maxCount]
    exact hB.maxCount_le G hG b ι w
  width_le := hB.width_le

end Helpers

/-! ### Combined library and trie -/

section CombLib

/-- Number of compiled circuits in the fixed `basicLib`. -/
def basicLibLen : ℕ := (compileLib basicLib).length

/-- Total gate count in the fixed `basicLib`. -/
def basicLibGates : ℕ := ((compileLib basicLib).map (fun c => c.gates.length)).sum

/-- Maximum wire count (`numIn + gates.length`) in the fixed `basicLib`. -/
def basicLibMaxWires : ℕ :=
  (compileLib basicLib).foldl (fun acc c => max acc (c.numIn + c.gates.length)) 0

lemma basicLibMaxWires_spec :
    ∀ c ∈ compileLib basicLib, c.numIn + c.gates.length ≤ basicLibMaxWires :=
  (le_foldl_max_wires_chain (compileLib basicLib) 0).2

/-- Combined library concatenating initial, basic tie, six-site, and degree-4 libraries. -/
def combLib (initLib lib₆ libD : List TermCircuit) : List TermCircuit :=
  initLib ++ compileLib basicLib ++ lib₆ ++ libD

lemma combLib_eq (initLib lib₆ libD : List TermCircuit) :
    combLib initLib lib₆ libD = initLib ++ (compileLib basicLib ++ (lib₆ ++ libD)) := by
  simp [combLib, List.append_assoc]

lemma combLib_libTrieOK {initLib lib₆ libD : List TermCircuit} {initTrie : List PrefixTrieNode}
    (hlt0 : LibTrieOK initLib initTrie)
    (h₆ : ∀ c ∈ lib₆, c.WellFormed ∧ c.numHid = 0)
    (hD : ∀ c ∈ libD, c.WellFormed ∧ c.numHid = 0) :
    LibTrieOK (combLib initLib lib₆ libD) initTrie := by
  refine ⟨fun c hc => ?_, fun node hn => ?_⟩
  · simp only [combLib, List.mem_append] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · exact hlt0.1 c hc
    · exact libTrieOK_basicLib.1 c hc
    · exact h₆ c hc
    · exact hD c hc
  · have hnd := hlt0.2 node hn
    cases node with
    | leaf cktIdx =>
      have hlen : initLib.length ≤ (combLib initLib lib₆ libD).length := by
        simp [combLib]
      exact lt_of_lt_of_le hnd hlen
    | branch zIdx oIdx => exact hnd

lemma combLib_get_init (initLib lib₆ libD : List TermCircuit) {i : ℕ} (hi : i < initLib.length) :
    (combLib initLib lib₆ libD)[0 + i]? = some initLib[i] := by
  rw [Nat.zero_add, combLib_eq]
  exact list_getElem?_left initLib _ hi

lemma initTrie_get_self (initTrie : List PrefixTrieNode) {i : ℕ} (hi : i < initTrie.length) :
    initTrie[0 + i]? = some (initTrie[i].shiftLib 0 0) := by
  rw [Nat.zero_add, prefixTrieNode_shiftLib_zero, List.getElem?_eq_getElem hi]

lemma combLib_get_basic (initLib lib₆ libD : List TermCircuit) {i : ℕ}
    (hi : i < (compileLib basicLib).length) :
    (combLib initLib lib₆ libD)[initLib.length + i]? = some (compileLib basicLib)[i] := by
  have hi' : i < (compileLib basicLib ++ (lib₆ ++ libD)).length := by
    simp only [List.length_append]
    omega
  rw [combLib_eq, list_getElem?_right initLib _ hi']
  exact congrArg some (List.getElem_append_left hi)

lemma combLib_get_six (initLib lib₆ libD : List TermCircuit) {i : ℕ} (hi : i < lib₆.length) :
    (combLib initLib lib₆ libD)[initLib.length + (compileLib basicLib).length + i]? =
      some lib₆[i] := by
  have h1 : (initLib ++ compileLib basicLib).length + i =
      initLib.length + (compileLib basicLib).length + i := by
    simp [List.length_append]
  rw [← h1]
  have hassoc : combLib initLib lib₆ libD = (initLib ++ compileLib basicLib) ++ (lib₆ ++ libD) := by
    simp [combLib, List.append_assoc]
  have hi' : i < (lib₆ ++ libD).length := by
    simp only [List.length_append]
    omega
  rw [hassoc, list_getElem?_right (initLib ++ compileLib basicLib) _ hi']
  exact congrArg some (List.getElem_append_left hi)

lemma combLib_get_deg4 (initLib lib₆ libD : List TermCircuit) {i : ℕ} (hi : i < libD.length) :
    (combLib initLib lib₆ libD)[initLib.length + (compileLib basicLib).length +
      lib₆.length + i]? = some libD[i] := by
  have h1 : (initLib ++ compileLib basicLib ++ lib₆).length + i =
      initLib.length + (compileLib basicLib).length + lib₆.length + i := by
    simp [List.length_append, add_assoc]
  rw [← h1]
  exact list_getElem?_right _ _ hi

lemma combLib_length_le (initLib lib₆ libD : List TermCircuit) {Csym₆ CsymD : ℕ}
    (h₆ : lib₆.length ≤ Csym₆) (hD : libD.length ≤ CsymD) :
    (combLib initLib lib₆ libD).length ≤
      initLib.length + (basicLibLen + Csym₆ + CsymD) := by
  simp only [combLib, List.length_append, basicLibLen]
  omega

lemma combLib_gates_le (initLib lib₆ libD : List TermCircuit) {Csym₆ CsymD : ℕ}
    (h₆ : (lib₆.map fun c => c.gates.length).sum ≤ Csym₆)
    (hD : (libD.map fun c => c.gates.length).sum ≤ CsymD) :
    ((combLib initLib lib₆ libD).map fun c => c.gates.length).sum ≤
      (initLib.map fun c => c.gates.length).sum + (basicLibGates + Csym₆ + CsymD) := by
  simp only [combLib, List.map_append, List.sum_append, basicLibGates]
  omega

lemma combLib_wires_le (initLib lib₆ libD : List TermCircuit) {initW Csym₆ CsymD : ℕ}
    (hinit : ∀ c ∈ initLib, c.numIn + c.gates.length ≤ initW)
    (h₆ : ∀ c ∈ lib₆, c.numIn + c.gates.length ≤ Csym₆)
    (hD : ∀ c ∈ libD, c.numIn + c.gates.length ≤ CsymD) :
    ∀ c ∈ combLib initLib lib₆ libD,
      c.numIn + c.gates.length ≤ max initW (max basicLibMaxWires (max Csym₆ CsymD)) := by
  intro c hc
  simp only [combLib, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact (hinit c hc).trans (le_max_left _ _)
  · exact (basicLibMaxWires_spec c hc).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (h₆ c hc).trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact (hD c hc).trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))

end CombLib

/-! ### `LaneSymBlockParams` and existence under geometric assumptions -/

/-- `LaneBlockParams` enriched with compact symbolic realizations of `six_site_net` and
`deg4_matrix_net` whose underlying `OuterWireRealization`s match `R_fn` and `Rz`. -/
structure LaneSymBlockParams extends LaneBlockParams where
  Csym₆ : ℕ
  lib₆ : List TermCircuit
  trie₆ : List PrefixTrieNode
  Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym₆ lib₆ trie₆
  hR_eq : R_fn = fun a => (Rs a).toOuterWireRealization
  CsymD : ℕ
  libD : List TermCircuit
  trieD : List PrefixTrieNode
  Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
    SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀' CsymD libD trieD
  hRz_eq : Rz = fun a => (Rzs a).toOuterWireRealization

/-- `compression.md §§2, 7–8`: symbolic lane block parameters exist under the six-site `(16)`
and degree-4 `(17)` geometry assumptions and comparison-family hypothesis. -/
theorem exists_laneSymBlockParams (hsix : WireGeometryAssumptions six_site_net)
    (hcf : ComparisonFamily)
    (hdeg4 : ∀ (D : ℕ) (Dg : Deg4Graph D) (hD : 0 < D),
      WireGeometryAssumptions (deg4_matrix_net Dg hD)) :
    Nonempty LaneSymBlockParams := by
  obtain ⟨C₀, hC₀, Csym₆, lib₆, trie₆, hRs⟩ := six_site_sym_realization_eq16 hsix
  obtain ⟨Γ, hΓ, hfam⟩ := hcf
  obtain ⟨s₀, hs₀, hρ⟩ := exists_s₀ Γ hΓ.le
  obtain ⟨kD, hkD, Dg, hcomp⟩ := hfam (2 ^ degExp s₀)
  obtain ⟨C₀', hC₀', CsymD, libD, trieD, hRzs⟩ :=
    deg4_matrix_sym_realization_eq17 Dg (two_pow_pos_nat kD) hΓ hcomp (hdeg4 _ Dg _)
  let Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym₆ lib₆ trie₆ :=
    fun a => Classical.choice (hRs a)
  let Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a
        (Γ * ((2 ^ kD : ℕ) : ℝ) / 2) C₀' CsymD libD trieD :=
    fun a => Classical.choice (hRzs a)
  refine ⟨⟨⟨s₀, kD, C₀, fun a => (Rs a).toOuterWireRealization, Dg,
      Γ * ((2 ^ kD : ℕ) : ℝ) / 2, C₀', fun a => (Rzs a).toOuterWireRealization,
      hs₀, (Nat.pow_le_pow_iff_right (by norm_num)).mp hkD, by positivity, hC₀, hC₀', by
        rw [rest_rho_of_gamma]
        exact hρ⟩,
    Csym₆, lib₆, trie₆, Rs, rfl, CsymD, libD, trieD, Rzs, rfl⟩⟩

namespace LaneSymBlockParams

variable (B : LaneSymBlockParams)

lemma hlt₆ : LibTrieOK B.lib₆ B.trie₆ :=
  let r0 := B.Rs (fun _ => 0)
  ⟨r0.lib_wf, fun node hn => by rw [r0.trie_nil] at hn; simp at hn⟩

lemma hltD : LibTrieOK B.libD B.trieD :=
  let r0 := B.Rzs (fun _ => 0)
  ⟨r0.lib_wf, fun node hn => by rw [r0.trie_nil] at hn; simp at hn⟩

lemma lib₆_wf : ∀ c ∈ B.lib₆, c.WellFormed ∧ c.numHid = 0 :=
  (B.Rs (fun _ => 0)).lib_wf

lemma libD_wf : ∀ c ∈ B.libD, c.WellFormed ∧ c.numHid = 0 :=
  (B.Rzs (fun _ => 0)).lib_wf

lemma trie₆_nil : B.trie₆ = [] :=
  (B.Rs (fun _ => 0)).trie_nil

lemma trieD_nil : B.trieD = [] :=
  (B.Rzs (fun _ => 0)).trie_nil

lemma lib₆_len_le : B.lib₆.length ≤ B.Csym₆ :=
  (B.Rs (fun _ => 0)).lib_length_le

lemma libD_len_le : B.libD.length ≤ B.CsymD :=
  (B.Rzs (fun _ => 0)).lib_length_le

lemma lib₆_gates_le : (B.lib₆.map fun c => c.gates.length).sum ≤ B.Csym₆ :=
  (B.Rs (fun _ => 0)).lib_gates_le

lemma libD_gates_le : (B.libD.map fun c => c.gates.length).sum ≤ B.CsymD :=
  (B.Rzs (fun _ => 0)).lib_gates_le

lemma lib₆_wires_le : ∀ c ∈ B.lib₆, c.numIn + c.gates.length ≤ B.Csym₆ :=
  (B.Rs (fun _ => 0)).lib_wires_le

lemma libD_wires_le : ∀ c ∈ B.libD, c.numIn + c.gates.length ≤ B.CsymD :=
  (B.Rzs (fun _ => 0)).lib_wires_le

/-- Combined library extending `initLib` with fixed tie, six-site, and degree-4 libraries. -/
def combLibOf (initLib : List TermCircuit) : List TermCircuit :=
  combLib initLib B.lib₆ B.libD

lemma combLibOf_libTrieOK {initLib : List TermCircuit} {initTrie : List PrefixTrieNode}
    (hlt0 : LibTrieOK initLib initTrie) :
    LibTrieOK (B.combLibOf initLib) initTrie :=
  combLib_libTrieOK hlt0 B.lib₆_wf B.libD_wf

/-! ### Uniform per-step and per-block symbolic size constants -/

/-- Uniform per-step fiber bound (`≥ 1`). -/
noncomputable def stepF : ℕ := max ((Finset.range B.s₀).sup fun j => packFτ (degExp j)) 1

/-- Uniform per-step `μ`-slice length bound (`≥ 1`). -/
noncomputable def stepL : ℕ :=
  max ((Finset.range B.s₀).sup fun j => packLμ (degExp j)) (max (raiseRestLμ B.kD) 1)

/-- Uniform per-step operation-count bound. -/
noncomputable def stepO : ℕ :=
  max ((Finset.range B.s₀).sup fun j => packKops (degExp j) B.Csym₆)
    (raiseRestKops B.kD B.CsymD)

/-- Uniform per-step op arity bound. -/
def stepA : ℕ := max 2 (max B.Csym₆ B.CsymD)

/-- Uniform per-step hidden-bit quadratic coefficient. -/
noncomputable def stepH : ℕ :=
  max ((Finset.range B.s₀).sup fun j => packHc (degExp j) B.Csym₆ B.C₀)
    (raiseRestHc B.kD B.H' B.C₀' B.CsymD)

/-- Uniform per-step repetition-count quadratic coefficient. -/
noncomputable def stepM : ℕ :=
  max ((Finset.range B.s₀).sup fun j => packMc (degExp j) B.Csym₆) (raiseRestMc B.CsymD)

/-- Uniform per-step width growth factor (`≥ 1`). -/
noncomputable def stepW : ℕ :=
  max (packWidthConst B.C₀ + 1) (max (restWidthConst B.kD B.H' B.C₀' + 1) 1)

/-- Per-block operation-count multiplier. -/
noncomputable def symOpsMultBlock (initArgs : ℕ) : ℕ :=
  (symOpsMult B.stepF B.stepL 1 B.stepO (max initArgs B.stepA)) ^ (B.s₀ + 1)

/-- Per-block hidden-bit multiplier. -/
noncomputable def symHidMultBlock : ℕ :=
  (symHidMult B.stepF B.stepH B.stepW) ^ (B.s₀ + 1)

/-- Per-block logarithmic hidden-bit step additive constant. -/
noncomputable def symHidLogStep : ℕ :=
  (B.s₀ + 1) * (Nat.clog 2 B.stepW + 2)

/-- Per-block width growth factor. -/
noncomputable def symWidthStepBlock : ℕ :=
  B.stepW ^ (B.s₀ + 1)

/-- Unified base constant `C₂_sym` controlling ops (`C₂_sym^t`) and squared hid/count
(`C₂_sym^(2t)`). -/
noncomputable def symC2 (initArgs : ℕ) : ℕ :=
  max (B.symOpsMultBlock initArgs) (max B.symHidMultBlock (max B.stepM B.symWidthStepBlock))

/-- Constant number of library circuits added to `initLib`. -/
def libLenAdded : ℕ := basicLibLen + B.Csym₆ + B.CsymD

/-- Constant number of library gates added to `initLib`. -/
def libGatesAdded : ℕ := basicLibGates + B.Csym₆ + B.CsymD

/-- Constant wire bound for added library circuits. -/
def libWiresConst : ℕ := max basicLibMaxWires (max B.Csym₆ B.CsymD)

/-! ### Symbolic realization of `B.wchain` -/

/-- Symbolic realization of step `k < t * (B.s₀ + 1)` of `wTau`. -/
noncomputable def wSymTau {initLib : List TermCircuit} {initTrie : List PrefixTrieNode}
    (hlt0 : LibTrieOK initLib initTrie) (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) :
    SymWidthStep (wTau B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.toLaneBlockParams.RzO B.hkD k h)
      (B.combLibOf initLib) initTrie :=
  let lib' := B.combLibOf initLib
  let hlt' := B.combLibOf_libTrieOK hlt0
  let libOffB := initLib.length
  let libOff₆ := initLib.length + (compileLib basicLib).length
  let libOffD := initLib.length + (compileLib basicLib).length + B.lib₆.length
  if hk : k % (B.s₀ + 1) < B.s₀ then
    let L'' := Lfin + laneRem (chainCons B.s₀ B.kD) (t * (B.s₀ + 1)) (k + 1)
    let m := degExp (k % (B.s₀ + 1))
    let S₁ := (packSymWidthStep m L'' B.Rs B.hlt₆).shiftLib lib' initTrie libOff₆ 0 hlt'
      (fun _ hi => combLib_get_six initLib B.lib₆ B.libD hi)
      (fun _ hi => by rw [B.trie₆_nil] at hi; simp at hi)
    let S₂ := S₁.weaken
      (fun G hG => ⟨hG.1, by
        have hc : chainCons B.s₀ B.kD k = lanePackBits (degExp (k % (B.s₀ + 1))) := if_pos hk
        rw [hG.2, laneRem_succ _ h, hc]
        dsimp only [m, L'']
        omega⟩)
      (fun G hG => ⟨by
        rw [hG.1, lanePackDPrime_eq_pow, ← degExp_succ, mod_succ_of_lt (by omega)], hG.2⟩)
    S₂.ofEq (by
      unfold wTau
      rw [dif_pos hk]
      exact congrArg (fun rf => WidthStep.weaken (packWidthStep m L'' rf) _ _) B.hR_eq.symm)
  else
    let L'' := Lfin + laneRem (chainCons B.s₀ B.kD) (t * (B.s₀ + 1)) (k + 1)
    let S₁ := raiseRestSymWidthStep B.s₀ B.kD B.Dg B.hH' B.Rzs B.hltD B.hkD L''
      lib' initTrie libOffB libOffD 0 hlt'
      (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
      (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi)
      (fun _ hi => by rw [B.trieD_nil] at hi; simp at hi)
    let S₂ := S₁.weaken
      (fun G hG => by
        have hm : k % (B.s₀ + 1) = B.s₀ := by
          have := Nat.mod_lt k (show 0 < B.s₀ + 1 by omega)
          omega
        have hc : chainCons B.s₀ B.kD k = B.kD := if_neg hk
        refine ⟨by rw [hG.1, hm], ?_⟩
        rw [hG.2, laneRem_succ _ h, hc]
        dsimp only [L'']
        omega)
      (fun G hG => by
        have hm : k % (B.s₀ + 1) + 1 = B.s₀ + 1 := by
          have := Nat.mod_lt k (show 0 < B.s₀ + 1 by omega)
          omega
        refine ⟨?_, hG.2⟩
        rw [hG.1, mod_succ_of_eq hm, degExp_zero]
        norm_num)
    S₂.ofEq (by
      have hRzO : B.toLaneBlockParams.RzO = fun a => (B.Rzs a).toOuterWireRealization := B.hRz_eq
      unfold wTau
      rw [dif_neg hk]
      exact congrArg (fun rz => WidthStep.weaken
        (raiseRestWidthStep B.s₀ B.kD B.Dg B.hH' rz B.hkD L'') _ _) hRzO.symm)

lemma wSymTau_bound {initLib : List TermCircuit} {initTrie : List PrefixTrieNode}
    (hlt0 : LibTrieOK initLib initTrie) (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) :
    StepSymBound (wTau B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.toLaneBlockParams.RzO B.hkD k h)
      (B.wSymTau hlt0 t Lfin k h)
      B.stepF B.stepL 1 B.stepO B.stepA B.stepH B.stepM B.stepW := by
  unfold wSymTau
  dsimp only
  split_ifs with hk
  · refine StepSymBound.ofEq _ (StepSymBound.weaken ?_ _ _)
    have hs := StepSymBound.shiftLib
      (packSymWidthStep_bound (degExp (k % (B.s₀ + 1)))
        (Lfin + laneRem (chainCons B.s₀ B.kD) (t * (B.s₀ + 1)) (k + 1)) B.hC₀ B.Rs B.hlt₆)
      (B.combLibOf initLib) initTrie (initLib.length + (compileLib basicLib).length) 0
      (B.combLibOf_libTrieOK hlt0)
      (fun _ hi => combLib_get_six initLib B.lib₆ B.libD hi)
      (fun _ hi => by rw [B.trie₆_nil] at hi; simp at hi)
    have hmem : k % (B.s₀ + 1) ∈ Finset.range B.s₀ := Finset.mem_range.2 hk
    refine hs.mono ?_ ?_ le_rfl ?_ ?_ ?_ ?_ ?_
    · exact le_trans (Finset.le_sup (f := fun j => packFτ (degExp j)) hmem) (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := fun j => packLμ (degExp j)) hmem) (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := fun j => packKops (degExp j) B.Csym₆) hmem)
        (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (Finset.le_sup (f := fun j => packHc (degExp j) B.Csym₆ B.C₀) hmem)
        (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := fun j => packMc (degExp j) B.Csym₆) hmem)
        (le_max_left _ _)
    · exact le_max_left _ _
  · refine StepSymBound.ofEq _ (StepSymBound.weaken ?_ _ _)
    have hs := raiseRestSymWidthStep_bound B.s₀ B.kD B.Dg B.hH' B.hC₀' B.Rzs B.hltD B.hkD
      (Lfin + laneRem (chainCons B.s₀ B.kD) (t * (B.s₀ + 1)) (k + 1))
      (B.combLibOf initLib) initTrie initLib.length
      (initLib.length + (compileLib basicLib).length + B.lib₆.length) 0
      (B.combLibOf_libTrieOK hlt0)
      (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
      (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi)
      (fun _ hi => by rw [B.trieD_nil] at hi; simp at hi)
    refine hs.mono (le_max_right _ _) ?_ le_rfl (le_max_right _ _) ?_ (le_max_right _ _)
      (le_max_right _ _) ?_
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Full symbolic realization of `B.toLaneBlockParams.wchain t Lfin` over
`(B.combLibOf initLib, initTrie)`. -/
noncomputable def wSymChain {initLib : List TermCircuit} {initTrie : List PrefixTrieNode}
    (hlt0 : LibTrieOK initLib initTrie) (t Lfin k : ℕ) :
    SymWidthStep (B.toLaneBlockParams.wchain t Lfin k) (B.combLibOf initLib) initTrie :=
  truncSymWidth (B.wSymTau hlt0 t Lfin) (B.combLibOf_libTrieOK hlt0) k

theorem wSymChain_bound {initLib : List TermCircuit} {initTrie : List PrefixTrieNode}
    (hlt0 : LibTrieOK initLib initTrie) (t Lfin k : ℕ) :
    StepSymBound (B.toLaneBlockParams.wchain t Lfin k) (B.wSymChain hlt0 t Lfin k)
      B.stepF B.stepL 1 B.stepO B.stepA B.stepH B.stepM B.stepW := by
  have hmaxF : max B.stepF 1 = B.stepF := max_eq_left (le_max_right _ _)
  have hmaxL : max B.stepL 1 = B.stepL :=
    max_eq_left (le_trans (le_max_right _ _) (le_max_right _ _))
  have hmaxW : max B.stepW 1 = B.stepW :=
    max_eq_left (le_trans (le_max_right _ _) (le_max_right _ _))
  have hb : ∀ k h, StepSymBound
      (wTau B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH' B.toLaneBlockParams.RzO B.hkD k h)
      (B.wSymTau hlt0 t Lfin k h)
      (max B.stepF 1) (max B.stepL 1) 1 B.stepO B.stepA B.stepH B.stepM (max B.stepW 1) := by
    intro k h
    rw [hmaxF, hmaxL, hmaxW]
    exact B.wSymTau_bound hlt0 t Lfin k h
  have htb := truncSymWidth_bound hb (B.combLibOf_libTrieOK hlt0) k
  rw [hmaxF, hmaxL, hmaxW] at htb
  exact htb

/-! ### Terminal graph invariants (`d = 64`, `L = Lfin`, `numPos * κblk^t = P₀`) -/

private lemma whistory_terminal_shape {Shp : ℕ → LaneBaseGraph → Prop}
    (τ : (k : ℕ) → WidthStep (Shp k) (Shp (k + 1))) :
    ∀ {n k : ℕ} {G : LaneBaseGraph} {hG : Shp k G} {b : G.Arc → ℕ}
      (h : WHistory τ n k G hG b), Shp (k + n) (h.terminal τ).1
  | 0, _, _, hG, _, _ => hG
  | n + 1, k, _, _, _, h => by
    have ih := whistory_terminal_shape τ h.2
    rwa [show k + 1 + n = k + (n + 1) by omega] at ih

/-- Every terminal base graph after `t` blocks has degree `64` and `Lfin` remaining lane bits. -/
theorem terminal_graph_spec (t Lfin : ℕ) (G : LaneBaseGraph)
    (hG : G.d = 64 ∧ G.L = Lfin + t * B.toLaneBlockParams.b₀) (b : G.Arc → ℕ)
    (h : WHistory (B.toLaneBlockParams.wchain t Lfin) (t * (B.s₀ + 1)) 0 G
      (B.toLaneBlockParams.shape0 t Lfin G hG) b) :
    (h.terminal (B.toLaneBlockParams.wchain t Lfin)).1.d = 64 ∧
      (h.terminal (B.toLaneBlockParams.wchain t Lfin)).1.L = Lfin := by
  have hs := whistory_terminal_shape (B.toLaneBlockParams.wchain t Lfin) h
  rw [Nat.zero_add] at hs
  dsimp only [truncShape, chainShp] at hs
  rw [min_self] at hs
  have hd : (h.terminal (B.toLaneBlockParams.wchain t Lfin)).1.d = 64 := by
    refine hs.1.trans ?_
    rw [Nat.mul_mod_left, degExp_zero]
    norm_num
  have hL : (h.terminal (B.toLaneBlockParams.wchain t Lfin)).1.L = Lfin := by
    refine hs.2.trans ?_
    rw [laneRem_self, add_zero]
  exact ⟨hd, hL⟩

/-- Every terminal base graph satisfies `P_t · κblk^t = P₀`. -/
theorem terminal_numPos_eq (t Lfin : ℕ) (G : LaneBaseGraph)
    (hG : G.d = 64 ∧ G.L = Lfin + t * B.toLaneBlockParams.b₀) (b : G.Arc → ℕ)
    (h : WHistory (B.toLaneBlockParams.wchain t Lfin) (t * (B.s₀ + 1)) 0 G
      (B.toLaneBlockParams.shape0 t Lfin G hG) b) :
    (h.terminal (B.toLaneBlockParams.wchain t Lfin)).1.numPos * B.toLaneBlockParams.κblk ^ t =
      G.numPos := by
  let F0 : LaneFactors G b := fun _ _ _ => 0
  have hK : ∀ i ≤ t,
      chainKappa (fun k => (B.toLaneBlockParams.wchain t Lfin k).toShapedStep) 0
        (i * (B.s₀ + 1)) = B.toLaneBlockParams.κblk ^ i := by
    intro i
    induction i with
    | zero => intro _; simp [chainKappa]
    | succ i ih =>
      intro hi
      have hb := (wChain_block_consts B.s₀ B.kD t Lfin B.R_fn B.Dg B.hH'
        B.toLaneBlockParams.RzO B.hkD i (by omega)).2.2
      change chainKappa (fun k => (B.toLaneBlockParams.wchain t Lfin k).toShapedStep)
        (i * (B.s₀ + 1)) (B.s₀ + 1) = B.toLaneBlockParams.κblk at hb
      rw [add_mul, one_mul, chainKappa_add, ih (by omega), Nat.zero_add, hb, pow_succ]
  have hcs := chainState_numPos (fun k => (B.toLaneBlockParams.wchain t Lfin k).toShapedStep)
    (t * (B.s₀ + 1)) (t * (B.s₀ + 1)) 0 G ⟨B.toLaneBlockParams.shape0 t Lfin G hG⟩
    ⟨b, F0⟩ (h.toChain _ F0) (le_refl _)
  rw [hK t (le_refl _), (WHistory.chainState_toChain _ F0 h).1] at hcs
  exact hcs

/-! ### Master symbolic block-compression theorem (`compression.md §§3–8`) -/

/-- Master theorem: starting from any `SymFactors` at `(G, b)` over `(initLib, initTrie)` with
initial bounds `(initOps, initArgs, initHid, initCount, initW)`, every terminal `(h, w)` after `t`
compression blocks has a well-formed AND-only `SymbolicTermProg` realizing `((h.local _).apply
(laneToFG F)) w` over `(B.combLibOf initLib, initTrie)` with exponentially-tracked `ops.length`
(`C_sym_ops^t`), constant `argsLen`, `O(C_sym_hid^t * (initHid + (W₀+1)^2 (t B + log W₀)))`
`numHid`, `max initCount (C_sym_mc * W_blk^(2t) (W₀+1)^2 ...)` `maxCount`, unified `C₂_sym` forms,
`(18)`, and `(19)`. -/
theorem sym_block_compression
    {initLib : List TermCircuit} {initTrie : List PrefixTrieNode}
    (hlt0 : LibTrieOK initLib initTrie)
    {initOps initArgs initHid initCount initLibWires : ℕ}
    (hinitLibW : ∀ c ∈ initLib, c.numIn + c.gates.length ≤ initLibWires)
    (t Lfin : ℕ) (G : LaneBaseGraph)
    (hG : G.d = 64 ∧ G.L = Lfin + t * B.toLaneBlockParams.b₀)
    (b : G.Arc → ℕ) {W₀ : ℕ} (hW : ∀ f, b f ≤ W₀) (F : LaneFactors G b)
    (Cinit : SymFactors (laneShape G b) (laneToFG F) initLib initTrie)
    (hOps : ∀ w, (Cinit.p w).ops.length ≤ initOps)
    (hArgs : ∀ w, ∀ op ∈ (Cinit.p w).ops, op.argsLen ≤ initArgs)
    (hHid : ∀ w, (Cinit.p w).numHid ≤ initHid)
    (hCnt : ∀ w, (Cinit.p w).maxCount ≤ initCount) :
    LibTrieOK (B.combLibOf initLib) initTrie ∧
    (B.combLibOf initLib).length ≤ initLib.length + B.libLenAdded ∧
    ((B.combLibOf initLib).map fun c => c.gates.length).sum ≤
      (initLib.map fun c => c.gates.length).sum + B.libGatesAdded ∧
    (∀ c ∈ B.combLibOf initLib,
      c.numIn + c.gates.length ≤ max initLibWires B.libWiresConst) ∧
    (⟨b, F⟩ : LaneState G).closedValue =
      ∑ h : WHistory (B.toLaneBlockParams.wchain t Lfin) (t * (B.s₀ + 1)) 0 G
          (B.toLaneBlockParams.shape0 t Lfin G hG) b,
        ((laneShape (h.terminal _).1 (h.terminal _).2).withF
          ((h.local _).apply (laneToFG F))).closedValue ∧
    (∀ h : WHistory (B.toLaneBlockParams.wchain t Lfin) (t * (B.s₀ + 1)) 0 G
        (B.toLaneBlockParams.shape0 t Lfin G hG) b,
      (h.terminal _).1.d = 64 ∧
      (h.terminal _).1.L = Lfin ∧
      (h.terminal _).1.numPos * B.toLaneBlockParams.κblk ^ t = G.numPos ∧
      ((∑ f, (h.terminal _).2 f : ℕ) : ℝ) ≤
        (2 : ℝ)⁻¹ ^ t * G.numPos *
          (64 * W₀ + Real.sqrt (4 * B.toLaneBlockParams.Eblk /
            (1 - 4 / (B.toLaneBlockParams.κblk : ℝ) ^ 2))) ∧
      ∃ Cterm : SymFactors (laneShape (h.terminal _).1 (h.terminal _).2)
          ((h.local _).apply (laneToFG F)) (B.combLibOf initLib) initTrie,
        ∀ w : (h.terminal _).1.Pos,
          (Cterm.p w).lib = B.combLibOf initLib ∧
          (Cterm.p w).trie = initTrie ∧
          (Cterm.p w).WellFormed ∧
          (∀ op ∈ (Cterm.p w).ops, op.IsAnd ∧ op.SelHid (Cterm.p w).numIn (Cterm.p w).numHid) ∧
          (∀ x y, (Cterm.p w).parity (fun j => (laneShape (h.terminal _).1
              (h.terminal _).2).enc w (x, y) (Fin.cast (Cterm.numIn w) j)) =
            ((h.local _).apply (laneToFG F)) w x y) ∧
          (Cterm.p w).ops.length ≤ B.symOpsMultBlock initArgs ^ t * (initOps + 1) ∧
          (∀ op ∈ (Cterm.p w).ops, op.argsLen ≤ max initArgs B.stepA) ∧
          (Cterm.p w).numHid ≤ B.symHidMultBlock ^ t *
            (initHid + (W₀ + 1) ^ 2 * (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2)) ∧
          (Cterm.p w).maxCount ≤ max initCount
            (B.stepM * (B.symWidthStepBlock ^ t * (W₀ + 1)) ^ 2 *
              (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2)) ∧
          ((Cterm.p w).ops.length ≤ B.symC2 initArgs ^ t * (initOps + 1) ∧
           (Cterm.p w).numHid ≤ B.symC2 initArgs ^ (2 * t) *
             (initHid + (W₀ + 1) ^ 2 * (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2)) ∧
           (Cterm.p w).maxCount ≤ max initCount
             (B.stepM * B.symC2 initArgs ^ (2 * t) * (W₀ + 1) ^ 2 *
               (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2)))) := by
  have hlt' := B.combLibOf_libTrieOK hlt0
  refine ⟨hlt',
    combLib_length_le initLib B.lib₆ B.libD B.lib₆_len_le B.libD_len_le,
    combLib_gates_le initLib B.lib₆ B.libD B.lib₆_gates_le B.libD_gates_le,
    combLib_wires_le initLib B.lib₆ B.libD hinitLibW B.lib₆_wires_le B.libD_wires_le,
    B.toLaneBlockParams.closedValue_eq_sum_local t Lfin G hG b F, fun h => ?_⟩
  let C0' : SymFactors (laneShape G b) (laneToFG F) (B.combLibOf initLib) initTrie :=
    Cinit.shiftLib (B.combLibOf initLib) initTrie 0 0 hlt'
      (fun _ hi => combLib_get_init initLib B.lib₆ B.libD hi)
      (fun _ hi => initTrie_get_self initTrie hi)
  have hOps0 : ∀ w, (C0'.p w).ops.length ≤ initOps := fun w => by
    change ((Cinit.p w).shiftLib (B.combLibOf initLib) initTrie 0 0).ops.length ≤ initOps
    rw [SymbolicTermProg.shiftLib_ops_length]
    exact hOps w
  have hArgs0 : ∀ w, ∀ op ∈ (C0'.p w).ops, op.argsLen ≤ initArgs := fun w op hop => by
    change op ∈ ((Cinit.p w).shiftLib (B.combLibOf initLib) initTrie 0 0).ops at hop
    simp only [SymbolicTermProg.shiftLib, List.mem_map] at hop
    obtain ⟨op₀, hop₀, rfl⟩ := hop
    rw [SymOp.shiftLib_argsLen]
    exact hArgs w op₀ hop₀
  have hHid0 : ∀ w, (C0'.p w).numHid ≤ initHid := fun w => hHid w
  have hCnt0 : ∀ w, (C0'.p w).maxCount ≤ initCount := fun w => by
    change ((Cinit.p w).shiftLib (B.combLibOf initLib) initTrie 0 0).maxCount ≤ initCount
    rw [SymbolicTermProg.shiftLib_maxCount]
    exact hCnt w
  let σ := B.wSymChain hlt0 t Lfin
  have hB : ∀ k, StepSymBound (B.toLaneBlockParams.wchain t Lfin k) (σ k)
      B.stepF B.stepL 1 B.stepO B.stepA B.stepH B.stepM B.stepW :=
    fun k => B.wSymChain_bound hlt0 t Lfin k
  let Cterm := h.symFactors σ C0'
  obtain ⟨hd, hL⟩ := B.terminal_graph_spec t Lfin G hG b h
  have hP := B.terminal_numPos_eq t Lfin G hG b h
  have hW' := B.toLaneBlockParams.wtotalWidth_le t Lfin G hG b hW h
  refine ⟨hd, hL, hP, hW', Cterm, fun w => ?_⟩
  have hOpsT := (WHistory.symFactors_ops_length_le σ hB h C0' hOps0 hArgs0 w).trans_eq (by
    rw [mul_comm t (B.s₀ + 1), pow_mul])
  have hArgsT : ∀ op ∈ (Cterm.p w).ops, op.argsLen ≤ max initArgs B.stepA :=
    fun op hop => WHistory.symFactors_argsLen_le σ hB h C0' hArgs0 w op hop
  have hHidT : (Cterm.p w).numHid ≤ B.symHidMultBlock ^ t *
      (initHid + (W₀ + 1) ^ 2 * (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2)) := by
    have h1 := WHistory.symFactors_numHid_le σ hB h C0' hW hHid0 w
    refine h1.trans_eq ?_
    rw [mul_comm t (B.s₀ + 1), pow_mul]
    simp only [symHidMultBlock, symHidLogStep, add_assoc]
    ring
  have hCntT : (Cterm.p w).maxCount ≤ max initCount
      (B.stepM * (B.symWidthStepBlock ^ t * (W₀ + 1)) ^ 2 *
        (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2)) := by
    have h1 := WHistory.symFactors_maxCount_le σ hB h C0' hW hCnt0 w
    refine h1.trans_eq ?_
    rw [mul_comm t (B.s₀ + 1), pow_mul]
    simp only [symWidthStepBlock, symHidLogStep, add_assoc]
    ring
  have hcOps : B.symOpsMultBlock initArgs ≤ B.symC2 initArgs := le_max_left _ _
  have hcHid1 : B.symHidMultBlock ≤ B.symC2 initArgs ^ 2 := by
    have hle : B.symHidMultBlock ≤ B.symC2 initArgs :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : 1 ≤ B.symC2 initArgs := by
      have : 1 ≤ B.symOpsMultBlock initArgs := by
        unfold symOpsMultBlock symOpsMult
        exact Nat.one_le_pow _ _ (by omega)
      exact le_trans this hcOps
    calc B.symHidMultBlock ≤ B.symC2 initArgs := hle
      _ = B.symC2 initArgs * 1 := (mul_one _).symm
      _ ≤ B.symC2 initArgs * B.symC2 initArgs := Nat.mul_le_mul_left _ h1
      _ = B.symC2 initArgs ^ 2 := by ring
  have hcW : B.symWidthStepBlock ≤ B.symC2 initArgs :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hOpsC2 : (Cterm.p w).ops.length ≤ B.symC2 initArgs ^ t * (initOps + 1) :=
    hOpsT.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcOps t))
  have hHidC2 : (Cterm.p w).numHid ≤ B.symC2 initArgs ^ (2 * t) *
      (initHid + (W₀ + 1) ^ 2 * (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2)) := by
    refine hHidT.trans (Nat.mul_le_mul_right _ ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left hcHid1 t
  have hCntC2 : (Cterm.p w).maxCount ≤ max initCount
      (B.stepM * B.symC2 initArgs ^ (2 * t) * (W₀ + 1) ^ 2 *
        (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2)) := by
    refine hCntT.trans (max_le_max le_rfl ?_)
    have hpow : (B.symWidthStepBlock ^ t * (W₀ + 1)) ^ 2 ≤
        B.symC2 initArgs ^ (2 * t) * (W₀ + 1) ^ 2 := by
      calc (B.symWidthStepBlock ^ t * (W₀ + 1)) ^ 2
          = (B.symWidthStepBlock ^ t) ^ 2 * (W₀ + 1) ^ 2 := by ring
        _ ≤ (B.symC2 initArgs ^ t) ^ 2 * (W₀ + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hcW t) 2)
        _ = B.symC2 initArgs ^ (2 * t) * (W₀ + 1) ^ 2 := by rw [← pow_mul, mul_comm t 2]
    calc B.stepM * (B.symWidthStepBlock ^ t * (W₀ + 1)) ^ 2 *
          (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2)
        ≤ B.stepM * (B.symC2 initArgs ^ (2 * t) * (W₀ + 1) ^ 2) *
            (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = B.stepM * B.symC2 initArgs ^ (2 * t) * (W₀ + 1) ^ 2 *
            (t * B.symHidLogStep + Nat.clog 2 (W₀ + 2) + 2) := by ring
  exact ⟨Cterm.lib_eq w, Cterm.trie_eq w, Cterm.wf w, Cterm.ops_ok w,
    fun x y => Cterm.parity_eq w x y, hOpsT, hArgsT, hHidT, hCntT, hOpsC2, hHidC2, hCntC2⟩

end LaneSymBlockParams

end Superlinear.CompressionBridge
