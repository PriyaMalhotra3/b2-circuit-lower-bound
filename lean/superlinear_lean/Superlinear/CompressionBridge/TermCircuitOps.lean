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

public import Superlinear.CompressionBridge.TermCircuitDefs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Conjunction of Rewired Terminal Circuits (`compression.md §8`)

Given `N τ : ℕ`, a finite family of well-formed circuits `c : Fin k → TermCircuit`, and
wirings `σ i : Fin (c i).numIn → Fin (N + τ)`, `TermCircuit.conj N τ c σ` is a circuit with
`N` external inputs and `τ + ∑ i, (c i).numHid` hidden bits whose parity is
`∑ t, ∏ i, (c i).parity (fun j => Fin.append x t (σ i j))`.

Wire layout of the big circuit: `x` (`N` bits), then `t` (`τ` bits), then the hidden blocks of
`c 0, c 1, …`, then a constant-`true` gate, then for each `i` a remapped copy of the gates of
`c i` followed by an AND gate folding its output into the running accumulator.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Gate-list well-formedness relative to a starting wire position -/

/-- `TermGatesOK p gs`: gate `i` of `gs` (written at wire `p + i`) reads wires `< p + i`. -/
def TermGatesOK : ℕ → List TermGate → Prop
  | _, [] => True
  | p, g :: gs => g.in1 < p ∧ g.in2 < p ∧ TermGatesOK (p + 1) gs

theorem gatesOK_iff : ∀ (p : ℕ) (gs : List TermGate), TermGatesOK p gs ↔
    ∀ i : ℕ, (hi : i < gs.length) → gs[i].in1 < p + i ∧ gs[i].in2 < p + i
  | _, [] => by simp [TermGatesOK]
  | p, g :: gs => by
    rw [TermGatesOK, gatesOK_iff (p + 1) gs]
    constructor
    · rintro ⟨h1, h2, h⟩ i hi
      cases i with
      | zero => exact ⟨by simpa using h1, by simpa using h2⟩
      | succ i =>
        obtain ⟨a, b⟩ := h i (by simpa using hi)
        exact ⟨by simp only [List.getElem_cons_succ]; omega,
          by simp only [List.getElem_cons_succ]; omega⟩
    · intro h
      obtain ⟨a, b⟩ := h 0 (by simp)
      refine ⟨by simpa using a, by simpa using b, fun i hi => ?_⟩
      obtain ⟨a', b'⟩ := h (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at a' b'
      exact ⟨by omega, by omega⟩

theorem gatesOK_append : ∀ (p : ℕ) (l₁ l₂ : List TermGate), TermGatesOK p l₁ →
    TermGatesOK (p + l₁.length) l₂ → TermGatesOK p (l₁ ++ l₂)
  | p, [], l₂, _, h => by simpa using h
  | p, g :: l₁, l₂, hg, h' => by
    obtain ⟨h1, h2, h⟩ := hg
    have e : p + (g :: l₁).length = p + 1 + l₁.length := by
      rw [List.length_cons]; omega
    rw [e] at h'
    rw [List.cons_append, TermGatesOK]
    exact ⟨h1, h2, gatesOK_append (p + 1) l₁ l₂ h h'⟩

/-! ### Evaluation helpers -/

theorem evalTermGates_cons (g : TermGate) (gs : List TermGate) (W : List Bool) :
    evalTermGates (g :: gs) W =
      evalTermGates gs (W ++ [g.tt (W.getD g.in1 false) (W.getD g.in2 false)]) := rfl

private theorem evalTermGates_append (l₁ l₂ : List TermGate) (W : List Bool) :
    evalTermGates (l₁ ++ l₂) W = evalTermGates l₂ (evalTermGates l₁ W) := by
  unfold evalTermGates
  rw [List.foldl_append]

theorem prefix_evalTermGates : ∀ (gs : List TermGate) (W : List Bool),
    W <+: evalTermGates gs W
  | [], W => by simp [evalTermGates]
  | g :: gs, W => by
    rw [evalTermGates_cons]
    exact (List.prefix_append _ _).trans (prefix_evalTermGates gs _)

theorem getD_of_prefix {l₁ l₂ : List Bool} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₂.getD i false = l₁.getD i false := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_concat_length (l : List Bool) (b : Bool) :
    (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getLastD_eq_getD (l : List Bool) :
    l.getLastD false = l.getD (l.length - 1) false := by
  simp [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

theorem getLastD_concat (l : List Bool) (b : Bool) : (l ++ [b]).getLastD false = b := by
  rw [getLastD_eq_getD, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    getD_concat_length]

theorem getD_ofFn {n : ℕ} (f : Fin n → Bool) (w : ℕ) :
    (List.ofFn f).getD w false = if h : w < n then f ⟨w, h⟩ else false := by
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, h]

theorem getD_ofFn_append {n : ℕ} (f : Fin n → Bool) (l : List Bool) (w : ℕ) :
    (List.ofFn f ++ l).getD w false = if h : w < n then f ⟨w, h⟩ else l.getD (w - n) false := by
  split_ifs with h
  · have h' : w < (List.ofFn f).length := by rw [List.length_ofFn]; exact h
    rw [getD_of_prefix (List.prefix_append _ _) h', getD_ofFn, dif_pos h]
  · have h' : (List.ofFn f).length ≤ w := by rw [List.length_ofFn]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h']

theorem fin_append_lt {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) {i : ℕ}
    (h : i < a) {h' : i < a + b} : Fin.append u v ⟨i, h'⟩ = u ⟨i, h⟩ :=
  Fin.append_left u v ⟨i, h⟩

theorem fin_append_ge {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) {i : ℕ}
    (h : a ≤ i) {h' : i < a + b} : Fin.append u v ⟨i, h'⟩ = v ⟨i - a, by omega⟩ := by
  have e : (⟨i, h'⟩ : Fin (a + b)) = Fin.natAdd a ⟨i - a, by omega⟩ := by
    ext
    change i = a + (i - a)
    omega
  rw [e, Fin.append_right]

/-! ### Copying the gates of a circuit onto remapped wires -/

/-- Remap a wire of a sub-circuit: input/hidden wires `w < n0` go to `r w`, and gate wire
`n0 + i` goes to `gOff + i`. -/
def conjRemap (n0 : ℕ) (r : ℕ → ℕ) (gOff w : ℕ) : ℕ :=
  if w < n0 then r w else gOff + (w - n0)

/-- Copy of a gate with both reads remapped by `conjRemap`. -/
def conjCopyGate (n0 : ℕ) (r : ℕ → ℕ) (gOff : ℕ) (g : TermGate) : TermGate :=
  ⟨conjRemap n0 r gOff g.in1, conjRemap n0 r gOff g.in2, g.tt⟩

/-- Input/hidden wire map of a sub-circuit: input `j` goes to `s j`, hidden `j` to `hOff + j`. -/
def conjRIn {n M : ℕ} (s : Fin n → Fin M) (hOff w : ℕ) : ℕ :=
  if h : w < n then (s ⟨w, h⟩ : ℕ) else hOff + (w - n)

/-- AND gate reading wires `a` and `b`. -/
def conjAndGate (a b : ℕ) : TermGate := ⟨a, b, fun p q => p && q⟩

/-- Constant-`true` gate (reads wire `0`). -/
def conjTrueGate : TermGate := ⟨0, 0, fun _ _ => true⟩

/-- Extend `z : Fin S → Bool` to `ℕ → Bool` by `false`. -/
def conjExt (S : ℕ) (z : Fin S → Bool) (w : ℕ) : Bool :=
  if h : w < S then z ⟨w, h⟩ else false

theorem conjAndGate_cons (a b : ℕ) (gs : List TermGate) (W : List Bool) :
    evalTermGates (conjAndGate a b :: gs) W =
      evalTermGates gs (W ++ [W.getD a false && W.getD b false]) := rfl

theorem gatesOK_map_copy (n0 : ℕ) (r : ℕ → ℕ) (gOff : ℕ) (hr : ∀ w < n0, r w < gOff) :
    ∀ (gs : List TermGate) (p : ℕ), n0 ≤ p → TermGatesOK p gs →
      TermGatesOK (gOff + (p - n0)) (gs.map (conjCopyGate n0 r gOff))
  | [], _, _, _ => by simp [TermGatesOK]
  | g :: gs, p, hp, hg => by
    obtain ⟨h1, h2, h⟩ := hg
    have key : ∀ w < p, conjRemap n0 r gOff w < gOff + (p - n0) := by
      intro w hw
      unfold conjRemap
      split_ifs with hw0
      · have := hr w hw0
        omega
      · omega
    have e : gOff + (p + 1 - n0) = gOff + (p - n0) + 1 := by omega
    rw [List.map_cons, TermGatesOK]
    refine ⟨key _ h1, key _ h2, ?_⟩
    rw [← e]
    exact gatesOK_map_copy n0 r gOff hr gs (p + 1) (by omega) h

/-- Evaluating remapped copies of gates on a big wire table reproduces the sub-circuit's wire
table at the remapped positions. -/
theorem eval_copy (n0 : ℕ) (r : ℕ → ℕ) (gOff : ℕ) :
    ∀ (gs : List TermGate) (init W : List Bool), n0 ≤ init.length →
      W.length = gOff + (init.length - n0) → TermGatesOK init.length gs →
      (∀ w < init.length, conjRemap n0 r gOff w < W.length ∧
        W.getD (conjRemap n0 r gOff w) false = init.getD w false) →
      ∀ w < init.length + gs.length,
        (evalTermGates (gs.map (conjCopyGate n0 r gOff)) W).getD
            (conjRemap n0 r gOff w) false =
          (evalTermGates gs init).getD w false
  | [], init, W, _, _, _, hrel, w, hw => by
    simpa [evalTermGates] using (hrel w (by simpa using hw)).2
  | g :: gs, init, W, h0, hW, hok, hrel, w, hw => by
    obtain ⟨h1, h2, hok⟩ := hok
    obtain ⟨b, hb⟩ : ∃ b, b = g.tt (init.getD g.in1 false) (init.getD g.in2 false) :=
      ⟨_, rfl⟩
    have e1 : evalTermGates ((g :: gs).map (conjCopyGate n0 r gOff)) W =
        evalTermGates (gs.map (conjCopyGate n0 r gOff)) (W ++ [b]) := by
      rw [hb, ← (hrel _ h1).2, ← (hrel _ h2).2]
      rfl
    have e2 : evalTermGates (g :: gs) init = evalTermGates gs (init ++ [b]) := by
      rw [hb]
      rfl
    rw [e1, e2]
    refine eval_copy n0 r gOff gs (init ++ [b]) (W ++ [b]) ?_ ?_ ?_ ?_ w ?_
    · rw [List.length_append, List.length_singleton]
      omega
    · rw [List.length_append, List.length_singleton, List.length_append,
        List.length_singleton]
      omega
    · rwa [List.length_append, List.length_singleton]
    · intro v hv
      rw [List.length_append, List.length_singleton] at hv
      by_cases hv' : v < init.length
      · obtain ⟨hl, he⟩ := hrel v hv'
        refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_⟩
        rw [getD_of_prefix (List.prefix_append _ _) hl,
          getD_of_prefix (List.prefix_append _ _) hv', he]
      · have hveq : v = init.length := by omega
        subst hveq
        have e : conjRemap n0 r gOff init.length = W.length := by
          rw [conjRemap, if_neg (Nat.not_lt.2 h0), hW]
        rw [e, getD_concat_length, getD_concat_length, List.length_append,
          List.length_singleton]
        exact ⟨Nat.lt_succ_self _, rfl⟩
    · rw [List.length_append, List.length_singleton]
      rw [List.length_cons] at hw
      omega

/-! ### The conjunction circuit -/

/-- Gates for blocks `c 0, …, c (k-1)`: a remapped copy of each `c i` (hidden block at `hOff`,
first gate at wire `gOff`) followed by an AND gate with the previous wire (the accumulator). -/
def conjBlocks (M : ℕ) : (k : ℕ) → (c : Fin k → TermCircuit) →
    ((i : Fin k) → Fin (c i).numIn → Fin M) → ℕ → ℕ → List TermGate
  | 0, _, _, _, _ => []
  | k + 1, c, σ, hOff, gOff =>
    (c 0).gates.map (conjCopyGate ((c 0).numIn + (c 0).numHid) (conjRIn (σ 0) hOff) gOff) ++
      conjAndGate (gOff - 1) (gOff + (c 0).gates.length - 1) ::
        conjBlocks M k (fun i => c i.succ) (fun i => σ i.succ) (hOff + (c 0).numHid)
          (gOff + (c 0).gates.length + 1)

/-- Semantic value of the conjunction of the blocks: inputs read through `inp ∘ σ i`,
hidden bits of block `i` read from `hid` at its block offset. -/
def conjVal (M : ℕ) : (k : ℕ) → (c : Fin k → TermCircuit) →
    ((i : Fin k) → Fin (c i).numIn → Fin M) → (Fin M → Bool) → (ℕ → Bool) → Bool
  | 0, _, _, _, _ => true
  | k + 1, c, σ, inp, hid =>
    (c 0).eval (fun j => inp (σ 0 j)) (fun j => hid j) &&
      conjVal M k (fun i => c i.succ) (fun i => σ i.succ) inp (fun w => hid ((c 0).numHid + w))

/-- Conjunction of rewired circuits: `N` external inputs, `τ` shared extra hidden bits, and the
hidden bits of every `c i` in disjoint blocks. -/
def TermCircuit.conj (N τ : ℕ) {k : ℕ} (c : Fin k → TermCircuit)
    (σ : (i : Fin k) → Fin (c i).numIn → Fin (N + τ)) : TermCircuit where
  numIn := N
  numHid := τ + ∑ i, (c i).numHid
  gates := conjTrueGate ::
    conjBlocks (N + τ) k c σ (N + τ) (N + (τ + ∑ i, (c i).numHid) + 1)

theorem TermCircuit.conj_numIn (N τ : ℕ) {k : ℕ} (c : Fin k → TermCircuit)
    (σ : (i : Fin k) → Fin (c i).numIn → Fin (N + τ)) :
    (TermCircuit.conj N τ c σ).numIn = N := rfl

theorem TermCircuit.conj_numHid (N τ : ℕ) {k : ℕ} (c : Fin k → TermCircuit)
    (σ : (i : Fin k) → Fin (c i).numIn → Fin (N + τ)) :
    (TermCircuit.conj N τ c σ).numHid = τ + ∑ i, (c i).numHid := rfl

/-! ### Size -/

theorem length_conjBlocks (M : ℕ) : ∀ (k : ℕ) (c : Fin k → TermCircuit)
    (σ : (i : Fin k) → Fin (c i).numIn → Fin M) (hOff gOff : ℕ),
    (conjBlocks M k c σ hOff gOff).length = ∑ i, (c i).gates.length + k
  | 0, _, _, _, _ => by simp [conjBlocks]
  | k + 1, c, σ, hOff, gOff => by
    rw [conjBlocks, List.length_append, List.length_map, List.length_cons,
      length_conjBlocks M k, Fin.sum_univ_succ]
    omega

theorem TermCircuit.conj_gates_length (N τ : ℕ) {k : ℕ} (c : Fin k → TermCircuit)
    (σ : (i : Fin k) → Fin (c i).numIn → Fin (N + τ)) :
    (TermCircuit.conj N τ c σ).gates.length ≤ ∑ i, (c i).gates.length + k + 1 := by
  have h : (TermCircuit.conj N τ c σ).gates.length =
      (conjBlocks (N + τ) k c σ (N + τ) (N + (τ + ∑ i, (c i).numHid) + 1)).length + 1 := rfl
  exact le_of_eq (by rw [h, length_conjBlocks])

/-! ### Well-formedness -/

theorem gatesOK_conjBlocks (M : ℕ) : ∀ (k : ℕ) (c : Fin k → TermCircuit)
    (σ : (i : Fin k) → Fin (c i).numIn → Fin M) (hOff gOff : ℕ), (∀ i, (c i).WellFormed) →
    0 < gOff → M ≤ gOff → hOff + ∑ i, (c i).numHid ≤ gOff →
    TermGatesOK gOff (conjBlocks M k c σ hOff gOff)
  | 0, _, _, _, _, _, _, _, _ => by simp [conjBlocks, TermGatesOK]
  | k + 1, c, σ, hOff, gOff, hwf, hg, hM, hH => by
    rw [Fin.sum_univ_succ] at hH
    obtain ⟨hL, hok⟩ := hwf 0
    have hr : ∀ w < (c 0).numIn + (c 0).numHid, conjRIn (σ 0) hOff w < gOff := by
      intro w hw
      unfold conjRIn
      split_ifs with h
      · have := (σ 0 ⟨w, h⟩).isLt
        omega
      · omega
    have hmap := gatesOK_map_copy _ _ gOff hr (c 0).gates _ le_rfl ((gatesOK_iff _ _).2 hok)
    rw [Nat.sub_self, Nat.add_zero] at hmap
    rw [conjBlocks]
    refine gatesOK_append _ _ _ hmap ?_
    rw [List.length_map, TermGatesOK]
    exact ⟨(by omega : gOff - 1 < gOff + (c 0).gates.length),
      (by omega : gOff + (c 0).gates.length - 1 < gOff + (c 0).gates.length),
      gatesOK_conjBlocks M k (fun i => c i.succ) (fun i => σ i.succ) (hOff + (c 0).numHid)
        (gOff + (c 0).gates.length + 1) (fun i => hwf i.succ) (by omega) (by omega)
        (by omega)⟩

/-- `conj` is well-formed (the side condition excludes `k = 0` with no wires at all, where no
well-formed circuit with `numIn + numHid = 0` exists). -/
theorem TermCircuit.conj_wellFormed (N τ : ℕ) {k : ℕ} (c : Fin k → TermCircuit)
    (σ : (i : Fin k) → Fin (c i).numIn → Fin (N + τ)) (hc : ∀ i, (c i).WellFormed)
    (hk : 0 < k ∨ 0 < N + τ) : (TermCircuit.conj N τ c σ).WellFormed := by
  have hpos : 0 < N + (τ + ∑ i, (c i).numHid) := by
    rcases hk with hk | hk
    · obtain ⟨hL, hok⟩ := hc ⟨0, hk⟩
      have h0 := (hok 0 hL).1
      by_cases hin : 0 < (c ⟨0, hk⟩).numIn
      · have := (σ ⟨0, hk⟩ ⟨0, hin⟩).isLt
        omega
      · have : (c ⟨0, hk⟩).numHid ≤ ∑ i, (c i).numHid :=
          Finset.single_le_sum (f := fun i => (c i).numHid) (fun i _ => Nat.zero_le _)
            (Finset.mem_univ _)
        omega
    · omega
  unfold TermCircuit.WellFormed
  refine ⟨Nat.succ_pos _, (gatesOK_iff _ _).1 ?_⟩
  change TermGatesOK (N + (τ + ∑ i, (c i).numHid)) (conjTrueGate ::
    conjBlocks (N + τ) k c σ (N + τ) (N + (τ + ∑ i, (c i).numHid) + 1))
  rw [TermGatesOK]
  exact ⟨hpos, hpos, gatesOK_conjBlocks _ _ _ _ _ _ hc (by omega) (by omega) (by omega)⟩

/-! ### Evaluation -/

theorem eval_conjBlocks (M : ℕ) (inp : Fin M → Bool) :
    ∀ (k : ℕ) (c : Fin k → TermCircuit) (σ : (i : Fin k) → Fin (c i).numIn → Fin M)
      (hOff gOff : ℕ) (hid : ℕ → Bool) (W : List Bool), (∀ i, (c i).WellFormed) →
      W.length = gOff → 0 < gOff →
      (∀ m (hm : m < M), m < gOff ∧ W.getD m false = inp ⟨m, hm⟩) →
      (∀ w < ∑ i, (c i).numHid, hOff + w < gOff ∧ W.getD (hOff + w) false = hid w) →
      (evalTermGates (conjBlocks M k c σ hOff gOff) W).getLastD false =
        (W.getLastD false && conjVal M k c σ inp hid)
  | 0, c, σ, hOff, gOff, hid, W, _, _, _, _, _ => by
    simp [conjBlocks, conjVal, evalTermGates]
  | k + 1, c, σ, hOff, gOff, hid, W, hwf, hW, hg, hinp, hhid => by
    rw [Fin.sum_univ_succ] at hhid
    obtain ⟨hL, hok⟩ := hwf 0
    obtain ⟨init0, hinit⟩ : ∃ l : List Bool,
        l = List.ofFn (fun j => inp (σ 0 j)) ++ List.ofFn (fun j : Fin (c 0).numHid => hid j) :=
      ⟨_, rfl⟩
    have hlen0 : init0.length = (c 0).numIn + (c 0).numHid := by
      rw [hinit, List.length_append, List.length_ofFn, List.length_ofFn]
    have hok' : TermGatesOK init0.length (c 0).gates := by
      rw [hlen0]
      exact (gatesOK_iff _ _).2 hok
    have hrel : ∀ w < init0.length,
        conjRemap ((c 0).numIn + (c 0).numHid) (conjRIn (σ 0) hOff) gOff w < W.length ∧
          W.getD (conjRemap ((c 0).numIn + (c 0).numHid) (conjRIn (σ 0) hOff) gOff w) false =
            init0.getD w false := by
      intro w hw
      rw [hlen0] at hw
      rw [conjRemap, if_pos hw, hinit, getD_ofFn_append, conjRIn]
      by_cases h1 : w < (c 0).numIn
      · rw [dif_pos h1, dif_pos h1]
        obtain ⟨a, b⟩ := hinp _ (σ 0 ⟨w, h1⟩).isLt
        exact ⟨by omega, b⟩
      · have h2 : w - (c 0).numIn < (c 0).numHid := by omega
        obtain ⟨a, b⟩ := hhid (w - (c 0).numIn) (by omega)
        rw [dif_neg h1, dif_neg h1, getD_ofFn, dif_pos h2]
        exact ⟨by omega, b⟩
    have hcopy := eval_copy ((c 0).numIn + (c 0).numHid) (conjRIn (σ 0) hOff) gOff
      (c 0).gates init0 W (by omega) (by omega) hok' hrel
      (init0.length + (c 0).gates.length - 1) (by omega)
    have hrem : conjRemap ((c 0).numIn + (c 0).numHid) (conjRIn (σ 0) hOff) gOff
        (init0.length + (c 0).gates.length - 1) = gOff + (c 0).gates.length - 1 := by
      have hn : ¬ (init0.length + (c 0).gates.length - 1 < (c 0).numIn + (c 0).numHid) := by
        omega
      rw [conjRemap, if_neg hn]
      omega
    obtain ⟨W1, hW1⟩ : ∃ l : List Bool, l = evalTermGates ((c 0).gates.map
        (conjCopyGate ((c 0).numIn + (c 0).numHid) (conjRIn (σ 0) hOff) gOff)) W :=
      ⟨_, rfl⟩
    have hW1len : W1.length = gOff + (c 0).gates.length := by
      rw [hW1, evalTermGates_length, List.length_map, hW]
    have hW1pre : W <+: W1 := by
      rw [hW1]
      exact prefix_evalTermGates _ _
    have hev : (c 0).eval (fun j => inp (σ 0 j)) (fun j => hid j) =
        (evalTermGates (c 0).gates init0).getLastD false := by
      rw [hinit]
      rfl
    have ho : W1.getD (gOff + (c 0).gates.length - 1) false =
        (c 0).eval (fun j => inp (σ 0 j)) (fun j => hid j) := by
      rw [hev, getLastD_eq_getD, evalTermGates_length, ← hcopy, hrem, hW1]
    have hacc : W1.getD (gOff - 1) false = W.getLastD false := by
      rw [getD_of_prefix hW1pre (by omega), getLastD_eq_getD, hW]
    rw [conjBlocks, evalTermGates_append, ← hW1, conjAndGate_cons, hacc, ho,
      eval_conjBlocks M inp k (fun i => c i.succ) (fun i => σ i.succ) (hOff + (c 0).numHid)
        (gOff + (c 0).gates.length + 1) (fun w => hid ((c 0).numHid + w)) _
        (fun i => hwf i.succ) ?_ (by omega) ?_ ?_]
    · rw [getLastD_concat, conjVal, Bool.and_assoc]
    · rw [List.length_append, List.length_singleton, hW1len]
    · intro m hm
      obtain ⟨a, b⟩ := hinp m hm
      refine ⟨by omega, ?_⟩
      rw [getD_of_prefix (hW1pre.trans (List.prefix_append _ _)) (by omega), b]
    · intro w hw
      obtain ⟨a, b⟩ := hhid ((c 0).numHid + w) (by omega)
      refine ⟨by omega, ?_⟩
      rw [getD_of_prefix (hW1pre.trans (List.prefix_append _ _)) (by omega), Nat.add_assoc, b]

theorem TermCircuit.conj_eval (N τ : ℕ) {k : ℕ} (c : Fin k → TermCircuit)
    (σ : (i : Fin k) → Fin (c i).numIn → Fin (N + τ)) (hc : ∀ i, (c i).WellFormed)
    (x : Fin N → Bool) (t : Fin τ → Bool) (z : Fin (∑ i, (c i).numHid) → Bool) :
    (TermCircuit.conj N τ c σ).eval x (Fin.append t z) =
      conjVal (N + τ) k c σ (Fin.append x t) (conjExt _ z) := by
  change (evalTermGates (conjBlocks (N + τ) k c σ (N + τ) (N + (τ + ∑ i, (c i).numHid) + 1))
    (List.ofFn x ++ List.ofFn (Fin.append t z) ++ [true])).getLastD false = _
  have hlenW : (List.ofFn x ++ List.ofFn (Fin.append t z) ++ [true]).length =
      N + (τ + ∑ i, (c i).numHid) + 1 := by
    rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn,
      List.length_singleton]
  rw [eval_conjBlocks (N + τ) (Fin.append x t) k c σ (N + τ)
    (N + (τ + ∑ i, (c i).numHid) + 1) (conjExt _ z)
    (List.ofFn x ++ List.ofFn (Fin.append t z) ++ [true]) hc hlenW (by omega) ?_ ?_]
  · rw [getLastD_concat, Bool.true_and]
  · intro m hm
    have h1 : m < (List.ofFn x ++ List.ofFn (Fin.append t z)).length := by
      rw [List.length_append, List.length_ofFn, List.length_ofFn]
      omega
    refine ⟨by omega, ?_⟩
    rw [getD_of_prefix (List.prefix_append _ _) h1, getD_ofFn_append]
    by_cases h : m < N
    · rw [dif_pos h, fin_append_lt x t h]
    · have h3 : m - N < τ + ∑ i, (c i).numHid := by omega
      have h4 : m - N < τ := by omega
      rw [dif_neg h, getD_ofFn, dif_pos h3, fin_append_lt t z h4, fin_append_ge x t (not_lt.1 h)]
  · intro w hw
    have h1 : N + τ + w < (List.ofFn x ++ List.ofFn (Fin.append t z)).length := by
      rw [List.length_append, List.length_ofFn, List.length_ofFn]
      omega
    have h2 : ¬ (N + τ + w < N) := by omega
    have h3 : N + τ + w - N < τ + ∑ i, (c i).numHid := by omega
    have h4 : τ ≤ N + τ + w - N := by omega
    refine ⟨by omega, ?_⟩
    rw [getD_of_prefix (List.prefix_append _ _) h1, getD_ofFn_append, dif_neg h2, getD_ofFn,
      dif_pos h3, fin_append_ge t z h4, conjExt, dif_pos hw]
    exact congrArg z (Fin.ext (by change N + τ + w - N - τ = w; omega))

/-! ### Parity -/

theorem ite_and_mul (a b : Bool) :
    (if (a && b) = true then (1 : ZMod 2) else 0) =
      (if a = true then 1 else 0) * (if b = true then 1 else 0) := by
  cases a <;> cases b <;> simp

theorem sum_conjVal (M : ℕ) (inp : Fin M → Bool) :
    ∀ (k : ℕ) (c : Fin k → TermCircuit) (σ : (i : Fin k) → Fin (c i).numIn → Fin M) (S : ℕ),
      S = ∑ i, (c i).numHid →
      (∑ z : Fin S → Bool, if conjVal M k c σ inp (conjExt S z) then (1 : ZMod 2) else 0) =
        ∏ i, (c i).parity (fun j => inp (σ i j))
  | 0, c, σ, S, hS => by
    rw [Fin.sum_univ_zero] at hS
    subst hS
    simp [conjVal]
  | k + 1, c, σ, S, hS => by
    rw [Fin.sum_univ_succ] at hS
    subst hS
    rw [← Fintype.sum_equiv (Fin.appendEquiv (c 0).numHid (∑ i : Fin k, (c i.succ).numHid))
      (fun p => if conjVal M (k + 1) c σ inp (conjExt _ (Fin.append p.1 p.2)) then
        (1 : ZMod 2) else 0)
      (fun z => if conjVal M (k + 1) c σ inp (conjExt _ z) then (1 : ZMod 2) else 0)
      fun _ => rfl, Fintype.sum_prod_type]
    have key : ∀ (z0 : Fin (c 0).numHid → Bool)
        (z' : Fin (∑ i : Fin k, (c i.succ).numHid) → Bool),
        conjVal M (k + 1) c σ inp (conjExt _ (Fin.append z0 z')) =
          ((c 0).eval (fun j => inp (σ 0 j)) z0 &&
            conjVal M k (fun i => c i.succ) (fun i => σ i.succ) inp (conjExt _ z')) := by
      intro z0 z'
      rw [conjVal]
      congr 1
      · congr 1
        funext j
        have hj := j.isLt
        have hj' : (j : ℕ) < (c 0).numHid + ∑ i : Fin k, (c i.succ).numHid := by omega
        rw [conjExt, dif_pos hj', fin_append_lt z0 z' hj]
      · congr 1
        funext w
        unfold conjExt
        by_cases h2 : w < ∑ i : Fin k, (c i.succ).numHid
        · have h1 : (c 0).numHid + w < (c 0).numHid + ∑ i : Fin k, (c i.succ).numHid := by
            omega
          rw [dif_pos h1, dif_pos h2, fin_append_ge z0 z' (Nat.le_add_right _ _)]
          simp
        · have h1 : ¬ ((c 0).numHid + w < (c 0).numHid + ∑ i : Fin k, (c i.succ).numHid) := by
            omega
          rw [dif_neg h1, dif_neg h2]
    simp_rw [key, ite_and_mul]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_conjVal M inp k (fun i => c i.succ) (fun i => σ i.succ)
      (∑ i : Fin k, (c i.succ).numHid) rfl, Fin.prod_univ_succ]
    rfl

/-- Parity of the conjunction circuit: sum over the shared hidden bits `t` of the product of
the parities of the rewired sub-circuits. -/
theorem TermCircuit.conj_parity (N τ : ℕ) {k : ℕ} (c : Fin k → TermCircuit)
    (σ : (i : Fin k) → Fin (c i).numIn → Fin (N + τ)) (hc : ∀ i, (c i).WellFormed)
    (x : Fin N → Bool) :
    (TermCircuit.conj N τ c σ).parity x =
      ∑ t : Fin τ → Bool, ∏ i, (c i).parity (fun j => Fin.append x t (σ i j)) := by
  have h1 : (TermCircuit.conj N τ c σ).parity x =
      ∑ p : (Fin τ → Bool) × (Fin (∑ i, (c i).numHid) → Bool),
        (if (TermCircuit.conj N τ c σ).eval x (Fin.append p.1 p.2) then (1 : ZMod 2) else 0) := by
    unfold TermCircuit.parity
    exact Eq.symm (Fintype.sum_equiv (Fin.appendEquiv τ (∑ i, (c i).numHid)) _ _
      fun _ => rfl)
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp_rw [TermCircuit.conj_eval N τ c σ hc x t]
  exact sum_conjVal (N + τ) (Fin.append x t) k c σ _ rfl

end Superlinear.CompressionBridge
