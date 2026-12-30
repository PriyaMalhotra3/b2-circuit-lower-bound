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

public import Superlinear.CompressionBridge.S1S7TensorCompression
public import Superlinear.CompressionBridge.TermCircuitDefs

/-!
# Circuit Toolkit and Circuit-Backed `S1` Realizations (`compression.md §§1–2`)

Formalizes:
1. `TermCircuit` Boolean composition, flattening, and binary arithmetic/multiplexer gadgets.
2. Circuit-backed rational `S1` adaptive realization (`circuit_s1_adaptive_realization_eq16`),
   specializing to `six_site_circuit_realization_eq16` and `deg4_matrix_circuit_realization_eq17`.
3. Composable `TermCircuit` combinators (`composeTermList`, segment packing helpers).

The lane packing / restoration / `t`-block constructions (`compression.md §§3–8`) live in
`LaneBaseAndPacking`, `LaneRestoration`, and `LaneBlockCompression`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### §1: `TermCircuit` Combinators, Flattening, and Deterministic Circuit Gadgets -/

section TermCircuitToolkit

lemma list_getLastD_eq_getD_sub {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLastD d = l.getD (l.length - 1) d := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne'
      change (b :: bs).getLastD d = (a :: b :: bs).getD ((a :: b :: bs).length - 1) d
      rw [ih', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      simp

lemma evalTermGates_append (gs₁ gs₂ : List TermGate) (init : List Bool) :
    evalTermGates (gs₁ ++ gs₂) init = evalTermGates gs₂ (evalTermGates gs₁ init) := by
  simp only [evalTermGates, List.foldl_append]

lemma evalTermGates_getD_lt (gs : List TermGate) (init : List Bool) (k : ℕ)
    (hk : k < init.length) :
    (evalTermGates gs init).getD k false = init.getD k false := by
  induction gs generalizing init with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalTermGates, List.foldl_cons]
    have hlen : k < (init ++ [g.tt (init.getD g.in1 false) (init.getD g.in2 false)]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    change (evalTermGates gs _).getD k false = _
    rw [ih _ hlen, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hk]
    simp [List.getD_eq_getElem?_getD]

lemma evalTermGates_cons_step (g : TermGate) (gs : List TermGate) (init : List Bool) :
    (evalTermGates (gs ++ [g]) init).getD (init.length + gs.length) false =
      g.tt ((evalTermGates gs init).getD g.in1 false)
        ((evalTermGates gs init).getD g.in2 false) := by
  rw [evalTermGates_append]
  set w := evalTermGates gs init
  have hw : w.length = init.length + gs.length := evalTermGates_length gs init
  simp only [evalTermGates, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD, ← hw]
  rw [List.getElem?_append_right (le_refl w.length)]
  simp

/-- A list of `TermGate`s with well-formedness relative to `n₀` initial wires. -/
def GatesWF (n₀ : ℕ) (gs : List TermGate) : Prop :=
  ∀ i : ℕ, (hi : i < gs.length) → gs[i].in1 < n₀ + i ∧ gs[i].in2 < n₀ + i

lemma gatesWF_nil (n₀ : ℕ) : GatesWF n₀ [] := by
  intro i hi; cases hi

lemma gatesWF_append_one {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs) (g : TermGate)
    (h1 : g.in1 < n₀ + gs.length) (h2 : g.in2 < n₀ + gs.length) :
    GatesWF n₀ (gs ++ [g]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]
    exact hwf i hlt
  · have heq : i = gs.length := by omega
    subst heq
    rw [List.getElem_append_right (le_refl _)]
    simpa using ⟨h1, h2⟩

lemma gatesWF_concat {n₀ : ℕ} {gs₁ gs₂ : List TermGate}
    (h1 : GatesWF n₀ gs₁) (h2 : GatesWF (n₀ + gs₁.length) gs₂) :
    GatesWF n₀ (gs₁ ++ gs₂) := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases hlt : i < gs₁.length
  · rw [List.getElem_append_left hlt]
    exact h1 i hlt
  · have hge : gs₁.length ≤ i := by omega
    rw [List.getElem_append_right hge]
    have hsub : i - gs₁.length < gs₂.length := by omega
    have h := h2 (i - gs₁.length) hsub
    omega

/-- Semantic invariant linking `evalTermGates gs init` to an environment `env : ℕ → Bool`. -/
def EnvMatches (n₀ : ℕ) (gs : List TermGate) (init : List Bool) (env : ℕ → Bool) : Prop :=
  init.length = n₀ ∧
    ∀ k : ℕ, k < n₀ + gs.length → (evalTermGates gs init).getD k false = env k

lemma envMatches_init {n₀ : ℕ} {init : List Bool} {env : ℕ → Bool}
    (hlen : init.length = n₀) (h : ∀ k < n₀, init.getD k false = env k) :
    EnvMatches n₀ [] init env :=
  ⟨hlen, fun k hk => by simpa [evalTermGates] using h k hk⟩

lemma envMatches_emit {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (in1 in2 : ℕ) (tt : Bool → Bool → Bool)
    (h1 : in1 < n₀ + gs.length) (h2 : in2 < n₀ + gs.length) :
    let out := n₀ + gs.length
    let gs' := gs ++ [⟨in1, in2, tt⟩]
    let env' := Function.update env out (tt (env in1) (env in2))
    EnvMatches n₀ gs' init env' := by
  intro out gs' env'
  refine ⟨hm.1, fun k hk => ?_⟩
  simp only [gs', List.length_append, List.length_singleton] at hk
  by_cases hlt : k < n₀ + gs.length
  · rw [evalTermGates_append]
    rw [evalTermGates_getD_lt _ _ k (by rw [evalTermGates_length, hm.1]; omega)]
    have hne : k ≠ out := by dsimp only [out]; omega
    rw [hm.2 k hlt]
    simp [env', hne]
  · have heq : k = out := by dsimp only [out]; omega
    subst heq
    dsimp only [out]
    have hstep := evalTermGates_cons_step ⟨in1, in2, tt⟩ gs init
    rw [hm.1] at hstep
    rw [hstep, hm.2 in1 h1, hm.2 in2 h2]
    simp [env', out]

/-- Relocate a `TermCircuit` `c` into a larger wire space starting at `n₀ + gs.length`. -/
def relocateGates (c : TermCircuit) (inMap : Fin c.numIn → ℕ)
    (hidOff gateOff : ℕ) : List TermGate :=
  c.gates.map fun g =>
    let mapW : ℕ → ℕ := fun w =>
      if hw1 : w < c.numIn then inMap ⟨w, hw1⟩
      else if w < c.numIn + c.numHid then hidOff + (w - c.numIn)
      else gateOff + (w - (c.numIn + c.numHid))
    ⟨mapW g.in1, mapW g.in2, g.tt⟩

lemma relocateGates_length (c : TermCircuit) (inMap : Fin c.numIn → ℕ) (hidOff gateOff : ℕ) :
    (relocateGates c inMap hidOff gateOff).length = c.gates.length := by
  simp [relocateGates]

lemma relocateGates_wf {n₀ : ℕ} {gs : List TermGate} (c : TermCircuit) (hwf : c.WellFormed)
    (inMap : Fin c.numIn → ℕ) (hin : ∀ i, inMap i < n₀ + gs.length)
    (hidOff : ℕ) (hhid : hidOff + c.numHid ≤ n₀ + gs.length) :
    GatesWF (n₀ + gs.length) (relocateGates c inMap hidOff (n₀ + gs.length)) := by
  intro i hi
  rw [relocateGates_length] at hi
  simp only [relocateGates, List.getElem_map]
  have hgi := hwf.2 i hi
  have hmap : ∀ w, w < c.numIn + c.numHid + i →
      (if hw1 : w < c.numIn then inMap ⟨w, hw1⟩
       else if hw2 : w < c.numIn + c.numHid then hidOff + (w - c.numIn)
       else n₀ + gs.length + (w - (c.numIn + c.numHid))) < n₀ + gs.length + i := by
    intro w hw
    split_ifs with h1 h2
    · exact lt_of_lt_of_le (hin ⟨w, h1⟩) (Nat.le_add_right _ _)
    · omega
    · omega
  exact ⟨hmap _ hgi.1, hmap _ hgi.2⟩

lemma evalTermGates_relocate {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (c : TermCircuit) (hwf : c.WellFormed)
    (inMap : Fin c.numIn → ℕ) (hin : ∀ i, inMap i < n₀ + gs.length)
    (hidOff : ℕ) (hhid : hidOff + c.numHid ≤ n₀ + gs.length) :
    let gateOff := n₀ + gs.length
    let xIn : Fin c.numIn → Bool := fun i => env (inMap i)
    let zHid : Fin c.numHid → Bool := fun j => env (hidOff + j.val)
    let initC := List.ofFn xIn ++ List.ofFn zHid
    let rgs := relocateGates c inMap hidOff gateOff
    (∀ k : ℕ, k < c.gates.length →
      (evalTermGates (gs ++ rgs) init).getD (gateOff + k) false =
        (evalTermGates c.gates initC).getD (c.numIn + c.numHid + k) false) ∧
    (evalTermGates (gs ++ rgs) init).getD (gateOff + c.gates.length - 1) false =
      c.eval xIn zHid := by
  intro gateOff xIn zHid initC rgs
  have hinitC_len : initC.length = c.numIn + c.numHid := by
    simp [initC]
  have hbase : ∀ k : ℕ, k < c.numIn + c.numHid →
      (evalTermGates c.gates initC).getD k false =
        if hk1 : k < c.numIn then env (inMap ⟨k, hk1⟩)
        else env (hidOff + (k - c.numIn)) := by
    intro k hk
    rw [evalTermGates_getD_lt _ _ k (by rw [hinitC_len]; exact hk)]
    simp only [initC, List.getD_eq_getElem?_getD]
    by_cases hk1 : k < c.numIn
    · rw [dif_pos hk1, List.getElem?_append_left (by simp [hk1])]
      simp [xIn, hk1]
    · have hk2 : k - c.numIn < c.numHid := by omega
      rw [dif_neg hk1, List.getElem?_append_right (by simp; omega)]
      simp [zHid, hk2]
  have hmain : ∀ m : ℕ, m ≤ c.gates.length →
      ∀ k : ℕ, k < m →
        (evalTermGates (gs ++ rgs.take m) init).getD (gateOff + k) false =
          (evalTermGates (c.gates.take m) initC).getD (c.numIn + c.numHid + k) false := by
    intro m
    induction m with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm_le k hk
      have htake_r : rgs.take (m + 1) =
          rgs.take m ++ [rgs[m]'(by rw [relocateGates_length]; omega)] :=
        List.take_succ_eq_append_getElem (by rw [relocateGates_length]; omega)
      have htake_c : c.gates.take (m + 1) = c.gates.take m ++ [c.gates[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      by_cases hklt : k < m
      · conv_lhs => rw [htake_r, ← List.append_assoc, evalTermGates_append]
        have hgr := evalTermGates_getD_lt
          [rgs[m]'(by rw [relocateGates_length]; omega)]
          (evalTermGates (gs ++ rgs.take m) init) (gateOff + k) (by
            rw [evalTermGates_length, hm.1, List.length_append, List.length_take]
            rw [relocateGates_length, min_eq_left (by omega)]
            dsimp only [gateOff]; omega)
        conv_lhs => rw [hgr]
        conv_rhs => rw [htake_c, evalTermGates_append]
        have hgc := evalTermGates_getD_lt [c.gates[m]'(by omega)]
          (evalTermGates (c.gates.take m) initC) (c.numIn + c.numHid + k) (by
            rw [evalTermGates_length, hinitC_len, List.length_take,
              min_eq_left (by omega)]
            omega)
        conv_rhs => rw [hgc]
        exact ih (by omega) k hklt
      · obtain rfl : k = m := by omega
        rw [htake_r, ← List.append_assoc, htake_c]
        have hlen_r : (gs ++ rgs.take k).length = gs.length + k := by
          rw [List.length_append, List.length_take, relocateGates_length, min_eq_left (by omega)]
        have hlen_c : (c.gates.take k).length = k := by
          rw [List.length_take, min_eq_left (by omega)]
        have hstep_r := evalTermGates_cons_step
          (rgs[k]'(by rw [relocateGates_length]; omega)) (gs ++ rgs.take k) init
        have hstep_c := evalTermGates_cons_step (c.gates[k]'(by omega)) (c.gates.take k) initC
        have hadd : init.length + (gs ++ rgs.take k).length = gateOff + k := by
          rw [hm.1, hlen_r]; dsimp only [gateOff]; omega
        rw [hadd] at hstep_r
        have hadd_c : initC.length + (c.gates.take k).length = c.numIn + c.numHid + k := by
          rw [hinitC_len, hlen_c]
        rw [hadd_c] at hstep_c
        rw [hstep_r, hstep_c]
        have hk_lt : k < c.gates.length := by omega
        have hgm := hwf.2 k hk_lt
        have hrgs_k : rgs[k]'(by rw [relocateGates_length]; omega) =
            let mapW : ℕ → ℕ := fun w =>
              if hw1 : w < c.numIn then inMap ⟨w, hw1⟩
              else if w < c.numIn + c.numHid then hidOff + (w - c.numIn)
              else gateOff + (w - (c.numIn + c.numHid))
            ⟨mapW c.gates[k].in1, mapW c.gates[k].in2, c.gates[k].tt⟩ := by
          simp [rgs, relocateGates]
        rw [hrgs_k]
        dsimp only
        have harg : ∀ w, w < c.numIn + c.numHid + k →
            (evalTermGates (gs ++ rgs.take k) init).getD
              (if hw1 : w < c.numIn then inMap ⟨w, hw1⟩
               else if w < c.numIn + c.numHid then hidOff + (w - c.numIn)
               else gateOff + (w - (c.numIn + c.numHid))) false =
              (evalTermGates (c.gates.take k) initC).getD w false := by
          intro w hw
          split_ifs with h1 h2
          · rw [evalTermGates_append]
            have hgr := evalTermGates_getD_lt (rgs.take k) (evalTermGates gs init) (inMap ⟨w, h1⟩)
              (by rw [evalTermGates_length, hm.1]; exact hin ⟨w, h1⟩)
            rw [hgr, hm.2 _ (hin ⟨w, h1⟩)]
            have hgc := evalTermGates_getD_lt (c.gates.take k) initC w (by rw [hinitC_len]; omega)
            rw [hgc]
            have hb := hbase w (by omega)
            rw [evalTermGates_getD_lt c.gates initC w (by rw [hinitC_len]; omega), dif_pos h1] at hb
            exact hb.symm
          · have hlt_go : hidOff + (w - c.numIn) < gateOff := by dsimp only [gateOff]; omega
            rw [evalTermGates_append]
            have hgr := evalTermGates_getD_lt (rgs.take k) (evalTermGates gs init)
              (hidOff + (w - c.numIn)) (by rw [evalTermGates_length, hm.1]; exact hlt_go)
            rw [hgr, hm.2 _ hlt_go]
            have hgc := evalTermGates_getD_lt (c.gates.take k) initC w (by rw [hinitC_len]; omega)
            rw [hgc]
            have hb := hbase w (by omega)
            rw [evalTermGates_getD_lt c.gates initC w (by rw [hinitC_len]; omega), dif_neg h1] at hb
            exact hb.symm
          · have heq := ih (by omega) (w - (c.numIn + c.numHid)) (by omega)
            have haddw : c.numIn + c.numHid + (w - (c.numIn + c.numHid)) = w := by omega
            rwa [haddw] at heq
        rw [harg _ hgm.1, harg _ hgm.2]
  have hfull := hmain c.gates.length (le_refl _)
  have htake_rgs : rgs.take c.gates.length = rgs := by
    rw [← relocateGates_length c inMap hidOff gateOff, List.take_length]
  rw [htake_rgs, List.take_length] at hfull
  refine ⟨hfull, ?_⟩
  have hpos := hwf.1
  have heq := hfull (c.gates.length - 1) (by omega)
  have hsub1 : gateOff + c.gates.length - 1 = gateOff + (c.gates.length - 1) := by omega
  have hsub2 : c.numIn + c.numHid + (c.gates.length - 1) =
      (evalTermGates c.gates initC).length - 1 := by
    rw [evalTermGates_length, hinitC_len]; omega
  rw [hsub1, heq, hsub2]
  simp only [TermCircuit.eval]
  change (evalTermGates c.gates initC).getD ((evalTermGates c.gates initC).length - 1) false =
    (evalTermGates c.gates initC).getLastD false
  have hne : evalTermGates c.gates initC ≠ [] := by
    intro hnil
    have hlen := evalTermGates_length c.gates initC
    rw [hnil, hinitC_len, List.length_nil] at hlen
    omega
  rw [list_getLastD_eq_getD_sub _ _ hne]

/-- Combined item for flattening: a `TermCircuit` paired with its external wire mapping into
`Fin (newNumIn + localVarBits)`. -/
abbrev FlattenItem (newNumIn localVarBits : ℕ) : Type :=
  Σ c : TermCircuit, Fin c.numIn → Fin (newNumIn + localVarBits)

/-- Helper accumulating relocated subcircuits, hidden-bit offsets, and output wire indices. -/
def flattenRelocateAux (newNumIn localVarBits : ℕ) :
    (items : List (FlattenItem newNumIn localVarBits)) →
    (hidOff gateOff : ℕ) → (List TermGate × List ℕ)
  | [], _, _ => ([], [])
  | ⟨c, inMap⟩ :: rest, hidOff, gateOff =>
    let rgs := relocateGates c (fun i => (inMap i).val) hidOff gateOff
    let outW := gateOff + c.gates.length - 1
    let (restGs, restOuts) := flattenRelocateAux newNumIn localVarBits rest
      (hidOff + c.numHid) (gateOff + c.gates.length)
    (rgs ++ restGs, outW :: restOuts)

/-- Chain `AND` gates over a nonempty list of wire indices starting at `gateOff`. -/
def andChainAux (gateOff : ℕ) (acc : ℕ) : List ℕ → List TermGate
  | [] => []
  | w :: ws => ⟨acc, w, and⟩ :: andChainAux (gateOff + 1) gateOff ws

/-- Flatten a nonempty list of `TermCircuit`s with `localVarBits` shared hidden variables into
one well-formed `TermCircuit` whose `parity` sums `localVarBits` over the product of item
parities. -/
def flattenTermCircuits (newNumIn localVarBits : ℕ)
    (items : List (FlattenItem newNumIn localVarBits)) : TermCircuit :=
  let sumHid := (items.map (fun it => it.1.numHid)).sum
  let n₀ := newNumIn + localVarBits + sumHid
  let (relGs, outs) := flattenRelocateAux newNumIn localVarBits items (newNumIn + localVarBits) n₀
  let chainGs := match outs with
    | [] => [⟨0, 0, fun _ _ => true⟩]
    | o :: os => andChainAux (n₀ + relGs.length) o os
  { numIn := newNumIn
    numHid := localVarBits + sumHid
    gates := relGs ++ chainGs }

lemma flattenRelocateAux_outs_length (newNumIn localVarBits : ℕ)
    (items : List (FlattenItem newNumIn localVarBits)) (hidOff gateOff : ℕ) :
    (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).2.length = items.length := by
  induction items generalizing hidOff gateOff with
  | nil => dsimp only [flattenRelocateAux]; simp
  | cons it rest ih =>
    rcases it with ⟨c, inMap⟩
    dsimp only [flattenRelocateAux]
    simp only [List.length_cons]
    rw [ih]

lemma flattenRelocateAux_gs_length (newNumIn localVarBits : ℕ)
    (items : List (FlattenItem newNumIn localVarBits)) (hidOff gateOff : ℕ) :
    (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).1.length =
      (items.map (fun it => it.1.gates.length)).sum := by
  induction items generalizing hidOff gateOff with
  | nil => dsimp only [flattenRelocateAux]; simp
  | cons it rest ih =>
    rcases it with ⟨c, inMap⟩
    dsimp only [flattenRelocateAux]
    simp only [List.length_append, relocateGates_length, List.map_cons, List.sum_cons]
    rw [ih]

lemma flattenRelocateAux_wf (newNumIn localVarBits : ℕ)
    (items : List (FlattenItem newNumIn localVarBits))
    (hitems : ∀ it ∈ items, it.1.WellFormed)
    (hidOff gateOff : ℕ) (hhid : hidOff + (items.map (fun it => it.1.numHid)).sum ≤ gateOff)
    (hvar : newNumIn + localVarBits ≤ gateOff) :
    GatesWF gateOff (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).1 ∧
    ∀ w ∈ (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).2,
      w < gateOff + (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).1.length := by
  induction items generalizing hidOff gateOff with
  | nil =>
    dsimp only [flattenRelocateAux]
    exact ⟨gatesWF_nil _, fun _ h => by cases h⟩
  | cons it rest ih =>
    rcases it with ⟨c, inMap⟩
    have hc : c.WellFormed := hitems ⟨c, inMap⟩ (by simp)
    simp only [List.map_cons, List.sum_cons] at hhid
    have h1 : GatesWF gateOff
        (relocateGates c (fun i => (inMap i).val) hidOff gateOff) := by
      have := relocateGates_wf (n₀ := gateOff) (gs := []) c hc (fun i => (inMap i).val)
        (fun i => lt_of_lt_of_le (inMap i).isLt hvar) hidOff (by omega)
      simpa using this
    have hlen1 : (relocateGates c (fun i => (inMap i).val) hidOff gateOff).length =
        c.gates.length := relocateGates_length _ _ _ _
    obtain ⟨h2, houts⟩ := ih (fun it' h => hitems it' (by simp [h]))
      (hidOff + c.numHid) (gateOff + c.gates.length) (by omega) (by omega)
    dsimp only [flattenRelocateAux]
    refine ⟨gatesWF_concat h1 (by rwa [hlen1]), ?_⟩
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · have hpos := hc.1
      simp only [List.length_append, hlen1]
      omega
    · have hw' := houts w hw
      simp only [List.length_append, hlen1]
      omega

lemma andChainAux_length (gateOff acc : ℕ) (ws : List ℕ) :
    (andChainAux gateOff acc ws).length = ws.length := by
  induction ws generalizing gateOff acc with
  | nil => dsimp only [andChainAux]; rfl
  | cons w ws ih => dsimp only [andChainAux]; simp [ih]

lemma andChainAux_wf (gateOff acc : ℕ) (ws : List ℕ)
    (hacc : acc < gateOff) (hws : ∀ w ∈ ws, w < gateOff) :
    GatesWF gateOff (andChainAux gateOff acc ws) := by
  induction ws generalizing gateOff acc with
  | nil => exact gatesWF_nil _
  | cons w ws ih =>
    intro i hi
    dsimp only [andChainAux] at hi
    simp only [List.length_cons] at hi
    cases i with
    | zero =>
      dsimp only [andChainAux]
      simp only [List.getElem_cons_zero]
      exact ⟨hacc, hws w (by simp)⟩
    | succ i =>
      dsimp only [andChainAux]
      simp only [List.getElem_cons_succ]
      have hsub := ih (gateOff + 1) gateOff (by omega) (fun w' hw' => by
        have := hws w' (by simp [hw'])
        omega) i (by omega)
      omega

lemma flattenTermCircuits_wf (newNumIn localVarBits : ℕ)
    (items : List (FlattenItem newNumIn localVarBits))
    (hne : items ≠ []) (hitems : ∀ it ∈ items, it.1.WellFormed) :
    (flattenTermCircuits newNumIn localVarBits items).WellFormed := by
  dsimp only [flattenTermCircuits]
  set sumHid := (items.map (fun it => it.1.numHid)).sum
  set n₀ := newNumIn + localVarBits + sumHid
  have haux := flattenRelocateAux_wf newNumIn localVarBits items hitems
    (newNumIn + localVarBits) n₀ (by dsimp only [n₀]; omega) (by dsimp only [n₀]; omega)
  rcases haux with ⟨hwf_rel, houts⟩
  have houts_len : (flattenRelocateAux newNumIn localVarBits items
      (newNumIn + localVarBits) n₀).2.length = items.length :=
    flattenRelocateAux_outs_length _ _ _ _ _
  cases houts_eq : (flattenRelocateAux newNumIn localVarBits items
      (newNumIn + localVarBits) n₀).2 with
  | nil =>
    exfalso
    rw [houts_eq] at houts_len
    exact hne (List.eq_nil_of_length_eq_zero houts_len.symm)
  | cons o os =>
    have hwf_chain : GatesWF (n₀ + (flattenRelocateAux newNumIn localVarBits items
        (newNumIn + localVarBits) n₀).1.length)
        (andChainAux (n₀ + (flattenRelocateAux newNumIn localVarBits items
          (newNumIn + localVarBits) n₀).1.length) o os) :=
      andChainAux_wf _ o os (houts o (by rw [houts_eq]; simp))
        (fun w hw => houts w (by rw [houts_eq]; simp [hw]))
    have hwf_all := gatesWF_concat hwf_rel hwf_chain
    refine ⟨?_, fun i hi => ?_⟩
    · have hpos : 0 < (flattenRelocateAux newNumIn localVarBits items
          (newNumIn + localVarBits) n₀).1.length := by
        rw [flattenRelocateAux_gs_length]
        cases items with
        | nil => exact absurd rfl hne
        | cons it _ =>
          simp only [List.map_cons, List.sum_cons]
          have := (hitems it (by simp)).1
          omega
      simp only [List.length_append]
      omega
    · have hwf_i := hwf_all i hi
      dsimp only
      exact ⟨by omega, by omega⟩

lemma flattenTermCircuits_gates_le (newNumIn localVarBits : ℕ)
    (items : List (FlattenItem newNumIn localVarBits)) (hne : items ≠ []) :
    (flattenTermCircuits newNumIn localVarBits items).gates.length =
      (items.map (fun it => it.1.gates.length)).sum + (items.length - 1) := by
  dsimp only [flattenTermCircuits]
  set sumHid := (items.map (fun it => it.1.numHid)).sum
  set n₀ := newNumIn + localVarBits + sumHid
  have hrel := flattenRelocateAux_gs_length newNumIn localVarBits items
    (newNumIn + localVarBits) n₀
  have houts_len : (flattenRelocateAux newNumIn localVarBits items
      (newNumIn + localVarBits) n₀).2.length = items.length :=
    flattenRelocateAux_outs_length _ _ _ _ _
  cases houts_eq : (flattenRelocateAux newNumIn localVarBits items
      (newNumIn + localVarBits) n₀).2 with
  | nil =>
    exfalso
    rw [houts_eq] at houts_len
    exact hne (List.eq_nil_of_length_eq_zero houts_len.symm)
  | cons o os =>
    rw [houts_eq, List.length_cons] at houts_len
    simp only [List.length_append, hrel, andChainAux_length]
    omega

private lemma evalTermGates_getLastD_eq {gs : List TermGate} {init : List Bool}
    (hne : 0 < init.length + gs.length) :
    (evalTermGates gs init).getLastD false =
      (evalTermGates gs init).getD (init.length + gs.length - 1) false := by
  have hlen : (evalTermGates gs init).length = init.length + gs.length :=
    evalTermGates_length gs init
  have hne_list : evalTermGates gs init ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen; omega
  rw [list_getLastD_eq_getD_sub _ _ hne_list, hlen]

private lemma evalTermGates_andChain {n₀ : ℕ} {gs : List TermGate} {init : List Bool}
    {env : ℕ → Bool} (hm : EnvMatches n₀ gs init env)
    (acc : ℕ) (ws : List ℕ) (hacc : acc < n₀ + gs.length)
    (hws : ∀ w ∈ ws, w < n₀ + gs.length)
    (hlast : ws = [] → 0 < n₀ + gs.length ∧ acc = n₀ + gs.length - 1) :
    (evalTermGates (gs ++ andChainAux (n₀ + gs.length) acc ws) init).getLastD false =
      ws.foldl (fun b w => b && env w) (env acc) := by
  induction ws generalizing gs env acc with
  | nil =>
    obtain ⟨hpos, rfl⟩ := hlast rfl
    dsimp only [andChainAux]
    simp only [List.append_nil, List.foldl_nil]
    rw [evalTermGates_getLastD_eq (by rw [hm.1]; exact hpos), hm.1]
    exact hm.2 (n₀ + gs.length - 1) (by omega)
  | cons w ws ih =>
    dsimp only [andChainAux]
    simp only [List.foldl_cons]
    have h1 : acc < n₀ + gs.length := hacc
    have h2 : w < n₀ + gs.length := hws w (by simp)
    have hm' := envMatches_emit hm acc w and h1 h2
    have hgs : gs ++ TermGate.mk acc w and ::
          andChainAux (n₀ + gs.length + 1) (n₀ + gs.length) ws =
        (gs ++ [TermGate.mk acc w and]) ++
          andChainAux (n₀ + (gs ++ [TermGate.mk acc w and]).length) (n₀ + gs.length) ws := by
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append,
        List.nil_append, ← Nat.add_assoc]
    rw [hgs]
    have hstep := ih hm' (n₀ + gs.length)
      (by simp only [List.length_append, List.length_singleton]; omega)
      (fun w' hw' => by
        simp only [List.length_append, List.length_singleton]
        have := hws w' (by simp [hw'])
        omega)
      (fun _ => by
        simp only [List.length_append, List.length_singleton]
        exact ⟨by omega, by omega⟩)
    rw [hstep]
    have hupd : Function.update env (n₀ + gs.length) (env acc && env w) (n₀ + gs.length) =
        (env acc && env w) := Function.update_self _ _ _
    have hfold : ∀ (l : List ℕ) (b : Bool),
        (∀ x ∈ l, x < n₀ + gs.length) →
        l.foldl (fun b x => b && Function.update env (n₀ + gs.length) (env acc && env w) x) b =
          l.foldl (fun b x => b && env x) b := by
      intro l b hl
      induction l generalizing b with
      | nil => rfl
      | cons x xs ihx =>
        simp only [List.foldl_cons]
        have hx : x ≠ n₀ + gs.length := by
          have := hl x (by simp); omega
        rw [Function.update_of_ne hx]
        exact ihx _ (fun y hy => hl y (by simp [hy]))
    rw [hupd]
    exact hfold ws _ (fun x hx => hws x (by simp [hx]))

/-- Combined evaluation of `flattenRelocateAux`: appends relocated gates, returns output wires
evaluating to each item's `TermCircuit.eval` under the concatenated hidden slices. -/
lemma flattenRelocateAux_eval (newNumIn localVarBits sumHid : ℕ)
    (items : List (FlattenItem newNumIn localVarBits))
    (hitems : ∀ it ∈ items, it.1.WellFormed)
    (xIn : Fin newNumIn → Bool) (y : Fin localVarBits → Bool)
    (zRest : List Bool) (hzLen : zRest.length = sumHid)
    (gs : List TermGate) (init : List Bool) (env : ℕ → Bool)
    (hm : EnvMatches (newNumIn + localVarBits + sumHid) gs init env)
    (hidOff : ℕ) (hhid : newNumIn + localVarBits ≤ hidOff)
    (hhid_end : hidOff + (items.map (fun it => it.1.numHid)).sum ≤
      newNumIn + localVarBits + sumHid)
    (hvar : ∀ i : Fin (newNumIn + localVarBits), env i.val =
      if h : i.val < newNumIn then xIn ⟨i.val, h⟩ else y ⟨i.val - newNumIn, by omega⟩)
    (hz : ∀ k : ℕ, (hk : k < sumHid) →
      env (newNumIn + localVarBits + k) = zRest.getD k false) :
    let n₀ := newNumIn + localVarBits + sumHid
    let gateOff := n₀ + gs.length
    ∃ env',
      EnvMatches n₀ (gs ++ (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).1)
        init env' ∧
      (∀ k < gateOff, env' k = env k) ∧
      (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).2.length = items.length ∧
      (∀ w ∈ (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).2,
        w < gateOff + (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).1.length) ∧
      (items ≠ [] → (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).2 ≠ [] ∧
        (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).2.getLastD 0 =
          gateOff + (flattenRelocateAux newNumIn localVarBits items hidOff gateOff).1.length - 1) ∧
      ∀ (r : ℕ) (hr : r < items.length),
        let it := items[r]
        let prevHid := ((items.take r).map (fun x => x.1.numHid)).sum
        let zItem : Fin it.1.numHid → Bool := fun j =>
          zRest.getD (hidOff - (newNumIn + localVarBits) + prevHid + j.val) false
        env' ((flattenRelocateAux newNumIn localVarBits items hidOff gateOff).2[r]'(by
          rw [flattenRelocateAux_outs_length]; exact hr)) =
          it.1.eval (fun i =>
            let idx := (it.2 i).val
            if h : idx < newNumIn then xIn ⟨idx, h⟩ else y ⟨idx - newNumIn, by omega⟩) zItem := by
  induction items generalizing gs env hidOff with
  | nil =>
    intro n₀ gateOff
    dsimp only [flattenRelocateAux]
    refine ⟨env, by simpa using hm, fun _ _ => rfl, rfl, ?_, ?_, ?_⟩
    · intro _ hw; cases hw
    · intro hne; exact absurd rfl hne
    · intro _ hr; simp at hr
  | cons it rest ih =>
    intro n₀ gateOff
    rcases it with ⟨c, inMap⟩
    have hc : c.WellFormed := hitems ⟨c, inMap⟩ (by simp)
    have hrest : ∀ it' ∈ rest, it'.1.WellFormed := fun it' h => hitems it' (by simp [h])
    simp only [List.map_cons, List.sum_cons] at hhid_end
    let rgs₁ := relocateGates c (fun i => (inMap i).val) hidOff gateOff
    let outW := gateOff + c.gates.length - 1
    have hrel1 := evalTermGates_relocate hm c hc (fun i => (inMap i).val)
      (fun i => lt_of_lt_of_le (inMap i).isLt
        (by have hgo : gateOff = n₀ + gs.length := rfl; omega))
      hidOff (by have hgo : gateOff = n₀ + gs.length := rfl; omega)
    let env₁ : ℕ → Bool := fun k =>
      if k < gateOff then env k else (evalTermGates (gs ++ rgs₁) init).getD k false
    have hm₁ : EnvMatches n₀ (gs ++ rgs₁) init env₁ := by
      refine ⟨hm.1, fun k hk => ?_⟩
      dsimp only [env₁]
      split_ifs with hlt
      · rw [evalTermGates_append, evalTermGates_getD_lt _ _ k
          (by rw [evalTermGates_length, hm.1]; exact hlt)]
        exact hm.2 k hlt
      · rfl
    have hlen1 : rgs₁.length = c.gates.length := relocateGates_length _ _ _ _
    have hprev1 : ∀ k < gateOff, env₁ k = env k := fun k hk => by simp [env₁, hk]
    have hvar₁ : ∀ i : Fin (newNumIn + localVarBits), env₁ i.val =
        if h : i.val < newNumIn then xIn ⟨i.val, h⟩ else y ⟨i.val - newNumIn, by omega⟩ :=
      fun i => (hprev1 i.val (by dsimp only [gateOff, n₀]; omega)).trans (hvar i)
    have hz₁ : ∀ k : ℕ, (hk : k < sumHid) →
        env₁ (newNumIn + localVarBits + k) = zRest.getD k false :=
      fun k hk => (hprev1 _ (by dsimp only [gateOff, n₀]; omega)).trans (hz k hk)
    have hgateOff_next : n₀ + (gs ++ rgs₁).length = gateOff + c.gates.length := by
      rw [List.length_append, hlen1]; dsimp only [gateOff]; omega
    obtain ⟨env', hm', hprev', hlen_outs, hmem_outs, hne_outs, heval_outs⟩ :=
      ih hrest (gs ++ rgs₁) env₁ hm₁ (hidOff + c.numHid) (by omega) (by omega) hvar₁ hz₁
    have heq_frel : flattenRelocateAux newNumIn localVarBits rest (hidOff + c.numHid)
          (n₀ + (gs ++ rgs₁).length) =
        flattenRelocateAux newNumIn localVarBits rest (hidOff + c.numHid)
          (gateOff + c.gates.length) := by
      rw [hgateOff_next]
    rw [hgateOff_next] at hm' hprev'
    rw [heq_frel] at hlen_outs hmem_outs hne_outs
    dsimp only [flattenRelocateAux]
    refine ⟨env', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [List.append_assoc] using hm'
    · intro k hk
      exact (hprev' k (by omega)).trans (hprev1 k hk)
    · simp [hlen_outs]
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · have := hc.1
        simp only [List.length_append, relocateGates_length]
        omega
      · have hw_lt := hmem_outs w hw
        rw [hgateOff_next] at hw_lt
        rw [List.length_append, relocateGates_length]
        have hgo : gateOff = n₀ + gs.length := rfl
        omega
    · intro _
      by_cases hnil : rest = []
      · subst hnil
        dsimp only [flattenRelocateAux] at hlen_outs ⊢
        refine ⟨by simp, ?_⟩
        simp only [List.getLastD, List.length_append, List.length_nil, Nat.add_zero,
          List.getLast_singleton]
        rw [relocateGates_length]
      · obtain ⟨hne_r, hlast_r⟩ := hne_outs hnil
        have hlen_r : (flattenRelocateAux newNumIn localVarBits rest (hidOff + c.numHid)
            (gateOff + c.gates.length)).2 ≠ [] := hne_r
        refine ⟨by simp, ?_⟩
        have hld : (outW :: (flattenRelocateAux newNumIn localVarBits rest (hidOff + c.numHid)
            (gateOff + c.gates.length)).2).getLastD 0 =
            (flattenRelocateAux newNumIn localVarBits rest (hidOff + c.numHid)
              (gateOff + c.gates.length)).2.getLastD 0 := by
          rw [list_getLastD_eq_getD_sub _ _ (List.cons_ne_nil _ _),
            list_getLastD_eq_getD_sub _ _ hlen_r]
          cases hrest_l : (flattenRelocateAux newNumIn localVarBits rest (hidOff + c.numHid)
              (gateOff + c.gates.length)).2 with
          | nil => exact absurd hrest_l hlen_r
          | cons a as =>
            simp only [List.length_cons, Nat.add_sub_cancel]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
            simp
        rw [hld, hlast_r, ← heq_frel, List.length_append, List.length_append, hlen1]
        dsimp only [n₀, gateOff]
        omega
    · intro r hr
      cases r with
      | zero =>
        change env' outW = _
        have hout_lt : outW < gateOff + c.gates.length := by
          have := hc.1; dsimp only [outW]; omega
        rw [hprev' outW hout_lt]
        have hout_ge : ¬ (outW < gateOff) := by
          have := hc.1; dsimp only [outW]; omega
        simp only [env₁, hout_ge, ↓reduceIte]
        have hrel_eval := hrel1.2
        have hadd_eq : outW = gateOff + c.gates.length - 1 := rfl
        rw [← hadd_eq] at hrel_eval
        rw [hrel_eval]
        congr 1
        · funext i
          rw [hvar (inMap i)]
          rfl
        · funext j
          have hj_lt : (hidOff - (newNumIn + localVarBits)) + j.val < sumHid := by omega
          have heq_idx : hidOff + j.val =
              newNumIn + localVarBits + (hidOff - (newNumIn + localVarBits) + j.val) := by omega
          rw [heq_idx, hz _ hj_lt]
          simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      | succ r =>
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
        have hsub := heval_outs r (Nat.lt_of_succ_lt_succ hr)
        dsimp only at hsub ⊢
        have hstep1 : ((outW :: (flattenRelocateAux newNumIn localVarBits rest (hidOff + c.numHid)
              (gateOff + c.gates.length)).2)[r + 1]'(by
                simp only [List.length_cons, flattenRelocateAux_outs_length]
                exact hr)) =
            (flattenRelocateAux newNumIn localVarBits rest (hidOff + c.numHid)
              (n₀ + (gs ++ rgs₁).length)).2[r]'(by
                rw [flattenRelocateAux_outs_length]; exact Nat.lt_of_succ_lt_succ hr) := by
          simp only [List.getElem_cons_succ]
          congr 2
          exact heq_frel.symm
        change env' ((outW :: (flattenRelocateAux newNumIn localVarBits rest (hidOff + c.numHid)
            (gateOff + c.gates.length)).2)[r + 1]'(by
              simp only [List.length_cons, flattenRelocateAux_outs_length]
              exact hr)) = _
        rw [hstep1, hsub]
        congr 1
        funext j
        have heq_idx : hidOff + c.numHid - (newNumIn + localVarBits) +
            ((rest.take r).map (fun x => x.1.numHid)).sum + j.val =
            hidOff - (newNumIn + localVarBits) +
              (c.numHid + ((rest.take r).map (fun x => x.1.numHid)).sum) + j.val := by omega
        rw [heq_idx]

/-- Helper to extract the `r`-th hidden-bit slice from a flat hidden vector. -/
def extractItemHid {newNumIn localVarBits : ℕ}
    (items : List (FlattenItem newNumIn localVarBits))
    (zRest : Fin (items.map (fun it => it.1.numHid)).sum → Bool)
    (r : Fin items.length) : Fin (items[r].1.numHid) → Bool :=
  fun j =>
    let prev := ((items.take r.val).map (fun it => it.1.numHid)).sum
    have hlt : prev + j.val < (items.map (fun it => it.1.numHid)).sum := by
      have hsplit : items = items.take r.val ++ items[r.val] :: items.drop (r.val + 1) := by
        simp
      have hsum : (items.map (fun it => it.1.numHid)).sum =
          prev + items[r.val].1.numHid +
            ((items.drop (r.val + 1)).map (fun it => it.1.numHid)).sum := by
        conv_lhs => rw [hsplit]
        simp only [prev, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          Nat.add_assoc]
      have hj : j.val < items[r.val].1.numHid := j.isLt
      omega
    zRest ⟨prev + j.val, hlt⟩

/-- Helper to flatten `(r : Fin items.length) → Fin items[r].1.numHid → Bool` into a list. -/
def packItemsHidList {newNumIn localVarBits : ℕ} :
    (items : List (FlattenItem newNumIn localVarBits)) →
    ((r : Fin items.length) → Fin (items[r].1.numHid) → Bool) → List Bool
  | [], _ => []
  | it :: rest, zs =>
    List.ofFn (zs ⟨0, by simp⟩) ++
      packItemsHidList rest (fun r => zs ⟨r.val + 1, by simp [r.isLt]⟩)

lemma packItemsHidList_length {newNumIn localVarBits : ℕ}
    (items : List (FlattenItem newNumIn localVarBits))
    (zs : (r : Fin items.length) → Fin (items[r].1.numHid) → Bool) :
    (packItemsHidList items zs).length = (items.map (fun it => it.1.numHid)).sum := by
  induction items with
  | nil => dsimp only [packItemsHidList]; simp
  | cons it rest ih =>
    dsimp only [packItemsHidList]
    simp only [List.length_append, List.length_ofFn, List.map_cons, List.sum_cons]
    rw [ih]
    congr 1

lemma packItemsHidList_getD {newNumIn localVarBits : ℕ}
    (items : List (FlattenItem newNumIn localVarBits))
    (zs : (r : Fin items.length) → Fin (items[r].1.numHid) → Bool)
    (r : ℕ) (hr : r < items.length) (j : Fin (items[r].1.numHid)) :
    (packItemsHidList items zs).getD
        (((items.take r).map (fun it => it.1.numHid)).sum + j.val) false =
      zs ⟨r, hr⟩ j := by
  induction items generalizing r with
  | nil => cases hr
  | cons it rest ih =>
    cases r with
    | zero =>
      dsimp only [packItemsHidList]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [List.length_ofFn]; exact j.isLt)]
      rw [List.getElem?_ofFn]
      split_ifs with hlt
      · rfl
      · exact absurd j.isLt (by simp at hlt)
    | succ r =>
      dsimp only [packItemsHidList]
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      have hlen : (List.ofFn (zs ⟨0, by simp⟩)).length = it.1.numHid := List.length_ofFn
      have heq : it.1.numHid + ((rest.take r).map (fun it => it.1.numHid)).sum + j.val =
          (List.ofFn (zs ⟨0, by simp⟩)).length +
            (((rest.take r).map (fun it => it.1.numHid)).sum + j.val) := by
        rw [hlen]; omega
      rw [heq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact ih (fun r' => zs ⟨r'.val + 1, by simp [r'.isLt]⟩) r (Nat.lt_of_succ_lt_succ hr) j

private lemma packItemsHidList_extractItemHid {newNumIn localVarBits : ℕ}
    (its : List (FlattenItem newNumIn localVarBits))
    (zf : Fin (its.map (fun it => it.1.numHid)).sum → Bool)
    (m : ℕ) (hm : m < (its.map (fun it => it.1.numHid)).sum) :
    (packItemsHidList its (extractItemHid its zf)).getD m false = zf ⟨m, hm⟩ := by
  induction its generalizing m with
  | nil => simp at hm
  | cons it rest ih =>
    simp only [List.map_cons, List.sum_cons] at hm
    dsimp only [packItemsHidList]
    by_cases hm1 : m < it.1.numHid
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [List.length_ofFn]; exact hm1)]
      rw [List.getElem?_ofFn]
      split_ifs with hlt
      · exact congrArg zf (Fin.ext (by
          simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]))
      · change ¬ m < it.1.numHid at hlt
        exact absurd hm1 hlt
    · have hlen : (List.ofFn (extractItemHid (it :: rest) zf ⟨0, by simp⟩)).length =
          it.1.numHid := List.length_ofFn
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        ← List.getD_eq_getElem?_getD]
      have hm2 : m - it.1.numHid < (rest.map (fun it => it.1.numHid)).sum := by omega
      have hih := ih (fun j => zf ⟨it.1.numHid + j.val, by simp⟩) (m - it.1.numHid) hm2
      have heq_f : extractItemHid rest (fun j => zf ⟨it.1.numHid + j.val, by simp⟩) =
          fun r : Fin rest.length =>
            extractItemHid (it :: rest) zf ⟨r.val + 1, by simp [r.isLt]⟩ := by
        funext r j
        dsimp only [extractItemHid]
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        exact congrArg zf (Fin.ext (by dsimp only; omega))
      rw [heq_f] at hih
      rw [hih]
      exact congrArg zf (Fin.ext (by dsimp only; omega))

/-- Equivalence decomposing `Fin (localVarBits + sumHid) → Bool` into `y` and per-item `zs`. -/
def splitFlattenHidEquiv {newNumIn localVarBits : ℕ}
    (items : List (FlattenItem newNumIn localVarBits)) :
    (Fin (localVarBits + (items.map (fun it => it.1.numHid)).sum) → Bool) ≃
      (Fin localVarBits → Bool) ×
        ((r : Fin items.length) → Fin (items[r].1.numHid) → Bool) where
  toFun z :=
    (fun k => z ⟨k.val, by omega⟩,
     extractItemHid items (fun k => z ⟨localVarBits + k.val, by omega⟩))
  invFun p k :=
    if hk : k.val < localVarBits then p.1 ⟨k.val, hk⟩
    else (packItemsHidList items p.2).getD (k.val - localVarBits) false
  left_inv z := by
    funext k
    by_cases hk : k.val < localVarBits
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      set m := k.val - localVarBits
      have hm : m < (items.map (fun it => it.1.numHid)).sum := by omega
      rw [packItemsHidList_extractItemHid items (fun j => z ⟨localVarBits + j.val, by omega⟩) m hm]
      exact congrArg z (Fin.ext (by dsimp only; omega))
  right_inv p := by
    refine Prod.ext (funext fun k => by simp [k.isLt]) (funext fun r => funext fun j => ?_)
    dsimp only [extractItemHid]
    set prev := ((items.take r.val).map (fun it => it.1.numHid)).sum
    have hge : ¬ (localVarBits + (prev + j.val) < localVarBits) := by omega
    rw [dif_neg hge, Nat.add_sub_cancel_left]
    have hget := packItemsHidList_getD items p.2 r.val r.isLt j
    have hr_eq : (⟨r.val, r.isLt⟩ : Fin items.length) = r := Fin.eta r r.isLt
    cases hr_eq
    exact hget

lemma flattenTermCircuits_eval (newNumIn localVarBits : ℕ)
    (items : List (FlattenItem newNumIn localVarBits))
    (hne : items ≠ []) (hitems : ∀ it ∈ items, it.1.WellFormed)
    (xIn : Fin newNumIn → Bool) (y : Fin localVarBits → Bool)
    (zs : (r : Fin items.length) → Fin (items[r].1.numHid) → Bool) :
    (flattenTermCircuits newNumIn localVarBits items).eval xIn
        ((splitFlattenHidEquiv items).symm (y, zs)) =
      (List.finRange items.length).all fun r =>
        items[r].1.eval
          (fun i =>
            let idx := (items[r].2 i).val
            if h : idx < newNumIn then xIn ⟨idx, h⟩ else y ⟨idx - newNumIn, by omega⟩)
          (zs r) := by
  dsimp only [flattenTermCircuits, TermCircuit.eval]
  set sumHid := (items.map (fun it => it.1.numHid)).sum
  set zList := packItemsHidList items zs
  have hzList_len : zList.length = sumHid := packItemsHidList_length items zs
  set init := List.ofFn xIn ++ List.ofFn ((splitFlattenHidEquiv items).symm (y, zs))
  have hinit_len : init.length = newNumIn + localVarBits + sumHid := by
    simp [init, sumHid, Nat.add_assoc]
  let env0 : ℕ → Bool := fun k => init.getD k false
  have hm0 : EnvMatches (newNumIn + localVarBits + sumHid) [] init env0 :=
    envMatches_init hinit_len (fun _ _ => rfl)
  have hvar0 : ∀ i : Fin (newNumIn + localVarBits), env0 i.val =
      if h : i.val < newNumIn then xIn ⟨i.val, h⟩ else y ⟨i.val - newNumIn, by omega⟩ := by
    intro i
    dsimp only [env0, init]
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i.val < newNumIn
    · rw [dif_pos hi, List.getElem?_append_left (by simp [hi])]
      simp [hi]
    · rw [dif_neg hi, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem?_ofFn]
      rw [dif_pos (by omega), Option.getD_some]
      dsimp only [splitFlattenHidEquiv, Equiv.symm, Equiv.coe_fn_mk]
      rw [dif_pos (by omega)]
  have hz0 : ∀ k : ℕ, (hk : k < sumHid) →
      env0 (newNumIn + localVarBits + k) = zList.getD k false := by
    intro k hk
    dsimp only [env0, init]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_ofFn]
    have hlt : newNumIn + localVarBits + k - newNumIn < localVarBits + sumHid := by omega
    simp only [List.getElem?_ofFn]
    rw [dif_pos hlt, Option.getD_some]
    dsimp only [splitFlattenHidEquiv, Equiv.symm, Equiv.coe_fn_mk]
    have hge : ¬ (newNumIn + localVarBits + k - newNumIn < localVarBits) := by omega
    rw [dif_neg hge]
    have heq : newNumIn + localVarBits + k - newNumIn - localVarBits = k := by omega
    rw [heq]
  have hrel := flattenRelocateAux_eval newNumIn localVarBits sumHid items hitems xIn y zList
    hzList_len [] init env0 hm0 (newNumIn + localVarBits) (le_refl _) (by omega) hvar0 hz0
  rcases hrel with ⟨env', hm', _, houts_len, houts_lt, houts_ne, houts_eval⟩
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hm' houts_len houts_lt houts_ne
  simp only [List.length_nil, Nat.add_zero] at houts_eval
  obtain ⟨hne_outs, hlast_outs⟩ := houts_ne hne
  cases houts_eq : (flattenRelocateAux newNumIn localVarBits items (newNumIn + localVarBits)
      (newNumIn + localVarBits + sumHid)).2 with
  | nil =>
    exfalso
    exact hne_outs houts_eq
  | cons o os =>
    dsimp only
    have hand := evalTermGates_andChain hm' o os
      (houts_lt o (by rw [houts_eq]; simp))
      (fun w hw => houts_lt w (by rw [houts_eq]; simp [hw]))
      (fun hnil => by
        subst hnil
        have hrel_pos : 0 < (flattenRelocateAux newNumIn localVarBits items
            (newNumIn + localVarBits) (newNumIn + localVarBits + sumHid)).1.length := by
          rw [flattenRelocateAux_gs_length]
          cases items with
          | nil => exact absurd rfl hne
          | cons it _ =>
            simp only [List.map_cons, List.sum_cons]
            have := (hitems it (by simp)).1
            omega
        refine ⟨by omega, ?_⟩
        simp only [houts_eq, List.getLastD] at hlast_outs
        exact hlast_outs)
    rw [hand]
    have hall : (o :: os).foldl (fun b w => b && env' w) true =
        os.foldl (fun b w => b && env' w) (env' o) := by
      simp [List.foldl_cons]
    rw [← hall, ← houts_eq]
    have heq_fold : ∀ (l : List ℕ) (hlen : l.length = items.length)
        (hl : ∀ r : Fin items.length, env' (l[r.val]'(by omega)) =
          items[r].1.eval (fun i =>
            let idx := (items[r].2 i).val
            if h : idx < newNumIn then xIn ⟨idx, h⟩ else y ⟨idx - newNumIn, by omega⟩)
            (zs r)),
        l.foldl (fun b w => b && env' w) true =
          (List.finRange items.length).all fun r =>
            items[r].1.eval (fun i =>
              let idx := (items[r].2 i).val
              if h : idx < newNumIn then xIn ⟨idx, h⟩ else y ⟨idx - newNumIn, by omega⟩)
              (zs r) := by
      intro l hlen hl
      have h1 : l.foldl (fun b w => b && env' w) true = l.all (fun w => env' w) := by
        clear hlen hl
        have hgen : ∀ b : Bool,
            l.foldl (fun b w => b && env' w) b = (b && l.all (fun w => env' w)) := by
          induction l with
          | nil => intro b; simp
          | cons w ws ih =>
            intro b
            simp only [List.foldl_cons, List.all_cons, ih]
            cases b <;> cases env' w <;> simp
        simpa using hgen true
      rw [h1]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, List.all_eq_true]
      constructor
      · intro hl_all r _
        rw [← hl r]
        exact hl_all _ (List.getElem_mem _)
      · intro hfin w hw
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hw
        have hr' : r < items.length := by omega
        rw [hl ⟨r, hr'⟩]
        exact hfin ⟨r, hr'⟩ (List.mem_finRange _)
    apply heq_fold _ houts_len
    intro r
    have hev := houts_eval r.val r.isLt
    simp only [Nat.sub_self, Nat.zero_add] at hev
    rw [hev]
    exact congrArg (items[r].1.eval _)
      (funext fun j => packItemsHidList_getD items zs r.val r.isLt j)

theorem flattenTermCircuits_parity (newNumIn localVarBits : ℕ)
    (items : List (FlattenItem newNumIn localVarBits))
    (hne : items ≠ []) (hitems : ∀ it ∈ items, it.1.WellFormed)
    (xIn : Fin newNumIn → Bool) :
    (flattenTermCircuits newNumIn localVarBits items).parity xIn =
      ∑ y : Fin localVarBits → Bool,
        ∏ r : Fin items.length,
          items[r].1.parity (fun i =>
            let idx := (items[r].2 i).val
            if h : idx < newNumIn then xIn ⟨idx, h⟩ else y ⟨idx - newNumIn, by omega⟩) := by
  unfold TermCircuit.parity
  have hsum : (∑ z : Fin (flattenTermCircuits newNumIn localVarBits items).numHid → Bool,
        if (flattenTermCircuits newNumIn localVarBits items).eval xIn z then (1 : ZMod 2) else 0) =
      ∑ p : (Fin localVarBits → Bool) ×
          ((r : Fin items.length) → Fin (items[r].1.numHid) → Bool),
        if (flattenTermCircuits newNumIn localVarBits items).eval xIn
            ((splitFlattenHidEquiv items).symm p) then (1 : ZMod 2) else 0 := by
    refine (Fintype.sum_equiv (splitFlattenHidEquiv items).symm _ _ fun _ => rfl).symm
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hev : ∀ zs : (r : Fin items.length) → Fin (items[r].1.numHid) → Bool,
      (if (flattenTermCircuits newNumIn localVarBits items).eval xIn
          ((splitFlattenHidEquiv items).symm (y, zs)) then (1 : ZMod 2) else 0) =
        ∏ r : Fin items.length,
          if items[r].1.eval (fun i =>
            let idx := (items[r].2 i).val
            if h : idx < newNumIn then xIn ⟨idx, h⟩ else y ⟨idx - newNumIn, by omega⟩) (zs r)
          then (1 : ZMod 2) else 0 := by
    intro zs
    rw [flattenTermCircuits_eval newNumIn localVarBits items hne hitems xIn y zs]
    by_cases hall : (List.finRange items.length).all (fun r =>
        items[r].1.eval (fun i =>
          let idx := (items[r].2 i).val
          if h : idx < newNumIn then xIn ⟨idx, h⟩ else y ⟨idx - newNumIn, by omega⟩)
          (zs r)) = true
    · rw [if_pos hall]
      rw [List.all_eq_true] at hall
      symm
      refine Finset.prod_eq_one fun r _ => ?_
      rw [if_pos (hall r (List.mem_finRange r))]
    · rw [if_neg hall]
      have hex : ∃ r : Fin items.length, items[r].1.eval (fun i =>
          let idx := (items[r].2 i).val
          if h : idx < newNumIn then xIn ⟨idx, h⟩ else y ⟨idx - newNumIn, by omega⟩)
          (zs r) = false := by
        by_contra hnone
        push Not at hnone
        apply hall
        rw [List.all_eq_true]
        intro r _
        exact Bool.eq_true_of_not_eq_false (hnone r)
      obtain ⟨r₀, hr₀⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      rw [if_neg (by rw [hr₀]; decide)]
  simp_rw [hev]
  let gProd : (r : Fin items.length) → (Fin items[r].1.numHid → Bool) → ZMod 2 :=
    fun r z => if items[r].1.eval (fun i =>
      let idx := (items[r].2 i).val
      if h : idx < newNumIn then xIn ⟨idx, h⟩ else y ⟨idx - newNumIn, by omega⟩) z
      then (1 : ZMod 2) else 0
  exact (Fintype.prod_sum gProd).symm

end TermCircuitToolkit

section WireBuilderGadgets

/-- Next available wire index after `gs` gates over `n₀` base wires. -/
abbrev nextW (n₀ : ℕ) (gs : List TermGate) : ℕ := n₀ + gs.length

/-- Invariant: `gs₁` extends `gs₀` while preserving `env₀` on wires `< nextW n₀ gs₀`. -/
def WireExt (n₀ : ℕ) (gs₀ : List TermGate) (init : List Bool) (env₀ : ℕ → Bool)
    (gs₁ : List TermGate) (env₁ : ℕ → Bool) : Prop :=
  EnvMatches n₀ gs₁ init env₁ ∧
    gs₀.length ≤ gs₁.length ∧
    ∀ k < nextW n₀ gs₀, env₁ k = env₀ k

lemma wireExt_refl {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) : WireExt n₀ gs init env gs env :=
  ⟨hm, le_refl _, fun _ _ => rfl⟩

lemma wireExt_trans {n₀ : ℕ} {gs₀ gs₁ gs₂ : List TermGate} {init : List Bool}
    {env₀ env₁ env₂ : ℕ → Bool}
    (h1 : WireExt n₀ gs₀ init env₀ gs₁ env₁)
    (h2 : WireExt n₀ gs₁ init env₁ gs₂ env₂) :
    WireExt n₀ gs₀ init env₀ gs₂ env₂ :=
  ⟨h2.1, le_trans h1.2.1 h2.2.1, fun k hk =>
    (h2.2.2 k (Nat.lt_of_lt_of_le hk (Nat.add_le_add_left h1.2.1 n₀))).trans (h1.2.2 k hk)⟩

lemma wireExt_eval {n₀ : ℕ} {gs₀ gs₁ : List TermGate} {init : List Bool}
    {env₀ env₁ : ℕ → Bool} (h : WireExt n₀ gs₀ init env₀ gs₁ env₁)
    {w : ℕ} (hw : w < nextW n₀ gs₀) : env₁ w = env₀ w :=
  h.2.2 w hw

lemma wireExt_map_eval {n₀ : ℕ} {gs₀ gs₁ : List TermGate} {init : List Bool}
    {env₀ env₁ : ℕ → Bool} (h : WireExt n₀ gs₀ init env₀ gs₁ env₁)
    {ws : List ℕ} (hws : ∀ w ∈ ws, w < nextW n₀ gs₀) :
    ws.map env₁ = ws.map env₀ :=
  List.map_congr_left fun w hw => h.2.2 w (hws w hw)

/-- Emit one gate `tt (a, b)`. -/
def emitGate (n₀ : ℕ) (gs : List TermGate) (a b : ℕ) (tt : Bool → Bool → Bool) :
    List TermGate × ℕ :=
  (gs ++ [⟨a, b, tt⟩], nextW n₀ gs)

lemma emitGate_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs)
    {a b : ℕ} (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs) (tt : Bool → Bool → Bool) :
    GatesWF n₀ (emitGate n₀ gs a b tt).1 :=
  gatesWF_append_one hwf ⟨a, b, tt⟩ ha hb

lemma emitGate_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) {a b : ℕ} (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs)
    (tt : Bool → Bool → Bool) :
    let res := emitGate n₀ gs a b tt
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 1 ∧
      res.2 < nextW n₀ res.1 ∧
      env' res.2 = tt (env a) (env b) := by
  intro res
  refine ⟨Function.update env (nextW n₀ gs) (tt (env a) (env b)), ?_, ?_, ?_, ?_⟩
  · refine ⟨envMatches_emit hm a b tt ha hb, ?_, ?_⟩
    · simp [res, emitGate]
    · intro k hk
      have hne : k ≠ nextW n₀ gs := ne_of_lt hk
      simp [hne]
  · simp [res, emitGate]
  · simp [res, emitGate, nextW]
  · simp [res, emitGate]

def mkConst (n₀ : ℕ) (gs : List TermGate) (v : Bool) : List TermGate × ℕ :=
  emitGate n₀ gs 0 0 (fun _ _ => v)

lemma mkConst_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs) (h0 : 0 < nextW n₀ gs)
    (v : Bool) : GatesWF n₀ (mkConst n₀ gs v).1 :=
  emitGate_wf hwf h0 h0 _

lemma mkConst_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs) (v : Bool) :
    let res := mkConst n₀ gs v
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 1 ∧ res.2 < nextW n₀ res.1 ∧ env' res.2 = v :=
  emitGate_spec hm h0 h0 _

def mkNot (n₀ : ℕ) (gs : List TermGate) (a : ℕ) : List TermGate × ℕ :=
  emitGate n₀ gs a a (fun x _ => !x)

lemma mkNot_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs) {a : ℕ}
    (ha : a < nextW n₀ gs) : GatesWF n₀ (mkNot n₀ gs a).1 :=
  emitGate_wf hwf ha ha _

lemma mkNot_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) {a : ℕ} (ha : a < nextW n₀ gs) :
    let res := mkNot n₀ gs a
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 1 ∧ res.2 < nextW n₀ res.1 ∧ env' res.2 = !env a :=
  emitGate_spec hm ha ha _

def mkAnd (n₀ : ℕ) (gs : List TermGate) (a b : ℕ) : List TermGate × ℕ :=
  emitGate n₀ gs a b and

lemma mkAnd_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs) {a b : ℕ}
    (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs) : GatesWF n₀ (mkAnd n₀ gs a b).1 :=
  emitGate_wf hwf ha hb _

lemma mkAnd_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) {a b : ℕ} (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs) :
    let res := mkAnd n₀ gs a b
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 1 ∧ res.2 < nextW n₀ res.1 ∧
      env' res.2 = (env a && env b) :=
  emitGate_spec hm ha hb _

def mkOr (n₀ : ℕ) (gs : List TermGate) (a b : ℕ) : List TermGate × ℕ :=
  emitGate n₀ gs a b or

lemma mkOr_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs) {a b : ℕ}
    (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs) : GatesWF n₀ (mkOr n₀ gs a b).1 :=
  emitGate_wf hwf ha hb _

lemma mkOr_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) {a b : ℕ} (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs) :
    let res := mkOr n₀ gs a b
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 1 ∧ res.2 < nextW n₀ res.1 ∧
      env' res.2 = (env a || env b) :=
  emitGate_spec hm ha hb _

def mkXor (n₀ : ℕ) (gs : List TermGate) (a b : ℕ) : List TermGate × ℕ :=
  emitGate n₀ gs a b xor

lemma mkXor_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs) {a b : ℕ}
    (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs) : GatesWF n₀ (mkXor n₀ gs a b).1 :=
  emitGate_wf hwf ha hb _

lemma mkXor_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) {a b : ℕ} (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs) :
    let res := mkXor n₀ gs a b
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 1 ∧ res.2 < nextW n₀ res.1 ∧
      env' res.2 = xor (env a) (env b) :=
  emitGate_spec hm ha hb _

def mkEq1 (n₀ : ℕ) (gs : List TermGate) (a b : ℕ) : List TermGate × ℕ :=
  emitGate n₀ gs a b (fun x y => x == y)

lemma mkEq1_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs) {a b : ℕ}
    (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs) : GatesWF n₀ (mkEq1 n₀ gs a b).1 :=
  emitGate_wf hwf ha hb _

lemma mkEq1_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) {a b : ℕ} (ha : a < nextW n₀ gs) (hb : b < nextW n₀ gs) :
    let res := mkEq1 n₀ gs a b
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 1 ∧ res.2 < nextW n₀ res.1 ∧
      env' res.2 = (env a == env b) :=
  emitGate_spec hm ha hb _

def mkMux1 (n₀ : ℕ) (gs : List TermGate) (sel t f : ℕ) : List TermGate × ℕ :=
  let r1 := mkAnd n₀ gs sel t
  let r2 := mkNot n₀ r1.1 sel
  let r3 := mkAnd n₀ r2.1 r2.2 f
  mkOr n₀ r3.1 r1.2 r3.2

lemma mkMux1_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs) {sel t f : ℕ}
    (hs : sel < nextW n₀ gs) (ht : t < nextW n₀ gs) (hf : f < nextW n₀ gs) :
    GatesWF n₀ (mkMux1 n₀ gs sel t f).1 := by
  dsimp only [mkMux1]
  have h1 := mkAnd_wf hwf hs ht
  have hl1 : (mkAnd n₀ gs sel t).1.length = gs.length + 1 := by
    simp [mkAnd, emitGate]
  have hs1 : sel < nextW n₀ (mkAnd n₀ gs sel t).1 := by
    dsimp only [nextW] at hs ⊢; rw [hl1]; omega
  have h2 := mkNot_wf h1 hs1
  have hl2 : (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1.length = gs.length + 2 := by
    simp [mkNot, mkAnd, emitGate]
  have hr2_out : (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).2 <
      nextW n₀ (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1 := by
    simp [mkNot, mkAnd, emitGate, nextW]
  have hf2 : f < nextW n₀ (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1 := by
    dsimp only [nextW] at hf ⊢; rw [hl2]; omega
  have h3 := mkAnd_wf h2 hr2_out hf2
  have hl3 : (mkAnd n₀ (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1
      (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).2 f).1.length = gs.length + 3 := by
    simp [mkAnd, mkNot, emitGate]
  have hr1_3 : (mkAnd n₀ gs sel t).2 <
      nextW n₀ (mkAnd n₀ (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1
        (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).2 f).1 := by
    simp only [mkAnd, emitGate, nextW] at *; rw [hl3]; omega
  have hr3_out : (mkAnd n₀ (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1
      (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).2 f).2 <
      nextW n₀ (mkAnd n₀ (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1
        (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).2 f).1 := by
    simp [mkAnd, mkNot, emitGate, nextW]
  exact mkOr_wf h3 hr1_3 hr3_out

lemma mkMux1_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) {sel t f : ℕ}
    (hs : sel < nextW n₀ gs) (ht : t < nextW n₀ gs) (hf : f < nextW n₀ gs) :
    let res := mkMux1 n₀ gs sel t f
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 4 ∧ res.2 < nextW n₀ res.1 ∧
      env' res.2 = if env sel then env t else env f := by
  dsimp only [mkMux1]
  obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkAnd_spec hm hs ht
  have hs1 : sel < nextW n₀ (mkAnd n₀ gs sel t).1 := by
    dsimp only [nextW] at hs ⊢; rw [hl1]; omega
  obtain ⟨e2, hx2, hl2, hw2, he2⟩ := mkNot_spec hx1.1 hs1
  have hf2 : f < nextW n₀ (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1 := by
    dsimp only [nextW] at hf ⊢; rw [hl2, hl1]; omega
  obtain ⟨e3, hx3, hl3, hw3, he3⟩ := mkAnd_spec hx2.1 hw2 hf2
  have hw1_3 : (mkAnd n₀ gs sel t).2 <
      nextW n₀ (mkAnd n₀ (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1
        (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).2 f).1 := by
    dsimp only [nextW] at hw1 ⊢; rw [hl3, hl2]; omega
  obtain ⟨e4, hx4, hl4, hw4, he4⟩ := mkOr_spec hx3.1 hw1_3 hw3
  refine ⟨e4, wireExt_trans hx1 (wireExt_trans hx2 (wireExt_trans hx3 hx4)), ?_, hw4, ?_⟩
  · omega
  · have hx23 := wireExt_trans hx2 hx3
    have h_r1 : e3 (mkAnd n₀ gs sel t).2 = (env sel && env t) := by
      rw [hx23.2.2 _ hw1, he1]
    have h_r3 : e3 (mkAnd n₀ (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).1
        (mkNot n₀ (mkAnd n₀ gs sel t).1 sel).2 f).2 = ((!env sel) && env f) := by
      rw [he3, he2, hx1.2.2 _ hs, (wireExt_trans hx1 hx2).2.2 f hf]
    rw [he4, h_r1, h_r3]
    cases env sel <;> cases env t <;> cases env f <;> rfl

/-- Conjunctive fold over a list of wire indices (empty returns `true`). -/
def andWireList (n₀ : ℕ) (gs : List TermGate) : List ℕ → List TermGate × ℕ
  | [] => mkConst n₀ gs true
  | [w] => (gs, w)
  | w :: ws =>
    let r1 := andWireList n₀ gs ws
    mkAnd n₀ r1.1 w r1.2

lemma andWireList_wf_out (n₀ : ℕ) :
    ∀ (ws : List ℕ) (gs : List TermGate),
      GatesWF n₀ gs → 0 < nextW n₀ gs → (∀ w ∈ ws, w < nextW n₀ gs) →
      GatesWF n₀ (andWireList n₀ gs ws).1 ∧
        gs.length ≤ (andWireList n₀ gs ws).1.length ∧
        (andWireList n₀ gs ws).2 < nextW n₀ (andWireList n₀ gs ws).1
  | [], gs, hwf, h0, _ =>
    ⟨mkConst_wf hwf h0 true, by simp [andWireList, mkConst, emitGate],
      by simp [andWireList, mkConst, emitGate, nextW]⟩
  | [w], gs, hwf, _, hws =>
    ⟨hwf, le_refl _, hws w List.mem_cons_self⟩
  | w :: w2 :: ws2, gs, hwf, h0, hws => by
    dsimp only [andWireList]
    have hsub := andWireList_wf_out n₀ (w2 :: ws2) gs hwf h0
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
    have hw_lt : w < nextW n₀ (andWireList n₀ gs (w2 :: ws2)).1 :=
      Nat.lt_of_lt_of_le (hws w List.mem_cons_self) (Nat.add_le_add_left hsub.2.1 n₀)
    refine ⟨mkAnd_wf hsub.1 hw_lt hsub.2.2, ?_, ?_⟩
    · simp only [mkAnd, emitGate, List.length_append, List.length_singleton]; omega
    · simp [mkAnd, emitGate, nextW]

lemma andWireList_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs)
    (h0 : 0 < nextW n₀ gs) (ws : List ℕ) (hws : ∀ w ∈ ws, w < nextW n₀ gs) :
    GatesWF n₀ (andWireList n₀ gs ws).1 :=
  (andWireList_wf_out n₀ ws gs hwf h0 hws).1

lemma andWireList_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < nextW n₀ gs) :
    let res := andWireList n₀ gs ws
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length ≤ gs.length + ws.length + 1 ∧
      res.2 < nextW n₀ res.1 ∧
      env' res.2 = (ws.map env).all id := by
  induction ws generalizing gs env with
  | nil =>
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkConst_spec hm h0 true
    exact ⟨e1, hx1, by simp [andWireList, hl1], hw1, by simp [andWireList, he1]⟩
  | cons w ws ih =>
    cases ws with
    | nil =>
      refine ⟨env, wireExt_refl hm, by dsimp only [andWireList]; simp; omega,
        hws w List.mem_cons_self, by simp [andWireList]⟩
    | cons w2 ws2 =>
      dsimp only [andWireList]
      obtain ⟨e1, hx1, hl1, hw1, he1⟩ := ih hm h0 (fun u hu => hws u (List.mem_cons_of_mem w hu))
      have hw_lt : w < nextW n₀ (andWireList n₀ gs (w2 :: ws2)).1 :=
        Nat.lt_of_lt_of_le (hws w List.mem_cons_self) (Nat.add_le_add_left hx1.2.1 n₀)
      obtain ⟨e2, hx2, hl2, hw2, he2⟩ := mkAnd_spec hx1.1 hw_lt hw1
      refine ⟨e2, wireExt_trans hx1 hx2, by simp only [List.length_cons] at hl1 ⊢; omega, hw2, ?_⟩
      rw [he2, hx1.2.2 _ (hws w List.mem_cons_self), he1]
      simp

/-- Disjunctive fold over a list of wire indices (empty returns `false`). -/
def orWireList (n₀ : ℕ) (gs : List TermGate) : List ℕ → List TermGate × ℕ
  | [] => mkConst n₀ gs false
  | [w] => (gs, w)
  | w :: ws =>
    let r1 := orWireList n₀ gs ws
    mkOr n₀ r1.1 w r1.2

lemma orWireList_wf_out (n₀ : ℕ) :
    ∀ (ws : List ℕ) (gs : List TermGate),
      GatesWF n₀ gs → 0 < nextW n₀ gs → (∀ w ∈ ws, w < nextW n₀ gs) →
      GatesWF n₀ (orWireList n₀ gs ws).1 ∧
        gs.length ≤ (orWireList n₀ gs ws).1.length ∧
        (orWireList n₀ gs ws).2 < nextW n₀ (orWireList n₀ gs ws).1
  | [], gs, hwf, h0, _ =>
    ⟨mkConst_wf hwf h0 false, by simp [orWireList, mkConst, emitGate],
      by simp [orWireList, mkConst, emitGate, nextW]⟩
  | [w], gs, hwf, _, hws =>
    ⟨hwf, le_refl _, hws w List.mem_cons_self⟩
  | w :: w2 :: ws2, gs, hwf, h0, hws => by
    dsimp only [orWireList]
    have hsub := orWireList_wf_out n₀ (w2 :: ws2) gs hwf h0
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
    have hw_lt : w < nextW n₀ (orWireList n₀ gs (w2 :: ws2)).1 :=
      Nat.lt_of_lt_of_le (hws w List.mem_cons_self) (Nat.add_le_add_left hsub.2.1 n₀)
    refine ⟨mkOr_wf hsub.1 hw_lt hsub.2.2, ?_, ?_⟩
    · simp only [mkOr, emitGate, List.length_append, List.length_singleton]; omega
    · simp [mkOr, emitGate, nextW]

lemma orWireList_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs)
    (h0 : 0 < nextW n₀ gs) (ws : List ℕ) (hws : ∀ w ∈ ws, w < nextW n₀ gs) :
    GatesWF n₀ (orWireList n₀ gs ws).1 :=
  (orWireList_wf_out n₀ ws gs hwf h0 hws).1

lemma orWireList_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < nextW n₀ gs) :
    let res := orWireList n₀ gs ws
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length ≤ gs.length + ws.length + 1 ∧
      res.2 < nextW n₀ res.1 ∧
      env' res.2 = (ws.map env).any id := by
  induction ws generalizing gs env with
  | nil =>
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkConst_spec hm h0 false
    exact ⟨e1, hx1, by simp [orWireList, hl1], hw1, by simp [orWireList, he1]⟩
  | cons w ws ih =>
    cases ws with
    | nil =>
      refine ⟨env, wireExt_refl hm, by dsimp only [orWireList]; simp; omega,
        hws w List.mem_cons_self, by simp [orWireList]⟩
    | cons w2 ws2 =>
      dsimp only [orWireList]
      obtain ⟨e1, hx1, hl1, hw1, he1⟩ := ih hm h0 (fun u hu => hws u (List.mem_cons_of_mem w hu))
      have hw_lt : w < nextW n₀ (orWireList n₀ gs (w2 :: ws2)).1 :=
        Nat.lt_of_lt_of_le (hws w List.mem_cons_self) (Nat.add_le_add_left hx1.2.1 n₀)
      obtain ⟨e2, hx2, hl2, hw2, he2⟩ := mkOr_spec hx1.1 hw_lt hw1
      refine ⟨e2, wireExt_trans hx1 hx2, by simp only [List.length_cons] at hl1 ⊢; omega, hw2, ?_⟩
      rw [he2, hx1.2.2 _ (hws w List.mem_cons_self), he1]
      simp

/-- Pointwise equality check on two wire vectors of matching length. -/
def eqVecAux (n₀ : ℕ) (gs : List TermGate) :
    List ℕ → List ℕ → List TermGate × List ℕ
  | x :: xs, y :: ys =>
    let r1 := mkEq1 n₀ gs x y
    let r2 := eqVecAux n₀ r1.1 xs ys
    (r2.1, r1.2 :: r2.2)
  | _, _ => (gs, [])

lemma eqVecAux_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs) :
    ∀ xs ys : List ℕ, (∀ x ∈ xs, x < nextW n₀ gs) → (∀ y ∈ ys, y < nextW n₀ gs) →
      GatesWF n₀ (eqVecAux n₀ gs xs ys).1
  | [], _, _, _ => hwf
  | _ :: _, [], _, _ => hwf
  | x :: xs, y :: ys, hxs, hys => by
    dsimp only [eqVecAux]
    have h1 := mkEq1_wf hwf (hxs x List.mem_cons_self) (hys y List.mem_cons_self)
    have hlen : nextW n₀ gs ≤ nextW n₀ (mkEq1 n₀ gs x y).1 := by
      simp [mkEq1, emitGate, nextW]
    exact eqVecAux_wf h1 xs ys
      (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hlen)
      (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hlen)

lemma eqVecAux_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      (∀ x ∈ xs, x < nextW n₀ gs) → (∀ y ∈ ys, y < nextW n₀ gs) →
      let res := eqVecAux n₀ gs xs ys
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length = gs.length + xs.length ∧
        (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
        res.2.map env' = List.zipWith (fun a b => a == b) (xs.map env) (ys.map env)
  | [], [], _, _, _ => ⟨env, wireExt_refl hm, rfl, by simp [eqVecAux], by simp [eqVecAux]⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hxs, hys => by
    dsimp only [eqVecAux]
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ :=
      mkEq1_spec hm (hxs x List.mem_cons_self) (hys y List.mem_cons_self)
    have hnext : nextW n₀ gs ≤ nextW n₀ (mkEq1 n₀ gs x y).1 :=
      Nat.add_le_add_left hx1.2.1 n₀
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ := eqVecAux_spec hx1.1 xs ys
      (by simp only [List.length_cons, Nat.succ.injEq] at hlen; exact hlen)
      (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hnext)
      (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hnext)
    refine ⟨e2, wireExt_trans hx1 hx2, by simp at hl1 hl2 ⊢; omega, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hx2.2.1 n₀)
      · exact hw2 w hw'
    · simp only [List.map_cons, List.zipWith_cons_cons]
      have hxs_m : xs.map e1 = xs.map env :=
        wireExt_map_eval hx1 (fun u hu => hxs u (List.mem_cons_of_mem x hu))
      have hys_m : ys.map e1 = ys.map env :=
        wireExt_map_eval hx1 (fun u hu => hys u (List.mem_cons_of_mem y hu))
      rw [hx2.2.2 _ hw1, he1, he2, hxs_m, hys_m]

def eqVecWires (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ) : List TermGate × ℕ :=
  let r1 := eqVecAux n₀ gs xs ys
  andWireList n₀ r1.1 r1.2

lemma eqVecAux_wf_out (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (gs : List TermGate),
      GatesWF n₀ gs → (∀ x ∈ xs, x < nextW n₀ gs) → (∀ y ∈ ys, y < nextW n₀ gs) →
      GatesWF n₀ (eqVecAux n₀ gs xs ys).1 ∧
        gs.length ≤ (eqVecAux n₀ gs xs ys).1.length ∧
        ∀ w ∈ (eqVecAux n₀ gs xs ys).2, w < nextW n₀ (eqVecAux n₀ gs xs ys).1
  | [], _, gs, hwf, _, _ => ⟨hwf, le_refl _, fun _ h => by simp [eqVecAux] at h⟩
  | _ :: _, [], gs, hwf, _, _ => ⟨hwf, le_refl _, fun _ h => by simp [eqVecAux] at h⟩
  | x :: xs, y :: ys, gs, hwf, hxs, hys => by
    dsimp only [eqVecAux]
    have hx := hxs x List.mem_cons_self
    have hy := hys y List.mem_cons_self
    dsimp only [nextW] at hx hy
    have h1wf := mkEq1_wf hwf hx hy
    have hl1 : gs.length + 1 = (mkEq1 n₀ gs x y).1.length := by simp [mkEq1, emitGate]
    have hw1 : (mkEq1 n₀ gs x y).2 < nextW n₀ (mkEq1 n₀ gs x y).1 := by
      simp [mkEq1, emitGate, nextW]
    have hsub := eqVecAux_wf_out n₀ xs ys (mkEq1 n₀ gs x y).1 h1wf
      (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) (by simp [nextW]; omega))
      (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) (by simp [nextW]; omega))
    refine ⟨hsub.1, by omega, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hsub.2.1 n₀)
    · exact hsub.2.2 w hw'

lemma eqVecWires_wf {n₀ : ℕ} {gs : List TermGate} (hwf : GatesWF n₀ gs)
    (h0 : 0 < nextW n₀ gs) (xs ys : List ℕ)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs) :
    GatesWF n₀ (eqVecWires n₀ gs xs ys).1 := by
  have h1 := eqVecAux_wf_out n₀ xs ys gs hwf hxs hys
  exact andWireList_wf h1.1 (Nat.lt_of_lt_of_le h0 (Nat.add_le_add_left h1.2.1 n₀)) _ h1.2.2

lemma eqVecWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs) (xs ys : List ℕ)
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs) :
    let res := eqVecWires n₀ gs xs ys
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length ≤ gs.length + 2 * xs.length + 1 ∧
      res.2 < nextW n₀ res.1 ∧
      env' res.2 = decide (xs.map env = ys.map env) := by
  dsimp only [eqVecWires]
  obtain ⟨e1, hx1, hl1, hw1, he1⟩ := eqVecAux_spec hm xs ys hlen hxs hys
  have h01 : 0 < nextW n₀ (eqVecAux n₀ gs xs ys).1 :=
    Nat.lt_of_lt_of_le h0 (Nat.add_le_add_left hx1.2.1 n₀)
  obtain ⟨e2, hx2, hl2, hw2, he2⟩ := andWireList_spec hx1.1 h01 _ hw1
  refine ⟨e2, wireExt_trans hx1 hx2, ?_, hw2, ?_⟩
  · have hlen2 : (eqVecAux n₀ gs xs ys).2.length = xs.length := by
      simpa [List.length_map, List.length_zipWith, hlen] using congrArg List.length he1
    omega
  · rw [he2, he1]
    have hzip : (List.zipWith (fun a b => a == b) (xs.map env) (ys.map env)).all id =
        decide (xs.map env = ys.map env) := by
      have hlenm : (xs.map env).length = (ys.map env).length := by simp [hlen]
      generalize xs.map env = as at hlenm ⊢
      generalize ys.map env = bs at hlenm ⊢
      induction as generalizing bs with
      | nil =>
        cases bs with
        | nil => rfl
        | cons _ _ => simp at hlenm
      | cons a as iha =>
        cases bs with
        | nil => simp at hlenm
        | cons b bs =>
          simp only [List.zipWith_cons_cons, List.all_cons, id_eq, List.cons.injEq]
          rw [iha bs (by simp only [List.length_cons, Nat.succ.injEq] at hlenm; exact hlenm)]
          cases a <;> cases b <;> simp
    exact hzip

/-- Bitwise multiplexer on two equal-length wire vectors. -/
def muxVecWires (n₀ : ℕ) (gs : List TermGate) (sel : ℕ) :
    List ℕ → List ℕ → List TermGate × List ℕ
  | t :: ts, f :: fs =>
    let r1 := mkMux1 n₀ gs sel t f
    let r2 := muxVecWires n₀ r1.1 sel ts fs
    (r2.1, r1.2 :: r2.2)
  | _, _ => (gs, [])

lemma muxVecWires_wf_out (n₀ sel : ℕ) :
    ∀ (ts fs : List ℕ) (gs : List TermGate),
      GatesWF n₀ gs → sel < nextW n₀ gs →
      (∀ t ∈ ts, t < nextW n₀ gs) → (∀ f ∈ fs, f < nextW n₀ gs) →
      GatesWF n₀ (muxVecWires n₀ gs sel ts fs).1 ∧
        gs.length ≤ (muxVecWires n₀ gs sel ts fs).1.length ∧
        ∀ w ∈ (muxVecWires n₀ gs sel ts fs).2, w < nextW n₀ (muxVecWires n₀ gs sel ts fs).1
  | [], _, gs, hwf, _, _, _ => ⟨hwf, le_refl _, fun _ h => by simp [muxVecWires] at h⟩
  | _ :: _, [], gs, hwf, _, _, _ => ⟨hwf, le_refl _, fun _ h => by simp [muxVecWires] at h⟩
  | t :: ts, f :: fs, gs, hwf, hsel, hts, hfs => by
    dsimp only [muxVecWires]
    have ht := hts t List.mem_cons_self
    have hf := hfs f List.mem_cons_self
    have h1wf := mkMux1_wf hwf hsel ht hf
    have hlen1 : gs.length ≤ (mkMux1 n₀ gs sel t f).1.length := by
      simp [mkMux1, mkOr, mkAnd, mkNot, emitGate]
    have hnext1 : nextW n₀ gs ≤ nextW n₀ (mkMux1 n₀ gs sel t f).1 :=
      Nat.add_le_add_left hlen1 n₀
    have hw1 : (mkMux1 n₀ gs sel t f).2 < nextW n₀ (mkMux1 n₀ gs sel t f).1 := by
      simp [mkMux1, mkOr, emitGate, nextW]
    have hsub := muxVecWires_wf_out n₀ sel ts fs (mkMux1 n₀ gs sel t f).1 h1wf
      (Nat.lt_of_lt_of_le hsel hnext1)
      (fun u hu => Nat.lt_of_lt_of_le (hts u (List.mem_cons_of_mem t hu)) hnext1)
      (fun u hu => Nat.lt_of_lt_of_le (hfs u (List.mem_cons_of_mem f hu)) hnext1)
    refine ⟨hsub.1, le_trans hlen1 hsub.2.1, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hsub.2.1 n₀)
    · exact hsub.2.2 w hw'

lemma muxVecWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (sel : ℕ) (hsel : sel < nextW n₀ gs) :
    ∀ (ts fs : List ℕ), ts.length = fs.length →
      (∀ t ∈ ts, t < nextW n₀ gs) → (∀ f ∈ fs, f < nextW n₀ gs) →
      let res := muxVecWires n₀ gs sel ts fs
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length = gs.length + 4 * ts.length ∧
        res.2.length = ts.length ∧
        (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
        res.2.map env' = if env sel then ts.map env else fs.map env
  | [], [], _, _, _ => ⟨env, wireExt_refl hm, by simp [muxVecWires], rfl,
      by simp [muxVecWires], by simp [muxVecWires]⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | t :: ts, f :: fs, hlen, hts, hfs => by
    dsimp only [muxVecWires]
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ :=
      mkMux1_spec hm hsel (hts t List.mem_cons_self) (hfs f List.mem_cons_self)
    have hnext1 : nextW n₀ gs ≤ nextW n₀ (mkMux1 n₀ gs sel t f).1 :=
      Nat.add_le_add_left hx1.2.1 n₀
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ :=
      muxVecWires_spec hx1.1 sel (Nat.lt_of_lt_of_le hsel hnext1) ts fs
        (by simp only [List.length_cons, Nat.succ.injEq] at hlen; exact hlen)
        (fun u hu => Nat.lt_of_lt_of_le (hts u (List.mem_cons_of_mem t hu)) hnext1)
        (fun u hu => Nat.lt_of_lt_of_le (hfs u (List.mem_cons_of_mem f hu)) hnext1)
    refine ⟨e2, wireExt_trans hx1 hx2, by simp only [List.length_cons] at *; omega,
      by simp [hlen2], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hx2.2.1 n₀)
      · exact hw2 w hw'
    · have hts_m : ts.map e1 = ts.map env :=
        wireExt_map_eval hx1 (fun u hu => hts u (List.mem_cons_of_mem t hu))
      have hfs_m : fs.map e1 = fs.map env :=
        wireExt_map_eval hx1 (fun u hu => hfs u (List.mem_cons_of_mem f hu))
      rw [List.map_cons, hx2.2.2 _ hw1, he1, he2, hx1.2.2 _ hsel, hts_m, hfs_m]
      cases env sel <;> simp

/-- Emit a little-endian `b`-bit wire representation of constant natural `val`. -/
def constNatWires (n₀ : ℕ) (gs : List TermGate) : ℕ → ℕ → List TermGate × List ℕ
  | 0, _ => (gs, [])
  | b + 1, val =>
    let r1 := mkConst n₀ gs (val % 2 == 1)
    let r2 := constNatWires n₀ r1.1 b (val / 2)
    (r2.1, r1.2 :: r2.2)

/-- Natural number decoded from a little-endian bit list. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

lemma bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma bitsToNat_append (bs₁ bs₂ : List Bool) :
    bitsToNat (bs₁ ++ bs₂) = bitsToNat bs₁ + 2 ^ bs₁.length * bitsToNat bs₂ := by
  induction bs₁ with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [List.cons_append, bitsToNat, List.length_cons, pow_succ']
    rw [ih]
    ring

lemma constNatWires_wf_out (n₀ : ℕ) :
    ∀ (b val : ℕ) (gs : List TermGate),
      GatesWF n₀ gs → 0 < nextW n₀ gs →
      GatesWF n₀ (constNatWires n₀ gs b val).1 ∧
        gs.length ≤ (constNatWires n₀ gs b val).1.length ∧
        ∀ w ∈ (constNatWires n₀ gs b val).2, w < nextW n₀ (constNatWires n₀ gs b val).1
  | 0, _, gs, hwf, _ => ⟨hwf, le_refl _, fun _ h => by simp [constNatWires] at h⟩
  | b + 1, val, gs, hwf, h0 => by
    dsimp only [constNatWires]
    have h1 := mkConst_wf hwf h0 (val % 2 == 1)
    have h01 : 0 < nextW n₀ (mkConst n₀ gs (val % 2 == 1)).1 := by
      simp [mkConst, emitGate, nextW]
    have hw1 : (mkConst n₀ gs (val % 2 == 1)).2 <
        nextW n₀ (mkConst n₀ gs (val % 2 == 1)).1 := by
      simp [mkConst, emitGate, nextW]
    have hsub := constNatWires_wf_out n₀ b (val / 2) (mkConst n₀ gs (val % 2 == 1)).1 h1 h01
    refine ⟨hsub.1, le_trans (by simp [mkConst, emitGate]) hsub.2.1, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hsub.2.1 n₀)
    · exact hsub.2.2 w hw'

lemma constNatWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs) :
    ∀ (b val : ℕ),
      let res := constNatWires n₀ gs b val
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length = gs.length + b ∧
        res.2.length = b ∧
        (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
        bitsToNat (res.2.map env') = val % 2 ^ b
  | 0, val =>
    ⟨env, wireExt_refl hm, rfl, rfl, by simp [constNatWires],
      by simp [constNatWires, bitsToNat, Nat.mod_one]⟩
  | b + 1, val => by
    dsimp only [constNatWires]
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkConst_spec hm h0 (val % 2 == 1)
    have h01 : 0 < nextW n₀ (mkConst n₀ gs (val % 2 == 1)).1 := by
      simp [nextW, hl1]
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ := constNatWires_spec hx1.1 h01 b (val / 2)
    refine ⟨e2, wireExt_trans hx1 hx2, by omega, by simp [hlen2], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hx2.2.1 n₀)
      · exact hw2 w hw'
    · rw [List.map_cons, bitsToNat, hx2.2.2 _ hw1, he1, he2, pow_succ']
      have hdiv : val = val % 2 + 2 * ((val / 2) % 2 ^ b) + 2 * 2 ^ b * (val / 2 / 2 ^ b) := by
        calc
          val = 2 * (val / 2) + val % 2 := (Nat.div_add_mod val 2).symm
          _ = 2 * (2 ^ b * (val / 2 / 2 ^ b) + val / 2 % 2 ^ b) + val % 2 := by
                rw [Nat.div_add_mod (val / 2) (2 ^ b)]
          _ = val % 2 + 2 * (val / 2 % 2 ^ b) + 2 * 2 ^ b * (val / 2 / 2 ^ b) := by ring
      have hlt :
          (if (val % 2 == 1) = true then 1 else 0) + 2 * ((val / 2) % 2 ^ b) < 2 * 2 ^ b := by
        have hmod2 : val % 2 < 2 := Nat.mod_lt _ (by decide)
        have hmodb : (val / 2) % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
        cases h02 : (val % 2 == 1) <;> simp at h02 ⊢ <;> omega
      have hval_mod : val % (2 * 2 ^ b) =
          (if (val % 2 == 1) = true then 1 else 0) + 2 * ((val / 2) % 2 ^ b) := by
        have hmod_if : val % 2 = if (val % 2 == 1) = true then 1 else 0 := by
          have : val % 2 = 0 ∨ val % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        conv_lhs => rw [hdiv, hmod_if]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact hval_mod.symm

/-- Ripple-carry adder returning `(gs', sumWires, cout)`. -/
def addBitsAux (n₀ : ℕ) (gs : List TermGate) :
    List ℕ → List ℕ → ℕ → List TermGate × List ℕ × ℕ
  | x :: xs, y :: ys, cIn =>
    let r1 := mkXor n₀ gs x y
    let r2 := mkXor n₀ r1.1 r1.2 cIn
    let r3 := mkAnd n₀ r2.1 x y
    let r4 := mkAnd n₀ r3.1 r1.2 cIn
    let r5 := mkOr n₀ r4.1 r3.2 r4.2
    let rest := addBitsAux n₀ r5.1 xs ys r5.2
    (rest.1, r2.2 :: rest.2.1, rest.2.2)
  | _, _, cIn => (gs, [], cIn)

lemma addBitsAux_wf_out (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (cIn : ℕ) (gs : List TermGate),
      GatesWF n₀ gs → (∀ x ∈ xs, x < nextW n₀ gs) →
      (∀ y ∈ ys, y < nextW n₀ gs) → cIn < nextW n₀ gs →
      GatesWF n₀ (addBitsAux n₀ gs xs ys cIn).1 ∧
        gs.length ≤ (addBitsAux n₀ gs xs ys cIn).1.length ∧
        (addBitsAux n₀ gs xs ys cIn).2.2 < nextW n₀ (addBitsAux n₀ gs xs ys cIn).1 ∧
        ∀ w ∈ (addBitsAux n₀ gs xs ys cIn).2.1,
          w < nextW n₀ (addBitsAux n₀ gs xs ys cIn).1
  | [], _, cIn, gs, hwf, _, _, hc => ⟨hwf, le_refl _, hc, fun _ h => by simp [addBitsAux] at h⟩
  | _ :: _, [], cIn, gs, hwf, _, _, hc =>
    ⟨hwf, le_refl _, hc, fun _ h => by unfold addBitsAux at h; simp at h⟩
  | x :: xs, y :: ys, cIn, gs, hwf, hxs, hys, hc => by
    dsimp only [addBitsAux]
    let r1 := mkXor n₀ gs x y
    let r2 := mkXor n₀ r1.1 r1.2 cIn
    let r3 := mkAnd n₀ r2.1 x y
    let r4 := mkAnd n₀ r3.1 r1.2 cIn
    let r5 := mkOr n₀ r4.1 r3.2 r4.2
    have hx := hxs x List.mem_cons_self
    have hy := hys y List.mem_cons_self
    dsimp only [nextW] at hx hy hc
    have h1 := mkXor_wf hwf hx hy
    have hr1 : r1.2 < nextW n₀ r1.1 := by simp [r1, mkXor, emitGate, nextW]
    have hc1 : cIn < nextW n₀ r1.1 := by simp [r1, mkXor, emitGate, nextW]; omega
    have h2 := mkXor_wf h1 hr1 hc1
    have hx2 : x < nextW n₀ r2.1 := by simp [r2, r1, mkXor, emitGate, nextW]; omega
    have hy2 : y < nextW n₀ r2.1 := by simp [r2, r1, mkXor, emitGate, nextW]; omega
    have h3 := mkAnd_wf h2 hx2 hy2
    have hr1_3 : r1.2 < nextW n₀ r3.1 := by simp [r3, r2, r1, mkAnd, mkXor, emitGate, nextW]
    have hc3 : cIn < nextW n₀ r3.1 := by simp [r3, r2, r1, mkAnd, mkXor, emitGate, nextW]; omega
    have h4 := mkAnd_wf h3 hr1_3 hc3
    have hr3_4 : r3.2 < nextW n₀ r4.1 := by simp [r4, r3, mkAnd, emitGate, nextW]
    have hr4_4 : r4.2 < nextW n₀ r4.1 := by simp [r4, mkAnd, emitGate, nextW]
    have h5 := mkOr_wf h4 hr3_4 hr4_4
    have hlen5 : gs.length + 5 = r5.1.length := by
      simp [r5, r4, r3, r2, r1, mkOr, mkAnd, mkXor, emitGate]
    have hnext5 : nextW n₀ gs ≤ nextW n₀ r5.1 := by dsimp only [nextW]; omega
    have hsub := addBitsAux_wf_out n₀ xs ys r5.2 r5.1 h5
      (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hnext5)
      (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hnext5)
      (by simp [r5, mkOr, emitGate, nextW])
    refine ⟨hsub.1, ?_, hsub.2.2.1, ?_⟩
    · have hle_len : gs.length ≤ r5.1.length := by dsimp only [nextW] at *; omega
      exact le_trans hle_len hsub.2.1
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hw2 : r2.2 < nextW n₀ r5.1 := by
        simp [r5, r4, r3, r2, r1, mkOr, mkAnd, mkXor, emitGate, nextW]
      exact Nat.lt_of_lt_of_le hw2 (Nat.add_le_add_left hsub.2.1 n₀)
    · exact hsub.2.2.2 w hw'

lemma addBitsAux_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) :
    ∀ (xs ys : List ℕ) (cIn : ℕ), xs.length = ys.length →
      (∀ x ∈ xs, x < nextW n₀ gs) → (∀ y ∈ ys, y < nextW n₀ gs) → cIn < nextW n₀ gs →
      let res := addBitsAux n₀ gs xs ys cIn
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length = gs.length + 5 * xs.length ∧
        res.2.1.length = xs.length ∧
        res.2.2 < nextW n₀ res.1 ∧
        (∀ w ∈ res.2.1, w < nextW n₀ res.1) ∧
        bitsToNat (res.2.1.map env') + 2 ^ xs.length * (if env' res.2.2 then 1 else 0) =
          bitsToNat (xs.map env) + bitsToNat (ys.map env) + (if env cIn then 1 else 0)
  | [], [], cIn, _, _, _, hc => by
    dsimp only [addBitsAux]
    refine ⟨env, wireExt_refl hm, rfl, rfl, hc, (fun _ h => by cases h), (by simp [bitsToNat])⟩
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, cIn, hlen, hxs, hys, hc => by
    dsimp only [addBitsAux]
    have hx := hxs x List.mem_cons_self
    have hy := hys y List.mem_cons_self
    dsimp only [nextW] at hx hy hc
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkXor_spec hm hx hy
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ :=
      mkXor_spec hx1.1 hw1 (Nat.lt_of_lt_of_le hc (Nat.add_le_add_left hx1.2.1 n₀))
    have hx12 := wireExt_trans hx1 hx2
    have hnext2 : nextW n₀ gs ≤ nextW n₀ _ := Nat.add_le_add_left hx12.2.1 n₀
    obtain ⟨e3, hx3, hl3, hw3, he3⟩ :=
      mkAnd_spec hx2.1 (Nat.lt_of_lt_of_le hx hnext2) (Nat.lt_of_lt_of_le hy hnext2)
    have hx13 := wireExt_trans hx12 hx3
    have hnext13 : nextW n₀ (mkXor n₀ gs x y).1 ≤ nextW n₀ _ :=
      Nat.add_le_add_left (wireExt_trans hx2 hx3).2.1 n₀
    obtain ⟨e4, hx4, hl4, hw4, he4⟩ :=
      mkAnd_spec hx3.1 (Nat.lt_of_lt_of_le hw1 hnext13)
        (Nat.lt_of_lt_of_le hc (Nat.add_le_add_left hx13.2.1 n₀))
    have hx34 := wireExt_trans hx3 hx4
    obtain ⟨e5, hx5, hl5, hw5, he5⟩ :=
      mkOr_spec hx4.1 (Nat.lt_of_lt_of_le hw3 (Nat.add_le_add_left hx4.2.1 n₀)) hw4
    have hx15 := wireExt_trans hx13 (wireExt_trans hx4 hx5)
    have hnext5 : nextW n₀ gs ≤ nextW n₀ _ := Nat.add_le_add_left hx15.2.1 n₀
    obtain ⟨e6, hx6, hl6, hlen6, hw6_cout, hw6_out, he6⟩ :=
      addBitsAux_spec hx5.1 xs ys _
        (by simp only [List.length_cons, Nat.succ.injEq] at hlen; exact hlen)
        (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hnext5)
        (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hnext5)
        hw5
    refine ⟨e6, wireExt_trans hx15 hx6, by simp only [List.length_cons] at *; omega,
      by simp [hlen6], hw6_cout, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · have hnext26 := (wireExt_trans hx3 (wireExt_trans hx4 (wireExt_trans hx5 hx6))).2.1
        exact Nat.lt_of_lt_of_le hw2 (Nat.add_le_add_left hnext26 n₀)
      · exact hw6_out w hw'
    · have hxs_m : xs.map e5 = xs.map env :=
        wireExt_map_eval hx15 (fun u hu => hxs u (List.mem_cons_of_mem x hu))
      have hys_m : ys.map e5 = ys.map env :=
        wireExt_map_eval hx15 (fun u hu => hys u (List.mem_cons_of_mem y hu))
      have h_bit : e6 (mkXor n₀ (mkXor n₀ gs x y).1 (mkXor n₀ gs x y).2 cIn).2 =
          xor (xor (env x) (env y)) (env cIn) := by
        rw [(wireExt_trans hx3 (wireExt_trans hx4 (wireExt_trans hx5 hx6))).2.2 _ hw2, he2,
          he1, hx1.2.2 _ hc]
      have h_cout : e5 (mkOr n₀ (mkAnd n₀ (mkAnd n₀ (mkXor n₀ (mkXor n₀ gs x y).1
            (mkXor n₀ gs x y).2 cIn).1 x y).1 (mkXor n₀ gs x y).2 cIn).1
          (mkAnd n₀ (mkXor n₀ (mkXor n₀ gs x y).1 (mkXor n₀ gs x y).2 cIn).1 x y).2
          (mkAnd n₀ (mkAnd n₀ (mkXor n₀ (mkXor n₀ gs x y).1 (mkXor n₀ gs x y).2 cIn).1 x y).1
            (mkXor n₀ gs x y).2 cIn).2).2 =
          ((env x && env y) || (xor (env x) (env y) && env cIn)) := by
        rw [he5, hx4.2.2 _ hw3, he3, hx12.2.2 _ hx, hx12.2.2 _ hy,
          he4, (wireExt_trans hx2 hx3).2.2 _ hw1, he1, hx13.2.2 _ hc]
      rw [hxs_m, hys_m, h_cout] at he6
      rw [List.map_cons, bitsToNat, h_bit, List.length_cons, pow_succ']
      have hfac : ∀ A B C : ℕ,
          A + 2 * B + 2 * 2 ^ xs.length * C = A + 2 * (B + 2 ^ xs.length * C) :=
        fun _ _ _ => by ring
      have h1bit : (if xor (xor (env x) (env y)) (env cIn) then 1 else 0) +
          2 * (if ((env x && env y) || (xor (env x) (env y) && env cIn)) then 1 else 0) =
          (if env x then 1 else 0) + (if env y then 1 else 0) + (if env cIn then 1 else 0) := by
        cases env x <;> cases env y <;> cases env cIn <;> decide
      rw [hfac, he6]
      simp only [List.map_cons, bitsToNat]
      omega

def addBitsWires (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ) : List TermGate × List ℕ :=
  let r0 := mkConst n₀ gs false
  let r1 := addBitsAux n₀ r0.1 xs ys r0.2
  (r1.1, r1.2.1)

lemma addBitsWires_wf_out (n₀ : ℕ) (gs : List TermGate) (hwf : GatesWF n₀ gs)
    (h0 : 0 < nextW n₀ gs) (xs ys : List ℕ)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs) :
    GatesWF n₀ (addBitsWires n₀ gs xs ys).1 ∧
      gs.length ≤ (addBitsWires n₀ gs xs ys).1.length ∧
      ∀ w ∈ (addBitsWires n₀ gs xs ys).2, w < nextW n₀ (addBitsWires n₀ gs xs ys).1 := by
  dsimp only [addBitsWires]
  have h1 := mkConst_wf hwf h0 false
  have hnext1 : nextW n₀ gs ≤ nextW n₀ (mkConst n₀ gs false).1 := by
    simp [mkConst, emitGate, nextW]
  have hw0 : (mkConst n₀ gs false).2 < nextW n₀ (mkConst n₀ gs false).1 := by
    simp [mkConst, emitGate, nextW]
  have hsub := addBitsAux_wf_out n₀ xs ys _ _ h1
    (fun u hu => Nat.lt_of_lt_of_le (hxs u hu) hnext1)
    (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext1) hw0
  exact ⟨hsub.1, le_trans (by simp [mkConst, emitGate]) hsub.2.1, hsub.2.2.2⟩

lemma addBitsWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs)
    (hno : bitsToNat (xs.map env) + bitsToNat (ys.map env) < 2 ^ xs.length) :
    let res := addBitsWires n₀ gs xs ys
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 5 * xs.length + 1 ∧
      res.2.length = xs.length ∧
      (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
      bitsToNat (res.2.map env') = bitsToNat (xs.map env) + bitsToNat (ys.map env) := by
  dsimp only [addBitsWires]
  obtain ⟨e0, hx0, hl0, hw0, he0⟩ := mkConst_spec hm h0 false
  have hnext0 : nextW n₀ gs ≤ nextW n₀ (mkConst n₀ gs false).1 :=
    Nat.add_le_add_left hx0.2.1 n₀
  obtain ⟨e1, hx1, hl1, hlen1, hw1_cout, hw1_out, he1⟩ :=
    addBitsAux_spec hx0.1 xs ys _ hlen
      (fun u hu => Nat.lt_of_lt_of_le (hxs u hu) hnext0)
      (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext0) hw0
  refine ⟨e1, wireExt_trans hx0 hx1, by omega, hlen1, hw1_out, ?_⟩
  rw [wireExt_map_eval hx0 hxs, wireExt_map_eval hx0 hys, he0] at he1
  have hlt : bitsToNat (List.map e1 (addBitsAux n₀ (mkConst n₀ gs false).1
      xs ys (mkConst n₀ gs false).2).2.1) < 2 ^ xs.length := by
    simpa [hlen1] using bitsToNat_lt (List.map e1 (addBitsAux n₀ (mkConst n₀ gs false).1
      xs ys (mkConst n₀ gs false).2).2.1)
  cases hcb : e1 (addBitsAux n₀ (mkConst n₀ gs false).1 xs ys (mkConst n₀ gs false).2).2.2
  · simp [hcb] at he1; omega
  · simp [hcb] at he1; omega

/-- Ripple-borrow subtractor returning `(gs', diffWires, bout)`. -/
def subBitsAux (n₀ : ℕ) (gs : List TermGate) :
    List ℕ → List ℕ → ℕ → List TermGate × List ℕ × ℕ
  | x :: xs, y :: ys, bIn =>
    let r1 := mkXor n₀ gs x y
    let r2 := mkXor n₀ r1.1 r1.2 bIn
    let r3 := mkNot n₀ r2.1 x
    let r4 := mkOr n₀ r3.1 y bIn
    let r5 := mkAnd n₀ r4.1 r3.2 r4.2
    let r6 := mkAnd n₀ r5.1 y bIn
    let r7 := mkOr n₀ r6.1 r5.2 r6.2
    let rest := subBitsAux n₀ r7.1 xs ys r7.2
    (rest.1, r2.2 :: rest.2.1, rest.2.2)
  | _, _, bIn => (gs, [], bIn)

lemma subBitsAux_wf_out (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (bIn : ℕ) (gs : List TermGate),
      GatesWF n₀ gs → (∀ x ∈ xs, x < nextW n₀ gs) →
      (∀ y ∈ ys, y < nextW n₀ gs) → bIn < nextW n₀ gs →
      GatesWF n₀ (subBitsAux n₀ gs xs ys bIn).1 ∧
        gs.length ≤ (subBitsAux n₀ gs xs ys bIn).1.length ∧
        (subBitsAux n₀ gs xs ys bIn).2.2 < nextW n₀ (subBitsAux n₀ gs xs ys bIn).1 ∧
        ∀ w ∈ (subBitsAux n₀ gs xs ys bIn).2.1,
          w < nextW n₀ (subBitsAux n₀ gs xs ys bIn).1
  | [], _, bIn, gs, hwf, _, _, hb => ⟨hwf, le_refl _, hb, fun _ h => by simp [subBitsAux] at h⟩
  | _ :: _, [], bIn, gs, hwf, _, _, hb =>
    ⟨hwf, le_refl _, hb, fun _ h => by unfold subBitsAux at h; simp at h⟩
  | x :: xs, y :: ys, bIn, gs, hwf, hxs, hys, hb => by
    dsimp only [subBitsAux]
    let r1 := mkXor n₀ gs x y
    let r2 := mkXor n₀ r1.1 r1.2 bIn
    let r3 := mkNot n₀ r2.1 x
    let r4 := mkOr n₀ r3.1 y bIn
    let r5 := mkAnd n₀ r4.1 r3.2 r4.2
    let r6 := mkAnd n₀ r5.1 y bIn
    let r7 := mkOr n₀ r6.1 r5.2 r6.2
    have hx := hxs x List.mem_cons_self
    have hy := hys y List.mem_cons_self
    dsimp only [nextW] at hx hy hb
    have h1 := mkXor_wf hwf hx hy
    have hr1 : r1.2 < nextW n₀ r1.1 := by simp [r1, mkXor, emitGate, nextW]
    have hb1 : bIn < nextW n₀ r1.1 := by simp [r1, mkXor, emitGate, nextW]; omega
    have h2 := mkXor_wf h1 hr1 hb1
    have hx2 : x < nextW n₀ r2.1 := by simp [r2, r1, mkXor, emitGate, nextW]; omega
    have h3 := mkNot_wf h2 hx2
    have hy3 : y < nextW n₀ r3.1 := by simp [r3, r2, r1, mkNot, mkXor, emitGate, nextW]; omega
    have hb3 : bIn < nextW n₀ r3.1 := by simp [r3, r2, r1, mkNot, mkXor, emitGate, nextW]; omega
    have h4 := mkOr_wf h3 hy3 hb3
    have hr3_4 : r3.2 < nextW n₀ r4.1 := by simp [r4, r3, mkOr, mkNot, emitGate, nextW]
    have hr4_4 : r4.2 < nextW n₀ r4.1 := by simp [r4, mkOr, emitGate, nextW]
    have h5 := mkAnd_wf h4 hr3_4 hr4_4
    have hy5 : y < nextW n₀ r5.1 := by
      simp [r5, r4, r3, r2, r1, mkAnd, mkOr, mkNot, mkXor, emitGate, nextW]; omega
    have hb5 : bIn < nextW n₀ r5.1 := by
      simp [r5, r4, r3, r2, r1, mkAnd, mkOr, mkNot, mkXor, emitGate, nextW]; omega
    have h6 := mkAnd_wf h5 hy5 hb5
    have hr5_6 : r5.2 < nextW n₀ r6.1 := by simp [r6, r5, mkAnd, emitGate, nextW]
    have hr6_6 : r6.2 < nextW n₀ r6.1 := by simp [r6, mkAnd, emitGate, nextW]
    have h7 := mkOr_wf h6 hr5_6 hr6_6
    have hlen7 : gs.length + 7 = r7.1.length := by
      simp [r7, r6, r5, r4, r3, r2, r1, mkOr, mkAnd, mkNot, mkXor, emitGate]
    have hnext7 : nextW n₀ gs ≤ nextW n₀ r7.1 := by dsimp only [nextW]; omega
    have hsub := subBitsAux_wf_out n₀ xs ys r7.2 r7.1 h7
      (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hnext7)
      (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hnext7)
      (by simp [r7, mkOr, emitGate, nextW])
    refine ⟨hsub.1, ?_, hsub.2.2.1, ?_⟩
    · have hle_len : gs.length ≤ r7.1.length := by omega
      exact le_trans hle_len hsub.2.1
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hw2 : r2.2 < nextW n₀ r7.1 := by
        simp [r7, r6, r5, r4, r3, r2, r1, mkOr, mkAnd, mkNot, mkXor, emitGate, nextW]
      exact Nat.lt_of_lt_of_le hw2 (Nat.add_le_add_left hsub.2.1 n₀)
    · exact hsub.2.2.2 w hw'

lemma subBitsAux_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) :
    ∀ (xs ys : List ℕ) (bIn : ℕ), xs.length = ys.length →
      (∀ x ∈ xs, x < nextW n₀ gs) → (∀ y ∈ ys, y < nextW n₀ gs) → bIn < nextW n₀ gs →
      let res := subBitsAux n₀ gs xs ys bIn
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length = gs.length + 7 * xs.length ∧
        res.2.1.length = xs.length ∧
        res.2.2 < nextW n₀ res.1 ∧
        (∀ w ∈ res.2.1, w < nextW n₀ res.1) ∧
        bitsToNat (res.2.1.map env') + bitsToNat (ys.map env) + (if env bIn then 1 else 0) =
          bitsToNat (xs.map env) + 2 ^ xs.length * (if env' res.2.2 then 1 else 0)
  | [], [], bIn, _, _, _, hb => by
    dsimp only [subBitsAux]
    refine ⟨env, wireExt_refl hm, rfl, rfl, hb, (fun _ h => by cases h), (by simp [bitsToNat])⟩
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, bIn, hlen, hxs, hys, hb => by
    dsimp only [subBitsAux]
    let r1 := mkXor n₀ gs x y
    let r2 := mkXor n₀ r1.1 r1.2 bIn
    let r3 := mkNot n₀ r2.1 x
    let r4 := mkOr n₀ r3.1 y bIn
    let r5 := mkAnd n₀ r4.1 r3.2 r4.2
    let r6 := mkAnd n₀ r5.1 y bIn
    let r7 := mkOr n₀ r6.1 r5.2 r6.2
    have hx := hxs x List.mem_cons_self
    have hy := hys y List.mem_cons_self
    dsimp only [nextW] at hx hy hb
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkXor_spec hm hx hy
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ :=
      mkXor_spec hx1.1 hw1 (Nat.lt_of_lt_of_le hb (Nat.add_le_add_left hx1.2.1 n₀))
    have hx12 := wireExt_trans hx1 hx2
    obtain ⟨e3, hx3, hl3, hw3, he3⟩ :=
      mkNot_spec hx2.1 (Nat.lt_of_lt_of_le hx (Nat.add_le_add_left hx12.2.1 n₀))
    have hx13 := wireExt_trans hx12 hx3
    obtain ⟨e4, hx4, hl4, hw4, he4⟩ :=
      mkOr_spec hx3.1 (Nat.lt_of_lt_of_le hy (Nat.add_le_add_left hx13.2.1 n₀))
        (Nat.lt_of_lt_of_le hb (Nat.add_le_add_left hx13.2.1 n₀))
    have hx14 := wireExt_trans hx13 hx4
    obtain ⟨e5, hx5, hl5, hw5, he5⟩ :=
      mkAnd_spec hx4.1 (Nat.lt_of_lt_of_le hw3 (Nat.add_le_add_left hx4.2.1 n₀)) hw4
    have hx15 := wireExt_trans hx14 hx5
    obtain ⟨e6, hx6, hl6, hw6, he6⟩ :=
      mkAnd_spec hx5.1 (Nat.lt_of_lt_of_le hy (Nat.add_le_add_left hx15.2.1 n₀))
        (Nat.lt_of_lt_of_le hb (Nat.add_le_add_left hx15.2.1 n₀))
    have hx16 := wireExt_trans hx15 hx6
    obtain ⟨e7, hx7, hl7, hw7, he7⟩ :=
      mkOr_spec hx6.1 (Nat.lt_of_lt_of_le hw5 (Nat.add_le_add_left hx6.2.1 n₀)) hw6
    have hx17 := wireExt_trans hx16 hx7
    have hnext7 : nextW n₀ gs ≤ nextW n₀ r7.1 := Nat.add_le_add_left hx17.2.1 n₀
    obtain ⟨e8, hx8, hl8, hlen8, hw8_bout, hw8_out, he8⟩ :=
      subBitsAux_spec hx7.1 xs ys r7.2
        (by simp only [List.length_cons, Nat.succ.injEq] at hlen; exact hlen)
        (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hnext7)
        (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hnext7)
        hw7
    have hl17 : r7.1.length = gs.length + 7 := by
      simp only [r7, r6, r5, r4, r3, r2, r1, mkOr, mkAnd, mkNot, mkXor, emitGate,
        List.length_append, List.length_singleton]
    have hl8' : (subBitsAux n₀ r7.1 xs ys r7.2).1.length = gs.length + 7 + 7 * xs.length := by
      rw [hl8, hl17]
    dsimp only [r7, r6, r5, r4, r3, r2, r1] at hl8' hlen8 hw8_bout
    refine ⟨e8, wireExt_trans hx17 hx8, by rw [hl8']; simp only [List.length_cons]; ring,
      by simp only [List.length_cons, hlen8], hw8_bout, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · have h28 := (wireExt_trans hx3 (wireExt_trans hx4 (wireExt_trans hx5
            (wireExt_trans hx6 (wireExt_trans hx7 hx8))))).2.1
        exact Nat.lt_of_lt_of_le hw2 (Nat.add_le_add_left h28 n₀)
      · exact hw8_out w hw'
    · have hxs_m : xs.map e7 = xs.map env :=
        wireExt_map_eval hx17 (fun u hu => hxs u (List.mem_cons_of_mem x hu))
      have hys_m : ys.map e7 = ys.map env :=
        wireExt_map_eval hx17 (fun u hu => hys u (List.mem_cons_of_mem y hu))
      have h_bit : e8 r2.2 = xor (xor (env x) (env y)) (env bIn) := by
        rw [(wireExt_trans hx3 (wireExt_trans hx4 (wireExt_trans hx5
            (wireExt_trans hx6 (wireExt_trans hx7 hx8))))).2.2 _ hw2, he2,
          he1, hx1.2.2 _ hb]
      have h_bout : e7 r7.2 = ((!env x && (env y || env bIn)) || (env y && env bIn)) := by
        rw [he7, hx6.2.2 _ hw5, he5,
          hx4.2.2 _ hw3, he3, hx12.2.2 _ hx, he4,
          hx13.2.2 _ hy, hx13.2.2 _ hb, he6, hx15.2.2 _ hy, hx15.2.2 _ hb]
      rw [hxs_m, hys_m, h_bout] at he8
      have he8' := congrArg (2 * ·) he8
      rw [List.map_cons, bitsToNat, h_bit, List.length_cons, pow_succ']
      have h1bit : (if xor (xor (env x) (env y)) (env bIn) then 1 else 0) +
          (if env y then 1 else 0) + (if env bIn then 1 else 0) =
          (if env x then 1 else 0) +
          2 * (if ((!env x && (env y || env bIn)) || (env y && env bIn)) then 1 else 0) := by
        cases env x <;> cases env y <;> cases env bIn <;> decide
      simp only [List.map_cons, bitsToNat]
      linarith [he8', h1bit]

def subBitsWires (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ) : List TermGate × List ℕ :=
  let r0 := mkConst n₀ gs false
  let r1 := subBitsAux n₀ r0.1 xs ys r0.2
  (r1.1, r1.2.1)

lemma subBitsWires_wf_out (n₀ : ℕ) (gs : List TermGate) (hwf : GatesWF n₀ gs)
    (h0 : 0 < nextW n₀ gs) (xs ys : List ℕ)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs) :
    GatesWF n₀ (subBitsWires n₀ gs xs ys).1 ∧
      gs.length ≤ (subBitsWires n₀ gs xs ys).1.length ∧
      ∀ w ∈ (subBitsWires n₀ gs xs ys).2, w < nextW n₀ (subBitsWires n₀ gs xs ys).1 := by
  dsimp only [subBitsWires]
  have h1 := mkConst_wf hwf h0 false
  have hnext1 : nextW n₀ gs ≤ nextW n₀ (mkConst n₀ gs false).1 := by
    simp [mkConst, emitGate, nextW]
  have hw0 : (mkConst n₀ gs false).2 < nextW n₀ (mkConst n₀ gs false).1 := by
    simp [mkConst, emitGate, nextW]
  have hsub := subBitsAux_wf_out n₀ xs ys _ _ h1
    (fun u hu => Nat.lt_of_lt_of_le (hxs u hu) hnext1)
    (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext1) hw0
  exact ⟨hsub.1, le_trans (by simp [mkConst, emitGate]) hsub.2.1, hsub.2.2.2⟩

lemma subBitsWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs)
    (hle : bitsToNat (ys.map env) ≤ bitsToNat (xs.map env)) :
    let res := subBitsWires n₀ gs xs ys
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 7 * xs.length + 1 ∧
      res.2.length = xs.length ∧
      (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
      bitsToNat (res.2.map env') = bitsToNat (xs.map env) - bitsToNat (ys.map env) := by
  dsimp only [subBitsWires]
  obtain ⟨e0, hx0, hl0, hw0, he0⟩ := mkConst_spec hm h0 false
  have hnext0 : nextW n₀ gs ≤ nextW n₀ (mkConst n₀ gs false).1 :=
    Nat.add_le_add_left hx0.2.1 n₀
  obtain ⟨e1, hx1, hl1, hlen1, hw1_cout, hw1_out, he1⟩ :=
    subBitsAux_spec hx0.1 xs ys _ hlen
      (fun u hu => Nat.lt_of_lt_of_le (hxs u hu) hnext0)
      (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext0) hw0
  refine ⟨e1, wireExt_trans hx0 hx1, by omega, hlen1, hw1_out, ?_⟩
  rw [wireExt_map_eval hx0 hxs, wireExt_map_eval hx0 hys, he0] at he1
  have hlt : bitsToNat (List.map e1 (subBitsAux n₀ (mkConst n₀ gs false).1
      xs ys (mkConst n₀ gs false).2).2.1) < 2 ^ xs.length := by
    simpa [hlen1] using bitsToNat_lt (List.map e1 (subBitsAux n₀ (mkConst n₀ gs false).1
      xs ys (mkConst n₀ gs false).2).2.1)
  cases hcb : e1 (subBitsAux n₀ (mkConst n₀ gs false).1 xs ys (mkConst n₀ gs false).2).2.2
  · simp [hcb] at he1; omega
  · have hxs_lt := bitsToNat_lt (xs.map env)
    simp [hcb] at he1; omega

/-- Comparator helper evaluating `<` (or `≤` when initial `acc` is `true`). -/
def cmpBitsAux (n₀ : ℕ) (gs : List TermGate) :
    List ℕ → List ℕ → ℕ → List TermGate × ℕ
  | x :: xs, y :: ys, acc =>
    let r1 := mkNot n₀ gs x
    let r2 := mkAnd n₀ r1.1 r1.2 y
    let r3 := mkOr n₀ r2.1 r1.2 y
    let r4 := mkAnd n₀ r3.1 r3.2 acc
    let r5 := mkOr n₀ r4.1 r2.2 r4.2
    cmpBitsAux n₀ r5.1 xs ys r5.2
  | _, _, acc => (gs, acc)

lemma cmpBitsAux_wf_out (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (acc : ℕ) (gs : List TermGate),
      GatesWF n₀ gs → (∀ x ∈ xs, x < nextW n₀ gs) →
      (∀ y ∈ ys, y < nextW n₀ gs) → acc < nextW n₀ gs →
      GatesWF n₀ (cmpBitsAux n₀ gs xs ys acc).1 ∧
        gs.length ≤ (cmpBitsAux n₀ gs xs ys acc).1.length ∧
        (cmpBitsAux n₀ gs xs ys acc).2 < nextW n₀ (cmpBitsAux n₀ gs xs ys acc).1
  | [], _, acc, gs, hwf, _, _, hacc => ⟨hwf, le_refl _, hacc⟩
  | _ :: _, [], acc, gs, hwf, _, _, hacc => ⟨hwf, le_refl _, hacc⟩
  | x :: xs, y :: ys, acc, gs, hwf, hxs, hys, hacc => by
    dsimp only [cmpBitsAux]
    let r1 := mkNot n₀ gs x
    let r2 := mkAnd n₀ r1.1 r1.2 y
    let r3 := mkOr n₀ r2.1 r1.2 y
    let r4 := mkAnd n₀ r3.1 r3.2 acc
    let r5 := mkOr n₀ r4.1 r2.2 r4.2
    have hx := hxs x List.mem_cons_self
    have hy := hys y List.mem_cons_self
    dsimp only [nextW] at hx hy hacc
    have h1 := mkNot_wf hwf hx
    have hr1 : r1.2 < nextW n₀ r1.1 := by simp [r1, mkNot, emitGate, nextW]
    have hy1 : y < nextW n₀ r1.1 := by simp [r1, mkNot, emitGate, nextW]; omega
    have h2 := mkAnd_wf h1 hr1 hy1
    have hr1_2 : r1.2 < nextW n₀ r2.1 := by simp [r2, r1, mkAnd, mkNot, emitGate, nextW]
    have hy2 : y < nextW n₀ r2.1 := by simp [r2, r1, mkAnd, mkNot, emitGate, nextW]; omega
    have h3 := mkOr_wf h2 hr1_2 hy2
    have hr3 : r3.2 < nextW n₀ r3.1 := by simp [r3, mkOr, emitGate, nextW]
    have hacc3 : acc < nextW n₀ r3.1 := by
      simp [r3, r2, r1, mkOr, mkAnd, mkNot, emitGate, nextW]; omega
    have h4 := mkAnd_wf h3 hr3 hacc3
    have hr2_4 : r2.2 < nextW n₀ r4.1 := by
      simp [r4, r3, r2, mkAnd, mkOr, emitGate, nextW]
    have hr4 : r4.2 < nextW n₀ r4.1 := by simp [r4, mkAnd, emitGate, nextW]
    have h5 := mkOr_wf h4 hr2_4 hr4
    have hlen5 : gs.length + 5 = r5.1.length := by
      simp [r5, r4, r3, r2, r1, mkOr, mkAnd, mkNot, emitGate]
    have hnext5 : nextW n₀ gs ≤ nextW n₀ r5.1 := by dsimp only [nextW]; omega
    have hsub := cmpBitsAux_wf_out n₀ xs ys r5.2 r5.1 h5
      (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hnext5)
      (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hnext5)
      (by simp [r5, mkOr, emitGate, nextW])
    change GatesWF n₀ (cmpBitsAux n₀ r5.1 xs ys r5.2).1 ∧
        gs.length ≤ (cmpBitsAux n₀ r5.1 xs ys r5.2).1.length ∧
        (cmpBitsAux n₀ r5.1 xs ys r5.2).2 < nextW n₀ (cmpBitsAux n₀ r5.1 xs ys r5.2).1
    exact ⟨hsub.1, by omega, hsub.2.2⟩

lemma cmpBitsAux_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) :
    ∀ (xs ys : List ℕ) (acc : ℕ), xs.length = ys.length →
      (∀ x ∈ xs, x < nextW n₀ gs) → (∀ y ∈ ys, y < nextW n₀ gs) → acc < nextW n₀ gs →
      let res := cmpBitsAux n₀ gs xs ys acc
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length = gs.length + 5 * xs.length ∧
        res.2 < nextW n₀ res.1 ∧
        env' res.2 =
          if bitsToNat (xs.map env) < bitsToNat (ys.map env) then true
          else if bitsToNat (xs.map env) = bitsToNat (ys.map env) then env acc else false
  | [], [], acc, _, _, _, hacc =>
    ⟨env, wireExt_refl hm, rfl, hacc, by simp [cmpBitsAux, bitsToNat]⟩
  | x :: xs, y :: ys, acc, hlen, hxs, hys, hacc => by
    dsimp only [cmpBitsAux]
    let r1 := mkNot n₀ gs x
    let r2 := mkAnd n₀ r1.1 r1.2 y
    let r3 := mkOr n₀ r2.1 r1.2 y
    let r4 := mkAnd n₀ r3.1 r3.2 acc
    let r5 := mkOr n₀ r4.1 r2.2 r4.2
    have hx := hxs x List.mem_cons_self
    have hy := hys y List.mem_cons_self
    dsimp only [nextW] at hx hy hacc
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkNot_spec hm hx
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ :=
      mkAnd_spec hx1.1 hw1 (Nat.lt_of_lt_of_le hy (Nat.add_le_add_left hx1.2.1 n₀))
    have hx12 := wireExt_trans hx1 hx2
    obtain ⟨e3, hx3, hl3, hw3, he3⟩ :=
      mkOr_spec hx2.1 (Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hx2.2.1 n₀))
        (Nat.lt_of_lt_of_le hy (Nat.add_le_add_left hx12.2.1 n₀))
    have hx13 := wireExt_trans hx12 hx3
    obtain ⟨e4, hx4, hl4, hw4, he4⟩ :=
      mkAnd_spec hx3.1 hw3 (Nat.lt_of_lt_of_le hacc (Nat.add_le_add_left hx13.2.1 n₀))
    have hx14 := wireExt_trans hx13 hx4
    obtain ⟨e5, hx5, hl5, hw5, he5⟩ :=
      mkOr_spec hx4.1 (Nat.lt_of_lt_of_le hw2 (Nat.add_le_add_left (wireExt_trans hx3 hx4).2.1 n₀))
        hw4
    have hx15 := wireExt_trans hx14 hx5
    have hnext5 : nextW n₀ gs ≤ nextW n₀ r5.1 := Nat.add_le_add_left hx15.2.1 n₀
    obtain ⟨e6, hx6, hl6, hw6, he6⟩ :=
      cmpBitsAux_spec hx5.1 xs ys r5.2 (Nat.succ.inj hlen)
        (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hnext5)
        (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hnext5)
        hw5
    refine ⟨e6, wireExt_trans hx15 hx6, ?_, hw6, ?_⟩
    · change (cmpBitsAux n₀ r5.1 xs ys r5.2).1.length = gs.length + 5 * (x :: xs).length
      rw [hl6, hl5, hl4, hl3, hl2, hl1]
      simp only [List.length_cons]; ring
    have hxs_m : xs.map e5 = xs.map env :=
      wireExt_map_eval hx15 (fun u hu => hxs u (List.mem_cons_of_mem x hu))
    have hys_m : ys.map e5 = ys.map env :=
      wireExt_map_eval hx15 (fun u hu => hys u (List.mem_cons_of_mem y hu))
    have h_acc' : e5 r5.2 =
        ((!env x && env y) || ((!env x || env y) && env acc)) := by
      have hy_1 := Nat.lt_of_lt_of_le hy (Nat.add_le_add_left hx1.2.1 n₀)
      have h_r2 : e4 r2.2 = (!env x && env y) := by
        change e4 (mkAnd n₀ (mkNot n₀ gs x).1 (mkNot n₀ gs x).2 y).2 = _
        rw [(wireExt_trans hx3 hx4).2.2 _ hw2, he2, he1, hx1.2.2 _ hy]
      have h_r4 : e4 r4.2 = ((!env x || env y) && env acc) := by
        change e4 (mkAnd n₀ _ _ acc).2 = _
        rw [he4, he3, hx2.2.2 _ hw1, he1, hx2.2.2 _ hy_1, hx1.2.2 _ hy, hx13.2.2 _ hacc]
      have h_r5 : e5 r5.2 = (e4 r2.2 || e4 r4.2) := by
        change e5 (mkOr n₀ _ _ _).2 = _
        rw [he5]
      rw [h_r5, h_r2, h_r4]
    rw [he6, hxs_m, hys_m, h_acc']
    simp only [List.map_cons, bitsToNat]
    set a := bitsToNat (xs.map env)
    set b := bitsToNat (ys.map env)
    cases hbx : env x <;> cases hby : env y <;> cases hba : env acc <;>
      by_cases hab : a < b <;> by_cases heq : a = b <;>
      simp [hab, heq] <;> omega

def leBitsWires (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ) : List TermGate × ℕ :=
  let r0 := mkConst n₀ gs true
  cmpBitsAux n₀ r0.1 xs ys r0.2

def ltBitsWires (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ) : List TermGate × ℕ :=
  let r0 := mkConst n₀ gs false
  cmpBitsAux n₀ r0.1 xs ys r0.2

lemma leBitsWires_wf_out (n₀ : ℕ) (gs : List TermGate) (hwf : GatesWF n₀ gs)
    (h0 : 0 < nextW n₀ gs) (xs ys : List ℕ)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs) :
    GatesWF n₀ (leBitsWires n₀ gs xs ys).1 ∧
      gs.length ≤ (leBitsWires n₀ gs xs ys).1.length ∧
      (leBitsWires n₀ gs xs ys).2 < nextW n₀ (leBitsWires n₀ gs xs ys).1 := by
  dsimp only [leBitsWires]
  have h1 := mkConst_wf hwf h0 true
  have hnext1 : nextW n₀ gs ≤ nextW n₀ (mkConst n₀ gs true).1 := by
    simp [mkConst, emitGate, nextW]
  have hsub := cmpBitsAux_wf_out n₀ xs ys (mkConst n₀ gs true).2 (mkConst n₀ gs true).1 h1
    (fun u hu => Nat.lt_of_lt_of_le (hxs u hu) hnext1)
    (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext1) (by simp [mkConst, emitGate, nextW])
  exact ⟨hsub.1, le_trans (by simp [mkConst, emitGate]) hsub.2.1, hsub.2.2⟩

lemma ltBitsWires_wf_out (n₀ : ℕ) (gs : List TermGate) (hwf : GatesWF n₀ gs)
    (h0 : 0 < nextW n₀ gs) (xs ys : List ℕ)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs) :
    GatesWF n₀ (ltBitsWires n₀ gs xs ys).1 ∧
      gs.length ≤ (ltBitsWires n₀ gs xs ys).1.length ∧
      (ltBitsWires n₀ gs xs ys).2 < nextW n₀ (ltBitsWires n₀ gs xs ys).1 := by
  dsimp only [ltBitsWires]
  have h1 := mkConst_wf hwf h0 false
  have hnext1 : nextW n₀ gs ≤ nextW n₀ (mkConst n₀ gs false).1 := by
    simp [mkConst, emitGate, nextW]
  have hsub := cmpBitsAux_wf_out n₀ xs ys (mkConst n₀ gs false).2 (mkConst n₀ gs false).1 h1
    (fun u hu => Nat.lt_of_lt_of_le (hxs u hu) hnext1)
    (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext1) (by simp [mkConst, emitGate, nextW])
  exact ⟨hsub.1, le_trans (by simp [mkConst, emitGate]) hsub.2.1, hsub.2.2⟩

lemma leBitsWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs) :
    let res := leBitsWires n₀ gs xs ys
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 5 * xs.length + 1 ∧
      res.2 < nextW n₀ res.1 ∧
      env' res.2 = decide (bitsToNat (xs.map env) ≤ bitsToNat (ys.map env)) := by
  dsimp only [leBitsWires]
  obtain ⟨e0, hx0, hl0, hw0, he0⟩ := mkConst_spec hm h0 true
  have hnext0 : nextW n₀ gs ≤ nextW n₀ (mkConst n₀ gs true).1 :=
    Nat.add_le_add_left hx0.2.1 n₀
  obtain ⟨e1, hx1, hl1, hw1, he1⟩ := cmpBitsAux_spec hx0.1 xs ys _ hlen
    (fun u hu => Nat.lt_of_lt_of_le (hxs u hu) hnext0)
    (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext0) hw0
  refine ⟨e1, wireExt_trans hx0 hx1, by omega, hw1, ?_⟩
  rw [he1, wireExt_map_eval hx0 hxs, wireExt_map_eval hx0 hys, he0]
  by_cases hlt : bitsToNat (xs.map env) < bitsToNat (ys.map env) <;>
    by_cases heq : bitsToNat (xs.map env) = bitsToNat (ys.map env) <;>
    simp [hlt, heq] <;> omega

lemma ltBitsWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hys : ∀ y ∈ ys, y < nextW n₀ gs) :
    let res := ltBitsWires n₀ gs xs ys
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + 5 * xs.length + 1 ∧
      res.2 < nextW n₀ res.1 ∧
      env' res.2 = decide (bitsToNat (xs.map env) < bitsToNat (ys.map env)) := by
  dsimp only [ltBitsWires]
  obtain ⟨e0, hx0, hl0, hw0, he0⟩ := mkConst_spec hm h0 false
  have hnext0 : nextW n₀ gs ≤ nextW n₀ (mkConst n₀ gs false).1 :=
    Nat.add_le_add_left hx0.2.1 n₀
  obtain ⟨e1, hx1, hl1, hw1, he1⟩ := cmpBitsAux_spec hx0.1 xs ys _ hlen
    (fun u hu => Nat.lt_of_lt_of_le (hxs u hu) hnext0)
    (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext0) hw0
  refine ⟨e1, wireExt_trans hx0 hx1, by omega, hw1, ?_⟩
  rw [he1, wireExt_map_eval hx0 hxs, wireExt_map_eval hx0 hys, he0]
  by_cases hlt : bitsToNat (xs.map env) < bitsToNat (ys.map env) <;>
    by_cases heq : bitsToNat (xs.map env) = bitsToNat (ys.map env) <;>
    simp [hlt, heq]

/-- Helper masking `ys` by single bit `x`. -/
def maskWiresAux (n₀ : ℕ) (x : ℕ) : List TermGate → List ℕ → List TermGate × List ℕ
  | g, [] => (g, [])
  | g, y :: ys =>
    let r1 := mkAnd n₀ g x y
    let r2 := maskWiresAux n₀ x r1.1 ys
    (r2.1, r1.2 :: r2.2)

lemma maskWiresAux_wf_out (n₀ x : ℕ) :
    ∀ (ys : List ℕ) (gs : List TermGate),
      GatesWF n₀ gs → x < nextW n₀ gs → (∀ y ∈ ys, y < nextW n₀ gs) →
      GatesWF n₀ (maskWiresAux n₀ x gs ys).1 ∧
        gs.length ≤ (maskWiresAux n₀ x gs ys).1.length ∧
        ∀ w ∈ (maskWiresAux n₀ x gs ys).2, w < nextW n₀ (maskWiresAux n₀ x gs ys).1
  | [], gs, hwf, _, _ => ⟨hwf, le_refl _, fun _ h => by simp [maskWiresAux] at h⟩
  | y :: ys, gs, hwf, hx, hys => by
    dsimp only [maskWiresAux]
    have h1 := mkAnd_wf hwf hx (hys y List.mem_cons_self)
    have hl1 : (mkAnd n₀ gs x y).1.length = gs.length + 1 := by simp [mkAnd, emitGate]
    have hnext1 : nextW n₀ gs ≤ nextW n₀ (mkAnd n₀ gs x y).1 := by
      dsimp only [nextW]; omega
    have hw1 : (mkAnd n₀ gs x y).2 < nextW n₀ (mkAnd n₀ gs x y).1 := by
      simp [mkAnd, emitGate, nextW]
    have hsub := maskWiresAux_wf_out n₀ x ys (mkAnd n₀ gs x y).1 h1
      (Nat.lt_of_lt_of_le hx hnext1)
      (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hnext1)
    refine ⟨hsub.1, by omega, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hsub.2.1 n₀)
    · exact hsub.2.2 w hw'

lemma maskWiresAux_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (x : ℕ) (hx : x < nextW n₀ gs) :
    ∀ (ys : List ℕ), (∀ y ∈ ys, y < nextW n₀ gs) →
      let res := maskWiresAux n₀ x gs ys
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length = gs.length + ys.length ∧
        res.2.length = ys.length ∧
        (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
        bitsToNat (res.2.map env') = if env x then bitsToNat (ys.map env) else 0
  | [], _ => by
    dsimp only [maskWiresAux]
    refine ⟨env, wireExt_refl hm, rfl, rfl, (fun _ h => by cases h), (by simp [bitsToNat])⟩
  | y :: ys, hys => by
    dsimp only [maskWiresAux]
    have hy := hys y List.mem_cons_self
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkAnd_spec hm hx hy
    have hnext1 : nextW n₀ gs ≤ nextW n₀ (mkAnd n₀ gs x y).1 :=
      Nat.add_le_add_left hx1.2.1 n₀
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ :=
      maskWiresAux_spec hx1.1 x (Nat.lt_of_lt_of_le hx hnext1) ys
        (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem y hu)) hnext1)
    refine ⟨e2, wireExt_trans hx1 hx2, by simp only [List.length_cons] at *; omega,
      by simp [hlen2], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hx2.2.1 n₀)
      · exact hw2 w hw'
    · have hys_m : ys.map e1 = ys.map env :=
        wireExt_map_eval hx1 (fun u hu => hys u (List.mem_cons_of_mem y hu))
      rw [List.map_cons, bitsToNat, hx2.2.2 _ hw1, he1, he2, hx1.2.2 _ hx, hys_m]
      by_cases hx_b : env x = true <;> by_cases hy_b : env y = true <;>
        simp [hx_b, hy_b, bitsToNat]

/-- Helper mapping `ys` masked by single bit `x`, padded with `padLen` zero wires at MSB. -/
def maskAndPadWires (n₀ : ℕ) (gs : List TermGate) (x : ℕ) (ys : List ℕ) (padLen : ℕ) :
    List TermGate × List ℕ :=
  let rMain := maskWiresAux n₀ x gs ys
  let rZ := constNatWires n₀ rMain.1 padLen 0
  (rZ.1, rMain.2 ++ rZ.2)

lemma maskAndPadWires_wf_out (n₀ : ℕ) (gs : List TermGate) (hwf : GatesWF n₀ gs)
    (h0 : 0 < nextW n₀ gs) (x : ℕ) (hx : x < nextW n₀ gs)
    (ys : List ℕ) (hys : ∀ y ∈ ys, y < nextW n₀ gs) (padLen : ℕ) :
    GatesWF n₀ (maskAndPadWires n₀ gs x ys padLen).1 ∧
      gs.length ≤ (maskAndPadWires n₀ gs x ys padLen).1.length ∧
      ∀ w ∈ (maskAndPadWires n₀ gs x ys padLen).2,
        w < nextW n₀ (maskAndPadWires n₀ gs x ys padLen).1 := by
  dsimp only [maskAndPadWires]
  have h1 := maskWiresAux_wf_out n₀ x ys gs hwf hx hys
  have h01 : 0 < nextW n₀ (maskWiresAux n₀ x gs ys).1 :=
    Nat.lt_of_lt_of_le h0 (Nat.add_le_add_left h1.2.1 n₀)
  have h2 := constNatWires_wf_out n₀ padLen 0 (maskWiresAux n₀ x gs ys).1 h1.1 h01
  refine ⟨h2.1, le_trans h1.2.1 h2.2.1, ?_⟩
  intro w hw
  rcases List.mem_append.mp hw with hw1 | hw2
  · exact Nat.lt_of_lt_of_le (h1.2.2 w hw1) (Nat.add_le_add_left h2.2.1 n₀)
  · exact h2.2.2 w hw2

lemma maskAndPadWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (x : ℕ) (hx : x < nextW n₀ gs) (ys : List ℕ) (hys : ∀ y ∈ ys, y < nextW n₀ gs)
    (padLen : ℕ) :
    let res := maskAndPadWires n₀ gs x ys padLen
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + ys.length + padLen ∧
      res.2.length = ys.length + padLen ∧
      (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
      bitsToNat (res.2.map env') = if env x then bitsToNat (ys.map env) else 0 := by
  dsimp only [maskAndPadWires]
  obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ := maskWiresAux_spec hm x hx ys hys
  have h01 : 0 < nextW n₀ (maskWiresAux n₀ x gs ys).1 :=
    Nat.lt_of_lt_of_le h0 (Nat.add_le_add_left hx1.2.1 n₀)
  obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ := constNatWires_spec hx1.1 h01 padLen 0
  refine ⟨e2, wireExt_trans hx1 hx2, by omega, by simp [hlen1, hlen2], ?_, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hwa | hwb
    · exact Nat.lt_of_lt_of_le (hw1 w hwa) (Nat.add_le_add_left hx2.2.1 n₀)
    · exact hw2 w hwb
  · rw [List.map_append, bitsToNat_append, wireExt_map_eval hx2 hw1, he1, he2,
      Nat.zero_mod, mul_zero, add_zero]

/-- Binary multiplier returning `xs.length + ys.length` wires for `xs * ys`. -/
def mulBitsWires (n₀ : ℕ) (gs : List TermGate) :
    List ℕ → List ℕ → List TermGate × List ℕ
  | [], ys => constNatWires n₀ gs ys.length 0
  | x :: xs, ys =>
    let sub := mulBitsWires n₀ gs xs ys
    let rZero := mkConst n₀ sub.1 false
    let shifted := rZero.2 :: sub.2
    let term := maskAndPadWires n₀ rZero.1 x ys (xs.length + 1)
    addBitsWires n₀ term.1 shifted term.2

lemma mulBitsWires_wf_out (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (gs : List TermGate),
      GatesWF n₀ gs → 0 < nextW n₀ gs →
      (∀ x ∈ xs, x < nextW n₀ gs) → (∀ y ∈ ys, y < nextW n₀ gs) →
      GatesWF n₀ (mulBitsWires n₀ gs xs ys).1 ∧
        gs.length ≤ (mulBitsWires n₀ gs xs ys).1.length ∧
        ∀ w ∈ (mulBitsWires n₀ gs xs ys).2, w < nextW n₀ (mulBitsWires n₀ gs xs ys).1
  | [], ys, gs, hwf, h0, _, _ => constNatWires_wf_out n₀ ys.length 0 gs hwf h0
  | x :: xs, ys, gs, hwf, h0, hxs, hys => by
    dsimp only [mulBitsWires]
    let sub := mulBitsWires n₀ gs xs ys
    let rZero := mkConst n₀ sub.1 false
    let term := maskAndPadWires n₀ rZero.1 x ys (xs.length + 1)
    have hsub := mulBitsWires_wf_out n₀ xs ys gs hwf h0
      (fun u hu => hxs u (List.mem_cons_of_mem x hu)) hys
    have hnext1 : nextW n₀ gs ≤ nextW n₀ sub.1 :=
      Nat.add_le_add_left hsub.2.1 n₀
    have h01 : 0 < nextW n₀ sub.1 := Nat.lt_of_lt_of_le h0 hnext1
    have hrz := mkConst_wf hsub.1 h01 false
    have hlrz : rZero.1.length = sub.1.length + 1 := by simp [rZero, mkConst, emitGate]
    have hnext2 : nextW n₀ gs ≤ nextW n₀ rZero.1 := by
      dsimp only [nextW] at *; omega
    have h02 : 0 < nextW n₀ rZero.1 := Nat.lt_of_lt_of_le h0 hnext2
    have hterm := maskAndPadWires_wf_out n₀ rZero.1 hrz h02 x
      (Nat.lt_of_lt_of_le (hxs x List.mem_cons_self) hnext2) ys
      (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext2) (xs.length + 1)
    have hnext3 : nextW n₀ rZero.1 ≤ nextW n₀ term.1 :=
      Nat.add_le_add_left hterm.2.1 n₀
    have h03 : 0 < nextW n₀ term.1 :=
      Nat.lt_of_lt_of_le h02 hnext3
    have hsh_lt : ∀ w ∈ rZero.2 :: sub.2, w < nextW n₀ term.1 := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · have : rZero.2 < nextW n₀ rZero.1 := by
          simp [rZero, mkConst, emitGate, nextW]
        exact Nat.lt_of_lt_of_le this hnext3
      · have h12 : sub.1.length ≤ rZero.1.length := by omega
        exact Nat.lt_of_lt_of_le (hsub.2.2 w hw')
          (Nat.add_le_add_left (le_trans h12 hterm.2.1) n₀)
    have hadd := addBitsWires_wf_out n₀ term.1 hterm.1 h03 (rZero.2 :: sub.2) term.2
      hsh_lt hterm.2.2
    change GatesWF n₀ (addBitsWires n₀ term.1 (rZero.2 :: sub.2) term.2).1 ∧
      gs.length ≤ (addBitsWires n₀ term.1 (rZero.2 :: sub.2) term.2).1.length ∧
      ∀ w ∈ (addBitsWires n₀ term.1 (rZero.2 :: sub.2) term.2).2,
        w < nextW n₀ (addBitsWires n₀ term.1 (rZero.2 :: sub.2) term.2).1
    have hr0_len : sub.1.length ≤ rZero.1.length := by
      dsimp only [rZero, mkConst, emitGate]
      rw [List.length_append, List.length_singleton]
      omega
    exact ⟨hadd.1, le_trans hsub.2.1 (le_trans hr0_len (le_trans hterm.2.1 hadd.2.1)),
      hadd.2.2⟩

lemma mulBitsWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs) :
    ∀ (xs ys : List ℕ),
      (∀ x ∈ xs, x < nextW n₀ gs) → (∀ y ∈ ys, y < nextW n₀ gs) →
      let res := mulBitsWires n₀ gs xs ys
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length ≤ gs.length + 8 * xs.length * (xs.length + ys.length + 1) + ys.length ∧
        res.2.length = xs.length + ys.length ∧
        (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
        bitsToNat (res.2.map env') = bitsToNat (xs.map env) * bitsToNat (ys.map env)
  | [], ys, _, _ => by
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ := constNatWires_spec hm h0 ys.length 0
    refine ⟨e1, hx1, by simp [mulBitsWires, hl1], by simp [mulBitsWires, hlen1], hw1, ?_⟩
    simp [mulBitsWires, bitsToNat, he1]
  | x :: xs, ys, hxs, hys => by
    dsimp only [mulBitsWires]
    let sub := mulBitsWires n₀ gs xs ys
    let rZero := mkConst n₀ sub.1 false
    let term := maskAndPadWires n₀ rZero.1 x ys (xs.length + 1)
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ := mulBitsWires_spec hm h0 xs ys
      (fun u hu => hxs u (List.mem_cons_of_mem x hu)) hys
    have h01 : 0 < nextW n₀ sub.1 :=
      Nat.lt_of_lt_of_le h0 (Nat.add_le_add_left hx1.2.1 n₀)
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ := mkConst_spec hx1.1 h01 false
    have hx12 := wireExt_trans hx1 hx2
    have hnext2 : nextW n₀ gs ≤ nextW n₀ rZero.1 :=
      Nat.add_le_add_left hx12.2.1 n₀
    have h02 : 0 < nextW n₀ rZero.1 := Nat.lt_of_lt_of_le h0 hnext2
    obtain ⟨e3, hx3, hl3, hlen3, hw3, he3⟩ := maskAndPadWires_spec hx2.1 h02 x
      (Nat.lt_of_lt_of_le (hxs x List.mem_cons_self) hnext2) ys
      (fun u hu => Nat.lt_of_lt_of_le (hys u hu) hnext2) (xs.length + 1)
    have hx23 := wireExt_trans hx2 hx3
    have hx13 := wireExt_trans hx1 hx23
    have h03 : 0 < nextW n₀ term.1 :=
      Nat.lt_of_lt_of_le h02 (Nat.add_le_add_left hx3.2.1 n₀)
    have hsh_lt : ∀ w ∈ rZero.2 :: sub.2, w < nextW n₀ term.1 := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Nat.lt_of_lt_of_le hw2 (Nat.add_le_add_left hx3.2.1 n₀)
      · exact Nat.lt_of_lt_of_le (hw1 w hw') (Nat.add_le_add_left hx23.2.1 n₀)
    have hsh_val : bitsToNat ((rZero.2 :: sub.2).map e3) =
        2 * (bitsToNat (xs.map env) * bitsToNat (ys.map env)) := by
      rw [List.map_cons, bitsToNat, hx3.2.2 _ hw2, he2, wireExt_map_eval hx23 hw1, he1]
      simp
    have hterm_val : bitsToNat (term.2.map e3) =
        if env x then bitsToNat (ys.map env) else 0 := by
      rw [he3, hx12.2.2 _ (hxs x List.mem_cons_self), wireExt_map_eval hx12 hys]
    have hno : bitsToNat ((rZero.2 :: sub.2).map e3) + bitsToNat (term.2.map e3) <
        2 ^ (rZero.2 :: sub.2).length := by
      dsimp only [sub, rZero, term] at hlen1 ⊢
      rw [hsh_val, hterm_val]
      simp only [List.length_cons, hlen1]
      have hx_lt := bitsToNat_lt (xs.map env)
      have hy_lt := bitsToNat_lt (ys.map env)
      simp only [List.length_map] at hx_lt hy_lt
      have hmul_bnd : ((if env x then 1 else 0) + 2 * bitsToNat (xs.map env)) *
          bitsToNat (ys.map env) < 2 ^ (xs.length + 1 + ys.length) := by
        rw [pow_add, pow_succ]
        have h1 : (if env x then 1 else 0) + 2 * bitsToNat (xs.map env) < 2 ^ xs.length * 2 := by
          cases env x <;> simp <;> omega
        exact Nat.mul_lt_mul_of_lt_of_lt h1 hy_lt
      have hpow_eq : 2 ^ (xs.length + 1 + ys.length) = 2 * 2 ^ (xs.length + ys.length) := by
        rw [show xs.length + 1 + ys.length = xs.length + ys.length + 1 from by omega, pow_succ']
      rw [hpow_eq] at hmul_bnd
      cases hbx : env x
      · rw [hbx] at hmul_bnd
        simp only [Bool.false_eq_true, ↓reduceIte] at hmul_bnd ⊢
        have h0_eq : (0 + 2 * bitsToNat (xs.map env)) * bitsToNat (ys.map env) =
            2 * (bitsToNat (xs.map env) * bitsToNat (ys.map env)) := by ring
        rw [pow_succ']
        linarith [hmul_bnd, h0_eq]
      · rw [hbx] at hmul_bnd
        simp only [↓reduceIte] at hmul_bnd ⊢
        have hmul_eq : (1 + 2 * bitsToNat (xs.map env)) * bitsToNat (ys.map env) =
            2 * (bitsToNat (xs.map env) * bitsToNat (ys.map env)) +
              bitsToNat (ys.map env) := by ring
        rw [pow_succ']
        linarith [hmul_bnd, hmul_eq]
    have hlen_add : (rZero.2 :: sub.2).length = term.2.length := by
      dsimp only [sub, rZero, term] at hlen1 hlen3 ⊢
      simp only [List.length_cons, hlen1, hlen3]; omega
    obtain ⟨e4, hx4, hl4, hlen4, hw4, he4⟩ :=
      addBitsWires_spec hx3.1 h03 (rZero.2 :: sub.2) term.2 hlen_add hsh_lt hw3 hno
    refine ⟨e4, wireExt_trans hx13 hx4, ?_, ?_, hw4, ?_⟩
    · simp only [List.length_cons] at hl1 hlen1 ⊢
      have hquad : 8 * xs.length * (xs.length + ys.length + 1) +
          (1 + ys.length + (xs.length + 1) + 5 * (xs.length + ys.length + 1) + 1) ≤
          8 * (xs.length + 1) * (xs.length + 1 + ys.length + 1) := by
        have h1 : xs.length * (xs.length + ys.length + 1) ≤
            xs.length * (xs.length + ys.length + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      dsimp only [sub, rZero, term] at hl1 hl2 hl3 hl4 hlen1 hlen3
      linarith [hl1, hl2, hl3, hl4, hlen1, hquad]
    · rw [hlen4]
      dsimp only [rZero, sub]
      simp only [List.length_cons, hlen1]
      omega
    · rw [he4, hsh_val, hterm_val, List.map_cons, bitsToNat]
      cases env x <;> simp <;> ring

/-- Truth-table lookup circuit for `f : (Fin m → Bool) → Bool` over `xs : List ℕ`. -/
def truthTableWires (n₀ : ℕ) (gs : List TermGate) :
    (m : ℕ) → ((Fin m → Bool) → Bool) → List ℕ → List TermGate × ℕ
  | 0, f, _ => mkConst n₀ gs (f Fin.elim0)
  | m + 1, f, x :: xs =>
    let rT := truthTableWires n₀ gs m (fun g => f (Fin.cons true g)) xs
    let rF := truthTableWires n₀ rT.1 m (fun g => f (Fin.cons false g)) xs
    mkMux1 n₀ rF.1 x rT.2 rF.2
  | _ + 1, f, [] => mkConst n₀ gs (f (fun _ => false))

lemma truthTableWires_wf_out (n₀ : ℕ) :
    ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (xs : List ℕ) (gs : List TermGate),
      GatesWF n₀ gs → 0 < nextW n₀ gs → (∀ x ∈ xs, x < nextW n₀ gs) →
      GatesWF n₀ (truthTableWires n₀ gs m f xs).1 ∧
        gs.length ≤ (truthTableWires n₀ gs m f xs).1.length ∧
        (truthTableWires n₀ gs m f xs).2 < nextW n₀ (truthTableWires n₀ gs m f xs).1
  | 0, f, _, gs, hwf, h0, _ =>
    ⟨mkConst_wf hwf h0 _, by simp [truthTableWires, mkConst, emitGate],
      by simp [truthTableWires, mkConst, emitGate, nextW]⟩
  | m + 1, f, [], gs, hwf, h0, _ =>
    ⟨mkConst_wf hwf h0 _, by simp [truthTableWires, mkConst, emitGate],
      by simp [truthTableWires, mkConst, emitGate, nextW]⟩
  | m + 1, f, x :: xs, gs, hwf, h0, hxs => by
    dsimp only [truthTableWires]
    let rT := truthTableWires n₀ gs m (fun g => f (Fin.cons true g)) xs
    let rF := truthTableWires n₀ rT.1 m (fun g => f (Fin.cons false g)) xs
    have hT := truthTableWires_wf_out n₀ m (fun g => f (Fin.cons true g)) xs gs hwf h0
      (fun u hu => hxs u (List.mem_cons_of_mem x hu))
    have hnext1 : nextW n₀ gs ≤ nextW n₀ rT.1 := Nat.add_le_add_left hT.2.1 n₀
    have hF := truthTableWires_wf_out n₀ m (fun g => f (Fin.cons false g)) xs rT.1 hT.1
      (Nat.lt_of_lt_of_le h0 hnext1)
      (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hnext1)
    have hnext2 : nextW n₀ rT.1 ≤ nextW n₀ rF.1 := Nat.add_le_add_left hF.2.1 n₀
    have hM := mkMux1_wf hF.1
      (Nat.lt_of_lt_of_le (hxs x List.mem_cons_self) (le_trans hnext1 hnext2))
      (Nat.lt_of_lt_of_le hT.2.2 hnext2) hF.2.2
    have hlenM : rF.1.length ≤ (mkMux1 n₀ rF.1 x rT.2 rF.2).1.length := by
      simp [mkMux1, mkOr, mkAnd, mkNot, emitGate]
    refine ⟨hM, le_trans hT.2.1 (le_trans hF.2.1 hlenM), ?_⟩
    simp [mkMux1, mkOr, emitGate, nextW]

lemma truthTableWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs) :
    ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (xs : List ℕ) (hlen : xs.length = m),
      (∀ x ∈ xs, x < nextW n₀ gs) →
      let res := truthTableWires n₀ gs m f xs
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length + 4 ≤ gs.length + 9 * 2 ^ m ∧
        res.2 < nextW n₀ res.1 ∧
        env' res.2 = f (fun i => env (xs[i.val]'(by rw [hlen]; exact i.isLt)))
  | 0, f, [], _, _ => by
    dsimp only [truthTableWires]
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkConst_spec hm h0 (f Fin.elim0)
    refine ⟨e1, hx1, by simp [hl1], hw1, ?_⟩
    rw [he1]
    exact congrArg f (funext fun i => Fin.elim0 i)
  | 0, _, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, _, [], hlen, _ => by simp at hlen
  | m + 1, f, x :: xs, hlen, hxs => by
    dsimp only [truthTableWires]
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ := truthTableWires_spec hm h0 m
      (fun g => f (Fin.cons true g)) xs
      (by simp only [List.length_cons, Nat.succ.injEq] at hlen; exact hlen)
      (fun u hu => hxs u (List.mem_cons_of_mem x hu))
    have hnext1 : nextW n₀ gs ≤ nextW n₀ (truthTableWires n₀ gs m _ xs).1 :=
      Nat.add_le_add_left hx1.2.1 n₀
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ := truthTableWires_spec hx1.1
      (Nat.lt_of_lt_of_le h0 hnext1) m (fun g => f (Fin.cons false g)) xs
      (by simp only [List.length_cons, Nat.succ.injEq] at hlen; exact hlen)
      (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem x hu)) hnext1)
    have hx12 := wireExt_trans hx1 hx2
    have hnext2 : nextW n₀ gs ≤ nextW n₀ (truthTableWires n₀ _ m _ xs).1 :=
      Nat.add_le_add_left hx12.2.1 n₀
    obtain ⟨e3, hx3, hl3, hw3, he3⟩ := mkMux1_spec hx2.1
      (Nat.lt_of_lt_of_le (hxs x List.mem_cons_self) hnext2)
      (Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left hx2.2.1 n₀)) hw2
    refine ⟨e3, wireExt_trans hx12 hx3, ?_, hw3, ?_⟩
    · have hpow : 9 * 2 ^ (m + 1) = 9 * 2 ^ m + 9 * 2 ^ m := by rw [pow_succ']; ring
      rw [hpow]
      omega
    · rw [he3, hx12.2.2 _ (hxs x List.mem_cons_self), hx2.2.2 _ hw1, he1, he2]
      by_cases hxt : env x = true
      · rw [if_pos hxt]
        refine congrArg f (funext fun i => Fin.cases (by simp [hxt]) (fun j => ?_) i)
        simp only [Fin.cons_succ, Fin.val_succ, List.getElem_cons_succ]
      · rw [if_neg hxt]
        have hxf : env x = false := Bool.eq_false_iff.mpr hxt
        refine congrArg f (funext fun i => Fin.cases (by simp [hxf]) (fun j => ?_) i)
        simp only [Fin.cons_succ, Fin.val_succ, List.getElem_cons_succ]
        exact hx1.2.2 _ (hxs _ (List.mem_cons_of_mem x (List.getElem_mem _)))

/-! ##### Radix Stream Compactor (`O(N * L^2)` gates) -/

private lemma bitsToNat_getElem : ∀ (bs : List Bool) (ℓ : ℕ) (hℓ : ℓ < bs.length),
    bs[ℓ]'hℓ = decide ((bitsToNat bs / 2 ^ ℓ) % 2 = 1)
  | [], _, hℓ => by cases hℓ
  | b :: bs, 0, _ => by
    simp only [List.getElem_cons_zero, pow_zero, Nat.div_one, bitsToNat]
    cases b
    · simp
    · simp
  | b :: bs, ℓ + 1, hℓ => by
    simp only [List.getElem_cons_succ, bitsToNat, pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
      cases b
      · simp
      · simp only [↓reduceIte]; omega
    rw [hdiv]
    exact bitsToNat_getElem bs ℓ (Nat.lt_of_succ_lt_succ hℓ)

private lemma muxVecWires_length (n₀ sel : ℕ) :
    ∀ (ts fs : List ℕ) (gs : List TermGate),
      (muxVecWires n₀ gs sel ts fs).1.length = gs.length + 4 * min ts.length fs.length
  | [], _, gs => by simp [muxVecWires]
  | _ :: _, [], gs => by simp [muxVecWires]
  | t :: ts, f :: fs, gs => by
    dsimp only [muxVecWires]
    rw [muxVecWires_length n₀ sel ts fs (mkMux1 n₀ gs sel t f).1]
    have h1 : (mkMux1 n₀ gs sel t f).1.length = gs.length + 4 := by
      simp [mkMux1, mkOr, mkAnd, mkNot, emitGate]
    simp only [List.length_cons]
    omega

private lemma muxVecWires_out_length (n₀ sel : ℕ) :
    ∀ (ts fs : List ℕ) (gs : List TermGate),
      (muxVecWires n₀ gs sel ts fs).2.length = min ts.length fs.length
  | [], _, gs => by simp [muxVecWires]
  | _ :: _, [], gs => by simp [muxVecWires]
  | t :: ts, f :: fs, gs => by
    dsimp only [muxVecWires]
    simp only [List.length_cons]
    rw [muxVecWires_out_length n₀ sel ts fs (mkMux1 n₀ gs sel t f).1]
    omega

/-- One slot in the radix stream compactor (`L` destination bits LSB-first). -/
structure CompactSlot where
  act : ℕ
  dest : List ℕ
  val : ℕ

def CompactSlot.WF (bound L : ℕ) (s : CompactSlot) : Prop :=
  s.act < bound ∧ s.dest.length = L ∧ (∀ w ∈ s.dest, w < bound) ∧ s.val < bound

lemma CompactSlot.WF.mono {b₁ b₂ L : ℕ} {s : CompactSlot} (h : s.WF b₁ L) (hle : b₁ ≤ b₂) :
    s.WF b₂ L :=
  ⟨lt_of_lt_of_le h.1 hle, h.2.1, fun w hw => lt_of_lt_of_le (h.2.2.1 w hw) hle,
    lt_of_lt_of_le h.2.2.2 hle⟩

def radixPartner (ℓ j : ℕ) : ℕ :=
  if (j / 2 ^ ℓ) % 2 = 1 then j - 2 ^ ℓ else j + 2 ^ ℓ

def radixPos (ℓ m d : ℕ) : ℕ :=
  d % 2 ^ ℓ + 2 ^ ℓ * (m / 2 ^ ℓ)

private lemma radix_mod_two_pow_succ (a ℓ : ℕ) :
    a % 2 ^ (ℓ + 1) = a % 2 ^ ℓ + 2 ^ ℓ * ((a / 2 ^ ℓ) % 2) := by
  have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := pow_succ _ _
  have hdiv : a / 2 ^ ℓ = (a / 2 ^ ℓ) % 2 + 2 * ((a / 2 ^ ℓ) / 2) := by
    have := Nat.div_add_mod (a / 2 ^ ℓ) 2
    omega
  have h1 : a = a % 2 ^ ℓ + 2 ^ ℓ * ((a / 2 ^ ℓ) % 2) +
      2 ^ (ℓ + 1) * ((a / 2 ^ ℓ) / 2) := by
    have hdm := Nat.div_add_mod a (2 ^ ℓ)
    rw [hdiv] at hdm
    rw [hpow]
    linarith
  have hlt : a % 2 ^ ℓ + 2 ^ ℓ * ((a / 2 ^ ℓ) % 2) < 2 ^ (ℓ + 1) := by
    have hmod1 : a % 2 ^ ℓ < 2 ^ ℓ := Nat.mod_lt _ (Nat.two_pow_pos ℓ)
    have hmod2 : (a / 2 ^ ℓ) % 2 ≤ 1 := by omega
    have hmul : 2 ^ ℓ * ((a / 2 ^ ℓ) % 2) ≤ 2 ^ ℓ := by
      simpa using Nat.mul_le_mul_left (2 ^ ℓ) hmod2
    rw [hpow]
    omega
  conv_lhs => rw [h1, add_comm (a % 2 ^ ℓ + 2 ^ ℓ * ((a / 2 ^ ℓ) % 2))]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma radix_div_two_pow_succ (a ℓ : ℕ) :
    a / 2 ^ (ℓ + 1) = (a / 2 ^ ℓ) / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

lemma radixPartner_lt {ℓ L j : ℕ} (hℓ : ℓ < L) (hj : j < 2 ^ L) :
    radixPartner ℓ j < 2 ^ L := by
  have hk_pos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  dsimp only [radixPartner]
  split_ifs with hbit
  · omega
  · have hmod2 : (j / 2 ^ ℓ) % 2 = 0 := by omega
    have hpow : 2 ^ L = 2 ^ (ℓ + 1) * 2 ^ (L - (ℓ + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hq_lt : j / 2 ^ (ℓ + 1) < 2 ^ (L - (ℓ + 1)) := by
      rw [hpow] at hj
      exact Nat.div_lt_of_lt_mul hj
    have hrem : j % 2 ^ (ℓ + 1) = j % 2 ^ ℓ := by
      rw [radix_mod_two_pow_succ, hmod2, mul_zero, add_zero]
    have hj_eq : j = j % 2 ^ ℓ + 2 ^ (ℓ + 1) * (j / 2 ^ (ℓ + 1)) := by
      have := Nat.div_add_mod j (2 ^ (ℓ + 1))
      rw [hrem] at this
      omega
    have hmod_lt : j % 2 ^ ℓ < 2 ^ ℓ := Nat.mod_lt _ hk_pos
    have hpow2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := pow_succ' _ _
    rw [hpow]
    nlinarith [Nat.succ_le_of_lt hq_lt]

lemma radixPos_zero (m d : ℕ) : radixPos 0 m d = m := by
  simp [radixPos, Nat.mod_one]

lemma radixPos_full {L m d : ℕ} (hm : m < 2 ^ L) (hd : d < 2 ^ L) :
    radixPos L m d = d := by
  simp [radixPos, Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hm]

lemma radixPos_inj {L ℓ : ℕ} (act : ℕ → Prop) (dest : ℕ → ℕ)
    (hmono : ∀ m₁ m₂, m₁ < m₂ → m₁ < 2 ^ L → m₂ < 2 ^ L → act m₁ → act m₂ →
      dest m₁ < dest m₂ ∧ dest m₂ - dest m₁ ≤ m₂ - m₁)
    {m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ L) (hm₂ : m₂ < 2 ^ L) (ha₁ : act m₁) (ha₂ : act m₂)
    (hpos : radixPos ℓ m₁ (dest m₁) = radixPos ℓ m₂ (dest m₂)) :
    m₁ = m₂ := by
  by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · have hlt2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
    exact this hm₂ hm₁ ha₂ ha₁ hpos.symm (Ne.symm hne) hlt2
  obtain ⟨hdlt, hdiff⟩ := hmono m₁ m₂ hlt hm₁ hm₂ ha₁ ha₂
  dsimp only [radixPos] at hpos
  have hk := Nat.two_pow_pos ℓ
  have hm1_lt := Nat.mod_lt (dest m₁) hk
  have hm2_lt := Nat.mod_lt (dest m₂) hk
  have hdiv_eq : m₁ / 2 ^ ℓ = m₂ / 2 ^ ℓ := by
    have h1 := congrArg (· / 2 ^ ℓ) hpos
    simpa [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hm1_lt,
      Nat.div_eq_of_lt hm2_lt] using h1
  have hmod_eq : dest m₁ % 2 ^ ℓ = dest m₂ % 2 ^ ℓ := by
    have h1 := congrArg (· % 2 ^ ℓ) hpos
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm1_lt,
      Nat.mod_eq_of_lt hm2_lt] using h1
  have hm_diff : m₂ - m₁ < 2 ^ ℓ := by
    have h1 := Nat.div_add_mod m₁ (2 ^ ℓ)
    have h2 := Nat.div_add_mod m₂ (2 ^ ℓ)
    have hml1 := Nat.mod_lt m₁ hk
    have hml2 := Nat.mod_lt m₂ hk
    rw [hdiv_eq] at h1
    omega
  have hd_diff_lt : dest m₂ - dest m₁ < 2 ^ ℓ := lt_of_le_of_lt hdiff hm_diff
  have hd1 := Nat.div_add_mod (dest m₁) (2 ^ ℓ)
  have hd2 := Nat.div_add_mod (dest m₂) (2 ^ ℓ)
  have hdiv_le : dest m₁ / 2 ^ ℓ ≤ dest m₂ / 2 ^ ℓ := Nat.div_le_div_right hdlt.le
  rw [hmod_eq] at hd1
  rcases eq_or_lt_of_le hdiv_le with heq | hlt_div
  · rw [heq] at hd1
    omega
  · have hmul_le : 2 ^ ℓ * (dest m₁ / 2 ^ ℓ + 1) ≤ 2 ^ ℓ * (dest m₂ / 2 ^ ℓ) :=
      Nat.mul_le_mul_left _ hlt_div
    have hmul_exp : 2 ^ ℓ * (dest m₁ / 2 ^ ℓ + 1) =
        2 ^ ℓ * (dest m₁ / 2 ^ ℓ) + 2 ^ ℓ := by ring
    omega

lemma radixPos_step_iff {ℓ L m d : ℕ} (_hℓ : ℓ < L) (_hm : m < 2 ^ L) {j : ℕ}
    (_hj : j < 2 ^ L) :
    radixPos (ℓ + 1) m d = j ↔
      decide ((d / 2 ^ ℓ) % 2 = 1) = decide ((j / 2 ^ ℓ) % 2 = 1) ∧
      (radixPos ℓ m d = j ∨ radixPos ℓ m d = radixPartner ℓ j) := by
  have hk := Nat.two_pow_pos ℓ
  let p1 := radixPos (ℓ + 1) m d
  let p0 := radixPos ℓ m d
  have hp1_def :
      p1 = d % 2 ^ ℓ + 2 ^ ℓ * ((d / 2 ^ ℓ) % 2) + 2 ^ (ℓ + 1) * (m / 2 ^ (ℓ + 1)) := by
    dsimp only [p1, radixPos]
    rw [radix_mod_two_pow_succ]
  have hp0_def :
      p0 = d % 2 ^ ℓ + 2 ^ ℓ * ((m / 2 ^ ℓ) % 2) + 2 ^ (ℓ + 1) * (m / 2 ^ (ℓ + 1)) := by
    dsimp only [p0, radixPos]
    have hmdiv : m / 2 ^ ℓ = (m / 2 ^ ℓ) % 2 + 2 * (m / 2 ^ (ℓ + 1)) := by
      rw [radix_div_two_pow_succ]
      have := Nat.div_add_mod (m / 2 ^ ℓ) 2
      omega
    have hmul_split : 2 ^ ℓ * ((m / 2 ^ ℓ) % 2 + 2 * (m / 2 ^ (ℓ + 1))) =
        2 ^ ℓ * ((m / 2 ^ ℓ) % 2) + 2 ^ (ℓ + 1) * (m / 2 ^ (ℓ + 1)) := by
      rw [pow_succ']
      ring
    conv_lhs => rw [hmdiv, hmul_split]
    ring
  have hp1_div : (p1 / 2 ^ ℓ) % 2 = (d / 2 ^ ℓ) % 2 := by
    rw [hp1_def]
    have hrew : d % 2 ^ ℓ + 2 ^ ℓ * ((d / 2 ^ ℓ) % 2) + 2 ^ (ℓ + 1) * (m / 2 ^ (ℓ + 1)) =
        d % 2 ^ ℓ + 2 ^ ℓ * ((d / 2 ^ ℓ) % 2 + 2 * (m / 2 ^ (ℓ + 1))) := by
      rw [pow_succ']
      ring
    rw [hrew, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (Nat.mod_lt _ hk), zero_add]
    omega
  constructor
  · intro hp
    change p1 = j at hp
    have hbit : decide ((d / 2 ^ ℓ) % 2 = 1) = decide ((j / 2 ^ ℓ) % 2 = 1) := by
      rw [← hp, hp1_div]
    refine ⟨hbit, ?_⟩
    by_cases hmeq : (m / 2 ^ ℓ) % 2 = (d / 2 ^ ℓ) % 2
    · left
      change p0 = j
      rw [← hp, hp0_def, hp1_def, hmeq]
    · right
      change p0 = radixPartner ℓ j
      have hj_div : (j / 2 ^ ℓ) % 2 = (d / 2 ^ ℓ) % 2 := by rw [← hp, hp1_div]
      dsimp only [radixPartner]
      rw [hj_div, ← hp, hp0_def, hp1_def]
      have hdm : (m / 2 ^ ℓ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hdd : (d / 2 ^ ℓ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      split_ifs with hd1
      · have hm0 : (m / 2 ^ ℓ) % 2 = 0 := by omega
        rw [hd1, hm0]
        omega
      · have hd0 : (d / 2 ^ ℓ) % 2 = 0 := by omega
        have hm1 : (m / 2 ^ ℓ) % 2 = 1 := by omega
        rw [hd0, hm1]
        ring
  · rintro ⟨hbit, hpos⟩
    have hbmod : (d / 2 ^ ℓ) % 2 = (j / 2 ^ ℓ) % 2 := by
      have hdm : (d / 2 ^ ℓ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hjm : (j / 2 ^ ℓ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases hd1 : (d / 2 ^ ℓ) % 2 = 1
      · have hj1 : (j / 2 ^ ℓ) % 2 = 1 := by simpa [hd1] using hbit.symm
        rw [hd1, hj1]
      · have hj0 : (j / 2 ^ ℓ) % 2 ≠ 1 := by simpa [hd1] using hbit
        omega
    have hj_decom :
        j = j % 2 ^ ℓ + 2 ^ ℓ * ((j / 2 ^ ℓ) % 2) + 2 ^ (ℓ + 1) * (j / 2 ^ (ℓ + 1)) := by
      have hdm := Nat.div_add_mod j (2 ^ (ℓ + 1))
      rw [radix_mod_two_pow_succ] at hdm
      linarith
    have hp0_mod_fn : p0 % 2 ^ ℓ = d % 2 ^ ℓ := by
      rw [hp0_def]
      have hrew : d % 2 ^ ℓ + 2 ^ ℓ * ((m / 2 ^ ℓ) % 2) + 2 ^ (ℓ + 1) * (m / 2 ^ (ℓ + 1)) =
          d % 2 ^ ℓ + 2 ^ ℓ * ((m / 2 ^ ℓ) % 2 + 2 * (m / 2 ^ (ℓ + 1))) := by
        rw [pow_succ']
        ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ hk)]
    have hp0_div_fn : p0 / 2 ^ (ℓ + 1) = m / 2 ^ (ℓ + 1) := by
      rw [hp0_def]
      have hsmall : d % 2 ^ ℓ + 2 ^ ℓ * ((m / 2 ^ ℓ) % 2) < 2 ^ (ℓ + 1) := by
        have := Nat.mod_lt d hk
        have hlt2 : (m / 2 ^ ℓ) % 2 ≤ 1 := by omega
        have hmul2 : 2 ^ ℓ * ((m / 2 ^ ℓ) % 2) ≤ 2 ^ ℓ := by
          simpa using Nat.mul_le_mul_left (2 ^ ℓ) hlt2
        rw [pow_succ']
        omega
      rw [add_comm _ (2 ^ (ℓ + 1) * _), Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hsmall, add_zero]
    rcases hpos with h0 | h0
    · change p0 = j at h0
      change p1 = j
      rw [hp1_def, hj_decom, hbmod, ← hp0_mod_fn, h0, ← h0, hp0_div_fn, h0]
    · change p0 = radixPartner ℓ j at h0
      have hj_partner : (radixPartner ℓ j) % 2 ^ ℓ = j % 2 ^ ℓ ∧
          (radixPartner ℓ j) / 2 ^ (ℓ + 1) = j / 2 ^ (ℓ + 1) := by
        dsimp only [radixPartner]
        split_ifs with hj1
        · have hge : 2 ^ ℓ ≤ j := by
            have hle1 : 1 ≤ j / 2 ^ ℓ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj1
            have hle_m : 2 ^ ℓ ≤ 2 ^ ℓ * (j / 2 ^ ℓ) := Nat.le_mul_of_pos_right _ hle1
            linarith [Nat.div_add_mod j (2 ^ ℓ), Nat.zero_le (j % 2 ^ ℓ)]
          have hsub : j - 2 ^ ℓ = j % 2 ^ ℓ + 2 ^ (ℓ + 1) * (j / 2 ^ (ℓ + 1)) := by
            calc
              j - 2 ^ ℓ = (j % 2 ^ ℓ + 2 ^ (ℓ + 1) * (j / 2 ^ (ℓ + 1)) + 2 ^ ℓ) - 2 ^ ℓ := by
                conv_lhs => rw [hj_decom, hj1, mul_one]
                congr 1
                ring
              _ = j % 2 ^ ℓ + 2 ^ (ℓ + 1) * (j / 2 ^ (ℓ + 1)) := Nat.add_sub_cancel _ _
          rw [hsub]
          have hlt1 : j % 2 ^ ℓ < 2 ^ ℓ := Nat.mod_lt _ hk
          have hlt2 : j % 2 ^ ℓ < 2 ^ (ℓ + 1) :=
            lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
          have h2pow : ∀ x : ℕ, 2 ^ (ℓ + 1) * x = 2 ^ ℓ * (2 * x) := fun x => by
            rw [pow_succ']; ring
          refine ⟨?_, ?_⟩
          · rw [h2pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
          · rw [add_comm _ (2 ^ (ℓ + 1) * _), Nat.mul_add_div (Nat.two_pow_pos _),
              Nat.div_eq_of_lt hlt2, add_zero]
        · have hj0 : (j / 2 ^ ℓ) % 2 = 0 := by omega
          have hadd : j + 2 ^ ℓ = j % 2 ^ ℓ + 2 ^ ℓ + 2 ^ (ℓ + 1) * (j / 2 ^ (ℓ + 1)) := by
            conv_lhs => rw [hj_decom, hj0]
            ring
          rw [hadd]
          have hlt1 : j % 2 ^ ℓ < 2 ^ ℓ := Nat.mod_lt _ hk
          have hlt2 : j % 2 ^ ℓ + 2 ^ ℓ < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
          have h2pow : ∀ x : ℕ, 2 ^ (ℓ + 1) * x = 2 ^ ℓ * (2 * x) := fun x => by
            rw [pow_succ']; ring
          refine ⟨?_, ?_⟩
          · have hrew : j % 2 ^ ℓ + 2 ^ ℓ + 2 ^ (ℓ + 1) * (j / 2 ^ (ℓ + 1)) =
                j % 2 ^ ℓ + 2 ^ ℓ * (1 + 2 * (j / 2 ^ (ℓ + 1))) := by
              rw [h2pow]; ring
            rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
          · rw [add_comm _ (2 ^ (ℓ + 1) * _), Nat.mul_add_div (Nat.two_pow_pos _),
              Nat.div_eq_of_lt hlt2, add_zero]
      change p1 = j
      rw [hp1_def, hj_decom, hbmod, ← hp0_mod_fn, h0, hj_partner.1, ← hj_partner.2,
        ← h0, hp0_div_fn]

def radixSlotSwitch (n₀ : ℕ) (gs : List TermGate) (sA sB : CompactSlot)
    (ℓ : ℕ) (wantTrue : Bool) : List TermGate × CompactSlot :=
  let bA := sA.dest.getD ℓ 0
  let bB := sB.dest.getD ℓ 0
  let rBitA := if wantTrue then (gs, bA) else mkNot n₀ gs bA
  let rBitB := if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB
  let rCondA := mkAnd n₀ rBitB.1 sA.act rBitA.2
  let rCondB := mkAnd n₀ rCondA.1 sB.act rBitB.2
  let rAct := mkOr n₀ rCondB.1 rCondA.2 rCondB.2
  let rDest := muxVecWires n₀ rAct.1 rCondA.2 sA.dest sB.dest
  let rVal := mkMux1 n₀ rDest.1 rCondA.2 sA.val sB.val
  (rVal.1, ⟨rAct.2, rDest.2, rVal.2⟩)

lemma radixSlotSwitch_wf_out (n₀ : ℕ) (gs : List TermGate) (hwf : GatesWF n₀ gs)
    (sA sB : CompactSlot) (L ℓ : ℕ) (hℓ : ℓ < L)
    (hA : sA.WF (nextW n₀ gs) L) (hB : sB.WF (nextW n₀ gs) L) (wantTrue : Bool) :
    let res := radixSlotSwitch n₀ gs sA sB ℓ wantTrue
    GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧
      res.1.length ≤ gs.length + 4 * L + 9 ∧ res.2.WF (nextW n₀ res.1) L := by
  dsimp only [radixSlotSwitch]
  let bA := sA.dest.getD ℓ 0
  let bB := sB.dest.getD ℓ 0
  have hbA : bA < nextW n₀ gs := by
    dsimp only [bA, List.getD]
    rw [List.getElem?_eq_getElem (hA.2.1.symm ▸ hℓ)]
    exact hA.2.2.1 _ (List.getElem_mem _)
  have hbB : bB < nextW n₀ gs := by
    dsimp only [bB, List.getD]
    rw [List.getElem?_eq_getElem (hB.2.1.symm ▸ hℓ)]
    exact hB.2.2.1 _ (List.getElem_mem _)
  have h1 : GatesWF n₀ (if wantTrue then (gs, bA) else mkNot n₀ gs bA).1 ∧
      gs.length ≤ (if wantTrue then (gs, bA) else mkNot n₀ gs bA).1.length ∧
      (if wantTrue then (gs, bA) else mkNot n₀ gs bA).1.length ≤ gs.length + 1 ∧
      (if wantTrue then (gs, bA) else mkNot n₀ gs bA).2 <
        nextW n₀ (if wantTrue then (gs, bA) else mkNot n₀ gs bA).1 := by
    cases wantTrue
    · exact ⟨mkNot_wf hwf hbA, by simp [mkNot, emitGate], by simp [mkNot, emitGate],
        by simp [mkNot, emitGate, nextW]⟩
    · exact ⟨hwf, le_refl _, Nat.le_succ _, hbA⟩
  let rBitA := if wantTrue then (gs, bA) else mkNot n₀ gs bA
  have hn1 : nextW n₀ gs ≤ nextW n₀ rBitA.1 := Nat.add_le_add_left h1.2.1 n₀
  have h2 : GatesWF n₀ (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).1 ∧
      rBitA.1.length ≤ (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).1.length ∧
      (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).1.length ≤ rBitA.1.length + 1 ∧
      (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).2 <
        nextW n₀ (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).1 := by
    cases wantTrue
    · exact ⟨mkNot_wf h1.1 (lt_of_lt_of_le hbB hn1), by simp [mkNot, emitGate],
        by simp [mkNot, emitGate], by simp [mkNot, emitGate, nextW]⟩
    · exact ⟨h1.1, le_refl _, Nat.le_succ _, lt_of_lt_of_le hbB hn1⟩
  let rBitB := if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB
  have hlen_bitB : gs.length ≤ rBitB.1.length := le_trans h1.2.1 h2.2.1
  have hn2 : nextW n₀ gs ≤ nextW n₀ rBitB.1 := Nat.add_le_add_left hlen_bitB n₀
  let rCondA := mkAnd n₀ rBitB.1 sA.act rBitA.2
  have h3 := mkAnd_wf h2.1 (lt_of_lt_of_le hA.1 hn2)
    (lt_of_lt_of_le h1.2.2.2 (Nat.add_le_add_left h2.2.1 n₀))
  have hl3 : rCondA.1.length = rBitB.1.length + 1 := by simp [rCondA, mkAnd, emitGate]
  have hw3 : rCondA.2 < nextW n₀ rCondA.1 := by simp [rCondA, mkAnd, emitGate, nextW]
  have hlen_3 : gs.length ≤ rCondA.1.length := by omega
  have hn3 : nextW n₀ gs ≤ nextW n₀ rCondA.1 := Nat.add_le_add_left hlen_3 n₀
  let rCondB := mkAnd n₀ rCondA.1 sB.act rBitB.2
  have hlen_23 : rBitB.1.length ≤ rCondA.1.length := by omega
  have h4 := mkAnd_wf h3 (lt_of_lt_of_le hB.1 hn3)
    (lt_of_lt_of_le h2.2.2.2 (Nat.add_le_add_left hlen_23 n₀))
  have hl4 : rCondB.1.length = rCondA.1.length + 1 := by simp [rCondB, mkAnd, emitGate]
  have hw4 : rCondB.2 < nextW n₀ rCondB.1 := by simp [rCondB, mkAnd, emitGate, nextW]
  let rAct := mkOr n₀ rCondB.1 rCondA.2 rCondB.2
  have hlen_34 : rCondA.1.length ≤ rCondB.1.length := by omega
  have h5 := mkOr_wf h4 (lt_of_lt_of_le hw3 (Nat.add_le_add_left hlen_34 n₀)) hw4
  have hl5 : rAct.1.length = rCondB.1.length + 1 := by simp [rAct, mkOr, emitGate]
  have hw5 : rAct.2 < nextW n₀ rAct.1 := by simp [rAct, mkOr, emitGate, nextW]
  have hlen_5 : gs.length ≤ rAct.1.length := by omega
  have hn5 : nextW n₀ gs ≤ nextW n₀ rAct.1 := Nat.add_le_add_left hlen_5 n₀
  let rDest := muxVecWires n₀ rAct.1 rCondA.2 sA.dest sB.dest
  have hlen_35 : rCondA.1.length ≤ rAct.1.length := by omega
  have h6 := muxVecWires_wf_out n₀ rCondA.2 sA.dest sB.dest rAct.1 h5
    (lt_of_lt_of_le hw3 (Nat.add_le_add_left hlen_35 n₀))
    (fun w hw => lt_of_lt_of_le (hA.2.2.1 w hw) hn5)
    (fun w hw => lt_of_lt_of_le (hB.2.2.1 w hw) hn5)
  have hl6 : rDest.1.length ≤ rAct.1.length + 4 * L := by
    have hlen_m := muxVecWires_length n₀ rCondA.2 sA.dest sB.dest rAct.1
    rw [hA.2.1, hB.2.1, min_self] at hlen_m
    dsimp only [rDest]
    omega
  have hlen6 : rDest.2.length = L := by
    have := muxVecWires_out_length n₀ rCondA.2 sA.dest sB.dest rAct.1
    rw [hA.2.1, hB.2.1, min_self] at this
    exact this
  have hlen_6 : gs.length ≤ rDest.1.length := le_trans hlen_5 h6.2.1
  have hn6 : nextW n₀ gs ≤ nextW n₀ rDest.1 := Nat.add_le_add_left hlen_6 n₀
  let rVal := mkMux1 n₀ rDest.1 rCondA.2 sA.val sB.val
  have hlen_36 : rCondA.1.length ≤ rDest.1.length := le_trans hlen_35 h6.2.1
  have h7 := mkMux1_wf h6.1 (lt_of_lt_of_le hw3 (Nat.add_le_add_left hlen_36 n₀))
    (lt_of_lt_of_le hA.2.2.2 hn6) (lt_of_lt_of_le hB.2.2.2 hn6)
  have hl7 : rVal.1.length = rDest.1.length + 4 := by
    simp [rVal, mkMux1, mkOr, mkAnd, mkNot, emitGate]
  have hw7 : rVal.2 < nextW n₀ rVal.1 := by
    simp [rVal, mkMux1, mkOr, emitGate, nextW]
  have hn7 : nextW n₀ rAct.1 ≤ nextW n₀ rVal.1 :=
    Nat.add_le_add_left (le_trans h6.2.1 (by omega : rDest.1.length ≤ rVal.1.length)) n₀
  have hn67 : nextW n₀ rDest.1 ≤ nextW n₀ rVal.1 :=
    Nat.add_le_add_left (by omega : rDest.1.length ≤ rVal.1.length) n₀
  have hle_sum : rVal.1.length ≤ gs.length + 4 * L + 9 := by
    linarith [h1.2.2.1, h2.2.2.1, hl3, hl4, hl5, hl6, hl7]
  change GatesWF n₀ rVal.1 ∧ gs.length ≤ rVal.1.length ∧
      rVal.1.length ≤ gs.length + 4 * L + 9 ∧
      CompactSlot.WF (nextW n₀ rVal.1) L ⟨rAct.2, rDest.2, rVal.2⟩
  refine ⟨h7, by omega, hle_sum, lt_of_lt_of_le hw5 hn7, hlen6,
    fun w hw => lt_of_lt_of_le (h6.2.2 w hw) hn67, hw7⟩

lemma radixSlotSwitch_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env)
    (sA sB : CompactSlot) (L ℓ : ℕ) (hℓ : ℓ < L)
    (hA : sA.WF (nextW n₀ gs) L) (hB : sB.WF (nextW n₀ gs) L) (wantTrue : Bool) :
    let res := radixSlotSwitch n₀ gs sA sB ℓ wantTrue
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length ≤ gs.length + 4 * L + 9 ∧
      res.2.WF (nextW n₀ res.1) L ∧
      (let cA := env sA.act && (env (sA.dest.getD ℓ 0) == wantTrue)
       let cB := env sB.act && (env (sB.dest.getD ℓ 0) == wantTrue)
       env' res.2.act = (cA || cB) ∧
       (res.2.dest.map env') = (if cA then sA.dest.map env else sB.dest.map env) ∧
       env' res.2.val = (if cA then env sA.val else env sB.val)) := by
  dsimp only [radixSlotSwitch]
  let bA := sA.dest.getD ℓ 0
  let bB := sB.dest.getD ℓ 0
  have hbA : bA < nextW n₀ gs := by
    dsimp only [bA, List.getD]
    rw [List.getElem?_eq_getElem (hA.2.1.symm ▸ hℓ)]
    exact hA.2.2.1 _ (List.getElem_mem _)
  have hbB : bB < nextW n₀ gs := by
    dsimp only [bB, List.getD]
    rw [List.getElem?_eq_getElem (hB.2.1.symm ▸ hℓ)]
    exact hB.2.2.1 _ (List.getElem_mem _)
  have h1 : ∃ e1, WireExt n₀ gs init env (if wantTrue then (gs, bA) else mkNot n₀ gs bA).1 e1 ∧
      (if wantTrue then (gs, bA) else mkNot n₀ gs bA).1.length ≤ gs.length + 1 ∧
      (if wantTrue then (gs, bA) else mkNot n₀ gs bA).2 <
        nextW n₀ (if wantTrue then (gs, bA) else mkNot n₀ gs bA).1 ∧
      e1 (if wantTrue then (gs, bA) else mkNot n₀ gs bA).2 = (env bA == wantTrue) := by
    cases wantTrue
    · obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkNot_spec hm hbA
      rw [if_neg Bool.false_ne_true]
      exact ⟨e1, hx1, by omega, hw1, by simp [he1]⟩
    · exact ⟨env, wireExt_refl hm, Nat.le_succ _, hbA, by simp⟩
  obtain ⟨e1, hx1, hl1, hw1, he1⟩ := h1
  let rBitA := if wantTrue then (gs, bA) else mkNot n₀ gs bA
  have hn1 : nextW n₀ gs ≤ nextW n₀ rBitA.1 := Nat.add_le_add_left hx1.2.1 n₀
  have h2 : ∃ e2, WireExt n₀ rBitA.1 init e1
        (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).1 e2 ∧
      (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).1.length ≤ rBitA.1.length + 1 ∧
      (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).2 <
        nextW n₀ (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).1 ∧
      e2 (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).2 = (env bB == wantTrue) := by
    cases wantTrue
    · obtain ⟨e2, hx2, hl2, hw2, he2⟩ := mkNot_spec hx1.1 (lt_of_lt_of_le hbB hn1)
      rw [if_neg Bool.false_ne_true]
      dsimp only [rBitA] at hl2 hw2 he2 hx2 ⊢
      rw [if_neg Bool.false_ne_true] at hl2 hw2 he2 hx2 ⊢
      exact ⟨e2, hx2, by omega, hw2, by simp [he2, hx1.2.2 _ hbB]⟩
    · exact ⟨e1, wireExt_refl hx1.1, Nat.le_succ _, lt_of_lt_of_le hbB hn1,
        by simp [hx1.2.2 _ hbB]⟩
  obtain ⟨e2, hx2, hl2, hw2, he2⟩ := h2
  have hx12 := wireExt_trans hx1 hx2
  let rBitB := if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB
  have hn2 : nextW n₀ gs ≤ nextW n₀ rBitB.1 := Nat.add_le_add_left hx12.2.1 n₀
  obtain ⟨e3, hx3, hl3, hw3, he3⟩ :=
    mkAnd_spec hx2.1 (lt_of_lt_of_le hA.1 hn2)
      (lt_of_lt_of_le hw1 (Nat.add_le_add_left hx2.2.1 n₀))
  have hx13 := wireExt_trans hx12 hx3
  have hn3 : nextW n₀ gs ≤ nextW n₀ (mkAnd n₀ rBitB.1 sA.act rBitA.2).1 :=
    Nat.add_le_add_left hx13.2.1 n₀
  obtain ⟨e4, hx4, hl4, hw4, he4⟩ :=
    mkAnd_spec hx3.1 (lt_of_lt_of_le hB.1 hn3)
      (lt_of_lt_of_le hw2 (Nat.add_le_add_left hx3.2.1 n₀))
  have hx14 := wireExt_trans hx13 hx4
  obtain ⟨e5, hx5, hl5, hw5, he5⟩ :=
    mkOr_spec hx4.1 (lt_of_lt_of_le hw3 (Nat.add_le_add_left hx4.2.1 n₀)) hw4
  have hx15 := wireExt_trans hx14 hx5
  have hn5 : nextW n₀ gs ≤ nextW n₀ _ := Nat.add_le_add_left hx15.2.1 n₀
  obtain ⟨e6, hx6, hl6, hlen6, hw6, he6⟩ :=
    muxVecWires_spec hx5.1 (mkAnd n₀ rBitB.1 sA.act rBitA.2).2
      (lt_of_lt_of_le hw3 (Nat.add_le_add_left (wireExt_trans hx4 hx5).2.1 n₀))
      sA.dest sB.dest (by rw [hA.2.1, hB.2.1])
      (fun w hw => lt_of_lt_of_le (hA.2.2.1 w hw) hn5)
      (fun w hw => lt_of_lt_of_le (hB.2.2.1 w hw) hn5)
  have hx16 := wireExt_trans hx15 hx6
  have hn6 : nextW n₀ gs ≤ nextW n₀ _ := Nat.add_le_add_left hx16.2.1 n₀
  have hw3_6 := lt_of_lt_of_le hw3
    (Nat.add_le_add_left (wireExt_trans (wireExt_trans hx4 hx5) hx6).2.1 n₀)
  obtain ⟨e7, hx7, hl7, hw7, he7⟩ :=
    mkMux1_spec hx6.1 hw3_6 (lt_of_lt_of_le hA.2.2.2 hn6) (lt_of_lt_of_le hB.2.2.2 hn6)
  have hx17 := wireExt_trans hx16 hx7
  have hcA_val : e5 (mkAnd n₀ rBitB.1 sA.act rBitA.2).2 =
      (env sA.act && (env bA == wantTrue)) := by
    rw [(wireExt_trans hx4 hx5).2.2 _ hw3, he3, hx12.2.2 _ hA.1, hx2.2.2 _ hw1, he1]
  let rCondA := mkAnd n₀ rBitB.1 sA.act rBitA.2
  let rCondB := mkAnd n₀ rCondA.1 sB.act rBitB.2
  let rAct := mkOr n₀ rCondB.1 rCondA.2 rCondB.2
  let rDest := muxVecWires n₀ rAct.1 rCondA.2 sA.dest sB.dest
  let rVal := mkMux1 n₀ rDest.1 rCondA.2 sA.val sB.val
  have hlen_tot : rVal.1.length ≤ gs.length + 4 * L + 9 := by
    rw [hA.2.1] at hl6
    dsimp only [rVal, rDest, rAct, rCondB, rCondA] at hl3 hl4 hl5 hl6 hl7 ⊢
    linarith [hl1, hl2, hl3, hl4, hl5, hl6, hl7]
  have hwf_out : CompactSlot.WF (nextW n₀ rVal.1) L ⟨rAct.2, rDest.2, rVal.2⟩ := by
    have hn57 : nextW n₀ rAct.1 ≤ nextW n₀ rVal.1 :=
      Nat.add_le_add_left (le_trans hx6.2.1 hx7.2.1) n₀
    have hn67 : nextW n₀ rDest.1 ≤ nextW n₀ rVal.1 := Nat.add_le_add_left hx7.2.1 n₀
    refine ⟨lt_of_lt_of_le hw5 hn57, by rw [hlen6, hA.2.1],
      fun w hw => lt_of_lt_of_le (hw6 w hw) hn67, hw7⟩
  change ∃ env', WireExt n₀ gs init env rVal.1 env' ∧
    rVal.1.length ≤ gs.length + 4 * L + 9 ∧
    CompactSlot.WF (nextW n₀ rVal.1) L ⟨rAct.2, rDest.2, rVal.2⟩ ∧
    (let cA := env sA.act && (env (sA.dest.getD ℓ 0) == wantTrue)
     let cB := env sB.act && (env (sB.dest.getD ℓ 0) == wantTrue)
     env' rAct.2 = (cA || cB) ∧
     (rDest.2.map env') = (if cA then sA.dest.map env else sB.dest.map env) ∧
     env' rVal.2 = (if cA then env sA.val else env sB.val))
  refine ⟨e7, hx17, hlen_tot, hwf_out, ?_, ?_, ?_⟩
  · rw [(wireExt_trans hx6 hx7).2.2 _ hw5, he5, hx4.2.2 _ hw3, he3, he4,
      hx12.2.2 _ hA.1, hx2.2.2 _ hw1, he1, hx13.2.2 _ hB.1, hx3.2.2 _ hw2, he2]
  · rw [wireExt_map_eval hx7 (fun w hw => hw6 w hw), he6, hcA_val,
      wireExt_map_eval hx15 (fun w hw => hA.2.2.1 w hw),
      wireExt_map_eval hx15 (fun w hw => hB.2.2.1 w hw)]
  · rw [he7, (wireExt_trans (wireExt_trans hx4 hx5) hx6).2.2 _ hw3, he3,
      hx12.2.2 _ hA.1, hx2.2.2 _ hw1, he1, hx16.2.2 _ hA.2.2.2, hx16.2.2 _ hB.2.2.2]

def radixStageLoop (n₀ ℓ : ℕ) (slots : List CompactSlot) :
    List ℕ → List TermGate → List TermGate × List CompactSlot
  | [], gs => (gs, [])
  | j :: js, gs =>
    let sA := slots.getD j ⟨0, [], 0⟩
    let sB := slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩
    let wantTrue := decide ((j / 2 ^ ℓ) % 2 = 1)
    let r := radixSlotSwitch n₀ gs sA sB ℓ wantTrue
    let rest := radixStageLoop n₀ ℓ slots js r.1
    (rest.1, r.2 :: rest.2)

lemma radixStageLoop_wf_out (n₀ L ℓ : ℕ) (hℓ : ℓ < L) (slots : List CompactSlot)
    (hslots_len : slots.length = 2 ^ L) :
    ∀ (js : List ℕ) (gs : List TermGate),
      GatesWF n₀ gs → (∀ s ∈ slots, s.WF (nextW n₀ gs) L) →
      (∀ j ∈ js, j < 2 ^ L) →
      let res := radixStageLoop n₀ ℓ slots js gs
      GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧
        res.1.length ≤ gs.length + js.length * (4 * L + 9) ∧
        res.2.length = js.length ∧
        ∀ s ∈ res.2, s.WF (nextW n₀ res.1) L
  | [], gs, hwf, _, _ => ⟨hwf, le_refl _, by simp [radixStageLoop], rfl, fun _ h => by cases h⟩
  | j :: js, gs, hwf, hslots, hjs => by
    dsimp only [radixStageLoop]
    have hj : j < 2 ^ L := hjs j List.mem_cons_self
    have hp : radixPartner ℓ j < 2 ^ L := radixPartner_lt hℓ hj
    have hj_len : j < slots.length := by rw [hslots_len]; exact hj
    have hp_len : radixPartner ℓ j < slots.length := by rw [hslots_len]; exact hp
    have hsA : (slots.getD j ⟨0, [], 0⟩).WF (nextW n₀ gs) L := by
      simp only [List.getD, List.getElem?_eq_getElem hj_len]
      exact hslots _ (List.getElem_mem hj_len)
    have hsB : (slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩).WF (nextW n₀ gs) L := by
      simp only [List.getD, List.getElem?_eq_getElem hp_len]
      exact hslots _ (List.getElem_mem hp_len)
    have hsw := radixSlotSwitch_wf_out n₀ gs hwf _ _ L ℓ hℓ hsA hsB (decide ((j / 2 ^ ℓ) % 2 = 1))
    let r := radixSlotSwitch n₀ gs (slots.getD j ⟨0, [], 0⟩)
      (slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩) ℓ (decide ((j / 2 ^ ℓ) % 2 = 1))
    have hnext1 : nextW n₀ gs ≤ nextW n₀ r.1 := Nat.add_le_add_left hsw.2.1 n₀
    have hsub := radixStageLoop_wf_out n₀ L ℓ hℓ slots hslots_len js r.1 hsw.1
      (fun s hs => (hslots s hs).mono hnext1)
      (fun u hu => hjs u (List.mem_cons_of_mem j hu))
    have hnext2 : nextW n₀ r.1 ≤ nextW n₀ (radixStageLoop n₀ ℓ slots js r.1).1 :=
      Nat.add_le_add_left hsub.2.1 n₀
    refine ⟨hsub.1, le_trans hsw.2.1 hsub.2.1, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      have hmul : (js.length + 1) * (4 * L + 9) = js.length * (4 * L + 9) + (4 * L + 9) := by
        ring
      dsimp only [r] at hsw hsub
      linarith [hsw.2.2.1, hsub.2.2.1, hmul]
    · rw [List.length_cons, List.length_cons]
      congr 1
      exact hsub.2.2.2.1
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hsw.2.2.2.mono hnext2
      · exact hsub.2.2.2.2 s hs'

lemma radixStageLoop_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (L ℓ : ℕ) (hℓ : ℓ < L) (slots : List CompactSlot)
    (hslots_len : slots.length = 2 ^ L) (hslots_wf : ∀ s ∈ slots, s.WF (nextW n₀ gs) L) :
    ∀ (js : List ℕ), (∀ j ∈ js, j < 2 ^ L) →
      let res := radixStageLoop n₀ ℓ slots js gs
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length ≤ gs.length + js.length * (4 * L + 9) ∧
        res.2.length = js.length ∧
        (∀ s ∈ res.2, s.WF (nextW n₀ res.1) L) ∧
        ∀ (k : ℕ) (hk : k < js.length),
          let j := js[k]'hk
          let sA := slots.getD j ⟨0, [], 0⟩
          let sB := slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩
          let want := decide ((j / 2 ^ ℓ) % 2 = 1)
          let cA := env sA.act && (env (sA.dest.getD ℓ 0) == want)
          let cB := env sB.act && (env (sB.dest.getD ℓ 0) == want)
          let out := res.2.getD k ⟨0, [], 0⟩
          env' out.act = (cA || cB) ∧
          (out.dest.map env') = (if cA then sA.dest.map env else sB.dest.map env) ∧
          env' out.val = (if cA then env sA.val else env sB.val) := by
  intro js
  induction js generalizing gs init env with
  | nil =>
    intro _
    refine ⟨env, wireExt_refl hm, by simp [radixStageLoop], rfl, fun s hs => ?_, fun k hk => ?_⟩
    · dsimp only [radixStageLoop] at hs; cases hs
    · exfalso; simp only [List.length_nil] at hk; exact Nat.not_lt_zero _ hk
  | cons j js ih =>
    intro hjs
    dsimp only [radixStageLoop]
    have hj : j < 2 ^ L := hjs j List.mem_cons_self
    have hp : radixPartner ℓ j < 2 ^ L := radixPartner_lt hℓ hj
    have hj_len : j < slots.length := by rw [hslots_len]; exact hj
    have hp_len : radixPartner ℓ j < slots.length := by rw [hslots_len]; exact hp
    have hsA : (slots.getD j ⟨0, [], 0⟩).WF (nextW n₀ gs) L := by
      simp only [List.getD, List.getElem?_eq_getElem hj_len]
      exact hslots_wf _ (List.getElem_mem hj_len)
    have hsB : (slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩).WF (nextW n₀ gs) L := by
      simp only [List.getD, List.getElem?_eq_getElem hp_len]
      exact hslots_wf _ (List.getElem_mem hp_len)
    obtain ⟨e1, hx1, hl1, hw1, heA, heD, heV⟩ :=
      radixSlotSwitch_spec hm _ _ L ℓ hℓ hsA hsB (decide ((j / 2 ^ ℓ) % 2 = 1))
    let r := radixSlotSwitch n₀ gs (slots.getD j ⟨0, [], 0⟩)
      (slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩) ℓ (decide ((j / 2 ^ ℓ) % 2 = 1))
    have hn1 : nextW n₀ gs ≤ nextW n₀ r.1 := Nat.add_le_add_left hx1.2.1 n₀
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ :=
      ih hx1.1 (fun s hs => (hslots_wf s hs).mono hn1)
        (fun u hu => hjs u (List.mem_cons_of_mem j hu))
    have hx12 := wireExt_trans hx1 hx2
    have hn2 : nextW n₀ r.1 ≤ nextW n₀ (radixStageLoop n₀ ℓ slots js r.1).1 :=
      Nat.add_le_add_left hx2.2.1 n₀
    refine ⟨e2, hx12, ?_, by rw [List.length_cons, List.length_cons, hlen2], ?_, ?_⟩
    · simp only [List.length_cons]
      have hmul : (js.length + 1) * (4 * L + 9) = js.length * (4 * L + 9) + (4 * L + 9) := by
        ring
      omega
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hw1.mono hn2
      · exact hw2 s hs'
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hcons0 : ∀ (x : CompactSlot) (xs : List CompactSlot) (d : CompactSlot),
            (x :: xs).getD 0 d = x := fun x xs d => by simp [List.getD]
        rw [hcons0]
        have hact := hx2.2.2 _ hw1.1
        have hdest := wireExt_map_eval hx2 hw1.2.2.1
        have hval := hx2.2.2 _ hw1.2.2.2
        rw [hact, hdest, hval, heA, heD, heV]
        exact ⟨rfl, rfl, rfl⟩
      | succ k' =>
        have hk' : k' < js.length := Nat.lt_of_succ_lt_succ (by simpa [List.length_cons] using hk)
        have hsub := he2 k' hk'
        have hconsS : ∀ (x : CompactSlot) (xs : List CompactSlot) (m : ℕ) (d : CompactSlot),
            (x :: xs).getD (m + 1) d = xs.getD m d := fun x xs m d => by simp [List.getD]
        simp only [List.getElem_cons_succ, hconsS]
        have hsA_lt : js[k']'hk' < slots.length := by
          rw [hslots_len]; exact hjs _ (List.getElem_mem hk)
        have hsB_lt : radixPartner ℓ (js[k']'hk') < slots.length := by
          rw [hslots_len]; exact radixPartner_lt hℓ (hjs _ (List.getElem_mem hk))
        have hsA_wf : (slots.getD (js[k']'hk') ⟨0, [], 0⟩).WF (nextW n₀ gs) L := by
          simp only [List.getD, List.getElem?_eq_getElem hsA_lt]
          exact hslots_wf _ (List.getElem_mem hsA_lt)
        have hsB_wf : (slots.getD (radixPartner ℓ (js[k']'hk')) ⟨0, [], 0⟩).WF
            (nextW n₀ gs) L := by
          simp only [List.getD, List.getElem?_eq_getElem hsB_lt]
          exact hslots_wf _ (List.getElem_mem hsB_lt)
        have ha1 := hx1.2.2 _ hsA_wf.1
        have hb1 := hx1.2.2 _ hsB_wf.1
        have hd1A : e1 ((slots.getD (js[k']'hk') ⟨0, [], 0⟩).dest.getD ℓ 0) =
            env ((slots.getD (js[k']'hk') ⟨0, [], 0⟩).dest.getD ℓ 0) := by
          apply hx1.2.2
          dsimp only [List.getD]
          rw [List.getElem?_eq_getElem (hsA_wf.2.1.symm ▸ hℓ)]
          exact hsA_wf.2.2.1 _ (List.getElem_mem _)
        have hd1B : e1 ((slots.getD (radixPartner ℓ (js[k']'hk')) ⟨0, [], 0⟩).dest.getD ℓ 0) =
            env ((slots.getD (radixPartner ℓ (js[k']'hk')) ⟨0, [], 0⟩).dest.getD ℓ 0) := by
          apply hx1.2.2
          dsimp only [List.getD]
          rw [List.getElem?_eq_getElem (hsB_wf.2.1.symm ▸ hℓ)]
          exact hsB_wf.2.2.1 _ (List.getElem_mem _)
        have hmapA := wireExt_map_eval hx1 hsA_wf.2.2.1
        have hmapB := wireExt_map_eval hx1 hsB_wf.2.2.1
        have hvA := hx1.2.2 _ hsA_wf.2.2.2
        have hvB := hx1.2.2 _ hsB_wf.2.2.2
        rw [hsub.1, hsub.2.1, hsub.2.2, ha1, hb1, hd1A, hd1B, hmapA, hmapB, hvA, hvB]
        exact ⟨rfl, rfl, rfl⟩

def radixCompactRec (n₀ L : ℕ) :
    ℕ → ℕ → List TermGate → List CompactSlot → List TermGate × List CompactSlot
  | 0, _, gs, slots => (gs, slots)
  | rem + 1, ℓ, gs, slots =>
    let stage := radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs
    radixCompactRec n₀ L rem (ℓ + 1) stage.1 stage.2

def radixCompact (n₀ L : ℕ) (gs : List TermGate) (slots : List CompactSlot) :
    List TermGate × List CompactSlot :=
  radixCompactRec n₀ L L 0 gs slots

lemma radixCompactRec_wf_out (n₀ L : ℕ) :
    ∀ (rem ℓ : ℕ) (_hsum : ℓ + rem = L) (gs : List TermGate) (slots : List CompactSlot),
      GatesWF n₀ gs → slots.length = 2 ^ L → (∀ s ∈ slots, s.WF (nextW n₀ gs) L) →
      let res := radixCompactRec n₀ L rem ℓ gs slots
      GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧
        res.1.length ≤ gs.length + rem * (2 ^ L * (4 * L + 9)) ∧
        res.2.length = 2 ^ L ∧
        ∀ s ∈ res.2, s.WF (nextW n₀ res.1) L
  | 0, ℓ, _, gs, slots, hwf, hlen, hslots =>
    ⟨hwf, le_refl _, by simp [radixCompactRec], hlen, hslots⟩
  | rem + 1, ℓ, hsum, gs, slots, hwf, hlen, hslots => by
    dsimp only [radixCompactRec]
    have hℓ : ℓ < L := by omega
    have hr := radixStageLoop_wf_out n₀ L ℓ hℓ slots hlen (List.range (2 ^ L)) gs hwf hslots
      (fun j hj => List.mem_range.mp hj)
    have hsub := radixCompactRec_wf_out n₀ L rem (ℓ + 1) (by omega)
      (radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs).1
      (radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs).2
      hr.1 (by simpa [List.length_range] using hr.2.2.2.1) hr.2.2.2.2
    refine ⟨hsub.1, le_trans hr.2.1 hsub.2.1, ?_, hsub.2.2.2.1, hsub.2.2.2.2⟩
    simp only [List.length_range] at hr
    have hmul : (rem + 1) * (2 ^ L * (4 * L + 9)) =
        rem * (2 ^ L * (4 * L + 9)) + 2 ^ L * (4 * L + 9) := by ring
    omega

lemma radixCompactRec_spec (n₀ L : ℕ) :
    ∀ (rem ℓ : ℕ) (_hsum : ℓ + rem = L) {gs : List TermGate} {init : List Bool}
      {env : ℕ → Bool} (_hm : EnvMatches n₀ gs init env) (slots : List CompactSlot)
      (_hslots_len : slots.length = 2 ^ L) (_hslots_wf : ∀ s ∈ slots, s.WF (nextW n₀ gs) L)
      (act : ℕ → Prop) (dest : ℕ → ℕ) (val : ℕ → Bool)
      (_hmono : ∀ m₁ m₂, m₁ < m₂ → m₁ < 2 ^ L → m₂ < 2 ^ L → act m₁ → act m₂ →
        dest m₁ < dest m₂ ∧ dest m₂ - dest m₁ ≤ m₂ - m₁)
      (_hdest_lt : ∀ m, m < 2 ^ L → act m → dest m < 2 ^ L)
      (_hinv : ∀ (j : ℕ) (_hj : j < 2 ^ L),
        let out := slots.getD j ⟨0, [], 0⟩
        (env out.act = true ↔ ∃ (m : ℕ) (_hm : m < 2 ^ L),
          act m ∧ radixPos ℓ m (dest m) = j) ∧
        (∀ (m : ℕ) (_hm : m < 2 ^ L), act m → radixPos ℓ m (dest m) = j →
          bitsToNat (out.dest.map env) = dest m ∧ env out.val = val m)),
      let res := radixCompactRec n₀ L rem ℓ gs slots
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length ≤ gs.length + rem * (2 ^ L * (4 * L + 9)) ∧
        res.2.length = 2 ^ L ∧
        (∀ s ∈ res.2, s.WF (nextW n₀ res.1) L) ∧
        ∀ (j : ℕ) (_hj : j < 2 ^ L),
          let out := res.2.getD j ⟨0, [], 0⟩
          (env' out.act = true ↔ ∃ (m : ℕ) (_hm : m < 2 ^ L),
            act m ∧ radixPos L m (dest m) = j) ∧
          (∀ (m : ℕ) (_hm : m < 2 ^ L), act m → radixPos L m (dest m) = j →
            bitsToNat (out.dest.map env') = dest m ∧ env' out.val = val m)
  | 0, ℓ, hsum, gs, init, env, hm, slots, hslots_len, hslots_wf,
      act, dest, val, _, _, hinv => by
    have hℓL : ℓ = L := by omega
    subst hℓL
    exact ⟨env, wireExt_refl hm, by simp [radixCompactRec], hslots_len, hslots_wf, hinv⟩
  | rem + 1, ℓ, hsum, gs, init, env, hm, slots, hslots_len, hslots_wf,
      act, dest, val, hmono, hdest_lt, hinv => by
    dsimp only [radixCompactRec]
    have hℓ : ℓ < L := by omega
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ :=
      radixStageLoop_spec hm L ℓ hℓ slots hslots_len hslots_wf (List.range (2 ^ L))
        (fun j hj => List.mem_range.mp hj)
    have hlen1' : (radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs).2.length = 2 ^ L := by
      simpa [List.length_range] using hlen1
    have hbit_eq : ∀ (s : CompactSlot) (hs : s.WF (nextW n₀ gs) L) (m : ℕ)
        (hbn : bitsToNat (s.dest.map env) = dest m),
        env (s.dest.getD ℓ 0) = decide ((dest m / 2 ^ ℓ) % 2 = 1) := by
      intro s hs m hbn
      have hℓs : ℓ < s.dest.length := by rw [hs.2.1]; exact hℓ
      have hd : s.dest.getD ℓ 0 = s.dest[ℓ]'hℓs := by
        simp [List.getD, List.getElem?_eq_getElem hℓs]
      rw [hd]
      have hget : (s.dest.map env)[ℓ]'(by rw [List.length_map]; exact hℓs) =
          env (s.dest[ℓ]'hℓs) := List.getElem_map _
      have hbit := bitsToNat_getElem (s.dest.map env) ℓ (by rw [List.length_map]; exact hℓs)
      rw [hget, hbn] at hbit
      exact hbit
    have hinv1 : ∀ (j : ℕ) (_hj : j < 2 ^ L),
        let out := (radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs).2.getD j ⟨0, [], 0⟩
        (e1 out.act = true ↔ ∃ (m : ℕ) (_hm : m < 2 ^ L),
          act m ∧ radixPos (ℓ + 1) m (dest m) = j) ∧
        (∀ (m : ℕ) (_hm : m < 2 ^ L), act m → radixPos (ℓ + 1) m (dest m) = j →
          bitsToNat (out.dest.map e1) = dest m ∧ e1 out.val = val m) := by
      intro j hj
      have hsub := he1 j (by simp [hj])
      have hj_get : (List.range (2 ^ L))[j]'(by simp [hj]) = j := List.getElem_range _
      simp only [hj_get] at hsub
      let p := radixPartner ℓ j
      have hp : p < 2 ^ L := radixPartner_lt hℓ hj
      let sA := slots.getD j ⟨0, [], 0⟩
      let sB := slots.getD p ⟨0, [], 0⟩
      have hsA_mem : sA ∈ slots := by
        dsimp only [sA, List.getD]
        rw [List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _
      have hsB_mem : sB ∈ slots := by
        dsimp only [sB, List.getD]
        rw [List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _
      have hsA_wf := hslots_wf sA hsA_mem
      have hsB_wf := hslots_wf sB hsB_mem
      let want := decide ((j / 2 ^ ℓ) % 2 = 1)
      constructor
      · rw [hsub.1, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        constructor
        · rintro (⟨hAact, hAbit⟩ | ⟨hBact, hBbit⟩)
          · obtain ⟨m, hmL, ham, hmpos⟩ := (hinv j hj).1.mp hAact
            obtain ⟨hbn, _⟩ := (hinv j hj).2 m hmL ham hmpos
            refine ⟨m, hmL, ham, (radixPos_step_iff hℓ hmL hj).2 ⟨?_, Or.inl hmpos⟩⟩
            have hbe := hbit_eq sA hsA_wf m hbn
            rw [beq_iff_eq] at hAbit
            exact hbe.symm.trans hAbit
          · obtain ⟨m, hmL, ham, hmpos⟩ := (hinv p hp).1.mp hBact
            obtain ⟨hbn, _⟩ := (hinv p hp).2 m hmL ham hmpos
            refine ⟨m, hmL, ham, (radixPos_step_iff hℓ hmL hj).2 ⟨?_, Or.inr hmpos⟩⟩
            have hbe := hbit_eq sB hsB_wf m hbn
            rw [beq_iff_eq] at hBbit
            exact hbe.symm.trans hBbit
        · rintro ⟨m, hmL, ham, hmpos⟩
          obtain ⟨hbitm, hpos0⟩ := (radixPos_step_iff hℓ hmL hj).1 hmpos
          rcases hpos0 with h0 | h0
          · left
            have hAact : env sA.act = true := (hinv j hj).1.mpr ⟨m, hmL, ham, h0⟩
            obtain ⟨hbn, _⟩ := (hinv j hj).2 m hmL ham h0
            refine ⟨hAact, ?_⟩
            rw [hbit_eq sA hsA_wf m hbn, hbitm]
            simp
          · right
            have hBact : env sB.act = true := (hinv p hp).1.mpr ⟨m, hmL, ham, h0⟩
            obtain ⟨hbn, _⟩ := (hinv p hp).2 m hmL ham h0
            refine ⟨hBact, ?_⟩
            rw [hbit_eq sB hsB_wf m hbn, hbitm]
            simp
      · intro m hmL ham hmpos
        obtain ⟨hbitm, hpos0⟩ := (radixPos_step_iff hℓ hmL hj).1 hmpos
        have hstep_A : (env sA.act && (env (sA.dest.getD ℓ 0) == want)) = true →
            radixPos ℓ m (dest m) = j := by
          intro hcA
          rw [Bool.and_eq_true] at hcA
          obtain ⟨m', hm'L, ham', hm'pos⟩ := (hinv j hj).1.mp hcA.1
          obtain ⟨hbn', _⟩ := (hinv j hj).2 m' hm'L ham' hm'pos
          have hbitm' : decide ((dest m' / 2 ^ ℓ) % 2 = 1) = want := by
            have hbe := hbit_eq sA hsA_wf m' hbn'
            rw [beq_iff_eq] at hcA
            exact hbe.symm.trans hcA.2
          have hm'1 : radixPos (ℓ + 1) m' (dest m') = j :=
            (radixPos_step_iff hℓ hm'L hj).2 ⟨hbitm', Or.inl hm'pos⟩
          have hmm' : m' = m :=
            radixPos_inj act dest hmono hm'L hmL ham' ham (hm'1.trans hmpos.symm)
          subst hmm'
          exact hm'pos
        rcases hpos0 with h0 | h0
        · have hAact : env sA.act = true := (hinv j hj).1.mpr ⟨m, hmL, ham, h0⟩
          obtain ⟨hbn, hvl⟩ := (hinv j hj).2 m hmL ham h0
          have hcA : (env sA.act && (env (sA.dest.getD ℓ 0) == want)) = true := by
            rw [Bool.and_eq_true]
            refine ⟨hAact, ?_⟩
            rw [hbit_eq sA hsA_wf m hbn, hbitm]
            dsimp only [want]
            simp
          rw [hsub.2.1, hsub.2.2, if_pos hcA, if_pos hcA]
          exact ⟨hbn, hvl⟩
        · have hne_jp : radixPos ℓ m (dest m) ≠ j := by
            rw [h0]
            dsimp only [p, radixPartner]
            have h2pos := Nat.two_pow_pos ℓ
            split_ifs with hj1
            · have hle1 : 1 ≤ j / 2 ^ ℓ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj1
              have hle_m : 2 ^ ℓ ≤ 2 ^ ℓ * (j / 2 ^ ℓ) := Nat.le_mul_of_pos_right _ hle1
              have hge : 2 ^ ℓ ≤ j := by
                linarith [Nat.div_add_mod j (2 ^ ℓ), Nat.zero_le (j % 2 ^ ℓ)]
              exact (Nat.sub_lt (lt_of_lt_of_le h2pos hge) h2pos).ne
            · exact (Nat.lt_add_of_pos_right h2pos).ne'
          have hcA_false : (env sA.act && (env (sA.dest.getD ℓ 0) == want)) = false := by
            by_contra hcA_ne
            have hcA_true := Bool.eq_true_of_not_eq_false hcA_ne
            exact hne_jp (hstep_A hcA_true)
          obtain ⟨hbn, hvl⟩ := (hinv p hp).2 m hmL ham h0
          rw [hsub.2.1, hsub.2.2, hcA_false]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hbn, hvl⟩
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ :=
      radixCompactRec_spec n₀ L rem (ℓ + 1) (by omega) hx1.1
        (radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs).2 hlen1' hw1
        act dest val hmono hdest_lt hinv1
    refine ⟨e2, wireExt_trans hx1 hx2, ?_, hlen2, hw2, he2⟩
    simp only [List.length_range] at hl1
    have hmul : (rem + 1) * (2 ^ L * (4 * L + 9)) =
        rem * (2 ^ L * (4 * L + 9)) + 2 ^ L * (4 * L + 9) := by ring
    omega

lemma radixCompact_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (L : ℕ) (slots : List CompactSlot)
    (hslots_len : slots.length = 2 ^ L) (hslots_wf : ∀ s ∈ slots, s.WF (nextW n₀ gs) L)
    (act : ℕ → Prop) (dest : ℕ → ℕ) (val : ℕ → Bool)
    (hslot_spec : ∀ (m : ℕ) (_hm : m < 2 ^ L),
      let s := slots.getD m ⟨0, [], 0⟩
      (env s.act = true ↔ act m) ∧
      (act m → bitsToNat (s.dest.map env) = dest m ∧ env s.val = val m))
    (hmono : ∀ m₁ m₂, m₁ < m₂ → m₁ < 2 ^ L → m₂ < 2 ^ L → act m₁ → act m₂ →
      dest m₁ < dest m₂ ∧ dest m₂ - dest m₁ ≤ m₂ - m₁)
    (hdest_lt : ∀ m, m < 2 ^ L → act m → dest m < 2 ^ L) :
    let res := radixCompact n₀ L gs slots
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length ≤ gs.length + L * (2 ^ L * (4 * L + 9)) ∧
      res.2.length = 2 ^ L ∧
      (∀ s ∈ res.2, s.WF (nextW n₀ res.1) L) ∧
      ∀ (j : ℕ) (_hj : j < 2 ^ L),
        let out := res.2.getD j ⟨0, [], 0⟩
        (env' out.act = true ↔ ∃ (m : ℕ) (_hm : m < 2 ^ L), act m ∧ dest m = j) ∧
        (∀ (m : ℕ) (_hm : m < 2 ^ L), act m → dest m = j →
          bitsToNat (out.dest.map env') = j ∧ env' out.val = val m) := by
  have hinv0 : ∀ (j : ℕ) (_hj : j < 2 ^ L),
      let out := slots.getD j ⟨0, [], 0⟩
      (env out.act = true ↔ ∃ (m : ℕ) (_hm : m < 2 ^ L),
        act m ∧ radixPos 0 m (dest m) = j) ∧
      (∀ (m : ℕ) (_hm : m < 2 ^ L), act m → radixPos 0 m (dest m) = j →
        bitsToNat (out.dest.map env) = dest m ∧ env out.val = val m) := by
    intro j hj
    simp only [radixPos_zero]
    constructor
    · constructor
      · intro ha; exact ⟨j, hj, (hslot_spec j hj).1.mp ha, rfl⟩
      · rintro ⟨m, _, ham, rfl⟩; exact (hslot_spec m hj).1.mpr ham
    · intro m _ ham heq
      subst heq
      exact (hslot_spec m hj).2 ham
  obtain ⟨e', hx, hl, hlen, hw, he⟩ :=
    radixCompactRec_spec n₀ L L 0 (zero_add L) hm slots hslots_len hslots_wf
      act dest val hmono hdest_lt hinv0
  dsimp only [radixCompact]
  refine ⟨e', hx, hl, hlen, hw, fun j hj => ?_⟩
  have h1 := he j hj
  constructor
  · rw [h1.1]
    constructor
    · rintro ⟨m, hmL, ham, hpos⟩
      rw [radixPos_full hmL (hdest_lt m hmL ham)] at hpos
      exact ⟨m, hmL, ham, hpos⟩
    · rintro ⟨m, hmL, ham, rfl⟩
      exact ⟨m, hmL, ham, radixPos_full hmL (hdest_lt m hmL ham)⟩
  · intro m hmL ham hdj
    have hpos : radixPos L m (dest m) = j := by
      rw [radixPos_full hmL (hdest_lt m hmL ham), hdj]
    have h2 := h1.2 m hmL ham hpos
    rw [hdj] at h2
    exact h2

end WireBuilderGadgets

/-! ### §2: Circuit-Backed Rational `S1` Adaptive Realization `(16)` and `(17)` -/

section IncWirePacking

/-- Sum of segment widths across a list of indices. -/
def segTotal {α : Type*} (w : α → ℕ) (ls : List α) : ℕ :=
  (ls.map w).sum

/-- Starting offset of `y` inside a segmented bit layout ordered by `ls`. -/
def segOff {α : Type*} [DecidableEq α] (w : α → ℕ) : List α → α → ℕ
  | [], _ => 0
  | x :: xs, y => if y = x then 0 else w x + segOff w xs y

/-- Concatenate bit vectors for every element of `ls`. -/
def segSlice {α : Type*} (w : α → ℕ) : (ls : List α) → (∀ x : α, Fin (w x) → Bool) → List Bool
  | [], _ => []
  | x :: xs, f => List.ofFn (f x) ++ segSlice w xs f

lemma segSlice_length {α : Type*} (w : α → ℕ) (f : ∀ x : α, Fin (w x) → Bool) :
    ∀ ls : List α, (segSlice w ls f).length = segTotal w ls
  | [] => rfl
  | x :: xs => by
    simp only [segSlice, segTotal, List.length_append, List.length_ofFn, List.map_cons,
      List.sum_cons, segSlice_length w f xs]

lemma segOff_add_lt {α : Type*} [DecidableEq α] (w : α → ℕ) :
    ∀ (ls : List α) (x : α) (k : ℕ), ls.Nodup → x ∈ ls → k < w x →
      segOff w ls x + k < segTotal w ls
  | [], _, _, _, hmem, _ => by cases hmem
  | y :: ys, x, k, hnod, hmem, hk => by
    simp only [segOff, segTotal, List.map_cons, List.sum_cons]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, zero_add]; omega
    · rw [if_neg hxy]
      have hx_ys : x ∈ ys := (List.mem_cons.mp hmem).resolve_left hxy
      have hsub := segOff_add_lt w ys x k (List.nodup_cons.mp hnod).2 hx_ys hk
      dsimp only [segTotal] at hsub
      omega

private lemma list_getD_append_left {l₁ l₂ : List Bool} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {l₁ l₂ : List Bool} {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma segSlice_getD {α : Type*} [DecidableEq α] (w : α → ℕ)
    (f : ∀ x : α, Fin (w x) → Bool) :
    ∀ (ls : List α) (x : α) (k : ℕ), ls.Nodup → x ∈ ls → (hk : k < w x) →
      (segSlice w ls f).getD (segOff w ls x + k) false = f x ⟨k, hk⟩
  | [], _, _, _, hmem, _ => by cases hmem
  | y :: ys, x, k, hnod, hmem, hk => by
    dsimp only [segSlice, segOff]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, zero_add, list_getD_append_left (by simp [hk])]
      simp [List.getD_eq_getElem?_getD, hk]
    · rw [if_neg hxy]
      have hx_ys : x ∈ ys := (List.mem_cons.mp hmem).resolve_left hxy
      have hlen : (List.ofFn (f y)).length = w y := by simp
      rw [list_getD_append_right (by rw [hlen]; omega), hlen]
      have hsub : w y + segOff w ys x + k - w y = segOff w ys x + k := by omega
      rw [hsub]
      exact segSlice_getD w f ys x k (List.nodup_cons.mp hnod).2 hx_ys hk

lemma segSlice_unpack_eq {α : Type*} [DecidableEq α] (w : α → ℕ) :
    ∀ (ls : List α) (L : List Bool),
      ls.Nodup → L.length = segTotal w ls →
      segSlice w ls (fun x k => L.getD (segOff w ls x + k.val) false) = L
  | [], L, _, hlen => by
    simp only [segTotal, List.map_nil, List.sum_nil] at hlen
    exact (List.length_eq_zero_iff.mp hlen).symm
  | x :: xs, L, hnod, hlen => by
    have hnod' := List.nodup_cons.mp hnod
    have hx_notin : x ∉ xs := hnod'.1
    have hlen_c : segTotal w (x :: xs) = w x + segTotal w xs := by
      simp [segTotal]
    have hwx_le : w x ≤ L.length := by omega
    have htake : List.ofFn (fun k : Fin (w x) =>
        L.getD (segOff w (x :: xs) x + k.val) false) = L.take (w x) := by
      apply List.ext_getElem
      · simp [hwx_le]
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        simp only [segOff, ↓reduceIte, zero_add, List.getElem_ofFn, List.getElem_take]
        have hi_L : i < L.length := lt_of_lt_of_le hi1 hwx_le
        simp [List.getD_eq_getElem?_getD, hi_L]
    have hdrop_len : (L.drop (w x)).length = segTotal w xs := by
      rw [List.length_drop]; omega
    have hdrop_eq : segSlice w xs (fun y k =>
        L.getD (segOff w (x :: xs) y + k.val) false) =
        segSlice w xs (fun y k => (L.drop (w x)).getD (segOff w xs y + k.val) false) := by
      have hsub : ∀ (ls' : List α), (∀ y ∈ ls', y ≠ x) →
          segSlice w ls' (fun y k => L.getD (segOff w (x :: xs) y + k.val) false) =
          segSlice w ls' (fun y k => (L.drop (w x)).getD (segOff w xs y + k.val) false) := by
        intro ls' hne
        induction ls' with
        | nil => rfl
        | cons z zs ihz =>
          dsimp only [segSlice]
          have hzx : z ≠ x := hne z List.mem_cons_self
          congr 1
          · apply List.ext_getElem (by simp)
            intro i hi1 _
            simp only [List.length_ofFn] at hi1
            simp only [segOff, if_neg hzx, List.getElem_ofFn]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
            have hidx : w x + segOff w xs z + i = w x + (segOff w xs z + i) := by ring
            rw [hidx]
          · exact ihz (fun y hy => hne y (List.mem_cons_of_mem z hy))
      exact hsub xs (fun y hy hxy => hx_notin (hxy ▸ hy))
    dsimp only [segSlice]
    rw [htake, hdrop_eq, segSlice_unpack_eq w xs (L.drop (w x)) hnod'.2 hdrop_len,
      List.take_append_drop]

/-- Incident demanded wires with `demSrc = v`. -/
noncomputable def incDemSrc (N : WireNetworkSpec) (v : N.V) : List N.I :=
  (Finset.univ.filter fun i : N.I => N.demSrc i = v).toList

/-- Incident demanded wires with `demDst = v`. -/
noncomputable def incDemDst (N : WireNetworkSpec) (v : N.V) : List N.I :=
  (Finset.univ.filter fun i : N.I => N.demDst i = v).toList

/-- Incident supply wires with `supSrc = v`. -/
noncomputable def incSupSrc (N : WireNetworkSpec) (v : N.V) : List N.E :=
  (Finset.univ.filter fun e : N.E => N.supSrc e = v).toList

/-- Incident supply wires with `supDst = v`. -/
noncomputable def incSupDst (N : WireNetworkSpec) (v : N.V) : List N.E :=
  (Finset.univ.filter fun e : N.E => N.supDst e = v).toList

lemma incDemSrc_nodup (N : WireNetworkSpec) (v : N.V) : (incDemSrc N v).Nodup :=
  Finset.nodup_toList _

lemma incDemDst_nodup (N : WireNetworkSpec) (v : N.V) : (incDemDst N v).Nodup :=
  Finset.nodup_toList _

lemma incSupSrc_nodup (N : WireNetworkSpec) (v : N.V) : (incSupSrc N v).Nodup :=
  Finset.nodup_toList _

lemma incSupDst_nodup (N : WireNetworkSpec) (v : N.V) : (incSupDst N v).Nodup :=
  Finset.nodup_toList _

lemma mem_incDemSrc (N : WireNetworkSpec) (v : N.V) (i : N.I) :
    i ∈ incDemSrc N v ↔ N.demSrc i = v := by
  simp [incDemSrc]

lemma mem_incDemDst (N : WireNetworkSpec) (v : N.V) (i : N.I) :
    i ∈ incDemDst N v ↔ N.demDst i = v := by
  simp [incDemDst]

lemma mem_incSupSrc (N : WireNetworkSpec) (v : N.V) (e : N.E) :
    e ∈ incSupSrc N v ↔ N.supSrc e = v := by
  simp [incSupSrc]

lemma mem_incSupDst (N : WireNetworkSpec) (v : N.V) (e : N.E) :
    e ∈ incSupDst N v ↔ N.supDst e = v := by
  simp [incSupDst]

/-- All incident supply endpoints `(e, isDst)` at `v`, listing `supSrc` then `supDst`. -/
noncomputable def incSupEnds (N : WireNetworkSpec) (v : N.V) : List (N.E × Bool) :=
  (incSupSrc N v).map (·, false) ++ (incSupDst N v).map (·, true)

lemma incSupEnds_nonempty (N : WireNetworkSpec) (v : N.V) : incSupEnds N v ≠ [] := by
  obtain ⟨e, he⟩ := N.every_vertex_has_edge v
  intro h
  rcases he with hsrc | hdst
  · have hm : (e, false) ∈ incSupEnds N v := by
      simp [incSupEnds, mem_incSupSrc, hsrc]
    rw [h] at hm
    cases hm
  · have hm : (e, true) ∈ incSupEnds N v := by
      simp [incSupEnds, mem_incSupDst, hdst]
    rw [h] at hm
    cases hm

lemma mem_incSupEnds (N : WireNetworkSpec) (v : N.V) (ep : N.E × Bool) :
    ep ∈ incSupEnds N v ↔
      (ep.2 = false ∧ N.supSrc ep.1 = v) ∨ (ep.2 = true ∧ N.supDst ep.1 = v) := by
  rcases ep with ⟨e, b⟩
  simp only [incSupEnds, List.mem_append, List.mem_map, Prod.mk.injEq, mem_incSupSrc,
    mem_incSupDst]
  cases b <;> simp

/-- Total incident external input wire count for `Kcirc ι v`. -/
noncomputable def incNumIn (N : WireNetworkSpec) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (v : N.V) : ℕ :=
  segTotal a (incDemSrc N v) + segTotal a (incDemDst N v) +
    segTotal (fun e => ι.1 + ι.2 e) (incSupSrc N v) +
    segTotal (fun e => ι.1 + ι.2 e) (incSupDst N v)

/-- Starting wire offset for `demSrc` edge `i` inside `incNumIn N a ι v`. -/
noncomputable def demSrcOff (N : WireNetworkSpec) (v : N.V) (a : N.I → ℕ) (i : N.I) : ℕ :=
  segOff a (incDemSrc N v) i

/-- Starting wire offset for `demDst` edge `i` inside `incNumIn N a ι v`. -/
noncomputable def demDstOff (N : WireNetworkSpec) (v : N.V) (a : N.I → ℕ) (i : N.I) : ℕ :=
  segTotal a (incDemSrc N v) + segOff a (incDemDst N v) i

/-- Starting wire offset for `supSrc` edge `e` inside `incNumIn N a ι v`. -/
noncomputable def supSrcOff (N : WireNetworkSpec) (v : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (e : N.E) : ℕ :=
  segTotal a (incDemSrc N v) + segTotal a (incDemDst N v) +
    segOff (fun e' => ι.1 + ι.2 e') (incSupSrc N v) e

/-- Starting wire offset for `supDst` edge `e` inside `incNumIn N a ι v`. -/
noncomputable def supDstOff (N : WireNetworkSpec) (v : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (e : N.E) : ℕ :=
  segTotal a (incDemSrc N v) + segTotal a (incDemDst N v) +
    segTotal (fun e' => ι.1 + ι.2 e') (incSupSrc N v) +
    segOff (fun e' => ι.1 + ι.2 e') (incSupDst N v) e

/-- Starting wire offset for incident supply endpoint `ep = (e, isDst)`. -/
noncomputable def supEndOff (N : WireNetworkSpec) (v : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (ep : N.E × Bool) : ℕ :=
  if ep.2 then supDstOff N v a ι ep.1 else supSrcOff N v a ι ep.1

/-- Canonical packed Boolean input vector for `(de, se)` restricted to incident wires at `v`. -/
noncomputable def packIncList (N : WireNetworkSpec) (v : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (de : DemAssign N a)
    (se : SupAssign N (fun e => ι.1 + ι.2 e)) : List Bool :=
  segSlice a (incDemSrc N v) (fun i k => decide (de.1 i k = 1)) ++
  segSlice a (incDemDst N v) (fun i k => decide (de.2 i k = 1)) ++
  segSlice (fun e => ι.1 + ι.2 e) (incSupSrc N v) (fun e k => decide ((se e).1 k = 1)) ++
  segSlice (fun e => ι.1 + ι.2 e) (incSupDst N v) (fun e k => decide ((se e).2 k = 1))

lemma packIncList_length (N : WireNetworkSpec) (v : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (de : DemAssign N a)
    (se : SupAssign N (fun e => ι.1 + ι.2 e)) :
    (packIncList N v a ι de se).length = incNumIn N a ι v := by
  simp only [packIncList, incNumIn, List.length_append, segSlice_length]

/-- Packed `Fin (incNumIn N a ι v) → Bool` input vector for `Kcirc ι v`. -/
noncomputable def packIncAssign (N : WireNetworkSpec) (v : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (de : DemAssign N a)
    (se : SupAssign N (fun e => ι.1 + ι.2 e)) : Fin (incNumIn N a ι v) → Bool :=
  fun idx => (packIncList N v a ι de se).getD idx.val false

lemma demSrcOff_lt {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ} {ι : ℕ × (N.E → ℕ)}
    {i : N.I} (hi : N.demSrc i = v) {k : ℕ} (hk : k < a i) :
    demSrcOff N v a i + k < incNumIn N a ι v := by
  have h1 := segOff_add_lt a (incDemSrc N v) i k (incDemSrc_nodup N v)
    ((mem_incDemSrc N v i).mpr hi) hk
  dsimp only [demSrcOff, incNumIn]; omega

lemma demDstOff_lt {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ} {ι : ℕ × (N.E → ℕ)}
    {i : N.I} (hi : N.demDst i = v) {k : ℕ} (hk : k < a i) :
    demDstOff N v a i + k < incNumIn N a ι v := by
  have h1 := segOff_add_lt a (incDemDst N v) i k (incDemDst_nodup N v)
    ((mem_incDemDst N v i).mpr hi) hk
  dsimp only [demDstOff, incNumIn]; omega

lemma supSrcOff_lt {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ} {ι : ℕ × (N.E → ℕ)}
    {e : N.E} (he : N.supSrc e = v) {k : ℕ} (hk : k < ι.1 + ι.2 e) :
    supSrcOff N v a ι e + k < incNumIn N a ι v := by
  have h1 := segOff_add_lt (fun e' => ι.1 + ι.2 e') (incSupSrc N v) e k
    (incSupSrc_nodup N v) ((mem_incSupSrc N v e).mpr he) hk
  dsimp only [supSrcOff, incNumIn]; omega

lemma supDstOff_lt {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ} {ι : ℕ × (N.E → ℕ)}
    {e : N.E} (he : N.supDst e = v) {k : ℕ} (hk : k < ι.1 + ι.2 e) :
    supDstOff N v a ι e + k < incNumIn N a ι v := by
  have h1 := segOff_add_lt (fun e' => ι.1 + ι.2 e') (incSupDst N v) e k
    (incSupDst_nodup N v) ((mem_incSupDst N v e).mpr he) hk
  dsimp only [supDstOff, incNumIn]; omega

lemma supEndOff_lt {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ} {ι : ℕ × (N.E → ℕ)}
    {ep : N.E × Bool} (hep : ep ∈ incSupEnds N v) {k : ℕ} (hk : k < ι.1 + ι.2 ep.1) :
    supEndOff N v a ι ep + k < incNumIn N a ι v := by
  rw [mem_incSupEnds] at hep
  rcases hep with ⟨hb, hs⟩ | ⟨hb, hd⟩
  · simp only [supEndOff, hb, Bool.false_eq_true, ↓reduceIte]
    exact supSrcOff_lt hs hk
  · simp only [supEndOff, hb, ↓reduceIte]
    exact supDstOff_lt hd hk

lemma packIncAssign_demSrc {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    {i : N.I} (hi : N.demSrc i = v) {k : ℕ} (hk : k < a i) :
    packIncAssign N v a ι de se ⟨demSrcOff N v a i + k, demSrcOff_lt hi hk⟩ =
      decide (de.1 i ⟨k, hk⟩ = 1) := by
  dsimp only [packIncAssign, packIncList, demSrcOff]
  have hlt1 : segOff a (incDemSrc N v) i + k < segTotal a (incDemSrc N v) :=
    segOff_add_lt a _ i k (incDemSrc_nodup N v) ((mem_incDemSrc N v i).mpr hi) hk
  rw [List.append_assoc, List.append_assoc,
    list_getD_append_left (by rw [segSlice_length]; exact hlt1)]
  exact segSlice_getD a _ (incDemSrc N v) i k (incDemSrc_nodup N v)
    ((mem_incDemSrc N v i).mpr hi) hk

lemma packIncAssign_demDst {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    {i : N.I} (hi : N.demDst i = v) {k : ℕ} (hk : k < a i) :
    packIncAssign N v a ι de se ⟨demDstOff N v a i + k, demDstOff_lt hi hk⟩ =
      decide (de.2 i ⟨k, hk⟩ = 1) := by
  dsimp only [packIncAssign, packIncList, demDstOff]
  let s1 := segSlice a (incDemSrc N v) (fun i k => decide (de.1 i k = 1))
  let s2 := segSlice a (incDemDst N v) (fun i k => decide (de.2 i k = 1))
  let s3 := segSlice (fun e => ι.1 + ι.2 e) (incSupSrc N v) (fun e k => decide ((se e).1 k = 1))
  let s4 := segSlice (fun e => ι.1 + ι.2 e) (incSupDst N v) (fun e k => decide ((se e).2 k = 1))
  have hs1 : s1.length = segTotal a (incDemSrc N v) := segSlice_length _ _ _
  have hlt2 : segOff a (incDemDst N v) i + k < segTotal a (incDemDst N v) :=
    segOff_add_lt a _ i k (incDemDst_nodup N v) ((mem_incDemDst N v i).mpr hi) hk
  have hs2 : s2.length = segTotal a (incDemDst N v) := segSlice_length _ _ _
  change (((s1 ++ s2) ++ s3) ++ s4).getD
    (segTotal a (incDemSrc N v) + segOff a (incDemDst N v) i + k) false = _
  rw [List.append_assoc, List.append_assoc]
  rw [list_getD_append_right (by rw [hs1]; omega), hs1]
  have hsub : segTotal a (incDemSrc N v) + segOff a (incDemDst N v) i + k -
      segTotal a (incDemSrc N v) = segOff a (incDemDst N v) i + k := by omega
  rw [hsub, list_getD_append_left (by rw [hs2]; exact hlt2)]
  exact segSlice_getD a _ (incDemDst N v) i k (incDemDst_nodup N v)
    ((mem_incDemDst N v i).mpr hi) hk

lemma packIncAssign_supSrc {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    {e : N.E} (he : N.supSrc e = v) {k : ℕ} (hk : k < ι.1 + ι.2 e) :
    packIncAssign N v a ι de se ⟨supSrcOff N v a ι e + k, supSrcOff_lt he hk⟩ =
      decide ((se e).1 ⟨k, hk⟩ = 1) := by
  dsimp only [packIncAssign, packIncList, supSrcOff]
  let s1 := segSlice a (incDemSrc N v) (fun i k => decide (de.1 i k = 1))
  let s2 := segSlice a (incDemDst N v) (fun i k => decide (de.2 i k = 1))
  let s3 := segSlice (fun e => ι.1 + ι.2 e) (incSupSrc N v) (fun e k => decide ((se e).1 k = 1))
  let s4 := segSlice (fun e => ι.1 + ι.2 e) (incSupDst N v) (fun e k => decide ((se e).2 k = 1))
  have hs1 : s1.length = segTotal a (incDemSrc N v) := segSlice_length _ _ _
  have hs2 : s2.length = segTotal a (incDemDst N v) := segSlice_length _ _ _
  have hs3 : s3.length = segTotal (fun e' => ι.1 + ι.2 e') (incSupSrc N v) :=
    segSlice_length _ _ _
  have hlt3 : segOff (fun e' => ι.1 + ι.2 e') (incSupSrc N v) e + k <
      segTotal (fun e' => ι.1 + ι.2 e') (incSupSrc N v) :=
    segOff_add_lt _ _ e k (incSupSrc_nodup N v) ((mem_incSupSrc N v e).mpr he) hk
  change (((s1 ++ s2) ++ s3) ++ s4).getD _ false = _
  rw [list_getD_append_left (by simp only [List.length_append, hs1, hs2, hs3]; omega)]
  rw [list_getD_append_right (by simp only [List.length_append, hs1, hs2]; omega)]
  simp only [List.length_append, hs1, hs2]
  have hsub : segTotal a (incDemSrc N v) + segTotal a (incDemDst N v) +
      segOff (fun e' => ι.1 + ι.2 e') (incSupSrc N v) e + k -
      (segTotal a (incDemSrc N v) + segTotal a (incDemDst N v)) =
      segOff (fun e' => ι.1 + ι.2 e') (incSupSrc N v) e + k := by omega
  rw [hsub]
  exact segSlice_getD (fun e' => ι.1 + ι.2 e') _ (incSupSrc N v) e k
    (incSupSrc_nodup N v) ((mem_incSupSrc N v e).mpr he) hk

lemma packIncAssign_supDst {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    {e : N.E} (he : N.supDst e = v) {k : ℕ} (hk : k < ι.1 + ι.2 e) :
    packIncAssign N v a ι de se ⟨supDstOff N v a ι e + k, supDstOff_lt he hk⟩ =
      decide ((se e).2 ⟨k, hk⟩ = 1) := by
  dsimp only [packIncAssign, packIncList, supDstOff]
  let s1 := segSlice a (incDemSrc N v) (fun i k => decide (de.1 i k = 1))
  let s2 := segSlice a (incDemDst N v) (fun i k => decide (de.2 i k = 1))
  let s3 := segSlice (fun e => ι.1 + ι.2 e) (incSupSrc N v) (fun e k => decide ((se e).1 k = 1))
  let s4 := segSlice (fun e => ι.1 + ι.2 e) (incSupDst N v) (fun e k => decide ((se e).2 k = 1))
  have hs1 : s1.length = segTotal a (incDemSrc N v) := segSlice_length _ _ _
  have hs2 : s2.length = segTotal a (incDemDst N v) := segSlice_length _ _ _
  have hs3 : s3.length = segTotal (fun e' => ι.1 + ι.2 e') (incSupSrc N v) :=
    segSlice_length _ _ _
  change (((s1 ++ s2) ++ s3) ++ s4).getD _ false = _
  rw [list_getD_append_right (by simp only [List.length_append, hs1, hs2, hs3]; omega)]
  simp only [List.length_append, hs1, hs2, hs3]
  have hsub : segTotal a (incDemSrc N v) + segTotal a (incDemDst N v) +
      segTotal (fun e' => ι.1 + ι.2 e') (incSupSrc N v) +
      segOff (fun e' => ι.1 + ι.2 e') (incSupDst N v) e + k -
      (segTotal a (incDemSrc N v) + segTotal a (incDemDst N v) +
        segTotal (fun e' => ι.1 + ι.2 e') (incSupSrc N v)) =
      segOff (fun e' => ι.1 + ι.2 e') (incSupDst N v) e + k := by omega
  rw [hsub]
  exact segSlice_getD (fun e' => ι.1 + ι.2 e') _ (incSupDst N v) e k
    (incSupDst_nodup N v) ((mem_incSupDst N v e).mpr he) hk

lemma packIncAssign_supEnd {N : WireNetworkSpec} {v : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    {ep : N.E × Bool} (hep : ep ∈ incSupEnds N v) {k : ℕ} (hk : k < ι.1 + ι.2 ep.1) :
    packIncAssign N v a ι de se ⟨supEndOff N v a ι ep + k, supEndOff_lt hep hk⟩ =
      decide ((if ep.2 then (se ep.1).2 else (se ep.1).1) ⟨k, hk⟩ = 1) := by
  rw [mem_incSupEnds] at hep
  rcases hep with ⟨hb, hs⟩ | ⟨hb, hd⟩
  · simp only [supEndOff, hb, Bool.false_eq_true, ↓reduceIte]
    exact packIncAssign_supSrc de se hs hk
  · simp only [supEndOff, hb, ↓reduceIte]
    exact packIncAssign_supDst de se hd hk

lemma exists_demSup_of_xIn (N : WireNetworkSpec) (v : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (xIn : Fin (incNumIn N a ι v) → Bool) :
    ∃ (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e)),
      packIncAssign N v a ι de se = xIn := by
  let L := List.ofFn xIn
  have hL : L.length = incNumIn N a ι v := by simp [L]
  let n1 := segTotal a (incDemSrc N v)
  let n2 := segTotal a (incDemDst N v)
  let n3 := segTotal (fun e => ι.1 + ι.2 e) (incSupSrc N v)
  let n4 := segTotal (fun e => ι.1 + ι.2 e) (incSupDst N v)
  have hsum : n1 + n2 + n3 + n4 = L.length := by
    rw [hL]; rfl
  let L1 := L.take n1
  let L2 := (L.drop n1).take n2
  let L3 := (L.drop (n1 + n2)).take n3
  let L4 := (L.drop (n1 + n2 + n3)).take n4
  have hL_split : L1 ++ L2 ++ L3 ++ L4 = L := by
    have h4 : L4 = L.drop (n1 + n2 + n3) := by
      dsimp only [L4]
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
    have h34 : L3 ++ L4 = L.drop (n1 + n2) := by
      rw [h4]
      dsimp only [L3]
      have hd : L.drop (n1 + n2 + n3) = (L.drop (n1 + n2)).drop n3 := by
        rw [List.drop_drop]
      rw [hd, List.take_append_drop]
    have h234 : L2 ++ (L3 ++ L4) = L.drop n1 := by
      rw [h34]
      dsimp only [L2]
      have hd : L.drop (n1 + n2) = (L.drop n1).drop n2 := by rw [List.drop_drop]
      rw [hd, List.take_append_drop]
    rw [List.append_assoc, List.append_assoc, h234]
    exact List.take_append_drop n1 L
  let u : (i : N.I) → Fin (a i) → ZMod 2 := fun i k =>
    if L1.getD (segOff a (incDemSrc N v) i + k.val) false then 1 else 0
  let w : (i : N.I) → Fin (a i) → ZMod 2 := fun i k =>
    if L2.getD (segOff a (incDemDst N v) i + k.val) false then 1 else 0
  let sS : (e : N.E) → Fin (ι.1 + ι.2 e) → ZMod 2 := fun e k =>
    if L3.getD (segOff (fun e' => ι.1 + ι.2 e') (incSupSrc N v) e + k.val) false then 1 else 0
  let sD : (e : N.E) → Fin (ι.1 + ι.2 e) → ZMod 2 := fun e k =>
    if L4.getD (segOff (fun e' => ι.1 + ι.2 e') (incSupDst N v) e + k.val) false then 1 else 0
  refine ⟨(u, w), fun e => (sS e, sD e), ?_⟩
  have hb : ∀ b : Bool, decide ((if b = true then (1 : ZMod 2) else 0) = 1) = b := by decide
  have h1 : segSlice a (incDemSrc N v) (fun i k => decide (u i k = 1)) = L1 := by
    simp only [u, hb]
    exact segSlice_unpack_eq a (incDemSrc N v) L1 (incDemSrc_nodup N v)
      (by dsimp only [L1]; rw [List.length_take, hL, min_eq_left]; dsimp only [incNumIn]; omega)
  have h2 : segSlice a (incDemDst N v) (fun i k => decide (w i k = 1)) = L2 := by
    simp only [w, hb]
    exact segSlice_unpack_eq a (incDemDst N v) L2 (incDemDst_nodup N v)
      (by
        dsimp only [L2]
        rw [List.length_take, List.length_drop, hL, min_eq_left]
        dsimp only [incNumIn]; omega)
  have h3 : segSlice (fun e => ι.1 + ι.2 e) (incSupSrc N v)
      (fun e k => decide (sS e k = 1)) = L3 := by
    simp only [sS, hb]
    exact segSlice_unpack_eq _ (incSupSrc N v) L3 (incSupSrc_nodup N v)
      (by
        dsimp only [L3]
        rw [List.length_take, List.length_drop, hL, min_eq_left]
        dsimp only [incNumIn]; omega)
  have h4 : segSlice (fun e => ι.1 + ι.2 e) (incSupDst N v)
      (fun e k => decide (sD e k = 1)) = L4 := by
    simp only [sD, hb]
    exact segSlice_unpack_eq _ (incSupDst N v) L4 (incSupDst_nodup N v)
      (by
        dsimp only [L4]
        rw [List.length_take, List.length_drop, hL, min_eq_left]
        dsimp only [incNumIn]; omega)
  have hlist : packIncList N v a ι (u, w) (fun e => (sS e, sD e)) = L := by
    dsimp only [packIncList]
    rw [h1, h2, h3, h4, hL_split]
  funext idx
  dsimp only [packIncAssign]
  rw [hlist]
  simp only [L, List.getD_eq_getElem?_getD, List.getElem?_ofFn, idx.isLt, ↓reduceDIte,
    Option.getD_some]

end IncWirePacking

section CircuitOuterRealizationDef

/-- Maximum demanded bit-width across all demand arcs of `N`. -/
def maxDem (N : WireNetworkSpec) (a : N.I → ℕ) : ℕ :=
  Finset.univ.sup a

lemma le_maxDem (N : WireNetworkSpec) (a : N.I → ℕ) (i : N.I) : a i ≤ maxDem N a :=
  Finset.le_sup (Finset.mem_univ i)

/-- Finite `F_2` outer-tuple realization obeying `(16)` together with explicit `TermCircuit`
representations of every vertex factor `K ι v` with bounded hidden bits and circuit sizes. -/
structure CircuitOuterWireRealization (N : WireNetworkSpec) (a : N.I → ℕ)
    (H' C₀ : ℝ) (C_tpl : ℕ) extends OuterWireRealization N a H' C₀ where
  Kcirc : (ℕ × (N.E → ℕ)) → N.V → TermCircuit
  Kcirc_wf : ∀ ι ∈ admitted, ∀ v : N.V, (Kcirc ι v).WellFormed
  Kcirc_numIn : ∀ ι ∈ admitted, ∀ v : N.V, (Kcirc ι v).numIn = incNumIn N a ι v
  Kcirc_hid_le : ∀ ι ∈ admitted, ∀ v : N.V,
    (Kcirc ι v).numHid ≤ C_tpl * (maxDem N a + 1)
  Kcirc_gates_le : ∀ ι ∈ admitted, ∀ v : N.V,
    (Kcirc ι v).gates.length ≤
      C_tpl * (maxDem N a + 1) * (Nat.clog 2 (maxDem N a + 2) + 2) ^ 3
  Kcirc_parity : ∀ ι (hι : ι ∈ admitted) (v : N.V) (de : DemAssign N a)
      (se : SupAssign N (fun e => ι.1 + ι.2 e)),
    (Kcirc ι v).parity
        (packIncAssign N v a ι de se ∘ Fin.cast (Kcirc_numIn ι hι v)) =
      K ι v de se

end CircuitOuterRealizationDef

section RationalGridCover

lemma foldl_ite_range_spec (p : ℕ → Prop) [DecidablePred p] (hp0 : p 0) :
    ∀ n : ℕ, 0 < n →
      let res := (List.range n).foldl (fun acc g => if p g then g else acc) 0
      res < n ∧ p res ∧ ∀ g : ℕ, res < g → g < n → ¬ p g
  | 0, h0 => by omega
  | 1, _ => by
    simp only [List.range_one, List.foldl_cons, ite_self, List.foldl_nil]
    exact ⟨Nat.zero_lt_one, hp0, fun g h1 h2 => by omega⟩
  | n + 2, _ => by
    have ih := foldl_ite_range_spec p hp0 (n + 1) (by omega)
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_concat]
    set res := (List.range (n + 1)).foldl (fun acc g => if p g then g else acc) 0
    by_cases hp : p (n + 1)
    · rw [if_pos hp]
      refine ⟨by omega, hp, fun g h1 h2 => by omega⟩
    · rw [if_neg hp]
      refine ⟨by omega, ih.2.1, fun g h1 h2 => ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | rfl
      · exact ih.2.2 g h1 hlt
      · exact hp

/-- Integer-inequality grid index selected for `v : α → ℕ`. -/
def ratGridPickG {α : Type*} [Fintype α] (KE D₁ D₂ : ℕ)
    (A_num B_num : α → ℕ) (v : α → ℕ) (a : α) : ℕ :=
  let S_B := ∑ a' : α, B_num a' * (v a') ^ 2
  (List.range KE).foldl (fun acc g =>
    if g ^ 2 * A_num a * S_B ≤ D₁ * D₂ * (v a) ^ 2 then g else acc) 0

lemma ratGridPickG_lt {α : Type*} [Fintype α] (KE D₁ D₂ : ℕ)
    (A_num B_num : α → ℕ) (v : α → ℕ) (a : α) (hKE : 0 < KE) :
    ratGridPickG KE D₁ D₂ A_num B_num v a < KE := by
  dsimp only [ratGridPickG]
  exact (foldl_ite_range_spec
    (fun g => g ^ 2 * A_num a * (∑ a' : α, B_num a' * (v a') ^ 2) ≤ D₁ * D₂ * (v a) ^ 2)
    (by simp) KE hKE).1

/-- Rational integer-inequality positive-quadrant grid cover for `weightedNorm q u ≤ 1`. -/
lemma rat_weightedNorm_grid_cover {α : Type*} [Fintype α]
    (q : α → ℝ) (hq : ∀ a : α, 0 < q a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (KE D₁ D₂ : ℕ) (A_num B_num : α → ℕ) (center : (α → Fin KE) → (α → ℝ)),
      0 < KE ∧ 0 < D₁ ∧ 0 < D₂ ∧ (∀ a, 0 < A_num a) ∧ (∀ a, 0 < B_num a) ∧
      (∀ g a, 0 ≤ center g a) ∧
      (∀ g, Compression.weightedNorm q (center g) ≤ 1) ∧
      ∀ (v : α → ℕ), v ≠ 0 →
        ∃ pickG : α → Fin KE,
          (∀ a, (pickG a : ℕ) = ratGridPickG KE D₁ D₂ A_num B_num v a) ∧
          let normV := Compression.weightedNorm q (fun a => (v a : ℝ))
          0 < normV ∧
          ∀ a : α, (v a : ℝ) / normV ≤ center pickG a + δ * Real.sqrt (q a) := by
  classical
  let δ₀ : ℝ := min (1 / 2) (δ / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hδ₀_le : 4 * δ₀ ≤ δ := by have := min_le_right (1 / 2) (δ / 4); linarith
  let ε : ℝ := δ₀ / 8
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 16 := by dsimp only [ε]; linarith
  let D₁ : ℕ := (Finset.univ.sup fun a : α => Nat.ceil (1 / (ε * δ₀ ^ 2 * q a))) + 1
  let D₂ : ℕ := (Finset.univ.sup fun a : α => Nat.ceil (q a / ε)) + 1
  have hD₁_pos : 0 < D₁ := Nat.succ_pos _
  have hD₂_pos : 0 < D₂ := Nat.succ_pos _
  have hD₁_real : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
  have hD₂_real : (0 : ℝ) < (D₂ : ℝ) := by exact_mod_cast hD₂_pos
  have hD₁_bound : ∀ a : α, 1 ≤ (D₁ : ℝ) * (ε * δ₀ ^ 2 * q a) := by
    intro a
    have hsup : Nat.ceil (1 / (ε * δ₀ ^ 2 * q a)) ≤ D₁ :=
      le_trans (Finset.le_sup (f := fun b : α => Nat.ceil (1 / (ε * δ₀ ^ 2 * q b)))
        (Finset.mem_univ a)) (Nat.le_succ _)
    have hc : 1 / (ε * δ₀ ^ 2 * q a) ≤ (D₁ : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hsup)
    have hpos : 0 < ε * δ₀ ^ 2 * q a := by have := hq a; positivity
    exact (div_le_iff₀ hpos).mp hc
  have hD₂_bound : ∀ a : α, q a ≤ (D₂ : ℝ) * ε := by
    intro a
    have hsup : Nat.ceil (q a / ε) ≤ D₂ :=
      le_trans (Finset.le_sup (f := fun b : α => Nat.ceil (q b / ε))
        (Finset.mem_univ a)) (Nat.le_succ _)
    have hc : q a / ε ≤ (D₂ : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hsup)
    exact (div_le_iff₀ hε_pos).mp hc
  let A_num : α → ℕ := fun a => Nat.ceil ((D₁ : ℝ) * δ₀ ^ 2 * q a)
  let B_num : α → ℕ := fun a => Nat.ceil ((D₂ : ℝ) / q a)
  have hA_pos : ∀ a, 0 < A_num a := fun a => by
    have : 0 < (D₁ : ℝ) * δ₀ ^ 2 * q a := by have := hq a; positivity
    exact Nat.ceil_pos.mpr this
  have hB_pos : ∀ a, 0 < B_num a := fun a => by
    have : 0 < (D₂ : ℝ) / q a := div_pos hD₂_real (hq a)
    exact Nat.ceil_pos.mpr this
  have hA_lo : ∀ a, (D₁ : ℝ) * δ₀ ^ 2 * q a ≤ (A_num a : ℝ) := fun a => Nat.le_ceil _
  have hA_hi : ∀ a, (A_num a : ℝ) < (D₁ : ℝ) * (1 + ε) * δ₀ ^ 2 * q a := by
    intro a
    have h1 := Nat.ceil_lt_add_one (by have := hq a; positivity : 0 ≤ (D₁ : ℝ) * δ₀ ^ 2 * q a)
    have h2 := hD₁_bound a
    have heq : (D₁ : ℝ) * (1 + ε) * δ₀ ^ 2 * q a =
        (D₁ : ℝ) * δ₀ ^ 2 * q a + (D₁ : ℝ) * (ε * δ₀ ^ 2 * q a) := by ring
    dsimp only [A_num]
    linarith
  have hB_lo : ∀ a, (D₂ : ℝ) / q a ≤ (B_num a : ℝ) := fun a => Nat.le_ceil _
  have hB_hi : ∀ a, (B_num a : ℝ) < (D₂ : ℝ) * (1 + ε) / q a := by
    intro a
    have h1 := Nat.ceil_lt_add_one (div_nonneg hD₂_real.le (hq a).le)
    have h2 : 1 ≤ (D₂ : ℝ) * ε / q a := (one_le_div (hq a)).mpr (hD₂_bound a)
    have heq : (D₂ : ℝ) * (1 + ε) / q a = (D₂ : ℝ) / q a + (D₂ : ℝ) * ε / q a := by ring
    dsimp only [B_num]
    linarith
  let KE : ℕ := Nat.ceil (1 / δ₀) + 2
  have hKE_pos : 0 < KE := by omega
  let raw : (α → Fin KE) → (α → ℝ) := fun g a => (g a : ℝ) * δ₀ * Real.sqrt (q a)
  let center : (α → Fin KE) → (α → ℝ) :=
    fun g => if Compression.weightedNorm q (raw g) ≤ 1 then raw g else 0
  refine ⟨KE, D₁, D₂, A_num, B_num, center, hKE_pos, hD₁_pos, hD₂_pos, hA_pos, hB_pos,
    ?_, ?_, ?_⟩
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
  · intro v hv0
    let S_B := ∑ a' : α, B_num a' * (v a') ^ 2
    let pickG : α → Fin KE := fun a =>
      ⟨ratGridPickG KE D₁ D₂ A_num B_num v a, ratGridPickG_lt KE D₁ D₂ A_num B_num v a hKE_pos⟩
    let normV := Compression.weightedNorm q (fun a => (v a : ℝ))
    refine ⟨pickG, fun _ => rfl, ?_⟩
    have hv_ex : ∃ a₀ : α, v a₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    have hnormSq_pos : 0 < Compression.weightedNormSq q (fun a => (v a : ℝ)) := by
      obtain ⟨a₀, ha₀⟩ := hv_ex
      have hva : (0 : ℝ) < (v a₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha₀
      have hterm : 0 < (v a₀ : ℝ) ^ 2 / q a₀ := div_pos (sq_pos_of_pos hva) (hq a₀)
      have hle := Finset.single_le_sum (f := fun a => (v a : ℝ) ^ 2 / q a)
        (fun a _ => div_nonneg (sq_nonneg _) (hq a).le) (Finset.mem_univ a₀)
      exact lt_of_lt_of_le hterm hle
    have hnorm_pos : 0 < normV := Real.sqrt_pos.mpr hnormSq_pos
    have hnorm_sq : normV ^ 2 = Compression.weightedNormSq q (fun a => (v a : ℝ)) :=
      Real.sq_sqrt hnormSq_pos.le
    have hSB_ge : (D₂ : ℝ) * normV ^ 2 ≤ (S_B : ℝ) := by
      rw [hnorm_sq, Compression.weightedNormSq, Finset.mul_sum]
      simp only [S_B, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 := mul_le_mul_of_nonneg_right (hB_lo a) (sq_nonneg (v a : ℝ))
      have heq : (D₂ : ℝ) * ((v a : ℝ) ^ 2 / q a) = (D₂ : ℝ) / q a * (v a : ℝ) ^ 2 := by ring
      linarith
    have hSB_le : (S_B : ℝ) ≤ (D₂ : ℝ) * (1 + ε) * normV ^ 2 := by
      rw [hnorm_sq, Compression.weightedNormSq, Finset.mul_sum]
      simp only [S_B, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 := mul_le_mul_of_nonneg_right (hB_hi a).le (sq_nonneg (v a : ℝ))
      have heq : (D₂ : ℝ) * (1 + ε) * ((v a : ℝ) ^ 2 / q a) =
          (D₂ : ℝ) * (1 + ε) / q a * (v a : ℝ) ^ 2 := by ring
      linarith
    have hraw_le : ∀ a : α, raw pickG a ≤ (v a : ℝ) / normV := by
      intro a
      have hspec := (foldl_ite_range_spec
        (fun g => g ^ 2 * A_num a * S_B ≤ D₁ * D₂ * (v a) ^ 2)
        (by simp) KE hKE_pos).2.1
      have hnat : (pickG a : ℕ) ^ 2 * A_num a * S_B ≤ D₁ * D₂ * (v a) ^ 2 := by
        simpa [pickG, ratGridPickG, S_B] using hspec
      have hreal : ((pickG a : ℝ)) ^ 2 * (A_num a : ℝ) * (S_B : ℝ) ≤
          (D₁ : ℝ) * (D₂ : ℝ) * (v a : ℝ) ^ 2 := by exact_mod_cast hnat
      have hmul_lo : ((pickG a : ℝ)) ^ 2 * ((D₁ : ℝ) * δ₀ ^ 2 * q a) * ((D₂ : ℝ) * normV ^ 2) ≤
          ((pickG a : ℝ)) ^ 2 * (A_num a : ℝ) * (S_B : ℝ) := by
        have h1 : (D₁ : ℝ) * δ₀ ^ 2 * q a * ((D₂ : ℝ) * normV ^ 2) ≤
            (A_num a : ℝ) * (S_B : ℝ) :=
          mul_le_mul (hA_lo a) hSB_ge (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (pickG a : ℝ))
        linarith
      have hD_pos : (0 : ℝ) < (D₁ : ℝ) * (D₂ : ℝ) := mul_pos hD₁_real hD₂_real
      have hle_div : ((pickG a : ℝ) * δ₀ * Real.sqrt (q a) * normV) ^ 2 ≤ (v a : ℝ) ^ 2 := by
        have hsqq : (Real.sqrt (q a)) ^ 2 = q a := Real.sq_sqrt (hq a).le
        have hcomb : ((pickG a : ℝ) * δ₀ * Real.sqrt (q a) * normV) ^ 2 * ((D₁ : ℝ) * (D₂ : ℝ)) ≤
            (v a : ℝ) ^ 2 * ((D₁ : ℝ) * (D₂ : ℝ)) := by
          have hl : ((pickG a : ℝ) * δ₀ * Real.sqrt (q a) * normV) ^ 2 *
                ((D₁ : ℝ) * (D₂ : ℝ)) =
              ((pickG a : ℝ)) ^ 2 * ((D₁ : ℝ) * δ₀ ^ 2 * q a) * ((D₂ : ℝ) * normV ^ 2) := by
            rw [mul_pow, mul_pow, mul_pow, hsqq]; ring
          linarith [le_trans hmul_lo hreal]
        exact le_of_mul_le_mul_right hcomb hD_pos
      have hlin : (pickG a : ℝ) * δ₀ * Real.sqrt (q a) * normV ≤ (v a : ℝ) :=
        le_of_sq_le_sq hle_div (Nat.cast_nonneg _)
      exact (le_div_iff₀ hnorm_pos).mpr hlin
    have hraw_norm : Compression.weightedNorm q (raw pickG) ≤ 1 := by
      rw [Compression.weightedNorm, Real.sqrt_le_one]
      have hsum : Compression.weightedNormSq q (raw pickG) ≤
          Compression.weightedNormSq q (fun a => (v a : ℝ) / normV) := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine div_le_div_of_nonneg_right ?_ (hq a).le
        exact pow_le_pow_left₀ (by dsimp only [raw]; positivity) (hraw_le a) 2
      have h1 : Compression.weightedNormSq q (fun a => (v a : ℝ) / normV) = 1 := by
        simp only [Compression.weightedNormSq]
        have heq : (∑ a : α, ((v a : ℝ) / normV) ^ 2 / q a) =
            Compression.weightedNormSq q (fun a => (v a : ℝ)) / normV ^ 2 := by
          rw [Compression.weightedNormSq, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [heq, ← hnorm_sq, div_self (pow_ne_zero 2 hnorm_pos.ne')]
      linarith
    have hcen : center pickG = raw pickG := if_pos hraw_norm
    refine ⟨hnorm_pos, fun a => ?_⟩
    rw [hcen]
    by_cases hva0 : v a = 0
    · simp only [hva0, Nat.cast_zero, zero_div]
      have hqnn : 0 ≤ raw pickG a + δ * Real.sqrt (q a) := by
        dsimp only [raw]; positivity
      exact hqnn
    · have hva_pos : (0 : ℝ) < (v a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hva0
      have hu_le1 : (v a : ℝ) / normV ≤ Real.sqrt (q a) := by
        have hle_sq : ((v a : ℝ) / normV) ^ 2 / q a ≤ 1 := by
          have hterm : ((v a : ℝ) / normV) ^ 2 / q a ≤
              ∑ a' : α, ((v a' : ℝ) / normV) ^ 2 / q a' :=
            Finset.single_le_sum (f := fun b : α => ((v b : ℝ) / normV) ^ 2 / q b)
              (fun b _ => div_nonneg (sq_nonneg _) (hq b).le) (Finset.mem_univ a)
          have h1 : ∑ a' : α, ((v a' : ℝ) / normV) ^ 2 / q a' = 1 := by
            have heq : (∑ a' : α, ((v a' : ℝ) / normV) ^ 2 / q a') =
                Compression.weightedNormSq q (fun a' => (v a' : ℝ)) / normV ^ 2 := by
              rw [Compression.weightedNormSq, Finset.sum_div]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [heq, ← hnorm_sq, div_self (pow_ne_zero 2 hnorm_pos.ne')]
          linarith
        have hsq := (div_le_one (hq a)).mp hle_sq
        exact Real.le_sqrt_of_sq_le hsq
      have hlt_KE_sub : (pickG a : ℕ) + 1 < KE := by
        by_contra hge
        have hge1 : KE - 1 ≤ (pickG a : ℕ) := by omega
        have hmax : (pickG a : ℕ) ≤ KE - 1 := by have := (pickG a).isLt; omega
        have heq : (pickG a : ℕ) = KE - 1 := le_antisymm hmax hge1
        have hmul_le : (pickG a : ℝ) * δ₀ ≤ 1 := by
          have h1 := le_trans (hraw_le a) hu_le1
          dsimp only [raw] at h1
          have hsqp : 0 < Real.sqrt (q a) := Real.sqrt_pos.mpr (hq a)
          nlinarith
        have hgt1 : 1 < (KE - 1 : ℕ) * δ₀ := by
          have hc : 1 / δ₀ < ((KE - 1 : ℕ) : ℝ) := by
            have hke : KE - 1 = Nat.ceil (1 / δ₀) + 1 := by dsimp only [KE]; omega
            rw [hke, Nat.cast_add, Nat.cast_one]
            linarith [Nat.le_ceil (1 / δ₀)]
          exact (div_lt_iff₀ hδ₀_pos).mp hc
        rw [heq] at hmul_le
        linarith
      have hfail := (foldl_ite_range_spec
        (fun g => g ^ 2 * A_num a * S_B ≤ D₁ * D₂ * (v a) ^ 2)
        (by simp) KE hKE_pos).2.2 ((pickG a : ℕ) + 1)
        (Nat.lt_succ_self _) hlt_KE_sub
      have hgt_nat : D₁ * D₂ * (v a) ^ 2 < ((pickG a : ℕ) + 1) ^ 2 * A_num a * S_B := by
        exact lt_of_not_ge hfail
      have hgt_real : (D₁ : ℝ) * (D₂ : ℝ) * (v a : ℝ) ^ 2 <
          ((pickG a : ℝ) + 1) ^ 2 * (A_num a : ℝ) * (S_B : ℝ) := by exact_mod_cast hgt_nat
      have hup_rhs : ((pickG a : ℝ) + 1) ^ 2 * (A_num a : ℝ) * (S_B : ℝ) ≤
          ((pickG a : ℝ) + 1) ^ 2 * ((D₁ : ℝ) * (1 + ε) * δ₀ ^ 2 * q a) *
            ((D₂ : ℝ) * (1 + ε) * normV ^ 2) := by
        have hqa := hq a
        have h1 : (A_num a : ℝ) * (S_B : ℝ) ≤
            ((D₁ : ℝ) * (1 + ε) * δ₀ ^ 2 * q a) * ((D₂ : ℝ) * (1 + ε) * normV ^ 2) :=
          mul_le_mul (hA_hi a).le hSB_le (Nat.cast_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((pickG a : ℝ) + 1))
        linarith
      have hD_pos : (0 : ℝ) < (D₁ : ℝ) * (D₂ : ℝ) := mul_pos hD₁_real hD₂_real
      have hsq_lt : (v a : ℝ) ^ 2 <
          (((pickG a : ℝ) + 1) * (1 + ε) * δ₀ * Real.sqrt (q a) * normV) ^ 2 := by
        have hsqq : (Real.sqrt (q a)) ^ 2 = q a := Real.sq_sqrt (hq a).le
        have hcomb : (v a : ℝ) ^ 2 * ((D₁ : ℝ) * (D₂ : ℝ)) <
            (((pickG a : ℝ) + 1) * (1 + ε) * δ₀ * Real.sqrt (q a) * normV) ^ 2 *
              ((D₁ : ℝ) * (D₂ : ℝ)) := by
          have hr : (((pickG a : ℝ) + 1) * (1 + ε) * δ₀ * Real.sqrt (q a) * normV) ^ 2 *
                ((D₁ : ℝ) * (D₂ : ℝ)) =
              ((pickG a : ℝ) + 1) ^ 2 * ((D₁ : ℝ) * (1 + ε) * δ₀ ^ 2 * q a) *
                ((D₂ : ℝ) * (1 + ε) * normV ^ 2) := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, hsqq]; ring
          linarith [lt_of_lt_of_le hgt_real hup_rhs]
        exact lt_of_mul_lt_mul_right hcomb hD_pos.le
      have hlin_lt : (v a : ℝ) <
          ((pickG a : ℝ) + 1) * (1 + ε) * δ₀ * Real.sqrt (q a) * normV := by
        have hsq_pos : 0 ≤ Real.sqrt (q a) := Real.sqrt_nonneg _
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
      have hu_lt : (v a : ℝ) / normV <
          ((pickG a : ℝ) + 1) * (1 + ε) * δ₀ * Real.sqrt (q a) :=
        (div_lt_iff₀ hnorm_pos).mpr hlin_lt
      have hpick_le1 : (pickG a : ℝ) * δ₀ ≤ 1 := by
        have h1 := le_trans (hraw_le a) hu_le1
        dsimp only [raw] at h1
        have hsqp : 0 < Real.sqrt (q a) := Real.sqrt_pos.mpr (hq a)
        nlinarith
      have herr_le : ((pickG a : ℝ) * δ₀ * ε + (1 + ε) * δ₀) ≤ δ := by
        have hε_eq : ε = δ₀ / 8 := rfl
        rw [hε_eq]
        nlinarith [hpick_le1, hδ₀_half, hδ₀_pos, hδ₀_le]
      have hrew : ((pickG a : ℝ) + 1) * (1 + ε) * δ₀ * Real.sqrt (q a) =
          raw pickG a + ((pickG a : ℝ) * δ₀ * ε + (1 + ε) * δ₀) * Real.sqrt (q a) := by
        dsimp only [raw]; ring
      have hmul_sq : ((pickG a : ℝ) * δ₀ * ε + (1 + ε) * δ₀) * Real.sqrt (q a) ≤
          δ * Real.sqrt (q a) :=
        mul_le_mul_of_nonneg_right herr_le (Real.sqrt_nonneg _)
      linarith

end RationalGridCover

section PadBitsHelper

/-- Pad a bit vector up to width `W` with low-order `false` MSB wires. -/
def padBitsWires (n₀ : ℕ) (gs : List TermGate) (xs : List ℕ) (W : ℕ) :
    List TermGate × List ℕ :=
  let rZ := constNatWires n₀ gs (W - xs.length) 0
  (rZ.1, xs ++ rZ.2)

lemma padBitsWires_wf_out (n₀ : ℕ) (gs : List TermGate) (hwf : GatesWF n₀ gs)
    (h0 : 0 < nextW n₀ gs) (xs : List ℕ) (W : ℕ)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) :
    GatesWF n₀ (padBitsWires n₀ gs xs W).1 ∧
      gs.length ≤ (padBitsWires n₀ gs xs W).1.length ∧
      ∀ w ∈ (padBitsWires n₀ gs xs W).2, w < nextW n₀ (padBitsWires n₀ gs xs W).1 := by
  dsimp only [padBitsWires]
  have hcz := constNatWires_wf_out n₀ (W - xs.length) 0 gs hwf h0
  refine ⟨hcz.1, hcz.2.1, fun w hw => ?_⟩
  rcases List.mem_append.mp hw with hx | hz
  · exact Nat.lt_of_lt_of_le (hxs w hx) (Nat.add_le_add_left hcz.2.1 n₀)
  · exact hcz.2.2 w hz

lemma padBitsWires_spec {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs) (xs : List ℕ) (W : ℕ)
    (hxs : ∀ x ∈ xs, x < nextW n₀ gs) (hlen : xs.length ≤ W) :
    let res := padBitsWires n₀ gs xs W
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length = gs.length + (W - xs.length) ∧
      res.2.length = W ∧
      (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
      bitsToNat (res.2.map env') = bitsToNat (xs.map env) := by
  dsimp only [padBitsWires]
  obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ := constNatWires_spec hm h0 (W - xs.length) 0
  refine ⟨e1, hx1, hl1, ?_, ?_, ?_⟩
  · simp only [List.length_append, hlen1]; omega
  · intro w hw
    rcases List.mem_append.mp hw with hx | hz
    · exact Nat.lt_of_lt_of_le (hxs w hx) (Nat.add_le_add_left hx1.2.1 n₀)
    · exact hw1 w hz
  · rw [List.map_append, bitsToNat_append, wireExt_map_eval hx1 hxs, he1]
    simp

end PadBitsHelper

/-! ### §2B: Circuit-Backed Rational `S1` Adaptive Realization `(16)` and `(17)` -/

section CircuitS1AdaptiveRealization

private lemma cauchy_weighted_inner_le' {α : Type*} [Fintype α]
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

private lemma weightedNorm_sq' {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ a : α, 0 < w a) (x : α → ℝ) :
    (Compression.weightedNorm w x) ^ 2 = Compression.weightedNormSq w x :=
  Real.sq_sqrt (Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hw a).le)

/-- Fixed rational `S1` adaptive-tree template table independent of demand vector `a`. -/
structure RatS1Template (N : WireNetworkSpec) (H' : ℝ) where
  KE : ℕ
  KI : ℕ
  D1E : ℕ
  D2E : ℕ
  D1I : ℕ
  D2I : ℕ
  hKE : 0 < KE
  hKI : 0 < KI
  hD1E : 0 < D1E
  hD2E : 0 < D2E
  A_numE : N.E → ℕ
  B_numE : N.E → ℕ
  A_numI : N.I → ℕ
  B_numI : N.I → ℕ
  hAE : ∀ e, 0 < A_numE e
  hBE : ∀ e, 0 < B_numE e
  j₀ : ℕ
  hj₀ : 1 ≤ j₀
  M_nat : ℕ
  hM : 1 ≤ M_nat
  R₁ : ℝ
  R₂ : ℝ
  B₀ : ℝ
  C₀ : ℝ
  hR₁ : 0 ≤ R₁
  hR₁₂ : R₁ < R₂
  hB₀ : 0 ≤ B₀
  hC₀ : 0 ≤ C₀
  hR₂_sq : R₂ ^ 2 < H'
  hj₀_le : (M_nat : ℝ) * ((j₀ : ℝ) * R₁ + B₀ * Real.sqrt j₀) ≤ (j₀ : ℝ) * (M_nat : ℝ) * R₂
  hC₀_bd : ∀ m_a : ℝ, 0 ≤ m_a →
    (R₂ * (m_a + (j₀ : ℝ) * (M_nat : ℝ))) ^ 2 ≤ H' * m_a ^ 2 + C₀
  d_vec : (N.I → Fin KI) → (N.I → ℕ)
  impl : (p : (N.E → Fin KE) × (N.I → Fin KI)) → WireImpl N (d_vec p.2)
  s : (p : (N.E → Fin KE) × (N.I → Fin KI)) → (impl p).ι → ℕ
  code : (p : (N.E → Fin KE) × (N.I → Fin KI)) → (impl p).ι → List Bool
  hlen : ∀ p j, (code p j).length = s p j
  hpf : ∀ p j₁ j₂, j₁ ≠ j₂ → ¬ (code p j₁ <+: code p j₂)
  hstep_bd : ∀ p j,
    Compression.weightedNorm N.q (fun e => ((impl p).S j e + s p j : ℕ)) ≤ (M_nat : ℝ) * B₀
  hinner_zero : ∀ gI j,
    ∑ e : N.E, ((0 : ℕ) : ℝ) * ((impl (fun _ => ⟨0, hKE⟩, gI)).S j e +
        s (fun _ => ⟨0, hKE⟩, gI) j : ℕ) / N.q e ≤
      (M_nat : ℝ) * R₁ * Compression.weightedNorm N.q (fun _ => ((0 : ℕ) : ℝ))
  hinner_pick : ∀ (v : N.E → ℕ) (_hv : v ≠ 0) (gI : N.I → Fin KI)
      (gE : N.E → Fin KE),
    (∀ e, (gE e : ℕ) = ratGridPickG KE D1E D2E A_numE B_numE v e) →
    ∀ j : (impl (gE, gI)).ι,
      ∑ e : N.E, (v e : ℝ) * ((impl (gE, gI)).S j e + s (gE, gI) j : ℕ) / N.q e ≤
        (M_nat : ℝ) * R₁ * Compression.weightedNorm N.q (fun e => (v e : ℝ))
  pickGI_spec : ∀ a : N.I → ℕ, a ≠ 0 →
    ∃ gI : N.I → Fin KI, ∀ i : N.I, (a i : ℝ) ≤
      (Nat.ceil (Compression.weightedNorm N.p (fun i' => (a i' : ℝ)) /
        ((j₀ : ℝ) * (M_nat : ℝ))) * j₀ : ℝ) * (d_vec gI i : ℝ)

/-- Construct a `RatS1Template N H'` from `AdmissibleIneq15 N H` and `H < H'`. -/
lemma buildRatS1Template
    (N : WireNetworkSpec) (hgeom : WireGeometryAssumptions N)
    (hI : Nonempty N.I) {H H' : ℝ} (hH0 : 0 ≤ H) (hHH' : H < H')
    (h15 : AdmissibleIneq15 N H) :
    Nonempty (RatS1Template N H') := by
  classical
  have hsqrt_lt : Real.sqrt H < Real.sqrt H' := Real.sqrt_lt_sqrt hH0 hHH'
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
  obtain ⟨KE, D1E, D2E, A_numE, B_numE, centerE, hKEpos, hD1E, hD2E, hAE, hBE,
    hE0, hEnorm, hEcov⟩ := rat_weightedNorm_grid_cover N.q N.hq hδ_pos
  obtain ⟨KI, D1I, D2I, A_numI, B_numI, centerI, hKIpos, _hD1I, _hD2I, _hAI, _hBI,
    hI0, hInorm, hIcov⟩ := rat_weightedNorm_grid_cover N.p N.hp hδ_pos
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
  let d_vec_of : (N.I → Fin KI) → (N.I → ℕ) :=
    fun gI i => Nat.ceil ((M_nat : ℝ) * yI gI i)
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
    let d_vec : N.I → ℕ := d_vec_of p.2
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
      have hcs := cauchy_weighted_inner_le' N.p N.hp (yI p.2)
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
    (⟨impl, s, code, ⟨hlen, hpf, hnorm_c, hcost⟩⟩ :
      Σ impl : WireImpl N d_vec, Σ s : impl.ι → ℕ, Σ code : impl.ι → List Bool,
        PLift ((∀ j, (code j).length = s j) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → ¬ (code j₁ <+: code j₂)) ∧
          (∀ j, Compression.weightedNorm N.q (fun e => (impl.S j e + s j : ℕ)) ≤
              (M_nat : ℝ) * B₀) ∧
          (∀ j, Compression.innerProd (w_raw p.1) (fun e => (impl.S j e + s j : ℕ)) ≤
              (M_nat : ℝ) * R₁)) )
  obtain ⟨⟨j₀, hj₀_ge1, hj₀_le⟩, h_all_j₀⟩ :=
    Compression.adaptive_complete_square_eq16 hM_pos hR₁₀ hR₁₂ hB₀_nonneg hR₂_sq
  obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ := h_all_j₀ j₀
  refine
    Nonempty.intro
    { KE := KE
      KI := KI
      D1E := D1E
      D2E := D2E
      D1I := D1I
      D2I := D2I
      hKE := hKEpos
      hKI := hKIpos
      hD1E := hD1E
      hD2E := hD2E
      A_numE := A_numE
      B_numE := B_numE
      A_numI := A_numI
      B_numI := B_numI
      hAE := hAE
      hBE := hBE
      j₀ := j₀
      hj₀ := hj₀_ge1
      M_nat := M_nat
      hM := hM_ge1
      R₁ := R₁
      R₂ := R₂
      B₀ := B₀
      C₀ := C₀
      hR₁ := hR₁₀
      hR₁₂ := hR₁₂
      hB₀ := hB₀_nonneg
      hC₀ := hC₀_nn
      hR₂_sq := hR₂_sq
      hj₀_le := hj₀_le
      hC₀_bd := hC₀_bd
      d_vec := d_vec_of
      impl := fun p => (stepPkg p).1
      s := fun p => (stepPkg p).2.1
      code := fun p => (stepPkg p).2.2.1
      hlen := fun p => (stepPkg p).2.2.2.down.1
      hpf := fun p => (stepPkg p).2.2.2.down.2.1
      hstep_bd := fun p => (stepPkg p).2.2.2.down.2.2.1
      hinner_zero := fun gI j => by
        simp only [Nat.cast_zero, zero_mul, zero_div, Finset.sum_const_zero]
        have hnn : 0 ≤ Compression.weightedNorm N.q (fun _ : N.E => (0 : ℝ)) :=
          Real.sqrt_nonneg _
        positivity
      hinner_pick := fun v hv gI gE hgE j => by
        obtain ⟨pickG, hpick, hnormV_pos, hcov⟩ := hEcov v hv
        have hgE_eq : gE = pickG := funext fun e => Fin.ext ((hgE e).trans (hpick e).symm)
        subst hgE_eq
        let P := stepPkg (gE, gI)
        have hcost_j : Compression.innerProd (w_raw gE)
            (fun e => ((P.1.S j e + P.2.1 j : ℕ) : ℝ)) ≤ (M_nat : ℝ) * R₁ :=
          P.2.2.2.down.2.2.2 j
        let u : N.E → ℝ := fun e => (v e : ℝ) / Compression.weightedNorm N.q (fun e => (v e : ℝ))
        have hsum_u : ∑ e : N.E, u e * ((P.1.S j e + P.2.1 j : ℕ) : ℝ) / N.q e ≤
            Compression.innerProd (w_raw gE) (fun e => ((P.1.S j e + P.2.1 j : ℕ) : ℝ)) := by
          dsimp only [Compression.innerProd]
          refine Finset.sum_le_sum fun e _ => ?_
          have h1 : u e / N.q e ≤ w_raw gE e :=
            div_le_div_of_nonneg_right (hcov e) (N.hq e).le
          have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (P.1.S j e + P.2.1 j))
          have hrew : u e * ((P.1.S j e + P.2.1 j : ℕ) : ℝ) / N.q e =
              u e / N.q e * ((P.1.S j e + P.2.1 j : ℕ) : ℝ) := by ring
          have hrew2 : w_raw gE e * ((P.1.S j e + P.2.1 j : ℕ) : ℝ) =
              ((P.1.S j e + P.2.1 j : ℕ) : ℝ) * w_raw gE e := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_u hcost_j) hnormV_pos.le
        have hlhs : Compression.weightedNorm N.q (fun e => (v e : ℝ)) *
              ∑ e : N.E, u e * ((P.1.S j e + P.2.1 j : ℕ) : ℝ) / N.q e =
            ∑ e : N.E, (v e : ℝ) * ((P.1.S j e + P.2.1 j : ℕ) : ℝ) / N.q e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          dsimp only [u]
          have hne := hnormV_pos.ne'
          field_simp [hne]
        rw [hlhs, mul_comm (Compression.weightedNorm N.q fun e => (v e : ℝ))] at hmul
        exact hmul
      pickGI_spec := fun a ha0 => by
        obtain ⟨pickGI, _, hm_pos, hcovI⟩ := hIcov a ha0
        refine ⟨pickGI, fun i => ?_⟩
        set m_a := Compression.weightedNorm N.p (fun i' => (a i' : ℝ))
        have ha_eq : (a i : ℝ) = m_a * ((a i : ℝ) / m_a) :=
          (mul_div_cancel₀ _ hm_pos.ne').symm
        have hjM_pos : (0 : ℝ) < (j₀ : ℝ) * (M_nat : ℝ) := by positivity
        have hk_ge : m_a ≤ (Nat.ceil (m_a / ((j₀ : ℝ) * (M_nat : ℝ))) * j₀ : ℕ) *
            (M_nat : ℝ) := by
          have hc := Nat.le_ceil (m_a / ((j₀ : ℝ) * (M_nat : ℝ)))
          have hmul := (div_le_iff₀ hjM_pos).mp hc
          push_cast
          linarith
        have hd_ge : (M_nat : ℝ) * yI pickGI i ≤ (d_vec_of pickGI i : ℝ) := Nat.le_ceil _
        have hres : (a i : ℝ) ≤ (Nat.ceil (m_a / ((j₀ : ℝ) * (M_nat : ℝ))) * j₀ : ℕ) *
            (d_vec_of pickGI i : ℝ) := calc
          (a i : ℝ) = m_a * ((a i : ℝ) / m_a) := ha_eq
          _ ≤ m_a * yI pickGI i := mul_le_mul_of_nonneg_left (hcovI i) hm_pos.le
          _ ≤ ((Nat.ceil (m_a / ((j₀ : ℝ) * (M_nat : ℝ))) * j₀ : ℕ) * (M_nat : ℝ)) *
                yI pickGI i := mul_le_mul_of_nonneg_right hk_ge (hyI_nonneg pickGI i)
          _ = (Nat.ceil (m_a / ((j₀ : ℝ) * (M_nat : ℝ))) * j₀ : ℕ) *
                ((M_nat : ℝ) * yI pickGI i) := by ring
          _ ≤ (Nat.ceil (m_a / ((j₀ : ℝ) * (M_nat : ℝ))) * j₀ : ℕ) *
                (d_vec_of pickGI i : ℝ) :=
              mul_le_mul_of_nonneg_left hd_ge (Nat.cast_nonneg _)
        push_cast at hres
        exact hres }

/-- Deterministic `gE` selection used at node vector `v : N.E → ℕ` in the `RatS1Template`. -/
def ratTemplatePickGE {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (v : N.E → ℕ) : N.E → Fin T.KE :=
  if v = 0 then fun _ => ⟨0, T.hKE⟩
  else fun e => ⟨ratGridPickG T.KE T.D1E T.D2E T.A_numE T.B_numE v e,
    ratGridPickG_lt T.KE T.D1E T.D2E T.A_numE T.B_numE v e T.hKE⟩

/-- Build the rational `AdaptiveTree` from `RatS1Template` at `gI` and `depth`. -/
noncomputable def ratTemplateTree {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) :
    (depth : ℕ) → (v : N.E → ℕ) → AdaptiveTree N (T.d_vec gI) depth
  | 0, _ => AdaptiveTree.leaf
  | depth + 1, v =>
    let gE := ratTemplatePickGE T v
    AdaptiveTree.node (T.impl (gE, gI)) (T.s (gE, gI)) (T.code (gE, gI))
      (T.hlen (gE, gI)) (T.hpf (gE, gI))
      fun j => ratTemplateTree T gI depth (fun e => v e + ((T.impl (gE, gI)).S j e +
        T.s (gE, gI) j))

lemma ratTemplateTree_obeys {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) :
    ∀ (depth : ℕ) (v : N.E → ℕ),
      AdaptiveTree.ObeysStepBound (T.M_nat : ℝ) T.R₁ T.B₀ v (ratTemplateTree T gI depth v)
  | 0, _ => trivial
  | depth + 1, v => by
    dsimp only [ratTemplateTree, AdaptiveTree.ObeysStepBound]
    refine ⟨?_, fun j => ratTemplateTree_obeys T gI depth _⟩
    by_cases hv0 : v = 0
    · have hge : ratTemplatePickGE T v = fun _ => ⟨0, T.hKE⟩ := if_pos hv0
      generalize hge' : ratTemplatePickGE T v = gE
      rw [hge'] at hge
      subst hge
      intro j
      refine ⟨T.hstep_bd _ j, ?_⟩
      simpa [hv0] using T.hinner_zero gI j
    · have hge : ratTemplatePickGE T v = fun e =>
          ⟨ratGridPickG T.KE T.D1E T.D2E T.A_numE T.B_numE v e,
            ratGridPickG_lt T.KE T.D1E T.D2E T.A_numE T.B_numE v e T.hKE⟩ := if_neg hv0
      generalize hge' : ratTemplatePickGE T v = gE
      rw [hge'] at hge
      subst hge
      intro j
      refine ⟨T.hstep_bd _ j, T.hinner_pick v hv0 gI _ (fun _ => rfl) j⟩

/-! ##### `ratGridStepGadget`, `stepTruthTableGadget`, `compactCheckStream` -/

private lemma nat_lt_two_pow_clog_succ (x : ℕ) : x < 2 ^ (Nat.clog 2 (x + 1) + 1) := by
  have h1 : x + 1 ≤ 2 ^ Nat.clog 2 (x + 1) := Nat.le_pow_clog (by decide) (x + 1)
  have h2 : 2 ^ Nat.clog 2 (x + 1) ≤ 2 ^ (Nat.clog 2 (x + 1) + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  omega

private lemma foldl_ratGridPickG_lt_val {α : Type*} [Fintype α] (KE D₁ D₂ : ℕ)
    (A_num B_num : α → ℕ) (v : α → ℕ) (a : α) :
    ∀ k : ℕ, (List.range k).foldl (fun acc g =>
      if g ^ 2 * A_num a * (∑ a' : α, B_num a' * (v a') ^ 2) ≤ D₁ * D₂ * (v a) ^ 2
      then g else acc) 0 ≤ k
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.foldl_concat]
    split_ifs
    · exact Nat.le_succ _
    · exact le_trans (foldl_ratGridPickG_lt_val KE D₁ D₂ A_num B_num v a k) (Nat.le_succ _)

/-- Recursive edge comparison loop starting from existing `gs` and initial `acc`. -/
private def ratGridEdgeRec (n₀ KE D12 A_e b_KE W_SB W_v : ℕ)
    (S_B vSq_e : List ℕ) : ℕ → List TermGate → List ℕ → List TermGate × List ℕ
  | 0, gs, acc => (gs, acc)
  | k + 1, gs, acc =>
    let rPrev := ratGridEdgeRec n₀ KE D12 A_e b_KE W_SB W_v S_B vSq_e k gs acc
    let b_A := Nat.clog 2 (KE ^ 2 * A_e + 1) + 1
    let b_DD := Nat.clog 2 (D12 + 1) + 1
    let W_cmp := max (b_A + W_SB) (b_DD + 2 * W_v) + 1
    let cA := constNatWires n₀ rPrev.1 b_A (k ^ 2 * A_e)
    let mulL := mulBitsWires n₀ cA.1 cA.2 S_B
    let padL := padBitsWires n₀ mulL.1 mulL.2 W_cmp
    let cDD := constNatWires n₀ padL.1 b_DD D12
    let mulR := mulBitsWires n₀ cDD.1 cDD.2 vSq_e
    let padR := padBitsWires n₀ mulR.1 mulR.2 W_cmp
    let cmp := leBitsWires n₀ padR.1 padL.2 padR.2
    let cG := constNatWires n₀ cmp.1 b_KE k
    muxVecWires n₀ cG.1 cmp.2 cG.2 rPrev.2

private lemma ratGridEdgeRec_wf_out (n₀ KE D12 A_e b_KE W_SB W_v : ℕ)
    (S_B vSq_e : List ℕ) :
    ∀ (k : ℕ) (gs : List TermGate) (acc : List ℕ),
      GatesWF n₀ gs → 0 < nextW n₀ gs →
      (∀ w ∈ S_B, w < nextW n₀ gs) →
      (∀ w ∈ vSq_e, w < nextW n₀ gs) →
      (∀ w ∈ acc, w < nextW n₀ gs) →
      GatesWF n₀ (ratGridEdgeRec n₀ KE D12 A_e b_KE W_SB W_v S_B vSq_e k gs acc).1 ∧
        gs.length ≤ (ratGridEdgeRec n₀ KE D12 A_e b_KE W_SB W_v S_B vSq_e k gs acc).1.length ∧
        ∀ w ∈ (ratGridEdgeRec n₀ KE D12 A_e b_KE W_SB W_v S_B vSq_e k gs acc).2,
          w < nextW n₀ (ratGridEdgeRec n₀ KE D12 A_e b_KE W_SB W_v S_B vSq_e k gs acc).1
  | 0, gs, acc, hwf, _, _, _, hacc => ⟨hwf, le_refl _, hacc⟩
  | k + 1, gs, acc, hwf, h0, hSB, hvSq, hacc => by
    dsimp only [ratGridEdgeRec]
    have hprev := ratGridEdgeRec_wf_out n₀ KE D12 A_e b_KE W_SB W_v S_B vSq_e k gs acc
      hwf h0 hSB hvSq hacc
    set rPrev := ratGridEdgeRec n₀ KE D12 A_e b_KE W_SB W_v S_B vSq_e k gs acc
    set b_A := Nat.clog 2 (KE ^ 2 * A_e + 1) + 1
    set b_DD := Nat.clog 2 (D12 + 1) + 1
    set W_cmp := max (b_A + W_SB) (b_DD + 2 * W_v) + 1
    have hn0 : nextW n₀ gs ≤ nextW n₀ rPrev.1 := Nat.add_le_add_left hprev.2.1 n₀
    have h01 : 0 < nextW n₀ rPrev.1 := lt_of_lt_of_le h0 hn0
    have hcA := constNatWires_wf_out n₀ b_A (k ^ 2 * A_e) rPrev.1 hprev.1 h01
    set cA := constNatWires n₀ rPrev.1 b_A (k ^ 2 * A_e)
    have hn1 : nextW n₀ gs ≤ nextW n₀ cA.1 :=
      le_trans hn0 (Nat.add_le_add_left hcA.2.1 n₀)
    have h02 : 0 < nextW n₀ cA.1 := lt_of_lt_of_le h0 hn1
    have hmulL := mulBitsWires_wf_out n₀ cA.2 S_B cA.1 hcA.1 h02 hcA.2.2
      (fun w hw => lt_of_lt_of_le (hSB w hw) hn1)
    set mulL := mulBitsWires n₀ cA.1 cA.2 S_B
    have hn2 : nextW n₀ gs ≤ nextW n₀ mulL.1 :=
      le_trans hn1 (Nat.add_le_add_left hmulL.2.1 n₀)
    have h03 : 0 < nextW n₀ mulL.1 := lt_of_lt_of_le h0 hn2
    have hpadL := padBitsWires_wf_out n₀ mulL.1 hmulL.1 h03 mulL.2 W_cmp hmulL.2.2
    set padL := padBitsWires n₀ mulL.1 mulL.2 W_cmp
    have hn3 : nextW n₀ gs ≤ nextW n₀ padL.1 :=
      le_trans hn2 (Nat.add_le_add_left hpadL.2.1 n₀)
    have h04 : 0 < nextW n₀ padL.1 := lt_of_lt_of_le h0 hn3
    have hcDD := constNatWires_wf_out n₀ b_DD D12 padL.1 hpadL.1 h04
    set cDD := constNatWires n₀ padL.1 b_DD D12
    have hn4 : nextW n₀ gs ≤ nextW n₀ cDD.1 :=
      le_trans hn3 (Nat.add_le_add_left hcDD.2.1 n₀)
    have h05 : 0 < nextW n₀ cDD.1 := lt_of_lt_of_le h0 hn4
    have hmulR := mulBitsWires_wf_out n₀ cDD.2 vSq_e cDD.1 hcDD.1 h05 hcDD.2.2
      (fun w hw => lt_of_lt_of_le (hvSq w hw) hn4)
    set mulR := mulBitsWires n₀ cDD.1 cDD.2 vSq_e
    have hn5 : nextW n₀ gs ≤ nextW n₀ mulR.1 :=
      le_trans hn4 (Nat.add_le_add_left hmulR.2.1 n₀)
    have h06 : 0 < nextW n₀ mulR.1 := lt_of_lt_of_le h0 hn5
    have hpadR := padBitsWires_wf_out n₀ mulR.1 hmulR.1 h06 mulR.2 W_cmp hmulR.2.2
    set padR := padBitsWires n₀ mulR.1 mulR.2 W_cmp
    have hpadL_lt : ∀ w ∈ padL.2, w < nextW n₀ padR.1 := fun w hw =>
      lt_of_lt_of_le (hpadL.2.2 w hw)
        (Nat.add_le_add_left (le_trans hcDD.2.1 (le_trans hmulR.2.1 hpadR.2.1)) n₀)
    have hn6 : nextW n₀ gs ≤ nextW n₀ padR.1 :=
      le_trans hn5 (Nat.add_le_add_left hpadR.2.1 n₀)
    have h07 : 0 < nextW n₀ padR.1 := lt_of_lt_of_le h0 hn6
    have hcmp := leBitsWires_wf_out n₀ padR.1 hpadR.1 h07 padL.2 padR.2 hpadL_lt hpadR.2.2
    set cmp := leBitsWires n₀ padR.1 padL.2 padR.2
    have hn7 : nextW n₀ gs ≤ nextW n₀ cmp.1 :=
      le_trans hn6 (Nat.add_le_add_left hcmp.2.1 n₀)
    have h08 : 0 < nextW n₀ cmp.1 := lt_of_lt_of_le h0 hn7
    have hcG := constNatWires_wf_out n₀ b_KE k cmp.1 hcmp.1 h08
    set cG := constNatWires n₀ cmp.1 b_KE k
    have hn8 : nextW n₀ rPrev.1 ≤ nextW n₀ cG.1 := Nat.add_le_add_left
      (le_trans hcA.2.1 (le_trans hmulL.2.1 (le_trans hpadL.2.1 (le_trans hcDD.2.1
        (le_trans hmulR.2.1 (le_trans hpadR.2.1 (le_trans hcmp.2.1 hcG.2.1))))))) n₀
    have hmux := muxVecWires_wf_out n₀ cmp.2 cG.2 rPrev.2 cG.1 hcG.1
      (lt_of_lt_of_le hcmp.2.2 (Nat.add_le_add_left hcG.2.1 n₀)) hcG.2.2
      (fun w hw => lt_of_lt_of_le (hprev.2.2 w hw) hn8)
    refine ⟨hmux.1, ?_, hmux.2.2⟩
    exact le_trans hprev.2.1 (le_trans hcA.2.1 (le_trans hmulL.2.1 (le_trans hpadL.2.1
      (le_trans hcDD.2.1 (le_trans hmulR.2.1 (le_trans hpadR.2.1
        (le_trans hcmp.2.1 (le_trans hcG.2.1 hmux.2.1))))))))

private lemma ratGridEdgeRec_spec {n₀ : ℕ} {init : List Bool}
    (KE D12 A_e b_KE W_SB W_v : ℕ) (S_B vSq_e : List ℕ)
    (hSB_len : S_B.length = W_SB) (hvSq_len : vSq_e.length = 2 * W_v)
    (hbKE : KE ≤ 2 ^ b_KE) {gs : List TermGate} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (acc : List ℕ) (hlen_acc : acc.length = b_KE)
    (hSB : ∀ w ∈ S_B, w < nextW n₀ gs)
    (hvSq : ∀ w ∈ vSq_e, w < nextW n₀ gs)
    (hacc : ∀ w ∈ acc, w < nextW n₀ gs)
    (hacc_val : bitsToNat (acc.map env) = 0) :
    ∀ (k : ℕ) (_hk : k ≤ KE),
      let res := ratGridEdgeRec n₀ KE D12 A_e b_KE W_SB W_v S_B vSq_e k gs acc
      let b_A := Nat.clog 2 (KE ^ 2 * A_e + 1) + 1
      let b_DD := Nat.clog 2 (D12 + 1) + 1
      let W_cmp := max (b_A + W_SB) (b_DD + 2 * W_v) + 1
      let stepCap := b_A + (8 * b_A * (b_A + W_SB + 1) + W_SB) + W_cmp +
        b_DD + (8 * b_DD * (b_DD + 2 * W_v + 1) + 2 * W_v) + W_cmp +
        (5 * W_cmp + 1) + b_KE + 4 * b_KE
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length ≤ gs.length + k * stepCap ∧
        res.2.length = b_KE ∧
        (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
        bitsToNat (res.2.map env') =
          (List.range k).foldl (fun a g =>
            if g ^ 2 * A_e * bitsToNat (S_B.map env) ≤ D12 * bitsToNat (vSq_e.map env)
            then g else a) 0
  | 0, _ =>
    ⟨env, wireExt_refl hm, by simp [ratGridEdgeRec], hlen_acc, hacc,
      by simpa [ratGridEdgeRec] using hacc_val⟩
  | k + 1, hk => by
    dsimp only [ratGridEdgeRec]
    have hke : k < KE := by omega
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ :=
      ratGridEdgeRec_spec KE D12 A_e b_KE W_SB W_v S_B vSq_e hSB_len hvSq_len hbKE
        hm h0 acc hlen_acc hSB hvSq hacc hacc_val k (by omega)
    set rPrev := ratGridEdgeRec n₀ KE D12 A_e b_KE W_SB W_v S_B vSq_e k gs acc
    set b_A := Nat.clog 2 (KE ^ 2 * A_e + 1) + 1
    set b_DD := Nat.clog 2 (D12 + 1) + 1
    set W_cmp := max (b_A + W_SB) (b_DD + 2 * W_v) + 1
    have hn1 : nextW n₀ gs ≤ nextW n₀ rPrev.1 := Nat.add_le_add_left hx1.2.1 n₀
    have h01 : 0 < nextW n₀ rPrev.1 := lt_of_lt_of_le h0 hn1
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ := constNatWires_spec hx1.1 h01 b_A (k ^ 2 * A_e)
    have hlt_A : k ^ 2 * A_e < 2 ^ b_A := by
      have h1 : k ^ 2 * A_e ≤ KE ^ 2 * A_e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hke.le 2)
      exact lt_of_le_of_lt h1 (nat_lt_two_pow_clog_succ _)
    rw [Nat.mod_eq_of_lt hlt_A] at he2
    set cA := constNatWires n₀ rPrev.1 b_A (k ^ 2 * A_e)
    have hx12 := wireExt_trans hx1 hx2
    have hn2 : nextW n₀ gs ≤ nextW n₀ cA.1 := Nat.add_le_add_left hx12.2.1 n₀
    have h02 : 0 < nextW n₀ cA.1 := lt_of_lt_of_le h0 hn2
    obtain ⟨e3, hx3, hl3, hlen3, hw3, he3⟩ := mulBitsWires_spec hx2.1 h02 cA.2 S_B hw2
      (fun w hw => lt_of_lt_of_le (hSB w hw) hn2)
    set mulL := mulBitsWires n₀ cA.1 cA.2 S_B
    have hx13 := wireExt_trans hx12 hx3
    have hn3 : nextW n₀ gs ≤ nextW n₀ mulL.1 := Nat.add_le_add_left hx13.2.1 n₀
    have h03 : 0 < nextW n₀ mulL.1 := lt_of_lt_of_le h0 hn3
    obtain ⟨e4, hx4, hl4, hlen4, hw4, he4⟩ := padBitsWires_spec hx3.1 h03 mulL.2 W_cmp hw3
      (by rw [hlen3, hlen2, hSB_len]; exact le_trans (le_max_left _ _) (Nat.le_succ _))
    set padL := padBitsWires n₀ mulL.1 mulL.2 W_cmp
    have hx14 := wireExt_trans hx13 hx4
    have hn4 : nextW n₀ gs ≤ nextW n₀ padL.1 := Nat.add_le_add_left hx14.2.1 n₀
    have h04 : 0 < nextW n₀ padL.1 := lt_of_lt_of_le h0 hn4
    obtain ⟨e5, hx5, hl5, hlen5, hw5, he5⟩ := constNatWires_spec hx4.1 h04 b_DD D12
    rw [Nat.mod_eq_of_lt (nat_lt_two_pow_clog_succ D12)] at he5
    set cDD := constNatWires n₀ padL.1 b_DD D12
    have hx15 := wireExt_trans hx14 hx5
    have hn5 : nextW n₀ gs ≤ nextW n₀ cDD.1 := Nat.add_le_add_left hx15.2.1 n₀
    have h05 : 0 < nextW n₀ cDD.1 := lt_of_lt_of_le h0 hn5
    obtain ⟨e6, hx6, hl6, hlen6, hw6, he6⟩ := mulBitsWires_spec hx5.1 h05 cDD.2 vSq_e hw5
      (fun w hw => lt_of_lt_of_le (hvSq w hw) hn5)
    set mulR := mulBitsWires n₀ cDD.1 cDD.2 vSq_e
    have hx16 := wireExt_trans hx15 hx6
    have hn6 : nextW n₀ gs ≤ nextW n₀ mulR.1 := Nat.add_le_add_left hx16.2.1 n₀
    have h06 : 0 < nextW n₀ mulR.1 := lt_of_lt_of_le h0 hn6
    obtain ⟨e7, hx7, hl7, hlen7, hw7, he7⟩ := padBitsWires_spec hx6.1 h06 mulR.2 W_cmp hw6
      (by rw [hlen6, hlen5, hvSq_len]; exact le_trans (le_max_right _ _) (Nat.le_succ _))
    set padR := padBitsWires n₀ mulR.1 mulR.2 W_cmp
    have hx47 := wireExt_trans (wireExt_trans hx5 hx6) hx7
    have hpadL_lt : ∀ w ∈ padL.2, w < nextW n₀ padR.1 :=
      fun w hw => lt_of_lt_of_le (hw4 w hw) (Nat.add_le_add_left hx47.2.1 n₀)
    have hx17 := wireExt_trans hx16 hx7
    have hn7 : nextW n₀ gs ≤ nextW n₀ padR.1 := Nat.add_le_add_left hx17.2.1 n₀
    have h07 : 0 < nextW n₀ padR.1 := lt_of_lt_of_le h0 hn7
    obtain ⟨e8, hx8, hl8, hw8, he8⟩ := leBitsWires_spec hx7.1 h07 padL.2 padR.2
      (by rw [hlen4, hlen7]) hpadL_lt hw7
    set cmp := leBitsWires n₀ padR.1 padL.2 padR.2
    have hx18 := wireExt_trans hx17 hx8
    have hn8 : nextW n₀ gs ≤ nextW n₀ cmp.1 := Nat.add_le_add_left hx18.2.1 n₀
    have h08 : 0 < nextW n₀ cmp.1 := lt_of_lt_of_le h0 hn8
    obtain ⟨e9, hx9, hl9, hlen9, hw9, he9⟩ := constNatWires_spec hx8.1 h08 b_KE k
    have hk_lt_b : k < 2 ^ b_KE := lt_of_lt_of_le hke hbKE
    rw [Nat.mod_eq_of_lt hk_lt_b] at he9
    set cG := constNatWires n₀ cmp.1 b_KE k
    have hx19 := wireExt_trans hx18 hx9
    have hx29 := wireExt_trans hx2 (wireExt_trans hx3 (wireExt_trans hx4
      (wireExt_trans hx5 (wireExt_trans hx6 (wireExt_trans hx7 (wireExt_trans hx8 hx9))))))
    have hrPrev_lt : ∀ w ∈ rPrev.2, w < nextW n₀ cG.1 :=
      fun w hw => lt_of_lt_of_le (hw1 w hw) (Nat.add_le_add_left hx29.2.1 n₀)
    obtain ⟨e10, hx10, hl10, hlen10, hw10, he10⟩ :=
      muxVecWires_spec hx9.1 cmp.2 (lt_of_lt_of_le hw8 (Nat.add_le_add_left hx9.2.1 n₀))
        cG.2 rPrev.2 (by rw [hlen9, hlen1]) hw9 hrPrev_lt
    refine ⟨e10, wireExt_trans hx19 hx10, ?_, by rw [hlen10, hlen9], hw10, ?_⟩
    · have hl4' : padL.1.length ≤ mulL.1.length + W_cmp := by omega
      have hl7' : padR.1.length ≤ mulR.1.length + W_cmp := by omega
      rw [hlen2, hSB_len] at hl3
      rw [hlen5, hvSq_len] at hl6
      have hmul_k : (k + 1) * (b_A + (8 * b_A * (b_A + W_SB + 1) + W_SB) + W_cmp +
          b_DD + (8 * b_DD * (b_DD + 2 * W_v + 1) + 2 * W_v) + W_cmp +
          (5 * W_cmp + 1) + b_KE + 4 * b_KE) =
          k * (b_A + (8 * b_A * (b_A + W_SB + 1) + W_SB) + W_cmp +
          b_DD + (8 * b_DD * (b_DD + 2 * W_v + 1) + 2 * W_v) + W_cmp +
          (5 * W_cmp + 1) + b_KE + 4 * b_KE) +
          (b_A + (8 * b_A * (b_A + W_SB + 1) + W_SB) + W_cmp +
          b_DD + (8 * b_DD * (b_DD + 2 * W_v + 1) + 2 * W_v) + W_cmp +
          (5 * W_cmp + 1) + b_KE + 4 * b_KE) := by ring
      rw [hmul_k]
      rw [hlen4] at hl8
      rw [hlen9] at hl10
      linarith [hl1, hl2, hl3, hl4', hl5, hl6, hl7', hl8, hl9, hl10]
    · have hcmp_val : e9 cmp.2 =
          decide (k ^ 2 * A_e * bitsToNat (S_B.map env) ≤ D12 * bitsToNat (vSq_e.map env)) := by
        rw [hx9.2.2 _ hw8, he8, wireExt_map_eval hx47 hw4, he4, he3, he2,
          wireExt_map_eval (wireExt_trans hx1 hx2) hSB, he7, he6, he5,
          wireExt_map_eval hx15 hvSq]
      have hres_m : (muxVecWires n₀ cG.1 cmp.2 cG.2 rPrev.2).2.map e10 =
          if e9 cmp.2 then cG.2.map e9 else rPrev.2.map e9 := he10
      rw [hres_m, hcmp_val, List.range_succ, List.foldl_concat]
      by_cases hle : k ^ 2 * A_e * bitsToNat (S_B.map env) ≤ D12 * bitsToNat (vSq_e.map env)
      · simp only [hle, decide_true, ↓reduceIte]
        exact he9
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [wireExt_map_eval hx29 hw1, he1]

/-- Compute `S_B = ∑ e, B_numE e * (v e)^2` and `(v e)^2` for all `e : N.E`. -/
private def ratGridSumSquares {E : Type*} (B_numE : E → ℕ) (W_SB W_v : ℕ) :
    List E → ℕ → List TermGate → (E → List ℕ) → List TermGate × List ℕ × List (E × List ℕ)
  | [], n₀, gs, _ =>
    let rZ := constNatWires n₀ gs W_SB 0
    (rZ.1, rZ.2, [])
  | e :: es, n₀, gs, vWires =>
    let sub := ratGridSumSquares B_numE W_SB W_v es n₀ gs vWires
    let b_B := Nat.clog 2 (B_numE e + 1) + 1
    let rSq := mulBitsWires n₀ sub.1 (vWires e) (vWires e)
    let rB := constNatWires n₀ rSq.1 b_B (B_numE e)
    let rTerm := mulBitsWires n₀ rB.1 rB.2 rSq.2
    let rPad := padBitsWires n₀ rTerm.1 rTerm.2 W_SB
    let rAdd := addBitsWires n₀ rPad.1 sub.2.1 rPad.2
    (rAdd.1, rAdd.2, (e, rSq.2) :: sub.2.2)

private lemma ratGridSumSquares_wf_out {E : Type*} (B_numE : E → ℕ) (W_SB W_v : ℕ) :
    ∀ (es : List E) (n₀ : ℕ) (gs : List TermGate) (vWires : E → List ℕ),
      GatesWF n₀ gs → 0 < nextW n₀ gs →
      (∀ e w, w ∈ vWires e → w < nextW n₀ gs) →
      let res := ratGridSumSquares B_numE W_SB W_v es n₀ gs vWires
      GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧
        (∀ w ∈ res.2.1, w < nextW n₀ res.1) ∧
        ∀ p ∈ res.2.2, ∀ w ∈ p.2, w < nextW n₀ res.1
  | [], n₀, gs, _, hwf, h0, _ => by
    dsimp only [ratGridSumSquares]
    have hcz := constNatWires_wf_out n₀ W_SB 0 gs hwf h0
    exact ⟨hcz.1, hcz.2.1, hcz.2.2, fun _ h => by cases h⟩
  | e :: es, n₀, gs, vWires, hwf, h0, hv => by
    dsimp only [ratGridSumSquares]
    have hsub := ratGridSumSquares_wf_out B_numE W_SB W_v es n₀ gs vWires hwf h0 hv
    set sub := ratGridSumSquares B_numE W_SB W_v es n₀ gs vWires
    set b_B := Nat.clog 2 (B_numE e + 1) + 1
    have hn0 : nextW n₀ gs ≤ nextW n₀ sub.1 := Nat.add_le_add_left hsub.2.1 n₀
    have h01 : 0 < nextW n₀ sub.1 := lt_of_lt_of_le h0 hn0
    have hsq := mulBitsWires_wf_out n₀ (vWires e) (vWires e) sub.1 hsub.1 h01
      (fun w hw => lt_of_lt_of_le (hv e w hw) hn0)
      (fun w hw => lt_of_lt_of_le (hv e w hw) hn0)
    set rSq := mulBitsWires n₀ sub.1 (vWires e) (vWires e)
    have hn1 : nextW n₀ sub.1 ≤ nextW n₀ rSq.1 := Nat.add_le_add_left hsq.2.1 n₀
    have h02 : 0 < nextW n₀ rSq.1 := lt_of_lt_of_le h01 hn1
    have hB := constNatWires_wf_out n₀ b_B (B_numE e) rSq.1 hsq.1 h02
    set rB := constNatWires n₀ rSq.1 b_B (B_numE e)
    have hn2 : nextW n₀ rSq.1 ≤ nextW n₀ rB.1 := Nat.add_le_add_left hB.2.1 n₀
    have h03 : 0 < nextW n₀ rB.1 := lt_of_lt_of_le h02 hn2
    have hterm := mulBitsWires_wf_out n₀ rB.2 rSq.2 rB.1 hB.1 h03 hB.2.2
      (fun w hw => lt_of_lt_of_le (hsq.2.2 w hw) hn2)
    set rTerm := mulBitsWires n₀ rB.1 rB.2 rSq.2
    have hn3 : nextW n₀ rB.1 ≤ nextW n₀ rTerm.1 := Nat.add_le_add_left hterm.2.1 n₀
    have h04 : 0 < nextW n₀ rTerm.1 := lt_of_lt_of_le h03 hn3
    have hpad := padBitsWires_wf_out n₀ rTerm.1 hterm.1 h04 rTerm.2 W_SB hterm.2.2
    set rPad := padBitsWires n₀ rTerm.1 rTerm.2 W_SB
    have hn_all : nextW n₀ sub.1 ≤ nextW n₀ rPad.1 := Nat.add_le_add_left
      (le_trans hsq.2.1 (le_trans hB.2.1 (le_trans hterm.2.1 hpad.2.1))) n₀
    have h05 : 0 < nextW n₀ rPad.1 := lt_of_lt_of_le h01 hn_all
    have hadd := addBitsWires_wf_out n₀ rPad.1 hpad.1 h05 sub.2.1 rPad.2
      (fun w hw => lt_of_lt_of_le (hsub.2.2.1 w hw) hn_all) hpad.2.2
    refine ⟨hadd.1, le_trans hsub.2.1 (le_trans hsq.2.1 (le_trans hB.2.1
      (le_trans hterm.2.1 (le_trans hpad.2.1 hadd.2.1)))), hadd.2.2, ?_⟩
    intro p hp w hw
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hn_sq : nextW n₀ rSq.1 ≤ nextW n₀ (addBitsWires n₀ rPad.1 sub.2.1 rPad.2).1 :=
        Nat.add_le_add_left (le_trans hB.2.1 (le_trans hterm.2.1
          (le_trans hpad.2.1 hadd.2.1))) n₀
      exact lt_of_lt_of_le (hsq.2.2 w hw) hn_sq
    · exact lt_of_lt_of_le (hsub.2.2.2 p hp' w hw)
        (le_trans hn_all (Nat.add_le_add_left hadd.2.1 n₀))

private lemma ratGridSumSquares_spec {E : Type*}
    (B_numE : E → ℕ) (W_SB W_v : ℕ) :
    ∀ (es : List E) (_hnod : es.Nodup) (n₀ : ℕ) (gs : List TermGate)
      (init : List Bool) (env : ℕ → Bool)
      (_hm : EnvMatches n₀ gs init env) (_h0 : 0 < nextW n₀ gs)
      (vWires : E → List ℕ)
      (_hv_len : ∀ e, (vWires e).length = W_v)
      (_hv_lt : ∀ e w, w ∈ vWires e → w < nextW n₀ gs)
      (_hW : ∀ e, Nat.clog 2 (B_numE e + 1) + 1 + 2 * W_v ≤ W_SB)
      (_hno : (es.map fun e => B_numE e * bitsToNat ((vWires e).map env) ^ 2).sum < 2 ^ W_SB),
      let res := ratGridSumSquares B_numE W_SB W_v es n₀ gs vWires
      let bMax := es.foldl (fun m e => max m (Nat.clog 2 (B_numE e + 1) + 1)) 0
      let stepCap := (8 * W_v * (2 * W_v + 1) + W_v) + bMax +
        (8 * bMax * (bMax + 2 * W_v + 1) + 2 * W_v) + W_SB + (5 * W_SB + 1)
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length ≤ gs.length + W_SB + es.length * stepCap ∧
        res.2.1.length = W_SB ∧
        (∀ w ∈ res.2.1, w < nextW n₀ res.1) ∧
        bitsToNat (res.2.1.map env') =
          (es.map fun e => B_numE e * bitsToNat ((vWires e).map env) ^ 2).sum ∧
        (∀ p ∈ res.2.2, p.2.length = 2 * W_v ∧
          (∀ w ∈ p.2, w < nextW n₀ res.1) ∧
          bitsToNat (p.2.map env') = bitsToNat ((vWires p.1).map env) ^ 2) ∧
        ∀ e ∈ es, ∃ vsq : List ℕ, (e, vsq) ∈ res.2.2
  | [], _, n₀, gs, init, env, hm, h0, _, _, _, _, _ => by
    dsimp only [ratGridSumSquares]
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ := constNatWires_spec hm h0 W_SB 0
    refine ⟨e1, hx1, by simp [hl1], hlen1, hw1, by simp [he1],
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | e :: es, hnod, n₀, gs, init, env, hm, h0, vWires, hv_len, hv_lt, hW, hno => by
    dsimp only [ratGridSumSquares]
    have hnod' := (List.nodup_cons.mp hnod).2
    have hsum_sub : (es.map fun e' => B_numE e' * bitsToNat ((vWires e').map env) ^ 2).sum <
        2 ^ W_SB := by
      simp only [List.map_cons, List.sum_cons] at hno; omega
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1, hp1, hmem1⟩ :=
      ratGridSumSquares_spec B_numE W_SB W_v es hnod' n₀ gs init env hm h0 vWires
        hv_len hv_lt hW hsum_sub
    set sub := ratGridSumSquares B_numE W_SB W_v es n₀ gs vWires
    set b_B := Nat.clog 2 (B_numE e + 1) + 1
    have hn1 : nextW n₀ gs ≤ nextW n₀ sub.1 := Nat.add_le_add_left hx1.2.1 n₀
    have h01 : 0 < nextW n₀ sub.1 := lt_of_lt_of_le h0 hn1
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ := mulBitsWires_spec hx1.1 h01 (vWires e) (vWires e)
      (fun w hw => lt_of_lt_of_le (hv_lt e w hw) hn1)
      (fun w hw => lt_of_lt_of_le (hv_lt e w hw) hn1)
    set rSq := mulBitsWires n₀ sub.1 (vWires e) (vWires e)
    have hx12 := wireExt_trans hx1 hx2
    have hn2 : nextW n₀ gs ≤ nextW n₀ rSq.1 := Nat.add_le_add_left hx12.2.1 n₀
    have h02 : 0 < nextW n₀ rSq.1 := lt_of_lt_of_le h0 hn2
    obtain ⟨e3, hx3, hl3, hlen3, hw3, he3⟩ := constNatWires_spec hx2.1 h02 b_B (B_numE e)
    rw [Nat.mod_eq_of_lt (nat_lt_two_pow_clog_succ (B_numE e))] at he3
    set rB := constNatWires n₀ rSq.1 b_B (B_numE e)
    have hx13 := wireExt_trans hx12 hx3
    have hn3 : nextW n₀ gs ≤ nextW n₀ rB.1 := Nat.add_le_add_left hx13.2.1 n₀
    have h03 : 0 < nextW n₀ rB.1 := lt_of_lt_of_le h0 hn3
    obtain ⟨e4, hx4, hl4, hlen4, hw4, he4⟩ := mulBitsWires_spec hx3.1 h03 rB.2 rSq.2 hw3
      (fun w hw => lt_of_lt_of_le (hw2 w hw) (Nat.add_le_add_left hx3.2.1 n₀))
    set rTerm := mulBitsWires n₀ rB.1 rB.2 rSq.2
    have hx14 := wireExt_trans hx13 hx4
    have hn4 : nextW n₀ gs ≤ nextW n₀ rTerm.1 := Nat.add_le_add_left hx14.2.1 n₀
    have h04 : 0 < nextW n₀ rTerm.1 := lt_of_lt_of_le h0 hn4
    obtain ⟨e5, hx5, hl5, hlen5, hw5, he5⟩ := padBitsWires_spec hx4.1 h04 rTerm.2 W_SB hw4
      (by rw [hlen4, hlen3, hlen2, hv_len e]; simpa [two_mul] using hW e)
    set rPad := padBitsWires n₀ rTerm.1 rTerm.2 W_SB
    have hx25 := wireExt_trans hx2 (wireExt_trans hx3 (wireExt_trans hx4 hx5))
    have hsub_lt : ∀ w ∈ sub.2.1, w < nextW n₀ rPad.1 :=
      fun w hw => lt_of_lt_of_le (hw1 w hw) (Nat.add_le_add_left hx25.2.1 n₀)
    have hx15 := wireExt_trans hx14 hx5
    have hn5 : nextW n₀ gs ≤ nextW n₀ rPad.1 := Nat.add_le_add_left hx15.2.1 n₀
    have h05 : 0 < nextW n₀ rPad.1 := lt_of_lt_of_le h0 hn5
    have hterm_val : bitsToNat (rPad.2.map e5) =
        B_numE e * bitsToNat ((vWires e).map env) ^ 2 := by
      have hev := wireExt_map_eval hx1 (hv_lt e)
      rw [he5, he4, he3, wireExt_map_eval hx3 hw2, he2, hev, sq]
    have hsub_val : bitsToNat (sub.2.1.map e5) =
        (es.map fun e' => B_numE e' * bitsToNat ((vWires e').map env) ^ 2).sum := by
      rw [wireExt_map_eval hx25 hw1, he1]
    have hno_add : bitsToNat (sub.2.1.map e5) + bitsToNat (rPad.2.map e5) <
        2 ^ sub.2.1.length := by
      rw [hlen1, hsub_val, hterm_val]
      simp only [List.map_cons, List.sum_cons] at hno; omega
    obtain ⟨e6, hx6, hl6, hlen6, hw6, he6⟩ :=
      addBitsWires_spec hx5.1 h05 sub.2.1 rPad.2 (by rw [hlen1, hlen5]) hsub_lt hw5 hno_add
    refine ⟨e6, wireExt_trans hx15 hx6, ?_, by rw [hlen6, hlen1], hw6, ?_, ?_, ?_⟩
    · have hb_le : ∀ (ls : List E) (m₀ : ℕ),
          m₀ ≤ ls.foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) m₀ := by
        intro ls
        induction ls with
        | nil => intro m₀; exact le_refl _
        | cons x xs ih =>
          intro m₀
          exact le_trans (le_max_left _ _) (ih _)
      have hfold_mono : ∀ (ls : List E) (a b : ℕ), a ≤ b →
          ls.foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) a ≤
          ls.foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) b := by
        intro ls
        induction ls with
        | nil => intro a b h; exact h
        | cons x xs ih => intro a b h; exact ih _ _ (max_le_max_right _ h)
      have hb_e : b_B ≤ (e :: es).foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) 0 :=
        by simpa [b_B] using hb_le es (max 0 b_B)
      have hb_es : es.foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) 0 ≤
          (e :: es).foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) 0 :=
        hfold_mono es 0 _ (Nat.zero_le _)
      have hmono_b : ∀ a b : ℕ, a ≤ b →
          (8 * W_v * (2 * W_v + 1) + W_v) + a + (8 * a * (a + 2 * W_v + 1) + 2 * W_v) +
            W_SB + (5 * W_SB + 1) ≤
          (8 * W_v * (2 * W_v + 1) + W_v) + b + (8 * b * (b + 2 * W_v + 1) + 2 * W_v) +
            W_SB + (5 * W_SB + 1) := by
        intro a b hab
        have hsq : a * (a + 2 * W_v + 1) ≤ b * (b + 2 * W_v + 1) :=
          Nat.mul_le_mul hab (by omega)
        have hmul8 : 8 * a * (a + 2 * W_v + 1) ≤ 8 * b * (b + 2 * W_v + 1) := by
          have : 8 * a ≤ 8 * b := by omega
          exact Nat.mul_le_mul this (by omega)
        omega
      have hle_step1 := hmono_b _ _ hb_es
      have hle_step2 := hmono_b _ _ hb_e
      have hl2' : rSq.1.length ≤ sub.1.length + 8 * W_v * (2 * W_v + 1) + W_v := by
        have hlen_e : (vWires e).length = W_v := hv_len e
        calc rSq.1.length
            ≤ sub.1.length + 8 * (vWires e).length * ((vWires e).length + (vWires e).length + 1) +
                (vWires e).length := hl2
          _ = sub.1.length + 8 * W_v * (2 * W_v + 1) + W_v := by rw [hlen_e]; ring
      have hl4' : rTerm.1.length ≤ rB.1.length +
          (8 * b_B * (b_B + 2 * W_v + 1) + 2 * W_v) := by
        rw [hlen3, hlen2, hv_len e] at hl4
        calc rTerm.1.length
            ≤ rB.1.length + 8 * b_B * (b_B + (W_v + W_v) + 1) + (W_v + W_v) := hl4
          _ = rB.1.length + (8 * b_B * (b_B + 2 * W_v + 1) + 2 * W_v) := by ring
      have hl5' : rPad.1.length ≤ rTerm.1.length + W_SB := by omega
      have hl6' : (addBitsWires n₀ rPad.1 sub.2.1 rPad.2).1.length ≤
          rPad.1.length + (5 * W_SB + 1) := by
        rw [hlen1] at hl6
        omega
      have hmul_le := Nat.mul_le_mul_left es.length hle_step1
      have hsub_le : sub.1.length ≤ gs.length + W_SB + es.length * ((8 * W_v * (2 * W_v + 1) +
            W_v) + (e :: es).foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) 0 +
            (8 * (e :: es).foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) 0 *
              ((e :: es).foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) 0 +
                2 * W_v + 1) + 2 * W_v) + W_SB + (5 * W_SB + 1)) :=
        le_trans hl1 (Nat.add_le_add_left hmul_le _)
      set stepMax := (8 * W_v * (2 * W_v + 1) + W_v) +
          (e :: es).foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) 0 +
          (8 * (e :: es).foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) 0 *
            ((e :: es).foldl (fun m x => max m (Nat.clog 2 (B_numE x + 1) + 1)) 0 +
              2 * W_v + 1) + 2 * W_v) + W_SB + (5 * W_SB + 1)
      have hstep_b : (8 * W_v * (2 * W_v + 1) + W_v) + b_B +
          (8 * b_B * (b_B + 2 * W_v + 1) + 2 * W_v) + W_SB + (5 * W_SB + 1) ≤ stepMax :=
        hle_step2
      calc (addBitsWires n₀ rPad.1 sub.2.1 rPad.2).1.length
          ≤ rPad.1.length + (5 * W_SB + 1) := hl6'
        _ ≤ rTerm.1.length + W_SB + (5 * W_SB + 1) := Nat.add_le_add_right hl5' _
        _ ≤ rB.1.length + (8 * b_B * (b_B + 2 * W_v + 1) + 2 * W_v) + W_SB +
              (5 * W_SB + 1) := Nat.add_le_add_right (Nat.add_le_add_right hl4' _) _
        _ ≤ rSq.1.length + b_B + (8 * b_B * (b_B + 2 * W_v + 1) + 2 * W_v) + W_SB +
              (5 * W_SB + 1) := by omega
        _ ≤ sub.1.length + (8 * W_v * (2 * W_v + 1) + W_v) + b_B +
              (8 * b_B * (b_B + 2 * W_v + 1) + 2 * W_v) + W_SB + (5 * W_SB + 1) := by omega
        _ ≤ sub.1.length + stepMax := by omega
        _ ≤ gs.length + W_SB + es.length * stepMax + stepMax := Nat.add_le_add_right hsub_le _
        _ = gs.length + W_SB + (e :: es).length * stepMax := by
              simp only [List.length_cons, Nat.succ_mul]; ring
    · rw [he6, hsub_val, hterm_val]
      simp only [List.map_cons, List.sum_cons, add_comm]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · have hx36 := wireExt_trans hx3 (wireExt_trans hx4 (wireExt_trans hx5 hx6))
        refine ⟨by rw [hlen2, hv_len e, two_mul], ?_, ?_⟩
        · exact fun w hw => lt_of_lt_of_le (hw2 w hw) (Nat.add_le_add_left hx36.2.1 n₀)
        · rw [wireExt_map_eval hx36 hw2, he2, wireExt_map_eval hx1 (hv_lt e), sq]
      · have hx26 := wireExt_trans hx2 (wireExt_trans hx3 (wireExt_trans hx4
          (wireExt_trans hx5 hx6)))
        obtain ⟨hpl, hpw, hpv⟩ := hp1 p hp'
        refine ⟨hpl, fun w hw => lt_of_lt_of_le (hpw w hw) (Nat.add_le_add_left hx26.2.1 n₀), ?_⟩
        rwa [wireExt_map_eval hx26 hpw]
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he''
      · exact ⟨rSq.2, List.mem_cons_self⟩
      · obtain ⟨vsq, hvsq⟩ := hmem1 e' he''
        exact ⟨vsq, List.mem_cons_of_mem _ hvsq⟩

/-- Lookup `vSq_e` from the association list returned by `ratGridSumSquares`. -/
private def lookupVec {E : Type*} [DecidableEq E] (e : E) : List (E × List ℕ) → List ℕ
  | [] => []
  | (e', xs) :: rest => if e = e' then xs else lookupVec e rest

private lemma lookupVec_mem {E : Type*} [DecidableEq E] (e : E) :
    ∀ {xs : List (E × List ℕ)} {v : List ℕ},
      (e, v) ∈ xs → ∃ v', (e, v') ∈ xs ∧ lookupVec e xs = v'
  | [], _, h => by cases h
  | (e', vs) :: rest, v, h => by
    dsimp only [lookupVec]
    by_cases he : e = e'
    · subst he; rw [if_pos rfl]; exact ⟨vs, List.mem_cons_self, rfl⟩
    · rw [if_neg he]
      have hm : (e, v) ∈ rest := (List.mem_cons.mp h).resolve_left (fun hc =>
        he (congrArg Prod.fst hc))
      obtain ⟨v', hv', hlu⟩ := lookupVec_mem e hm
      exact ⟨v', List.mem_cons_of_mem _ hv', hlu⟩

/-- Run `ratGridEdgeRec` across all `e ∈ es` and mux with `isZero`. -/
private def ratGridEdgesMap {E : Type*} [DecidableEq E]
    (KE D12 b_KE W_SB W_v : ℕ) (A_numE : E → ℕ) (S_B : List ℕ)
    (vSqs : List (E × List ℕ)) (isZero : ℕ) :
    List E → List TermGate → ℕ → List TermGate × List (E × List ℕ)
  | [], gs, _ => (gs, [])
  | e :: es, gs, n₀ =>
    let sub := ratGridEdgesMap KE D12 b_KE W_SB W_v A_numE S_B vSqs isZero es gs n₀
    let rAcc := constNatWires n₀ sub.1 b_KE 0
    let rRec := ratGridEdgeRec n₀ KE D12 (A_numE e) b_KE W_SB W_v S_B
      (lookupVec e vSqs) KE rAcc.1 rAcc.2
    let rZero := constNatWires n₀ rRec.1 b_KE 0
    let rMux := muxVecWires n₀ rZero.1 isZero rZero.2 rRec.2
    (rMux.1, (e, rMux.2) :: sub.2)

private lemma ratGridEdgesMap_wf_out {E : Type*} [DecidableEq E]
    (KE D12 b_KE W_SB W_v : ℕ) (A_numE : E → ℕ) (S_B : List ℕ)
    (vSqs : List (E × List ℕ)) (isZero : ℕ) :
    ∀ (es : List E) (gs : List TermGate) (n₀ : ℕ),
      GatesWF n₀ gs → 0 < nextW n₀ gs → isZero < nextW n₀ gs →
      (∀ w ∈ S_B, w < nextW n₀ gs) →
      (∀ p ∈ vSqs, ∀ w ∈ p.2, w < nextW n₀ gs) →
      let res := ratGridEdgesMap KE D12 b_KE W_SB W_v A_numE S_B vSqs isZero es gs n₀
      GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧
        ∀ p ∈ res.2, ∀ w ∈ p.2, w < nextW n₀ res.1
  | [], gs, _, hwf, _, _, _, _ => ⟨hwf, le_refl _, fun _ h => by cases h⟩
  | e :: es, gs, n₀, hwf, h0, hiz, hSB, hvSqs => by
    dsimp only [ratGridEdgesMap]
    have hsub := ratGridEdgesMap_wf_out KE D12 b_KE W_SB W_v A_numE S_B vSqs isZero es gs n₀
      hwf h0 hiz hSB hvSqs
    set sub := ratGridEdgesMap KE D12 b_KE W_SB W_v A_numE S_B vSqs isZero es gs n₀
    have hn1 : nextW n₀ gs ≤ nextW n₀ sub.1 := Nat.add_le_add_left hsub.2.1 n₀
    have h01 : 0 < nextW n₀ sub.1 := lt_of_lt_of_le h0 hn1
    have hacc := constNatWires_wf_out n₀ b_KE 0 sub.1 hsub.1 h01
    set rAcc := constNatWires n₀ sub.1 b_KE 0
    have hn2 : nextW n₀ gs ≤ nextW n₀ rAcc.1 :=
      le_trans hn1 (Nat.add_le_add_left hacc.2.1 n₀)
    have h02 : 0 < nextW n₀ rAcc.1 := lt_of_lt_of_le h0 hn2
    have hlu : ∀ w ∈ lookupVec e vSqs, w < nextW n₀ rAcc.1 := by
      have hlu0 : ∀ (l : List (E × List ℕ)) (w : ℕ), w ∈ lookupVec e l →
          (∀ p ∈ l, ∀ u ∈ p.2, u < nextW n₀ gs) → w < nextW n₀ gs := by
        intro l w hw hl
        induction l with
        | nil => simp [lookupVec] at hw
        | cons x xs ih =>
          rcases x with ⟨e', vs⟩
          dsimp only [lookupVec] at hw
          split_ifs at hw
          · exact hl (e', vs) List.mem_cons_self w hw
          · exact ih hw fun p hp => hl p (List.mem_cons_of_mem _ hp)
      exact fun w hw => lt_of_lt_of_le (hlu0 vSqs w hw hvSqs) hn2
    have hrec := ratGridEdgeRec_wf_out n₀ KE D12 (A_numE e) b_KE W_SB W_v S_B
      (lookupVec e vSqs) KE rAcc.1 rAcc.2 hacc.1 h02
      (fun w hw => lt_of_lt_of_le (hSB w hw) hn2) hlu hacc.2.2
    set rRec := ratGridEdgeRec n₀ KE D12 (A_numE e) b_KE W_SB W_v S_B
      (lookupVec e vSqs) KE rAcc.1 rAcc.2
    have hn3 : nextW n₀ gs ≤ nextW n₀ rRec.1 :=
      le_trans hn2 (Nat.add_le_add_left hrec.2.1 n₀)
    have h03 : 0 < nextW n₀ rRec.1 := lt_of_lt_of_le h0 hn3
    have hz := constNatWires_wf_out n₀ b_KE 0 rRec.1 hrec.1 h03
    set rZero := constNatWires n₀ rRec.1 b_KE 0
    have hn4 : nextW n₀ rRec.1 ≤ nextW n₀ rZero.1 := Nat.add_le_add_left hz.2.1 n₀
    have hmux := muxVecWires_wf_out n₀ isZero rZero.2 rRec.2 rZero.1 hz.1
      (lt_of_lt_of_le (lt_of_lt_of_le hiz hn3) hn4) hz.2.2
      (fun w hw => lt_of_lt_of_le (hrec.2.2 w hw) hn4)
    refine ⟨hmux.1, le_trans hsub.2.1 (le_trans hacc.2.1 (le_trans hrec.2.1
      (le_trans hz.2.1 hmux.2.1))), ?_⟩
    intro p hp w hw
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hmux.2.2 w hw
    · have hn_all : nextW n₀ sub.1 ≤ nextW n₀ (muxVecWires n₀ rZero.1 isZero rZero.2 rRec.2).1 :=
        Nat.add_le_add_left (le_trans hacc.2.1 (le_trans hrec.2.1
          (le_trans hz.2.1 hmux.2.1))) n₀
      exact lt_of_lt_of_le (hsub.2.2 p hp' w hw) hn_all

/-- Full `ratGridPickG` circuit for a `RatS1Template` on `vWires : N.E → List ℕ`. -/
private noncomputable def ratGridStepGadget {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H')
    (W_v b_KE : ℕ) (n₀ : ℕ) (gs : List TermGate) (vWires : N.E → List ℕ) :
    List TermGate × (N.E → List ℕ) :=
  let es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  let bMaxB := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.B_numE e + 1) + 1
  let W_SB := Nat.clog 2 (Fintype.card N.E + 1) + 1 + bMaxB + 2 * W_v
  let rSS := ratGridSumSquares T.B_numE W_SB W_v es n₀ gs vWires
  let allV := es.flatMap vWires
  let rAny := orWireList n₀ rSS.1 allV
  let rIsZero := mkNot n₀ rAny.1 rAny.2
  let rMap := ratGridEdgesMap T.KE (T.D1E * T.D2E) b_KE W_SB W_v T.A_numE rSS.2.1
    rSS.2.2 rIsZero.2 es rIsZero.1 n₀
  (rMap.1, fun e => lookupVec e rMap.2)

private lemma ratGridEdgesMap_spec {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H')
    (b_KE W_SB W_v : ℕ) (hbKE : T.KE ≤ 2 ^ b_KE)
    (S_B : List ℕ) (hSB_len : S_B.length = W_SB)
    (vSqs : List (N.E × List ℕ)) (isZero : ℕ)
    {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs) (hiz : isZero < nextW n₀ gs)
    (hSB : ∀ w ∈ S_B, w < nextW n₀ gs) (v : N.E → ℕ)
    (hvSqs : ∀ p ∈ vSqs, p.2.length = 2 * W_v ∧ (∀ w ∈ p.2, w < nextW n₀ gs) ∧
      bitsToNat (p.2.map env) = (v p.1) ^ 2)
    (hS_val : bitsToNat (S_B.map env) = ∑ e' : N.E, T.B_numE e' * (v e') ^ 2)
    (hiz_val : env isZero = decide (v = 0)) :
    ∀ (es : List N.E) (_hnod : es.Nodup)
      (_hmem : ∀ e ∈ es, ∃ vsq : List ℕ, (e, vsq) ∈ vSqs),
      let res := ratGridEdgesMap T.KE (T.D1E * T.D2E) b_KE W_SB W_v T.A_numE S_B vSqs
        isZero es gs n₀
      let bMaxA := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.KE ^ 2 * T.A_numE e + 1) + 1
      let bDD := Nat.clog 2 (T.D1E * T.D2E + 1) + 1
      let W_cmp := max (bMaxA + W_SB) (bDD + 2 * W_v) + 1
      let stepCap := bMaxA + (8 * bMaxA * (bMaxA + W_SB + 1) + W_SB) + W_cmp +
        bDD + (8 * bDD * (bDD + 2 * W_v + 1) + 2 * W_v) + W_cmp +
        (5 * W_cmp + 1) + b_KE + 4 * b_KE
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length ≤ gs.length + es.length * (b_KE + T.KE * stepCap + b_KE + 4 * b_KE) ∧
        (∀ p ∈ res.2, p.2.length = b_KE ∧ ∀ w ∈ p.2, w < nextW n₀ res.1) ∧
        ∀ e ∈ es, (lookupVec e res.2).length = b_KE ∧
          (∀ w ∈ lookupVec e res.2, w < nextW n₀ res.1) ∧
          bitsToNat ((lookupVec e res.2).map env') = (ratTemplatePickGE T v e : ℕ)
  | [], _, _hmem => ⟨env, wireExt_refl hm, by simp [ratGridEdgesMap],
      fun _ h => by simp [ratGridEdgesMap] at h, fun _ h => by cases h⟩
  | e :: es, hnod, hmem => by
    dsimp only [ratGridEdgesMap]
    obtain ⟨e1, hx1, hl1, hp1, hes1⟩ := ratGridEdgesMap_spec T b_KE W_SB W_v hbKE S_B hSB_len
      vSqs isZero hm h0 hiz hSB v hvSqs hS_val hiz_val es (List.nodup_cons.mp hnod).2
      (fun e' he' => hmem e' (List.mem_cons_of_mem e he'))
    set sub := ratGridEdgesMap T.KE (T.D1E * T.D2E) b_KE W_SB W_v T.A_numE S_B vSqs
      isZero es gs n₀
    have hn1 : nextW n₀ gs ≤ nextW n₀ sub.1 := Nat.add_le_add_left hx1.2.1 n₀
    have h01 : 0 < nextW n₀ sub.1 := lt_of_lt_of_le h0 hn1
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ := constNatWires_spec hx1.1 h01 b_KE 0
    set rAcc := constNatWires n₀ sub.1 b_KE 0
    have hx12 := wireExt_trans hx1 hx2
    have hn2 : nextW n₀ gs ≤ nextW n₀ rAcc.1 := Nat.add_le_add_left hx12.2.1 n₀
    have h02 : 0 < nextW n₀ rAcc.1 := lt_of_lt_of_le h0 hn2
    obtain ⟨vsq0, hvsq0⟩ := hmem e List.mem_cons_self
    obtain ⟨vsq, hvsq_mem, hlu_eq⟩ := lookupVec_mem e hvsq0
    have hvsq_spec := hvSqs (e, vsq) hvsq_mem
    have hlu_len : (lookupVec e vSqs).length = 2 * W_v := by rw [hlu_eq]; exact hvsq_spec.1
    have hlu_lt : ∀ w ∈ lookupVec e vSqs, w < nextW n₀ rAcc.1 := by
      rw [hlu_eq]; exact fun w hw => lt_of_lt_of_le (hvsq_spec.2.1 w hw) hn2
    obtain ⟨e3, hx3, hl3, hlen3, hw3, he3⟩ :=
      ratGridEdgeRec_spec T.KE (T.D1E * T.D2E) (T.A_numE e) b_KE W_SB W_v S_B
        (lookupVec e vSqs) hSB_len hlu_len hbKE hx2.1 h02 rAcc.2 hlen2
        (fun w hw => lt_of_lt_of_le (hSB w hw) hn2) hlu_lt hw2 (by simpa using he2)
        T.KE (le_refl _)
    set rRec := ratGridEdgeRec n₀ T.KE (T.D1E * T.D2E) (T.A_numE e) b_KE W_SB W_v S_B
      (lookupVec e vSqs) T.KE rAcc.1 rAcc.2
    have hx13 := wireExt_trans hx12 hx3
    have hn3 : nextW n₀ gs ≤ nextW n₀ rRec.1 := Nat.add_le_add_left hx13.2.1 n₀
    have h03 : 0 < nextW n₀ rRec.1 := lt_of_lt_of_le h0 hn3
    obtain ⟨e4, hx4, hl4, hlen4, hw4, he4⟩ := constNatWires_spec hx3.1 h03 b_KE 0
    set rZero := constNatWires n₀ rRec.1 b_KE 0
    have hx14 := wireExt_trans hx13 hx4
    obtain ⟨e5, hx5, hl5, hlen5, hw5, he5⟩ := muxVecWires_spec hx4.1 isZero
      (lt_of_lt_of_le hiz (Nat.add_le_add_left hx14.2.1 n₀)) rZero.2 rRec.2
      (by rw [hlen4, hlen3]) hw4
      (fun w hw => lt_of_lt_of_le (hw3 w hw) (Nat.add_le_add_left hx4.2.1 n₀))
    refine ⟨e5, wireExt_trans hx14 hx5, ?_, ?_, ?_⟩
    · have hb_le : Nat.clog 2 (T.KE ^ 2 * T.A_numE e + 1) + 1 ≤
          Finset.univ.sup fun e' : N.E => Nat.clog 2 (T.KE ^ 2 * T.A_numE e' + 1) + 1 :=
        Finset.le_sup (f := fun e' : N.E => Nat.clog 2 (T.KE ^ 2 * T.A_numE e' + 1) + 1)
          (Finset.mem_univ e)
      set bA_e := Nat.clog 2 (T.KE ^ 2 * T.A_numE e + 1) + 1
      set bMaxA := Finset.univ.sup fun e' : N.E => Nat.clog 2 (T.KE ^ 2 * T.A_numE e' + 1) + 1
      set bDD := Nat.clog 2 (T.D1E * T.D2E + 1) + 1
      set W_c_e := max (bA_e + W_SB) (bDD + 2 * W_v) + 1
      set W_c := max (bMaxA + W_SB) (bDD + 2 * W_v) + 1
      have hwc : W_c_e ≤ W_c := by omega
      have hm1 : 8 * bA_e * (bA_e + W_SB + 1) ≤ 8 * bMaxA * (bMaxA + W_SB + 1) := by
        have h1 : 8 * bA_e ≤ 8 * bMaxA := by omega
        exact Nat.mul_le_mul h1 (by omega)
      have hstep_le : T.KE * (bA_e + (8 * bA_e * (bA_e + W_SB + 1) + W_SB) + W_c_e +
          bDD + (8 * bDD * (bDD + 2 * W_v + 1) + 2 * W_v) + W_c_e +
          (5 * W_c_e + 1) + b_KE + 4 * b_KE) ≤
          T.KE * (bMaxA + (8 * bMaxA * (bMaxA + W_SB + 1) + W_SB) + W_c +
          bDD + (8 * bDD * (bDD + 2 * W_v + 1) + 2 * W_v) + W_c +
          (5 * W_c + 1) + b_KE + 4 * b_KE) :=
        Nat.mul_le_mul_left _ (by omega)
      set stepCapMax := bMaxA + (8 * bMaxA * (bMaxA + W_SB + 1) + W_SB) + W_c +
          bDD + (8 * bDD * (bDD + 2 * W_v + 1) + 2 * W_v) + W_c +
          (5 * W_c + 1) + b_KE + 4 * b_KE
      have hl3' : rRec.1.length ≤ rAcc.1.length + T.KE * stepCapMax :=
        le_trans hl3 (Nat.add_le_add_left hstep_le _)
      rw [hlen4] at hl5
      calc (muxVecWires n₀ rZero.1 isZero rZero.2 rRec.2).1.length
          ≤ rZero.1.length + 4 * b_KE := hl5.le
        _ ≤ rRec.1.length + b_KE + 4 * b_KE := Nat.add_le_add_right (Nat.le_of_eq hl4) _
        _ ≤ rAcc.1.length + T.KE * stepCapMax + b_KE + 4 * b_KE := by omega
        _ ≤ sub.1.length + (b_KE + T.KE * stepCapMax + b_KE + 4 * b_KE) := by omega
        _ ≤ gs.length + es.length * (b_KE + T.KE * stepCapMax + b_KE + 4 * b_KE) +
              (b_KE + T.KE * stepCapMax + b_KE + 4 * b_KE) := Nat.add_le_add_right hl1 _
        _ = gs.length + (e :: es).length * (b_KE + T.KE * stepCapMax + b_KE + 4 * b_KE) := by
              simp only [List.length_cons, Nat.succ_mul]; ring
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨by rw [hlen5, hlen4], hw5⟩
      · have hx25 := wireExt_trans hx2 (wireExt_trans hx3 (wireExt_trans hx4 hx5))
        obtain ⟨hpl, hpw⟩ := hp1 p hp'
        exact ⟨hpl, fun w hw => lt_of_lt_of_le (hpw w hw) (Nat.add_le_add_left hx25.2.1 n₀)⟩
    · intro e' he'
      by_cases hee' : e' = e
      · subst hee'
        simp only [lookupVec, ↓reduceIte]
        refine ⟨by rw [hlen5, hlen4], hw5, ?_⟩
        rw [he5, hx14.2.2 _ hiz, hiz_val]
        by_cases hv0 : v = 0
        · simp only [hv0, decide_true, ↓reduceIte, ratTemplatePickGE, Fin.val_mk]
          exact he4
        · simp only [decide_eq_false hv0, Bool.false_eq_true, ↓reduceIte]
          have hSB_m : S_B.map e2 = S_B.map env := wireExt_map_eval hx12 hSB
          have hvsq_m : (lookupVec e' vSqs).map e2 = (lookupVec e' vSqs).map env := by
            rw [hlu_eq]
            exact wireExt_map_eval hx12 hvsq_spec.2.1
          rw [wireExt_map_eval hx4 hw3, he3, hSB_m, hvsq_m, hS_val]
          have hvsq_e : bitsToNat ((lookupVec e' vSqs).map env) = (v e') ^ 2 := by
            rw [hlu_eq]
            exact hvsq_spec.2.2
          rw [hvsq_e]
          simp [ratTemplatePickGE, hv0, ratGridPickG]
      · have he_sub : e' ∈ es := (List.mem_cons.mp he').resolve_left hee'
        simp only [lookupVec, if_neg hee']
        obtain ⟨hl_sub, hw_sub, hv_sub⟩ := hes1 e' he_sub
        have hx25 := wireExt_trans hx2 (wireExt_trans hx3 (wireExt_trans hx4 hx5))
        refine ⟨hl_sub, fun w hw =>
          lt_of_lt_of_le (hw_sub w hw) (Nat.add_le_add_left hx25.2.1 n₀), ?_⟩
        rw [wireExt_map_eval hx25 hw_sub, hv_sub]

private lemma ratGridStepGadget_wf_out {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (W_v b_KE n₀ : ℕ) (gs : List TermGate)
    (vWires : N.E → List ℕ)
    (hwf : GatesWF n₀ gs) (h0 : 0 < nextW n₀ gs)
    (hv : ∀ e w, w ∈ vWires e → w < nextW n₀ gs) :
    let res := ratGridStepGadget T W_v b_KE n₀ gs vWires
    GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧
      ∀ e w, w ∈ res.2 e → w < nextW n₀ res.1 := by
  dsimp only [ratGridStepGadget]
  set es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  set bMaxB := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.B_numE e + 1) + 1
  set W_SB := Nat.clog 2 (Fintype.card N.E + 1) + 1 + bMaxB + 2 * W_v
  have hSS := ratGridSumSquares_wf_out T.B_numE W_SB W_v es n₀ gs vWires hwf h0 hv
  set rSS := ratGridSumSquares T.B_numE W_SB W_v es n₀ gs vWires
  have hn1 : nextW n₀ gs ≤ nextW n₀ rSS.1 := Nat.add_le_add_left hSS.2.1 n₀
  have h01 : 0 < nextW n₀ rSS.1 := lt_of_lt_of_le h0 hn1
  have hallV : ∀ w ∈ es.flatMap vWires, w < nextW n₀ rSS.1 := by
    intro w hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨e, _, hwe⟩
    exact lt_of_lt_of_le (hv e w hwe) hn1
  have hAny := orWireList_wf_out n₀ (es.flatMap vWires) rSS.1 hSS.1 h01 hallV
  set rAny := orWireList n₀ rSS.1 (es.flatMap vWires)
  have hn2 : nextW n₀ rSS.1 ≤ nextW n₀ rAny.1 := Nat.add_le_add_left hAny.2.1 n₀
  have hiz := mkNot_wf hAny.1 hAny.2.2
  set rIsZero := mkNot n₀ rAny.1 rAny.2
  have hliz : rAny.1.length ≤ rIsZero.1.length := by simp [rIsZero, mkNot, emitGate]
  have hniz : nextW n₀ rSS.1 ≤ nextW n₀ rIsZero.1 :=
    le_trans hn2 (Nat.add_le_add_left hliz n₀)
  have h0z : 0 < nextW n₀ rIsZero.1 := lt_of_lt_of_le h01 hniz
  have hwiz : rIsZero.2 < nextW n₀ rIsZero.1 := by simp [rIsZero, mkNot, emitGate, nextW]
  have hMap := ratGridEdgesMap_wf_out T.KE (T.D1E * T.D2E) b_KE W_SB W_v T.A_numE rSS.2.1
    rSS.2.2 rIsZero.2 es rIsZero.1 n₀ hiz h0z hwiz
    (fun w hw => lt_of_lt_of_le (hSS.2.2.1 w hw) hniz)
    (fun p hp w hw => lt_of_lt_of_le (hSS.2.2.2 p hp w hw) hniz)
  refine ⟨hMap.1, le_trans hSS.2.1 (le_trans hAny.2.1 (le_trans hliz hMap.2.1)), ?_⟩
  intro e w hw
  have hmem : ∀ (M : ℕ) (l : List (N.E × List ℕ)), (∀ p ∈ l, ∀ u ∈ p.2, u < M) →
      w ∈ lookupVec e l → w < M := by
    intro M l hl hlu
    induction l with
    | nil => simp [lookupVec] at hlu
    | cons x xs ih =>
      rcases x with ⟨e', vs⟩
      dsimp only [lookupVec] at hlu
      split_ifs at hlu
      · exact hl (e', vs) List.mem_cons_self w hlu
      · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hlu
  exact hmem _ _ hMap.2.2 hw

private lemma ratGridStepGadget_spec {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (W_v b_KE : ℕ) (hbKE : T.KE ≤ 2 ^ b_KE)
    {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (vWires : N.E → List ℕ) (v : N.E → ℕ)
    (hv_len : ∀ e, (vWires e).length = W_v)
    (hv_lt : ∀ e w, w ∈ vWires e → w < nextW n₀ gs)
    (hv_val : ∀ e, bitsToNat ((vWires e).map env) = v e) :
    let res := ratGridStepGadget T W_v b_KE n₀ gs vWires
    let es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
    let bMaxB := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.B_numE e + 1) + 1
    let W_SB := Nat.clog 2 (Fintype.card N.E + 1) + 1 + bMaxB + 2 * W_v
    let bMaxA := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.KE ^ 2 * T.A_numE e + 1) + 1
    let bDD := Nat.clog 2 (T.D1E * T.D2E + 1) + 1
    let W_cmp := max (bMaxA + W_SB) (bDD + 2 * W_v) + 1
    let ssCap := (8 * W_v * (2 * W_v + 1) + W_v) + bMaxB +
      (8 * bMaxB * (bMaxB + 2 * W_v + 1) + 2 * W_v) + W_SB + (5 * W_SB + 1)
    let mapCap := bMaxA + (8 * bMaxA * (bMaxA + W_SB + 1) + W_SB) + W_cmp +
      bDD + (8 * bDD * (bDD + 2 * W_v + 1) + 2 * W_v) + W_cmp +
      (5 * W_cmp + 1) + b_KE + 4 * b_KE
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length ≤ gs.length + W_SB + es.length * ssCap + (es.length * W_v + 1) + 1 +
        es.length * (b_KE + T.KE * mapCap + b_KE + 4 * b_KE) ∧
      ∀ e : N.E, (res.2 e).length = b_KE ∧
        (∀ w ∈ res.2 e, w < nextW n₀ res.1) ∧
        bitsToNat ((res.2 e).map env') = (ratTemplatePickGE T v e : ℕ) := by
  dsimp only [ratGridStepGadget]
  set es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  have hes_nodup : es.Nodup :=
    (List.nodup_finRange _).map (Fintype.equivFin N.E).symm.injective
  have hes_mem : ∀ e : N.E, e ∈ es := fun e => by
    simp only [es, List.mem_map, List.mem_finRange, true_and]
    exact ⟨Fintype.equivFin N.E e, Equiv.symm_apply_apply _ _⟩
  have hsum_es : ∀ f : N.E → ℕ, (es.map f).sum = ∑ e : N.E, f e := fun f => by
    have hto : es.toFinset = Finset.univ := by
      ext e; simp [hes_mem e]
    rw [← hto, List.sum_toFinset _ hes_nodup]
  set bMaxB := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.B_numE e + 1) + 1
  set W_SB := Nat.clog 2 (Fintype.card N.E + 1) + 1 + bMaxB + 2 * W_v
  have hW : ∀ e : N.E, Nat.clog 2 (T.B_numE e + 1) + 1 + 2 * W_v ≤ W_SB := fun e => by
    have : Nat.clog 2 (T.B_numE e + 1) + 1 ≤ bMaxB :=
      Finset.le_sup (f := fun e' : N.E => Nat.clog 2 (T.B_numE e' + 1) + 1) (Finset.mem_univ e)
    omega
  have hno : (es.map fun e => T.B_numE e * bitsToNat ((vWires e).map env) ^ 2).sum <
      2 ^ W_SB := by
    have hle_term : ∀ e : N.E, T.B_numE e * bitsToNat ((vWires e).map env) ^ 2 <
        2 ^ (bMaxB + 2 * W_v) := by
      intro e
      have hB : T.B_numE e < 2 ^ bMaxB := lt_of_lt_of_le (nat_lt_two_pow_clog_succ (T.B_numE e))
        (Nat.pow_le_pow_right (by decide)
          (Finset.le_sup (f := fun e' : N.E => Nat.clog 2 (T.B_numE e' + 1) + 1)
            (Finset.mem_univ e)))
      have hv1 : bitsToNat ((vWires e).map env) < 2 ^ W_v := by
        simpa [hv_len e] using bitsToNat_lt ((vWires e).map env)
      have hv2 : bitsToNat ((vWires e).map env) ^ 2 < 2 ^ (2 * W_v) := by
        rw [sq, show 2 ^ (2 * W_v) = 2 ^ W_v * 2 ^ W_v from by rw [two_mul, pow_add]]
        exact Nat.mul_lt_mul_of_lt_of_lt hv1 hv1
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hB hv2
    have hsum_le : (es.map fun e => T.B_numE e * bitsToNat ((vWires e).map env) ^ 2).sum ≤
        Fintype.card N.E * 2 ^ (bMaxB + 2 * W_v) := by
      have h1 : (es.map fun e => T.B_numE e * bitsToNat ((vWires e).map env) ^ 2).sum ≤
          (es.map fun _ => 2 ^ (bMaxB + 2 * W_v)).sum := by
        rw [hsum_es, hsum_es]
        exact Finset.sum_le_sum fun e _ => (hle_term e).le
      have h2 : (es.map fun _ : N.E => 2 ^ (bMaxB + 2 * W_v)).sum =
          Fintype.card N.E * 2 ^ (bMaxB + 2 * W_v) := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul]
        simp [es]
      omega
    have hcard : Fintype.card N.E < 2 ^ (Nat.clog 2 (Fintype.card N.E + 1) + 1) :=
      nat_lt_two_pow_clog_succ _
    have hpow_w : 2 ^ W_SB =
        2 ^ (Nat.clog 2 (Fintype.card N.E + 1) + 1) * 2 ^ (bMaxB + 2 * W_v) := by
      dsimp only [W_SB]; rw [add_assoc, pow_add]
    rw [hpow_w]
    have hpos : 0 < 2 ^ (bMaxB + 2 * W_v) := Nat.two_pow_pos _
    exact lt_of_le_of_lt hsum_le ((Nat.mul_lt_mul_right hpos).mpr hcard)
  obtain ⟨e1, hx1, hl1, hlen1, hw1, he1, hp1, hmem1⟩ :=
    ratGridSumSquares_spec T.B_numE W_SB W_v es hes_nodup n₀ gs init env hm h0
      vWires hv_len hv_lt hW hno
  set rSS := ratGridSumSquares T.B_numE W_SB W_v es n₀ gs vWires
  have hn1 : nextW n₀ gs ≤ nextW n₀ rSS.1 := Nat.add_le_add_left hx1.2.1 n₀
  have h01 : 0 < nextW n₀ rSS.1 := lt_of_lt_of_le h0 hn1
  have hallV_lt : ∀ w ∈ es.flatMap vWires, w < nextW n₀ rSS.1 := by
    intro w hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨e, _, hwe⟩
    exact lt_of_lt_of_le (hv_lt e w hwe) hn1
  obtain ⟨e2, hx2, hl2, hw2, he2⟩ := orWireList_spec hx1.1 h01 (es.flatMap vWires) hallV_lt
  set rAny := orWireList n₀ rSS.1 (es.flatMap vWires)
  have hx12 := wireExt_trans hx1 hx2
  have hn2 : nextW n₀ gs ≤ nextW n₀ rAny.1 := Nat.add_le_add_left hx12.2.1 n₀
  have h02 : 0 < nextW n₀ rAny.1 := lt_of_lt_of_le h0 hn2
  obtain ⟨e3, hx3, hl3, hw3, he3⟩ := mkNot_spec hx2.1 hw2
  set rIsZero := mkNot n₀ rAny.1 rAny.2
  have hx13 := wireExt_trans hx12 hx3
  have hn3 : nextW n₀ gs ≤ nextW n₀ rIsZero.1 := Nat.add_le_add_left hx13.2.1 n₀
  have h03 : 0 < nextW n₀ rIsZero.1 := lt_of_lt_of_le h0 hn3
  have hS_val : bitsToNat (rSS.2.1.map e3) = ∑ e' : N.E, T.B_numE e' * (v e') ^ 2 := by
    have hx23 := wireExt_trans hx2 hx3
    rw [wireExt_map_eval hx23 hw1, he1, hsum_es]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [hv_val e']
  have hiz_val : e3 rIsZero.2 = decide (v = 0) := by
    rw [he3, he2]
    have hflat_m : (es.flatMap vWires).map e1 = (es.flatMap vWires).map env := by
      refine wireExt_map_eval hx1 fun w hw => ?_
      rw [List.mem_flatMap] at hw
      rcases hw with ⟨e, _, hwe⟩
      exact hv_lt e w hwe
    rw [hflat_m]
    have hiff : ((es.flatMap vWires).map env).any id = false ↔ v = 0 := by
      rw [List.any_eq_false]
      constructor
      · intro hnone
        funext e
        have hzero : bitsToNat ((vWires e).map env) = 0 := by
          have hall : ∀ b ∈ (vWires e).map env, b = false := by
            intro b hb
            have hmem_f : b ∈ (es.flatMap vWires).map env := by
              rw [List.mem_map] at hb ⊢
              rcases hb with ⟨w, hw, rfl⟩
              exact ⟨w, List.mem_flatMap.mpr ⟨e, hes_mem e, hw⟩, rfl⟩
            exact Bool.eq_false_iff.mpr fun ht => hnone b hmem_f ht
          have hzero_list : ∀ ls : List Bool, (∀ x ∈ ls, x = false) → bitsToNat ls = 0 := by
            intro ls hl
            induction ls with
            | nil => rfl
            | cons b bs ih =>
              simp only [bitsToNat, hl b List.mem_cons_self,
                ih fun u hu => hl u (List.mem_cons_of_mem b hu)]
              decide
          exact hzero_list _ hall
        rw [← hv_val e, hzero]; rfl
      · rintro rfl b hb
        rw [List.mem_map] at hb
        rcases hb with ⟨w, hw, rfl⟩
        rw [List.mem_flatMap] at hw
        rcases hw with ⟨e, _, hwe⟩
        have hzero : bitsToNat ((vWires e).map env) = 0 := by rw [hv_val e]; rfl
        have hall : ∀ u ∈ vWires e, env u = false := by
          have : ∀ ls : List Bool, bitsToNat ls = 0 → ∀ x ∈ ls, x = false := by
            intro ls
            induction ls with
            | nil => intro _ x hx; cases hx
            | cons y ys ih =>
              intro hz x hx
              cases y
              · have hys : bitsToNat ys = 0 := by
                  simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, zero_add] at hz
                  omega
                rcases List.mem_cons.mp hx with rfl | hx'
                · rfl
                · exact ih hys x hx'
              · exfalso
                simp only [bitsToNat, ↓reduceIte] at hz
                omega
          intro u hu
          exact this ((vWires e).map env) hzero (env u) (List.mem_map_of_mem hu)
        simp [hall w hwe]
    by_cases hvz : v = 0
    · simp [hvz, hiff.mpr hvz]
    · have ha : ((es.flatMap vWires).map env).any id = true := by
        cases h0a : ((es.flatMap vWires).map env).any id
        · exact absurd (hiff.mp h0a) hvz
        · rfl
      simp [decide_eq_false hvz, ha]
  have hx23 := wireExt_trans hx2 hx3
  have hS_lt : ∀ w ∈ rSS.2.1, w < nextW n₀ rIsZero.1 :=
    fun w hw => lt_of_lt_of_le (hw1 w hw) (Nat.add_le_add_left hx23.2.1 n₀)
  have hvSqs : ∀ p ∈ rSS.2.2, p.2.length = 2 * W_v ∧ (∀ w ∈ p.2, w < nextW n₀ rIsZero.1) ∧
      bitsToNat (p.2.map e3) = (v p.1) ^ 2 := by
    intro p hp
    obtain ⟨hpl, hpw, hpv⟩ := hp1 p hp
    refine ⟨hpl, fun w hw => lt_of_lt_of_le (hpw w hw) (Nat.add_le_add_left hx23.2.1 n₀), ?_⟩
    rw [wireExt_map_eval hx23 hpw, hpv, hv_val p.1]
  obtain ⟨e4, hx4, hl4, _, hes4⟩ :=
    ratGridEdgesMap_spec T b_KE W_SB W_v hbKE rSS.2.1 hlen1 rSS.2.2 rIsZero.2 hx3.1 h03 hw3
      hS_lt v hvSqs hS_val hiz_val es hes_nodup (fun e he => hmem1 e he)
  refine ⟨e4, wireExt_trans hx13 hx4, ?_, fun e => hes4 e (hes_mem e)⟩
  have hflat_len : (es.flatMap vWires).length = es.length * W_v := by
    clear hno he1 hS_val hiz_val hvSqs hes4
    induction es with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, hv_len x, ih, Nat.succ_mul]; omega
  have hbmax_le : es.foldl (fun m e => max m (Nat.clog 2 (T.B_numE e + 1) + 1)) 0 ≤ bMaxB := by
    have hinv : ∀ (ls : List N.E) (m₀ : ℕ), m₀ ≤ bMaxB →
        ls.foldl (fun m e => max m (Nat.clog 2 (T.B_numE e + 1) + 1)) m₀ ≤ bMaxB := by
      intro ls
      induction ls with
      | nil => intro m₀ hm₀; exact hm₀
      | cons x xs ih =>
        intro m₀ hm₀
        exact ih _ (max_le hm₀
          (Finset.le_sup (f := fun e : N.E => Nat.clog 2 (T.B_numE e + 1) + 1)
            (Finset.mem_univ x)))
    exact hinv es 0 (Nat.zero_le _)
  set bFold := es.foldl (fun m e => max m (Nat.clog 2 (T.B_numE e + 1) + 1)) 0
  have hss_cap : bFold + (8 * bFold * (bFold + 2 * W_v + 1) + 2 * W_v) ≤
      bMaxB + (8 * bMaxB * (bMaxB + 2 * W_v + 1) + 2 * W_v) := by nlinarith
  have hmul_ss : es.length * ((8 * W_v * (2 * W_v + 1) + W_v) + bFold +
      (8 * bFold * (bFold + 2 * W_v + 1) + 2 * W_v) + W_SB + (5 * W_SB + 1)) ≤
      es.length * ((8 * W_v * (2 * W_v + 1) + W_v) + bMaxB +
      (8 * bMaxB * (bMaxB + 2 * W_v + 1) + 2 * W_v) + W_SB + (5 * W_SB + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [hflat_len] at hl2
  linarith [hl1, hl2, hl3, hl4, hmul_ss]

/-! ##### `stepTruthTableGadget` and `compactCheckStream` -/

private def decodeGEFromBits {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H')
    (b_KE : ℕ) (es : List N.E) (bs : List Bool) : N.E → Fin T.KE :=
  fun e =>
    let idx := es.idxOf e
    let slice := (bs.drop (idx * b_KE)).take b_KE
    let v := bitsToNat slice
    if h : v < T.KE then ⟨v, h⟩ else ⟨0, T.hKE⟩

private lemma decodeGEFromBits_eq {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H')
    (b_KE : ℕ) (es : List N.E) (hnod : es.Nodup) (hmem : ∀ e : N.E, e ∈ es)
    (gE : N.E → Fin T.KE) (bs : List Bool)
    (hbs : bs = es.flatMap fun e =>
      List.ofFn fun k : Fin b_KE => decide (((gE e : ℕ) / 2 ^ k.val) % 2 = 1))
    (hbKE : T.KE ≤ 2 ^ b_KE) :
    decodeGEFromBits T b_KE es bs = gE := by
  have hbits_nat : ∀ n b : ℕ, n < 2 ^ b →
      bitsToNat (List.ofFn fun k : Fin b => decide ((n / 2 ^ k.val) % 2 = 1)) = n := by
    intro n b
    induction b generalizing n with
    | zero => intro hn; simp only [pow_zero] at hn; simp [bitsToNat]; omega
    | succ b ih =>
      intro hn
      rw [List.ofFn_succ, bitsToNat]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ']
      have hdiv : ∀ k : ℕ, n / (2 * 2 ^ k) = (n / 2) / 2 ^ k := by
        intro k; rw [mul_comm, Nat.div_div_eq_div_mul, mul_comm (2 ^ k) 2]
      have hfn : (List.ofFn fun x : Fin b => decide ((n / (2 * 2 ^ x.val)) % 2 = 1)) =
          List.ofFn fun x : Fin b => decide (((n / 2) / 2 ^ x.val) % 2 = 1) := by
        congr 1; funext x; rw [hdiv x.val]
      rw [hfn, ih (n / 2) (by rw [pow_succ'] at hn; omega)]
      have hmod := Nat.div_add_mod n 2
      have hm2 : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hm2 with hm | hm <;> simp [hm] <;> omega
  have hlen_chunk : ∀ e : N.E,
      (List.ofFn fun k : Fin b_KE => decide (((gE e : ℕ) / 2 ^ k.val) % 2 = 1)).length = b_KE :=
    fun _ => List.length_ofFn
  have hslice : ∀ (ls : List N.E) (e : N.E), ls.Nodup → e ∈ ls →
      ((ls.flatMap fun e' =>
        List.ofFn fun k : Fin b_KE => decide (((gE e' : ℕ) / 2 ^ k.val) % 2 = 1)).drop
          (ls.idxOf e * b_KE)).take b_KE =
        List.ofFn fun k : Fin b_KE => decide (((gE e : ℕ) / 2 ^ k.val) % 2 = 1) := by
    intro ls e hnod_l hmem_l
    induction ls with
    | nil => cases hmem_l
    | cons x xs ih =>
      rw [List.flatMap_cons]
      by_cases hex : x = e
      · subst hex
        simp only [List.idxOf_cons_self, zero_mul, List.drop_zero]
        rw [List.take_append_of_le_length (hlen_chunk x).symm.le,
          List.take_of_length_le (hlen_chunk x).le]
      · have hidx : (x :: xs).idxOf e = xs.idxOf e + 1 := by
          simp [List.idxOf_cons_ne _ hex]
        have hmem_xs : e ∈ xs := (List.mem_cons.mp hmem_l).resolve_left (Ne.symm hex)
        rw [hidx, Nat.add_mul, one_mul, add_comm, ← List.drop_drop,
          List.drop_append_of_le_length (hlen_chunk x).symm.le]
        have hlen_drop : b_KE - (List.ofFn fun k : Fin b_KE =>
            decide (((gE x : ℕ) / 2 ^ k.val) % 2 = 1)).length = 0 := by
          rw [hlen_chunk x]; omega
        have hdrop_x : (List.ofFn fun k : Fin b_KE =>
            decide (((gE x : ℕ) / 2 ^ k.val) % 2 = 1)).drop b_KE = [] :=
          List.drop_of_length_le (hlen_chunk x).le
        rw [hdrop_x, List.nil_append]
        exact ih (List.nodup_cons.mp hnod_l).2 hmem_xs
  funext e
  dsimp only [decodeGEFromBits]
  rw [hbs, hslice es e hnod (hmem e), hbits_nat (gE e).val b_KE (lt_of_lt_of_le (gE e).isLt hbKE),
    dif_pos (gE e).isLt]

private def mkBitsTT (n₀ m_gj : ℕ) (gjInputs : List ℕ)
    (fn : ℕ → (Fin m_gj → Bool) → Bool) : ℕ → List TermGate → List TermGate × List ℕ
  | 0, gs => (gs, [])
  | len + 1, gs =>
    let rPrev := mkBitsTT n₀ m_gj gjInputs fn len gs
    let rBit := truthTableWires n₀ rPrev.1 m_gj (fn len) gjInputs
    (rBit.1, rPrev.2 ++ [rBit.2])

private lemma mkBitsTT_wf_out (n₀ m_gj : ℕ) (gjInputs : List ℕ)
    (fn : ℕ → (Fin m_gj → Bool) → Bool) :
    ∀ (len : ℕ) (gs : List TermGate),
      GatesWF n₀ gs → 0 < nextW n₀ gs → (∀ w ∈ gjInputs, w < nextW n₀ gs) →
      let res := mkBitsTT n₀ m_gj gjInputs fn len gs
      GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧ ∀ w ∈ res.2, w < nextW n₀ res.1
  | 0, gs, hwf, _, _ => ⟨hwf, le_refl _, fun _ h => by cases h⟩
  | len + 1, gs, hwf, h0, hgj => by
    dsimp only [mkBitsTT]
    have hprev := mkBitsTT_wf_out n₀ m_gj gjInputs fn len gs hwf h0 hgj
    set rPrev := mkBitsTT n₀ m_gj gjInputs fn len gs
    have hn1 : nextW n₀ gs ≤ nextW n₀ rPrev.1 := Nat.add_le_add_left hprev.2.1 n₀
    have h01 : 0 < nextW n₀ rPrev.1 := lt_of_lt_of_le h0 hn1
    have hbit := truthTableWires_wf_out n₀ m_gj (fn len) gjInputs rPrev.1 hprev.1 h01
      (fun w hw => lt_of_lt_of_le (hgj w hw) hn1)
    set rBit := truthTableWires n₀ rPrev.1 m_gj (fn len) gjInputs
    have hn2 : nextW n₀ rPrev.1 ≤ nextW n₀ rBit.1 := Nat.add_le_add_left hbit.2.1 n₀
    refine ⟨hbit.1, le_trans hprev.2.1 hbit.2.1, fun w hw => ?_⟩
    rcases List.mem_append.mp hw with hw1 | hw2
    · exact lt_of_lt_of_le (hprev.2.2 w hw1) hn2
    · rw [List.mem_singleton.mp hw2]; exact hbit.2.2

private lemma mkBitsTT_spec (n₀ m_gj : ℕ) (gjInputs : List ℕ) (hlen : gjInputs.length = m_gj)
    (fn : ℕ → (Fin m_gj → Bool) → Bool) {init : List Bool} {env : ℕ → Bool}
    (gs : List TermGate) (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (hgj : ∀ w ∈ gjInputs, w < nextW n₀ gs) :
    ∀ len : ℕ,
      let res := mkBitsTT n₀ m_gj gjInputs fn len gs
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length ≤ gs.length + len * (9 * 2 ^ m_gj) ∧
        res.2.length = len ∧
        (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
        res.2.map env' =
          List.ofFn fun r : Fin len =>
            fn r.val (fun i => env (gjInputs[i.val]'(by rw [hlen]; exact i.isLt)))
  | 0 => ⟨env, wireExt_refl hm, by simp [mkBitsTT], rfl, fun _ h => by simp [mkBitsTT] at h,
      by simp [mkBitsTT]⟩
  | len + 1 => by
    dsimp only [mkBitsTT]
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ :=
      mkBitsTT_spec n₀ m_gj gjInputs hlen fn gs hm h0 hgj len
    set rPrev := mkBitsTT n₀ m_gj gjInputs fn len gs
    have hn1 : nextW n₀ gs ≤ nextW n₀ rPrev.1 := Nat.add_le_add_left hx1.2.1 n₀
    have h01 : 0 < nextW n₀ rPrev.1 := lt_of_lt_of_le h0 hn1
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ :=
      truthTableWires_spec hx1.1 h01 m_gj (fn len) gjInputs hlen
        (fun w hw => lt_of_lt_of_le (hgj w hw) hn1)
    set rBit := truthTableWires n₀ rPrev.1 m_gj (fn len) gjInputs
    refine ⟨e2, wireExt_trans hx1 hx2, ?_, by simp [hlen1], ?_, ?_⟩
    · have : (len + 1) * (9 * 2 ^ m_gj) = len * (9 * 2 ^ m_gj) + 9 * 2 ^ m_gj := by ring
      omega
    · intro w hw
      rcases List.mem_append.mp hw with hw' | hw'
      · exact lt_of_lt_of_le (hw1 w hw') (Nat.add_le_add_left hx2.2.1 n₀)
      · rw [List.mem_singleton.mp hw']; exact hw2
    · rw [List.map_append, List.map_singleton, wireExt_map_eval hx2 hw1, he1, he2]
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi1
        by_cases hil : i < len
        · rw [List.getElem_append_left (by simpa using hil), List.getElem_ofFn,
            List.getElem_ofFn]
        · have hieq : i = len := by omega
          rw [List.getElem_append_right (by simpa using Nat.le_of_eq hieq.symm),
            List.getElem_ofFn]
          simp only [List.length_ofFn, hieq, Nat.sub_self, List.getElem_cons_zero]
          refine congrArg (fn len) (funext fun idx => ?_)
          exact hx1.2.2 _ (hgj _ (List.getElem_mem _))

private noncomputable def edgeBitFn {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H')
    (gI : N.I → Fin T.KI) (m_gj : ℕ)
    (splitGJ : (Fin m_gj → Bool) → (N.E → Fin T.KE) × ℕ) (e : N.E)
    (r : ℕ) (f : Fin m_gj → Bool) : Bool :=
  let p := splitGJ f
  if h : p.2 < Fintype.card ((T.impl (p.1, gI)).ι) then
    let j := (Fintype.equivFin _).symm ⟨p.2, h⟩
    decide ((((T.impl (p.1, gI)).S j e) / 2 ^ r) % 2 = 1)
  else false

private noncomputable def mkEdgesTT {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H')
    (gI : N.I → Fin T.KI) (b_S n₀ m_gj : ℕ) (gjInputs : List ℕ)
    (splitGJ : (Fin m_gj → Bool) → (N.E → Fin T.KE) × ℕ) :
    List N.E → List TermGate → List TermGate × List (N.E × List ℕ)
  | [], gs => (gs, [])
  | e :: rest, gs =>
    let sub := mkEdgesTT T gI b_S n₀ m_gj gjInputs splitGJ rest gs
    let rE := mkBitsTT n₀ m_gj gjInputs (edgeBitFn T gI m_gj splitGJ e) b_S sub.1
    (rE.1, (e, rE.2) :: sub.2)

private lemma mkEdgesTT_wf_out {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H')
    (gI : N.I → Fin T.KI) (b_S n₀ m_gj : ℕ) (gjInputs : List ℕ)
    (splitGJ : (Fin m_gj → Bool) → (N.E → Fin T.KE) × ℕ) :
    ∀ (es : List N.E) (gs : List TermGate),
      GatesWF n₀ gs → 0 < nextW n₀ gs → (∀ w ∈ gjInputs, w < nextW n₀ gs) →
      let res := mkEdgesTT T gI b_S n₀ m_gj gjInputs splitGJ es gs
      GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧
        ∀ p ∈ res.2, ∀ w ∈ p.2, w < nextW n₀ res.1
  | [], gs, hwf, _, _ => ⟨hwf, le_refl _, fun _ h => by cases h⟩
  | e :: rest, gs, hwf, h0, hgj => by
    dsimp only [mkEdgesTT]
    have hsub := mkEdgesTT_wf_out T gI b_S n₀ m_gj gjInputs splitGJ rest gs hwf h0 hgj
    set sub := mkEdgesTT T gI b_S n₀ m_gj gjInputs splitGJ rest gs
    have hn1 : nextW n₀ gs ≤ nextW n₀ sub.1 := Nat.add_le_add_left hsub.2.1 n₀
    have h01 : 0 < nextW n₀ sub.1 := lt_of_lt_of_le h0 hn1
    have hE := mkBitsTT_wf_out n₀ m_gj gjInputs (edgeBitFn T gI m_gj splitGJ e) b_S sub.1
      hsub.1 h01 (fun w hw => lt_of_lt_of_le (hgj w hw) hn1)
    set rE := mkBitsTT n₀ m_gj gjInputs (edgeBitFn T gI m_gj splitGJ e) b_S sub.1
    refine ⟨hE.1, le_trans hsub.2.1 hE.2.1, fun p hp w hw => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hE.2.2 w hw
    · exact lt_of_lt_of_le (hsub.2.2 p hp' w hw) (Nat.add_le_add_left hE.2.1 n₀)

private lemma mkEdgesTT_spec {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H')
    (gI : N.I → Fin T.KI) (b_S n₀ m_gj : ℕ) (gjInputs : List ℕ)
    (hlen : gjInputs.length = m_gj) (splitGJ : (Fin m_gj → Bool) → (N.E → Fin T.KE) × ℕ)
    {init : List Bool} {env : ℕ → Bool} (gs : List TermGate)
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (hgj : ∀ w ∈ gjInputs, w < nextW n₀ gs) :
    ∀ es : List N.E,
      let res := mkEdgesTT T gI b_S n₀ m_gj gjInputs splitGJ es gs
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length ≤ gs.length + es.length * (b_S * (9 * 2 ^ m_gj)) ∧
        ∀ e ∈ es, (lookupVec e res.2).length = b_S ∧
          (∀ w ∈ lookupVec e res.2, w < nextW n₀ res.1) ∧
          (lookupVec e res.2).map env' =
            List.ofFn fun r : Fin b_S =>
              edgeBitFn T gI m_gj splitGJ e r.val
                (fun i => env (gjInputs[i.val]'(by rw [hlen]; exact i.isLt)))
  | [] => ⟨env, wireExt_refl hm, by simp [mkEdgesTT], fun _ h => by cases h⟩
  | e :: rest => by
    dsimp only [mkEdgesTT]
    obtain ⟨e1, hx1, hl1, hsub⟩ :=
      mkEdgesTT_spec T gI b_S n₀ m_gj gjInputs hlen splitGJ gs hm h0 hgj rest
    set sub := mkEdgesTT T gI b_S n₀ m_gj gjInputs splitGJ rest gs
    have hn1 : nextW n₀ gs ≤ nextW n₀ sub.1 := Nat.add_le_add_left hx1.2.1 n₀
    have h01 : 0 < nextW n₀ sub.1 := lt_of_lt_of_le h0 hn1
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ :=
      mkBitsTT_spec n₀ m_gj gjInputs hlen (edgeBitFn T gI m_gj splitGJ e) sub.1 hx1.1 h01
        (fun w hw => lt_of_lt_of_le (hgj w hw) hn1) b_S
    refine ⟨e2, wireExt_trans hx1 hx2, ?_, fun e' he' => ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]
      linarith [hl1, hl2]
    · by_cases hee' : e' = e
      · subst hee'
        simp only [lookupVec, ↓reduceIte]
        refine ⟨hlen2, hw2, ?_⟩
        rw [he2]
        congr 1; funext r; congr 1
        exact funext fun i => hx1.2.2 _ (hgj _ (List.getElem_mem _))
      · simp only [lookupVec, if_neg hee']
        obtain ⟨hl_r, hw_r, he_r⟩ := hsub e' ((List.mem_cons.mp he').resolve_left hee')
        refine ⟨hl_r, fun w hw => lt_of_lt_of_le (hw_r w hw) (Nat.add_le_add_left hx2.2.1 n₀), ?_⟩
        rw [wireExt_map_eval hx2 hw_r, he_r]

private noncomputable def stepSplitGJ {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (b_KE gEFlatLen m_gj : ℕ) (es : List N.E)
    (f : Fin m_gj → Bool) : (N.E → Fin T.KE) × ℕ :=
  let bs := List.ofFn f
  (decodeGEFromBits T b_KE es (bs.take gEFlatLen), bitsToNat (bs.drop gEFlatLen))

private noncomputable def stepValidFn {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) (b_KE gEFlatLen m_gj : ℕ) (es : List N.E)
    (f : Fin m_gj → Bool) : Bool :=
  let p := stepSplitGJ T b_KE gEFlatLen m_gj es f
  decide (p.2 < Fintype.card ((T.impl (p.1, gI)).ι))

private noncomputable def stepSFn {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) (b_KE gEFlatLen m_gj : ℕ) (es : List N.E)
    (r : ℕ) (f : Fin m_gj → Bool) : Bool :=
  let p := stepSplitGJ T b_KE gEFlatLen m_gj es f
  if h : p.2 < Fintype.card ((T.impl (p.1, gI)).ι) then
    let j := (Fintype.equivFin _).symm ⟨p.2, h⟩
    decide (((T.s (p.1, gI) j) / 2 ^ r) % 2 = 1)
  else false

private noncomputable def stepCodeFn {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) (b_KE gEFlatLen m_gj : ℕ) (es : List N.E)
    (r : ℕ) (f : Fin m_gj → Bool) : Bool :=
  let p := stepSplitGJ T b_KE gEFlatLen m_gj es f
  if h : p.2 < Fintype.card ((T.impl (p.1, gI)).ι) then
    let j := (Fintype.equivFin _).symm ⟨p.2, h⟩
    (T.code (p.1, gI) j).getD r false
  else false

private noncomputable def stepFFn {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) (v₀ : N.V)
    (b_KE S_max d_max gEFlatLen jLen demSrcLen demDstLen m_all : ℕ) (es : List N.E)
    (f : Fin m_all → Bool) : Bool :=
  let bs := List.ofFn f
  let gE := decodeGEFromBits T b_KE es (bs.take gEFlatLen)
  let jIdx := bitsToNat ((bs.drop gEFlatLen).take jLen)
  if h : jIdx < Fintype.card ((T.impl (gE, gI)).ι) then
    let j := (Fintype.equivFin _).symm ⟨jIdx, h⟩
    let offDS := gEFlatLen + jLen
    let offDD := offDS + demSrcLen
    let offSup := offDD + demDstLen
    let demSrcLs := incDemSrc N v₀
    let demDstLs := incDemDst N v₀
    let supEnds := incSupEnds N v₀
    let deSrc : (i : N.I) → Fin (T.d_vec gI i) → ZMod 2 := fun i k =>
      if i ∈ demSrcLs then
        if bs.getD (offDS + demSrcLs.idxOf i * d_max + k.val) false then 1 else 0
      else 0
    let deDst : (i : N.I) → Fin (T.d_vec gI i) → ZMod 2 := fun i k =>
      if i ∈ demDstLs then
        if bs.getD (offDD + demDstLs.idxOf i * d_max + k.val) false then 1 else 0
      else 0
    let seLoc : SupAssign N ((T.impl (gE, gI)).S j) := fun e =>
      (fun k =>
        if (e, false) ∈ supEnds then
          if bs.getD (offSup + supEnds.idxOf (e, false) * S_max + k.val) false then 1 else 0
        else 0,
       fun k =>
        if (e, true) ∈ supEnds then
          if bs.getD (offSup + supEnds.idxOf (e, true) * S_max + k.val) false then 1 else 0
        else 0)
    decide ((T.impl (gE, gI)).F j v₀ (deSrc, deDst) seLoc = 1)
  else false

/-- Truth-table lookup for step `(gE, j)` properties `(validJ, s, code, S_all)` and `F_step`. -/
private noncomputable def stepTruthTableGadget {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) (v₀ : N.V)
    (b_KE s_max S_max b_s b_S d_max : ℕ)
    (n₀ : ℕ) (gs : List TermGate)
    (gEWires : N.E → List ℕ) (jWires demSrcChunk demDstChunk supChunk : List ℕ) :
    List TermGate × ℕ × List ℕ × List ℕ × (N.E → List ℕ) × ℕ :=
  let es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  let gEFlat := es.flatMap gEWires
  let gjInputs := gEFlat ++ jWires
  let m_gj := gjInputs.length
  let splitGJ := stepSplitGJ T b_KE gEFlat.length m_gj es
  let rValid := truthTableWires n₀ gs m_gj (stepValidFn T gI b_KE gEFlat.length m_gj es) gjInputs
  let rS := mkBitsTT n₀ m_gj gjInputs (stepSFn T gI b_KE gEFlat.length m_gj es) b_s rValid.1
  let rCode := mkBitsTT n₀ m_gj gjInputs (stepCodeFn T gI b_KE gEFlat.length m_gj es) s_max rS.1
  let rSEdges := mkEdgesTT T gI b_S n₀ m_gj gjInputs splitGJ es rCode.1
  let allInputs := gjInputs ++ demSrcChunk ++ demDstChunk ++ supChunk
  let fF := stepFFn T gI v₀ b_KE S_max d_max gEFlat.length jWires.length
    demSrcChunk.length demDstChunk.length allInputs.length es
  let rF := truthTableWires n₀ rSEdges.1 allInputs.length fF allInputs
  (rF.1, rValid.2, rS.2, rCode.2, (fun e => lookupVec e rSEdges.2), rF.2)

private def buildZeroSlots (n₀ L : ℕ) : ℕ → List TermGate → List TermGate × List CompactSlot
  | 0, gs => (gs, [])
  | m + 1, gs =>
    let r1 := buildZeroSlots n₀ L m gs
    let rF := mkConst n₀ r1.1 false
    let rZ := constNatWires n₀ rF.1 L 0
    (rZ.1, r1.2 ++ [⟨rF.2, rZ.2, rF.2⟩])

private def checkCompactSlots (n₀ : ℕ) (outSlots : List CompactSlot) (targetWires : List ℕ) :
    ℕ → List TermGate → List TermGate × List ℕ
  | 0, gs => (gs, [])
  | u + 1, gs =>
    let sub := checkCompactSlots n₀ outSlots targetWires u gs
    let out := outSlots.getD u ⟨0, [], 0⟩
    let rEq := mkEq1 n₀ sub.1 out.val (targetWires.getD u 0)
    let rBoth := mkAnd n₀ rEq.1 out.act rEq.2
    (rBoth.1, sub.2 ++ [rBoth.2])

/-- Stream compaction check: checks `finalOff = targetLen` and `outSlots[0..targetLen) = target`. -/
private def compactCheckStream (n₀ L targetLen : ℕ) (gs : List TermGate)
    (slots : List CompactSlot) (finalOff targetWires : List ℕ) : List TermGate × ℕ :=
  let rPad := buildZeroSlots n₀ L (2 ^ L - slots.length) gs
  let padded := (slots ++ rPad.2).take (2 ^ L)
  let rRc := radixCompact n₀ L rPad.1 padded
  let rTargetLen := constNatWires n₀ rRc.1 L targetLen
  let rEqLen := eqVecWires n₀ rTargetLen.1 finalOff rTargetLen.2
  let rChecks := checkCompactSlots n₀ rRc.2 targetWires targetLen rEqLen.1
  let rAll := andWireList n₀ rChecks.1 rChecks.2
  mkAnd n₀ rAll.1 rEqLen.2 rAll.2

/-- Bit-expansion roundtrip for `bitsToNat` on `List.ofFn`. -/
private lemma bitsToNat_ofFn_bit_eq : ∀ (n b : ℕ), n < 2 ^ b →
    bitsToNat (List.ofFn fun k : Fin b => decide ((n / 2 ^ k.val) % 2 = 1)) = n
  | n, 0, hn => by simp only [pow_zero] at hn; simp [bitsToNat]; omega
  | n, b + 1, hn => by
    rw [List.ofFn_succ, bitsToNat]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ']
    have hdiv : ∀ k : ℕ, n / (2 * 2 ^ k) = (n / 2) / 2 ^ k := by
      intro k; rw [mul_comm, Nat.div_div_eq_div_mul, mul_comm (2 ^ k) 2]
    have hfn : (List.ofFn fun x : Fin b => decide ((n / (2 * 2 ^ x.val)) % 2 = 1)) =
        List.ofFn fun x : Fin b => decide (((n / 2) / 2 ^ x.val) % 2 = 1) := by
      congr 1; funext x; rw [hdiv x.val]
    rw [hfn, bitsToNat_ofFn_bit_eq (n / 2) b (by rw [pow_succ'] at hn; omega)]
    have hmod := Nat.div_add_mod n 2
    have hm2 : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hm2 with hm | hm <;> simp [hm] <;> omega

private lemma list_ofFn_eq_map_env (ws : List ℕ) (env : ℕ → Bool) :
    (List.ofFn fun i : Fin ws.length => env ws[i.val]) = ws.map env := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.length_ofFn] at hi1
    simp [List.getElem_map]

private lemma stepTruthTableGadget_wf_out {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) (v₀ : N.V)
    (b_KE s_max S_max b_s b_S d_max n₀ : ℕ) (gs : List TermGate)
    (gEWires : N.E → List ℕ) (jWires demSrcChunk demDstChunk supChunk : List ℕ)
    (hwf : GatesWF n₀ gs) (h0 : 0 < nextW n₀ gs)
    (hgE : ∀ e w, w ∈ gEWires e → w < nextW n₀ gs)
    (hj : ∀ w ∈ jWires, w < nextW n₀ gs)
    (hdS : ∀ w ∈ demSrcChunk, w < nextW n₀ gs)
    (hdD : ∀ w ∈ demDstChunk, w < nextW n₀ gs)
    (hsup : ∀ w ∈ supChunk, w < nextW n₀ gs) :
    let res := stepTruthTableGadget T gI v₀ b_KE s_max S_max b_s b_S d_max n₀ gs
      gEWires jWires demSrcChunk demDstChunk supChunk
    GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧
      res.2.1 < nextW n₀ res.1 ∧
      (∀ w ∈ res.2.2.1, w < nextW n₀ res.1) ∧
      (∀ w ∈ res.2.2.2.1, w < nextW n₀ res.1) ∧
      (∀ e w, w ∈ res.2.2.2.2.1 e → w < nextW n₀ res.1) ∧
      res.2.2.2.2.2 < nextW n₀ res.1 := by
  dsimp only [stepTruthTableGadget]
  set es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  set gEFlat := es.flatMap gEWires
  set gjInputs := gEFlat ++ jWires
  have hgj_lt : ∀ w ∈ gjInputs, w < nextW n₀ gs := by
    intro w hw
    rcases List.mem_append.mp hw with hw1 | hw2
    · rw [List.mem_flatMap] at hw1; rcases hw1 with ⟨e, _, hwe⟩; exact hgE e w hwe
    · exact hj w hw2
  set splitGJ := stepSplitGJ T b_KE gEFlat.length gjInputs.length es
  set validF := stepValidFn T gI b_KE gEFlat.length gjInputs.length es
  have hV := truthTableWires_wf_out n₀ gjInputs.length validF gjInputs gs hwf h0 hgj_lt
  set rValid := truthTableWires n₀ gs gjInputs.length validF gjInputs
  have hn1 : nextW n₀ gs ≤ nextW n₀ rValid.1 := Nat.add_le_add_left hV.2.1 n₀
  have h01 : 0 < nextW n₀ rValid.1 := lt_of_lt_of_le h0 hn1
  set sBitF := stepSFn T gI b_KE gEFlat.length gjInputs.length es
  have hS := mkBitsTT_wf_out n₀ gjInputs.length gjInputs sBitF b_s rValid.1 hV.1 h01
    (fun w hw => lt_of_lt_of_le (hgj_lt w hw) hn1)
  set rS := mkBitsTT n₀ gjInputs.length gjInputs sBitF b_s rValid.1
  have hn2 : nextW n₀ gs ≤ nextW n₀ rS.1 := le_trans hn1 (Nat.add_le_add_left hS.2.1 n₀)
  have h02 : 0 < nextW n₀ rS.1 := lt_of_lt_of_le h0 hn2
  set codeBitF := stepCodeFn T gI b_KE gEFlat.length gjInputs.length es
  have hC := mkBitsTT_wf_out n₀ gjInputs.length gjInputs codeBitF s_max rS.1 hS.1 h02
    (fun w hw => lt_of_lt_of_le (hgj_lt w hw) hn2)
  set rCode := mkBitsTT n₀ gjInputs.length gjInputs codeBitF s_max rS.1
  have hn3 : nextW n₀ gs ≤ nextW n₀ rCode.1 := le_trans hn2 (Nat.add_le_add_left hC.2.1 n₀)
  have h03 : 0 < nextW n₀ rCode.1 := lt_of_lt_of_le h0 hn3
  have hSE := mkEdgesTT_wf_out T gI b_S n₀ gjInputs.length gjInputs splitGJ es rCode.1 hC.1 h03
    (fun w hw => lt_of_lt_of_le (hgj_lt w hw) hn3)
  set rSEdges := mkEdgesTT T gI b_S n₀ gjInputs.length gjInputs splitGJ es rCode.1
  have hn4 : nextW n₀ gs ≤ nextW n₀ rSEdges.1 := le_trans hn3 (Nat.add_le_add_left hSE.2.1 n₀)
  have h04 : 0 < nextW n₀ rSEdges.1 := lt_of_lt_of_le h0 hn4
  set allInputs := gjInputs ++ demSrcChunk ++ demDstChunk ++ supChunk
  have hall_lt : ∀ w ∈ allInputs, w < nextW n₀ rSEdges.1 := by
    intro w hw
    rcases List.mem_append.mp hw with hw1 | hw2
    · rcases List.mem_append.mp hw1 with hw11 | hw12
      · rcases List.mem_append.mp hw11 with hw111 | hw112
        · exact lt_of_lt_of_le (hgj_lt w hw111) hn4
        · exact lt_of_lt_of_le (hdS w hw112) hn4
      · exact lt_of_lt_of_le (hdD w hw12) hn4
    · exact lt_of_lt_of_le (hsup w hw2) hn4
  set fF := stepFFn T gI v₀ b_KE S_max d_max gEFlat.length jWires.length
    demSrcChunk.length demDstChunk.length allInputs.length es
  have hF := truthTableWires_wf_out n₀ allInputs.length fF allInputs rSEdges.1 hSE.1 h04 hall_lt
  set rF := truthTableWires n₀ rSEdges.1 allInputs.length fF allInputs
  have hn15 : nextW n₀ rValid.1 ≤ nextW n₀ rF.1 := Nat.add_le_add_left
    (le_trans hS.2.1 (le_trans hC.2.1 (le_trans hSE.2.1 hF.2.1))) n₀
  have hn25 : nextW n₀ rS.1 ≤ nextW n₀ rF.1 := Nat.add_le_add_left
    (le_trans hC.2.1 (le_trans hSE.2.1 hF.2.1)) n₀
  have hn35 : nextW n₀ rCode.1 ≤ nextW n₀ rF.1 := Nat.add_le_add_left
    (le_trans hSE.2.1 hF.2.1) n₀
  have hn45 : nextW n₀ rSEdges.1 ≤ nextW n₀ rF.1 := Nat.add_le_add_left hF.2.1 n₀
  refine ⟨hF.1, le_trans hV.2.1 (le_trans hS.2.1 (le_trans hC.2.1 (le_trans hSE.2.1 hF.2.1))),
    lt_of_lt_of_le hV.2.2 hn15, fun w hw => lt_of_lt_of_le (hS.2.2 w hw) hn25,
    fun w hw => lt_of_lt_of_le (hC.2.2 w hw) hn35, fun e w hw => ?_, hF.2.2⟩
  have hmem : ∀ (M : ℕ) (l : List (N.E × List ℕ)), (∀ p ∈ l, ∀ u ∈ p.2, u < M) →
      w ∈ lookupVec e l → w < M := by
    intro M l hl hlu
    induction l with
    | nil => simp [lookupVec] at hlu
    | cons x xs ih =>
      rcases x with ⟨e', vs⟩
      dsimp only [lookupVec] at hlu
      split_ifs at hlu
      · exact hl (e', vs) List.mem_cons_self w hlu
      · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hlu
  exact lt_of_lt_of_le (hmem _ _ hSE.2.2 hw) hn45

private lemma append5_len {α : Type*} (a b c d e : List α) :
    ((((a ++ b) ++ c) ++ d) ++ e).length =
      a.length + b.length + c.length + d.length + e.length := by
  simp only [List.length_append]

private lemma append5_getElem_3 {α : Type*} (a b c d e : List α) (i : ℕ) (hi : i < c.length) :
    ((((a ++ b) ++ c) ++ d) ++ e)[a.length + b.length + i]'(by
      simp only [List.length_append]; omega) = c[i] := by
  have h1 : a.length + b.length + i < (((a ++ b) ++ c) ++ d).length := by
    simp only [List.length_append]; omega
  rw [List.getElem_append_left h1]
  have h2 : a.length + b.length + i < ((a ++ b) ++ c).length := by
    simp only [List.length_append]; omega
  rw [List.getElem_append_left h2]
  have h3 : (a ++ b).length ≤ a.length + b.length + i := by
    simp only [List.length_append]; omega
  rw [List.getElem_append_right h3]
  have hidx : a.length + b.length + i - (a ++ b).length = i := by
    simp only [List.length_append]; omega
  simp only [hidx]

private lemma append5_getElem_4 {α : Type*} (a b c d e : List α) (i : ℕ) (hi : i < d.length) :
    ((((a ++ b) ++ c) ++ d) ++ e)[a.length + b.length + c.length + i]'(by
      simp only [List.length_append]; omega) = d[i] := by
  have h1 : a.length + b.length + c.length + i < (((a ++ b) ++ c) ++ d).length := by
    simp only [List.length_append]; omega
  rw [List.getElem_append_left h1]
  have h2 : ((a ++ b) ++ c).length ≤ a.length + b.length + c.length + i := by
    simp only [List.length_append]; omega
  rw [List.getElem_append_right h2]
  have hidx : a.length + b.length + c.length + i - ((a ++ b) ++ c).length = i := by
    simp only [List.length_append]; omega
  simp only [hidx]

private lemma append5_getElem_5 {α : Type*} (a b c d e : List α) (i : ℕ) (hi : i < e.length) :
    ((((a ++ b) ++ c) ++ d) ++ e)[a.length + b.length + c.length + d.length + i]'(by
      simp only [List.length_append]; omega) = e[i] := by
  have h1 : (((a ++ b) ++ c) ++ d).length ≤
      a.length + b.length + c.length + d.length + i := by
    simp only [List.length_append]; omega
  rw [List.getElem_append_right h1]
  have hidx : a.length + b.length + c.length + d.length + i -
      (((a ++ b) ++ c) ++ d).length = i := by
    simp only [List.length_append]; omega
  simp only [hidx]

private lemma stepTruthTableGadget_spec {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) (v₀ : N.V)
    (b_KE s_max S_max b_s b_S d_max : ℕ)
    (hbKE : T.KE ≤ 2 ^ b_KE)
    (hs_max : ∀ gE j, T.s (gE, gI) j ≤ s_max)
    (hS_max : ∀ gE j e, (T.impl (gE, gI)).S j e ≤ S_max)
    (hbs : s_max < 2 ^ b_s) (hbS : S_max < 2 ^ b_S)
    (hd_max : ∀ i : N.I, T.d_vec gI i ≤ d_max)
    {n₀ : ℕ} {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (gEWires : N.E → List ℕ) (gE : N.E → Fin T.KE)
    (hgE_len : ∀ e, (gEWires e).length = b_KE)
    (hgE_lt : ∀ e w, w ∈ gEWires e → w < nextW n₀ gs)
    (hgE_val : ∀ e, (gEWires e).map env =
      List.ofFn fun k : Fin b_KE => decide (((gE e : ℕ) / 2 ^ k.val) % 2 = 1))
    (jWires demSrcChunk demDstChunk supChunk : List ℕ)
    (hj_lt : ∀ w ∈ jWires, w < nextW n₀ gs)
    (hdS_len : demSrcChunk.length = (incDemSrc N v₀).length * d_max)
    (hdS_lt : ∀ w ∈ demSrcChunk, w < nextW n₀ gs)
    (hdD_len : demDstChunk.length = (incDemDst N v₀).length * d_max)
    (hdD_lt : ∀ w ∈ demDstChunk, w < nextW n₀ gs)
    (hsup_len : supChunk.length = (incSupEnds N v₀).length * S_max)
    (hsup_lt : ∀ w ∈ supChunk, w < nextW n₀ gs) :
    let res := stepTruthTableGadget T gI v₀ b_KE s_max S_max b_s b_S d_max n₀ gs
      gEWires jWires demSrcChunk demDstChunk supChunk
    let nE := Fintype.card N.E
    let m_gj := nE * b_KE + jWires.length
    let m_all := m_gj + demSrcChunk.length + demDstChunk.length + supChunk.length
    let jIdx := bitsToNat (jWires.map env)
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length ≤ gs.length + (1 + b_s + s_max + nE * b_S) * (9 * 2 ^ m_gj) + 9 * 2 ^ m_all ∧
      res.2.1 < nextW n₀ res.1 ∧
      res.2.2.1.length = b_s ∧ (∀ w ∈ res.2.2.1, w < nextW n₀ res.1) ∧
      res.2.2.2.1.length = s_max ∧ (∀ w ∈ res.2.2.2.1, w < nextW n₀ res.1) ∧
      (∀ e, (res.2.2.2.2.1 e).length = b_S ∧ ∀ w ∈ res.2.2.2.2.1 e, w < nextW n₀ res.1) ∧
      res.2.2.2.2.2 < nextW n₀ res.1 ∧
      env' res.2.1 = decide (jIdx < Fintype.card ((T.impl (gE, gI)).ι)) ∧
      bitsToNat (res.2.2.1.map env') ≤ s_max ∧
      (∀ e, bitsToNat ((res.2.2.2.2.1 e).map env') ≤ S_max) ∧
      (∀ hj : jIdx < Fintype.card ((T.impl (gE, gI)).ι),
        let j := (Fintype.equivFin _).symm ⟨jIdx, hj⟩
        bitsToNat (res.2.2.1.map env') = T.s (gE, gI) j ∧
        res.2.2.2.1.map env' =
          List.ofFn (fun r : Fin s_max => (T.code (gE, gI) j).getD r.val false) ∧
        (∀ e, bitsToNat ((res.2.2.2.2.1 e).map env') = (T.impl (gE, gI)).S j e) ∧
        ∀ (de : DemAssign N (T.d_vec gI)) (se : SupAssign N ((T.impl (gE, gI)).S j)),
          (∀ i ∈ incDemSrc N v₀, ∀ k : Fin (T.d_vec gI i),
            env (demSrcChunk.getD ((incDemSrc N v₀).idxOf i * d_max + k.val) 0) =
              decide (de.1 i k = 1)) →
          (∀ i ∈ incDemDst N v₀, ∀ k : Fin (T.d_vec gI i),
            env (demDstChunk.getD ((incDemDst N v₀).idxOf i * d_max + k.val) 0) =
              decide (de.2 i k = 1)) →
          (∀ e, N.supSrc e = v₀ → ∀ k : Fin ((T.impl (gE, gI)).S j e),
            env (supChunk.getD ((incSupEnds N v₀).idxOf (e, false) * S_max + k.val) 0) =
              decide ((se e).1 k = 1)) →
          (∀ e, N.supDst e = v₀ → ∀ k : Fin ((T.impl (gE, gI)).S j e),
            env (supChunk.getD ((incSupEnds N v₀).idxOf (e, true) * S_max + k.val) 0) =
              decide ((se e).2 k = 1)) →
          env' res.2.2.2.2.2 = decide ((T.impl (gE, gI)).F j v₀ de se = 1)) := by
  dsimp only [stepTruthTableGadget]
  set es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  have hes_nodup : es.Nodup :=
    (List.nodup_finRange _).map (Fintype.equivFin N.E).symm.injective
  have hes_mem : ∀ e : N.E, e ∈ es := fun e => by
    simp only [es, List.mem_map, List.mem_finRange, true_and]
    exact ⟨Fintype.equivFin N.E e, Equiv.symm_apply_apply _ _⟩
  have hes_len : es.length = Fintype.card N.E := by simp [es]
  set gEFlat := es.flatMap gEWires
  have hgEF_len : gEFlat.length = Fintype.card N.E * b_KE := by
    have hflat_len : ∀ ls : List N.E, (ls.flatMap gEWires).length = ls.length * b_KE := by
      intro ls
      induction ls with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, hgE_len x, ih, Nat.succ_mul]; omega
    rw [hflat_len, hes_len]
  have hgEF_map : gEFlat.map env = es.flatMap fun e =>
      List.ofFn fun k : Fin b_KE => decide (((gE e : ℕ) / 2 ^ k.val) % 2 = 1) := by
    dsimp only [gEFlat]
    rw [List.map_flatMap]
    congr 1; funext e; exact hgE_val e
  set gjInputs := gEFlat ++ jWires
  have hgj_len : gjInputs.length = Fintype.card N.E * b_KE + jWires.length := by
    simp [gjInputs, hgEF_len]
  have hgj_lt : ∀ w ∈ gjInputs, w < nextW n₀ gs := by
    intro w hw
    rcases List.mem_append.mp hw with hw1 | hw2
    · rw [List.mem_flatMap] at hw1; rcases hw1 with ⟨e, _, hwe⟩; exact hgE_lt e w hwe
    · exact hj_lt w hw2
  let fGJ : Fin gjInputs.length → Bool := fun i => env gjInputs[i.val]
  have hfGJ_bs : List.ofFn fGJ = gEFlat.map env ++ jWires.map env := by
    rw [list_ofFn_eq_map_env gjInputs env, List.map_append]
  have hsplitGJ : (decodeGEFromBits T b_KE es ((List.ofFn fGJ).take gEFlat.length),
      bitsToNat ((List.ofFn fGJ).drop gEFlat.length)) =
      (gE, bitsToNat (jWires.map env)) := by
    rw [hfGJ_bs, List.take_left' (by simp), List.drop_left' (by simp)]
    refine Prod.ext (decodeGEFromBits_eq T b_KE es hes_nodup hes_mem gE _ hgEF_map hbKE) rfl
  set splitGJ := stepSplitGJ T b_KE gEFlat.length gjInputs.length es
  set validF := stepValidFn T gI b_KE gEFlat.length gjInputs.length es
  set sBitF := stepSFn T gI b_KE gEFlat.length gjInputs.length es
  set codeBitF := stepCodeFn T gI b_KE gEFlat.length gjInputs.length es
  obtain ⟨e1, hx1, hl1, hw1, he1⟩ :=
    truthTableWires_spec hm h0 gjInputs.length validF gjInputs rfl hgj_lt
  set rValid := truthTableWires n₀ gs gjInputs.length validF gjInputs
  have hn1 : nextW n₀ gs ≤ nextW n₀ rValid.1 := Nat.add_le_add_left hx1.2.1 n₀
  have h01 : 0 < nextW n₀ rValid.1 := lt_of_lt_of_le h0 hn1
  obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ :=
    mkBitsTT_spec n₀ gjInputs.length gjInputs rfl sBitF rValid.1 hx1.1 h01
      (fun w hw => lt_of_lt_of_le (hgj_lt w hw) hn1) b_s
  set rS := mkBitsTT n₀ gjInputs.length gjInputs sBitF b_s rValid.1
  have hx12 := wireExt_trans hx1 hx2
  have hn2 : nextW n₀ gs ≤ nextW n₀ rS.1 := Nat.add_le_add_left hx12.2.1 n₀
  have h02 : 0 < nextW n₀ rS.1 := lt_of_lt_of_le h0 hn2
  obtain ⟨e3, hx3, hl3, hlen3, hw3, he3⟩ :=
    mkBitsTT_spec n₀ gjInputs.length gjInputs rfl codeBitF rS.1 hx2.1 h02
      (fun w hw => lt_of_lt_of_le (hgj_lt w hw) hn2) s_max
  set rCode := mkBitsTT n₀ gjInputs.length gjInputs codeBitF s_max rS.1
  have hx13 := wireExt_trans hx12 hx3
  have hn3 : nextW n₀ gs ≤ nextW n₀ rCode.1 := Nat.add_le_add_left hx13.2.1 n₀
  have h03 : 0 < nextW n₀ rCode.1 := lt_of_lt_of_le h0 hn3
  obtain ⟨e4, hx4, hl4, hes4⟩ :=
    mkEdgesTT_spec T gI b_S n₀ gjInputs.length gjInputs rfl splitGJ rCode.1 hx3.1 h03
      (fun w hw => lt_of_lt_of_le (hgj_lt w hw) hn3) es
  set rSEdges := mkEdgesTT T gI b_S n₀ gjInputs.length gjInputs splitGJ es rCode.1
  have hx14 := wireExt_trans hx13 hx4
  have hn4 : nextW n₀ gs ≤ nextW n₀ rSEdges.1 := Nat.add_le_add_left hx14.2.1 n₀
  have h04 : 0 < nextW n₀ rSEdges.1 := lt_of_lt_of_le h0 hn4
  set allInputs := gjInputs ++ demSrcChunk ++ demDstChunk ++ supChunk
  have hall_lt : ∀ w ∈ allInputs, w < nextW n₀ rSEdges.1 := by
    intro w hw
    rcases List.mem_append.mp hw with hw1' | hw2'
    · rcases List.mem_append.mp hw1' with hw11 | hw12
      · rcases List.mem_append.mp hw11 with hw111 | hw112
        · exact lt_of_lt_of_le (hgj_lt w hw111) hn4
        · exact lt_of_lt_of_le (hdS_lt w hw112) hn4
      · exact lt_of_lt_of_le (hdD_lt w hw12) hn4
    · exact lt_of_lt_of_le (hsup_lt w hw2') hn4
  set fF := stepFFn T gI v₀ b_KE S_max d_max gEFlat.length jWires.length
    demSrcChunk.length demDstChunk.length allInputs.length es
  obtain ⟨e5, hx5, hl5, hw5, he5⟩ :=
    truthTableWires_spec hx4.1 h04 allInputs.length fF allInputs rfl hall_lt
  set rF := truthTableWires n₀ rSEdges.1 allInputs.length fF allInputs
  have hx15 := wireExt_trans hx14 hx5
  have hx25 := wireExt_trans hx2 (wireExt_trans hx3 (wireExt_trans hx4 hx5))
  have hx35 := wireExt_trans hx3 (wireExt_trans hx4 hx5)
  have hx45 := wireExt_trans hx4 hx5
  have hf1_eq : (fun i : Fin gjInputs.length => e1 gjInputs[i.val]) = fGJ :=
    funext fun i => hx1.2.2 _ (hgj_lt _ (List.getElem_mem _))
  have hf2_eq : (fun i : Fin gjInputs.length => e2 gjInputs[i.val]) = fGJ :=
    funext fun i => hx12.2.2 _ (hgj_lt _ (List.getElem_mem _))
  have hf3_eq : (fun i : Fin gjInputs.length => e3 gjInputs[i.val]) = fGJ :=
    funext fun i => hx13.2.2 _ (hgj_lt _ (List.getElem_mem _))
  refine ⟨e5, hx15, ?_, lt_of_lt_of_le hw1 (Nat.add_le_add_left hx25.2.1 n₀), hlen2,
    (fun w hw => lt_of_lt_of_le (hw2 w hw) (Nat.add_le_add_left hx35.2.1 n₀)), hlen3,
    (fun w hw => lt_of_lt_of_le (hw3 w hw) (Nat.add_le_add_left hx45.2.1 n₀)),
    ?_, hw5, ?_, ?_, ?_, ?_⟩
  · rw [hes_len] at hl4
    rw [hgj_len] at hl1 hl2 hl3 hl4
    have hall_len : allInputs.length =
        Fintype.card N.E * b_KE + jWires.length + demSrcChunk.length + demDstChunk.length +
          supChunk.length := by
      simp [allInputs, List.length_append, hgj_len]; ring
    rw [hall_len] at hl5
    have hmul : (1 + b_s + s_max + Fintype.card N.E * b_S) *
          (9 * 2 ^ (Fintype.card N.E * b_KE + jWires.length)) =
        9 * 2 ^ (Fintype.card N.E * b_KE + jWires.length) +
          b_s * (9 * 2 ^ (Fintype.card N.E * b_KE + jWires.length)) +
          s_max * (9 * 2 ^ (Fintype.card N.E * b_KE + jWires.length)) +
          Fintype.card N.E * (b_S * (9 * 2 ^ (Fintype.card N.E * b_KE + jWires.length))) := by ring
    omega
  · intro e
    obtain ⟨hl_e, hw_e, _⟩ := hes4 e (hes_mem e)
    exact ⟨hl_e, fun w hw => lt_of_lt_of_le (hw_e w hw) (Nat.add_le_add_left hx5.2.1 n₀)⟩
  · rw [hx25.2.2 _ hw1, he1]
    dsimp only [validF, stepValidFn]
    have hs_eq : stepSplitGJ T b_KE gEFlat.length gjInputs.length es fGJ =
        (gE, bitsToNat (jWires.map env)) := hsplitGJ
    rw [hs_eq]
  · have hs_eq : stepSplitGJ T b_KE gEFlat.length gjInputs.length es fGJ =
        (gE, bitsToNat (jWires.map env)) := hsplitGJ
    have hzero : ∀ b, bitsToNat (List.ofFn fun _ : Fin b => false) = 0 := by
      intro b; induction b with
      | zero => simp [bitsToNat]
      | succ b ih => rw [List.ofFn_succ, bitsToNat, ih]; simp
    rw [wireExt_map_eval hx35 hw2, he2, hf1_eq]
    by_cases hj : bitsToNat (jWires.map env) < Fintype.card ((T.impl (gE, gI)).ι)
    · have hs_s : (List.ofFn fun r : Fin b_s => sBitF r.val fGJ) =
          List.ofFn fun r : Fin b_s =>
            decide (((T.s (gE, gI) ((Fintype.equivFin _).symm ⟨_, hj⟩)) / 2 ^ r.val) % 2 = 1) := by
        congr 1; funext r; dsimp only [sBitF, stepSFn]; rw [hs_eq, dif_pos hj]
      rw [hs_s, bitsToNat_ofFn_bit_eq _ b_s
        (lt_of_le_of_lt (hs_max gE ((Fintype.equivFin _).symm ⟨_, hj⟩)) hbs)]
      exact hs_max gE _
    · have hs_s : (List.ofFn fun r : Fin b_s => sBitF r.val fGJ) =
          List.ofFn fun _ : Fin b_s => false := by
        congr 1; funext r; dsimp only [sBitF, stepSFn]; rw [hs_eq, dif_neg hj]
      rw [hs_s, hzero b_s]; exact Nat.zero_le _
  · intro e
    have hs_eq : stepSplitGJ T b_KE gEFlat.length gjInputs.length es fGJ =
        (gE, bitsToNat (jWires.map env)) := hsplitGJ
    have hzero : ∀ b, bitsToNat (List.ofFn fun _ : Fin b => false) = 0 := by
      intro b; induction b with
      | zero => simp [bitsToNat]
      | succ b ih => rw [List.ofFn_succ, bitsToNat, ih]; simp
    obtain ⟨_, hw_e, he_e⟩ := hes4 e (hes_mem e)
    rw [wireExt_map_eval hx5 hw_e, he_e, hf3_eq]
    by_cases hj : bitsToNat (jWires.map env) < Fintype.card ((T.impl (gE, gI)).ι)
    · have hs_e : (List.ofFn fun r : Fin b_S =>
          edgeBitFn T gI gjInputs.length splitGJ e r.val fGJ) =
          List.ofFn fun r : Fin b_S =>
            decide (((((T.impl (gE, gI)).S ((Fintype.equivFin _).symm ⟨_, hj⟩) e) : ℕ) /
              2 ^ r.val) % 2 = 1) := by
        congr 1; funext r; dsimp only [edgeBitFn, splitGJ]; rw [hs_eq, dif_pos hj]
      rw [hs_e, bitsToNat_ofFn_bit_eq _ b_S (lt_of_le_of_lt (hS_max gE _ e) hbS)]
      exact hS_max gE _ e
    · have hs_e : (List.ofFn fun r : Fin b_S =>
          edgeBitFn T gI gjInputs.length splitGJ e r.val fGJ) =
          List.ofFn fun _ : Fin b_S => false := by
        congr 1; funext r; dsimp only [edgeBitFn, splitGJ]; rw [hs_eq, dif_neg hj]
      rw [hs_e, hzero b_S]; exact Nat.zero_le _
  · intro hj
    set j := (Fintype.equivFin _).symm ⟨bitsToNat (jWires.map env), hj⟩
    have hs_eq : stepSplitGJ T b_KE gEFlat.length gjInputs.length es fGJ =
        (gE, bitsToNat (jWires.map env)) := hsplitGJ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [wireExt_map_eval hx35 hw2, he2, hf1_eq]
      have hs_s : (List.ofFn fun r : Fin b_s => sBitF r.val fGJ) =
          List.ofFn fun r : Fin b_s => decide (((T.s (gE, gI) j) / 2 ^ r.val) % 2 = 1) := by
        congr 1; funext r; dsimp only [sBitF, stepSFn]; rw [hs_eq, dif_pos hj]
      rw [hs_s, bitsToNat_ofFn_bit_eq _ b_s (lt_of_le_of_lt (hs_max gE j) hbs)]
    · rw [wireExt_map_eval hx45 hw3, he3, hf2_eq]
      congr 1; funext r
      dsimp only [codeBitF, stepCodeFn]
      rw [hs_eq, dif_pos hj]
    · intro e
      obtain ⟨_, hw_e, he_e⟩ := hes4 e (hes_mem e)
      rw [wireExt_map_eval hx5 hw_e, he_e, hf3_eq]
      have hs_e : (List.ofFn fun r : Fin b_S =>
          edgeBitFn T gI gjInputs.length splitGJ e r.val fGJ) =
          List.ofFn fun r : Fin b_S =>
            decide (((((T.impl (gE, gI)).S j e) : ℕ) / 2 ^ r.val) % 2 = 1) := by
        congr 1; funext r; dsimp only [edgeBitFn, splitGJ]; rw [hs_eq, dif_pos hj]
      rw [hs_e, bitsToNat_ofFn_bit_eq _ b_S (lt_of_le_of_lt (hS_max gE j e) hbS)]
    · intro de se hdS_ok hdD_ok hsS_ok hsD_ok
      rw [he5]
      have hall_bs : (List.ofFn fun i : Fin allInputs.length => e4 allInputs[i.val]) =
          allInputs.map env := by
        rw [list_ofFn_eq_map_env, wireExt_map_eval hx14]
        intro w hw
        rcases List.mem_append.mp hw with hw1' | hw2'
        · rcases List.mem_append.mp hw1' with hw11 | hw12
          · rcases List.mem_append.mp hw11 with hw111 | hw112
            · exact hgj_lt w hw111
            · exact hdS_lt w hw112
          · exact hdD_lt w hw12
        · exact hsup_lt w hw2'
      set fAll := fun i : Fin allInputs.length => e4 allInputs[i.val]
      have hall_split : List.ofFn fAll =
          gEFlat.map env ++ (jWires.map env ++
            (demSrcChunk.map env ++ (demDstChunk.map env ++ supChunk.map env))) := by
        rw [hall_bs]
        dsimp only [allInputs, gjInputs]
        simp only [List.map_append, List.append_assoc]
      have htake_gE : (List.ofFn fAll).take gEFlat.length = gEFlat.map env := by
        rw [hall_split, List.take_left' (by simp)]
      have htake_j : ((List.ofFn fAll).drop gEFlat.length).take jWires.length =
          jWires.map env := by
        rw [hall_split, List.drop_left' (by simp), List.take_left' (by simp)]
      have hgE_dec : decodeGEFromBits T b_KE es ((List.ofFn fAll).take gEFlat.length) = gE := by
        rw [htake_gE]; exact decodeGEFromBits_eq T b_KE es hes_nodup hes_mem gE _ hgEF_map hbKE
      have hj_dec : bitsToNat (((List.ofFn fAll).drop gEFlat.length).take jWires.length) =
          bitsToNat (jWires.map env) := by rw [htake_j]
      have hall_get : ∀ (k : ℕ) (hk : k < allInputs.length),
          (List.ofFn fAll).getD k false = env allInputs[k] := by
        intro k hk
        simp only [List.getD, List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some, fAll]
        refine hx14.2.2 _ ?_
        have hw := List.getElem_mem hk
        rcases List.mem_append.mp hw with hw1' | hw2'
        · rcases List.mem_append.mp hw1' with hw11 | hw12
          · rcases List.mem_append.mp hw11 with hw111 | hw112
            · exact hgj_lt _ hw111
            · exact hdS_lt _ hw112
          · exact hdD_lt _ hw12
        · exact hsup_lt _ hw2'
      have hlen_gj : gjInputs.length = gEFlat.length + jWires.length := List.length_append
      have hall_len : allInputs.length = gEFlat.length + jWires.length +
          demSrcChunk.length + demDstChunk.length + supChunk.length := by
        simp only [allInputs, List.length_append, hlen_gj]
      have hDS_get : ∀ i ∈ incDemSrc N v₀, ∀ k : Fin (T.d_vec gI i),
          (List.ofFn fAll).getD
              (gEFlat.length + jWires.length + ((incDemSrc N v₀).idxOf i * d_max + k.val))
              false = decide (de.1 i k = 1) := by
        intro i hi k
        have hlt_len : (incDemSrc N v₀).idxOf i * d_max + k.val < demSrcChunk.length := by
          rw [hdS_len]
          have hidx := List.idxOf_lt_length_of_mem hi
          have hk_lt : k.val < d_max := lt_of_lt_of_le k.isLt (hd_max i)
          calc (incDemSrc N v₀).idxOf i * d_max + k.val
              < (incDemSrc N v₀).idxOf i * d_max + d_max := Nat.add_lt_add_left hk_lt _
            _ = ((incDemSrc N v₀).idxOf i + 1) * d_max := by ring
            _ ≤ (incDemSrc N v₀).length * d_max := Nat.mul_le_mul_right d_max hidx
        have hlt_all : gEFlat.length + jWires.length +
            ((incDemSrc N v₀).idxOf i * d_max + k.val) < allInputs.length := by
          rw [hall_len]; omega
        rw [hall_get _ hlt_all]
        have helem : allInputs[gEFlat.length + jWires.length +
            ((incDemSrc N v₀).idxOf i * d_max + k.val)] =
            demSrcChunk[(incDemSrc N v₀).idxOf i * d_max + k.val] :=
          append5_getElem_3 gEFlat jWires demSrcChunk demDstChunk supChunk _ hlt_len
        rw [helem]
        have hgetD : demSrcChunk.getD ((incDemSrc N v₀).idxOf i * d_max + k.val) 0 =
            demSrcChunk[(incDemSrc N v₀).idxOf i * d_max + k.val] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, Option.getD_some]
        rw [← hgetD]
        exact hdS_ok i hi k
      have hDD_get : ∀ i ∈ incDemDst N v₀, ∀ k : Fin (T.d_vec gI i),
          (List.ofFn fAll).getD (gEFlat.length + jWires.length + demSrcChunk.length +
              ((incDemDst N v₀).idxOf i * d_max + k.val)) false = decide (de.2 i k = 1) := by
        intro i hi k
        have hlt_len : (incDemDst N v₀).idxOf i * d_max + k.val < demDstChunk.length := by
          rw [hdD_len]
          have hidx := List.idxOf_lt_length_of_mem hi
          have hk_lt : k.val < d_max := lt_of_lt_of_le k.isLt (hd_max i)
          calc (incDemDst N v₀).idxOf i * d_max + k.val
              < (incDemDst N v₀).idxOf i * d_max + d_max := Nat.add_lt_add_left hk_lt _
            _ = ((incDemDst N v₀).idxOf i + 1) * d_max := by ring
            _ ≤ (incDemDst N v₀).length * d_max := Nat.mul_le_mul_right d_max hidx
        have hlt_all : gEFlat.length + jWires.length + demSrcChunk.length +
            ((incDemDst N v₀).idxOf i * d_max + k.val) < allInputs.length := by
          rw [hall_len]; omega
        rw [hall_get _ hlt_all]
        have helem : allInputs[gEFlat.length + jWires.length + demSrcChunk.length +
            ((incDemDst N v₀).idxOf i * d_max + k.val)] =
            demDstChunk[(incDemDst N v₀).idxOf i * d_max + k.val] :=
          append5_getElem_4 gEFlat jWires demSrcChunk demDstChunk supChunk _ hlt_len
        rw [helem]
        have hgetD : demDstChunk.getD ((incDemDst N v₀).idxOf i * d_max + k.val) 0 =
            demDstChunk[(incDemDst N v₀).idxOf i * d_max + k.val] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, Option.getD_some]
        rw [← hgetD]
        exact hdD_ok i hi k
      have hSup_src : ∀ e, N.supSrc e = v₀ → ∀ k : Fin ((T.impl (gE, gI)).S j e),
          (List.ofFn fAll).getD (gEFlat.length + jWires.length + demSrcChunk.length +
              demDstChunk.length + ((incSupEnds N v₀).idxOf (e, false) * S_max + k.val)) false =
            decide ((se e).1 k = 1) := by
        intro e he_src k
        have hep : (e, false) ∈ incSupEnds N v₀ :=
          (mem_incSupEnds N v₀ (e, false)).mpr (Or.inl ⟨rfl, he_src⟩)
        have hlt_len : (incSupEnds N v₀).idxOf (e, false) * S_max + k.val < supChunk.length := by
          rw [hsup_len]
          have hidx := List.idxOf_lt_length_of_mem hep
          have hk_lt : k.val < S_max := lt_of_lt_of_le k.isLt (hS_max gE j e)
          calc (incSupEnds N v₀).idxOf (e, false) * S_max + k.val
              < (incSupEnds N v₀).idxOf (e, false) * S_max + S_max := Nat.add_lt_add_left hk_lt _
            _ = ((incSupEnds N v₀).idxOf (e, false) + 1) * S_max := by ring
            _ ≤ (incSupEnds N v₀).length * S_max := Nat.mul_le_mul_right S_max hidx
        have hlt_all : gEFlat.length + jWires.length + demSrcChunk.length +
            demDstChunk.length + ((incSupEnds N v₀).idxOf (e, false) * S_max + k.val) <
            allInputs.length := by
          rw [hall_len]; omega
        rw [hall_get _ hlt_all]
        have helem : allInputs[gEFlat.length + jWires.length + demSrcChunk.length +
            demDstChunk.length + ((incSupEnds N v₀).idxOf (e, false) * S_max + k.val)] =
            supChunk[(incSupEnds N v₀).idxOf (e, false) * S_max + k.val] :=
          append5_getElem_5 gEFlat jWires demSrcChunk demDstChunk supChunk _ hlt_len
        rw [helem]
        have hgetD : supChunk.getD ((incSupEnds N v₀).idxOf (e, false) * S_max + k.val) 0 =
            supChunk[(incSupEnds N v₀).idxOf (e, false) * S_max + k.val] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, Option.getD_some]
        rw [← hgetD]
        exact hsS_ok e he_src k
      have hSup_dst : ∀ e, N.supDst e = v₀ → ∀ k : Fin ((T.impl (gE, gI)).S j e),
          (List.ofFn fAll).getD (gEFlat.length + jWires.length + demSrcChunk.length +
              demDstChunk.length + ((incSupEnds N v₀).idxOf (e, true) * S_max + k.val)) false =
            decide ((se e).2 k = 1) := by
        intro e he_dst k
        have hep : (e, true) ∈ incSupEnds N v₀ :=
          (mem_incSupEnds N v₀ (e, true)).mpr (Or.inr ⟨rfl, he_dst⟩)
        have hlt_len : (incSupEnds N v₀).idxOf (e, true) * S_max + k.val < supChunk.length := by
          rw [hsup_len]
          have hidx := List.idxOf_lt_length_of_mem hep
          have hk_lt : k.val < S_max := lt_of_lt_of_le k.isLt (hS_max gE j e)
          calc (incSupEnds N v₀).idxOf (e, true) * S_max + k.val
              < (incSupEnds N v₀).idxOf (e, true) * S_max + S_max := Nat.add_lt_add_left hk_lt _
            _ = ((incSupEnds N v₀).idxOf (e, true) + 1) * S_max := by ring
            _ ≤ (incSupEnds N v₀).length * S_max := Nat.mul_le_mul_right S_max hidx
        have hlt_all : gEFlat.length + jWires.length + demSrcChunk.length +
            demDstChunk.length + ((incSupEnds N v₀).idxOf (e, true) * S_max + k.val) <
            allInputs.length := by
          rw [hall_len]; omega
        rw [hall_get _ hlt_all]
        have helem : allInputs[gEFlat.length + jWires.length + demSrcChunk.length +
            demDstChunk.length + ((incSupEnds N v₀).idxOf (e, true) * S_max + k.val)] =
            supChunk[(incSupEnds N v₀).idxOf (e, true) * S_max + k.val] :=
          append5_getElem_5 gEFlat jWires demSrcChunk demDstChunk supChunk _ hlt_len
        rw [helem]
        have hgetD : supChunk.getD ((incSupEnds N v₀).idxOf (e, true) * S_max + k.val) 0 =
            supChunk[(incSupEnds N v₀).idxOf (e, true) * S_max + k.val] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, Option.getD_some]
        rw [← hgetD]
        exact hsD_ok e he_dst k
      dsimp only [fF, stepFFn]
      rw [hgE_dec, hj_dec, dif_pos hj]
      congr 1; congr 1
      trans (T.impl (gE, gI)).F j v₀ de (fun e =>
        (fun k => if (e, false) ∈ incSupEnds N v₀ then
          if (List.ofFn fAll).getD (gEFlat.length + jWires.length + demSrcChunk.length +
            demDstChunk.length + (incSupEnds N v₀).idxOf (e, false) * S_max + k.val)
            false = true then 1 else 0 else 0,
         fun k => if (e, true) ∈ incSupEnds N v₀ then
          if (List.ofFn fAll).getD (gEFlat.length + jWires.length + demSrcChunk.length +
            demDstChunk.length + (incSupEnds N v₀).idxOf (e, true) * S_max + k.val)
            false = true then 1 else 0 else 0))
      · apply (T.impl (gE, gI)).localDem
        · intro i hi; funext k
          have hmem_i := (mem_incDemSrc N v₀ i).mpr hi
          rw [if_pos hmem_i, Nat.add_assoc (gEFlat.length + jWires.length), hDS_get i hmem_i k]
          have hz2 : ∀ z : ZMod 2, (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by decide
          exact hz2 _
        · intro i hi; funext k
          have hmem_i := (mem_incDemDst N v₀ i).mpr hi
          rw [if_pos hmem_i,
            Nat.add_assoc (gEFlat.length + jWires.length + demSrcChunk.length),
            hDD_get i hmem_i k]
          have hz2 : ∀ z : ZMod 2, (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by decide
          exact hz2 _
      · apply (T.impl (gE, gI)).localSup
        · intro e he; funext k
          have hmem_e := (mem_incSupEnds N v₀ (e, false)).mpr (Or.inl ⟨rfl, he⟩)
          dsimp only
          rw [if_pos hmem_e,
            Nat.add_assoc (gEFlat.length + jWires.length + demSrcChunk.length +
              demDstChunk.length),
            hSup_src e he k]
          have hz2 : ∀ z : ZMod 2, (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by decide
          exact hz2 _
        · intro e he; funext k
          have hmem_e := (mem_incSupEnds N v₀ (e, true)).mpr (Or.inr ⟨rfl, he⟩)
          dsimp only
          rw [if_pos hmem_e,
            Nat.add_assoc (gEFlat.length + jWires.length + demSrcChunk.length +
              demDstChunk.length),
            hSup_dst e he k]
          have hz2 : ∀ z : ZMod 2, (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by decide
          exact hz2 _

private lemma buildZeroSlots_wf_out (n₀ L : ℕ) :
    ∀ (m : ℕ) (gs : List TermGate),
      GatesWF n₀ gs → 0 < nextW n₀ gs →
      let res := buildZeroSlots n₀ L m gs
      GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧ ∀ s ∈ res.2, s.WF (nextW n₀ res.1) L
  | 0, gs, hwf, _ => ⟨hwf, le_refl _, fun _ h => by cases h⟩
  | m + 1, gs, hwf, h0 => by
    dsimp only [buildZeroSlots]
    have h1 := buildZeroSlots_wf_out n₀ L m gs hwf h0
    set r1 := buildZeroSlots n₀ L m gs
    have hn1 : nextW n₀ gs ≤ nextW n₀ r1.1 := Nat.add_le_add_left h1.2.1 n₀
    have h01 : 0 < nextW n₀ r1.1 := lt_of_lt_of_le h0 hn1
    have hF := mkConst_wf h1.1 h01 false
    set rF := mkConst n₀ r1.1 false
    have hn2 : nextW n₀ r1.1 ≤ nextW n₀ rF.1 := by simp [rF, mkConst, emitGate, nextW]
    have h02 : 0 < nextW n₀ rF.1 := lt_of_lt_of_le h01 hn2
    have hZ := constNatWires_wf_out n₀ L 0 rF.1 hF h02
    set rZ := constNatWires n₀ rF.1 L 0
    have hl12 : r1.1.length ≤ rF.1.length := by simp [rF, mkConst, emitGate]
    have hn_all : nextW n₀ r1.1 ≤ nextW n₀ rZ.1 :=
      le_trans hn2 (Nat.add_le_add_left hZ.2.1 n₀)
    have hF_lt : rF.2 < nextW n₀ rZ.1 := by
      have : rF.2 < nextW n₀ rF.1 := by simp [rF, mkConst, emitGate, nextW]
      exact lt_of_lt_of_le this (Nat.add_le_add_left hZ.2.1 n₀)
    have hZ_len : rZ.2.length = L := by
      have hd : ∀ (b val : ℕ) (g : List TermGate), (constNatWires n₀ g b val).2.length = b := by
        intro b val g; induction b generalizing val g with
        | zero => rfl
        | succ b ih => simp [constNatWires, ih]
      exact hd L 0 rF.1
    refine ⟨hZ.1, le_trans h1.2.1 (le_trans hl12 hZ.2.1), fun s hs => ?_⟩
    rcases List.mem_append.mp hs with hs1 | hs2
    · exact (h1.2.2 s hs1).mono hn_all
    · rw [List.mem_singleton.mp hs2]; exact ⟨hF_lt, hZ_len, hZ.2.2, hF_lt⟩

private lemma buildZeroSlots_spec (n₀ L : ℕ) :
    ∀ (m : ℕ) {gs : List TermGate} {init : List Bool} {env : ℕ → Bool},
      EnvMatches n₀ gs init env → 0 < nextW n₀ gs →
      let res := buildZeroSlots n₀ L m gs
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length = gs.length + m * (L + 1) ∧
        res.2.length = m ∧
        (∀ s ∈ res.2, s.WF (nextW n₀ res.1) L) ∧
        ∀ s ∈ res.2, env' s.act = false
  | 0, gs, _, env, hm, _ =>
    ⟨env, wireExt_refl hm, by simp [buildZeroSlots], rfl,
      fun _ h => by simp [buildZeroSlots] at h,
      fun _ h => by simp [buildZeroSlots] at h⟩
  | m + 1, gs, init, env, hm, h0 => by
    dsimp only [buildZeroSlots]
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ := buildZeroSlots_spec n₀ L m hm h0
    set r1 := buildZeroSlots n₀ L m gs
    have h01 : 0 < nextW n₀ r1.1 := lt_of_lt_of_le h0 (Nat.add_le_add_left hx1.2.1 n₀)
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ := mkConst_spec hx1.1 h01 false
    set rF := mkConst n₀ r1.1 false
    have h02 : 0 < nextW n₀ rF.1 := lt_of_lt_of_le h01 (Nat.add_le_add_left hx2.2.1 n₀)
    obtain ⟨e3, hx3, hl3, hlen3, hw3, he3⟩ := constNatWires_spec hx2.1 h02 L 0
    set rZ := constNatWires n₀ rF.1 L 0
    have hx23 := wireExt_trans hx2 hx3
    have hF_lt : rF.2 < nextW n₀ rZ.1 := lt_of_lt_of_le hw2 (Nat.add_le_add_left hx3.2.1 n₀)
    refine ⟨e3, wireExt_trans hx1 hx23, ?_, by simp [hlen1], fun s hs => ?_, fun s hs => ?_⟩
    · have : (m + 1) * (L + 1) = m * (L + 1) + (L + 1) := by ring
      omega
    · rcases List.mem_append.mp hs with hs1 | hs2
      · exact (hw1 s hs1).mono (Nat.add_le_add_left hx23.2.1 n₀)
      · rw [List.mem_singleton.mp hs2]; exact ⟨hF_lt, hlen3, hw3, hF_lt⟩
    · rcases List.mem_append.mp hs with hs1 | hs2
      · rw [hx23.2.2 _ (hw1 s hs1).1, he1 s hs1]
      · rw [List.mem_singleton.mp hs2]; dsimp only; rw [hx3.2.2 _ hw2, he2]

private lemma bitsToNat_inj : ∀ (as bs : List Bool), as.length = bs.length →
    (bitsToNat as = bitsToNat bs ↔ as = bs)
  | [], [], _ => by simp
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := Nat.succ.inj h
    simp only [bitsToNat, List.cons.injEq]
    have ih := bitsToNat_inj as bs hlen
    cases a <;> cases b <;> simp <;> omega

private lemma checkCompactSlots_wf_out (n₀ : ℕ) (outSlots : List CompactSlot)
    (targetWires : List ℕ) (L : ℕ) :
    ∀ (u : ℕ) (gs : List TermGate),
      GatesWF n₀ gs → 0 < nextW n₀ gs →
      (∀ s ∈ outSlots, s.WF (nextW n₀ gs) L) →
      (∀ w ∈ targetWires, w < nextW n₀ gs) →
      u ≤ outSlots.length → u ≤ targetWires.length →
      let res := checkCompactSlots n₀ outSlots targetWires u gs
      GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧
        ∀ w ∈ res.2, w < nextW n₀ res.1
  | 0, gs, hwf, _, _, _, _, _ => ⟨hwf, le_refl _, fun _ h => by cases h⟩
  | u + 1, gs, hwf, h0, hout, htarg, hu, huT => by
    dsimp only [checkCompactSlots]
    have hsub := checkCompactSlots_wf_out n₀ outSlots targetWires L u gs hwf h0 hout htarg
      (by omega) (by omega)
    set sub := checkCompactSlots n₀ outSlots targetWires u gs
    have hn1 : nextW n₀ gs ≤ nextW n₀ sub.1 := Nat.add_le_add_left hsub.2.1 n₀
    have h01 : 0 < nextW n₀ sub.1 := lt_of_lt_of_le h0 hn1
    have hout_u : (outSlots.getD u ⟨0, [], 0⟩).WF (nextW n₀ gs) L := by
      simp only [List.getD, List.getElem?_eq_getElem (by omega : u < outSlots.length)]
      exact hout _ (List.getElem_mem _)
    have htarg_u : targetWires.getD u 0 < nextW n₀ gs := by
      simp only [List.getD, List.getElem?_eq_getElem (by omega : u < targetWires.length)]
      exact htarg _ (List.getElem_mem _)
    have hEq := mkEq1_wf hsub.1 (lt_of_lt_of_le hout_u.2.2.2 hn1) (lt_of_lt_of_le htarg_u hn1)
    set rEq := mkEq1 n₀ sub.1 (outSlots.getD u ⟨0, [], 0⟩).val (targetWires.getD u 0)
    have hn2 : nextW n₀ sub.1 ≤ nextW n₀ rEq.1 := by simp [rEq, mkEq1, emitGate, nextW]
    have hEq_lt : rEq.2 < nextW n₀ rEq.1 := by simp [rEq, mkEq1, emitGate, nextW]
    have hBoth := mkAnd_wf hEq (lt_of_lt_of_le hout_u.1 (le_trans hn1 hn2)) hEq_lt
    set rBoth := mkAnd n₀ rEq.1 (outSlots.getD u ⟨0, [], 0⟩).act rEq.2
    have hlen_12 : sub.1.length ≤ rEq.1.length := by simp [rEq, mkEq1, emitGate]
    have hlen_23 : rEq.1.length ≤ rBoth.1.length := by simp [rBoth, mkAnd, emitGate]
    have hn23 : nextW n₀ sub.1 ≤ nextW n₀ rBoth.1 :=
      Nat.add_le_add_left (le_trans hlen_12 hlen_23) n₀
    have hw_last : rBoth.2 < nextW n₀ rBoth.1 := by simp [rBoth, mkAnd, emitGate, nextW]
    refine ⟨hBoth, le_trans hsub.2.1 (le_trans hlen_12 hlen_23), fun w hw => ?_⟩
    rcases List.mem_append.mp hw with hw1 | hw2
    · exact lt_of_lt_of_le (hsub.2.2 w hw1) hn23
    · rw [List.mem_singleton.mp hw2]; exact hw_last

private lemma checkCompactSlots_spec (n₀ : ℕ) (outSlots : List CompactSlot)
    (targetWires : List ℕ) (L : ℕ) {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (hout : ∀ s ∈ outSlots, s.WF (nextW n₀ gs) L)
    (htarg : ∀ w ∈ targetWires, w < nextW n₀ gs) :
    ∀ (u : ℕ), u ≤ outSlots.length → u ≤ targetWires.length →
      let res := checkCompactSlots n₀ outSlots targetWires u gs
      ∃ env', WireExt n₀ gs init env res.1 env' ∧
        res.1.length = gs.length + 2 * u ∧
        res.2.length = u ∧
        (∀ w ∈ res.2, w < nextW n₀ res.1) ∧
        ((res.2.map env').all id = true ↔
          ∀ k < u, let out := outSlots.getD k ⟨0, [], 0⟩
            env out.act = true ∧ env out.val = env (targetWires.getD k 0))
  | 0, _, _ =>
    ⟨env, wireExt_refl hm, by simp [checkCompactSlots], rfl,
      fun _ h => by simp [checkCompactSlots] at h,
      ⟨fun _ k hk => by omega, fun _ => rfl⟩⟩
  | u + 1, hu, huT => by
    dsimp only [checkCompactSlots]
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ :=
      checkCompactSlots_spec n₀ outSlots targetWires L hm h0 hout htarg u
        (by omega) (by omega)
    set sub := checkCompactSlots n₀ outSlots targetWires u gs
    have hn1 : nextW n₀ gs ≤ nextW n₀ sub.1 := Nat.add_le_add_left hx1.2.1 n₀
    have hout_u : (outSlots.getD u ⟨0, [], 0⟩).WF (nextW n₀ gs) L := by
      simp only [List.getD, List.getElem?_eq_getElem (by omega : u < outSlots.length)]
      exact hout _ (List.getElem_mem _)
    have htarg_u : targetWires.getD u 0 < nextW n₀ gs := by
      simp only [List.getD, List.getElem?_eq_getElem (by omega : u < targetWires.length)]
      exact htarg _ (List.getElem_mem _)
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ :=
      mkEq1_spec hx1.1 (lt_of_lt_of_le hout_u.2.2.2 hn1) (lt_of_lt_of_le htarg_u hn1)
    set rEq := mkEq1 n₀ sub.1 (outSlots.getD u ⟨0, [], 0⟩).val (targetWires.getD u 0)
    have hn12 : nextW n₀ sub.1 ≤ nextW n₀ rEq.1 := Nat.add_le_add_left hx2.2.1 n₀
    have hx12 := wireExt_trans hx1 hx2
    obtain ⟨e3, hx3, hl3, hw3, he3⟩ :=
      mkAnd_spec hx2.1 (lt_of_lt_of_le hout_u.1 (le_trans hn1 hn12)) hw2
    set rBoth := mkAnd n₀ rEq.1 (outSlots.getD u ⟨0, [], 0⟩).act rEq.2
    have hx23 := wireExt_trans hx2 hx3
    have hx13 := wireExt_trans hx1 hx23
    refine ⟨e3, hx13, by omega, by simp [hlen1], ?_, ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hw' | hw'
      · exact lt_of_lt_of_le (hw1 w hw') (Nat.add_le_add_left hx23.2.1 n₀)
      · rw [List.mem_singleton.mp hw']; exact hw3
    · rw [List.map_append, List.map_singleton, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, id_eq, wireExt_map_eval hx23 hw1, Bool.and_eq_true, he1, he3,
        hx2.2.2 _ (lt_of_lt_of_le hout_u.1 hn1), hx1.2.2 _ hout_u.1, he2,
        hx1.2.2 _ hout_u.2.2.2, hx1.2.2 _ htarg_u, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hprev, hact_u, hval_u⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hprev k hlt
        · exact ⟨hact_u, hval_u⟩
      · intro hall
        exact ⟨fun k hk => hall k (by omega), hall u (Nat.lt_succ_self _)⟩

private lemma compactCheckStream_wf_out (n₀ L targetLen : ℕ) (gs : List TermGate)
    (slots : List CompactSlot) (finalOff targetWires : List ℕ)
    (hwf : GatesWF n₀ gs) (h0 : 0 < nextW n₀ gs)
    (hslots_le : slots.length ≤ 2 ^ L) (htarg_le : targetLen ≤ 2 ^ L)
    (htarg_len : targetWires.length = targetLen)
    (hslots_wf : ∀ s ∈ slots, s.WF (nextW n₀ gs) L)
    (hfinal : ∀ w ∈ finalOff, w < nextW n₀ gs)
    (htarg : ∀ w ∈ targetWires, w < nextW n₀ gs) :
    let res := compactCheckStream n₀ L targetLen gs slots finalOff targetWires
    GatesWF n₀ res.1 ∧ gs.length ≤ res.1.length ∧ res.2 < nextW n₀ res.1 := by
  dsimp only [compactCheckStream]
  have hPad := buildZeroSlots_wf_out n₀ L (2 ^ L - slots.length) gs hwf h0
  set rPad := buildZeroSlots n₀ L (2 ^ L - slots.length) gs
  have hn1 : nextW n₀ gs ≤ nextW n₀ rPad.1 := Nat.add_le_add_left hPad.2.1 n₀
  have h01 : 0 < nextW n₀ rPad.1 := lt_of_lt_of_le h0 hn1
  set padded := (slots ++ rPad.2).take (2 ^ L)
  have hpad_len : padded.length = 2 ^ L := by
    have hz : ∀ m g, (buildZeroSlots n₀ L m g).2.length = m := fun m => by
      induction m with
      | zero => intro g; rfl
      | succ m ih => intro g; simp [buildZeroSlots, ih]
    have hlen_app : (slots ++ rPad.2).length = 2 ^ L := by
      rw [List.length_append, hz]
      omega
    dsimp only [padded]
    rw [List.length_take, hlen_app, min_self]
  have hpad_wf : ∀ s ∈ padded, s.WF (nextW n₀ rPad.1) L := by
    intro s hs
    have hmem := List.mem_of_mem_take hs
    rcases List.mem_append.mp hmem with h1 | h2
    · exact (hslots_wf s h1).mono hn1
    · exact hPad.2.2 s h2
  have hRc := radixCompactRec_wf_out n₀ L L 0 (zero_add L) rPad.1 padded hPad.1 hpad_len hpad_wf
  set rRc := radixCompact n₀ L rPad.1 padded
  have hn2 : nextW n₀ rPad.1 ≤ nextW n₀ rRc.1 := Nat.add_le_add_left hRc.2.1 n₀
  have h02 : 0 < nextW n₀ rRc.1 := lt_of_lt_of_le h01 hn2
  have hT := constNatWires_wf_out n₀ L targetLen rRc.1 hRc.1 h02
  set rTargetLen := constNatWires n₀ rRc.1 L targetLen
  have hn3 : nextW n₀ rRc.1 ≤ nextW n₀ rTargetLen.1 := Nat.add_le_add_left hT.2.1 n₀
  have h03 : 0 < nextW n₀ rTargetLen.1 := lt_of_lt_of_le h02 hn3
  have hn_all3 : nextW n₀ gs ≤ nextW n₀ rTargetLen.1 := le_trans hn1 (le_trans hn2 hn3)
  have hEq1 := eqVecAux_wf_out n₀ finalOff rTargetLen.2 rTargetLen.1 hT.1
    (fun w hw => lt_of_lt_of_le (hfinal w hw) hn_all3) hT.2.2
  have h0a : 0 < nextW n₀ (eqVecAux n₀ rTargetLen.1 finalOff rTargetLen.2).1 :=
    lt_of_lt_of_le h03 (Nat.add_le_add_left hEq1.2.1 n₀)
  have hEq2 := andWireList_wf_out n₀ _ _ hEq1.1 h0a hEq1.2.2
  set rEqLen := eqVecWires n₀ rTargetLen.1 finalOff rTargetLen.2
  have hEqLen_len : rTargetLen.1.length ≤ rEqLen.1.length := le_trans hEq1.2.1 hEq2.2.1
  have hn4 : nextW n₀ rTargetLen.1 ≤ nextW n₀ rEqLen.1 := Nat.add_le_add_left hEqLen_len n₀
  have h04 : 0 < nextW n₀ rEqLen.1 := lt_of_lt_of_le h03 hn4
  have hn_all4 : nextW n₀ gs ≤ nextW n₀ rEqLen.1 := le_trans hn_all3 hn4
  have hn_rc4 : nextW n₀ rRc.1 ≤ nextW n₀ rEqLen.1 := le_trans hn3 hn4
  have hChecks := checkCompactSlots_wf_out n₀ rRc.2 targetWires L targetLen rEqLen.1
    hEq2.1 h04 (fun s hs => (hRc.2.2.2.2 s hs).mono hn_rc4)
    (fun w hw => lt_of_lt_of_le (htarg w hw) hn_all4)
    (by dsimp only [rRc, radixCompact]; rw [hRc.2.2.2.1]; exact htarg_le) (by omega)
  set rChecks := checkCompactSlots n₀ rRc.2 targetWires targetLen rEqLen.1
  have hn5 : nextW n₀ rEqLen.1 ≤ nextW n₀ rChecks.1 := Nat.add_le_add_left hChecks.2.1 n₀
  have h05 : 0 < nextW n₀ rChecks.1 := lt_of_lt_of_le h04 hn5
  have hAll := andWireList_wf_out n₀ rChecks.2 rChecks.1 hChecks.1 h05 hChecks.2.2
  set rAll := andWireList n₀ rChecks.1 rChecks.2
  have hAnd := mkAnd_wf hAll.1
    (lt_of_lt_of_le hEq2.2.2 (Nat.add_le_add_left (le_trans hChecks.2.1 hAll.2.1) n₀))
    hAll.2.2
  refine ⟨hAnd, le_trans hPad.2.1 (le_trans hRc.2.1 (le_trans hT.2.1
    (le_trans hEqLen_len (le_trans hChecks.2.1 (le_trans hAll.2.1 ?_))))), ?_⟩
  · simp [mkAnd, emitGate]
  · simp [mkAnd, emitGate, nextW]

private lemma compactCheckStream_spec (n₀ L targetLen : ℕ)
    {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (slots : List CompactSlot) (finalOff targetWires : List ℕ)
    (hslots_le : slots.length ≤ 2 ^ L) (htarg_lt : targetLen < 2 ^ L)
    (hfinal_len : finalOff.length = L) (htarg_len : targetWires.length = targetLen)
    (hslots_wf : ∀ s ∈ slots, s.WF (nextW n₀ gs) L)
    (hfinal_lt : ∀ w ∈ finalOff, w < nextW n₀ gs)
    (htarg_lt_w : ∀ w ∈ targetWires, w < nextW n₀ gs)
    (act : ℕ → Prop) (dest : ℕ → ℕ) (val : ℕ → Bool)
    (hslot_spec : ∀ (m : ℕ), m < 2 ^ L →
      (m < slots.length →
        let s := slots.getD m ⟨0, [], 0⟩
        (env s.act = true ↔ act m) ∧
        (act m → bitsToNat (s.dest.map env) = dest m ∧ env s.val = val m)) ∧
      (slots.length ≤ m → ¬ act m))
    (hmono : ∀ m₁ m₂, m₁ < m₂ → m₁ < 2 ^ L → m₂ < 2 ^ L → act m₁ → act m₂ →
      dest m₁ < dest m₂ ∧ dest m₂ - dest m₁ ≤ m₂ - m₁)
    (hdest_lt : ∀ m, m < 2 ^ L → act m → dest m < 2 ^ L) :
    let res := compactCheckStream n₀ L targetLen gs slots finalOff targetWires
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length ≤ gs.length + (2 ^ L - slots.length) * (L + 1) +
        L * (2 ^ L * (4 * L + 9)) + L + (2 * L + 1) + 2 * targetLen + (targetLen + 1) + 1 ∧
      res.2 < nextW n₀ res.1 ∧
      (env' res.2 = true ↔
        bitsToNat (finalOff.map env) = targetLen ∧
        ∀ u < targetLen, ∃ m < slots.length,
          act m ∧ dest m = u ∧ val m = env (targetWires.getD u 0)) := by
  dsimp only [compactCheckStream]
  obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ :=
    buildZeroSlots_spec n₀ L (2 ^ L - slots.length) hm h0
  set rPad := buildZeroSlots n₀ L (2 ^ L - slots.length) gs
  have hn1 : nextW n₀ gs ≤ nextW n₀ rPad.1 := Nat.add_le_add_left hx1.2.1 n₀
  have h01 : 0 < nextW n₀ rPad.1 := lt_of_lt_of_le h0 hn1
  set padded := (slots ++ rPad.2).take (2 ^ L)
  have hpad_len : padded.length = 2 ^ L := by
    simp only [padded, List.length_take, List.length_append, hlen1]; omega
  have hpad_wf : ∀ s ∈ padded, s.WF (nextW n₀ rPad.1) L := by
    intro s hs
    rcases List.mem_append.mp (List.mem_of_mem_take hs) with h1 | h2
    · exact (hslots_wf s h1).mono hn1
    · exact hw1 s h2
  have hpad_spec : ∀ (m : ℕ) (_hm : m < 2 ^ L),
      let s := padded.getD m ⟨0, [], 0⟩
      (e1 s.act = true ↔ act m) ∧
      (act m → bitsToNat (s.dest.map e1) = dest m ∧ e1 s.val = val m) := by
    intro m hmL
    have hm_pad : m < padded.length := by rw [hpad_len]; exact hmL
    have hget_pad : padded.getD m ⟨0, [], 0⟩ = (slots ++ rPad.2).getD m ⟨0, [], 0⟩ := by
      simp only [padded, List.getD, List.getElem?_take, hmL, ↓reduceIte]
    by_cases hms : m < slots.length
    · have hget_s : padded.getD m ⟨0, [], 0⟩ = slots.getD m ⟨0, [], 0⟩ := by
        rw [hget_pad]
        simp only [List.getD, List.getElem?_append_left hms]
      have hswf := hslots_wf (slots.getD m ⟨0, [], 0⟩) (by
        simp only [List.getD, List.getElem?_eq_getElem hms]
        exact List.getElem_mem hms)
      dsimp only
      rw [hget_s, hx1.2.2 _ hswf.1, wireExt_map_eval hx1 hswf.2.2.1, hx1.2.2 _ hswf.2.2.2]
      exact (hslot_spec m hmL).1 hms
    · have hge : slots.length ≤ m := Nat.le_of_not_lt hms
      have hnot_act : ¬ act m := (hslot_spec m hmL).2 hge
      have hidx_r : m - slots.length < rPad.2.length := by rw [hlen1]; omega
      have hget_r : padded.getD m ⟨0, [], 0⟩ = rPad.2.getD (m - slots.length) ⟨0, [], 0⟩ := by
        rw [hget_pad]
        simp only [List.getD, List.getElem?_append_right hge]
      have hact_f : e1 (padded.getD m ⟨0, [], 0⟩).act = false := by
        rw [hget_r]
        apply he1
        simp only [List.getD, List.getElem?_eq_getElem hidx_r]
        exact List.getElem_mem hidx_r
      constructor
      · constructor
        · intro ht; rw [hact_f] at ht; cases ht
        · intro ha; exact absurd ha hnot_act
      · intro ha; exact absurd ha hnot_act
  obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ :=
    radixCompact_spec hx1.1 L padded hpad_len hpad_wf act dest val hpad_spec hmono hdest_lt
  set rRc := radixCompact n₀ L rPad.1 padded
  have hx12 := wireExt_trans hx1 hx2
  have hn2 : nextW n₀ gs ≤ nextW n₀ rRc.1 := Nat.add_le_add_left hx12.2.1 n₀
  have h02 : 0 < nextW n₀ rRc.1 := lt_of_lt_of_le h0 hn2
  obtain ⟨e3, hx3, hl3, hlen3, hw3, he3⟩ := constNatWires_spec hx2.1 h02 L targetLen
  rw [Nat.mod_eq_of_lt htarg_lt] at he3
  set rTargetLen := constNatWires n₀ rRc.1 L targetLen
  have hx13 := wireExt_trans hx12 hx3
  have hn3 : nextW n₀ gs ≤ nextW n₀ rTargetLen.1 := Nat.add_le_add_left hx13.2.1 n₀
  have h03 : 0 < nextW n₀ rTargetLen.1 := lt_of_lt_of_le h0 hn3
  obtain ⟨e4, hx4, hl4, hw4, he4⟩ :=
    eqVecWires_spec hx3.1 h03 finalOff rTargetLen.2 (by rw [hfinal_len, hlen3])
      (fun w hw => lt_of_lt_of_le (hfinal_lt w hw) hn3) hw3
  set rEqLen := eqVecWires n₀ rTargetLen.1 finalOff rTargetLen.2
  have hx14 := wireExt_trans hx13 hx4
  have hn4 : nextW n₀ gs ≤ nextW n₀ rEqLen.1 := Nat.add_le_add_left hx14.2.1 n₀
  have h04 : 0 < nextW n₀ rEqLen.1 := lt_of_lt_of_le h0 hn4
  have hx34 := wireExt_trans hx3 hx4
  have hrc_wf4 : ∀ s ∈ rRc.2, s.WF (nextW n₀ rEqLen.1) L :=
    fun s hs => (hw2 s hs).mono (Nat.add_le_add_left hx34.2.1 n₀)
  obtain ⟨e5, hx5, hl5, hlen5, hw5, he5⟩ :=
    checkCompactSlots_spec n₀ rRc.2 targetWires L hx4.1 h04 hrc_wf4
      (fun w hw => lt_of_lt_of_le (htarg_lt_w w hw) hn4) targetLen
      (by rw [hlen2]; exact htarg_lt.le) (by rw [htarg_len])
  set rChecks := checkCompactSlots n₀ rRc.2 targetWires targetLen rEqLen.1
  have hx15 := wireExt_trans hx14 hx5
  have h05 : 0 < nextW n₀ rChecks.1 := lt_of_lt_of_le h04 (Nat.add_le_add_left hx5.2.1 n₀)
  obtain ⟨e6, hx6, hl6, hw6, he6⟩ := andWireList_spec hx5.1 h05 rChecks.2 hw5
  set rAll := andWireList n₀ rChecks.1 rChecks.2
  have hx56 := wireExt_trans hx5 hx6
  have hx16 := wireExt_trans hx15 hx6
  obtain ⟨e7, hx7, hl7, hw7, he7⟩ :=
    mkAnd_spec hx6.1 (lt_of_lt_of_le hw4 (Nat.add_le_add_left hx56.2.1 n₀)) hw6
  refine ⟨e7, wireExt_trans hx16 hx7, ?_, hw7, ?_⟩
  · rw [hfinal_len] at hl4
    rw [hlen5] at hl6
    omega
  · rw [he7, Bool.and_eq_true, hx56.2.2 _ hw4, he4, he6]
    have hlen_iff : decide (finalOff.map e3 = rTargetLen.2.map e3) = true ↔
        bitsToNat (finalOff.map env) = targetLen := by
      rw [decide_eq_true_iff, wireExt_map_eval hx13 hfinal_lt,
        ← bitsToNat_inj (finalOff.map env) (rTargetLen.2.map e3) (by simp [hfinal_len, hlen3]),
        he3]
    rw [hlen_iff, he5]
    constructor
    · rintro ⟨hfl, hu⟩
      refine ⟨hfl, fun u hu_lt => ?_⟩
      obtain ⟨hact_u, hval_u⟩ := hu u hu_lt
      have huL : u < 2 ^ L := lt_trans hu_lt htarg_lt
      have hrc_u := he2 u huL
      have hrc_wf_u := hw2 (rRc.2.getD u ⟨0, [], 0⟩) (by
        simp only [List.getD, List.getElem?_eq_getElem (by rw [hlen2]; exact huL)]
        exact List.getElem_mem _)
      have hx34_u := hx34.2.2 _ hrc_wf_u.1
      have hx34_v := hx34.2.2 _ hrc_wf_u.2.2.2
      rw [hx34_u] at hact_u
      obtain ⟨m, hmL, ham, hdm⟩ := hrc_u.1.mp hact_u
      have hms : m < slots.length := by
        by_contra hge
        exact (hslot_spec m hmL).2 (Nat.le_of_not_lt hge) ham
      refine ⟨m, hms, ham, hdm, ?_⟩
      have hvm := (hrc_u.2 m hmL ham hdm).2
      have htu : targetWires.getD u 0 ∈ targetWires := by
        simp only [List.getD, List.getElem?_eq_getElem (by omega : u < targetWires.length)]
        exact List.getElem_mem _
      rw [hx34_v, hx14.2.2 _ (htarg_lt_w _ htu)] at hval_u
      rw [← hvm, hval_u]
    · rintro ⟨hfl, hu⟩
      refine ⟨hfl, fun u hu_lt => ?_⟩
      obtain ⟨m, hms, ham, hdm, hvm⟩ := hu u hu_lt
      have huL : u < 2 ^ L := lt_trans hu_lt htarg_lt
      have hmL : m < 2 ^ L := lt_of_lt_of_le hms hslots_le
      have hrc_u := he2 u huL
      have hrc_wf_u := hw2 (rRc.2.getD u ⟨0, [], 0⟩) (by
        simp only [List.getD, List.getElem?_eq_getElem (by rw [hlen2]; exact huL)]
        exact List.getElem_mem _)
      have hx34_u := hx34.2.2 _ hrc_wf_u.1
      have hx34_v := hx34.2.2 _ hrc_wf_u.2.2.2
      have htu : targetWires.getD u 0 ∈ targetWires := by
        simp only [List.getD, List.getElem?_eq_getElem (by omega : u < targetWires.length)]
        exact List.getElem_mem _
      dsimp only
      rw [hx34_u, hx34_v, hx14.2.2 _ (htarg_lt_w _ htu)]
      exact ⟨hrc_u.1.mpr ⟨m, hmL, ham, hdm⟩, by rw [(hrc_u.2 m hmL ham hdm).2, hvm]⟩

/-! ##### `S1Params`, step slot builders, loop state, and `buildS1LeafCircuit` -/

private structure S1Params (N : WireNetworkSpec) {H' : ℝ} (T : RatS1Template N H') where
  b_KE : ℕ
  s_max : ℕ
  S_max : ℕ
  b_s : ℕ
  b_S : ℕ
  d_max : ℕ
  cardMax : ℕ
  b_j : ℕ
  hbKE : T.KE ≤ 2 ^ b_KE
  hs_max : ∀ gE gI j, T.s (gE, gI) j ≤ s_max
  hS_max : ∀ gE gI j e, (T.impl (gE, gI)).S j e ≤ S_max
  hbs : s_max < 2 ^ b_s
  hbS : S_max < 2 ^ b_S
  hd_max : ∀ gI i, T.d_vec gI i ≤ d_max
  hcard : ∀ gE gI, Fintype.card ((T.impl (gE, gI)).ι) ≤ cardMax
  hcard_lt : cardMax < 2 ^ b_j
  hbj_pos : 0 < b_j

private noncomputable def mkS1Params (N : WireNetworkSpec) {H' : ℝ}
    (T : RatS1Template N H') : S1Params N T :=
  let s_max := Finset.univ.sup fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
    Finset.univ.sup fun j : (T.impl p).ι => T.s p j
  let S_max := Finset.univ.sup fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
    Finset.univ.sup fun j : (T.impl p).ι => Finset.univ.sup fun e : N.E => (T.impl p).S j e
  let d_max := Finset.univ.sup fun gI : N.I → Fin T.KI =>
    Finset.univ.sup fun i : N.I => T.d_vec gI i
  let cardMax := Finset.univ.sup fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
    Fintype.card ((T.impl p).ι)
  { b_KE := Nat.clog 2 T.KE + 1
    s_max := s_max
    S_max := S_max
    b_s := Nat.clog 2 (s_max + 1) + 1
    b_S := Nat.clog 2 (S_max + 1) + 1
    d_max := d_max
    cardMax := cardMax
    b_j := Nat.clog 2 (cardMax + 1) + 1
    hbKE := le_trans (Nat.le_pow_clog (by decide) T.KE)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    hs_max := fun gE gI j => le_trans
      (Finset.le_sup (f := fun j => T.s (gE, gI) j) (Finset.mem_univ j))
      (Finset.le_sup (f := fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
        Finset.univ.sup fun j => T.s p j) (Finset.mem_univ (gE, gI)))
    hS_max := fun gE gI j e => le_trans
      (Finset.le_sup (f := fun e => (T.impl (gE, gI)).S j e) (Finset.mem_univ e))
      (le_trans
        (Finset.le_sup (f := fun j => Finset.univ.sup fun e => (T.impl (gE, gI)).S j e)
          (Finset.mem_univ j))
        (Finset.le_sup (f := fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
          Finset.univ.sup fun j => Finset.univ.sup fun e => (T.impl p).S j e)
          (Finset.mem_univ (gE, gI))))
    hbs := nat_lt_two_pow_clog_succ _
    hbS := nat_lt_two_pow_clog_succ _
    hd_max := fun gI i => le_trans
      (Finset.le_sup (f := fun i => T.d_vec gI i) (Finset.mem_univ i))
      (Finset.le_sup (f := fun gI : N.I → Fin T.KI => Finset.univ.sup fun i => T.d_vec gI i)
        (Finset.mem_univ gI))
    hcard := fun gE gI =>
      Finset.le_sup (f := fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
        Fintype.card ((T.impl p).ι)) (Finset.mem_univ (gE, gI))
    hcard_lt := nat_lt_two_pow_clog_succ _
    hbj_pos := Nat.succ_pos _ }

private lemma evalTermGates_getLastD_of_envMatches {n₀ : ℕ} {gs : List TermGate}
    {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (hgs : 0 < gs.length) :
    (evalTermGates gs init).getLastD false = env (n₀ + gs.length - 1) := by
  have hlen : (evalTermGates gs init).length = n₀ + gs.length := by
    rw [evalTermGates_length, hm.1]
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have hlt : (evalTermGates gs init).length - 1 < n₀ + gs.length := by omega
  have hget := hm.2 ((evalTermGates gs init).length - 1) hlt
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hget
  simpa [hlen] using hget

private lemma parity_eq_of_unique_witness (c : TermCircuit) (xIn : Fin c.numIn → Bool)
    (h : (∃ z₀ : Fin c.numHid → Bool, ∀ z, c.eval xIn z = true ↔ z = z₀) ∨
      (∀ z : Fin c.numHid → Bool, c.eval xIn z = false)) :
    c.parity xIn = if ∃ z₀ : Fin c.numHid → Bool, c.eval xIn z₀ = true then 1 else 0 := by
  dsimp only [TermCircuit.parity]
  rcases h with ⟨z₀, hz⟩ | hzero
  · have hex : ∃ z₀ : Fin c.numHid → Bool, c.eval xIn z₀ = true := ⟨z₀, (hz z₀).mpr rfl⟩
    rw [if_pos hex]
    rw [Finset.sum_eq_single z₀]
    · simp [(hz z₀).mpr rfl]
    · intro b _ hne
      have hb : c.eval xIn b = false := Bool.eq_false_iff.mpr fun ht => hne ((hz b).mp ht)
      simp [hb]
    · intro hmem; exact absurd (Finset.mem_univ z₀) hmem
  · have hnex : ¬ ∃ z₀ : Fin c.numHid → Bool, c.eval xIn z₀ = true := by
      rintro ⟨z₀, hz₀⟩; simp [hzero z₀] at hz₀
    rw [if_neg hnex]
    simp [hzero]

private lemma clog_mul_add_le (A B x : ℕ) :
    Nat.clog 2 (A * x + B) ≤ Nat.clog 2 (A + B + 1) + Nat.clog 2 (x + 1) := by
  have hmul : A * x + B ≤ (A + B + 1) * (x + 1) := by
    calc A * x + B ≤ A * (x + 1) + B * (x + 1) := by
          apply Nat.add_le_add (Nat.mul_le_mul_left A (Nat.le_succ x))
          exact Nat.le_mul_of_pos_right B (Nat.succ_pos x)
      _ = (A + B) * (x + 1) := by ring
      _ ≤ (A + B + 1) * (x + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hp1 : A + B + 1 ≤ 2 ^ Nat.clog 2 (A + B + 1) := Nat.le_pow_clog (by decide) _
  have hp2 : x + 1 ≤ 2 ^ Nat.clog 2 (x + 1) := Nat.le_pow_clog (by decide) _
  have hpow : A * x + B ≤ 2 ^ (Nat.clog 2 (A + B + 1) + Nat.clog 2 (x + 1)) := by
    rw [pow_add]
    exact le_trans hmul (Nat.mul_le_mul hp1 hp2)
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr hpow

private lemma pow_clog_succ_lt {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (Nat.clog 2 k + 1) < 4 * k := by
  have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by decide) hk
  have hlt : Nat.clog 2 k - 1 < Nat.clog 2 k := Nat.sub_lt hpos zero_lt_one
  have hp : 2 ^ (Nat.clog 2 k - 1) < k := (Nat.lt_clog_iff_pow_lt (by decide)).mp hlt
  have hsplit : Nat.clog 2 k + 1 = (Nat.clog 2 k - 1) + 2 := by omega
  rw [hsplit, pow_add]
  omega

private def buildSelSlotsStep (nAll L validWire : ℕ) (sWires codeWires selOffWires : List ℕ) :
    ℕ → List TermGate → List TermGate × List CompactSlot
  | 0, gs => (gs, [])
  | r + 1, gs =>
    let prev := buildSelSlotsStep nAll L validWire sWires codeWires selOffWires r gs
    let rC := constNatWires nAll prev.1 L r
    let rLt := ltBitsWires nAll rC.1 rC.2 sWires
    let rAct := mkAnd nAll rLt.1 validWire rLt.2
    let rDest := addBitsWires nAll rAct.1 selOffWires rC.2
    (rDest.1, prev.2 ++ [⟨rAct.2, rDest.2, codeWires.getD r 0⟩])

private lemma constNatWires_len_eq (n₀ : ℕ) :
    ∀ (gs : List TermGate) (b val : ℕ),
      (constNatWires n₀ gs b val).1.length = gs.length + b ∧
        (constNatWires n₀ gs b val).2.length = b
  | _, 0, _ => ⟨rfl, rfl⟩
  | gs, b + 1, val => by
    dsimp only [constNatWires]
    have h1 := constNatWires_len_eq n₀ (mkConst n₀ gs (val % 2 == 1)).1 b (val / 2)
    have hmk : (mkConst n₀ gs (val % 2 == 1)).1.length = gs.length + 1 := by
      simp [mkConst, emitGate]
    refine ⟨by omega, by simp [h1.2]⟩

private lemma cmpBitsAux_len_eq (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (gs : List TermGate) (acc : ℕ), xs.length = ys.length →
      (cmpBitsAux n₀ gs xs ys acc).1.length = gs.length + 5 * xs.length
  | [], [], gs, _, _ => by simp [cmpBitsAux]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, gs, acc, h => by
    simp only [List.length_cons, Nat.succ_inj] at h
    dsimp only [cmpBitsAux]
    rw [cmpBitsAux_len_eq n₀ xs ys _ _ h]
    simp only [mkOr, mkAnd, mkNot, emitGate, List.length_cons, List.length_nil,
      List.length_append]
    omega

private lemma ltBitsWires_len_eq (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ)
    (hlen : xs.length = ys.length) :
    (ltBitsWires n₀ gs xs ys).1.length = gs.length + 5 * xs.length + 1 := by
  dsimp only [ltBitsWires]
  have h1 := cmpBitsAux_len_eq n₀ xs ys (mkConst n₀ gs false).1 (mkConst n₀ gs false).2 hlen
  have hmk : (mkConst n₀ gs false).1.length = gs.length + 1 := by simp [mkConst, emitGate]
  omega

private lemma addBitsAux_len_eq (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (gs : List TermGate) (c : ℕ), xs.length = ys.length →
      (addBitsAux n₀ gs xs ys c).1.length = gs.length + 5 * xs.length ∧
        (addBitsAux n₀ gs xs ys c).2.1.length = xs.length
  | [], [], gs, _, _ => ⟨by simp [addBitsAux], by simp [addBitsAux]⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, gs, c, h => by
    simp only [List.length_cons, Nat.succ_inj] at h
    dsimp only [addBitsAux]
    refine ⟨?_, ?_⟩
    · rw [(addBitsAux_len_eq n₀ xs ys _ _ h).1]
      simp only [mkOr, mkAnd, mkXor, emitGate, List.length_cons, List.length_nil,
        List.length_append]
      omega
    · simp only [List.length_cons, (addBitsAux_len_eq n₀ xs ys _ _ h).2]

private lemma addBitsWires_len_eq (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ)
    (hlen : xs.length = ys.length) :
    (addBitsWires n₀ gs xs ys).1.length = gs.length + 5 * xs.length + 1 ∧
      (addBitsWires n₀ gs xs ys).2.length = xs.length := by
  dsimp only [addBitsWires]
  have h1 := addBitsAux_len_eq n₀ xs ys (mkConst n₀ gs false).1 (mkConst n₀ gs false).2 hlen
  have hmk : (mkConst n₀ gs false).1.length = gs.length + 1 := by simp [mkConst, emitGate]
  exact ⟨by omega, h1.2⟩

private lemma buildSelSlotsStep_wf_out (nAll L validWire : ℕ)
    (sWires codeWires selOffWires : List ℕ) (gs : List TermGate)
    (hwf : GatesWF nAll gs) (h0 : 0 < nextW nAll gs)
    (hv : validWire < nextW nAll gs)
    (hs : ∀ w ∈ sWires, w < nextW nAll gs)
    (hc : ∀ w ∈ codeWires, w < nextW nAll gs)
    (ho : ∀ w ∈ selOffWires, w < nextW nAll gs)
    (hs_len : sWires.length = L) (ho_len : selOffWires.length = L) :
    ∀ r : ℕ, r ≤ codeWires.length →
      let res := buildSelSlotsStep nAll L validWire sWires codeWires selOffWires r gs
      GatesWF nAll res.1 ∧
        res.1.length ≤ gs.length + r * (11 * L + 3) ∧
        gs.length ≤ res.1.length ∧
        res.2.length = r ∧
        ∀ s ∈ res.2, s.WF (nextW nAll res.1) L
  | 0, _ => ⟨hwf, by dsimp only [buildSelSlotsStep]; simp, le_refl _, rfl,
      fun _ h => by cases h⟩
  | r + 1, hr => by
    dsimp only [buildSelSlotsStep]
    have h1 := buildSelSlotsStep_wf_out nAll L validWire sWires codeWires selOffWires gs
      hwf h0 hv hs hc ho hs_len ho_len r (Nat.le_of_succ_le hr)
    set prev := buildSelSlotsStep nAll L validWire sWires codeWires selOffWires r gs
    have hn1 : nextW nAll gs ≤ nextW nAll prev.1 := Nat.add_le_add_left h1.2.2.1 nAll
    have h01 : 0 < nextW nAll prev.1 := lt_of_lt_of_le h0 hn1
    have hC := constNatWires_wf_out nAll L r prev.1 h1.1 h01
    have hCl := constNatWires_len_eq nAll prev.1 L r
    set rC := constNatWires nAll prev.1 L r
    have hnC : nextW nAll prev.1 ≤ nextW nAll rC.1 := Nat.add_le_add_left hC.2.1 nAll
    have h0C : 0 < nextW nAll rC.1 := lt_of_lt_of_le h01 hnC
    have hLt := ltBitsWires_wf_out nAll rC.1 hC.1 h0C rC.2 sWires
      hC.2.2 (fun w hw => lt_of_lt_of_le (hs w hw) (le_trans hn1 hnC))
    have hLtl := ltBitsWires_len_eq nAll rC.1 rC.2 sWires (by rw [hCl.2, hs_len])
    set rLt := ltBitsWires nAll rC.1 rC.2 sWires
    have hnLt : nextW nAll rC.1 ≤ nextW nAll rLt.1 := Nat.add_le_add_left hLt.2.1 nAll
    have h0Lt : 0 < nextW nAll rLt.1 := lt_of_lt_of_le h0C hnLt
    have hAct_wf := mkAnd_wf hLt.1
      (lt_of_lt_of_le hv (le_trans hn1 (le_trans hnC hnLt))) hLt.2.2
    set rAct := mkAnd nAll rLt.1 validWire rLt.2
    have hAct_len : rAct.1.length = rLt.1.length + 1 := by simp [rAct, mkAnd, emitGate]
    have hAct_w : rAct.2 < nextW nAll rAct.1 := by simp [rAct, mkAnd, emitGate, nextW]
    have hnAct : nextW nAll rLt.1 ≤ nextW nAll rAct.1 :=
      Nat.add_le_add_left (by omega) nAll
    have h0Act : 0 < nextW nAll rAct.1 := lt_of_lt_of_le h0Lt hnAct
    have hDest := addBitsWires_wf_out nAll rAct.1 hAct_wf h0Act selOffWires rC.2
      (fun w hw => lt_of_lt_of_le (ho w hw) (le_trans hn1 (le_trans hnC (le_trans hnLt hnAct))))
      (fun w hw => lt_of_lt_of_le (hC.2.2 w hw) (le_trans hnLt hnAct))
    have hDestl := addBitsWires_len_eq nAll rAct.1 selOffWires rC.2 (by rw [ho_len, hCl.2])
    set rDest := addBitsWires nAll rAct.1 selOffWires rC.2
    have hnDest : nextW nAll rAct.1 ≤ nextW nAll rDest.1 := Nat.add_le_add_left hDest.2.1 nAll
    refine ⟨hDest.1, ?_, le_trans h1.2.2.1 (by omega), by simp [h1.2.2.2.1], ?_⟩
    · have := h1.2.1
      have hmul : (r + 1) * (11 * L + 3) = r * (11 * L + 3) + (11 * L + 3) := Nat.succ_mul _ _
      omega
    · intro s hs_mem
      rcases List.mem_append.mp hs_mem with hs_prev | hs_new
      · exact (h1.2.2.2.2 s hs_prev).mono (le_trans hnC (le_trans hnLt (le_trans hnAct hnDest)))
      · simp only [List.mem_singleton] at hs_new
        subst hs_new
        refine ⟨lt_of_lt_of_le hAct_w hnDest, by rw [← ho_len]; exact hDestl.2, hDest.2.2, ?_⟩
        have hcm : codeWires.getD r 0 ∈ codeWires := by
          simp only [List.getD, List.getElem?_eq_getElem hr]; exact List.getElem_mem _
        exact lt_of_lt_of_le (hc _ hcm)
          (le_trans hn1 (le_trans hnC (le_trans hnLt (le_trans hnAct hnDest))))

private lemma buildSelSlotsStep_spec (nAll L validWire : ℕ)
    (sWires codeWires selOffWires : List ℕ)
    {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hwf : GatesWF nAll gs) (hm : EnvMatches nAll gs init env) (h0 : 0 < nextW nAll gs)
    (hv : validWire < nextW nAll gs)
    (hs : ∀ w ∈ sWires, w < nextW nAll gs)
    (hc : ∀ w ∈ codeWires, w < nextW nAll gs)
    (ho : ∀ w ∈ selOffWires, w < nextW nAll gs)
    (hs_len : sWires.length = L) (ho_len : selOffWires.length = L) :
    ∀ r : ℕ, r ≤ codeWires.length →
      bitsToNat (selOffWires.map env) + r ≤ 2 ^ L →
      let res := buildSelSlotsStep nAll L validWire sWires codeWires selOffWires r gs
      ∃ env', WireExt nAll gs init env res.1 env' ∧
        res.1.length ≤ gs.length + r * (11 * L + 3) ∧
        res.2.length = r ∧
        (∀ s ∈ res.2, s.WF (nextW nAll res.1) L) ∧
        ∀ m < r,
          let sl := res.2.getD m ⟨0, [], 0⟩
          (env' sl.act = true ↔
            env validWire = true ∧ m < bitsToNat (sWires.map env)) ∧
          (env' sl.act = true →
            bitsToNat (sl.dest.map env') = bitsToNat (selOffWires.map env) + m ∧
            env' sl.val = env (codeWires.getD m 0))
  | 0, _, _ => by
      refine ⟨env, wireExt_refl hm, by dsimp only [buildSelSlotsStep]; simp, rfl, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; exact absurd h (Nat.not_lt_zero _)
  | r + 1, hr, hbound => by
    dsimp only [buildSelSlotsStep]
    have h1 := buildSelSlotsStep_spec nAll L validWire sWires codeWires selOffWires
      hwf hm h0 hv hs hc ho hs_len ho_len r (Nat.le_of_succ_le hr)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) hbound)
    obtain ⟨e1, hx1, hl1, hlen1, hwf1, hslot1⟩ := h1
    set prev := buildSelSlotsStep nAll L validWire sWires codeWires selOffWires r gs
    have hn1 : nextW nAll gs ≤ nextW nAll prev.1 := Nat.add_le_add_left hx1.2.1 nAll
    have h01 : 0 < nextW nAll prev.1 := lt_of_lt_of_le h0 hn1
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ := constNatWires_spec hx1.1 h01 L r
    set rC := constNatWires nAll prev.1 L r
    have hnC : nextW nAll prev.1 ≤ nextW nAll rC.1 := Nat.add_le_add_left hx2.2.1 nAll
    have h0C : 0 < nextW nAll rC.1 := lt_of_lt_of_le h01 hnC
    obtain ⟨e3, hx3, hl3, hw3, he3⟩ := ltBitsWires_spec hx2.1 h0C rC.2 sWires
      (by rw [hlen2, hs_len]) hw2 (fun w hw => lt_of_lt_of_le (hs w hw) (le_trans hn1 hnC))
    set rLt := ltBitsWires nAll rC.1 rC.2 sWires
    have hnLt : nextW nAll rC.1 ≤ nextW nAll rLt.1 := Nat.add_le_add_left hx3.2.1 nAll
    have h0Lt : 0 < nextW nAll rLt.1 := lt_of_lt_of_le h0C hnLt
    have hx13 := wireExt_trans hx1 (wireExt_trans hx2 hx3)
    obtain ⟨e4, hx4, hl4, hw4, he4⟩ := mkAnd_spec hx3.1
      (lt_of_lt_of_le hv (Nat.add_le_add_left hx13.2.1 nAll)) hw3
    set rAct := mkAnd nAll rLt.1 validWire rLt.2
    have hnAct : nextW nAll rLt.1 ≤ nextW nAll rAct.1 := Nat.add_le_add_left hx4.2.1 nAll
    have h0Act : 0 < nextW nAll rAct.1 := lt_of_lt_of_le h0Lt hnAct
    have hx14 := wireExt_trans hx13 hx4
    have hx34 := wireExt_trans hx3 hx4
    have hr_ltL : r < 2 ^ L := by
      have : bitsToNat (selOffWires.map env) + r < bitsToNat (selOffWires.map env) + (r + 1) :=
        Nat.add_lt_add_left (Nat.lt_succ_self r) _
      omega
    have hno : bitsToNat (selOffWires.map e4) + bitsToNat (rC.2.map e4) <
        2 ^ selOffWires.length := by
      rw [wireExt_map_eval hx14 ho, wireExt_map_eval hx34 hw2, he2, Nat.mod_eq_of_lt hr_ltL, ho_len]
      omega
    obtain ⟨e5, hx5, hl5, hlen5, hw5, he5⟩ := addBitsWires_spec hx4.1 h0Act selOffWires rC.2
      (by rw [ho_len, hlen2])
      (fun w hw => lt_of_lt_of_le (ho w hw) (Nat.add_le_add_left hx14.2.1 nAll))
      (fun w hw => lt_of_lt_of_le (hw2 w hw) (Nat.add_le_add_left hx34.2.1 nAll)) hno
    set rDest := addBitsWires nAll rAct.1 selOffWires rC.2
    have hx15 := wireExt_trans hx14 hx5
    have hx35 := wireExt_trans hx3 (wireExt_trans hx4 hx5)
    have hx45 := wireExt_trans hx4 hx5
    have hwf_out := buildSelSlotsStep_wf_out nAll L validWire sWires codeWires selOffWires gs
      hwf h0 hv hs hc ho hs_len ho_len (r + 1) hr
    refine ⟨e5, hx15, ?_, by simp [hlen1], hwf_out.2.2.2.2, ?_⟩
    · have hmul : (r + 1) * (11 * L + 3) = r * (11 * L + 3) + (11 * L + 3) := Nat.succ_mul _ _
      rw [ho_len] at hl5; rw [hlen2] at hl3; omega
    · intro m hm_lt
      have hm_le : m ≤ r := Nat.lt_succ_iff.mp hm_lt
      rcases lt_or_eq_of_le hm_le with hm_prev | rfl
      · have hget : (prev.2 ++ ([⟨rAct.2, rDest.2, codeWires.getD r 0⟩] : List CompactSlot)).getD
            m ⟨0, [], 0⟩ = prev.2.getD m ⟨0, [], 0⟩ := by
          simp only [List.getD]
          rw [List.getElem?_append_left (by rw [hlen1]; exact hm_prev)]
        rw [hget]
        have hmem_s : prev.2.getD m ⟨0, [], 0⟩ ∈ prev.2 := by
          simp only [List.getD, List.getElem?_eq_getElem (by rw [hlen1]; exact hm_prev)]
          exact List.getElem_mem _
        have hsw := hwf1 _ hmem_s
        have hx25' := wireExt_trans hx2 (wireExt_trans hx3 (wireExt_trans hx4 hx5))
        have he_act : e5 (prev.2.getD m ⟨0, [], 0⟩).act = e1 (prev.2.getD m ⟨0, [], 0⟩).act :=
          hx25'.2.2 _ hsw.1
        have he_val : e5 (prev.2.getD m ⟨0, [], 0⟩).val = e1 (prev.2.getD m ⟨0, [], 0⟩).val :=
          hx25'.2.2 _ hsw.2.2.2
        have he_dest : (prev.2.getD m ⟨0, [], 0⟩).dest.map e5 =
            (prev.2.getD m ⟨0, [], 0⟩).dest.map e1 :=
          wireExt_map_eval hx25' hsw.2.2.1
        rw [he_act, he_val, he_dest]
        exact hslot1 m hm_prev
      · have hget : (prev.2 ++ ([⟨rAct.2, rDest.2, codeWires.getD m 0⟩] : List CompactSlot)).getD
            m ⟨0, [], 0⟩ = ⟨rAct.2, rDest.2, codeWires.getD m 0⟩ := by
          simp only [List.getD]
          rw [List.getElem?_append_right (by rw [hlen1])]
          simp [hlen1]
        rw [hget]
        dsimp only
        have hcm : codeWires.getD m 0 ∈ codeWires := by
          simp only [List.getD, List.getElem?_eq_getElem hr]; exact List.getElem_mem _
        have he_act : e5 rAct.2 = (env validWire && decide (m < bitsToNat (sWires.map env))) := by
          rw [hx5.2.2 _ hw4, he4, hx13.2.2 _ hv, he3]
          rw [wireExt_map_eval (wireExt_trans hx1 hx2) hs, he2, Nat.mod_eq_of_lt hr_ltL]
        refine ⟨by rw [he_act]; simp [Bool.and_eq_true], ?_⟩
        intro _
        refine ⟨?_, hx15.2.2 _ (hc _ hcm)⟩
        rw [wireExt_map_eval hx14 ho, wireExt_map_eval hx34 hw2, he2,
          Nat.mod_eq_of_lt hr_ltL] at he5
        exact he5

private def buildPaySlotsOneEp (nAll L validWire : ℕ)
    (SWires payOffWires payGuessEp : List ℕ) :
    ℕ → List TermGate → ℕ → List TermGate × ℕ × List CompactSlot
  | 0, gs, okW => (gs, okW, [])
  | r + 1, gs, okW =>
    let prev := buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW
    let rC := constNatWires nAll prev.1 L r
    let rLt := ltBitsWires nAll rC.1 rC.2 SWires
    let rAct := mkAnd nAll rLt.1 validWire rLt.2
    let rDest := addBitsWires nAll rAct.1 payOffWires rC.2
    let rNotG := mkNot nAll rDest.1 (payGuessEp.getD r 0)
    let rOr := mkOr nAll rNotG.1 rAct.2 rNotG.2
    let rOk := mkAnd nAll rOr.1 prev.2.1 rOr.2
    (rOk.1, rOk.2, prev.2.2 ++ [⟨rAct.2, rDest.2, payGuessEp.getD r 0⟩])

private lemma buildPaySlotsOneEp_wf_out (nAll L validWire : ℕ)
    (SWires payOffWires payGuessEp : List ℕ) (gs : List TermGate) (okW : ℕ)
    (hwf : GatesWF nAll gs) (h0 : 0 < nextW nAll gs)
    (hv : validWire < nextW nAll gs) (hok : okW < nextW nAll gs)
    (hS : ∀ w ∈ SWires, w < nextW nAll gs)
    (ho : ∀ w ∈ payOffWires, w < nextW nAll gs)
    (hp : ∀ w ∈ payGuessEp, w < nextW nAll gs)
    (hS_len : SWires.length = L) (ho_len : payOffWires.length = L) :
    ∀ r : ℕ, r ≤ payGuessEp.length →
      let res := buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW
      GatesWF nAll res.1 ∧
        res.1.length ≤ gs.length + r * (11 * L + 7) ∧
        gs.length ≤ res.1.length ∧
        res.2.1 < nextW nAll res.1 ∧
        res.2.2.length = r ∧
        ∀ s ∈ res.2.2, s.WF (nextW nAll res.1) L
  | 0, _ => ⟨hwf, by dsimp only [buildPaySlotsOneEp]; simp, le_refl _, hok, rfl,
      fun _ h => by cases h⟩
  | r + 1, hr => by
    dsimp only [buildPaySlotsOneEp]
    have h1 := buildPaySlotsOneEp_wf_out nAll L validWire SWires payOffWires payGuessEp gs okW
      hwf h0 hv hok hS ho hp hS_len ho_len r (Nat.le_of_succ_le hr)
    set prev := buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW
    have hn1 : nextW nAll gs ≤ nextW nAll prev.1 := Nat.add_le_add_left h1.2.2.1 nAll
    have h01 : 0 < nextW nAll prev.1 := lt_of_lt_of_le h0 hn1
    have hC := constNatWires_wf_out nAll L r prev.1 h1.1 h01
    have hCl := constNatWires_len_eq nAll prev.1 L r
    set rC := constNatWires nAll prev.1 L r
    have hnC : nextW nAll prev.1 ≤ nextW nAll rC.1 := Nat.add_le_add_left hC.2.1 nAll
    have h0C : 0 < nextW nAll rC.1 := lt_of_lt_of_le h01 hnC
    have hLt := ltBitsWires_wf_out nAll rC.1 hC.1 h0C rC.2 SWires
      hC.2.2 (fun w hw => lt_of_lt_of_le (hS w hw) (le_trans hn1 hnC))
    have hLtl := ltBitsWires_len_eq nAll rC.1 rC.2 SWires (by rw [hCl.2, hS_len])
    set rLt := ltBitsWires nAll rC.1 rC.2 SWires
    have hnLt : nextW nAll rC.1 ≤ nextW nAll rLt.1 := Nat.add_le_add_left hLt.2.1 nAll
    have h0Lt : 0 < nextW nAll rLt.1 := lt_of_lt_of_le h0C hnLt
    have hAct_wf := mkAnd_wf hLt.1 (lt_of_lt_of_le hv (le_trans hn1 (le_trans hnC hnLt))) hLt.2.2
    set rAct := mkAnd nAll rLt.1 validWire rLt.2
    have hAct_len : rAct.1.length = rLt.1.length + 1 := by simp [rAct, mkAnd, emitGate]
    have hAct_w : rAct.2 < nextW nAll rAct.1 := by simp [rAct, mkAnd, emitGate, nextW]
    have hnAct : nextW nAll rLt.1 ≤ nextW nAll rAct.1 := Nat.add_le_add_left (by omega) nAll
    have h0Act : 0 < nextW nAll rAct.1 := lt_of_lt_of_le h0Lt hnAct
    have hDest := addBitsWires_wf_out nAll rAct.1 hAct_wf h0Act payOffWires rC.2
      (fun w hw => lt_of_lt_of_le (ho w hw) (le_trans hn1 (le_trans hnC (le_trans hnLt hnAct))))
      (fun w hw => lt_of_lt_of_le (hC.2.2 w hw) (le_trans hnLt hnAct))
    have hDestl := addBitsWires_len_eq nAll rAct.1 payOffWires rC.2 (by rw [ho_len, hCl.2])
    set rDest := addBitsWires nAll rAct.1 payOffWires rC.2
    have hnDest : nextW nAll rAct.1 ≤ nextW nAll rDest.1 := Nat.add_le_add_left hDest.2.1 nAll
    have hpm : payGuessEp.getD r 0 ∈ payGuessEp := by
      simp only [List.getD, List.getElem?_eq_getElem hr]; exact List.getElem_mem _
    have hNotG_wf := mkNot_wf hDest.1
      (lt_of_lt_of_le (hp _ hpm) (le_trans hn1 (le_trans hnC (le_trans hnLt (le_trans hnAct
        hnDest)))))
    set rNotG := mkNot nAll rDest.1 (payGuessEp.getD r 0)
    have hNotG_len : rNotG.1.length = rDest.1.length + 1 := by simp [rNotG, mkNot, emitGate]
    have hNotG_w : rNotG.2 < nextW nAll rNotG.1 := by simp [rNotG, mkNot, emitGate, nextW]
    have hnNotG : nextW nAll rDest.1 ≤ nextW nAll rNotG.1 := Nat.add_le_add_left (by omega) nAll
    have hOr_wf := mkOr_wf hNotG_wf (lt_of_lt_of_le hAct_w (le_trans hnDest hnNotG)) hNotG_w
    set rOr := mkOr nAll rNotG.1 rAct.2 rNotG.2
    have hOr_len : rOr.1.length = rNotG.1.length + 1 := by simp [rOr, mkOr, emitGate]
    have hOr_w : rOr.2 < nextW nAll rOr.1 := by simp [rOr, mkOr, emitGate, nextW]
    have hnOr : nextW nAll rNotG.1 ≤ nextW nAll rOr.1 := Nat.add_le_add_left (by omega) nAll
    have hOk_wf := mkAnd_wf hOr_wf
      (lt_of_lt_of_le h1.2.2.2.1 (le_trans hnC (le_trans hnLt (le_trans hnAct
        (le_trans hnDest (le_trans hnNotG hnOr))))))
      hOr_w
    set rOk := mkAnd nAll rOr.1 prev.2.1 rOr.2
    have hOk_len : rOk.1.length = rOr.1.length + 1 := by simp [rOk, mkAnd, emitGate]
    have hOk_w : rOk.2 < nextW nAll rOk.1 := by simp [rOk, mkAnd, emitGate, nextW]
    have hnOk : nextW nAll rOr.1 ≤ nextW nAll rOk.1 := Nat.add_le_add_left (by omega) nAll
    have hn_all : nextW nAll rDest.1 ≤ nextW nAll rOk.1 :=
      le_trans hnNotG (le_trans hnOr hnOk)
    refine ⟨hOk_wf, ?_, le_trans h1.2.2.1 (by omega), hOk_w, by simp [h1.2.2.2.2.1], ?_⟩
    · have := h1.2.1
      have hmul : (r + 1) * (11 * L + 7) = r * (11 * L + 7) + (11 * L + 7) := Nat.succ_mul _ _
      omega
    · intro s hs_mem
      rcases List.mem_append.mp hs_mem with hs_prev | hs_new
      · exact (h1.2.2.2.2.2 s hs_prev).mono
          (le_trans hnC (le_trans hnLt (le_trans hnAct (le_trans hnDest hn_all))))
      · simp only [List.mem_singleton] at hs_new
        subst hs_new
        refine ⟨lt_of_lt_of_le hAct_w (le_trans hnDest hn_all),
          by rw [← ho_len]; exact hDestl.2,
          fun w hw => lt_of_lt_of_le (hDest.2.2 w hw) hn_all, ?_⟩
        exact lt_of_lt_of_le (hp _ hpm)
          (le_trans hn1 (le_trans hnC (le_trans hnLt (le_trans hnAct (le_trans hnDest hn_all)))))

private lemma buildPaySlotsOneEp_spec (nAll L validWire : ℕ)
    (SWires payOffWires payGuessEp : List ℕ)
    {gs : List TermGate} {init : List Bool} {env : ℕ → Bool} {okW : ℕ}
    (hwf : GatesWF nAll gs) (hm : EnvMatches nAll gs init env) (h0 : 0 < nextW nAll gs)
    (hv : validWire < nextW nAll gs) (hok : okW < nextW nAll gs)
    (hS : ∀ w ∈ SWires, w < nextW nAll gs)
    (ho : ∀ w ∈ payOffWires, w < nextW nAll gs)
    (hp : ∀ w ∈ payGuessEp, w < nextW nAll gs)
    (hS_len : SWires.length = L) (ho_len : payOffWires.length = L) :
    ∀ r : ℕ, r ≤ payGuessEp.length →
      bitsToNat (payOffWires.map env) + r ≤ 2 ^ L →
      let res := buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW
      ∃ env', WireExt nAll gs init env res.1 env' ∧
        res.1.length ≤ gs.length + r * (11 * L + 7) ∧
        res.2.1 < nextW nAll res.1 ∧
        res.2.2.length = r ∧
        (∀ s ∈ res.2.2, s.WF (nextW nAll res.1) L) ∧
        (env' res.2.1 = true ↔
          (env okW = true ∧
            ∀ m < r, ¬ (env validWire = true ∧ m < bitsToNat (SWires.map env)) →
              env (payGuessEp.getD m 0) = false)) ∧
        ∀ m < r,
          let sl := res.2.2.getD m ⟨0, [], 0⟩
          (env' sl.act = true ↔
            env validWire = true ∧ m < bitsToNat (SWires.map env)) ∧
          (env' sl.act = true →
            bitsToNat (sl.dest.map env') = bitsToNat (payOffWires.map env) + m ∧
            env' sl.val = env (payGuessEp.getD m 0))
  | 0, _, _ => by
      refine ⟨env, wireExt_refl hm, by dsimp only [buildPaySlotsOneEp]; simp, hok, rfl, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · exact ⟨fun h => ⟨h, fun _ h0' => absurd h0' (Nat.not_lt_zero _)⟩, fun h => h.1⟩
      · intro _ h0'; exact absurd h0' (Nat.not_lt_zero _)
  | r + 1, hr, hbound => by
    dsimp only [buildPaySlotsOneEp]
    obtain ⟨e1, hx1, hl1, hw_ok1, hlen1, hwf1, hok1, hslot1⟩ :=
      buildPaySlotsOneEp_spec nAll L validWire SWires payOffWires payGuessEp hwf hm h0 hv hok
        hS ho hp hS_len ho_len r (Nat.le_of_succ_le hr)
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) hbound)
    set prev := buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW
    have hn1 : nextW nAll gs ≤ nextW nAll prev.1 := Nat.add_le_add_left hx1.2.1 nAll
    have h01 : 0 < nextW nAll prev.1 := lt_of_lt_of_le h0 hn1
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ := constNatWires_spec hx1.1 h01 L r
    set rC := constNatWires nAll prev.1 L r
    have hnC : nextW nAll prev.1 ≤ nextW nAll rC.1 := Nat.add_le_add_left hx2.2.1 nAll
    have h0C : 0 < nextW nAll rC.1 := lt_of_lt_of_le h01 hnC
    obtain ⟨e3, hx3, hl3, hw3, he3⟩ := ltBitsWires_spec hx2.1 h0C rC.2 SWires
      (by rw [hlen2, hS_len]) hw2 (fun w hw => lt_of_lt_of_le (hS w hw) (le_trans hn1 hnC))
    set rLt := ltBitsWires nAll rC.1 rC.2 SWires
    have hnLt : nextW nAll rC.1 ≤ nextW nAll rLt.1 := Nat.add_le_add_left hx3.2.1 nAll
    have h0Lt : 0 < nextW nAll rLt.1 := lt_of_lt_of_le h0C hnLt
    have hx13 := wireExt_trans hx1 (wireExt_trans hx2 hx3)
    obtain ⟨e4, hx4, hl4, hw4, he4⟩ := mkAnd_spec hx3.1
      (lt_of_lt_of_le hv (Nat.add_le_add_left hx13.2.1 nAll)) hw3
    set rAct := mkAnd nAll rLt.1 validWire rLt.2
    have hnAct : nextW nAll rLt.1 ≤ nextW nAll rAct.1 := Nat.add_le_add_left hx4.2.1 nAll
    have h0Act : 0 < nextW nAll rAct.1 := lt_of_lt_of_le h0Lt hnAct
    have hx14 := wireExt_trans hx13 hx4
    have hx34 := wireExt_trans hx3 hx4
    have hr_ltL : r < 2 ^ L := by
      have : bitsToNat (payOffWires.map env) + r < bitsToNat (payOffWires.map env) + (r + 1) :=
        Nat.add_lt_add_left (Nat.lt_succ_self r) _
      omega
    have hno : bitsToNat (payOffWires.map e4) + bitsToNat (rC.2.map e4) <
        2 ^ payOffWires.length := by
      rw [wireExt_map_eval hx14 ho, wireExt_map_eval hx34 hw2, he2, Nat.mod_eq_of_lt hr_ltL, ho_len]
      omega
    obtain ⟨e5, hx5, hl5, hlen5, hw5, he5⟩ := addBitsWires_spec hx4.1 h0Act payOffWires rC.2
      (by rw [ho_len, hlen2])
      (fun w hw => lt_of_lt_of_le (ho w hw) (Nat.add_le_add_left hx14.2.1 nAll))
      (fun w hw => lt_of_lt_of_le (hw2 w hw) (Nat.add_le_add_left hx34.2.1 nAll)) hno
    set rDest := addBitsWires nAll rAct.1 payOffWires rC.2
    have hnDest : nextW nAll rAct.1 ≤ nextW nAll rDest.1 := Nat.add_le_add_left hx5.2.1 nAll
    have hx15 := wireExt_trans hx14 hx5
    have hpm : payGuessEp.getD r 0 ∈ payGuessEp := by
      simp only [List.getD, List.getElem?_eq_getElem hr]; exact List.getElem_mem _
    obtain ⟨e7, hx7, hl7, hw7, he7⟩ := mkNot_spec hx5.1
      (lt_of_lt_of_le (hp _ hpm) (Nat.add_le_add_left hx15.2.1 nAll))
    set rNotG := mkNot nAll rDest.1 (payGuessEp.getD r 0)
    have hnNotG : nextW nAll rDest.1 ≤ nextW nAll rNotG.1 := Nat.add_le_add_left hx7.2.1 nAll
    have hx17 := wireExt_trans hx15 hx7
    obtain ⟨e8, hx8, hl8, hw8, he8⟩ := mkOr_spec hx7.1
      (lt_of_lt_of_le hw4 (le_trans hnDest hnNotG)) hw7
    set rOr := mkOr nAll rNotG.1 rAct.2 rNotG.2
    have hx28 := wireExt_trans hx2 (wireExt_trans hx3 (wireExt_trans hx4
      (wireExt_trans hx5 (wireExt_trans hx7 hx8))))
    obtain ⟨e9, hx9, hl9, hw9, he9⟩ := mkAnd_spec hx8.1
      (lt_of_lt_of_le hw_ok1 (Nat.add_le_add_left hx28.2.1 nAll)) hw8
    set rOk := mkAnd nAll rOr.1 prev.2.1 rOr.2
    have hx19 := wireExt_trans hx17 (wireExt_trans hx8 hx9)
    have hx29 := wireExt_trans hx28 hx9
    have hx59 := wireExt_trans hx5 (wireExt_trans hx7 (wireExt_trans hx8 hx9))
    have hx79 := wireExt_trans hx7 (wireExt_trans hx8 hx9)
    have hwf_out := buildPaySlotsOneEp_wf_out nAll L validWire SWires payOffWires payGuessEp gs okW
      hwf h0 hv hok hS ho hp hS_len ho_len (r + 1) hr
    have he_act_r : e4 rAct.2 = (env validWire && decide (r < bitsToNat (SWires.map env))) := by
      rw [he4, hx13.2.2 _ hv, he3]
      have hx12 := wireExt_trans hx1 hx2
      rw [wireExt_map_eval hx12 hS, he2, Nat.mod_eq_of_lt hr_ltL]
    have he_or_r : e8 rOr.2 = true ↔
        (¬ (env validWire = true ∧ r < bitsToNat (SWires.map env)) →
          env (payGuessEp.getD r 0) = false) := by
      rw [he8, (wireExt_trans hx5 hx7).2.2 _ hw4, he_act_r, he7, hx15.2.2 _ (hp _ hpm)]
      cases hvg : env validWire <;> by_cases hrg : r < bitsToNat (SWires.map env) <;>
        cases hpg : env (payGuessEp.getD r 0) <;> simp [hrg]
    refine ⟨e9, hx19, ?_, hw9, by simp [hlen1], hwf_out.2.2.2.2.2, ?_, ?_⟩
    · have hmul : (r + 1) * (11 * L + 7) = r * (11 * L + 7) + (11 * L + 7) := Nat.succ_mul _ _
      rw [ho_len] at hl5; rw [hlen2] at hl3; omega
    · rw [he9, hx28.2.2 _ hw_ok1, Bool.and_eq_true, hok1, he_or_r]
      constructor
      · rintro ⟨⟨hok_e, hm_prev⟩, hr_imp⟩
        refine ⟨hok_e, fun m hm_lt hnot => ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm_lt) with hm_r | rfl
        · exact hm_prev m hm_r hnot
        · exact hr_imp hnot
      · rintro ⟨hok_e, hm_all⟩
        exact ⟨⟨hok_e, fun m hm_r => hm_all m (Nat.lt_succ_of_lt hm_r)⟩,
          hm_all r (Nat.lt_succ_self r)⟩
    · intro m hm_lt
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm_lt) with hm_prev | rfl
      · have hget : (prev.2.2 ++
            ([⟨rAct.2, rDest.2, payGuessEp.getD r 0⟩] : List CompactSlot)).getD m ⟨0, [], 0⟩ =
            prev.2.2.getD m ⟨0, [], 0⟩ := by
          simp only [List.getD]
          rw [List.getElem?_append_left (by rw [hlen1]; exact hm_prev)]
        rw [hget]
        have hmem_s : prev.2.2.getD m ⟨0, [], 0⟩ ∈ prev.2.2 := by
          simp only [List.getD, List.getElem?_eq_getElem (by rw [hlen1]; exact hm_prev)]
          exact List.getElem_mem _
        have hsw := hwf1 _ hmem_s
        rw [hx29.2.2 _ hsw.1, hx29.2.2 _ hsw.2.2.2, wireExt_map_eval hx29 hsw.2.2.1]
        exact hslot1 m hm_prev
      · have hget : (prev.2.2 ++
            ([⟨rAct.2, rDest.2, payGuessEp.getD m 0⟩] : List CompactSlot)).getD m ⟨0, [], 0⟩ =
            ⟨rAct.2, rDest.2, payGuessEp.getD m 0⟩ := by
          simp only [List.getD]
          rw [List.getElem?_append_right (by rw [hlen1])]
          simp [hlen1]
        rw [hget]
        dsimp only
        rw [hx59.2.2 _ hw4, he_act_r, hx19.2.2 _ (hp _ hpm)]
        refine ⟨by simp [Bool.and_eq_true], ?_⟩
        intro _
        rw [wireExt_map_eval hx79 (fun w hw => hw5 w hw)]
        rw [wireExt_map_eval hx14 ho, wireExt_map_eval hx34 hw2, he2,
          Nat.mod_eq_of_lt hr_ltL] at he5
        exact ⟨he5, rfl⟩

private def buildPaySlotsAllEps {N : WireNetworkSpec} (nAll L S_max validWire : ℕ)
    (SWires payOffWires : N.E → List ℕ) (payGuess : (N.E × Bool) → List ℕ) :
    List (N.E × Bool) → List TermGate → ℕ → (N.E × Bool → List CompactSlot) →
      List TermGate × ℕ × (N.E × Bool → List CompactSlot)
  | [], gs, okW, slotsMap => (gs, okW, slotsMap)
  | ep :: rest, gs, okW, slotsMap =>
    let r1 := buildPaySlotsOneEp nAll L validWire (SWires ep.1) (payOffWires ep.1)
      (payGuess ep) S_max gs okW
    let slotsMap' : (N.E × Bool) → List CompactSlot := fun ep' =>
      if ep' = ep then r1.2.2 else slotsMap ep'
    buildPaySlotsAllEps nAll L S_max validWire SWires payOffWires payGuess rest r1.1 r1.2.1
      slotsMap'

private lemma buildPaySlotsAllEps_wf_out {N : WireNetworkSpec} (nAll L S_max validWire : ℕ)
    (SWires payOffWires : N.E → List ℕ) (payGuess : (N.E × Bool) → List ℕ) :
    ∀ (ls : List (N.E × Bool)) (gs : List TermGate) (okW : ℕ)
      (slotsMap : N.E × Bool → List CompactSlot),
      GatesWF nAll gs → 0 < nextW nAll gs →
      validWire < nextW nAll gs → okW < nextW nAll gs →
      (∀ e w, w ∈ SWires e → w < nextW nAll gs) →
      (∀ e w, w ∈ payOffWires e → w < nextW nAll gs) →
      (∀ ep ∈ ls, ∀ w ∈ payGuess ep, w < nextW nAll gs) →
      (∀ e, (SWires e).length = L) → (∀ e, (payOffWires e).length = L) →
      (∀ ep ∈ ls, S_max ≤ (payGuess ep).length) →
      (∀ ep, ∀ s ∈ slotsMap ep, s.WF (nextW nAll gs) L) →
      let res := buildPaySlotsAllEps nAll L S_max validWire SWires payOffWires payGuess
        ls gs okW slotsMap
      GatesWF nAll res.1 ∧
        res.1.length ≤ gs.length + ls.length * (S_max * (11 * L + 7)) ∧
        gs.length ≤ res.1.length ∧
        res.2.1 < nextW nAll res.1 ∧
        ∀ ep, ∀ s ∈ res.2.2 ep, s.WF (nextW nAll res.1) L
  | [], gs, okW, slotsMap, hwf, _, _, hok, _, _, _, _, _, _, hsm => by
      dsimp only [buildPaySlotsAllEps]
      exact ⟨hwf, by simp, le_refl _, hok, hsm⟩
  | ep :: rest, gs, okW, slotsMap, hwf, h0, hv, hok, hS, ho, hp, hSL, hoL, hpL, hsm => by
    dsimp only [buildPaySlotsAllEps]
    have h1 := buildPaySlotsOneEp_wf_out nAll L validWire (SWires ep.1) (payOffWires ep.1)
      (payGuess ep) gs okW hwf h0 hv hok (hS ep.1) (ho ep.1)
      (hp ep List.mem_cons_self) (hSL ep.1) (hoL ep.1) S_max (hpL ep List.mem_cons_self)
    set r1 := buildPaySlotsOneEp nAll L validWire (SWires ep.1) (payOffWires ep.1)
      (payGuess ep) S_max gs okW
    have hn1 : nextW nAll gs ≤ nextW nAll r1.1 := Nat.add_le_add_left h1.2.2.1 nAll
    have h01 : 0 < nextW nAll r1.1 := lt_of_lt_of_le h0 hn1
    set slotsMap' : (N.E × Bool) → List CompactSlot := fun ep' =>
      if ep' = ep then r1.2.2 else slotsMap ep'
    have hsm' : ∀ ep', ∀ s ∈ slotsMap' ep', s.WF (nextW nAll r1.1) L := by
      intro ep' s hs
      dsimp only [slotsMap'] at hs
      split_ifs at hs
      · exact h1.2.2.2.2.2 s hs
      · exact (hsm ep' s hs).mono hn1
    have h2 := buildPaySlotsAllEps_wf_out nAll L S_max validWire SWires payOffWires payGuess
      rest r1.1 r1.2.1 slotsMap' h1.1 h01 (lt_of_lt_of_le hv hn1) h1.2.2.2.1
      (fun e w hw => lt_of_lt_of_le (hS e w hw) hn1)
      (fun e w hw => lt_of_lt_of_le (ho e w hw) hn1)
      (fun ep' hep' w hw => lt_of_lt_of_le (hp ep' (List.mem_cons_of_mem _ hep') w hw) hn1)
      hSL hoL (fun ep' hep' => hpL ep' (List.mem_cons_of_mem _ hep')) hsm'
    refine ⟨h2.1, ?_, le_trans h1.2.2.1 h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
    have hl_le := h2.2.1
    have h1_le := h1.2.1
    have hmul : (rest.length + 1) * (S_max * (11 * L + 7)) =
        S_max * (11 * L + 7) + rest.length * (S_max * (11 * L + 7)) := by ring
    simp only [List.length_cons]
    omega

private lemma buildPaySlotsAllEps_spec {N : WireNetworkSpec} (nAll L S_max validWire : ℕ)
    (SWires payOffWires : N.E → List ℕ) (payGuess : (N.E × Bool) → List ℕ) :
    ∀ (ls : List (N.E × Bool)) (_hnodup : ls.Nodup)
      {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
      (okW : ℕ) (slotsMap : N.E × Bool → List CompactSlot),
      GatesWF nAll gs → EnvMatches nAll gs init env → 0 < nextW nAll gs →
      validWire < nextW nAll gs → okW < nextW nAll gs →
      (∀ e w, w ∈ SWires e → w < nextW nAll gs) →
      (∀ e w, w ∈ payOffWires e → w < nextW nAll gs) →
      (∀ ep ∈ ls, ∀ w ∈ payGuess ep, w < nextW nAll gs) →
      (∀ e, (SWires e).length = L) → (∀ e, (payOffWires e).length = L) →
      (∀ ep ∈ ls, S_max ≤ (payGuess ep).length) →
      (∀ ep, ∀ s ∈ slotsMap ep, s.WF (nextW nAll gs) L) →
      (∀ ep ∈ ls, bitsToNat ((payOffWires ep.1).map env) + S_max ≤ 2 ^ L) →
      let res := buildPaySlotsAllEps nAll L S_max validWire SWires payOffWires payGuess
        ls gs okW slotsMap
      ∃ env', WireExt nAll gs init env res.1 env' ∧
        res.1.length ≤ gs.length + ls.length * (S_max * (11 * L + 7)) ∧
        res.2.1 < nextW nAll res.1 ∧
        (∀ ep, ∀ s ∈ res.2.2 ep, s.WF (nextW nAll res.1) L) ∧
        (∀ ep ∉ ls, res.2.2 ep = slotsMap ep) ∧
        (env' res.2.1 = true ↔
          (env okW = true ∧
            ∀ ep ∈ ls, ∀ m < S_max,
              ¬ (env validWire = true ∧ m < bitsToNat ((SWires ep.1).map env)) →
              env ((payGuess ep).getD m 0) = false)) ∧
        ∀ ep ∈ ls,
          (res.2.2 ep).length = S_max ∧
          ∀ m < S_max,
            let sl := (res.2.2 ep).getD m ⟨0, [], 0⟩
            (env' sl.act = true ↔
              env validWire = true ∧ m < bitsToNat ((SWires ep.1).map env)) ∧
            (env' sl.act = true →
              bitsToNat (sl.dest.map env') = bitsToNat ((payOffWires ep.1).map env) + m ∧
              env' sl.val = env ((payGuess ep).getD m 0))
  | [], _, gs, init, env, okW, slotsMap, _, hm, _, _, hok, _, _, _, _, _, _, hsm, _ => by
      dsimp only [buildPaySlotsAllEps]
      refine ⟨env, wireExt_refl hm,
        by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]; exact le_refl _,
        hok, hsm, fun _ _ => rfl, ?_, fun _ hmem => by cases hmem⟩
      exact ⟨fun h => ⟨h, fun _ hmem => by cases hmem⟩, fun h => h.1⟩
  | ep :: rest, _hnodup, gs, init, env, okW, slotsMap, hwf, hm, h0, hv, hok, hS, ho, hp,
      hSL, hoL, hpL, hsm, hbd => by
    dsimp only [buildPaySlotsAllEps]
    obtain ⟨ep_notin, rest_nodup⟩ := List.nodup_cons.mp _hnodup
    have h1wf := buildPaySlotsOneEp_wf_out nAll L validWire (SWires ep.1) (payOffWires ep.1)
      (payGuess ep) gs okW hwf h0 hv hok (hS ep.1) (ho ep.1)
      (hp ep List.mem_cons_self) (hSL ep.1) (hoL ep.1) S_max (hpL ep List.mem_cons_self)
    obtain ⟨e1, hx1, hl1, hw_ok1, hlen1, hwf1, hok1, hslot1⟩ :=
      buildPaySlotsOneEp_spec nAll L validWire (SWires ep.1) (payOffWires ep.1)
        (payGuess ep) hwf hm h0 hv hok (hS ep.1) (ho ep.1)
        (hp ep List.mem_cons_self) (hSL ep.1) (hoL ep.1) S_max
        (hpL ep List.mem_cons_self) (hbd ep List.mem_cons_self)
    set r1 := buildPaySlotsOneEp nAll L validWire (SWires ep.1) (payOffWires ep.1)
      (payGuess ep) S_max gs okW
    have hn1 : nextW nAll gs ≤ nextW nAll r1.1 := Nat.add_le_add_left hx1.2.1 nAll
    have h01 : 0 < nextW nAll r1.1 := lt_of_lt_of_le h0 hn1
    set slotsMap' : (N.E × Bool) → List CompactSlot := fun ep' =>
      if ep' = ep then r1.2.2 else slotsMap ep'
    have hsm' : ∀ ep', ∀ s ∈ slotsMap' ep', s.WF (nextW nAll r1.1) L := by
      intro ep' s hs
      dsimp only [slotsMap'] at hs
      split_ifs at hs
      · exact hwf1 s hs
      · exact (hsm ep' s hs).mono hn1
    have hbd' : ∀ ep' ∈ rest, bitsToNat ((payOffWires ep'.1).map e1) + S_max ≤ 2 ^ L := by
      intro ep' hep'
      rw [wireExt_map_eval hx1 (ho ep'.1)]
      exact hbd ep' (List.mem_cons_of_mem _ hep')
    obtain ⟨e2, hx2, hl2, hw_ok2, hwf2, hnot_in, hok2, hslot2⟩ :=
      buildPaySlotsAllEps_spec nAll L S_max validWire SWires payOffWires payGuess
        rest rest_nodup r1.2.1 slotsMap' h1wf.1 hx1.1 h01 (lt_of_lt_of_le hv hn1) hw_ok1
        (fun e w hw => lt_of_lt_of_le (hS e w hw) hn1)
        (fun e w hw => lt_of_lt_of_le (ho e w hw) hn1)
        (fun ep' hep' w hw => lt_of_lt_of_le (hp ep' (List.mem_cons_of_mem _ hep') w hw) hn1)
        hSL hoL (fun ep' hep' => hpL ep' (List.mem_cons_of_mem _ hep')) hsm' hbd'
    have hx12 := wireExt_trans hx1 hx2
    refine ⟨e2, hx12, ?_, hw_ok2, hwf2, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      have hmul : (rest.length + 1) * (S_max * (11 * L + 7)) =
          S_max * (11 * L + 7) + rest.length * (S_max * (11 * L + 7)) := by ring
      omega
    · intro ep' hep'
      have hne : ep' ≠ ep := fun heq => hep' (heq ▸ List.mem_cons_self)
      have hnot_rest : ep' ∉ rest := fun hr => hep' (List.mem_cons_of_mem _ hr)
      rw [hnot_in ep' hnot_rest]
      dsimp only [slotsMap']
      rw [if_neg hne]
    · rw [hok2, hok1, hx1.2.2 _ hv]
      have hconv : (∀ ep' ∈ rest, ∀ m < S_max,
          ¬ (env validWire = true ∧ m < bitsToNat ((SWires ep'.1).map e1)) →
          e1 ((payGuess ep').getD m 0) = false) ↔
          (∀ ep' ∈ rest, ∀ m < S_max,
          ¬ (env validWire = true ∧ m < bitsToNat ((SWires ep'.1).map env)) →
          env ((payGuess ep').getD m 0) = false) := by
        refine ⟨fun h ep' hep' m hm => ?_, fun h ep' hep' m hm => ?_⟩
        · have hpm : (payGuess ep').getD m 0 ∈ payGuess ep' := by
            simp only [List.getD, List.getElem?_eq_getElem
              (lt_of_lt_of_le hm (hpL ep' (List.mem_cons_of_mem _ hep')))]
            exact List.getElem_mem _
          have h' := h ep' hep' m hm
          rw [wireExt_map_eval hx1 (hS ep'.1)] at h'
          rw [← hx1.2.2 _ (hp ep' (List.mem_cons_of_mem _ hep') _ hpm)]
          exact h'
        · have hpm : (payGuess ep').getD m 0 ∈ payGuess ep' := by
            simp only [List.getD, List.getElem?_eq_getElem
              (lt_of_lt_of_le hm (hpL ep' (List.mem_cons_of_mem _ hep')))]
            exact List.getElem_mem _
          have h' := h ep' hep' m hm
          rw [← wireExt_map_eval hx1 (hS ep'.1)] at h'
          rw [hx1.2.2 _ (hp ep' (List.mem_cons_of_mem _ hep') _ hpm)]
          exact h'
      rw [hconv]
      constructor
      · rintro ⟨⟨hok_e, hm_ep⟩, hm_rest⟩
        refine ⟨hok_e, fun ep' hep' => ?_⟩
        rcases List.mem_cons.mp hep' with rfl | hrest
        · exact hm_ep
        · exact hm_rest ep' hrest
      · rintro ⟨hok_e, hm_all⟩
        exact ⟨⟨hok_e, hm_all ep List.mem_cons_self⟩,
          fun ep' hep' => hm_all ep' (List.mem_cons_of_mem _ hep')⟩
    · intro ep' hep'
      rcases List.mem_cons.mp hep' with rfl | hrest
      · rw [hnot_in ep' ep_notin]
        dsimp only [slotsMap']
        rw [if_pos rfl]
        refine ⟨hlen1, fun m hm => ?_⟩
        have hmem_s : r1.2.2[m]'(by rw [hlen1]; exact hm) ∈ r1.2.2 := List.getElem_mem _
        have hsw := hwf1 _ hmem_s
        have hget : r1.2.2.getD m ⟨0, [], 0⟩ = r1.2.2[m]'(by rw [hlen1]; exact hm) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen1]; exact hm),
            Option.getD_some]
        rw [hget, hx2.2.2 _ hsw.1, hx2.2.2 _ hsw.2.2.2, wireExt_map_eval hx2 hsw.2.2.1, ← hget]
        exact hslot1 m hm
      · obtain ⟨hlen_r, hspec_r⟩ := hslot2 ep' hrest
        refine ⟨hlen_r, fun m hm => ?_⟩
        have hspec := hspec_r m hm
        rw [hx1.2.2 _ hv, wireExt_map_eval hx1 (hS ep'.1),
          wireExt_map_eval hx1 (ho ep'.1)] at hspec
        have hpm : (payGuess ep').getD m 0 ∈ payGuess ep' := by
          simp only [List.getD, List.getElem?_eq_getElem
            (lt_of_lt_of_le hm (hpL ep' (List.mem_cons_of_mem _ hrest)))]
          exact List.getElem_mem _
        rw [hx1.2.2 _ (hp ep' (List.mem_cons_of_mem _ hrest) _ hpm)] at hspec
        exact hspec

private lemma mkBitsTT_out_len (n₀ m_gj : ℕ) (gjInputs : List ℕ)
    (fn : ℕ → (Fin m_gj → Bool) → Bool) :
    ∀ (len : ℕ) (gs : List TermGate), (mkBitsTT n₀ m_gj gjInputs fn len gs).2.length = len
  | 0, _ => rfl
  | len + 1, gs => by
    dsimp only [mkBitsTT]
    rw [List.length_append, List.length_singleton, mkBitsTT_out_len n₀ m_gj gjInputs fn len gs]

private lemma mkEdgesTT_out_len {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) (b_S n₀ m_gj : ℕ) (gjInputs : List ℕ)
    (splitGJ : (Fin m_gj → Bool) → (N.E → Fin T.KE) × ℕ) :
    ∀ (ls : List N.E) (gs : List TermGate) (e : N.E), e ∈ ls →
      (lookupVec e (mkEdgesTT T gI b_S n₀ m_gj gjInputs splitGJ ls gs).2).length = b_S
  | [], _, _, h => by cases h
  | x :: xs, gs, e, he => by
    dsimp only [mkEdgesTT, lookupVec]
    split_ifs with hx
    · subst hx; exact mkBitsTT_out_len _ _ _ _ _ _
    · exact mkEdgesTT_out_len T gI b_S n₀ m_gj gjInputs splitGJ xs _ e
        ((List.mem_cons.mp he).resolve_left hx)

private lemma stepTruthTableGadget_out_lens {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (gI : N.I → Fin T.KI) (v₀ : N.V)
    (b_KE s_max S_max b_s b_S d_max n₀ : ℕ) (gs : List TermGate)
    (gEWires : N.E → List ℕ) (jWires demSrcChunk demDstChunk supChunk : List ℕ) :
    let res := stepTruthTableGadget T gI v₀ b_KE s_max S_max b_s b_S d_max n₀ gs
      gEWires jWires demSrcChunk demDstChunk supChunk
    res.2.2.1.length = b_s ∧ res.2.2.2.1.length = s_max ∧
      ∀ e, (res.2.2.2.2.1 e).length = b_S := by
  dsimp only [stepTruthTableGadget]
  refine ⟨mkBitsTT_out_len _ _ _ _ _ _, mkBitsTT_out_len _ _ _ _ _ _, fun e => ?_⟩
  apply mkEdgesTT_out_len
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨Fintype.equivFin N.E e, Equiv.symm_apply_apply _ _⟩

private lemma padBitsWires_out_len (n₀ : ℕ) (gs : List TermGate) (xs : List ℕ) (W : ℕ)
    (hlen : xs.length ≤ W) : (padBitsWires n₀ gs xs W).2.length = W := by
  dsimp only [padBitsWires]
  rw [List.length_append, (constNatWires_len_eq n₀ gs (W - xs.length) 0).2]
  omega

private structure SlotStreamData (env : ℕ → Bool) (slots : List CompactSlot)
    (off₀ : ℕ) (bits : List Bool) (act : ℕ → Prop) (dest : ℕ → ℕ) (val : ℕ → Bool) : Prop where
  hlen : bits.length ≤ slots.length
  hslot : ∀ m < slots.length,
    let sl := slots.getD m ⟨0, [], 0⟩
    (env sl.act = true ↔ act m) ∧
      (act m → bitsToNat (sl.dest.map env) = dest m ∧ env sl.val = val m)
  hmono : ∀ m₁ m₂, m₁ < m₂ → m₁ < slots.length → m₂ < slots.length → act m₁ → act m₂ →
    dest m₁ < dest m₂ ∧ dest m₂ - dest m₁ ≤ m₂ - m₁
  hdest : ∀ m < slots.length, act m →
    off₀ ≤ dest m ∧ dest m < off₀ + bits.length ∧
      dest m - off₀ ≤ m ∧ (off₀ + bits.length) - dest m ≤ slots.length - m
  hsurj : ∀ u < bits.length, ∃ m < slots.length,
    act m ∧ dest m = off₀ + u ∧ val m = bits.getD u false

private def SlotStreamEncodes (env : ℕ → Bool) (slots : List CompactSlot)
    (off₀ : ℕ) (bits : List Bool) : Prop :=
  ∃ (act : ℕ → Prop) (dest : ℕ → ℕ) (val : ℕ → Bool),
    SlotStreamData env slots off₀ bits act dest val

private lemma slotStreamEncodes_nil (env : ℕ → Bool) (off₀ : ℕ) :
    SlotStreamEncodes env [] off₀ [] :=
  ⟨fun _ => False, fun _ => 0, fun _ => false,
    { hlen := le_refl _
      hslot := fun _m hm => absurd hm (Nat.not_lt_zero _)
      hmono := fun _m₁ _ _ hm1 => absurd hm1 (Nat.not_lt_zero _)
      hdest := fun _m hm => absurd hm (Nat.not_lt_zero _)
      hsurj := fun _u hu => absurd hu (Nat.not_lt_zero _) }⟩

private lemma slotStreamEncodes_mono_ext {n₀ L : ℕ} {gs₁ gs₂ : List TermGate}
    {init : List Bool} {e₁ e₂ : ℕ → Bool} {slots : List CompactSlot} {off₀ : ℕ} {bits : List Bool}
    (hx : WireExt n₀ gs₁ init e₁ gs₂ e₂) (hwf : ∀ s ∈ slots, s.WF (nextW n₀ gs₁) L)
    (h : SlotStreamEncodes e₁ slots off₀ bits) :
    SlotStreamEncodes e₂ slots off₀ bits := by
  rcases h with ⟨act, dest, val, h⟩
  refine ⟨act, dest, val, ⟨h.hlen, fun m hm => ?_, h.hmono, h.hdest, h.hsurj⟩⟩
  have hsm : slots.getD m ⟨0, [], 0⟩ ∈ slots := by
    simp only [List.getD, List.getElem?_eq_getElem hm]; exact List.getElem_mem _
  have hsw := hwf _ hsm
  dsimp only
  rw [hx.2.2 _ hsw.1, hx.2.2 _ hsw.2.2.2, wireExt_map_eval hx hsw.2.2.1]
  exact h.hslot m hm

private lemma slotStreamEncodes_append {env : ℕ → Bool} {s₁ s₂ : List CompactSlot}
    {off₀ : ℕ} {b₁ b₂ : List Bool}
    (h1 : SlotStreamEncodes env s₁ off₀ b₁)
    (h2 : SlotStreamEncodes env s₂ (off₀ + b₁.length) b₂) :
    SlotStreamEncodes env (s₁ ++ s₂) off₀ (b₁ ++ b₂) := by
  rcases h1 with ⟨act₁, dest₁, val₁, h1⟩
  rcases h2 with ⟨act₂, dest₂, val₂, h2⟩
  refine ⟨fun m => if m < s₁.length then act₁ m else act₂ (m - s₁.length),
    fun m => if m < s₁.length then dest₁ m else dest₂ (m - s₁.length),
    fun m => if m < s₁.length then val₁ m else val₂ (m - s₁.length), ?_⟩
  refine
    { hlen := by simp only [List.length_append]; exact Nat.add_le_add h1.hlen h2.hlen
      hslot := fun m hm => by
        simp only [List.length_append] at hm
        by_cases hm1 : m < s₁.length
        · have hget : (s₁ ++ s₂).getD m ⟨0, [], 0⟩ = s₁.getD m ⟨0, [], 0⟩ := by
            simp only [List.getD, List.getElem?_append_left hm1]
          simp only [hget, if_pos hm1]
          exact h1.hslot m hm1
        · have hm2 : m - s₁.length < s₂.length := by omega
          have hge : s₁.length ≤ m := Nat.le_of_not_lt hm1
          have hget : (s₁ ++ s₂).getD m ⟨0, [], 0⟩ = s₂.getD (m - s₁.length) ⟨0, [], 0⟩ := by
            simp only [List.getD, List.getElem?_append_right hge]
          simp only [hget, if_neg hm1]
          exact h2.hslot (m - s₁.length) hm2
      hmono := fun m₁ m₂ hm12 hm1 hm2 ha1 ha2 => by
        simp only [List.length_append] at hm1 hm2
        by_cases hlt1 : m₁ < s₁.length <;> by_cases hlt2 : m₂ < s₁.length
        · simp only [if_pos hlt1, if_pos hlt2] at ha1 ha2 ⊢
          exact h1.hmono m₁ m₂ hm12 hlt1 hlt2 ha1 ha2
        · simp only [if_pos hlt1, if_neg hlt2] at ha1 ha2 ⊢
          have hm2' : m₂ - s₁.length < s₂.length := by omega
          have hd1 := h1.hdest m₁ hlt1 ha1
          have hd2 := h2.hdest (m₂ - s₁.length) hm2' ha2
          refine ⟨lt_of_lt_of_le hd1.2.1 hd2.1, ?_⟩
          omega
        · omega
        · simp only [if_neg hlt1, if_neg hlt2] at ha1 ha2 ⊢
          have hm1' : m₁ - s₁.length < s₂.length := by omega
          have hm2' : m₂ - s₁.length < s₂.length := by omega
          have hm' : m₁ - s₁.length < m₂ - s₁.length := by omega
          have hres := h2.hmono (m₁ - s₁.length) (m₂ - s₁.length) hm' hm1' hm2' ha1 ha2
          exact ⟨hres.1, le_trans hres.2 (by omega)⟩
      hdest := fun m hm ha => by
        simp only [List.length_append] at hm ⊢
        by_cases hm1 : m < s₁.length
        · simp only [if_pos hm1] at ha ⊢
          have hd := h1.hdest m hm1 ha
          have hlen2 := h2.hlen
          refine ⟨hd.1, by omega, hd.2.2.1, by omega⟩
        · simp only [if_neg hm1] at ha ⊢
          have hm2 : m - s₁.length < s₂.length := by omega
          have hd := h2.hdest (m - s₁.length) hm2 ha
          have hlen1 := h1.hlen
          refine ⟨by omega, by omega, by omega, by omega⟩
      hsurj := fun u hu => by
        simp only [List.length_append] at hu
        by_cases hu1 : u < b₁.length
        · obtain ⟨m, hm1, ha, hd, hv⟩ := h1.hsurj u hu1
          have hget : (b₁ ++ b₂).getD u false = b₁.getD u false := by
            simp only [List.getD, List.getElem?_append_left hu1]
          refine ⟨m, by simp only [List.length_append]; omega, ?_⟩
          simp only [if_pos hm1, hget]
          exact ⟨ha, hd, hv⟩
        · have hu2 : u - b₁.length < b₂.length := by omega
          obtain ⟨m, hm2, ha, hd, hv⟩ := h2.hsurj (u - b₁.length) hu2
          have hge : b₁.length ≤ u := Nat.le_of_not_lt hu1
          have hget : (b₁ ++ b₂).getD u false = b₂.getD (u - b₁.length) false := by
            simp only [List.getD, List.getElem?_append_right hge]
          have hnot : ¬ (s₁.length + m < s₁.length) := by omega
          refine ⟨s₁.length + m, by simp only [List.length_append]; omega, ?_⟩
          simp only [if_neg hnot, Nat.add_sub_cancel_left, hget]
          exact ⟨ha, by omega, hv⟩ }

private lemma slotStreamEncodes_of_step (env : ℕ → Bool) (slots : List CompactSlot)
    (off₀ : ℕ) (bits : List Bool) (hlen : bits.length ≤ slots.length)
    (hslot : ∀ m < slots.length,
      let sl := slots.getD m ⟨0, [], 0⟩
      (env sl.act = true ↔ m < bits.length) ∧
        (env sl.act = true → bitsToNat (sl.dest.map env) = off₀ + m ∧
          env sl.val = bits.getD m false)) :
    SlotStreamEncodes env slots off₀ bits :=
  ⟨fun m => m < bits.length, fun m => off₀ + m, fun m => bits.getD m false,
    { hlen := hlen
      hslot := fun m hm =>
        let hs := hslot m hm
        ⟨hs.1, fun h => hs.2 (hs.1.mpr h)⟩
      hmono := fun _ _ hm12 _ _ _ _ => ⟨by omega, by omega⟩
      hdest := fun m hm ha => ⟨Nat.le_add_right _ _, by omega, by omega, by omega⟩
      hsurj := fun u hu => ⟨u, lt_of_lt_of_le hu hlen, hu, rfl, rfl⟩ }⟩

private def padEdgesWires {N : WireNetworkSpec} (nAll L : ℕ)
    (ws : N.E → List ℕ) : List N.E → List TermGate → List TermGate × (N.E → List ℕ)
  | [], gs => (gs, ws)
  | e :: rest, gs =>
    let rPad := padBitsWires nAll gs (ws e) L
    let ws' : N.E → List ℕ := fun e' => if e' = e then rPad.2 else ws e'
    padEdgesWires nAll L ws' rest rPad.1

private lemma padEdgesWires_wf_out {N : WireNetworkSpec} (nAll L : ℕ) :
    ∀ (ls : List N.E) (ws : N.E → List ℕ) (gs : List TermGate),
      GatesWF nAll gs → 0 < nextW nAll gs →
      (∀ e w, w ∈ ws e → w < nextW nAll gs) →
      (∀ e, (ws e).length ≤ L) →
      let res := padEdgesWires nAll L ws ls gs
      GatesWF nAll res.1 ∧
        res.1.length ≤ gs.length + ls.length * L ∧
        gs.length ≤ res.1.length ∧
        (∀ e w, w ∈ res.2 e → w < nextW nAll res.1) ∧
        (∀ e ∈ ls, (res.2 e).length = L) ∧
        (∀ e ∉ ls, res.2 e = ws e)
  | [], ws, gs, hwf, _, hw, _ => by
      dsimp only [padEdgesWires]
      exact ⟨hwf, by simp, le_refl _, hw, fun _ h => False.elim (List.not_mem_nil h),
        fun _ _ => rfl⟩
  | e :: rest, ws, gs, hwf, h0, hw, hlen => by
    dsimp only [padEdgesWires]
    have hpad := padBitsWires_wf_out nAll gs hwf h0 (ws e) L (hw e)
    set rPad := padBitsWires nAll gs (ws e) L
    have hpad_len : rPad.1.length = gs.length + (L - (ws e).length) := by
      simp [rPad, padBitsWires, (constNatWires_len_eq nAll gs (L - (ws e).length) 0).1]
    have hpad_out : rPad.2.length = L := padBitsWires_out_len nAll gs (ws e) L (hlen e)
    have hn1 : nextW nAll gs ≤ nextW nAll rPad.1 := Nat.add_le_add_left hpad.2.1 nAll
    have h01 : 0 < nextW nAll rPad.1 := lt_of_lt_of_le h0 hn1
    set ws' : N.E → List ℕ := fun e' => if e' = e then rPad.2 else ws e'
    have hw' : ∀ e' w, w ∈ ws' e' → w < nextW nAll rPad.1 := by
      intro e' w hwe'
      dsimp only [ws'] at hwe'
      split_ifs at hwe'
      · exact hpad.2.2 w hwe'
      · exact lt_of_lt_of_le (hw e' w hwe') hn1
    have hlen' : ∀ e', (ws' e').length ≤ L := by
      intro e'; dsimp only [ws']; split_ifs
      · exact hpad_out.le
      · exact hlen e'
    have hrec := padEdgesWires_wf_out nAll L rest ws' rPad.1 hpad.1 h01 hw' hlen'
    refine ⟨hrec.1, ?_, le_trans hpad.2.1 hrec.2.2.1, hrec.2.2.2.1, ?_, ?_⟩
    · have hl := hrec.2.1
      simp only [List.length_cons]
      have hmul : (rest.length + 1) * L = L + rest.length * L := by ring
      omega
    · intro e' he'
      by_cases hrest : e' ∈ rest
      · exact hrec.2.2.2.2.1 e' hrest
      · have heq : e' = e := (List.mem_cons.mp he').resolve_right hrest
        rw [hrec.2.2.2.2.2 e' hrest]
        dsimp only [ws']; rw [if_pos heq]; exact hpad_out
    · intro e' he'
      have hne : e' ≠ e := fun h => he' (h ▸ List.mem_cons_self)
      have hnot : e' ∉ rest := fun h => he' (List.mem_cons_of_mem _ h)
      rw [hrec.2.2.2.2.2 e' hnot]
      dsimp only [ws']; rw [if_neg hne]

private lemma padEdgesWires_spec {N : WireNetworkSpec} (nAll L : ℕ) :
    ∀ (ls : List N.E) (ws : N.E → List ℕ)
      {gs : List TermGate} {init : List Bool} {env : ℕ → Bool},
      GatesWF nAll gs → EnvMatches nAll gs init env → 0 < nextW nAll gs →
      (∀ e w, w ∈ ws e → w < nextW nAll gs) →
      (∀ e, (ws e).length ≤ L) →
      let res := padEdgesWires nAll L ws ls gs
      ∃ env', WireExt nAll gs init env res.1 env' ∧
        res.1.length ≤ gs.length + ls.length * L ∧
        (∀ e w, w ∈ res.2 e → w < nextW nAll res.1) ∧
        (∀ e ∈ ls, (res.2 e).length = L ∧
          bitsToNat ((res.2 e).map env') = bitsToNat ((ws e).map env)) ∧
        (∀ e ∉ ls, res.2 e = ws e)
  | [], ws, gs, init, env, _, hm, _, hw, _ => by
      dsimp only [padEdgesWires]
      exact ⟨env, wireExt_refl hm, by simp, hw, fun _ h => False.elim (List.not_mem_nil h),
        fun _ _ => rfl⟩
  | e :: rest, ws, gs, init, env, hwf, hm, h0, hw, hlen => by
    dsimp only [padEdgesWires]
    have hwf_out := padEdgesWires_wf_out nAll L (e :: rest) ws gs hwf h0 hw hlen
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ :=
      padBitsWires_spec hm h0 (ws e) L (hw e) (hlen e)
    set rPad := padBitsWires nAll gs (ws e) L
    have hpad_wf := padBitsWires_wf_out nAll gs hwf h0 (ws e) L (hw e)
    have hn1 : nextW nAll gs ≤ nextW nAll rPad.1 := Nat.add_le_add_left hx1.2.1 nAll
    have h01 : 0 < nextW nAll rPad.1 := lt_of_lt_of_le h0 hn1
    set ws' : N.E → List ℕ := fun e' => if e' = e then rPad.2 else ws e'
    have hw' : ∀ e' w, w ∈ ws' e' → w < nextW nAll rPad.1 := by
      intro e' w hwe'; dsimp only [ws'] at hwe'; split_ifs at hwe'
      · exact hw1 w hwe'
      · exact lt_of_lt_of_le (hw e' w hwe') hn1
    have hlen' : ∀ e', (ws' e').length ≤ L := by
      intro e'; dsimp only [ws']; split_ifs
      · exact hlen1.le
      · exact hlen e'
    obtain ⟨e2, hx2, hl2, hw2, hspec2, hnot2⟩ :=
      padEdgesWires_spec nAll L rest ws' hpad_wf.1 hx1.1 h01 hw' hlen'
    have hx12 := wireExt_trans hx1 hx2
    refine ⟨e2, hx12, hwf_out.2.1, hw2, ?_, hwf_out.2.2.2.2.2⟩
    intro e' he'
    by_cases hrest : e' ∈ rest
    · obtain ⟨hl_r, hv_r⟩ := hspec2 e' hrest
      refine ⟨hl_r, ?_⟩
      rw [hv_r]
      dsimp only [ws']
      split_ifs with heq
      · subst heq
        exact he1
      · rw [wireExt_map_eval hx1 (hw e')]
    · have heq : e' = e := (List.mem_cons.mp he').resolve_right hrest
      subst heq
      rw [hnot2 e' hrest]
      dsimp only [ws']; rw [if_pos rfl]
      rw [wireExt_map_eval hx2 hw1]
      exact ⟨hlen1, he1⟩

private def mapEdgesAdd {N : WireNetworkSpec} (nAll L : ℕ)
    (acc delta : N.E → List ℕ) : List N.E → List TermGate → List TermGate × (N.E → List ℕ)
  | [], gs => (gs, acc)
  | e :: rest, gs =>
    let rPad := padBitsWires nAll gs (delta e) L
    let rAdd := addBitsWires nAll rPad.1 (acc e) rPad.2
    let acc' : N.E → List ℕ := fun e' => if e' = e then rAdd.2 else acc e'
    mapEdgesAdd nAll L acc' delta rest rAdd.1

private lemma mapEdgesAdd_wf_out {N : WireNetworkSpec} (nAll L : ℕ) :
    ∀ (ls : List N.E) (acc delta : N.E → List ℕ) (gs : List TermGate),
      GatesWF nAll gs → 0 < nextW nAll gs →
      (∀ e w, w ∈ acc e → w < nextW nAll gs) →
      (∀ e w, w ∈ delta e → w < nextW nAll gs) →
      (∀ e, (acc e).length = L) → (∀ e, (delta e).length ≤ L) →
      let res := mapEdgesAdd nAll L acc delta ls gs
      GatesWF nAll res.1 ∧
        res.1.length ≤ gs.length + ls.length * (6 * L + 1) ∧
        gs.length ≤ res.1.length ∧
        (∀ e w, w ∈ res.2 e → w < nextW nAll res.1) ∧
        (∀ e, (res.2 e).length = L) ∧
        (∀ e ∉ ls, res.2 e = acc e)
  | [], acc, _, gs, hwf, _, ha, _, haL, _ => by
      dsimp only [mapEdgesAdd]
      exact ⟨hwf, by simp, le_refl _, ha, haL, fun _ _ => rfl⟩
  | e :: rest, acc, delta, gs, hwf, h0, ha, hd, haL, hdL => by
    dsimp only [mapEdgesAdd]
    have hpad := padBitsWires_wf_out nAll gs hwf h0 (delta e) L (hd e)
    set rPad := padBitsWires nAll gs (delta e) L
    have hpad_l : rPad.1.length = gs.length + (L - (delta e).length) := by
      dsimp only [rPad, padBitsWires]
      exact (constNatWires_len_eq nAll gs (L - (delta e).length) 0).1
    have hpad_out : rPad.2.length = L := padBitsWires_out_len nAll gs (delta e) L (hdL e)
    have hn1 : nextW nAll gs ≤ nextW nAll rPad.1 := Nat.add_le_add_left hpad.2.1 nAll
    have h01 : 0 < nextW nAll rPad.1 := lt_of_lt_of_le h0 hn1
    have hadd := addBitsWires_wf_out nAll rPad.1 hpad.1 h01 (acc e) rPad.2
      (fun w hw => lt_of_lt_of_le (ha e w hw) hn1) hpad.2.2
    have hadd_l := addBitsWires_len_eq nAll rPad.1 (acc e) rPad.2 (by rw [haL e, hpad_out])
    have hadd1 : (addBitsWires nAll rPad.1 (acc e) rPad.2).1.length =
        rPad.1.length + 5 * L + 1 := by rw [hadd_l.1, haL e]
    set rAdd := addBitsWires nAll rPad.1 (acc e) rPad.2
    have hn2 : nextW nAll rPad.1 ≤ nextW nAll rAdd.1 := Nat.add_le_add_left hadd.2.1 nAll
    have h02 : 0 < nextW nAll rAdd.1 := lt_of_lt_of_le h01 hn2
    set acc' : N.E → List ℕ := fun e' => if e' = e then rAdd.2 else acc e'
    have ha' : ∀ e' w, w ∈ acc' e' → w < nextW nAll rAdd.1 := by
      intro e' w hw; dsimp only [acc'] at hw; split_ifs at hw
      · exact hadd.2.2 w hw
      · exact lt_of_lt_of_le (ha e' w hw) (le_trans hn1 hn2)
    have hd' : ∀ e' w, w ∈ delta e' → w < nextW nAll rAdd.1 := fun e' w hw =>
      lt_of_lt_of_le (hd e' w hw) (le_trans hn1 hn2)
    have haL' : ∀ e', (acc' e').length = L := by
      intro e'; dsimp only [acc']; split_ifs
      · rw [hadd_l.2, haL e]
      · exact haL e'
    have hrec := mapEdgesAdd_wf_out nAll L rest acc' delta rAdd.1 hadd.1 h02 ha' hd' haL' hdL
    refine ⟨hrec.1, ?_, le_trans hpad.2.1 (le_trans hadd.2.1 hrec.2.2.1),
      hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
    · have hl := hrec.2.1
      simp only [List.length_cons]
      have hmul : (rest.length + 1) * (6 * L + 1) = (6 * L + 1) + rest.length * (6 * L + 1) := by
        ring
      omega
    · intro e' he'
      have hne : e' ≠ e := fun h => he' (h ▸ List.mem_cons_self)
      have hnot : e' ∉ rest := fun h => he' (List.mem_cons_of_mem _ h)
      rw [hrec.2.2.2.2.2 e' hnot]
      dsimp only [acc']; rw [if_neg hne]

private lemma mapEdgesAdd_spec {N : WireNetworkSpec} (nAll L : ℕ) :
    ∀ (ls : List N.E) (_hnodup : ls.Nodup) (acc delta : N.E → List ℕ)
      {gs : List TermGate} {init : List Bool} {env : ℕ → Bool},
      GatesWF nAll gs → EnvMatches nAll gs init env → 0 < nextW nAll gs →
      (∀ e w, w ∈ acc e → w < nextW nAll gs) →
      (∀ e w, w ∈ delta e → w < nextW nAll gs) →
      (∀ e, (acc e).length = L) → (∀ e, (delta e).length ≤ L) →
      (∀ e ∈ ls, bitsToNat ((acc e).map env) + bitsToNat ((delta e).map env) < 2 ^ L) →
      let res := mapEdgesAdd nAll L acc delta ls gs
      ∃ env', WireExt nAll gs init env res.1 env' ∧
        res.1.length ≤ gs.length + ls.length * (6 * L + 1) ∧
        (∀ e w, w ∈ res.2 e → w < nextW nAll res.1) ∧
        (∀ e, (res.2 e).length = L) ∧
        (∀ e ∈ ls, bitsToNat ((res.2 e).map env') =
          bitsToNat ((acc e).map env) + bitsToNat ((delta e).map env)) ∧
        (∀ e ∉ ls, res.2 e = acc e)
  | [], _, acc, _, gs, init, env, _, hm, _, ha, _, haL, _, _ => by
      dsimp only [mapEdgesAdd]
      exact ⟨env, wireExt_refl hm, by simp, ha, haL, fun _ h => False.elim (List.not_mem_nil h),
        fun _ _ => rfl⟩
  | e :: rest, _hnodup, acc, delta, gs, init, env, hwf, hm, h0, ha, hd, haL, hdL, hbd => by
    dsimp only [mapEdgesAdd]
    obtain ⟨he_notin, rest_nodup⟩ := List.nodup_cons.mp _hnodup
    have hwf_out := mapEdgesAdd_wf_out nAll L (e :: rest) acc delta gs hwf h0 ha hd haL hdL
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ :=
      padBitsWires_spec hm h0 (delta e) L (hd e) (hdL e)
    set rPad := padBitsWires nAll gs (delta e) L
    have hpad_wf := padBitsWires_wf_out nAll gs hwf h0 (delta e) L (hd e)
    have hn1 : nextW nAll gs ≤ nextW nAll rPad.1 := Nat.add_le_add_left hx1.2.1 nAll
    have h01 : 0 < nextW nAll rPad.1 := lt_of_lt_of_le h0 hn1
    have hno : bitsToNat ((acc e).map e1) + bitsToNat (rPad.2.map e1) < 2 ^ (acc e).length := by
      rw [wireExt_map_eval hx1 (ha e), he1, haL e]
      exact hbd e List.mem_cons_self
    obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ := addBitsWires_spec hx1.1 h01 (acc e) rPad.2
      (by rw [haL e, hlen1]) (fun w hw => lt_of_lt_of_le (ha e w hw) hn1) hw1 hno
    set rAdd := addBitsWires nAll rPad.1 (acc e) rPad.2
    have hadd_wf := addBitsWires_wf_out nAll rPad.1 hpad_wf.1 h01 (acc e) rPad.2
      (fun w hw => lt_of_lt_of_le (ha e w hw) hn1) hpad_wf.2.2
    have hx12 := wireExt_trans hx1 hx2
    have hn12 : nextW nAll gs ≤ nextW nAll rAdd.1 := Nat.add_le_add_left hx12.2.1 nAll
    have h02 : 0 < nextW nAll rAdd.1 := lt_of_lt_of_le h0 hn12
    set acc' : N.E → List ℕ := fun e' => if e' = e then rAdd.2 else acc e'
    have ha' : ∀ e' w, w ∈ acc' e' → w < nextW nAll rAdd.1 := by
      intro e' w hw; dsimp only [acc'] at hw; split_ifs at hw
      · exact hw2 w hw
      · exact lt_of_lt_of_le (ha e' w hw) hn12
    have hd' : ∀ e' w, w ∈ delta e' → w < nextW nAll rAdd.1 := fun e' w hw =>
      lt_of_lt_of_le (hd e' w hw) hn12
    have haL' : ∀ e', (acc' e').length = L := by
      intro e'; dsimp only [acc']; split_ifs
      · rw [hlen2, haL e]
      · exact haL e'
    have hbd' : ∀ e' ∈ rest,
        bitsToNat ((acc' e').map e2) + bitsToNat ((delta e').map e2) < 2 ^ L := by
      intro e' he'
      have hne : e' ≠ e := fun h => he_notin (h ▸ he')
      dsimp only [acc']; rw [if_neg hne]
      rw [wireExt_map_eval hx12 (ha e'), wireExt_map_eval hx12 (hd e')]
      exact hbd e' (List.mem_cons_of_mem _ he')
    obtain ⟨e3, hx3, hl3, hw3, haL3, hspec3, hnot3⟩ :=
      mapEdgesAdd_spec nAll L rest rest_nodup acc' delta hadd_wf.1 hx2.1 h02 ha' hd' haL' hdL hbd'
    have hx13 := wireExt_trans hx12 hx3
    refine ⟨e3, hx13, hwf_out.2.1, hw3, haL3, ?_, hwf_out.2.2.2.2.2⟩
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | hrest
    · rw [hnot3 e' he_notin]
      dsimp only [acc']; rw [if_pos rfl]
      rw [wireExt_map_eval hx3 hw2, he2, wireExt_map_eval hx1 (ha e'), he1]
    · have hne : e' ≠ e := fun h => he_notin (h ▸ hrest)
      rw [hspec3 e' hrest]
      dsimp only [acc']; rw [if_neg hne]
      rw [wireExt_map_eval hx12 (ha e'), wireExt_map_eval hx12 (hd e')]

private structure S1LoopState (N : WireNetworkSpec) where
  gs : List TermGate
  vWires : N.E → List ℕ
  selOffWires : List ℕ
  payOffWires : N.E → List ℕ
  allValidWire : ℕ
  allFProdWire : ℕ
  selSlots : List CompactSlot
  paySlots : (N.E × Bool) → List CompactSlot

private noncomputable def s1StepHid {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) : ℕ :=
  P.b_j + (incSupEnds N v₀).length * P.S_max

private noncomputable def s1StepJWires {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) (n₀ rem : ℕ) : List ℕ :=
  List.ofFn fun k : Fin P.b_j => n₀ + rem * s1StepHid P v₀ + k.val

private noncomputable def s1StepPayGuess {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) (n₀ rem : ℕ) (ep : N.E × Bool) : List ℕ :=
  List.ofFn fun k : Fin P.S_max =>
    n₀ + rem * s1StepHid P v₀ + P.b_j + (incSupEnds N v₀).idxOf ep * P.S_max + k.val

private noncomputable def s1StepSupChunk {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) (n₀ rem : ℕ) : List ℕ :=
  (incSupEnds N v₀).flatMap (s1StepPayGuess P v₀ n₀ rem)

private noncomputable def s1StepDemSrcChunk (N : WireNetworkSpec) (v₀ : N.V) (a d_vec : N.I → ℕ)
    (d_max falseW rem : ℕ) : List ℕ :=
  (incDemSrc N v₀).flatMap fun i =>
    List.ofFn fun k : Fin d_max =>
      if rem * d_vec i + k.val < a i ∧ k.val < d_vec i then
        demSrcOff N v₀ a i + (rem * d_vec i + k.val)
      else falseW

private noncomputable def s1StepDemDstChunk (N : WireNetworkSpec) (v₀ : N.V) (a d_vec : N.I → ℕ)
    (d_max falseW rem : ℕ) : List ℕ :=
  (incDemDst N v₀).flatMap fun i =>
    List.ofFn fun k : Fin d_max =>
      if rem * d_vec i + k.val < a i ∧ k.val < d_vec i then
        demDstOff N v₀ a i + (rem * d_vec i + k.val)
      else falseW

private noncomputable def buildS1Step {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW rem : ℕ) (st : S1LoopState N) : S1LoopState N :=
  let es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  let rGE := ratGridStepGadget T L P.b_KE nAll st.gs st.vWires
  let rTT := stepTruthTableGadget T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max
    nAll rGE.1 rGE.2 (s1StepJWires P v₀ n₀ rem)
    (s1StepDemSrcChunk N v₀ a (T.d_vec gI) P.d_max falseW rem)
    (s1StepDemDstChunk N v₀ a (T.d_vec gI) P.d_max falseW rem)
    (s1StepSupChunk P v₀ n₀ rem)
  let rPadS := padBitsWires nAll rTT.1 rTT.2.2.1 L
  let rSel := buildSelSlotsStep nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires P.s_max rPadS.1
  let rPadSW := padEdgesWires nAll L rTT.2.2.2.2.1 es rSel.1
  let rValidAnd := mkAnd nAll rPadSW.1 st.allValidWire rTT.2.1
  let rPay := buildPaySlotsAllEps nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
    (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
  let rSelOff := addBitsWires nAll rPay.1 st.selOffWires rPadS.2
  let rPayOff := mapEdgesAdd nAll L st.payOffWires rPadSW.2 es rSelOff.1
  let rV1 := mapEdgesAdd nAll L st.vWires (fun _ => rPadS.2) es rPayOff.1
  let rV2 := mapEdgesAdd nAll L rV1.2 rPadSW.2 es rV1.1
  let rFProd := mkAnd nAll rV2.1 st.allFProdWire rTT.2.2.2.2.2
  { gs := rFProd.1
    vWires := rV2.2
    selOffWires := rSelOff.2
    payOffWires := rPayOff.2
    allValidWire := rPay.2.1
    allFProdWire := rFProd.2
    selSlots := st.selSlots ++ rSel.2
    paySlots := fun ep => st.paySlots ep ++ rPay.2.2 ep }

private lemma flatMap_ofFn_length {α : Type*} (ls : List α) (M : ℕ) (f : α → Fin M → ℕ) :
    (ls.flatMap fun y => List.ofFn (f y)).length = ls.length * M := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega

private lemma flatMap_ofFn_getD {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (ls : List α) (_hn : ls.Nodup) (M : ℕ) (f : α → Fin M → ℕ)
      (x : α) (_hx : x ∈ ls) (k : ℕ) (hk : k < M),
      (ls.flatMap fun y => List.ofFn (f y)).getD (ls.idxOf x * M + k) 0 = f x ⟨k, hk⟩
  | [], _, _, _, _, hx, _, _ => by cases hx
  | y :: ys, hn, M, f, x, hx, k, hk => by
    obtain ⟨hy_notin, ys_nodup⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons]
    by_cases heq : y = x
    · subst heq
      simp only [List.idxOf_cons_self, zero_mul, Nat.zero_add]
      have hlen_y : (List.ofFn (f y)).length = M := List.length_ofFn
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_y]; exact hk),
        List.getElem?_ofFn, dif_pos hk, Option.getD_some]
    · have hne : x ≠ y := Ne.symm heq
      have hx_ys : x ∈ ys := (List.mem_cons.mp hx).resolve_left hne
      simp only [List.idxOf_cons_ne _ heq]
      have hlen_y : (List.ofFn (f y)).length = M := List.length_ofFn
      have hidx : (ys.idxOf x + 1) * M + k = M + (ys.idxOf x * M + k) := by ring
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_y]; omega),
        hlen_y, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact flatMap_ofFn_getD ys ys_nodup M f x hx_ys k hk

private lemma s1StepJWires_len {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) (n₀ rem : ℕ) :
    (s1StepJWires P v₀ n₀ rem).length = P.b_j := by
  simp [s1StepJWires]

private lemma s1StepJWires_lt {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) {n₀ nAll depth rem : ℕ} {gs : List TermGate}
    (hrem : rem < depth) (hn : n₀ + depth * s1StepHid P v₀ ≤ nAll) :
    ∀ w ∈ s1StepJWires P v₀ n₀ rem, w < nextW nAll gs := by
  intro w hw
  simp only [s1StepJWires, List.mem_ofFn] at hw
  rcases hw with ⟨k, rfl⟩
  have h1 : (rem + 1) * s1StepHid P v₀ ≤ depth * s1StepHid P v₀ :=
    Nat.mul_le_mul_right _ hrem
  have h2 : rem * s1StepHid P v₀ + k.val < (rem + 1) * s1StepHid P v₀ := by
    rw [Nat.succ_mul, s1StepHid]; omega
  have h3 : n₀ + rem * s1StepHid P v₀ + k.val < nAll := by omega
  exact lt_of_lt_of_le h3 (Nat.le_add_right _ _)

private lemma s1StepPayGuess_len {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) (n₀ rem : ℕ) (ep : N.E × Bool) :
    (s1StepPayGuess P v₀ n₀ rem ep).length = P.S_max := by
  simp [s1StepPayGuess]

private lemma s1StepPayGuess_lt {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) {n₀ nAll depth rem : ℕ} {gs : List TermGate}
    {ep : N.E × Bool} (hep : ep ∈ incSupEnds N v₀)
    (hrem : rem < depth) (hn : n₀ + depth * s1StepHid P v₀ ≤ nAll) :
    ∀ w ∈ s1StepPayGuess P v₀ n₀ rem ep, w < nextW nAll gs := by
  intro w hw
  simp only [s1StepPayGuess, List.mem_ofFn] at hw
  rcases hw with ⟨k, rfl⟩
  have hidx := List.idxOf_lt_length_of_mem hep
  have hk := k.isLt
  have hmul_idx : ((incSupEnds N v₀).idxOf ep + 1) * P.S_max ≤
      (incSupEnds N v₀).length * P.S_max := Nat.mul_le_mul_right _ hidx
  have hstep : rem * s1StepHid P v₀ + P.b_j +
      (incSupEnds N v₀).idxOf ep * P.S_max + k.val < (rem + 1) * s1StepHid P v₀ := by
    rw [Nat.succ_mul] at hmul_idx
    dsimp only [s1StepHid]
    rw [Nat.succ_mul]
    omega
  have hdepth : (rem + 1) * s1StepHid P v₀ ≤ depth * s1StepHid P v₀ :=
    Nat.mul_le_mul_right _ hrem
  have hlt : n₀ + rem * s1StepHid P v₀ + P.b_j +
      (incSupEnds N v₀).idxOf ep * P.S_max + k.val < nAll := by omega
  exact lt_of_lt_of_le hlt (Nat.le_add_right _ _)

private lemma s1StepSupChunk_len {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) (n₀ rem : ℕ) :
    (s1StepSupChunk P v₀ n₀ rem).length = (incSupEnds N v₀).length * P.S_max := by
  dsimp only [s1StepSupChunk]
  exact flatMap_ofFn_length (incSupEnds N v₀) P.S_max _

private lemma s1StepSupChunk_lt {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : S1Params N T) (v₀ : N.V) {n₀ nAll depth rem : ℕ} {gs : List TermGate}
    (hrem : rem < depth) (hn : n₀ + depth * s1StepHid P v₀ ≤ nAll) :
    ∀ w ∈ s1StepSupChunk P v₀ n₀ rem, w < nextW nAll gs := by
  intro w hw
  rw [s1StepSupChunk, List.mem_flatMap] at hw
  rcases hw with ⟨ep, hep, hwe⟩
  exact s1StepPayGuess_lt P v₀ hep hrem hn w hwe

private lemma s1StepDemSrcChunk_len (N : WireNetworkSpec) (v₀ : N.V) (a d_vec : N.I → ℕ)
    (d_max falseW rem : ℕ) :
    (s1StepDemSrcChunk N v₀ a d_vec d_max falseW rem).length = (incDemSrc N v₀).length * d_max :=
  flatMap_ofFn_length (incDemSrc N v₀) d_max _

private lemma s1StepDemDstChunk_len (N : WireNetworkSpec) (v₀ : N.V) (a d_vec : N.I → ℕ)
    (d_max falseW rem : ℕ) :
    (s1StepDemDstChunk N v₀ a d_vec d_max falseW rem).length = (incDemDst N v₀).length * d_max :=
  flatMap_ofFn_length (incDemDst N v₀) d_max _

private lemma s1StepDemSrcChunk_lt (N : WireNetworkSpec) (v₀ : N.V) (a d_vec : N.I → ℕ)
    (d_max n₀ nAll falseW rem : ℕ) (gs : List TermGate)
    (hn : n₀ ≤ nAll) (hf : falseW < nextW nAll gs)
    (hdem_tot : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀) :
    ∀ w ∈ s1StepDemSrcChunk N v₀ a d_vec d_max falseW rem, w < nextW nAll gs := by
  intro w hw
  rw [s1StepDemSrcChunk, List.mem_flatMap] at hw
  rcases hw with ⟨i, hi, hwi⟩
  rw [List.mem_ofFn] at hwi
  rcases hwi with ⟨k, rfl⟩
  split_ifs with hcond
  · have hlt := segOff_add_lt a (incDemSrc N v₀) i (rem * d_vec i + k.val)
      (incDemSrc_nodup N v₀) hi hcond.1
    change segOff a (incDemSrc N v₀) i + (rem * d_vec i + k.val) < nextW nAll gs
    have hn_le : n₀ ≤ nextW nAll gs := le_trans hn (Nat.le_add_right _ _)
    omega
  · exact hf

private lemma s1StepDemDstChunk_lt (N : WireNetworkSpec) (v₀ : N.V) (a d_vec : N.I → ℕ)
    (d_max n₀ nAll falseW rem : ℕ) (gs : List TermGate)
    (hn : n₀ ≤ nAll) (hf : falseW < nextW nAll gs)
    (hdem_tot : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀) :
    ∀ w ∈ s1StepDemDstChunk N v₀ a d_vec d_max falseW rem, w < nextW nAll gs := by
  intro w hw
  rw [s1StepDemDstChunk, List.mem_flatMap] at hw
  rcases hw with ⟨i, hi, hwi⟩
  rw [List.mem_ofFn] at hwi
  rcases hwi with ⟨k, rfl⟩
  split_ifs with hcond
  · have hlt := segOff_add_lt a (incDemDst N v₀) i (rem * d_vec i + k.val)
      (incDemDst_nodup N v₀) hi hcond.1
    change segTotal a (incDemSrc N v₀) + segOff a (incDemDst N v₀) i +
      (rem * d_vec i + k.val) < nextW nAll gs
    have hn_le : n₀ ≤ nextW nAll gs := le_trans hn (Nat.le_add_right _ _)
    omega
  · exact hf

private structure S1StateWF (N : WireNetworkSpec) (nAll L : ℕ) (st : S1LoopState N) : Prop where
  wf : GatesWF nAll st.gs
  h0 : 0 < nextW nAll st.gs
  hv : ∀ e w, w ∈ st.vWires e → w < nextW nAll st.gs
  hv_len : ∀ e, (st.vWires e).length = L
  hsel : ∀ w ∈ st.selOffWires, w < nextW nAll st.gs
  hsel_len : st.selOffWires.length = L
  hpay : ∀ e w, w ∈ st.payOffWires e → w < nextW nAll st.gs
  hpay_len : ∀ e, (st.payOffWires e).length = L
  hvalid : st.allValidWire < nextW nAll st.gs
  hfprod : st.allFProdWire < nextW nAll st.gs
  hselSlots : ∀ s ∈ st.selSlots, s.WF (nextW nAll st.gs) L
  hpaySlots : ∀ ep, ∀ s ∈ st.paySlots ep, s.WF (nextW nAll st.gs) L

private noncomputable def s1StepGateCap {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (v₀ : N.V) (L : ℕ) : ℕ :=
  let nE := Fintype.card N.E
  let bMaxB := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.B_numE e + 1) + 1
  let W_SB := Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L
  let bMaxA := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.KE ^ 2 * T.A_numE e + 1) + 1
  let bDD := Nat.clog 2 (T.D1E * T.D2E + 1) + 1
  let W_cmp := max (bMaxA + W_SB) (bDD + 2 * L) + 1
  let ssCap := (8 * L * (2 * L + 1) + L) + bMaxB +
    (8 * bMaxB * (bMaxB + 2 * L + 1) + 2 * L) + W_SB + (5 * W_SB + 1)
  let mapCap := bMaxA + (8 * bMaxA * (bMaxA + W_SB + 1) + W_SB) + W_cmp +
    bDD + (8 * bDD * (bDD + 2 * L + 1) + 2 * L) + W_cmp +
    (5 * W_cmp + 1) + P.b_KE + 4 * P.b_KE
  let geCap := W_SB + nE * ssCap + (nE * L + 1) + 1 +
    nE * (P.b_KE + T.KE * mapCap + P.b_KE + 4 * P.b_KE)
  let m_gj := nE * P.b_KE + P.b_j
  let m_all := m_gj + (incDemSrc N v₀).length * P.d_max + (incDemDst N v₀).length * P.d_max +
    (incSupEnds N v₀).length * P.S_max
  let ttCap := (1 + P.b_s + P.s_max + nE * P.b_S) * (9 * 2 ^ m_gj) + 9 * 2 ^ m_all
  geCap + ttCap + L + P.s_max * (11 * L + 3) + nE * L + 1 +
    (incSupEnds N v₀).length * (P.S_max * (11 * L + 7)) + (5 * L + 1) +
    3 * (nE * (6 * L + 1)) + 1

private lemma buildS1Step_wf_out {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth rem : ℕ) (st : S1LoopState N)
    (hst : S1StateWF N nAll L st)
    (hrem : rem < depth) (hn0 : n₀ ≤ nAll)
    (hnAll : n₀ + depth * s1StepHid P v₀ ≤ nAll)
    (hdem_tot : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀)
    (hfalse : falseW < nextW nAll st.gs)
    (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L) :
    let st' := buildS1Step T P gI v₀ a L n₀ nAll falseW rem st
    S1StateWF N nAll L st' ∧ st.gs.length ≤ st'.gs.length := by
  dsimp only [buildS1Step]
  set es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  have hGE := ratGridStepGadget_wf_out T L P.b_KE nAll st.gs st.vWires hst.wf hst.h0 hst.hv
  set rGE := ratGridStepGadget T L P.b_KE nAll st.gs st.vWires
  have hn1 : nextW nAll st.gs ≤ nextW nAll rGE.1 := Nat.add_le_add_left hGE.2.1 nAll
  have h01 : 0 < nextW nAll rGE.1 := lt_of_lt_of_le hst.h0 hn1
  set jW := s1StepJWires P v₀ n₀ rem
  set dSC := s1StepDemSrcChunk N v₀ a (T.d_vec gI) P.d_max falseW rem
  set dDC := s1StepDemDstChunk N v₀ a (T.d_vec gI) P.d_max falseW rem
  set supC := s1StepSupChunk P v₀ n₀ rem
  have hj_lt : ∀ w ∈ jW, w < nextW nAll rGE.1 := s1StepJWires_lt P v₀ hrem hnAll
  have hsup_lt : ∀ w ∈ supC, w < nextW nAll rGE.1 := s1StepSupChunk_lt P v₀ hrem hnAll
  have hdS_lt : ∀ w ∈ dSC, w < nextW nAll rGE.1 :=
    s1StepDemSrcChunk_lt N v₀ a (T.d_vec gI) P.d_max n₀ nAll falseW rem rGE.1 hn0
      (lt_of_lt_of_le hfalse hn1) hdem_tot
  have hdD_lt : ∀ w ∈ dDC, w < nextW nAll rGE.1 :=
    s1StepDemDstChunk_lt N v₀ a (T.d_vec gI) P.d_max n₀ nAll falseW rem rGE.1 hn0
      (lt_of_lt_of_le hfalse hn1) hdem_tot
  have hTT := stepTruthTableGadget_wf_out T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max
    nAll rGE.1 rGE.2 jW dSC dDC supC hGE.1 h01 hGE.2.2 hj_lt hdS_lt hdD_lt hsup_lt
  have hTT_lens := stepTruthTableGadget_out_lens T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S
    P.d_max nAll rGE.1 rGE.2 jW dSC dDC supC
  set rTT := stepTruthTableGadget T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max
    nAll rGE.1 rGE.2 jW dSC dDC supC
  have hn2 : nextW nAll rGE.1 ≤ nextW nAll rTT.1 := Nat.add_le_add_left hTT.2.1 nAll
  have hn12 : nextW nAll st.gs ≤ nextW nAll rTT.1 := le_trans hn1 hn2
  have h02 : 0 < nextW nAll rTT.1 := lt_of_lt_of_le h01 hn2
  have hPadS := padBitsWires_wf_out nAll rTT.1 hTT.1 h02 rTT.2.2.1 L hTT.2.2.2.1
  have hPadS_len : (padBitsWires nAll rTT.1 rTT.2.2.1 L).2.length = L :=
    padBitsWires_out_len nAll rTT.1 rTT.2.2.1 L (by rw [hTT_lens.1]; exact hbsL)
  set rPadS := padBitsWires nAll rTT.1 rTT.2.2.1 L
  have hn3 : nextW nAll rTT.1 ≤ nextW nAll rPadS.1 := Nat.add_le_add_left hPadS.2.1 nAll
  have hn13 : nextW nAll st.gs ≤ nextW nAll rPadS.1 := le_trans hn12 hn3
  have h03 : 0 < nextW nAll rPadS.1 := lt_of_lt_of_le h02 hn3
  have hSel := buildSelSlotsStep_wf_out nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires rPadS.1
    hPadS.1 h03 (lt_of_lt_of_le hTT.2.2.1 hn3) hPadS.2.2
    (fun w hw => lt_of_lt_of_le (hTT.2.2.2.2.1 w hw) hn3)
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn13) hPadS_len hst.hsel_len
    P.s_max (by rw [hTT_lens.2.1])
  set rSel := buildSelSlotsStep nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires P.s_max rPadS.1
  have hn4 : nextW nAll rPadS.1 ≤ nextW nAll rSel.1 := Nat.add_le_add_left hSel.2.2.1 nAll
  have hn14 : nextW nAll st.gs ≤ nextW nAll rSel.1 := le_trans hn13 hn4
  have h04 : 0 < nextW nAll rSel.1 := lt_of_lt_of_le h03 hn4
  have hPadSW := padEdgesWires_wf_out nAll L es rTT.2.2.2.2.1 rSel.1 hSel.1 h04
    (fun e w hw => lt_of_lt_of_le (hTT.2.2.2.2.2.1 e w hw) (le_trans hn3 hn4))
    (fun e => by rw [hTT_lens.2.2 e]; exact hbSL)
  set rPadSW := padEdgesWires nAll L rTT.2.2.2.2.1 es rSel.1
  have hn5 : nextW nAll rSel.1 ≤ nextW nAll rPadSW.1 := Nat.add_le_add_left hPadSW.2.2.1 nAll
  have hn15 : nextW nAll st.gs ≤ nextW nAll rPadSW.1 := le_trans hn14 hn5
  have h05 : 0 < nextW nAll rPadSW.1 := lt_of_lt_of_le h04 hn5
  have hes_mem : ∀ e : N.E, e ∈ es := fun e => by
    simp only [es, List.mem_map, List.mem_finRange, true_and]
    exact ⟨Fintype.equivFin N.E e, Equiv.symm_apply_apply _ _⟩
  have hPadSW_len : ∀ e, (rPadSW.2 e).length = L := fun e => hPadSW.2.2.2.2.1 e (hes_mem e)
  have hVA_wf := mkAnd_wf hPadSW.1 (lt_of_lt_of_le hst.hvalid hn15)
    (lt_of_lt_of_le hTT.2.2.1 (le_trans hn3 (le_trans hn4 hn5)))
  set rValidAnd := mkAnd nAll rPadSW.1 st.allValidWire rTT.2.1
  have hVA_len : rPadSW.1.length ≤ rValidAnd.1.length := by simp [rValidAnd, mkAnd, emitGate]
  have hVA_w : rValidAnd.2 < nextW nAll rValidAnd.1 := by simp [rValidAnd, mkAnd, emitGate, nextW]
  have hn6 : nextW nAll rPadSW.1 ≤ nextW nAll rValidAnd.1 := Nat.add_le_add_left hVA_len nAll
  have hn16 : nextW nAll st.gs ≤ nextW nAll rValidAnd.1 := le_trans hn15 hn6
  have h06 : 0 < nextW nAll rValidAnd.1 := lt_of_lt_of_le h05 hn6
  have hPay := buildPaySlotsAllEps_wf_out nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
    (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
    hVA_wf h06 (lt_of_lt_of_le hTT.2.2.1 (le_trans hn3 (le_trans hn4 (le_trans hn5 hn6))))
    hVA_w (fun e w hw => lt_of_lt_of_le (hPadSW.2.2.2.1 e w hw) hn6)
    (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn16)
    (fun ep hep => s1StepPayGuess_lt P v₀ hep hrem hnAll)
    hPadSW_len hst.hpay_len
    (fun ep _ => by rw [s1StepPayGuess_len]) (fun _ _ h => False.elim (List.not_mem_nil h))
  set rPay := buildPaySlotsAllEps nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
    (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
  have hn7 : nextW nAll rValidAnd.1 ≤ nextW nAll rPay.1 := Nat.add_le_add_left hPay.2.2.1 nAll
  have hn17 : nextW nAll st.gs ≤ nextW nAll rPay.1 := le_trans hn16 hn7
  have h07 : 0 < nextW nAll rPay.1 := lt_of_lt_of_le h06 hn7
  have hSelOff := addBitsWires_wf_out nAll rPay.1 hPay.1 h07 st.selOffWires rPadS.2
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn17)
    (fun w hw => lt_of_lt_of_le (hPadS.2.2 w hw)
      (le_trans hn4 (le_trans hn5 (le_trans hn6 hn7))))
  have hSelOff_l := addBitsWires_len_eq nAll rPay.1 st.selOffWires rPadS.2
    (by rw [hst.hsel_len, hPadS_len])
  set rSelOff := addBitsWires nAll rPay.1 st.selOffWires rPadS.2
  have hn8 : nextW nAll rPay.1 ≤ nextW nAll rSelOff.1 := Nat.add_le_add_left hSelOff.2.1 nAll
  have hn18 : nextW nAll st.gs ≤ nextW nAll rSelOff.1 := le_trans hn17 hn8
  have h08 : 0 < nextW nAll rSelOff.1 := lt_of_lt_of_le h07 hn8
  have hPayOff := mapEdgesAdd_wf_out nAll L es st.payOffWires rPadSW.2 rSelOff.1
    hSelOff.1 h08 (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn18)
    (fun e w hw => lt_of_lt_of_le (hPadSW.2.2.2.1 e w hw) (le_trans hn6 (le_trans hn7 hn8)))
    hst.hpay_len (fun e => (hPadSW_len e).le)
  set rPayOff := mapEdgesAdd nAll L st.payOffWires rPadSW.2 es rSelOff.1
  have hn9 : nextW nAll rSelOff.1 ≤ nextW nAll rPayOff.1 := Nat.add_le_add_left hPayOff.2.2.1 nAll
  have hn19 : nextW nAll st.gs ≤ nextW nAll rPayOff.1 := le_trans hn18 hn9
  have h09 : 0 < nextW nAll rPayOff.1 := lt_of_lt_of_le h08 hn9
  have hV1 := mapEdgesAdd_wf_out nAll L es st.vWires (fun _ => rPadS.2) rPayOff.1
    hPayOff.1 h09 (fun e w hw => lt_of_lt_of_le (hst.hv e w hw) hn19)
    (fun _ w hw => lt_of_lt_of_le (hPadS.2.2 w hw)
      (le_trans hn4 (le_trans hn5 (le_trans hn6 (le_trans hn7 (le_trans hn8 hn9))))))
    hst.hv_len (fun _ => hPadS_len.le)
  set rV1 := mapEdgesAdd nAll L st.vWires (fun _ => rPadS.2) es rPayOff.1
  have hn10 : nextW nAll rPayOff.1 ≤ nextW nAll rV1.1 := Nat.add_le_add_left hV1.2.2.1 nAll
  have hn110 : nextW nAll st.gs ≤ nextW nAll rV1.1 := le_trans hn19 hn10
  have h010 : 0 < nextW nAll rV1.1 := lt_of_lt_of_le h09 hn10
  have hV2 := mapEdgesAdd_wf_out nAll L es rV1.2 rPadSW.2 rV1.1
    hV1.1 h010 hV1.2.2.2.1
    (fun e w hw => lt_of_lt_of_le (hPadSW.2.2.2.1 e w hw)
      (le_trans hn6 (le_trans hn7 (le_trans hn8 (le_trans hn9 hn10)))))
    hV1.2.2.2.2.1 (fun e => (hPadSW_len e).le)
  set rV2 := mapEdgesAdd nAll L rV1.2 rPadSW.2 es rV1.1
  have hn11 : nextW nAll rV1.1 ≤ nextW nAll rV2.1 := Nat.add_le_add_left hV2.2.2.1 nAll
  have hn111 : nextW nAll st.gs ≤ nextW nAll rV2.1 := le_trans hn110 hn11
  have hFProd_wf := mkAnd_wf hV2.1 (lt_of_lt_of_le hst.hfprod hn111)
    (lt_of_lt_of_le hTT.2.2.2.2.2.2 (le_trans hn3 (le_trans hn4 (le_trans hn5
      (le_trans hn6 (le_trans hn7 (le_trans hn8 (le_trans hn9 (le_trans hn10 hn11)))))))))
  set rFProd := mkAnd nAll rV2.1 st.allFProdWire rTT.2.2.2.2.2
  have hFProd_len : rV2.1.length ≤ rFProd.1.length := by simp [rFProd, mkAnd, emitGate]
  have hFProd_w : rFProd.2 < nextW nAll rFProd.1 := by simp [rFProd, mkAnd, emitGate, nextW]
  have hn12 : nextW nAll rV2.1 ≤ nextW nAll rFProd.1 := Nat.add_le_add_left hFProd_len nAll
  have hn_tot : nextW nAll st.gs ≤ nextW nAll rFProd.1 := le_trans hn111 hn12
  have hlen_tot : st.gs.length ≤ rFProd.1.length :=
    le_trans hGE.2.1 (le_trans hTT.2.1 (le_trans hPadS.2.1 (le_trans hSel.2.2.1
      (le_trans hPadSW.2.2.1 (le_trans hVA_len (le_trans hPay.2.2.1 (le_trans hSelOff.2.1
        (le_trans hPayOff.2.2.1 (le_trans hV1.2.2.1 (le_trans hV2.2.2.1 hFProd_len))))))))))
  refine ⟨⟨hFProd_wf, lt_of_lt_of_le hst.h0 hn_tot,
    fun e w hw => lt_of_lt_of_le (hV2.2.2.2.1 e w hw) hn12, hV2.2.2.2.2.1,
    fun w hw => lt_of_lt_of_le (hSelOff.2.2 w hw)
      (le_trans hn9 (le_trans hn10 (le_trans hn11 hn12))),
    by rw [hSelOff_l.2, hst.hsel_len],
    fun e w hw => lt_of_lt_of_le (hPayOff.2.2.2.1 e w hw) (le_trans hn10 (le_trans hn11 hn12)),
    hPayOff.2.2.2.2.1,
    lt_of_lt_of_le hPay.2.2.2.1 (le_trans hn8 (le_trans hn9 (le_trans hn10 (le_trans hn11 hn12)))),
    hFProd_w, ?_, ?_⟩, hlen_tot⟩
  · intro s hs_mem
    rcases List.mem_append.mp hs_mem with h1 | h2
    · exact (hst.hselSlots s h1).mono hn_tot
    · exact (hSel.2.2.2.2 s h2).mono (le_trans hn5 (le_trans hn6 (le_trans hn7 (le_trans hn8
        (le_trans hn9 (le_trans hn10 (le_trans hn11 hn12)))))))
  · intro ep s hs_mem
    rcases List.mem_append.mp hs_mem with h1 | h2
    · exact (hst.hpaySlots ep s h1).mono hn_tot
    · exact (hPay.2.2.2.2 ep s h2).mono (le_trans hn8 (le_trans hn9 (le_trans hn10
        (le_trans hn11 hn12))))

private lemma map_eq_ofFn_bitsToNat (ws : List ℕ) (env : ℕ → Bool) (b n : ℕ)
    (hlen : ws.length = b) (hn : n < 2 ^ b) (hval : bitsToNat (ws.map env) = n) :
    ws.map env = List.ofFn fun k : Fin b => decide ((n / 2 ^ k.val) % 2 = 1) := by
  exact (bitsToNat_inj _ _ (by simp [hlen])).mp (by rw [hval, bitsToNat_ofFn_bit_eq n b hn])

private lemma incSupEnds_nodup (N : WireNetworkSpec) (v : N.V) : (incSupEnds N v).Nodup := by
  refine List.nodup_append.mpr ⟨(incSupSrc_nodup N v).map ?_, (incSupDst_nodup N v).map ?_, ?_⟩
  · intro a b hab; exact (Prod.ext_iff.mp hab).1
  · intro a b hab; exact (Prod.ext_iff.mp hab).1
  · intro x hx y hy h
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, rfl⟩
    exact Bool.false_ne_true (Prod.ext_iff.mp h).2

private lemma s1_step_len_sum (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
    ge tt L c1 c2 c3 c4 x : ℕ)
    (h1 : g1 ≤ g0 + ge) (h2 : g2 ≤ g1 + tt) (h3 : g3 ≤ g2 + (L - x))
    (h4 : g4 ≤ g3 + c3) (h5 : g5 ≤ g4 + c1) (h6 : g6 = g5 + 1)
    (h7 : g7 ≤ g6 + c4) (h8 : g8 = g7 + 5 * L + 1) (h9 : g9 ≤ g8 + c2)
    (h10 : g10 ≤ g9 + c2) (h11 : g11 ≤ g10 + c2) (h12 : g12 = g11 + 1) :
    g12 ≤ g0 + (ge + tt + L + c3 + c1 + 1 + c4 + (5 * L + 1) + 3 * c2 + 1) := by
  omega

private lemma buildS1Step_spec {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth rem : ℕ) (st : S1LoopState N)
    {init : List Bool} {env : ℕ → Bool}
    (hst : S1StateWF N nAll L st) (hm : EnvMatches nAll st.gs init env)
    (hrem : rem < depth) (hn0 : n₀ ≤ nAll)
    (hnAll : n₀ + depth * s1StepHid P v₀ ≤ nAll)
    (hdem_tot : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀)
    (hfalse_w : falseW < nextW nAll st.gs) (hfalse_v : env falseW = false)
    (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L)
    (v : N.E → ℕ) (selOff : ℕ) (payOff : N.E → ℕ)
    (hv_val : ∀ e, bitsToNat ((st.vWires e).map env) = v e)
    (hsel_val : bitsToNat (st.selOffWires.map env) = selOff)
    (hpay_val : ∀ e, bitsToNat ((st.payOffWires e).map env) = payOff e)
    (hsel_bd : selOff + P.s_max < 2 ^ L) (hpay_bd : ∀ e, payOff e + P.S_max < 2 ^ L)
    (hv_bd : ∀ e, v e + P.s_max + P.S_max < 2 ^ L)
    (de : DemAssign N a)
    (hde_src : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
      env (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1))
    (hde_dst : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
      env (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1)) :
    let st' := buildS1Step T P gI v₀ a L n₀ nAll falseW rem st
    let gE := ratTemplatePickGE T v
    let jIdx := bitsToNat ((s1StepJWires P v₀ n₀ rem).map env)
    ∃ env', WireExt nAll st.gs init env st'.gs env' ∧
      S1StateWF N nAll L st' ∧
      st'.gs.length ≤ st.gs.length + s1StepGateCap T P v₀ L ∧
      (env' st'.allValidWire = true ↔
        (env st.allValidWire = true ∧
          ∃ hj : jIdx < Fintype.card ((T.impl (gE, gI)).ι),
            let j := (Fintype.equivFin _).symm ⟨jIdx, hj⟩
            ∀ ep ∈ incSupEnds N v₀, ∀ m < P.S_max,
              ¬ (m < (T.impl (gE, gI)).S j ep.1) →
              env ((s1StepPayGuess P v₀ n₀ rem ep).getD m 0) = false)) ∧
      (∀ hj : jIdx < Fintype.card ((T.impl (gE, gI)).ι),
        let j := (Fintype.equivFin _).symm ⟨jIdx, hj⟩
        let s_step := T.s (gE, gI) j
        let code_step := T.code (gE, gI) j
        let S_step := (T.impl (gE, gI)).S j
        let de_rem : DemAssign N (T.d_vec gI) :=
          (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
            de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
           fun i k => if h : rem * T.d_vec gI i + k.val < a i then
            de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
        let se_rem : SupAssign N S_step := fun e =>
          (fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, false)).getD k.val 0) then 1 else 0,
           fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, true)).getD k.val 0) then 1 else 0)
        (∀ e, bitsToNat ((st'.vWires e).map env') = v e + (S_step e + s_step)) ∧
        bitsToNat (st'.selOffWires.map env') = selOff + s_step ∧
        (∀ e, bitsToNat ((st'.payOffWires e).map env') = payOff e + S_step e) ∧
        SlotStreamEncodes env' (st'.selSlots.drop st.selSlots.length) selOff code_step ∧
        (∀ ep ∈ incSupEnds N v₀,
          SlotStreamEncodes env' ((st'.paySlots ep).drop (st.paySlots ep).length) (payOff ep.1)
            (List.ofFn fun k : Fin (S_step ep.1) =>
              env ((s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0))) ∧
        env' st'.allFProdWire =
          (env st.allFProdWire && decide ((T.impl (gE, gI)).F j v₀ de_rem se_rem = 1))) := by
  dsimp only [buildS1Step]
  have hwf_out := buildS1Step_wf_out T P gI v₀ a L n₀ nAll falseW depth rem st hst hrem
    hn0 hnAll hdem_tot hfalse_w hbsL hbSL
  set es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  have hes_nodup : es.Nodup :=
    (List.nodup_finRange _).map (Fintype.equivFin N.E).symm.injective
  have hes_mem : ∀ e : N.E, e ∈ es := fun e => by
    simp only [es, List.mem_map, List.mem_finRange, true_and]
    exact ⟨Fintype.equivFin N.E e, Equiv.symm_apply_apply _ _⟩
  have hes_len : es.length = Fintype.card N.E := by simp [es]
  obtain ⟨e1, hx1, hl1, hge1⟩ := ratGridStepGadget_spec T L P.b_KE P.hbKE hm hst.h0
    st.vWires v hst.hv_len hst.hv hv_val
  set rGE := ratGridStepGadget T L P.b_KE nAll st.gs st.vWires
  have hn1 : nextW nAll st.gs ≤ nextW nAll rGE.1 := Nat.add_le_add_left hx1.2.1 nAll
  have h01 : 0 < nextW nAll rGE.1 := lt_of_lt_of_le hst.h0 hn1
  have hgE_val : ∀ e, (rGE.2 e).map e1 =
      List.ofFn fun k : Fin P.b_KE =>
        decide (((ratTemplatePickGE T v e : ℕ) / 2 ^ k.val) % 2 = 1) := by
    intro e
    exact map_eq_ofFn_bitsToNat (rGE.2 e) e1 P.b_KE _ (hge1 e).1
      (lt_of_lt_of_le (ratTemplatePickGE T v e).isLt P.hbKE) (hge1 e).2.2
  set jW := s1StepJWires P v₀ n₀ rem
  set dSC := s1StepDemSrcChunk N v₀ a (T.d_vec gI) P.d_max falseW rem
  set dDC := s1StepDemDstChunk N v₀ a (T.d_vec gI) P.d_max falseW rem
  set supC := s1StepSupChunk P v₀ n₀ rem
  have hj_lt : ∀ w ∈ jW, w < nextW nAll rGE.1 := s1StepJWires_lt P v₀ hrem hnAll
  have hsup_lt : ∀ w ∈ supC, w < nextW nAll rGE.1 := s1StepSupChunk_lt P v₀ hrem hnAll
  have hdS_lt : ∀ w ∈ dSC, w < nextW nAll rGE.1 :=
    s1StepDemSrcChunk_lt N v₀ a (T.d_vec gI) P.d_max n₀ nAll falseW rem rGE.1 hn0
      (lt_of_lt_of_le hfalse_w hn1) hdem_tot
  have hdD_lt : ∀ w ∈ dDC, w < nextW nAll rGE.1 :=
    s1StepDemDstChunk_lt N v₀ a (T.d_vec gI) P.d_max n₀ nAll falseW rem rGE.1 hn0
      (lt_of_lt_of_le hfalse_w hn1) hdem_tot
  obtain ⟨e2, hx2, hl2, hw_v2, hlen_s2, hw_s2, hlen_c2, hw_c2, hS2, hw_f2, he_v2,
      hle_s2, hle_S2, hstep2⟩ :=
    stepTruthTableGadget_spec T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max P.hbKE
      (fun gE => P.hs_max gE gI) (fun gE => P.hS_max gE gI) P.hbs P.hbS (P.hd_max gI)
      hx1.1 h01 rGE.2 (ratTemplatePickGE T v) (fun e => (hge1 e).1) (fun e => (hge1 e).2.1)
      hgE_val jW dSC dDC supC hj_lt
      (s1StepDemSrcChunk_len _ _ _ _ _ _ _) hdS_lt
      (s1StepDemDstChunk_len _ _ _ _ _ _ _) hdD_lt
      (s1StepSupChunk_len P v₀ n₀ rem) hsup_lt
  set rTT := stepTruthTableGadget T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max
    nAll rGE.1 rGE.2 jW dSC dDC supC
  have hTT_wf := stepTruthTableGadget_wf_out T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max
    nAll rGE.1 rGE.2 jW dSC dDC supC
    (ratGridStepGadget_wf_out T L P.b_KE nAll st.gs st.vWires hst.wf hst.h0 hst.hv).1
    h01 (fun e => (hge1 e).2.1) hj_lt hdS_lt hdD_lt hsup_lt
  have hx12 := wireExt_trans hx1 hx2
  have hn2 : nextW nAll rGE.1 ≤ nextW nAll rTT.1 := Nat.add_le_add_left hx2.2.1 nAll
  have hn12 : nextW nAll st.gs ≤ nextW nAll rTT.1 := le_trans hn1 hn2
  have h02 : 0 < nextW nAll rTT.1 := lt_of_lt_of_le h01 hn2
  obtain ⟨e3, hx3, hl3, hlen3, hw3, he3⟩ :=
    padBitsWires_spec hx2.1 h02 rTT.2.2.1 L hw_s2 (by rw [hlen_s2]; exact hbsL)
  set rPadS := padBitsWires nAll rTT.1 rTT.2.2.1 L
  have hPadS_wf := padBitsWires_wf_out nAll rTT.1 hTT_wf.1 h02 rTT.2.2.1 L hw_s2
  have hx13 := wireExt_trans hx12 hx3
  have hx23 := wireExt_trans hx2 hx3
  have hn3 : nextW nAll rTT.1 ≤ nextW nAll rPadS.1 := Nat.add_le_add_left hx3.2.1 nAll
  have hn13 : nextW nAll st.gs ≤ nextW nAll rPadS.1 := le_trans hn12 hn3
  have h03 : 0 < nextW nAll rPadS.1 := lt_of_lt_of_le h02 hn3
  have hsel_bd3 : bitsToNat (st.selOffWires.map e3) + P.s_max ≤ 2 ^ L := by
    rw [wireExt_map_eval hx13 hst.hsel, hsel_val]; omega
  obtain ⟨e4, hx4, hl4, hlen_sel4, hwf_sel4, hslot_sel4⟩ :=
    buildSelSlotsStep_spec nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires
      hPadS_wf.1 hx3.1 h03 (lt_of_lt_of_le hw_v2 hn3) hw3
      (fun w hw => lt_of_lt_of_le (hw_c2 w hw) hn3)
      (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn13) hlen3 hst.hsel_len P.s_max
      (by rw [hlen_c2]) hsel_bd3
  set rSel := buildSelSlotsStep nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires P.s_max rPadS.1
  have hSel_wf := buildSelSlotsStep_wf_out nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires
    rPadS.1 hPadS_wf.1 h03 (lt_of_lt_of_le hw_v2 hn3) hw3
    (fun w hw => lt_of_lt_of_le (hw_c2 w hw) hn3)
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn13) hlen3 hst.hsel_len P.s_max (by rw [hlen_c2])
  have hx14 := wireExt_trans hx13 hx4
  have hx24 := wireExt_trans hx23 hx4
  have hx34 := wireExt_trans hx3 hx4
  have hn4 : nextW nAll rPadS.1 ≤ nextW nAll rSel.1 := Nat.add_le_add_left hx4.2.1 nAll
  have hn14 : nextW nAll st.gs ≤ nextW nAll rSel.1 := le_trans hn13 hn4
  have h04 : 0 < nextW nAll rSel.1 := lt_of_lt_of_le h03 hn4
  obtain ⟨e5, hx5, hl5, hw5, hspec5, _⟩ :=
    padEdgesWires_spec nAll L es rTT.2.2.2.2.1 hSel_wf.1 hx4.1 h04
      (fun e w hw => lt_of_lt_of_le ((hS2 e).2 w hw) (le_trans hn3 hn4))
      (fun e => by rw [(hS2 e).1]; exact hbSL)
  set rPadSW := padEdgesWires nAll L rTT.2.2.2.2.1 es rSel.1
  have hPadSW_wf := padEdgesWires_wf_out nAll L es rTT.2.2.2.2.1 rSel.1 hSel_wf.1 h04
    (fun e w hw => lt_of_lt_of_le ((hS2 e).2 w hw) (le_trans hn3 hn4))
    (fun e => by rw [(hS2 e).1]; exact hbSL)
  have hx15 := wireExt_trans hx14 hx5
  have hx25 := wireExt_trans hx24 hx5
  have hx35 := wireExt_trans hx34 hx5
  have hn5 : nextW nAll rSel.1 ≤ nextW nAll rPadSW.1 := Nat.add_le_add_left hx5.2.1 nAll
  have hn15 : nextW nAll st.gs ≤ nextW nAll rPadSW.1 := le_trans hn14 hn5
  have h05 : 0 < nextW nAll rPadSW.1 := lt_of_lt_of_le h04 hn5
  obtain ⟨e6, hx6, hl6, hw6, he6⟩ :=
    mkAnd_spec hx5.1 (lt_of_lt_of_le hst.hvalid hn15)
      (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 hn5)))
  set rValidAnd := mkAnd nAll rPadSW.1 st.allValidWire rTT.2.1
  have hVA_wf := mkAnd_wf hPadSW_wf.1 (lt_of_lt_of_le hst.hvalid hn15)
    (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 hn5)))
  have hx16 := wireExt_trans hx15 hx6
  have hx26 := wireExt_trans hx25 hx6
  have hx36 := wireExt_trans hx35 hx6
  have hn6 : nextW nAll rPadSW.1 ≤ nextW nAll rValidAnd.1 := Nat.add_le_add_left hx6.2.1 nAll
  have hn16 : nextW nAll st.gs ≤ nextW nAll rValidAnd.1 := le_trans hn15 hn6
  have h06 : 0 < nextW nAll rValidAnd.1 := lt_of_lt_of_le h05 hn6
  have hPadSW_len : ∀ e, (rPadSW.2 e).length = L := fun e => (hspec5 e (hes_mem e)).1
  have hpay_bd6 : ∀ ep ∈ incSupEnds N v₀,
      bitsToNat ((st.payOffWires ep.1).map e6) + P.S_max ≤ 2 ^ L := by
    intro ep _; rw [wireExt_map_eval hx16 (hst.hpay ep.1), hpay_val]; exact (hpay_bd ep.1).le
  obtain ⟨e7, hx7, hl7, hw7, hwf7, _, hok7, hslot7⟩ :=
    buildPaySlotsAllEps_spec nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
      (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) (incSupEnds_nodup N v₀)
      rValidAnd.2 (fun _ => []) hVA_wf hx6.1 h06
      (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 (le_trans hn5 hn6)))) hw6
      (fun e w hw => lt_of_lt_of_le (hw5 e w hw) hn6)
      (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn16)
      (fun ep hep => s1StepPayGuess_lt P v₀ hep hrem hnAll)
      hPadSW_len hst.hpay_len
      (fun ep _ => by rw [s1StepPayGuess_len]) (fun _ _ h => False.elim (List.not_mem_nil h))
      hpay_bd6
  set rPay := buildPaySlotsAllEps nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
    (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
  have hPay_wf := buildPaySlotsAllEps_wf_out nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
    (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
    hVA_wf h06 (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 (le_trans hn5 hn6)))) hw6
    (fun e w hw => lt_of_lt_of_le (hw5 e w hw) hn6)
    (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn16)
    (fun ep hep => s1StepPayGuess_lt P v₀ hep hrem hnAll)
    hPadSW_len hst.hpay_len
    (fun ep _ => by rw [s1StepPayGuess_len]) (fun _ _ h => False.elim (List.not_mem_nil h))
  have hx17 := wireExt_trans hx16 hx7
  have hx27 := wireExt_trans hx26 hx7
  have hx37 := wireExt_trans hx36 hx7
  have hx47 := wireExt_trans (wireExt_trans hx5 hx6) hx7
  have hn7 : nextW nAll rValidAnd.1 ≤ nextW nAll rPay.1 := Nat.add_le_add_left hx7.2.1 nAll
  have hn17 : nextW nAll st.gs ≤ nextW nAll rPay.1 := le_trans hn16 hn7
  have h07 : 0 < nextW nAll rPay.1 := lt_of_lt_of_le h06 hn7
  have hs_val7 : bitsToNat (rPadS.2.map e7) = bitsToNat (rTT.2.2.1.map e2) := by
    rw [wireExt_map_eval (wireExt_trans hx4 (wireExt_trans hx5 (wireExt_trans hx6 hx7))) hw3, he3]
  have hs_le7 : bitsToNat (rPadS.2.map e7) ≤ P.s_max := by rw [hs_val7]; exact hle_s2
  have hno_sel : bitsToNat (st.selOffWires.map e7) + bitsToNat (rPadS.2.map e7) <
      2 ^ st.selOffWires.length := by
    rw [wireExt_map_eval hx17 hst.hsel, hsel_val, hst.hsel_len]
    exact lt_of_le_of_lt (Nat.add_le_add_left hs_le7 _) hsel_bd
  obtain ⟨e8, hx8, hl8, hlen8, hw8, he8⟩ :=
    addBitsWires_spec hx7.1 h07 st.selOffWires rPadS.2 (by rw [hst.hsel_len, hlen3])
      (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn17)
      (fun w hw => lt_of_lt_of_le (hw3 w hw) (le_trans hn4 (le_trans hn5 (le_trans hn6 hn7))))
      hno_sel
  set rSelOff := addBitsWires nAll rPay.1 st.selOffWires rPadS.2
  have hSelOff_wf := addBitsWires_wf_out nAll rPay.1 hPay_wf.1 h07 st.selOffWires rPadS.2
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn17)
    (fun w hw => lt_of_lt_of_le (hw3 w hw) (le_trans hn4 (le_trans hn5 (le_trans hn6 hn7))))
  have hx18 := wireExt_trans hx17 hx8
  have hx28 := wireExt_trans hx27 hx8
  have hx38 := wireExt_trans hx37 hx8
  have hx48 := wireExt_trans hx47 hx8
  have hx68 := wireExt_trans (wireExt_trans hx6 hx7) hx8
  have hn8 : nextW nAll rPay.1 ≤ nextW nAll rSelOff.1 := Nat.add_le_add_left hx8.2.1 nAll
  have hn18 : nextW nAll st.gs ≤ nextW nAll rSelOff.1 := le_trans hn17 hn8
  have h08 : 0 < nextW nAll rSelOff.1 := lt_of_lt_of_le h07 hn8
  have hSW_val8 : ∀ e, bitsToNat ((rPadSW.2 e).map e8) = bitsToNat ((rTT.2.2.2.2.1 e).map e2) := by
    intro e
    rw [wireExt_map_eval hx68 (hw5 e), (hspec5 e (hes_mem e)).2,
      wireExt_map_eval (wireExt_trans hx3 hx4) (hS2 e).2]
  have hSW_le8 : ∀ e, bitsToNat ((rPadSW.2 e).map e8) ≤ P.S_max := by
    intro e; rw [hSW_val8 e]; exact hle_S2 e
  have hpay_bd8 : ∀ e ∈ es,
      bitsToNat ((st.payOffWires e).map e8) + bitsToNat ((rPadSW.2 e).map e8) < 2 ^ L := by
    intro e _
    rw [wireExt_map_eval hx18 (hst.hpay e), hpay_val]
    exact lt_of_le_of_lt (Nat.add_le_add_left (hSW_le8 e) _) (hpay_bd e)
  obtain ⟨e9, hx9, hl9, hw9, hlen9, he9, _⟩ :=
    mapEdgesAdd_spec nAll L es hes_nodup st.payOffWires rPadSW.2 hSelOff_wf.1 hx8.1 h08
      (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn18)
      (fun e w hw => lt_of_lt_of_le (hw5 e w hw) (le_trans hn6 (le_trans hn7 hn8)))
      hst.hpay_len (fun e => (hPadSW_len e).le) hpay_bd8
  set rPayOff := mapEdgesAdd nAll L st.payOffWires rPadSW.2 es rSelOff.1
  have hPayOff_wf := mapEdgesAdd_wf_out nAll L es st.payOffWires rPadSW.2 rSelOff.1
    hSelOff_wf.1 h08 (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn18)
    (fun e w hw => lt_of_lt_of_le (hw5 e w hw) (le_trans hn6 (le_trans hn7 hn8)))
    hst.hpay_len (fun e => (hPadSW_len e).le)
  have hx19 := wireExt_trans hx18 hx9
  have hx29 := wireExt_trans hx28 hx9
  have hx49 := wireExt_trans hx48 hx9
  have hx79 := wireExt_trans (wireExt_trans hx7 (wireExt_trans hx8 hx9))
    (wireExt_refl hx9.1)
  have hn9 : nextW nAll rSelOff.1 ≤ nextW nAll rPayOff.1 := Nat.add_le_add_left hx9.2.1 nAll
  have hn19 : nextW nAll st.gs ≤ nextW nAll rPayOff.1 := le_trans hn18 hn9
  have h09 : 0 < nextW nAll rPayOff.1 := lt_of_lt_of_le h08 hn9
  have hs_val9 : bitsToNat (rPadS.2.map e9) = bitsToNat (rTT.2.2.1.map e2) := by
    rw [wireExt_map_eval (wireExt_trans hx8 hx9)
      (fun w hw => lt_of_lt_of_le (hw3 w hw) (le_trans hn4 (le_trans hn5 (le_trans hn6 hn7)))),
      hs_val7]
  have hv_bd9 : ∀ e ∈ es,
      bitsToNat ((st.vWires e).map e9) + bitsToNat (rPadS.2.map e9) < 2 ^ L := by
    intro e _
    rw [wireExt_map_eval hx19 (hst.hv e), hv_val, hs_val9]
    have := hle_s2; have := hv_bd e; omega
  obtain ⟨e10, hx10, hl10, hw10, hlen10, he10, _⟩ :=
    mapEdgesAdd_spec nAll L es hes_nodup st.vWires (fun _ => rPadS.2) hPayOff_wf.1 hx9.1 h09
      (fun e w hw => lt_of_lt_of_le (hst.hv e w hw) hn19)
      (fun _ w hw => lt_of_lt_of_le (hw3 w hw)
        (le_trans hn4 (le_trans hn5 (le_trans hn6 (le_trans hn7 (le_trans hn8 hn9))))))
      hst.hv_len (fun _ => hlen3.le) hv_bd9
  set rV1 := mapEdgesAdd nAll L st.vWires (fun _ => rPadS.2) es rPayOff.1
  have hV1_wf := mapEdgesAdd_wf_out nAll L es st.vWires (fun _ => rPadS.2) rPayOff.1
    hPayOff_wf.1 h09 (fun e w hw => lt_of_lt_of_le (hst.hv e w hw) hn19)
    (fun _ w hw => lt_of_lt_of_le (hw3 w hw)
      (le_trans hn4 (le_trans hn5 (le_trans hn6 (le_trans hn7 (le_trans hn8 hn9))))))
    hst.hv_len (fun _ => hlen3.le)
  have hx110 := wireExt_trans hx19 hx10
  have hx210 := wireExt_trans hx29 hx10
  have hx410 := wireExt_trans hx49 hx10
  have hn10 : nextW nAll rPayOff.1 ≤ nextW nAll rV1.1 := Nat.add_le_add_left hx10.2.1 nAll
  have hn110 : nextW nAll st.gs ≤ nextW nAll rV1.1 := le_trans hn19 hn10
  have h010 : 0 < nextW nAll rV1.1 := lt_of_lt_of_le h09 hn10
  have hSW_val10 :
      ∀ e, bitsToNat ((rPadSW.2 e).map e10) = bitsToNat ((rTT.2.2.2.2.1 e).map e2) := by
    intro e
    rw [wireExt_map_eval (wireExt_trans hx9 hx10)
      (fun w hw => lt_of_lt_of_le (hw5 e w hw) (le_trans hn6 (le_trans hn7 hn8))),
      hSW_val8 e]
  have hv_bd10 : ∀ e ∈ es,
      bitsToNat ((rV1.2 e).map e10) + bitsToNat ((rPadSW.2 e).map e10) < 2 ^ L := by
    intro e he
    rw [he10 e he, wireExt_map_eval hx19 (hst.hv e), hv_val, hs_val9, hSW_val10 e]
    have := hle_s2; have := hle_S2 e; have := hv_bd e; omega
  obtain ⟨e11, hx11, hl11, hw11, hlen11, he11, _⟩ :=
    mapEdgesAdd_spec nAll L es hes_nodup rV1.2 rPadSW.2 hV1_wf.1 hx10.1 h010
      hw10 (fun e w hw => lt_of_lt_of_le (hw5 e w hw)
        (le_trans hn6 (le_trans hn7 (le_trans hn8 (le_trans hn9 hn10)))))
      hlen10 (fun e => (hPadSW_len e).le) hv_bd10
  set rV2 := mapEdgesAdd nAll L rV1.2 rPadSW.2 es rV1.1
  have hx111 := wireExt_trans hx110 hx11
  have hx211 := wireExt_trans hx210 hx11
  have hx411 := wireExt_trans hx410 hx11
  have hx711 := wireExt_trans (wireExt_trans hx8 (wireExt_trans hx9 hx10)) hx11
  have hx811 := wireExt_trans (wireExt_trans hx9 hx10) hx11
  have hx911 := wireExt_trans hx10 hx11
  have hn11 : nextW nAll rV1.1 ≤ nextW nAll rV2.1 := Nat.add_le_add_left hx11.2.1 nAll
  have hn111 : nextW nAll st.gs ≤ nextW nAll rV2.1 := le_trans hn110 hn11
  obtain ⟨e12, hx12, hl12, hw12, he12⟩ :=
    mkAnd_spec hx11.1 (lt_of_lt_of_le hst.hfprod hn111)
      (lt_of_lt_of_le hw_f2 (le_trans hn3 (le_trans hn4 (le_trans hn5
        (le_trans hn6 (le_trans hn7 (le_trans hn8 (le_trans hn9 (le_trans hn10 hn11)))))))))
  set rFProd := mkAnd nAll rV2.1 st.allFProdWire rTT.2.2.2.2.2
  have hx112 := wireExt_trans hx111 hx12
  have hx212 := wireExt_trans hx211 hx12
  have hx412 := wireExt_trans hx411 hx12
  have hx712 := wireExt_trans hx711 hx12
  have hx812 := wireExt_trans hx811 hx12
  have hx912 := wireExt_trans hx911 hx12
  have hj_lt0 : ∀ w ∈ jW, w < nextW nAll st.gs := s1StepJWires_lt P v₀ hrem hnAll
  have hj_map : jW.map e1 = jW.map env := wireExt_map_eval hx1 hj_lt0
  have hvalid_tt2 : e2 rTT.2.1 =
      decide (bitsToNat (jW.map env) < Fintype.card ((T.impl (ratTemplatePickGE T v, gI)).ι)) := by
    rw [he_v2, hj_map]
  have hx35 := wireExt_trans hx3 (wireExt_trans hx4 hx5)
  have hx36 := wireExt_trans hx35 hx6
  have hx37 := wireExt_trans hx36 hx7
  have hx311 := wireExt_trans hx37 (wireExt_trans hx8 (wireExt_trans hx9 (wireExt_trans hx10 hx11)))
  refine ⟨e12, hx112, hwf_out.1, ?_, ?_, ?_⟩
  · dsimp only [s1StepGateCap]
    simp only [List.length_map, List.length_finRange] at hl1
    rw [Nat.add_assoc st.gs.length, Nat.add_assoc st.gs.length,
      Nat.add_assoc st.gs.length, Nat.add_assoc st.gs.length] at hl1
    dsimp only [jW, dSC, dDC, supC] at hl2
    rw [s1StepJWires_len P v₀ n₀ rem, s1StepDemSrcChunk_len _ _ _ _ _ _ _,
      s1StepDemDstChunk_len _ _ _ _ _ _ _, s1StepSupChunk_len P v₀ n₀ rem] at hl2
    rw [Nat.add_assoc rGE.1.length] at hl2
    rw [hes_len] at hl5 hl9 hl10 hl11
    rw [hst.hsel_len] at hl8
    exact s1_step_len_sum st.gs.length rGE.1.length rTT.1.length rPadS.1.length rSel.1.length
      rPadSW.1.length rValidAnd.1.length rPay.1.length rSelOff.1.length rPayOff.1.length
      rV1.1.length rV2.1.length rFProd.1.length _ _ L _ _ _ _ rTT.2.2.1.length
      hl1 hl2 hl3.le hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12
  · rw [hx712.2.2 _ hw7, hok7, he6, hx15.2.2 _ hst.hvalid,
      hx35.2.2 _ hw_v2, hvalid_tt2, Bool.and_eq_true, hx36.2.2 _ hw_v2, hvalid_tt2]
    have hpay_conv : ∀ ep ∈ incSupEnds N v₀, ∀ m < P.S_max,
        e6 ((s1StepPayGuess P v₀ n₀ rem ep).getD m 0) =
          env ((s1StepPayGuess P v₀ n₀ rem ep).getD m 0) := by
      intro ep hep m hm_lt
      have hm_len : m < (s1StepPayGuess P v₀ n₀ rem ep).length := by
        rw [s1StepPayGuess_len]; exact hm_lt
      have hmem : (s1StepPayGuess P v₀ n₀ rem ep).getD m 0 ∈ s1StepPayGuess P v₀ n₀ rem ep := by
        simp only [List.getD, List.getElem?_eq_getElem hm_len]
        exact List.getElem_mem _
      exact hx16.2.2 _ (s1StepPayGuess_lt P v₀ hep hrem hnAll _ hmem)
    have hSW_e6 : ∀ e, bitsToNat ((rPadSW.2 e).map e6) = bitsToNat ((rTT.2.2.2.2.1 e).map e2) := by
      intro e
      rw [wireExt_map_eval hx6 (hw5 e), (hspec5 e (hes_mem e)).2,
        wireExt_map_eval (wireExt_trans hx3 hx4) (hS2 e).2]
    constructor
    · rintro ⟨⟨hst_v, hj_d⟩, hpg⟩
      have hj : bitsToNat (jW.map env) <
          Fintype.card ((T.impl (ratTemplatePickGE T v, gI)).ι) :=
        of_decide_eq_true hj_d
      refine ⟨hst_v, hj, fun ep hep m hm hnot => ?_⟩
      rw [← hpay_conv ep hep m hm]
      apply hpg ep hep m hm
      rw [hj_d, hSW_e6 ep.1, (hstep2 (by rw [hj_map]; exact hj)).2.2.1 ep.1]
      intro hpair
      have hcast := hpair.2
      have heq_j : (Fintype.equivFin _).symm ⟨bitsToNat (jW.map e1), by rw [hj_map]; exact hj⟩ =
          (Fintype.equivFin _).symm ⟨bitsToNat (jW.map env), hj⟩ := by
        congr 1; exact Fin.ext (congrArg bitsToNat hj_map)
      rw [heq_j] at hcast
      exact hnot hcast
    · rintro ⟨hst_v, hj, hpg⟩
      have hj_d : decide (bitsToNat (jW.map env) <
          Fintype.card ((T.impl (ratTemplatePickGE T v, gI)).ι)) = true := decide_eq_true hj
      refine ⟨⟨hst_v, hj_d⟩, fun ep hep m hm hpair => ?_⟩
      rw [hpay_conv ep hep m hm]
      apply hpg ep hep m hm
      rw [hj_d, hSW_e6 ep.1, (hstep2 (by rw [hj_map]; exact hj)).2.2.1 ep.1] at hpair
      have heq_j : (Fintype.equivFin _).symm ⟨bitsToNat (jW.map e1), by rw [hj_map]; exact hj⟩ =
          (Fintype.equivFin _).symm ⟨bitsToNat (jW.map env), hj⟩ := by
        congr 1; exact Fin.ext (congrArg bitsToNat hj_map)
      rw [heq_j] at hpair
      exact fun hm_lt => hpair ⟨rfl, hm_lt⟩
  · intro hj
    have hj1 : bitsToNat (jW.map e1) < Fintype.card ((T.impl (ratTemplatePickGE T v, gI)).ι) := by
      rw [hj_map]; exact hj
    obtain ⟨hs_eq, hcode_eq, hS_eq, hF_eq⟩ := hstep2 hj1
    have heq_j : (Fintype.equivFin _).symm ⟨bitsToNat (jW.map e1), hj1⟩ =
        (Fintype.equivFin _).symm ⟨bitsToNat (jW.map env), hj⟩ := by
      congr 1; exact Fin.ext (congrArg bitsToNat hj_map)
    rw [heq_j] at hs_eq hcode_eq hS_eq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      rw [wireExt_map_eval hx12 (hw11 e), he11 e (hes_mem e), he10 e (hes_mem e),
        wireExt_map_eval hx19 (hst.hv e), hv_val e, hs_val9, hSW_val10 e, hs_eq, hS_eq e]
      omega
    · rw [wireExt_map_eval (wireExt_trans hx9 (wireExt_trans hx911 hx12)) hw8, he8,
        wireExt_map_eval hx17 hst.hsel, hsel_val, hs_val7, hs_eq]
    · intro e
      rw [wireExt_map_eval (wireExt_trans (wireExt_trans hx10 hx11) hx12) (hw9 e),
        he9 e (hes_mem e), wireExt_map_eval hx18 (hst.hpay e), hpay_val e, hSW_val8 e, hS_eq e]
    · rw [List.drop_left' rfl]
      apply slotStreamEncodes_mono_ext hx412 hwf_sel4
      apply slotStreamEncodes_of_step
      · rw [hlen_sel4, T.hlen]
        exact P.hs_max (ratTemplatePickGE T v) gI _
      · intro m hm_lt
        rw [hlen_sel4] at hm_lt
        have hsm := hslot_sel4 m hm_lt
        have hv_e3 : e3 rTT.2.1 = true := by
          rw [hx3.2.2 _ hw_v2, hvalid_tt2, decide_eq_true hj]
        have hs_e3 : bitsToNat (rPadS.2.map e3) =
            T.s (ratTemplatePickGE T v, gI) ((Fintype.equivFin _).symm ⟨_, hj⟩) := by
          rw [he3, hs_eq]
        have hc_e3 : e3 (rTT.2.2.2.1.getD m 0) =
            (T.code (ratTemplatePickGE T v, gI)
              ((Fintype.equivFin _).symm ⟨_, hj⟩)).getD m false := by
          have hcm : rTT.2.2.2.1.getD m 0 ∈ rTT.2.2.2.1 := by
            simp only [List.getD, List.getElem?_eq_getElem (by rw [hlen_c2]; exact hm_lt)]
            exact List.getElem_mem _
          rw [hx3.2.2 _ (hw_c2 _ hcm)]
          have hget : (rTT.2.2.2.1.map e2).getD m false =
              (List.ofFn fun r : Fin P.s_max =>
                (T.code (ratTemplatePickGE T v, gI)
                  ((Fintype.equivFin _).symm ⟨_, hj⟩)).getD r.val false).getD m false := by
            rw [hcode_eq]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by rw [hlen_c2]; exact hm_lt), Option.map_some,
            Option.getD_some] at hget
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hm_lt,
            Option.getD_some] at hget
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_c2]; exact hm_lt),
            Option.getD_some, hget]
        have hsel_e3 : bitsToNat (st.selOffWires.map e3) = selOff := by
          rw [wireExt_map_eval hx13 hst.hsel, hsel_val]
        rw [hv_e3, hs_e3, hc_e3, hsel_e3] at hsm
        rw [T.hlen]
        simpa using hsm
    · intro ep hep
      rw [List.drop_left' rfl]
      obtain ⟨hlen_p, hslot_p⟩ := hslot7 ep hep
      apply slotStreamEncodes_mono_ext hx712 (hwf7 ep)
      apply slotStreamEncodes_of_step
      · rw [hlen_p, List.length_ofFn]
        exact P.hS_max (ratTemplatePickGE T v) gI _ ep.1
      · intro m hm_lt
        rw [hlen_p] at hm_lt
        have hsm := hslot_p m hm_lt
        have hv_e6 : e6 rTT.2.1 = true := by
          rw [hx36.2.2 _ hw_v2, hvalid_tt2, decide_eq_true hj]
        have hS_e6 : bitsToNat ((rPadSW.2 ep.1).map e6) =
            (T.impl (ratTemplatePickGE T v, gI)).S
              ((Fintype.equivFin _).symm ⟨_, hj⟩) ep.1 := by
          rw [wireExt_map_eval hx6 (hw5 ep.1), (hspec5 ep.1 (hes_mem ep.1)).2,
            wireExt_map_eval (wireExt_trans hx3 hx4) (hS2 ep.1).2, hS_eq ep.1]
        have hpg_e6 : e6 ((s1StepPayGuess P v₀ n₀ rem ep).getD m 0) =
            env ((s1StepPayGuess P v₀ n₀ rem ep).getD m 0) := by
          have hm_len : m < (s1StepPayGuess P v₀ n₀ rem ep).length := by
            rw [s1StepPayGuess_len]; exact hm_lt
          have hmem : (s1StepPayGuess P v₀ n₀ rem ep).getD m 0 ∈
              s1StepPayGuess P v₀ n₀ rem ep := by
            simp only [List.getD, List.getElem?_eq_getElem hm_len]
            exact List.getElem_mem _
          exact hx16.2.2 _ (s1StepPayGuess_lt P v₀ hep hrem hnAll _ hmem)
        rw [hv_e6, hS_e6, wireExt_map_eval hx16 (hst.hpay ep.1), hpay_val ep.1, hpg_e6] at hsm
        refine ⟨by simpa using hsm.1, fun hact => ?_⟩
        obtain ⟨hd, hv⟩ := hsm.2 hact
        refine ⟨hd, ?_⟩
        have hm_S : m < (T.impl (ratTemplatePickGE T v, gI)).S
            ((Fintype.equivFin _).symm ⟨_, hj⟩) ep.1 := by simpa using hsm.1.mp hact
        rw [hv]
        conv_rhs =>
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hm_S, Option.getD_some]
    · rw [he12, hx111.2.2 _ hst.hfprod, hx311.2.2 _ hw_f2]
      congr 1
      let j1 := (Fintype.equivFin _).symm ⟨bitsToNat (jW.map e1), hj1⟩
      let j := (Fintype.equivFin _).symm ⟨bitsToNat (jW.map env), hj⟩
      let de_rem : DemAssign N (T.d_vec gI) :=
        (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
          de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
         fun i k => if h : rem * T.d_vec gI i + k.val < a i then
          de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
      let se_rem1 : SupAssign N ((T.impl (ratTemplatePickGE T v, gI)).S j1) := fun e =>
        (fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, false)).getD k.val 0) then 1 else 0,
         fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, true)).getD k.val 0) then 1 else 0)
      have hf_eq1 : e2 rTT.2.2.2.2.2 = decide ((T.impl (ratTemplatePickGE T v, gI)).F j1 v₀
          de_rem se_rem1 = 1) := by
        apply hF_eq de_rem se_rem1
        · intro i hi k
          have hisrc := (mem_incDemSrc N v₀ i).mp hi
          have hk_lt : k.val < P.d_max := lt_of_lt_of_le k.isLt (P.hd_max gI i)
          have hget : dSC.getD ((incDemSrc N v₀).idxOf i * P.d_max + k.val) 0 =
              if rem * T.d_vec gI i + k.val < a i ∧ k.val < T.d_vec gI i then
                demSrcOff N v₀ a i + (rem * T.d_vec gI i + k.val)
              else falseW :=
            flatMap_ofFn_getD (incDemSrc N v₀) (incDemSrc_nodup N v₀) P.d_max _ i hi k.val hk_lt
          rw [hget]
          have hlt_w : (if rem * T.d_vec gI i + k.val < a i ∧ k.val < T.d_vec gI i then
              demSrcOff N v₀ a i + (rem * T.d_vec gI i + k.val) else falseW) <
              nextW nAll st.gs := by
            split_ifs with hcond
            · have hlt := segOff_add_lt a (incDemSrc N v₀) i (rem * T.d_vec gI i + k.val)
                (incDemSrc_nodup N v₀) hi hcond.1
              change segOff a (incDemSrc N v₀) i + (rem * T.d_vec gI i + k.val) < nextW nAll st.gs
              have hn_le : n₀ ≤ nextW nAll st.gs := le_trans hn0 (Nat.le_add_right _ _)
              omega
            · exact hfalse_w
          rw [hx1.2.2 _ hlt_w]
          split_ifs with hcond
          · simp only [de_rem, dif_pos hcond.1]
            exact hde_src i hisrc (rem * T.d_vec gI i + k.val) hcond.1
          · have hnot : ¬ rem * T.d_vec gI i + k.val < a i := fun ha => hcond ⟨ha, k.isLt⟩
            simp only [de_rem, dif_neg hnot, hfalse_v]
            decide
        · intro i hi k
          have hidst := (mem_incDemDst N v₀ i).mp hi
          have hk_lt : k.val < P.d_max := lt_of_lt_of_le k.isLt (P.hd_max gI i)
          have hget : dDC.getD ((incDemDst N v₀).idxOf i * P.d_max + k.val) 0 =
              if rem * T.d_vec gI i + k.val < a i ∧ k.val < T.d_vec gI i then
                demDstOff N v₀ a i + (rem * T.d_vec gI i + k.val)
              else falseW :=
            flatMap_ofFn_getD (incDemDst N v₀) (incDemDst_nodup N v₀) P.d_max _ i hi k.val hk_lt
          rw [hget]
          have hlt_w : (if rem * T.d_vec gI i + k.val < a i ∧ k.val < T.d_vec gI i then
              demDstOff N v₀ a i + (rem * T.d_vec gI i + k.val) else falseW) <
              nextW nAll st.gs := by
            split_ifs with hcond
            · have hlt := segOff_add_lt a (incDemDst N v₀) i (rem * T.d_vec gI i + k.val)
                (incDemDst_nodup N v₀) hi hcond.1
              change segTotal a (incDemSrc N v₀) + segOff a (incDemDst N v₀) i +
                (rem * T.d_vec gI i + k.val) < nextW nAll st.gs
              have hn_le : n₀ ≤ nextW nAll st.gs := le_trans hn0 (Nat.le_add_right _ _)
              omega
            · exact hfalse_w
          rw [hx1.2.2 _ hlt_w]
          split_ifs with hcond
          · simp only [de_rem, dif_pos hcond.1]
            exact hde_dst i hidst (rem * T.d_vec gI i + k.val) hcond.1
          · have hnot : ¬ rem * T.d_vec gI i + k.val < a i := fun ha => hcond ⟨ha, k.isLt⟩
            simp only [de_rem, dif_neg hnot, hfalse_v]
            decide
        · intro e he k
          have hep : (e, false) ∈ incSupEnds N v₀ :=
            (mem_incSupEnds N v₀ (e, false)).mpr (Or.inl ⟨rfl, he⟩)
          have hk_lt : k.val < P.S_max := lt_of_lt_of_le k.isLt (P.hS_max _ gI _ _)
          have hget : supC.getD ((incSupEnds N v₀).idxOf (e, false) * P.S_max + k.val) 0 =
              n₀ + rem * s1StepHid P v₀ + P.b_j +
                (incSupEnds N v₀).idxOf (e, false) * P.S_max + k.val := by
            dsimp only [supC, s1StepSupChunk, s1StepPayGuess]
            exact flatMap_ofFn_getD (incSupEnds N v₀) (incSupEnds_nodup N v₀) P.S_max
              (fun ep k => n₀ + rem * s1StepHid P v₀ + P.b_j +
                (incSupEnds N v₀).idxOf ep * P.S_max + k.val)
              _ hep k.val hk_lt
          have hget2 : (s1StepPayGuess P v₀ n₀ rem (e, false)).getD k.val 0 =
              n₀ + rem * s1StepHid P v₀ + P.b_j +
                (incSupEnds N v₀).idxOf (e, false) * P.S_max + k.val := by
            simp only [s1StepPayGuess, List.getD, List.getElem?_ofFn, hk_lt, ↓reduceDIte,
              Option.getD_some]
          rw [hget]
          have hmem : n₀ + rem * s1StepHid P v₀ + P.b_j +
              (incSupEnds N v₀).idxOf (e, false) * P.S_max + k.val ∈
              s1StepPayGuess P v₀ n₀ rem (e, false) := by
            simp only [s1StepPayGuess, List.mem_ofFn]; exact ⟨⟨k.val, hk_lt⟩, rfl⟩
          rw [hx1.2.2 _ (s1StepPayGuess_lt P v₀ hep hrem hnAll _ hmem), ← hget2]
          dsimp only [se_rem1]
          by_cases h_b : env ((s1StepPayGuess P v₀ n₀ rem (e, false)).getD k.val 0) = true
          · simp only [h_b, ↓reduceIte]; decide
          · simp only [Bool.eq_false_iff.mpr h_b, Bool.false_eq_true, ↓reduceIte]; decide
        · intro e he k
          have hep : (e, true) ∈ incSupEnds N v₀ :=
            (mem_incSupEnds N v₀ (e, true)).mpr (Or.inr ⟨rfl, he⟩)
          have hk_lt : k.val < P.S_max := lt_of_lt_of_le k.isLt (P.hS_max _ gI _ _)
          have hget : supC.getD ((incSupEnds N v₀).idxOf (e, true) * P.S_max + k.val) 0 =
              n₀ + rem * s1StepHid P v₀ + P.b_j +
                (incSupEnds N v₀).idxOf (e, true) * P.S_max + k.val := by
            dsimp only [supC, s1StepSupChunk, s1StepPayGuess]
            exact flatMap_ofFn_getD (incSupEnds N v₀) (incSupEnds_nodup N v₀) P.S_max
              (fun ep k => n₀ + rem * s1StepHid P v₀ + P.b_j +
                (incSupEnds N v₀).idxOf ep * P.S_max + k.val)
              _ hep k.val hk_lt
          have hget2 : (s1StepPayGuess P v₀ n₀ rem (e, true)).getD k.val 0 =
              n₀ + rem * s1StepHid P v₀ + P.b_j +
                (incSupEnds N v₀).idxOf (e, true) * P.S_max + k.val := by
            simp only [s1StepPayGuess, List.getD, List.getElem?_ofFn, hk_lt, ↓reduceDIte,
              Option.getD_some]
          rw [hget]
          have hmem : n₀ + rem * s1StepHid P v₀ + P.b_j +
              (incSupEnds N v₀).idxOf (e, true) * P.S_max + k.val ∈
              s1StepPayGuess P v₀ n₀ rem (e, true) := by
            simp only [s1StepPayGuess, List.mem_ofFn]; exact ⟨⟨k.val, hk_lt⟩, rfl⟩
          rw [hx1.2.2 _ (s1StepPayGuess_lt P v₀ hep hrem hnAll _ hmem), ← hget2]
          dsimp only [se_rem1]
          by_cases h_b : env ((s1StepPayGuess P v₀ n₀ rem (e, true)).getD k.val 0) = true
          · simp only [h_b, ↓reduceIte]; decide
          · simp only [Bool.eq_false_iff.mpr h_b, Bool.false_eq_true, ↓reduceIte]; decide
      have hF_congr : ∀ a b : (T.impl (ratTemplatePickGE T v, gI)).ι, a = b →
          (T.impl (ratTemplatePickGE T v, gI)).F a v₀ de_rem
            (fun e =>
              (fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, false)).getD k.val 0) then 1
                else 0,
               fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, true)).getD k.val 0) then 1
                else 0)) =
          (T.impl (ratTemplatePickGE T v, gI)).F b v₀ de_rem
            (fun e =>
              (fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, false)).getD k.val 0) then 1
                else 0,
               fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, true)).getD k.val 0) then 1
                else 0)) := by
        rintro a _ rfl; rfl
      rw [hf_eq1]
      exact congrArg (fun b => decide (b = 1)) (hF_congr j1 j heq_j)

/-! ##### `allAndList`, `eqVecAllOK`, `compactCheckStream_of_slotStream`, `buildS1Loop` -/

private def allAndList (nAll : ℕ) : List TermGate → ℕ → List ℕ → List TermGate × ℕ
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let r1 := mkAnd nAll gs acc w
    allAndList nAll r1.1 r1.2 ws

private lemma allAndList_wf_out (nAll : ℕ) :
    ∀ (ws : List ℕ) (gs : List TermGate) (acc : ℕ),
      GatesWF nAll gs → acc < nextW nAll gs → (∀ w ∈ ws, w < nextW nAll gs) →
      let res := allAndList nAll gs acc ws
      GatesWF nAll res.1 ∧ res.1.length = gs.length + ws.length ∧
        gs.length ≤ res.1.length ∧ res.2 < nextW nAll res.1
  | [], gs, acc, hwf, hacc, _ => ⟨hwf, rfl, le_refl _, hacc⟩
  | w :: ws, gs, acc, hwf, hacc, hws => by
    dsimp only [allAndList]
    have h1 := mkAnd_wf hwf hacc (hws w List.mem_cons_self)
    set r1 := mkAnd nAll gs acc w
    have hl1 : r1.1.length = gs.length + 1 := by simp [r1, mkAnd, emitGate]
    have hw1 : r1.2 < nextW nAll r1.1 := by simp [r1, mkAnd, emitGate, nextW]
    have hn1 : nextW nAll gs ≤ nextW nAll r1.1 := Nat.add_le_add_left (by omega) nAll
    have hrec := allAndList_wf_out nAll ws r1.1 r1.2 h1 hw1
      (fun u hu => lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) hn1)
    refine ⟨hrec.1, ?_, le_trans (by omega) hrec.2.2.1, hrec.2.2.2⟩
    rw [hrec.2.1, hl1, List.length_cons]; omega

private lemma allAndList_spec (nAll : ℕ) :
    ∀ (ws : List ℕ) (gs : List TermGate) (acc : ℕ) {init : List Bool} {env : ℕ → Bool},
      EnvMatches nAll gs init env → acc < nextW nAll gs → (∀ w ∈ ws, w < nextW nAll gs) →
      let res := allAndList nAll gs acc ws
      ∃ env', WireExt nAll gs init env res.1 env' ∧
        res.1.length = gs.length + ws.length ∧ res.2 < nextW nAll res.1 ∧
        (env' res.2 = true ↔ env acc = true ∧ ∀ w ∈ ws, env w = true)
  | [], gs, acc, init, env, hm, hacc, _ =>
    ⟨env, wireExt_refl hm, rfl, hacc, by simp [allAndList]⟩
  | w :: ws, gs, acc, init, env, hm, hacc, hws => by
    dsimp only [allAndList]
    obtain ⟨e1, hx1, hl1, hw1, he1⟩ :=
      mkAnd_spec hm hacc (hws w List.mem_cons_self)
    set r1 := mkAnd nAll gs acc w
    have hn1 : nextW nAll gs ≤ nextW nAll r1.1 := Nat.add_le_add_left (by omega) nAll
    obtain ⟨e2, hx2, hl2, hw2, he2⟩ :=
      allAndList_spec nAll ws r1.1 r1.2 hx1.1 hw1
        (fun u hu => lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) hn1)
    refine ⟨e2, wireExt_trans hx1 hx2, by rw [hl2, hl1, List.length_cons]; omega, hw2, ?_⟩
    rw [he2, he1, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨ha, hw⟩, hrest⟩
      refine ⟨ha, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hw
      · rw [← hx1.2.2 _ (hws u (List.mem_cons_of_mem _ hmem))]
        exact hrest u hmem
    · rintro ⟨ha, hall⟩
      refine ⟨⟨ha, hall w List.mem_cons_self⟩, fun u hu => ?_⟩
      rw [hx1.2.2 _ (hws u (List.mem_cons_of_mem _ hu))]
      exact hall u (List.mem_cons_of_mem _ hu)

private lemma list_zipWith_beq_eq :
    ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
      ((∀ b ∈ List.zipWith (fun a b => a == b) l₁ l₂, b = true) ↔ l₁ = l₂)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    have ih := list_zipWith_beq_eq as bs h
    simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp, beq_iff_eq,
      List.cons.injEq]
    constructor
    · rintro ⟨rfl, hrest⟩; exact ⟨rfl, ih.mp hrest⟩
    · rintro ⟨rfl, hrest⟩; exact ⟨rfl, ih.mpr hrest⟩

private def eqVecAllOK (nAll : ℕ) (gs : List TermGate) (xs ys : List ℕ) : List TermGate × ℕ :=
  let rTrue := mkConst nAll gs true
  let rEq := eqVecAux nAll rTrue.1 xs ys
  allAndList nAll rEq.1 rTrue.2 rEq.2

private lemma eqVecAllOK_wf_out (nAll : ℕ) (gs : List TermGate) (xs ys : List ℕ)
    (hwf : GatesWF nAll gs) (h0 : 0 < nextW nAll gs)
    (hxs : ∀ x ∈ xs, x < nextW nAll gs) (hys : ∀ y ∈ ys, y < nextW nAll gs) :
    let res := eqVecAllOK nAll gs xs ys
    GatesWF nAll res.1 ∧ gs.length ≤ res.1.length ∧ res.2 < nextW nAll res.1 := by
  dsimp only [eqVecAllOK]
  have hT := mkConst_wf hwf h0 true
  set rT := mkConst nAll gs true
  have hTw : rT.2 < nextW nAll rT.1 := by simp [rT, mkConst, emitGate, nextW]
  have hT_len : rT.1.length = gs.length + 1 := by simp [rT, mkConst, emitGate]
  have hn1 : nextW nAll gs ≤ nextW nAll rT.1 := Nat.add_le_add_left (by omega) nAll
  have hEq := eqVecAux_wf hT xs ys
    (fun x hx => lt_of_lt_of_le (hxs x hx) hn1) (fun y hy => lt_of_lt_of_le (hys y hy) hn1)
  set rEq := eqVecAux nAll rT.1 xs ys
  have hEq_len : ∀ a b g, (∀ x ∈ a, x < nextW nAll g) → (∀ y ∈ b, y < nextW nAll g) →
      g.length ≤ (eqVecAux nAll g a b).1.length ∧
      ∀ w ∈ (eqVecAux nAll g a b).2, w < nextW nAll (eqVecAux nAll g a b).1 := by
    intro a; induction a with
    | nil => intro b g _ _; simp [eqVecAux]
    | cons x a' iha =>
      intro b g ha hb
      cases b with
      | nil => simp [eqVecAux]
      | cons y b' =>
        dsimp only [eqVecAux]
        have h1 : (mkEq1 nAll g x y).1.length = g.length + 1 := by simp [mkEq1, emitGate]
        have hw1 : (mkEq1 nAll g x y).2 < nextW nAll (mkEq1 nAll g x y).1 := by
          simp [mkEq1, emitGate, nextW]
        have hn' : nextW nAll g ≤ nextW nAll (mkEq1 nAll g x y).1 :=
          Nat.add_le_add_left (by omega) nAll
        obtain ⟨hl', hws'⟩ := iha b' (mkEq1 nAll g x y).1
          (fun u hu => lt_of_lt_of_le (ha u (List.mem_cons_of_mem _ hu)) hn')
          (fun u hu => lt_of_lt_of_le (hb u (List.mem_cons_of_mem _ hu)) hn')
        refine ⟨le_trans (by omega) hl', fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact lt_of_lt_of_le hw1 (Nat.add_le_add_left hl' nAll)
        · exact hws' w hw'
  obtain ⟨hEq_le, hEq_ws⟩ := hEq_len xs ys rT.1
    (fun x hx => lt_of_lt_of_le (hxs x hx) hn1) (fun y hy => lt_of_lt_of_le (hys y hy) hn1)
  have hAnd := allAndList_wf_out nAll rEq.2 rEq.1 rT.2 hEq
    (lt_of_lt_of_le hTw (Nat.add_le_add_left hEq_le nAll)) hEq_ws
  exact ⟨hAnd.1, le_trans (by omega) (le_trans hEq_le hAnd.2.2.1), hAnd.2.2.2⟩

private lemma eqVecAllOK_spec (nAll : ℕ) {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches nAll gs init env) (h0 : 0 < nextW nAll gs)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < nextW nAll gs) (hys : ∀ y ∈ ys, y < nextW nAll gs) :
    let res := eqVecAllOK nAll gs xs ys
    ∃ env', WireExt nAll gs init env res.1 env' ∧
      res.1.length = gs.length + 1 + 2 * xs.length ∧ res.2 < nextW nAll res.1 ∧
      (env' res.2 = true ↔ xs.map env = ys.map env) := by
  dsimp only [eqVecAllOK]
  obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkConst_spec hm h0 true
  set rT := mkConst nAll gs true
  have hn1 : nextW nAll gs ≤ nextW nAll rT.1 := Nat.add_le_add_left (by omega) nAll
  obtain ⟨e2, hx2, hl2, hw2, he2⟩ := eqVecAux_spec hx1.1 xs ys hlen
    (fun x hx => lt_of_lt_of_le (hxs x hx) hn1) (fun y hy => lt_of_lt_of_le (hys y hy) hn1)
  set rEq := eqVecAux nAll rT.1 xs ys
  have hn2 : nextW nAll rT.1 ≤ nextW nAll rEq.1 := Nat.add_le_add_left (by omega) nAll
  have hrEq_len : rEq.2.length = xs.length := by
    have h := congrArg List.length he2
    rw [List.length_map, List.length_zipWith, List.length_map, List.length_map, ← hlen,
      min_self] at h
    exact h
  obtain ⟨e3, hx3, hl3, hw3, he3⟩ :=
    allAndList_spec nAll rEq.2 rEq.1 rT.2 hx2.1 (lt_of_lt_of_le hw1 hn2) hw2
  refine ⟨e3, wireExt_trans hx1 (wireExt_trans hx2 hx3), ?_, hw3, ?_⟩
  · rw [hl3, hl2, hl1, hrEq_len]; omega
  · rw [he3, hx2.2.2 _ hw1, he1]
    have hzip := list_zipWith_beq_eq (xs.map e1) (ys.map e1)
      (by rw [List.length_map, List.length_map, hlen])
    have hmap_x : xs.map e1 = xs.map env := wireExt_map_eval hx1 hxs
    have hmap_y : ys.map e1 = ys.map env := wireExt_map_eval hx1 hys
    have he2_map : rEq.2.map e2 = List.zipWith (fun a b => a == b) (xs.map e1) (ys.map e1) := he2
    have hconv : (∀ w ∈ rEq.2, e2 w = true) ↔
        ∀ b ∈ List.zipWith (fun a b => a == b) (xs.map e1) (ys.map e1), b = true := by
      rw [← he2_map]
      simp only [List.mem_map]
      exact ⟨fun h b ⟨w, hw, hb⟩ => hb ▸ h w hw, fun h w hw => h (e2 w) ⟨w, hw, rfl⟩⟩
    rw [hconv, hzip, hmap_x, hmap_y]
    simp

private lemma compactCheckStream_of_slotStream (n₀ L targetLen : ℕ)
    {gs : List TermGate} {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches n₀ gs init env) (h0 : 0 < nextW n₀ gs)
    (slots : List CompactSlot) (finalOff targetWires : List ℕ) (bits : List Bool)
    (hstream : SlotStreamEncodes env slots 0 bits)
    (hbits_len : bits.length = bitsToNat (finalOff.map env))
    (hslots_lt : slots.length < 2 ^ L) (htarg_lt : targetLen < 2 ^ L)
    (hfinal_len : finalOff.length = L) (htarg_len : targetWires.length = targetLen)
    (hslots_wf : ∀ s ∈ slots, s.WF (nextW n₀ gs) L)
    (hfinal_lt : ∀ w ∈ finalOff, w < nextW n₀ gs)
    (htarg_lt_w : ∀ w ∈ targetWires, w < nextW n₀ gs) :
    let res := compactCheckStream n₀ L targetLen gs slots finalOff targetWires
    ∃ env', WireExt n₀ gs init env res.1 env' ∧
      res.1.length ≤ gs.length + (2 ^ L - slots.length) * (L + 1) +
        L * (2 ^ L * (4 * L + 9)) + L + (2 * L + 1) + 2 * targetLen + (targetLen + 1) + 1 ∧
      res.2 < nextW n₀ res.1 ∧
      (env' res.2 = true ↔ bits = targetWires.map env) := by
  rcases hstream with ⟨act, dest, val, hd⟩
  let act' : ℕ → Prop := fun m => m < slots.length ∧ act m
  have hbits_lt : bits.length < 2 ^ L := lt_of_le_of_lt hd.hlen hslots_lt
  obtain ⟨e1, hx1, hl1, hw1, he1⟩ := compactCheckStream_spec n₀ L targetLen hm h0
    slots finalOff targetWires hslots_lt.le htarg_lt hfinal_len htarg_len
    hslots_wf hfinal_lt htarg_lt_w act' dest val
    (fun m _ => ⟨fun hm => by
        have hs := hd.hslot m hm
        exact ⟨⟨fun h => ⟨hm, hs.1.mp h⟩, fun h => hs.1.mpr h.2⟩,
          fun h => hs.2 h.2⟩,
      fun hle h => absurd h.1 (Nat.not_lt.mpr hle)⟩)
    (fun m₁ m₂ hlt _ _ h1 h2 => hd.hmono m₁ m₂ hlt h1.1 h2.1 h1.2 h2.2)
    (fun m _ hm => lt_trans (by simpa using (hd.hdest m hm.1 hm.2).2.1) hbits_lt)
  refine ⟨e1, hx1, hl1, hw1, ?_⟩
  rw [he1]
  constructor
  · rintro ⟨hfin, hall⟩
    have hlen_b : bits.length = targetLen := hbits_len.trans hfin
    refine List.ext_getElem (by rw [hlen_b, List.length_map, htarg_len]) fun u hu1 hu2 => ?_
    have hu_t : u < targetLen := hlen_b ▸ hu1
    obtain ⟨m, hm, hm_act, hm_dest, hm_val⟩ := hall u hu_t
    obtain ⟨m', hm', hm'_act, hm'_dest, hm'_val⟩ := hd.hsurj u (hlen_b.symm ▸ hu_t)
    have hm_eq : m = m' := by
      rcases lt_trichotomy m m' with hlt | rfl | hgt
      · exact absurd ((hd.hmono m m' hlt hm hm' hm_act.2 hm'_act).1)
          (by rw [hm_dest, hm'_dest]; omega)
      · rfl
      · exact absurd ((hd.hmono m' m hgt hm' hm hm'_act hm_act.2).1)
          (by rw [hm_dest, hm'_dest]; omega)
    subst hm_eq
    have hget_b : bits.getD u false = bits[u]'hu1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu1, Option.getD_some]
    have hget_t : targetWires.getD u 0 = targetWires[u]'(by rw [htarg_len]; exact hu_t) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [htarg_len]; exact hu_t),
        Option.getD_some]
    rw [List.getElem_map, ← hget_t, ← hm_val, hm'_val, hget_b]
  · intro heq
    have hlen_b : bits.length = targetLen := by
      have h := congrArg List.length heq
      rwa [List.length_map, htarg_len] at h
    refine ⟨hbits_len.symm.trans hlen_b, fun u hu => ?_⟩
    obtain ⟨m, hm, hm_act, hm_dest, hm_val⟩ := hd.hsurj u (hlen_b ▸ hu)
    refine ⟨m, hm, ⟨hm, hm_act⟩, by simpa using hm_dest, ?_⟩
    have hget_b : bits.getD u false = (targetWires.map env).getD u false := by rw [heq]
    have hget_t : (targetWires.map env).getD u false = env (targetWires.getD u 0) := by
      have hu_w : u < targetWires.length := by rw [htarg_len]; exact hu
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_w,
        Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hu_w, Option.getD_some]
    rw [hm_val, hget_b, hget_t]

private noncomputable def s1InitState (N : WireNetworkSpec) (L nAll : ℕ) : S1LoopState N :=
  let rTrue := mkConst nAll [⟨0, 0, fun _ _ => false⟩] true
  let rZero := constNatWires nAll rTrue.1 L 0
  { gs := rZero.1
    vWires := fun _ => rZero.2
    selOffWires := rZero.2
    payOffWires := fun _ => rZero.2
    allValidWire := rTrue.2
    allFProdWire := rTrue.2
    selSlots := []
    paySlots := fun _ => [] }

private lemma s1InitState_wf (N : WireNetworkSpec) (L nAll : ℕ) (h0 : 0 < nAll) :
    S1StateWF N nAll L (s1InitState N L nAll) ∧
      (s1InitState N L nAll).gs.length = L + 2 ∧
      nAll < nextW nAll (s1InitState N L nAll).gs := by
  dsimp only [s1InitState]
  have hwf0 : GatesWF nAll [⟨0, 0, fun _ _ => false⟩] := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    exact ⟨h0, h0⟩
  have h00 : 0 < nextW nAll [⟨0, 0, fun _ _ => false⟩] := by simp [nextW]
  have hT := mkConst_wf hwf0 h00 true
  set rTrue := mkConst nAll [⟨0, 0, fun _ _ => false⟩] true
  have hT_len : rTrue.1.length = 2 := by simp [rTrue, mkConst, emitGate]
  have hT_w : rTrue.2 < nextW nAll rTrue.1 := by simp [rTrue, mkConst, emitGate, nextW]
  have h01 : 0 < nextW nAll rTrue.1 := by omega
  have hZ := constNatWires_wf_out nAll L 0 rTrue.1 hT h01
  have hZ_len := constNatWires_len_eq nAll rTrue.1 L 0
  set rZero := constNatWires nAll rTrue.1 L 0
  have hn1 : nextW nAll rTrue.1 ≤ nextW nAll rZero.1 := by simp [nextW]; omega
  refine ⟨⟨hZ.1, by simp [nextW]; omega, fun _ w hw => hZ.2.2 w hw, fun _ => hZ_len.2,
    fun w hw => hZ.2.2 w hw, hZ_len.2, fun _ w hw => hZ.2.2 w hw, fun _ => hZ_len.2,
    lt_of_lt_of_le hT_w hn1, lt_of_lt_of_le hT_w hn1,
    fun _ h => False.elim (List.not_mem_nil h),
    fun _ _ h => False.elim (List.not_mem_nil h)⟩, ?_, by simp [nextW]; omega⟩
  rw [hZ_len.1, hT_len]; omega

private lemma s1InitState_spec (N : WireNetworkSpec) (L nAll : ℕ) (h0 : 0 < nAll)
    {init : List Bool} (hinit : init.length = nAll) :
    let st := s1InitState N L nAll
    ∃ env, EnvMatches nAll st.gs init env ∧
      env nAll = false ∧
      (∀ e, bitsToNat ((st.vWires e).map env) = 0) ∧
      bitsToNat (st.selOffWires.map env) = 0 ∧
      (∀ e, bitsToNat ((st.payOffWires e).map env) = 0) ∧
      env st.allValidWire = true ∧
      env st.allFProdWire = true ∧
      SlotStreamEncodes env st.selSlots 0 [] ∧
      (∀ ep, SlotStreamEncodes env (st.paySlots ep) 0 []) := by
  dsimp only [s1InitState]
  have hwf0 : GatesWF nAll [⟨0, 0, fun _ _ => false⟩] := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    exact ⟨h0, h0⟩
  have h00 : 0 < nextW nAll [⟨0, 0, fun _ _ => false⟩] := by simp [nextW]
  let env₀ := fun w => if w < nAll then init.getD w false else
    (evalTermGates [⟨0, 0, fun _ _ => false⟩] init).getD w false
  have hm0 : EnvMatches nAll [⟨0, 0, fun _ _ => false⟩] init env₀ := by
    refine ⟨hinit, fun k _ => ?_⟩
    dsimp only [env₀]
    split_ifs with hk
    · exact evalTermGates_getD_lt _ _ _ (hinit.symm ▸ hk)
    · rfl
  have henv0 : env₀ nAll = false := by
    dsimp only [env₀]
    rw [if_neg (Nat.lt_irrefl nAll), ← hinit]
    simpa [List.length_nil, Nat.add_zero] using
      evalTermGates_cons_step ⟨0, 0, fun _ _ => false⟩ [] init
  obtain ⟨e1, hx1, hl1, hw1, he1⟩ := mkConst_spec hm0 h00 true
  set rTrue := mkConst nAll [⟨0, 0, fun _ _ => false⟩] true
  have hn1 : nextW nAll [⟨0, 0, fun _ _ => false⟩] ≤ nextW nAll rTrue.1 := by
    simp [nextW]; omega
  obtain ⟨e2, hx2, hl2, hlen2, hw2, he2⟩ :=
    constNatWires_spec hx1.1 (lt_of_lt_of_le h00 hn1) L 0
  have hx02 := wireExt_trans hx1 hx2
  refine ⟨e2, hx2.1, ?_, fun _ => ?_, ?_, fun _ => ?_, ?_, ?_,
    slotStreamEncodes_nil _ _, fun _ => slotStreamEncodes_nil _ _⟩
  · rw [hx02.2.2 nAll (by simp [nextW])]; exact henv0
  · simp only [he2, Nat.zero_mod]
  · simp only [he2, Nat.zero_mod]
  · simp only [he2, Nat.zero_mod]
  · rw [hx2.2.2 _ hw1, he1]
  · rw [hx2.2.2 _ hw1, he1]

private noncomputable def buildS1Loop {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW : ℕ) : ℕ → S1LoopState N → S1LoopState N
  | 0, st => st
  | rem + 1, st =>
    buildS1Loop T P gI v₀ a L n₀ nAll falseW rem
      (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st)

private lemma buildS1Loop_wf_out {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth : ℕ) :
    ∀ (rem : ℕ) (st : S1LoopState N),
      S1StateWF N nAll L st → rem ≤ depth → n₀ ≤ nAll →
      n₀ + depth * s1StepHid P v₀ ≤ nAll →
      segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ →
      falseW < nextW nAll st.gs → P.b_s ≤ L → P.b_S ≤ L →
      let st' := buildS1Loop T P gI v₀ a L n₀ nAll falseW rem st
      S1StateWF N nAll L st' ∧ st.gs.length ≤ st'.gs.length
  | 0, st, hst, _, _, _, _, _, _, _ => ⟨hst, le_refl _⟩
  | rem + 1, st, hst, hrem, hn0, hnAll, hdem, hfalse, hbsL, hbSL => by
    dsimp only [buildS1Loop]
    have hstep := buildS1Step_wf_out T P gI v₀ a L n₀ nAll falseW depth rem st hst
      hrem hn0 hnAll hdem hfalse hbsL hbSL
    set st1 := buildS1Step T P gI v₀ a L n₀ nAll falseW rem st
    have hn1 : nextW nAll st.gs ≤ nextW nAll st1.gs := Nat.add_le_add_left hstep.2 nAll
    have hrec := buildS1Loop_wf_out T P gI v₀ a L n₀ nAll falseW depth rem st1 hstep.1
      (Nat.le_of_lt hrem) hn0 hnAll hdem (lt_of_lt_of_le hfalse hn1) hbsL hbSL
    exact ⟨hrec.1, le_trans hstep.2 hrec.2⟩

private noncomputable def padDemAssign {N : WireNetworkSpec} {a : N.I → ℕ}
    (d_vec : N.I → ℕ) (depth : ℕ) (de : DemAssign N a) :
    DemAssign N (fun i => depth * d_vec i) :=
  (fun i k => if h : k.val < a i then de.1 i ⟨k.val, h⟩ else 0,
   fun i k => if h : k.val < a i then de.2 i ⟨k.val, h⟩ else 0)

private noncomputable def prefixDemAssign {N : WireNetworkSpec} {d_vec : N.I → ℕ}
    {depth : ℕ} (de : DemAssign N (fun i => depth * d_vec i))
    (rem : ℕ) (hrem : rem ≤ depth) : DemAssign N (fun i => rem * d_vec i) :=
  (fun i k => de.1 i ⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ hrem)⟩,
   fun i k => de.2 i ⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ hrem)⟩)

private noncomputable def supAssignOfMid (N : WireNetworkSpec)
    (W : N.E → ℕ) (mid : (N.E × Bool) → List Bool) : SupAssign N W :=
  fun e =>
    (fun k => if (mid (e, false)).getD k.val false then 1 else 0,
     fun k => if (mid (e, true)).getD k.val false then 1 else 0)

private lemma list_getD_append_left_bool {l₁ l₂ : List Bool} {k : ℕ} (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k false = l₁.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

private lemma list_getD_append_right_bool {l₁ l₂ : List Bool} {k : ℕ} :
    (l₁ ++ l₂).getD (l₁.length + k) false = l₂.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

private lemma evalPay_step_mid_eq {N : WireNetworkSpec} {H' : ℝ}
    {T : RatS1Template N H'} (gI : N.I → Fin T.KI) {a : N.I → ℕ}
    (v₀ : N.V) {depth rem : ℕ} (hrem : rem < depth) (de : DemAssign N a)
    {v : N.E → ℕ} (j : (T.impl (ratTemplatePickGE T v, gI)).ι)
    (sub : TreeLeaf (ratTemplateTree T gI rem
      (fun e => v e + ((T.impl (ratTemplatePickGE T v, gI)).S j e +
        T.s (ratTemplatePickGE T v, gI) j))))
    (chunk suf : (N.E × Bool) → List Bool)
    (hchunk_len : ∀ ep ∈ incSupEnds N v₀,
      (chunk ep).length = (T.impl (ratTemplatePickGE T v, gI)).S j ep.1)
    (_hsuf_len : ∀ ep ∈ incSupEnds N v₀, (suf ep).length = sub.payWidths ep.1) :
    TreeLeaf.evalPay (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)) v₀
      (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) (rem + 1) hrem)
      (supAssignOfMid N
        (TreeLeaf.payWidths
          (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)))
        (fun ep => chunk ep ++ suf ep)) =
      (T.impl (ratTemplatePickGE T v, gI)).F j v₀
        (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
          de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
         fun i k => if h : rem * T.d_vec gI i + k.val < a i then
          de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
        (supAssignOfMid N ((T.impl (ratTemplatePickGE T v, gI)).S j) chunk) *
      TreeLeaf.evalPay sub v₀
        (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) rem (Nat.le_of_lt hrem))
        (supAssignOfMid N sub.payWidths suf) := by
  dsimp only [TreeLeaf.evalPay]
  let de_full := padDemAssign (T.d_vec gI) depth de
  let de_rem : DemAssign N (T.d_vec gI) :=
    (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
      de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
     fun i k => if h : rem * T.d_vec gI i + k.val < a i then
      de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
  congr 1
  · have hde_eq :
        ((fun i => (splitFinAdd ((prefixDemAssign de_full (rem + 1) hrem).1 i ∘
            Fin.cast (stepDemCast rem (T.d_vec gI i)).symm)).2,
          fun i => (splitFinAdd ((prefixDemAssign de_full (rem + 1) hrem).2 i ∘
            Fin.cast (stepDemCast rem (T.d_vec gI i)).symm)).2) :
          DemAssign N (T.d_vec gI)) = de_rem := rfl
    rw [hde_eq]
    apply (T.impl (ratTemplatePickGE T v, gI)).localSup
    · intro e he
      funext k
      have hep : (e, false) ∈ incSupEnds N v₀ :=
        (mem_incSupEnds N v₀ (e, false)).mpr (Or.inl ⟨rfl, he⟩)
      dsimp only [splitFinAdd, supAssignOfMid]
      rw [Fin.val_castAdd, list_getD_append_left_bool (by rw [hchunk_len _ hep]; exact k.isLt)]
    · intro e he
      funext k
      have hep : (e, true) ∈ incSupEnds N v₀ :=
        (mem_incSupEnds N v₀ (e, true)).mpr (Or.inr ⟨rfl, he⟩)
      dsimp only [splitFinAdd, supAssignOfMid]
      rw [Fin.val_castAdd, list_getD_append_left_bool (by rw [hchunk_len _ hep]; exact k.isLt)]
  · have hde_eq2 :
        ((fun i => (splitFinAdd ((prefixDemAssign de_full (rem + 1) hrem).1 i ∘
            Fin.cast (stepDemCast rem (T.d_vec gI i)).symm)).1,
          fun i => (splitFinAdd ((prefixDemAssign de_full (rem + 1) hrem).2 i ∘
            Fin.cast (stepDemCast rem (T.d_vec gI i)).symm)).1) :
          DemAssign N (fun i => rem * T.d_vec gI i)) =
        prefixDemAssign de_full rem (Nat.le_of_lt hrem) := rfl
    rw [hde_eq2]
    apply TreeLeaf.evalPay_localSup
    · intro e he
      funext k
      have hep : (e, false) ∈ incSupEnds N v₀ :=
        (mem_incSupEnds N v₀ (e, false)).mpr (Or.inl ⟨rfl, he⟩)
      dsimp only [splitFinAdd, supAssignOfMid]
      have hlen := hchunk_len (e, false) hep
      rw [Fin.val_natAdd, ← hlen, list_getD_append_right_bool]
    · intro e he
      funext k
      have hep : (e, true) ∈ incSupEnds N v₀ :=
        (mem_incSupEnds N v₀ (e, true)).mpr (Or.inr ⟨rfl, he⟩)
      dsimp only [splitFinAdd, supAssignOfMid]
      have hlen := hchunk_len (e, true) hep
      rw [Fin.val_natAdd, ← hlen, list_getD_append_right_bool]

private lemma wireExt_of_prefix {n₀ : ℕ} {gs₁ gs₂ : List TermGate} {init : List Bool}
    {env₁ : ℕ → Bool} (hm₁ : EnvMatches n₀ gs₁ init env₁) (_hwf₂ : GatesWF n₀ gs₂)
    (hpref : gs₁ <+: gs₂) :
    ∃ env₂, WireExt n₀ gs₁ init env₁ gs₂ env₂ := by
  rcases hpref with ⟨extra, rfl⟩
  let env₂ := fun w => if w < n₀ then init.getD w false else
    (evalTermGates (gs₁ ++ extra) init).getD w false
  have hm₂ : EnvMatches n₀ (gs₁ ++ extra) init env₂ := by
    refine ⟨hm₁.1, fun k _ => ?_⟩
    dsimp only [env₂]
    split_ifs with hk
    · exact evalTermGates_getD_lt _ _ _ (hm₁.1.symm ▸ hk)
    · rfl
  refine ⟨env₂, hm₂, by simp, fun w hw => ?_⟩
  rw [← hm₁.2 w hw]
  dsimp only [env₂]
  split_ifs with hlt
  · rw [evalTermGates_getD_lt gs₁ init w (by rw [hm₁.1]; exact hlt)]
  · rw [evalTermGates_append, evalTermGates_getD_lt extra (evalTermGates gs₁ init)
      w (by rw [evalTermGates_length, hm₁.1]; exact hw)]

private lemma mkConst_prefix (n₀ : ℕ) (gs : List TermGate) (v : Bool) :
    gs <+: (mkConst n₀ gs v).1 := ⟨_, rfl⟩

private lemma mkNot_prefix (n₀ : ℕ) (gs : List TermGate) (a : ℕ) :
    gs <+: (mkNot n₀ gs a).1 := ⟨_, rfl⟩

private lemma mkAnd_prefix (n₀ : ℕ) (gs : List TermGate) (a b : ℕ) :
    gs <+: (mkAnd n₀ gs a b).1 := ⟨_, rfl⟩

private lemma mkOr_prefix (n₀ : ℕ) (gs : List TermGate) (a b : ℕ) :
    gs <+: (mkOr n₀ gs a b).1 := ⟨_, rfl⟩

private lemma mkXor_prefix (n₀ : ℕ) (gs : List TermGate) (a b : ℕ) :
    gs <+: (mkXor n₀ gs a b).1 := ⟨_, rfl⟩

private lemma constNatWires_prefix (n₀ : ℕ) :
    ∀ (b val : ℕ) (gs : List TermGate), gs <+: (constNatWires n₀ gs b val).1
  | 0, _, gs => List.prefix_refl gs
  | b + 1, val, gs => by
    dsimp only [constNatWires]
    exact (mkConst_prefix n₀ gs (decide (val % 2 = 1))).trans
      (constNatWires_prefix n₀ b (val / 2) _)

private lemma padBitsWires_prefix (n₀ : ℕ) (gs : List TermGate) (xs : List ℕ) (W : ℕ) :
    gs <+: (padBitsWires n₀ gs xs W).1 :=
  constNatWires_prefix n₀ (W - xs.length) 0 gs

private lemma cmpBitsAux_prefix (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (gs : List TermGate) (acc : ℕ), gs <+: (cmpBitsAux n₀ gs xs ys acc).1
  | [], _, gs, _ => List.prefix_refl gs
  | _ :: _, [], gs, _ => List.prefix_refl gs
  | x :: xs, y :: ys, gs, acc => by
    dsimp only [cmpBitsAux]
    set r1 := mkNot n₀ gs x
    set r2 := mkAnd n₀ r1.1 r1.2 y
    set r3 := mkOr n₀ r2.1 r1.2 y
    set r4 := mkAnd n₀ r3.1 r3.2 acc
    set r5 := mkOr n₀ r4.1 r2.2 r4.2
    have h1 : gs <+: r5.1 :=
      (mkNot_prefix n₀ gs x).trans
        ((mkAnd_prefix n₀ r1.1 r1.2 y).trans
          ((mkOr_prefix n₀ r2.1 r1.2 y).trans
            ((mkAnd_prefix n₀ r3.1 r3.2 acc).trans (mkOr_prefix n₀ r4.1 r2.2 r4.2))))
    exact h1.trans (cmpBitsAux_prefix n₀ xs ys r5.1 r5.2)

private lemma ltBitsWires_prefix (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ) :
    gs <+: (ltBitsWires n₀ gs xs ys).1 := by
  dsimp only [ltBitsWires]
  set r0 := mkConst n₀ gs false
  exact (mkConst_prefix n₀ gs false).trans (cmpBitsAux_prefix n₀ xs ys r0.1 r0.2)

private lemma addBitsAux_prefix (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (gs : List TermGate) (c : ℕ), gs <+: (addBitsAux n₀ gs xs ys c).1
  | [], _, gs, _ => List.prefix_refl gs
  | _ :: _, [], gs, _ => List.prefix_refl gs
  | x :: xs, y :: ys, gs, c => by
    dsimp only [addBitsAux]
    set r1 := mkXor n₀ gs x y
    set r2 := mkXor n₀ r1.1 r1.2 c
    set r3 := mkAnd n₀ r2.1 x y
    set r4 := mkAnd n₀ r3.1 r1.2 c
    set r5 := mkOr n₀ r4.1 r3.2 r4.2
    have h1 : gs <+: r5.1 :=
      (mkXor_prefix n₀ gs x y).trans
        ((mkXor_prefix n₀ r1.1 r1.2 c).trans
          ((mkAnd_prefix n₀ r2.1 x y).trans
            ((mkAnd_prefix n₀ r3.1 r1.2 c).trans (mkOr_prefix n₀ r4.1 r3.2 r4.2))))
    exact h1.trans (addBitsAux_prefix n₀ xs ys r5.1 r5.2)

private lemma addBitsWires_prefix (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ) :
    gs <+: (addBitsWires n₀ gs xs ys).1 := by
  dsimp only [addBitsWires]
  set r0 := mkConst n₀ gs false
  exact (mkConst_prefix n₀ gs false).trans (addBitsAux_prefix n₀ xs ys r0.1 r0.2)

private lemma buildSelSlotsStep_out_len (nAll L validWire : ℕ)
    (sWires codeWires selOffWires : List ℕ) :
    ∀ (r : ℕ) (gs : List TermGate),
      (buildSelSlotsStep nAll L validWire sWires codeWires selOffWires r gs).2.length = r
  | 0, _ => rfl
  | r + 1, gs => by
    simp [buildSelSlotsStep, buildSelSlotsStep_out_len nAll L validWire sWires codeWires
      selOffWires r gs]

private lemma buildSelSlotsStep_prefix (nAll L validWire : ℕ)
    (sWires codeWires selOffWires : List ℕ) :
    ∀ (r : ℕ) (gs : List TermGate),
      gs <+: (buildSelSlotsStep nAll L validWire sWires codeWires selOffWires r gs).1
  | 0, gs => List.prefix_refl gs
  | r + 1, gs => by
    dsimp only [buildSelSlotsStep]
    set prev := buildSelSlotsStep nAll L validWire sWires codeWires selOffWires r gs
    set rC := constNatWires nAll prev.1 L r
    set rLt := ltBitsWires nAll rC.1 rC.2 sWires
    set rAct := mkAnd nAll rLt.1 validWire rLt.2
    exact (buildSelSlotsStep_prefix nAll L validWire sWires codeWires selOffWires r gs).trans
      ((constNatWires_prefix nAll L r prev.1).trans
        ((ltBitsWires_prefix nAll rC.1 rC.2 sWires).trans
          ((mkAnd_prefix nAll rLt.1 validWire rLt.2).trans
            (addBitsWires_prefix nAll rAct.1 selOffWires rC.2))))

private lemma buildPaySlotsOneEp_out_len (nAll L validWire : ℕ)
    (SWires payOffWires payGuessEp : List ℕ) :
    ∀ (r : ℕ) (gs : List TermGate) (okW : ℕ),
      (buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW).2.2.length = r
  | 0, _, _ => rfl
  | r + 1, gs, okW => by
    simp [buildPaySlotsOneEp,
      buildPaySlotsOneEp_out_len nAll L validWire SWires payOffWires payGuessEp r gs okW]

private lemma buildPaySlotsOneEp_prefix (nAll L validWire : ℕ)
    (SWires payOffWires payGuessEp : List ℕ) :
    ∀ (r : ℕ) (gs : List TermGate) (okW : ℕ),
      gs <+: (buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW).1
  | 0, gs, _ => List.prefix_refl gs
  | r + 1, gs, okW => by
    dsimp only [buildPaySlotsOneEp]
    set prev := buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW
    set rC := constNatWires nAll prev.1 L r
    set rLt := ltBitsWires nAll rC.1 rC.2 SWires
    set rAct := mkAnd nAll rLt.1 validWire rLt.2
    set rDest := addBitsWires nAll rAct.1 payOffWires rC.2
    set rNotG := mkNot nAll rDest.1 (payGuessEp.getD r 0)
    set rOr := mkOr nAll rNotG.1 rAct.2 rNotG.2
    have h1 : gs <+: prev.1 := buildPaySlotsOneEp_prefix nAll L validWire SWires payOffWires
      payGuessEp r gs okW
    have h2 : prev.1 <+: rNotG.1 :=
      (constNatWires_prefix nAll L r prev.1).trans
        ((ltBitsWires_prefix nAll rC.1 rC.2 SWires).trans
          ((mkAnd_prefix nAll rLt.1 validWire rLt.2).trans
            ((addBitsWires_prefix nAll rAct.1 payOffWires rC.2).trans
              (mkNot_prefix nAll rDest.1 (payGuessEp.getD r 0)))))
    have h3 : rNotG.1 <+: (mkAnd nAll rOr.1 prev.2.1 rOr.2).1 :=
      (mkOr_prefix nAll rNotG.1 rAct.2 rNotG.2).trans (mkAnd_prefix nAll rOr.1 prev.2.1 rOr.2)
    exact h1.trans (h2.trans h3)

private lemma buildPaySlotsOneEp_ok_false (nAll L validWire : ℕ)
    (SWires payOffWires payGuessEp : List ℕ) :
    ∀ (r : ℕ) (gs : List TermGate) (okW : ℕ) {init : List Bool} {env : ℕ → Bool},
      GatesWF nAll gs → EnvMatches nAll gs init env → 0 < nextW nAll gs →
      validWire < nextW nAll gs → okW < nextW nAll gs →
      (∀ w ∈ SWires, w < nextW nAll gs) →
      (∀ w ∈ payOffWires, w < nextW nAll gs) →
      (∀ w ∈ payGuessEp, w < nextW nAll gs) →
      SWires.length = L → payOffWires.length = L → r ≤ payGuessEp.length →
      env okW = false →
      let res := buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW
      ∃ env', WireExt nAll gs init env res.1 env' ∧ env' res.2.1 = false
  | 0, gs, okW, _, env, _, hm, _, _, _, _, _, _, _, _, _, hokF =>
    ⟨env, wireExt_refl hm, hokF⟩
  | r + 1, gs, okW, init, env, hwf, hm, h0, hv, hok, hS, ho, hp, hSL, hoL, hr, hokF => by
    dsimp only [buildPaySlotsOneEp]
    obtain ⟨e1, hx1, hok1⟩ := buildPaySlotsOneEp_ok_false nAll L validWire SWires payOffWires
      payGuessEp r gs okW hwf hm h0 hv hok hS ho hp hSL hoL (by omega) hokF
    have h1 := buildPaySlotsOneEp_wf_out nAll L validWire SWires payOffWires payGuessEp
      gs okW hwf h0 hv hok hS ho hp hSL hoL r (by omega)
    set prev := buildPaySlotsOneEp nAll L validWire SWires payOffWires payGuessEp r gs okW
    have hn1 : nextW nAll gs ≤ nextW nAll prev.1 := Nat.add_le_add_left h1.2.2.1 nAll
    have h01 : 0 < nextW nAll prev.1 := lt_of_lt_of_le h0 hn1
    have hC := constNatWires_wf_out nAll L r prev.1 h1.1 h01
    have hCL := constNatWires_len_eq nAll prev.1 L r
    set rC := constNatWires nAll prev.1 L r
    have hnC : nextW nAll prev.1 ≤ nextW nAll rC.1 := by simp [rC, hCL.1, nextW]
    have h0C : 0 < nextW nAll rC.1 := lt_of_lt_of_le h01 hnC
    have hLt := ltBitsWires_wf_out nAll rC.1 hC.1 h0C rC.2 SWires
      hC.2.2 (fun w hw => lt_of_lt_of_le (hS w hw) (le_trans hn1 hnC))
    set rLt := ltBitsWires nAll rC.1 rC.2 SWires
    have hnLt : nextW nAll rC.1 ≤ nextW nAll rLt.1 := Nat.add_le_add_left hLt.2.1 nAll
    have hAct_wf := mkAnd_wf hLt.1 (lt_of_lt_of_le hv (le_trans hn1 (le_trans hnC hnLt))) hLt.2.2
    set rAct := mkAnd nAll rLt.1 validWire rLt.2
    have hnAct : nextW nAll rLt.1 ≤ nextW nAll rAct.1 := by
      simp [rAct, mkAnd, emitGate, nextW]
    have hAct_w : rAct.2 < nextW nAll rAct.1 := by simp [rAct, mkAnd, emitGate, nextW]
    have hDest := addBitsWires_wf_out nAll rAct.1 hAct_wf (lt_of_lt_of_le h0C (le_trans hnLt hnAct))
      payOffWires rC.2 (fun w hw => lt_of_lt_of_le (ho w hw) (le_trans hn1 (le_trans hnC
        (le_trans hnLt hnAct))))
      (fun w hw => lt_of_lt_of_le (hC.2.2 w hw) (le_trans hnLt hnAct))
    set rDest := addBitsWires nAll rAct.1 payOffWires rC.2
    have hnDest : nextW nAll rAct.1 ≤ nextW nAll rDest.1 := Nat.add_le_add_left hDest.2.1 nAll
    have hpm : payGuessEp.getD r 0 ∈ payGuessEp := by
      simp only [List.getD, List.getElem?_eq_getElem hr]; exact List.getElem_mem _
    have hNotG_wf := mkNot_wf hDest.1
      (lt_of_lt_of_le (hp _ hpm) (le_trans hn1 (le_trans hnC (le_trans hnLt (le_trans hnAct
        hnDest)))))
    set rNotG := mkNot nAll rDest.1 (payGuessEp.getD r 0)
    have hnNotG : nextW nAll rDest.1 ≤ nextW nAll rNotG.1 := by
      simp [rNotG, mkNot, emitGate, nextW]
    have hNotG_w : rNotG.2 < nextW nAll rNotG.1 := by simp [rNotG, mkNot, emitGate, nextW]
    have hOr_wf := mkOr_wf hNotG_wf (lt_of_lt_of_le hAct_w (le_trans hnDest hnNotG)) hNotG_w
    set rOr := mkOr nAll rNotG.1 rAct.2 rNotG.2
    have hnOr : nextW nAll rNotG.1 ≤ nextW nAll rOr.1 := by
      simp [rOr, mkOr, emitGate, nextW]
    have hOr_w : rOr.2 < nextW nAll rOr.1 := by simp [rOr, mkOr, emitGate, nextW]
    have hprev_or : prev.1 <+: rOr.1 :=
      (constNatWires_prefix nAll L r prev.1).trans
        ((ltBitsWires_prefix nAll rC.1 rC.2 SWires).trans
          ((mkAnd_prefix nAll rLt.1 validWire rLt.2).trans
            ((addBitsWires_prefix nAll rAct.1 payOffWires rC.2).trans
              ((mkNot_prefix nAll rDest.1 (payGuessEp.getD r 0)).trans
                (mkOr_prefix nAll rNotG.1 rAct.2 rNotG.2)))))
    obtain ⟨eOr, hxOr⟩ := wireExt_of_prefix hx1.1 hOr_wf hprev_or
    obtain ⟨eOk, hxOk, _, _, heOk⟩ := mkAnd_spec hxOr.1
      (lt_of_lt_of_le h1.2.2.2.1 (le_trans hnC (le_trans hnLt (le_trans hnAct
        (le_trans hnDest (le_trans hnNotG hnOr)))))) hOr_w
    refine ⟨eOk, wireExt_trans hx1 (wireExt_trans hxOr hxOk), ?_⟩
    rw [heOk, hxOr.2.2 _ h1.2.2.2.1, hok1]
    simp

private lemma buildPaySlotsAllEps_not_in {N : WireNetworkSpec} (nAll L S_max validWire : ℕ)
    (SWires payOffWires : N.E → List ℕ) (payGuess : (N.E × Bool) → List ℕ) :
    ∀ (ls : List (N.E × Bool)) (gs : List TermGate) (okW : ℕ)
      (slotsMap : N.E × Bool → List CompactSlot) (ep : N.E × Bool), ep ∉ ls →
      (buildPaySlotsAllEps nAll L S_max validWire SWires payOffWires payGuess
        ls gs okW slotsMap).2.2 ep = slotsMap ep
  | [], _, _, _, _, _ => rfl
  | x :: rest, gs, okW, slotsMap, ep, hnot => by
    dsimp only [buildPaySlotsAllEps]
    have hne : ep ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : ep ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [buildPaySlotsAllEps_not_in nAll L S_max validWire SWires payOffWires payGuess
      rest _ _ _ ep hnot']
    simp [if_neg hne]

private lemma buildPaySlotsAllEps_out_len {N : WireNetworkSpec} (nAll L S_max validWire : ℕ)
    (SWires payOffWires : N.E → List ℕ) (payGuess : (N.E × Bool) → List ℕ) :
    ∀ (ls : List (N.E × Bool)) (_hn : ls.Nodup) (gs : List TermGate) (okW : ℕ)
      (slotsMap : N.E × Bool → List CompactSlot) (ep : N.E × Bool), ep ∈ ls →
      ((buildPaySlotsAllEps nAll L S_max validWire SWires payOffWires payGuess
        ls gs okW slotsMap).2.2 ep).length = S_max
  | [], _, _, _, _, _, h => by cases h
  | ep :: rest, hn, gs, okW, slotsMap, ep', hep' => by
    obtain ⟨hnot, rest_nd⟩ := List.nodup_cons.mp hn
    dsimp only [buildPaySlotsAllEps]
    rcases List.mem_cons.mp hep' with rfl | hmem
    · rw [buildPaySlotsAllEps_not_in nAll L S_max validWire SWires payOffWires payGuess rest
        _ _ _ ep' hnot]
      simp [buildPaySlotsOneEp_out_len]
    · exact buildPaySlotsAllEps_out_len nAll L S_max validWire SWires payOffWires payGuess
        rest rest_nd _ _ _ ep' hmem

private lemma buildPaySlotsAllEps_ok_false {N : WireNetworkSpec} (nAll L S_max validWire : ℕ)
    (SWires payOffWires : N.E → List ℕ) (payGuess : (N.E × Bool) → List ℕ) :
    ∀ (ls : List (N.E × Bool)) (gs : List TermGate) (okW : ℕ)
      (slotsMap : N.E × Bool → List CompactSlot) {init : List Bool} {env : ℕ → Bool},
      GatesWF nAll gs → EnvMatches nAll gs init env → 0 < nextW nAll gs →
      validWire < nextW nAll gs → okW < nextW nAll gs →
      (∀ e w, w ∈ SWires e → w < nextW nAll gs) →
      (∀ e w, w ∈ payOffWires e → w < nextW nAll gs) →
      (∀ ep ∈ ls, ∀ w ∈ payGuess ep, w < nextW nAll gs) →
      (∀ e, (SWires e).length = L) → (∀ e, (payOffWires e).length = L) →
      (∀ ep ∈ ls, S_max ≤ (payGuess ep).length) →
      (∀ ep, ∀ s ∈ slotsMap ep, s.WF (nextW nAll gs) L) →
      env okW = false →
      let res := buildPaySlotsAllEps nAll L S_max validWire SWires payOffWires payGuess
        ls gs okW slotsMap
      ∃ env', WireExt nAll gs init env res.1 env' ∧ env' res.2.1 = false
  | [], gs, okW, _, _, env, _, hm, _, _, _, _, _, _, _, _, _, _, hokF =>
    ⟨env, wireExt_refl hm, hokF⟩
  | ep :: rest, gs, okW, slotsMap, init, env, hwf, hm, h0, hv, hok, hS, ho, hp, hSL, hoL,
      hpL, hsm, hokF => by
    dsimp only [buildPaySlotsAllEps]
    obtain ⟨e1, hx1, hok1⟩ := buildPaySlotsOneEp_ok_false nAll L validWire (SWires ep.1)
      (payOffWires ep.1) (payGuess ep) S_max gs okW hwf hm h0 hv hok (hS ep.1) (ho ep.1)
      (hp ep List.mem_cons_self) (hSL ep.1) (hoL ep.1) (hpL ep List.mem_cons_self) hokF
    have h1 := buildPaySlotsOneEp_wf_out nAll L validWire (SWires ep.1) (payOffWires ep.1)
      (payGuess ep) gs okW hwf h0 hv hok (hS ep.1) (ho ep.1)
      (hp ep List.mem_cons_self) (hSL ep.1) (hoL ep.1) S_max (hpL ep List.mem_cons_self)
    set r1 := buildPaySlotsOneEp nAll L validWire (SWires ep.1) (payOffWires ep.1)
      (payGuess ep) S_max gs okW
    have hn1 : nextW nAll gs ≤ nextW nAll r1.1 := Nat.add_le_add_left h1.2.2.1 nAll
    have h01 : 0 < nextW nAll r1.1 := lt_of_lt_of_le h0 hn1
    set slotsMap' : (N.E × Bool) → List CompactSlot := fun ep' =>
      if ep' = ep then r1.2.2 else slotsMap ep'
    have hsm' : ∀ ep', ∀ s ∈ slotsMap' ep', s.WF (nextW nAll r1.1) L := by
      intro ep' s hs
      dsimp only [slotsMap'] at hs
      split_ifs at hs
      · exact h1.2.2.2.2.2 s hs
      · exact (hsm ep' s hs).mono hn1
    obtain ⟨e2, hx2, hok2⟩ := buildPaySlotsAllEps_ok_false nAll L S_max validWire SWires
      payOffWires payGuess rest r1.1 r1.2.1 slotsMap' h1.1 hx1.1 h01
      (lt_of_lt_of_le hv hn1) h1.2.2.2.1 (fun e w hw => lt_of_lt_of_le (hS e w hw) hn1)
      (fun e w hw => lt_of_lt_of_le (ho e w hw) hn1)
      (fun ep' hep' w hw => lt_of_lt_of_le (hp ep' (List.mem_cons_of_mem _ hep') w hw) hn1)
      hSL hoL (fun ep' hep' => hpL ep' (List.mem_cons_of_mem _ hep')) hsm' hok1
    exact ⟨e2, wireExt_trans hx1 hx2, hok2⟩

private lemma mapEdgesAdd_prefix {N : WireNetworkSpec} (nAll L : ℕ) :
    ∀ (ls : List N.E) (acc delta : N.E → List ℕ) (gs : List TermGate),
      gs <+: (mapEdgesAdd nAll L acc delta ls gs).1
  | [], _, _, gs => List.prefix_refl gs
  | e :: rest, acc, delta, gs => by
    dsimp only [mapEdgesAdd]
    exact ((padBitsWires_prefix nAll gs (delta e) L).trans
      (addBitsWires_prefix nAll _ (acc e) _)).trans
      (mapEdgesAdd_prefix nAll L rest _ delta _)

private lemma buildS1Step_len_le {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth rem : ℕ) (st : S1LoopState N)
    (hst : S1StateWF N nAll L st)
    (hrem : rem < depth) (hn0 : n₀ ≤ nAll)
    (hnAll : n₀ + depth * s1StepHid P v₀ ≤ nAll)
    (hdem_tot : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀)
    (hfalse_w : falseW < nextW nAll st.gs) (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L) :
    (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st).gs.length ≤
      st.gs.length + s1StepGateCap T P v₀ L := by
  let init0 := List.replicate nAll false
  let env0 := fun w => if w < nAll then init0.getD w false else
    (evalTermGates st.gs init0).getD w false
  have hm0 : EnvMatches nAll st.gs init0 env0 := by
    refine ⟨List.length_replicate, fun k _ => ?_⟩
    dsimp only [env0]
    split_ifs with hk
    · exact evalTermGates_getD_lt _ _ _ (by rw [List.length_replicate]; exact hk)
    · rfl
  dsimp only [buildS1Step]
  set es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  have hes_len : es.length = Fintype.card N.E := by simp [es]
  have hes_mem : ∀ e : N.E, e ∈ es := fun e => by
    simp only [es, List.mem_map, List.mem_finRange, true_and]
    exact ⟨Fintype.equivFin N.E e, Equiv.symm_apply_apply _ _⟩
  let v0 : N.E → ℕ := fun e => bitsToNat ((st.vWires e).map env0)
  obtain ⟨e1, hx1, hl1, hge1⟩ := ratGridStepGadget_spec T L P.b_KE P.hbKE hm0 hst.h0
    st.vWires v0 hst.hv_len hst.hv (fun _ => rfl)
  set rGE := ratGridStepGadget T L P.b_KE nAll st.gs st.vWires
  have hn1 : nextW nAll st.gs ≤ nextW nAll rGE.1 := Nat.add_le_add_left hx1.2.1 nAll
  have h01 : 0 < nextW nAll rGE.1 := lt_of_lt_of_le hst.h0 hn1
  have hgE_val : ∀ e, (rGE.2 e).map e1 =
      List.ofFn fun k : Fin P.b_KE =>
        decide (((ratTemplatePickGE T v0 e : ℕ) / 2 ^ k.val) % 2 = 1) := fun e =>
    map_eq_ofFn_bitsToNat (rGE.2 e) e1 P.b_KE _ (hge1 e).1
      (lt_of_lt_of_le (ratTemplatePickGE T v0 e).isLt P.hbKE) (hge1 e).2.2
  set jW := s1StepJWires P v₀ n₀ rem
  set dSC := s1StepDemSrcChunk N v₀ a (T.d_vec gI) P.d_max falseW rem
  set dDC := s1StepDemDstChunk N v₀ a (T.d_vec gI) P.d_max falseW rem
  set supC := s1StepSupChunk P v₀ n₀ rem
  have hj_lt : ∀ w ∈ jW, w < nextW nAll rGE.1 := s1StepJWires_lt P v₀ hrem hnAll
  have hsup_lt : ∀ w ∈ supC, w < nextW nAll rGE.1 := s1StepSupChunk_lt P v₀ hrem hnAll
  have hdS_lt : ∀ w ∈ dSC, w < nextW nAll rGE.1 :=
    s1StepDemSrcChunk_lt N v₀ a (T.d_vec gI) P.d_max n₀ nAll falseW rem rGE.1 hn0
      (lt_of_lt_of_le hfalse_w hn1) hdem_tot
  have hdD_lt : ∀ w ∈ dDC, w < nextW nAll rGE.1 :=
    s1StepDemDstChunk_lt N v₀ a (T.d_vec gI) P.d_max n₀ nAll falseW rem rGE.1 hn0
      (lt_of_lt_of_le hfalse_w hn1) hdem_tot
  obtain ⟨_, hx2, hl2, hw_v2, _, _, hlen_c2, hw_c2, hS2, _⟩ :=
    stepTruthTableGadget_spec T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max P.hbKE
      (fun gE => P.hs_max gE gI) (fun gE => P.hS_max gE gI) P.hbs P.hbS (P.hd_max gI)
      hx1.1 h01 rGE.2 (ratTemplatePickGE T v0) (fun e => (hge1 e).1) (fun e => (hge1 e).2.1)
      hgE_val jW dSC dDC supC hj_lt
      (s1StepDemSrcChunk_len _ _ _ _ _ _ _) hdS_lt
      (s1StepDemDstChunk_len _ _ _ _ _ _ _) hdD_lt
      (s1StepSupChunk_len P v₀ n₀ rem) hsup_lt
  set rTT := stepTruthTableGadget T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max
    nAll rGE.1 rGE.2 jW dSC dDC supC
  have hTT_wf := stepTruthTableGadget_wf_out T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max
    nAll rGE.1 rGE.2 jW dSC dDC supC
    (ratGridStepGadget_wf_out T L P.b_KE nAll st.gs st.vWires hst.wf hst.h0 hst.hv).1
    h01 (fun e => (hge1 e).2.1) hj_lt hdS_lt hdD_lt hsup_lt
  have hTT_lens := stepTruthTableGadget_out_lens T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S
    P.d_max nAll rGE.1 rGE.2 jW dSC dDC supC
  have hn2 : nextW nAll rGE.1 ≤ nextW nAll rTT.1 := Nat.add_le_add_left hx2.2.1 nAll
  have hn12 : nextW nAll st.gs ≤ nextW nAll rTT.1 := le_trans hn1 hn2
  have h02 : 0 < nextW nAll rTT.1 := lt_of_lt_of_le h01 hn2
  have hPadS := padBitsWires_wf_out nAll rTT.1 hTT_wf.1 h02 rTT.2.2.1 L hTT_wf.2.2.2.1
  have hPadS_len : (padBitsWires nAll rTT.1 rTT.2.2.1 L).2.length = L :=
    padBitsWires_out_len nAll rTT.1 rTT.2.2.1 L (by rw [hTT_lens.1]; exact hbsL)
  set rPadS := padBitsWires nAll rTT.1 rTT.2.2.1 L
  have hl3 : rPadS.1.length ≤ rTT.1.length + L := by
    have hcl := (constNatWires_len_eq nAll rTT.1 (L - rTT.2.2.1.length) 0).1
    dsimp only [rPadS, padBitsWires]
    omega
  have hn3 : nextW nAll rTT.1 ≤ nextW nAll rPadS.1 := Nat.add_le_add_left hPadS.2.1 nAll
  have hn13 : nextW nAll st.gs ≤ nextW nAll rPadS.1 := le_trans hn12 hn3
  have h03 : 0 < nextW nAll rPadS.1 := lt_of_lt_of_le h02 hn3
  have hSel := buildSelSlotsStep_wf_out nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires rPadS.1
    hPadS.1 h03 (lt_of_lt_of_le hw_v2 hn3) hPadS.2.2
    (fun w hw => lt_of_lt_of_le (hw_c2 w hw) hn3)
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn13) hPadS_len hst.hsel_len
    P.s_max (by rw [hlen_c2])
  set rSel := buildSelSlotsStep nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires P.s_max rPadS.1
  have hn4 : nextW nAll rPadS.1 ≤ nextW nAll rSel.1 := Nat.add_le_add_left hSel.2.2.1 nAll
  have hn14 : nextW nAll st.gs ≤ nextW nAll rSel.1 := le_trans hn13 hn4
  have h04 : 0 < nextW nAll rSel.1 := lt_of_lt_of_le h03 hn4
  have hPadSW := padEdgesWires_wf_out nAll L es rTT.2.2.2.2.1 rSel.1 hSel.1 h04
    (fun e w hw => lt_of_lt_of_le ((hS2 e).2 w hw) (le_trans hn3 hn4))
    (fun e => by rw [(hS2 e).1]; exact hbSL)
  set rPadSW := padEdgesWires nAll L rTT.2.2.2.2.1 es rSel.1
  have hPadSW_len : ∀ e, (rPadSW.2 e).length = L := fun e => hPadSW.2.2.2.2.1 e (hes_mem e)
  have hn5 : nextW nAll rSel.1 ≤ nextW nAll rPadSW.1 := Nat.add_le_add_left hPadSW.2.2.1 nAll
  have hn15 : nextW nAll st.gs ≤ nextW nAll rPadSW.1 := le_trans hn14 hn5
  have h05 : 0 < nextW nAll rPadSW.1 := lt_of_lt_of_le h04 hn5
  have hVA_wf := mkAnd_wf hPadSW.1 (lt_of_lt_of_le hst.hvalid hn15)
    (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 hn5)))
  set rValidAnd := mkAnd nAll rPadSW.1 st.allValidWire rTT.2.1
  have hl6 : rValidAnd.1.length = rPadSW.1.length + 1 := by simp [rValidAnd, mkAnd, emitGate]
  have hVA_w : rValidAnd.2 < nextW nAll rValidAnd.1 := by simp [rValidAnd, mkAnd, emitGate, nextW]
  have hn6 : nextW nAll rPadSW.1 ≤ nextW nAll rValidAnd.1 := by
    simp [rValidAnd, mkAnd, emitGate, nextW]
  have hn16 : nextW nAll st.gs ≤ nextW nAll rValidAnd.1 := le_trans hn15 hn6
  have h06 : 0 < nextW nAll rValidAnd.1 := lt_of_lt_of_le h05 hn6
  have hPay := buildPaySlotsAllEps_wf_out nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
    (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
    hVA_wf h06 (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 (le_trans hn5 hn6))))
    hVA_w (fun e w hw => lt_of_lt_of_le (hPadSW.2.2.2.1 e w hw) hn6)
    (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn16)
    (fun ep hep => s1StepPayGuess_lt P v₀ hep hrem hnAll)
    hPadSW_len hst.hpay_len
    (fun ep _ => by rw [s1StepPayGuess_len]) (fun _ _ h => False.elim (List.not_mem_nil h))
  set rPay := buildPaySlotsAllEps nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
    (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
  have hn7 : nextW nAll rValidAnd.1 ≤ nextW nAll rPay.1 := Nat.add_le_add_left hPay.2.2.1 nAll
  have hn17 : nextW nAll st.gs ≤ nextW nAll rPay.1 := le_trans hn16 hn7
  have h07 : 0 < nextW nAll rPay.1 := lt_of_lt_of_le h06 hn7
  have hSelOff := addBitsWires_wf_out nAll rPay.1 hPay.1 h07 st.selOffWires rPadS.2
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn17)
    (fun w hw => lt_of_lt_of_le (hPadS.2.2 w hw)
      (le_trans hn4 (le_trans hn5 (le_trans hn6 hn7))))
  have hSelOff_len := addBitsWires_len_eq nAll rPay.1 st.selOffWires rPadS.2
    (by rw [hst.hsel_len, hPadS_len])
  set rSelOff := addBitsWires nAll rPay.1 st.selOffWires rPadS.2
  have hn8 : nextW nAll rPay.1 ≤ nextW nAll rSelOff.1 := Nat.add_le_add_left hSelOff.2.1 nAll
  have hn18 : nextW nAll st.gs ≤ nextW nAll rSelOff.1 := le_trans hn17 hn8
  have h08 : 0 < nextW nAll rSelOff.1 := lt_of_lt_of_le h07 hn8
  have hPayOff := mapEdgesAdd_wf_out nAll L es st.payOffWires rPadSW.2 rSelOff.1
    hSelOff.1 h08 (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn18)
    (fun e w hw => lt_of_lt_of_le (hPadSW.2.2.2.1 e w hw) (le_trans hn6 (le_trans hn7 hn8)))
    hst.hpay_len (fun e => (hPadSW_len e).le)
  set rPayOff := mapEdgesAdd nAll L st.payOffWires rPadSW.2 es rSelOff.1
  have hn9 : nextW nAll rSelOff.1 ≤ nextW nAll rPayOff.1 :=
    Nat.add_le_add_left hPayOff.2.2.1 nAll
  have hn19 : nextW nAll st.gs ≤ nextW nAll rPayOff.1 := le_trans hn18 hn9
  have h09 : 0 < nextW nAll rPayOff.1 := lt_of_lt_of_le h08 hn9
  have hV1 := mapEdgesAdd_wf_out nAll L es st.vWires (fun _ => rPadS.2) rPayOff.1
    hPayOff.1 h09 (fun e w hw => lt_of_lt_of_le (hst.hv e w hw) hn19)
    (fun _ w hw => lt_of_lt_of_le (hPadS.2.2 w hw)
      (le_trans hn4 (le_trans hn5 (le_trans hn6 (le_trans hn7 (le_trans hn8 hn9))))))
    hst.hv_len (fun _ => hPadS_len.le)
  set rV1 := mapEdgesAdd nAll L st.vWires (fun _ => rPadS.2) es rPayOff.1
  have hn10 : nextW nAll rPayOff.1 ≤ nextW nAll rV1.1 := Nat.add_le_add_left hV1.2.2.1 nAll
  have h010 : 0 < nextW nAll rV1.1 := lt_of_lt_of_le h09 hn10
  have hV2 := mapEdgesAdd_wf_out nAll L es rV1.2 rPadSW.2 rV1.1
    hV1.1 h010 hV1.2.2.2.1
    (fun e w hw => lt_of_lt_of_le (hPadSW.2.2.2.1 e w hw)
      (le_trans hn6 (le_trans hn7 (le_trans hn8 (le_trans hn9 hn10)))))
    hV1.2.2.2.2.1 (fun e => (hPadSW_len e).le)
  set rV2 := mapEdgesAdd nAll L rV1.2 rPadSW.2 es rV1.1
  set rFProd := mkAnd nAll rV2.1 st.allFProdWire rTT.2.2.2.2.2
  have hl12 : rFProd.1.length = rV2.1.length + 1 := by simp [rFProd, mkAnd, emitGate]
  dsimp only [s1StepGateCap]
  simp only [List.length_map, List.length_finRange] at hl1
  rw [Nat.add_assoc st.gs.length, Nat.add_assoc st.gs.length,
    Nat.add_assoc st.gs.length, Nat.add_assoc st.gs.length] at hl1
  dsimp only [jW, dSC, dDC, supC] at hl2
  rw [s1StepJWires_len P v₀ n₀ rem, s1StepDemSrcChunk_len _ _ _ _ _ _ _,
    s1StepDemDstChunk_len _ _ _ _ _ _ _, s1StepSupChunk_len P v₀ n₀ rem] at hl2
  rw [Nat.add_assoc rGE.1.length] at hl2
  have hl5 := hPadSW.2.1
  have hl9 := hPayOff.2.1
  have hl10 := hV1.2.1
  have hl11 := hV2.2.1
  rw [hes_len] at hl5 hl9 hl10 hl11
  have hl8 := hSelOff_len.1
  rw [hst.hsel_len] at hl8
  exact s1_step_len_sum st.gs.length rGE.1.length rTT.1.length rPadS.1.length rSel.1.length
    rPadSW.1.length rValidAnd.1.length rPay.1.length rSelOff.1.length rPayOff.1.length
    rV1.1.length rV2.1.length rFProd.1.length _ _ L _ _ _ _ 0
    hl1 hl2 (by simpa using hl3) hSel.2.1 hl5 hl6 hPay.2.1 hl8 hl9 hl10 hl11 hl12

private lemma buildS1Step_allValid_false {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth rem : ℕ) (st : S1LoopState N)
    {init : List Bool} {env : ℕ → Bool}
    (hst : S1StateWF N nAll L st) (hm : EnvMatches nAll st.gs init env)
    (hrem : rem < depth) (hn0 : n₀ ≤ nAll)
    (hnAll : n₀ + depth * s1StepHid P v₀ ≤ nAll)
    (hdem_tot : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀)
    (hfalse_w : falseW < nextW nAll st.gs) (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L)
    (hinv : env st.allValidWire = false) :
    let st' := buildS1Step T P gI v₀ a L n₀ nAll falseW rem st
    ∃ env', WireExt nAll st.gs init env st'.gs env' ∧
      S1StateWF N nAll L st' ∧
      st'.gs.length ≤ st.gs.length + s1StepGateCap T P v₀ L ∧
      st'.selSlots.length = st.selSlots.length + P.s_max ∧
      (∀ ep ∈ incSupEnds N v₀, (st'.paySlots ep).length = (st.paySlots ep).length + P.S_max) ∧
      env' st'.allValidWire = false := by
  have hwf_out := buildS1Step_wf_out T P gI v₀ a L n₀ nAll falseW depth rem st hst hrem
    hn0 hnAll hdem_tot hfalse_w hbsL hbSL
  have hlen_le := buildS1Step_len_le T P gI v₀ a L n₀ nAll falseW depth rem st hst hrem
    hn0 hnAll hdem_tot hfalse_w hbsL hbSL
  have hst'_sel_len :
      (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st).selSlots.length =
        st.selSlots.length + P.s_max := by
    simp [buildS1Step, buildSelSlotsStep_out_len]
  have hst'_pay_len : ∀ ep ∈ incSupEnds N v₀,
      ((buildS1Step T P gI v₀ a L n₀ nAll falseW rem st).paySlots ep).length =
        (st.paySlots ep).length + P.S_max := by
    intro ep hep
    dsimp only [buildS1Step]
    rw [List.length_append]
    congr 1
    exact buildPaySlotsAllEps_out_len nAll L P.S_max _ _ _ _ (incSupEnds N v₀)
      (incSupEnds_nodup N v₀) _ _ _ ep hep
  dsimp only [buildS1Step]
  set es := List.finRange (Fintype.card N.E) |>.map (Fintype.equivFin N.E).symm
  have hes_mem : ∀ e : N.E, e ∈ es := fun e => by
    simp only [es, List.mem_map, List.mem_finRange, true_and]
    exact ⟨Fintype.equivFin N.E e, Equiv.symm_apply_apply _ _⟩
  let v : N.E → ℕ := fun e => bitsToNat ((st.vWires e).map env)
  obtain ⟨e1, hx1, _, hge1⟩ := ratGridStepGadget_spec T L P.b_KE P.hbKE hm hst.h0
    st.vWires v hst.hv_len hst.hv (fun _ => rfl)
  set rGE := ratGridStepGadget T L P.b_KE nAll st.gs st.vWires
  have hn1 : nextW nAll st.gs ≤ nextW nAll rGE.1 := Nat.add_le_add_left hx1.2.1 nAll
  have h01 : 0 < nextW nAll rGE.1 := lt_of_lt_of_le hst.h0 hn1
  have hgE_val : ∀ e, (rGE.2 e).map e1 =
      List.ofFn fun k : Fin P.b_KE =>
        decide (((ratTemplatePickGE T v e : ℕ) / 2 ^ k.val) % 2 = 1) := fun e =>
    map_eq_ofFn_bitsToNat (rGE.2 e) e1 P.b_KE _ (hge1 e).1
      (lt_of_lt_of_le (ratTemplatePickGE T v e).isLt P.hbKE) (hge1 e).2.2
  set jW := s1StepJWires P v₀ n₀ rem
  set dSC := s1StepDemSrcChunk N v₀ a (T.d_vec gI) P.d_max falseW rem
  set dDC := s1StepDemDstChunk N v₀ a (T.d_vec gI) P.d_max falseW rem
  set supC := s1StepSupChunk P v₀ n₀ rem
  have hj_lt : ∀ w ∈ jW, w < nextW nAll rGE.1 := s1StepJWires_lt P v₀ hrem hnAll
  have hsup_lt : ∀ w ∈ supC, w < nextW nAll rGE.1 := s1StepSupChunk_lt P v₀ hrem hnAll
  have hdS_lt : ∀ w ∈ dSC, w < nextW nAll rGE.1 :=
    s1StepDemSrcChunk_lt N v₀ a (T.d_vec gI) P.d_max n₀ nAll falseW rem rGE.1 hn0
      (lt_of_lt_of_le hfalse_w hn1) hdem_tot
  have hdD_lt : ∀ w ∈ dDC, w < nextW nAll rGE.1 :=
    s1StepDemDstChunk_lt N v₀ a (T.d_vec gI) P.d_max n₀ nAll falseW rem rGE.1 hn0
      (lt_of_lt_of_le hfalse_w hn1) hdem_tot
  obtain ⟨e2, hx2, _, hw_v2, hlen_s2, hw_s2, hlen_c2, hw_c2, hS2, _⟩ :=
    stepTruthTableGadget_spec T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max P.hbKE
      (fun gE => P.hs_max gE gI) (fun gE => P.hS_max gE gI) P.hbs P.hbS (P.hd_max gI)
      hx1.1 h01 rGE.2 (ratTemplatePickGE T v) (fun e => (hge1 e).1) (fun e => (hge1 e).2.1)
      hgE_val jW dSC dDC supC hj_lt
      (s1StepDemSrcChunk_len _ _ _ _ _ _ _) hdS_lt
      (s1StepDemDstChunk_len _ _ _ _ _ _ _) hdD_lt
      (s1StepSupChunk_len P v₀ n₀ rem) hsup_lt
  set rTT := stepTruthTableGadget T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max
    nAll rGE.1 rGE.2 jW dSC dDC supC
  have hTT_wf := stepTruthTableGadget_wf_out T gI v₀ P.b_KE P.s_max P.S_max P.b_s P.b_S P.d_max
    nAll rGE.1 rGE.2 jW dSC dDC supC
    (ratGridStepGadget_wf_out T L P.b_KE nAll st.gs st.vWires hst.wf hst.h0 hst.hv).1
    h01 (fun e => (hge1 e).2.1) hj_lt hdS_lt hdD_lt hsup_lt
  have hx12 := wireExt_trans hx1 hx2
  have hn2 : nextW nAll rGE.1 ≤ nextW nAll rTT.1 := Nat.add_le_add_left hx2.2.1 nAll
  have hn12 : nextW nAll st.gs ≤ nextW nAll rTT.1 := le_trans hn1 hn2
  have h02 : 0 < nextW nAll rTT.1 := lt_of_lt_of_le h01 hn2
  obtain ⟨e3, hx3, _, hlen3, hw3, _⟩ :=
    padBitsWires_spec hx2.1 h02 rTT.2.2.1 L hw_s2 (by rw [hlen_s2]; exact hbsL)
  set rPadS := padBitsWires nAll rTT.1 rTT.2.2.1 L
  have hPadS_wf := padBitsWires_wf_out nAll rTT.1 hTT_wf.1 h02 rTT.2.2.1 L hw_s2
  have hx13 := wireExt_trans hx12 hx3
  have hn3 : nextW nAll rTT.1 ≤ nextW nAll rPadS.1 := Nat.add_le_add_left hx3.2.1 nAll
  have hn13 : nextW nAll st.gs ≤ nextW nAll rPadS.1 := le_trans hn12 hn3
  have h03 : 0 < nextW nAll rPadS.1 := lt_of_lt_of_le h02 hn3
  have hSel_wf := buildSelSlotsStep_wf_out nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires
    rPadS.1 hPadS_wf.1 h03 (lt_of_lt_of_le hw_v2 hn3) hw3
    (fun w hw => lt_of_lt_of_le (hw_c2 w hw) hn3)
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn13) hlen3 hst.hsel_len P.s_max (by rw [hlen_c2])
  set rSel := buildSelSlotsStep nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires P.s_max rPadS.1
  obtain ⟨e4, hx4⟩ := wireExt_of_prefix hx3.1 hSel_wf.1
    (buildSelSlotsStep_prefix nAll L rTT.2.1 rPadS.2 rTT.2.2.2.1 st.selOffWires P.s_max rPadS.1)
  have hx14 := wireExt_trans hx13 hx4
  have hn4 : nextW nAll rPadS.1 ≤ nextW nAll rSel.1 := Nat.add_le_add_left hx4.2.1 nAll
  have hn14 : nextW nAll st.gs ≤ nextW nAll rSel.1 := le_trans hn13 hn4
  have h04 : 0 < nextW nAll rSel.1 := lt_of_lt_of_le h03 hn4
  obtain ⟨e5, hx5, _, hw5, hspec5, _⟩ :=
    padEdgesWires_spec nAll L es rTT.2.2.2.2.1 hSel_wf.1 hx4.1 h04
      (fun e w hw => lt_of_lt_of_le ((hS2 e).2 w hw) (le_trans hn3 hn4))
      (fun e => by rw [(hS2 e).1]; exact hbSL)
  set rPadSW := padEdgesWires nAll L rTT.2.2.2.2.1 es rSel.1
  have hPadSW_wf := padEdgesWires_wf_out nAll L es rTT.2.2.2.2.1 rSel.1 hSel_wf.1 h04
    (fun e w hw => lt_of_lt_of_le ((hS2 e).2 w hw) (le_trans hn3 hn4))
    (fun e => by rw [(hS2 e).1]; exact hbSL)
  have hPadSW_len : ∀ e, (rPadSW.2 e).length = L := fun e => (hspec5 e (hes_mem e)).1
  have hx15 := wireExt_trans hx14 hx5
  have hn5 : nextW nAll rSel.1 ≤ nextW nAll rPadSW.1 := Nat.add_le_add_left hx5.2.1 nAll
  have hn15 : nextW nAll st.gs ≤ nextW nAll rPadSW.1 := le_trans hn14 hn5
  have h05 : 0 < nextW nAll rPadSW.1 := lt_of_lt_of_le h04 hn5
  obtain ⟨e6, hx6, _, hw6, he6⟩ :=
    mkAnd_spec hx5.1 (lt_of_lt_of_le hst.hvalid hn15)
      (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 hn5)))
  set rValidAnd := mkAnd nAll rPadSW.1 st.allValidWire rTT.2.1
  have hVA_wf := mkAnd_wf hPadSW_wf.1 (lt_of_lt_of_le hst.hvalid hn15)
    (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 hn5)))
  have hx16 := wireExt_trans hx15 hx6
  have hn6 : nextW nAll rPadSW.1 ≤ nextW nAll rValidAnd.1 := Nat.add_le_add_left hx6.2.1 nAll
  have hn16 : nextW nAll st.gs ≤ nextW nAll rValidAnd.1 := le_trans hn15 hn6
  have h06 : 0 < nextW nAll rValidAnd.1 := lt_of_lt_of_le h05 hn6
  have he6_false : e6 rValidAnd.2 = false := by
    rw [he6, hx15.2.2 _ hst.hvalid, hinv]; rfl
  obtain ⟨e7, hx7, hok7⟩ :=
    buildPaySlotsAllEps_ok_false nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
      (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
      hVA_wf hx6.1 h06
      (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 (le_trans hn5 hn6)))) hw6
      (fun e w hw => lt_of_lt_of_le (hw5 e w hw) hn6)
      (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn16)
      (fun ep hep => s1StepPayGuess_lt P v₀ hep hrem hnAll)
      hPadSW_len hst.hpay_len (fun ep _ => by rw [s1StepPayGuess_len])
      (fun _ _ h => False.elim (List.not_mem_nil h)) he6_false
  set rPay := buildPaySlotsAllEps nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
    (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
  have hPay_wf := buildPaySlotsAllEps_wf_out nAll L P.S_max rTT.2.1 rPadSW.2 st.payOffWires
    (s1StepPayGuess P v₀ n₀ rem) (incSupEnds N v₀) rValidAnd.1 rValidAnd.2 (fun _ => [])
    hVA_wf h06 (lt_of_lt_of_le hw_v2 (le_trans hn3 (le_trans hn4 (le_trans hn5 hn6)))) hw6
    (fun e w hw => lt_of_lt_of_le (hw5 e w hw) hn6)
    (fun e w hw => lt_of_lt_of_le (hst.hpay e w hw) hn16)
    (fun ep hep => s1StepPayGuess_lt P v₀ hep hrem hnAll)
    hPadSW_len hst.hpay_len (fun ep _ => by rw [s1StepPayGuess_len])
    (fun _ _ h => False.elim (List.not_mem_nil h))
  have hpay_fprod : rPay.1 <+: (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st).gs := by
    dsimp only [buildS1Step]
    exact (addBitsWires_prefix nAll rPay.1 st.selOffWires rPadS.2).trans
      ((mapEdgesAdd_prefix nAll L es st.payOffWires rPadSW.2 _).trans
        ((mapEdgesAdd_prefix nAll L es st.vWires (fun _ => rPadS.2) _).trans
          ((mapEdgesAdd_prefix nAll L es _ rPadSW.2 _).trans ⟨_, rfl⟩)))
  obtain ⟨e12, hx12⟩ := wireExt_of_prefix hx7.1 hwf_out.1.wf hpay_fprod
  refine ⟨e12, wireExt_trans (wireExt_trans hx16 hx7) hx12, hwf_out.1, hlen_le,
    hst'_sel_len, hst'_pay_len, ?_⟩
  · rw [hx12.2.2 _ hPay_wf.2.2.2.1, hok7]

private lemma buildS1Loop_allValid_false {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth : ℕ) :
    ∀ (rem : ℕ) (st : S1LoopState N) {init : List Bool} {env : ℕ → Bool},
      S1StateWF N nAll L st → EnvMatches nAll st.gs init env →
      (hrem : rem ≤ depth) → n₀ ≤ nAll → n₀ + depth * s1StepHid P v₀ ≤ nAll →
      segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ →
      falseW < nextW nAll st.gs → P.b_s ≤ L → P.b_S ≤ L →
      env st.allValidWire = false →
      let st' := buildS1Loop T P gI v₀ a L n₀ nAll falseW rem st
      ∃ env', WireExt nAll st.gs init env st'.gs env' ∧
        S1StateWF N nAll L st' ∧
        st'.gs.length ≤ st.gs.length + rem * s1StepGateCap T P v₀ L ∧
        st'.selSlots.length = st.selSlots.length + rem * P.s_max ∧
        (∀ ep ∈ incSupEnds N v₀,
          (st'.paySlots ep).length = (st.paySlots ep).length + rem * P.S_max) ∧
        env' st'.allValidWire = false
  | 0, st, _, env, hst, hm, _, _, _, _, _, _, _, hinv =>
    ⟨env, wireExt_refl hm, hst, by simp [buildS1Loop], by simp [buildS1Loop],
      fun _ _ => by simp [buildS1Loop], hinv⟩
  | rem + 1, st, init, env, hst, hm, hrem, hn0, hnAll, hdem, hfalse_w, hbsL, hbSL, hinv => by
    dsimp only [buildS1Loop]
    obtain ⟨e1, hx1, hwf1, hlen1, hsel1, hpay1, hinv1⟩ :=
      buildS1Step_allValid_false T P gI v₀ a L n₀ nAll falseW depth rem st hst hm
        hrem hn0 hnAll hdem hfalse_w hbsL hbSL hinv
    set st1 := buildS1Step T P gI v₀ a L n₀ nAll falseW rem st
    have hn1 : nextW nAll st.gs ≤ nextW nAll st1.gs :=
      Nat.add_le_add_left hx1.2.1 nAll
    obtain ⟨e2, hx2, hwf2, hlen2, hsel2, hpay2, hinv2⟩ :=
      buildS1Loop_allValid_false T P gI v₀ a L n₀ nAll falseW depth rem st1 hwf1 hx1.1
        (Nat.le_of_lt hrem) hn0 hnAll hdem (lt_of_lt_of_le hfalse_w hn1) hbsL hbSL hinv1
    refine ⟨e2, wireExt_trans hx1 hx2, hwf2, ?_, ?_, ?_, hinv2⟩
    · have hmul : (rem + 1) * s1StepGateCap T P v₀ L =
          s1StepGateCap T P v₀ L + rem * s1StepGateCap T P v₀ L := by ring
      omega
    · have hmul : (rem + 1) * P.s_max = P.s_max + rem * P.s_max := by ring
      rw [hsel2, hsel1]; omega
    · intro ep hep
      have hmul : (rem + 1) * P.S_max = P.S_max + rem * P.S_max := by ring
      rw [hpay2 ep hep, hpay1 ep hep]; omega

private lemma buildS1Loop_sound {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth : ℕ) :
    ∀ (rem : ℕ) (st : S1LoopState N) {init : List Bool} {env : ℕ → Bool}
      (v : N.E → ℕ) (selOff : ℕ) (payOff : N.E → ℕ)
      (prefSel : List Bool) (prefPay : (N.E × Bool) → List Bool),
      S1StateWF N nAll L st → EnvMatches nAll st.gs init env →
      (hrem : rem ≤ depth) → n₀ ≤ nAll → n₀ + depth * s1StepHid P v₀ ≤ nAll →
      segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ →
      falseW < nextW nAll st.gs → env falseW = false → P.b_s ≤ L → P.b_S ≤ L →
      (∀ e, bitsToNat ((st.vWires e).map env) = v e) →
      bitsToNat (st.selOffWires.map env) = selOff →
      (∀ e, bitsToNat ((st.payOffWires e).map env) = payOff e) →
      prefSel.length = selOff →
      (∀ ep, (prefPay ep).length = payOff ep.1) →
      (env st.allValidWire = true → SlotStreamEncodes env st.selSlots 0 prefSel) →
      (env st.allValidWire = true →
        ∀ ep ∈ incSupEnds N v₀, SlotStreamEncodes env (st.paySlots ep) 0 (prefPay ep)) →
      selOff + rem * P.s_max < 2 ^ L →
      (∀ e, payOff e + rem * P.S_max < 2 ^ L) →
      (∀ e, v e + rem * (P.s_max + P.S_max) < 2 ^ L) →
      ∀ (de : DemAssign N a)
        (_hde_src : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
          env (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1))
        (_hde_dst : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
          env (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1)),
      let st' := buildS1Loop T P gI v₀ a L n₀ nAll falseW rem st
      ∃ env', WireExt nAll st.gs init env st'.gs env' ∧
        S1StateWF N nAll L st' ∧
        st'.gs.length ≤ st.gs.length + rem * s1StepGateCap T P v₀ L ∧
        st'.selSlots.length = st.selSlots.length + rem * P.s_max ∧
        (∀ ep ∈ incSupEnds N v₀,
          (st'.paySlots ep).length = (st.paySlots ep).length + rem * P.S_max) ∧
        (env' st'.allValidWire = true →
          env st.allValidWire = true ∧
          ∃ (L_sub : TreeLeaf (ratTemplateTree T gI rem v))
            (payMid : (N.E × Bool) → List Bool),
            bitsToNat (st'.selOffWires.map env') = selOff + L_sub.selCode.length ∧
            (∀ e, bitsToNat ((st'.payOffWires e).map env') = payOff e + L_sub.payWidths e) ∧
            SlotStreamEncodes env' st'.selSlots 0 (prefSel ++ L_sub.selCode) ∧
            (∀ ep ∈ incSupEnds N v₀, (payMid ep).length = L_sub.payWidths ep.1 ∧
              SlotStreamEncodes env' (st'.paySlots ep) 0 (prefPay ep ++ payMid ep)) ∧
            env' st'.allFProdWire =
              (env st.allFProdWire &&
                decide (TreeLeaf.evalPay L_sub v₀
                  (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) rem hrem)
                  (supAssignOfMid N L_sub.payWidths payMid) = 1)))
  | 0, st, init, env, v, selOff, payOff, prefSel, prefPay,
      hst, hm, _, _, _, _, _, _, _, _, _, hsel_v, hpay_v, _, _,
      hsel_s, hpay_s, _, _, _, de, _, _ => by
    refine ⟨env, wireExt_refl hm, hst, by simp [buildS1Loop], by simp [buildS1Loop],
      fun _ _ => by simp [buildS1Loop], fun hv => ⟨hv, TreeLeaf.leaf, fun _ => [], ?_⟩⟩
    refine ⟨hsel_v, hpay_v, by simpa [TreeLeaf.selCode, buildS1Loop] using hsel_s hv,
      fun ep hep => ⟨rfl, by simpa [buildS1Loop] using hpay_s hv ep hep⟩, ?_⟩
    simp [TreeLeaf.evalPay, buildS1Loop]
  | rem + 1, st, init, env, v, selOff, payOff, prefSel, prefPay,
      hst, hm, hrem, hn0, hnAll, hdem, hfalse_w, hfalse_v, hbsL, hbSL,
      hv_val, hsel_val, hpay_val, hsel_p, hpay_p, hsel_s, hpay_s,
      hsel_bd, hpay_bd, hv_bd, de, hde_src, hde_dst => by
    dsimp only [buildS1Loop]
    have hmul_s : (rem + 1) * P.s_max = rem * P.s_max + P.s_max := Nat.succ_mul _ _
    have hmul_S : (rem + 1) * P.S_max = rem * P.S_max + P.S_max := Nat.succ_mul _ _
    have hmul_tot : (rem + 1) * (P.s_max + P.S_max) =
        rem * (P.s_max + P.S_max) + (P.s_max + P.S_max) := Nat.succ_mul _ _
    obtain ⟨e1, hx1, hwf1, hlen1, hval1_iff, hstep1⟩ :=
      buildS1Step_spec T P gI v₀ a L n₀ nAll falseW depth rem st hst hm hrem hn0 hnAll hdem
        hfalse_w hfalse_v hbsL hbSL v selOff payOff hv_val hsel_val hpay_val
        (by omega) (fun e => by have := hpay_bd e; omega) (fun e => by have := hv_bd e; omega)
        de hde_src hde_dst
    set st1 := buildS1Step T P gI v₀ a L n₀ nAll falseW rem st
    have hn1 : nextW nAll st.gs ≤ nextW nAll st1.gs := Nat.add_le_add_left hx1.2.1 nAll
    have hst1_sel_len : st1.selSlots.length = st.selSlots.length + P.s_max := by
      simp [st1, buildS1Step, buildSelSlotsStep_out_len]
    have hst1_pay_len : ∀ ep ∈ incSupEnds N v₀,
        (st1.paySlots ep).length = (st.paySlots ep).length + P.S_max := by
      intro ep hep
      dsimp only [st1, buildS1Step]
      rw [List.length_append]
      congr 1
      exact buildPaySlotsAllEps_out_len nAll L P.S_max _ _ _ _ (incSupEnds N v₀)
        (incSupEnds_nodup N v₀) _ _ _ ep hep
    by_cases hv1 : e1 st1.allValidWire = true
    · obtain ⟨hv0, hj, _⟩ := hval1_iff.mp hv1
      obtain ⟨hv_step, hsel_step, hpay_step, hslot_sel1, hslot_pay1, hfprod1⟩ := hstep1 hj
      set gE := ratTemplatePickGE T v
      set j := (Fintype.equivFin _).symm ⟨bitsToNat ((s1StepJWires P v₀ n₀ rem).map env), hj⟩
      set s_step := T.s (gE, gI) j
      set code_step := T.code (gE, gI) j
      set S_step := (T.impl (gE, gI)).S j
      set v1 := fun e => v e + (S_step e + s_step)
      set selOff1 := selOff + s_step
      set payOff1 := fun e => payOff e + S_step e
      set prefSel1 := prefSel ++ code_step
      set payChunk1 : (N.E × Bool) → List Bool := fun ep =>
        List.ofFn fun k : Fin (S_step ep.1) =>
          env ((s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0)
      set prefPay1 : (N.E × Bool) → List Bool := fun ep => prefPay ep ++ payChunk1 ep
      have hs_le : s_step ≤ P.s_max := P.hs_max gE gI j
      have hS_le : ∀ e, S_step e ≤ P.S_max := P.hS_max gE gI j
      have hsel1_s : SlotStreamEncodes e1 st1.selSlots 0 prefSel1 := by
        have hpref := slotStreamEncodes_mono_ext hx1 hst.hselSlots (hsel_s hv0)
        have htake : st.selSlots = st1.selSlots.take st.selSlots.length := by
          simp [st1, buildS1Step]
        have hpref' : SlotStreamEncodes e1 (st1.selSlots.take st.selSlots.length) 0 prefSel := by
          rwa [← htake]
        have hslot_sel1' : SlotStreamEncodes e1 (List.drop st.selSlots.length st1.selSlots)
            (0 + prefSel.length) code_step := by rwa [Nat.zero_add, hsel_p]
        have hcat := slotStreamEncodes_append hpref' hslot_sel1'
        simpa [List.take_append_drop] using hcat
      have hpay1_s : ∀ ep ∈ incSupEnds N v₀,
          SlotStreamEncodes e1 (st1.paySlots ep) 0 (prefPay1 ep) := by
        intro ep hep
        have hpref := slotStreamEncodes_mono_ext hx1 (hst.hpaySlots ep) (hpay_s hv0 ep hep)
        have htake : st.paySlots ep = (st1.paySlots ep).take (st.paySlots ep).length := by
          simp [st1, buildS1Step]
        have hpref' : SlotStreamEncodes e1 ((st1.paySlots ep).take (st.paySlots ep).length) 0
            (prefPay ep) := by rwa [← htake]
        have hslot_pay1' : SlotStreamEncodes e1
            (List.drop (st.paySlots ep).length (st1.paySlots ep))
            (0 + (prefPay ep).length) (payChunk1 ep) := by
          dsimp only [payChunk1, S_step]
          rw [Nat.zero_add, hpay_p ep]
          exact hslot_pay1 ep hep
        have hcat := slotStreamEncodes_append hpref' hslot_pay1'
        simpa [List.take_append_drop] using hcat
      have hde_src1 : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
          e1 (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1) := by
        intro i hi k hk
        have hseg := segOff_add_lt a (incDemSrc N v₀) i k (incDemSrc_nodup N v₀)
          ((mem_incDemSrc N v₀ i).mpr hi) hk
        have hlt : demSrcOff N v₀ a i + k < nextW nAll st.gs := by
          dsimp only [demSrcOff, nextW]
          omega
        rw [hx1.2.2 _ hlt]
        exact hde_src i hi k hk
      have hde_dst1 : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
          e1 (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1) := by
        intro i hi k hk
        have hseg := segOff_add_lt a (incDemDst N v₀) i k (incDemDst_nodup N v₀)
          ((mem_incDemDst N v₀ i).mpr hi) hk
        have hlt : demDstOff N v₀ a i + k < nextW nAll st.gs := by
          dsimp only [demDstOff, nextW]
          omega
        rw [hx1.2.2 _ hlt]
        exact hde_dst i hi k hk
      have hsel_bd1 : selOff1 + rem * P.s_max < 2 ^ L := by
        dsimp only [selOff1]; omega
      have hpay_bd1 : ∀ e, payOff1 e + rem * P.S_max < 2 ^ L := by
        intro e; dsimp only [payOff1]; have := hpay_bd e; have := hS_le e; omega
      have hv_bd1 : ∀ e, v1 e + rem * (P.s_max + P.S_max) < 2 ^ L := by
        intro e; dsimp only [v1]; have := hv_bd e; have := hs_le; have := hS_le e; omega
      obtain ⟨e2, hx2, hwf2, hlen2, hsel2, hpay2, hloop2⟩ :=
        buildS1Loop_sound T P gI v₀ a L n₀ nAll falseW depth rem st1
          v1 selOff1 payOff1 prefSel1 prefPay1 hwf1 hx1.1 (Nat.le_of_lt hrem) hn0 hnAll hdem
          (lt_of_lt_of_le hfalse_w hn1) (by rw [hx1.2.2 _ hfalse_w, hfalse_v]) hbsL hbSL
          hv_step hsel_step hpay_step
          (by simp [prefSel1, hsel_p, selOff1, code_step, s_step, T.hlen])
          (fun ep => by simp [prefPay1, hpay_p, payOff1, payChunk1])
          (fun _ => hsel1_s) (fun _ => hpay1_s)
          hsel_bd1 hpay_bd1 hv_bd1
          de hde_src1 hde_dst1
      refine ⟨e2, wireExt_trans hx1 hx2, hwf2, ?_, ?_, ?_, ?_⟩
      · have hmul : (rem + 1) * s1StepGateCap T P v₀ L =
            s1StepGateCap T P v₀ L + rem * s1StepGateCap T P v₀ L := by ring
        omega
      · rw [hsel2, hst1_sel_len, hmul_s]; omega
      · intro ep hep; rw [hpay2 ep hep, hst1_pay_len ep hep, hmul_S]; omega
      · intro hv2
        obtain ⟨_, L_sub, payMid_sub, hsel_off2, hpay_off2, hsel_stream2, hpay_stream2,
          hfprod2⟩ := hloop2 hv2
        let Ltot : TreeLeaf (ratTemplateTree T gI (rem + 1) v) := TreeLeaf.step j L_sub
        refine ⟨hv0, Ltot, fun ep => payChunk1 ep ++ payMid_sub ep,
          ?_, ?_, ?_, ?_, ?_⟩
        · simp only [Ltot, TreeLeaf.selCode, List.length_append, T.hlen]
          rw [hsel_off2]; dsimp only [selOff1, s_step, gE]; omega
        · intro e
          dsimp only [Ltot, TreeLeaf.payWidths]
          rw [hpay_off2 e]; dsimp only [payOff1, S_step, gE]; omega
        · simpa [Ltot, prefSel1, TreeLeaf.selCode, List.append_assoc] using hsel_stream2
        · intro ep hep
          obtain ⟨hlen_sub, hstr_sub⟩ := hpay_stream2 ep hep
          refine ⟨by dsimp only [Ltot, TreeLeaf.payWidths, payChunk1, S_step, gE]; simp [hlen_sub],
            ?_⟩
          simpa [prefPay1, List.append_assoc] using hstr_sub
        · rw [hfprod2, hfprod1]
          have hmid_eq := evalPay_step_mid_eq gI v₀ hrem de j L_sub payChunk1 payMid_sub
            (fun ep _ => by dsimp only [payChunk1, S_step, gE]; simp)
            (fun ep hep => (hpay_stream2 ep hep).1)
          have hde_match :
              ((T.impl (gE, gI)).F j v₀
                (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
                  de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
                 fun i k => if h : rem * T.d_vec gI i + k.val < a i then
                  de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
                (fun e =>
                  (fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, false)).getD k.val 0) then 1
                    else 0,
                   fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, true)).getD k.val 0) then 1
                    else 0))) =
              ((T.impl (gE, gI)).F j v₀
                (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
                  de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
                 fun i k => if h : rem * T.d_vec gI i + k.val < a i then
                  de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
                (supAssignOfMid N S_step payChunk1)) := by
            apply (T.impl (gE, gI)).localSup
            · intro e _; funext k; simp [supAssignOfMid, payChunk1]
            · intro e _; funext k; simp [supAssignOfMid, payChunk1]
          have hmid_eq' : Ltot.evalPay v₀
              (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) (rem + 1) hrem)
              (supAssignOfMid N Ltot.payWidths fun ep => payChunk1 ep ++ payMid_sub ep) =
            (T.impl (gE, gI)).F j v₀
              (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
                de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
               fun i k => if h : rem * T.d_vec gI i + k.val < a i then
                de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
              (supAssignOfMid N S_step payChunk1) *
            L_sub.evalPay v₀
              (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) rem (Nat.le_of_lt hrem))
              (supAssignOfMid N L_sub.payWidths payMid_sub) := hmid_eq
          rw [hmid_eq', ← hde_match]
          dsimp only [gE]
          generalize ((T.impl (ratTemplatePickGE T v, gI)).F j v₀ _ _) = fVal
          generalize (L_sub.evalPay v₀ _ _) = lVal
          cases env st.allFProdWire <;> fin_cases fVal <;> fin_cases lVal <;> rfl
    · have hv1_f : e1 st1.allValidWire = false := Bool.eq_false_iff.mpr hv1
      obtain ⟨e2, hx2, hwf2, hlen2, hsel2, hpay2, hinv2⟩ :=
        buildS1Loop_allValid_false T P gI v₀ a L n₀ nAll falseW depth rem st1 hwf1 hx1.1
          (Nat.le_of_lt hrem) hn0 hnAll hdem (lt_of_lt_of_le hfalse_w hn1) hbsL hbSL hv1_f
      refine ⟨e2, wireExt_trans hx1 hx2, hwf2, ?_, ?_, ?_, fun h => absurd h (by rw [hinv2]; simp)⟩
      · have hmul : (rem + 1) * s1StepGateCap T P v₀ L =
            s1StepGateCap T P v₀ L + rem * s1StepGateCap T P v₀ L := by ring
        omega
      · rw [hsel2, hst1_sel_len, hmul_s]; omega
      · intro ep hep; rw [hpay2 ep hep, hst1_pay_len ep hep, hmul_S]; omega

/-! ##### Part 2B: Uniqueness, completeness, final check, and `(16)`/`(17)` -/

private lemma list_prefix_of_append_eq {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (hle : a.length ≤ c.length) : a <+: c := by
  have h1 := congrArg (List.take c.length) h
  rw [List.take_append, List.take_of_length_le hle, List.take_left] at h1
  exact ⟨b.take (c.length - a.length), h1⟩

private lemma treeLeaf_eq_of_selCode_eq {N : WireNetworkSpec} {d : N.I → ℕ} :
    ∀ {depth : ℕ} {T : AdaptiveTree N d depth} (L₁ L₂ : TreeLeaf T),
      L₁.selCode = L₂.selCode → L₁ = L₂
  | 0, AdaptiveTree.leaf, TreeLeaf.leaf, TreeLeaf.leaf, _ => rfl
  | _ + 1, AdaptiveTree.node _ _ code _ hpf _, TreeLeaf.step j₁ s₁, TreeLeaf.step j₂ s₂, h => by
    simp only [TreeLeaf.selCode] at h
    have hj : j₁ = j₂ := by
      by_contra hne
      have hlen_case : (code j₁).length ≤ (code j₂).length ∨
          (code j₂).length ≤ (code j₁).length := le_total _ _
      rcases hlen_case with hle | hle
      · exact hpf j₁ j₂ hne (list_prefix_of_append_eq h hle)
      · exact hpf j₂ j₁ (Ne.symm hne) (list_prefix_of_append_eq h.symm hle)
    subst hj
    have htail : s₁.selCode = s₂.selCode := List.append_cancel_left h
    rw [treeLeaf_eq_of_selCode_eq s₁ s₂ htail]

private lemma mem_s1StepHid_wires {N : WireNetworkSpec} {H' : ℝ}
    {T : RatS1Template N H'} (P : S1Params N T) (v₀ : N.V) (n₀ rem w : ℕ)
    (hw1 : n₀ + rem * s1StepHid P v₀ ≤ w) (hw2 : w < n₀ + (rem + 1) * s1StepHid P v₀) :
    w ∈ s1StepJWires P v₀ n₀ rem ∨
      ∃ ep ∈ incSupEnds N v₀, w ∈ s1StepPayGuess P v₀ n₀ rem ep := by
  have hhid : s1StepHid P v₀ = P.b_j + (incSupEnds N v₀).length * P.S_max := rfl
  rw [Nat.succ_mul] at hw2
  by_cases hj : w < n₀ + rem * s1StepHid P v₀ + P.b_j
  · left
    dsimp only [s1StepJWires]
    rw [List.mem_ofFn]
    exact ⟨⟨w - (n₀ + rem * s1StepHid P v₀), by omega⟩, by simp; omega⟩
  · right
    have hSpos : 0 < P.S_max := by
      have hrem_pos : 0 < (incSupEnds N v₀).length * P.S_max := by omega
      exact Nat.pos_of_mul_pos_left hrem_pos
    let rel := w - (n₀ + rem * s1StepHid P v₀ + P.b_j)
    let idx := rel / P.S_max
    let m := rel % P.S_max
    have hrel_lt : rel < P.S_max * (incSupEnds N v₀).length := by
      rw [Nat.mul_comm]; omega
    have hidx_lt : idx < (incSupEnds N v₀).length := Nat.div_lt_of_lt_mul hrel_lt
    have hm_lt : m < P.S_max := Nat.mod_lt rel hSpos
    let ep := (incSupEnds N v₀)[idx]'hidx_lt
    refine ⟨ep, List.getElem_mem hidx_lt, ?_⟩
    dsimp only [s1StepPayGuess]
    rw [List.mem_ofFn]
    have hidxOf : (incSupEnds N v₀).idxOf ep = idx :=
      List.Nodup.idxOf_getElem (incSupEnds_nodup N v₀) idx hidx_lt
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    dsimp only
    rw [hidxOf]
    have hdivmod : idx * P.S_max + m = rel := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod rel P.S_max
    omega

private lemma s1StepJWires_eq_of_decode {N : WireNetworkSpec} {H' : ℝ}
    {T : RatS1Template N H'} (P : S1Params N T) (v₀ : N.V) (n₀ rem : ℕ)
    {env₁ env₂ : ℕ → Bool} {gE : N.E → Fin T.KE} {gI : N.I → Fin T.KI}
    {j : (T.impl (gE, gI)).ι}
    (hj₁ : bitsToNat ((s1StepJWires P v₀ n₀ rem).map env₁) =
      (Fintype.equivFin (T.impl (gE, gI)).ι j).val)
    (hj₂ : bitsToNat ((s1StepJWires P v₀ n₀ rem).map env₂) =
      (Fintype.equivFin (T.impl (gE, gI)).ι j).val)
    {w : ℕ} (hw : w ∈ s1StepJWires P v₀ n₀ rem) :
    env₁ w = env₂ w := by
  have hlt : (Fintype.equivFin (T.impl (gE, gI)).ι j).val < 2 ^ P.b_j := by
    rw [← hj₁]
    simpa [s1StepJWires_len] using bitsToNat_lt ((s1StepJWires P v₀ n₀ rem).map env₁)
  have hm₁ := map_eq_ofFn_bitsToNat (s1StepJWires P v₀ n₀ rem) env₁ P.b_j
    ((Fintype.equivFin _ j).val) (s1StepJWires_len P v₀ n₀ rem) hlt hj₁
  have hm₂ := map_eq_ofFn_bitsToNat (s1StepJWires P v₀ n₀ rem) env₂ P.b_j
    ((Fintype.equivFin _ j).val) (s1StepJWires_len P v₀ n₀ rem) hlt hj₂
  dsimp only [s1StepJWires] at hw hm₁ hm₂
  rw [List.mem_ofFn] at hw
  obtain ⟨k, rfl⟩ := hw
  have h1 := congrArg (fun l : List Bool => l.getD k.val false) hm₁
  have h2 := congrArg (fun l : List Bool => l.getD k.val false) hm₂
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, k.isLt,
    ↓reduceDIte, Option.map_some, Option.getD_some] at h1 h2
  rw [h1, h2]

private lemma buildS1Loop_unique {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth : ℕ) :
    ∀ (rem : ℕ) (st : S1LoopState N) {init₁ init₂ : List Bool} {env₁ env₂ : ℕ → Bool}
      (v : N.E → ℕ) (selOff : ℕ) (payOff : N.E → ℕ)
      (prefSel : List Bool) (prefPay : (N.E × Bool) → List Bool),
      S1StateWF N nAll L st →
      EnvMatches nAll st.gs init₁ env₁ → EnvMatches nAll st.gs init₂ env₂ →
      (_hrem : rem ≤ depth) → n₀ ≤ nAll → n₀ + depth * s1StepHid P v₀ ≤ nAll →
      segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ →
      falseW < nextW nAll st.gs → env₁ falseW = false → env₂ falseW = false →
      P.b_s ≤ L → P.b_S ≤ L →
      (∀ w < n₀, env₁ w = env₂ w) →
      (∀ e, bitsToNat ((st.vWires e).map env₁) = v e) →
      (∀ e, bitsToNat ((st.vWires e).map env₂) = v e) →
      bitsToNat (st.selOffWires.map env₁) = selOff →
      bitsToNat (st.selOffWires.map env₂) = selOff →
      (∀ e, bitsToNat ((st.payOffWires e).map env₁) = payOff e) →
      (∀ e, bitsToNat ((st.payOffWires e).map env₂) = payOff e) →
      prefSel.length = selOff →
      (∀ ep, (prefPay ep).length = payOff ep.1) →
      (env₁ st.allValidWire = true → SlotStreamEncodes env₁ st.selSlots 0 prefSel) →
      (env₂ st.allValidWire = true → SlotStreamEncodes env₂ st.selSlots 0 prefSel) →
      (env₁ st.allValidWire = true →
        ∀ ep ∈ incSupEnds N v₀, SlotStreamEncodes env₁ (st.paySlots ep) 0 (prefPay ep)) →
      (env₂ st.allValidWire = true →
        ∀ ep ∈ incSupEnds N v₀, SlotStreamEncodes env₂ (st.paySlots ep) 0 (prefPay ep)) →
      selOff + rem * P.s_max < 2 ^ L →
      (∀ e, payOff e + rem * P.S_max < 2 ^ L) →
      (∀ e, v e + rem * (P.s_max + P.S_max) < 2 ^ L) →
      ∀ (de : DemAssign N a)
        (_hde_src₁ : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
          env₁ (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1))
        (_hde_src₂ : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
          env₂ (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1))
        (_hde_dst₁ : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
          env₁ (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1))
        (_hde_dst₂ : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
          env₂ (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1))
        {e₂₁ e₂₂ : ℕ → Bool},
      let st' := buildS1Loop T P gI v₀ a L n₀ nAll falseW rem st
      WireExt nAll st.gs init₁ env₁ st'.gs e₂₁ →
      WireExt nAll st.gs init₂ env₂ st'.gs e₂₂ →
      e₂₁ st'.allValidWire = true → e₂₂ st'.allValidWire = true →
      (∀ (L₁ L₂ : TreeLeaf (ratTemplateTree T gI rem v)) (p₁ p₂ : (N.E × Bool) → List Bool),
        SlotStreamEncodes e₂₁ st'.selSlots 0 (prefSel ++ L₁.selCode) →
        SlotStreamEncodes e₂₂ st'.selSlots 0 (prefSel ++ L₂.selCode) →
        (∀ ep ∈ incSupEnds N v₀, (p₁ ep).length = L₁.payWidths ep.1 ∧
          SlotStreamEncodes e₂₁ (st'.paySlots ep) 0 (prefPay ep ++ p₁ ep)) →
        (∀ ep ∈ incSupEnds N v₀, (p₂ ep).length = L₂.payWidths ep.1 ∧
          SlotStreamEncodes e₂₂ (st'.paySlots ep) 0 (prefPay ep ++ p₂ ep)) →
        L₁.selCode = L₂.selCode ∧ ∀ ep ∈ incSupEnds N v₀, p₁ ep = p₂ ep) →
      ∀ w, n₀ ≤ w → w < n₀ + rem * s1StepHid P v₀ → env₁ w = env₂ w
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    intro w hw1 hw2
    simp only [Nat.zero_mul, Nat.add_zero] at hw2
    omega
  | rem + 1, st, init₁, init₂, env₁, env₂, v, selOff, payOff, prefSel, prefPay,
      hst, hm₁, hm₂, hrem, hn0, hnAll, hdem, hfw, hfv₁, hfv₂, hbsL, hbSL,
      hin, hv₁, hv₂, hso₁, hso₂, hpo₁, hpo₂, hsel_p, hpay_p, hsel_s₁, hsel_s₂,
      hpay_s₁, hpay_s₂, hsel_bd, hpay_bd, hv_bd, de, hds₁, hds₂, hdd₁, hdd₂,
      e₂₁, e₂₂, hx₂₁, hx₂₂, hv₂₁, hv₂₂, hmatch => by
    have hmul_s : (rem + 1) * P.s_max = rem * P.s_max + P.s_max := Nat.succ_mul _ _
    have hmul_S : (rem + 1) * P.S_max = rem * P.S_max + P.S_max := Nat.succ_mul _ _
    have hmul_tot : (rem + 1) * (P.s_max + P.S_max) =
        rem * (P.s_max + P.S_max) + (P.s_max + P.S_max) := Nat.succ_mul _ _
    obtain ⟨e1₁, hx1₁, hwf1, _, hval1_iff₁, hstep1₁⟩ :=
      buildS1Step_spec T P gI v₀ a L n₀ nAll falseW depth rem st hst hm₁ hrem hn0 hnAll hdem
        hfw hfv₁ hbsL hbSL v selOff payOff hv₁ hso₁ hpo₁
        (by omega) (fun e => by have := hpay_bd e; omega) (fun e => by have := hv_bd e; omega)
        de hds₁ hdd₁
    obtain ⟨e1₂, hx1₂, _, _, hval1_iff₂, hstep1₂⟩ :=
      buildS1Step_spec T P gI v₀ a L n₀ nAll falseW depth rem st hst hm₂ hrem hn0 hnAll hdem
        hfw hfv₂ hbsL hbSL v selOff payOff hv₂ hso₂ hpo₂
        (by omega) (fun e => by have := hpay_bd e; omega) (fun e => by have := hv_bd e; omega)
        de hds₂ hdd₂
    set st1 := buildS1Step T P gI v₀ a L n₀ nAll falseW rem st
    set st' := buildS1Loop T P gI v₀ a L n₀ nAll falseW rem st1
    dsimp only [buildS1Loop] at hx₂₁ hx₂₂ hv₂₁ hv₂₂
    have hv1₁ : e1₁ st1.allValidWire = true := by
      by_contra hneg
      have hf : e1₁ st1.allValidWire = false := Bool.eq_false_iff.mpr hneg
      obtain ⟨e_alt, hx_alt, hwf_alt, _, _, _, hinv_alt⟩ :=
        buildS1Loop_allValid_false T P gI v₀ a L n₀ nAll falseW depth rem st1 hwf1 hx1₁.1
          (Nat.le_of_lt hrem) hn0 hnAll hdem
          (lt_of_lt_of_le hfw (Nat.add_le_add_left hx1₁.2.1 nAll)) hbsL hbSL hf
      have heq_f : e₂₁ st'.allValidWire = e_alt st'.allValidWire :=
        (hx₂₁.1.2 _ hwf_alt.hvalid).symm.trans (hx_alt.1.2 _ hwf_alt.hvalid)
      rw [heq_f, hinv_alt] at hv₂₁
      exact absurd hv₂₁ (by simp)
    have hv1₂ : e1₂ st1.allValidWire = true := by
      by_contra hneg
      have hf : e1₂ st1.allValidWire = false := Bool.eq_false_iff.mpr hneg
      obtain ⟨e_alt, hx_alt, hwf_alt, _, _, _, hinv_alt⟩ :=
        buildS1Loop_allValid_false T P gI v₀ a L n₀ nAll falseW depth rem st1 hwf1 hx1₂.1
          (Nat.le_of_lt hrem) hn0 hnAll hdem
          (lt_of_lt_of_le hfw (Nat.add_le_add_left hx1₂.2.1 nAll)) hbsL hbSL hf
      have heq_f : e₂₂ st'.allValidWire = e_alt st'.allValidWire :=
        (hx₂₂.1.2 _ hwf_alt.hvalid).symm.trans (hx_alt.1.2 _ hwf_alt.hvalid)
      rw [heq_f, hinv_alt] at hv₂₂
      exact absurd hv₂₂ (by simp)
    obtain ⟨hv0₁, hj₁, hpad₁⟩ := hval1_iff₁.mp hv1₁
    obtain ⟨hv_step₁, hsel_step₁, hpay_step₁, hslot_sel1₁, hslot_pay1₁, _⟩ := hstep1₁ hj₁
    obtain ⟨hv0₂, hj₂, hpad₂⟩ := hval1_iff₂.mp hv1₂
    obtain ⟨hv_step₂, hsel_step₂, hpay_step₂, hslot_sel1₂, hslot_pay1₂, _⟩ := hstep1₂ hj₂
    set gE := ratTemplatePickGE T v
    set j₁ := (Fintype.equivFin (T.impl (gE, gI)).ι).symm
      ⟨bitsToNat ((s1StepJWires P v₀ n₀ rem).map env₁), hj₁⟩
    set j₂ := (Fintype.equivFin (T.impl (gE, gI)).ι).symm
      ⟨bitsToNat ((s1StepJWires P v₀ n₀ rem).map env₂), hj₂⟩
    set s_step₁ := T.s (gE, gI) j₁
    set code_step₁ := T.code (gE, gI) j₁
    set S_step₁ := (T.impl (gE, gI)).S j₁
    set v1₁ := fun e => v e + (S_step₁ e + s_step₁)
    set selOff1₁ := selOff + s_step₁
    set payOff1₁ := fun e => payOff e + S_step₁ e
    set prefSel1₁ := prefSel ++ code_step₁
    set payChunk1₁ : (N.E × Bool) → List Bool := fun ep =>
      List.ofFn fun k : Fin (S_step₁ ep.1) =>
        env₁ ((s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0)
    set prefPay1₁ : (N.E × Bool) → List Bool := fun ep => prefPay ep ++ payChunk1₁ ep
    set s_step₂ := T.s (gE, gI) j₂
    set code_step₂ := T.code (gE, gI) j₂
    set S_step₂ := (T.impl (gE, gI)).S j₂
    set v1₂ := fun e => v e + (S_step₂ e + s_step₂)
    set selOff1₂ := selOff + s_step₂
    set payOff1₂ := fun e => payOff e + S_step₂ e
    set prefSel1₂ := prefSel ++ code_step₂
    set payChunk1₂ : (N.E × Bool) → List Bool := fun ep =>
      List.ofFn fun k : Fin (S_step₂ ep.1) =>
        env₂ ((s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0)
    set prefPay1₂ : (N.E × Bool) → List Bool := fun ep => prefPay ep ++ payChunk1₂ ep
    have hn1 : nextW nAll st.gs ≤ nextW nAll st1.gs := Nat.add_le_add_left hx1₁.2.1 nAll
    have hs_le₁ : s_step₁ ≤ P.s_max := P.hs_max gE gI j₁
    have hS_le₁ : ∀ e, S_step₁ e ≤ P.S_max := P.hS_max gE gI j₁
    have hs_le₂ : s_step₂ ≤ P.s_max := P.hs_max gE gI j₂
    have hS_le₂ : ∀ e, S_step₂ e ≤ P.S_max := P.hS_max gE gI j₂
    have hslot_eq_on : ∀ {envA envB : ℕ → Bool} {slots : List CompactSlot} {off : ℕ}
        {bs : List Bool} {B : ℕ},
        SlotStreamEncodes envA slots off bs → (∀ s ∈ slots, s.WF B L) →
        (∀ w < B, envA w = envB w) → SlotStreamEncodes envB slots off bs := by
      intro envA envB slots off bs B hEnc hWF hEq
      rcases hEnc with ⟨act, dest, val, hData⟩
      refine ⟨act, dest, val, ⟨hData.hlen, fun m hm => ?_, hData.hmono, hData.hdest, hData.hsurj⟩⟩
      have hsm : slots.getD m ⟨0, [], 0⟩ ∈ slots := by
        simp only [List.getD, List.getElem?_eq_getElem hm]
        exact List.getElem_mem _
      have hswf := hWF _ hsm
      dsimp only
      rw [← hEq _ hswf.1, ← hEq _ hswf.2.2.2,
        ← List.map_congr_left fun w hw => hEq w (hswf.2.2.1 w hw)]
      exact hData.hslot m hm
    have mk_stream_pref : ∀ {envA : ℕ → Bool} {slots1 slots2 : List CompactSlot}
        {pref chunk : List Bool} {off : ℕ},
        SlotStreamEncodes envA slots1 0 pref → slots1 = slots2.take slots1.length →
        SlotStreamEncodes envA (slots2.drop slots1.length) off chunk → pref.length = off →
        SlotStreamEncodes envA slots2 0 (pref ++ chunk) := by
      intro envA slots1 slots2 pref chunk off h1 htk h2 hlen
      have h1' : SlotStreamEncodes envA (slots2.take slots1.length) 0 pref := by rwa [← htk]
      have h2' : SlotStreamEncodes envA (slots2.drop slots1.length) (0 + pref.length) chunk := by
        rwa [Nat.zero_add, hlen]
      simpa [List.take_append_drop] using slotStreamEncodes_append h1' h2'
    have hsel1_s₁ : SlotStreamEncodes e1₁ st1.selSlots 0 prefSel1₁ :=
      mk_stream_pref (slotStreamEncodes_mono_ext hx1₁ hst.hselSlots (hsel_s₁ hv0₁))
        (by simp [st1, buildS1Step]) hslot_sel1₁ hsel_p
    have hpay1_s₁ : ∀ ep ∈ incSupEnds N v₀,
        SlotStreamEncodes e1₁ (st1.paySlots ep) 0 (prefPay1₁ ep) := fun ep hep =>
      mk_stream_pref (slotStreamEncodes_mono_ext hx1₁ (hst.hpaySlots ep) (hpay_s₁ hv0₁ ep hep))
        (by simp [st1, buildS1Step])
        (by dsimp only [payChunk1₁, S_step₁]; exact hslot_pay1₁ ep hep) (hpay_p ep)
    have hsel1_s₂ : SlotStreamEncodes e1₂ st1.selSlots 0 prefSel1₂ :=
      mk_stream_pref (slotStreamEncodes_mono_ext hx1₂ hst.hselSlots (hsel_s₂ hv0₂))
        (by simp [st1, buildS1Step]) hslot_sel1₂ hsel_p
    have hpay1_s₂ : ∀ ep ∈ incSupEnds N v₀,
        SlotStreamEncodes e1₂ (st1.paySlots ep) 0 (prefPay1₂ ep) := fun ep hep =>
      mk_stream_pref (slotStreamEncodes_mono_ext hx1₂ (hst.hpaySlots ep) (hpay_s₂ hv0₂ ep hep))
        (by simp [st1, buildS1Step])
        (by dsimp only [payChunk1₂, S_step₂]; exact hslot_pay1₂ ep hep) (hpay_p ep)
    have hde_src₁' : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
        e1₁ (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1) := by
      intro i hi k hk
      have hseg := segOff_add_lt a (incDemSrc N v₀) i k (incDemSrc_nodup N v₀)
        ((mem_incDemSrc N v₀ i).mpr hi) hk
      rw [hx1₁.2.2 _ (by dsimp only [demSrcOff, nextW]; omega)]
      exact hds₁ i hi k hk
    have hde_src₂' : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
        e1₂ (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1) := by
      intro i hi k hk
      have hseg := segOff_add_lt a (incDemSrc N v₀) i k (incDemSrc_nodup N v₀)
        ((mem_incDemSrc N v₀ i).mpr hi) hk
      rw [hx1₂.2.2 _ (by dsimp only [demSrcOff, nextW]; omega)]
      exact hds₂ i hi k hk
    have hde_dst₁' : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
        e1₁ (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1) := by
      intro i hi k hk
      have hseg := segOff_add_lt a (incDemDst N v₀) i k (incDemDst_nodup N v₀)
        ((mem_incDemDst N v₀ i).mpr hi) hk
      rw [hx1₁.2.2 _ (by dsimp only [demDstOff, nextW]; omega)]
      exact hdd₁ i hi k hk
    have hde_dst₂' : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
        e1₂ (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1) := by
      intro i hi k hk
      have hseg := segOff_add_lt a (incDemDst N v₀) i k (incDemDst_nodup N v₀)
        ((mem_incDemDst N v₀ i).mpr hi) hk
      rw [hx1₂.2.2 _ (by dsimp only [demDstOff, nextW]; omega)]
      exact hdd₂ i hi k hk
    obtain ⟨e_alt₁, hx_alt₁, hwf2, _, _, _, hloop₁⟩ :=
      buildS1Loop_sound T P gI v₀ a L n₀ nAll falseW depth rem st1
        v1₁ selOff1₁ payOff1₁ prefSel1₁ prefPay1₁ hwf1 hx1₁.1 (Nat.le_of_lt hrem) hn0 hnAll hdem
        (lt_of_lt_of_le hfw hn1) (by rw [hx1₁.2.2 _ hfw, hfv₁]) hbsL hbSL
        hv_step₁ hsel_step₁ hpay_step₁
        (by simp [prefSel1₁, hsel_p, selOff1₁, code_step₁, s_step₁, T.hlen])
        (fun ep => by simp [prefPay1₁, hpay_p, payOff1₁, payChunk1₁])
        (fun _ => hsel1_s₁) (fun _ => hpay1_s₁)
        (by dsimp only [selOff1₁]; omega)
        (fun e => by dsimp only [payOff1₁]; have := hpay_bd e; have := hS_le₁ e; omega)
        (fun e => by dsimp only [v1₁]; have := hv_bd e; have := hs_le₁; have := hS_le₁ e; omega)
        de hde_src₁' hde_dst₁'
    obtain ⟨e_alt₂, hx_alt₂, _, _, _, _, hloop₂⟩ :=
      buildS1Loop_sound T P gI v₀ a L n₀ nAll falseW depth rem st1
        v1₂ selOff1₂ payOff1₂ prefSel1₂ prefPay1₂ hwf1 hx1₂.1 (Nat.le_of_lt hrem) hn0 hnAll hdem
        (lt_of_lt_of_le hfw hn1) (by rw [hx1₂.2.2 _ hfw, hfv₂]) hbsL hbSL
        hv_step₂ hsel_step₂ hpay_step₂
        (by simp [prefSel1₂, hsel_p, selOff1₂, code_step₂, s_step₂, T.hlen])
        (fun ep => by simp [prefPay1₂, hpay_p, payOff1₂, payChunk1₂])
        (fun _ => hsel1_s₂) (fun _ => hpay1_s₂)
        (by dsimp only [selOff1₂]; omega)
        (fun e => by dsimp only [payOff1₂]; have := hpay_bd e; have := hS_le₂ e; omega)
        (fun e => by dsimp only [v1₂]; have := hv_bd e; have := hs_le₂; have := hS_le₂ e; omega)
        de hde_src₂' hde_dst₂'
    have heq_alt₁ : ∀ w < nextW nAll st'.gs, e_alt₁ w = e₂₁ w := fun w hw => by
      rw [← hx_alt₁.1.2 w hw, ← hx₂₁.1.2 w hw]
    have heq_alt₂ : ∀ w < nextW nAll st'.gs, e_alt₂ w = e₂₂ w := fun w hw => by
      rw [← hx_alt₂.1.2 w hw, ← hx₂₂.1.2 w hw]
    have hx_tail₁ : WireExt nAll st1.gs init₁ e1₁ st'.gs e₂₁ :=
      ⟨hx₂₁.1, hx_alt₁.2.1, fun w hw => by
        rw [← heq_alt₁ w (lt_of_lt_of_le hw (Nat.add_le_add_left hx_alt₁.2.1 nAll)),
          hx_alt₁.2.2 w hw]⟩
    have hx_tail₂ : WireExt nAll st1.gs init₂ e1₂ st'.gs e₂₂ :=
      ⟨hx₂₂.1, hx_alt₂.2.1, fun w hw => by
        rw [← heq_alt₂ w (lt_of_lt_of_le hw (Nat.add_le_add_left hx_alt₂.2.1 nAll)),
          hx_alt₂.2.2 w hw]⟩
    have hv_alt₁ : e_alt₁ st'.allValidWire = true :=
      (heq_alt₁ _ hwf2.hvalid).trans hv₂₁
    have hv_alt₂ : e_alt₂ st'.allValidWire = true :=
      (heq_alt₂ _ hwf2.hvalid).trans hv₂₂
    obtain ⟨_, L_sub₁, payMid₁, _, _, hsel_str₁, hpay_str₁, _⟩ := hloop₁ hv_alt₁
    obtain ⟨_, L_sub₂, payMid₂, _, _, hsel_str₂, hpay_str₂, _⟩ := hloop₂ hv_alt₂
    have hsel_e2₁ := hslot_eq_on hsel_str₁ hwf2.hselSlots heq_alt₁
    have hsel_e2₂ := hslot_eq_on hsel_str₂ hwf2.hselSlots heq_alt₂
    have hpay_e2₁ : ∀ ep ∈ incSupEnds N v₀, (payChunk1₁ ep ++ payMid₁ ep).length =
          (TreeLeaf.step j₁ L_sub₁ : TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths ep.1 ∧
        SlotStreamEncodes e₂₁ (st'.paySlots ep) 0 (prefPay ep ++ (payChunk1₁ ep ++ payMid₁ ep)) :=
      fun ep hep => by
        obtain ⟨hlen_m, hstr_m⟩ := hpay_str₁ ep hep
        refine ⟨by simp [TreeLeaf.payWidths, payChunk1₁, S_step₁, gE, hlen_m], ?_⟩
        simpa [prefPay1₁, List.append_assoc] using
          hslot_eq_on hstr_m (hwf2.hpaySlots ep) heq_alt₁
    have hpay_e2₂ : ∀ ep ∈ incSupEnds N v₀, (payChunk1₂ ep ++ payMid₂ ep).length =
          (TreeLeaf.step j₂ L_sub₂ : TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths ep.1 ∧
        SlotStreamEncodes e₂₂ (st'.paySlots ep) 0 (prefPay ep ++ (payChunk1₂ ep ++ payMid₂ ep)) :=
      fun ep hep => by
        obtain ⟨hlen_m, hstr_m⟩ := hpay_str₂ ep hep
        refine ⟨by simp [TreeLeaf.payWidths, payChunk1₂, S_step₂, gE, hlen_m], ?_⟩
        simpa [prefPay1₂, List.append_assoc] using
          hslot_eq_on hstr_m (hwf2.hpaySlots ep) heq_alt₂
    obtain ⟨hcode_eq, hpay_full_eq⟩ := hmatch
      (TreeLeaf.step j₁ L_sub₁ : TreeLeaf (ratTemplateTree T gI (rem + 1) v))
      (TreeLeaf.step j₂ L_sub₂ : TreeLeaf (ratTemplateTree T gI (rem + 1) v))
      (fun ep => payChunk1₁ ep ++ payMid₁ ep)
      (fun ep => payChunk1₂ ep ++ payMid₂ ep)
      (by simpa [prefSel1₁, TreeLeaf.selCode, code_step₁, gE, st', buildS1Loop,
        List.append_assoc] using hsel_e2₁)
      (by simpa [prefSel1₂, TreeLeaf.selCode, code_step₂, gE, st', buildS1Loop,
        List.append_assoc] using hsel_e2₂)
      hpay_e2₁ hpay_e2₂
    have hL_eq : (TreeLeaf.step j₁ L_sub₁ : TreeLeaf (ratTemplateTree T gI (rem + 1) v)) =
        TreeLeaf.step j₂ L_sub₂ := treeLeaf_eq_of_selCode_eq _ _ hcode_eq
    have hj_eq : j₁ = j₂ :=
      congrArg (fun x : TreeLeaf (ratTemplateTree T gI (rem + 1) v) =>
        match x with | TreeLeaf.step j _ => j) hL_eq
    have hj_val : bitsToNat ((s1StepJWires P v₀ n₀ rem).map env₁) =
        (Fintype.equivFin (T.impl (gE, gI)).ι j₁).val :=
      (Fin.ext_iff.mp (Equiv.apply_symm_apply (Fintype.equivFin (T.impl (gE, gI)).ι)
        ⟨bitsToNat ((s1StepJWires P v₀ n₀ rem).map env₁), hj₁⟩)).symm
    have hj_val₂ : bitsToNat ((s1StepJWires P v₀ n₀ rem).map env₂) =
        (Fintype.equivFin (T.impl (gE, gI)).ι j₁).val := by
      rw [hj_eq]
      exact (Fin.ext_iff.mp (Equiv.apply_symm_apply (Fintype.equivFin (T.impl (gE, gI)).ι)
        ⟨bitsToNat ((s1StepJWires P v₀ n₀ rem).map env₂), hj₂⟩)).symm
    have hJ_agree : ∀ w ∈ s1StepJWires P v₀ n₀ rem, env₁ w = env₂ w :=
      fun w hw => s1StepJWires_eq_of_decode P v₀ n₀ rem hj_val hj_val₂ hw
    have hs_eq : s_step₁ = s_step₂ := by dsimp only [s_step₁, s_step₂]; rw [hj_eq]
    have hS_eq : S_step₁ = S_step₂ := by dsimp only [S_step₁, S_step₂]; rw [hj_eq]
    have hchunk_eq : ∀ ep ∈ incSupEnds N v₀, payChunk1₁ ep = payChunk1₂ ep := by
      intro ep hep
      have htot := hpay_full_eq ep hep
      have hlen12 : (payChunk1₁ ep).length = (payChunk1₂ ep).length := by
        simp [payChunk1₁, payChunk1₂, hS_eq]
      exact (List.append_inj htot hlen12).1
    have hP_agree : ∀ ep ∈ incSupEnds N v₀, ∀ w ∈ s1StepPayGuess P v₀ n₀ rem ep,
        env₁ w = env₂ w := by
      intro ep hep w hw
      dsimp only [s1StepPayGuess] at hw
      rw [List.mem_ofFn] at hw
      obtain ⟨k, rfl⟩ := hw
      by_cases hk : k.val < S_step₁ ep.1
      · have hc := congrArg (fun l : List Bool => l.getD k.val false) (hchunk_eq ep hep)
        have hlen1 : k.val < (payChunk1₁ ep).length := by simp [payChunk1₁, hk]
        have hlen2 : k.val < (payChunk1₂ ep).length := by simp [payChunk1₂, ← hS_eq, hk]
        have h1 : (payChunk1₁ ep).getD k.val false =
            env₁ ((s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0) := by
          simp [payChunk1₁, List.getD_eq_getElem?_getD, hk]
        have h2 : (payChunk1₂ ep).getD k.val false =
            env₂ ((s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0) := by
          simp [payChunk1₂, List.getD_eq_getElem?_getD, ← hS_eq, hk]
        rw [h1, h2] at hc
        simpa [s1StepPayGuess, List.getD_eq_getElem?_getD, k.isLt] using hc
      · have h1 := hpad₁ ep hep k.val k.isLt hk
        have hk2 : ¬ k.val < S_step₂ ep.1 := by simpa [← hS_eq] using hk
        have h2 := hpad₂ ep hep k.val k.isLt hk2
        simpa [s1StepPayGuess, List.getD_eq_getElem?_getD, k.isLt] using h1.trans h2.symm
    have hrem_agree : ∀ w, n₀ ≤ w → w < n₀ + rem * s1StepHid P v₀ → e1₁ w = e1₂ w := by
      -- Build uniform prefPay1 via payChunk1₁
      have hpay_s₂' : ∀ ep ∈ incSupEnds N v₀,
          SlotStreamEncodes e1₂ (st1.paySlots ep) 0 (prefPay1₁ ep) := fun ep hep => by
        have hpref_eq : prefPay1₂ ep = prefPay1₁ ep := by
          dsimp only [prefPay1₁, prefPay1₂]; rw [hchunk_eq ep hep]
        have := hpay1_s₂ ep hep
        rwa [hpref_eq] at this
      have hv_step₂' : ∀ e, bitsToNat ((st1.vWires e).map e1₂) = v1₁ e := fun e => by
        rw [hv_step₂ e]; simp [v1₁, hS_eq, hs_eq]
      have hsel_step₂' : bitsToNat (st1.selOffWires.map e1₂) = selOff1₁ := by
        rw [hsel_step₂]; simp [selOff1₁, selOff1₂, hs_eq]
      have hpay_step₂' : ∀ e, bitsToNat ((st1.payOffWires e).map e1₂) = payOff1₁ e := fun e => by
        rw [hpay_step₂ e]; simp [payOff1₁, hS_eq]
      have hsel1_s₂' : SlotStreamEncodes e1₂ st1.selSlots 0 prefSel1₁ := by
        have := hsel1_s₂
        rwa [show prefSel1₂ = prefSel1₁ from by
          dsimp only [prefSel1₁, prefSel1₂, code_step₁, code_step₂]; rw [hj_eq]] at this
      have hmatch' : ∀ (L₁' L₂' : TreeLeaf (ratTemplateTree T gI rem v1₁))
          (p₁' p₂' : (N.E × Bool) → List Bool),
          SlotStreamEncodes e₂₁ st'.selSlots 0 (prefSel1₁ ++ L₁'.selCode) →
          SlotStreamEncodes e₂₂ st'.selSlots 0 (prefSel1₁ ++ L₂'.selCode) →
          (∀ ep ∈ incSupEnds N v₀, (p₁' ep).length = L₁'.payWidths ep.1 ∧
            SlotStreamEncodes e₂₁ (st'.paySlots ep) 0 (prefPay1₁ ep ++ p₁' ep)) →
          (∀ ep ∈ incSupEnds N v₀, (p₂' ep).length = L₂'.payWidths ep.1 ∧
            SlotStreamEncodes e₂₂ (st'.paySlots ep) 0 (prefPay1₁ ep ++ p₂' ep)) →
          L₁'.selCode = L₂'.selCode ∧ ∀ ep ∈ incSupEnds N v₀, p₁' ep = p₂' ep := by
        intro L₁' L₂' p₁' p₂' hs1 hs2 hp1 hp2
        have hp1' : ∀ ep ∈ incSupEnds N v₀, (payChunk1₁ ep ++ p₁' ep).length =
              (TreeLeaf.step j₁ L₁' : TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths ep.1 ∧
            SlotStreamEncodes e₂₁ (st'.paySlots ep) 0 (prefPay ep ++ (payChunk1₁ ep ++ p₁' ep)) :=
          fun ep hep => by
            obtain ⟨hl, hs⟩ := hp1 ep hep
            refine ⟨by simp [TreeLeaf.payWidths, payChunk1₁, S_step₁, gE, hl], ?_⟩
            simpa [prefPay1₁, List.append_assoc] using hs
        have hp2' : ∀ ep ∈ incSupEnds N v₀, (payChunk1₁ ep ++ p₂' ep).length =
              (TreeLeaf.step j₁ L₂' : TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths ep.1 ∧
            SlotStreamEncodes e₂₂ (st'.paySlots ep) 0 (prefPay ep ++ (payChunk1₁ ep ++ p₂' ep)) :=
          fun ep hep => by
            obtain ⟨hl, hs⟩ := hp2 ep hep
            refine ⟨by simp [TreeLeaf.payWidths, payChunk1₁, S_step₁, gE, hl], ?_⟩
            simpa [prefPay1₁, List.append_assoc] using hs
        obtain ⟨hce, hpe⟩ := hmatch
          (TreeLeaf.step j₁ L₁' : TreeLeaf (ratTemplateTree T gI (rem + 1) v))
          (TreeLeaf.step j₁ L₂' : TreeLeaf (ratTemplateTree T gI (rem + 1) v))
          (fun ep => payChunk1₁ ep ++ p₁' ep) (fun ep => payChunk1₁ ep ++ p₂' ep)
          (by simpa [prefSel1₁, TreeLeaf.selCode, code_step₁, gE, st', buildS1Loop,
            List.append_assoc] using hs1)
          (by simpa [prefSel1₁, TreeLeaf.selCode, code_step₁, gE, st', buildS1Loop,
            List.append_assoc] using hs2)
          hp1' hp2'
        have hce' : code_step₁ ++ L₁'.selCode = code_step₁ ++ L₂'.selCode := by
          simpa [TreeLeaf.selCode, code_step₁, gE] using hce
        exact ⟨List.append_cancel_left hce', fun ep hep => List.append_cancel_left (hpe ep hep)⟩
      exact buildS1Loop_unique T P gI v₀ a L n₀ nAll falseW depth rem st1
        v1₁ selOff1₁ payOff1₁ prefSel1₁ prefPay1₁ hwf1 hx1₁.1 hx1₂.1
        (Nat.le_of_lt hrem) hn0 hnAll hdem
        (lt_of_lt_of_le hfw hn1) (by rw [hx1₁.2.2 _ hfw, hfv₁]) (by rw [hx1₂.2.2 _ hfw, hfv₂])
        hbsL hbSL
        (fun w hw => by rw [hx1₁.2.2 _ (lt_of_lt_of_le hw (le_trans hn0 (Nat.le_add_right _ _))),
          hx1₂.2.2 _ (lt_of_lt_of_le hw (le_trans hn0 (Nat.le_add_right _ _)))]; exact hin w hw)
        hv_step₁ hv_step₂' hsel_step₁ hsel_step₂' hpay_step₁ hpay_step₂'
        (by simp [prefSel1₁, hsel_p, selOff1₁, code_step₁, s_step₁, T.hlen])
        (fun ep => by simp [prefPay1₁, hpay_p, payOff1₁, payChunk1₁])
        (fun _ => hsel1_s₁) (fun _ => hsel1_s₂') (fun _ => hpay1_s₁) (fun _ => hpay_s₂')
        (by dsimp only [selOff1₁]; omega)
        (fun e => by dsimp only [payOff1₁]; have := hpay_bd e; have := hS_le₁ e; omega)
        (fun e => by dsimp only [v1₁]; have := hv_bd e; have := hs_le₁; have := hS_le₁ e; omega)
        de hde_src₁' hde_src₂' hde_dst₁' hde_dst₂' hx_tail₁ hx_tail₂ hv₂₁ hv₂₂ hmatch'
    intro w hw1 hw2
    by_cases hw_rem : w < n₀ + rem * s1StepHid P v₀
    · have hlt : w < nextW nAll st.gs := by
        have hmul := Nat.mul_le_mul_right (s1StepHid P v₀) (Nat.le_of_lt hrem)
        dsimp only [nextW]
        omega
      rw [← hx1₁.2.2 w hlt, ← hx1₂.2.2 w hlt]
      exact hrem_agree w hw1 hw_rem
    · have hw_ge : n₀ + rem * s1StepHid P v₀ ≤ w := le_of_not_gt hw_rem
      rcases mem_s1StepHid_wires P v₀ n₀ rem w hw_ge hw2 with hwJ | ⟨ep, hep, hwP⟩
      · exact hJ_agree w hwJ
      · exact hP_agree ep hep w hwP

private noncomputable def leafWitFn {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V) (n₀ : ℕ)
    (se_mid : (N.E × Bool) → List Bool) :
    ∀ (rem : ℕ) (v _payOff : N.E → ℕ),
      TreeLeaf (ratTemplateTree T gI rem v) → ℕ → Bool
  | 0, _, _, _, _ => false
  | rem + 1, v, payOff, TreeLeaf.step j sub, w =>
    let gE := ratTemplatePickGE T v
    let S_step := (T.impl (gE, gI)).S j
    let s_step := T.s (gE, gI) j
    if w < n₀ + rem * s1StepHid P v₀ then
      leafWitFn T P gI v₀ n₀ se_mid rem
        (fun e => v e + (S_step e + s_step)) (fun e => payOff e + S_step e) sub w
    else if w < n₀ + rem * s1StepHid P v₀ + P.b_j then
      let k := w - (n₀ + rem * s1StepHid P v₀)
      decide (((Fintype.equivFin (T.impl (gE, gI)).ι j).val / 2 ^ k) % 2 = 1)
    else if w < n₀ + (rem + 1) * s1StepHid P v₀ then
      let rel := w - (n₀ + rem * s1StepHid P v₀ + P.b_j)
      let idx := rel / P.S_max
      let m := rel % P.S_max
      let ep := (incSupEnds N v₀).getD idx (N.nonemptyE.some, false)
      if m < S_step ep.1 then (se_mid ep).getD (payOff ep.1 + m) false else false
    else false

private lemma leafWitFn_step_unfold {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V) (n₀ : ℕ)
    (se_mid : (N.E × Bool) → List Bool) (rem : ℕ) (v payOff : N.E → ℕ)
    (j : (T.impl (ratTemplatePickGE T v, gI)).ι)
    (sub : TreeLeaf (ratTemplateTree T gI rem
      (fun e => v e + ((T.impl (ratTemplatePickGE T v, gI)).S j e +
        T.s (ratTemplatePickGE T v, gI) j)))) (w : ℕ) :
    leafWitFn T P gI v₀ n₀ se_mid (rem + 1) v payOff
        (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)) w =
      let gE := ratTemplatePickGE T v
      let S_step := (T.impl (gE, gI)).S j
      let s_step := T.s (gE, gI) j
      if w < n₀ + rem * s1StepHid P v₀ then
        leafWitFn T P gI v₀ n₀ se_mid rem
          (fun e => v e + (S_step e + s_step)) (fun e => payOff e + S_step e) sub w
      else if w < n₀ + rem * s1StepHid P v₀ + P.b_j then
        let k := w - (n₀ + rem * s1StepHid P v₀)
        decide (((Fintype.equivFin (T.impl (gE, gI)).ι j).val / 2 ^ k) % 2 = 1)
      else if w < n₀ + (rem + 1) * s1StepHid P v₀ then
        let rel := w - (n₀ + rem * s1StepHid P v₀ + P.b_j)
        let idx := rel / P.S_max
        let m := rel % P.S_max
        let ep := (incSupEnds N v₀).getD idx (N.nonemptyE.some, false)
        if m < S_step ep.1 then (se_mid ep).getD (payOff ep.1 + m) false else false
      else false := rfl

private lemma leafWitFn_step_j {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V) (n₀ : ℕ)
    (se_mid : (N.E × Bool) → List Bool) (rem : ℕ) (v payOff : N.E → ℕ)
    (j : (T.impl (ratTemplatePickGE T v, gI)).ι)
    (sub : TreeLeaf (ratTemplateTree T gI rem
      (fun e => v e + ((T.impl (ratTemplatePickGE T v, gI)).S j e +
        T.s (ratTemplatePickGE T v, gI) j)))) :
    bitsToNat ((s1StepJWires P v₀ n₀ rem).map
      (leafWitFn T P gI v₀ n₀ se_mid (rem + 1) v payOff
        (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)))) =
      (Fintype.equivFin (T.impl (ratTemplatePickGE T v, gI)).ι j).val := by
  have hmap : (s1StepJWires P v₀ n₀ rem).map
      (leafWitFn T P gI v₀ n₀ se_mid (rem + 1) v payOff
        (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v))) =
      List.ofFn fun k : Fin P.b_j =>
        decide (((Fintype.equivFin (T.impl (ratTemplatePickGE T v, gI)).ι j).val /
          2 ^ k.val) % 2 = 1) := by
    apply List.ext_getElem
    · simp [s1StepJWires]
    · intro idx h1 h2
      have hidx : idx < P.b_j := by simpa [s1StepJWires] using h1
      simp only [List.getElem_map, s1StepJWires, List.getElem_ofFn]
      rw [leafWitFn_step_unfold]
      dsimp only
      have hlt1 : ¬ n₀ + rem * s1StepHid P v₀ + idx < n₀ + rem * s1StepHid P v₀ := by omega
      have hlt2 : n₀ + rem * s1StepHid P v₀ + idx < n₀ + rem * s1StepHid P v₀ + P.b_j := by
        omega
      rw [if_neg hlt1, if_pos hlt2]
      have hsub : n₀ + rem * s1StepHid P v₀ + idx - (n₀ + rem * s1StepHid P v₀) = idx := by
        omega
      rw [hsub]
  rw [hmap]
  exact bitsToNat_ofFn_bit_eq _ _
    (lt_of_lt_of_le (Fin.isLt _) (le_trans (P.hcard (ratTemplatePickGE T v) gI) P.hcard_lt.le))

private lemma leafWitFn_step_pay {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V) (n₀ : ℕ)
    (se_mid : (N.E × Bool) → List Bool) (rem : ℕ) (v payOff : N.E → ℕ)
    (j : (T.impl (ratTemplatePickGE T v, gI)).ι)
    (sub : TreeLeaf (ratTemplateTree T gI rem
      (fun e => v e + ((T.impl (ratTemplatePickGE T v, gI)).S j e +
        T.s (ratTemplatePickGE T v, gI) j))))
    {ep : N.E × Bool} (hep : ep ∈ incSupEnds N v₀) {m : ℕ} (hm : m < P.S_max) :
    leafWitFn T P gI v₀ n₀ se_mid (rem + 1) v payOff
        (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v))
        ((s1StepPayGuess P v₀ n₀ rem ep).getD m 0) =
      if m < (T.impl (ratTemplatePickGE T v, gI)).S j ep.1 then
        (se_mid ep).getD (payOff ep.1 + m) false
      else false := by
  have hget : (s1StepPayGuess P v₀ n₀ rem ep).getD m 0 =
      n₀ + rem * s1StepHid P v₀ + P.b_j + (incSupEnds N v₀).idxOf ep * P.S_max + m := by
    simp [s1StepPayGuess, List.getD_eq_getElem?_getD, hm]
  have hidx_lt : (incSupEnds N v₀).idxOf ep < (incSupEnds N v₀).length :=
    List.idxOf_lt_length_iff.mpr hep
  have hhid : s1StepHid P v₀ = P.b_j + (incSupEnds N v₀).length * P.S_max := rfl
  have hbound : (incSupEnds N v₀).idxOf ep * P.S_max + m <
      (incSupEnds N v₀).length * P.S_max := by
    have : ((incSupEnds N v₀).idxOf ep + 1) * P.S_max ≤ (incSupEnds N v₀).length * P.S_max :=
      Nat.mul_le_mul_right _ hidx_lt
    rw [Nat.succ_mul] at this
    omega
  rw [hget, leafWitFn_step_unfold]
  dsimp only
  have h1 : ¬ n₀ + rem * s1StepHid P v₀ + P.b_j + (incSupEnds N v₀).idxOf ep * P.S_max + m <
      n₀ + rem * s1StepHid P v₀ := by omega
  have h2 : ¬ n₀ + rem * s1StepHid P v₀ + P.b_j + (incSupEnds N v₀).idxOf ep * P.S_max + m <
      n₀ + rem * s1StepHid P v₀ + P.b_j := by omega
  have h3 : n₀ + rem * s1StepHid P v₀ + P.b_j + (incSupEnds N v₀).idxOf ep * P.S_max + m <
      n₀ + (rem + 1) * s1StepHid P v₀ := by
    rw [Nat.succ_mul, hhid]; omega
  rw [if_neg h1, if_neg h2, if_pos h3]
  have hrel : n₀ + rem * s1StepHid P v₀ + P.b_j + (incSupEnds N v₀).idxOf ep * P.S_max + m -
      (n₀ + rem * s1StepHid P v₀ + P.b_j) =
      (incSupEnds N v₀).idxOf ep * P.S_max + m := by omega
  have hdiv : ((incSupEnds N v₀).idxOf ep * P.S_max + m) / P.S_max =
      (incSupEnds N v₀).idxOf ep := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hm), Nat.div_eq_of_lt hm, Nat.add_zero]
  have hmod : ((incSupEnds N v₀).idxOf ep * P.S_max + m) % P.S_max = m := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hep_get : (incSupEnds N v₀).getD ((incSupEnds N v₀).idxOf ep)
      (N.nonemptyE.some, false) = ep := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    exact List.getElem_idxOf hidx_lt
  rw [hrel, hdiv, hmod, hep_get]

private lemma buildS1Loop_complete_step {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth : ℕ) (se_mid : (N.E × Bool) → List Bool)
    (rem : ℕ) (st : S1LoopState N) {init : List Bool} {env : ℕ → Bool}
    (v : N.E → ℕ) (selOff : ℕ) (payOff : N.E → ℕ)
    (prefSel : List Bool) (prefPay : (N.E × Bool) → List Bool)
    (j : (T.impl (ratTemplatePickGE T v, gI)).ι)
    (sub : TreeLeaf (ratTemplateTree T gI rem fun e =>
      v e + ((T.impl (ratTemplatePickGE T v, gI)).S j e + T.s (ratTemplatePickGE T v, gI) j)))
    (ih : ∀ (st_r : S1LoopState N) {init_r : List Bool} {env_r : ℕ → Bool}
      (v_r : N.E → ℕ) (selOff_r : ℕ) (payOff_r : N.E → ℕ)
      (prefSel_r : List Bool) (prefPay_r : (N.E × Bool) → List Bool)
      (L_sub_r : TreeLeaf (ratTemplateTree T gI rem v_r)),
      S1StateWF N nAll L st_r → EnvMatches nAll st_r.gs init_r env_r →
      (hrem_r : rem ≤ depth) → n₀ ≤ nAll → n₀ + depth * s1StepHid P v₀ ≤ nAll →
      segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ →
      falseW < nextW nAll st_r.gs → env_r falseW = false → P.b_s ≤ L → P.b_S ≤ L →
      env_r st_r.allValidWire = true →
      (∀ w, n₀ ≤ w → w < n₀ + rem * s1StepHid P v₀ →
        env_r w = leafWitFn T P gI v₀ n₀ se_mid rem v_r payOff_r L_sub_r w) →
      (∀ e, bitsToNat ((st_r.vWires e).map env_r) = v_r e) →
      bitsToNat (st_r.selOffWires.map env_r) = selOff_r →
      (∀ e, bitsToNat ((st_r.payOffWires e).map env_r) = payOff_r e) →
      prefSel_r.length = selOff_r →
      (∀ ep, (prefPay_r ep).length = payOff_r ep.1) →
      SlotStreamEncodes env_r st_r.selSlots 0 prefSel_r →
      (∀ ep ∈ incSupEnds N v₀, SlotStreamEncodes env_r (st_r.paySlots ep) 0 (prefPay_r ep)) →
      selOff_r + rem * P.s_max < 2 ^ L →
      (∀ e, payOff_r e + rem * P.S_max < 2 ^ L) →
      (∀ e, v_r e + rem * (P.s_max + P.S_max) < 2 ^ L) →
      (∀ ep ∈ incSupEnds N v₀, payOff_r ep.1 + L_sub_r.payWidths ep.1 ≤ (se_mid ep).length) →
      ∀ (de_r : DemAssign N a)
        (_hde_src_r : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
          env_r (demSrcOff N v₀ a i + k) = decide (de_r.1 i ⟨k, hk⟩ = 1))
        (_hde_dst_r : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
          env_r (demDstOff N v₀ a i + k) = decide (de_r.2 i ⟨k, hk⟩ = 1)),
      let st'_r := buildS1Loop T P gI v₀ a L n₀ nAll falseW rem st_r
      let payMid_r := fun ep : N.E × Bool =>
        (List.ofFn fun k : Fin (L_sub_r.payWidths ep.1) =>
          (se_mid ep).getD (payOff_r ep.1 + k.val) false)
      ∃ env', WireExt nAll st_r.gs init_r env_r st'_r.gs env' ∧
        env' st'_r.allValidWire = true ∧
        bitsToNat (st'_r.selOffWires.map env') = selOff_r + L_sub_r.selCode.length ∧
        (∀ e, bitsToNat ((st'_r.payOffWires e).map env') = payOff_r e + L_sub_r.payWidths e) ∧
        SlotStreamEncodes env' st'_r.selSlots 0 (prefSel_r ++ L_sub_r.selCode) ∧
        (∀ ep ∈ incSupEnds N v₀,
          SlotStreamEncodes env' (st'_r.paySlots ep) 0 (prefPay_r ep ++ payMid_r ep)) ∧
        env' st'_r.allFProdWire = (env_r st_r.allFProdWire &&
          decide (TreeLeaf.evalPay L_sub_r v₀
            (prefixDemAssign (padDemAssign (T.d_vec gI) depth de_r) rem hrem_r)
            (supAssignOfMid N L_sub_r.payWidths payMid_r) = 1)))
    (hst : S1StateWF N nAll L st) (hm : EnvMatches nAll st.gs init env)
    (hrem : rem + 1 ≤ depth) (hn0 : n₀ ≤ nAll) (hnAll : n₀ + depth * s1StepHid P v₀ ≤ nAll)
    (hdem : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀)
    (hfw : falseW < nextW nAll st.gs) (hfv : env falseW = false)
    (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L) (hv_true : env st.allValidWire = true)
    (hwit : ∀ w, n₀ ≤ w → w < n₀ + (rem + 1) * s1StepHid P v₀ →
      env w = leafWitFn T P gI v₀ n₀ se_mid (rem + 1) v payOff
        (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)) w)
    (hv_val : ∀ e, bitsToNat ((st.vWires e).map env) = v e)
    (hso : bitsToNat (st.selOffWires.map env) = selOff)
    (hpo : ∀ e, bitsToNat ((st.payOffWires e).map env) = payOff e)
    (hsel_p : prefSel.length = selOff) (hpay_p : ∀ ep, (prefPay ep).length = payOff ep.1)
    (hss : SlotStreamEncodes env st.selSlots 0 prefSel)
    (hps : ∀ ep ∈ incSupEnds N v₀, SlotStreamEncodes env (st.paySlots ep) 0 (prefPay ep))
    (hsel_bd : selOff + (rem + 1) * P.s_max < 2 ^ L)
    (hpay_bd : ∀ e, payOff e + (rem + 1) * P.S_max < 2 ^ L)
    (hv_bd : ∀ e, v e + (rem + 1) * (P.s_max + P.S_max) < 2 ^ L)
    (hse_len : ∀ ep ∈ incSupEnds N v₀,
      payOff ep.1 + (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths
        ep.1 ≤ (se_mid ep).length)
    (de : DemAssign N a)
    (hde_src : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
      env (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1))
    (hde_dst : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
      env (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1)) :
    ∃ env',
      WireExt nAll st.gs init env
        (buildS1Loop T P gI v₀ a L n₀ nAll falseW rem
          (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st)).gs env' ∧
      env' (buildS1Loop T P gI v₀ a L n₀ nAll falseW rem
        (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st)).allValidWire = true ∧
      bitsToNat ((buildS1Loop T P gI v₀ a L n₀ nAll falseW rem
        (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st)).selOffWires.map env') =
        selOff + (TreeLeaf.step j sub :
          TreeLeaf (ratTemplateTree T gI (rem + 1) v)).selCode.length ∧
      (∀ e, bitsToNat (((buildS1Loop T P gI v₀ a L n₀ nAll falseW rem
        (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st)).payOffWires e).map env') =
        payOff e + (TreeLeaf.step j sub :
          TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths e) ∧
      SlotStreamEncodes env' (buildS1Loop T P gI v₀ a L n₀ nAll falseW rem
        (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st)).selSlots 0
        (prefSel ++ (TreeLeaf.step j sub :
          TreeLeaf (ratTemplateTree T gI (rem + 1) v)).selCode) ∧
      (∀ ep ∈ incSupEnds N v₀,
        SlotStreamEncodes env' ((buildS1Loop T P gI v₀ a L n₀ nAll falseW rem
          (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st)).paySlots ep) 0
          (prefPay ep ++ List.ofFn fun k : Fin ((TreeLeaf.step j sub :
            TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths ep.1) =>
            (se_mid ep).getD (payOff ep.1 + k.val) false)) ∧
      env' (buildS1Loop T P gI v₀ a L n₀ nAll falseW rem
        (buildS1Step T P gI v₀ a L n₀ nAll falseW rem st)).allFProdWire =
        (env st.allFProdWire &&
          decide (TreeLeaf.evalPay
            (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)) v₀
            (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) (rem + 1) hrem)
            (supAssignOfMid N (TreeLeaf.step j sub :
              TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths
              fun ep => List.ofFn fun k : Fin ((TreeLeaf.step j sub :
                TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths ep.1) =>
                (se_mid ep).getD (payOff ep.1 + k.val) false) = 1)) := by
  have hmul_s : (rem + 1) * P.s_max = rem * P.s_max + P.s_max := Nat.succ_mul _ _
  have hmul_S : (rem + 1) * P.S_max = rem * P.S_max + P.S_max := Nat.succ_mul _ _
  have hmul_tot : (rem + 1) * (P.s_max + P.S_max) =
      rem * (P.s_max + P.S_max) + (P.s_max + P.S_max) := Nat.succ_mul _ _
  obtain ⟨e1, hx1, hwf1, _, hval1_iff, hstep1⟩ :=
    buildS1Step_spec T P gI v₀ a L n₀ nAll falseW depth rem st hst hm hrem hn0 hnAll hdem
      hfw hfv hbsL hbSL v selOff payOff hv_val hso hpo
      (by omega) (fun e => by have := hpay_bd e; omega) (fun e => by have := hv_bd e; omega)
      de hde_src hde_dst
  let st1 := buildS1Step T P gI v₀ a L n₀ nAll falseW rem st
  have hn1 : nextW nAll st.gs ≤ nextW nAll st1.gs := Nat.add_le_add_left hx1.2.1 nAll
  let gE := ratTemplatePickGE T v
  have hj_eq : bitsToNat ((s1StepJWires P v₀ n₀ rem).map env) =
      (Fintype.equivFin (T.impl (gE, gI)).ι j).val := by
    rw [← leafWitFn_step_j T P gI v₀ n₀ se_mid rem v payOff j sub]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    have hlt1 : n₀ ≤ w := by
      dsimp only [s1StepJWires] at hw
      rw [List.mem_ofFn] at hw
      obtain ⟨k, rfl⟩ := hw
      omega
    have hlt2 : w < n₀ + (rem + 1) * s1StepHid P v₀ :=
      s1StepJWires_lt P v₀ (gs := []) (Nat.lt_succ_self rem) (le_refl _) w hw
    exact hwit w hlt1 hlt2
  have hj : bitsToNat ((s1StepJWires P v₀ n₀ rem).map env) <
      Fintype.card (T.impl (gE, gI)).ι := by
    rw [hj_eq]; exact Fin.isLt _
  have hj_dec : (Fintype.equivFin (T.impl (gE, gI)).ι).symm
      ⟨bitsToNat ((s1StepJWires P v₀ n₀ rem).map env), hj⟩ = j := by
    apply (Fintype.equivFin (T.impl (gE, gI)).ι).injective
    simp [hj_eq]
  have hv1_true : e1 st1.allValidWire = true := by
    refine hval1_iff.mpr ⟨hv_true, hj, fun ep hep m hm_lt hm_ge => ?_⟩
    rw [hj_dec] at hm_ge
    have hw_mem : (s1StepPayGuess P v₀ n₀ rem ep).getD m 0 ∈
        s1StepPayGuess P v₀ n₀ rem ep := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa [s1StepPayGuess_len] using hm_lt)]
      exact List.getElem_mem _
    have hlt1 : n₀ ≤ (s1StepPayGuess P v₀ n₀ rem ep).getD m 0 := by
      simp [s1StepPayGuess, List.getD_eq_getElem?_getD, hm_lt]; omega
    have hlt2 : (s1StepPayGuess P v₀ n₀ rem ep).getD m 0 < n₀ + (rem + 1) * s1StepHid P v₀ :=
      s1StepPayGuess_lt P v₀ (gs := []) hep (Nat.lt_succ_self rem) (le_refl _) _ hw_mem
    have hstep_w := hwit _ hlt1 hlt2
    have hpay_w := leafWitFn_step_pay T P gI v₀ n₀ se_mid rem v payOff j sub hep hm_lt
    rw [hstep_w, hpay_w, if_neg hm_ge]
  obtain ⟨hv_step, hsel_step, hpay_step, hslot_sel1, hslot_pay1, hfprod1⟩ := hstep1 hj
  rw [hj_dec] at hv_step hsel_step hpay_step hslot_sel1 hfprod1
  let s_step := T.s (gE, gI) j
  let code_step := T.code (gE, gI) j
  let S_step := (T.impl (gE, gI)).S j
  let v1 := fun e => v e + (S_step e + s_step)
  let selOff1 := selOff + s_step
  let payOff1 := fun e => payOff e + S_step e
  let prefSel1 := prefSel ++ code_step
  let payChunk1 : (N.E × Bool) → List Bool := fun ep =>
    List.ofFn fun k : Fin (S_step ep.1) =>
      env ((s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0)
  let prefPay1 : (N.E × Bool) → List Bool := fun ep => prefPay ep ++ payChunk1 ep
  have hs_le : s_step ≤ P.s_max := P.hs_max gE gI j
  have hS_le : ∀ e, S_step e ≤ P.S_max := P.hS_max gE gI j
  have hchunk_eq : ∀ ep ∈ incSupEnds N v₀, payChunk1 ep =
      List.ofFn fun k : Fin (S_step ep.1) => (se_mid ep).getD (payOff ep.1 + k.val) false := by
    intro ep hep
    dsimp only [payChunk1]
    congr 1
    funext k
    have hkm : k.val < P.S_max := lt_of_lt_of_le k.isLt (hS_le ep.1)
    have hlt1 : n₀ ≤ (s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0 := by
      simp [s1StepPayGuess, List.getD_eq_getElem?_getD, hkm]; omega
    have hlt2 : (s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0 <
        n₀ + (rem + 1) * s1StepHid P v₀ := by
      have hw_mem : (s1StepPayGuess P v₀ n₀ rem ep).getD k.val 0 ∈
          s1StepPayGuess P v₀ n₀ rem ep := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (by simpa [s1StepPayGuess_len] using hkm)]
        exact List.getElem_mem _
      exact s1StepPayGuess_lt P v₀ (gs := []) hep (Nat.lt_succ_self rem) (le_refl _) _ hw_mem
    have hstep_w := hwit _ hlt1 hlt2
    have hpay_w := leafWitFn_step_pay T P gI v₀ n₀ se_mid rem v payOff j sub hep hkm
    rw [hstep_w, hpay_w, if_pos k.isLt]
  have hsel1_s : SlotStreamEncodes e1 st1.selSlots 0 prefSel1 := by
    have hpref := slotStreamEncodes_mono_ext hx1 hst.hselSlots hss
    have htake : st.selSlots = st1.selSlots.take st.selSlots.length := by
      simp [st1, buildS1Step]
    have hpref' : SlotStreamEncodes e1 (st1.selSlots.take st.selSlots.length) 0 prefSel := by
      rwa [← htake]
    have hslot_sel1' : SlotStreamEncodes e1 (List.drop st.selSlots.length st1.selSlots)
        (0 + prefSel.length) code_step := by rwa [Nat.zero_add, hsel_p]
    simpa [List.take_append_drop] using slotStreamEncodes_append hpref' hslot_sel1'
  have hpay1_s : ∀ ep ∈ incSupEnds N v₀,
      SlotStreamEncodes e1 (st1.paySlots ep) 0 (prefPay1 ep) := fun ep hep => by
    have hpref := slotStreamEncodes_mono_ext hx1 (hst.hpaySlots ep) (hps ep hep)
    have htake : st.paySlots ep = (st1.paySlots ep).take (st.paySlots ep).length := by
      simp [st1, buildS1Step]
    have hpref' : SlotStreamEncodes e1 ((st1.paySlots ep).take (st.paySlots ep).length) 0
        (prefPay ep) := by rwa [← htake]
    have hslot_pay1' : SlotStreamEncodes e1
        (List.drop (st.paySlots ep).length (st1.paySlots ep))
        (0 + (prefPay ep).length) (payChunk1 ep) := by
      dsimp only [payChunk1, S_step]
      rw [Nat.zero_add, hpay_p ep]
      have hsub_p := hslot_pay1 ep hep
      dsimp only [st1, gE]
      rw [hj_dec] at hsub_p
      exact hsub_p
    simpa [List.take_append_drop] using slotStreamEncodes_append hpref' hslot_pay1'
  have hde_src1 : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
      e1 (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1) := by
    intro i hi k hk
    have hseg := segOff_add_lt a (incDemSrc N v₀) i k (incDemSrc_nodup N v₀)
      ((mem_incDemSrc N v₀ i).mpr hi) hk
    rw [hx1.2.2 _ (by dsimp only [demSrcOff, nextW]; omega)]
    exact hde_src i hi k hk
  have hde_dst1 : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
      e1 (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1) := by
    intro i hi k hk
    have hseg := segOff_add_lt a (incDemDst N v₀) i k (incDemDst_nodup N v₀)
      ((mem_incDemDst N v₀ i).mpr hi) hk
    rw [hx1.2.2 _ (by dsimp only [demDstOff, nextW]; omega)]
    exact hde_dst i hi k hk
  have hwit1 : ∀ w, n₀ ≤ w → w < n₀ + rem * s1StepHid P v₀ →
      e1 w = leafWitFn T P gI v₀ n₀ se_mid rem v1 payOff1 sub w := by
    intro w hw1 hw2
    have hlt_gs : w < nextW nAll st.gs := by
      have hmul := Nat.mul_le_mul_right (s1StepHid P v₀) (Nat.le_of_lt hrem)
      dsimp only [nextW]
      omega
    rw [hx1.2.2 w hlt_gs, hwit w hw1 (lt_of_lt_of_le hw2 (by rw [Nat.succ_mul]; omega)),
      leafWitFn_step_unfold]
    dsimp only
    rw [if_pos hw2]
  have hsel_bd1 : selOff1 + rem * P.s_max < 2 ^ L := by dsimp only [selOff1]; omega
  have hpay_bd1 : ∀ e, payOff1 e + rem * P.S_max < 2 ^ L := by
    intro e; dsimp only [payOff1]; have := hpay_bd e; have := hS_le e; omega
  have hv_bd1 : ∀ e, v1 e + rem * (P.s_max + P.S_max) < 2 ^ L := by
    intro e; dsimp only [v1]; have := hv_bd e; have := hs_le; have := hS_le e; omega
  have hse_len1 : ∀ ep ∈ incSupEnds N v₀,
      payOff1 ep.1 + sub.payWidths ep.1 ≤ (se_mid ep).length := fun ep hep => by
    have := hse_len ep hep
    dsimp only [TreeLeaf.payWidths] at this
    dsimp only [payOff1, S_step, gE]
    omega
  obtain ⟨e2, hx2, hv2, hsel2, hpay2, hss2, hps2, hfp2⟩ :=
    ih st1 v1 selOff1 payOff1 prefSel1 prefPay1 sub hwf1 hx1.1 (Nat.le_of_lt hrem) hn0 hnAll hdem
      (lt_of_lt_of_le hfw hn1) (by rw [hx1.2.2 _ hfw, hfv]) hbsL hbSL hv1_true hwit1
      hv_step hsel_step hpay_step
      (by simp [prefSel1, hsel_p, selOff1, code_step, s_step, T.hlen])
      (fun ep => by simp [prefPay1, hpay_p, payOff1, payChunk1])
      hsel1_s hpay1_s hsel_bd1 hpay_bd1 hv_bd1 hse_len1 de hde_src1 hde_dst1
  refine ⟨e2, wireExt_trans hx1 hx2, hv2, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [TreeLeaf.selCode]
    rw [hsel2, List.length_append, T.hlen]
    dsimp only [selOff1, s_step, gE]
    omega
  · intro e
    dsimp only [TreeLeaf.payWidths]
    rw [hpay2 e]
    dsimp only [payOff1, S_step, gE]
    omega
  · simpa [prefSel1, TreeLeaf.selCode, code_step, gE, List.append_assoc] using hss2
  · intro ep hep
    have hcat : payChunk1 ep ++
        (List.ofFn fun k : Fin (sub.payWidths ep.1) =>
          (se_mid ep).getD (payOff1 ep.1 + k.val) false) =
        List.ofFn fun k : Fin (S_step ep.1 + sub.payWidths ep.1) =>
          (se_mid ep).getD (payOff ep.1 + k.val) false := by
      rw [hchunk_eq ep hep]
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
        split_ifs with hlt
        · rfl
        · have : payOff1 ep.1 + (idx - S_step ep.1) = payOff ep.1 + idx := by
            dsimp only [payOff1]; omega
          rw [this]
    have hsub := hps2 ep hep
    dsimp only [prefPay1] at hsub
    rw [List.append_assoc, hcat] at hsub
    simpa [TreeLeaf.payWidths, S_step, gE] using hsub
  · rw [hfp2, hfprod1]
    have hpay_mid_eq : ∀ ep ∈ incSupEnds N v₀, payChunk1 ep ++
        (List.ofFn fun k : Fin (sub.payWidths ep.1) =>
          (se_mid ep).getD (payOff1 ep.1 + k.val) false) =
        List.ofFn fun k : Fin ((TreeLeaf.step j sub :
            TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths ep.1) =>
          (se_mid ep).getD (payOff ep.1 + k.val) false := by
      intro ep hep
      rw [hchunk_eq ep hep]
      apply List.ext_getElem
      · simp [TreeLeaf.payWidths, S_step, gE]
      · intro idx h1 h2
        simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
        split_ifs with hlt
        · rfl
        · have : payOff1 ep.1 + (idx - S_step ep.1) = payOff ep.1 + idx := by
            dsimp only [payOff1]; omega
          rw [this]
    let payMidSub := fun ep : N.E × Bool =>
      List.ofFn fun k : Fin (sub.payWidths ep.1) =>
        (se_mid ep).getD (payOff1 ep.1 + k.val) false
    have hmid_eq := evalPay_step_mid_eq gI v₀ hrem de j sub payChunk1 payMidSub
      (fun ep _ => by dsimp only [payChunk1, S_step, gE]; simp)
      (fun ep _ => by dsimp only [payMidSub]; simp)
    have hde_match :
        ((T.impl (gE, gI)).F j v₀
          (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
            de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
           fun i k => if h : rem * T.d_vec gI i + k.val < a i then
            de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
          (fun e =>
            (fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, false)).getD k.val 0)
              then 1 else 0,
             fun k => if env ((s1StepPayGuess P v₀ n₀ rem (e, true)).getD k.val 0)
              then 1 else 0))) =
        ((T.impl (gE, gI)).F j v₀
          (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
            de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
           fun i k => if h : rem * T.d_vec gI i + k.val < a i then
            de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
          (supAssignOfMid N S_step payChunk1)) := by
      apply (T.impl (gE, gI)).localSup
      · intro e _; funext k; simp [supAssignOfMid, payChunk1]
      · intro e _; funext k; simp [supAssignOfMid, payChunk1]
    have hmid_match' :
        TreeLeaf.evalPay
          (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)) v₀
          (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) (rem + 1) hrem)
          (supAssignOfMid N
            (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths
            fun ep => List.ofFn fun k : Fin ((TreeLeaf.step j sub :
              TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths ep.1) =>
              (se_mid ep).getD (payOff ep.1 + k.val) false) =
        TreeLeaf.evalPay
          (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)) v₀
          (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) (rem + 1) hrem)
          (supAssignOfMid N
            (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths
            fun ep => payChunk1 ep ++ payMidSub ep) := by
      apply TreeLeaf.evalPay_localSup
      · intro e he
        funext k
        dsimp only [supAssignOfMid, payMidSub]
        simp only [hpay_mid_eq (e, false) ((mem_incSupEnds N v₀ (e, false)).mpr (Or.inl ⟨rfl, he⟩))]
      · intro e he
        funext k
        dsimp only [supAssignOfMid, payMidSub]
        simp only [hpay_mid_eq (e, true) ((mem_incSupEnds N v₀ (e, true)).mpr (Or.inr ⟨rfl, he⟩))]
    have hL_eval :
        (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)).evalPay v₀
          (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) (rem + 1) hrem)
          (supAssignOfMid N
            (TreeLeaf.step j sub : TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths
            fun ep => List.ofFn fun k : Fin ((TreeLeaf.step j sub :
              TreeLeaf (ratTemplateTree T gI (rem + 1) v)).payWidths ep.1) =>
              (se_mid ep).getD (payOff ep.1 + k.val) false) =
        (T.impl (ratTemplatePickGE T v, gI)).F j v₀
          (fun i k => if h : rem * T.d_vec gI i + k.val < a i then
            de.1 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0,
           fun i k => if h : rem * T.d_vec gI i + k.val < a i then
            de.2 i ⟨rem * T.d_vec gI i + k.val, h⟩ else 0)
          (supAssignOfMid N ((T.impl (ratTemplatePickGE T v, gI)).S j) payChunk1) *
        sub.evalPay v₀
          (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) rem (Nat.le_of_lt hrem))
          (supAssignOfMid N sub.payWidths payMidSub) :=
      hmid_match'.trans hmid_eq
    dsimp only [payMidSub] at hL_eval
    dsimp only [gE, S_step, payChunk1] at hde_match
    rw [hL_eval, ← hde_match]
    generalize ((T.impl (ratTemplatePickGE T v, gI)).F j v₀ _ _) = fVal
    generalize (sub.evalPay v₀ _ _) = lVal
    cases env st.allFProdWire <;> fin_cases fVal <;> fin_cases lVal <;> rfl

private lemma buildS1Loop_complete {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth : ℕ) (se_mid : (N.E × Bool) → List Bool) :
    ∀ (rem : ℕ) (st : S1LoopState N) {init : List Bool} {env : ℕ → Bool}
      (v : N.E → ℕ) (selOff : ℕ) (payOff : N.E → ℕ)
      (prefSel : List Bool) (prefPay : (N.E × Bool) → List Bool)
      (L_sub : TreeLeaf (ratTemplateTree T gI rem v)),
      S1StateWF N nAll L st → EnvMatches nAll st.gs init env →
      (hrem : rem ≤ depth) → n₀ ≤ nAll → n₀ + depth * s1StepHid P v₀ ≤ nAll →
      segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ →
      falseW < nextW nAll st.gs → env falseW = false → P.b_s ≤ L → P.b_S ≤ L →
      env st.allValidWire = true →
      (∀ w, n₀ ≤ w → w < n₀ + rem * s1StepHid P v₀ →
        env w = leafWitFn T P gI v₀ n₀ se_mid rem v payOff L_sub w) →
      (∀ e, bitsToNat ((st.vWires e).map env) = v e) →
      bitsToNat (st.selOffWires.map env) = selOff →
      (∀ e, bitsToNat ((st.payOffWires e).map env) = payOff e) →
      prefSel.length = selOff →
      (∀ ep, (prefPay ep).length = payOff ep.1) →
      SlotStreamEncodes env st.selSlots 0 prefSel →
      (∀ ep ∈ incSupEnds N v₀, SlotStreamEncodes env (st.paySlots ep) 0 (prefPay ep)) →
      selOff + rem * P.s_max < 2 ^ L →
      (∀ e, payOff e + rem * P.S_max < 2 ^ L) →
      (∀ e, v e + rem * (P.s_max + P.S_max) < 2 ^ L) →
      (∀ ep ∈ incSupEnds N v₀, payOff ep.1 + L_sub.payWidths ep.1 ≤ (se_mid ep).length) →
      ∀ (de : DemAssign N a)
        (_hde_src : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
          env (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1))
        (_hde_dst : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
          env (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1)),
      let st' := buildS1Loop T P gI v₀ a L n₀ nAll falseW rem st
      let payMid := fun ep : N.E × Bool =>
        (List.ofFn fun k : Fin (L_sub.payWidths ep.1) =>
          (se_mid ep).getD (payOff ep.1 + k.val) false)
      ∃ env', WireExt nAll st.gs init env st'.gs env' ∧
        env' st'.allValidWire = true ∧
        bitsToNat (st'.selOffWires.map env') = selOff + L_sub.selCode.length ∧
        (∀ e, bitsToNat ((st'.payOffWires e).map env') = payOff e + L_sub.payWidths e) ∧
        SlotStreamEncodes env' st'.selSlots 0 (prefSel ++ L_sub.selCode) ∧
        (∀ ep ∈ incSupEnds N v₀,
          SlotStreamEncodes env' (st'.paySlots ep) 0 (prefPay ep ++ payMid ep)) ∧
        env' st'.allFProdWire = (env st.allFProdWire &&
          decide (TreeLeaf.evalPay L_sub v₀
            (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) rem hrem)
            (supAssignOfMid N L_sub.payWidths payMid) = 1))
  | 0, st, _, env, _, _, _, _, _, TreeLeaf.leaf, _, hm, _, _, _, _, _, _, _, _, hv,
      _, _, hso, hpo, _, _, hss, hps, _, _, _, _, _, _, _ => by
    refine ⟨env, wireExt_refl hm, hv, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [buildS1Loop, TreeLeaf.selCode] using hso
    · intro e; simpa [buildS1Loop, TreeLeaf.payWidths] using hpo e
    · simpa [buildS1Loop, TreeLeaf.selCode] using hss
    · intro ep hep; simpa [buildS1Loop, TreeLeaf.payWidths] using hps ep hep
    · simp [buildS1Loop, TreeLeaf.evalPay]
  | rem + 1, st, _, _, v, selOff, payOff, prefSel, prefPay, L_sub,
      hst, hm, hrem, hn0, hnAll, hdem, hfw, hfv, hbsL, hbSL, hv_true, hwit,
      hv_val, hso, hpo, hsel_p, hpay_p, hss, hps, hsel_bd, hpay_bd, hv_bd, hse_len,
      de, hde_src, hde_dst => by
      dsimp only [buildS1Loop]
      cases L_sub with
      | step j sub =>
        exact buildS1Loop_complete_step T P gI v₀ a L n₀ nAll falseW depth se_mid rem st
          v selOff payOff prefSel prefPay j sub
          (buildS1Loop_complete T P gI v₀ a L n₀ nAll falseW depth se_mid rem)
          hst hm hrem hn0 hnAll hdem hfw hfv hbsL hbSL hv_true hwit
          hv_val hso hpo hsel_p hpay_p hss hps hsel_bd hpay_bd hv_bd hse_len
          de hde_src hde_dst

/-! ##### Part 2B-2: Prefix+length lemmas, final S1 checker, `buildS1LeafCircuit`, `(16)`/`(17)` -/

private lemma mkEq1_prefix_len (n₀ : ℕ) (gs : List TermGate) (a b : ℕ) :
    gs <+: (mkEq1 n₀ gs a b).1 ∧ (mkEq1 n₀ gs a b).1.length = gs.length + 1 :=
  ⟨⟨[⟨a, b, fun x y => x == y⟩], rfl⟩, by simp [mkEq1, emitGate]⟩

private lemma mkMux1_prefix_len (n₀ : ℕ) (gs : List TermGate) (sel t f : ℕ) :
    gs <+: (mkMux1 n₀ gs sel t f).1 ∧ (mkMux1 n₀ gs sel t f).1.length = gs.length + 4 := by
  dsimp only [mkMux1]
  refine ⟨(mkAnd_prefix n₀ gs sel t).trans ((mkNot_prefix n₀ _ sel).trans
    ((mkAnd_prefix n₀ _ _ f).trans (mkOr_prefix n₀ _ _ _))), ?_⟩
  simp [mkAnd, mkNot, mkOr, emitGate]

private lemma muxVecWires_prefix_len (n₀ : ℕ) (gs : List TermGate) (sel : ℕ)
    (ts fs : List ℕ) :
    gs <+: (muxVecWires n₀ gs sel ts fs).1 ∧
      (muxVecWires n₀ gs sel ts fs).1.length ≤ gs.length + 4 * ts.length := by
  induction ts generalizing gs fs with
  | nil => exact ⟨List.prefix_refl gs, by simp [muxVecWires]⟩
  | cons t ts ih =>
    cases fs with
    | nil => exact ⟨List.prefix_refl gs, by simp [muxVecWires]⟩
    | cons f fs =>
      dsimp only [muxVecWires]
      have h1 := mkMux1_prefix_len n₀ gs sel t f
      have h2 := ih (mkMux1 n₀ gs sel t f).1 fs
      refine ⟨h1.1.trans h2.1, ?_⟩
      simp only [List.length_cons]
      omega

private lemma eqVecAux_prefix_len (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (gs : List TermGate),
      gs <+: (eqVecAux n₀ gs xs ys).1 ∧
        (eqVecAux n₀ gs xs ys).1.length ≤ gs.length + xs.length
  | [], _, gs => ⟨List.prefix_refl gs, by simp [eqVecAux]⟩
  | _ :: _, [], gs => ⟨List.prefix_refl gs, by simp [eqVecAux]⟩
  | x :: xs, y :: ys, gs => by
    dsimp only [eqVecAux]
    have h1 := mkEq1_prefix_len n₀ gs x y
    have h2 := eqVecAux_prefix_len n₀ xs ys (mkEq1 n₀ gs x y).1
    refine ⟨h1.1.trans h2.1, ?_⟩
    simp only [List.length_cons]
    omega

private lemma allAndList_prefix_len (nAll : ℕ) :
    ∀ (ws : List ℕ) (gs : List TermGate) (acc : ℕ),
      gs <+: (allAndList nAll gs acc ws).1 ∧
        (allAndList nAll gs acc ws).1.length = gs.length + ws.length
  | [], gs, acc => ⟨List.prefix_refl gs, by simp [allAndList]⟩
  | w :: ws, gs, acc => by
    dsimp only [allAndList]
    have h1 := mkAnd_prefix nAll gs acc w
    have hlen1 : (mkAnd nAll gs acc w).1.length = gs.length + 1 := by simp [mkAnd, emitGate]
    have h2 := allAndList_prefix_len nAll ws (mkAnd nAll gs acc w).1 (mkAnd nAll gs acc w).2
    refine ⟨h1.trans h2.1, ?_⟩
    simp only [List.length_cons]
    omega

private lemma eqVecAllOK_prefix_len (nAll : ℕ) (gs : List TermGate) (xs ys : List ℕ) :
    gs <+: (eqVecAllOK nAll gs xs ys).1 ∧
      (eqVecAllOK nAll gs xs ys).1.length ≤ gs.length + 1 + 2 * xs.length := by
  dsimp only [eqVecAllOK]
  have hT := mkConst_prefix nAll gs true
  have hT_len : (mkConst nAll gs true).1.length = gs.length + 1 := by simp [mkConst, emitGate]
  have hEq := eqVecAux_prefix_len nAll xs ys (mkConst nAll gs true).1
  have hEq_len : ∀ xs ys g, (eqVecAux nAll g xs ys).2.length ≤ xs.length := by
    intro xs; induction xs with
    | nil => intro ys g; simp [eqVecAux]
    | cons x xs ih =>
      intro ys g; cases ys with
      | nil => simp [eqVecAux]
      | cons y ys =>
        dsimp only [eqVecAux]
        have := ih ys (mkEq1 nAll g x y).1
        simp only [List.length_cons]
        omega
  have hAnd := allAndList_prefix_len nAll
    (eqVecAux nAll (mkConst nAll gs true).1 xs ys).2
    (eqVecAux nAll (mkConst nAll gs true).1 xs ys).1 (mkConst nAll gs true).2
  have hEq_l := hEq.2
  have hEq_l2 := hEq_len xs ys (mkConst nAll gs true).1
  have hAnd_l := hAnd.2
  refine ⟨hT.trans (hEq.1.trans hAnd.1), ?_⟩
  omega

private lemma constNatWires_len_le_exact (n₀ : ℕ) (gs : List TermGate) (b val : ℕ) :
    (constNatWires n₀ gs b val).1.length = gs.length + b :=
  (constNatWires_len_eq n₀ gs b val).1

private lemma radixSlotSwitch_prefix_len (n₀ : ℕ) (gs : List TermGate)
    (sA sB : CompactSlot) (ℓ : ℕ) (wantTrue : Bool) :
    gs <+: (radixSlotSwitch n₀ gs sA sB ℓ wantTrue).1 ∧
      (radixSlotSwitch n₀ gs sA sB ℓ wantTrue).1.length ≤
        gs.length + 4 * sA.dest.length + 9 := by
  dsimp only [radixSlotSwitch]
  set bA := sA.dest.getD ℓ 0
  set bB := sB.dest.getD ℓ 0
  have hp1 : gs <+: (if wantTrue then (gs, bA) else mkNot n₀ gs bA).1 ∧
      (if wantTrue then (gs, bA) else mkNot n₀ gs bA).1.length ≤ gs.length + 1 := by
    by_cases hw : wantTrue
    · simp [hw]
    · simp [hw, mkNot, emitGate]
  let rBitA := if wantTrue then (gs, bA) else mkNot n₀ gs bA
  have hp2 : rBitA.1 <+: (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).1 ∧
      (if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB).1.length ≤
        rBitA.1.length + 1 := by
    by_cases hw : wantTrue
    · simp [hw]
    · simp [hw, mkNot, emitGate]
  let rBitB := if wantTrue then (rBitA.1, bB) else mkNot n₀ rBitA.1 bB
  have hp3 := mkAnd_prefix n₀ rBitB.1 sA.act rBitA.2
  let rCondA := mkAnd n₀ rBitB.1 sA.act rBitA.2
  have hl3 : rCondA.1.length = rBitB.1.length + 1 := by simp [rCondA, mkAnd, emitGate]
  have hp4 := mkAnd_prefix n₀ rCondA.1 sB.act rBitB.2
  let rCondB := mkAnd n₀ rCondA.1 sB.act rBitB.2
  have hl4 : rCondB.1.length = rCondA.1.length + 1 := by simp [rCondB, mkAnd, emitGate]
  have hp5 := mkOr_prefix n₀ rCondB.1 rCondA.2 rCondB.2
  let rAct := mkOr n₀ rCondB.1 rCondA.2 rCondB.2
  have hl5 : rAct.1.length = rCondB.1.length + 1 := by simp [rAct, mkOr, emitGate]
  have hp6 := muxVecWires_prefix_len n₀ rAct.1 rCondA.2 sA.dest sB.dest
  let rDest := muxVecWires n₀ rAct.1 rCondA.2 sA.dest sB.dest
  have hp7 := mkMux1_prefix_len n₀ rDest.1 rCondA.2 sA.val sB.val
  have hl6 := hp6.2
  have hl7 := hp7.2
  have hl1 := hp1.2
  have hl2 := hp2.2
  dsimp only [rBitA, rBitB, rCondA, rCondB, rAct, rDest] at hl1 hl2 hl3 hl4 hl5 hl6 hl7 ⊢
  refine ⟨hp1.1.trans (hp2.1.trans (hp3.trans (hp4.trans (hp5.trans
    (hp6.1.trans hp7.1))))), ?_⟩
  omega

private lemma radixStageLoop_prefix_len (n₀ ℓ L : ℕ) (slots : List CompactSlot)
    (hslots : ∀ s ∈ slots, s.dest.length = L) :
    ∀ (js : List ℕ) (gs : List TermGate),
      (∀ j ∈ js, j < slots.length) →
      gs <+: (radixStageLoop n₀ ℓ slots js gs).1 ∧
        (radixStageLoop n₀ ℓ slots js gs).1.length ≤ gs.length + js.length * (4 * L + 9)
  | [], gs, _ => ⟨List.prefix_refl gs, by simp [radixStageLoop]⟩
  | j :: js, gs, hjs => by
    have hj : j < slots.length := hjs j List.mem_cons_self
    dsimp only [radixStageLoop]
    have hp1 := radixSlotSwitch_prefix_len n₀ gs
      (slots.getD j ⟨0, [], 0⟩) (slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩) ℓ
      (decide ((j / 2 ^ ℓ) % 2 = 1))
    have hlen_sA : (slots.getD j ⟨0, [], 0⟩).dest.length = L := by
      simp only [List.getD, List.getElem?_eq_getElem hj]
      exact hslots _ (List.getElem_mem _)
    have hrec := radixStageLoop_prefix_len n₀ ℓ L slots hslots js
      (radixSlotSwitch n₀ gs (slots.getD j ⟨0, [], 0⟩)
        (slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩) ℓ (decide ((j / 2 ^ ℓ) % 2 = 1))).1
      (fun u hu => hjs u (List.mem_cons_of_mem _ hu))
    refine ⟨hp1.1.trans hrec.1, ?_⟩
    simp only [List.length_cons]
    have hmul : (js.length + 1) * (4 * L + 9) = js.length * (4 * L + 9) + (4 * L + 9) := by
      ring
    have h1 := hp1.2
    have h2 := hrec.2
    omega

private lemma radixStageLoop_out_len_dest (n₀ ℓ L : ℕ) (slots : List CompactSlot)
    (hslots : ∀ s ∈ slots, s.dest.length = L) :
    ∀ (js : List ℕ) (gs : List TermGate),
      (∀ j ∈ js, j < slots.length ∧ radixPartner ℓ j < slots.length) →
      (radixStageLoop n₀ ℓ slots js gs).2.length = js.length ∧
        ∀ s ∈ (radixStageLoop n₀ ℓ slots js gs).2, s.dest.length = L
  | [], gs, _ => ⟨by simp [radixStageLoop], fun _ h => by simp [radixStageLoop] at h⟩
  | j :: js, gs, hjs => by
    have hj := hjs j List.mem_cons_self
    dsimp only [radixStageLoop]
    have hrec := radixStageLoop_out_len_dest n₀ ℓ L slots hslots js
      (radixSlotSwitch n₀ gs (slots.getD j ⟨0, [], 0⟩)
        (slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩) ℓ (decide ((j / 2 ^ ℓ) % 2 = 1))).1
      (fun u hu => hjs u (List.mem_cons_of_mem _ hu))
    refine ⟨by rw [List.length_cons, hrec.1, List.length_cons], fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hmem
    · dsimp only [radixSlotSwitch]
      rw [muxVecWires_out_length]
      have hA_len : (slots.getD j ⟨0, [], 0⟩).dest.length = L := by
        simp only [List.getD, List.getElem?_eq_getElem hj.1]
        exact hslots _ (List.getElem_mem _)
      have hB_len : (slots.getD (radixPartner ℓ j) ⟨0, [], 0⟩).dest.length = L := by
        simp only [List.getD, List.getElem?_eq_getElem hj.2]
        exact hslots _ (List.getElem_mem _)
      rw [hA_len, hB_len, min_self]
    · exact hrec.2 s hmem

private lemma radixCompactRec_prefix_len (n₀ L : ℕ) :
    ∀ (rem ℓ : ℕ) (gs : List TermGate) (slots : List CompactSlot),
      ℓ + rem ≤ L → slots.length = 2 ^ L → (∀ s ∈ slots, s.dest.length = L) →
      gs <+: (radixCompactRec n₀ L rem ℓ gs slots).1 ∧
        (radixCompactRec n₀ L rem ℓ gs slots).1.length ≤
          gs.length + rem * (2 ^ L * (4 * L + 9))
  | 0, _, gs, _, _, _, _ => ⟨List.prefix_refl gs, by simp [radixCompactRec]⟩
  | rem + 1, ℓ, gs, slots, hrem, hlen, hs => by
    dsimp only [radixCompactRec]
    have hsl := radixStageLoop_prefix_len n₀ ℓ L slots hs (List.range (2 ^ L)) gs
      (fun u hu => by rw [List.mem_range] at hu; omega)
    let r := radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs
    have hr_info := radixStageLoop_out_len_dest n₀ ℓ L slots hs (List.range (2 ^ L)) gs
      (fun u hu => by
        rw [List.mem_range] at hu
        exact ⟨by omega, hlen ▸ radixPartner_lt (by omega) hu⟩)
    have hr_len : r.2.length = 2 ^ L := by rw [hr_info.1, List.length_range]
    have hrec := radixCompactRec_prefix_len n₀ L rem (ℓ + 1) r.1 r.2
      (by omega) hr_len hr_info.2
    refine ⟨hsl.1.trans hrec.1, ?_⟩
    rw [List.length_range] at hsl
    have hmul : (rem + 1) * (2 ^ L * (4 * L + 9)) =
        2 ^ L * (4 * L + 9) + rem * (2 ^ L * (4 * L + 9)) := by ring
    have h1 := hsl.2
    have h2 : (radixCompactRec n₀ L rem (ℓ + 1)
        (radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs).1
        (radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs).2).1.length ≤
        (radixStageLoop n₀ ℓ slots (List.range (2 ^ L)) gs).1.length +
          rem * (2 ^ L * (4 * L + 9)) := hrec.2
    omega

private lemma buildZeroSlots_prefix_len (n₀ L : ℕ) :
    ∀ (m : ℕ) (gs : List TermGate),
      gs <+: (buildZeroSlots n₀ L m gs).1 ∧
        (buildZeroSlots n₀ L m gs).1.length = gs.length + m * (L + 1) ∧
        (buildZeroSlots n₀ L m gs).2.length = m
  | 0, gs => ⟨List.prefix_refl gs, by simp [buildZeroSlots], by simp [buildZeroSlots]⟩
  | m + 1, gs => by
    dsimp only [buildZeroSlots]
    have hrec := buildZeroSlots_prefix_len n₀ L m gs
    set r1 := buildZeroSlots n₀ L m gs
    have hF := mkConst_prefix n₀ r1.1 false
    have hFl : (mkConst n₀ r1.1 false).1.length = r1.1.length + 1 := by simp [mkConst, emitGate]
    have hC := constNatWires_prefix n₀ L 0 (mkConst n₀ r1.1 false).1
    have hCl := constNatWires_len_eq n₀ (mkConst n₀ r1.1 false).1 L 0
    refine ⟨hrec.1.trans (hF.trans hC), ?_, ?_⟩
    · rw [hCl.1, hFl, hrec.2.1]; ring
    · simp [hrec.2.2]

private lemma checkCompactSlots_prefix_len (n₀ : ℕ) (outSlots : List CompactSlot)
    (targetWires : List ℕ) :
    ∀ (u : ℕ) (gs : List TermGate),
      gs <+: (checkCompactSlots n₀ outSlots targetWires u gs).1 ∧
        (checkCompactSlots n₀ outSlots targetWires u gs).1.length = gs.length + 2 * u
  | 0, gs => ⟨List.prefix_refl gs, by simp [checkCompactSlots]⟩
  | u + 1, gs => by
    dsimp only [checkCompactSlots]
    have hrec := checkCompactSlots_prefix_len n₀ outSlots targetWires u gs
    set sub := checkCompactSlots n₀ outSlots targetWires u gs
    let sU := outSlots.getD u ⟨0, [], 0⟩
    let tU := targetWires.getD u 0
    have hEq1 := mkEq1_prefix_len n₀ sub.1 sU.val tU
    have hAnd := mkAnd_prefix n₀ (mkEq1 n₀ sub.1 sU.val tU).1 sU.act
      (mkEq1 n₀ sub.1 sU.val tU).2
    have hAndl : (mkAnd n₀ (mkEq1 n₀ sub.1 sU.val tU).1 sU.act
        (mkEq1 n₀ sub.1 sU.val tU).2).1.length =
        (mkEq1 n₀ sub.1 sU.val tU).1.length + 1 := by simp [mkAnd, emitGate]
    refine ⟨hrec.1.trans (hEq1.1.trans hAnd), ?_⟩
    rw [hAndl, hEq1.2, hrec.2]; ring

private lemma andWireList_prefix_len (n₀ : ℕ) :
    ∀ (ws : List ℕ) (gs : List TermGate),
      gs <+: (andWireList n₀ gs ws).1 ∧
        (andWireList n₀ gs ws).1.length ≤ gs.length + ws.length + 1
  | [], gs => ⟨mkConst_prefix n₀ gs true, by simp [andWireList, mkConst, emitGate]⟩
  | [w], gs => ⟨List.prefix_refl gs, by dsimp only [andWireList]; omega⟩
  | _ :: w2 :: ws2, gs => by
    dsimp only [andWireList]
    have hsub := andWireList_prefix_len n₀ (w2 :: ws2) gs
    have hsub_l := hsub.2
    refine ⟨hsub.1.trans (mkAnd_prefix n₀ _ _ _), ?_⟩
    simp only [mkAnd, emitGate, List.length_append, List.length_cons, List.length_nil] at hsub_l ⊢
    omega

private lemma eqVecAux_out_len (n₀ : ℕ) :
    ∀ (xs ys : List ℕ) (gs : List TermGate), (eqVecAux n₀ gs xs ys).2.length ≤ xs.length
  | [], _, _ => by simp [eqVecAux]
  | _ :: _, [], _ => by simp [eqVecAux]
  | x :: xs, y :: ys, gs => by
    dsimp only [eqVecAux]
    have := eqVecAux_out_len n₀ xs ys (mkEq1 n₀ gs x y).1
    simp only [List.length_cons]
    omega

private lemma eqVecWires_prefix_len (n₀ : ℕ) (gs : List TermGate) (xs ys : List ℕ) :
    gs <+: (eqVecWires n₀ gs xs ys).1 ∧
      (eqVecWires n₀ gs xs ys).1.length ≤ gs.length + 2 * xs.length + 1 := by
  dsimp only [eqVecWires]
  have h1 := eqVecAux_prefix_len n₀ xs ys gs
  have h1_len := eqVecAux_out_len n₀ xs ys gs
  have h2 := andWireList_prefix_len n₀ (eqVecAux n₀ gs xs ys).2 (eqVecAux n₀ gs xs ys).1
  refine ⟨h1.1.trans h2.1, ?_⟩
  omega

private lemma checkCompactSlots_out_len (n₀ : ℕ) (outSlots : List CompactSlot)
    (targetWires : List ℕ) :
    ∀ (u : ℕ) (gs : List TermGate),
      (checkCompactSlots n₀ outSlots targetWires u gs).2.length = u
  | 0, _ => rfl
  | u + 1, gs => by
    dsimp only [checkCompactSlots]
    rw [List.length_append, List.length_singleton,
      checkCompactSlots_out_len n₀ outSlots targetWires u gs]

private lemma compactCheckStream_prefix_len (n₀ L targetLen : ℕ) (gs : List TermGate)
    (slots : List CompactSlot) (finalOff targetWires : List ℕ)
    (hwf : GatesWF n₀ gs) (h0 : 0 < nextW n₀ gs)
    (hslots_le : slots.length ≤ 2 ^ L) (hfin : finalOff.length = L)
    (hslots_d : ∀ s ∈ slots, s.dest.length = L) :
    let res := compactCheckStream n₀ L targetLen gs slots finalOff targetWires
    gs <+: res.1 ∧
      res.1.length ≤ gs.length + (2 ^ L - slots.length) * (L + 1) +
        L * (2 ^ L * (4 * L + 9)) + L + (2 * L + 1) + 3 * targetLen + 2 := by
  dsimp only [compactCheckStream]
  have hPad_w := buildZeroSlots_wf_out n₀ L (2 ^ L - slots.length) gs hwf h0
  have hPad := buildZeroSlots_prefix_len n₀ L (2 ^ L - slots.length) gs
  set rPad := buildZeroSlots n₀ L (2 ^ L - slots.length) gs
  set padded := (slots ++ rPad.2).take (2 ^ L)
  have hpad_len : padded.length = 2 ^ L := by
    dsimp only [padded]
    rw [List.length_take, List.length_append, hPad.2.2, min_eq_left]
    omega
  have hpad_d : ∀ s ∈ padded, s.dest.length = L := by
    intro s hs
    rcases List.mem_append.mp (List.mem_of_mem_take hs) with h1 | h2
    · exact hslots_d s h1
    · exact (hPad_w.2.2 s h2).2.1
  have hRc := radixCompactRec_prefix_len n₀ L L 0 rPad.1 padded (by omega) hpad_len hpad_d
  set rRc := radixCompact n₀ L rPad.1 padded
  have hT_p := constNatWires_prefix n₀ L targetLen rRc.1
  have hT_l := constNatWires_len_eq n₀ rRc.1 L targetLen
  set rT := constNatWires n₀ rRc.1 L targetLen
  have hEq := eqVecWires_prefix_len n₀ rT.1 finalOff rT.2
  set rEq := eqVecWires n₀ rT.1 finalOff rT.2
  have hEq_le : rEq.1.length ≤ rT.1.length + 2 * finalOff.length + 1 := hEq.2
  have hChk := checkCompactSlots_prefix_len n₀ rRc.2 targetWires targetLen rEq.1
  set rChk := checkCompactSlots n₀ rRc.2 targetWires targetLen rEq.1
  have hAll := andWireList_prefix_len n₀ rChk.2 rChk.1
  set rAll := andWireList n₀ rChk.1 rChk.2
  have hAnd := mkAnd_prefix n₀ rAll.1 rEq.2 rAll.2
  have hAnd_len : (mkAnd n₀ rAll.1 rEq.2 rAll.2).1.length = rAll.1.length + 1 := by
    simp [mkAnd, emitGate]
  have hChk_len : rChk.2.length = targetLen :=
    checkCompactSlots_out_len n₀ rRc.2 targetWires targetLen rEq.1
  refine ⟨hPad.1.trans (hRc.1.trans (hT_p.trans (hEq.1.trans (hChk.1.trans
    (hAll.1.trans hAnd))))), ?_⟩
  have hPad_l : rPad.1.length = gs.length + (2 ^ L - slots.length) * (L + 1) := hPad.2.1
  have hRc_l : rRc.1.length ≤ rPad.1.length + L * (2 ^ L * (4 * L + 9)) := hRc.2
  have hT_ll : rT.1.length = rRc.1.length + L := hT_l.1
  have hChk_l : rChk.1.length = rEq.1.length + 2 * targetLen := hChk.2
  have hAll_l : rAll.1.length ≤ rChk.1.length + targetLen + 1 := by
    have h := hAll.2
    rwa [checkCompactSlots_out_len] at h
  have hAnd_len : (mkAnd n₀ rAll.1 rEq.2 rAll.2).1.length = rAll.1.length + 1 := by
    simp [mkAnd, emitGate]
  rw [hfin] at hEq_le
  change (mkAnd n₀ rAll.1 rEq.2 rAll.2).1.length ≤ gs.length + (2 ^ L - slots.length) * (L + 1) +
    L * (2 ^ L * (4 * L + 9)) + L + (2 * L + 1) + 3 * targetLen + 2
  omega

private lemma envMatches_congr_lt {n₀ : ℕ} {gs : List TermGate} {init : List Bool}
    {e₁ e₂ : ℕ → Bool} (h1 : EnvMatches n₀ gs init e₁) (h2 : EnvMatches n₀ gs init e₂) :
    ∀ w < nextW n₀ gs, e₁ w = e₂ w := fun w hw => by
  rw [← h1.2 w hw, ← h2.2 w hw]

private lemma list_bool_eq_of_bitsToNat_eq :
    ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, hlen, hval => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [bitsToNat] at hval
    have hhead : a = b := by
      have hm := congrArg (· % 2) hval
      cases a <;> cases b <;> simp at hm <;> rfl
    subst hhead
    have hdiv : bitsToNat as = bitsToNat bs := by
      cases a <;> simp at hval <;> omega
    rw [list_bool_eq_of_bitsToNat_eq as bs hlen hdiv]

private noncomputable def incRepSupEnd (N : WireNetworkSpec) (v₀ : N.V) : N.E × Bool :=
  let e := (N.every_vertex_has_edge v₀).choose
  if N.supSrc e = v₀ then (e, false) else (e, true)

private lemma incRepSupEnd_mem (N : WireNetworkSpec) (v₀ : N.V) :
    incRepSupEnd N v₀ ∈ incSupEnds N v₀ := by
  dsimp only [incRepSupEnd]
  have hspec := (N.every_vertex_has_edge v₀).choose_spec
  by_cases hs : N.supSrc (N.every_vertex_has_edge v₀).choose = v₀
  · rw [if_pos hs, mem_incSupEnds]
    exact Or.inl ⟨rfl, hs⟩
  · rw [if_neg hs, mem_incSupEnds]
    exact Or.inr ⟨rfl, Or.resolve_left hspec hs⟩

private noncomputable def selTargetWires (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) : List ℕ :=
  List.ofFn fun k : Fin ι.1 => supEndOff N v₀ a ι (incRepSupEnd N v₀) + k.val

private noncomputable def epSelWires (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (ep : N.E × Bool) : List ℕ :=
  List.ofFn fun k : Fin ι.1 => supEndOff N v₀ a ι ep + k.val

private noncomputable def payTargetWires (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (ep : N.E × Bool) : List ℕ :=
  List.ofFn fun k : Fin (ι.2 ep.1) => supEndOff N v₀ a ι ep + ι.1 + k.val

private lemma selTargetWires_len (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) : (selTargetWires N v₀ a ι).length = ι.1 := by
  simp [selTargetWires]

private lemma epSelWires_len (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (ep : N.E × Bool) : (epSelWires N v₀ a ι ep).length = ι.1 := by
  simp [epSelWires]

private lemma payTargetWires_len (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (ep : N.E × Bool) :
    (payTargetWires N v₀ a ι ep).length = ι.2 ep.1 := by
  simp [payTargetWires]

private lemma epSelWires_lt {N : WireNetworkSpec} {v₀ : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} {ep : N.E × Bool} (hep : ep ∈ incSupEnds N v₀) :
    ∀ w ∈ epSelWires N v₀ a ι ep, w < incNumIn N a ι v₀ := by
  intro w hw
  simp only [epSelWires, List.mem_ofFn] at hw
  rcases hw with ⟨k, rfl⟩
  exact supEndOff_lt hep (by omega)

private lemma selTargetWires_lt {N : WireNetworkSpec} {v₀ : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} :
    ∀ w ∈ selTargetWires N v₀ a ι, w < incNumIn N a ι v₀ :=
  epSelWires_lt (incRepSupEnd_mem N v₀)

private lemma payTargetWires_lt {N : WireNetworkSpec} {v₀ : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} {ep : N.E × Bool} (hep : ep ∈ incSupEnds N v₀) :
    ∀ w ∈ payTargetWires N v₀ a ι ep, w < incNumIn N a ι v₀ := by
  intro w hw
  simp only [payTargetWires, List.mem_ofFn] at hw
  rcases hw with ⟨k, rfl⟩
  have hk := k.isLt
  rw [Nat.add_assoc]
  exact supEndOff_lt (a := a) (ι := ι) hep (by omega : ι.1 + k.val < ι.1 + ι.2 ep.1)

private lemma selTargetWires_map_pack {N : WireNetworkSpec} {v₀ : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    {env : ℕ → Bool}
    (henv : ∀ (w : ℕ) (hw : w < incNumIn N a ι v₀),
      env w = packIncAssign N v₀ a ι de se ⟨w, hw⟩) :
    (selTargetWires N v₀ a ι).map env =
      List.ofFn fun k : Fin ι.1 =>
        decide (selEndAt v₀ se (N.every_vertex_has_edge v₀).choose k = 1) := by
  apply List.ext_getElem
  · simp [selTargetWires]
  · intro idx h1 h2
    have hidx : idx < ι.1 := by simpa [selTargetWires] using h1
    simp only [selTargetWires, List.getElem_map, List.getElem_ofFn]
    set e := (N.every_vertex_has_edge v₀).choose
    have hlt := supEndOff_lt (a := a) (incRepSupEnd_mem N v₀) (by omega : idx < ι.1 + ι.2 _)
    rw [henv _ hlt]
    have hdec : ∀ {p q : Prop} [dp : Decidable p] [dq : Decidable q],
        p = q → @decide p dp = @decide q dq := by
      intro p q dp dq h; subst h; rw [Subsingleton.elim dp dq]
    by_cases hs : N.supSrc e = v₀
    · have hrep : incRepSupEnd N v₀ = (e, false) := by
        dsimp only [incRepSupEnd]; exact if_pos hs
      have hep : (e, false) ∈ incSupEnds N v₀ := by
        rw [← hrep]; exact incRepSupEnd_mem N v₀
      have hfin : (⟨supEndOff N v₀ a ι (incRepSupEnd N v₀) + idx, hlt⟩ :
          Fin (incNumIn N a ι v₀)) =
          ⟨supEndOff N v₀ a ι (e, false) + idx,
            supEndOff_lt hep (by omega : idx < ι.1 + ι.2 e)⟩ := by
        ext; simp [hrep]
      rw [hfin, packIncAssign_supEnd de se hep (by omega : idx < ι.1 + ι.2 e)]
      refine hdec (congrArg (· = (1 : ZMod 2)) ?_)
      dsimp only [selEndAt]; rw [if_pos hs]
      simp only [Bool.false_eq_true, ↓reduceIte, splitFinAdd]; rfl
    · have hrep : incRepSupEnd N v₀ = (e, true) := by
        dsimp only [incRepSupEnd]; exact if_neg hs
      have hep : (e, true) ∈ incSupEnds N v₀ := by
        rw [← hrep]; exact incRepSupEnd_mem N v₀
      have hfin : (⟨supEndOff N v₀ a ι (incRepSupEnd N v₀) + idx, hlt⟩ :
          Fin (incNumIn N a ι v₀)) =
          ⟨supEndOff N v₀ a ι (e, true) + idx,
            supEndOff_lt hep (by omega : idx < ι.1 + ι.2 e)⟩ := by
        ext; simp [hrep]
      rw [hfin, packIncAssign_supEnd de se hep (by omega : idx < ι.1 + ι.2 e)]
      refine hdec (congrArg (· = (1 : ZMod 2)) ?_)
      dsimp only [selEndAt]; rw [if_neg hs]
      simp only [↓reduceIte, splitFinAdd]; rfl

private lemma epSelWires_map_pack {N : WireNetworkSpec} {v₀ : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    {env : ℕ → Bool} {ep : N.E × Bool} (hep : ep ∈ incSupEnds N v₀)
    (henv : ∀ (w : ℕ) (hw : w < incNumIn N a ι v₀),
      env w = packIncAssign N v₀ a ι de se ⟨w, hw⟩) :
    (epSelWires N v₀ a ι ep).map env =
      List.ofFn fun k : Fin ι.1 =>
        decide ((if ep.2 then (splitFinAdd (se ep.1).2).1
          else (splitFinAdd (se ep.1).1).1) k = 1) := by
  apply List.ext_getElem
  · simp [epSelWires]
  · intro idx h1 h2
    have hidx : idx < ι.1 := by simpa [epSelWires] using h1
    simp only [epSelWires, List.getElem_map, List.getElem_ofFn]
    have hlt := supEndOff_lt (a := a) hep (by omega : idx < ι.1 + ι.2 ep.1)
    rw [henv _ hlt, packIncAssign_supEnd de se hep (by omega)]
    by_cases hep2 : ep.2 <;>
      simp only [hep2, ↓reduceIte, Bool.false_eq_true, splitFinAdd] <;> rfl

private lemma payTargetWires_map_pack {N : WireNetworkSpec} {v₀ : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    {env : ℕ → Bool} {ep : N.E × Bool} (hep : ep ∈ incSupEnds N v₀)
    (henv : ∀ (w : ℕ) (hw : w < incNumIn N a ι v₀),
      env w = packIncAssign N v₀ a ι de se ⟨w, hw⟩) :
    (payTargetWires N v₀ a ι ep).map env =
      List.ofFn fun k : Fin (ι.2 ep.1) =>
        decide ((if ep.2 then (splitFinAdd (se ep.1).2).2
          else (splitFinAdd (se ep.1).1).2) k = 1) := by
  apply List.ext_getElem
  · simp [payTargetWires]
  · intro idx h1 h2
    have hidx : idx < ι.2 ep.1 := by simpa [payTargetWires] using h1
    simp only [payTargetWires, List.getElem_map, List.getElem_ofFn]
    have hlt := supEndOff_lt (a := a) hep (by omega : ι.1 + idx < ι.1 + ι.2 ep.1)
    rw [Nat.add_assoc, henv _ hlt, packIncAssign_supEnd de se hep (by omega)]
    by_cases hep2 : ep.2 <;>
      simp only [hep2, ↓reduceIte, Bool.false_eq_true, splitFinAdd] <;> rfl

private noncomputable def allEdges (N : WireNetworkSpec) : List N.E :=
  (List.finRange (Fintype.card N.E)).map (Fintype.equivFin N.E).symm

private lemma mem_allEdges (N : WireNetworkSpec) (e : N.E) : e ∈ allEdges N := by
  rw [allEdges, List.mem_map]
  exact ⟨Fintype.equivFin N.E e, List.mem_finRange _, by simp⟩

private lemma allEdges_len (N : WireNetworkSpec) : (allEdges N).length = Fintype.card N.E := by
  simp [allEdges]

private def checkPayOffsList (N : WireNetworkSpec) (L nAll : ℕ) (gs : List TermGate)
    (payOffWires : N.E → List ℕ) (ι2 : N.E → ℕ) : List N.E → List TermGate × List ℕ
  | [] => (gs, [])
  | e :: es =>
    let rC := constNatWires nAll gs L (ι2 e)
    let rEq := eqVecAllOK nAll rC.1 (payOffWires e) rC.2
    let rest := checkPayOffsList N L nAll rEq.1 payOffWires ι2 es
    (rest.1, rEq.2 :: rest.2)

private lemma checkPayOffsList_wf_prefix_len (N : WireNetworkSpec) (L nAll : ℕ)
    (payOffWires : N.E → List ℕ) (ι2 : N.E → ℕ) :
    ∀ (es : List N.E) (gs : List TermGate),
      GatesWF nAll gs → 0 < nextW nAll gs →
      (∀ e ∈ es, (payOffWires e).length = L) →
      (∀ e ∈ es, ∀ w ∈ payOffWires e, w < nextW nAll gs) →
      let res := checkPayOffsList N L nAll gs payOffWires ι2 es
      GatesWF nAll res.1 ∧ gs <+: res.1 ∧ res.1.length ≤ gs.length + es.length * (3 * L + 1) ∧
        (∀ w ∈ res.2, w < nextW nAll res.1) ∧ res.2.length = es.length
  | [], gs, hwf, _, _, _ => ⟨hwf, List.prefix_refl gs, by simp [checkPayOffsList],
      fun _ h => by simp [checkPayOffsList] at h, rfl⟩
  | e :: es, gs, hwf, h0, hlen, hpow => by
    dsimp only [checkPayOffsList]
    have hCw := constNatWires_wf_out nAll L (ι2 e) gs hwf h0
    set rC := constNatWires nAll gs L (ι2 e)
    have hCp := constNatWires_prefix nAll L (ι2 e) gs
    have hCl_g : rC.1.length = gs.length + L := (constNatWires_len_eq nAll gs L (ι2 e)).1
    have hn1 : nextW nAll gs ≤ nextW nAll rC.1 := Nat.add_le_add_left hCw.2.1 nAll
    have h01 : 0 < nextW nAll rC.1 := lt_of_lt_of_le h0 hn1
    have hEqw := eqVecAllOK_wf_out nAll rC.1 (payOffWires e) rC.2 hCw.1 h01
      (fun w hw => lt_of_lt_of_le (hpow e List.mem_cons_self w hw) hn1) hCw.2.2
    set rEq := eqVecAllOK nAll rC.1 (payOffWires e) rC.2
    have hEqp := eqVecAllOK_prefix_len nAll rC.1 (payOffWires e) rC.2
    have hn2 : nextW nAll rC.1 ≤ nextW nAll rEq.1 := Nat.add_le_add_left hEqw.2.1 nAll
    have h02 : 0 < nextW nAll rEq.1 := lt_of_lt_of_le h01 hn2
    have hrec := checkPayOffsList_wf_prefix_len N L nAll payOffWires ι2 es rEq.1 hEqw.1 h02
      (fun e' he' => hlen e' (List.mem_cons_of_mem _ he'))
      (fun e' he' w hw => lt_of_lt_of_le (hpow e' (List.mem_cons_of_mem _ he') w hw)
        (le_trans hn1 hn2))
    refine ⟨hrec.1, hCp.trans (hEqp.1.trans hrec.2.1), ?_, fun w hw => ?_, by simp [hrec.2.2.2.2]⟩
    · have h1 : rEq.1.length ≤ rC.1.length + 1 + 2 * L := by
        have h := hEqp.2; rw [hlen e List.mem_cons_self] at h; exact h
      have h2 : rC.1.length = gs.length + L := hCl_g
      have hrec_l : (checkPayOffsList N L nAll rEq.1 payOffWires ι2 es).1.length ≤
          rEq.1.length + es.length * (3 * L + 1) := hrec.2.2.1
      have hmul : (es.length + 1) * (3 * L + 1) = (3 * L + 1) + es.length * (3 * L + 1) := by
        ring
      change (checkPayOffsList N L nAll rEq.1 payOffWires ι2 es).1.length ≤
        gs.length + (es.length + 1) * (3 * L + 1)
      omega
    · rcases List.mem_cons.mp hw with rfl | hmem
      · exact lt_of_lt_of_le hEqw.2.2 (Nat.add_le_add_left hrec.2.1.length_le nAll)
      · exact hrec.2.2.2.1 w hmem

private lemma checkPayOffsList_spec (N : WireNetworkSpec) (L nAll : ℕ)
    (payOffWires : N.E → List ℕ) (ι2 : N.E → ℕ) :
    ∀ (es : List N.E) (gs : List TermGate) {init : List Bool} {env : ℕ → Bool},
      EnvMatches nAll gs init env → 0 < nextW nAll gs →
      (∀ e ∈ es, (payOffWires e).length = L) →
      (∀ e ∈ es, ι2 e < 2 ^ L) →
      (∀ e ∈ es, ∀ w ∈ payOffWires e, w < nextW nAll gs) →
      let res := checkPayOffsList N L nAll gs payOffWires ι2 es
      ∃ env', WireExt nAll gs init env res.1 env' ∧
        (∀ w ∈ res.2, w < nextW nAll res.1) ∧
        ((∀ w ∈ res.2, env' w = true) ↔ ∀ e ∈ es, bitsToNat ((payOffWires e).map env) = ι2 e)
  | [], gs, init, env, hm, _, _, _, _ =>
    ⟨env, wireExt_refl hm, fun _ h => by simp [checkPayOffsList] at h,
      by simp [checkPayOffsList]⟩
  | e :: es, gs, init, env, hm, h0, hlen, hlt2, hpow => by
    dsimp only [checkPayOffsList]
    have hCw := constNatWires_spec hm h0 L (ι2 e)
    obtain ⟨e1, hx1, hl1, hlen1, hw1, he1⟩ := hCw
    set rC := constNatWires nAll gs L (ι2 e)
    have hn1 : nextW nAll gs ≤ nextW nAll rC.1 := Nat.add_le_add_left hx1.2.1 nAll
    have h01 : 0 < nextW nAll rC.1 := lt_of_lt_of_le h0 hn1
    have hEq_len : (payOffWires e).length = rC.2.length :=
      (hlen e List.mem_cons_self).trans hlen1.symm
    obtain ⟨e2, hx2, _, hw2, he2⟩ := eqVecAllOK_spec nAll hx1.1 h01 (payOffWires e) rC.2 hEq_len
      (fun w hw => lt_of_lt_of_le (hpow e List.mem_cons_self w hw) hn1) hw1
    set rEq := eqVecAllOK nAll rC.1 (payOffWires e) rC.2
    have hx12 := wireExt_trans hx1 hx2
    have hn2 : nextW nAll rC.1 ≤ nextW nAll rEq.1 := Nat.add_le_add_left hx2.2.1 nAll
    have h02 : 0 < nextW nAll rEq.1 := lt_of_lt_of_le h01 hn2
    obtain ⟨e3, hx3, hw3, hspec3⟩ := checkPayOffsList_spec N L nAll payOffWires ι2 es rEq.1
      hx2.1 h02 (fun e' he' => hlen e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hlt2 e' (List.mem_cons_of_mem _ he'))
      (fun e' he' w hw => lt_of_lt_of_le (hpow e' (List.mem_cons_of_mem _ he') w hw)
        (le_trans hn1 hn2))
    refine ⟨e3, wireExt_trans hx12 hx3, fun w hw => ?_, ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hmem
      · exact lt_of_lt_of_le hw2 (Nat.add_le_add_left hx3.2.1 nAll)
      · exact hw3 w hmem
    · have hhead : e3 rEq.2 = true ↔ bitsToNat ((payOffWires e).map env) = ι2 e := by
        rw [hx3.2.2 _ hw2, he2]
        have hm1 : (payOffWires e).map e1 = (payOffWires e).map env :=
          wireExt_map_eval hx1 (hpow e List.mem_cons_self)
        rw [hm1]
        have hmod : ι2 e % 2 ^ L = ι2 e := Nat.mod_eq_of_lt (hlt2 e List.mem_cons_self)
        constructor
        · intro hmap
          have := congrArg bitsToNat hmap
          rwa [he1, hmod] at this
        · intro hbits
          apply list_bool_eq_of_bitsToNat_eq
          · simp [hlen e List.mem_cons_self, hlen1]
          · rw [hbits, he1, hmod]
      have htail : (∀ w ∈ (checkPayOffsList N L nAll rEq.1 payOffWires ι2 es).2, e3 w = true) ↔
          ∀ e' ∈ es, bitsToNat ((payOffWires e').map env) = ι2 e' := by
        rw [hspec3]
        constructor <;> intro h e' he'
        · have h1 := h e' he'
          rwa [wireExt_map_eval hx12 (hpow e' (List.mem_cons_of_mem _ he'))] at h1
        · have h1 := h e' he'
          rwa [wireExt_map_eval hx12 (hpow e' (List.mem_cons_of_mem _ he'))]
      simp only [List.mem_cons, forall_eq_or_imp, hhead]
      rw [htail]

private noncomputable def checkSelAgreeList (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (nAll : ℕ) (gs : List TermGate) (selTarg : List ℕ) :
    List (N.E × Bool) → List TermGate × List ℕ
  | [] => (gs, [])
  | ep :: eps =>
    let rEq := eqVecAllOK nAll gs (epSelWires N v₀ a ι ep) selTarg
    let rest := checkSelAgreeList N v₀ a ι nAll rEq.1 selTarg eps
    (rest.1, rEq.2 :: rest.2)

private lemma checkSelAgreeList_wf_prefix_len (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (nAll : ℕ) (selTarg : List ℕ) :
    ∀ (eps : List (N.E × Bool)) (gs : List TermGate),
      GatesWF nAll gs → 0 < nextW nAll gs →
      (∀ ep ∈ eps, ∀ w ∈ epSelWires N v₀ a ι ep, w < nextW nAll gs) →
      (∀ w ∈ selTarg, w < nextW nAll gs) →
      let res := checkSelAgreeList N v₀ a ι nAll gs selTarg eps
      GatesWF nAll res.1 ∧ gs <+: res.1 ∧
        res.1.length ≤ gs.length + eps.length * (1 + 2 * ι.1) ∧
        (∀ w ∈ res.2, w < nextW nAll res.1) ∧ res.2.length = eps.length
  | [], gs, hwf, _, _, _ => ⟨hwf, List.prefix_refl gs, by simp [checkSelAgreeList],
      fun _ h => by simp [checkSelAgreeList] at h, rfl⟩
  | ep :: eps, gs, hwf, h0, heps, htarg => by
    dsimp only [checkSelAgreeList]
    have hEqw := eqVecAllOK_wf_out nAll gs (epSelWires N v₀ a ι ep) selTarg hwf h0
      (heps ep List.mem_cons_self) htarg
    set rEq := eqVecAllOK nAll gs (epSelWires N v₀ a ι ep) selTarg
    have hEqp := eqVecAllOK_prefix_len nAll gs (epSelWires N v₀ a ι ep) selTarg
    have hn1 : nextW nAll gs ≤ nextW nAll rEq.1 := Nat.add_le_add_left hEqw.2.1 nAll
    have h01 : 0 < nextW nAll rEq.1 := lt_of_lt_of_le h0 hn1
    have hrec := checkSelAgreeList_wf_prefix_len N v₀ a ι nAll selTarg eps rEq.1 hEqw.1 h01
      (fun ep' hep' w hw => lt_of_lt_of_le (heps ep' (List.mem_cons_of_mem _ hep') w hw) hn1)
      (fun w hw => lt_of_lt_of_le (htarg w hw) hn1)
    refine ⟨hrec.1, hEqp.1.trans hrec.2.1, ?_, fun w hw => ?_, by simp [hrec.2.2.2.2]⟩
    · have h1 : rEq.1.length ≤ gs.length + 1 + 2 * ι.1 := by
        have h := hEqp.2; rw [epSelWires_len] at h; exact h
      have hrec_l : (checkSelAgreeList N v₀ a ι nAll rEq.1 selTarg eps).1.length ≤
          rEq.1.length + eps.length * (1 + 2 * ι.1) := hrec.2.2.1
      have hmul : (eps.length + 1) * (1 + 2 * ι.1) =
          (1 + 2 * ι.1) + eps.length * (1 + 2 * ι.1) := by ring
      change (checkSelAgreeList N v₀ a ι nAll rEq.1 selTarg eps).1.length ≤
        gs.length + (eps.length + 1) * (1 + 2 * ι.1)
      omega
    · rcases List.mem_cons.mp hw with rfl | hmem
      · exact lt_of_lt_of_le hEqw.2.2 (Nat.add_le_add_left hrec.2.1.length_le nAll)
      · exact hrec.2.2.2.1 w hmem

private lemma checkSelAgreeList_spec (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (nAll : ℕ) (selTarg : List ℕ) (htlen : selTarg.length = ι.1) :
    ∀ (eps : List (N.E × Bool)) (gs : List TermGate) {init : List Bool} {env : ℕ → Bool},
      EnvMatches nAll gs init env → 0 < nextW nAll gs →
      (∀ ep ∈ eps, ∀ w ∈ epSelWires N v₀ a ι ep, w < nextW nAll gs) →
      (∀ w ∈ selTarg, w < nextW nAll gs) →
      let res := checkSelAgreeList N v₀ a ι nAll gs selTarg eps
      ∃ env', WireExt nAll gs init env res.1 env' ∧
        (∀ w ∈ res.2, w < nextW nAll res.1) ∧
        ((∀ w ∈ res.2, env' w = true) ↔
          ∀ ep ∈ eps, (epSelWires N v₀ a ι ep).map env = selTarg.map env)
  | [], gs, init, env, hm, _, _, _ =>
    ⟨env, wireExt_refl hm, fun _ h => by simp [checkSelAgreeList] at h,
      by simp [checkSelAgreeList]⟩
  | ep :: eps, gs, init, env, hm, h0, heps, htarg => by
    dsimp only [checkSelAgreeList]
    have hEq_len : (epSelWires N v₀ a ι ep).length = selTarg.length :=
      (epSelWires_len N v₀ a ι ep).trans htlen.symm
    obtain ⟨e1, hx1, _, hw1, he1⟩ := eqVecAllOK_spec nAll hm h0 (epSelWires N v₀ a ι ep) selTarg
      hEq_len (heps ep List.mem_cons_self) htarg
    set rEq := eqVecAllOK nAll gs (epSelWires N v₀ a ι ep) selTarg
    have hn1 : nextW nAll gs ≤ nextW nAll rEq.1 := Nat.add_le_add_left hx1.2.1 nAll
    have h01 : 0 < nextW nAll rEq.1 := lt_of_lt_of_le h0 hn1
    obtain ⟨e2, hx2, hw2, hspec2⟩ := checkSelAgreeList_spec N v₀ a ι nAll selTarg htlen eps rEq.1
      hx1.1 h01
      (fun ep' hep' w hw => lt_of_lt_of_le (heps ep' (List.mem_cons_of_mem _ hep') w hw) hn1)
      (fun w hw => lt_of_lt_of_le (htarg w hw) hn1)
    refine ⟨e2, wireExt_trans hx1 hx2, fun w hw => ?_, ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hmem
      · exact lt_of_lt_of_le hw1 (Nat.add_le_add_left hx2.2.1 nAll)
      · exact hw2 w hmem
    · have hhead : e2 rEq.2 = true ↔
          (epSelWires N v₀ a ι ep).map env = selTarg.map env := by
        rw [hx2.2.2 _ hw1, he1]
      have htail : (∀ w ∈ (checkSelAgreeList N v₀ a ι nAll rEq.1 selTarg eps).2,
            e2 w = true) ↔
          ∀ ep' ∈ eps, (epSelWires N v₀ a ι ep').map env = selTarg.map env := by
        rw [hspec2]
        constructor <;> intro h ep' hep'
        · have h1 := h ep' hep'
          rwa [wireExt_map_eval hx1 (heps ep' (List.mem_cons_of_mem _ hep')),
            wireExt_map_eval hx1 htarg] at h1
        · have h1 := h ep' hep'
          rwa [wireExt_map_eval hx1 (heps ep' (List.mem_cons_of_mem _ hep')),
            wireExt_map_eval hx1 htarg]
      simp only [List.mem_cons, forall_eq_or_imp, hhead]
      rw [htail]

private noncomputable def checkPayStreamsList (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (L nAll : ℕ) (gs : List TermGate)
    (paySlots : (N.E × Bool) → List CompactSlot) (payOffWires : N.E → List ℕ) :
    List (N.E × Bool) → List TermGate × List ℕ
  | [] => (gs, [])
  | ep :: eps =>
    let rChk := compactCheckStream nAll L (ι.2 ep.1) gs (paySlots ep)
      (payOffWires ep.1) (payTargetWires N v₀ a ι ep)
    let rest := checkPayStreamsList N v₀ a ι L nAll rChk.1 paySlots payOffWires eps
    (rest.1, rChk.2 :: rest.2)

private lemma checkPayStreamsList_wf_prefix_len (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (L nAll B_pay : ℕ)
    (paySlots : (N.E × Bool) → List CompactSlot) (payOffWires : N.E → List ℕ) :
    ∀ (eps : List (N.E × Bool)) (gs : List TermGate),
      GatesWF nAll gs → 0 < nextW nAll gs →
      (∀ ep ∈ eps, (paySlots ep).length ≤ 2 ^ L) →
      (∀ ep ∈ eps, ι.2 ep.1 ≤ B_pay) →
      (∀ ep ∈ eps, ι.2 ep.1 ≤ 2 ^ L) →
      (∀ ep ∈ eps, (payOffWires ep.1).length = L) →
      (∀ ep ∈ eps, ∀ s ∈ paySlots ep, s.WF (nextW nAll gs) L) →
      (∀ ep ∈ eps, ∀ w ∈ payOffWires ep.1, w < nextW nAll gs) →
      (∀ ep ∈ eps, ∀ w ∈ payTargetWires N v₀ a ι ep, w < nextW nAll gs) →
      let res := checkPayStreamsList N v₀ a ι L nAll gs paySlots payOffWires eps
      GatesWF nAll res.1 ∧ gs <+: res.1 ∧
        res.1.length ≤ gs.length + eps.length *
          (2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay) ∧
        (∀ w ∈ res.2, w < nextW nAll res.1) ∧ res.2.length = eps.length
  | [], gs, hwf, _, _, _, _, _, _, _, _ => ⟨hwf, List.prefix_refl gs,
      by simp [checkPayStreamsList], fun _ h => by simp [checkPayStreamsList] at h, rfl⟩
  | ep :: eps, gs, hwf, h0, hsl_le, hBp, hi2L, hpol, hsl_wf, hpo_wf, hpt_wf => by
    dsimp only [checkPayStreamsList]
    have hsl_d : ∀ s ∈ paySlots ep, s.dest.length = L :=
      fun s hs => (hsl_wf ep List.mem_cons_self s hs).2.1
    have hCw := compactCheckStream_wf_out nAll L (ι.2 ep.1) gs (paySlots ep)
      (payOffWires ep.1) (payTargetWires N v₀ a ι ep) hwf h0
      (hsl_le ep List.mem_cons_self) (hi2L ep List.mem_cons_self)
      (payTargetWires_len N v₀ a ι ep) (hsl_wf ep List.mem_cons_self)
      (hpo_wf ep List.mem_cons_self) (hpt_wf ep List.mem_cons_self)
    have hCp := compactCheckStream_prefix_len nAll L (ι.2 ep.1) gs (paySlots ep)
      (payOffWires ep.1) (payTargetWires N v₀ a ι ep) hwf h0
      (hsl_le ep List.mem_cons_self) (hpol ep List.mem_cons_self) hsl_d
    set rC := compactCheckStream nAll L (ι.2 ep.1) gs (paySlots ep)
      (payOffWires ep.1) (payTargetWires N v₀ a ι ep)
    have hn1 : nextW nAll gs ≤ nextW nAll rC.1 := Nat.add_le_add_left hCw.2.1 nAll
    have h01 : 0 < nextW nAll rC.1 := lt_of_lt_of_le h0 hn1
    have hrec := checkPayStreamsList_wf_prefix_len N v₀ a ι L nAll B_pay paySlots payOffWires eps
      rC.1 hCw.1 h01
      (fun ep' hep' => hsl_le ep' (List.mem_cons_of_mem _ hep'))
      (fun ep' hep' => hBp ep' (List.mem_cons_of_mem _ hep'))
      (fun ep' hep' => hi2L ep' (List.mem_cons_of_mem _ hep'))
      (fun ep' hep' => hpol ep' (List.mem_cons_of_mem _ hep'))
      (fun ep' hep' s hs => (hsl_wf ep' (List.mem_cons_of_mem _ hep') s hs).mono hn1)
      (fun ep' hep' w hw => lt_of_lt_of_le (hpo_wf ep' (List.mem_cons_of_mem _ hep') w hw) hn1)
      (fun ep' hep' w hw => lt_of_lt_of_le (hpt_wf ep' (List.mem_cons_of_mem _ hep') w hw) hn1)
    refine ⟨hrec.1, hCp.1.trans hrec.2.1, ?_, fun w hw => ?_, by simp [hrec.2.2.2.2]⟩
    · have h1 := hCp.2
      have hrec_l := hrec.2.2.1
      have h2 := hBp ep List.mem_cons_self
      have h3 : (2 ^ L - (paySlots ep).length) * (L + 1) ≤ 2 ^ L * (L + 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      set stepC := 2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay
      have hmul : (eps.length + 1) * stepC = stepC + eps.length * stepC := by ring
      simp only [List.length_cons]
      omega
    · rcases List.mem_cons.mp hw with rfl | hmem
      · exact lt_of_lt_of_le hCw.2.2 (Nat.add_le_add_left hrec.2.1.length_le nAll)
      · exact hrec.2.2.2.1 w hmem

private lemma checkPayStreamsList_spec (N : WireNetworkSpec) (v₀ : N.V) (a : N.I → ℕ)
    (ι : ℕ × (N.E → ℕ)) (L nAll : ℕ)
    (paySlots : (N.E × Bool) → List CompactSlot) (payOffWires : N.E → List ℕ)
    (payMid : (N.E × Bool) → List Bool) :
    ∀ (eps : List (N.E × Bool)) (gs : List TermGate) {init : List Bool} {env : ℕ → Bool},
      EnvMatches nAll gs init env → 0 < nextW nAll gs →
      (∀ ep ∈ eps, SlotStreamEncodes env (paySlots ep) 0 (payMid ep)) →
      (∀ ep ∈ eps, (payMid ep).length = bitsToNat ((payOffWires ep.1).map env)) →
      (∀ ep ∈ eps, (paySlots ep).length < 2 ^ L) →
      (∀ ep ∈ eps, ι.2 ep.1 < 2 ^ L) →
      (∀ ep ∈ eps, (payOffWires ep.1).length = L) →
      (∀ ep ∈ eps, ∀ s ∈ paySlots ep, s.WF (nextW nAll gs) L) →
      (∀ ep ∈ eps, ∀ w ∈ payOffWires ep.1, w < nextW nAll gs) →
      (∀ ep ∈ eps, ∀ w ∈ payTargetWires N v₀ a ι ep, w < nextW nAll gs) →
      let res := checkPayStreamsList N v₀ a ι L nAll gs paySlots payOffWires eps
      ∃ env', WireExt nAll gs init env res.1 env' ∧
        (∀ w ∈ res.2, w < nextW nAll res.1) ∧
        ((∀ w ∈ res.2, env' w = true) ↔
          ∀ ep ∈ eps, payMid ep = (payTargetWires N v₀ a ι ep).map env)
  | [], gs, init, env, hm, _, _, _, _, _, _, _, _, _ =>
    ⟨env, wireExt_refl hm, fun _ h => by simp [checkPayStreamsList] at h,
      by simp [checkPayStreamsList]⟩
  | ep :: eps, gs, init, env, hm, h0, hstr, hbl, hsl_lt, hi2L, hpol, hsl_wf, hpo_wf, hpt_wf => by
    dsimp only [checkPayStreamsList]
    obtain ⟨e1, hx1, _, hw1, he1⟩ := compactCheckStream_of_slotStream nAll L (ι.2 ep.1) hm h0
      (paySlots ep) (payOffWires ep.1) (payTargetWires N v₀ a ι ep) (payMid ep)
      (hstr ep List.mem_cons_self) (hbl ep List.mem_cons_self)
      (hsl_lt ep List.mem_cons_self) (hi2L ep List.mem_cons_self)
      (hpol ep List.mem_cons_self) (payTargetWires_len N v₀ a ι ep)
      (hsl_wf ep List.mem_cons_self) (hpo_wf ep List.mem_cons_self)
      (hpt_wf ep List.mem_cons_self)
    set rC := compactCheckStream nAll L (ι.2 ep.1) gs (paySlots ep)
      (payOffWires ep.1) (payTargetWires N v₀ a ι ep)
    have hn1 : nextW nAll gs ≤ nextW nAll rC.1 := Nat.add_le_add_left hx1.2.1 nAll
    have h01 : 0 < nextW nAll rC.1 := lt_of_lt_of_le h0 hn1
    obtain ⟨e2, hx2, hw2, hspec2⟩ := checkPayStreamsList_spec N v₀ a ι L nAll paySlots payOffWires
      payMid eps rC.1 hx1.1 h01
      (fun ep' hep' => slotStreamEncodes_mono_ext hx1 (hsl_wf ep' (List.mem_cons_of_mem _ hep'))
        (hstr ep' (List.mem_cons_of_mem _ hep')))
      (fun ep' hep' => by
        rw [wireExt_map_eval hx1 (hpo_wf ep' (List.mem_cons_of_mem _ hep'))]
        exact hbl ep' (List.mem_cons_of_mem _ hep'))
      (fun ep' hep' => hsl_lt ep' (List.mem_cons_of_mem _ hep'))
      (fun ep' hep' => hi2L ep' (List.mem_cons_of_mem _ hep'))
      (fun ep' hep' => hpol ep' (List.mem_cons_of_mem _ hep'))
      (fun ep' hep' s hs => (hsl_wf ep' (List.mem_cons_of_mem _ hep') s hs).mono hn1)
      (fun ep' hep' w hw => lt_of_lt_of_le (hpo_wf ep' (List.mem_cons_of_mem _ hep') w hw) hn1)
      (fun ep' hep' w hw => lt_of_lt_of_le (hpt_wf ep' (List.mem_cons_of_mem _ hep') w hw) hn1)
    refine ⟨e2, wireExt_trans hx1 hx2, fun w hw => ?_, ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hmem
      · exact lt_of_lt_of_le hw1 (Nat.add_le_add_left hx2.2.1 nAll)
      · exact hw2 w hmem
    · have hhead : e2 rC.2 = true ↔ payMid ep = (payTargetWires N v₀ a ι ep).map env := by
        rw [hx2.2.2 _ hw1, he1]
      have htail : (∀ w ∈ (checkPayStreamsList N v₀ a ι L nAll rC.1 paySlots payOffWires eps).2,
            e2 w = true) ↔
          ∀ ep' ∈ eps, payMid ep' = (payTargetWires N v₀ a ι ep').map env := by
        rw [hspec2]
        constructor <;> intro h ep' hep'
        · have h1 := h ep' hep'
          rwa [wireExt_map_eval hx1 (hpt_wf ep' (List.mem_cons_of_mem _ hep'))] at h1
        · have h1 := h ep' hep'
          rwa [wireExt_map_eval hx1 (hpt_wf ep' (List.mem_cons_of_mem _ hep'))]
      simp only [List.mem_cons, forall_eq_or_imp, hhead]
      rw [htail]

private noncomputable def buildS1FinalCheck {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth : ℕ) (ι : ℕ × (N.E → ℕ)) :
    List TermGate × ℕ :=
  let st := buildS1Loop T P gI v₀ a L n₀ nAll falseW depth (s1InitState N L nAll)
  let rSelOffC := constNatWires nAll st.gs L ι.1
  let rSelOff := eqVecAllOK nAll rSelOffC.1 st.selOffWires rSelOffC.2
  let rPayOff := checkPayOffsList N L nAll rSelOff.1 st.payOffWires ι.2 (allEdges N)
  let selTarg := selTargetWires N v₀ a ι
  let rSelAgree := checkSelAgreeList N v₀ a ι nAll rPayOff.1 selTarg (incSupEnds N v₀)
  let rSelStr := compactCheckStream nAll L ι.1 rSelAgree.1 st.selSlots st.selOffWires selTarg
  let rPayStr := checkPayStreamsList N v₀ a ι L nAll rSelStr.1 st.paySlots st.payOffWires
    (incSupEnds N v₀)
  let checks := [st.allFProdWire, rSelOff.2, rSelStr.2] ++
    rPayOff.2 ++ rSelAgree.2 ++ rPayStr.2
  let rAll := allAndList nAll rPayStr.1 st.allValidWire checks
  mkAnd nAll rAll.1 rAll.2 rAll.2

private noncomputable def s1FinalGateCap (N : WireNetworkSpec) (P_sMax P_SMax L B_pay : ℕ) : ℕ :=
  let nE := Fintype.card N.E
  let nEnd := 2 * nE
  (3 * L + 1) + nE * (3 * L + 1) + nEnd * (1 + 2 * B_pay) +
    (2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay) +
    nEnd * (2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay) +
    (3 + nE + 2 * nEnd) + 1 + P_sMax * 0 + P_SMax * 0

private lemma incSupEnds_len_le (N : WireNetworkSpec) (v₀ : N.V) :
    (incSupEnds N v₀).length ≤ 2 * Fintype.card N.E := by
  dsimp only [incSupEnds]
  rw [List.length_append, List.length_map, List.length_map]
  have h1 : (incSupSrc N v₀).length ≤ Fintype.card N.E := by
    have hnd := incSupSrc_nodup N v₀
    calc (incSupSrc N v₀).length
        = (incSupSrc N v₀).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ : Finset N.E).card := Finset.card_le_univ _
      _ = Fintype.card N.E := Finset.card_univ
  have h2 : (incSupDst N v₀).length ≤ Fintype.card N.E := by
    have hnd := incSupDst_nodup N v₀
    calc (incSupDst N v₀).length
        = (incSupDst N v₀).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ : Finset N.E).card := Finset.card_le_univ _
      _ = Fintype.card N.E := Finset.card_univ
  omega

private lemma buildS1Loop_len_le {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll falseW depth : ℕ) :
    ∀ (rem : ℕ) (st : S1LoopState N),
      S1StateWF N nAll L st → rem ≤ depth → n₀ ≤ nAll →
      n₀ + depth * s1StepHid P v₀ ≤ nAll →
      segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ →
      falseW < nextW nAll st.gs → P.b_s ≤ L → P.b_S ≤ L →
      let st' := buildS1Loop T P gI v₀ a L n₀ nAll falseW rem st
      st'.gs.length ≤ st.gs.length + rem * s1StepGateCap T P v₀ L ∧
        st'.selSlots.length = st.selSlots.length + rem * P.s_max ∧
        (∀ ep ∈ incSupEnds N v₀,
          (st'.paySlots ep).length = (st.paySlots ep).length + rem * P.S_max)
  | 0, st, _, _, _, _, _, _, _, _ =>
    ⟨by simp [buildS1Loop], by simp [buildS1Loop], fun _ _ => by simp [buildS1Loop]⟩
  | rem + 1, st, hst, hrem, hn0, hnAll, hdem, hfalse, hbsL, hbSL => by
    dsimp only [buildS1Loop]
    have hstep := buildS1Step_wf_out T P gI v₀ a L n₀ nAll falseW depth rem st hst
      hrem hn0 hnAll hdem hfalse hbsL hbSL
    have hstep_len := buildS1Step_len_le T P gI v₀ a L n₀ nAll falseW depth rem st hst
      hrem hn0 hnAll hdem hfalse hbsL hbSL
    set st1 := buildS1Step T P gI v₀ a L n₀ nAll falseW rem st
    have hn1 : nextW nAll st.gs ≤ nextW nAll st1.gs := Nat.add_le_add_left hstep.2 nAll
    have hrec := buildS1Loop_len_le T P gI v₀ a L n₀ nAll falseW depth rem st1 hstep.1
      (Nat.le_of_lt hrem) hn0 hnAll hdem (lt_of_lt_of_le hfalse hn1) hbsL hbSL
    refine ⟨?_, ?_, fun ep hep => ?_⟩
    · have hmul : (rem + 1) * s1StepGateCap T P v₀ L =
          s1StepGateCap T P v₀ L + rem * s1StepGateCap T P v₀ L := by ring
      omega
    · have hmul : (rem + 1) * P.s_max = P.s_max + rem * P.s_max := by ring
      have hst1_sel : st1.selSlots.length = st.selSlots.length + P.s_max := by
        simp [st1, buildS1Step, buildSelSlotsStep_out_len]
      rw [hrec.2.1, hst1_sel]; omega
    · have hmul : (rem + 1) * P.S_max = P.S_max + rem * P.S_max := by ring
      have hst1_pay : (st1.paySlots ep).length = (st.paySlots ep).length + P.S_max := by
        dsimp only [st1, buildS1Step]
        rw [List.length_append]
        congr 1
        exact buildPaySlotsAllEps_out_len nAll L P.S_max _ _ _ _ (incSupEnds N v₀)
          (incSupEnds_nodup N v₀) _ _ _ ep hep
      rw [hrec.2.2 ep hep, hst1_pay]; omega

private lemma buildS1FinalCheck_wf_prefix_len {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll depth B_pay : ℕ) (ι : ℕ × (N.E → ℕ))
    (hdepth : 0 < depth) (hn0 : incNumIn N a ι v₀ ≤ n₀)
    (hnAll : n₀ + depth * s1StepHid P v₀ ≤ nAll)
    (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L)
    (hsel_bd : depth * P.s_max ≤ 2 ^ L) (hpay_bd : depth * P.S_max ≤ 2 ^ L)
    (_hi1_le : ι.1 ≤ B_pay) (hi2_le : ∀ e, ι.2 e ≤ B_pay)
    (hi1_2L : ι.1 ≤ 2 ^ L) (hi2_2L : ∀ e, ι.2 e ≤ 2 ^ L) :
    let st := buildS1Loop T P gI v₀ a L n₀ nAll nAll depth (s1InitState N L nAll)
    let res := buildS1FinalCheck T P gI v₀ a L n₀ nAll nAll depth ι
    GatesWF nAll res.1 ∧ st.gs <+: res.1 ∧ 0 < res.1.length ∧
      res.2 = nAll + res.1.length - 1 ∧
      res.1.length ≤ (L + 2) + depth * s1StepGateCap T P v₀ L +
        s1FinalGateCap N P.s_max P.S_max L B_pay := by
  have h0_nAll : 0 < nAll := by
    have hbp : 0 < s1StepHid P v₀ := by
      dsimp only [s1StepHid]; have := P.hbj_pos; omega
    have : 1 ≤ depth * s1StepHid P v₀ := Nat.mul_pos hdepth hbp
    omega
  have hdem : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ := by
    have : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ incNumIn N a ι v₀ := by
      dsimp only [incNumIn]; omega
    omega
  have hInit := s1InitState_wf N L nAll h0_nAll
  set st0 := s1InitState N L nAll
  have hLoop := buildS1Loop_wf_out T P gI v₀ a L n₀ nAll nAll depth depth st0 hInit.1
    (le_refl _) (by omega) hnAll hdem hInit.2.2 hbsL hbSL
  have hLoop_len := buildS1Loop_len_le T P gI v₀ a L n₀ nAll nAll depth depth st0 hInit.1
    (le_refl _) (by omega) hnAll hdem hInit.2.2 hbsL hbSL
  set st := buildS1Loop T P gI v₀ a L n₀ nAll nAll depth st0
  have hst := hLoop.1
  dsimp only [buildS1FinalCheck]
  have hn0_all : n₀ ≤ nAll := by omega
  have hCw := constNatWires_wf_out nAll L ι.1 st.gs hst.wf hst.h0
  have hCp := constNatWires_prefix nAll L ι.1 st.gs
  have hCl := (constNatWires_len_eq nAll st.gs L ι.1).1
  set rSelOffC := constNatWires nAll st.gs L ι.1
  have hn1 : nextW nAll st.gs ≤ nextW nAll rSelOffC.1 := Nat.add_le_add_left hCw.2.1 nAll
  have h01 : 0 < nextW nAll rSelOffC.1 := lt_of_lt_of_le hst.h0 hn1
  have hSOw := eqVecAllOK_wf_out nAll rSelOffC.1 st.selOffWires rSelOffC.2 hCw.1 h01
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn1) hCw.2.2
  have hSOp := eqVecAllOK_prefix_len nAll rSelOffC.1 st.selOffWires rSelOffC.2
  set rSelOff := eqVecAllOK nAll rSelOffC.1 st.selOffWires rSelOffC.2
  have hn2 : nextW nAll rSelOffC.1 ≤ nextW nAll rSelOff.1 := Nat.add_le_add_left hSOw.2.1 nAll
  have h02 : 0 < nextW nAll rSelOff.1 := lt_of_lt_of_le h01 hn2
  have hn02 : nextW nAll st.gs ≤ nextW nAll rSelOff.1 := le_trans hn1 hn2
  have hPOw := checkPayOffsList_wf_prefix_len N L nAll st.payOffWires ι.2 (allEdges N) rSelOff.1
    hSOw.1 h02 (fun e _ => hst.hpay_len e)
    (fun e _ w hw => lt_of_lt_of_le (hst.hpay e w hw) hn02)
  set rPayOff := checkPayOffsList N L nAll rSelOff.1 st.payOffWires ι.2 (allEdges N)
  have hn3 : nextW nAll rSelOff.1 ≤ nextW nAll rPayOff.1 :=
    Nat.add_le_add_left hPOw.2.1.length_le nAll
  have h03 : 0 < nextW nAll rPayOff.1 := lt_of_lt_of_le h02 hn3
  have hn03 : nextW nAll st.gs ≤ nextW nAll rPayOff.1 := le_trans hn02 hn3
  set selTarg := selTargetWires N v₀ a ι
  have hST_lt : ∀ w ∈ selTarg, w < nextW nAll rPayOff.1 := fun w hw => by
    have := selTargetWires_lt w hw
    dsimp only [nextW]
    omega
  have hSAw := checkSelAgreeList_wf_prefix_len N v₀ a ι nAll selTarg (incSupEnds N v₀)
    rPayOff.1 hPOw.1 h03
    (fun ep hep w hw => by have := epSelWires_lt hep w hw; dsimp only [nextW]; omega)
    hST_lt
  set rSelAgree := checkSelAgreeList N v₀ a ι nAll rPayOff.1 selTarg (incSupEnds N v₀)
  have hn4 : nextW nAll rPayOff.1 ≤ nextW nAll rSelAgree.1 :=
    Nat.add_le_add_left hSAw.2.1.length_le nAll
  have h04 : 0 < nextW nAll rSelAgree.1 := lt_of_lt_of_le h03 hn4
  have hn04 : nextW nAll st.gs ≤ nextW nAll rSelAgree.1 := le_trans hn03 hn4
  have hSS_len' : st.selSlots.length ≤ 2 ^ L := by
    calc st.selSlots.length = st0.selSlots.length + depth * P.s_max := hLoop_len.2.1
      _ = depth * P.s_max := by simp [st0, s1InitState]
      _ ≤ 2 ^ L := hsel_bd
  have hSS_wf : ∀ s ∈ st.selSlots, s.WF (nextW nAll rSelAgree.1) L :=
    fun s hs => (hst.hselSlots s hs).mono hn04
  have hST_lt4 : ∀ w ∈ selTarg, w < nextW nAll rSelAgree.1 :=
    fun w hw => lt_of_lt_of_le (hST_lt w hw) hn4
  have hSSw := compactCheckStream_wf_out nAll L ι.1 rSelAgree.1 st.selSlots st.selOffWires selTarg
    hSAw.1 h04 hSS_len' hi1_2L (selTargetWires_len N v₀ a ι) hSS_wf
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn04) hST_lt4
  have hSSp := compactCheckStream_prefix_len nAll L ι.1 rSelAgree.1 st.selSlots st.selOffWires
    selTarg hSAw.1 h04 hSS_len' hst.hsel_len (fun s hs => (hst.hselSlots s hs).2.1)
  set rSelStr := compactCheckStream nAll L ι.1 rSelAgree.1 st.selSlots st.selOffWires selTarg
  have hn5 : nextW nAll rSelAgree.1 ≤ nextW nAll rSelStr.1 := Nat.add_le_add_left hSSw.2.1 nAll
  have h05 : 0 < nextW nAll rSelStr.1 := lt_of_lt_of_le h04 hn5
  have hn05 : nextW nAll st.gs ≤ nextW nAll rSelStr.1 := le_trans hn04 hn5
  have hPS_len : ∀ ep ∈ incSupEnds N v₀, (st.paySlots ep).length ≤ 2 ^ L := fun ep hep => by
    rw [hLoop_len.2.2 ep hep]; simp only [st0, s1InitState, List.length_nil, Nat.zero_add]
    exact hpay_bd
  have hPSw := checkPayStreamsList_wf_prefix_len N v₀ a ι L nAll B_pay st.paySlots st.payOffWires
    (incSupEnds N v₀) rSelStr.1 hSSw.1 h05 hPS_len (fun ep _ => hi2_le ep.1)
    (fun ep _ => hi2_2L ep.1) (fun ep _ => hst.hpay_len ep.1)
    (fun ep _ s hs => (hst.hpaySlots ep s hs).mono hn05)
    (fun ep _ w hw => lt_of_lt_of_le (hst.hpay ep.1 w hw) hn05)
    (fun ep hep w hw => by have := payTargetWires_lt hep w hw; dsimp only [nextW]; omega)
  set rPayStr := checkPayStreamsList N v₀ a ι L nAll rSelStr.1 st.paySlots st.payOffWires
    (incSupEnds N v₀)
  have hn6 : nextW nAll rSelStr.1 ≤ nextW nAll rPayStr.1 :=
    Nat.add_le_add_left hPSw.2.1.length_le nAll
  have h06 : 0 < nextW nAll rPayStr.1 := lt_of_lt_of_le h05 hn6
  have hn06 : nextW nAll st.gs ≤ nextW nAll rPayStr.1 := le_trans hn05 hn6
  set checks := [st.allFProdWire, rSelOff.2, rSelStr.2] ++
    rPayOff.2 ++ rSelAgree.2 ++ rPayStr.2
  have hchk_lt : ∀ w ∈ checks, w < nextW nAll rPayStr.1 := by
    intro w hw
    simp only [checks, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with (((hw0 | hw1) | hw2) | hw3)
    · rcases hw0 with rfl | rfl | rfl
      · exact lt_of_lt_of_le hst.hfprod hn06
      · exact lt_of_lt_of_le hSOw.2.2 (le_trans hn3 (le_trans hn4 (le_trans hn5 hn6)))
      · exact lt_of_lt_of_le hSSw.2.2 hn6
    · exact lt_of_lt_of_le (hPOw.2.2.2.1 w hw1) (le_trans hn4 (le_trans hn5 hn6))
    · exact lt_of_lt_of_le (hSAw.2.2.2.1 w hw2) (le_trans hn5 hn6)
    · exact hPSw.2.2.2.1 w hw3
  have hAllw := allAndList_wf_out nAll checks rPayStr.1 st.allValidWire hPSw.1
    (lt_of_lt_of_le hst.hvalid hn06) hchk_lt
  have hAllp := allAndList_prefix_len nAll checks rPayStr.1 st.allValidWire
  set rAll := allAndList nAll rPayStr.1 st.allValidWire checks
  have hOutw := mkAnd_wf hAllw.1 hAllw.2.2.2 hAllw.2.2.2
  have hOutp := mkAnd_prefix nAll rAll.1 rAll.2 rAll.2
  refine ⟨hOutw, hCp.trans (hSOp.1.trans (hPOw.2.1.trans (hSAw.2.1.trans (hSSp.1.trans
    (hPSw.2.1.trans (hAllp.1.trans hOutp)))))), ?_, ?_, ?_⟩
  · simp [mkAnd, emitGate]
  · simp [mkAnd, emitGate, nextW]
  · have hOut_len : (mkAnd nAll rAll.1 rAll.2 rAll.2).1.length = rAll.1.length + 1 := by
      simp [mkAnd, emitGate]
    have hSO_le : rSelOff.1.length ≤ st.gs.length + (3 * L + 1) := by
      have h1 := hSOp.2; rw [hst.hsel_len, hCl] at h1; omega
    have hPO_le : rPayOff.1.length ≤ rSelOff.1.length + Fintype.card N.E * (3 * L + 1) := by
      simpa [allEdges_len] using hPOw.2.2.1
    have hSA_le : rSelAgree.1.length ≤
        rPayOff.1.length + (2 * Fintype.card N.E) * (1 + 2 * B_pay) := by
      have h1 := hSAw.2.2.1
      have h2 := incSupEnds_len_le N v₀
      have hmul : (incSupEnds N v₀).length * (1 + 2 * ι.1) ≤
          (2 * Fintype.card N.E) * (1 + 2 * B_pay) :=
        Nat.mul_le_mul h2 (by omega)
      omega
    have hSS_le : rSelStr.1.length ≤ rSelAgree.1.length +
        (2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay) := by
      have h1 := hSSp.2
      have hsub : (2 ^ L - st.selSlots.length) * (L + 1) ≤ 2 ^ L * (L + 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    have hPS_le : rPayStr.1.length ≤ rSelStr.1.length + (2 * Fintype.card N.E) *
        (2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay) := by
      have h1 := hPSw.2.2.1
      have h2 := incSupEnds_len_le N v₀
      have hmul := Nat.mul_le_mul_right
        (2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay) h2
      omega
    have hchk_len : checks.length ≤ 3 + Fintype.card N.E + 2 * (2 * Fintype.card N.E) := by
      simp only [checks, List.length_append, List.length_cons, List.length_nil,
        hPOw.2.2.2.2, hSAw.2.2.2.2, hPSw.2.2.2.2, allEdges_len]
      have h2 := incSupEnds_len_le N v₀
      omega
    dsimp only [s1FinalGateCap]
    have hst_len : st.gs.length ≤ (L + 2) + depth * s1StepGateCap T P v₀ L := by
      have := hLoop_len.1; rw [hInit.2.1] at this; exact this
    omega

private lemma ratTemplateTree_leaf_bounds {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) :
    ∀ (rem : ℕ) (v : N.E → ℕ) (L_sub : TreeLeaf (ratTemplateTree T gI rem v)),
      L_sub.selCode.length ≤ rem * P.s_max ∧ ∀ e, L_sub.payWidths e ≤ rem * P.S_max
  | 0, _, TreeLeaf.leaf => ⟨by simp [TreeLeaf.selCode], fun _ => by simp [TreeLeaf.payWidths]⟩
  | rem + 1, v, TreeLeaf.step j sub => by
    have ih := ratTemplateTree_leaf_bounds T P gI rem _ sub
    refine ⟨?_, fun e => ?_⟩
    · simp only [TreeLeaf.selCode, List.length_append, T.hlen]
      have hs := P.hs_max (ratTemplatePickGE T v) gI j
      have hmul : (rem + 1) * P.s_max = P.s_max + rem * P.s_max := by ring
      omega
    · simp only [TreeLeaf.payWidths]
      have hS := P.hS_max (ratTemplatePickGE T v) gI j e
      have hmul : (rem + 1) * P.S_max = P.S_max + rem * P.S_max := by ring
      have hsub := ih.2 e
      omega

private lemma list_ofFn_decide_inj {m : ℕ} (f g : Fin m → ZMod 2) :
    (List.ofFn fun k => decide (f k = 1)) = (List.ofFn fun k => decide (g k = 1)) ↔ f = g := by
  constructor
  · intro h
    funext k
    have hk := congrArg (fun l : List Bool => l.getD k.val false) h
    simp [List.getD_eq_getElem?_getD, k.isLt] at hk
    have hfk : f k = 0 ∨ f k = 1 := by
      generalize f k = x; fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hgk : g k = 0 ∨ g k = 1 := by
      generalize g k = x; fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hfk with h1 | h1 <;> rcases hgk with h2 | h2 <;> simp_all
  · rintro rfl; rfl

private lemma supAssignOfMid_evalPay_eq {N : WireNetworkSpec} {H' : ℝ}
    {T : RatS1Template N H'} {gI : N.I → Fin T.KI} {v₀ : N.V} {a : N.I → ℕ}
    {ι : ℕ × (N.E → ℕ)} (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    {env : ℕ → Bool}
    (henv : ∀ (w : ℕ) (hw : w < incNumIn N a ι v₀),
      env w = packIncAssign N v₀ a ι de se ⟨w, hw⟩)
    {depth : ℕ} (L_sub : TreeLeaf (ratTemplateTree T gI depth 0))
    (hw : L_sub.payWidths = ι.2) (payMid : (N.E × Bool) → List Bool)
    (hpay : ∀ ep ∈ incSupEnds N v₀, payMid ep = (payTargetWires N v₀ a ι ep).map env) :
    TreeLeaf.evalPay L_sub v₀
        (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) depth (le_refl depth))
        (supAssignOfMid N L_sub.payWidths payMid) =
      TreeLeaf.evalPay L_sub v₀
        (fun i k => if h : k.val < a i then de.1 i ⟨k.val, h⟩ else 0,
         fun i k => if h : k.val < a i then de.2 i ⟨k.val, h⟩ else 0)
        (fun e =>
          ((splitFinAdd (se e).1).2 ∘ Fin.cast (congrFun hw.symm e).symm,
           (splitFinAdd (se e).2).2 ∘ Fin.cast (congrFun hw.symm e).symm)) := by
  have hde : prefixDemAssign (padDemAssign (T.d_vec gI) depth de) depth (le_refl depth) =
      (fun i k => if h : k.val < a i then de.1 i ⟨k.val, h⟩ else 0,
       fun i k => if h : k.val < a i then de.2 i ⟨k.val, h⟩ else 0) := by
    ext i k <;> rfl
  rw [hde]
  apply TreeLeaf.evalPay_localSup
  · intro e he
    funext k
    dsimp only [supAssignOfMid, Function.comp_apply]
    have hep : (e, false) ∈ incSupEnds N v₀ :=
      (mem_incSupEnds N v₀ (e, false)).mpr (Or.inl ⟨rfl, he⟩)
    rw [hpay (e, false) hep, payTargetWires_map_pack de se hep henv]
    have hk_lt : k.val < ι.2 e := by rw [← congrFun hw e]; exact k.isLt
    have hidx_lt : ι.1 + k.val < ι.1 + ι.2 e := Nat.add_lt_add_left hk_lt ι.1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk_lt, ↓reduceDIte,
      Option.getD_some, Bool.false_eq_true, ↓reduceIte, splitFinAdd, Fin.cast, Fin.natAdd]
    generalize ((se e).1 ⟨ι.1 + k.val, hidx_lt⟩) = z
    fin_cases z <;> rfl
  · intro e he
    funext k
    dsimp only [supAssignOfMid, Function.comp_apply]
    have hep : (e, true) ∈ incSupEnds N v₀ :=
      (mem_incSupEnds N v₀ (e, true)).mpr (Or.inr ⟨rfl, he⟩)
    rw [hpay (e, true) hep, payTargetWires_map_pack de se hep henv]
    have hk_lt : k.val < ι.2 e := by rw [← congrFun hw e]; exact k.isLt
    have hidx_lt : ι.1 + k.val < ι.1 + ι.2 e := Nat.add_lt_add_left hk_lt ι.1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk_lt, ↓reduceDIte,
      Option.getD_some, ↓reduceIte, splitFinAdd, Fin.cast, Fin.natAdd]
    generalize ((se e).2 ⟨ι.1 + k.val, hidx_lt⟩) = z
    fin_cases z <;> rfl

private lemma buildS1FinalCheck_false_allValid {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L n₀ nAll depth B_pay : ℕ) (ι : ℕ × (N.E → ℕ))
    (hdepth : 0 < depth) (hn0 : incNumIn N a ι v₀ ≤ n₀)
    (hnAll : n₀ + depth * s1StepHid P v₀ ≤ nAll)
    (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L)
    (hsel_bd : depth * P.s_max ≤ 2 ^ L) (hpay_bd : depth * P.S_max ≤ 2 ^ L)
    (_hi1_le : ι.1 ≤ B_pay) (hi2_le : ∀ e, ι.2 e ≤ B_pay)
    (hi1_2L : ι.1 ≤ 2 ^ L) (hi2_2L : ∀ e, ι.2 e ≤ 2 ^ L)
    {init : List Bool} {env : ℕ → Bool}
    (hm : EnvMatches nAll
      (buildS1Loop T P gI v₀ a L n₀ nAll nAll depth (s1InitState N L nAll)).gs init env)
    (hfalse : env (buildS1Loop T P gI v₀ a L n₀ nAll nAll depth
      (s1InitState N L nAll)).allValidWire = false) :
    (evalTermGates (buildS1FinalCheck T P gI v₀ a L n₀ nAll nAll depth ι).1 init).getLastD false =
      false := by
  have h0_nAll : 0 < nAll := by
    have hbp : 0 < s1StepHid P v₀ := by dsimp only [s1StepHid]; have := P.hbj_pos; omega
    have : 1 ≤ depth * s1StepHid P v₀ := Nat.mul_pos hdepth hbp
    omega
  have hInit := s1InitState_wf N L nAll h0_nAll
  have hdem : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ := by
    dsimp only [incNumIn] at hn0; omega
  set st0 := s1InitState N L nAll
  have hLoop := buildS1Loop_wf_out T P gI v₀ a L n₀ nAll nAll depth depth st0 hInit.1
    (le_refl _) (by omega) hnAll hdem hInit.2.2 hbsL hbSL
  have hLoop_len := buildS1Loop_len_le T P gI v₀ a L n₀ nAll nAll depth depth st0 hInit.1
    (le_refl _) (by omega) hnAll hdem hInit.2.2 hbsL hbSL
  set st := buildS1Loop T P gI v₀ a L n₀ nAll nAll depth st0
  have hst := hLoop.1
  have hCw := constNatWires_wf_out nAll L ι.1 st.gs hst.wf hst.h0
  have hCp := constNatWires_prefix nAll L ι.1 st.gs
  set rSelOffC := constNatWires nAll st.gs L ι.1
  have hn1 : nextW nAll st.gs ≤ nextW nAll rSelOffC.1 := Nat.add_le_add_left hCw.2.1 nAll
  have h01 : 0 < nextW nAll rSelOffC.1 := lt_of_lt_of_le hst.h0 hn1
  have hSOw := eqVecAllOK_wf_out nAll rSelOffC.1 st.selOffWires rSelOffC.2 hCw.1 h01
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn1) hCw.2.2
  have hSOp := eqVecAllOK_prefix_len nAll rSelOffC.1 st.selOffWires rSelOffC.2
  set rSelOff := eqVecAllOK nAll rSelOffC.1 st.selOffWires rSelOffC.2
  have hn2 : nextW nAll rSelOffC.1 ≤ nextW nAll rSelOff.1 := Nat.add_le_add_left hSOw.2.1 nAll
  have h02 : 0 < nextW nAll rSelOff.1 := lt_of_lt_of_le h01 hn2
  have hn02 : nextW nAll st.gs ≤ nextW nAll rSelOff.1 := le_trans hn1 hn2
  have hPOw := checkPayOffsList_wf_prefix_len N L nAll st.payOffWires ι.2 (allEdges N) rSelOff.1
    hSOw.1 h02 (fun e _ => hst.hpay_len e)
    (fun e _ w hw => lt_of_lt_of_le (hst.hpay e w hw) hn02)
  set rPayOff := checkPayOffsList N L nAll rSelOff.1 st.payOffWires ι.2 (allEdges N)
  have hn3 : nextW nAll rSelOff.1 ≤ nextW nAll rPayOff.1 :=
    Nat.add_le_add_left hPOw.2.1.length_le nAll
  have h03 : 0 < nextW nAll rPayOff.1 := lt_of_lt_of_le h02 hn3
  have hn03 : nextW nAll st.gs ≤ nextW nAll rPayOff.1 := le_trans hn02 hn3
  set selTarg := selTargetWires N v₀ a ι
  have hST_lt : ∀ w ∈ selTarg, w < nextW nAll rPayOff.1 := fun w hw => by
    have := selTargetWires_lt w hw; dsimp only [nextW]; omega
  have hSAw := checkSelAgreeList_wf_prefix_len N v₀ a ι nAll selTarg (incSupEnds N v₀)
    rPayOff.1 hPOw.1 h03
    (fun ep hep w hw => by have := epSelWires_lt hep w hw; dsimp only [nextW]; omega) hST_lt
  set rSelAgree := checkSelAgreeList N v₀ a ι nAll rPayOff.1 selTarg (incSupEnds N v₀)
  have hn4 : nextW nAll rPayOff.1 ≤ nextW nAll rSelAgree.1 :=
    Nat.add_le_add_left hSAw.2.1.length_le nAll
  have h04 : 0 < nextW nAll rSelAgree.1 := lt_of_lt_of_le h03 hn4
  have hn04 : nextW nAll st.gs ≤ nextW nAll rSelAgree.1 := le_trans hn03 hn4
  have hSS_len' : st.selSlots.length ≤ 2 ^ L := by
    calc st.selSlots.length = st0.selSlots.length + depth * P.s_max := hLoop_len.2.1
      _ = depth * P.s_max := by simp [st0, s1InitState]
      _ ≤ 2 ^ L := hsel_bd
  have hSS_wf : ∀ s ∈ st.selSlots, s.WF (nextW nAll rSelAgree.1) L :=
    fun s hs => (hst.hselSlots s hs).mono hn04
  have hST_lt4 : ∀ w ∈ selTarg, w < nextW nAll rSelAgree.1 :=
    fun w hw => lt_of_lt_of_le (hST_lt w hw) hn4
  have hSSw := compactCheckStream_wf_out nAll L ι.1 rSelAgree.1 st.selSlots st.selOffWires selTarg
    hSAw.1 h04 hSS_len' hi1_2L (selTargetWires_len N v₀ a ι) hSS_wf
    (fun w hw => lt_of_lt_of_le (hst.hsel w hw) hn04) hST_lt4
  have hSSp := compactCheckStream_prefix_len nAll L ι.1 rSelAgree.1 st.selSlots st.selOffWires
    selTarg hSAw.1 h04 hSS_len' hst.hsel_len (fun s hs => (hst.hselSlots s hs).2.1)
  set rSelStr := compactCheckStream nAll L ι.1 rSelAgree.1 st.selSlots st.selOffWires selTarg
  have hn5 : nextW nAll rSelAgree.1 ≤ nextW nAll rSelStr.1 := Nat.add_le_add_left hSSw.2.1 nAll
  have h05 : 0 < nextW nAll rSelStr.1 := lt_of_lt_of_le h04 hn5
  have hn05 : nextW nAll st.gs ≤ nextW nAll rSelStr.1 := le_trans hn04 hn5
  have hPS_len : ∀ ep ∈ incSupEnds N v₀, (st.paySlots ep).length ≤ 2 ^ L := fun ep hep => by
    rw [hLoop_len.2.2 ep hep]; simp only [st0, s1InitState, List.length_nil, Nat.zero_add]
    exact hpay_bd
  have hPSw := checkPayStreamsList_wf_prefix_len N v₀ a ι L nAll B_pay st.paySlots st.payOffWires
    (incSupEnds N v₀) rSelStr.1 hSSw.1 h05 hPS_len (fun ep _ => hi2_le ep.1)
    (fun ep _ => hi2_2L ep.1) (fun ep _ => hst.hpay_len ep.1)
    (fun ep _ s hs => (hst.hpaySlots ep s hs).mono hn05)
    (fun ep _ w hw => lt_of_lt_of_le (hst.hpay ep.1 w hw) hn05)
    (fun ep hep w hw => by have := payTargetWires_lt hep w hw; dsimp only [nextW]; omega)
  set rPayStr := checkPayStreamsList N v₀ a ι L nAll rSelStr.1 st.paySlots st.payOffWires
    (incSupEnds N v₀)
  have hn6 : nextW nAll rSelStr.1 ≤ nextW nAll rPayStr.1 :=
    Nat.add_le_add_left hPSw.2.1.length_le nAll
  have hn06 : nextW nAll st.gs ≤ nextW nAll rPayStr.1 := le_trans hn05 hn6
  have hpref_pay : st.gs <+: rPayStr.1 :=
    hCp.trans (hSOp.1.trans (hPOw.2.1.trans (hSAw.2.1.trans (hSSp.1.trans hPSw.2.1))))
  obtain ⟨ePre, hxPre⟩ := wireExt_of_prefix hm hPSw.1 hpref_pay
  set checks := [st.allFProdWire, rSelOff.2, rSelStr.2] ++
    rPayOff.2 ++ rSelAgree.2 ++ rPayStr.2
  have hchk_lt : ∀ w ∈ checks, w < nextW nAll rPayStr.1 := by
    intro w hw
    simp only [checks, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with (((hw0 | hw1) | hw2) | hw3)
    · rcases hw0 with rfl | rfl | rfl
      · exact lt_of_lt_of_le hst.hfprod hn06
      · exact lt_of_lt_of_le hSOw.2.2 (le_trans hn3 (le_trans hn4 (le_trans hn5 hn6)))
      · exact lt_of_lt_of_le hSSw.2.2 hn6
    · exact lt_of_lt_of_le (hPOw.2.2.2.1 w hw1) (le_trans hn4 (le_trans hn5 hn6))
    · exact lt_of_lt_of_le (hSAw.2.2.2.1 w hw2) (le_trans hn5 hn6)
    · exact hPSw.2.2.2.1 w hw3
  obtain ⟨eAll, hxAll, _, hwAll, heAll⟩ := allAndList_spec nAll checks rPayStr.1 st.allValidWire
    hxPre.1 (lt_of_lt_of_le hst.hvalid hn06) hchk_lt
  set rAll := allAndList nAll rPayStr.1 st.allValidWire checks
  obtain ⟨eOut, hxOut, hlOut, _, heOut⟩ := mkAnd_spec hxAll.1 hwAll hwAll
  have hpos : 0 < (mkAnd nAll rAll.1 rAll.2 rAll.2).1.length := by
    simp [mkAnd, emitGate]
  have hlast := evalTermGates_getLastD_of_envMatches hxOut.1 hpos
  have heOut_eq : (mkAnd nAll rAll.1 rAll.2 rAll.2).2 =
      nAll + (mkAnd nAll rAll.1 rAll.2 rAll.2).1.length - 1 := by
    simp [mkAnd, emitGate, nextW]
  dsimp only [buildS1FinalCheck]
  rw [hlast, ← heOut_eq, heOut, Bool.and_self]
  by_contra htrue
  have htrue' : eAll rAll.2 = true := Bool.eq_true_of_not_eq_false htrue
  have hacc : ePre st.allValidWire = true := (heAll.mp htrue').1
  rw [hxPre.2.2 _ hst.hvalid, hfalse] at hacc
  cases hacc

private lemma evalPay_congr_leaf {N : WireNetworkSpec} {d : N.I → ℕ} {depth : ℕ}
    {T : AdaptiveTree N d depth} {L₁ L₂ : TreeLeaf T} (hL : L₁ = L₂)
    (v₀ : N.V) (de : DemAssign N (fun i => depth * d i))
    {ι2 : N.E → ℕ} (h₁ : L₁.payWidths = ι2) (h₂ : L₂.payWidths = ι2)
    (se : SupAssign N ι2) :
    TreeLeaf.evalPay L₁ v₀ de
        (fun e => ((se e).1 ∘ Fin.cast (congrFun h₁.symm e).symm,
          (se e).2 ∘ Fin.cast (congrFun h₁.symm e).symm)) =
      TreeLeaf.evalPay L₂ v₀ de
        (fun e => ((se e).1 ∘ Fin.cast (congrFun h₂.symm e).symm,
          (se e).2 ∘ Fin.cast (congrFun h₂.symm e).symm)) := by
  subst hL; rfl

private lemma buildS1FinalCheck_eval_true_implies {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L depth : ℕ) (ι : ℕ × (N.E → ℕ))
    (hdepth : 0 < depth) (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L)
    (hv_bd : depth * (P.s_max + P.S_max) < 2 ^ L)
    (hi1_2L : ι.1 < 2 ^ L) (hi2_2L : ∀ e, ι.2 e < 2 ^ L)
    {hle : ∀ i, a i ≤ depth * T.d_vec gI i} {C₀ : ℝ}
    {hbd : ∀ L_lf : TreeLeaf (ratTemplateTree T gI depth 0),
      Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
        H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + C₀}
    (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    (z : Fin (depth * s1StepHid P v₀) → Bool)
    (heval : (evalTermGates (buildS1FinalCheck T P gI v₀ a L (incNumIn N a ι v₀)
      (incNumIn N a ι v₀ + depth * s1StepHid P v₀)
      (incNumIn N a ι v₀ + depth * s1StepHid P v₀) depth ι).1
      (List.ofFn (packIncAssign N v₀ a ι de se) ++ List.ofFn z)).getLastD false = true) :
    let n₀ := incNumIn N a ι v₀
    let nAll := n₀ + depth * s1StepHid P v₀
    let st0 := s1InitState N L nAll
    let st := buildS1Loop T P gI v₀ a L n₀ nAll nAll depth st0
    let init := List.ofFn (packIncAssign N v₀ a ι de se) ++ List.ofFn z
    let R := adaptiveTree_to_outerRealization (ratTemplateTree T gI depth 0) hle hbd
    R.K ι v₀ de se = 1 ∧
      ∃ (env0 e1 : ℕ → Bool) (L_sub : TreeLeaf (ratTemplateTree T gI depth 0))
        (payMid : (N.E × Bool) → List Bool),
        EnvMatches nAll st0.gs init env0 ∧
        (∀ (w : ℕ) (hw : w < n₀), env0 w = packIncAssign N v₀ a ι de se ⟨w, hw⟩) ∧
        (∀ k : Fin (depth * s1StepHid P v₀), env0 (n₀ + k.val) = z k) ∧
        env0 nAll = false ∧
        WireExt nAll st0.gs init env0 st.gs e1 ∧
        e1 st.allValidWire = true ∧
        SlotStreamEncodes e1 st.selSlots 0 L_sub.selCode ∧
        (∀ ep ∈ incSupEnds N v₀, (payMid ep).length = L_sub.payWidths ep.1 ∧
          SlotStreamEncodes e1 (st.paySlots ep) 0 (payMid ep)) ∧
        L_sub.selCode = (selTargetWires N v₀ a ι).map env0 ∧
        (∀ ep ∈ incSupEnds N v₀, payMid ep = (payTargetWires N v₀ a ι ep).map env0) := by
  dsimp only
  set n₀ := incNumIn N a ι v₀
  set nAll := n₀ + depth * s1StepHid P v₀
  set init := List.ofFn (packIncAssign N v₀ a ι de se) ++ List.ofFn z
  have hinit_len : init.length = nAll := by
    simp only [init, List.length_append, List.length_ofFn, n₀, nAll]
  have h0_nAll : 0 < nAll := by
    have hbp : 0 < s1StepHid P v₀ := by dsimp only [s1StepHid]; have := P.hbj_pos; omega
    have : 1 ≤ depth * s1StepHid P v₀ := Nat.mul_pos hdepth hbp
    omega
  have hdem : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ := by
    dsimp only [n₀, incNumIn]; omega
  have hsel_bd : depth * P.s_max < 2 ^ L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left depth (Nat.le_add_right _ _)) hv_bd
  have hpay_bd : depth * P.S_max < 2 ^ L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left depth (Nat.le_add_left _ _)) hv_bd
  have hInit := s1InitState_wf N L nAll h0_nAll
  obtain ⟨env0, hm0, hfalse0, hv0, hso0, hpo0, hval0, hfp0, hss0, hps0⟩ :=
    s1InitState_spec N L nAll h0_nAll hinit_len
  have henv0_in : ∀ (w : ℕ) (hw : w < n₀),
      env0 w = packIncAssign N v₀ a ι de se ⟨w, hw⟩ := fun w hw => by
    have h1 := hm0.2 w (Nat.lt_trans hw (lt_of_le_of_lt (Nat.le_add_right _ _) hInit.2.2))
    rw [evalTermGates_getD_lt _ _ _ (by rw [hinit_len]; omega)] at h1
    rw [← h1]
    simp only [init, list_getD_append_left (by rw [List.length_ofFn]; exact hw : w <
      (List.ofFn (packIncAssign N v₀ a ι de se)).length)]
    have hw' : w < incNumIn N a ι v₀ := hw
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw', ↓reduceDIte,
      Option.getD_some]
  have henv0_z : ∀ k : Fin (depth * s1StepHid P v₀), env0 (n₀ + k.val) = z k := fun k => by
    have hk_lt : n₀ + k.val < nAll := by dsimp only [nAll]; omega
    have h1 := hm0.2 (n₀ + k.val) (Nat.lt_trans hk_lt hInit.2.2)
    rw [evalTermGates_getD_lt _ _ _ (by rw [hinit_len]; exact hk_lt)] at h1
    rw [← h1]
    simp only [init]
    have hlen_l : (List.ofFn (packIncAssign N v₀ a ι de se)).length = n₀ := by simp [n₀]
    rw [list_getD_append_right (by rw [hlen_l]; omega), hlen_l, Nat.add_sub_cancel_left]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, ↓reduceDIte,
      Option.getD_some]
  have hde_src : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
      env0 (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1) := fun i hi k hk => by
    rw [henv0_in _ (demSrcOff_lt hi hk)]
    exact packIncAssign_demSrc de se hi hk
  have hde_dst : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
      env0 (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1) := fun i hi k hk => by
    rw [henv0_in _ (demDstOff_lt hi hk)]
    exact packIncAssign_demDst de se hi hk
  obtain ⟨e1, hx1, hst1, _, hsel1_len, hpay1_len, hsound1⟩ :=
    buildS1Loop_sound T P gI v₀ a L n₀ nAll nAll depth depth (s1InitState N L nAll)
      (fun _ => 0) 0 (fun _ => 0) [] (fun _ => []) hInit.1 hm0 (le_refl _)
      (Nat.le_add_right _ _) (le_refl _) hdem hInit.2.2 hfalse0 hbsL hbSL hv0 hso0 hpo0 rfl
      (fun _ => rfl) (fun _ => hss0) (fun _ ep _ => hps0 ep) (by simpa using hsel_bd)
      (fun _ => by simpa using hpay_bd) (fun _ => by simpa using hv_bd) de hde_src hde_dst
  set st0 := s1InitState N L nAll
  set st := buildS1Loop T P gI v₀ a L n₀ nAll nAll depth st0
  have hB_pay : ∃ B_pay, ι.1 ≤ B_pay ∧ ∀ e, ι.2 e ≤ B_pay :=
    ⟨ι.1 + Finset.univ.sup ι.2, Nat.le_add_right _ _, fun e =>
      le_trans (Finset.le_sup (Finset.mem_univ e)) (Nat.le_add_left _ _)⟩
  rcases hB_pay with ⟨B_pay, hi1_le, hi2_le⟩
  have hval1 : e1 st.allValidWire = true := by
    by_contra hnv
    have hfv : e1 st.allValidWire = false := Bool.eq_false_of_not_eq_true hnv
    have hbad := buildS1FinalCheck_false_allValid T P gI v₀ a L n₀ nAll depth B_pay ι
      hdepth (le_refl _) (le_refl _) hbsL hbSL hsel_bd.le hpay_bd.le hi1_le hi2_le
      hi1_2L.le (fun e => (hi2_2L e).le) hx1.1 hfv
    rw [hbad] at heval; cases heval
  obtain ⟨_, L_sub, payMid, hso1, hpo1, hss1, hps1, hfp1⟩ := hsound1 hval1
  have hn0_all : n₀ ≤ nAll := Nat.le_add_right _ _
  have h_nAll_st : nAll ≤ nextW nAll st.gs :=
    le_of_lt (lt_of_lt_of_le hInit.2.2 (Nat.add_le_add_left hx1.2.1 nAll))
  have hCw := constNatWires_spec hx1.1 hst1.h0 L ι.1
  obtain ⟨e2, hx2, _, hC_len, hw2, he2⟩ := hCw
  rw [Nat.mod_eq_of_lt hi1_2L] at he2
  set rSelOffC := constNatWires nAll st.gs L ι.1
  have hn2 : nextW nAll st.gs ≤ nextW nAll rSelOffC.1 := Nat.add_le_add_left hx2.2.1 nAll
  have h02 : 0 < nextW nAll rSelOffC.1 := lt_of_lt_of_le hst1.h0 hn2
  have hSO_eq : st.selOffWires.length = rSelOffC.2.length := by rw [hst1.hsel_len, hC_len]
  obtain ⟨e3, hx3, _, hw3, he3⟩ := eqVecAllOK_spec nAll hx2.1 h02 st.selOffWires rSelOffC.2
    hSO_eq (fun w hw => lt_of_lt_of_le (hst1.hsel w hw) hn2) hw2
  set rSelOff := eqVecAllOK nAll rSelOffC.1 st.selOffWires rSelOffC.2
  have hx13 := wireExt_trans hx2 hx3
  have hn3 : nextW nAll st.gs ≤ nextW nAll rSelOff.1 := Nat.add_le_add_left hx13.2.1 nAll
  have h03 : 0 < nextW nAll rSelOff.1 := lt_of_lt_of_le hst1.h0 hn3
  obtain ⟨e4, hx4, hw4, he4⟩ := checkPayOffsList_spec N L nAll st.payOffWires ι.2 (allEdges N)
    rSelOff.1 hx3.1 h03 (fun e _ => hst1.hpay_len e) (fun e _ => hi2_2L e)
    (fun e _ w hw => lt_of_lt_of_le (hst1.hpay e w hw) hn3)
  set rPayOff := checkPayOffsList N L nAll rSelOff.1 st.payOffWires ι.2 (allEdges N)
  have hx14 := wireExt_trans hx13 hx4
  have hn4 : nextW nAll st.gs ≤ nextW nAll rPayOff.1 := Nat.add_le_add_left hx14.2.1 nAll
  have h04 : 0 < nextW nAll rPayOff.1 := lt_of_lt_of_le hst1.h0 hn4
  set selTarg := selTargetWires N v₀ a ι
  have hST_lt1 : ∀ w ∈ selTarg, w < nextW nAll st.gs := fun w hw => by
    have := selTargetWires_lt w hw; exact lt_of_lt_of_le this (le_trans hn0_all h_nAll_st)
  have hST_lt4 : ∀ w ∈ selTarg, w < nextW nAll rPayOff.1 :=
    fun w hw => lt_of_lt_of_le (hST_lt1 w hw) hn4
  have hEP_lt4 : ∀ ep ∈ incSupEnds N v₀, ∀ w ∈ epSelWires N v₀ a ι ep, w < nextW nAll rPayOff.1 :=
    fun ep hep w hw => by
      have := epSelWires_lt hep w hw
      exact lt_of_lt_of_le this (le_trans hn0_all (le_trans h_nAll_st hn4))
  obtain ⟨e5, hx5, hw5, he5⟩ := checkSelAgreeList_spec N v₀ a ι nAll selTarg
    (selTargetWires_len N v₀ a ι) (incSupEnds N v₀) rPayOff.1 hx4.1 h04 hEP_lt4 hST_lt4
  set rSelAgree := checkSelAgreeList N v₀ a ι nAll rPayOff.1 selTarg (incSupEnds N v₀)
  have hx15 := wireExt_trans hx14 hx5
  have hn5 : nextW nAll st.gs ≤ nextW nAll rSelAgree.1 := Nat.add_le_add_left hx15.2.1 nAll
  have h05 : 0 < nextW nAll rSelAgree.1 := lt_of_lt_of_le hst1.h0 hn5
  have hst_sel_lt : st.selSlots.length < 2 ^ L := by
    rw [hsel1_len]; simp only [st0, s1InitState, List.length_nil, Nat.zero_add]; exact hsel_bd
  have hst_pay_lt : ∀ ep ∈ incSupEnds N v₀, (st.paySlots ep).length < 2 ^ L := fun ep hep => by
    rw [hpay1_len ep hep]; simp only [st0, s1InitState, List.length_nil, Nat.zero_add]
    exact hpay_bd
  have hss_e5 : SlotStreamEncodes e5 st.selSlots 0 L_sub.selCode := by
    rw [List.nil_append] at hss1
    exact slotStreamEncodes_mono_ext hx15 hst1.hselSlots hss1
  have hsel_bits5 : L_sub.selCode.length = bitsToNat (st.selOffWires.map e5) := by
    rw [wireExt_map_eval hx15 hst1.hsel, hso1]; simp
  obtain ⟨e6, hx6, _, hw6, he6⟩ := compactCheckStream_of_slotStream nAll L ι.1 hx5.1 h05
    st.selSlots st.selOffWires selTarg L_sub.selCode hss_e5 hsel_bits5 hst_sel_lt hi1_2L
    hst1.hsel_len (selTargetWires_len N v₀ a ι)
    (fun s hs => (hst1.hselSlots s hs).mono hn5)
    (fun w hw => lt_of_lt_of_le (hst1.hsel w hw) hn5)
    (fun w hw => lt_of_lt_of_le (hST_lt1 w hw) hn5)
  set rSelStr := compactCheckStream nAll L ι.1 rSelAgree.1 st.selSlots st.selOffWires selTarg
  have hx16 := wireExt_trans hx15 hx6
  have hn6 : nextW nAll st.gs ≤ nextW nAll rSelStr.1 := Nat.add_le_add_left hx16.2.1 nAll
  have h06 : 0 < nextW nAll rSelStr.1 := lt_of_lt_of_le hst1.h0 hn6
  have hps_e6 : ∀ ep ∈ incSupEnds N v₀, SlotStreamEncodes e6 (st.paySlots ep) 0 (payMid ep) :=
    fun ep hep => by
      have hsub := (hps1 ep hep).2
      rw [List.nil_append] at hsub
      exact slotStreamEncodes_mono_ext hx16 (hst1.hpaySlots ep) hsub
  have hpay_bits6 : ∀ ep ∈ incSupEnds N v₀,
      (payMid ep).length = bitsToNat ((st.payOffWires ep.1).map e6) := fun ep hep => by
    rw [wireExt_map_eval hx16 (hst1.hpay ep.1), hpo1 ep.1]
    simp [(hps1 ep hep).1]
  have hPT_lt6 : ∀ ep ∈ incSupEnds N v₀,
      ∀ w ∈ payTargetWires N v₀ a ι ep, w < nextW nAll rSelStr.1 :=
    fun ep hep w hw => by
      have := payTargetWires_lt hep w hw
      exact lt_of_lt_of_le this (le_trans hn0_all (le_trans h_nAll_st hn6))
  obtain ⟨e7, hx7, hw7, he7⟩ := checkPayStreamsList_spec N v₀ a ι L nAll st.paySlots st.payOffWires
    payMid (incSupEnds N v₀) rSelStr.1 hx6.1 h06 hps_e6 hpay_bits6 hst_pay_lt
    (fun ep _ => hi2_2L ep.1) (fun ep _ => hst1.hpay_len ep.1)
    (fun ep _ s hs => (hst1.hpaySlots ep s hs).mono hn6)
    (fun ep _ w hw => lt_of_lt_of_le (hst1.hpay ep.1 w hw) hn6) hPT_lt6
  set rPayStr := checkPayStreamsList N v₀ a ι L nAll rSelStr.1 st.paySlots st.payOffWires
    (incSupEnds N v₀)
  have hx17 := wireExt_trans hx16 hx7
  have hx27 := wireExt_trans hx3 (wireExt_trans hx4 (wireExt_trans hx5 (wireExt_trans hx6 hx7)))
  have hx37 := wireExt_trans hx4 (wireExt_trans hx5 (wireExt_trans hx6 hx7))
  have hx47 := wireExt_trans hx5 (wireExt_trans hx6 hx7)
  have hx57 := wireExt_trans hx6 hx7
  have hn7 : nextW nAll st.gs ≤ nextW nAll rPayStr.1 := Nat.add_le_add_left hx17.2.1 nAll
  set checks := [st.allFProdWire, rSelOff.2, rSelStr.2] ++
    rPayOff.2 ++ rSelAgree.2 ++ rPayStr.2
  have hchk_lt : ∀ w ∈ checks, w < nextW nAll rPayStr.1 := by
    intro w hw
    simp only [checks, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with (((hw0 | hw1) | hw2) | hw3)
    · rcases hw0 with rfl | rfl | rfl
      · exact lt_of_lt_of_le hst1.hfprod hn7
      · exact lt_of_lt_of_le hw3 (Nat.add_le_add_left hx37.2.1 nAll)
      · exact lt_of_lt_of_le hw6 (Nat.add_le_add_left hx7.2.1 nAll)
    · exact lt_of_lt_of_le (hw4 w hw1) (Nat.add_le_add_left hx47.2.1 nAll)
    · exact lt_of_lt_of_le (hw5 w hw2) (Nat.add_le_add_left hx57.2.1 nAll)
    · exact hw7 w hw3
  obtain ⟨e8, hx8, _, hw8, he8⟩ := allAndList_spec nAll checks rPayStr.1 st.allValidWire
    hx7.1 (lt_of_lt_of_le hst1.hvalid hn7) hchk_lt
  set rAll := allAndList nAll rPayStr.1 st.allValidWire checks
  obtain ⟨e9, hx9, _, _, he9⟩ := mkAnd_spec hx8.1 hw8 hw8
  have hpos : 0 < (mkAnd nAll rAll.1 rAll.2 rAll.2).1.length := by simp [mkAnd, emitGate]
  have hlast := evalTermGates_getLastD_of_envMatches hx9.1 hpos
  have heOut_eq : (mkAnd nAll rAll.1 rAll.2 rAll.2).2 =
      nAll + (mkAnd nAll rAll.1 rAll.2 rAll.2).1.length - 1 := by
    simp [mkAnd, emitGate, nextW]
  dsimp only [buildS1FinalCheck] at heval
  rw [hlast, ← heOut_eq, he9, Bool.and_self] at heval
  have hall_true := (he8.mp heval).2
  have hfprod_true : e1 st.allFProdWire = true := by
    have h := hall_true st.allFProdWire (by simp [checks])
    rwa [hx17.2.2 _ hst1.hfprod] at h
  have hrso_true : e3 rSelOff.2 = true := by
    have h := hall_true rSelOff.2 (by simp [checks])
    rwa [hx37.2.2 _ hw3] at h
  have hrss_true : e6 rSelStr.2 = true := by
    have h := hall_true rSelStr.2 (by simp [checks])
    rwa [hx7.2.2 _ hw6] at h
  have hrpo_true : ∀ w ∈ rPayOff.2, e4 w = true := fun w hw => by
    have h := hall_true w (by simp [checks, hw])
    rwa [hx47.2.2 _ (hw4 w hw)] at h
  have hrsa_true : ∀ w ∈ rSelAgree.2, e5 w = true := fun w hw => by
    have h := hall_true w (by simp [checks, hw])
    rwa [hx57.2.2 _ (hw5 w hw)] at h
  have hrps_true : ∀ w ∈ rPayStr.2, e7 w = true := fun w hw =>
    hall_true w (by simp [checks, hw])
  have hsel_len_eq : L_sub.selCode.length = ι.1 := by
    have h1 := he3.mp hrso_true
    have h2 : st.selOffWires.map e2 = st.selOffWires.map e1 :=
      wireExt_map_eval hx2 hst1.hsel
    have h3 : rSelOffC.2.map e2 = (constNatWires nAll st.gs L ι.1).2.map e2 := rfl
    have hbn := congrArg bitsToNat h1
    rw [h2, he2, hso1] at hbn
    simpa using hbn
  have hpay_len_eq : L_sub.payWidths = ι.2 := by
    funext e
    have h1 := (he4.mp hrpo_true) e (mem_allEdges N e)
    rw [wireExt_map_eval hx13 (hst1.hpay e), hpo1 e] at h1
    simpa using h1
  have hsel_agree_raw := (he5.mp hrsa_true)
  have hsel_str_eq : L_sub.selCode = selTarg.map e5 := he6.mp hrss_true
  have hpay_str_eq : ∀ ep ∈ incSupEnds N v₀, payMid ep = (payTargetWires N v₀ a ι ep).map e6 :=
    he7.mp hrps_true
  have hST_e5_e0 : selTarg.map e5 = selTarg.map env0 := by
    have hx05 := wireExt_trans hx1 hx15
    exact wireExt_map_eval hx05 (fun w hw => lt_of_lt_of_le (selTargetWires_lt w hw)
      (le_trans hn0_all hInit.2.2.le))
  have hPT_e6_e0 : ∀ ep ∈ incSupEnds N v₀,
      (payTargetWires N v₀ a ι ep).map e6 = (payTargetWires N v₀ a ι ep).map env0 :=
    fun ep hep => by
      have hx06 := wireExt_trans hx1 hx16
      exact wireExt_map_eval hx06 (fun w hw => lt_of_lt_of_le (payTargetWires_lt hep w hw)
        (le_trans hn0_all hInit.2.2.le))
  have hEP_e4_e0 : ∀ ep ∈ incSupEnds N v₀,
      (epSelWires N v₀ a ι ep).map e4 = (epSelWires N v₀ a ι ep).map env0 := fun ep hep => by
    have hx04 := wireExt_trans hx1 hx14
    exact wireExt_map_eval hx04 (fun w hw => lt_of_lt_of_le (epSelWires_lt hep w hw)
      (le_trans hn0_all hInit.2.2.le))
  have hST_e4_e0 : selTarg.map e4 = selTarg.map env0 := by
    have hx04 := wireExt_trans hx1 hx14
    exact wireExt_map_eval hx04 (fun w hw => lt_of_lt_of_le (selTargetWires_lt w hw)
      (le_trans hn0_all hInit.2.2.le))
  have hsel_code_e0 : L_sub.selCode = selTarg.map env0 := hsel_str_eq.trans hST_e5_e0
  have hpay_mid_e0 : ∀ ep ∈ incSupEnds N v₀, payMid ep = (payTargetWires N v₀ a ι ep).map env0 :=
    fun ep hep => (hpay_str_eq ep hep).trans (hPT_e6_e0 ep hep)
  have hAgree : (∀ e : N.E, N.supSrc e = v₀ →
        (splitFinAdd (se e).1).1 = selEndAt v₀ se (N.every_vertex_has_edge v₀).choose) ∧
      (∀ e : N.E, N.supDst e = v₀ →
        (splitFinAdd (se e).2).1 = selEndAt v₀ se (N.every_vertex_has_edge v₀).choose) := by
    constructor <;> intro e he
    · have hep : (e, false) ∈ incSupEnds N v₀ :=
        (mem_incSupEnds N v₀ (e, false)).mpr (Or.inl ⟨rfl, he⟩)
      have h1 := hsel_agree_raw (e, false) hep
      rw [hEP_e4_e0 _ hep, hST_e4_e0, epSelWires_map_pack de se hep henv0_in,
        selTargetWires_map_pack de se henv0_in] at h1
      simpa using (list_ofFn_decide_inj _ _).mp h1
    · have hep : (e, true) ∈ incSupEnds N v₀ :=
        (mem_incSupEnds N v₀ (e, true)).mpr (Or.inr ⟨rfl, he⟩)
      have h1 := hsel_agree_raw (e, true) hep
      rw [hEP_e4_e0 _ hep, hST_e4_e0, epSelWires_map_pack de se hep henv0_in,
        selTargetWires_map_pack de se henv0_in] at h1
      simpa using (list_ofFn_decide_inj _ _).mp h1
  have hLeaf : ∃ L' : TreeLeaf (ratTemplateTree T gI depth 0),
      L'.selCode = List.ofFn (fun k =>
        decide (selEndAt v₀ se (N.every_vertex_has_edge v₀).choose k = 1)) ∧
      L'.payWidths = ι.2 := by
    refine ⟨L_sub, ?_, hpay_len_eq⟩
    rw [hsel_code_e0, selTargetWires_map_pack de se henv0_in]
  have hL_eq : hLeaf.choose = L_sub := by
    have h1 := hLeaf.choose_spec.1
    have h2 : L_sub.selCode = List.ofFn (fun k =>
        decide (selEndAt v₀ se (N.every_vertex_has_edge v₀).choose k = 1)) := by
      rw [hsel_code_e0, selTargetWires_map_pack de se henv0_in]
    have hlen_sub : hLeaf.choose.selCode = L_sub.selCode := by
      rw [h1, h2]
    have heq_app : hLeaf.choose.selCode ++ [] = L_sub.selCode ++ [] := by simp [hlen_sub]
    exact (TreeLeaf.selCode_unique_prefix (ratTemplateTree T gI depth 0)
      hLeaf.choose L_sub [] [] heq_app).1
  have hevalPay1 : TreeLeaf.evalPay L_sub v₀
      (prefixDemAssign (padDemAssign (T.d_vec gI) depth de) depth (le_refl depth))
      (supAssignOfMid N L_sub.payWidths payMid) = 1 := by
    have h1 := hfp1
    rw [hfprod_true, hfp0, Bool.true_and, eq_comm, decide_eq_true_eq] at h1
    exact h1
  have hK1 : (adaptiveTree_to_outerRealization (ratTemplateTree T gI depth 0) hle hbd).K
      ι v₀ de se = 1 := by
    dsimp only [adaptiveTree_to_outerRealization]
    rw [dif_pos hAgree, dif_pos hLeaf]
    have hcongr := evalPay_congr_leaf hL_eq v₀
      (fun i k => if h : k.val < a i then de.1 i ⟨k.val, h⟩ else 0,
       fun i k => if h : k.val < a i then de.2 i ⟨k.val, h⟩ else 0)
      hLeaf.choose_spec.2 hpay_len_eq
      (fun e => ((splitFinAdd (se e).1).2, (splitFinAdd (se e).2).2))
    have hpay_eq := supAssignOfMid_evalPay_eq de se henv0_in L_sub hpay_len_eq payMid hpay_mid_e0
    exact hcongr.trans (hpay_eq.symm.trans hevalPay1)
  refine ⟨hK1, env0, e1, L_sub, payMid, hm0, henv0_in, henv0_z, hfalse0, hx1, hval1, ?_, hps1,
    hsel_code_e0, hpay_mid_e0⟩
  simpa using hss1

private lemma slotStreamEncodes_unique_bits {env : ℕ → Bool} {slots : List CompactSlot}
    {off₀ : ℕ} {b₁ b₂ : List Bool}
    (h₁ : SlotStreamEncodes env slots off₀ b₁)
    (h₂ : SlotStreamEncodes env slots off₀ b₂) : b₁ = b₂ := by
  rcases h₁ with ⟨act₁, dest₁, val₁, d₁⟩
  rcases h₂ with ⟨act₂, dest₂, val₂, d₂⟩
  have hlen_le : ∀ {x y : List Bool} {ax ay : ℕ → Prop} {dx dy : ℕ → ℕ} {vx vy : ℕ → Bool},
      SlotStreamData env slots off₀ x ax dx vx →
      SlotStreamData env slots off₀ y ay dy vy → x.length ≤ y.length := by
    intro x y ax ay dx dy vx vy dx' dy'
    cases hx : x.length with
    | zero => exact Nat.zero_le _
    | succ u =>
      obtain ⟨m, hm, hax, hdx, _⟩ := dx'.hsurj u (by rw [hx]; exact Nat.lt_succ_self u)
      have hay : ay m := (dy'.hslot m hm).1.mp ((dx'.hslot m hm).1.mpr hax)
      have hdy : dy m = off₀ + u := by
        rw [← ((dy'.hslot m hm).2 hay).1, ((dx'.hslot m hm).2 hax).1, hdx]
      have hlt := (dy'.hdest m hm hay).2.1
      omega
  have hlen : b₁.length = b₂.length := Nat.le_antisymm (hlen_le d₁ d₂) (hlen_le d₂ d₁)
  apply List.ext_getElem hlen
  intro u hu1 hu2
  obtain ⟨m₁, hm₁, ha₁, hd₁, hv₁⟩ := d₁.hsurj u hu1
  obtain ⟨m₂, hm₂, ha₂, hd₂, hv₂⟩ := d₂.hsurj u hu2
  have ha₂_in1 : act₁ m₂ := (d₁.hslot m₂ hm₂).1.mp ((d₂.hslot m₂ hm₂).1.mpr ha₂)
  have hdeq : dest₁ m₁ = dest₁ m₂ := by
    rw [hd₁, ← ((d₁.hslot m₂ hm₂).2 ha₂_in1).1, ((d₂.hslot m₂ hm₂).2 ha₂).1, hd₂]
  have hm_eq : m₁ = m₂ := by
    rcases Nat.lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · exact absurd hdeq (Nat.ne_of_lt (d₁.hmono m₁ m₂ hlt hm₁ hm₂ ha₁ ha₂_in1).1)
    · exact heq
    · exact absurd hdeq.symm (Nat.ne_of_lt (d₁.hmono m₂ m₁ hgt hm₂ hm₁ ha₂_in1 ha₁).1)
  subst hm_eq
  have hv : b₁.getD u false = b₂.getD u false := by
    rw [← hv₁, ← hv₂, ← ((d₁.hslot m₁ hm₁).2 ha₁).2, ((d₂.hslot m₁ hm₁).2 ha₂).2]
  simpa [List.getD, hu1, hu2] using hv

private lemma buildS1FinalCheck_eval_unique {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L depth : ℕ) (ι : ℕ × (N.E → ℕ))
    (hdepth : 0 < depth) (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L)
    (hv_bd : depth * (P.s_max + P.S_max) < 2 ^ L)
    (hi1_2L : ι.1 < 2 ^ L) (hi2_2L : ∀ e, ι.2 e < 2 ^ L)
    {hle : ∀ i, a i ≤ depth * T.d_vec gI i} {C₀ : ℝ}
    {hbd : ∀ L_lf : TreeLeaf (ratTemplateTree T gI depth 0),
      Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
        H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + C₀}
    (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    (z₁ z₂ : Fin (depth * s1StepHid P v₀) → Bool)
    (he₁ : (evalTermGates (buildS1FinalCheck T P gI v₀ a L (incNumIn N a ι v₀)
      (incNumIn N a ι v₀ + depth * s1StepHid P v₀)
      (incNumIn N a ι v₀ + depth * s1StepHid P v₀) depth ι).1
      (List.ofFn (packIncAssign N v₀ a ι de se) ++ List.ofFn z₁)).getLastD false = true)
    (he₂ : (evalTermGates (buildS1FinalCheck T P gI v₀ a L (incNumIn N a ι v₀)
      (incNumIn N a ι v₀ + depth * s1StepHid P v₀)
      (incNumIn N a ι v₀ + depth * s1StepHid P v₀) depth ι).1
      (List.ofFn (packIncAssign N v₀ a ι de se) ++ List.ofFn z₂)).getLastD false = true) :
    z₁ = z₂ := by
  obtain ⟨_, env₁, e₁, L₁, p₁, hm₁, hin₁, hz₁, hf₁, hx₁, hv₁, hss₁, hps₁, hsl₁, hpl₁⟩ :=
    @buildS1FinalCheck_eval_true_implies N H' T P gI v₀ a L depth ι hdepth hbsL hbSL hv_bd
      hi1_2L hi2_2L hle C₀ hbd de se z₁ he₁
  obtain ⟨_, env₂, e₂, L₂, p₂, hm₂, hin₂, hz₂, hf₂, hx₂, hv₂, hss₂, hps₂, hsl₂, hpl₂⟩ :=
    @buildS1FinalCheck_eval_true_implies N H' T P gI v₀ a L depth ι hdepth hbsL hbSL hv_bd
      hi1_2L hi2_2L hle C₀ hbd de se z₂ he₂
  set n₀ := incNumIn N a ι v₀
  set nAll := n₀ + depth * s1StepHid P v₀
  have h0_nAll : 0 < nAll := by
    have hbp : 0 < s1StepHid P v₀ := by dsimp only [s1StepHid]; have := P.hbj_pos; omega
    have : 1 ≤ depth * s1StepHid P v₀ := Nat.mul_pos hdepth hbp
    omega
  have hdem : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ := by
    dsimp only [n₀, incNumIn]; omega
  have hsel_bd : depth * P.s_max < 2 ^ L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left depth (Nat.le_add_right _ _)) hv_bd
  have hpay_bd : depth * P.S_max < 2 ^ L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left depth (Nat.le_add_left _ _)) hv_bd
  have hInit := s1InitState_wf N L nAll h0_nAll
  have heq_in : ∀ w < n₀, env₁ w = env₂ w := fun w hw => by rw [hin₁ w hw, hin₂ w hw]
  have hinit₁ : (List.ofFn (packIncAssign N v₀ a ι de se) ++ List.ofFn z₁).length = nAll := by
    simp [n₀, nAll]
  have hinit₂ : (List.ofFn (packIncAssign N v₀ a ι de se) ++ List.ofFn z₂).length = nAll := by
    simp [n₀, nAll]
  obtain ⟨e0₁, hm0₁, hf0₁, hv0₁, hso0₁, hpo0₁, _, _, hss0₁, hps0₁⟩ :=
    s1InitState_spec N L nAll h0_nAll hinit₁
  obtain ⟨e0₂, hm0₂, hf0₂, hv0₂, hso0₂, hpo0₂, _, _, hss0₂, hps0₂⟩ :=
    s1InitState_spec N L nAll h0_nAll hinit₂
  have hcon1 : ∀ w < nextW nAll (s1InitState N L nAll).gs, env₁ w = e0₁ w :=
    envMatches_congr_lt hm₁ hm0₁
  have hcon2 : ∀ w < nextW nAll (s1InitState N L nAll).gs, env₂ w = e0₂ w :=
    envMatches_congr_lt hm₂ hm0₂
  have hde_src₁ : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
      env₁ (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1) := fun i hi k hk => by
    rw [hin₁ _ (demSrcOff_lt hi hk)]; exact packIncAssign_demSrc de se hi hk
  have hde_src₂ : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
      env₂ (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1) := fun i hi k hk => by
    rw [hin₂ _ (demSrcOff_lt hi hk)]; exact packIncAssign_demSrc de se hi hk
  have hde_dst₁ : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
      env₁ (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1) := fun i hi k hk => by
    rw [hin₁ _ (demDstOff_lt hi hk)]; exact packIncAssign_demDst de se hi hk
  have hde_dst₂ : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
      env₂ (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1) := fun i hi k hk => by
    rw [hin₂ _ (demDstOff_lt hi hk)]; exact packIncAssign_demDst de se hi hk
  have hv1 : ∀ e, bitsToNat (((s1InitState N L nAll).vWires e).map env₁) = 0 := fun e => by
    rw [List.map_congr_left fun w hw => hcon1 w (hInit.1.hv e w hw)]; exact hv0₁ e
  have hv2 : ∀ e, bitsToNat (((s1InitState N L nAll).vWires e).map env₂) = 0 := fun e => by
    rw [List.map_congr_left fun w hw => hcon2 w (hInit.1.hv e w hw)]; exact hv0₂ e
  have hso1 : bitsToNat ((s1InitState N L nAll).selOffWires.map env₁) = 0 := by
    rw [List.map_congr_left fun w hw => hcon1 w (hInit.1.hsel w hw)]; exact hso0₁
  have hso2 : bitsToNat ((s1InitState N L nAll).selOffWires.map env₂) = 0 := by
    rw [List.map_congr_left fun w hw => hcon2 w (hInit.1.hsel w hw)]; exact hso0₂
  have hpo1 : ∀ e, bitsToNat (((s1InitState N L nAll).payOffWires e).map env₁) = 0 := fun e => by
    rw [List.map_congr_left fun w hw => hcon1 w (hInit.1.hpay e w hw)]; exact hpo0₁ e
  have hpo2 : ∀ e, bitsToNat (((s1InitState N L nAll).payOffWires e).map env₂) = 0 := fun e => by
    rw [List.map_congr_left fun w hw => hcon2 w (hInit.1.hpay e w hw)]; exact hpo0₂ e
  have huniq := buildS1Loop_unique T P gI v₀ a L n₀ nAll nAll depth depth
    (s1InitState N L nAll) (fun _ => 0) 0 (fun _ => 0) [] (fun _ => [])
    hInit.1 hm₁ hm₂ (le_refl _) (Nat.le_add_right _ _) (le_refl _) hdem
    hInit.2.2 hf₁ hf₂ hbsL hbSL heq_in hv1 hv2 hso1 hso2 hpo1 hpo2 rfl (fun _ => rfl)
    (fun _ => slotStreamEncodes_nil _ 0)
    (fun _ => slotStreamEncodes_nil _ 0)
    (fun _ _ _ => slotStreamEncodes_nil _ 0)
    (fun _ _ _ => slotStreamEncodes_nil _ 0)
    (by simpa using hsel_bd) (fun _ => by simpa using hpay_bd) (fun _ => by simpa using hv_bd)
    de hde_src₁ hde_src₂ hde_dst₁ hde_dst₂ hx₁ hx₂ hv₁ hv₂
  have hmatch : ∀ (L₁' L₂' : TreeLeaf (ratTemplateTree T gI depth 0))
      (p₁' p₂' : (N.E × Bool) → List Bool),
      SlotStreamEncodes e₁ (buildS1Loop T P gI v₀ a L n₀ nAll nAll depth
        (s1InitState N L nAll)).selSlots 0 ([] ++ L₁'.selCode) →
      SlotStreamEncodes e₂ (buildS1Loop T P gI v₀ a L n₀ nAll nAll depth
        (s1InitState N L nAll)).selSlots 0 ([] ++ L₂'.selCode) →
      (∀ ep ∈ incSupEnds N v₀, (p₁' ep).length = L₁'.payWidths ep.1 ∧
        SlotStreamEncodes e₁ ((buildS1Loop T P gI v₀ a L n₀ nAll nAll depth
          (s1InitState N L nAll)).paySlots ep) 0 ([] ++ p₁' ep)) →
      (∀ ep ∈ incSupEnds N v₀, (p₂' ep).length = L₂'.payWidths ep.1 ∧
        SlotStreamEncodes e₂ ((buildS1Loop T P gI v₀ a L n₀ nAll nAll depth
          (s1InitState N L nAll)).paySlots ep) 0 ([] ++ p₂' ep)) →
      L₁'.selCode = L₂'.selCode ∧ ∀ ep ∈ incSupEnds N v₀, p₁' ep = p₂' ep := by
    intro L₁' L₂' p₁' p₂' hs₁' hs₂' hp₁' hp₂'
    have hs_eq1 := slotStreamEncodes_unique_bits (by simpa using hss₁) (by simpa using hs₁')
    have hs_eq2 := slotStreamEncodes_unique_bits (by simpa using hss₂) (by simpa using hs₂')
    have hst_eq : (selTargetWires N v₀ a ι).map env₁ = (selTargetWires N v₀ a ι).map env₂ := by
      apply List.map_congr_left
      intro w hw
      exact heq_in w (selTargetWires_lt w hw)
    refine ⟨by rw [← hs_eq1, ← hs_eq2, hsl₁, hsl₂, hst_eq], fun ep hep => ?_⟩
    have hp_eq1 := slotStreamEncodes_unique_bits
      (by simpa using (hps₁ ep hep).2) (by simpa using (hp₁' ep hep).2)
    have hp_eq2 := slotStreamEncodes_unique_bits
      (by simpa using (hps₂ ep hep).2) (by simpa using (hp₂' ep hep).2)
    have hpt_eq : (payTargetWires N v₀ a ι ep).map env₁ =
        (payTargetWires N v₀ a ι ep).map env₂ := by
      apply List.map_congr_left
      intro w hw
      exact heq_in w (payTargetWires_lt hep w hw)
    rw [← hp_eq1, ← hp_eq2, hpl₁ ep hep, hpl₂ ep hep, hpt_eq]
  have hw_eq := huniq hmatch
  funext k
  have hk_lt : n₀ + k.val < n₀ + depth * s1StepHid P v₀ := by omega
  rw [← hz₁ k, ← hz₂ k]
  exact hw_eq (n₀ + k.val) (Nat.le_add_right _ _) hk_lt

private lemma buildS1FinalCheck_eval_witness {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI) (v₀ : N.V)
    (a : N.I → ℕ) (L depth : ℕ) (ι : ℕ × (N.E → ℕ))
    (hdepth : 0 < depth) (hbsL : P.b_s ≤ L) (hbSL : P.b_S ≤ L)
    (hv_bd : depth * (P.s_max + P.S_max) < 2 ^ L)
    (hi1_2L : ι.1 < 2 ^ L) (hi2_2L : ∀ e, ι.2 e < 2 ^ L)
    {hle : ∀ i, a i ≤ depth * T.d_vec gI i} {C₀ : ℝ}
    {hbd : ∀ L_lf : TreeLeaf (ratTemplateTree T gI depth 0),
      Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
        H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + C₀}
    (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e))
    (hK1 : (adaptiveTree_to_outerRealization (ratTemplateTree T gI depth 0) hle hbd).K
      ι v₀ de se = 1) :
    ∃ z₀ : Fin (depth * s1StepHid P v₀) → Bool,
      (evalTermGates (buildS1FinalCheck T P gI v₀ a L (incNumIn N a ι v₀)
        (incNumIn N a ι v₀ + depth * s1StepHid P v₀)
        (incNumIn N a ι v₀ + depth * s1StepHid P v₀) depth ι).1
        (List.ofFn (packIncAssign N v₀ a ι de se) ++ List.ofFn z₀)).getLastD false = true := by
  dsimp only [adaptiveTree_to_outerRealization] at hK1
  split_ifs at hK1 with hAgree hLeaf
  · set L_sub := hLeaf.choose
    have hL_code := hLeaf.choose_spec.1
    have hL_pay := hLeaf.choose_spec.2
    let se_mid : (N.E × Bool) → List Bool := fun ep =>
      List.ofFn fun k : Fin (ι.2 ep.1) =>
        decide ((if ep.2 then (splitFinAdd (se ep.1).2).2
          else (splitFinAdd (se ep.1).1).2) k = 1)
    set n₀ := incNumIn N a ι v₀
    set nAll := n₀ + depth * s1StepHid P v₀
    let z₀ : Fin (depth * s1StepHid P v₀) → Bool := fun k =>
      leafWitFn T P gI v₀ n₀ se_mid depth 0 (fun _ => 0) L_sub (n₀ + k.val)
    refine ⟨z₀, ?_⟩
    set init := List.ofFn (packIncAssign N v₀ a ι de se) ++ List.ofFn z₀
    have hinit_len : init.length = nAll := by simp [init, n₀, nAll]
    have h0_nAll : 0 < nAll := by
      have hbp : 0 < s1StepHid P v₀ := by dsimp only [s1StepHid]; have := P.hbj_pos; omega
      have : 1 ≤ depth * s1StepHid P v₀ := Nat.mul_pos hdepth hbp
      omega
    have hdem : segTotal a (incDemSrc N v₀) + segTotal a (incDemDst N v₀) ≤ n₀ := by
      dsimp only [n₀, incNumIn]; omega
    have hsel_bd : depth * P.s_max < 2 ^ L :=
      lt_of_le_of_lt (Nat.mul_le_mul_left depth (Nat.le_add_right _ _)) hv_bd
    have hpay_bd : depth * P.S_max < 2 ^ L :=
      lt_of_le_of_lt (Nat.mul_le_mul_left depth (Nat.le_add_left _ _)) hv_bd
    have hInit := s1InitState_wf N L nAll h0_nAll
    obtain ⟨env0, hm0, hfalse0, hv0, hso0, hpo0, hval0, hfp0, hss0, hps0⟩ :=
      s1InitState_spec N L nAll h0_nAll hinit_len
    have henv0_in : ∀ (w : ℕ) (hw : w < n₀),
        env0 w = packIncAssign N v₀ a ι de se ⟨w, hw⟩ := fun w hw => by
      have h1 := hm0.2 w (Nat.lt_trans hw (lt_of_le_of_lt (Nat.le_add_right _ _) hInit.2.2))
      rw [evalTermGates_getD_lt _ _ _ (by rw [hinit_len]; omega)] at h1
      rw [← h1]
      simp only [init, list_getD_append_left (by rw [List.length_ofFn]; exact hw : w <
        (List.ofFn (packIncAssign N v₀ a ι de se)).length)]
      have hw' : w < incNumIn N a ι v₀ := hw
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw', ↓reduceDIte,
        Option.getD_some]
    have hwit : ∀ w, n₀ ≤ w → w < n₀ + depth * s1StepHid P v₀ →
        env0 w = leafWitFn T P gI v₀ n₀ se_mid depth 0 (fun _ => 0) L_sub w := fun w hw1 hw2 => by
      have h1 := hm0.2 w (Nat.lt_trans hw2 hInit.2.2)
      rw [evalTermGates_getD_lt _ _ _ (by rw [hinit_len]; exact hw2)] at h1
      rw [← h1]
      have hlen_l : (List.ofFn (packIncAssign N v₀ a ι de se)).length = n₀ := by simp [n₀]
      simp only [init]
      rw [list_getD_append_right (by rw [hlen_l]; exact hw1), hlen_l]
      have hk_lt : w - n₀ < depth * s1StepHid P v₀ := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk_lt, ↓reduceDIte,
        Option.getD_some, z₀]
      congr 1; omega
    have hde_src : ∀ i (_hi : N.demSrc i = v₀) k (hk : k < a i),
        env0 (demSrcOff N v₀ a i + k) = decide (de.1 i ⟨k, hk⟩ = 1) := fun i hi k hk => by
      rw [henv0_in _ (demSrcOff_lt hi hk)]; exact packIncAssign_demSrc de se hi hk
    have hde_dst : ∀ i (_hi : N.demDst i = v₀) k (hk : k < a i),
        env0 (demDstOff N v₀ a i + k) = decide (de.2 i ⟨k, hk⟩ = 1) := fun i hi k hk => by
      rw [henv0_in _ (demDstOff_lt hi hk)]; exact packIncAssign_demDst de se hi hk
    have hse_len : ∀ ep ∈ incSupEnds N v₀, 0 + L_sub.payWidths ep.1 ≤ (se_mid ep).length :=
      fun ep _ => by rw [hL_pay]; cases ep.2 <;> simp [se_mid]
    obtain ⟨e1, hx1, hval1, hso1, hpo1, hss1, hps1, hfp1⟩ :=
      buildS1Loop_complete T P gI v₀ a L n₀ nAll nAll depth se_mid depth (s1InitState N L nAll)
        (fun _ => 0) 0 (fun _ => 0) [] (fun _ => []) L_sub hInit.1 hm0 (le_refl _)
        (Nat.le_add_right _ _) (le_refl _) hdem hInit.2.2 hfalse0 hbsL hbSL hval0 hwit hv0
        hso0 hpo0 rfl (fun _ => rfl) hss0 (fun ep _ => hps0 ep) (by simpa using hsel_bd)
        (fun _ => by simpa using hpay_bd) (fun _ => by simpa using hv_bd) hse_len
        de hde_src hde_dst
    set st0 := s1InitState N L nAll
    set st := buildS1Loop T P gI v₀ a L n₀ nAll nAll depth st0
    have hwf_loop := buildS1Loop_wf_out T P gI v₀ a L n₀ nAll nAll depth depth st0 hInit.1
      (le_refl _) (Nat.le_add_right _ _) (le_refl _) hdem hInit.2.2 hbsL hbSL
    have hlen_loop := buildS1Loop_len_le T P gI v₀ a L n₀ nAll nAll depth depth st0 hInit.1
      (le_refl _) (Nat.le_add_right _ _) (le_refl _) hdem hInit.2.2 hbsL hbSL
    have hst1 := hwf_loop.1
    have hn0_all : n₀ ≤ nAll := Nat.le_add_right _ _
    have h_nAll_st : nAll ≤ nextW nAll st.gs :=
      le_of_lt (lt_of_lt_of_le hInit.2.2 (Nat.add_le_add_left hwf_loop.2 nAll))
    have hCw := constNatWires_spec hx1.1 hst1.h0 L ι.1
    obtain ⟨e2, hx2, _, hC_len, hw2, he2⟩ := hCw
    rw [Nat.mod_eq_of_lt hi1_2L] at he2
    set rSelOffC := constNatWires nAll st.gs L ι.1
    have hn2 : nextW nAll st.gs ≤ nextW nAll rSelOffC.1 := Nat.add_le_add_left hx2.2.1 nAll
    have h02 : 0 < nextW nAll rSelOffC.1 := lt_of_lt_of_le hst1.h0 hn2
    have hSO_eq : st.selOffWires.length = rSelOffC.2.length := by rw [hst1.hsel_len, hC_len]
    obtain ⟨e3, hx3, _, hw3, he3⟩ := eqVecAllOK_spec nAll hx2.1 h02 st.selOffWires rSelOffC.2
      hSO_eq (fun w hw => lt_of_lt_of_le (hst1.hsel w hw) hn2) hw2
    set rSelOff := eqVecAllOK nAll rSelOffC.1 st.selOffWires rSelOffC.2
    have hx13 := wireExt_trans hx2 hx3
    have hn3 : nextW nAll st.gs ≤ nextW nAll rSelOff.1 := Nat.add_le_add_left hx13.2.1 nAll
    have h03 : 0 < nextW nAll rSelOff.1 := lt_of_lt_of_le hst1.h0 hn3
    obtain ⟨e4, hx4, hw4, he4⟩ := checkPayOffsList_spec N L nAll st.payOffWires ι.2 (allEdges N)
      rSelOff.1 hx3.1 h03 (fun e _ => hst1.hpay_len e) (fun e _ => hi2_2L e)
      (fun e _ w hw => lt_of_lt_of_le (hst1.hpay e w hw) hn3)
    set rPayOff := checkPayOffsList N L nAll rSelOff.1 st.payOffWires ι.2 (allEdges N)
    have hx14 := wireExt_trans hx13 hx4
    have hn4 : nextW nAll st.gs ≤ nextW nAll rPayOff.1 := Nat.add_le_add_left hx14.2.1 nAll
    have h04 : 0 < nextW nAll rPayOff.1 := lt_of_lt_of_le hst1.h0 hn4
    set selTarg := selTargetWires N v₀ a ι
    have hST_lt1 : ∀ w ∈ selTarg, w < nextW nAll st.gs := fun w hw => by
      have := selTargetWires_lt w hw; exact lt_of_lt_of_le this (le_trans hn0_all h_nAll_st)
    have hST_lt4 : ∀ w ∈ selTarg, w < nextW nAll rPayOff.1 :=
      fun w hw => lt_of_lt_of_le (hST_lt1 w hw) hn4
    have hEP_lt4 : ∀ ep ∈ incSupEnds N v₀, ∀ w ∈ epSelWires N v₀ a ι ep,
        w < nextW nAll rPayOff.1 := fun ep hep w hw => by
      have := epSelWires_lt hep w hw
      exact lt_of_lt_of_le this (le_trans hn0_all (le_trans h_nAll_st hn4))
    obtain ⟨e5, hx5, hw5, he5⟩ := checkSelAgreeList_spec N v₀ a ι nAll selTarg
      (selTargetWires_len N v₀ a ι) (incSupEnds N v₀) rPayOff.1 hx4.1 h04 hEP_lt4 hST_lt4
    set rSelAgree := checkSelAgreeList N v₀ a ι nAll rPayOff.1 selTarg (incSupEnds N v₀)
    have hx15 := wireExt_trans hx14 hx5
    have hn5 : nextW nAll st.gs ≤ nextW nAll rSelAgree.1 := Nat.add_le_add_left hx15.2.1 nAll
    have h05 : 0 < nextW nAll rSelAgree.1 := lt_of_lt_of_le hst1.h0 hn5
    have hst_sel_lt : st.selSlots.length < 2 ^ L := by
      rw [hlen_loop.2.1]; simp only [st0, s1InitState, List.length_nil, Nat.zero_add]; exact hsel_bd
    have hst_pay_lt : ∀ ep ∈ incSupEnds N v₀, (st.paySlots ep).length < 2 ^ L := fun ep hep => by
      rw [hlen_loop.2.2 ep hep]; simp only [st0, s1InitState, List.length_nil, Nat.zero_add]
      exact hpay_bd
    have hss_e5 : SlotStreamEncodes e5 st.selSlots 0 L_sub.selCode := by
      rw [List.nil_append] at hss1
      exact slotStreamEncodes_mono_ext hx15 hst1.hselSlots hss1
    have hsel_bits5 : L_sub.selCode.length = bitsToNat (st.selOffWires.map e5) := by
      rw [wireExt_map_eval hx15 hst1.hsel, hso1]; simp
    obtain ⟨e6, hx6, _, hw6, he6⟩ := compactCheckStream_of_slotStream nAll L ι.1 hx5.1 h05
      st.selSlots st.selOffWires selTarg L_sub.selCode hss_e5 hsel_bits5 hst_sel_lt hi1_2L
      hst1.hsel_len (selTargetWires_len N v₀ a ι)
      (fun s hs => (hst1.hselSlots s hs).mono hn5)
      (fun w hw => lt_of_lt_of_le (hst1.hsel w hw) hn5)
      (fun w hw => lt_of_lt_of_le (hST_lt1 w hw) hn5)
    set rSelStr := compactCheckStream nAll L ι.1 rSelAgree.1 st.selSlots st.selOffWires selTarg
    have hx16 := wireExt_trans hx15 hx6
    have hn6 : nextW nAll st.gs ≤ nextW nAll rSelStr.1 := Nat.add_le_add_left hx16.2.1 nAll
    have h06 : 0 < nextW nAll rSelStr.1 := lt_of_lt_of_le hst1.h0 hn6
    let payMid : (N.E × Bool) → List Bool := fun ep =>
      List.ofFn fun k : Fin (L_sub.payWidths ep.1) => (se_mid ep).getD (0 + k.val) false
    have hpay_mid_eq : ∀ ep ∈ incSupEnds N v₀,
        payMid ep = (payTargetWires N v₀ a ι ep).map env0 := fun ep hep => by
      rw [payTargetWires_map_pack de se hep henv0_in]
      apply List.ext_getElem
      · simp only [payMid, List.length_ofFn, L_sub, hL_pay]
      · intro idx h1 h2
        have hidx : idx < ι.2 ep.1 := by simpa [payMid, L_sub, hL_pay] using h1
        simp only [payMid, se_mid, List.getElem_ofFn, List.getD_eq_getElem?_getD, Nat.zero_add,
          List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some]
    have hps_e6 : ∀ ep ∈ incSupEnds N v₀, SlotStreamEncodes e6 (st.paySlots ep) 0 (payMid ep) :=
      fun ep hep => by
        have hsub := hps1 ep hep
        rw [List.nil_append] at hsub
        exact slotStreamEncodes_mono_ext hx16 (hst1.hpaySlots ep) hsub
    have hpay_bits6 : ∀ ep ∈ incSupEnds N v₀,
        (payMid ep).length = bitsToNat ((st.payOffWires ep.1).map e6) := fun ep hep => by
      rw [wireExt_map_eval hx16 (hst1.hpay ep.1), hpo1 ep.1]
      simp [payMid]
    have hPT_lt6 : ∀ ep ∈ incSupEnds N v₀, ∀ w ∈ payTargetWires N v₀ a ι ep,
        w < nextW nAll rSelStr.1 := fun ep hep w hw => by
      have := payTargetWires_lt hep w hw
      exact lt_of_lt_of_le this (le_trans hn0_all (le_trans h_nAll_st hn6))
    obtain ⟨e7, hx7, hw7, he7⟩ := checkPayStreamsList_spec N v₀ a ι L nAll st.paySlots
      st.payOffWires payMid (incSupEnds N v₀) rSelStr.1 hx6.1 h06 hps_e6 hpay_bits6 hst_pay_lt
      (fun ep _ => hi2_2L ep.1) (fun ep _ => hst1.hpay_len ep.1)
      (fun ep _ s hs => (hst1.hpaySlots ep s hs).mono hn6)
      (fun ep _ w hw => lt_of_lt_of_le (hst1.hpay ep.1 w hw) hn6) hPT_lt6
    set rPayStr := checkPayStreamsList N v₀ a ι L nAll rSelStr.1 st.paySlots st.payOffWires
      (incSupEnds N v₀)
    have hx17 := wireExt_trans hx16 hx7
    have hx27 := wireExt_trans hx3 (wireExt_trans hx4 (wireExt_trans hx5 (wireExt_trans hx6 hx7)))
    have hx37 := wireExt_trans hx4 (wireExt_trans hx5 (wireExt_trans hx6 hx7))
    have hx47 := wireExt_trans hx5 (wireExt_trans hx6 hx7)
    have hx57 := wireExt_trans hx6 hx7
    have hn7 : nextW nAll st.gs ≤ nextW nAll rPayStr.1 := Nat.add_le_add_left hx17.2.1 nAll
    set checks := [st.allFProdWire, rSelOff.2, rSelStr.2] ++
      rPayOff.2 ++ rSelAgree.2 ++ rPayStr.2
    have hchk_lt : ∀ w ∈ checks, w < nextW nAll rPayStr.1 := by
      intro w hw
      simp only [checks, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with (((hw0 | hw1) | hw2) | hw3)
      · rcases hw0 with rfl | rfl | rfl
        · exact lt_of_lt_of_le hst1.hfprod hn7
        · exact lt_of_lt_of_le hw3 (Nat.add_le_add_left hx37.2.1 nAll)
        · exact lt_of_lt_of_le hw6 (Nat.add_le_add_left hx7.2.1 nAll)
      · exact lt_of_lt_of_le (hw4 w hw1) (Nat.add_le_add_left hx47.2.1 nAll)
      · exact lt_of_lt_of_le (hw5 w hw2) (Nat.add_le_add_left hx57.2.1 nAll)
      · exact hw7 w hw3
    obtain ⟨e8, hx8, _, hw8, he8⟩ := allAndList_spec nAll checks rPayStr.1 st.allValidWire
      hx7.1 (lt_of_lt_of_le hst1.hvalid hn7) hchk_lt
    set rAll := allAndList nAll rPayStr.1 st.allValidWire checks
    obtain ⟨e9, hx9, _, _, he9⟩ := mkAnd_spec hx8.1 hw8 hw8
    have hpos : 0 < (mkAnd nAll rAll.1 rAll.2 rAll.2).1.length := by simp [mkAnd, emitGate]
    have hlast := evalTermGates_getLastD_of_envMatches hx9.1 hpos
    have heOut_eq : (mkAnd nAll rAll.1 rAll.2 rAll.2).2 =
        nAll + (mkAnd nAll rAll.1 rAll.2 rAll.2).1.length - 1 := by
      simp [mkAnd, emitGate, nextW]
    dsimp only [buildS1FinalCheck]
    rw [hlast, ← heOut_eq, he9, Bool.and_self]
    apply he8.mpr
    refine ⟨?_, ?_⟩
    · rw [hx17.2.2 _ hst1.hvalid, hval1]
    · have hlen_sel_eq : L_sub.selCode.length = ι.1 := by
        have h := congrArg List.length hL_code
        simpa using h
      have hsel_e0 : L_sub.selCode = selTarg.map env0 := by
        rw [hL_code, selTargetWires_map_pack de se henv0_in]
      have hfprod_ok : e1 st.allFProdWire = true := by
        rw [hfp1, hfp0, Bool.true_and, decide_eq_true_eq]
        have hpe := supAssignOfMid_evalPay_eq de se henv0_in L_sub hL_pay payMid hpay_mid_eq
        rw [hpe]
        exact hK1
      have hrso_ok : e3 rSelOff.2 = true := by
        apply he3.mpr
        rw [wireExt_map_eval hx2 hst1.hsel]
        apply list_bool_eq_of_bitsToNat_eq
        · rw [List.length_map, List.length_map, hSO_eq]
        · rw [he2, hso1, hlen_sel_eq]; simp
      have hrpo_ok : ∀ w ∈ rPayOff.2, e4 w = true := by
        apply he4.mpr
        intro e _
        rw [wireExt_map_eval hx13 (hst1.hpay e), hpo1 e, hL_pay]
        simp only [Nat.zero_add]
      have hrsa_ok : ∀ w ∈ rSelAgree.2, e5 w = true := by
        apply he5.mpr
        intro ep hep
        have hx04 := wireExt_trans hx1 hx14
        rw [wireExt_map_eval hx04 (fun w hw => lt_of_lt_of_le (epSelWires_lt hep w hw)
          (le_trans hn0_all hInit.2.2.le)),
          wireExt_map_eval hx04 (fun w hw => lt_of_lt_of_le (selTargetWires_lt w hw)
          (le_trans hn0_all hInit.2.2.le)),
          epSelWires_map_pack de se hep henv0_in, selTargetWires_map_pack de se henv0_in]
        congr 1
        funext k
        rcases (mem_incSupEnds N v₀ ep).mp hep with ⟨hfl, hs⟩ | ⟨htr, hd⟩
        · simp only [hfl, ↓reduceIte, Bool.false_eq_true, hAgree.1 ep.1 hs]
        · simp only [htr, ↓reduceIte, hAgree.2 ep.1 hd]
      have hrss_ok : e6 rSelStr.2 = true := by
        apply he6.mpr
        have hx05 := wireExt_trans hx1 hx15
        rw [wireExt_map_eval hx05 (fun w hw => lt_of_lt_of_le (selTargetWires_lt w hw)
          (le_trans hn0_all hInit.2.2.le))]
        exact hsel_e0
      have hrps_ok : ∀ w ∈ rPayStr.2, e7 w = true := by
        apply he7.mpr
        intro ep hep
        have hx06 := wireExt_trans hx1 hx16
        rw [wireExt_map_eval hx06 (fun w hw => lt_of_lt_of_le (payTargetWires_lt hep w hw)
          (le_trans hn0_all hInit.2.2.le))]
        exact hpay_mid_eq ep hep
      intro w hw
      simp only [checks, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with (((hw0 | hw1) | hw2) | hw3)
      · rcases hw0 with rfl | rfl | rfl
        · rwa [hx17.2.2 _ hst1.hfprod]
        · rwa [hx37.2.2 _ hw3]
        · rwa [hx7.2.2 _ hw6]
      · rw [hx47.2.2 _ (hw4 w hw1)]; exact hrpo_ok w hw1
      · rw [hx57.2.2 _ (hw5 w hw2)]; exact hrsa_ok w hw2
      · exact hrps_ok w hw3
  · simp at hK1
  · simp at hK1

private noncomputable def buildS1LeafCircuit {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI)
    (v₀ : N.V) (a : N.I → ℕ) (depth : ℕ) (ι : ℕ × (N.E → ℕ)) : TermCircuit :=
  if depth = 0 then
    { numIn := incNumIn N a ι v₀
      numHid := 1
      gates := [⟨incNumIn N a ι v₀, incNumIn N a ι v₀, fun b _ => b⟩] }
  else
    let L := max (max P.b_s P.b_S) (Nat.clog 2 (depth * (P.s_max + P.S_max) + 2) + 1)
    let n₀ := incNumIn N a ι v₀
    let nAll := n₀ + depth * s1StepHid P v₀
    { numIn := n₀
      numHid := depth * s1StepHid P v₀
      gates := (buildS1FinalCheck T P gI v₀ a L n₀ nAll nAll depth ι).1 }

private lemma buildS1LeafCircuit_wf {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI)
    (v₀ : N.V) (a : N.I → ℕ) (depth : ℕ) (ι : ℕ × (N.E → ℕ))
    (hι_1 : ι.1 ≤ depth * P.s_max) (hι_2 : ∀ e, ι.2 e ≤ depth * P.S_max) :
    (buildS1LeafCircuit T P gI v₀ a depth ι).WellFormed := by
  dsimp only [buildS1LeafCircuit]
  split_ifs with hd0
  · refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    simp
  · have hdepth : 0 < depth := Nat.pos_of_ne_zero hd0
    set L := max (max P.b_s P.b_S) (Nat.clog 2 (depth * (P.s_max + P.S_max) + 2) + 1)
    set n₀ := incNumIn N a ι v₀
    set nAll := n₀ + depth * s1StepHid P v₀
    have h2L : depth * (P.s_max + P.S_max) + 1 < 2 ^ L := by
      have h1 : depth * (P.s_max + P.S_max) + 1 <
          2 ^ (Nat.clog 2 (depth * (P.s_max + P.S_max) + 2) + 1) :=
        nat_lt_two_pow_clog_succ _
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hsel_bd : depth * P.s_max ≤ 2 ^ L := by
      have : depth * P.s_max ≤ depth * (P.s_max + P.S_max) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      omega
    have hpay_bd : depth * P.S_max ≤ 2 ^ L := by
      have : depth * P.S_max ≤ depth * (P.s_max + P.S_max) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      omega
    have hw := buildS1FinalCheck_wf_prefix_len T P gI v₀ a L n₀ nAll depth
      (depth * (P.s_max + P.S_max)) ι hdepth (le_refl _) (le_refl _)
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _)) hsel_bd hpay_bd
      (le_trans hι_1 (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
      (fun e => le_trans (hι_2 e) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
      (le_trans hι_1 hsel_bd) (fun e => le_trans (hι_2 e) hpay_bd)
    refine ⟨hw.2.2.1, fun i hi => ?_⟩
    simpa [n₀, nAll] using hw.1 i hi

private lemma treeLeaf_leaf_evalPay {N : WireNetworkSpec} {d : N.I → ℕ}
    (L' : TreeLeaf (AdaptiveTree.leaf (N := N) (d := d)))
    (v₀ : N.V) (de : DemAssign N (fun i => 0 * d i)) (se : SupAssign N L'.payWidths) :
    TreeLeaf.evalPay L' v₀ de se = 1 := by
  cases L'; rfl

private lemma unitOddCircuit_parity (n₀ : ℕ) (x : Fin n₀ → Bool) :
    ({ numIn := n₀, numHid := 1,
       gates := [⟨n₀, n₀, fun b _ => b⟩] } : TermCircuit).parity x = 1 := by
  let c₀ : TermCircuit := { numIn := n₀, numHid := 1, gates := [⟨n₀, n₀, fun b _ => b⟩] }
  have hunit : ∀ z : Fin 1 → Bool, c₀.eval x z = true ↔ z = fun _ => true := fun z => by
    have hget : (List.ofFn x ++ List.ofFn z).getD n₀ false = z ⟨0, Nat.zero_lt_one⟩ := by
      rw [list_getD_append_right (by simp), List.length_ofFn, Nat.sub_self]
      simp [List.getD_eq_getElem?_getD]
    simp only [c₀, TermCircuit.eval, evalTermGates, List.foldl_cons, List.foldl_nil]
    rw [hget, list_getLastD_eq_getD_sub _ _ (by simp)]
    simp only [List.length_append, List.length_ofFn, List.length_singleton, Nat.add_sub_cancel]
    rw [list_getD_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
    simp only [List.length_append, List.length_ofFn, Nat.sub_self,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    constructor
    · intro h; funext k; fin_cases k; exact h
    · intro h; rw [h]
  have hpar := parity_eq_of_unique_witness c₀ x (Or.inl ⟨fun _ => true, hunit⟩)
  rw [if_pos ⟨fun _ => true, (hunit _).mpr rfl⟩] at hpar
  exact hpar

private lemma buildS1LeafCircuit_numIn {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI)
    (v₀ : N.V) (a : N.I → ℕ) (depth : ℕ) (ι : ℕ × (N.E → ℕ)) :
    (buildS1LeafCircuit T P gI v₀ a depth ι).numIn = incNumIn N a ι v₀ := by
  dsimp only [buildS1LeafCircuit]; split_ifs <;> rfl

private lemma termCircuit_parity_congr {c c' : TermCircuit} {n : ℕ}
    (hc : c = c') (h1 : c.numIn = n) (h2 : c'.numIn = n) (x : Fin n → Bool) :
    c.parity (x ∘ Fin.cast h1) = c'.parity (x ∘ Fin.cast h2) := by
  subst hc; rfl

private lemma buildS1LeafCircuit_parity_eq {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (gI : N.I → Fin T.KI)
    (v₀ : N.V) (a : N.I → ℕ) (depth : ℕ)
    {hle : ∀ i, a i ≤ depth * T.d_vec gI i} {C₀ : ℝ}
    {hbd : ∀ L_lf : TreeLeaf (ratTemplateTree T gI depth 0),
      Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
        H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + C₀}
    (ι : ℕ × (N.E → ℕ))
    (hι : ι ∈ (adaptiveTree_to_outerRealization (ratTemplateTree T gI depth 0) hle hbd).admitted)
    (de : DemAssign N a) (se : SupAssign N (fun e => ι.1 + ι.2 e)) :
    (buildS1LeafCircuit T P gI v₀ a depth ι).parity
        (packIncAssign N v₀ a ι de se ∘
          Fin.cast (buildS1LeafCircuit_numIn T P gI v₀ a depth ι)) =
      (adaptiveTree_to_outerRealization (ratTemplateTree T gI depth 0) hle hbd).K
        ι v₀ de se := by
  dsimp only [adaptiveTree_to_outerRealization] at hι
  obtain ⟨L_adm, _, rfl⟩ := Finset.mem_image.mp hι
  have hL_bd := ratTemplateTree_leaf_bounds T P gI depth 0 L_adm
  by_cases hd0 : depth = 0
  · subst hd0
    let ι₀ : ℕ × (N.E → ℕ) := (L_adm.selCode.length, L_adm.payWidths)
    have hι₀_zero : ι₀.1 = 0 := by cases L_adm; rfl
    have hEP₀ : ∀ L' : TreeLeaf (ratTemplateTree T gI 0 0),
        (de' : DemAssign N (fun i => 0 * T.d_vec gI i)) →
        (se' : SupAssign N L'.payWidths) →
        L'.evalPay v₀ de' se' = 1 := fun L' _ _ => by cases L'; rfl
    have hK_one : (adaptiveTree_to_outerRealization (ratTemplateTree T gI 0 0) hle hbd).K
        ι₀ v₀ de se = 1 := by
      dsimp only [adaptiveTree_to_outerRealization]
      split_ifs with hAgree hLeaf
      · exact hEP₀ hLeaf.choose _ _
      · exact absurd ⟨L_adm, by simp only [hι₀_zero, List.ofFn_zero]; cases L_adm; rfl, rfl⟩
          hLeaf
      · exfalso
        apply hAgree
        constructor <;> intro e _ <;> funext k <;> exact absurd k.isLt (by omega)
    let c₀ : TermCircuit :=
      { numIn := incNumIn N a ι₀ v₀
        numHid := 1
        gates := [{ in1 := incNumIn N a ι₀ v₀, in2 := incNumIn N a ι₀ v₀, tt := fun b _ => b }] }
    have hc_eq : buildS1LeafCircuit T P gI v₀ a 0 ι₀ = c₀ := by
      dsimp only [buildS1LeafCircuit]; exact if_pos rfl
    have hcast₀ : packIncAssign N v₀ a ι₀ de se ∘ Fin.cast (rfl : c₀.numIn = incNumIn N a ι₀ v₀) =
        packIncAssign N v₀ a ι₀ de se := rfl
    rw [termCircuit_parity_congr hc_eq _ (rfl : c₀.numIn = _), hcast₀, hK_one]
    exact unitOddCircuit_parity _ _
  · have hdepth : 0 < depth := Nat.pos_of_ne_zero hd0
    set L := max (max P.b_s P.b_S) (Nat.clog 2 (depth * (P.s_max + P.S_max) + 2) + 1)
    have h2L : depth * (P.s_max + P.S_max) + 1 < 2 ^ L := by
      have h1 : depth * (P.s_max + P.S_max) + 1 <
          2 ^ (Nat.clog 2 (depth * (P.s_max + P.S_max) + 2) + 1) :=
        nat_lt_two_pow_clog_succ _
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hv_bd : depth * (P.s_max + P.S_max) < 2 ^ L := by omega
    have hi1_2L : L_adm.selCode.length < 2 ^ L :=
      lt_of_le_of_lt (le_trans hL_bd.1 (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))) hv_bd
    have hi2_2L : ∀ e, L_adm.payWidths e < 2 ^ L := fun e =>
      lt_of_le_of_lt (le_trans (hL_bd.2 e) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))) hv_bd
    have hbsL : P.b_s ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
    have hbSL : P.b_S ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
    let R := adaptiveTree_to_outerRealization (ratTemplateTree T gI depth 0) hle hbd
    let ι : ℕ × (N.E → ℕ) := (L_adm.selCode.length, L_adm.payWidths)
    let c : TermCircuit :=
      { numIn := incNumIn N a ι v₀
        numHid := depth * s1StepHid P v₀
        gates := (buildS1FinalCheck T P gI v₀ a L (incNumIn N a ι v₀)
          (incNumIn N a ι v₀ + depth * s1StepHid P v₀)
          (incNumIn N a ι v₀ + depth * s1StepHid P v₀) depth ι).1 }
    have hc_eq : buildS1LeafCircuit T P gI v₀ a depth ι = c := by
      dsimp only [buildS1LeafCircuit]; exact if_neg hd0
    have hcast_id : packIncAssign N v₀ a ι de se ∘ Fin.cast (rfl : c.numIn = incNumIn N a ι v₀) =
        packIncAssign N v₀ a ι de se := rfl
    rw [termCircuit_parity_congr hc_eq _ (rfl : c.numIn = _), hcast_id]
    have hK_dich : R.K ι v₀ de se = 0 ∨ R.K ι v₀ de se = 1 := by
      cases hv : ZMod.val (R.K ι v₀ de se) with
      | zero => exact Or.inl (Fin.ext hv)
      | succ m =>
        cases m with
        | zero => exact Or.inr (Fin.ext hv)
        | succ k =>
          have hlt := ZMod.val_lt (R.K ι v₀ de se)
          omega
    rcases hK_dich with hK0 | hK1
    · rw [hK0]
      have hall0 : ∀ z, c.eval (packIncAssign N v₀ a ι de se) z = false := fun z => by
        by_contra hnt
        have ht : c.eval (packIncAssign N v₀ a ι de se) z = true := Bool.eq_true_of_not_eq_false hnt
        have h1 := (@buildS1FinalCheck_eval_true_implies N H' T P gI v₀ a L depth ι
          hdepth hbsL hbSL hv_bd hi1_2L hi2_2L hle C₀ hbd de se z ht).1
        rw [hK0] at h1; cases h1
      have hpar := parity_eq_of_unique_witness c (packIncAssign N v₀ a ι de se) (Or.inr hall0)
      rw [if_neg (by rintro ⟨z, hz⟩; simp [hall0 z] at hz)] at hpar
      exact hpar
    · rw [hK1]
      obtain ⟨z₀, hz₀⟩ := @buildS1FinalCheck_eval_witness N H' T P gI v₀ a L depth ι
        hdepth hbsL hbSL hv_bd hi1_2L hi2_2L hle C₀ hbd de se hK1
      have huniq : ∀ z, c.eval (packIncAssign N v₀ a ι de se) z = true ↔ z = z₀ := fun z =>
        ⟨fun hz => @buildS1FinalCheck_eval_unique N H' T P gI v₀ a L depth ι
          hdepth hbsL hbSL hv_bd hi1_2L hi2_2L hle C₀ hbd de se z z₀ hz hz₀,
         fun h => h ▸ hz₀⟩
      have hpar := parity_eq_of_unique_witness c (packIncAssign N v₀ a ι de se) (Or.inl ⟨z₀, huniq⟩)
      rw [if_pos ⟨z₀, hz₀⟩] at hpar
      exact hpar

private noncomputable def s1StepGateCapUniform {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (L : ℕ) : ℕ :=
  let nE := Fintype.card N.E
  let nI := Fintype.card N.I
  let nEnd := 2 * nE
  let bMaxB := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.B_numE e + 1) + 1
  let W_SB := Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L
  let bMaxA := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.KE ^ 2 * T.A_numE e + 1) + 1
  let bDD := Nat.clog 2 (T.D1E * T.D2E + 1) + 1
  let W_cmp := max (bMaxA + W_SB) (bDD + 2 * L) + 1
  let ssCap := (8 * L * (2 * L + 1) + L) + bMaxB +
    (8 * bMaxB * (bMaxB + 2 * L + 1) + 2 * L) + W_SB + (5 * W_SB + 1)
  let mapCap := bMaxA + (8 * bMaxA * (bMaxA + W_SB + 1) + W_SB) + W_cmp +
    bDD + (8 * bDD * (bDD + 2 * L + 1) + 2 * L) + W_cmp +
    (5 * W_cmp + 1) + P.b_KE + 4 * P.b_KE
  let geCap := W_SB + nE * ssCap + (nE * L + 1) + 1 +
    nE * (P.b_KE + T.KE * mapCap + P.b_KE + 4 * P.b_KE)
  let m_gj := nE * P.b_KE + P.b_j
  let m_all := m_gj + nI * P.d_max + nI * P.d_max + nEnd * P.S_max
  let ttCap := (1 + P.b_s + P.s_max + nE * P.b_S) * (9 * 2 ^ m_gj) + 9 * 2 ^ m_all
  geCap + ttCap + L + P.s_max * (11 * L + 3) + nE * L + 1 +
    nEnd * (P.S_max * (11 * L + 7)) + (5 * L + 1) +
    3 * (nE * (6 * L + 1)) + 1

private lemma incDemSrc_len_le (N : WireNetworkSpec) (v₀ : N.V) :
    (incDemSrc N v₀).length ≤ Fintype.card N.I := by
  have hnd := incDemSrc_nodup N v₀
  calc (incDemSrc N v₀).length
      = (incDemSrc N v₀).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.univ : Finset N.I).card := Finset.card_le_univ _
    _ = Fintype.card N.I := Finset.card_univ

private lemma incDemDst_len_le (N : WireNetworkSpec) (v₀ : N.V) :
    (incDemDst N v₀).length ≤ Fintype.card N.I := by
  have hnd := incDemDst_nodup N v₀
  calc (incDemDst N v₀).length
      = (incDemDst N v₀).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.univ : Finset N.I).card := Finset.card_le_univ _
    _ = Fintype.card N.I := Finset.card_univ

private lemma s1StepGateCap_le_uniform {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (v₀ : N.V) (L : ℕ) :
    s1StepGateCap T P v₀ L ≤ s1StepGateCapUniform T P L := by
  dsimp only [s1StepGateCap, s1StepGateCapUniform]
  have h1 := incDemSrc_len_le N v₀
  have h2 := incDemDst_len_le N v₀
  have h3 := incSupEnds_len_le N v₀
  gcongr
  all_goals norm_num

private lemma s1StepGateCapUniform_le_quad {N : WireNetworkSpec} {H' : ℝ}
    (T : RatS1Template N H') (P : S1Params N T) (L : ℕ) :
    s1StepGateCapUniform T P L ≤ s1StepGateCapUniform T P 1 * (L + 1) ^ 2 := by
  dsimp only [s1StepGateCapUniform]
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have hL_sq : L ≤ (L + 1) ^ 2 := by nlinarith
  have hL_q : L * (2 * L + 1) ≤ (1 * (2 * 1 + 1)) * (L + 1) ^ 2 := by nlinarith
  have h1_sq : 1 ≤ (L + 1) ^ 2 := by nlinarith
  have hlin : ∀ A B : ℕ, A + B * L ≤ (A + B) * (L + 1) ^ 2 := fun A B => by
    calc A + B * L ≤ A * (L + 1) ^ 2 + B * (L + 1) ^ 2 :=
          Nat.add_le_add (Nat.le_mul_of_pos_right A h1_sq) (Nat.mul_le_mul_left B hL_sq)
      _ = (A + B) * (L + 1) ^ 2 := by ring
  set nE := Fintype.card N.E
  set nI := Fintype.card N.I
  set nEnd := 2 * nE
  set bMaxB := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.B_numE e + 1) + 1
  set bMaxA := Finset.univ.sup fun e : N.E => Nat.clog 2 (T.KE ^ 2 * T.A_numE e + 1) + 1
  set bDD := Nat.clog 2 (T.D1E * T.D2E + 1) + 1
  set m_gj := nE * P.b_KE + P.b_j
  set m_all := m_gj + nI * P.d_max + nI * P.d_max + nEnd * P.S_max
  set ttCap := (1 + P.b_s + P.s_max + nE * P.b_S) * (9 * 2 ^ m_gj) + 9 * 2 ^ m_all
  have hW_SB : Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L ≤
      (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1) * (L + 1) := by nlinarith
  have hW_cmp : max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L)) (bDD + 2 * L) + 1 ≤
      (max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1)) (bDD + 2 * 1) + 1) * (L + 1) := by
    have hmx : max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L)) (bDD + 2 * L) ≤
        max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1)) (bDD + 2 * 1) * (L + 1) := by
      apply max_le
      · exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (le_max_left _ _))
      · exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (le_max_right _ _))
    nlinarith
  have hL_le_sq : L + 1 ≤ (L + 1) ^ 2 := by nlinarith only [hL1]
  have hW_SB2 : Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L ≤
      (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1) * (L + 1) ^ 2 :=
    le_trans hW_SB (Nat.mul_le_mul_left _ hL_le_sq)
  have hW_cmp2 : max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L)) (bDD + 2 * L) + 1 ≤
      (max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1)) (bDD + 2 * 1) + 1) *
        (L + 1) ^ 2 :=
    le_trans hW_cmp (Nat.mul_le_mul_left _ hL_le_sq)
  have hbL : bMaxB + 2 * L + 1 ≤ (bMaxB + 2 * 1 + 1) * (L + 1) ^ 2 := by
    nlinarith only [hL_sq, h1_sq]
  have h_ss_b := Nat.mul_le_mul_left (8 * bMaxB) hbL
  have hss : (8 * L * (2 * L + 1) + L) + bMaxB +
        (8 * bMaxB * (bMaxB + 2 * L + 1) + 2 * L) +
        (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L) +
        (5 * (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L) + 1) ≤
      ((8 * 1 * (2 * 1 + 1) + 1) + bMaxB +
        (8 * bMaxB * (bMaxB + 2 * 1 + 1) + 2 * 1) +
        (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1) +
        (5 * (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1) + 1)) * (L + 1) ^ 2 := by
    nlinarith only [hL_q, hL_sq, h1_sq, hW_SB2, h_ss_b]
  have haL : bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L) + 1 ≤
      (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1) + 1) * (L + 1) ^ 2 := by
    nlinarith only [h1_sq, hW_SB2]
  have h_map_a := Nat.mul_le_mul_left (8 * bMaxA) haL
  have hdL : bDD + 2 * L + 1 ≤ (bDD + 2 * 1 + 1) * (L + 1) ^ 2 := by
    nlinarith only [hL_sq, h1_sq]
  have h_map_d := Nat.mul_le_mul_left (8 * bDD) hdL
  have hmap : bMaxA + (8 * bMaxA * (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L) + 1) +
          (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L)) +
        (max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L)) (bDD + 2 * L) + 1) +
        bDD + (8 * bDD * (bDD + 2 * L + 1) + 2 * L) +
        (max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L)) (bDD + 2 * L) + 1) +
        (5 * (max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * L)) (bDD + 2 * L) + 1) + 1) +
        P.b_KE + 4 * P.b_KE ≤
      (bMaxA + (8 * bMaxA * (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1) + 1) +
          (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1)) +
        (max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1)) (bDD + 2 * 1) + 1) +
        bDD + (8 * bDD * (bDD + 2 * 1 + 1) + 2 * 1) +
        (max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1)) (bDD + 2 * 1) + 1) +
        (5 * (max (bMaxA + (Nat.clog 2 (nE + 1) + 1 + bMaxB + 2 * 1)) (bDD + 2 * 1) + 1) + 1) +
        P.b_KE + 4 * P.b_KE) * (L + 1) ^ 2 := by
    nlinarith only [hL_sq, h1_sq, hW_SB2, hW_cmp2, h_map_a, h_map_d]
  have htt : ttCap ≤ ttCap * (L + 1) ^ 2 := Nat.le_mul_of_pos_right _ h1_sq
  have hss_e := Nat.mul_le_mul_left nE hss
  have hmap_e := Nat.mul_le_mul_left (nE * T.KE) hmap
  have hps : P.s_max * (11 * L + 3) ≤ P.s_max * (11 * 1 + 3) * (L + 1) ^ 2 := by
    have : 11 * L + 3 ≤ (11 * 1 + 3) * (L + 1) ^ 2 := by nlinarith only [hL_sq, h1_sq]
    calc P.s_max * (11 * L + 3) ≤ P.s_max * ((11 * 1 + 3) * (L + 1) ^ 2) :=
          Nat.mul_le_mul_left _ this
      _ = P.s_max * (11 * 1 + 3) * (L + 1) ^ 2 := by ring
  have hpS : nEnd * (P.S_max * (11 * L + 7)) ≤
      nEnd * (P.S_max * (11 * 1 + 7)) * (L + 1) ^ 2 := by
    have : P.S_max * (11 * L + 7) ≤ P.S_max * (11 * 1 + 7) * (L + 1) ^ 2 := by
      have h1 : 11 * L + 7 ≤ (11 * 1 + 7) * (L + 1) ^ 2 := by nlinarith only [hL_sq, h1_sq]
      calc P.S_max * (11 * L + 7) ≤ P.S_max * ((11 * 1 + 7) * (L + 1) ^ 2) :=
            Nat.mul_le_mul_left _ h1
        _ = P.S_max * (11 * 1 + 7) * (L + 1) ^ 2 := by ring
    calc nEnd * (P.S_max * (11 * L + 7))
        ≤ nEnd * (P.S_max * (11 * 1 + 7) * (L + 1) ^ 2) := Nat.mul_le_mul_left _ this
      _ = nEnd * (P.S_max * (11 * 1 + 7)) * (L + 1) ^ 2 := by ring
  have hnEL : nE * L ≤ nE * 1 * (L + 1) ^ 2 := by
    calc nE * L ≤ nE * (L + 1) ^ 2 := Nat.mul_le_mul_left _ hL_sq
      _ = nE * 1 * (L + 1) ^ 2 := by ring
  have h5L : 5 * L + 1 ≤ (5 * 1 + 1) * (L + 1) ^ 2 := by nlinarith only [hL_sq, h1_sq]
  have h3nE : 3 * (nE * (6 * L + 1)) ≤ 3 * (nE * (6 * 1 + 1)) * (L + 1) ^ 2 := by
    have h1 : 6 * L + 1 ≤ (6 * 1 + 1) * (L + 1) ^ 2 := by nlinarith only [hL_sq, h1_sq]
    have h2 := Nat.mul_le_mul_left (3 * nE) h1
    nlinarith only [h2]
  have hbKE_e : (nE * P.b_KE) ≤ (nE * P.b_KE) * (L + 1) ^ 2 := Nat.le_mul_of_pos_right _ h1_sq
  have hL_tot := Nat.mul_le_mul_left (L + 1) (Nat.le_refl (L + 1))
  nlinarith only [hW_SB2, hss_e, hmap_e, hbKE_e, hL_sq, h1_sq, htt, hps, hnEL, hpS, h5L, h3nE]

private lemma s1FinalGateCap_le_bound (N : WireNetworkSpec) (P_sMax P_SMax L B_pay : ℕ)
    (hB : B_pay ≤ 2 ^ L) :
    s1FinalGateCap N P_sMax P_SMax L B_pay ≤
      (2 * Fintype.card N.E + 1) * 21 * (2 ^ L * (L + 2) ^ 2) := by
  dsimp only [s1FinalGateCap]
  set nE := Fintype.card N.E
  set nEnd := 2 * nE
  have h1_2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hL2 : 2 ≤ L + 2 := by omega
  have hL2_sq : 4 ≤ (L + 2) ^ 2 := by nlinarith only [hL2]
  set X := 2 ^ L * (L + 2) ^ 2
  have h4X : 4 ≤ X := by
    calc 4 = 1 * 4 := (one_mul 4).symm
      _ ≤ 2 ^ L * (L + 2) ^ 2 := Nat.mul_le_mul h1_2L hL2_sq
  have h3LX : 3 * L + 1 ≤ X := by
    have hsq : 3 * L + 1 ≤ (L + 2) ^ 2 := by nlinarith only
    exact le_trans hsq (Nat.le_mul_of_pos_left _ h1_2L)
  have hmain : 2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay ≤ 16 * X := by
    have ha : 2 ^ L * (L + 1) ≤ X :=
      Nat.mul_le_mul_left _ (by nlinarith only [hL2])
    have hb : L * (2 ^ L * (4 * L + 9)) ≤ 9 * X := by
      have : L * (4 * L + 9) ≤ 9 * (L + 2) ^ 2 := by nlinarith only [hL2]
      calc L * (2 ^ L * (4 * L + 9)) = 2 ^ L * (L * (4 * L + 9)) := by ring
        _ ≤ 2 ^ L * (9 * (L + 2) ^ 2) := Nat.mul_le_mul_left _ this
        _ = 9 * X := by ring
    have hc : 3 * L + 3 ≤ 3 * X := by
      have : L + 1 ≤ 3 * L + 1 := by omega
      omega
    have hd : 4 * B_pay ≤ 3 * X := by
      have h4L : 4 * 2 ^ L ≤ X := by
        calc 4 * 2 ^ L = 2 ^ L * 4 := by ring
          _ ≤ 2 ^ L * (L + 2) ^ 2 := Nat.mul_le_mul_left _ hL2_sq
      calc 4 * B_pay ≤ 4 * 2 ^ L := Nat.mul_le_mul_left 4 hB
        _ ≤ X := h4L
        _ ≤ 3 * X := by omega
    omega
  have hsmall : (3 * L + 1) + nE * (3 * L + 1) + nEnd * (1 + 2 * B_pay) +
      (3 + nE + 2 * nEnd) + 1 ≤ (nEnd + 1) * 5 * X := by
    have ha : 3 * L + 1 ≤ X := h3LX
    have hb : nE * (3 * L + 1) ≤ nEnd * X := Nat.mul_le_mul (by omega) ha
    have hc : nEnd * (1 + 2 * B_pay) ≤ nEnd * (3 * X) := by
      apply Nat.mul_le_mul_left
      calc 1 + 2 * B_pay ≤ 2 ^ L + 2 * 2 ^ L := Nat.add_le_add h1_2L (Nat.mul_le_mul_left 2 hB)
        _ = 3 * 2 ^ L := by ring
        _ ≤ 3 * X := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right _ (by omega))
    have hd : 3 + nE + 2 * nEnd + 1 ≤ (nEnd + 1) * X := by
      have hnE : nE ≤ nEnd := by omega
      calc 3 + nE + 2 * nEnd + 1 ≤ 4 * (nEnd + 1) := by omega
        _ = (nEnd + 1) * 4 := by ring
        _ ≤ (nEnd + 1) * X := Nat.mul_le_mul_left _ h4X
    calc (3 * L + 1) + nE * (3 * L + 1) + nEnd * (1 + 2 * B_pay) + (3 + nE + 2 * nEnd) + 1
        ≤ X + nEnd * X + nEnd * (3 * X) + (nEnd + 1) * X := by omega
      _ = (5 * nEnd + 2) * X := by ring
      _ ≤ (nEnd + 1) * 5 * X := by
          apply Nat.mul_le_mul_right; omega
  have hstep : nEnd * (2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay) ≤
      nEnd * (16 * X) := Nat.mul_le_mul_left nEnd hmain
  calc (3 * L + 1) + nE * (3 * L + 1) + nEnd * (1 + 2 * B_pay) +
        (2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay) +
        nEnd * (2 ^ L * (L + 1) + L * (2 ^ L * (4 * L + 9)) + 3 * L + 3 + 4 * B_pay) +
        (3 + nE + 2 * nEnd) + 1 + P_sMax * 0 + P_SMax * 0
      ≤ (nEnd + 1) * 5 * X + 16 * X + nEnd * (16 * X) := by omega
    _ = (nEnd + 1) * 21 * X := by ring

/-- Adaptive `F_2` outer-tuple realization obeying `(16)` with explicit `TermCircuit`
implementations of every vertex factor `K ι v` (`compression.md` §1/§2). -/
theorem circuit_s1_adaptive_realization_eq16 (N : WireNetworkSpec)
    (hgeom : WireGeometryAssumptions N) {H H' : ℝ} (hH0 : 0 ≤ H) (hHH' : H < H')
    (h15 : AdmissibleIneq15 N H) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C_tpl : ℕ,
      ∀ a : N.I → ℕ, Nonempty (CircuitOuterWireRealization N a H' C₀ C_tpl) := by
  by_cases hI : Nonempty N.I
  · obtain ⟨T⟩ := buildRatS1Template N hgeom hI hH0 hHH' h15
    let P := mkS1Params N T
    let C_p : ℕ := Nat.ceil (Real.sqrt (∑ _i : N.I, (1 : ℝ) / N.p _i)) + 1
    let C_d : ℕ := T.j₀ * (C_p + 1)
    let sS_max : ℕ := P.s_max + P.S_max
    let K₀ : ℕ := Nat.clog 2 (C_d * sS_max + 2) + 1
    let C_L : ℕ := max P.b_s P.b_S + K₀ + 2
    let C_2L : ℕ := 2 ^ max P.b_s P.b_S + 4 * (C_d * sS_max + 2)
    let C_hid_v : ℕ := P.b_j + 2 * Fintype.card N.E * P.S_max
    let C_step : ℕ := s1StepGateCapUniform T P 1
    let C_fin : ℕ := (2 * Fintype.card N.E + 1) * 21
    let C_tpl : ℕ := max 1 (max (C_d * C_hid_v)
      (C_L + C_d * C_step * C_L ^ 2 + C_fin * C_2L * C_L ^ 2))
    refine ⟨T.C₀, T.hC₀, C_tpl, fun a => ?_⟩
    by_cases ha0 : a = 0
    · let gI : N.I → Fin T.KI := fun _ => ⟨0, T.hKI⟩
      have hle : ∀ i, a i ≤ 0 * T.d_vec gI i := fun i => by simp [ha0]
      have hbd : ∀ L_lf : TreeLeaf (ratTemplateTree T gI 0 0),
          Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
            H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + T.C₀ := fun L_lf => by
        cases L_lf
        simp only [TreeLeaf.totalWidths, TreeLeaf.selCode, TreeLeaf.payWidths,
          Compression.weightedNormSq, List.length_nil, Nat.cast_zero, zero_add,
          zero_pow (by decide : 2 ≠ 0), zero_div, Finset.sum_const_zero]
        have hsum0 : (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) = 0 := by simp [ha0]
        rw [hsum0, mul_zero, zero_add]
        exact T.hC₀
      let R := adaptiveTree_to_outerRealization (ratTemplateTree T gI 0 0) hle hbd
      have hC_tpl1 : 1 ≤ C_tpl := le_max_left _ _
      exact ⟨{
        toOuterWireRealization := R
        Kcirc := fun ι v => buildS1LeafCircuit T P gI v a 0 ι
        Kcirc_wf := fun ι hι v => by
          dsimp only [R, adaptiveTree_to_outerRealization] at hι
          obtain ⟨L_lf, _, rfl⟩ := Finset.mem_image.mp hι
          have hL := ratTemplateTree_leaf_bounds T P gI 0 0 L_lf
          exact buildS1LeafCircuit_wf T P gI v a 0 _ hL.1 hL.2
        Kcirc_numIn := fun ι _ v => by dsimp only [buildS1LeafCircuit]; rw [if_pos rfl]
        Kcirc_hid_le := fun ι _ v => by
          dsimp only [buildS1LeafCircuit]; rw [if_pos rfl]
          exact le_trans hC_tpl1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        Kcirc_gates_le := fun ι _ v => by
          dsimp only [buildS1LeafCircuit]; rw [if_pos rfl]
          simp only [List.length_singleton]
          have h1 : 1 ≤ (maxDem N a + 1) * (Nat.clog 2 (maxDem N a + 2) + 2) ^ 3 :=
            Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)))
          rw [mul_assoc]
          exact le_trans hC_tpl1 (Nat.le_mul_of_pos_right C_tpl h1)
        Kcirc_parity := fun ι hι v de se =>
          buildS1LeafCircuit_parity_eq T P gI v a 0 ι hι de se
      }⟩
    · obtain ⟨gI, hgI⟩ := T.pickGI_spec a ha0
      let m_a : ℝ := Compression.weightedNorm N.p (fun i => (a i : ℝ))
      have hm_a_nn : 0 ≤ m_a := Real.sqrt_nonneg _
      let k_blk : ℕ := Nat.ceil (m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)))
      let depth : ℕ := k_blk * T.j₀
      have hM_pos : (0 : ℝ) < (T.M_nat : ℝ) := by exact_mod_cast T.hM
      have hj₀_pos : (0 : ℝ) < (T.j₀ : ℝ) := by exact_mod_cast T.hj₀
      have hle : ∀ i, a i ≤ depth * T.d_vec gI i := fun i => by
        have hreal : (a i : ℝ) ≤ ((depth * T.d_vec gI i : ℕ) : ℝ) := by
          dsimp only [depth, k_blk, m_a]; push_cast; exact hgI i
        exact_mod_cast hreal
      have hT_obeys := ratTemplateTree_obeys T gI depth 0
      have hbd : ∀ L_lf : TreeLeaf (ratTemplateTree T gI depth 0),
          Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
            H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + T.C₀ := fun L_lf => by
        have hnb := AdaptiveTree.norm_bound hM_pos T.hR₁ T.hB₀ _ hT_obeys L_lf
        have hbound_norm :
            Compression.weightedNorm N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
            T.R₂ * (m_a + (T.j₀ : ℝ) * (T.M_nat : ℝ)) := by
          by_cases hk0 : k_blk = 0
          · have hd0 : depth = 0 := by simp [depth, hk0]
            have h1 : (T.M_nat : ℝ) * ((depth : ℝ) * T.R₁ + T.B₀ * Real.sqrt depth) = 0 := by
              simp [hd0]
            have h2 :
                Compression.weightedNorm N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤ 0 :=
              h1 ▸ hnb
            exact le_trans h2 (mul_nonneg (le_trans T.hR₁ T.hR₁₂.le) (by positivity))
          · have hk1 : (1 : ℝ) ≤ (k_blk : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
            have hsqk : Real.sqrt (k_blk : ℝ) ≤ (k_blk : ℝ) := by
              rw [Real.sqrt_le_left (by positivity)]; nlinarith [hk1]
            have hdepth_cast : (depth : ℝ) = (k_blk : ℝ) * (T.j₀ : ℝ) := by simp [depth]
            have hsqrt : Real.sqrt (depth : ℝ) ≤ (k_blk : ℝ) * Real.sqrt (T.j₀ : ℝ) := by
              rw [hdepth_cast, Real.sqrt_mul (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_right hsqk (Real.sqrt_nonneg _)
            have hinner : (depth : ℝ) * T.R₁ + T.B₀ * Real.sqrt depth ≤
                (k_blk : ℝ) * ((T.j₀ : ℝ) * T.R₁ + T.B₀ * Real.sqrt T.j₀) := by
              have h1 : T.B₀ * Real.sqrt depth ≤ T.B₀ * ((k_blk : ℝ) * Real.sqrt T.j₀) :=
                mul_le_mul_of_nonneg_left hsqrt T.hB₀
              rw [hdepth_cast] at h1 ⊢
              linarith
            have hstep1 : (T.M_nat : ℝ) * ((depth : ℝ) * T.R₁ + T.B₀ * Real.sqrt depth) ≤
                (k_blk : ℝ) * ((T.M_nat : ℝ) * ((T.j₀ : ℝ) * T.R₁ + T.B₀ * Real.sqrt T.j₀)) := by
              have hmul := mul_le_mul_of_nonneg_left hinner hM_pos.le; linarith
            have hstep2 : (k_blk : ℝ) *
                ((T.M_nat : ℝ) * ((T.j₀ : ℝ) * T.R₁ + T.B₀ * Real.sqrt T.j₀)) ≤
                (k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ) * T.R₂) :=
              mul_le_mul_of_nonneg_left T.hj₀_le (Nat.cast_nonneg _)
            have hk_upper : (k_blk : ℝ) < m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)) + 1 :=
              Nat.ceil_lt_add_one (div_nonneg hm_a_nn (by positivity))
            have hjM_pos : (0 : ℝ) < (T.j₀ : ℝ) * (T.M_nat : ℝ) := by positivity
            have hk_mul : (k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ)) ≤
                m_a + (T.j₀ : ℝ) * (T.M_nat : ℝ) := by
              have hlt := mul_lt_mul_of_pos_right hk_upper hjM_pos
              rw [add_mul, div_mul_cancel₀ _ hjM_pos.ne', one_mul] at hlt
              exact hlt.le
            have hstep3 : (k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ) * T.R₂) ≤
                T.R₂ * (m_a + (T.j₀ : ℝ) * (T.M_nat : ℝ)) := by
              have heq : (k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ) * T.R₂) =
                  T.R₂ * ((k_blk : ℝ) * ((T.j₀ : ℝ) * (T.M_nat : ℝ))) := by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_left hk_mul (le_trans T.hR₁ T.hR₁₂.le)
            exact le_trans hnb (le_trans hstep1 (le_trans hstep2 hstep3))
        have hsq : Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
            (T.R₂ * (m_a + (T.j₀ : ℝ) * (T.M_nat : ℝ))) ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound_norm 2
          have hnn :
              0 ≤ Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) :=
            Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (N.hq e).le
          rwa [Real.sq_sqrt hnn] at h1
        have hmsq : m_a ^ 2 = ∑ i : N.I, (a i : ℝ) ^ 2 / N.p i :=
          weightedNorm_sq' N.p N.hp (fun i => (a i : ℝ))
        have hfin := T.hC₀_bd m_a hm_a_nn
        rw [hmsq] at hfin
        exact le_trans hsq hfin
      let R := adaptiveTree_to_outerRealization (ratTemplateTree T gI depth 0) hle hbd
      have hma_pos : 0 < m_a := by
        obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
          by_contra h; exact ha0 (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
        have hsq_pos : 0 < ∑ i : N.I, (a i : ℝ) ^ 2 / N.p i := by
          apply Finset.sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (N.hp i).le)
          refine ⟨i₀, Finset.mem_univ i₀, div_pos ?_ (N.hp i₀)⟩
          have : (0 : ℝ) < (a i₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi₀
          positivity
        exact Real.sqrt_pos.mpr hsq_pos
      have hk_pos : 0 < k_blk := Nat.ceil_pos.mpr (div_pos hma_pos (mul_pos hj₀_pos hM_pos))
      have hdepth : 0 < depth := Nat.mul_pos hk_pos T.hj₀
      have hma_le : m_a ≤ (C_p : ℝ) * (maxDem N a : ℝ) := by
        have hsq_le : ∑ i : N.I, (a i : ℝ) ^ 2 / N.p i ≤
            (maxDem N a : ℝ) ^ 2 * ∑ i : N.I, (1 : ℝ) / N.p i := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          have ha_le : (a i : ℝ) ≤ (maxDem N a : ℝ) := by exact_mod_cast le_maxDem N a i
          have hsq : (a i : ℝ) ^ 2 ≤ (maxDem N a : ℝ) ^ 2 := by nlinarith
          have hp_pos := N.hp i
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hsq hp_pos.le
        have hrt : m_a ≤ (maxDem N a : ℝ) * Real.sqrt (∑ _i : N.I, (1 : ℝ) / N.p _i) := by
          rw [show m_a = Real.sqrt (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) from rfl]
          calc Real.sqrt (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i)
              ≤ Real.sqrt ((maxDem N a : ℝ) ^ 2 * ∑ _i : N.I, (1 : ℝ) / N.p _i) :=
                Real.sqrt_le_sqrt hsq_le
            _ = (maxDem N a : ℝ) * Real.sqrt (∑ _i : N.I, (1 : ℝ) / N.p _i) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
        have hcp : Real.sqrt (∑ _i : N.I, (1 : ℝ) / N.p _i) ≤ (C_p : ℝ) := by
          exact le_trans (Nat.le_ceil _) (by norm_cast; omega)
        calc m_a ≤ (maxDem N a : ℝ) * (C_p : ℝ) :=
              le_trans hrt (mul_le_mul_of_nonneg_left hcp (Nat.cast_nonneg _))
          _ = (C_p : ℝ) * (maxDem N a : ℝ) := mul_comm _ _
      have hdepth_le : depth ≤ C_d * (maxDem N a + 1) := by
        have hk_real : (k_blk : ℝ) ≤ (C_p : ℝ) * (maxDem N a : ℝ) + 1 := by
          have hk1 : (k_blk : ℝ) < m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)) + 1 :=
            Nat.ceil_lt_add_one (div_nonneg hm_a_nn (by positivity))
          have hjM1 : 1 ≤ (T.j₀ : ℝ) * (T.M_nat : ℝ) := by exact_mod_cast Nat.mul_pos T.hj₀ T.hM
          have hdiv : m_a / ((T.j₀ : ℝ) * (T.M_nat : ℝ)) ≤ m_a :=
            div_le_self hm_a_nn hjM1
          linarith
        have hk_nat : k_blk ≤ C_p * maxDem N a + 1 := by
          have hk2 : (k_blk : ℝ) < ((C_p * maxDem N a + 1 : ℕ) : ℝ) + 1 := by
            push_cast; linarith
          exact Nat.lt_succ_iff.mp (by exact_mod_cast hk2)
        have : depth ≤ T.j₀ * (C_p * maxDem N a + 1) := by
          calc depth = k_blk * T.j₀ := rfl
            _ = T.j₀ * k_blk := mul_comm _ _
            _ ≤ T.j₀ * (C_p * maxDem N a + 1) := Nat.mul_le_mul_left _ hk_nat
        calc depth ≤ T.j₀ * (C_p * maxDem N a + 1) := this
          _ ≤ T.j₀ * ((C_p + 1) * (maxDem N a + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = C_d * (maxDem N a + 1) := by simp only [C_d]; ring
      let L := max (max P.b_s P.b_S) (Nat.clog 2 (depth * sS_max + 2) + 1)
      have hL_clog : Nat.clog 2 (depth * sS_max + 2) ≤ Nat.clog 2 (maxDem N a + 2) + K₀ := by
        have hdm : depth * sS_max + 2 ≤ (C_d * sS_max + 2) * (maxDem N a + 1) := by
          have h2m : 2 ≤ 2 * (maxDem N a + 1) := Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)
          calc depth * sS_max + 2 ≤ C_d * (maxDem N a + 1) * sS_max + 2 := by gcongr
            _ ≤ C_d * (maxDem N a + 1) * sS_max + 2 * (maxDem N a + 1) := by omega
            _ = (C_d * sS_max + 2) * (maxDem N a + 1) := by ring
        have hp1 : C_d * sS_max + 2 ≤ 2 ^ K₀ := by
          have hcl := Nat.le_pow_clog (by decide : 1 < 2) (C_d * sS_max + 2)
          dsimp only [K₀]
          exact le_trans hcl (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
        have hp2 : maxDem N a + 1 ≤ 2 ^ Nat.clog 2 (maxDem N a + 2) :=
          le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide : 1 < 2) (maxDem N a + 2))
        have hpow : depth * sS_max + 2 ≤ 2 ^ (Nat.clog 2 (maxDem N a + 2) + K₀) := by
          rw [pow_add]
          exact le_trans hdm (by rw [mul_comm]; exact Nat.mul_le_mul hp2 hp1)
        exact (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
      have hL_le : L + 2 ≤ C_L * (Nat.clog 2 (maxDem N a + 2) + 2) := by
        have h1 : L ≤ max P.b_s P.b_S + Nat.clog 2 (maxDem N a + 2) + K₀ + 1 := by
          dsimp only [L]; omega
        have h2 : L + 2 ≤ C_L + (Nat.clog 2 (maxDem N a + 2) + 2) := by
          dsimp only [C_L]; omega
        have hA2 : 2 ≤ C_L := by dsimp only [C_L]; omega
        have hB2 : 2 ≤ Nat.clog 2 (maxDem N a + 2) + 2 := by omega
        nlinarith only [h2, hA2, hB2]
      have h2L_le : 2 ^ L ≤ C_2L * (maxDem N a + 1) := by
        have h1m : 1 ≤ maxDem N a + 1 := Nat.succ_pos _
        have hpow1 : 2 ^ (Nat.clog 2 (depth * sS_max + 2) + 1) <
            4 * (depth * sS_max + 2) := pow_clog_succ_lt (by omega)
        have hpow2 : 4 * (depth * sS_max + 2) ≤ 4 * (C_d * sS_max + 2) * (maxDem N a + 1) := by
          have h2m : 2 ≤ 2 * (maxDem N a + 1) := Nat.le_mul_of_pos_right 2 h1m
          calc 4 * (depth * sS_max + 2)
              ≤ 4 * (C_d * (maxDem N a + 1) * sS_max + 2) := by gcongr
            _ ≤ 4 * (C_d * (maxDem N a + 1) * sS_max + 2 * (maxDem N a + 1)) := by omega
            _ = 4 * (C_d * sS_max + 2) * (maxDem N a + 1) := by ring
        have hmx : 2 ^ L ≤ 2 ^ max P.b_s P.b_S + 2 ^ (Nat.clog 2 (depth * sS_max + 2) + 1) := by
          dsimp only [L]
          rcases le_total (max P.b_s P.b_S) (Nat.clog 2 (depth * sS_max + 2) + 1) with h | h
          · rw [max_eq_right h]; exact Nat.le_add_left _ _
          · rw [max_eq_left h]; exact Nat.le_add_right _ _
        calc 2 ^ L ≤ 2 ^ max P.b_s P.b_S + 2 ^ (Nat.clog 2 (depth * sS_max + 2) + 1) := hmx
          _ ≤ 2 ^ max P.b_s P.b_S * (maxDem N a + 1) +
                4 * (C_d * sS_max + 2) * (maxDem N a + 1) :=
              Nat.add_le_add (Nat.le_mul_of_pos_right _ h1m) (le_trans hpow1.le hpow2)
          _ = C_2L * (maxDem N a + 1) := by simp only [C_2L]; ring
      exact ⟨{
        toOuterWireRealization := R
        Kcirc := fun ι v => buildS1LeafCircuit T P gI v a depth ι
        Kcirc_wf := fun ι hι v => by
          dsimp only [R, adaptiveTree_to_outerRealization] at hι
          obtain ⟨L_lf, _, rfl⟩ := Finset.mem_image.mp hι
          have hL := ratTemplateTree_leaf_bounds T P gI depth 0 L_lf
          exact buildS1LeafCircuit_wf T P gI v a depth _ hL.1 hL.2
        Kcirc_numIn := fun ι _ v => by
          dsimp only [buildS1LeafCircuit]; rw [if_neg hdepth.ne']
        Kcirc_hid_le := fun ι _ v => by
          dsimp only [buildS1LeafCircuit]; rw [if_neg hdepth.ne']
          have hsh : s1StepHid P v ≤ C_hid_v := by
            dsimp only [s1StepHid, C_hid_v]
            have := incSupEnds_len_le N v
            nlinarith only [this]
          calc depth * s1StepHid P v ≤ C_d * (maxDem N a + 1) * C_hid_v :=
                Nat.mul_le_mul hdepth_le hsh
            _ = (C_d * C_hid_v) * (maxDem N a + 1) := by ring
            _ ≤ C_tpl * (maxDem N a + 1) := by
                apply Nat.mul_le_mul_right
                exact le_trans (le_max_left _ _) (le_max_right _ _)
        Kcirc_gates_le := fun ι hι v => by
          dsimp only [R, adaptiveTree_to_outerRealization] at hι
          obtain ⟨L_lf, _, rfl⟩ := Finset.mem_image.mp hι
          have hL_bd := ratTemplateTree_leaf_bounds T P gI depth 0 L_lf
          dsimp only [buildS1LeafCircuit]; rw [if_neg hdepth.ne']
          have h2L_strict : depth * sS_max + 1 < 2 ^ L := by
            have h1 := nat_lt_two_pow_clog_succ (depth * sS_max + 1)
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
          have hsel_bd : depth * P.s_max ≤ 2 ^ L := by
            have : depth * P.s_max ≤ depth * sS_max := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
            omega
          have hpay_bd : depth * P.S_max ≤ 2 ^ L := by
            have : depth * P.S_max ≤ depth * sS_max := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
            omega
          have hw := buildS1FinalCheck_wf_prefix_len T P gI v a L (incNumIn N a _ v)
            (incNumIn N a _ v + depth * s1StepHid P v) depth (depth * sS_max)
            (L_lf.selCode.length, L_lf.payWidths) hdepth (le_refl _) (le_refl _)
            (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_trans (le_max_right _ _) (le_max_left _ _)) hsel_bd hpay_bd
            (le_trans hL_bd.1 (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
            (fun e => le_trans (hL_bd.2 e) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
            (le_trans hL_bd.1 hsel_bd) (fun e => le_trans (hL_bd.2 e) hpay_bd)
          have hstep_b : s1StepGateCap T P v L ≤ C_step * (L + 2) ^ 2 := by
            calc s1StepGateCap T P v L
                ≤ s1StepGateCapUniform T P L := s1StepGateCap_le_uniform T P v L
              _ ≤ C_step * (L + 1) ^ 2 := s1StepGateCapUniform_le_quad T P L
              _ ≤ C_step * (L + 2) ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
          have hfin_b : s1FinalGateCap N P.s_max P.S_max L (depth * sS_max) ≤
              C_fin * (2 ^ L * (L + 2) ^ 2) :=
            s1FinalGateCap_le_bound N P.s_max P.S_max L (depth * sS_max) (by omega)
          set clg := Nat.clog 2 (maxDem N a + 2) + 2
          have hclg1 : 1 ≤ clg := by omega
          have hclg23 : clg ^ 2 ≤ clg ^ 3 := by
            calc clg ^ 2 = clg ^ 2 * 1 := (mul_one _).symm
              _ ≤ clg ^ 2 * clg := Nat.mul_le_mul_left _ hclg1
              _ = clg ^ 3 := by ring
          have hL2_clg : (L + 2) ^ 2 ≤ C_L ^ 2 * clg ^ 2 := by
            calc (L + 2) ^ 2 ≤ (C_L * clg) ^ 2 := Nat.pow_le_pow_left hL_le 2
              _ = C_L ^ 2 * clg ^ 2 := by ring
          have hm1 : 1 ≤ maxDem N a + 1 := Nat.succ_pos _
          have hgate1 : L + 2 ≤ C_L * (maxDem N a + 1) * clg ^ 2 := by
            calc L + 2 ≤ C_L * clg := hL_le
              _ ≤ (C_L * (maxDem N a + 1)) * (clg * clg) :=
                Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hm1) (Nat.le_mul_of_pos_right _ hclg1)
              _ = C_L * (maxDem N a + 1) * clg ^ 2 := by ring
          have hgate2 : depth * s1StepGateCap T P v L ≤
              (C_d * C_step * C_L ^ 2) * (maxDem N a + 1) * clg ^ 2 := by
            calc depth * s1StepGateCap T P v L
                ≤ (C_d * (maxDem N a + 1)) * (C_step * (L + 2) ^ 2) :=
                  Nat.mul_le_mul hdepth_le hstep_b
              _ ≤ (C_d * (maxDem N a + 1)) * (C_step * (C_L ^ 2 * clg ^ 2)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL2_clg)
              _ = (C_d * C_step * C_L ^ 2) * (maxDem N a + 1) * clg ^ 2 := by ring
          have hgate3 : s1FinalGateCap N P.s_max P.S_max L (depth * sS_max) ≤
              (C_fin * C_2L * C_L ^ 2) * (maxDem N a + 1) * clg ^ 2 := by
            calc s1FinalGateCap N P.s_max P.S_max L (depth * sS_max)
                ≤ C_fin * (2 ^ L * (L + 2) ^ 2) := hfin_b
              _ ≤ C_fin * ((C_2L * (maxDem N a + 1)) * (C_L ^ 2 * clg ^ 2)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul h2L_le hL2_clg)
              _ = (C_fin * C_2L * C_L ^ 2) * (maxDem N a + 1) * clg ^ 2 := by ring
          have htot : (L + 2) + depth * s1StepGateCap T P v L +
              s1FinalGateCap N P.s_max P.S_max L (depth * sS_max) ≤
              C_tpl * (maxDem N a + 1) * clg ^ 3 := by
            have hC_sum : C_L + C_d * C_step * C_L ^ 2 + C_fin * C_2L * C_L ^ 2 ≤ C_tpl :=
              le_trans (le_max_right _ _) (le_max_right _ _)
            calc (L + 2) + depth * s1StepGateCap T P v L +
                  s1FinalGateCap N P.s_max P.S_max L (depth * sS_max)
                ≤ C_L * (maxDem N a + 1) * clg ^ 2 +
                    (C_d * C_step * C_L ^ 2) * (maxDem N a + 1) * clg ^ 2 +
                    (C_fin * C_2L * C_L ^ 2) * (maxDem N a + 1) * clg ^ 2 :=
                  Nat.add_le_add (Nat.add_le_add hgate1 hgate2) hgate3
              _ = (C_L + C_d * C_step * C_L ^ 2 + C_fin * C_2L * C_L ^ 2) *
                    (maxDem N a + 1) * clg ^ 2 := by ring
              _ ≤ C_tpl * (maxDem N a + 1) * clg ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_sum)
              _ ≤ C_tpl * (maxDem N a + 1) * clg ^ 3 :=
                  Nat.mul_le_mul_left _ hclg23
          exact le_trans hw.2.2.2.2 htot
        Kcirc_parity := fun ι hι v de se =>
          buildS1LeafCircuit_parity_eq T P gI v a depth ι hι de se
      }⟩
  · refine ⟨0, le_rfl, 1, fun a => ?_⟩
    have hle : ∀ i : N.I, a i ≤ 0 * (0 : ℕ) := fun i => (not_nonempty_iff.mp hI).elim i
    have hbd : ∀ L_lf : TreeLeaf (AdaptiveTree.leaf (N := N) (d := fun _ => 0)),
        Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
          H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + 0 := fun L_lf => by
      cases L_lf
      simp only [TreeLeaf.totalWidths, TreeLeaf.selCode, TreeLeaf.payWidths,
        Compression.weightedNormSq, List.length_nil, Nat.cast_zero, zero_add,
        zero_pow (by decide : 2 ≠ 0), zero_div, Finset.sum_const_zero]
      have : IsEmpty N.I := not_nonempty_iff.mp hI
      simp only [Fintype.sum_empty, mul_zero, add_zero, le_refl]
    let R := adaptiveTree_to_outerRealization AdaptiveTree.leaf hle hbd
    exact ⟨{
      toOuterWireRealization := R
      Kcirc := fun ι v =>
        { numIn := incNumIn N a ι v
          numHid := 1
          gates := [⟨incNumIn N a ι v, incNumIn N a ι v, fun b _ => b⟩] }
      Kcirc_wf := fun ι _ v => by
        refine ⟨by simp, fun i hi => ?_⟩
        simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi; simp
      Kcirc_numIn := fun _ _ _ => rfl
      Kcirc_hid_le := fun _ _ _ => by simp
      Kcirc_gates_le := fun _ _ _ => by
        simp only [List.length_singleton, one_mul]
        exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)))
      Kcirc_parity := fun ι hι v de se => by
        dsimp only [R, adaptiveTree_to_outerRealization] at hι
        obtain ⟨L_lf, _, rfl⟩ := Finset.mem_image.mp hι
        cases L_lf
        have hK_one : R.K (TreeLeaf.leaf.selCode.length, TreeLeaf.leaf.payWidths) v de se = 1 := by
          dsimp only [R, adaptiveTree_to_outerRealization]
          split_ifs with hAgree hLeaf
          · exact treeLeaf_leaf_evalPay hLeaf.choose _ _ _
          · exact absurd
              ⟨(TreeLeaf.leaf : TreeLeaf (AdaptiveTree.leaf (N := N) (d := fun _ => 0))),
                by simp only [TreeLeaf.selCode, List.ofFn_zero], rfl⟩ hLeaf
          · exfalso
            apply hAgree
            constructor <;> intro e _ <;> funext k <;> exact (Nat.not_lt_zero _ k.isLt).elim
        rw [hK_one]
        exact unitOddCircuit_parity _ _
    }⟩

/-- Explicit-circuit six-site replacement (`H = 31 / 16 < 63 / 32`, `(16)`). -/
theorem six_site_circuit_realization_eq16 (hgeom : WireGeometryAssumptions six_site_net) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C_tpl : ℕ,
      ∀ a : six_site_net.I → ℕ,
        Nonempty (CircuitOuterWireRealization six_site_net a (63 / 32) C₀ C_tpl) :=
  circuit_s1_adaptive_realization_eq16 six_site_net hgeom (by norm_num) (by norm_num)
    (six_site_cat0_admissible_15 hgeom)

/-- Explicit-circuit degree-`D` matrix replacement (`H = Γ * D / 4 < Γ * D / 2`, `(17)`). -/
theorem deg4_matrix_circuit_realization_eq17 {D : ℕ} (G : Deg4Graph D) (hD : 0 < D)
    {Γ : ℝ} (hΓ : 0 < Γ)
    (hcomp : ∀ (T : TestSpace) (x : Fin D → T.Carrier),
      independentPairVar T x ≤ Γ * G.energy T x)
    (hgeom : WireGeometryAssumptions (deg4_matrix_net G hD)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C_tpl : ℕ,
      ∀ a : (deg4_matrix_net G hD).I → ℕ, Nonempty
        (CircuitOuterWireRealization (deg4_matrix_net G hD) a (Γ * (D : ℝ) / 2) C₀ C_tpl) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hH0 : 0 ≤ Γ * (D : ℝ) / 4 := by positivity
  have hHH' : Γ * (D : ℝ) / 4 < Γ * (D : ℝ) / 2 := by
    have : 0 < Γ * (D : ℝ) := mul_pos hΓ hD_pos
    linarith
  exact circuit_s1_adaptive_realization_eq16 (deg4_matrix_net G hD) hgeom hH0 hHH'
    (deg4_matrix_admissible_15 G hD hΓ hcomp hgeom)

end CircuitS1AdaptiveRealization

/-! ### §3: Composable `TermCircuit` Combinators and `LayeredBaseGraph` -/

section LayeredBaseGraphSection

def joinFinAssign {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Bool) (f₂ : Fin n₂ → Bool) :
    Fin (n₁ + n₂) → Bool := fun k =>
  if hk : k.val < n₁ then f₁ ⟨k.val, hk⟩ else f₂ ⟨k.val - n₁, by omega⟩

lemma list_ofFn_joinFinAssign {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Bool) (f₂ : Fin n₂ → Bool) :
    List.ofFn (joinFinAssign f₁ f₂) = List.ofFn f₁ ++ List.ofFn f₂ := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    by_cases hi : i < n₁
    · simp only [List.getElem_ofFn, joinFinAssign, hi, ↓reduceDIte, List.getElem_append_left
        (by rw [List.length_ofFn]; exact hi : i < (List.ofFn f₁).length)]
    · have hi' : (List.ofFn f₁).length ≤ i := by rw [List.length_ofFn]; omega
      simp only [List.getElem_ofFn, joinFinAssign, hi, ↓reduceDIte, List.getElem_append_right hi',
        List.length_ofFn]

private lemma zmod2_sum_bool_prod {n₁ n₂ : ℕ} (g : (Fin n₁ → Bool) → (Fin n₂ → Bool) → ZMod 2) :
    (∑ f : Fin (n₁ + n₂) → Bool,
        g (fun k => f ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
          (fun k => f ⟨n₁ + k.val, Nat.add_lt_add_left k.isLt n₁⟩)) =
      ∑ f₁ : Fin n₁ → Bool, ∑ f₂ : Fin n₂ → Bool, g f₁ f₂ := by
  let e : (Fin (n₁ + n₂) → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool) :=
    { toFun := fun f =>
        (fun k => f ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩,
         fun k => f ⟨n₁ + k.val, Nat.add_lt_add_left k.isLt n₁⟩)
      invFun := fun p => joinFinAssign p.1 p.2
      left_inv := fun f => funext fun k => by
        dsimp only [joinFinAssign]
        split_ifs with hk
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun p => Prod.ext
        (funext fun k => by simp [joinFinAssign, k.isLt])
        (funext fun k => by simp [joinFinAssign]) }
  symm
  rw [← Fintype.sum_prod_type
    (f := fun p : (Fin n₁ → Bool) × (Fin n₂ → Bool) => g p.1 p.2)]
  exact Fintype.sum_equiv e.symm
    (fun p => g p.1 p.2)
    (fun f => g (fun k => f ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
      (fun k => f ⟨n₁ + k.val, Nat.add_lt_add_left k.isLt n₁⟩))
    fun p => by
      dsimp only [e, Equiv.coe_fn_symm_mk]
      congr 1
      · funext k; simp [joinFinAssign, k.isLt]
      · funext k; simp [joinFinAssign]

def hideTailInputs (nExt nLoc : ℕ) (c : TermCircuit) : TermCircuit :=
  { numIn := nExt
    numHid := nLoc + c.numHid
    gates := c.gates }

lemma hideTailInputs_wf (nExt nLoc : ℕ) (c : TermCircuit)
    (h : c.numIn = nExt + nLoc) (hwf : c.WellFormed) :
    (hideTailInputs nExt nLoc c).WellFormed := by
  refine ⟨hwf.1, fun i hi => ?_⟩
  have hg := hwf.2 i hi
  dsimp only [hideTailInputs]
  omega

lemma hideTailInputs_parity (nExt nLoc : ℕ) (c : TermCircuit)
    (h : c.numIn = nExt + nLoc) (x : Fin nExt → Bool) :
    (hideTailInputs nExt nLoc c).parity x =
      ∑ y : Fin nLoc → Bool, c.parity (joinFinAssign x y ∘ Fin.cast h) := by
  dsimp only [TermCircuit.parity, hideTailInputs]
  let g : (Fin nLoc → Bool) → (Fin c.numHid → Bool) → ZMod 2 := fun y z =>
    if (evalTermGates c.gates
        (List.ofFn (joinFinAssign x y ∘ Fin.cast h) ++ List.ofFn z)).getLastD false
    then 1 else 0
  have heq_f : ∀ f : Fin (nLoc + c.numHid) → Bool,
      (if ({ numIn := nExt, numHid := nLoc + c.numHid, gates := c.gates } : TermCircuit).eval x f
        then (1 : ZMod 2) else 0) =
      g (fun k => f ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
        (fun k => f ⟨nLoc + k.val, Nat.add_lt_add_left k.isLt nLoc⟩) := fun f => by
    have hsplit : f = joinFinAssign
        (fun k : Fin nLoc => f ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
        (fun k : Fin c.numHid => f ⟨nLoc + k.val, Nat.add_lt_add_left k.isLt nLoc⟩) := by
      funext k
      dsimp only [joinFinAssign]
      split_ifs with hk
      · rfl
      · congr 1; exact Fin.ext (by dsimp only; omega)
    have hl : List.ofFn x ++ List.ofFn f =
        List.ofFn (joinFinAssign x
          (fun k => f ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) ∘
          Fin.cast h) ++
        List.ofFn (fun k => f ⟨nLoc + k.val, Nat.add_lt_add_left k.isLt nLoc⟩) := by
      have hcast : List.ofFn (joinFinAssign x
          (fun k => f ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) ∘
          Fin.cast h) =
          List.ofFn x ++
          List.ofFn (fun k : Fin nLoc =>
            f ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) := by
        rw [← list_ofFn_joinFinAssign]
        apply List.ext_getElem
        · simp [h]
        · intro i h1 h2
          simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]
      rw [hcast, List.append_assoc]
      congr 1
      rw [← list_ofFn_joinFinAssign]
      exact congrArg List.ofFn hsplit
    simp only [g, TermCircuit.eval, hl]
  simp only [heq_f]
  exact zmod2_sum_bool_prod g

private lemma evalTermGates_append_singleton (gs : List TermGate)
    (g : TermGate) (init : List Bool) :
    evalTermGates (gs ++ [g]) init =
      let w := evalTermGates gs init
      w ++ [g.tt (w.getD g.in1 false) (w.getD g.in2 false)] := by
  rw [evalTermGates_append, evalTermGates]
  rfl

def checkAllFalseGatesAux (n : ℕ) : ℕ → List TermGate
  | 0 => []
  | k + 1 => checkAllFalseGatesAux n k ++
      [⟨n + 1 + k, k, fun acc xk => acc && !xk⟩]

lemma checkAllFalseGatesAux_len (n k : ℕ) :
    (checkAllFalseGatesAux n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [checkAllFalseGatesAux, ih]

def checkAllFalseCircuit (n : ℕ) : TermCircuit :=
  { numIn := n
    numHid := 1
    gates := ⟨n, n, fun b _ => b⟩ :: checkAllFalseGatesAux n n }

lemma checkAllFalseCircuit_wf (n : ℕ) : (checkAllFalseCircuit n).WellFormed := by
  dsimp only [checkAllFalseCircuit]
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [List.length_cons, checkAllFalseGatesAux_len] at hi
  cases i with
  | zero => simp
  | succ k =>
    have hk : k < n := by omega
    have haux : ∀ m (hm : k < m) (_hm_le : m ≤ n)
        (hp : k < (checkAllFalseGatesAux n m).length),
        (checkAllFalseGatesAux n m)[k]'hp =
          ⟨n + 1 + k, k, fun acc xk => acc && !xk⟩ := by
      intro m
      induction m with
      | zero => intro hm; exact absurd hm (Nat.not_lt_zero _)
      | succ m' ih =>
        intro hm hm_le hp
        dsimp only [checkAllFalseGatesAux] at hp ⊢
        by_cases hkm' : k < m'
        · have hlen' : k < (checkAllFalseGatesAux n m').length := by
            rw [checkAllFalseGatesAux_len]; exact hkm'
          rw [List.getElem_append_left hlen']
          exact ih hkm' (by omega) hlen'
        · have heq : k = m' := by omega
          subst heq
          have hge : (checkAllFalseGatesAux n k).length ≤ k := by
            rw [checkAllFalseGatesAux_len]
          rw [List.getElem_append_right hge]
          simp only [checkAllFalseGatesAux_len, Nat.sub_self, List.getElem_cons_zero]
    simp only [List.getElem_cons_succ,
      haux n hk le_rfl (by rw [checkAllFalseGatesAux_len]; exact hk)]
    omega

lemma checkAllFalseCircuit_parity (n : ℕ) (x : Fin n → Bool) :
    (checkAllFalseCircuit n).parity x =
      if (∀ k : Fin n, x k = false) then 1 else 0 := by
  have hstep : ∀ z : Fin 1 → Bool, ∀ m ≤ n,
      let init := List.ofFn x ++ List.ofFn z
      let gs := ⟨n, n, fun b _ => b⟩ :: checkAllFalseGatesAux n m
      (evalTermGates gs init).length = n + 1 + m + 1 ∧
        (evalTermGates gs init).getD (n + 1 + m) false =
          (z ⟨0, Nat.zero_lt_one⟩ &&
            decide (∀ k : Fin n, k.val < m → x k = false)) := by
    intro z m
    induction m with
    | zero =>
      intro _
      simp [evalTermGates, checkAllFalseGatesAux]
    | succ m' ih =>
      intro hm
      have ih' := ih (by omega)
      have hgs_eq : (⟨n, n, fun b _ => b⟩ :: checkAllFalseGatesAux n (m' + 1)) =
          (⟨n, n, fun b _ => b⟩ :: checkAllFalseGatesAux n m') ++
            [⟨n + 1 + m', m', fun acc xk => acc && !xk⟩] := rfl
      dsimp only
      rw [hgs_eq, evalTermGates_append_singleton]
      set w := evalTermGates (⟨n, n, fun b _ => b⟩ :: checkAllFalseGatesAux n m')
        (List.ofFn x ++ List.ofFn z)
      have hw_x : w.getD m' false = x ⟨m', hm⟩ := by
        have hlt : m' < (List.ofFn x ++ List.ofFn z).length := by simp; omega
        rw [evalTermGates_getD_lt _ _ _ hlt,
          list_getD_append_left (by simp; omega : m' < (List.ofFn x).length)]
        simp [List.getD_eq_getElem?_getD, show m' < n by omega]
      refine ⟨by rw [List.length_append, List.length_singleton, ih'.1]; omega, ?_⟩
      rw [list_getD_append_right (by rw [ih'.1]; omega), ih'.1,
        show n + 1 + (m' + 1) - (n + 1 + m' + 1) = 0 by omega]
      simp only [List.getD_cons_zero]
      rw [ih'.2, hw_x]
      by_cases hz : z ⟨0, Nat.zero_lt_one⟩ = true
      · rw [hz, Bool.true_and, Bool.true_and, Bool.eq_iff_iff, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro ⟨h1, h2⟩ k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | heq
          · exact h1 k hk'
          · have hkf : k = ⟨m', hm⟩ := Fin.ext heq
            rw [hkf]; exact h2
        · intro h
          refine ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), ?_⟩
          exact h ⟨m', hm⟩ (Nat.lt_succ_self m')
      · have hz0 : z 0 = false := Bool.eq_false_iff.mpr hz
        simp [hz0]
  have hev : ∀ z : Fin 1 → Bool,
      (checkAllFalseCircuit n).eval x z = true ↔
        z = (fun _ => true) ∧ ∀ k : Fin n, x k = false := fun z => by
    have hs := hstep z n le_rfl
    dsimp only [checkAllFalseCircuit, TermCircuit.eval]
    rw [list_getLastD_eq_getD_sub _ _ (by
      intro h; have hl := hs.1; rw [h] at hl; simp at hl)]
    rw [hs.1, show n + 1 + n + 1 - 1 = n + 1 + n by omega, hs.2]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hz, hx⟩
      refine ⟨funext fun k => by fin_cases k; exact hz, fun k => hx k k.isLt⟩
    · rintro ⟨hz, hx⟩
      exact ⟨by rw [hz], fun k _ => hx k⟩
  by_cases hall : ∀ k : Fin n, x k = false
  · rw [if_pos hall]
    have huniq : ∀ z : Fin 1 → Bool,
        (checkAllFalseCircuit n).eval x z = true ↔ z = (fun _ => true) := fun z => by
      rw [hev z]; exact ⟨fun h => h.1, fun h => ⟨h, hall⟩⟩
    have hpar := parity_eq_of_unique_witness (checkAllFalseCircuit n) x (Or.inl ⟨_, huniq⟩)
    rw [if_pos ⟨_, (huniq _).mpr rfl⟩] at hpar
    exact hpar
  · rw [if_neg hall]
    have hnone : ∀ z : Fin 1 → Bool, (checkAllFalseCircuit n).eval x z = false := fun z => by
      by_contra hnt
      have ht := Bool.eq_true_of_not_eq_false hnt
      exact hall ((hev z).mp ht).2
    have hpar := parity_eq_of_unique_witness (checkAllFalseCircuit n) x (Or.inr hnone)
    rw [if_neg (by rintro ⟨z, hz⟩; simp [hnone z] at hz)] at hpar
    exact hpar

def eqTwoVecGatesAux (n : ℕ) : ℕ → List TermGate
  | 0 => []
  | k + 1 => eqTwoVecGatesAux n k ++
      [⟨k, n + k, fun a b => a == b⟩,
       ⟨2 * n + 1 + 2 * k, 2 * n + 1 + 2 * k + 1, and⟩]

lemma eqTwoVecGatesAux_len (n k : ℕ) :
    (eqTwoVecGatesAux n k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [eqTwoVecGatesAux, ih]; omega

def eqTwoVecCircuit (n : ℕ) : TermCircuit :=
  { numIn := 2 * n
    numHid := 1
    gates := ⟨2 * n, 2 * n, fun b _ => b⟩ :: eqTwoVecGatesAux n n }

lemma eqTwoVecCircuit_wf (n : ℕ) : (eqTwoVecCircuit n).WellFormed := by
  dsimp only [eqTwoVecCircuit]
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [List.length_cons, eqTwoVecGatesAux_len] at hi
  cases i with
  | zero => simp
  | succ j =>
    have hj : j < 2 * n := by omega
    have haux : ∀ m (hm : j < 2 * m) (_hm_le : m ≤ n)
        (hp : j < (eqTwoVecGatesAux n m).length),
        if j % 2 = 0 then
          (eqTwoVecGatesAux n m)[j]'hp = ⟨j / 2, n + j / 2, fun a b => a == b⟩
        else
          (eqTwoVecGatesAux n m)[j]'hp = ⟨2 * n + 1 + (j - 1), 2 * n + 1 + j, and⟩ := by
      intro m
      induction m with
      | zero => intro hm; exact absurd hm (Nat.not_lt_zero _)
      | succ m' ih =>
        intro hm hm_le hp
        dsimp only [eqTwoVecGatesAux] at hp ⊢
        by_cases hjm' : j < 2 * m'
        · have hlen' : j < (eqTwoVecGatesAux n m').length := by
            rw [eqTwoVecGatesAux_len]; exact hjm'
          split_ifs with hp2
          · rw [List.getElem_append_left hlen']
            have ih' := ih hjm' (by omega) hlen'
            rwa [if_pos hp2] at ih'
          · rw [List.getElem_append_left hlen']
            have ih' := ih hjm' (by omega) hlen'
            rwa [if_neg hp2] at ih'
        · have hge : (eqTwoVecGatesAux n m').length ≤ j := by
            rw [eqTwoVecGatesAux_len]; omega
          rw [List.getElem_append_right hge]
          have hsub : j - (eqTwoVecGatesAux n m').length = 0 ∨
              j - (eqTwoVecGatesAux n m').length = 1 := by
            rw [eqTwoVecGatesAux_len]; omega
          rcases hsub with h0 | h1
          · have hj_eq : j = 2 * m' := by rw [eqTwoVecGatesAux_len] at h0; omega
            subst hj_eq
            simp [eqTwoVecGatesAux_len]
          · have hj_eq : j = 2 * m' + 1 := by rw [eqTwoVecGatesAux_len] at h1; omega
            subst hj_eq
            simp [eqTwoVecGatesAux_len, Nat.add_assoc]
    have hs := haux n hj le_rfl (by rw [eqTwoVecGatesAux_len]; exact hj)
    simp only [List.getElem_cons_succ]
    split_ifs at hs with hp
    · rw [hs]; dsimp only; omega
    · rw [hs]; dsimp only; omega

lemma eqTwoVecCircuit_parity (n : ℕ) (x : Fin (2 * n) → Bool) :
    (eqTwoVecCircuit n).parity x =
      if (∀ k : Fin n,
          x ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩ =
            x ⟨n + k.val, by omega⟩) then 1 else 0 := by
  have hstep : ∀ z : Fin 1 → Bool, ∀ m ≤ n,
      let init := List.ofFn x ++ List.ofFn z
      let gs := ⟨2 * n, 2 * n, fun b _ => b⟩ :: eqTwoVecGatesAux n m
      (evalTermGates gs init).length = 2 * n + 1 + 2 * m + 1 ∧
        (evalTermGates gs init).getD (2 * n + 1 + 2 * m) false =
          (z ⟨0, Nat.zero_lt_one⟩ &&
            decide (∀ k : Fin n, k.val < m →
              x ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩ =
                x ⟨n + k.val, by omega⟩)) := by
    intro z m
    induction m with
    | zero =>
      intro _
      simp [evalTermGates, eqTwoVecGatesAux]
    | succ m' ih =>
      intro hm
      have ih' := ih (by omega)
      have hgs_eq : (⟨2 * n, 2 * n, fun b _ => b⟩ :: eqTwoVecGatesAux n (m' + 1)) =
          ((⟨2 * n, 2 * n, fun b _ => b⟩ :: eqTwoVecGatesAux n m') ++
            [⟨m', n + m', fun a b => a == b⟩]) ++
            [⟨2 * n + 1 + 2 * m', 2 * n + 1 + 2 * m' + 1, and⟩] := by
        simp [eqTwoVecGatesAux, List.append_assoc]
      dsimp only
      rw [hgs_eq, evalTermGates_append_singleton, evalTermGates_append_singleton]
      set w0 := evalTermGates (⟨2 * n, 2 * n, fun b _ => b⟩ :: eqTwoVecGatesAux n m')
        (List.ofFn x ++ List.ofFn z)
      have hwm1 : w0.getD m' false = x ⟨m', by omega⟩ := by
        have hlt : m' < (List.ofFn x ++ List.ofFn z).length := by simp; omega
        rw [evalTermGates_getD_lt _ _ _ hlt,
          list_getD_append_left (by simp; omega : m' < (List.ofFn x).length)]
        simp [List.getD_eq_getElem?_getD, show m' < 2 * n by omega]
      have hwm2 : w0.getD (n + m') false = x ⟨n + m', by omega⟩ := by
        have hlt : n + m' < (List.ofFn x ++ List.ofFn z).length := by simp; omega
        rw [evalTermGates_getD_lt _ _ _ hlt,
          list_getD_append_left (by simp; omega : n + m' < (List.ofFn x).length)]
        simp [List.getD_eq_getElem?_getD, show n + m' < 2 * n by omega]
      set g1 := (w0.getD m' false == w0.getD (n + m') false)
      set w1 := w0 ++ [g1]
      have hw1_len : w1.length = 2 * n + 1 + 2 * m' + 2 := by
        rw [List.length_append, List.length_singleton, ih'.1]
      have hw1_acc : w1.getD (2 * n + 1 + 2 * m') false = w0.getD (2 * n + 1 + 2 * m') false := by
        rw [list_getD_append_left (by rw [ih'.1]; omega)]
      have hw1_eq : w1.getD (2 * n + 1 + 2 * m' + 1) false = g1 := by
        rw [list_getD_append_right (le_of_eq ih'.1), ih'.1, Nat.sub_self]
        simp
      refine ⟨by rw [List.length_append, List.length_singleton, hw1_len]; omega, ?_⟩
      rw [list_getD_append_right (by rw [hw1_len]; omega), hw1_len,
        show 2 * n + 1 + 2 * (m' + 1) - (2 * n + 1 + 2 * m' + 2) = 0 by omega]
      simp only [List.getD_cons_zero]
      rw [hw1_acc, hw1_eq, ih'.2]
      have hg1_eq : g1 = decide (x ⟨m', by omega⟩ = x ⟨n + m', by omega⟩) := by
        dsimp only [g1]
        rw [hwm1, hwm2, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      rw [hg1_eq]
      by_cases hz : z ⟨0, Nat.zero_lt_one⟩ = true
      · rw [hz, Bool.true_and, Bool.true_and, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩ k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | heq
          · exact h1 k hk'
          · have hk1 : (⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩ : Fin (2 * n)) =
                ⟨m', by omega⟩ := Fin.ext heq
            have hk2 : (⟨n + k.val, by omega⟩ : Fin (2 * n)) = ⟨n + m', by omega⟩ :=
              Fin.ext (by dsimp only; rw [heq])
            rw [hk1, hk2]; exact h2
        · intro h
          refine ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), ?_⟩
          exact h ⟨m', hm⟩ (Nat.lt_succ_self m')
      · have hz0 : z 0 = false := Bool.eq_false_iff.mpr hz
        simp [hz0]
  have hev : ∀ z : Fin 1 → Bool,
      (eqTwoVecCircuit n).eval x z = true ↔
        z = (fun _ => true) ∧ ∀ k : Fin n,
          x ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩ = x ⟨n + k.val, by omega⟩ := fun z => by
    have hs := hstep z n le_rfl
    dsimp only [eqTwoVecCircuit, TermCircuit.eval]
    rw [list_getLastD_eq_getD_sub _ _ (by
      intro h; have hl := hs.1; rw [h] at hl; simp at hl)]
    rw [hs.1, show 2 * n + 1 + 2 * n + 1 - 1 = 2 * n + 1 + 2 * n by omega, hs.2]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hz, hx⟩
      refine ⟨funext fun k => by fin_cases k; exact hz, fun k => hx k k.isLt⟩
    · rintro ⟨hz, hx⟩
      exact ⟨by rw [hz], fun k _ => hx k⟩
  by_cases hall : ∀ k : Fin n,
      x ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩ = x ⟨n + k.val, by omega⟩
  · rw [if_pos hall]
    have huniq : ∀ z : Fin 1 → Bool,
        (eqTwoVecCircuit n).eval x z = true ↔ z = (fun _ => true) := fun z => by
      rw [hev z]; exact ⟨fun h => h.1, fun h => ⟨h, hall⟩⟩
    have hpar := parity_eq_of_unique_witness (eqTwoVecCircuit n) x (Or.inl ⟨_, huniq⟩)
    rw [if_pos ⟨_, (huniq _).mpr rfl⟩] at hpar
    exact hpar
  · rw [if_neg hall]
    have hnone : ∀ z : Fin 1 → Bool, (eqTwoVecCircuit n).eval x z = false := fun z => by
      by_contra hnt
      have ht := Bool.eq_true_of_not_eq_false hnt
      exact hall ((hev z).mp ht).2
    have hpar := parity_eq_of_unique_witness (eqTwoVecCircuit n) x (Or.inr hnone)
    rw [if_neg (by rintro ⟨z, hz⟩; simp [hnone z] at hz)] at hpar
    exact hpar

structure SubCircuitItem (numIn : ℕ) where
  c : TermCircuit
  wf : c.WellFormed
  inMap : Fin c.numIn → Fin numIn

def remapWire (c : TermCircuit) (inMap : Fin c.numIn → ℕ)
    (hidOff gateOff w : ℕ) : ℕ :=
  if h : w < c.numIn then inMap ⟨w, h⟩
  else if w < c.numIn + c.numHid then hidOff + (w - c.numIn)
  else gateOff + (w - (c.numIn + c.numHid))

def remapGate (c : TermCircuit) (inMap : Fin c.numIn → ℕ)
    (hidOff gateOff : ℕ) (g : TermGate) : TermGate :=
  ⟨remapWire c inMap hidOff gateOff g.in1,
   remapWire c inMap hidOff gateOff g.in2,
   g.tt⟩

private lemma remapGate_wf_step {nAll : ℕ} (c : TermCircuit) (hwf : c.WellFormed)
    (inMap : Fin c.numIn → ℕ) (hin : ∀ j, inMap j < nAll)
    (hidOff gateOff : ℕ) (hhid : hidOff + c.numHid ≤ nAll) (hgate : nAll ≤ gateOff) :
    ∀ k (hk : k < c.gates.length),
      (remapGate c inMap hidOff gateOff (c.gates[k]'hk)).in1 < gateOff + k ∧
      (remapGate c inMap hidOff gateOff (c.gates[k]'hk)).in2 < gateOff + k := by
  intro k hk
  have hg := hwf.2 k hk
  have hrm : ∀ w, w < c.numIn + c.numHid + k →
      remapWire c inMap hidOff gateOff w < gateOff + k := by
    intro w hw
    dsimp only [remapWire]
    split_ifs with h1 h2
    · exact lt_of_lt_of_le (hin ⟨w, h1⟩) (Nat.le_trans hgate (Nat.le_add_right _ _))
    · have : hidOff + (w - c.numIn) < nAll := by omega
      omega
    · omega
  exact ⟨hrm _ hg.1, hrm _ hg.2⟩

private lemma evalTermGates_remap {nAll : ℕ} (c : TermCircuit) (hwf : c.WellFormed)
    (inMap : Fin c.numIn → ℕ) (hin : ∀ j, inMap j < nAll)
    (hidOff : ℕ) (hhid : hidOff + c.numHid ≤ nAll)
    (gsPrefix : List TermGate) (init : List Bool) (hinit : init.length = nAll)
    (x : Fin c.numIn → Bool) (z : Fin c.numHid → Bool)
    (hx : ∀ j : Fin c.numIn, (evalTermGates gsPrefix init).getD (inMap j) false = x j)
    (hz : ∀ k : Fin c.numHid, (evalTermGates gsPrefix init).getD (hidOff + k.val) false = z k) :
    let gateOff := nAll + gsPrefix.length
    let rgs := c.gates.map (remapGate c inMap hidOff gateOff)
    ∀ m ≤ c.gates.length,
      (evalTermGates (gsPrefix ++ rgs.take m) init).length = gateOff + m ∧
      ∀ j < m,
        (evalTermGates (gsPrefix ++ rgs.take m) init).getD (gateOff + j) false =
          (evalTermGates (c.gates.take m) (List.ofFn x ++ List.ofFn z)).getD
            (c.numIn + c.numHid + j) false := by
  intro gateOff rgs m hm
  have hw_len_base : (evalTermGates gsPrefix init).length = gateOff := by
    have := evalTermGates_length gsPrefix init
    omega
  induction m with
  | zero =>
    refine ⟨by simpa using hw_len_base, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m' ih =>
    have hm' : m' ≤ c.gates.length := Nat.le_of_lt hm
    have ih' := ih hm'
    have hrgs_len : rgs.length = c.gates.length := List.length_map _
    have htk1 : rgs.take (m' + 1) = rgs.take m' ++ [rgs[m']'(by rw [hrgs_len]; exact hm)] :=
      List.take_succ_eq_append_getElem (by rw [hrgs_len]; exact hm)
    have htk2 : c.gates.take (m' + 1) = c.gates.take m' ++ [c.gates[m']'hm] :=
      List.take_succ_eq_append_getElem hm
    rw [htk1, ← List.append_assoc, evalTermGates_append_singleton,
      htk2, evalTermGates_append_singleton]
    set W1 := evalTermGates (gsPrefix ++ rgs.take m') init
    set W2 := evalTermGates (c.gates.take m') (List.ofFn x ++ List.ofFn z)
    have hW2_len : W2.length = c.numIn + c.numHid + m' := by
      have := evalTermGates_length (c.gates.take m') (List.ofFn x ++ List.ofFn z)
      rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_take,
        min_eq_left hm'] at this
      exact this
    have hread : ∀ w, w < c.numIn + c.numHid + m' →
        W1.getD (remapWire c inMap hidOff gateOff w) false = W2.getD w false := by
      intro w hw
      dsimp only [remapWire]
      split_ifs with h1 h2
      · have hlt1 : inMap ⟨w, h1⟩ < (evalTermGates gsPrefix init).length := by
          rw [hw_len_base]; exact lt_of_lt_of_le (hin _) (Nat.le_add_right _ _)
        have hlt2 : w < (List.ofFn x ++ List.ofFn z).length := by
          rw [List.length_append, List.length_ofFn, List.length_ofFn]
          exact lt_of_lt_of_le h1 (Nat.le_add_right _ _)
        have hL : W1.getD (inMap ⟨w, h1⟩) false =
            (evalTermGates gsPrefix init).getD (inMap ⟨w, h1⟩) false := by
          dsimp only [W1]; rw [evalTermGates_append]; exact evalTermGates_getD_lt _ _ _ hlt1
        have hR : W2.getD w false = (List.ofFn x ++ List.ofFn z).getD w false :=
          evalTermGates_getD_lt _ _ _ hlt2
        rw [hL, hR, hx ⟨w, h1⟩, list_getD_append_left (by rw [List.length_ofFn]; exact h1)]
        simp [List.getD_eq_getElem?_getD, h1]
      · have hlt1 : hidOff + (w - c.numIn) < (evalTermGates gsPrefix init).length := by
          rw [hw_len_base]; omega
        have hlt2 : w < (List.ofFn x ++ List.ofFn z).length := by
          rw [List.length_append, List.length_ofFn, List.length_ofFn]; exact h2
        have hL : W1.getD (hidOff + (w - c.numIn)) false =
            (evalTermGates gsPrefix init).getD (hidOff + (w - c.numIn)) false := by
          dsimp only [W1]; rw [evalTermGates_append]; exact evalTermGates_getD_lt _ _ _ hlt1
        have hR : W2.getD w false = (List.ofFn x ++ List.ofFn z).getD w false :=
          evalTermGates_getD_lt _ _ _ hlt2
        rw [hL, hR, hz ⟨w - c.numIn, by omega⟩,
          list_getD_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn]
        simp [List.getD_eq_getElem?_getD, show w - c.numIn < c.numHid by omega]
      · have hsub : w - (c.numIn + c.numHid) < m' := by omega
        have heq := ih'.2 (w - (c.numIn + c.numHid)) hsub
        rw [show c.numIn + c.numHid + (w - (c.numIn + c.numHid)) = w by omega] at heq
        exact heq
    have hg := hwf.2 m' hm
    have hrm_get : rgs[m']'(by rw [hrgs_len]; exact hm) =
        remapGate c inMap hidOff gateOff (c.gates[m']'hm) := by
      simp [rgs]
    rw [hrm_get]
    have hnew_eq : (remapGate c inMap hidOff gateOff (c.gates[m']'hm)).tt
          (W1.getD (remapGate c inMap hidOff gateOff (c.gates[m']'hm)).in1 false)
          (W1.getD (remapGate c inMap hidOff gateOff (c.gates[m']'hm)).in2 false) =
        (c.gates[m']'hm).tt
          (W2.getD (c.gates[m']'hm).in1 false)
          (W2.getD (c.gates[m']'hm).in2 false) := by
      dsimp only [remapGate]
      rw [hread _ hg.1, hread _ hg.2]
    refine ⟨by rw [List.length_append, List.length_singleton, ih'.1]; omega, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | heq
    · have hlt1 : gateOff + j < W1.length := by rw [ih'.1]; omega
      have hlt2 : c.numIn + c.numHid + j < W2.length := by rw [hW2_len]; omega
      rw [list_getD_append_left hlt1, list_getD_append_left hlt2]
      exact ih'.2 j hj'
    · subst heq
      rw [list_getD_append_right (le_of_eq ih'.1), ih'.1, Nat.sub_self,
        list_getD_append_right (le_of_eq hW2_len), hW2_len, Nat.sub_self]
      simpa using hnew_eq

def composeAux {numIn : ℕ} (hidOff gateOff : ℕ) :
    List (SubCircuitItem numIn) → List TermGate × List ℕ
  | [] => ([], [])
  | it :: rest =>
    let rgs := it.c.gates.map (remapGate it.c (fun j => (it.inMap j).val) hidOff gateOff)
    let outW := gateOff + it.c.gates.length - 1
    let res := composeAux (hidOff + it.c.numHid) (gateOff + it.c.gates.length) rest
    (rgs ++ res.1, outW :: res.2)

lemma composeAux_outs_len {numIn : ℕ} (hidOff gateOff : ℕ)
    (items : List (SubCircuitItem numIn)) :
    (composeAux hidOff gateOff items).2.length = items.length := by
  induction items generalizing hidOff gateOff with
  | nil => rfl
  | cons it rest ih => simp [composeAux, ih]

lemma composeAux_gates_len {numIn : ℕ} (hidOff gateOff : ℕ)
    (items : List (SubCircuitItem numIn)) :
    (composeAux hidOff gateOff items).1.length =
      (items.map fun it => it.c.gates.length).sum := by
  induction items generalizing hidOff gateOff with
  | nil => rfl
  | cons it rest ih =>
    simp [composeAux, List.length_append, List.length_map, ih]

def andOutAux (gateOff acc : ℕ) : List ℕ → List TermGate
  | [] => []
  | w :: ws => ⟨acc, w, and⟩ :: andOutAux (gateOff + 1) gateOff ws

lemma andOutAux_len (gateOff acc : ℕ) (ws : List ℕ) :
    (andOutAux gateOff acc ws).length = ws.length := by
  induction ws generalizing gateOff acc with
  | nil => rfl
  | cons _ _ ih => simp [andOutAux, ih]

def composeTermList (numIn : ℕ) : List (SubCircuitItem numIn) → TermCircuit
  | [] =>
    { numIn := numIn
      numHid := 1
      gates := [⟨numIn, numIn, fun b _ => b⟩] }
  | it :: rest =>
    let hidTotal := it.c.numHid + (rest.map fun r => r.c.numHid).sum
    let nAll := numIn + hidTotal
    let res := composeAux numIn nAll (it :: rest)
    let gsAnd := andOutAux (nAll + res.1.length) res.2.head! res.2.tail
    { numIn := numIn
      numHid := hidTotal
      gates := res.1 ++ gsAnd }

lemma composeTermList_numIn {numIn : ℕ} (items : List (SubCircuitItem numIn)) :
    (composeTermList numIn items).numIn = numIn := by
  cases items <;> rfl

lemma composeTermList_numHid_le {numIn : ℕ} (items : List (SubCircuitItem numIn)) :
    (composeTermList numIn items).numHid ≤ (items.map fun it => it.c.numHid).sum + 1 := by
  cases items with
  | nil => simp [composeTermList]
  | cons it rest =>
    simp only [composeTermList, List.map_cons, List.sum_cons]
    omega

lemma composeTermList_gates_le {numIn : ℕ} (items : List (SubCircuitItem numIn)) :
    (composeTermList numIn items).gates.length ≤
      (items.map fun it => it.c.gates.length).sum + items.length + 1 := by
  cases items with
  | nil => simp [composeTermList]
  | cons it rest =>
    dsimp only [composeTermList]
    rw [List.length_append, composeAux_gates_len, andOutAux_len, List.length_tail,
      composeAux_outs_len]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma composeAux_wf {numIn nAll : ℕ} :
    ∀ (items : List (SubCircuitItem numIn)) (hidOff gateOff : ℕ),
      numIn ≤ hidOff →
      hidOff + (items.map fun it => it.c.numHid).sum ≤ nAll →
      nAll ≤ gateOff →
      (∀ i (hi : i < (composeAux hidOff gateOff items).1.length),
        ((composeAux hidOff gateOff items).1[i]'hi).in1 < gateOff + i ∧
        ((composeAux hidOff gateOff items).1[i]'hi).in2 < gateOff + i) ∧
      (∀ w ∈ (composeAux hidOff gateOff items).2,
        w < gateOff + (composeAux hidOff gateOff items).1.length) := by
  intro items
  induction items with
  | nil =>
    intro hidOff gateOff _ _ _
    exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hw => by simp [composeAux] at hw⟩
  | cons it rest ih =>
    intro hidOff gateOff hhid1 hhid2 hgate
    have ih' := ih (hidOff + it.c.numHid) (gateOff + it.c.gates.length)
      (by omega) (by simp only [List.map_cons, List.sum_cons] at hhid2; omega) (by omega)
    dsimp only [composeAux]
    set rgs := it.c.gates.map (remapGate it.c (fun j => (it.inMap j).val) hidOff gateOff)
    have hrgs_len : rgs.length = it.c.gates.length := List.length_map _
    constructor
    · intro i hi
      rw [List.length_append] at hi
      by_cases hi1 : i < rgs.length
      · rw [List.getElem_append_left hi1]
        have hi1' : i < it.c.gates.length := by rwa [hrgs_len] at hi1
        simp only [rgs, List.getElem_map]
        exact remapGate_wf_step it.c it.wf (fun j => (it.inMap j).val)
          (fun j => lt_of_lt_of_le (it.inMap j).isLt (by omega))
          hidOff gateOff (by simp only [List.map_cons, List.sum_cons] at hhid2; omega) hgate i hi1'
      · have hge : rgs.length ≤ i := Nat.le_of_not_lt hi1
        rw [List.getElem_append_right hge]
        have hi2 : i - rgs.length <
            (composeAux (hidOff + it.c.numHid) (gateOff + it.c.gates.length) rest).1.length := by
          rw [hrgs_len]; omega
        have hstep := ih'.1 (i - rgs.length) hi2
        have hbound : gateOff + it.c.gates.length + (i - rgs.length) = gateOff + i := by
          rw [hrgs_len]; omega
        exact ⟨lt_of_lt_of_le hstep.1 (le_of_eq hbound), lt_of_lt_of_le hstep.2 (le_of_eq hbound)⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rw [List.length_append, hrgs_len]
      rcases hw with rfl | hw'
      · have := it.wf.1
        omega
      · have := ih'.2 w hw'
        omega

private lemma andOutAux_wf (gateOff acc : ℕ) (ws : List ℕ)
    (hacc : acc < gateOff) (hws : ∀ w ∈ ws, w < gateOff) :
    ∀ i (hi : i < (andOutAux gateOff acc ws).length),
      ((andOutAux gateOff acc ws)[i]'hi).in1 < gateOff + i ∧
      ((andOutAux gateOff acc ws)[i]'hi).in2 < gateOff + i := by
  induction ws generalizing gateOff acc with
  | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | cons w rest ih =>
    intro i hi
    dsimp only [andOutAux] at hi ⊢
    cases i with
    | zero =>
      exact ⟨hacc, hws w (by simp)⟩
    | succ i' =>
      have hi' : i' < (andOutAux (gateOff + 1) gateOff rest).length := by
        simpa using hi
      have ih' := ih (gateOff + 1) gateOff (by omega)
        (fun w' hw' => lt_of_lt_of_le (hws w' (by simp [hw'])) (Nat.le_succ _)) i' hi'
      simp only [List.getElem_cons_succ]
      omega

lemma composeTermList_wf {numIn : ℕ} (items : List (SubCircuitItem numIn)) :
    (composeTermList numIn items).WellFormed := by
  cases items with
  | nil =>
    refine ⟨by simp [composeTermList], fun i hi => ?_⟩
    simp only [composeTermList, List.length_singleton, Nat.lt_one_iff] at hi
    subst hi; simp [composeTermList]
  | cons it rest =>
    dsimp only [composeTermList]
    set hidTotal := it.c.numHid + (rest.map fun r => r.c.numHid).sum
    set nAll := numIn + hidTotal
    set res := composeAux numIn nAll (it :: rest)
    set gsAnd := andOutAux (nAll + res.1.length) res.2.head! res.2.tail
    have hpos_it := it.wf.1
    have haux := composeAux_wf (nAll := nAll) (it :: rest) numIn nAll le_rfl
      (by simp only [List.map_cons, List.sum_cons]; exact le_rfl) le_rfl
    have hpos_res : 0 < res.1.length := by
      rw [composeAux_gates_len]; simp only [List.map_cons, List.sum_cons]; omega
    have hhead : res.2.head! < nAll + res.1.length :=
      haux.2 res.2.head! (by simp [res, composeAux])
    have htail : ∀ w ∈ res.2.tail, w < nAll + res.1.length := fun w hw =>
      haux.2 w (List.mem_of_mem_tail hw)
    have hwf_and := andOutAux_wf (nAll + res.1.length) res.2.head! res.2.tail hhead htail
    refine ⟨by rw [List.length_append]; omega, fun i hi => ?_⟩
    dsimp only at hi
    rw [List.length_append] at hi
    by_cases hi1 : i < res.1.length
    · rw [List.getElem_append_left hi1]
      exact haux.1 i hi1
    · have hge : res.1.length ≤ i := Nat.le_of_not_lt hi1
      rw [List.getElem_append_right hge]
      have hlen_gs : gsAnd.length = res.2.tail.length := andOutAux_len _ _ _
      have h_sub : i - res.1.length <
          (andOutAux (nAll + res.1.length) res.2.head! res.2.tail).length := by
        change i - res.1.length < gsAnd.length
        omega
      have h := hwf_and (i - res.1.length) h_sub
      dsimp only [gsAnd] at h ⊢
      omega

private lemma evalTermGates_andOutAux (gateOff acc : ℕ) (ws : List ℕ) (init : List Bool)
    (hinit : init.length = gateOff) (hpos : 0 < gateOff)
    (hacc : acc = gateOff - 1 ∨ ws ≠ []) (hws : ∀ w ∈ ws, w < gateOff) :
    (evalTermGates (andOutAux gateOff acc ws) init).getLastD false =
      (init.getD acc false && ws.all fun w => init.getD w false) := by
  induction ws generalizing gateOff acc init with
  | nil =>
    rcases hacc with rfl | hne
    · simp only [andOutAux, evalTermGates, List.foldl_nil, List.all_nil, Bool.and_true]
      rw [list_getLastD_eq_getD_sub _ _ (by intro h; simp [h] at hinit; omega), hinit]
    · exact absurd rfl hne
  | cons w rest ih =>
    dsimp only [andOutAux]
    rw [evalTermGates, List.foldl_cons]
    set init' := init ++ [init.getD acc false && init.getD w false]
    have hlen' : init'.length = gateOff + 1 := by
      rw [List.length_append, List.length_singleton, hinit]
    have ih' := ih (gateOff + 1) gateOff init' hlen' (by omega) (Or.inl (by omega))
      (fun w' hw' => lt_of_lt_of_le (hws w' (by simp [hw'])) (Nat.le_succ _))
    change (evalTermGates (andOutAux (gateOff + 1) gateOff rest) init').getLastD false = _
    rw [ih']
    have hacc' : init'.getD gateOff false = (init.getD acc false && init.getD w false) := by
      rw [list_getD_append_right (le_of_eq hinit), hinit, Nat.sub_self]
      simp
    have hall' : (rest.all fun w' => init'.getD w' false) =
        (rest.all fun w' => init.getD w' false) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro h w' hw'
        have hlt : w' < init.length := by rw [hinit]; exact hws w' (by simp [hw'])
        rw [← list_getD_append_left hlt]
        exact h w' hw'
      · intro h w' hw'
        have hlt : w' < init.length := by rw [hinit]; exact hws w' (by simp [hw'])
        rw [list_getD_append_left hlt]
        exact h w' hw'
    rw [hacc', hall']
    simp [List.all_cons, Bool.and_assoc]

private def sumItemHid {numIn : ℕ} : List (SubCircuitItem numIn) → ℕ
  | [] => 0
  | it :: rest => it.c.numHid + sumItemHid rest

private lemma sumItemHid_eq {numIn : ℕ} (items : List (SubCircuitItem numIn)) :
    sumItemHid items = (items.map fun it => it.c.numHid).sum := by
  induction items with
  | nil => rfl
  | cons it rest ih => simp [sumItemHid, ih]

private def splitItemsHid {numIn : ℕ} :
    (items : List (SubCircuitItem numIn)) →
    (Fin (sumItemHid items) → Bool) →
    (i : Fin items.length) → Fin (items[i].c).numHid → Bool
  | [], _, i => Fin.elim0 i
  | _it :: _rest, z, ⟨0, _⟩ => fun k =>
    z ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩
  | it :: rest, z, ⟨i + 1, hi⟩ =>
    splitItemsHid rest
      (fun k => z ⟨it.c.numHid + k.val, Nat.add_lt_add_left k.isLt it.c.numHid⟩)
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private def joinItemsHid {numIn : ℕ} :
    (items : List (SubCircuitItem numIn)) →
    ((i : Fin items.length) → Fin (items[i].c).numHid → Bool) →
    Fin (sumItemHid items) → Bool
  | [], _ => fun k => Fin.elim0 k
  | _it :: rest, zs =>
    joinFinAssign
      (zs ⟨0, Nat.succ_pos _⟩)
      (joinItemsHid rest (fun i => zs i.succ))

private def splitJoinItemsHid_equiv {numIn : ℕ} (items : List (SubCircuitItem numIn)) :
    (Fin (sumItemHid items) → Bool) ≃
      ((i : Fin items.length) → Fin (items[i].c).numHid → Bool) where
  toFun := splitItemsHid items
  invFun := joinItemsHid items
  left_inv z := by
    induction items with
    | nil => funext k; exact Fin.elim0 k
    | cons it rest ih =>
      funext k
      dsimp only [joinItemsHid, joinFinAssign, splitItemsHid]
      split_ifs with hk
      · rfl
      · have hk_lt : k.val < it.c.numHid + sumItemHid rest := k.isLt
        let zRest : Fin (sumItemHid rest) → Bool := fun m =>
          z ⟨it.c.numHid + m.val, by have hm := m.isLt; dsimp only [sumItemHid]; omega⟩
        have hsplit : (fun i : Fin rest.length =>
            splitItemsHid (it :: rest) z i.succ) = splitItemsHid rest zRest := by
          funext i m; rfl
        rw [hsplit]
        have ih_k := congrFun (ih zRest) ⟨k.val - it.c.numHid, by omega⟩
        dsimp only [zRest] at ih_k
        rw [ih_k]
        congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv zs := by
    induction items with
    | nil => funext i; exact Fin.elim0 i
    | cons it rest ih =>
      funext i
      rcases i with ⟨_ | i', hi⟩
      · funext k
        have hk : k.val < it.c.numHid := k.isLt
        simp only [splitItemsHid, joinItemsHid, joinFinAssign, dif_pos hk]
        rfl
      · dsimp only [splitItemsHid, joinItemsHid]
        have harg : (fun k : Fin (sumItemHid rest) =>
            joinFinAssign (zs ⟨0, Nat.succ_pos _⟩) (joinItemsHid rest fun j => zs j.succ)
              ⟨it.c.numHid + k.val, Nat.add_lt_add_left k.isLt it.c.numHid⟩) =
            joinItemsHid rest (fun j => zs j.succ) := by
          funext k
          dsimp only [joinFinAssign]
          split_ifs with hlt_if
          · exfalso
            change it.c.numHid + k.val < it.c.numHid at hlt_if
            omega
          · congr 1
            exact Fin.ext (by change it.c.numHid + k.val - it.c.numHid = k.val; omega)
        have hcongr := congrArg
          (fun fn => splitItemsHid rest fn ⟨i', Nat.lt_of_succ_lt_succ hi⟩) harg
        exact hcongr.trans
          (congrFun (ih (fun j => zs j.succ)) ⟨i', Nat.lt_of_succ_lt_succ hi⟩)

private lemma sumItemHid_take_add_lt {numIn : ℕ} (ls : List (SubCircuitItem numIn))
    (i : Fin ls.length) (k : Fin (ls[i].c).numHid) :
    sumItemHid (ls.take i.val) + k.val < sumItemHid ls := by
  induction ls with
  | nil => exact Fin.elim0 i
  | cons a bs ihb =>
    rcases i with ⟨_ | m, hm⟩
    · have hk : k.val < a.c.numHid := k.isLt
      dsimp only [List.take_zero, sumItemHid]
      omega
    · have hm' : m < bs.length := Nat.lt_of_succ_lt_succ hm
      have hk : k.val < (bs[m]'hm').c.numHid := k.isLt
      have ih_m := ihb ⟨m, hm'⟩ ⟨k.val, hk⟩
      dsimp only [List.take_succ_cons, sumItemHid, Fin.val_mk] at ih_m ⊢
      omega

private lemma composeAux_eval {numIn nAll : ℕ}
    (items : List (SubCircuitItem numIn))
    (hidOff : ℕ) (gsPre : List TermGate) (init : List Bool)
    (hinit : init.length = nAll) (hPre_len : numIn ≤ hidOff)
    (hHid_bd : hidOff + sumItemHid items ≤ nAll)
    (x : Fin numIn → Bool) (zs : (i : Fin items.length) → Fin (items[i].c).numHid → Bool)
    (hx : ∀ j : Fin numIn, (evalTermGates gsPre init).getD j.val false = x j)
    (hz : ∀ (i : Fin items.length) (k : Fin (items[i].c).numHid),
      ∀ off_i, off_i = hidOff + sumItemHid (items.take i.val) →
      (evalTermGates gsPre init).getD (off_i + k.val) false = zs i k) :
    let gateOff := nAll + gsPre.length
    let res := composeAux hidOff gateOff items
    let finalW := evalTermGates (gsPre ++ res.1) init
    finalW.length = gateOff + res.1.length ∧
    ∀ i : Fin items.length,
      finalW.getD (res.2[i.val]'(by rw [composeAux_outs_len]; exact i.isLt)) false =
        (items[i].c).eval (x ∘ items[i].inMap) (zs i) := by
  induction items generalizing hidOff gsPre with
  | nil =>
    refine ⟨by simpa [composeAux] using by rw [evalTermGates_length, hinit], fun i => Fin.elim0 i⟩
  | cons it rest ih =>
    intro gateOff res finalW
    set rgs := it.c.gates.map
      (remapGate it.c (fun j => (it.inMap j).val) hidOff (nAll + gsPre.length))
    have hrgs_len : rgs.length = it.c.gates.length := List.length_map _
    have hrm := evalTermGates_remap it.c it.wf (fun j => (it.inMap j).val)
      (fun j => lt_of_lt_of_le (it.inMap j).isLt (by omega))
      hidOff (by dsimp only [sumItemHid] at hHid_bd; omega) gsPre init hinit
      (x ∘ it.inMap) (zs ⟨0, Nat.succ_pos _⟩)
      (fun j => by simpa using hx (it.inMap j))
      (fun k => hz ⟨0, Nat.succ_pos _⟩ k hidOff (by simp [sumItemHid]))
      it.c.gates.length le_rfl
    have htake : rgs.take it.c.gates.length = rgs := List.take_of_length_le (by rw [hrgs_len])
    rw [htake] at hrm
    have ih' := ih (hidOff + it.c.numHid) (gsPre ++ rgs)
      (by omega) (by dsimp only [sumItemHid] at hHid_bd; omega)
      (fun i => zs i.succ)
      (fun j => by
        rw [evalTermGates_append, evalTermGates_getD_lt _ _ _
          (by rw [evalTermGates_length, hinit]; exact lt_of_lt_of_le j.isLt (by omega))]
        exact hx j)
      (fun i k off_i hoff => by
        have hlt_pre : off_i + k.val < (evalTermGates gsPre init).length := by
          rw [evalTermGates_length, hinit]
          have hsub_sum := sumItemHid_take_add_lt rest i k
          dsimp only [sumItemHid] at hHid_bd
          omega
        rw [evalTermGates_append, evalTermGates_getD_lt _ _ _ hlt_pre]
        exact hz i.succ k off_i (by
          rw [hoff]; dsimp only [Fin.succ]; simp only [List.take_succ_cons, sumItemHid]; omega))
    have hgate_eq : nAll + (gsPre ++ rgs).length =
        (nAll + gsPre.length) + it.c.gates.length := by
      rw [List.length_append, hrgs_len]; omega
    have hfinal_eq : finalW =
        evalTermGates ((gsPre ++ rgs) ++
          (composeAux (hidOff + it.c.numHid) (nAll + (gsPre ++ rgs).length) rest).1) init := by
      dsimp only [finalW, res, composeAux]
      rw [hgate_eq, List.append_assoc]
    refine ⟨?_, fun i => ?_⟩
    · rw [hfinal_eq, ih'.1]
      simp only [res, composeAux, gateOff, List.length_append, List.length_map, hrgs_len,
        Nat.add_assoc]
    · rcases i with ⟨_ | i', hi⟩
      · have hhead_w : res.2[0]'(by rw [composeAux_outs_len]; exact hi) =
            gateOff + it.c.gates.length - 1 := rfl
        change finalW.getD (res.2[0]'(by rw [composeAux_outs_len]; exact hi)) false =
          it.c.eval (x ∘ it.inMap) (zs ⟨0, hi⟩)
        rw [hhead_w]
        have hpos := it.wf.1
        have hlt_rgs : gateOff + it.c.gates.length - 1 <
            (evalTermGates (gsPre ++ rgs) init).length := by
          rw [hrm.1]; omega
        rw [hfinal_eq, evalTermGates_append, evalTermGates_getD_lt _ _ _ hlt_rgs]
        have hj := hrm.2 (it.c.gates.length - 1) (by omega)
        rw [show gateOff + (it.c.gates.length - 1) = gateOff + it.c.gates.length - 1 by omega] at hj
        rw [hj, List.take_of_length_le le_rfl]
        dsimp only [TermCircuit.eval]
        rw [list_getLastD_eq_getD_sub _ _ (by
          intro h; have := evalTermGates_length it.c.gates
            (List.ofFn (x ∘ it.inMap) ++ List.ofFn (zs ⟨0, Nat.succ_pos _⟩))
          rw [h] at this; simp at this; omega)]
        rw [evalTermGates_length, List.length_append, List.length_ofFn, List.length_ofFn]
        congr 1; omega
      · have hres_get : res.2[i' + 1]'(by rw [composeAux_outs_len]; exact hi) =
            (composeAux (hidOff + it.c.numHid) (nAll + (gsPre ++ rgs).length) rest).2[i']'(by
              rw [composeAux_outs_len]; exact Nat.lt_of_succ_lt_succ hi) := by
          dsimp only [res, composeAux]; rw [hgate_eq]; rfl
        rw [hfinal_eq, hres_get]
        exact ih'.2 ⟨i', Nat.lt_of_succ_lt_succ hi⟩

private lemma termCircuit_parity_cast (c : TermCircuit) {n : ℕ} (h : c.numIn = n)
    (x : Fin n → Bool) :
    c.parity (x ∘ Fin.cast h) =
      ∑ z : Fin c.numHid → Bool,
        if (evalTermGates c.gates (List.ofFn x ++ List.ofFn z)).getLastD false = true
        then 1 else 0 := by
  have hof : List.ofFn (x ∘ Fin.cast h) = List.ofFn x := by
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]
  dsimp only [TermCircuit.parity]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hev_z : c.eval (x ∘ Fin.cast h) z =
      (evalTermGates c.gates (List.ofFn x ++ List.ofFn z)).getLastD false := by
    dsimp only [TermCircuit.eval]; rw [hof]
  rw [hev_z]

lemma composeTermList_parity {numIn : ℕ} (items : List (SubCircuitItem numIn))
    (x : Fin numIn → Bool) :
    (composeTermList numIn items).parity (x ∘ Fin.cast (composeTermList_numIn items)) =
      ∏ i : Fin items.length, (items[i].c).parity (x ∘ items[i].inMap) := by
  cases items with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.prod_empty]
    let cNil : TermCircuit :=
      { numIn := numIn, numHid := 1, gates := [⟨numIn, numIn, fun b _ => b⟩] }
    have hnil : (composeTermList numIn []).parity
        (x ∘ Fin.cast (composeTermList_numIn ([] : List (SubCircuitItem numIn)))) =
        ∑ z : Fin 1 → Bool,
          if (evalTermGates cNil.gates (List.ofFn x ++ List.ofFn z)).getLastD false = true
          then (1 : ZMod 2) else 0 := by
      exact termCircuit_parity_cast cNil rfl x
    rw [hnil]
    simpa [cNil, TermCircuit.parity, TermCircuit.eval] using unitOddCircuit_parity numIn x
  | cons it rest =>
    set items' := it :: rest
    have hsum_eq : it.c.numHid + (rest.map fun r => r.c.numHid).sum = sumItemHid items' := by
      simp [items', sumItemHid, sumItemHid_eq]
    set hidTotal := it.c.numHid + (rest.map fun r => r.c.numHid).sum
    set nAll := numIn + hidTotal
    set res := composeAux numIn nAll items'
    set gsAnd := andOutAux (nAll + res.1.length) res.2.head! res.2.tail
    let cRes : TermCircuit := { numIn := numIn, numHid := hidTotal, gates := res.1 ++ gsAnd }
    have hcons : (composeTermList numIn items').parity
        (x ∘ Fin.cast (composeTermList_numIn items')) =
        ∑ z : Fin hidTotal → Bool,
          if (evalTermGates cRes.gates (List.ofFn x ++ List.ofFn z)).getLastD false = true
          then (1 : ZMod 2) else 0 := by
      exact termCircuit_parity_cast cRes rfl x
    rw [hcons]
    let eHid : (Fin hidTotal → Bool) ≃
        ((i : Fin items'.length) → Fin (items'[i].c).numHid → Bool) :=
      (Equiv.arrowCongr (Fin.castOrderIso hsum_eq).toEquiv (Equiv.refl Bool)).trans
        (splitJoinItemsHid_equiv items')
    rw [Fintype.sum_equiv eHid _ (fun zs =>
      ∏ i : Fin items'.length,
        if (items'[i].c).eval (x ∘ items'[i].inMap) (zs i) then (1 : ZMod 2) else 0)]
    · exact (Fintype.prod_sum fun (i : Fin items'.length)
          (z_i : Fin (items'[i].c).numHid → Bool) =>
        if (items'[i].c).eval (x ∘ items'[i].inMap) z_i then (1 : ZMod 2) else 0).symm
    · intro z
      set zs := eHid z
      set init := List.ofFn x ++ List.ofFn z
      have hinit : init.length = nAll := by simp [init, nAll, hidTotal]
      have hsum_le : numIn + sumItemHid items' ≤ nAll := by omega
      have hx_in : ∀ j : Fin numIn, (evalTermGates [] init).getD j.val false = x j := by
        intro j
        simp only [evalTermGates, List.foldl_nil, init,
          list_getD_append_left (by rw [List.length_ofFn]; exact j.isLt :
            j.val < (List.ofFn x).length)]
        simp [List.getD_eq_getElem?_getD, j.isLt]
      have hz_in : ∀ (i : Fin items'.length) (k : Fin (items'[i].c).numHid),
          ∀ off_i, off_i = numIn + sumItemHid (items'.take i.val) →
          (evalTermGates [] init).getD (off_i + k.val) false = zs i k := by
        intro i k off_i hoff
        simp only [evalTermGates, List.foldl_nil, init]
        have hge : (List.ofFn x).length ≤ off_i + k.val := by rw [List.length_ofFn]; omega
        rw [list_getD_append_right hge, List.length_ofFn]
        have hlt_z : off_i + k.val - numIn < hidTotal := by
          have : sumItemHid (items'.take i.val) + k.val < sumItemHid items' :=
            sumItemHid_take_add_lt items' i k
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt_z, Option.getD_some]
        have hcast : ∀ (ls : List (SubCircuitItem numIn))
            (zz : Fin (sumItemHid ls) → Bool) (idx : Fin ls.length)
            (kk : Fin (ls[idx].c).numHid),
            zz ⟨sumItemHid (ls.take idx.val) + kk.val,
              sumItemHid_take_add_lt ls idx kk⟩ = splitItemsHid ls zz idx kk := by
          intro ls zz idx kk
          induction ls with
          | nil => exact Fin.elim0 idx
          | cons a bs ihb =>
            rcases idx with ⟨_ | m, hm⟩
            · dsimp only [splitItemsHid]
              congr 1; exact Fin.ext (by dsimp only [List.take_zero, sumItemHid]; omega)
            · simp only [splitItemsHid, List.take_succ_cons, sumItemHid]
              have hm' : m < bs.length := Nat.lt_of_succ_lt_succ hm
              have hkk : kk.val < (bs[m]'hm').c.numHid := kk.isLt
              have this := ihb (fun p => zz ⟨a.c.numHid + p.val, Nat.add_lt_add_left p.isLt _⟩)
                ⟨m, hm'⟩ ⟨kk.val, hkk⟩
              change zz ⟨a.c.numHid + sumItemHid (List.take m bs) + kk.val, _⟩ =
                splitItemsHid bs (fun p => zz ⟨a.c.numHid + p.val, Nat.add_lt_add_left p.isLt _⟩)
                  ⟨m, hm'⟩ ⟨kk.val, hkk⟩
              rw [← this]
              congr 1; exact Fin.ext (by dsimp only; omega)
        have hzz : eHid z i k = splitItemsHid items' (z ∘ Fin.cast hsum_eq.symm) i k := rfl
        dsimp only [zs]
        rw [hzz, ← hcast items' _ i k]
        simp only [Function.comp_apply, Fin.cast_mk]
        congr 1; exact Fin.ext (by dsimp only; rw [hoff]; omega)
      have hcomp := composeAux_eval items' numIn [] init hinit le_rfl hsum_le x zs hx_in hz_in
      have haux := composeAux_wf (nAll := nAll) items' numIn nAll le_rfl
        (by rw [← sumItemHid_eq]; exact hsum_le) le_rfl
      have hpos_res : 0 < res.1.length := by
        rw [composeAux_gates_len]; simp only [items', List.map_cons, List.sum_cons]
        have := it.wf.1; omega
      have hhead : res.2.head! < nAll + res.1.length :=
        haux.2 res.2.head! (by
          dsimp only [res, items', composeAux]
          exact List.mem_cons_self)
      have htail : ∀ w ∈ res.2.tail, w < nAll + res.1.length := fun w hw =>
        haux.2 w (List.mem_of_mem_tail hw)
      have hlen_res : (evalTermGates res.1 init).length = nAll + res.1.length := by
        simpa using hcomp.1
      have hacc_ok : res.2.head! = (nAll + res.1.length) - 1 ∨ res.2.tail ≠ [] := by
        cases rest with
        | nil =>
          left
          rw [composeAux_gates_len]
          dsimp only [res, items', composeAux]
          simp only [List.head!_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero]
        | cons r rs =>
          right
          dsimp only [res, items', composeAux]
          simp
      have hand := evalTermGates_andOutAux (nAll + res.1.length) res.2.head! res.2.tail
        (evalTermGates res.1 init) hlen_res (by omega) hacc_ok htail
      have heval_eq : (evalTermGates (res.1 ++ gsAnd) init).getLastD false =
          decide (∀ i : Fin items'.length,
            (items'[i].c).eval (x ∘ items'[i].inMap) (zs i) = true) := by
        rw [evalTermGates_append]
        rw [hand]
        let i0 : Fin items'.length := ⟨0, Nat.succ_pos rest.length⟩
        have hhead_ev : (evalTermGates res.1 init).getD res.2.head! false =
            (items'[i0].c).eval (x ∘ items'[i0].inMap) (zs i0) := by
          have h0 := hcomp.2 i0
          dsimp only [evalTermGates, List.nil_append] at h0
          rw [← h0]; rfl
        have htail_ev : (res.2.tail.all fun w => (evalTermGates res.1 init).getD w false) =
            decide (∀ i : Fin items'.length, 0 < i.val →
              (items'[i].c).eval (x ∘ items'[i].inMap) (zs i) = true) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
          constructor
          · intro hall i hi_pos
            rcases i with ⟨_ | i', hi⟩
            · exact absurd hi_pos (Nat.not_lt_zero _)
            · have hi'_lt : i' < res.2.tail.length := by
                rw [List.length_tail, composeAux_outs_len]; exact Nat.lt_of_succ_lt_succ hi
              have hw_mem : res.2.tail[i']'hi'_lt ∈ res.2.tail := List.getElem_mem _
              have hval := hall _ hw_mem
              have hget_eq : res.2.tail[i']'hi'_lt =
                  res.2[i' + 1]'(by rw [composeAux_outs_len]; exact hi) := by
                simp
              rw [hget_eq] at hval
              have h1 := hcomp.2 ⟨i' + 1, hi⟩
              simp only [List.nil_append, List.length_nil, Nat.add_zero] at h1
              dsimp only [res] at hval
              rw [h1] at hval
              exact hval
          · intro hall w hw_mem
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw_mem
            have hj_succ : j + 1 < items'.length := by
              rw [List.length_tail, composeAux_outs_len] at hj; omega
            have h1 := hcomp.2 ⟨j + 1, hj_succ⟩
            simp only [List.nil_append, List.length_nil, Nat.add_zero] at h1
            have hget_eq : res.2.tail[j]'hj =
                res.2[j + 1]'(by rw [composeAux_outs_len]; exact hj_succ) := by
              simp
            rw [hget_eq]
            dsimp only [res]
            rw [h1]
            exact hall ⟨j + 1, hj_succ⟩ (Nat.succ_pos _)
        rw [hhead_ev, htail_ev]
        by_cases hall : ∀ i : Fin items'.length,
            (items'[i].c).eval (x ∘ items'[i].inMap) (zs i) = true
        · rw [hall i0, decide_eq_true (fun i _ => hall i), decide_eq_true hall]
          rfl
        · rw [decide_eq_false hall]
          by_cases h0 : (items'[i0].c).eval (x ∘ items'[i0].inMap) (zs i0) = true
          · have hnt : ¬ ∀ i : Fin items'.length, 0 < i.val →
                (items'[i].c).eval (x ∘ items'[i].inMap) (zs i) = true := by
              intro hrest; apply hall; intro i
              rcases i with ⟨_ | i', hi⟩
              · exact h0
              · exact hrest ⟨i' + 1, hi⟩ (Nat.succ_pos _)
            rw [h0, decide_eq_false hnt]
            rfl
          · rw [Bool.eq_false_iff.mpr h0]
            rfl
      rw [heval_eq]
      by_cases hall : ∀ i : Fin items'.length,
          (items'[i].c).eval (x ∘ items'[i].inMap) (zs i) = true
      · rw [decide_eq_true hall, if_pos rfl, Finset.prod_eq_one fun i _ => if_pos (hall i)]
      · simp only [decide_eq_false hall, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀)]
        rw [if_neg hi₀]

noncomputable def incBaseEnds (G : BaseGraphNetwork) (v : G.V) : List (G.E × Bool) :=
  ((List.finRange (Fintype.card G.E)).map (Fintype.equivFin G.E).symm).flatMap fun e =>
    (if G.src e = v then [(e, false)] else []) ++ (if G.dst e = v then [(e, true)] else [])

lemma mem_incBaseEnds (G : BaseGraphNetwork) (v : G.V) (ep : G.E × Bool) :
    ep ∈ incBaseEnds G v ↔ (ep.2 = false ∧ G.src ep.1 = v) ∨ (ep.2 = true ∧ G.dst ep.1 = v) := by
  dsimp only [incBaseEnds]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, _, he⟩
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at he
    rcases he with ⟨hs, rfl⟩ | ⟨hd, rfl⟩
    · exact Or.inl ⟨rfl, hs⟩
    · exact Or.inr ⟨rfl, hd⟩
  · intro h
    refine ⟨ep.1, List.mem_map.mpr ⟨Fintype.equivFin G.E ep.1, List.mem_finRange _,
      Equiv.symm_apply_apply _ _⟩, ?_⟩
    rcases h with ⟨h2, hs⟩ | ⟨h2, hd⟩
    · have : ep = (ep.1, false) := Prod.ext rfl h2
      rw [this]; simp [hs]
    · have : ep = (ep.1, true) := Prod.ext rfl h2
      rw [this]; simp [hd]

lemma incBaseEnds_nodup (G : BaseGraphNetwork) (v : G.V) :
    (incBaseEnds G v).Nodup := by
  dsimp only [incBaseEnds]
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro e _
    split_ifs <;> simp
  · exact ((List.nodup_finRange _).map (Fintype.equivFin G.E).symm.injective).imp
      fun {e₁ e₂} hne ep h1 h2 => by
        simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at h1 h2
        rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;>
          exact hne (congrArg Prod.fst h)

lemma incBaseEnds_len_le (G : BaseGraphNetwork) (v : G.V) :
    (incBaseEnds G v).length ≤ G.d := by
  have hnd := incBaseEnds_nodup G v
  have hcard : (incBaseEnds G v).toFinset.card ≤
      (Finset.univ.filter fun e : G.E => G.src e = v ∨ G.dst e = v).card := by
    have hinj : ∀ ep₁ ∈ (incBaseEnds G v).toFinset, ∀ ep₂ ∈ (incBaseEnds G v).toFinset,
        ep₁.1 = ep₂.1 → ep₁ = ep₂ := by
      intro ep₁ h1 ep₂ h2 hfst
      have hm1 := (mem_incBaseEnds G v ep₁).mp (List.mem_toFinset.mp h1)
      have hm2 := (mem_incBaseEnds G v ep₂).mp (List.mem_toFinset.mp h2)
      rcases hm1 with ⟨hf1, hs1⟩ | ⟨ht1, hd1⟩ <;> rcases hm2 with ⟨hf2, hs2⟩ | ⟨ht2, hd2⟩
      · exact Prod.ext hfst (hf1.trans hf2.symm)
      · rw [hfst] at hs1; exact absurd (hs1.trans hd2.symm) (G.loopless ep₂.1)
      · rw [hfst] at hd1; exact absurd (hs2.trans hd1.symm) (G.loopless ep₂.1)
      · exact Prod.ext hfst (ht1.trans ht2.symm)
    refine Finset.card_le_card_of_injOn Prod.fst (fun ep hep => ?_) hinj
    have hm := (mem_incBaseEnds G v ep).mp (List.mem_toFinset.mp hep)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hm with ⟨_, hs⟩ | ⟨_, hd⟩
    · exact Or.inl hs
    · exact Or.inr hd
  rw [List.toFinset_card_of_nodup hnd] at hcard
  exact le_trans hcard (G.deg_le v)

noncomputable def clusterVerts {V₀ V : Type} [Fintype V₀] [DecidableEq V]
    (π : V₀ → V) (w : V) : List V₀ :=
  ((List.finRange (Fintype.card V₀)).map (Fintype.equivFin V₀).symm).filter fun v => π v = w

lemma mem_clusterVerts {V₀ V : Type} [Fintype V₀] [DecidableEq V]
    (π : V₀ → V) (w : V) (v : V₀) : v ∈ clusterVerts π w ↔ π v = w := by
  dsimp only [clusterVerts]
  rw [List.mem_filter]
  simp only [List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hw => ⟨⟨Fintype.equivFin V₀ v, Equiv.symm_apply_apply _ _⟩, hw⟩⟩

lemma clusterVerts_nodup {V₀ V : Type} [Fintype V₀] [DecidableEq V]
    (π : V₀ → V) (w : V) : (clusterVerts π w).Nodup :=
  ((List.nodup_finRange _).map (Fintype.equivFin V₀).symm.injective).filter _

noncomputable def packClusterArgs {V₀ V : Type} [Fintype V₀] [DecidableEq V]
    (argBits : V₀ → ℕ) (π : V₀ → V) (w : V)
    (a_w : (v : {v : V₀ // π v = w}) → Fin (argBits v.val) → ZMod 2) :
    Fin (segTotal argBits (clusterVerts π w)) → Bool := fun idx =>
  (segSlice argBits (clusterVerts π w)
    fun v k => decide ((if hv : π v = w then a_w ⟨v, hv⟩ k else 0) = 1)).getD idx.val false

def packBaseSup {E : Type} (w : E → ℕ) (ls : List (E × Bool))
    (sup : (e : E) → (Fin (w e) → ZMod 2) × (Fin (w e) → ZMod 2)) :
    Fin (segTotal (fun ep : E × Bool => w ep.1) ls) → Bool := fun idx =>
  (segSlice (fun ep : E × Bool => w ep.1) ls
    fun ep k => decide ((if ep.2 then (sup ep.1).2 k else (sup ep.1).1 k) = 1)).getD idx.val false

noncomputable def packClusterInput {V₀ : Type} [Fintype V₀] (argBits : V₀ → ℕ)
    (base : BaseGraphNetwork) (π : V₀ → base.V) (w : base.V)
    (a_w : (v : {v : V₀ // π v = w}) → Fin (argBits v.val) → ZMod 2)
    (sup : SupOnBase base) :
    Fin (segTotal argBits (clusterVerts π w) +
      segTotal (fun ep : base.E × Bool => base.w ep.1) (incBaseEnds base w)) → Bool :=
  joinFinAssign (packClusterArgs argBits π w a_w) (packBaseSup base.w (incBaseEnds base w) sup)

end LayeredBaseGraphSection

end Superlinear.CompressionBridge
