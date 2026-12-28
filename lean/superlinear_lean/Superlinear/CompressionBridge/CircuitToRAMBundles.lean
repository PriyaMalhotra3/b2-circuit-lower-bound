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
public import Superlinear.ComputationBridge.UniversalNPAndDiag
public import Superlinear.CompressionBridge.DiagRAMDecoupling
public import Superlinear.CompressionBridge.RAMCompilerCore

/-!
# Paired-Trace Circuit Bundles and `DiagScheduleBounds`
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear.ComputationBridge

/-! ### Part 2: `B2Circuit` to Loopless Degree-`3` `ZMod 2` Tensor Network (`proof.md §Diag 3`) -/

/-- Consumer slot of a wire in `C : ModelTransfer.B2Circuit n`: either left/right input of
gate `g`, or the final circuit output pin. -/
inductive WireConsumer (n numGates : ℕ) : Type
  | gateIn1 (g : Fin numGates)
  | gateIn2 (g : Fin numGates)
  | circOut
  deriving DecidableEq

instance (n numGates : ℕ) : Fintype (WireConsumer n numGates) :=
  let e : WireConsumer n numGates ≃ Fin numGates ⊕ Fin numGates ⊕ Unit :=
    { toFun := fun
        | .gateIn1 g => Sum.inl g
        | .gateIn2 g => Sum.inr (Sum.inl g)
        | .circOut => Sum.inr (Sum.inr ())
      invFun := fun
        | Sum.inl g => .gateIn1 g
        | Sum.inr (Sum.inl g) => .gateIn2 g
        | Sum.inr (Sum.inr ()) => .circOut
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun s => by rcases s with g | (g | ⟨⟩) <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Target wire read by a `WireConsumer` of `C`. -/
def consumerWire {n : ℕ} (C : ModelTransfer.B2Circuit n) :
    WireConsumer n C.numGates → Fin (n + C.numGates)
  | .gateIn1 g => ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩
  | .gateIn2 g => ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩
  | .circOut => C.out

private lemma gate_tt_eq_of_eq {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (w : Fin (n + C.numGates) → Bool) {g₁ g₂ : Fin C.numGates} (h : g₁ = g₂) :
    (C.gates g₁).tt
        (w ⟨(C.gates g₁).in1.val, by have := (C.gates g₁).in1.isLt; omega⟩)
        (w ⟨(C.gates g₁).in2.val, by have := (C.gates g₁).in2.isLt; omega⟩) =
      (C.gates g₂).tt
        (w ⟨(C.gates g₂).in1.val, by have := (C.gates g₂).in1.isLt; omega⟩)
        (w ⟨(C.gates g₂).in2.val, by have := (C.gates g₂).in2.isLt; omega⟩) := by
  subst h; rfl

/-- Unsplit wire-level `ZMod 2` tensor equivalence: summing `pinIn * gateFac * outFac` over
all `n + C.numGates` wire bits equals `if C.eval x then 1 else 0`. -/
theorem b2Circuit_wire_sum_eq {n : ℕ} (C : ModelTransfer.B2Circuit n) (x : Fin n → Bool) :
    (∑ w : Fin (n + C.numGates) → Bool,
      (∏ k : Fin n, if w ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
      (∏ g : Fin C.numGates,
        if w ⟨n + g.val, by omega⟩ =
            (C.gates g).tt (w ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩)
              (w ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩)
          then (1 : ZMod 2) else 0) *
      (if w C.out = true then (1 : ZMod 2) else 0)) =
    if C.eval x then (1 : ZMod 2) else 0 := by
  have huniq : ∀ w : Fin (n + C.numGates) → Bool,
      ((∏ k : Fin n, if w ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
       (∏ g : Fin C.numGates,
         if w ⟨n + g.val, by omega⟩ =
             (C.gates g).tt (w ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩)
               (w ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩)
           then (1 : ZMod 2) else 0)) =
      if w = C.evalWire x then (1 : ZMod 2) else 0 := by
    intro w
    by_cases hw : w = C.evalWire x
    · subst hw
      have h1 : ∀ k : Fin n, C.evalWire x ⟨k.val, by omega⟩ = x k := by
        intro k
        conv_lhs => rw [ModelTransfer.B2Circuit.evalWire]
        simp [k.isLt]
      have h2 : ∀ g : Fin C.numGates,
          C.evalWire x ⟨n + g.val, by omega⟩ =
            (C.gates g).tt
              (C.evalWire x ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩)
              (C.evalWire x ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩) := by
        intro g
        conv_lhs => rw [ModelTransfer.B2Circuit.evalWire]
        have hnot : ¬ (n + g.val < n) := by omega
        simp only [hnot, ↓reduceDIte]
        have hg : (⟨n + g.val - n, by omega⟩ : Fin C.numGates) = g := Fin.ext (by simp)
        rw [gate_tt_eq_of_eq C (C.evalWire x) hg]
      simp [h1, h2]
    · suffices hzero :
          (∏ k : Fin n, if w ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
          (∏ g : Fin C.numGates,
            if w ⟨n + g.val, by omega⟩ =
                (C.gates g).tt (w ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩)
                  (w ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩)
              then (1 : ZMod 2) else 0) = 0 by
        simp [hw, hzero]
      have hex_diff : ∃ j : ℕ, j < n + C.numGates ∧
          ∃ hj : j < n + C.numGates, w ⟨j, hj⟩ ≠ C.evalWire x ⟨j, hj⟩ := by
        by_contra hnone
        apply hw
        funext ⟨j, hj⟩
        by_contra hne
        exact hnone ⟨j, hj, hj, hne⟩
      have hmin := Nat.find_spec hex_diff
      let j₀ := Nat.find hex_diff
      have hj₀_lt : j₀ < n + C.numGates := hmin.1
      have hj₀_ne : w ⟨j₀, hj₀_lt⟩ ≠ C.evalWire x ⟨j₀, hj₀_lt⟩ := hmin.2.choose_spec
      have hj₀_prev : ∀ j < j₀, ∀ hj : j < n + C.numGates,
          w ⟨j, hj⟩ = C.evalWire x ⟨j, hj⟩ := by
        intro j hjlt hj
        by_contra hne
        exact Nat.find_min hex_diff hjlt ⟨hj, hj, hne⟩
      by_cases hjn : j₀ < n
      · let k : Fin n := ⟨j₀, hjn⟩
        have hk0 : (if w ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) = 0 := by
          have hev : C.evalWire x ⟨j₀, hj₀_lt⟩ = x k := by
            conv_lhs => rw [ModelTransfer.B2Circuit.evalWire]
            simp [hjn, k]
          have hne : w ⟨k.val, by omega⟩ ≠ x k := by
            rw [← hev]; exact hj₀_ne
          simp [hne]
        have hprod0 : (∏ k' : Fin n, if w ⟨k'.val, by omega⟩ = x k' then (1 : ZMod 2) else 0) =
            0 := Finset.prod_eq_zero (Finset.mem_univ k) hk0
        simp [hprod0]
      · let g : Fin C.numGates := ⟨j₀ - n, by omega⟩
        have hjn' : n ≤ j₀ := Nat.le_of_not_lt hjn
        have h1_lt : (C.gates g).in1.val < j₀ := by
          have := (C.gates g).in1.isLt
          dsimp only [g] at this ⊢
          omega
        have h2_lt : (C.gates g).in2.val < j₀ := by
          have := (C.gates g).in2.isLt
          dsimp only [g] at this ⊢
          omega
        have h1eq : w ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩ =
            C.evalWire x ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩ :=
          hj₀_prev _ h1_lt _
        have h2eq : w ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩ =
            C.evalWire x ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩ :=
          hj₀_prev _ h2_lt _
        have hevg : C.evalWire x ⟨n + g.val, by omega⟩ =
            (C.gates g).tt
              (C.evalWire x ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩)
              (C.evalWire x ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩) := by
          conv_lhs => rw [ModelTransfer.B2Circuit.evalWire]
          have hnot : ¬ (n + g.val < n) := by omega
          simp only [hnot, ↓reduceDIte]
          have hg' : (⟨n + g.val - n, by omega⟩ : Fin C.numGates) = g := Fin.ext (by simp)
          rw [gate_tt_eq_of_eq C (C.evalWire x) hg']
        have hng_eq : (⟨n + g.val, by omega⟩ : Fin (n + C.numGates)) = ⟨j₀, hj₀_lt⟩ :=
          Fin.ext (by dsimp only [g]; omega)
        have hg0 : (if w ⟨n + g.val, by omega⟩ =
            (C.gates g).tt (w ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩)
              (w ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩)
            then (1 : ZMod 2) else 0) = 0 := by
          rw [h1eq, h2eq, ← hevg, hng_eq]
          simp [hj₀_ne]
        have hprod0 : (∏ g' : Fin C.numGates,
            if w ⟨n + g'.val, by omega⟩ =
                (C.gates g').tt
                  (w ⟨(C.gates g').in1.val, by have := (C.gates g').in1.isLt; omega⟩)
                  (w ⟨(C.gates g').in2.val, by have := (C.gates g').in2.isLt; omega⟩)
              then (1 : ZMod 2) else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ g) hg0
        simp [hprod0]
  calc ∑ w : Fin (n + C.numGates) → Bool,
        (∏ k : Fin n, if w ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
        (∏ g : Fin C.numGates,
          if w ⟨n + g.val, by omega⟩ =
              (C.gates g).tt (w ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩)
                (w ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩)
            then (1 : ZMod 2) else 0) *
        (if w C.out = true then (1 : ZMod 2) else 0)
      = ∑ w : Fin (n + C.numGates) → Bool,
          (if w = C.evalWire x then (1 : ZMod 2) else 0) *
          (if w C.out = true then (1 : ZMod 2) else 0) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [huniq w]
    _ = if C.eval x then (1 : ZMod 2) else 0 := by
        rw [Finset.sum_eq_single (C.evalWire x)]
        · have h' : (if C.evalWire x C.out = true then (1 : ZMod 2) else 0) =
              if C.eval x then (1 : ZMod 2) else 0 := by
            cases h : C.evalWire x C.out <;> simp [ModelTransfer.B2Circuit.eval, h]
          simp [h']
        · intro w _ hne
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem

/-- Sites of the loopless degree-`≤ 3` network for `C : ModelTransfer.B2Circuit n`. -/
inductive CircuitSite (n numGates : ℕ) : Type
  | inPin (k : Fin n)
  | gateSite (g : Fin numGates)
  | chainSite (c : WireConsumer n numGates)
  | outSite
  deriving DecidableEq

instance (n numGates : ℕ) : Fintype (CircuitSite n numGates) :=
  let e : CircuitSite n numGates ≃
      Fin n ⊕ Fin numGates ⊕ WireConsumer n numGates ⊕ Unit :=
    { toFun := fun
        | .inPin k => Sum.inl k
        | .gateSite g => Sum.inr (Sum.inl g)
        | .chainSite c => Sum.inr (Sum.inr (Sum.inl c))
        | .outSite => Sum.inr (Sum.inr (Sum.inr ()))
      invFun := fun
        | Sum.inl k => .inPin k
        | Sum.inr (Sum.inl g) => .gateSite g
        | Sum.inr (Sum.inr (Sum.inl c)) => .chainSite c
        | Sum.inr (Sum.inr (Sum.inr ())) => .outSite
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by rcases s with k | (g | (c | ⟨⟩)) <;> rfl }
  Fintype.ofEquiv _ e.symm

lemma card_circuitSite (n numGates : ℕ) :
    Fintype.card (CircuitSite n numGates) = n + 3 * numGates + 2 := by
  let e : CircuitSite n numGates ≃
      Fin n ⊕ Fin numGates ⊕ WireConsumer n numGates ⊕ Unit :=
    { toFun := fun
        | .inPin k => Sum.inl k
        | .gateSite g => Sum.inr (Sum.inl g)
        | .chainSite c => Sum.inr (Sum.inr (Sum.inl c))
        | .outSite => Sum.inr (Sum.inr (Sum.inr ()))
      invFun := fun
        | Sum.inl k => .inPin k
        | Sum.inr (Sum.inl g) => .gateSite g
        | Sum.inr (Sum.inr (Sum.inl c)) => .chainSite c
        | Sum.inr (Sum.inr (Sum.inr ())) => .outSite
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by rcases s with k | (g | (c | ⟨⟩)) <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have hc : Fintype.card (WireConsumer n numGates) = 2 * numGates + 1 := by
    let ew : WireConsumer n numGates ≃ Fin numGates ⊕ Fin numGates ⊕ Unit :=
      { toFun := fun
          | .gateIn1 g => Sum.inl g
          | .gateIn2 g => Sum.inr (Sum.inl g)
          | .circOut => Sum.inr (Sum.inr ())
        invFun := fun
          | Sum.inl g => .gateIn1 g
          | Sum.inr (Sum.inl g) => .gateIn2 g
          | Sum.inr (Sum.inr ()) => .circOut
        left_inv := fun c => by cases c <;> rfl
        right_inv := fun s => by rcases s with g | (g | ⟨⟩) <;> rfl }
    rw [Fintype.card_congr ew]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  omega

/-- Canonical list of all `WireConsumer`s of a circuit. -/
def allWireConsumers (n numGates : ℕ) : List (WireConsumer n numGates) :=
  (List.finRange numGates).map WireConsumer.gateIn1 ++
  (List.finRange numGates).map WireConsumer.gateIn2 ++
  [WireConsumer.circOut]

lemma allWireConsumers_nodup (n numGates : ℕ) :
    (allWireConsumers n numGates).Nodup := by
  unfold allWireConsumers
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, List.nodup_singleton _, ?_⟩
  · exact (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl)
  · exact (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl)
  · intro c₁ hc1 c₂ hc2
    simp only [List.mem_map] at hc1 hc2
    rcases hc1 with ⟨_, _, rfl⟩
    rcases hc2 with ⟨_, _, rfl⟩
    intro h
    cases h
  · intro c₁ hc1 c₂ hc2
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc1 hc2
    subst hc2
    rcases hc1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun h => by cases h

lemma mem_allWireConsumers {n numGates : ℕ} (c : WireConsumer n numGates) :
    c ∈ allWireConsumers n numGates := by
  unfold allWireConsumers
  cases c with
  | gateIn1 g => simp [List.mem_finRange]
  | gateIn2 g => simp [List.mem_finRange]
  | circOut => simp

/-- Ordered list of consumers reading wire `k`. -/
def wireUses {n : ℕ} (C : ModelTransfer.B2Circuit n) (k : Fin (n + C.numGates)) :
    List (WireConsumer n C.numGates) :=
  (allWireConsumers n C.numGates).filter (fun c => decide (consumerWire C c = k))

lemma wireUses_nodup {n : ℕ} (C : ModelTransfer.B2Circuit n) (k : Fin (n + C.numGates)) :
    (wireUses C k).Nodup :=
  (allWireConsumers_nodup n C.numGates).filter _

lemma mem_wireUses_iff {n : ℕ} (C : ModelTransfer.B2Circuit n) (k : Fin (n + C.numGates))
    (c : WireConsumer n C.numGates) :
    c ∈ wireUses C k ↔ consumerWire C c = k := by
  simp [wireUses, mem_allWireConsumers]

/-- Source site producing wire `k : Fin (n + C.numGates)`. -/
def wireSourceSite {n : ℕ} (C : ModelTransfer.B2Circuit n) :
    Fin (n + C.numGates) → CircuitSite n C.numGates
  | ⟨k, hk⟩ =>
    if h : k < n then .inPin ⟨k, h⟩ else .gateSite ⟨k - n, by omega⟩

/-- Consumer target site of `c : WireConsumer n C.numGates`. -/
def consumerTargetSite {n : ℕ} (C : ModelTransfer.B2Circuit n) :
    WireConsumer n C.numGates → CircuitSite n C.numGates
  | .gateIn1 g => .gateSite g
  | .gateIn2 g => .gateSite g
  | .circOut => .outSite

/-- Index of consumer `c` in `wireUses C (consumerWire C c)` (`= 0` means head of chain). -/
def consumerChainIdx {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (c : WireConsumer n C.numGates) : ℕ :=
  (wireUses C (consumerWire C c)).idxOf c

lemma consumerChainIdx_lt {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (c : WireConsumer n C.numGates) :
    consumerChainIdx C c < (wireUses C (consumerWire C c)).length :=
  List.idxOf_lt_length_of_mem ((mem_wireUses_iff C (consumerWire C c) c).mpr rfl)

/-- Three-valent `ZMod 2` factor equivalence: splitting fanout via `chainSite` equality chains
gives the exact same `ZMod 2` circuit indicator `if C.eval x then 1 else 0`, with zero
self-loops and degree `≤ 3` at every site. -/
theorem b2Circuit_threeValent_sum_eq {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (x : Fin n → Bool) :
    (∑ wSrc : Fin (n + C.numGates) → Bool,
      ∑ wChain : WireConsumer n C.numGates → Bool,
      ∑ wTap : WireConsumer n C.numGates → Bool,
      (∏ k : Fin n, if wSrc ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
      (∏ g : Fin C.numGates,
        if wSrc ⟨n + g.val, by omega⟩ =
            (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
          then (1 : ZMod 2) else 0) *
      (∏ c : WireConsumer n C.numGates,
        let k := consumerWire C c
        let idx := consumerChainIdx C c
        let incoming :=
          if _h0 : idx = 0 then wSrc k
          else wChain ((wireUses C k)[idx - 1]'(by
            have hlt : idx < (wireUses C k).length := consumerChainIdx_lt C c; omega))
        (if incoming = wChain c ∧ incoming = wTap c then (1 : ZMod 2) else 0)) *
      (if wTap .circOut = true then (1 : ZMod 2) else 0)) =
    if C.eval x then (1 : ZMod 2) else 0 := by
  have huniqChain : ∀ (wSrc : Fin (n + C.numGates) → Bool)
      (wChain wTap : WireConsumer n C.numGates → Bool),
      (∏ c : WireConsumer n C.numGates,
        let k := consumerWire C c
        let idx := consumerChainIdx C c
        let incoming :=
          if _h0 : idx = 0 then wSrc k
          else wChain ((wireUses C k)[idx - 1]'(by
            have hlt : idx < (wireUses C k).length := consumerChainIdx_lt C c; omega))
        (if incoming = wChain c ∧ incoming = wTap c then (1 : ZMod 2) else 0)) =
      if wChain = (fun c => wSrc (consumerWire C c)) ∧
         wTap = (fun c => wSrc (consumerWire C c))
      then (1 : ZMod 2) else 0 := by
    intro wSrc wChain wTap
    by_cases hboth :
        wChain = (fun c => wSrc (consumerWire C c)) ∧
        wTap = (fun c => wSrc (consumerWire C c))
    · rcases hboth with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      refine Finset.prod_eq_one fun c _ => ?_
      have hinc : (if h0 : consumerChainIdx C c = 0 then wSrc (consumerWire C c)
          else wSrc (consumerWire C ((wireUses C (consumerWire C c))[consumerChainIdx C c - 1]'(by
            have hlt : consumerChainIdx C c < (wireUses C (consumerWire C c)).length :=
              consumerChainIdx_lt C c
            omega)))) = wSrc (consumerWire C c) := by
        split_ifs with h0
        · rfl
        · have hlt := consumerChainIdx_lt C c
          have hmem : (wireUses C (consumerWire C c))[consumerChainIdx C c - 1]'(by omega) ∈
              wireUses C (consumerWire C c) := List.getElem_mem _
          rw [mem_wireUses_iff] at hmem
          rw [hmem]
      rw [hinc]
      simp
    · suffices hz : (∏ c : WireConsumer n C.numGates,
          let k := consumerWire C c
          let idx := consumerChainIdx C c
          let incoming :=
            if h0 : idx = 0 then wSrc k
            else wChain ((wireUses C k)[idx - 1]'(by
              have hlt : idx < (wireUses C k).length := consumerChainIdx_lt C c; omega))
          (if incoming = wChain c ∧ incoming = wTap c then (1 : ZMod 2) else 0)) = 0 by
        simp [hboth, hz]
      have hex : ∃ idx : ℕ, ∃ c : WireConsumer n C.numGates,
          consumerChainIdx C c = idx ∧
          (wChain c ≠ wSrc (consumerWire C c) ∨ wTap c ≠ wSrc (consumerWire C c)) := by
        by_contra hnone
        apply hboth
        constructor <;> funext c <;> by_contra hne
        · exact hnone ⟨consumerChainIdx C c, c, rfl, Or.inl hne⟩
        · exact hnone ⟨consumerChainIdx C c, c, rfl, Or.inr hne⟩
      let idx₀ := Nat.find hex
      have hspec := Nat.find_spec hex
      rcases hspec with ⟨c₀, hc₀_idx, hc₀_ne⟩
      have hin_eq : (if h0 : consumerChainIdx C c₀ = 0 then wSrc (consumerWire C c₀)
          else wChain ((wireUses C (consumerWire C c₀))[consumerChainIdx C c₀ - 1]'(by
            have hlt := consumerChainIdx_lt C c₀; omega))) =
          wSrc (consumerWire C c₀) := by
        split_ifs with h0
        · rfl
        · have hlt := consumerChainIdx_lt C c₀
          let cPrev := (wireUses C (consumerWire C c₀))[consumerChainIdx C c₀ - 1]'(by omega)
          have hmem : cPrev ∈ wireUses C (consumerWire C c₀) := List.getElem_mem _
          have hkw : consumerWire C cPrev = consumerWire C c₀ :=
            (mem_wireUses_iff C (consumerWire C c₀) cPrev).mp hmem
          have hidxPrev : consumerChainIdx C cPrev = consumerChainIdx C c₀ - 1 := by
            unfold consumerChainIdx
            rw [hkw]
            exact (wireUses_nodup C (consumerWire C c₀)).idxOf_getElem _ (by omega)
          have hprev_lt : consumerChainIdx C cPrev < idx₀ := by omega
          by_contra hne
          exact Nat.find_min hex hprev_lt ⟨cPrev, rfl, Or.inl (by simpa [hkw] using hne)⟩
      refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
      dsimp only
      have hbad_pair : ¬ ((if h0 : consumerChainIdx C c₀ = 0 then wSrc (consumerWire C c₀)
          else wChain ((wireUses C (consumerWire C c₀))[consumerChainIdx C c₀ - 1]'(by
            have hlt := consumerChainIdx_lt C c₀; omega))) = wChain c₀ ∧
          (if h0 : consumerChainIdx C c₀ = 0 then wSrc (consumerWire C c₀)
          else wChain ((wireUses C (consumerWire C c₀))[consumerChainIdx C c₀ - 1]'(by
            have hlt := consumerChainIdx_lt C c₀; omega))) = wTap c₀) := by
        rw [hin_eq]
        rcases hc₀_ne with h | h
        · exact fun hp => h hp.1.symm
        · exact fun hp => h hp.2.symm
      simp only [if_neg hbad_pair]
  calc ∑ wSrc : Fin (n + C.numGates) → Bool,
        ∑ wChain : WireConsumer n C.numGates → Bool,
        ∑ wTap : WireConsumer n C.numGates → Bool,
        (∏ k : Fin n, if wSrc ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
        (∏ g : Fin C.numGates,
          if wSrc ⟨n + g.val, by omega⟩ =
              (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
            then (1 : ZMod 2) else 0) *
        (∏ c : WireConsumer n C.numGates,
          let k := consumerWire C c
          let idx := consumerChainIdx C c
          let incoming :=
            if h0 : idx = 0 then wSrc k
            else wChain ((wireUses C k)[idx - 1]'(by
              have hlt : idx < (wireUses C k).length := consumerChainIdx_lt C c; omega))
          (if incoming = wChain c ∧ incoming = wTap c then (1 : ZMod 2) else 0)) *
        (if wTap .circOut = true then (1 : ZMod 2) else 0)
      = ∑ wSrc : Fin (n + C.numGates) → Bool,
          (∏ k : Fin n, if wSrc ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
          (∏ g : Fin C.numGates,
            if wSrc ⟨n + g.val, by omega⟩ =
                (C.gates g).tt
                  (wSrc ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩)
                  (wSrc ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩)
              then (1 : ZMod 2) else 0) *
          (if wSrc C.out = true then (1 : ZMod 2) else 0) := by
        refine Finset.sum_congr rfl fun wSrc _ => ?_
        have hsum2 : (∑ wChain : WireConsumer n C.numGates → Bool,
            ∑ wTap : WireConsumer n C.numGates → Bool,
            (∏ k : Fin n, if wSrc ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
            (∏ g : Fin C.numGates,
              if wSrc ⟨n + g.val, by omega⟩ =
                  (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
                then (1 : ZMod 2) else 0) *
            (∏ c : WireConsumer n C.numGates,
              let k := consumerWire C c
              let idx := consumerChainIdx C c
              let incoming :=
                if h0 : idx = 0 then wSrc k
                else wChain ((wireUses C k)[idx - 1]'(by
                  have hlt : idx < (wireUses C k).length := consumerChainIdx_lt C c; omega))
              (if incoming = wChain c ∧ incoming = wTap c then (1 : ZMod 2) else 0)) *
            (if wTap .circOut = true then (1 : ZMod 2) else 0)) =
            (∏ k : Fin n, if wSrc ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
            (∏ g : Fin C.numGates,
              if wSrc ⟨n + g.val, by omega⟩ =
                  (C.gates g).tt
                    (wSrc ⟨(C.gates g).in1.val, by have := (C.gates g).in1.isLt; omega⟩)
                    (wSrc ⟨(C.gates g).in2.val, by have := (C.gates g).in2.isLt; omega⟩)
                then (1 : ZMod 2) else 0) *
            (if wSrc C.out = true then (1 : ZMod 2) else 0) := by
          rw [Finset.sum_eq_single (fun c => wSrc (consumerWire C c))]
          · rw [Finset.sum_eq_single (fun c => wSrc (consumerWire C c))]
            · have hc := huniqChain wSrc (fun c => wSrc (consumerWire C c))
                (fun c => wSrc (consumerWire C c))
              dsimp only at hc ⊢
              simp only [and_self, ↓reduceIte] at hc ⊢
              rw [hc, mul_one]
              simp only [consumerWire]
              rfl
            · intro wTap _ hne
              have hc := huniqChain wSrc (fun c => wSrc (consumerWire C c)) wTap
              have hfalse : ¬ ((fun c => wSrc (consumerWire C c)) =
                  (fun c => wSrc (consumerWire C c)) ∧
                  wTap = (fun c => wSrc (consumerWire C c))) := fun h => hne h.2
              dsimp only at hc ⊢
              rw [if_neg hfalse] at hc
              rw [hc]
              ring
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro wChain _ hne
            refine Finset.sum_eq_zero fun wTap _ => ?_
            have hc := huniqChain wSrc wChain wTap
            have hfalse : ¬ (wChain = (fun c => wSrc (consumerWire C c)) ∧
                wTap = (fun c => wSrc (consumerWire C c))) := fun h => hne h.1
            dsimp only at hc ⊢
            rw [if_neg hfalse] at hc
            rw [hc]
            ring
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        exact hsum2
    _ = if C.eval x then (1 : ZMod 2) else 0 := b2Circuit_wire_sum_eq C x


/-! ### Part 2C: Asymptotic Exponent & Power-of-Two Parameter Bounds (`proof.md §§Diag 3–4`) -/

/-- For any constant `K ≥ 0`, degree `d : ℕ`, and positive exponent `δ > 0`, eventually
`K * (Real.logb 2 n + 2) ^ d ≤ n ^ δ`. -/
lemma eventual_const_mul_logb_pow_le_rpow (K : ℝ) (hK : 0 ≤ K) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      K * (Real.logb 2 (n : ℝ) + 2) ^ d ≤ (n : ℝ) ^ δ := by
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let d' : ℕ := max d 1
  have hd' : 1 ≤ d' := le_max_right d 1
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'
  let ε : ℝ := δ / (2 * (d' : ℝ))
  have hε : 0 < ε := by positivity
  let C₁ : ℝ := 1 / (ε * Real.log 2) + 2
  have hC₁ : 0 < C₁ := by positivity
  let C : ℝ := (K + 1) * C₁ ^ d
  have hC : 0 < C := by positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 2 by positivity)
  let m1 : ℕ := m + 1
  have hm1_inv : (1 : ℝ) / (m1 : ℝ) < δ / 2 := by simpa [m1] using hm
  let N_base : ℕ := Nat.ceil C + 2
  refine ⟨max 2 (N_base ^ m1), le_max_left 2 _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnb : N_base ^ m1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : Real.logb 2 (n : ℝ) + 2 ≤ C₁ * (n : ℝ) ^ ε := by
    have h1 := Real.log_le_rpow_div hn_pos.le hε
    have h2 : Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ ε / (ε * Real.log 2) := by
      rw [Real.logb, ← div_div]; exact div_le_div_of_nonneg_right h1 hln2.le
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_ge1 hε.le
    calc Real.logb 2 (n : ℝ) + 2
        ≤ (1 / (ε * Real.log 2)) * (n : ℝ) ^ ε + 2 * (n : ℝ) ^ ε := by
          rw [div_eq_mul_one_div, mul_comm] at h2; linarith
      _ = C₁ * (n : ℝ) ^ ε := by ring
  have hpow_le : (Real.logb 2 (n : ℝ) + 2) ^ d ≤ C₁ ^ d * (n : ℝ) ^ (δ / 2) := by
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) + 2 := by
      have : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
      linarith
    calc (Real.logb 2 (n : ℝ) + 2) ^ d
        ≤ (C₁ * (n : ℝ) ^ ε) ^ d := pow_le_pow_left₀ hlog_nn hlog d
      _ = C₁ ^ d * ((n : ℝ) ^ ε) ^ d := mul_pow _ _ _
      _ = C₁ ^ d * (n : ℝ) ^ ((d : ℝ) * ε) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ ε) d, ← Real.rpow_mul hn_pos.le, mul_comm ε (d : ℝ)]
      _ ≤ C₁ ^ d * (n : ℝ) ^ (δ / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_)
            (pow_nonneg hC₁.le d)
          have hd_le : (d : ℝ) ≤ (d' : ℝ) := by exact_mod_cast le_max_left d 1
          calc (d : ℝ) * ε ≤ (d' : ℝ) * (δ / (2 * (d' : ℝ))) :=
                mul_le_mul_of_nonneg_right hd_le hε.le
            _ = δ / 2 := by field_simp [hd'_pos.ne']
  have hC_le : C ≤ (n : ℝ) ^ (δ / 2) := by
    have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by positivity
    have hN_le : (N_base : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (m1 : ℝ)) := by
      calc (N_base : ℝ)
          = ((N_base : ℝ) ^ (m1 : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hm1_pos.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / (m1 : ℝ)) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            rw [Real.rpow_natCast]; exact_mod_cast hnb
    have hN_ge_C : C ≤ (N_base : ℝ) := by
      have := Nat.le_ceil C
      have : (Nat.ceil C : ℝ) ≤ (N_base : ℝ) := by exact_mod_cast (by omega : Nat.ceil C ≤ N_base)
      linarith
    have hpow_exp : (n : ℝ) ^ ((1 : ℝ) / (m1 : ℝ)) ≤ (n : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hm1_inv.le
    exact le_trans hN_ge_C (le_trans hN_le hpow_exp)
  calc K * (Real.logb 2 (n : ℝ) + 2) ^ d
      ≤ (K + 1) * (C₁ ^ d * (n : ℝ) ^ (δ / 2)) :=
        mul_le_mul (by linarith) hpow_le (pow_nonneg (by
          have : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
          linarith) d) (by positivity)
    _ = C * (n : ℝ) ^ (δ / 2) := by dsimp only [C]; ring
    _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hn_pos]; ring_nf


/-! ### Part 3B: `B₀`-Bundled Paired Trace Bit Decomposition (`proof.md §Diag 3`) -/

/-- Index decomposition of a trace coordinate `k : Fin (M / 2)` inside `hdrBits .. hdrBits +
traceBits - 1`: returns `(j, slot, d, bitIdx)` when `k` lies in the trace region. -/
def decodeTraceCoord (w u L : ℕ) (k : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let rowWords := 31 + 5 * Compression.bitonicLayerCount L
  let tOff := k
  let wordPos := tOff / w
  let bitIdx := tOff % w
  let slotPos := wordPos / rowWords
  let d := wordPos % rowWords
  let j := slotPos / (4 * L)
  let slot := slotPos % (4 * L)
  if j < u then some (j, slot, d, bitIdx) else none

/-- Deterministic constant bit read by `pairedInput` outside the trace region (`< hdrBits` or
`≥ hdrBits + traceBits`). -/
def constInputBit (M w R A u _L : ℕ) (Dc : Fin (R * A) → ℕ) (i : Fin R)
    (idx : Fin (M / 2)) : Bool :=
  let hdrBits := (4 + A) * w
  if idx.val < 4 * w then
    let wordIdx := idx.val / w
    let bitIdx := idx.val % w
    let wordVal :=
      if wordIdx = 0 then R
      else if wordIdx = 1 then A
      else if wordIdx = 2 then u
      else i.val
    wordVal.testBit (w - 1 - bitIdx)
  else if idx.val < hdrBits then
    let a := (idx.val - 4 * w) / w
    let bitIdx := (idx.val - 4 * w) % w
    if ha : i.val + R * a < R * A then
      (Dc ⟨i.val + R * a, ha⟩).testBit (w - 1 - bitIdx)
    else false
  else false

/-- Reindex a processor `i : Fin R` (`R = 2 ^ eB * 2 ^ remBits`) into `(bLow, gHigh)`. -/
def splitProcEquiv (eB remBits : ℕ) :
    Fin (2 ^ (eB + remBits)) ≃ Fin (2 ^ eB) × Fin (2 ^ remBits) where
  toFun i :=
    ⟨⟨i.val % 2 ^ eB, Nat.mod_lt _ (Nat.two_pow_pos eB)⟩,
     ⟨i.val / 2 ^ eB, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos eB)).mpr
       (by rw [← Nat.pow_add, Nat.add_comm remBits eB]; exact i.isLt)⟩⟩
  invFun p :=
    ⟨p.1.val + 2 ^ eB * p.2.val, by
      have h1 : p.1.val < 2 ^ eB := p.1.isLt
      have h2 : p.2.val + 1 ≤ 2 ^ remBits := p.2.isLt
      have h3 : 2 ^ eB * (p.2.val + 1) ≤ 2 ^ eB * 2 ^ remBits := Nat.mul_le_mul_left _ h2
      rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one] at h3
      omega⟩
  left_inv i := by
    ext
    dsimp only
    rw [Nat.add_comm, Nat.div_add_mod]
  right_inv p := by
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · dsimp only
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos eB),
        Nat.div_eq_of_lt p.1.isLt, Nat.add_zero]

/-- When `R = 2 ^ (eB + remBits)` and `mask < 2 ^ L = R * u`, the XOR mate `(i + R * j) ^^^ mask`
splits `iMate` cleanly into `(bLow ^^^ mLow, gHigh ^^^ mHigh)`. -/
lemma splitProcEquiv_xor_mate {eB remBits u L : ℕ} {i : Fin (2 ^ (eB + remBits))} {j : Fin u}
    (hRu : 2 ^ (eB + remBits) * u = 2 ^ L) {mask : ℕ} (hmask : mask < 2 ^ L) (_hu : 0 < u) :
    let R := 2 ^ (eB + remBits)
    let rMate := (i.val + R * j.val) ^^^ mask
    let iMate : Fin R := ⟨(rMate % (R * u)) % R, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let p := splitProcEquiv eB remBits i
    let mProc := mask % R
    let mLow := mProc % 2 ^ eB
    let mHigh := mProc / 2 ^ eB
    splitProcEquiv eB remBits iMate =
      (⟨p.1.val ^^^ mLow, Nat.xor_lt_two_pow p.1.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩,
       ⟨p.2.val ^^^ mHigh, Nat.xor_lt_two_pow p.2.isLt ((Nat.div_lt_iff_lt_mul
         (Nat.two_pow_pos eB)).mpr (by
           rw [← Nat.pow_add, Nat.add_comm remBits eB]
           exact Nat.mod_lt _ (Nat.two_pow_pos _)))⟩) := by
  intro R rMate iMate p mProc mLow mHigh
  have hrMate_lt : rMate < 2 ^ L := by
    refine Nat.xor_lt_two_pow ?_ hmask
    rw [← hRu]
    have hj1 : j.val + 1 ≤ u := j.isLt
    have h1 : i.val + R * j.val < R * (j.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left R hj1)
  have hrMod : rMate % (R * u) = rMate := Nat.mod_eq_of_lt (hRu ▸ hrMate_lt)
  have hiMate_eq : iMate.val = (i.val ^^^ mProc) := by
    dsimp only [iMate]
    rw [hrMod]
    let mJ := mask / R
    have hmask_eq : mask = mProc + R * mJ := by
      dsimp only [mProc, mJ]
      rw [Nat.add_comm, Nat.div_add_mod]
    have hsplit := nat_xor_split_two_pow (k := eB + remBits) (a := i.val) (b := j.val)
      (c := mProc) (d := mJ) i.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [← hmask_eq] at hsplit
    change ((i.val + R * j.val) ^^^ mask) % R = i.val ^^^ mProc
    rw [hsplit, Nat.add_comm, Nat.mul_comm R, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow i.isLt (Nat.mod_lt _ (Nat.two_pow_pos _)))]
  have hmProc_eq : mProc = mLow + 2 ^ eB * mHigh := by
    dsimp only [mLow, mHigh]
    rw [Nat.add_comm, Nat.div_add_mod]
  have hi_eq : i.val = p.1.val + 2 ^ eB * p.2.val := by
    dsimp only [p, splitProcEquiv]
    exact (Nat.mod_add_div i.val (2 ^ eB)).symm
  have hsplit2 : iMate.val = (p.1.val ^^^ mLow) + 2 ^ eB * (p.2.val ^^^ mHigh) := by
    rw [hiMate_eq, hi_eq, hmProc_eq]
    exact nat_xor_split_two_pow p.1.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))
  ext
  · dsimp only [splitProcEquiv]
    change iMate.val % 2 ^ eB = _
    rw [hsplit2, Nat.add_comm, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow p.1.isLt (Nat.mod_lt _ (Nat.two_pow_pos _)))]
  · dsimp only [splitProcEquiv]
    change iMate.val / 2 ^ eB = _
    rw [hsplit2, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos eB),
      Nat.div_eq_of_lt (Nat.xor_lt_two_pow p.1.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))),
      Nat.add_zero]


/-!
## Part 4A: Diagonalization Parameter Schedule & Asymptotic Bounds (`proof.md §§Diag 3–4`)
-/

/-- Concrete integer schedule for `(B₀, R, A, u, w, k, t, L)` at input length `n = M / 2`
matching `proof.md §Diag 3` and `diag_exponent_schedule_concrete`. -/
noncomputable def diagSchedN (M : ℕ) : ℕ := M / 2

noncomputable def diagSchedW (M : ℕ) : ℕ := 64 * Nat.clog 2 (M / 2 + 2)

noncomputable def diagSchedK (M : ℕ) : ℕ := natRoot200 M

noncomputable def diagSchedT (p : CompressionBlockParams) (M : ℕ) : ℕ :=
  let n : ℝ := (M / 2 : ℕ)
  let alpha : ℝ := ((1 / 200 : ℝ) / 32) / (1024 * p.D0)
  max 1 (Nat.ceil (alpha * Real.logb 2 n))

noncomputable def diagSchedEBeta (M : ℕ) : ℕ :=
  let n : ℝ := (M / 2 : ℕ)
  let beta : ℝ := (1 / 200 : ℝ) / 32
  Nat.floor (beta * Real.logb 2 n)

noncomputable def diagSchedEA (M : ℕ) : ℕ :=
  let n : ℝ := (M / 2 : ℕ)
  let beta : ℝ := (1 / 200 : ℝ) / 32
  Nat.floor ((1 - beta / 2) * Real.logb 2 n)

noncomputable def diagSchedEU (p : CompressionBlockParams) (M : ℕ) : ℕ :=
  let n : ℝ := (M / 2 : ℕ)
  let alpha : ℝ := ((1 / 200 : ℝ) / 32) / (1024 * p.D0)
  Nat.floor ((1 - alpha / 4) * Real.logb 2 n)

noncomputable def diagSchedB0 (M : ℕ) : ℕ := 2 ^ diagSchedEBeta M

noncomputable def diagSchedR (p : CompressionBlockParams) (M : ℕ) : ℕ :=
  diagSchedB0 M * 2 ^ (p.b₀ * diagSchedT p M)

noncomputable def diagSchedA (M : ℕ) : ℕ := 2 ^ diagSchedEA M

noncomputable def diagSchedU (p : CompressionBlockParams) (M : ℕ) : ℕ := 2 ^ diagSchedEU p M

noncomputable def diagSchedL (p : CompressionBlockParams) (M : ℕ) : ℕ :=
  Nat.clog 2 (diagSchedR p M) + Nat.clog 2 (diagSchedU p M)

/-- Bundled capacity, power-of-2, memory-layout, and `Q_k` asymptotic bounds for `M ≥ M₀`. -/
structure DiagScheduleBounds (p : CompressionBlockParams) (M K_sym d_sym : ℕ) : Prop where
  hn64 : 64 ≤ M / 2
  hw_pos : 0 < diagSchedW M
  h4w : 4 * diagSchedW M ≤ M / 2
  hB0_pos : 1 ≤ diagSchedB0 M
  ht_pos : 1 ≤ diagSchedT p M
  hR_pow : isPow2Bool (diagSchedR p M) = true
  hA_pow : isPow2Bool (diagSchedA M) = true
  hu_pow : isPow2Bool (diagSchedU p M) = true
  hRn : diagSchedR p M ≤ M / 2
  hAn : diagSchedA M ≤ M / 2
  hun : diagSchedU p M ≤ M / 2
  hu16 : 16 ≤ diagSchedU p M
  hAu : diagSchedA M ≤ diagSchedU p M / 16
  hL_pos : 1 ≤ diagSchedL p M
  hfit : (4 + diagSchedA M) * diagSchedW M +
    4 * diagSchedL p M * diagSchedU p M *
      (31 + 5 * Compression.bitonicLayerCount (diagSchedL p M)) * diagSchedW M ≤ M / 2
  hRA_cap : (K_sym : ℝ) * ((M / 2 : ℕ) : ℝ) ^ ((1 : ℝ) + p.nu) *
    (Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2) ^ d_sym ≤ (diagSchedR p M : ℝ) * (diagSchedA M : ℝ)
  hwork_cap : (K_sym : ℝ) *
    (p.C₂ ^ diagSchedT p M * (((M / 2 : ℕ) : ℝ) ^ ((1 : ℝ) + p.nu) *
        ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) +
      (diagSchedR p M : ℝ) * (diagSchedA M : ℝ) +
      (2 : ℝ)⁻¹ ^ diagSchedT p M * (((M / 2 : ℕ) : ℝ) ^ ((1 : ℝ) + p.nu) *
        ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) * ((diagSchedB0 M : ℝ) + 1)) *
    (Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2) ^ d_sym ≤
      ((diagSchedR p M * (diagSchedU p M / 16) / 4 : ℕ) : ℝ)
  hqk_cap : (K_sym : ℝ) * (p.C₂ ^ (2 * diagSchedT p M) * ((diagSchedB0 M : ℝ) + 1)) *
    (Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2) ^ d_sym ≤ (diagSchedK M : ℝ)
  hqk_sq_cap : (K_sym : ℝ) * (p.C₂ ^ (2 * diagSchedT p M) * ((diagSchedB0 M : ℝ) + 1) ^ 2) *
    (Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2) ^ d_sym ≤ (diagSchedK M : ℝ)
  hqk_exp : (K_sym : ℝ) * ((M / 2 : ℕ) : ℝ) ^ d_sym ≤ (2 : ℝ) ^ diagSchedK M
  hRu_w : diagSchedR p M * diagSchedU p M * diagSchedW M < 2 ^ (diagSchedW M - 1)
  h2u16_w : 2 * (diagSchedU p M / 16) < 2 ^ diagSchedW M
  hRu_lt_w : diagSchedR p M * diagSchedU p M < 2 ^ diagSchedW M
  hk2 : 2 ≤ diagSchedK M

private lemma two_pow_floor_mul_logb_le {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (he : 0 ≤ e) :
    ((2 ^ Nat.floor (e * Real.logb 2 (n : ℝ)) : ℕ) : ℝ) ≤ (n : ℝ) ^ e := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn1
  have hfl : (Nat.floor (e * Real.logb 2 (n : ℝ)) : ℝ) ≤ e * Real.logb 2 (n : ℝ) :=
    Nat.floor_le (mul_nonneg he hlog_nn)
  calc ((2 ^ Nat.floor (e * Real.logb 2 (n : ℝ)) : ℕ) : ℝ)
      = (2 : ℝ) ^ (Nat.floor (e * Real.logb 2 (n : ℝ)) : ℝ) := by norm_cast
    _ ≤ (2 : ℝ) ^ (e * Real.logb 2 (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
    _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ e := by rw [mul_comm, Real.rpow_mul (by norm_num)]
    _ = (n : ℝ) ^ e := by rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]

private lemma rpow_lt_two_mul_two_pow_floor_mul_logb {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (_he : 0 ≤ e) :
    (n : ℝ) ^ e < 2 * ((2 ^ Nat.floor (e * Real.logb 2 (n : ℝ)) : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn1
  have hlt : e * Real.logb 2 (n : ℝ) < (Nat.floor (e * Real.logb 2 (n : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  calc (n : ℝ) ^ e
      = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ e := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    _ = (2 : ℝ) ^ (e * Real.logb 2 (n : ℝ)) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
    _ < (2 : ℝ) ^ ((Nat.floor (e * Real.logb 2 (n : ℝ)) : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    _ = (2 : ℝ) ^ (Nat.floor (e * Real.logb 2 (n : ℝ)) : ℝ) * (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_add (by norm_num) _ _
    _ = 2 * ((2 ^ Nat.floor (e * Real.logb 2 (n : ℝ)) : ℕ) : ℝ) := by
        norm_num; ring

private lemma two_pow_isPow2Bool (k : ℕ) : isPow2Bool (2 ^ k) = true := by
  unfold isPow2Bool
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Nat.clog_pow _ _ (by decide)]
  exact ⟨Nat.two_pow_pos k, rfl⟩

private lemma diagSchedK_lower {M : ℕ} (hM : 2 ^ 200 ≤ M) :
    ((M / 2 : ℕ) : ℝ) ^ ((1 / 200 : ℝ)) ≤ 2 * (diagSchedK M : ℝ) := by
  have hk_lt : M < (diagSchedK M + 1) ^ 200 := by
    unfold diagSchedK natRoot200
    have hmem : M ∈ List.range (M + 1) := List.mem_range.mpr (Nat.lt_succ_self M)
    have hpred : decide (M < (M + 1) ^ 200) = true := by
      rw [decide_eq_true_eq]
      have h1 : M + 1 ≤ (M + 1) ^ 200 :=
        Nat.le_self_pow (by decide : 200 ≠ 0) (M + 1)
      omega
    have hsome : ((List.range (M + 1)).find? (fun k => decide (M < (k + 1) ^ 200))).isSome =
        true := List.find?_isSome.mpr ⟨M, hmem, hpred⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
    have hpred_k := List.find?_some hk
    have hget : ((List.range (M + 1)).find? (fun k => decide (M < (k + 1) ^ 200))).getD M = k := by
      rw [hk]; rfl
    rw [hget]
    exact of_decide_eq_true hpred_k
  have hk_pos : 1 ≤ diagSchedK M := by
    by_contra hk0
    have : diagSchedK M = 0 := by omega
    rw [this, Nat.zero_add, one_pow] at hk_lt
    omega
  have h1 : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by
    have : M / 2 ≤ M := Nat.div_le_self M 2
    exact_mod_cast this
  have h2 : (M : ℝ) ≤ ((2 * diagSchedK M : ℕ) : ℝ) ^ (200 : ℕ) := by
    have hle : diagSchedK M + 1 ≤ 2 * diagSchedK M := by omega
    have hpow : (diagSchedK M + 1) ^ 200 ≤ (2 * diagSchedK M) ^ 200 :=
      Nat.pow_le_pow_left hle 200
    have hM_le : M ≤ (2 * diagSchedK M) ^ 200 := le_trans hk_lt.le hpow
    exact_mod_cast hM_le
  have h12 : ((M / 2 : ℕ) : ℝ) ≤ (2 * (diagSchedK M : ℝ)) ^ ((200 : ℕ) : ℝ) := by
    calc ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := h1
      _ ≤ ((2 * diagSchedK M : ℕ) : ℝ) ^ (200 : ℕ) := h2
      _ = (2 * (diagSchedK M : ℝ)) ^ ((200 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  calc ((M / 2 : ℕ) : ℝ) ^ ((1 / 200 : ℝ))
      ≤ ((2 * (diagSchedK M : ℝ)) ^ ((200 : ℕ) : ℝ)) ^ ((1 / 200 : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h12 (by norm_num)
    _ = 2 * (diagSchedK M : ℝ) := by
        rw [← Real.rpow_mul (mul_nonneg (by norm_num) (Nat.cast_nonneg _)),
          show ((200 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma bitonicLayerCount_le_sq {L : ℕ} (hL : 1 ≤ L) :
    Compression.bitonicLayerCount L ≤ L ^ 2 := by
  unfold Compression.bitonicLayerCount
  have h1 : L + 1 ≤ 2 * L := by omega
  have h2 : L * (L + 1) ≤ L * (2 * L) := Nat.mul_le_mul_left L h1
  have h3 : L * (2 * L) = 2 * L ^ 2 := by ring
  omega

private lemma diagSched_hfit_real {A L U W nBC : ℕ} {nR lg uCap alpha4 : ℝ}
    (hA : A ≤ U) (hU : 1 ≤ U) (hL_le : (L : ℝ) ≤ 2 * lg) (hW_le : (W : ℝ) ≤ 64 * lg)
    (hBC_le : (nBC : ℝ) ≤ 4 * lg ^ 2) (hlg2 : 2 ≤ lg)
    (hU_le : (U : ℝ) ≤ uCap) (hu0 : 0 ≤ uCap)
    (hpoly : 256 * 256 * 200 * lg ^ 5 ≤ alpha4) (hprod : uCap * alpha4 ≤ nR) :
    ((4 + A) * W + 4 * L * U * (31 + 5 * nBC) * W : ℝ) ≤ nR := by
  have hA_le_u : (A : ℝ) ≤ (U : ℝ) := by exact_mod_cast hA
  have hu_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have h31 : (31 : ℝ) ≤ 8 * lg ^ 2 := by nlinarith [hlg2]
  have hlg1 : (1 : ℝ) ≤ lg := by linarith
  have h1 : (4 + (A : ℝ)) * (W : ℝ) ≤ (U : ℝ) * (5 * 64 * lg ^ 5) := by
    have h4A : 4 + (A : ℝ) ≤ 5 * (U : ℝ) := by linarith
    have hp4 : (1 : ℝ) ≤ lg ^ 4 := one_le_pow₀ hlg1
    have hp5 : lg ≤ lg ^ 5 := by nlinarith [hp4]
    calc (4 + (A : ℝ)) * (W : ℝ)
        ≤ (5 * (U : ℝ)) * (64 * lg) :=
          mul_le_mul h4A hW_le (Nat.cast_nonneg W) (by linarith)
      _ ≤ (5 * (U : ℝ)) * (64 * lg ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp5 (by norm_num)) (by linarith)
      _ = (U : ℝ) * (5 * 64 * lg ^ 5) := by ring
  have h2 : 4 * (L : ℝ) * (U : ℝ) * (31 + 5 * (nBC : ℝ)) * (W : ℝ) ≤
      (U : ℝ) * (256 * 256 * 100 * lg ^ 5) := by
    have h31_5 : 31 + 5 * (nBC : ℝ) ≤ 28 * lg ^ 2 := by linarith
    have hLw : 4 * (L : ℝ) * (W : ℝ) ≤ 512 * lg ^ 2 := by
      have h1' : 4 * (L : ℝ) * (W : ℝ) ≤ 4 * (2 * lg) * (64 * lg) := by
        gcongr
      linarith
    have hpow5 : lg ^ 4 ≤ lg ^ 5 := by
      have hp4 : (0 : ℝ) ≤ lg ^ 4 := pow_nonneg (by linarith) 4
      nlinarith
    calc 4 * (L : ℝ) * (U : ℝ) * (31 + 5 * (nBC : ℝ)) * (W : ℝ)
        = (U : ℝ) * ((4 * (L : ℝ) * (W : ℝ)) * (31 + 5 * (nBC : ℝ))) := by ring
      _ ≤ (U : ℝ) * ((512 * lg ^ 2) * (28 * lg ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hLw h31_5
              (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg nBC)))
              (mul_nonneg (by norm_num) (sq_nonneg lg)))
            (Nat.cast_nonneg U)
      _ = (U : ℝ) * ((512 * 28 : ℝ) * lg ^ 4) := by ring
      _ ≤ (U : ℝ) * (256 * 256 * 100 * lg ^ 4) := by
          have hnum : (512 * 28 : ℝ) ≤ 256 * 256 * 100 := by norm_num
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnum (pow_nonneg (by linarith) 4)) (Nat.cast_nonneg U)
      _ ≤ (U : ℝ) * (256 * 256 * 100 * lg ^ 5) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow5 (by norm_num)) (Nat.cast_nonneg U)
  have hpoly_nonneg : (0 : ℝ) ≤ 256 * 256 * 200 * lg ^ 5 :=
    mul_nonneg (by norm_num) (pow_nonneg (by linarith) 5)
  have hnum2 : (5 * 64 + 256 * 256 * 100 : ℝ) ≤ 256 * 256 * 200 := by norm_num
  calc ((4 + A) * W + 4 * L * U * (31 + 5 * nBC) * W : ℝ)
      = (4 + (A : ℝ)) * (W : ℝ) +
          4 * (L : ℝ) * (U : ℝ) * (31 + 5 * (nBC : ℝ)) * (W : ℝ) := by ring
    _ ≤ (U : ℝ) * (5 * 64 * lg ^ 5) + (U : ℝ) * (256 * 256 * 100 * lg ^ 5) := add_le_add h1 h2
    _ = (U : ℝ) * ((5 * 64 + 256 * 256 * 100 : ℝ) * lg ^ 5) := by ring
    _ ≤ (U : ℝ) * (256 * 256 * 200 * lg ^ 5) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hnum2 (pow_nonneg (by linarith) 5)) (Nat.cast_nonneg U)
    _ ≤ uCap * (256 * 256 * 200 * lg ^ 5) := mul_le_mul_of_nonneg_right hU_le hpoly_nonneg
    _ ≤ uCap * alpha4 := mul_le_mul_of_nonneg_left hpoly hu0
    _ ≤ nR := hprod

private lemma diagSched_c2t_le (p : CompressionBlockParams) (M n : ℕ) {alpha beta : ℝ}
    (hC2_pos : 0 < p.C₂) (hC2 : p.C₂ ≤ (2 : ℝ) ^ p.D0) (hD0_ge : 1 ≤ p.D0)
    (hn_pos : 0 < (n : ℝ)) (hD0a : p.D0 * alpha = beta / 1024)
    (ht_le : (diagSchedT p M : ℝ) ≤ alpha * Real.logb 2 (n : ℝ) + 1) :
    p.C₂ ^ diagSchedT p M ≤ (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024) := by
  have h1 : p.C₂ ^ diagSchedT p M ≤ ((2 : ℝ) ^ p.D0) ^ (diagSchedT p M : ℝ) := by
    have := pow_le_pow_left₀ hC2_pos.le hC2 (diagSchedT p M)
    simpa using this
  have hpow : p.D0 * (diagSchedT p M : ℝ) ≤ p.D0 + (beta / 1024) * Real.logb 2 (n : ℝ) := by
    calc p.D0 * (diagSchedT p M : ℝ)
        ≤ p.D0 * (alpha * Real.logb 2 (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left ht_le (le_trans zero_le_one hD0_ge)
      _ = p.D0 + (p.D0 * alpha) * Real.logb 2 (n : ℝ) := by ring
      _ = p.D0 + (beta / 1024) * Real.logb 2 (n : ℝ) := by rw [hD0a]
  calc p.C₂ ^ diagSchedT p M
      ≤ ((2 : ℝ) ^ p.D0) ^ (diagSchedT p M : ℝ) := h1
    _ = (2 : ℝ) ^ (p.D0 * (diagSchedT p M : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (p.D0 + (beta / 1024) * Real.logb 2 (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow
    _ = (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024) := by
        rw [Real.rpow_add (by norm_num), mul_comm (beta / 1024), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hn_pos]

private lemma diagSched_two_inv_t (p : CompressionBlockParams) (M n : ℕ) {alpha : ℝ}
    (hn_pos : 0 < (n : ℝ)) (ht_ge : alpha * Real.logb 2 (n : ℝ) ≤ (diagSchedT p M : ℝ)) :
    (2 : ℝ)⁻¹ ^ diagSchedT p M ≤ (n : ℝ) ^ (-alpha) := by
  have hpow : -((diagSchedT p M : ℝ)) ≤ -(alpha * Real.logb 2 (n : ℝ)) := neg_le_neg ht_ge
  calc (2 : ℝ)⁻¹ ^ diagSchedT p M
      = (2 : ℝ) ^ (-(diagSchedT p M : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    _ ≤ (2 : ℝ) ^ (-(alpha * Real.logb 2 (n : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow
    _ = (n : ℝ) ^ (-alpha) := by
        rw [show -(alpha * Real.logb 2 (n : ℝ)) = Real.logb 2 (n : ℝ) * (-alpha) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos]

private lemma diagSched_c2_2t (p : CompressionBlockParams) (M n : ℕ) {beta : ℝ}
    (hC2_pos : 0 < p.C₂) (hn_pos : 0 < (n : ℝ))
    (hC2t_le : p.C₂ ^ diagSchedT p M ≤ (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024)) :
    p.C₂ ^ (2 * diagSchedT p M) ≤ ((2 : ℝ) ^ p.D0) ^ 2 * (n : ℝ) ^ (beta / 512) := by
  calc p.C₂ ^ (2 * diagSchedT p M)
      = (p.C₂ ^ diagSchedT p M) ^ 2 := by rw [pow_mul']
    _ ≤ ((2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hC2_pos.le _) hC2t_le 2
    _ = ((2 : ℝ) ^ p.D0) ^ 2 * ((n : ℝ) ^ (beta / 1024)) ^ 2 := by ring
    _ = ((2 : ℝ) ^ p.D0) ^ 2 * (n : ℝ) ^ (beta / 512) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (beta / 1024)) 2, ← Real.rpow_mul hn_pos.le]
        congr 2; push_cast; ring

private lemma diagSched_work_bounds (p : CompressionBlockParams) (M n K_sym d_sym : ℕ)
    {alpha beta : ℝ} (_ : 1 ≤ p.D0) (hbeta1 : beta ≤ 1)
    (halpha_le : alpha ≤ beta / 1024) (hn_pos : 0 < (n : ℝ)) (hn1_real : 1 ≤ (n : ℝ))
    (hn256 : 256 ^ 2 ≤ n) (hB0_pos : 1 ≤ diagSchedB0 M)
    (hB0_gt : (n : ℝ) ^ beta < 2 * (diagSchedB0 M : ℝ))
    (hA_le : (diagSchedA M : ℝ) ≤ (n : ℝ) ^ (1 - beta / 2))
    (hA_gt : (n : ℝ) ^ (1 - beta / 2) < 2 * (diagSchedA M : ℝ))
    (hu_gt : (n : ℝ) ^ (1 - alpha / 4) < 2 * (diagSchedU p M : ℝ))
    (hu16 : 16 ≤ diagSchedU p M)
    (hC2t_le : p.C₂ ^ diagSchedT p M ≤ (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024))
    (htwo_inv_t : (2 : ℝ)⁻¹ ^ diagSchedT p M ≤ (n : ℝ) ^ (-alpha))
    (h5 : 4 * (K_sym : ℝ) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
      (n : ℝ) ^ ((1 + beta / 2) - (1 + p.nu)))
    (h6 : (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0 + 3) * 1024 * (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
      (n : ℝ) ^ ((1 - alpha / 4) - (1 + p.nu - beta + beta / 1024)))
    (h7 : (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0 + 3) * 1024 * (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
      (n : ℝ) ^ ((1 - alpha / 4) - (1 + p.nu - alpha)))
    (h8 : (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0 + 3) * 1024 * (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
      (n : ℝ) ^ ((1 - alpha / 4) - (1 - beta / 2))) :
    ((K_sym : ℝ) * (n : ℝ) ^ ((1 : ℝ) + p.nu) *
        (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤ (diagSchedR p M : ℝ) * (diagSchedA M : ℝ)) ∧
    ((K_sym : ℝ) *
        (p.C₂ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
            ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) +
          (diagSchedR p M : ℝ) * (diagSchedA M : ℝ) +
          (2 : ℝ)⁻¹ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
            ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) * ((diagSchedB0 M : ℝ) + 1)) *
        (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
          ((diagSchedR p M * (diagSchedU p M / 16) / 4 : ℕ) : ℝ)) := by
  let Kwork : ℝ := (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0 + 3) * 1024
  have hRA_cap : (K_sym : ℝ) * (n : ℝ) ^ ((1 : ℝ) + p.nu) *
      (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤ (diagSchedR p M : ℝ) * (diagSchedA M : ℝ) := by
    have hR_lb : (n : ℝ) ^ beta ≤ 2 * (diagSchedR p M : ℝ) := by
      have hb0_ge1 : (1 : ℝ) ≤ ((2 ^ (p.b₀ * diagSchedT p M) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_two_pow
      have hmul : (diagSchedB0 M : ℝ) ≤
          (diagSchedB0 M : ℝ) * ((2 ^ (p.b₀ * diagSchedT p M) : ℕ) : ℝ) := by
        calc (diagSchedB0 M : ℝ) = (diagSchedB0 M : ℝ) * 1 := (mul_one _).symm
          _ ≤ (diagSchedB0 M : ℝ) * ((2 ^ (p.b₀ * diagSchedT p M) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hb0_ge1 (Nat.cast_nonneg _)
      calc (n : ℝ) ^ beta
          ≤ 2 * (diagSchedB0 M : ℝ) := hB0_gt.le
        _ ≤ 2 * ((diagSchedB0 M : ℝ) * ((2 ^ (p.b₀ * diagSchedT p M) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 2 * (diagSchedR p M : ℝ) := by unfold diagSchedR; push_cast; ring
    have hRA_lb : (n : ℝ) ^ (1 + beta / 2) ≤ 4 * ((diagSchedR p M : ℝ) * (diagSchedA M : ℝ)) := by
      calc (n : ℝ) ^ (1 + beta / 2)
          = (n : ℝ) ^ beta * (n : ℝ) ^ (1 - beta / 2) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ (2 * (diagSchedR p M : ℝ)) * (2 * (diagSchedA M : ℝ)) :=
            mul_le_mul hR_lb hA_gt.le (Real.rpow_nonneg hn_pos.le _)
              (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ = 4 * ((diagSchedR p M : ℝ) * (diagSchedA M : ℝ)) := by ring
    calc (K_sym : ℝ) * (n : ℝ) ^ ((1 : ℝ) + p.nu) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym
        = (1 / 4) * ((n : ℝ) ^ ((1 : ℝ) + p.nu) * (4 * (K_sym : ℝ) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by ring
      _ ≤ (1 / 4) * ((n : ℝ) ^ ((1 : ℝ) + p.nu) * (n : ℝ) ^ ((1 + beta / 2) - (1 + p.nu))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hn_pos.le _)) (by norm_num)
      _ = (1 / 4) * (n : ℝ) ^ (1 + beta / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (diagSchedR p M : ℝ) * (diagSchedA M : ℝ) := by linarith
  have hwork_cap : (K_sym : ℝ) *
      (p.C₂ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
          ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) +
        (diagSchedR p M : ℝ) * (diagSchedA M : ℝ) +
        (2 : ℝ)⁻¹ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
          ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) * ((diagSchedB0 M : ℝ) + 1)) *
      (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
        ((diagSchedR p M * (diagSchedU p M / 16) / 4 : ℕ) : ℝ) := by
    have hB0_ge1 : (1 : ℝ) ≤ (diagSchedB0 M : ℝ) := by exact_mod_cast hB0_pos
    have hB0_pos_R : (0 : ℝ) < (diagSchedB0 M : ℝ) := by linarith
    have hR_pos_R : (0 : ℝ) < (diagSchedR p M : ℝ) := by
      have : 1 ≤ diagSchedR p M := by
        unfold diagSchedR
        exact Nat.mul_pos hB0_pos Nat.one_le_two_pow
      exact_mod_cast this
    have hnb_pos : 0 < (n : ℝ) ^ beta := Real.rpow_pos_of_pos hn_pos _
    have hB0_inv : (diagSchedB0 M : ℝ)⁻¹ ≤ 2 * (n : ℝ) ^ (-beta) := by
      calc (diagSchedB0 M : ℝ)⁻¹
          = (2 * (diagSchedB0 M : ℝ))⁻¹ * 2 := by field_simp [hB0_pos_R.ne']
        _ ≤ ((n : ℝ) ^ beta)⁻¹ * 2 :=
            mul_le_mul_of_nonneg_right
              ((inv_le_inv₀ (mul_pos (by norm_num) hB0_pos_R) hnb_pos).mpr hB0_gt.le)
              (by norm_num)
        _ = 2 * (n : ℝ) ^ (-beta) := by rw [Real.rpow_neg hn_pos.le, mul_comm]
    have h16_dvd : 16 ∣ diagSchedU p M := by
      have h4u : 4 ≤ diagSchedEU p M := by
        have h16l : (2 ^ 4 : ℕ) ≤ 2 ^ diagSchedEU p M := hu16
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h16l
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' h4u
      unfold diagSchedU
      rw [hq, pow_add]
      exact ⟨2 ^ q, by rw [show (2 ^ 4 : ℕ) = 16 by decide, Nat.mul_comm]⟩
    have hRq_ge8 : 8 ≤ diagSchedR p M * (diagSchedU p M / 16) := by
      have hu_big : 128 ≤ diagSchedU p M := by
        have h12 : (1 / 2 : ℝ) ≤ 1 - alpha / 4 := by linarith
        have hpow_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - alpha / 4) :=
          Real.rpow_le_rpow_of_exponent_le hn1_real h12
        have h256_le : (256 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have hn256R : (256 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn256
          calc (256 : ℝ) = (((256 : ℝ) ^ 2) ^ (1 / 2 : ℝ)) := by norm_num
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) hn256R (by norm_num)
        have : (256 : ℝ) ≤ 2 * (diagSchedU p M : ℝ) :=
          le_trans h256_le (le_trans hpow_le hu_gt.le)
        exact_mod_cast (by linarith : (128 : ℝ) ≤ (diagSchedU p M : ℝ))
      have hR1 : 1 ≤ diagSchedR p M := by
        unfold diagSchedR; exact Nat.mul_pos hB0_pos Nat.one_le_two_pow
      have hq8 : 8 ≤ diagSchedU p M / 16 := by omega
      exact le_trans hq8 (Nat.le_mul_of_pos_left _ hR1)
    have hu_div_lb : (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 256 ≤
        ((diagSchedR p M * (diagSchedU p M / 16) / 4 : ℕ) : ℝ) := by
      rcases h16_dvd with ⟨q, hq⟩
      have hu16_eq : diagSchedU p M / 16 = q := by rw [hq, Nat.mul_div_cancel_left _ (by decide)]
      rw [hu16_eq]
      have hRq8 : 8 ≤ diagSchedR p M * q := by simpa [hu16_eq] using hRq_ge8
      have hdiv4 : (diagSchedR p M * q : ℝ) / 8 ≤ ((diagSchedR p M * q / 4 : ℕ) : ℝ) := by
        have hrem : (diagSchedR p M * q) % 4 < 4 := Nat.mod_lt _ (by decide)
        have hmod := Nat.div_add_mod (diagSchedR p M * q) 4
        have hmodR : (diagSchedR p M : ℝ) * (q : ℝ) =
            4 * ((diagSchedR p M * q / 4 : ℕ) : ℝ) + ((diagSchedR p M * q % 4 : ℕ) : ℝ) := by
          exact_mod_cast hmod.symm
        have hremR : ((diagSchedR p M * q % 4 : ℕ) : ℝ) ≤ 3 := by
          exact_mod_cast (by omega : _ ≤ 3)
        have h8R : (8 : ℝ) ≤ (diagSchedR p M : ℝ) * (q : ℝ) := by exact_mod_cast hRq8
        linarith
      have hq_lb : (n : ℝ) ^ (1 - alpha / 4) / 32 ≤ (q : ℝ) := by
        have hu_eq : (diagSchedU p M : ℝ) = 16 * (q : ℝ) := by exact_mod_cast hq
        linarith [hu_gt]
      calc (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 256
          = (diagSchedR p M : ℝ) * ((n : ℝ) ^ (1 - alpha / 4) / 32) / 8 := by ring
        _ ≤ ((diagSchedR p M : ℝ) * (q : ℝ)) / 8 := by gcongr
        _ = (diagSchedR p M * q : ℝ) / 8 := by ring
        _ ≤ ((diagSchedR p M * q / 4 : ℕ) : ℝ) := hdiv4
    have hB0_plus1 : ((diagSchedB0 M : ℝ) + 1) / (diagSchedB0 M : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hB0_pos_R]
      linarith
    have ht1_bd : (K_sym : ℝ) * (p.C₂ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
          ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ)))) *
        (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
        (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 1024 := by
      have hcoef : (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0) * 1024 ≤ Kwork := by
        have h2p : (2 : ℝ) * (2 : ℝ) ^ p.D0 ≤ 2 * (2 : ℝ) ^ p.D0 + 3 := by linarith
        have h1' : (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0) ≤
            (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0 + 3) :=
          mul_le_mul_of_nonneg_left h2p (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right h1' (by norm_num)
      have hlg_nn : 0 ≤ Real.logb 2 (n : ℝ) + 2 :=
        add_nonneg (Real.logb_nonneg (by norm_num) hn1_real) (by norm_num)
      calc (K_sym : ℝ) * (p.C₂ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
              ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ)))) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym
          ≤ (K_sym : ℝ) * (((2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024)) *
              ((n : ℝ) ^ ((1 : ℝ) + p.nu) * ((diagSchedR p M : ℝ) * (2 * (n : ℝ) ^ (-beta))))) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym := by
              have hdiv : (diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ) ≤
                  (diagSchedR p M : ℝ) * (2 * (n : ℝ) ^ (-beta)) := by
                rw [div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_left hB0_inv hR_pos_R.le
              gcongr
        _ = (diagSchedR p M : ℝ) / 1024 * ((n : ℝ) ^ ((1 : ℝ) + p.nu - beta + beta / 1024) *
              (((K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0) * 1024) *
                (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by
              have hre : (n : ℝ) ^ (beta / 1024) *
                  ((n : ℝ) ^ ((1 : ℝ) + p.nu) * (n : ℝ) ^ (-beta)) =
                  (n : ℝ) ^ ((1 : ℝ) + p.nu - beta + beta / 1024) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
              calc _ = ((diagSchedR p M : ℝ) / 1024) *
                    (((n : ℝ) ^ (beta / 1024) *
                      ((n : ℝ) ^ ((1 : ℝ) + p.nu) * (n : ℝ) ^ (-beta))) *
                    (((K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0) * 1024) *
                      (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by ring
                _ = _ := by rw [hre]
        _ ≤ (diagSchedR p M : ℝ) / 1024 * ((n : ℝ) ^ ((1 : ℝ) + p.nu - beta + beta / 1024) *
              (Kwork * (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by gcongr
        _ ≤ (diagSchedR p M : ℝ) / 1024 * ((n : ℝ) ^ ((1 : ℝ) + p.nu - beta + beta / 1024) *
              (n : ℝ) ^ ((1 - alpha / 4) - (1 + p.nu - beta + beta / 1024))) := by gcongr
        _ = (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 1024 := by
            rw [← Real.rpow_add hn_pos,
              show (1 + p.nu - beta + beta / 1024) +
                ((1 - alpha / 4) - (1 + p.nu - beta + beta / 1024)) = 1 - alpha / 4 by ring]
            ring
    have ht2_bd : (K_sym : ℝ) * ((diagSchedR p M : ℝ) * (diagSchedA M : ℝ)) *
        (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
        (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 1024 := by
      have hcoef : (K_sym : ℝ) * 1024 ≤ Kwork := by
        have h1' : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ p.D0 + 3 := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ p.D0 := Real.rpow_nonneg (by norm_num) _
          linarith
        have h2' : (K_sym : ℝ) ≤ (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0 + 3) := by
          calc (K_sym : ℝ) = (K_sym : ℝ) * 1 := (mul_one _).symm
            _ ≤ (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0 + 3) :=
                mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right h2' (by norm_num)
      have hlg_nn : 0 ≤ Real.logb 2 (n : ℝ) + 2 :=
        add_nonneg (Real.logb_nonneg (by norm_num) hn1_real) (by norm_num)
      calc (K_sym : ℝ) * ((diagSchedR p M : ℝ) * (diagSchedA M : ℝ)) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym
          ≤ (K_sym : ℝ) * ((diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - beta / 2)) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym := by gcongr
        _ = (diagSchedR p M : ℝ) / 1024 * ((n : ℝ) ^ (1 - beta / 2) *
              (((K_sym : ℝ) * 1024) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by ring
        _ ≤ (diagSchedR p M : ℝ) / 1024 * ((n : ℝ) ^ (1 - beta / 2) *
              (Kwork * (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by gcongr
        _ ≤ (diagSchedR p M : ℝ) / 1024 * ((n : ℝ) ^ (1 - beta / 2) *
              (n : ℝ) ^ ((1 - alpha / 4) - (1 - beta / 2))) := by gcongr
        _ = (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 1024 := by
            rw [← Real.rpow_add hn_pos,
              show (1 - beta / 2) + ((1 - alpha / 4) - (1 - beta / 2)) = 1 - alpha / 4 by ring]
            ring
    have ht3_bd : (K_sym : ℝ) * ((2 : ℝ)⁻¹ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
          ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) * ((diagSchedB0 M : ℝ) + 1)) *
        (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
        (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 1024 := by
      have hcoef : (K_sym : ℝ) * 2 * 1024 ≤ Kwork := by
        have h1' : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ p.D0 + 3 := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ p.D0 := Real.rpow_nonneg (by norm_num) _
          linarith
        have h2' : (K_sym : ℝ) * 2 ≤ (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0 + 3) :=
          mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right h2' (by norm_num)
      have hB_eq : (diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ) * ((diagSchedB0 M : ℝ) + 1) ≤
          2 * (diagSchedR p M : ℝ) := by
        calc (diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ) * ((diagSchedB0 M : ℝ) + 1)
            = (diagSchedR p M : ℝ) * (((diagSchedB0 M : ℝ) + 1) / (diagSchedB0 M : ℝ)) := by ring
          _ ≤ (diagSchedR p M : ℝ) * 2 := mul_le_mul_of_nonneg_left hB0_plus1 hR_pos_R.le
          _ = 2 * (diagSchedR p M : ℝ) := by ring
      have hlg_nn : 0 ≤ Real.logb 2 (n : ℝ) + 2 :=
        add_nonneg (Real.logb_nonneg (by norm_num) hn1_real) (by norm_num)
      calc (K_sym : ℝ) * ((2 : ℝ)⁻¹ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
              ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) * ((diagSchedB0 M : ℝ) + 1)) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym
          = (K_sym : ℝ) * ((2 : ℝ)⁻¹ ^ diagSchedT p M * (n : ℝ) ^ ((1 : ℝ) + p.nu) *
              ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ) * ((diagSchedB0 M : ℝ) + 1))) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym := by ring
        _ ≤ (K_sym : ℝ) * ((n : ℝ) ^ (-alpha) * (n : ℝ) ^ ((1 : ℝ) + p.nu) *
              (2 * (diagSchedR p M : ℝ))) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym := by gcongr
        _ = (diagSchedR p M : ℝ) / 1024 * ((n : ℝ) ^ ((1 : ℝ) + p.nu - alpha) *
              (((K_sym : ℝ) * 2 * 1024) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by
              have hre3 : (n : ℝ) ^ (-alpha) * (n : ℝ) ^ ((1 : ℝ) + p.nu) =
                  (n : ℝ) ^ ((1 : ℝ) + p.nu - alpha) := by
                rw [← Real.rpow_add hn_pos]; congr 1; ring
              calc _ = ((diagSchedR p M : ℝ) / 1024) *
                    (((n : ℝ) ^ (-alpha) * (n : ℝ) ^ ((1 : ℝ) + p.nu)) *
                    (((K_sym : ℝ) * 2 * 1024) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by ring
                _ = _ := by rw [hre3]
        _ ≤ (diagSchedR p M : ℝ) / 1024 * ((n : ℝ) ^ ((1 : ℝ) + p.nu - alpha) *
              (Kwork * (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by gcongr
        _ ≤ (diagSchedR p M : ℝ) / 1024 * ((n : ℝ) ^ ((1 : ℝ) + p.nu - alpha) *
              (n : ℝ) ^ ((1 - alpha / 4) - (1 + p.nu - alpha))) := by gcongr
        _ = (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 1024 := by
            rw [← Real.rpow_add hn_pos,
              show (1 + p.nu - alpha) +
                ((1 - alpha / 4) - (1 + p.nu - alpha)) = 1 - alpha / 4 by ring]
            ring
    calc (K_sym : ℝ) *
          (p.C₂ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
              ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) +
            (diagSchedR p M : ℝ) * (diagSchedA M : ℝ) +
            (2 : ℝ)⁻¹ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
              ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) * ((diagSchedB0 M : ℝ) + 1)) *
          (Real.logb 2 (n : ℝ) + 2) ^ d_sym
        = (K_sym : ℝ) * (p.C₂ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
              ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ)))) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym +
          (K_sym : ℝ) * ((diagSchedR p M : ℝ) * (diagSchedA M : ℝ)) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym +
          (K_sym : ℝ) * ((2 : ℝ)⁻¹ ^ diagSchedT p M * ((n : ℝ) ^ ((1 : ℝ) + p.nu) *
              ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ))) * ((diagSchedB0 M : ℝ) + 1)) *
            (Real.logb 2 (n : ℝ) + 2) ^ d_sym := by ring
      _ ≤ (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 1024 +
          (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 1024 +
          (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 1024 := by linarith
      _ ≤ (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) / 256 := by
          have : 0 ≤ (diagSchedR p M : ℝ) * (n : ℝ) ^ (1 - alpha / 4) :=
            mul_nonneg hR_pos_R.le (Real.rpow_nonneg hn_pos.le _)
          linarith
      _ ≤ ((diagSchedR p M * (diagSchedU p M / 16) / 4 : ℕ) : ℝ) := hu_div_lb
  exact ⟨hRA_cap, hwork_cap⟩

private lemma diagSched_qk_bounds (p : CompressionBlockParams) (M n K_sym d_sym : ℕ)
    (sigma beta Kqk : ℝ)
    (hKqk : Kqk = 4 * (K_sym : ℝ) * ((2 : ℝ) ^ p.D0) ^ 2)
    (hn_pos : 0 < (n : ℝ)) (hn1_real : (1 : ℝ) ≤ (n : ℝ)) (hbeta_pos : 0 < beta)
    (hC2_pos : 0 < p.C₂) (hB0_le : (diagSchedB0 M : ℝ) ≤ (n : ℝ) ^ beta)
    (hC2t_le : p.C₂ ^ diagSchedT p M ≤ (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024))
    (hk_lb : (n : ℝ) ^ sigma ≤ 2 * (diagSchedK M : ℝ))
    (h9 : Kqk * (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤ (n : ℝ) ^ (sigma - (beta + beta / 512)))
    (h12 : (2 * Kqk) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤
      (n : ℝ) ^ (sigma - (2 * beta + beta / 512))) :
    ((K_sym : ℝ) * (p.C₂ ^ (2 * diagSchedT p M) * ((diagSchedB0 M : ℝ) + 1)) *
      (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤ (diagSchedK M : ℝ)) ∧
    ((K_sym : ℝ) * (p.C₂ ^ (2 * diagSchedT p M) * ((diagSchedB0 M : ℝ) + 1) ^ 2) *
      (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤ (diagSchedK M : ℝ)) := by
  have hC2_2t : p.C₂ ^ (2 * diagSchedT p M) ≤
      ((2 : ℝ) ^ p.D0) ^ 2 * (n : ℝ) ^ (beta / 512) :=
    diagSched_c2_2t p M n hC2_pos hn_pos hC2t_le
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ beta := Real.one_le_rpow hn1_real hbeta_pos.le
  have hB0p1 : (diagSchedB0 M : ℝ) + 1 ≤ 2 * (n : ℝ) ^ beta := by linarith [hB0_le]
  have hlg_nn : 0 ≤ Real.logb 2 (n : ℝ) + 2 :=
    add_nonneg (Real.logb_nonneg (by norm_num) hn1_real) (by norm_num)
  have hqk_cap : (K_sym : ℝ) * (p.C₂ ^ (2 * diagSchedT p M) * ((diagSchedB0 M : ℝ) + 1)) *
      (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤ (diagSchedK M : ℝ) := by
    calc (K_sym : ℝ) * (p.C₂ ^ (2 * diagSchedT p M) * ((diagSchedB0 M : ℝ) + 1)) *
          (Real.logb 2 (n : ℝ) + 2) ^ d_sym
        ≤ (K_sym : ℝ) * ((((2 : ℝ) ^ p.D0) ^ 2 * (n : ℝ) ^ (beta / 512)) *
            (2 * (n : ℝ) ^ beta)) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym := by gcongr
      _ = (1 / 2) * ((n : ℝ) ^ (beta + beta / 512) *
            (Kqk * (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by
            rw [hKqk, Real.rpow_add hn_pos]; ring
      _ ≤ (1 / 2) * ((n : ℝ) ^ (beta + beta / 512) *
            (n : ℝ) ^ (sigma - (beta + beta / 512))) := by gcongr
      _ = (1 / 2) * (n : ℝ) ^ sigma := by
            rw [← Real.rpow_add hn_pos,
              show (beta + beta / 512) + (sigma - (beta + beta / 512)) = sigma by ring]
      _ ≤ (diagSchedK M : ℝ) := by linarith
  have hB0p1_sq : ((diagSchedB0 M : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ (2 * beta) := by
    calc ((diagSchedB0 M : ℝ) + 1) ^ 2
        ≤ (2 * (n : ℝ) ^ beta) ^ 2 := pow_le_pow_left₀ (by positivity) hB0p1 2
      _ = 4 * ((n : ℝ) ^ beta) ^ 2 := by ring
      _ = 4 * (n : ℝ) ^ (2 * beta) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ beta) 2, ← Real.rpow_mul hn_pos.le]
          congr 2; push_cast; ring
  have hqk_sq_cap :
      (K_sym : ℝ) * (p.C₂ ^ (2 * diagSchedT p M) * ((diagSchedB0 M : ℝ) + 1) ^ 2) *
        (Real.logb 2 (n : ℝ) + 2) ^ d_sym ≤ (diagSchedK M : ℝ) := by
    calc (K_sym : ℝ) * (p.C₂ ^ (2 * diagSchedT p M) * ((diagSchedB0 M : ℝ) + 1) ^ 2) *
          (Real.logb 2 (n : ℝ) + 2) ^ d_sym
        ≤ (K_sym : ℝ) * ((((2 : ℝ) ^ p.D0) ^ 2 * (n : ℝ) ^ (beta / 512)) *
            (4 * (n : ℝ) ^ (2 * beta))) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym := by gcongr
      _ = (1 / 2) * ((n : ℝ) ^ (2 * beta + beta / 512) *
            ((2 * Kqk) * (Real.logb 2 (n : ℝ) + 2) ^ d_sym)) := by
            rw [hKqk, Real.rpow_add hn_pos]; ring
      _ ≤ (1 / 2) * ((n : ℝ) ^ (2 * beta + beta / 512) *
            (n : ℝ) ^ (sigma - (2 * beta + beta / 512))) := by gcongr
      _ = (1 / 2) * (n : ℝ) ^ sigma := by
            rw [← Real.rpow_add hn_pos,
              show (2 * beta + beta / 512) + (sigma - (2 * beta + beta / 512)) = sigma by ring]
      _ ≤ (diagSchedK M : ℝ) := by linarith
  exact ⟨hqk_cap, hqk_sq_cap⟩

private lemma diagSched_fit_pack (p : CompressionBlockParams) (M n : ℕ) (beta alpha : ℝ)
    (hn_eq : M / 2 = n) (hb0_le_D0 : (p.b₀ : ℝ) ≤ p.D0) (hbeta_pos : 0 < beta)
    (halpha_pos : 0 < alpha) (hD0_ge : 1 ≤ p.D0) (hD0a : p.D0 * alpha = beta / 1024)
    (hn64 : 64 ≤ n) (hn_pos : 0 < (n : ℝ)) (hn1_real : (1 : ℝ) ≤ (n : ℝ))
    (hlog_nn : 0 ≤ Real.logb 2 (n : ℝ))
    (hB0_le : (diagSchedB0 M : ℝ) ≤ (n : ℝ) ^ beta)
    (hA_le : (diagSchedA M : ℝ) ≤ (n : ℝ) ^ (1 - beta / 2))
    (hu_le : (diagSchedU p M : ℝ) ≤ (n : ℝ) ^ (1 - alpha / 4))
    (hu_gt : (n : ℝ) ^ (1 - alpha / 4) < 2 * (diagSchedU p M : ℝ))
    (ht_le : (diagSchedT p M : ℝ) ≤ alpha * Real.logb 2 (n : ℝ) + 1)
    (hn1 : (512 : ℝ) * (Real.logb 2 (n : ℝ) + 2) ^ 1 ≤ (n : ℝ) ^ (1 : ℝ))
    (hn2 : ((2 : ℝ) ^ p.D0) * (Real.logb 2 (n : ℝ) + 2) ^ 0 ≤
      (n : ℝ) ^ ((1 : ℝ) - (beta + beta / 1024)))
    (hn3 : (32 : ℝ) * (Real.logb 2 (n : ℝ) + 2) ^ 0 ≤
      (n : ℝ) ^ ((1 - alpha / 4) - (1 - beta / 2)))
    (hn4 : (256 * 256 * 200 : ℝ) * (Real.logb 2 (n : ℝ) + 2) ^ 5 ≤ (n : ℝ) ^ (alpha / 4)) :
    (Nat.clog 2 (n + 2) : ℝ) ≤ Real.logb 2 (n : ℝ) + 2 ∧
    0 < diagSchedW M ∧ 4 * diagSchedW M ≤ n ∧ diagSchedR p M ≤ n ∧
    diagSchedA M ≤ n ∧ diagSchedU p M ≤ n ∧ 16 ≤ diagSchedU p M ∧
    diagSchedA M ≤ diagSchedU p M / 16 ∧ 1 ≤ diagSchedL p M ∧
    (4 + diagSchedA M) * diagSchedW M + 4 * diagSchedL p M * diagSchedU p M *
      (31 + 5 * Compression.bitonicLayerCount (diagSchedL p M)) * diagSchedW M ≤ n := by
  have hlog_n2 : (Nat.clog 2 (n + 2) : ℝ) ≤ Real.logb 2 (n : ℝ) + 2 := by
    have hlog2 : Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
      have hle : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : n + 2 ≤ 2 * n := by omega
        exact_mod_cast this
      calc Real.logb 2 ((n + 2 : ℕ) : ℝ)
          ≤ Real.logb 2 (2 * (n : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        _ = 1 + Real.logb 2 (n : ℝ) := by
            rw [Real.logb_mul (by norm_num) hn_pos.ne', Real.logb_self_eq_one (by norm_num)]
        _ = Real.logb 2 (n : ℝ) + 1 := by ring
    have hclog : (Nat.clog 2 (n + 2) : ℝ) < Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1 := by
      have hpow : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 :=
        Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n + 2)
      have hpowR : (2 : ℝ) ^ ((Nat.clog 2 (n + 2) - 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast hpow
      have hlog_gt : ((Nat.clog 2 (n + 2) - 1 : ℕ) : ℝ) < Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
        calc ((Nat.clog 2 (n + 2) - 1 : ℕ) : ℝ)
            = Real.logb 2 ((2 : ℝ) ^ ((Nat.clog 2 (n + 2) - 1 : ℕ) : ℝ)) := by
              rw [Real.logb_rpow (by norm_num) (by norm_num)]
          _ < Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
              Real.logb_lt_logb (by norm_num) (by positivity) hpowR
      have hpos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
      have hsub : (Nat.clog 2 (n + 2) : ℝ) = ((Nat.clog 2 (n + 2) - 1 : ℕ) : ℝ) + 1 := by
        have : Nat.clog 2 (n + 2) = (Nat.clog 2 (n + 2) - 1) + 1 := by omega
        exact_mod_cast this
      linarith
    linarith
  have hW_eq : diagSchedW M = 64 * Nat.clog 2 (n + 2) := by
    unfold diagSchedW; rw [hn_eq]
  have hw_pos : 0 < diagSchedW M := by
    rw [hW_eq]
    exact Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega))
  have h4w : 4 * diagSchedW M ≤ n := by
    have h4R : (4 * diagSchedW M : ℝ) ≤ 512 * (Real.logb 2 (n : ℝ) + 2) ^ 1 := by
      rw [hW_eq]; push_cast; nlinarith
    have hbd := le_trans h4R hn1
    rw [Real.rpow_one] at hbd
    exact_mod_cast hbd
  have hb0t_le : ((2 ^ (p.b₀ * diagSchedT p M) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024) := by
    have hpow : ((p.b₀ * diagSchedT p M : ℕ) : ℝ) ≤ p.D0 + (beta / 1024) * Real.logb 2 (n : ℝ) := by
      have hm1 : (p.b₀ : ℝ) * (diagSchedT p M : ℝ) ≤ p.D0 * (alpha * Real.logb 2 (n : ℝ) + 1) :=
        mul_le_mul hb0_le_D0 ht_le (by positivity) (by linarith)
      calc ((p.b₀ * diagSchedT p M : ℕ) : ℝ)
          = (p.b₀ : ℝ) * (diagSchedT p M : ℝ) := by push_cast; ring
        _ ≤ p.D0 * (alpha * Real.logb 2 (n : ℝ) + 1) := hm1
        _ = p.D0 + (p.D0 * alpha) * Real.logb 2 (n : ℝ) := by ring
        _ = p.D0 + (beta / 1024) * Real.logb 2 (n : ℝ) := by rw [hD0a]
    calc ((2 ^ (p.b₀ * diagSchedT p M) : ℕ) : ℝ)
        = (2 : ℝ) ^ ((p.b₀ * diagSchedT p M : ℕ) : ℝ) := by norm_cast
      _ ≤ (2 : ℝ) ^ (p.D0 + (beta / 1024) * Real.logb 2 (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow
      _ = (2 : ℝ) ^ p.D0 * (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * (beta / 1024)) := by
          rw [Real.rpow_add (by norm_num), mul_comm (beta / 1024)]
      _ = (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  have hR_le : (diagSchedR p M : ℝ) ≤ (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta + beta / 1024) := by
    dsimp only [diagSchedR]; rw [Nat.cast_mul]
    calc (diagSchedB0 M : ℝ) * ((2 ^ (p.b₀ * diagSchedT p M) : ℕ) : ℝ)
        ≤ (n : ℝ) ^ beta * ((2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024)) :=
          mul_le_mul hB0_le hb0t_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ p.D0 * ((n : ℝ) ^ beta * (n : ℝ) ^ (beta / 1024)) := by ring
      _ = (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta + beta / 1024) := by rw [← Real.rpow_add hn_pos]
  have hRn : diagSchedR p M ≤ n := by
    rw [pow_zero, mul_one] at hn2
    have h2 : (diagSchedR p M : ℝ) ≤ (n : ℝ) := by
      calc (diagSchedR p M : ℝ) ≤ (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta + beta / 1024) := hR_le
        _ ≤ (n : ℝ) ^ ((1 : ℝ) - (beta + beta / 1024)) * (n : ℝ) ^ (beta + beta / 1024) :=
            mul_le_mul_of_nonneg_right hn2 (by positivity)
        _ = (n : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hn_pos,
              show ((1 : ℝ) - (beta + beta / 1024)) + (beta + beta / 1024) = 1 by ring]
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast h2
  have hAn : diagSchedA M ≤ n := by
    have h1 : (n : ℝ) ^ (1 - beta / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1_real (by linarith)
    rw [Real.rpow_one] at h1
    exact_mod_cast le_trans hA_le h1
  have hun : diagSchedU p M ≤ n := by
    have h1 : (n : ℝ) ^ (1 - alpha / 4) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1_real (by linarith)
    rw [Real.rpow_one] at h1
    exact_mod_cast le_trans hu_le h1
  have hAu_16 : 16 * diagSchedA M ≤ diagSchedU p M := by
    rw [pow_zero, mul_one] at hn3
    have h2 : (16 * diagSchedA M : ℝ) ≤ (diagSchedU p M : ℝ) := by
      calc (16 * diagSchedA M : ℝ)
          = 16 * (diagSchedA M : ℝ) := rfl
        _ ≤ 16 * (n : ℝ) ^ (1 - beta / 2) := mul_le_mul_of_nonneg_left hA_le (by norm_num)
        _ = (1 / 2) * (32 * (n : ℝ) ^ (1 - beta / 2)) := by ring
        _ ≤ (1 / 2) * ((n : ℝ) ^ ((1 - alpha / 4) - (1 - beta / 2)) * (n : ℝ) ^ (1 - beta / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn3 (by positivity)) (by norm_num)
        _ = (1 / 2) * (n : ℝ) ^ (1 - alpha / 4) := by
            rw [← Real.rpow_add hn_pos,
              show ((1 - alpha / 4) - (1 - beta / 2)) + (1 - beta / 2) = 1 - alpha / 4 by ring]
        _ ≤ (diagSchedU p M : ℝ) := by linarith [hu_gt]
    exact_mod_cast h2
  have hu16 : 16 ≤ diagSchedU p M := by
    have : 1 ≤ diagSchedA M := Nat.one_le_two_pow
    omega
  have hAu : diagSchedA M ≤ diagSchedU p M / 16 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hL_pos : 1 ≤ diagSchedL p M := by
    have hu4 : 4 ≤ Nat.clog 2 (diagSchedU p M) :=
      le_trans (by decide : 4 ≤ Nat.clog 2 16) (Nat.clog_mono_right 2 hu16)
    unfold diagSchedL; omega
  have hL_le : diagSchedL p M ≤ 2 * Nat.clog 2 (n + 2) := by
    unfold diagSchedL
    have h1 : Nat.clog 2 (diagSchedR p M) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    have h2 : Nat.clog 2 (diagSchedU p M) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    omega
  have hfit : (4 + diagSchedA M) * diagSchedW M +
      4 * diagSchedL p M * diagSchedU p M *
        (31 + 5 * Compression.bitonicLayerCount (diagSchedL p M)) * diagSchedW M ≤ n := by
    have hL_R : (diagSchedL p M : ℝ) ≤ 2 * (Real.logb 2 (n : ℝ) + 2) := by
      have : (diagSchedL p M : ℝ) ≤ 2 * (Nat.clog 2 (n + 2) : ℝ) := by exact_mod_cast hL_le
      linarith [hlog_n2]
    have hbit_le : (Compression.bitonicLayerCount (diagSchedL p M) : ℝ) ≤
        4 * (Real.logb 2 (n : ℝ) + 2) ^ 2 := by
      have hbcR : (Compression.bitonicLayerCount (diagSchedL p M) : ℝ) ≤
          (diagSchedL p M : ℝ) ^ 2 := by exact_mod_cast bitonicLayerCount_le_sq hL_pos
      calc (Compression.bitonicLayerCount (diagSchedL p M) : ℝ)
          ≤ (diagSchedL p M : ℝ) ^ 2 := hbcR
        _ ≤ (2 * (Real.logb 2 (n : ℝ) + 2)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hL_R 2
        _ = 4 * (Real.logb 2 (n : ℝ) + 2) ^ 2 := by ring
    have hw_R : (diagSchedW M : ℝ) ≤ 64 * (Real.logb 2 (n : ℝ) + 2) := by
      rw [hW_eq]; push_cast; linarith [hlog_n2]
    have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) + 2 := by linarith
    have hbd : ((4 + diagSchedA M) * diagSchedW M +
        4 * diagSchedL p M * diagSchedU p M *
          (31 + 5 * Compression.bitonicLayerCount (diagSchedL p M)) * diagSchedW M : ℝ) ≤
        (n : ℝ) := by
      refine diagSched_hfit_real (le_trans hAu (Nat.div_le_self _ _)) Nat.one_le_two_pow
        hL_R hw_R hbit_le hlog_ge2 hu_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) hn4 ?_
      rw [← Real.rpow_add hn_pos, show (1 - alpha / 4) + alpha / 4 = (1 : ℝ) by ring, Real.rpow_one]
    exact_mod_cast hbd
  exact ⟨hlog_n2, hw_pos, h4w, hRn, hAn, hun, hu16, hAu, hL_pos, hfit⟩

private lemma diagSched_qk_exp (n K_sym d_sym M : ℕ) (sigma : ℝ)
    (hn1_real : (1 : ℝ) ≤ (n : ℝ)) (hlog_nn : 0 ≤ Real.logb 2 (n : ℝ))
    (hk_lb : (n : ℝ) ^ sigma ≤ 2 * (diagSchedK M : ℝ))
    (h10 : (2 * (Real.logb 2 ((K_sym : ℝ) + 1) + (d_sym : ℝ) + 1)) *
      (Real.logb 2 (n : ℝ) + 2) ^ 1 ≤ (n : ℝ) ^ sigma) :
    (K_sym : ℝ) * (n : ℝ) ^ d_sym ≤ (2 : ℝ) ^ diagSchedK M := by
  rw [pow_one] at h10
  have hK_le : Real.logb 2 ((K_sym : ℝ) * (n : ℝ) ^ d_sym + 1) ≤ (diagSchedK M : ℝ) := by
    have harg_le : (K_sym : ℝ) * (n : ℝ) ^ d_sym + 1 ≤
        ((K_sym : ℝ) + 1) * (n : ℝ) ^ (d_sym + 1) := by
      have hn_p : (1 : ℝ) ≤ (n : ℝ) ^ d_sym := one_le_pow₀ hn1_real
      have hn_p1 : (n : ℝ) ^ d_sym ≤ (n : ℝ) ^ (d_sym + 1) :=
        pow_le_pow_right₀ hn1_real (Nat.le_succ _)
      calc (K_sym : ℝ) * (n : ℝ) ^ d_sym + 1
          ≤ (K_sym : ℝ) * (n : ℝ) ^ (d_sym + 1) + (n : ℝ) ^ (d_sym + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hn_p1 (Nat.cast_nonneg _)) (le_trans hn_p hn_p1)
        _ = ((K_sym : ℝ) + 1) * (n : ℝ) ^ (d_sym + 1) := by ring
    have hlog_bd : Real.logb 2 ((K_sym : ℝ) * (n : ℝ) ^ d_sym + 1) ≤
        Real.logb 2 ((K_sym : ℝ) + 1) + ((d_sym : ℝ) + 1) * Real.logb 2 (n : ℝ) := by
      calc Real.logb 2 ((K_sym : ℝ) * (n : ℝ) ^ d_sym + 1)
          ≤ Real.logb 2 (((K_sym : ℝ) + 1) * (n : ℝ) ^ (d_sym + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) harg_le
        _ = Real.logb 2 ((K_sym : ℝ) + 1) + Real.logb 2 ((n : ℝ) ^ (d_sym + 1)) :=
            Real.logb_mul (by positivity) (by positivity)
        _ = Real.logb 2 ((K_sym : ℝ) + 1) + ((d_sym + 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) := by
            rw [Real.logb_pow]
        _ = Real.logb 2 ((K_sym : ℝ) + 1) + ((d_sym : ℝ) + 1) * Real.logb 2 (n : ℝ) := by
            push_cast; ring
    have hlin : Real.logb 2 ((K_sym : ℝ) + 1) + ((d_sym : ℝ) + 1) * Real.logb 2 (n : ℝ) ≤
        (1 / 2) * (2 * (Real.logb 2 ((K_sym : ℝ) + 1) + (d_sym : ℝ) + 1) *
          (Real.logb 2 (n : ℝ) + 2)) := by
      have hpos1 : 0 ≤ Real.logb 2 ((K_sym : ℝ) + 1) :=
        Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ (K_sym : ℝ) by positivity])
      nlinarith [hlog_nn]
    calc Real.logb 2 ((K_sym : ℝ) * (n : ℝ) ^ d_sym + 1)
        ≤ (1 / 2) * (2 * (Real.logb 2 ((K_sym : ℝ) + 1) + (d_sym : ℝ) + 1) *
            (Real.logb 2 (n : ℝ) + 2)) := le_trans hlog_bd hlin
      _ ≤ (1 / 2) * (n : ℝ) ^ sigma := by linarith
      _ ≤ (diagSchedK M : ℝ) := by linarith
  calc (K_sym : ℝ) * (n : ℝ) ^ d_sym
      ≤ (K_sym : ℝ) * (n : ℝ) ^ d_sym + 1 := by linarith
    _ = (2 : ℝ) ^ Real.logb 2 ((K_sym : ℝ) * (n : ℝ) ^ d_sym + 1) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ (diagSchedK M : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
    _ = (2 : ℝ) ^ diagSchedK M := by norm_cast

/-- Asymptotic existence of `DiagScheduleBounds` for all sufficiently large `M ≥ M₀`
when `p.C₂ ≤ (2 : ℝ) ^ p.D0`. -/
theorem diagSchedule_asymptotic_bounds (p : CompressionBlockParams)
    (hC2 : p.C₂ ≤ (2 : ℝ) ^ p.D0) (K_sym d_sym : ℕ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, DiagScheduleBounds p M K_sym d_sym := by
  have hs := diag_exponent_schedule_concrete p
  dsimp only at hs
  obtain ⟨hnu_beta, h4beta_sigma, hterm1, hterm2, hterm3⟩ := hs
  set sigma : ℝ := 1 / 200
  set beta : ℝ := sigma / 32
  set alpha : ℝ := beta / (1024 * p.D0)
  have hD0_ge : 1 ≤ p.D0 := p.one_le_D0
  have hb0_le_D0 : (p.b₀ : ℝ) ≤ p.D0 := le_max_left _ _
  have hsigma_pos : 0 < sigma := by norm_num [sigma]
  have hbeta_pos : 0 < beta := by norm_num [beta, sigma]
  have halpha_pos : 0 < alpha := by positivity
  have hbeta_lt1 : beta < 1 := by norm_num [beta, sigma]
  have halpha_le : alpha ≤ beta / 1024 := by
    have : (1024 * p.D0) ≥ 1024 := by linarith
    exact div_le_div_of_nonneg_left hbeta_pos.le (by positivity) this
  have halpha_lt1 : alpha < 1 := by linarith
  have hD0a : p.D0 * alpha = beta / 1024 := by
    have hD0_ne : p.D0 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hD0_ge)
    unfold alpha; field_simp [hD0_ne]
  have h1mb_nn : 0 ≤ 1 - beta / 2 := by linarith
  have h1ma_nn : 0 ≤ 1 - alpha / 4 := by linarith
  have hC2_pos : 0 < p.C₂ := lt_of_lt_of_le (by norm_num) p.hC₂
  -- Exponent margins for eventual_const_mul_logb_pow_le_rpow
  have hd_4w : 0 < (1 : ℝ) := by norm_num
  have hd_R : 0 < (1 : ℝ) - (beta + beta / 1024) := by norm_num [beta, sigma]
  have hd_Au : 0 < (1 - alpha / 4) - (1 - beta / 2) := by linarith
  have hd_fit : 0 < alpha / 4 := by positivity
  have hd_RA : 0 < (1 + beta / 2) - (1 + p.nu) := by
    have : p.nu = alpha / 4 := rfl
    linarith
  have hd_t1 : 0 < (1 - alpha / 4) - (1 + p.nu - beta + beta / 1024) := by
    have : p.nu = alpha / 4 := rfl
    linarith
  have hd_t3 : 0 < (1 - alpha / 4) - (1 + p.nu - alpha) := by
    have : p.nu = alpha / 4 := rfl
    linarith
  have hd_qk : 0 < sigma - (beta + beta / 512) := by
    have : beta / 512 ≤ beta := by linarith
    linarith
  have hd_qk_sq : 0 < sigma - (2 * beta + beta / 512) := by norm_num [beta, sigma]
  obtain ⟨n1, _, hn1⟩ := eventual_const_mul_logb_pow_le_rpow (512 : ℝ) (by norm_num) 1 hd_4w
  obtain ⟨n2, _, hn2⟩ :=
    eventual_const_mul_logb_pow_le_rpow ((2 : ℝ) ^ p.D0) (by positivity) 0 hd_R
  obtain ⟨n3, _, hn3⟩ :=
    eventual_const_mul_logb_pow_le_rpow (32 : ℝ) (by norm_num) 0 hd_Au
  obtain ⟨n4, _, hn4⟩ :=
    eventual_const_mul_logb_pow_le_rpow (256 * 256 * 200 : ℝ) (by norm_num) 5 hd_fit
  obtain ⟨n5, _, hn5⟩ :=
    eventual_const_mul_logb_pow_le_rpow (4 * (K_sym : ℝ)) (by positivity) d_sym hd_RA
  let Kwork : ℝ := (K_sym : ℝ) * (2 * (2 : ℝ) ^ p.D0 + 3) * 1024
  obtain ⟨n6, _, hn6⟩ :=
    eventual_const_mul_logb_pow_le_rpow Kwork (by positivity) d_sym hd_t1
  obtain ⟨n7, _, hn7⟩ :=
    eventual_const_mul_logb_pow_le_rpow Kwork (by positivity) d_sym hd_t3
  obtain ⟨n8, _, hn8⟩ :=
    eventual_const_mul_logb_pow_le_rpow Kwork (by positivity) d_sym hd_Au
  let Kqk : ℝ := 4 * (K_sym : ℝ) * ((2 : ℝ) ^ p.D0) ^ 2
  obtain ⟨n9, _, hn9⟩ :=
    eventual_const_mul_logb_pow_le_rpow Kqk (by positivity) d_sym hd_qk
  have hlogK_nn : 0 ≤ Real.logb 2 ((K_sym : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K_sym])
  have hKlog_nn : 0 ≤ 2 * (Real.logb 2 ((K_sym : ℝ) + 1) + (d_sym : ℝ) + 1) := by positivity
  obtain ⟨n10, _, hn10⟩ := eventual_const_mul_logb_pow_le_rpow
    (2 * (Real.logb 2 ((K_sym : ℝ) + 1) + (d_sym : ℝ) + 1)) hKlog_nn 1 hsigma_pos
  obtain ⟨n11, _, hn11⟩ :=
    eventual_const_mul_logb_pow_le_rpow (4 : ℝ) (by norm_num) 0 hsigma_pos
  obtain ⟨n12, _, hn12⟩ :=
    eventual_const_mul_logb_pow_le_rpow (2 * Kqk) (by positivity) d_sym hd_qk_sq
  let N0_base : ℕ := max 64 (max (2 ^ 200) (max n1 (max n2 (max n3 (max n4
    (max n5 (max n6 (max n7 (max n8 (max n9 (max n10 n11)))))))))))
  let N0 : ℕ := max n12 N0_base
  refine ⟨2 * N0, fun M hM => ?_⟩
  have hn_all : N0 ≤ M / 2 := by omega
  set n : ℕ := M / 2
  have hrest12 : n12 ≤ n := le_trans (le_max_left _ _) hn_all
  have hn_ge : N0_base ≤ n := le_trans (le_max_right _ _) hn_all
  have hn64 : 64 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hM_200 : 2 ^ 200 ≤ M := by
    have : 2 ^ 200 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge)
    omega
  have hrest1 : n1 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge))
  have hrest2 : n2 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))
  have hrest3 : n3 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hn_ge))))
  have hrest4 : n4 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))))
  have hrest5 : n5 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hn_ge))))))
  have hrest6 : n6 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))))))
  have hrest7 : n7 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hn_ge))))))))
  have hrest8 : n8 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))))))))
  have hrest9 : n9 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) hn_ge))))))))))
  have hrest10 : n10 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))))))))))
  have hrest11 : n11 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))))))))))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hB0_pos : 1 ≤ diagSchedB0 M := Nat.one_le_two_pow
  have ht_pos : 1 ≤ diagSchedT p M := le_max_left _ _
  have hB0_le : (diagSchedB0 M : ℝ) ≤ (n : ℝ) ^ beta :=
    two_pow_floor_mul_logb_le (by omega) hbeta_pos.le
  have hB0_gt : (n : ℝ) ^ beta < 2 * (diagSchedB0 M : ℝ) :=
    rpow_lt_two_mul_two_pow_floor_mul_logb (by omega) hbeta_pos.le
  have hA_le : (diagSchedA M : ℝ) ≤ (n : ℝ) ^ (1 - beta / 2) :=
    two_pow_floor_mul_logb_le (by omega) h1mb_nn
  have hA_gt : (n : ℝ) ^ (1 - beta / 2) < 2 * (diagSchedA M : ℝ) :=
    rpow_lt_two_mul_two_pow_floor_mul_logb (by omega) h1mb_nn
  have hu_le : (diagSchedU p M : ℝ) ≤ (n : ℝ) ^ (1 - alpha / 4) :=
    two_pow_floor_mul_logb_le (by omega) h1ma_nn
  have hu_gt : (n : ℝ) ^ (1 - alpha / 4) < 2 * (diagSchedU p M : ℝ) :=
    rpow_lt_two_mul_two_pow_floor_mul_logb (by omega) h1ma_nn
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn1_real
  have ht_le : (diagSchedT p M : ℝ) ≤ alpha * Real.logb 2 (n : ℝ) + 1 := by
    unfold diagSchedT
    have hal : 0 ≤ alpha * Real.logb 2 (n : ℝ) := mul_nonneg halpha_pos.le hlog_nn
    have hce : (Nat.ceil (alpha * Real.logb 2 (n : ℝ)) : ℝ) <
        alpha * Real.logb 2 (n : ℝ) + 1 := Nat.ceil_lt_add_one hal
    dsimp only [diagSchedT]
    push_cast
    exact max_le (by linarith) hce.le
  have ht_ge : alpha * Real.logb 2 (n : ℝ) ≤ (diagSchedT p M : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  obtain ⟨_, hw_pos, h4w, hRn, hAn, hun, hu16, hAu, hL_pos, hfit⟩ :=
    diagSched_fit_pack p M n beta alpha rfl hb0_le_D0 hbeta_pos halpha_pos hD0_ge hD0a hn64
      hn_pos hn1_real hlog_nn hB0_le hA_le hu_le hu_gt ht_le
      (hn1 n hrest1) (hn2 n hrest2) (hn3 n hrest3) (hn4 n hrest4)
  have hR_pow : isPow2Bool (diagSchedR p M) = true := by
    unfold diagSchedR diagSchedB0; rw [← pow_add]; exact two_pow_isPow2Bool _
  have hA_pow : isPow2Bool (diagSchedA M) = true := two_pow_isPow2Bool _
  have hu_pow : isPow2Bool (diagSchedU p M) = true := two_pow_isPow2Bool _
  -- Remaining asymptotic inequalities: hRA_cap, hwork_cap, hqk_cap, hqk_exp, hRu_w
  have hC2t_le : p.C₂ ^ diagSchedT p M ≤ (2 : ℝ) ^ p.D0 * (n : ℝ) ^ (beta / 1024) :=
    diagSched_c2t_le p M n hC2_pos hC2 hD0_ge hn_pos hD0a ht_le
  have htwo_inv_t : (2 : ℝ)⁻¹ ^ diagSchedT p M ≤ (n : ℝ) ^ (-alpha) :=
    diagSched_two_inv_t p M n hn_pos ht_ge
  obtain ⟨hRA_cap, hwork_cap⟩ :=
    diagSched_work_bounds p M n K_sym d_sym hD0_ge hbeta_lt1.le halpha_le
      hn_pos hn1_real (le_trans (by decide : 256 ^ 2 ≤ 2 ^ 200) (by omega))
      hB0_pos hB0_gt hA_le hA_gt hu_gt hu16 hC2t_le htwo_inv_t
      (hn5 n hrest5) (hn6 n hrest6) (hn7 n hrest7) (hn8 n hrest8)
  have hk_lb : (n : ℝ) ^ sigma ≤ 2 * (diagSchedK M : ℝ) := diagSchedK_lower hM_200
  obtain ⟨hqk_cap, hqk_sq_cap⟩ :=
    diagSched_qk_bounds p M n K_sym d_sym sigma beta Kqk rfl
      hn_pos hn1_real hbeta_pos hC2_pos hB0_le hC2t_le hk_lb (hn9 n hrest9) (hn12 n hrest12)
  have hqk_exp : (K_sym : ℝ) * (n : ℝ) ^ d_sym ≤ (2 : ℝ) ^ diagSchedK M :=
    diagSched_qk_exp n K_sym d_sym M sigma hn1_real hlog_nn hk_lb (hn10 n hrest10)
  have hRu_w : diagSchedR p M * diagSchedU p M * diagSchedW M < 2 ^ (diagSchedW M - 1) := by
    have hn_lt : n < 2 ^ Nat.clog 2 (n + 2) := by
      have : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) _
      omega
    have hW_eq : diagSchedW M = 64 * Nat.clog 2 (n + 2) := rfl
    have hw_lt : diagSchedW M < 2 ^ (6 + Nat.clog 2 (n + 2)) := by
      have hc_lt : Nat.clog 2 (n + 2) < 2 ^ Nat.clog 2 (n + 2) :=
        Nat.lt_two_pow_self
      calc diagSchedW M
          = 64 * Nat.clog 2 (n + 2) := hW_eq
        _ < 64 * 2 ^ Nat.clog 2 (n + 2) := Nat.mul_lt_mul_of_pos_left hc_lt (by decide)
        _ = 2 ^ (6 + Nat.clog 2 (n + 2)) := by
            rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add]
    have hpow_le : 3 * Nat.clog 2 (n + 2) + 6 ≤ diagSchedW M - 1 := by
      have hclog : 6 ≤ Nat.clog 2 (n + 2) :=
        le_trans (by decide : 6 ≤ Nat.clog 2 66) (Nat.clog_mono_right 2 (by omega))
      rw [hW_eq]
      omega
    calc diagSchedR p M * diagSchedU p M * diagSchedW M
        ≤ n * n * diagSchedW M := by gcongr
      _ < 2 ^ Nat.clog 2 (n + 2) * 2 ^ Nat.clog 2 (n + 2) * 2 ^ (6 + Nat.clog 2 (n + 2)) := by
          exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hn_lt hn_lt) hw_lt
      _ = 2 ^ (3 * Nat.clog 2 (n + 2) + 6) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (diagSchedW M - 1) := Nat.pow_le_pow_right (by decide) hpow_le
  have h2u16_w : 2 * (diagSchedU p M / 16) < 2 ^ diagSchedW M := by
    have h1 : 2 * (diagSchedU p M / 16) ≤ diagSchedU p M := by omega
    have h2 : diagSchedU p M ≤ diagSchedR p M * diagSchedU p M * diagSchedW M := by
      have hR1 : 1 ≤ diagSchedR p M := by
        unfold diagSchedR; exact Nat.mul_pos hB0_pos Nat.one_le_two_pow
      calc diagSchedU p M = 1 * diagSchedU p M * 1 := by ring
        _ ≤ diagSchedR p M * diagSchedU p M * diagSchedW M :=
            Nat.mul_le_mul (Nat.mul_le_mul hR1 le_rfl) hw_pos
    have h3 : 2 ^ (diagSchedW M - 1) ≤ 2 ^ diagSchedW M :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    omega
  have hRu_lt_w : diagSchedR p M * diagSchedU p M < 2 ^ diagSchedW M := by
    have h1 : diagSchedR p M * diagSchedU p M ≤ diagSchedR p M * diagSchedU p M * diagSchedW M :=
      Nat.le_mul_of_pos_right _ hw_pos
    have h2 : 2 ^ (diagSchedW M - 1) ≤ 2 ^ diagSchedW M :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    omega
  have hk2 : 2 ≤ diagSchedK M := by
    have h11 := hn11 n hrest11
    rw [pow_zero, mul_one] at h11
    have : (4 : ℝ) ≤ 2 * (diagSchedK M : ℝ) := le_trans h11 hk_lb
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (diagSchedK M : ℝ))
  exact ⟨hn64, hw_pos, h4w, hB0_pos, ht_pos, hR_pow, hA_pow, hu_pow, hRn, hAn, hun, hu16,
    hAu, hL_pos, hfit, hRA_cap, hwork_cap, hqk_cap, hqk_sq_cap, hqk_exp, hRu_w, h2u16_w,
    hRu_lt_w, hk2⟩

/-!
## Part 4B: Bundled Three-Valent Paired-Trace Circuit Network (`proof.md §Diag 3`)
-/

private lemma diagMaskList_getD_pos_and_lt {L m : ℕ} (hL : 1 ≤ L) (hm : m < 2 * L - 1) :
    let mask := (diagMaskList L).getD m 0
    0 < mask ∧ mask < 2 ^ L := by
  intro mask
  have hmem : mask ∈ diagMaskList L := by
    have hm_len : m < (diagMaskList L).length := by rw [diagMaskList_length hL]; exact hm
    dsimp only [mask]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
    exact List.getElem_mem hm_len
  unfold diagMaskList at hmem
  rw [List.mem_append, List.mem_map, List.mem_map] at hmem
  rcases hmem with ⟨j, hj, hmask⟩ | ⟨j, hj, hmask⟩
  · rw [← hmask]; rw [List.mem_range] at hj
    exact ⟨Nat.two_pow_pos j, Nat.pow_lt_pow_right (by decide) hj⟩
  · rw [← hmask]
    have hj_range : j ∈ List.range L := List.mem_of_mem_tail hj
    rw [List.mem_range] at hj_range
    have hj_nz : j ≠ 0 := by
      have htail : j ∈ (List.range L).tail := hj
      rw [show L = (L - 1) + 1 by omega, List.range_succ_eq_map, List.tail_cons,
        List.mem_map] at htail
      rcases htail with ⟨j', _, hj'⟩
      omega
    have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_nz
    have hpow_ge2 : 2 ≤ 2 ^ (j + 1) := by
      have : 1 + 1 ≤ j + 1 := by omega
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_le : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Decoded role of an input bit `k : Fin n` inside the paired trace segment of `pairedInput`. -/
inductive TraceSlotKind (u rowWords w L : ℕ) : Type
  | local0 (j : Fin u) (d : Fin rowWords) (b : Fin w)
  | local1 (j : Fin u) (d : Fin rowWords) (b : Fin w)
  | commSend (j : Fin u) (m : Fin (2 * L - 1)) (d : Fin rowWords) (b : Fin w)
  | commRecv (j : Fin u) (m : Fin (2 * L - 1)) (d : Fin rowWords) (b : Fin w)
  deriving DecidableEq

/-- Bit offset in `[0, n)` for `(j, slot, d, b)` inside `pairedInput`. -/
def traceInputBitIdx (w A _u L j slot d b : ℕ) : ℕ :=
  (4 + A) * w + ((j * (4 * L) + slot) * (31 + 5 * Compression.bitonicLayerCount L) + d) * w + b

lemma traceInputBitIdx_lt {n w A u L j slot d b : ℕ}
    (_hL : 1 ≤ L) (hfit : (4 + A) * w +
      4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (hj : j < u) (hslot : slot < 4 * L)
    (hd : d < 31 + 5 * Compression.bitonicLayerCount L) (hb : b < w) :
    traceInputBitIdx w A u L j slot d b < n := by
  unfold traceInputBitIdx
  set rowWords := 31 + 5 * Compression.bitonicLayerCount L
  have h1 : j * (4 * L) + slot + 1 ≤ u * (4 * L) := by
    have : j * (4 * L) + slot + 1 ≤ (j + 1) * (4 * L) := by
      rw [Nat.add_mul j 1 (4 * L), Nat.one_mul]; omega
    exact le_trans this (Nat.mul_le_mul_right _ hj)
  have h2 : ((j * (4 * L) + slot) * rowWords + d) + 1 ≤ u * (4 * L) * rowWords := by
    have : (j * (4 * L) + slot) * rowWords + d + 1 ≤ (j * (4 * L) + slot + 1) * rowWords := by
      rw [Nat.add_mul (j * (4 * L) + slot) 1 rowWords, Nat.one_mul]; omega
    exact le_trans this (Nat.mul_le_mul_right _ h1)
  have h3 : (((j * (4 * L) + slot) * rowWords + d) * w + b) <
      4 * L * u * rowWords * w := by
    have : ((j * (4 * L) + slot) * rowWords + d) * w + b <
        (((j * (4 * L) + slot) * rowWords + d) + 1) * w := by
      rw [Nat.add_mul ((j * (4 * L) + slot) * rowWords + d) 1 w, Nat.one_mul]; omega
    have h4 : (((j * (4 * L) + slot) * rowWords + d) + 1) * w ≤ u * (4 * L) * rowWords * w :=
      Nat.mul_le_mul_right _ h2
    have hcomm : u * (4 * L) * rowWords * w = 4 * L * u * rowWords * w := by ring
    omega
  omega

/-- Recover the `TraceSlotKind` of an input coordinate `k` if it lies in the paired trace block. -/
def traceBitSlotInfo (w A u L k : ℕ) :
    Option (TraceSlotKind u (31 + 5 * Compression.bitonicLayerCount L) w L) :=
  let rowWords := 31 + 5 * Compression.bitonicLayerCount L
  let hdrBits := (4 + A) * w
  let traceBits := 4 * L * u * rowWords * w
  if h0 : 0 < w ∧ 0 < L ∧ hdrBits ≤ k ∧ k < hdrBits + traceBits then
    let pos := k - hdrBits
    let wp := pos / w
    let b := pos % w
    let d := wp % rowWords
    let slot := (wp / rowWords) % (4 * L)
    let j := (wp / rowWords) / (4 * L)
    have hwp : wp < 4 * L * u * rowWords :=
      (Nat.div_lt_iff_lt_mul h0.1).mpr (by dsimp only [pos, hdrBits, traceBits] at h0 ⊢; omega)
    have hj : j < u := by
      dsimp only [j]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * L)).mpr
        ((Nat.div_lt_iff_lt_mul (by omega : 0 < rowWords)).mpr
          (by rw [show u * (4 * L) * rowWords = 4 * L * u * rowWords by ring]; exact hwp))
    have hd : d < rowWords := Nat.mod_lt _ (by omega)
    have hb : b < w := Nat.mod_lt _ h0.1
    if slot = 0 then some (.local0 ⟨j, hj⟩ ⟨d, hd⟩ ⟨b, hb⟩)
    else if slot = 1 then some (.local1 ⟨j, hj⟩ ⟨d, hd⟩ ⟨b, hb⟩)
    else
      let m := (slot - 2) / 2
      if hm : m < 2 * L - 1 then
        if slot % 2 = 0 then some (.commSend ⟨j, hj⟩ ⟨m, hm⟩ ⟨d, hd⟩ ⟨b, hb⟩)
        else some (.commRecv ⟨j, hj⟩ ⟨m, hm⟩ ⟨d, hd⟩ ⟨b, hb⟩)
      else none
  else none

private lemma traceBitSlotInfo_eq_body {w A u L k : ℕ}
    (h : 0 < w ∧ 0 < L ∧ (4 + A) * w ≤ k ∧
      k < (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w) :
    let rowWords := 31 + 5 * Compression.bitonicLayerCount L
    let hdrBits := (4 + A) * w
    let pos := k - hdrBits
    let wp := pos / w
    let b := pos % w
    let d := wp % rowWords
    let slot := (wp / rowWords) % (4 * L)
    let j := (wp / rowWords) / (4 * L)
    have hwp : wp < 4 * L * u * rowWords :=
      (Nat.div_lt_iff_lt_mul h.1).mpr (by dsimp only [pos, hdrBits, rowWords] at *; omega)
    have hj : j < u := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * L)).mpr
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < rowWords)).mpr
        (by rw [show u * (4 * L) * rowWords = 4 * L * u * rowWords by ring]; exact hwp))
    traceBitSlotInfo w A u L k =
      if slot = 0 then some (.local0 ⟨j, hj⟩ ⟨d, Nat.mod_lt _ (by omega)⟩ ⟨b, Nat.mod_lt _ h.1⟩)
      else if slot = 1 then
        some (.local1 ⟨j, hj⟩ ⟨d, Nat.mod_lt _ (by omega)⟩ ⟨b, Nat.mod_lt _ h.1⟩)
      else
        let m := (slot - 2) / 2
        if hm : m < 2 * L - 1 then
          if slot % 2 = 0 then
            some (.commSend ⟨j, hj⟩ ⟨m, hm⟩ ⟨d, Nat.mod_lt _ (by omega)⟩
              ⟨b, Nat.mod_lt _ h.1⟩)
          else
            some (.commRecv ⟨j, hj⟩ ⟨m, hm⟩ ⟨d, Nat.mod_lt _ (by omega)⟩
              ⟨b, Nat.mod_lt _ h.1⟩)
        else none := by
  unfold traceBitSlotInfo
  exact dif_pos h

private lemma traceBitSlotInfo_eq_none {w A u L k : ℕ}
    (h : ¬ (0 < w ∧ 0 < L ∧ (4 + A) * w ≤ k ∧
      k < (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w)) :
    traceBitSlotInfo w A u L k = none := by
  unfold traceBitSlotInfo
  exact dif_neg h

lemma traceBitSlotInfo_traceInputBitIdx {w A u L : ℕ} (hw : 0 < w) (hL : 1 ≤ L)
    (j : Fin u) (slot : ℕ) (hslot : slot < 4 * L)
    (d : Fin (31 + 5 * Compression.bitonicLayerCount L)) (b : Fin w) :
    traceBitSlotInfo w A u L (traceInputBitIdx w A u L j.val slot d.val b.val) =
      if slot = 0 then some (.local0 j d b)
      else if slot = 1 then some (.local1 j d b)
      else
        let m := (slot - 2) / 2
        if hm : m < 2 * L - 1 then
          if slot % 2 = 0 then some (.commSend j ⟨m, hm⟩ d b)
          else some (.commRecv j ⟨m, hm⟩ d b)
        else none := by
  let rowWords := 31 + 5 * Compression.bitonicLayerCount L
  let hdrBits := (4 + A) * w
  let traceBits := 4 * L * u * rowWords * w
  have hk_lt : traceInputBitIdx w A u L j.val slot d.val b.val < hdrBits + traceBits :=
    traceInputBitIdx_lt (n := hdrBits + traceBits) hL le_rfl j.isLt hslot d.isLt b.isLt
  have hk_ge : hdrBits ≤ traceInputBitIdx w A u L j.val slot d.val b.val := by
    unfold traceInputBitIdx; omega
  have hcond : 0 < w ∧ 0 < L ∧ hdrBits ≤ traceInputBitIdx w A u L j.val slot d.val b.val ∧
      traceInputBitIdx w A u L j.val slot d.val b.val < hdrBits + traceBits :=
    ⟨hw, hL, hk_ge, hk_lt⟩
  let pos := traceInputBitIdx w A u L j.val slot d.val b.val - hdrBits
  have hpos_eq : pos = ((j.val * (4 * L) + slot) * rowWords + d.val) * w + b.val := by
    dsimp only [pos, traceInputBitIdx, hdrBits, rowWords]; omega
  have hwp : pos / w = (j.val * (4 * L) + slot) * rowWords + d.val := by
    rw [hpos_eq, Nat.add_comm _ b.val, Nat.mul_comm _ w,
      Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
  have hb_eq : pos % w = b.val := by
    rw [hpos_eq, Nat.mul_comm _ w, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  have hd_eq : (pos / w) % rowWords = d.val := by
    rw [hwp, Nat.mul_comm _ rowWords, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt d.isLt]
  have hrw_pos : 0 < rowWords := by dsimp only [rowWords]; omega
  have hdiv_rw : (pos / w) / rowWords = j.val * (4 * L) + slot := by
    rw [hwp, Nat.add_comm _ d.val, Nat.mul_comm _ rowWords,
      Nat.add_mul_div_left _ _ hrw_pos, Nat.div_eq_of_lt d.isLt, Nat.zero_add]
  have hslot_eq : ((pos / w) / rowWords) % (4 * L) = slot := by
    rw [hdiv_rw, Nat.mul_comm j.val (4 * L), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hslot]
  have hj_eq : ((pos / w) / rowWords) / (4 * L) = j.val := by
    rw [hdiv_rw, Nat.add_comm _ slot, Nat.mul_comm j.val (4 * L),
      Nat.add_mul_div_left _ _ (by omega : 0 < 4 * L), Nat.div_eq_of_lt hslot, Nat.zero_add]
  rw [traceBitSlotInfo_eq_body hcond]
  dsimp only
  have hj_fin : (⟨((pos / w) / rowWords) / (4 * L),
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * L)).mpr
        ((Nat.div_lt_iff_lt_mul hrw_pos).mpr
          (by rw [show u * (4 * L) * rowWords = 4 * L * u * rowWords by ring]
              exact (Nat.div_lt_iff_lt_mul hw).mpr (by dsimp only [pos, traceBits] at *; omega)))⟩ :
      Fin u) = j := Fin.ext hj_eq
  have hd_fin : (⟨(pos / w) % rowWords, Nat.mod_lt _ hrw_pos⟩ : Fin rowWords) = d :=
    Fin.ext hd_eq
  have hb_fin : (⟨pos % w, Nat.mod_lt _ hw⟩ : Fin w) = b := Fin.ext hb_eq
  change (if ((pos / w) / rowWords) % (4 * L) = 0 then _ else _) = _
  rw [hslot_eq]
  dsimp only [pos, hdrBits, rowWords] at hj_fin hd_fin hb_fin
  split_ifs with hs0 hs1 hm hme
  · simp only [hj_fin, hd_fin, hb_fin]
  · simp only [hj_fin, hd_fin, hb_fin]
  · simp only [hj_fin, hd_fin, hb_fin]
  · simp only [hj_fin, hd_fin, hb_fin]
  · rfl

lemma pairedInput_eq_traceBit_of_slotInfo {M w eBeta eHigh eu A L : ℕ}
    (hL : 1 ≤ L) (_hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (_h4w : 4 * w ≤ M / 2)
    (_hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (x : PairedTraceVars w (2 ^ (eBeta + eHigh)) (2 ^ eu) L)
    (low : Fin (2 ^ eBeta)) (high : Fin (2 ^ eHigh))
    (k : Fin (M / 2)) :
    let R := 2 ^ (eBeta + eHigh)
    let u := 2 ^ eu
    let i : Fin R := (splitProcEquiv eBeta eHigh).symm (low, high)
    match traceBitSlotInfo w A u L k.val with
    | some (.local0 j d b) =>
      pairedInput M w R A u L Dc x i k = x.localBits i j d b
    | some (.local1 j d b) =>
      pairedInput M w R A u L Dc x i k = x.localBits i j d b
    | some (.commSend j m d b) =>
      pairedInput M w R A u L Dc x i k = x.commBits i j m d b
    | some (.commRecv j m d b) =>
      let mask := (diagMaskList L).getD m.val 0
      let rMate := (i.val + R * j.val) ^^^ mask
      let iMate : Fin R := ⟨(rMate % (R * u)) % R, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      let jMate : Fin u := ⟨(rMate % (R * u)) / R,
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
          (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _)
            (Nat.two_pow_pos _)))⟩
      pairedInput M w R A u L Dc x i k = x.commBits iMate jMate m d b
    | none => True := by
  intro R u i
  set rowWords := 31 + 5 * Compression.bitonicLayerCount L
  set hdrBits := (4 + A) * w
  set traceBits := 4 * L * u * rowWords * w
  by_cases hcond : 0 < w ∧ 0 < L ∧ hdrBits ≤ k.val ∧ k.val < hdrBits + traceBits
  · rw [traceBitSlotInfo_eq_body hcond]
    have h4le : 4 * w ≤ (4 + A) * w := Nat.mul_le_mul_right w (by omega)
    have hnot4 : ¬ k.val < 4 * w := by dsimp only [hdrBits] at hcond; omega
    have hnothdr : ¬ k.val < hdrBits := by dsimp only [hdrBits] at hcond; omega
    have hlt_tot : k.val < hdrBits + traceBits := hcond.2.2.2
    have hpi : pairedInput M w R A u L Dc x i k =
        pairedTraceBit w R u L x i (k.val - hdrBits) := by
      unfold pairedInput
      dsimp only
      rw [if_neg hnot4, if_neg hnothdr, if_pos hlt_tot]
    rw [hpi]
    unfold pairedTraceBit
    let pos := k.val - hdrBits
    let wp := pos / w
    let b := pos % w
    let d := wp % rowWords
    let slot := (wp / rowWords) % (4 * L)
    let j := (wp / rowWords) / (4 * L)
    have hpos_lt : pos < traceBits := by dsimp only [pos, hdrBits, traceBits] at hcond ⊢; omega
    have hwp : wp < 4 * L * u * rowWords :=
      (Nat.div_lt_iff_lt_mul hcond.1).mpr hpos_lt
    have hj : j < u := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * L)).mpr
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < rowWords)).mpr
        (by rw [show u * (4 * L) * rowWords = 4 * L * u * rowWords by ring]; exact hwp))
    have hd : d < rowWords := Nat.mod_lt _ (by omega)
    have hb : b < w := Nat.mod_lt _ hcond.1
    have hpt_cond : 0 < L ∧ j < u ∧ d < rowWords ∧ b < w := ⟨hL, hj, hd, hb⟩
    dsimp only
    rw [dif_pos hpt_cond]
    by_cases hs0 : slot = 0
    · rw [if_pos hs0]
      dsimp only
      rw [if_pos (by omega : slot < 2)]
    · rw [if_neg hs0]
      by_cases hs1 : slot = 1
      · rw [if_pos hs1]
        dsimp only
        rw [if_pos (by omega : slot < 2)]
      · rw [if_neg hs1]
        have hs2 : ¬ slot < 2 := by omega
        by_cases hm : (slot - 2) / 2 < 2 * L - 1
        · rw [dif_pos hm]
          by_cases hev : slot % 2 = 0
          · rw [if_pos hev]
            dsimp only
            rw [if_neg hs2, dif_pos hm, if_pos hev]
          · rw [if_neg hev]
            dsimp only
            rw [if_neg hs2, dif_pos hm, if_neg hev]
            rw [dif_pos ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩]
        · rw [dif_neg hm]; exact trivial
  · unfold traceBitSlotInfo
    rw [dif_neg hcond]; exact trivial

/-- Fixed literal bit of `pairedInput` outside the paired trace block, equal to
`pairedInput ... x i k` whenever `k.val < (4 + A) * w ∨ (4 + A) * w + traceBits ≤ k.val`. -/
def pairedInputFixedBit (M w eBeta eHigh u A L : ℕ)
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (low : Fin (2 ^ eBeta)) (high : Fin (2 ^ eHigh)) (k : Fin (M / 2)) : Bool :=
  let R := 2 ^ (eBeta + eHigh)
  let i : Fin R := (splitProcEquiv eBeta eHigh).symm (low, high)
  let rowWords := 31 + 5 * Compression.bitonicLayerCount L
  let hdrBits := (4 + A) * w
  let traceBits := 4 * L * u * rowWords * w
  if k.val < 4 * w then
    let wordIdx := k.val / w
    let bitIdx := k.val % w
    let wordVal :=
      if wordIdx = 0 then R
      else if wordIdx = 1 then A
      else if wordIdx = 2 then u
      else i.val
    wordVal.testBit (w - 1 - bitIdx)
  else if k.val < hdrBits then
    let a := (k.val - 4 * w) / w
    let bitIdx := (k.val - 4 * w) % w
    if ha : i.val + R * a < R * A then
      (Dc ⟨i.val + R * a, ha⟩).testBit (w - 1 - bitIdx)
    else false
  else if k.val < hdrBits + traceBits then false
  else false

lemma pairedInput_eq_fixedBit_of_slotInfo_none {M w eBeta eHigh u A L : ℕ}
    (hw : 0 < w) (hL : 1 ≤ L)
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (x : PairedTraceVars w (2 ^ (eBeta + eHigh)) u L)
    (low : Fin (2 ^ eBeta)) (high : Fin (2 ^ eHigh))
    (k : Fin (M / 2)) (hnone : traceBitSlotInfo w A u L k.val = none) :
    pairedInput M w (2 ^ (eBeta + eHigh)) A u L Dc x
      ((splitProcEquiv eBeta eHigh).symm (low, high)) k =
    pairedInputFixedBit M w eBeta eHigh u A L Dc low high k := by
  set rowWords := 31 + 5 * Compression.bitonicLayerCount L
  set hdrBits := (4 + A) * w
  set traceBits := 4 * L * u * rowWords * w
  have houtside : ¬ (hdrBits ≤ k.val ∧ k.val < hdrBits + traceBits) := by
    intro hk
    have hcond : 0 < w ∧ 0 < L ∧ hdrBits ≤ k.val ∧ k.val < hdrBits + traceBits :=
      ⟨hw, hL, hk.1, hk.2⟩
    rw [traceBitSlotInfo_eq_body hcond] at hnone
    dsimp only at hnone
    set pos := k.val - hdrBits
    set wp := pos / w
    set slot := (wp / rowWords) % (4 * L)
    have hslot_lt : slot < 4 * L := Nat.mod_lt _ (by omega)
    have hm_lt : ∀ _ : 2 ≤ slot, (slot - 2) / 2 < 2 * L - 1 := fun _ => by omega
    split_ifs at hnone with hs0 hs1 hm
    exact False.elim (hm (hm_lt (by omega)))
  unfold pairedInput pairedInputFixedBit
  dsimp only
  by_cases h1 : k.val < 4 * w
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : k.val < hdrBits
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : k.val < hdrBits + traceBits
      · exfalso; exact houtside ⟨by omega, h3⟩
      · rw [if_neg h3, if_neg h3]

/-- Edges of the `B₀`-bundled three-valent paired-trace circuit network `G₀`. -/
inductive PairedCircuitEdge (n _numGates eHigh eu w L : ℕ)
    (C : ModelTransfer.B2Circuit n) : Type
  | src (high : Fin (2 ^ eHigh))
      (k : { k : Fin (n + C.numGates) // (wireUses C k) ≠ [] })
  | chain (high : Fin (2 ^ eHigh))
      (c : { c : WireConsumer n C.numGates //
        consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length })
  | tap (high : Fin (2 ^ eHigh)) (c : WireConsumer n C.numGates)
  | localTrace (high : Fin (2 ^ eHigh)) (j : Fin (2 ^ eu))
      (d : Fin (31 + 5 * Compression.bitonicLayerCount L)) (b : Fin w)
  | commTrace (high : Fin (2 ^ eHigh)) (j : Fin (2 ^ eu)) (m : Fin (2 * L - 1))
      (d : Fin (31 + 5 * Compression.bitonicLayerCount L)) (b : Fin w)
  deriving DecidableEq

instance (n numGates eHigh eu w L : ℕ) (C : ModelTransfer.B2Circuit n) :
    Fintype (PairedCircuitEdge n numGates eHigh eu w L C) :=
  let rw := 31 + 5 * Compression.bitonicLayerCount L
  let S := (Fin (2 ^ eHigh) × { k : Fin (n + C.numGates) // (wireUses C k) ≠ [] }) ⊕
    (Fin (2 ^ eHigh) × { c : WireConsumer n C.numGates //
      consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length }) ⊕
    (Fin (2 ^ eHigh) × WireConsumer n C.numGates) ⊕
    (Fin (2 ^ eHigh) × Fin (2 ^ eu) × Fin rw × Fin w) ⊕
    (Fin (2 ^ eHigh) × Fin (2 ^ eu) × Fin (2 * L - 1) × Fin rw × Fin w)
  let eq : PairedCircuitEdge n numGates eHigh eu w L C ≃ S :=
    { toFun := fun
        | .src h k => Sum.inl (h, k)
        | .chain h c => Sum.inr (Sum.inl (h, c))
        | .tap h c => Sum.inr (Sum.inr (Sum.inl (h, c)))
        | .localTrace h j d b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, j, d, b))))
        | .commTrace h j m d b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (h, j, m, d, b))))
      invFun := fun
        | Sum.inl (h, k) => .src h k
        | Sum.inr (Sum.inl (h, c)) => .chain h c
        | Sum.inr (Sum.inr (Sum.inl (h, c))) => .tap h c
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, j, d, b)))) => .localTrace h j d b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (h, j, m, d, b)))) => .commTrace h j m d b
      left_inv := fun e => by cases e <;> rfl
      right_inv := fun s => by
        rcases s with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl }
  Fintype.ofEquiv S eq.symm

lemma card_pairedCircuitEdge_le {n eHigh eu w L : ℕ}
    (C : ModelTransfer.B2Circuit n) (hL : 1 ≤ L)
    (htrace : 4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n) :
    Fintype.card (PairedCircuitEdge n C.numGates eHigh eu w L C) ≤
      2 ^ eHigh * (3 * n + 5 * C.numGates + 2) := by
  let rw := 31 + 5 * Compression.bitonicLayerCount L
  let S := (Fin (2 ^ eHigh) × { k : Fin (n + C.numGates) // (wireUses C k) ≠ [] }) ⊕
    (Fin (2 ^ eHigh) × { c : WireConsumer n C.numGates //
      consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length }) ⊕
    (Fin (2 ^ eHigh) × WireConsumer n C.numGates) ⊕
    (Fin (2 ^ eHigh) × Fin (2 ^ eu) × Fin rw × Fin w) ⊕
    (Fin (2 ^ eHigh) × Fin (2 ^ eu) × Fin (2 * L - 1) × Fin rw × Fin w)
  let eq : PairedCircuitEdge n C.numGates eHigh eu w L C ≃ S :=
    { toFun := fun
        | .src h k => Sum.inl (h, k)
        | .chain h c => Sum.inr (Sum.inl (h, c))
        | .tap h c => Sum.inr (Sum.inr (Sum.inl (h, c)))
        | .localTrace h j d b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, j, d, b))))
        | .commTrace h j m d b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (h, j, m, d, b))))
      invFun := fun
        | Sum.inl (h, k) => .src h k
        | Sum.inr (Sum.inl (h, c)) => .chain h c
        | Sum.inr (Sum.inr (Sum.inl (h, c))) => .tap h c
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, j, d, b)))) => .localTrace h j d b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (h, j, m, d, b)))) => .commTrace h j m d b
      left_inv := fun e => by cases e <;> rfl
      right_inv := fun s => by
        rcases s with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl }
  rw [Fintype.card_congr eq]
  simp only [S, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hwc : Fintype.card (WireConsumer n C.numGates) = 2 * C.numGates + 1 := by
    let ew : WireConsumer n C.numGates ≃ Fin C.numGates ⊕ Fin C.numGates ⊕ Unit :=
      { toFun := fun
          | .gateIn1 g => Sum.inl g
          | .gateIn2 g => Sum.inr (Sum.inl g)
          | .circOut => Sum.inr (Sum.inr ())
        invFun := fun
          | Sum.inl g => .gateIn1 g
          | Sum.inr (Sum.inl g) => .gateIn2 g
          | Sum.inr (Sum.inr ()) => .circOut
        left_inv := fun c => by cases c <;> rfl
        right_inv := fun s => by rcases s with g | (g | ⟨⟩) <;> rfl }
    rw [Fintype.card_congr ew]
    simp; omega
  have hs1 : Fintype.card { k : Fin (n + C.numGates) // (wireUses C k) ≠ [] } ≤
      n + C.numGates :=
    le_trans (Fintype.card_subtype_le _) (by simp)
  have hs2 : Fintype.card { c : WireConsumer n C.numGates //
      consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length } ≤ 2 * C.numGates + 1 := by
    rw [← hwc]
    exact Fintype.card_subtype_le _
  have hl1 : 2 ^ eu * rw * w ≤ n := by
    calc 2 ^ eu * rw * w = 1 * (2 ^ eu * rw * w) := (Nat.one_mul _).symm
      _ ≤ (4 * L) * (2 ^ eu * rw * w) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w := by
          dsimp only [rw]; ring
      _ ≤ n := htrace
  have hl2 : 2 ^ eu * (2 * L - 1) * rw * w ≤ n := by
    calc 2 ^ eu * (2 * L - 1) * rw * w
        = (2 * L - 1) * (2 ^ eu * rw * w) := by ring
      _ ≤ (4 * L) * (2 ^ eu * rw * w) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w := by
          dsimp only [rw]; ring
      _ ≤ n := htrace
  have hLsum : 2 ^ eHigh * Fintype.card { k : Fin (n + C.numGates) // (wireUses C k) ≠ [] } +
      (2 ^ eHigh * Fintype.card { c : WireConsumer n C.numGates //
        consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length } +
      (2 ^ eHigh * Fintype.card (WireConsumer n C.numGates) +
      (2 ^ eHigh * (2 ^ eu * (rw * w)) + 2 ^ eHigh * (2 ^ eu * ((2 * L - 1) * (rw * w)))))) ≤
      2 ^ eHigh * (n + C.numGates) + (2 ^ eHigh * (2 * C.numGates + 1) +
        (2 ^ eHigh * (2 * C.numGates + 1) + (2 ^ eHigh * n + 2 ^ eHigh * n))) := by
    have hm1 := Nat.mul_le_mul_left (2 ^ eHigh) hs1
    have hm2 := Nat.mul_le_mul_left (2 ^ eHigh) hs2
    have hm3 := Nat.mul_le_mul_left (2 ^ eHigh) hwc.le
    have hm4 : 2 ^ eHigh * (2 ^ eu * (rw * w)) ≤ 2 ^ eHigh * n :=
      Nat.mul_le_mul_left _ (by rw [← Nat.mul_assoc]; exact hl1)
    have hm5 : 2 ^ eHigh * (2 ^ eu * ((2 * L - 1) * (rw * w))) ≤ 2 ^ eHigh * n :=
      Nat.mul_le_mul_left _ (by
        have heq : 2 ^ eu * ((2 * L - 1) * (rw * w)) = 2 ^ eu * (2 * L - 1) * rw * w := by ring
        rw [heq]; exact hl2)
    omega
  calc _ ≤ 2 ^ eHigh * (n + C.numGates) + (2 ^ eHigh * (2 * C.numGates + 1) +
        (2 ^ eHigh * (2 * C.numGates + 1) + (2 ^ eHigh * n + 2 ^ eHigh * n))) := hLsum
    _ = 2 ^ eHigh * (3 * n + 5 * C.numGates + 2) := by ring

/-- High/row mate `(highMate, jMate)` of a `commTrace` arc under `mask = (diagMaskList L).getD m 0`,
independent of the low `eBeta` bundle coordinate. -/
def commMateHighJ (eBeta eHigh eu L : ℕ) (high : Fin (2 ^ eHigh)) (j : Fin (2 ^ eu))
    (m : Fin (2 * L - 1)) : Fin (2 ^ eHigh) × Fin (2 ^ eu) :=
  let mask := (diagMaskList L).getD m.val 0
  let mHigh := (mask / 2 ^ eBeta) % 2 ^ eHigh
  let mJ := (mask / 2 ^ (eBeta + eHigh)) % 2 ^ eu
  (⟨high.val ^^^ mHigh, Nat.xor_lt_two_pow high.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩,
   ⟨j.val ^^^ mJ, Nat.xor_lt_two_pow j.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩)

lemma commMateHighJ_involutive (eBeta eHigh eu L : ℕ)
    (high : Fin (2 ^ eHigh)) (j : Fin (2 ^ eu)) (m : Fin (2 * L - 1)) :
    let (h', j') := commMateHighJ eBeta eHigh eu L high j m
    commMateHighJ eBeta eHigh eu L h' j' m = (high, j) := by
  dsimp only [commMateHighJ]
  ext
  · dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

lemma commMateHighJ_eq_xor_mate {_M _w eBeta eHigh eu _A L : ℕ}
    (hL : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (low : Fin (2 ^ eBeta)) (high : Fin (2 ^ eHigh)) (j : Fin (2 ^ eu))
    (m : Fin (2 * L - 1)) :
    let R := 2 ^ (eBeta + eHigh)
    let u := 2 ^ eu
    let i : Fin R := (splitProcEquiv eBeta eHigh).symm (low, high)
    let mask := (diagMaskList L).getD m.val 0
    let rMate := (i.val + R * j.val) ^^^ mask
    let iMate : Fin R := ⟨(rMate % (R * u)) % R, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let jMate : Fin u := ⟨(rMate % (R * u)) / R,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _)
          (Nat.two_pow_pos _)))⟩
    let mLow := mask % 2 ^ eBeta
    let (high', j') := commMateHighJ eBeta eHigh eu L high j m
    iMate = (splitProcEquiv eBeta eHigh).symm
      (⟨low.val ^^^ mLow, Nat.xor_lt_two_pow low.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩,
        high') ∧
    jMate = j' := by
  intro R u i mask rMate iMate jMate mLow
  have hmask_lt : mask < 2 ^ L := (diagMaskList_getD_pos_and_lt hL m.isLt).2
  have hsplit := splitProcEquiv_xor_mate hRu hmask_lt (Nat.two_pow_pos eu) (i := i) (j := j)
  dsimp only [R, u] at hsplit
  have hp_eq : splitProcEquiv eBeta eHigh i = (low, high) :=
    (splitProcEquiv eBeta eHigh).apply_symm_apply (low, high)
  have hrMate_lt : rMate < 2 ^ L := by
    refine Nat.xor_lt_two_pow ?_ hmask_lt
    rw [← hRu]
    have hj1 : j.val + 1 ≤ 2 ^ eu := j.isLt
    have h1 : i.val + R * j.val < R * (j.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left R hj1)
  have hrMod : rMate % (R * u) = rMate := Nat.mod_eq_of_lt (hRu ▸ hrMate_lt)
  have hmLow_eq : (mask % 2 ^ (eBeta + eHigh)) % 2 ^ eBeta = mLow := by
    have hdvd : 2 ^ eBeta ∣ 2 ^ (eBeta + eHigh) := by rw [pow_add]; exact dvd_mul_right _ _
    exact Nat.mod_mod_of_dvd _ hdvd
  have hmHigh_eq : (mask % 2 ^ (eBeta + eHigh)) / 2 ^ eBeta = (mask / 2 ^ eBeta) % 2 ^ eHigh := by
    have hbpos : 0 < 2 ^ eBeta := Nat.two_pow_pos _
    have hdiv := Nat.div_add_mod (mask / 2 ^ eBeta) (2 ^ eHigh)
    have h1 := Nat.div_add_mod mask (2 ^ eBeta)
    have hm : mask = (2 ^ eBeta * 2 ^ eHigh) * ((mask / 2 ^ eBeta) / 2 ^ eHigh) +
        (2 ^ eBeta * ((mask / 2 ^ eBeta) % 2 ^ eHigh) + mask % 2 ^ eBeta) := by
      nlinarith [hdiv, h1]
    have hrem_lt : 2 ^ eBeta * ((mask / 2 ^ eBeta) % 2 ^ eHigh) + mask % 2 ^ eBeta <
        2 ^ eBeta * 2 ^ eHigh := by
      have ha := Nat.mod_lt (mask / 2 ^ eBeta) (Nat.two_pow_pos eHigh)
      have hb := Nat.mod_lt mask hbpos
      nlinarith
    conv_lhs =>
      rw [Nat.pow_add, hm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt,
        Nat.mul_add_div hbpos, Nat.div_eq_of_lt (Nat.mod_lt mask hbpos), Nat.add_zero]
  have hmJ_eq : (mask / 2 ^ (eBeta + eHigh)) % 2 ^ eu = mask / 2 ^ (eBeta + eHigh) := by
    apply Nat.mod_eq_of_lt
    refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_
    rw [Nat.mul_comm, hRu]
    exact hmask_lt
  constructor
  · apply (splitProcEquiv eBeta eHigh).injective
    rw [(splitProcEquiv eBeta eHigh).apply_symm_apply]
    rw [hsplit, hp_eq]
    ext
    · dsimp only; rw [hmLow_eq]
    · dsimp only [commMateHighJ]; rw [hmHigh_eq]
  · ext
    dsimp only [jMate, commMateHighJ]
    rw [hrMod]
    have hmask_split : mask = mask % R + R * (mask / R) := by
      rw [Nat.add_comm, Nat.div_add_mod]
    have hnat := nat_xor_split_two_pow (k := eBeta + eHigh) (a := i.val) (b := j.val)
      (c := mask % R) (d := mask / R) i.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))
    change ((i.val + R * j.val) ^^^ mask) / R = j.val ^^^ (mask / 2 ^ (eBeta + eHigh)) % 2 ^ eu
    rw [← hmask_split] at hnat
    rw [hnat, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (Nat.xor_lt_two_pow i.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))),
      Nat.add_zero, hmJ_eq]

/-- Source vertex `(high, site)` of a `PairedCircuitEdge`. -/
def pairedCircuitEdgeSrc {n eHigh eu w A L : ℕ}
    (hL : 1 ≤ L) (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    PairedCircuitEdge n C.numGates eHigh eu w L C →
      Fin (2 ^ eHigh) × CircuitSite n C.numGates
  | .src high k => (high, wireSourceSite C k.1)
  | .chain high c => (high, .chainSite c.1)
  | .tap high c => (high, .chainSite c)
  | .localTrace high j d b =>
    (high, .inPin ⟨traceInputBitIdx w A (2 ^ eu) L j.val 0 d.val b.val,
      traceInputBitIdx_lt hL hfit j.isLt (by omega) d.isLt b.isLt⟩)
  | .commTrace high j m d b =>
    (high, .inPin ⟨traceInputBitIdx w A (2 ^ eu) L j.val (2 + 2 * m.val) d.val b.val,
      traceInputBitIdx_lt hL hfit j.isLt (by omega) d.isLt b.isLt⟩)

/-- Destination vertex `(high, site)` of a `PairedCircuitEdge`. -/
def pairedCircuitEdgeDst {n eBeta eHigh eu w A L : ℕ}
    (hL : 1 ≤ L) (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    PairedCircuitEdge n C.numGates eHigh eu w L C →
      Fin (2 ^ eHigh) × CircuitSite n C.numGates
  | .src high k =>
    (high, .chainSite ((wireUses C k.1).head k.2))
  | .chain high c =>
    (high, .chainSite ((wireUses C (consumerWire C c.1))[consumerChainIdx C c.1 + 1]'c.2))
  | .tap high c => (high, consumerTargetSite C c)
  | .localTrace high j d b =>
    (high, .inPin ⟨traceInputBitIdx w A (2 ^ eu) L j.val 1 d.val b.val,
      traceInputBitIdx_lt hL hfit j.isLt (by omega) d.isLt b.isLt⟩)
  | .commTrace high j m d b =>
    let (h', j') := commMateHighJ eBeta eHigh eu L high j m
    (h', .inPin ⟨traceInputBitIdx w A (2 ^ eu) L j'.val (3 + 2 * m.val) d.val b.val,
      traceInputBitIdx_lt hL hfit j'.isLt (by omega) d.isLt b.isLt⟩)

private lemma traceInputBitIdx_slot_ne {w A u L j1 s1 d1 b1 j2 s2 d2 b2 : ℕ}
    (hd1 : d1 < 31 + 5 * Compression.bitonicLayerCount L)
    (hd2 : d2 < 31 + 5 * Compression.bitonicLayerCount L)
    (hb1 : b1 < w) (hb2 : b2 < w)
    (hne : s1 % 2 ≠ s2 % 2) :
    traceInputBitIdx w A u L j1 s1 d1 b1 ≠ traceInputBitIdx w A u L j2 s2 d2 b2 := by
  intro heq
  unfold traceInputBitIdx at heq
  set rw := 31 + 5 * Compression.bitonicLayerCount L
  have hw0 : 0 < w := by omega
  have hrw0 : 0 < rw := by dsimp only [rw]; omega
  have h1 : (((j1 * (4 * L) + s1) * rw + d1) * w + b1) =
      (((j2 * (4 * L) + s2) * rw + d2) * w + b2) := by omega
  have hdivw : (j1 * (4 * L) + s1) * rw + d1 = (j2 * (4 * L) + s2) * rw + d2 := by
    have hq1 := congrArg (· / w) h1
    rw [Nat.add_comm _ b1, Nat.mul_comm _ w, Nat.add_mul_div_left _ _ hw0,
      Nat.div_eq_of_lt hb1, Nat.zero_add, Nat.add_comm _ b2, Nat.mul_comm _ w,
      Nat.add_mul_div_left _ _ hw0, Nat.div_eq_of_lt hb2, Nat.zero_add] at hq1
    exact hq1
  have hdivrw : j1 * (4 * L) + s1 = j2 * (4 * L) + s2 := by
    have hq2 := congrArg (· / rw) hdivw
    rw [Nat.add_comm _ d1, Nat.mul_comm _ rw, Nat.add_mul_div_left _ _ hrw0,
      Nat.div_eq_of_lt hd1, Nat.zero_add, Nat.add_comm _ d2, Nat.mul_comm _ rw,
      Nat.add_mul_div_left _ _ hrw0, Nat.div_eq_of_lt hd2, Nat.zero_add] at hq2
    exact hq2
  have hmod2 : (j1 * (4 * L) + s1) % 2 = (j2 * (4 * L) + s2) % 2 := congrArg (· % 2) hdivrw
  have h4L : 4 * L = 2 * (2 * L) := by ring
  rw [h4L, Nat.mul_comm j1, Nat.mul_assoc, Nat.mul_add_mod_self_left,
    Nat.mul_comm j2, Nat.mul_assoc, Nat.mul_add_mod_self_left] at hmod2
  exact hne hmod2

lemma pairedCircuitEdge_loopless {n eBeta eHigh eu w A L : ℕ}
    (hL : 1 ≤ L) (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (e : PairedCircuitEdge n C.numGates eHigh eu w L C) :
    pairedCircuitEdgeSrc hL hfit C e ≠
      pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C e := by
  cases e with
  | src high k =>
    intro h; simp only [pairedCircuitEdgeSrc, pairedCircuitEdgeDst, Prod.mk.injEq] at h
    rcases k with ⟨⟨kv, hkv⟩, _⟩
    dsimp only [wireSourceSite] at h
    split_ifs at h with hkn <;> cases h.2
  | chain high c =>
    intro h; simp only [pairedCircuitEdgeSrc, pairedCircuitEdgeDst, Prod.mk.injEq] at h
    have heq : c.1 = (wireUses C (consumerWire C c.1))[consumerChainIdx C c.1 + 1]'c.2 := by
      injection h.2
    have hidx_self : (wireUses C (consumerWire C c.1)).idxOf c.1 =
        consumerChainIdx C c.1 := rfl
    have hidx_next : (wireUses C (consumerWire C c.1)).idxOf
        ((wireUses C (consumerWire C c.1))[consumerChainIdx C c.1 + 1]'c.2) =
        consumerChainIdx C c.1 + 1 :=
      (wireUses_nodup C _).idxOf_getElem _ c.2
    have hidx_contra : consumerChainIdx C c.1 = consumerChainIdx C c.1 + 1 := by
      calc consumerChainIdx C c.1
          = (wireUses C (consumerWire C c.1)).idxOf c.1 := hidx_self.symm
        _ = (wireUses C (consumerWire C c.1)).idxOf
              ((wireUses C (consumerWire C c.1))[consumerChainIdx C c.1 + 1]'c.2) :=
            congrArg (fun x => (wireUses C (consumerWire C c.1)).idxOf x) heq
        _ = consumerChainIdx C c.1 + 1 := hidx_next
    omega
  | tap high c =>
    intro h; simp only [pairedCircuitEdgeSrc, pairedCircuitEdgeDst, Prod.mk.injEq] at h
    cases c <;> simp [consumerTargetSite] at h
  | localTrace high j d b =>
    intro h; simp only [pairedCircuitEdgeSrc, pairedCircuitEdgeDst, Prod.mk.injEq] at h
    have hfin : traceInputBitIdx w A (2 ^ eu) L j.val 0 d.val b.val =
        traceInputBitIdx w A (2 ^ eu) L j.val 1 d.val b.val := by
      have h2 := h.2
      injection h2 with hfin'
      exact congrArg Fin.val hfin'
    exact traceInputBitIdx_slot_ne d.isLt d.isLt b.isLt b.isLt (by decide) hfin
  | commTrace high j m d b =>
    intro h; simp only [pairedCircuitEdgeSrc, pairedCircuitEdgeDst, Prod.mk.injEq] at h
    have hfin : traceInputBitIdx w A (2 ^ eu) L j.val (2 + 2 * m.val) d.val b.val =
        traceInputBitIdx w A (2 ^ eu) L
          (commMateHighJ eBeta eHigh eu L high j m).2.val (3 + 2 * m.val) d.val b.val := by
      have h2 := h.2
      injection h2 with hfin'
      exact congrArg Fin.val hfin'
    exact traceInputBitIdx_slot_ne d.isLt d.isLt b.isLt b.isLt (by omega) hfin

/-- Exact characterization of edges incident to `(vh, site)` in `pairedCircuitBaseNet`. -/
def pairedCircuitIncidentCover {n eBeta eHigh eu w A L : ℕ}
    (C : ModelTransfer.B2Circuit n) (vh : Fin (2 ^ eHigh))
    (site : CircuitSite n C.numGates) :
    Fin 3 → Option (PairedCircuitEdge n C.numGates eHigh eu w L C) :=
  match site with
  | .inPin k => fun r =>
    match r with
    | 0 => if h : (wireUses C ⟨k.val, by omega⟩) ≠ [] then
        some (.src vh ⟨⟨k.val, by omega⟩, h⟩) else none
    | 1 => match traceBitSlotInfo w A (2 ^ eu) L k.val with
      | some (.local0 j d b) => some (.localTrace vh j d b)
      | some (.local1 j d b) => some (.localTrace vh j d b)
      | some (.commSend j m d b) => some (.commTrace vh j m d b)
      | some (.commRecv j m d b) =>
        let p := commMateHighJ eBeta eHigh eu L vh j m
        some (.commTrace p.1 p.2 m d b)
      | none => none
    | 2 => none
  | .gateSite g => fun r =>
    match r with
    | 0 => if h : (wireUses C ⟨n + g.val, by omega⟩) ≠ [] then
        some (.src vh ⟨⟨n + g.val, by omega⟩, h⟩) else none
    | 1 => some (.tap vh (.gateIn1 g))
    | 2 => some (.tap vh (.gateIn2 g))
  | .chainSite c => fun r =>
    let idx := consumerChainIdx C c
    let kw := consumerWire C c
    match r with
    | 0 => if h0 : idx = 0 then
        if hk : (wireUses C kw) ≠ [] then some (.src vh ⟨kw, hk⟩) else none
      else
        let cPrev := (wireUses C kw)[idx - 1]'(by
          dsimp only [idx, kw]; have := consumerChainIdx_lt C c; omega)
        if hcPrev : consumerChainIdx C cPrev + 1 < (wireUses C (consumerWire C cPrev)).length
        then some (.chain vh ⟨cPrev, hcPrev⟩) else none
    | 1 => if hc : idx + 1 < (wireUses C kw).length then some (.chain vh ⟨c, hc⟩) else none
    | 2 => some (.tap vh c)
  | .outSite => fun r =>
    match r with
    | 0 => some (.tap vh .circOut)
    | 1 => none
    | 2 => none

private lemma pairedCircuitIncidentCover_spec {n eBeta eHigh eu w A L : ℕ}
    (hL : 1 ≤ L) (_hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n)
    (vh : Fin (2 ^ eHigh)) (site : CircuitSite n C.numGates)
    (e : PairedCircuitEdge n C.numGates eHigh eu w L C) :
    pairedCircuitEdgeSrc hL hfit C e = (vh, site) ∨
      pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C e = (vh, site) →
    ∃ r : Fin 3,
      pairedCircuitIncidentCover (eBeta := eBeta) (w := w) (A := A) C vh site r = some e := by
  intro he
  cases e with
  | src high k =>
    rcases k with ⟨⟨kv, hkv⟩, hk⟩
    rcases he with hs | hd
    · simp only [pairedCircuitEdgeSrc, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, hs2⟩
      dsimp only [wireSourceSite] at hs2
      split_ifs at hs2 with hkn
      · cases hs2
        refine ⟨0, ?_⟩
        dsimp only [pairedCircuitIncidentCover]
        simp [hk]
      · cases hs2
        refine ⟨0, ?_⟩
        have hkeq : (⟨n + (kv - n), by omega⟩ : Fin (n + C.numGates)) = ⟨kv, hkv⟩ := by
          ext; dsimp only; omega
        dsimp only [pairedCircuitIncidentCover]
        simp [hkeq, hk]
    · simp only [pairedCircuitEdgeDst, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, hd2⟩
      cases hd2
      set c := (wireUses C ⟨kv, hkv⟩).head hk
      have hhead : (wireUses C ⟨kv, hkv⟩)[0]'(List.length_pos_of_ne_nil hk) = c := by
        simp [c, List.head_eq_getElem]
      have hmem : c ∈ wireUses C ⟨kv, hkv⟩ := List.head_mem _
      have hkw : consumerWire C c = ⟨kv, hkv⟩ := (mem_wireUses_iff C _ c).mp hmem
      have hidx0 : consumerChainIdx C c = 0 := by
        unfold consumerChainIdx
        rw [hkw, ← hhead]
        exact (wireUses_nodup C _).idxOf_getElem 0 (List.length_pos_of_ne_nil hk)
      refine ⟨0, ?_⟩
      dsimp only [pairedCircuitIncidentCover]
      rw [dif_pos hidx0]
      simp only [hkw, dif_pos hk]
  | chain high c =>
    rcases c with ⟨c, hc⟩
    rcases he with hs | hd
    · simp only [pairedCircuitEdgeSrc, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, hs2⟩
      cases hs2
      exact ⟨1, by dsimp only [pairedCircuitIncidentCover]; simp [hc]⟩
    · simp only [pairedCircuitEdgeDst, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, hd2⟩
      cases hd2
      set c2 := (wireUses C (consumerWire C c))[consumerChainIdx C c + 1]'hc
      have hmem2 : c2 ∈ wireUses C (consumerWire C c) := List.getElem_mem _
      have hkw2 : consumerWire C c2 = consumerWire C c := (mem_wireUses_iff C _ _).mp hmem2
      have hidx2 : consumerChainIdx C c2 = consumerChainIdx C c + 1 := by
        unfold consumerChainIdx
        rw [hkw2]
        exact (wireUses_nodup C _).idxOf_getElem _ hc
      have hne0 : consumerChainIdx C c2 ≠ 0 := by omega
      have hcPrev_eq : (wireUses C (consumerWire C c2))[consumerChainIdx C c2 - 1]'(by
          have := consumerChainIdx_lt C c2; omega) = c := by
        have hlt : consumerChainIdx C c < (wireUses C (consumerWire C c)).length :=
          consumerChainIdx_lt C c
        have heq_sub : consumerChainIdx C c2 - 1 = consumerChainIdx C c := by omega
        simp only [hkw2, heq_sub]
        exact List.getElem_idxOf hlt
      refine ⟨0, ?_⟩
      dsimp only [pairedCircuitIncidentCover]
      rw [dif_neg hne0]
      split_ifs with hp
      · congr 2; ext; exact hcPrev_eq
      · exfalso; apply hp
        simpa [hcPrev_eq] using hc
  | tap high c =>
    rcases he with hs | hd
    · simp only [pairedCircuitEdgeSrc, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, hs2⟩
      cases hs2
      exact ⟨2, rfl⟩
    · simp only [pairedCircuitEdgeDst, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, hd2⟩
      cases c with
      | gateIn1 g => cases hd2; exact ⟨1, rfl⟩
      | gateIn2 g => cases hd2; exact ⟨2, rfl⟩
      | circOut => cases hd2; exact ⟨0, rfl⟩
  | localTrace high j d b =>
    have hw_pos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
    rcases he with hs | hd
    · simp only [pairedCircuitEdgeSrc, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, hs2⟩
      cases hs2
      have hslot := traceBitSlotInfo_traceInputBitIdx (A := A) (L := L) hw_pos hL j 0 (by omega) d b
      simp only [↓reduceIte] at hslot
      exact ⟨1, by dsimp only [pairedCircuitIncidentCover]; simp [hslot]⟩
    · simp only [pairedCircuitEdgeDst, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, hd2⟩
      cases hd2
      have hslot := traceBitSlotInfo_traceInputBitIdx (A := A) (L := L) hw_pos hL j 1 (by omega) d b
      simp only [Nat.one_ne_zero, ↓reduceIte] at hslot
      exact ⟨1, by dsimp only [pairedCircuitIncidentCover]; simp [hslot]⟩
  | commTrace high j m d b =>
    have hw_pos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
    rcases he with hs | hd
    · simp only [pairedCircuitEdgeSrc, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, hs2⟩
      cases hs2
      have hslot := traceBitSlotInfo_traceInputBitIdx (A := A) (L := L) hw_pos hL j
        (2 + 2 * m.val) (by omega) d b
      have hne0 : 2 + 2 * m.val ≠ 0 := by omega
      have hne1 : 2 + 2 * m.val ≠ 1 := by omega
      have hm_eq : (2 + 2 * m.val - 2) / 2 = m.val := by omega
      have hev : (2 + 2 * m.val) % 2 = 0 := by omega
      simp only [hne0, ↓reduceIte, hne1, hm_eq, m.isLt, ↓reduceDIte, hev] at hslot
      exact ⟨1, by dsimp only [pairedCircuitIncidentCover]; simp [hslot]⟩
    · simp only [pairedCircuitEdgeDst, Prod.mk.injEq] at hd
      set pm := commMateHighJ eBeta eHigh eu L high j m
      have hinv := commMateHighJ_involutive eBeta eHigh eu L high j m
      rcases hd with ⟨hvh, hd2⟩
      rw [← hvh]
      cases hd2
      have hslot := traceBitSlotInfo_traceInputBitIdx (A := A) (L := L) hw_pos hL pm.2
        (3 + 2 * m.val) (by omega) d b
      have hne0 : 3 + 2 * m.val ≠ 0 := by omega
      have hne1 : 3 + 2 * m.val ≠ 1 := by omega
      have hm_eq : (3 + 2 * m.val - 2) / 2 = m.val := by omega
      have hev : (3 + 2 * m.val) % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, hne1, hm_eq, m.isLt, ↓reduceDIte, hev] at hslot
      refine ⟨1, ?_⟩
      dsimp only [pairedCircuitIncidentCover]
      rw [hslot]
      dsimp only
      have hpm : commMateHighJ eBeta eHigh eu L pm.1 pm.2 m = (high, j) := hinv
      rw [hpm]

/-- `B₀`-bundled three-valent `BaseGraphNetwork` for the paired-trace circuit evaluation `Z_eval`.
-/
noncomputable def pairedCircuitBaseNet (n eBeta eHigh eu w A L : ℕ)
    (hL : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) : BaseGraphNetwork where
  V := Fin (2 ^ eHigh) × CircuitSite n C.numGates
  E := PairedCircuitEdge n C.numGates eHigh eu w L C
  src := pairedCircuitEdgeSrc hL hfit C
  dst := pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C
  loopless := pairedCircuitEdge_loopless (eBeta := eBeta) hL hfit C
  w := fun _ => 2 ^ eBeta
  p := fun _ => 1
  hp := fun _ => by norm_num
  d := 3
  deg_le := by
    intro v
    rcases v with ⟨vh, site⟩
    let cov := pairedCircuitIncidentCover (eBeta := eBeta) (eu := eu) (w := w) (A := A)
      (L := L) C vh site
    have hsub : (Finset.univ.filter fun e : PairedCircuitEdge n C.numGates eHigh eu w L C =>
          pairedCircuitEdgeSrc hL hfit C e = (vh, site) ∨
            pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C e = (vh, site)) ⊆
        (Finset.univ : Finset (Fin 3)).biUnion (fun r => (cov r).toFinset) := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨r, hr⟩ := pairedCircuitIncidentCover_spec hL hRu hfit C vh site e he.2
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by simp [cov, hr]⟩
    calc (Finset.univ.filter _).card
        ≤ ((Finset.univ : Finset (Fin 3)).biUnion (fun r => (cov r).toFinset)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r : Fin 3, ((cov r).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin 3, 1 := Finset.sum_le_sum fun r _ => by cases cov r <;> simp
      _ = 3 := by simp

/-- Canonical equivalence `ZMod 2 ≃ Bool` (`1 ↔ true`, `0 ↔ false`). -/
def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then 1 else 0
  left_inv z := by fin_cases z <;> rfl
  right_inv b := by cases b <;> rfl

/-- Local `ZMod 2` vertex tensor `F₀ v (s)` on `pairedCircuitBaseNet`, reading only incident
supply endpoints (with the `low ↦ low ^^^ mLow` XOR permutation absorbed at `commRecv` `.inPin`).
-/
noncomputable def bundledCircuitFactor (M w eBeta eHigh eu A L : ℕ)
    (hL : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) :
    (pairedCircuitBaseNet (M / 2) eBeta eHigh eu w A L hL hRu hfit C).V →
      SupOnBase (pairedCircuitBaseNet (M / 2) eBeta eHigh eu w A L hL hRu hfit C) → ZMod 2
  | (vh, .inPin k), s =>
    if huse : (wireUses C ⟨k.val, by omega⟩) ≠ [] then
      ∏ low : Fin (2 ^ eBeta),
        let sig : Bool :=
          match traceBitSlotInfo w A (2 ^ eu) L k.val with
          | some (.local0 j d b) =>
            zmod2EquivBool ((s (.localTrace vh j d b)).1 low)
          | some (.local1 j d b) =>
            zmod2EquivBool ((s (.localTrace vh j d b)).2 low)
          | some (.commSend j m d b) =>
            zmod2EquivBool ((s (.commTrace vh j m d b)).1 low)
          | some (.commRecv j m d b) =>
            let mask := (diagMaskList L).getD m.val 0
            let mLow := mask % 2 ^ eBeta
            let low' : Fin (2 ^ eBeta) :=
              ⟨low.val ^^^ mLow,
                Nat.xor_lt_two_pow low.isLt (Nat.mod_lt mask (Nat.two_pow_pos eBeta))⟩
            let pm := commMateHighJ eBeta eHigh eu L vh j m
            zmod2EquivBool ((s (.commTrace pm.1 pm.2 m d b)).2 low')
          | none => pairedInputFixedBit M w eBeta eHigh (2 ^ eu) A L Dc low vh k
        let lhs : Bool := zmod2EquivBool ((s (.src vh ⟨⟨k.val, by omega⟩, huse⟩)).1 low)
        @ite (ZMod 2) (lhs = sig) (instDecidableEqBool lhs sig) 1 0
    else 1
  | (vh, .gateSite g), s =>
    if huse : (wireUses C ⟨M / 2 + g.val, by omega⟩) ≠ [] then
      ∏ low : Fin (2 ^ eBeta),
        let t1 := zmod2EquivBool ((s (.tap vh (.gateIn1 g))).2 low)
        let t2 := zmod2EquivBool ((s (.tap vh (.gateIn2 g))).2 low)
        if zmod2EquivBool ((s (.src vh ⟨⟨M / 2 + g.val, by omega⟩, huse⟩)).1 low) =
            (C.gates g).tt t1 t2
        then 1 else 0
    else 1
  | (vh, .chainSite c), s =>
    let kw := consumerWire C c
    let idx := consumerChainIdx C c
    ∏ low : Fin (2 ^ eBeta),
      let inc : Bool :=
        if h0 : idx = 0 then
          if hk : (wireUses C kw) ≠ [] then
            zmod2EquivBool ((s (.src vh ⟨kw, hk⟩)).2 low)
          else false
        else
          let cPrev := (wireUses C kw)[idx - 1]'(by
            dsimp only [idx, kw]; have := consumerChainIdx_lt C c; omega)
          if hcPrev : consumerChainIdx C cPrev + 1 < (wireUses C (consumerWire C cPrev)).length
          then zmod2EquivBool ((s (.chain vh ⟨cPrev, hcPrev⟩)).2 low)
          else false
      let tap := zmod2EquivBool ((s (.tap vh c)).1 low)
      if hc : idx + 1 < (wireUses C kw).length then
        let out := zmod2EquivBool ((s (.chain vh ⟨c, hc⟩)).1 low)
        if inc = out ∧ inc = tap then 1 else 0
      else
        if inc = tap then 1 else 0
  | (vh, .outSite), s =>
    ∏ low : Fin (2 ^ eBeta),
      if zmod2EquivBool ((s (.tap vh .circOut)).2 low) = true then 1 else 0

private lemma traceInputBitIdx_of_traceBitSlotInfo {w A u L k : ℕ}
    {kind : TraceSlotKind u (31 + 5 * Compression.bitonicLayerCount L) w L}
    (h : traceBitSlotInfo w A u L k = some kind) :
    match kind with
    | .local0 j d b => k = traceInputBitIdx w A u L j.val 0 d.val b.val
    | .local1 j d b => k = traceInputBitIdx w A u L j.val 1 d.val b.val
    | .commSend j m d b => k = traceInputBitIdx w A u L j.val (2 + 2 * m.val) d.val b.val
    | .commRecv j m d b => k = traceInputBitIdx w A u L j.val (3 + 2 * m.val) d.val b.val := by
  have h0 : 0 < w ∧ 0 < L ∧ (4 + A) * w ≤ k ∧
      k < (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w := by
    by_contra hnot
    rw [traceBitSlotInfo_eq_none hnot] at h
    cases h
  rw [traceBitSlotInfo_eq_body h0] at h
  dsimp only at h
  set rw := 31 + 5 * Compression.bitonicLayerCount L
  set hdrBits := (4 + A) * w
  set pos := k - hdrBits
  set wp := pos / w
  set b0 := pos % w
  set d0 := wp % rw
  set slot := (wp / rw) % (4 * L)
  set j0 := (wp / rw) / (4 * L)
  have hpos_eq : pos = wp * w + b0 := (Nat.div_add_mod' pos w).symm
  have hwp_eq : wp = (wp / rw) * rw + d0 := (Nat.div_add_mod' wp rw).symm
  have hq_eq : wp / rw = j0 * (4 * L) + slot := (Nat.div_add_mod' (wp / rw) (4 * L)).symm
  have hk_eq : k = traceInputBitIdx w A u L j0 slot d0 b0 := by
    unfold traceInputBitIdx
    have h1 : wp = (j0 * (4 * L) + slot) * rw + d0 := by rw [← hq_eq, ← hwp_eq]
    have hsum : k = hdrBits + pos := by dsimp only [pos, hdrBits]; omega
    rw [hsum, hpos_eq, h1]
    dsimp only [rw, hdrBits]
    ring
  by_cases hs0 : slot = 0
  · rw [if_pos hs0] at h; cases h
    dsimp only
    exact hk_eq.trans (by rw [hs0])
  · rw [if_neg hs0] at h
    by_cases hs1 : slot = 1
    · rw [if_pos hs1] at h; cases h
      dsimp only
      exact hk_eq.trans (by rw [hs1])
    · rw [if_neg hs1] at h
      by_cases hm : (slot - 2) / 2 < 2 * L - 1
      · rw [dif_pos hm] at h
        by_cases hev : slot % 2 = 0
        · rw [if_pos hev] at h; cases h
          dsimp only
          have hslot_eq : slot = 2 + 2 * ((slot - 2) / 2) := by omega
          exact hk_eq.trans (congrArg (fun s => traceInputBitIdx w A u L j0 s d0 b0) hslot_eq)
        · rw [if_neg hev] at h; cases h
          dsimp only
          have hslot_eq : slot = 3 + 2 * ((slot - 2) / 2) := by omega
          exact hk_eq.trans (congrArg (fun s => traceInputBitIdx w A u L j0 s d0 b0) hslot_eq)
      · rw [dif_neg hm] at h; cases h

lemma bundledCircuitFactor_localSup (M w eBeta eHigh eu A L : ℕ)
    (hL : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) :
    let G := pairedCircuitBaseNet (M / 2) eBeta eHigh eu w A L hL hRu hfit C
    ∀ (v : G.V) (s₁ s₂ : SupOnBase G),
      (∀ e : G.E, G.src e = v → (s₁ e).1 = (s₂ e).1) →
      (∀ e : G.E, G.dst e = v → (s₁ e).2 = (s₂ e).2) →
      bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc v s₁ =
        bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc v s₂ := by
  intro G v s₁ s₂ hs hd
  rcases v with ⟨vh, site⟩
  cases site with
  | inPin k =>
    dsimp only [bundledCircuitFactor]
    split_ifs with huse
    · refine Finset.prod_congr rfl fun low _ => ?_
      have hsrc : (s₁ (.src vh ⟨⟨k.val, by omega⟩, huse⟩)).1 =
          (s₂ (.src vh ⟨⟨k.val, by omega⟩, huse⟩)).1 := by
        apply hs
        change pairedCircuitEdgeSrc hL hfit C (.src vh ⟨⟨k.val, by omega⟩, huse⟩) = _
        simp [pairedCircuitEdgeSrc, wireSourceSite, k.isLt]
      have hsig :
          (match traceBitSlotInfo w A (2 ^ eu) L k.val with
          | some (.local0 j d b) => zmod2EquivBool ((s₁ (.localTrace vh j d b)).1 low)
          | some (.local1 j d b) => zmod2EquivBool ((s₁ (.localTrace vh j d b)).2 low)
          | some (.commSend j m d b) => zmod2EquivBool ((s₁ (.commTrace vh j m d b)).1 low)
          | some (.commRecv j m d b) =>
            let mask := (diagMaskList L).getD m.val 0
            let mLow := mask % 2 ^ eBeta
            let low' : Fin (2 ^ eBeta) :=
              ⟨low.val ^^^ mLow, Nat.xor_lt_two_pow low.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
            let pm := commMateHighJ eBeta eHigh eu L vh j m
            zmod2EquivBool ((s₁ (.commTrace pm.1 pm.2 m d b)).2 low')
          | none => pairedInputFixedBit M w eBeta eHigh (2 ^ eu) A L Dc low vh k) =
          (match traceBitSlotInfo w A (2 ^ eu) L k.val with
          | some (.local0 j d b) => zmod2EquivBool ((s₂ (.localTrace vh j d b)).1 low)
          | some (.local1 j d b) => zmod2EquivBool ((s₂ (.localTrace vh j d b)).2 low)
          | some (.commSend j m d b) => zmod2EquivBool ((s₂ (.commTrace vh j m d b)).1 low)
          | some (.commRecv j m d b) =>
            let mask := (diagMaskList L).getD m.val 0
            let mLow := mask % 2 ^ eBeta
            let low' : Fin (2 ^ eBeta) :=
              ⟨low.val ^^^ mLow, Nat.xor_lt_two_pow low.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
            let pm := commMateHighJ eBeta eHigh eu L vh j m
            zmod2EquivBool ((s₂ (.commTrace pm.1 pm.2 m d b)).2 low')
          | none => pairedInputFixedBit M w eBeta eHigh (2 ^ eu) A L Dc low vh k) := by
        cases hinfo : traceBitSlotInfo w A (2 ^ eu) L k.val with
        | none => rfl
        | some kind =>
          have hidx := traceInputBitIdx_of_traceBitSlotInfo hinfo
          cases kind with
          | local0 j d b =>
            have hk_eq : k = ⟨traceInputBitIdx w A (2 ^ eu) L j.val 0 d.val b.val,
                traceInputBitIdx_lt hL hfit j.isLt (by omega) d.isLt b.isLt⟩ := Fin.ext hidx
            have hs_loc : (s₁ (.localTrace vh j d b)).1 = (s₂ (.localTrace vh j d b)).1 := by
              apply hs
              change pairedCircuitEdgeSrc hL hfit C (.localTrace vh j d b) = _
              simp [pairedCircuitEdgeSrc, ← hk_eq]
            dsimp only; rw [hs_loc]
          | local1 j d b =>
            have hk_eq : k = ⟨traceInputBitIdx w A (2 ^ eu) L j.val 1 d.val b.val,
                traceInputBitIdx_lt hL hfit j.isLt (by omega) d.isLt b.isLt⟩ := Fin.ext hidx
            have hd_loc : (s₁ (.localTrace vh j d b)).2 = (s₂ (.localTrace vh j d b)).2 := by
              apply hd
              change pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C (.localTrace vh j d b) = _
              simp [pairedCircuitEdgeDst, ← hk_eq]
            dsimp only; rw [hd_loc]
          | commSend j m d b =>
            have hk_eq : k = ⟨traceInputBitIdx w A (2 ^ eu) L j.val (2 + 2 * m.val) d.val b.val,
                traceInputBitIdx_lt hL hfit j.isLt (by omega) d.isLt b.isLt⟩ := Fin.ext hidx
            have hs_cm : (s₁ (.commTrace vh j m d b)).1 = (s₂ (.commTrace vh j m d b)).1 := by
              apply hs
              change pairedCircuitEdgeSrc hL hfit C (.commTrace vh j m d b) = _
              simp [pairedCircuitEdgeSrc, ← hk_eq]
            dsimp only; rw [hs_cm]
          | commRecv j m d b =>
            have hk_eq : k = ⟨traceInputBitIdx w A (2 ^ eu) L j.val (3 + 2 * m.val) d.val b.val,
                traceInputBitIdx_lt hL hfit j.isLt (by omega) d.isLt b.isLt⟩ := Fin.ext hidx
            let pm := commMateHighJ eBeta eHigh eu L vh j m
            have hd_cm : (s₁ (.commTrace pm.1 pm.2 m d b)).2 =
                (s₂ (.commTrace pm.1 pm.2 m d b)).2 := by
              apply hd
              change pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C
                (.commTrace pm.1 pm.2 m d b) = _
              dsimp only [pairedCircuitEdgeDst]
              have hinv : commMateHighJ eBeta eHigh eu L pm.1 pm.2 m = (vh, j) :=
                commMateHighJ_involutive eBeta eHigh eu L vh j m
              rw [hinv]
              simp [← hk_eq]
            dsimp only; rw [hd_cm]
      rw [hsrc, hsig]
    · rfl
  | gateSite g =>
    dsimp only [bundledCircuitFactor]
    split_ifs with huse
    · refine Finset.prod_congr rfl fun low _ => ?_
      have hsrc : (s₁ (.src vh ⟨⟨M / 2 + g.val, by omega⟩, huse⟩)).1 =
          (s₂ (.src vh ⟨⟨M / 2 + g.val, by omega⟩, huse⟩)).1 := by
        apply hs
        change pairedCircuitEdgeSrc hL hfit C (.src vh ⟨⟨M / 2 + g.val, by omega⟩, huse⟩) = _
        have hnot : ¬ (M / 2 + g.val < M / 2) := by omega
        simp [pairedCircuitEdgeSrc, wireSourceSite, hnot]
      have ht1 : (s₁ (.tap vh (.gateIn1 g))).2 = (s₂ (.tap vh (.gateIn1 g))).2 := by
        apply hd
        change pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C (.tap vh (.gateIn1 g)) = _
        simp [pairedCircuitEdgeDst, consumerTargetSite]
      have ht2 : (s₁ (.tap vh (.gateIn2 g))).2 = (s₂ (.tap vh (.gateIn2 g))).2 := by
        apply hd
        change pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C (.tap vh (.gateIn2 g)) = _
        simp [pairedCircuitEdgeDst, consumerTargetSite]
      rw [hsrc, ht1, ht2]
    · rfl
  | chainSite c =>
    dsimp only [bundledCircuitFactor]
    refine Finset.prod_congr rfl fun low _ => ?_
    have htap : (s₁ (.tap vh c)).1 = (s₂ (.tap vh c)).1 := by
      apply hs
      change pairedCircuitEdgeSrc hL hfit C (.tap vh c) = _
      rfl
    have hinc :
        (if h0 : consumerChainIdx C c = 0 then
          if hk : (wireUses C (consumerWire C c)) ≠ [] then
            zmod2EquivBool ((s₁ (.src vh ⟨consumerWire C c, hk⟩)).2 low)
          else false
        else
          let cPrev := (wireUses C (consumerWire C c))[consumerChainIdx C c - 1]'(by
            have := consumerChainIdx_lt C c; omega)
          if hcPrev : consumerChainIdx C cPrev + 1 < (wireUses C (consumerWire C cPrev)).length
          then zmod2EquivBool ((s₁ (.chain vh ⟨cPrev, hcPrev⟩)).2 low)
          else false) =
        (if h0 : consumerChainIdx C c = 0 then
          if hk : (wireUses C (consumerWire C c)) ≠ [] then
            zmod2EquivBool ((s₂ (.src vh ⟨consumerWire C c, hk⟩)).2 low)
          else false
        else
          let cPrev := (wireUses C (consumerWire C c))[consumerChainIdx C c - 1]'(by
            have := consumerChainIdx_lt C c; omega)
          if hcPrev : consumerChainIdx C cPrev + 1 < (wireUses C (consumerWire C cPrev)).length
          then zmod2EquivBool ((s₂ (.chain vh ⟨cPrev, hcPrev⟩)).2 low)
          else false) := by
      by_cases h0 : consumerChainIdx C c = 0
      · rw [dif_pos h0, dif_pos h0]
        by_cases hk : (wireUses C (consumerWire C c)) ≠ []
        · rw [dif_pos hk, dif_pos hk]
          have hd_src : (s₁ (.src vh ⟨consumerWire C c, hk⟩)).2 =
              (s₂ (.src vh ⟨consumerWire C c, hk⟩)).2 := by
            apply hd
            change pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C
              (.src vh ⟨consumerWire C c, hk⟩) = _
            simp only [pairedCircuitEdgeDst, Prod.mk.injEq, CircuitSite.chainSite.injEq]
            refine ⟨trivial, ?_⟩
            have hhead : (wireUses C (consumerWire C c)).head hk =
                (wireUses C (consumerWire C c))[0]'(List.length_pos_of_ne_nil hk) :=
              List.head_eq_getElem _
            have h0' : (wireUses C (consumerWire C c)).idxOf c = 0 := h0
            have h1 := List.getElem_idxOf (consumerChainIdx_lt C c)
            simp only [h0'] at h1
            exact hhead.trans h1
          rw [hd_src]
        · rw [dif_neg hk, dif_neg hk]
      · rw [dif_neg h0, dif_neg h0]
        set cPrev := (wireUses C (consumerWire C c))[consumerChainIdx C c - 1]'(by
          have := consumerChainIdx_lt C c; omega)
        by_cases hcPrev : consumerChainIdx C cPrev + 1 <
            (wireUses C (consumerWire C cPrev)).length
        · rw [dif_pos hcPrev, dif_pos hcPrev]
          have hmem_p : cPrev ∈ wireUses C (consumerWire C c) := List.getElem_mem _
          have hkw_p : consumerWire C cPrev = consumerWire C c := (mem_wireUses_iff C _ _).mp hmem_p
          have hidx_p : consumerChainIdx C cPrev = consumerChainIdx C c - 1 := by
            unfold consumerChainIdx
            rw [hkw_p]
            exact (wireUses_nodup C _).idxOf_getElem _ (by have := consumerChainIdx_lt C c; omega)
          have hd_ch : (s₁ (.chain vh ⟨cPrev, hcPrev⟩)).2 =
              (s₂ (.chain vh ⟨cPrev, hcPrev⟩)).2 := by
            apply hd
            change pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C
              (.chain vh ⟨cPrev, hcPrev⟩) = _
            simp only [pairedCircuitEdgeDst, Prod.mk.injEq, CircuitSite.chainSite.injEq]
            refine ⟨trivial, ?_⟩
            simp only [hkw_p, hidx_p,
              show consumerChainIdx C c - 1 + 1 = consumerChainIdx C c by omega]
            exact List.getElem_idxOf (consumerChainIdx_lt C c)
          rw [hd_ch]
        · rw [dif_neg hcPrev, dif_neg hcPrev]
    by_cases hc : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
    · rw [dif_pos hc, dif_pos hc]
      have hs_ch : (s₁ (.chain vh ⟨c, hc⟩)).1 = (s₂ (.chain vh ⟨c, hc⟩)).1 := by
        apply hs
        change pairedCircuitEdgeSrc hL hfit C (.chain vh ⟨c, hc⟩) = _
        rfl
      rw [hs_ch, htap, hinc]
    · rw [dif_neg hc, dif_neg hc, htap, hinc]
  | outSite =>
    dsimp only [bundledCircuitFactor]
    refine Finset.prod_congr rfl fun low _ => ?_
    have htap : (s₁ (.tap vh .circOut)).2 = (s₂ (.tap vh .circOut)).2 := by
      apply hd
      change pairedCircuitEdgeDst (eBeta := eBeta) hL hfit C (.tap vh .circOut) = _
      simp [pairedCircuitEdgeDst, consumerTargetSite]
    rw [htap]

/-- Restricted three-valent site product over only non-dead `wSrc` and `wChain` wires. -/
noncomputable def usedCircuitSiteProd {n : ℕ} (C : ModelTransfer.B2Circuit n) (x : Fin n → Bool)
    (wSrc : { k : Fin (n + C.numGates) // (wireUses C k) ≠ [] } → Bool)
    (wChain : { c : WireConsumer n C.numGates //
      consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length } → Bool)
    (wTap : WireConsumer n C.numGates → Bool) : ZMod 2 :=
  (∏ k : Fin n,
    if h : (wireUses C ⟨k.val, by omega⟩) ≠ [] then
      if wSrc ⟨⟨k.val, by omega⟩, h⟩ = x k then (1 : ZMod 2) else 0
    else 1) *
  (∏ g : Fin C.numGates,
    if h : (wireUses C ⟨n + g.val, by omega⟩) ≠ [] then
      if wSrc ⟨⟨n + g.val, by omega⟩, h⟩ =
          (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
      then (1 : ZMod 2) else 0
    else 1) *
  (∏ c : WireConsumer n C.numGates,
    let kw := consumerWire C c
    let idx := consumerChainIdx C c
    let incoming :=
      if h0 : idx = 0 then
        if hk : (wireUses C kw) ≠ [] then wSrc ⟨kw, hk⟩ else false
      else
        let cPrev := (wireUses C kw)[idx - 1]'(by
          dsimp only [idx, kw]; have := consumerChainIdx_lt C c; omega)
        if hcPrev : consumerChainIdx C cPrev + 1 < (wireUses C (consumerWire C cPrev)).length
        then wChain ⟨cPrev, hcPrev⟩
        else false
    if hc : idx + 1 < (wireUses C kw).length then
      if incoming = wChain ⟨c, hc⟩ ∧ incoming = wTap c then (1 : ZMod 2) else 0
    else
      if incoming = wTap c then (1 : ZMod 2) else 0) *
  (if wTap .circOut = true then (1 : ZMod 2) else 0)

private lemma sum_bool_eq_rhs (rhs : Bool) :
    (∑ b : Bool, if b = rhs then (1 : ZMod 2) else 0) = 1 := by
  cases rhs <;> decide

private lemma sum_bool_eq_pair (inc tap : Bool) :
    (∑ b : Bool, if inc = b ∧ inc = tap then (1 : ZMod 2) else 0) =
      if inc = tap then (1 : ZMod 2) else 0 := by
  cases inc <;> cases tap <;> decide

/-- Eliminating dead `wSrc` / `wChain` wires from `b2Circuit_threeValent_sum_eq`. -/
theorem b2Circuit_usedWires_sum_eq {n : ℕ} (C : ModelTransfer.B2Circuit n)
    (x : Fin n → Bool) :
    (∑ wSrc : { k : Fin (n + C.numGates) // (wireUses C k) ≠ [] } → Bool,
      ∑ wChain : { c : WireConsumer n C.numGates //
        consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length } → Bool,
      ∑ wTap : WireConsumer n C.numGates → Bool,
      usedCircuitSiteProd C x wSrc wChain wTap) =
    if C.eval x then (1 : ZMod 2) else 0 := by
  rw [← b2Circuit_threeValent_sum_eq C x]
  let Psrc := { k : Fin (n + C.numGates) // (wireUses C k) ≠ [] }
  let Psrc0 := { k : Fin (n + C.numGates) // ¬ (wireUses C k) ≠ [] }
  let eSrc : (Fin (n + C.numGates) → Bool) ≃ (Psrc → Bool) × (Psrc0 → Bool) :=
    { toFun := fun f => (fun k => f k.1, fun k => f k.1)
      invFun := fun p k =>
        if h : (wireUses C k) ≠ [] then p.1 ⟨k, h⟩ else p.2 ⟨k, h⟩
      left_inv := fun f => funext fun k => by dsimp only; split_ifs <;> rfl
      right_inv := fun p => Prod.ext
        (funext fun ⟨k, hk⟩ => by dsimp only; rw [dif_pos hk])
        (funext fun ⟨k, hk⟩ => by dsimp only; rw [dif_neg hk]) }
  let Pch := { c : WireConsumer n C.numGates //
    consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length }
  let Pch0 := { c : WireConsumer n C.numGates //
    ¬ (consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length) }
  let eCh : (WireConsumer n C.numGates → Bool) ≃ (Pch → Bool) × (Pch0 → Bool) :=
    { toFun := fun f => (fun c => f c.1, fun c => f c.1)
      invFun := fun p c =>
        if h : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
        then p.1 ⟨c, h⟩ else p.2 ⟨c, h⟩
      left_inv := fun f => funext fun c => by dsimp only; split_ifs <;> rfl
      right_inv := fun p => Prod.ext
        (funext fun ⟨c, hc⟩ => by dsimp only; rw [dif_pos hc])
        (funext fun ⟨c, hc⟩ => by dsimp only; rw [dif_neg hc]) }
  symm
  rw [Fintype.sum_equiv eSrc _ (fun p =>
    ∑ wChain : WireConsumer n C.numGates → Bool,
    ∑ wTap : WireConsumer n C.numGates → Bool,
    (∏ k : Fin n, if (eSrc.symm p) ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
    (∏ g : Fin C.numGates, if (eSrc.symm p) ⟨n + g.val, by omega⟩ =
        (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g)) then (1 : ZMod 2) else 0) *
    (∏ c : WireConsumer n C.numGates,
      let k := consumerWire C c
      let idx := consumerChainIdx C c
      let incoming :=
        if h0 : idx = 0 then (eSrc.symm p) k
        else wChain ((wireUses C k)[idx - 1]'(by
          dsimp only [idx, k]; have := consumerChainIdx_lt C c; omega))
      if incoming = wChain c ∧ incoming = wTap c then (1 : ZMod 2) else 0) *
    (if wTap .circOut = true then (1 : ZMod 2) else 0))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun wSrc _ => ?_
    have hch_eq : ∀ x_1 : Psrc0 → Bool,
        (∑ wChain : WireConsumer n C.numGates → Bool,
          ∑ wTap : WireConsumer n C.numGates → Bool,
          (∏ k : Fin n,
            if (eSrc.symm (wSrc, x_1)) ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
          (∏ g : Fin C.numGates, if (eSrc.symm (wSrc, x_1)) ⟨n + g.val, by omega⟩ =
              (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
            then (1 : ZMod 2) else 0) *
          (∏ c : WireConsumer n C.numGates,
            let k := consumerWire C c
            let idx := consumerChainIdx C c
            let incoming :=
              if h0 : idx = 0 then (eSrc.symm (wSrc, x_1)) k
              else wChain ((wireUses C k)[idx - 1]'(by
                dsimp only [idx, k]; have := consumerChainIdx_lt C c; omega))
            if incoming = wChain c ∧ incoming = wTap c then (1 : ZMod 2) else 0) *
          (if wTap .circOut = true then (1 : ZMod 2) else 0)) =
        ∑ q : (Pch → Bool) × (Pch0 → Bool),
          ∑ wTap : WireConsumer n C.numGates → Bool,
          (∏ k : Fin n,
            if (eSrc.symm (wSrc, x_1)) ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
          (∏ g : Fin C.numGates, if (eSrc.symm (wSrc, x_1)) ⟨n + g.val, by omega⟩ =
              (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
            then (1 : ZMod 2) else 0) *
          (∏ c : WireConsumer n C.numGates,
            let k := consumerWire C c
            let idx := consumerChainIdx C c
            let incoming :=
              if h0 : idx = 0 then (eSrc.symm (wSrc, x_1)) k
              else (eCh.symm q) ((wireUses C k)[idx - 1]'(by
                dsimp only [idx, k]; have := consumerChainIdx_lt C c; omega))
            if incoming = (eCh.symm q) c ∧ incoming = wTap c then (1 : ZMod 2) else 0) *
          (if wTap .circOut = true then (1 : ZMod 2) else 0) := by
      intro x_1
      refine Fintype.sum_equiv eCh _ _ fun wChain => ?_
      simp [eCh.symm_apply_apply]
    simp_rw [hch_eq, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun wChain _ => ?_
    have hinner : (∑ x_1 : Psrc0 → Bool, ∑ x_2 : Pch0 → Bool,
        ∑ wTap : WireConsumer n C.numGates → Bool,
        (∏ k : Fin n,
          if (eSrc.symm (wSrc, x_1)) ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
        (∏ g : Fin C.numGates, if (eSrc.symm (wSrc, x_1)) ⟨n + g.val, by omega⟩ =
            (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g)) then (1 : ZMod 2) else 0) *
        (∏ c : WireConsumer n C.numGates,
          let k := consumerWire C c
          let idx := consumerChainIdx C c
          let incoming :=
            if h0 : idx = 0 then (eSrc.symm (wSrc, x_1)) k
            else (eCh.symm (wChain, x_2)) ((wireUses C k)[idx - 1]'(by
              dsimp only [idx, k]; have := consumerChainIdx_lt C c; omega))
          if incoming = (eCh.symm (wChain, x_2)) c ∧ incoming = wTap c then (1 : ZMod 2) else 0) *
        (if wTap .circOut = true then (1 : ZMod 2) else 0)) =
        ∑ wTap : WireConsumer n C.numGates → Bool, usedCircuitSiteProd C x wSrc wChain wTap := by
      have hsc1 : ∀ x_1 : Psrc0 → Bool,
          (∑ x_2 : Pch0 → Bool, ∑ wTap : WireConsumer n C.numGates → Bool,
            ((∏ k : Fin n,
              if (eSrc.symm (wSrc, x_1)) ⟨k.val, by omega⟩ = x k
              then (1 : ZMod 2) else 0) *
             (∏ g : Fin C.numGates,
              if (eSrc.symm (wSrc, x_1)) ⟨n + g.val, by omega⟩ =
                  (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
              then (1 : ZMod 2) else 0) *
             (∏ c : WireConsumer n C.numGates,
              let k := consumerWire C c
              let idx := consumerChainIdx C c
              let incoming :=
                if h0 : idx = 0 then (eSrc.symm (wSrc, x_1)) k
                else (eCh.symm (wChain, x_2)) ((wireUses C k)[idx - 1]'(by
                  dsimp only [idx, k]; have := consumerChainIdx_lt C c; omega))
              if incoming = (eCh.symm (wChain, x_2)) c ∧ incoming = wTap c
              then (1 : ZMod 2) else 0) *
             (if wTap .circOut = true then (1 : ZMod 2) else 0))) =
          ∑ wTap : WireConsumer n C.numGates → Bool, ∑ x_2 : Pch0 → Bool,
            ((∏ k : Fin n,
              if (eSrc.symm (wSrc, x_1)) ⟨k.val, by omega⟩ = x k
              then (1 : ZMod 2) else 0) *
             (∏ g : Fin C.numGates,
              if (eSrc.symm (wSrc, x_1)) ⟨n + g.val, by omega⟩ =
                  (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
              then (1 : ZMod 2) else 0) *
             (∏ c : WireConsumer n C.numGates,
              let k := consumerWire C c
              let idx := consumerChainIdx C c
              let incoming :=
                if h0 : idx = 0 then (eSrc.symm (wSrc, x_1)) k
                else (eCh.symm (wChain, x_2)) ((wireUses C k)[idx - 1]'(by
                  dsimp only [idx, k]; have := consumerChainIdx_lt C c; omega))
              if incoming = (eCh.symm (wChain, x_2)) c ∧ incoming = wTap c
              then (1 : ZMod 2) else 0) *
             (if wTap .circOut = true then (1 : ZMod 2) else 0)) :=
        fun _ => Finset.sum_comm
      simp_rw [hsc1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun wTap _ => ?_
      -- Wait: simplify inside ∑ x_1, ∑ x_2:
      have hswap2 : (∑ x_1 : Psrc0 → Bool, ∑ x_2 : Pch0 → Bool,
          (∏ k : Fin n,
            if (eSrc.symm (wSrc, x_1)) ⟨k.val, by omega⟩ = x k then (1 : ZMod 2) else 0) *
          (∏ g : Fin C.numGates, if (eSrc.symm (wSrc, x_1)) ⟨n + g.val, by omega⟩ =
              (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g)) then (1 : ZMod 2) else 0) *
          (∏ c : WireConsumer n C.numGates,
            let k := consumerWire C c
            let idx := consumerChainIdx C c
            let incoming :=
              if h0 : idx = 0 then (eSrc.symm (wSrc, x_1)) k
              else (eCh.symm (wChain, x_2)) ((wireUses C k)[idx - 1]'(by
                dsimp only [idx, k]; have := consumerChainIdx_lt C c; omega))
            if incoming = (eCh.symm (wChain, x_2)) c ∧ incoming = wTap c then (1 : ZMod 2) else 0) *
          (if wTap .circOut = true then (1 : ZMod 2) else 0)) =
          ∑ x_1 : Psrc0 → Bool,
            ((∏ k : Fin n,
              if (eSrc.symm (wSrc, x_1)) ⟨k.val, by omega⟩ = x k
              then (1 : ZMod 2) else 0) *
            (∏ g : Fin C.numGates, if (eSrc.symm (wSrc, x_1)) ⟨n + g.val, by omega⟩ =
                (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g)) then (1 : ZMod 2) else 0) *
            (∏ c : WireConsumer n C.numGates,
              let kw := consumerWire C c
              let idx := consumerChainIdx C c
              let incoming :=
                if h0 : idx = 0 then
                  if hk : (wireUses C kw) ≠ [] then wSrc ⟨kw, hk⟩ else false
                else
                  let cPrev := (wireUses C kw)[idx - 1]'(by
                    dsimp only [idx, kw]; have := consumerChainIdx_lt C c; omega)
                  if hcPrev : consumerChainIdx C cPrev + 1 <
                      (wireUses C (consumerWire C cPrev)).length
                  then wChain ⟨cPrev, hcPrev⟩ else false
              if hc : idx + 1 < (wireUses C kw).length then
                if incoming = wChain ⟨c, hc⟩ ∧ incoming = wTap c then (1 : ZMod 2) else 0
              else
                if incoming = wTap c then (1 : ZMod 2) else 0) *
            (if wTap .circOut = true then (1 : ZMod 2) else 0)) := by
        refine Finset.sum_congr rfl fun x_1 _ => ?_
        let incFun : WireConsumer n C.numGates → Bool := fun c =>
          let kw := consumerWire C c
          let idx := consumerChainIdx C c
          if h0 : idx = 0 then
            if hk : (wireUses C kw) ≠ [] then wSrc ⟨kw, hk⟩ else false
          else
            let cPrev := (wireUses C kw)[idx - 1]'(by
              dsimp only [idx, kw]; have := consumerChainIdx_lt C c; omega)
            if hcPrev : consumerChainIdx C cPrev + 1 <
                (wireUses C (consumerWire C cPrev)).length
            then wChain ⟨cPrev, hcPrev⟩ else false
        have hinc_eq : ∀ x_2 (c : WireConsumer n C.numGates),
            (if h0 : consumerChainIdx C c = 0 then (eSrc.symm (wSrc, x_1)) (consumerWire C c)
             else (eCh.symm (wChain, x_2))
                ((wireUses C (consumerWire C c))[consumerChainIdx C c - 1]'(by
                  have := consumerChainIdx_lt C c; omega))) = incFun c := by
          intro x_2 c
          dsimp only [incFun]
          by_cases h0 : consumerChainIdx C c = 0
          · rw [dif_pos h0, dif_pos h0]
            have hne : wireUses C (consumerWire C c) ≠ [] :=
              List.ne_nil_of_mem ((mem_wireUses_iff C _ c).mpr rfl)
            rw [dif_pos hne]
            dsimp only [eSrc]
            exact dif_pos hne
          · rw [dif_neg h0, dif_neg h0]
            set kw := consumerWire C c
            set idx := consumerChainIdx C c
            set cPrev := (wireUses C kw)[idx - 1]'(by
              dsimp only [idx, kw]; have := consumerChainIdx_lt C c; omega)
            have hmem_p : cPrev ∈ wireUses C kw := List.getElem_mem _
            have hkw_p : consumerWire C cPrev = kw := (mem_wireUses_iff C _ _).mp hmem_p
            have hidx_p : consumerChainIdx C cPrev = idx - 1 := by
              unfold consumerChainIdx; rw [hkw_p]
              exact (wireUses_nodup C _).idxOf_getElem _
                (by dsimp only [idx, kw]; have := consumerChainIdx_lt C c; omega)
            have hlt_c := consumerChainIdx_lt C c
            have hcPrev : consumerChainIdx C cPrev + 1 <
                (wireUses C (consumerWire C cPrev)).length := by
              rw [hkw_p, hidx_p]; dsimp only [idx, kw] at hlt_c ⊢; omega
            rw [dif_pos hcPrev]
            dsimp only [eCh]
            exact dif_pos hcPrev
        let eSplit : WireConsumer n C.numGates ≃ Pch ⊕ Pch0 :=
          { toFun := fun c =>
              if h : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
              then Sum.inl ⟨c, h⟩ else Sum.inr ⟨c, h⟩
            invFun := Sum.elim Subtype.val Subtype.val
            left_inv := fun c => by
              dsimp only
              by_cases h : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
              · rw [dif_pos h]; rfl
              · rw [dif_neg h]; rfl
            right_inv := fun s => by rcases s with ⟨c, hc⟩ | ⟨c, hc⟩ <;> simp [hc] }
        have heq_ch : ∀ x_2 : Pch0 → Bool,
            (∏ c : WireConsumer n C.numGates,
              let k := consumerWire C c
              let idx := consumerChainIdx C c
              let incoming :=
                if h0 : idx = 0 then (eSrc.symm (wSrc, x_1)) k
                else (eCh.symm (wChain, x_2)) ((wireUses C k)[idx - 1]'(by
                  dsimp only [idx, k]; have := consumerChainIdx_lt C c; omega))
              if incoming = (eCh.symm (wChain, x_2)) c ∧ incoming = wTap c
              then (1 : ZMod 2) else 0) =
            (∏ c : Pch,
              if incFun c.1 = wChain c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0) *
            (∏ c : Pch0,
              if incFun c.1 = x_2 c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0) := by
          intro x_2
          rw [Fintype.prod_equiv eSplit _ (fun s => match s with
            | Sum.inl c =>
              if incFun c.1 = wChain c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0
            | Sum.inr c =>
              if incFun c.1 = x_2 c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0)]
          · rw [Fintype.prod_sum_type]
          · intro c
            dsimp only
            rw [hinc_eq x_2 c]
            by_cases hc : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
            · simp [eSplit, hc, eCh]
            · simp [eSplit, hc, eCh]
        simp_rw [heq_ch]
        have hsum_pch0 : (∑ x_2 : Pch0 → Bool, ∏ c : Pch0,
            if incFun c.1 = x_2 c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0) =
            ∏ c : Pch0, if incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0 := by
          rw [← Fintype.prod_sum (fun (c : Pch0) (b : Bool) =>
            if incFun c.1 = b ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0)]
          exact Finset.prod_congr rfl fun c _ => sum_bool_eq_pair _ _
        have hrecomb : (∏ c : Pch,
              if incFun c.1 = wChain c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0) *
            (∏ c : Pch0, if incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0) =
            ∏ c : WireConsumer n C.numGates,
              if hc : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length then
                if incFun c = wChain ⟨c, hc⟩ ∧ incFun c = wTap c then (1 : ZMod 2) else 0
              else
                if incFun c = wTap c then (1 : ZMod 2) else 0 := by
          symm
          rw [Fintype.prod_equiv eSplit _ (fun s => match s with
            | Sum.inl c => if incFun c.1 = wChain c ∧ incFun c.1 = wTap c.1 then 1 else 0
            | Sum.inr c => if incFun c.1 = wTap c.1 then 1 else 0)]
          · exact Fintype.prod_sum_type _
          · intro c
            by_cases hc : consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length
            · simp only [eSplit, Equiv.coe_fn_mk, dif_pos hc]
            · simp only [eSplit, Equiv.coe_fn_mk, dif_neg hc]
        have hfact :
            (∑ x_2 : Pch0 → Bool,
              ((∏ k : Fin n,
                if (eSrc.symm (wSrc, x_1)) ⟨k.val, by omega⟩ = x k
                then (1 : ZMod 2) else 0) *
               (∏ g : Fin C.numGates,
                if (eSrc.symm (wSrc, x_1)) ⟨n + g.val, by omega⟩ =
                    (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
                then (1 : ZMod 2) else 0) *
               ((∏ c : Pch,
                  if incFun c.1 = wChain c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0) *
                (∏ c : Pch0,
                  if incFun c.1 = x_2 c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0))) *
              (if wTap .circOut = true then (1 : ZMod 2) else 0)) =
            (∏ k : Fin n,
              if (eSrc.symm (wSrc, x_1)) ⟨k.val, by omega⟩ = x k
              then (1 : ZMod 2) else 0) *
            (∏ g : Fin C.numGates,
              if (eSrc.symm (wSrc, x_1)) ⟨n + g.val, by omega⟩ =
                  (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
              then (1 : ZMod 2) else 0) *
            ((∏ c : Pch,
                if incFun c.1 = wChain c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0) *
              (∑ x_2 : Pch0 → Bool, ∏ c : Pch0,
                if incFun c.1 = x_2 c ∧ incFun c.1 = wTap c.1 then (1 : ZMod 2) else 0)) *
            (if wTap .circOut = true then (1 : ZMod 2) else 0) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hfact, hsum_pch0, hrecomb]
      conv_lhs at hswap2 => dsimp only
      rw [hswap2]
      let Psrc0_in := { k : Fin n // ¬ (wireUses C ⟨k.val, by omega⟩) ≠ [] }
      let Psrc0_gate := { g : Fin C.numGates //
        ¬ (wireUses C ⟨n + g.val, by omega⟩) ≠ [] }
      let ePsrc0 : Psrc0 ≃ Psrc0_in ⊕ Psrc0_gate :=
        { toFun := fun ⟨⟨k, hk⟩, hne⟩ =>
            if hkn : k < n then Sum.inl ⟨⟨k, hkn⟩, hne⟩
            else Sum.inr ⟨⟨k - n, by omega⟩, by
              simpa [show n + (k - n) = k by omega] using hne⟩
          invFun := fun
            | Sum.inl ⟨k, hne⟩ => ⟨⟨k.val, by omega⟩, hne⟩
            | Sum.inr ⟨g, hne⟩ => ⟨⟨n + g.val, by omega⟩, hne⟩
          left_inv := fun ⟨⟨k, hk⟩, hne⟩ => by
            dsimp only; split_ifs with hkn
            · rfl
            · ext; dsimp only; omega
          right_inv := fun s => by
            rcases s with ⟨⟨k, hk⟩, hne⟩ | ⟨⟨g, hg⟩, hne⟩
            · simp [hk]
            · have hnot : ¬ n + g < n := by omega
              simp [hnot] }
      let eFinN : Fin n ≃
          { k : Fin n // (wireUses C ⟨k.val, by omega⟩) ≠ [] } ⊕ Psrc0_in :=
        { toFun := fun k =>
            if h : (wireUses C ⟨k.val, by omega⟩) ≠ [] then Sum.inl ⟨k, h⟩
            else Sum.inr ⟨k, h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun k => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by rcases s with ⟨k, h⟩ | ⟨k, h⟩ <;> simp [h] }
      let eFinG : Fin C.numGates ≃
          { g : Fin C.numGates // (wireUses C ⟨n + g.val, by omega⟩) ≠ [] } ⊕ Psrc0_gate :=
        { toFun := fun g =>
            if h : (wireUses C ⟨n + g.val, by omega⟩) ≠ [] then Sum.inl ⟨g, h⟩
            else Sum.inr ⟨g, h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun g => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by rcases s with ⟨g, h⟩ | ⟨g, h⟩ <;> simp [h] }
      let eSplitSrc : (Psrc0 → Bool) ≃ (Psrc0_in → Bool) × (Psrc0_gate → Bool) :=
        { toFun := fun f => (fun k => f (ePsrc0.symm (Sum.inl k)),
                             fun g => f (ePsrc0.symm (Sum.inr g)))
          invFun := fun p u => match ePsrc0 u with
            | Sum.inl k => p.1 k
            | Sum.inr g => p.2 g
          left_inv := fun f => funext fun u => by
            cases h : ePsrc0 u with
            | inl k => dsimp only; rw [h]; dsimp only; rw [← h, ePsrc0.symm_apply_apply]
            | inr g => dsimp only; rw [h]; dsimp only; rw [← h, ePsrc0.symm_apply_apply]
          right_inv := fun p => Prod.ext (funext fun k => by simp) (funext fun g => by simp) }
      rw [Fintype.sum_equiv eSplitSrc _ (fun p =>
        ((∏ k : { k : Fin n // (wireUses C ⟨k.val, by omega⟩) ≠ [] },
            if wSrc ⟨⟨k.1.val, by omega⟩, k.2⟩ = x k.1 then (1 : ZMod 2) else 0) *
          (∏ k : Psrc0_in, if p.1 k = x k.1 then (1 : ZMod 2) else 0)) *
        ((∏ g : { g : Fin C.numGates // (wireUses C ⟨n + g.val, by omega⟩) ≠ [] },
            if wSrc ⟨⟨n + g.1.val, by omega⟩, g.2⟩ =
                (C.gates g.1).tt (wTap (.gateIn1 g.1)) (wTap (.gateIn2 g.1))
            then (1 : ZMod 2) else 0) *
          (∏ g : Psrc0_gate,
            if p.2 g = (C.gates g.1).tt (wTap (.gateIn1 g.1)) (wTap (.gateIn2 g.1))
            then (1 : ZMod 2) else 0)) *
        (∏ c : WireConsumer n C.numGates,
          let kw := consumerWire C c
          let idx := consumerChainIdx C c
          let incoming :=
            if h0 : idx = 0 then
              if hk : (wireUses C kw) ≠ [] then wSrc ⟨kw, hk⟩ else false
            else
              let cPrev := (wireUses C kw)[idx - 1]'(by
                dsimp only [idx, kw]; have := consumerChainIdx_lt C c; omega)
              if hcPrev : consumerChainIdx C cPrev + 1 <
                  (wireUses C (consumerWire C cPrev)).length
              then wChain ⟨cPrev, hcPrev⟩ else false
          if hc : idx + 1 < (wireUses C kw).length then
            if incoming = wChain ⟨c, hc⟩ ∧ incoming = wTap c then (1 : ZMod 2) else 0
          else
            if incoming = wTap c then (1 : ZMod 2) else 0) *
        (if wTap .circOut = true then (1 : ZMod 2) else 0))]
      · rw [Fintype.sum_prod_type]
        have h1 : (∑ p1 : Psrc0_in → Bool, ∏ k : Psrc0_in,
            if p1 k = x k.1 then (1 : ZMod 2) else 0) = 1 := by
          rw [← Fintype.prod_sum (fun (k : Psrc0_in) (b : Bool) =>
            if b = x k.1 then (1 : ZMod 2) else 0)]
          exact Finset.prod_eq_one fun k _ => sum_bool_eq_rhs _
        have h2 : (∑ p2 : Psrc0_gate → Bool, ∏ g : Psrc0_gate,
            if p2 g = (C.gates g.1).tt (wTap (.gateIn1 g.1)) (wTap (.gateIn2 g.1))
            then (1 : ZMod 2) else 0) = 1 := by
          rw [← Fintype.prod_sum (fun (g : Psrc0_gate) (b : Bool) =>
            if b = (C.gates g.1).tt (wTap (.gateIn1 g.1)) (wTap (.gateIn2 g.1))
            then (1 : ZMod 2) else 0)]
          exact Finset.prod_eq_one fun g _ => sum_bool_eq_rhs _
        have hin : (∏ k : { k : Fin n // (wireUses C ⟨k.val, by omega⟩) ≠ [] },
            if wSrc ⟨⟨k.1.val, by omega⟩, k.2⟩ = x k.1 then (1 : ZMod 2) else 0) =
            ∏ k : Fin n, if h : (wireUses C ⟨k.val, by omega⟩) ≠ [] then
              if wSrc ⟨⟨k.val, by omega⟩, h⟩ = x k then (1 : ZMod 2) else 0 else 1 := by
          symm
          rw [Fintype.prod_equiv eFinN _ (fun s => match s with
            | Sum.inl k => if wSrc ⟨⟨k.1.val, by omega⟩, k.2⟩ = x k.1 then 1 else 0
            | Sum.inr _ => (1 : ZMod 2))]
          · rw [Fintype.prod_sum_type]; simp
          · intro k
            by_cases h : (wireUses C ⟨k.val, by omega⟩) ≠ []
            · dsimp only [eFinN, Equiv.coe_fn_mk]; rw [dif_pos h, dif_pos h]
            · dsimp only [eFinN, Equiv.coe_fn_mk]; rw [dif_neg h, dif_neg h]
        have hgate : (∏ g : { g : Fin C.numGates //
              (wireUses C ⟨n + g.val, by omega⟩) ≠ [] },
            if wSrc ⟨⟨n + g.1.val, by omega⟩, g.2⟩ =
                (C.gates g.1).tt (wTap (.gateIn1 g.1)) (wTap (.gateIn2 g.1))
            then (1 : ZMod 2) else 0) =
            ∏ g : Fin C.numGates, if h : (wireUses C ⟨n + g.val, by omega⟩) ≠ [] then
              if wSrc ⟨⟨n + g.val, by omega⟩, h⟩ =
                  (C.gates g).tt (wTap (.gateIn1 g)) (wTap (.gateIn2 g))
              then (1 : ZMod 2) else 0 else 1 := by
          symm
          rw [Fintype.prod_equiv eFinG _ (fun s => match s with
            | Sum.inl g => if wSrc ⟨⟨n + g.1.val, by omega⟩, g.2⟩ =
                (C.gates g.1).tt (wTap (.gateIn1 g.1)) (wTap (.gateIn2 g.1)) then 1 else 0
            | Sum.inr _ => (1 : ZMod 2))]
          · rw [Fintype.prod_sum_type]; simp
          · intro g
            by_cases h : (wireUses C ⟨n + g.val, by omega⟩) ≠ []
            · dsimp only [eFinG, Equiv.coe_fn_mk]; rw [dif_pos h, dif_pos h]
            · dsimp only [eFinG, Equiv.coe_fn_mk]; rw [dif_neg h, dif_neg h]
        have hfactor : ∀ (A1 A2 T1 T2 : ZMod 2)
            (B1 : (Psrc0_in → Bool) → ZMod 2) (B2 : (Psrc0_gate → Bool) → ZMod 2),
            (∑ p1, B1 p1) = 1 → (∑ p2, B2 p2) = 1 →
            (∑ p1, ∑ p2, ((A1 * B1 p1) * (A2 * B2 p2)) * T1 * T2) = A1 * A2 * T1 * T2 := by
          intro A1 A2 T1 T2 B1 B2 hb1 hb2
          have h2' : ∀ p1, (∑ p2, ((A1 * B1 p1) * (A2 * B2 p2)) * T1 * T2) =
              (A1 * A2 * T1 * T2) * B1 p1 := by
            intro p1
            calc (∑ p2, ((A1 * B1 p1) * (A2 * B2 p2)) * T1 * T2)
                = ∑ p2, ((A1 * A2 * T1 * T2) * B1 p1) * B2 p2 :=
                    Finset.sum_congr rfl fun p2 _ => by ring
              _ = ((A1 * A2 * T1 * T2) * B1 p1) * ∑ p2, B2 p2 := by rw [← Finset.mul_sum]
              _ = (A1 * A2 * T1 * T2) * B1 p1 := by rw [hb2, mul_one]
          calc (∑ p1, ∑ p2, ((A1 * B1 p1) * (A2 * B2 p2)) * T1 * T2)
              = ∑ p1, (A1 * A2 * T1 * T2) * B1 p1 := Finset.sum_congr rfl fun p1 _ => h2' p1
            _ = (A1 * A2 * T1 * T2) * ∑ p1, B1 p1 := by rw [← Finset.mul_sum]
            _ = A1 * A2 * T1 * T2 := by rw [hb1, mul_one]
        rw [hfactor _ _ _ _ _ _ h1 h2, hin, hgate]
        rfl
      · intro x_1
        congr 1
        congr 1
        congr 1
        · rw [Fintype.prod_equiv eFinN _ (fun s => match s with
            | Sum.inl k => if wSrc ⟨⟨k.1.val, by omega⟩, k.2⟩ = x k.1 then 1 else 0
            | Sum.inr k => if x_1 (ePsrc0.symm (Sum.inl k)) = x k.1 then 1 else 0)]
          · exact Fintype.prod_sum_type _
          · intro k
            by_cases h : (wireUses C ⟨k.val, by omega⟩) ≠ []
            · dsimp only [eFinN, Equiv.coe_fn_mk]
              rw [dif_pos h]
              simp only [eSrc, Equiv.coe_fn_symm_mk, dif_pos h]
            · dsimp only [eFinN, Equiv.coe_fn_mk]
              rw [dif_neg h]
              simp only [eSrc, ePsrc0, Equiv.coe_fn_symm_mk, dif_neg h]
        · rw [Fintype.prod_equiv eFinG _ (fun s => match s with
            | Sum.inl g => if wSrc ⟨⟨n + g.1.val, by omega⟩, g.2⟩ =
                (C.gates g.1).tt (wTap (.gateIn1 g.1)) (wTap (.gateIn2 g.1)) then 1 else 0
            | Sum.inr g => if x_1 (ePsrc0.symm (Sum.inr g)) =
                (C.gates g.1).tt (wTap (.gateIn1 g.1)) (wTap (.gateIn2 g.1)) then 1 else 0)]
          · exact Fintype.prod_sum_type _
          · intro g
            by_cases h : (wireUses C ⟨n + g.val, by omega⟩) ≠ []
            · dsimp only [eFinG, Equiv.coe_fn_mk]
              rw [dif_pos h]
              simp only [eSrc, Equiv.coe_fn_symm_mk, dif_pos h]
            · dsimp only [eFinG, Equiv.coe_fn_mk]
              rw [dif_neg h]
              simp only [eSrc, ePsrc0, Equiv.coe_fn_symm_mk, dif_neg h]
    exact hinner
  · intro wSrc
    simp [eSrc.symm_apply_apply]

/-- Exact `Z_eval = ClosedVal` equivalence on `pairedCircuitBaseNet`: summing `bundledCircuitFactor`
over all supply assignments equals the paired diagonalization circuit sum `Z_eval`. -/
theorem bundledCircuit_closedVal_eq_Zeval (M w eBeta eHigh eu A L : ℕ)
    (hw : 0 < w) (hL : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (h4w : 4 * w ≤ M / 2)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2))
    (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ) :
    let G := pairedCircuitBaseNet (M / 2) eBeta eHigh eu w A L hL hRu hfit C
    (∑ s : ((e : G.E) → Fin (G.w e) → ZMod 2),
      ∏ v : G.V, bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc v
        (sharedSupOnBase s)) =
    ∑ x : PairedTraceVars w (2 ^ (eBeta + eHigh)) (2 ^ eu) L,
      ∏ i : Fin (2 ^ (eBeta + eHigh)),
        if C.eval (pairedInput M w (2 ^ (eBeta + eHigh)) A (2 ^ eu) L Dc x i)
        then (1 : ZMod 2) else 0 := by
  intro G
  let R := 2 ^ (eBeta + eHigh)
  let u := 2 ^ eu
  let n := M / 2
  let Psrc := { k : Fin (n + C.numGates) // (wireUses C k) ≠ [] }
  let Pch := { c : WireConsumer n C.numGates //
    consumerChainIdx C c + 1 < (wireUses C (consumerWire C c)).length }
  let eAssign : ((e : G.E) → Fin (G.w e) → ZMod 2) ≃
      PairedTraceVars w R u L ×
        (Fin (2 ^ eHigh) → Fin (2 ^ eBeta) → (Psrc → Bool) × (Pch → Bool) ×
          (WireConsumer n C.numGates → Bool)) :=
    { toFun := fun s =>
        (⟨fun i j d b =>
            let p := splitProcEquiv eBeta eHigh i
            zmod2EquivBool (s (.localTrace p.2 j d b) p.1),
          fun i j m d b =>
            let p := splitProcEquiv eBeta eHigh i
            zmod2EquivBool (s (.commTrace p.2 j m d b) p.1)⟩,
         fun vh low =>
           (fun k => zmod2EquivBool (s (.src vh k) low),
            fun c => zmod2EquivBool (s (.chain vh c) low),
            fun c => zmod2EquivBool (s (.tap vh c) low)))
      invFun := fun ⟨x, ws⟩ e low =>
        match e with
        | .src vh k => zmod2EquivBool.symm ((ws vh low).1 k)
        | .chain vh c => zmod2EquivBool.symm ((ws vh low).2.1 c)
        | .tap vh c => zmod2EquivBool.symm ((ws vh low).2.2 c)
        | .localTrace vh j d b =>
          zmod2EquivBool.symm (x.localBits ((splitProcEquiv eBeta eHigh).symm (low, vh)) j d b)
        | .commTrace vh j m d b =>
          zmod2EquivBool.symm (x.commBits ((splitProcEquiv eBeta eHigh).symm (low, vh)) j m d b)
      left_inv := fun s => funext fun e => funext fun low => by
        cases e with
        | src _ _ | chain _ _ | tap _ _ => simp
        | localTrace vh j d b =>
          simp only [zmod2EquivBool.symm_apply_apply]
          erw [(splitProcEquiv eBeta eHigh).apply_symm_apply]
        | commTrace vh j m d b =>
          simp only [zmod2EquivBool.symm_apply_apply]
          erw [(splitProcEquiv eBeta eHigh).apply_symm_apply]
      right_inv := fun ⟨x, ws⟩ => by
        cases x with | mk lb cb =>
        refine Prod.ext (by
          dsimp only
          congr 1
          · funext i j d b; simp [(splitProcEquiv eBeta eHigh).symm_apply_apply]
          · funext i j m d b; simp [(splitProcEquiv eBeta eHigh).symm_apply_apply])
          (funext fun vh => funext fun low => Prod.ext
            (funext fun k => by simp)
            (Prod.ext (funext fun c => by simp) (funext fun c => by simp))) }
  rw [Fintype.sum_equiv eAssign _ (fun p =>
    ∏ vh : Fin (2 ^ eHigh), ∏ low : Fin (2 ^ eBeta),
      usedCircuitSiteProd C
        (pairedInput M w R A u L Dc p.1 ((splitProcEquiv eBeta eHigh).symm (low, vh)))
        (p.2 vh low).1 (p.2 vh low).2.1 (p.2 vh low).2.2)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.prod_sum (fun (vh : Fin (2 ^ eHigh))
        (f : Fin (2 ^ eBeta) → (Psrc → Bool) × (Pch → Bool) ×
          (WireConsumer n C.numGates → Bool)) =>
      ∏ low : Fin (2 ^ eBeta),
        usedCircuitSiteProd C
          (pairedInput M w R A u L Dc x ((splitProcEquiv eBeta eHigh).symm (low, vh)))
          (f low).1 (f low).2.1 (f low).2.2)]
    have hlow_sum : ∀ vh : Fin (2 ^ eHigh),
        (∑ f : Fin (2 ^ eBeta) → (Psrc → Bool) × (Pch → Bool) ×
            (WireConsumer n C.numGates → Bool),
          ∏ low : Fin (2 ^ eBeta),
            usedCircuitSiteProd C
              (pairedInput M w R A u L Dc x ((splitProcEquiv eBeta eHigh).symm (low, vh)))
              (f low).1 (f low).2.1 (f low).2.2) =
        ∏ low : Fin (2 ^ eBeta),
          if C.eval (pairedInput M w R A u L Dc x ((splitProcEquiv eBeta eHigh).symm (low, vh)))
          then (1 : ZMod 2) else 0 := by
      intro vh
      rw [← Fintype.prod_sum (fun (low : Fin (2 ^ eBeta))
          (ws0 : (Psrc → Bool) × (Pch → Bool) × (WireConsumer n C.numGates → Bool)) =>
        usedCircuitSiteProd C
          (pairedInput M w R A u L Dc x ((splitProcEquiv eBeta eHigh).symm (low, vh)))
          ws0.1 ws0.2.1 ws0.2.2)]
      refine Finset.prod_congr rfl fun low _ => ?_
      simp_rw [Fintype.sum_prod_type]
      exact b2Circuit_usedWires_sum_eq C _
    simp_rw [hlow_sum]
    rw [← Fintype.prod_prod_type']
    symm
    refine Fintype.prod_equiv ((splitProcEquiv eBeta eHigh).trans (Equiv.prodComm _ _)) _ _
      fun i => ?_
    dsimp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap]
    rw [(splitProcEquiv eBeta eHigh).symm_apply_apply]
  · intro s
    change (∏ v : Fin (2 ^ eHigh) × CircuitSite n C.numGates,
      bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc v (sharedSupOnBase s)) = _
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun vh _ => ?_
    let eSite : CircuitSite n C.numGates ≃
        Fin n ⊕ Fin C.numGates ⊕ WireConsumer n C.numGates ⊕ Unit :=
      { toFun := fun
          | .inPin k => Sum.inl k
          | .gateSite g => Sum.inr (Sum.inl g)
          | .chainSite c => Sum.inr (Sum.inr (Sum.inl c))
          | .outSite => Sum.inr (Sum.inr (Sum.inr ()))
        invFun := fun
          | Sum.inl k => .inPin k
          | Sum.inr (Sum.inl g) => .gateSite g
          | Sum.inr (Sum.inr (Sum.inl c)) => .chainSite c
          | Sum.inr (Sum.inr (Sum.inr ())) => .outSite
        left_inv := fun st => by cases st <;> rfl
        right_inv := fun st => by rcases st with k | (g | (c | ⟨⟩)) <;> rfl }
    rw [Fintype.prod_equiv eSite _ (fun st => match st with
      | Sum.inl k => bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
          (vh, .inPin k) (sharedSupOnBase s)
      | Sum.inr (Sum.inl g) => bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
          (vh, .gateSite g) (sharedSupOnBase s)
      | Sum.inr (Sum.inr (Sum.inl c)) =>
        bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
          (vh, .chainSite c) (sharedSupOnBase s)
      | Sum.inr (Sum.inr (Sum.inr ())) =>
        bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
          (vh, .outSite) (sharedSupOnBase s)) (fun st => by cases st <;> rfl)]
    simp_rw [Fintype.prod_sum_type]
    have hIn : (∏ k : Fin n, bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
          (vh, .inPin k) (sharedSupOnBase s)) =
        ∏ low : Fin (2 ^ eBeta), ∏ k : Fin n,
          if h : (wireUses C ⟨k.val, by omega⟩) ≠ [] then
            if ((eAssign s).2 vh low).1 ⟨⟨k.val, by omega⟩, h⟩ =
                pairedInput M w R A u L Dc (eAssign s).1
                  ((splitProcEquiv eBeta eHigh).symm (low, vh)) k
            then (1 : ZMod 2) else 0
          else 1 := by
      have hcomm : (∏ k : Fin n, bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
            (vh, .inPin k) (sharedSupOnBase s)) =
          ∏ k : Fin n, ∏ low : Fin (2 ^ eBeta),
            if h : (wireUses C ⟨k.val, by omega⟩) ≠ [] then
              if ((eAssign s).2 vh low).1 ⟨⟨k.val, by omega⟩, h⟩ =
                  pairedInput M w R A u L Dc (eAssign s).1
                    ((splitProcEquiv eBeta eHigh).symm (low, vh)) k
              then (1 : ZMod 2) else 0
            else 1 := by
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp only [bundledCircuitFactor]
        split_ifs with huse
        · refine Finset.prod_congr rfl fun low _ => ?_
          have hsig_eq :
              (match traceBitSlotInfo w A (2 ^ eu) L k.val with
              | some (.local0 j d b) =>
                zmod2EquivBool ((sharedSupOnBase s (.localTrace vh j d b)).1 low)
              | some (.local1 j d b) =>
                zmod2EquivBool ((sharedSupOnBase s (.localTrace vh j d b)).2 low)
              | some (.commSend j m d b) =>
                zmod2EquivBool ((sharedSupOnBase s (.commTrace vh j m d b)).1 low)
              | some (.commRecv j m d b) =>
                let mask := (diagMaskList L).getD m.val 0
                let mLow := mask % 2 ^ eBeta
                let low' : Fin (2 ^ eBeta) :=
                  ⟨low.val ^^^ mLow, Nat.xor_lt_two_pow low.isLt
                    (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
                let pm := commMateHighJ eBeta eHigh eu L vh j m
                zmod2EquivBool ((sharedSupOnBase s (.commTrace pm.1 pm.2 m d b)).2 low')
              | none => pairedInputFixedBit M w eBeta eHigh (2 ^ eu) A L Dc low vh k) =
              pairedInput M w R A u L Dc (eAssign s).1
                ((splitProcEquiv eBeta eHigh).symm (low, vh)) k := by
            have ht := pairedInput_eq_traceBit_of_slotInfo (M := M) (w := w) (eBeta := eBeta)
              (eHigh := eHigh) (eu := eu) (A := A) (L := L) hL hRu h4w hfit Dc (eAssign s).1
              low vh k
            cases hinfo : traceBitSlotInfo w A (2 ^ eu) L k.val with
            | none =>
              exact (pairedInput_eq_fixedBit_of_slotInfo_none hw hL Dc (eAssign s).1 low vh k
                hinfo).symm
            | some kind =>
              dsimp only at ht
              rw [hinfo] at ht
              cases kind with
              | local0 j d b =>
                rw [ht]
                simp only [sharedSupOnBase, eAssign, Equiv.coe_fn_mk]
                erw [(splitProcEquiv eBeta eHigh).apply_symm_apply]
              | local1 j d b =>
                rw [ht]
                simp only [sharedSupOnBase, eAssign, Equiv.coe_fn_mk]
                erw [(splitProcEquiv eBeta eHigh).apply_symm_apply]
              | commSend j m d b =>
                rw [ht]
                simp only [sharedSupOnBase, eAssign, Equiv.coe_fn_mk]
                erw [(splitProcEquiv eBeta eHigh).apply_symm_apply]
              | commRecv j m d b =>
                rw [ht]
                have hmate := commMateHighJ_eq_xor_mate (_M := M) (_w := w) (eBeta := eBeta)
                  (eHigh := eHigh) (eu := eu) (_A := A) (L := L) hL hRu low vh j m
                dsimp only at hmate
                rw [hmate.1, hmate.2]
                simp only [sharedSupOnBase, eAssign, Equiv.coe_fn_mk]
                erw [(splitProcEquiv eBeta eHigh).apply_symm_apply]
          rw [hsig_eq]
          rfl
        · simp
      rw [hcomm, Finset.prod_comm]
    have hGate : (∏ g : Fin C.numGates, bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
          (vh, .gateSite g) (sharedSupOnBase s)) =
        ∏ low : Fin (2 ^ eBeta), ∏ g : Fin C.numGates,
          if h : (wireUses C ⟨n + g.val, by omega⟩) ≠ [] then
            if ((eAssign s).2 vh low).1 ⟨⟨n + g.val, by omega⟩, h⟩ =
                (C.gates g).tt (((eAssign s).2 vh low).2.2 (.gateIn1 g))
                  (((eAssign s).2 vh low).2.2 (.gateIn2 g))
            then (1 : ZMod 2) else 0
          else 1 := by
      have hcomm : (∏ g : Fin C.numGates,
            bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
            (vh, .gateSite g) (sharedSupOnBase s)) =
          ∏ g : Fin C.numGates, ∏ low : Fin (2 ^ eBeta),
            if h : (wireUses C ⟨n + g.val, by omega⟩) ≠ [] then
              if ((eAssign s).2 vh low).1 ⟨⟨n + g.val, by omega⟩, h⟩ =
                  (C.gates g).tt (((eAssign s).2 vh low).2.2 (.gateIn1 g))
                    (((eAssign s).2 vh low).2.2 (.gateIn2 g))
              then (1 : ZMod 2) else 0
            else 1 := by
        refine Finset.prod_congr rfl fun g _ => ?_
        dsimp only [bundledCircuitFactor]
        split_ifs <;> [rfl; simp]
      rw [hcomm, Finset.prod_comm]
    have hChain : (∏ c : WireConsumer n C.numGates,
          bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
            (vh, .chainSite c) (sharedSupOnBase s)) =
        ∏ low : Fin (2 ^ eBeta), ∏ c : WireConsumer n C.numGates,
          let kw := consumerWire C c
          let idx := consumerChainIdx C c
          let incoming :=
            if h0 : idx = 0 then
              if hk : (wireUses C kw) ≠ [] then ((eAssign s).2 vh low).1 ⟨kw, hk⟩ else false
            else
              let cPrev := (wireUses C kw)[idx - 1]'(by
                dsimp only [idx, kw]; have := consumerChainIdx_lt C c; omega)
              if hcPrev : consumerChainIdx C cPrev + 1 <
                  (wireUses C (consumerWire C cPrev)).length
              then ((eAssign s).2 vh low).2.1 ⟨cPrev, hcPrev⟩
              else false
          if hc : idx + 1 < (wireUses C kw).length then
            if incoming = ((eAssign s).2 vh low).2.1 ⟨c, hc⟩ ∧
                incoming = ((eAssign s).2 vh low).2.2 c then (1 : ZMod 2) else 0
          else
            if incoming = ((eAssign s).2 vh low).2.2 c then (1 : ZMod 2) else 0 := by
      exact Finset.prod_comm
    have hOut : (∏ _ : Unit, bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
          (vh, .outSite) (sharedSupOnBase s)) =
        ∏ low : Fin (2 ^ eBeta),
          if ((eAssign s).2 vh low).2.2 .circOut = true then (1 : ZMod 2) else 0 := by
      rw [Fintype.prod_unique (fun _ : Unit =>
        bundledCircuitFactor M w eBeta eHigh eu A L hL hRu hfit C Dc
          (vh, .outSite) (sharedSupOnBase s))]
      rfl
    rw [hIn, hGate, hChain, hOut]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun low _ => ?_
    dsimp only [usedCircuitSiteProd]
    ring

lemma card_pairedCircuitBaseNet_V (n eBeta eHigh eu w A L : ℕ)
    (hL : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    Fintype.card (pairedCircuitBaseNet n eBeta eHigh eu w A L hL hRu hfit C).V =
      2 ^ eHigh * (n + 3 * C.numGates + 2) := by
  change Fintype.card (Fin (2 ^ eHigh) × CircuitSite n C.numGates) = _
  rw [Fintype.card_prod, Fintype.card_fin, card_circuitSite]

lemma card_pairedCircuitBaseNet_E_le (n eBeta eHigh eu w A L : ℕ)
    (hL : 1 ≤ L) (hRu : 2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n)
    (C : ModelTransfer.B2Circuit n) :
    Fintype.card (pairedCircuitBaseNet n eBeta eHigh eu w A L hL hRu hfit C).E ≤
      2 ^ eHigh * (3 * n + 5 * C.numGates + 2) := by
  have htrace : 4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n := by omega
  exact card_pairedCircuitEdge_le C hL htrace


end Superlinear.CompressionBridge
