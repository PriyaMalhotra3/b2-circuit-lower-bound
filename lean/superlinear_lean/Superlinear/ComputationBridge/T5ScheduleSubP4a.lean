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

public import Superlinear.ComputationBridge.T5SchedulePart4

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

def QBP4AB_qb (k : ℕ) : QCircuitBuilder :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let _p_b62 := (List.range (8 + lQ)).foldl
    (qEntStep p3.2.2 ((initW.drop 0).take k)) (p3.1, [])
  let b62 := _p_b62.1; let entBits := _p_b62.2
  let nb := fun bi x y =>
    let (bi1, xy) := qBuildGateMask bi x y 8
    qBuildGateMask bi1 xy xy 3
  let _p_b63 := nb b62 (entBits.getD 0 0) (entBits.getD 1 0)
  let b63 := _p_b63.1
  let _p_b64 := nb b63 (entBits.getD 2 0) (entBits.getD 3 0)
  let b64 := _p_b64.1
  let _p_b65 := nb b64 (entBits.getD 4 0) (entBits.getD 5 0)
  let b65 := _p_b65.1
  (nb b65 (entBits.getD 6 0) (entBits.getD 7 0)).1
def QBP4AB_ex (cfg : MiniCfg) (k gatesPtr : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let _p_b62 := (List.range (8 + lQ)).foldl
    (qEntStep p3.2.2 ((initW.drop 0).take k)) (p3.1, [])
  let b62 := _p_b62.1; let entBits := _p_b62.2
  let nb := fun bi x y =>
    let (bi1, xy) := qBuildGateMask bi x y 8
    qBuildGateMask bi1 xy xy 3
  let _p_b63 := nb b62 (entBits.getD 0 0) (entBits.getD 1 0)
  let b63 := _p_b63.1; let wwOk := _p_b63.2
  let _p_b64 := nb b63 (entBits.getD 2 0) (entBits.getD 3 0)
  let b64 := _p_b64.1; let mdOk := _p_b64.2
  let _p_b65 := nb b64 (entBits.getD 4 0) (entBits.getD 5 0)
  let b65 := _p_b65.1; let mwOk := _p_b65.2
  let _p_mkOk := nb b65 (entBits.getD 6 0) (entBits.getD 7 0)
  let mkOk := _p_mkOk.2
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) entBits ∧
  env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rW0 = p2.2.2.2.1 ∧
  env rT3 = p2.2.2.2.2.1 ∧ env rW2 = p3.2.1 ∧
  env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0 ∧
  env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk

private def QBP4A1_qb (k : ℕ) : QCircuitBuilder :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let _p_b62 := (List.range (8 + lQ)).foldl
    (qEntStep p3.2.2 ((initW.drop 0).take k)) (p3.1, [])
  let b62 := _p_b62.1
  b62

private def QBP4A1_ex (cfg : MiniCfg) (k gatesPtr : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let _p_b62 := (List.range (8 + lQ)).foldl
    (qEntStep p3.2.2 ((initW.drop 0).take k)) (p3.1, [])
  let entBits := _p_b62.2
  (env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧
    env rW0 = p2.2.2.2.1 ∧ env rT3 = p2.2.2.2.2.1 ∧ env rW2 = p3.2.1) ∧
  (gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) entBits)

private def QBP4A1_del (k : ℕ) : ℕ :=
  let Δ61 := 24576 * (k + 2) ^ 3 + 865000 * (k + 2) ^ 2 + 467500 * (k + 2) + 47000
  let stepEnt := (5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 1200 +
    (5 * (k + 2)) * (k + 2) * 2200 + (5 * (k + 2)) * (7 * (k + 2)) * 3200 +
    (5 * (k + 2)) * 1700 + 410
  Δ61 + 22 + stepEnt

attribute [local irreducible] qbCall qbCallB qbG qbNotBoth qbAndFold qbSet qbAlloc qbStore
  qBuildLtVecBE qBuildEqVec qBuildEqConstBE qBuildMulConstBE qBuildAddConstBE qAddVecCInBE
  qMaskFoldStep qEntStep qTapeSymCore qStepHeadCore qWtStep
  qBuildSelectFromArray qFoldListPure qBuildGateMask
private theorem qb_sq_le_cube (k : ℕ) : (k + 2) ^ 2 ≤ (k + 2) ^ 3 := by
  calc (k + 2) ^ 2 = (k + 2) ^ 2 * 1 := (Nat.mul_one _).symm
    _ ≤ (k + 2) ^ 2 * (k + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (k + 2) ^ 3 := by ring
private theorem qBuildAddConstBE_len (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    (qBuildAddConstBE b xs c).2.length = xs.length :=
  (qBuildAddConstBE_gates_len b xs c).2
private theorem qBuildMulConstBE_len (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    (qBuildMulConstBE b xs c).2.length = xs.length :=
  (qBuildMulConstBE_gates_len b xs c).2
private theorem qAddVecCInBE_zero_len (b : QCircuitBuilder) (xs ys : List ℕ) :
    (qAddVecCInBE b xs ys 0).2.length = min xs.length ys.length := by
  rw [qAddVecCInBE_zero]; exact (qBuildAddVecBE_gates_len b xs ys).2
private theorem qb_arr_init_pad {cfg : MiniCfg} {mem : List ℕ} {p bw n m lH : ℕ}
    (h : ArrOk cfg mem p
      (List.replicate (bw - n) 0 ++ (((List.range lH).map (2 + ·)).drop m).take n))
    (hl : m + n ≤ lH) :
    ArrOk cfg mem p
      (List.replicate (bw - ((((List.range lH).map (2 + ·)).drop m).take n).length) 0 ++
        (((List.range lH).map (2 + ·)).drop m).take n) := by
  rw [List.length_take, List.length_drop, List.length_map, List.length_range,
    Nat.min_eq_left (by omega)]
  exact h
private theorem qb_mono_del {lib prog : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {Δ0 Δ1 Δ2 : ℕ} {qb0 qb1 : QCircuitBuilder}
    {E0 E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop} {t : ℕ}
    (hDel : Δ1 ≤ Δ2) (hE : ∀ mem env, E1 mem env → E2 mem env)
    (h : MiniStateOk lib prog cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ0 qb0 E0)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ1 qb1 E1) t) :
    MiniStateOk lib prog cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ0 qb0 E0)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ2 qb1 E2) t :=
  miniStateOk_mono (fun _ h0 => h0)
    (fun _ ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi, hex⟩ =>
      ⟨Mut, env, hO, hBM, ⟨hmf.1, hmf.2.1, Nat.le_trans hmf.2.2 (Nat.add_le_add_left hDel _)⟩,
        hbm, hb1, hs0, hfp', hb2', hgi, hE _ _ hex⟩) le_rfl h

private theorem qbP4A_tail {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000)
        (QBP4AB_qb k) (QBP4AB_ex cfg k gatesPtr))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbSet rT1 (.load (.var rT0)),
        qbSet rT2 (.load (.bin .add (.var rT0) (.const 1))),
        qbNotBoth offs.offQBGate rW3 (.var rT1) (.var rT2),
        qbSet rT4 (.load (.bin .add (.var rT0) (.const 2))),
        qbSet rT5 (.load (.bin .add (.var rT0) (.const 3))),
        qbNotBoth offs.offQBGate rW4 (.var rT4) (.var rT5),
        qbSet rT4 (.load (.bin .add (.var rT0) (.const 4))),
        qbSet rT5 (.load (.bin .add (.var rT0) (.const 5))),
        qbNotBoth offs.offQBGate rW5 (.var rT4) (.var rT5),
        qbSet rT4 (.load (.bin .add (.var rT0) (.const 6))),
        qbSet rT5 (.load (.bin .add (.var rT0) (.const 7))),
        qbNotBoth offs.offQBGate rW6 (.var rT4) (.var rT5),
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP4A1_del k) (QBP4A1_qb k) (QBP4A1_ex cfg k gatesPtr))
      Post (1860 + tNext) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hStart hcont
  have ⟨_, _, _, _, _, _, hb1S, _, hfp, hb2, _, _⟩ := hStart
  have hwBnd := hb1S.hwBnd
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let jobSlice := (initW.drop 0).take k
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let b61 := p3.1; let wkValid := p3.2.1; let entOff := p3.2.2
  let hdrOk := p2.2.1; let acceptStepOk := p2.2.2.1
  let canStep := p2.2.2.2.1; let nuClk0 := p2.2.2.2.2.1
  let _p_b62 := (List.range (8 + lQ)).foldl (qEntStep entOff jobSlice) (b61, [])
  let b62 := _p_b62.1; let entBits := _p_b62.2
  let nb := fun bi x y =>
    let (bi1, xy) := qBuildGateMask bi x y 8
    qBuildGateMask bi1 xy xy 3
  let _p_b63 := nb b62 (entBits.getD 0 0) (entBits.getD 1 0)
  let b63 := _p_b63.1; let wwOk := _p_b63.2
  let _p_b64 := nb b63 (entBits.getD 2 0) (entBits.getD 3 0)
  let b64 := _p_b64.1; let mdOk := _p_b64.2
  let _p_b65 := nb b64 (entBits.getD 4 0) (entBits.getD 5 0)
  let b65 := _p_b65.1; let mwOk := _p_b65.2
  let _p_b66 := nb b65 (entBits.getD 6 0) (entBits.getD 7 0)
  let b66 := _p_b66.1; let mkOk := _p_b66.2
  have hbwB := buildQStep_bw_bounds k
  have hlQ1 : 1 ≤ lQ := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hLjob : jobSlice.length = k := by
    simp [jobSlice, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLentOff : entOff.length = bw := by
    dsimp only [entOff, p3, qbP3Pure]
    simp only [qBuildAddConstBE_len, qBuildMulConstBE_len, qAddVecCInBE_zero_len,
      List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    have hu : p2.2.2.2.2.2.2.length = bw := by
      dsimp only [p2, qbP2Pure]
      exact padBE_length bw _ (by simp [List.length_take]; omega)
    have hbw2 := hbwB.2.2.1; rw [hu]; dsimp only [bw, lQ] at hbw2 ⊢; omega
  have hLentB : entBits.length = 8 + lQ := by
    have hs := (qEntFold_stats entOff jobSlice b61 (List.range (8 + lQ))).2.2.1
    rw [List.length_range] at hs; exact hs
  have hi62 : qGateInv b61 b62 := qEntFold_gateInv _ _ _ _
  have hi63a : qGateInv b62 (qBuildGateMask b62 (entBits.getD 0 0) (entBits.getD 1 0) 8).1 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi63b : qGateInv (qBuildGateMask b62 (entBits.getD 0 0) (entBits.getD 1 0) 8).1 b63 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi64a : qGateInv b63 (qBuildGateMask b63 (entBits.getD 2 0) (entBits.getD 3 0) 8).1 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi64b : qGateInv (qBuildGateMask b63 (entBits.getD 2 0) (entBits.getD 3 0) 8).1 b64 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi65a : qGateInv b64 (qBuildGateMask b64 (entBits.getD 4 0) (entBits.getD 5 0) 8).1 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi65b : qGateInv (qBuildGateMask b64 (entBits.getD 4 0) (entBits.getD 5 0) 8).1 b65 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi66a : qGateInv b65 (qBuildGateMask b65 (entBits.getD 6 0) (entBits.getD 7 0) 8).1 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi66b : qGateInv (qBuildGateMask b65 (entBits.getD 6 0) (entBits.getD 7 0) 8).1 b66 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi63 := qGateInv_trans hi63a hi63b
  have hi64 := qGateInv_trans hi64a hi64b
  have hi65 := qGateInv_trans hi65a hi65b
  have hi66 := qGateInv_trans hi66a hi66b
  have hBdOf : ∀ b, qGateInv b61 b → qGateInv b b66 → ∀ step, step ≤ 4096 * (k + 2) ^ 3 →
      b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W := by
    intro b h1 h2 step hst
    have hpb := qbPhases_bounds k
    have hb66_p4 : qGateInv b66 (qbP4Pure k b61 hdrOk acceptStepOk canStep nuClk0
        wkValid entOff).1 := by
      dsimp only [qbP4Pure]
      exact qGateInv_trans (qBuildAddConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
        (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
        (qGateInv_trans (qBuildAddConstBE_gateInv _ _ _)
        (qGateInv_trans (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)
        (qGateInv_trans (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)
        (qGateInv_trans (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)
        (qGateInv_trans (qWtFold_gateInv _ _ _ _ _ _ _ _)
        (qGateInv_trans (qBuildAddConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qFoldListPure_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
          (qBuildGateMask_gateInv _ _ _ _)))))))))))))
    exact qb_stepBd rfl hwBnd (qGateInv_trans hpb.1 (qGateInv_trans hpb.2.1 h1))
      (qGateInv_trans h2 hb66_p4) hst
  have h62to66 := qGateInv_trans hi62 (qGateInv_trans hi63 (qGateInv_trans hi64
    (qGateInv_trans hi65 hi66)))
  have hB63_bd : b62.gates.length + 2 ≤ maxGates ∧ b62.nextWire + 2 < 2 ^ cfg.W :=
    hBdOf b62 hi62 (qGateInv_trans hi63 (qGateInv_trans hi64 (qGateInv_trans hi65 hi66))) 2
      (by linarith only [qb_k2_le_cube k])
  have hB64_bd : b63.gates.length + 2 ≤ maxGates ∧ b63.nextWire + 2 < 2 ^ cfg.W :=
    hBdOf b63 (qGateInv_trans hi62 hi63) (qGateInv_trans hi64 (qGateInv_trans hi65 hi66)) 2
      (by linarith only [qb_k2_le_cube k])
  have hB65_bd : b64.gates.length + 2 ≤ maxGates ∧ b64.nextWire + 2 < 2 ^ cfg.W :=
    hBdOf b64 (qGateInv_trans hi62 (qGateInv_trans hi63 hi64)) (qGateInv_trans hi65 hi66) 2
      (by linarith only [qb_k2_le_cube k])
  have hB66_bd : b65.gates.length + 2 ≤ maxGates ∧ b65.nextWire + 2 < 2 ^ cfg.W :=
    hBdOf b65 (qGateInv_trans hi62 (qGateInv_trans hi63 (qGateInv_trans hi64 hi65))) hi66 2
      (by linarith only [qb_k2_le_cube k])
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base : List ℕ → (Fin 56 → ℕ) → Prop := fun _ env =>
    env rHdrOk = hdrOk ∧ env rAcceptStepOk = acceptStepOk ∧
    env rW0 = canStep ∧ env rT3 = nuClk0 ∧ env rW2 = wkValid
  let fBase : ∀ {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 → i ≠ rW2 →
      Base [] env → Base [] (Function.update env i v) := fun ho ha hW h3 h2 hb =>
    ⟨Function.update_of_ne ho.symm _ _ ▸ hb.1, Function.update_of_ne ha.symm _ _ ▸ hb.2.1,
     Function.update_of_ne hW.symm _ _ ▸ hb.2.2.1, Function.update_of_ne h3.symm _ _ ▸ hb.2.2.2.1,
     Function.update_of_ne h2.symm _ _ ▸ hb.2.2.2.2⟩
  let E0 := fun mem env => Base mem env ∧ hasA rT0 entOff mem env
  let E0a := fun mem env => E0 mem env ∧ env rA0 = 8 + lQ
  let E1 := fun mem env => Base mem env ∧ hasA rT0 entBits mem env
  let E1a := fun mem env => E1 mem env ∧ env rT1 = entBits.getD 0 0
  let E1b := fun mem env => E1a mem env ∧ env rT2 = entBits.getD 1 0
  let E2 := fun mem env => E1 mem env ∧ env rT1 = entBits.getD 0 0 ∧
    env rT2 = entBits.getD 1 0 ∧ env rW3 = wwOk
  let E2a := fun mem env => E2 mem env ∧ env rT4 = entBits.getD 2 0
  let E2b := fun mem env => E2a mem env ∧ env rT5 = entBits.getD 3 0
  let E3 := fun mem env => E2 mem env ∧ env rW4 = mdOk
  let E3a := fun mem env => E3 mem env ∧ env rT4 = entBits.getD 4 0
  let E3b := fun mem env => E3a mem env ∧ env rT5 = entBits.getD 5 0
  let E4 := fun mem env => E3 mem env ∧ env rW5 = mwOk
  let E4a := fun mem env => E4 mem env ∧ env rT4 = entBits.getD 6 0
  let E4b := fun mem env => E4a mem env ∧ env rT5 = entBits.getD 7 0
  let Δ61 := 24576 * (k + 2) ^ 3 + 865000 * (k + 2) ^ 2 + 467500 * (k + 2) + 47000
  let stepEnt := (5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 1200 +
    (5 * (k + 2)) * (k + 2) * 2200 + (5 * (k + 2)) * (7 * (k + 2)) * 3200 +
    (5 * (k + 2)) * 1700 + 410
  have hBnd : s0.mem.length + Δ61 + 22 + stepEnt + 200 + 4 * 850 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; dsimp only [Δ61, stepEnt]
    have hcu : (5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 1200 = 42000 * (k + 2) ^ 3 := by ring
    nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem, hcu]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have hmEnt : ∀ idx (hidx : idx < 8), idx < entBits.length := fun idx hidx => by omega
  have hLdSafe : ∀ (j : ℕ) (hj : j < 8) mem env,
      hasA rT0 entBits mem env →
      (MiniExpr.bin .add (.var rT0) (.const j) : MiniExpr 56).safe cfg witBits mem env ∧
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).safe cfg witBits mem env ∧
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).eval cfg witBits mem env =
        entBits.getD j 0 := by
    intro j hj mem env ha
    have hjL := hmEnt j hj
    have hjW : j < 2 ^ cfg.W :=
      lt_of_lt_of_le (by omega : j < 32) (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
    have hls := arrOk_loadSafe ha.2 hjL
    have haW : env rT0 + j < 2 ^ cfg.W := by have := ha.2.2.1; omega
    refine ⟨⟨Or.inl rfl, trivial, hjW, haW⟩, ⟨⟨Or.inl rfl, trivial, hjW, haW⟩, hls.1, hls.2.1⟩, ?_⟩
    dsimp only [MiniExpr.eval, miniBinEval]; rw [hls.2.2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjL]; rfl
  let ΔA := Δ61 + 22 + stepEnt
  have hE1F : ∀ {s s' env i v}, rHdrOk ≠ i → rAcceptStepOk ≠ i → rW0 ≠ i → rT3 ≠ i → rW2 ≠ i →
      rT0 ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E1 s.mem env → E1 s'.mem (Function.update env i v) := fun ho ha hW h3 h2 h0 hfr hex =>
    ⟨fBase ho.symm ha.symm hW.symm h3.symm h2.symm hex.1, fA h0 hfr hex.2⟩
  have hlW0 : MiniStateOk lib (qbSet rT1 (.load (.var rT0))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ61 + 22 + stepEnt) b62 E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 20) b62 E1a) 10 := by
    rw [show ΔA + 20 =
        (Δ61 + 22 + stepEnt) + 20 by
      dsimp only [ΔA]]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => by
        have hls := arrOk_loadSafe hex.2.2 (hmEnt 0 (by decide))
        dsimp only [MiniExpr.safe, MiniExpr.eval]; exact ⟨trivial, hls.1, hls.2.1⟩)
      (fun s s' env hfr _ _ hex =>
        ⟨hE1F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hfrB hfr) hex, by
          have hls := arrOk_loadSafe hex.2.2 (hmEnt 0 (by decide))
          rw [Function.update_self]; dsimp only [MiniExpr.eval]
          rw [← Nat.add_zero (env rT0), hls.2.2]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt 0 (by decide))]⟩)
  have hlW1 : MiniStateOk lib (qbSet rT2 (.load (.bin .add (.var rT0) (.const 1))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 20) b62 E1a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 44) b62 E1b) 12 := by
    rw [show ΔA + 44 =
        (ΔA + 20) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 1 (by decide) mem env hex.1.2).2.1)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨hE1F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (hfrB hfr) hex.1, (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by rw [Function.update_self]; exact (hLdSafe 1 (by decide) s.mem env hex.1.2).2.2⟩)
  have h63 : MiniStateOk lib (qbNotBoth offs.offQBGate rW3 (.var rT1) (.var rT2))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 44) b62 E1b)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 44 + 820) b63 E2) 440 :=
    let hnb : ∀ (j : ℕ) (_hj : j < 8) mem env, hasA rT0 entBits mem env →
        entBits.getD j 0 < 2 ^ cfg.W := fun j hj mem env ha => by
      have hjL := hmEnt j hj
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL] using
        (ha.2.2.2 j hjL).2.2
    qbStep_notBoth (OuterMut := OuterMut) (k := k) (vs := vs) (cs := cs)
      (iOut := rW3) (xReg := rT1) (yReg := rT2)
      (x := entBits.getD 0 0) (y := entBits.getD 1 0) (Δ := ΔA + 44) (qb := b62)
      (Extra1 := E1b) (Extra2 := E2) hSpec.hGate
      (by decide) (by decide) (by decide) (by decide) (by
        try dsimp only [ΔA]
        linarith only [hBnd])
      hB63_bd (fun mem env _ hex => ⟨hex.1.2, hex.2, hnb 0 (by decide) mem env hex.1.1.2,
        hnb 1 (by decide) mem env hex.1.1.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨hE1F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr
          (hE1F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (memFrame_refl _ _ _) hex.1.1),
          (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
              exact hex.1.2),
          (by rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hex.2),
          Function.update_self _ _ _⟩)
  have hE2F : ∀ {s s' env i v}, rHdrOk ≠ i → rAcceptStepOk ≠ i → rW0 ≠ i → rT3 ≠ i → rW2 ≠ i →
      rT0 ≠ i → rT1 ≠ i → rT2 ≠ i → rW3 ≠ i →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E2 s.mem env → E2 s'.mem (Function.update env i v) :=
    fun ho ha hW h3 h2 h0 h1 ht2 hw3 hfr hex =>
      ⟨hE1F ho ha hW h3 h2 h0 hfr hex.1, Function.update_of_ne h1 _ _ ▸ hex.2.1,
       Function.update_of_ne ht2 _ _ ▸ hex.2.2.1, Function.update_of_ne hw3 _ _ ▸ hex.2.2.2⟩
  have hmNB : ∀ (j0 j1 : ℕ) (h0 : j0 < 8) (h1 : j1 < 8) mem env,
      hasA rT0 entBits mem env →
      entBits.getD j0 0 < 2 ^ cfg.W ∧ entBits.getD j1 0 < 2 ^ cfg.W :=
    fun j0 j1 h0 h1 mem env ha =>
      ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j0 h0)] using
          (ha.2.2.2 j0 (hmEnt j0 h0)).2.2,
       by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j1 h1)] using
          (ha.2.2.2 j1 (hmEnt j1 h1)).2.2⟩
  have hlM0 : MiniStateOk lib (qbSet rT4 (.load (.bin .add (.var rT0) (.const 2))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 44 + 820) b63 E2)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 888) b63 E2a) 12 := by
    rw [show ΔA + 888 =
        (ΔA + 44 + 820) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 2 (by decide) mem env hex.1.2).2.1)
      (fun s s' env hfr _ _ hex =>
        ⟨hE2F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (hfrB hfr) hex,
         by rw [Function.update_self]; exact (hLdSafe 2 (by decide) s.mem env hex.1.2).2.2⟩)
  have hlM1 : MiniStateOk lib (qbSet rT5 (.load (.bin .add (.var rT0) (.const 3))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 888) b63 E2a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 912) b63 E2b) 12 := by
    rw [show ΔA + 912 =
        (ΔA + 888) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 3 (by decide) mem env hex.1.1.2).2.1)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨hE2F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (hfrB hfr) hex.1,
            (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by rw [Function.update_self]; exact (hLdSafe 3 (by decide) s.mem env hex.1.1.2).2.2⟩)
  have h64 : MiniStateOk lib (qbNotBoth offs.offQBGate rW4 (.var rT4) (.var rT5))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 912) b63 E2b)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 912 + 820) b64 E3) 440 :=
    qbStep_notBoth hSpec.hGate (by decide) (by decide) (by decide) (by decide) (by
        try dsimp only [ΔA]
        linarith only [hBnd])
      hB64_bd (fun mem env _ hex =>
        ⟨hex.1.2, hex.2, hmNB 2 3 (by decide) (by decide) mem env hex.1.1.1.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨hE2F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hfr
          (hE2F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (memFrame_refl _ _ _) hex.1.1),
          Function.update_self _ _ _⟩)
  have hE3F : ∀ {s s' env i v}, rHdrOk ≠ i → rAcceptStepOk ≠ i → rW0 ≠ i → rT3 ≠ i → rW2 ≠ i →
      rT0 ≠ i → rT1 ≠ i → rT2 ≠ i → rW3 ≠ i → rW4 ≠ i →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E3 s.mem env → E3 s'.mem (Function.update env i v) :=
    fun ho ha hW h3 h2 h0 h1 ht2 hw3 hw4 hfr hex =>
      ⟨hE2F ho ha hW h3 h2 h0 h1 ht2 hw3 hfr hex.1, Function.update_of_ne hw4 _ _ ▸ hex.2⟩
  have hlM2 : MiniStateOk lib (qbSet rT4 (.load (.bin .add (.var rT0) (.const 4))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 912 + 820) b64 E3)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 1756) b64 E3a) 12 := by
    rw [show ΔA + 1756 =
        (ΔA + 912 + 820) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 4 (by decide) mem env hex.1.1.2).2.1)
      (fun s s' env hfr _ _ hex =>
        ⟨hE3F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (hfrB hfr) hex,
         by rw [Function.update_self]; exact (hLdSafe 4 (by decide) s.mem env hex.1.1.2).2.2⟩)
  have hlM3 : MiniStateOk lib (qbSet rT5 (.load (.bin .add (.var rT0) (.const 5))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 1756) b64 E3a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 1780) b64 E3b) 12 := by
    rw [show ΔA + 1780 =
        (ΔA + 1756) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 5 (by decide) mem env hex.1.1.1.2).2.1)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨hE3F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (hfrB hfr) hex.1,
           (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by rw [Function.update_self]; exact (hLdSafe 5 (by decide) s.mem env hex.1.1.1.2).2.2⟩)
  have h65 : MiniStateOk lib (qbNotBoth offs.offQBGate rW5 (.var rT4) (.var rT5))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 1780) b64 E3b)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 1780 + 820) b65 E4) 440 :=
    qbStep_notBoth hSpec.hGate (by decide) (by decide) (by decide) (by decide) (by
        try dsimp only [ΔA]
        linarith only [hBnd])
      hB65_bd (fun mem env _ hex =>
        ⟨hex.1.2, hex.2, hmNB 4 5 (by decide) (by decide) mem env hex.1.1.1.1.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨hE3F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hfr
          (hE3F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (memFrame_refl _ _ _) hex.1.1),
          Function.update_self _ _ _⟩)
  have hE4F : ∀ {s s' env i v}, rHdrOk ≠ i → rAcceptStepOk ≠ i → rW0 ≠ i → rT3 ≠ i → rW2 ≠ i →
      rT0 ≠ i → rT1 ≠ i → rT2 ≠ i → rW3 ≠ i → rW4 ≠ i → rW5 ≠ i →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E4 s.mem env → E4 s'.mem (Function.update env i v) :=
    fun ho ha hW h3 h2 h0 h1 ht2 hw3 hw4 hw5 hfr hex =>
      ⟨hE3F ho ha hW h3 h2 h0 h1 ht2 hw3 hw4 hfr hex.1, Function.update_of_ne hw5 _ _ ▸ hex.2⟩
  have hlM4 : MiniStateOk lib (qbSet rT4 (.load (.bin .add (.var rT0) (.const 6))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 1780 + 820) b65 E4)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 2624) b65 E4a) 12 := by
    rw [show ΔA + 2624 =
        (ΔA + 1780 + 820) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 6 (by decide) mem env hex.1.1.1.2).2.1)
      (fun s s' env hfr _ _ hex =>
        ⟨hE4F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (hfrB hfr) hex,
         by rw [Function.update_self]; exact (hLdSafe 6 (by decide) s.mem env hex.1.1.1.2).2.2⟩)
  have hlM5 : MiniStateOk lib (qbSet rT5 (.load (.bin .add (.var rT0) (.const 7))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 2624) b65 E4a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 2648) b65 E4b) 12 := by
    rw [show ΔA + 2648 =
        (ΔA + 2624) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 7 (by decide) mem env hex.1.1.1.1.2).2.1)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨hE4F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (hfrB hfr) hex.1,
           (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by rw [Function.update_self]
            exact (hLdSafe 7 (by decide) s.mem env hex.1.1.1.1.2).2.2⟩)
  have h66 : MiniStateOk lib (qbNotBoth offs.offQBGate rW6 (.var rT4) (.var rT5))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 2648) b65 E4b)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000) b66
        (QBP4AB_ex cfg k gatesPtr))
      440 :=
    qb_mono_del (Δ1 := ΔA + 2648 + 820)
      (by dsimp only [ΔA, Δ61, stepEnt]
          have hcu : (5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 1200 =
              42000 * (k + 2) ^ 3 := by ring
          nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hcu])
      (fun _ _ h => h)
      (qbStep_notBoth hSpec.hGate (by decide) (by decide) (by decide) (by decide) (by
          try dsimp only [ΔA]
          linarith only [hBnd])
        hB66_bd (fun mem env _ hex =>
          ⟨hex.1.2, hex.2, hmNB 6 7 (by decide) (by decide) mem env hex.1.1.1.1.1.2⟩)
        (fun s s' env hfr _ hex =>
          let e4 := hE4F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) hfr
            (hE4F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (memFrame_refl _ _ _) hex.1.1)
          let b := e4.1.1.1.1
          ⟨e4.1.1.1.2.1, e4.1.1.1.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2,
           e4.1.1.2.1, e4.1.1.2.2.1, e4.1.1.2.2.2, e4.1.2, e4.2, Function.update_self _ _ _⟩))
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (by linarith only [])
    (fun {code_} hxt_ => miniStateOk_seq hlW0 (miniStateOk_seq hlW1 (miniStateOk_seq h63
      (miniStateOk_seq hlM0 (miniStateOk_seq hlM1 (miniStateOk_seq h64
      (miniStateOk_seq hlM2 (miniStateOk_seq hlM3 (miniStateOk_seq h65
      (miniStateOk_seq hlM4 (miniStateOk_seq hlM5 (miniStateOk_seq h66 hNext)))))))))))
      hxt_)) hext hc hrel hlen hpc hStart hcont


theorem qbP4A_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000)
        (QBP4AB_qb k)
        (QBP4AB_ex cfg k gatesPtr))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbSet rA0 (.bin .add (.const 8) (.var rLQ)),
        qbCallB offs.offQBEntFold rT0 [.var rT0, .var rBw, .var rInit, .var rK, .var rA0],
        qbSet rT1 (.load (.var rT0)),
        qbSet rT2 (.load (.bin .add (.var rT0) (.const 1))),
        qbNotBoth offs.offQBGate rW3 (.var rT1) (.var rT2),
        qbSet rT4 (.load (.bin .add (.var rT0) (.const 2))),
        qbSet rT5 (.load (.bin .add (.var rT0) (.const 3))),
        qbNotBoth offs.offQBGate rW4 (.var rT4) (.var rT5),
        qbSet rT4 (.load (.bin .add (.var rT0) (.const 4))),
        qbSet rT5 (.load (.bin .add (.var rT0) (.const 5))),
        qbNotBoth offs.offQBGate rW5 (.var rT4) (.var rT5),
        qbSet rT4 (.load (.bin .add (.var rT0) (.const 6))),
        qbSet rT5 (.load (.bin .add (.var rT0) (.const 7))),
        qbNotBoth offs.offQBGate rW6 (.var rT4) (.var rT5),
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 865000 * (k + 2) ^ 2 + 467500 * (k + 2) + 47000)
        (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2).1
        (fun mem env =>
          let p2 := qbP2Pure k
          let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) p3.2.2 ∧
          env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rW0 = p2.2.2.2.1 ∧
          env rT3 = p2.2.2.2.2.1 ∧ env rW2 = p3.2.1))
      Post (24500 * (k + 2) ^ 3 + 99300 * (k + 2) ^ 2 + 39200 * (k + 2) + 6100 + tNext) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hStart hcont
  have ⟨_, _, _, _, _, _, hb1S, _, hfp, hb2, _, _⟩ := hStart
  have hwBnd := hb1S.hwBnd
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let jobSlice := (initW.drop 0).take k
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let b61 := p3.1; let wkValid := p3.2.1; let entOff := p3.2.2
  let hdrOk := p2.2.1; let acceptStepOk := p2.2.2.1
  let canStep := p2.2.2.2.1; let nuClk0 := p2.2.2.2.2.1
  let _p_b62 := (List.range (8 + lQ)).foldl (qEntStep entOff jobSlice) (b61, [])
  let b62 := _p_b62.1; let entBits := _p_b62.2
  let nb := fun bi x y =>
    let (bi1, xy) := qBuildGateMask bi x y 8
    qBuildGateMask bi1 xy xy 3
  let _p_b63 := nb b62 (entBits.getD 0 0) (entBits.getD 1 0)
  let b63 := _p_b63.1; let wwOk := _p_b63.2
  let _p_b64 := nb b63 (entBits.getD 2 0) (entBits.getD 3 0)
  let b64 := _p_b64.1; let mdOk := _p_b64.2
  let _p_b65 := nb b64 (entBits.getD 4 0) (entBits.getD 5 0)
  let b65 := _p_b65.1; let mwOk := _p_b65.2
  let _p_b66 := nb b65 (entBits.getD 6 0) (entBits.getD 7 0)
  let b66 := _p_b66.1; let mkOk := _p_b66.2
  have hbwB := buildQStep_bw_bounds k
  have hlQ1 : 1 ≤ lQ := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hLjob : jobSlice.length = k := by
    simp [jobSlice, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLentOff : entOff.length = bw := by
    dsimp only [entOff, p3, qbP3Pure]
    simp only [qBuildAddConstBE_len, qBuildMulConstBE_len, qAddVecCInBE_zero_len,
      List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    have hu : p2.2.2.2.2.2.2.length = bw := by
      dsimp only [p2, qbP2Pure]
      exact padBE_length bw _ (by simp [List.length_take]; omega)
    have hbw2 := hbwB.2.2.1; rw [hu]; dsimp only [bw, lQ] at hbw2 ⊢; omega
  have hLentB : entBits.length = 8 + lQ := by
    have hs := (qEntFold_stats entOff jobSlice b61 (List.range (8 + lQ))).2.2.1
    rw [List.length_range] at hs; exact hs
  have hi62 : qGateInv b61 b62 := qEntFold_gateInv _ _ _ _
  have hi63a : qGateInv b62 (qBuildGateMask b62 (entBits.getD 0 0) (entBits.getD 1 0) 8).1 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi63b : qGateInv (qBuildGateMask b62 (entBits.getD 0 0) (entBits.getD 1 0) 8).1 b63 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi64a : qGateInv b63 (qBuildGateMask b63 (entBits.getD 2 0) (entBits.getD 3 0) 8).1 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi64b : qGateInv (qBuildGateMask b63 (entBits.getD 2 0) (entBits.getD 3 0) 8).1 b64 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi65a : qGateInv b64 (qBuildGateMask b64 (entBits.getD 4 0) (entBits.getD 5 0) 8).1 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi65b : qGateInv (qBuildGateMask b64 (entBits.getD 4 0) (entBits.getD 5 0) 8).1 b65 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi66a : qGateInv b65 (qBuildGateMask b65 (entBits.getD 6 0) (entBits.getD 7 0) 8).1 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi66b : qGateInv (qBuildGateMask b65 (entBits.getD 6 0) (entBits.getD 7 0) 8).1 b66 :=
    qBuildGateMask_gateInv _ _ _ _
  have hi63 := qGateInv_trans hi63a hi63b
  have hi64 := qGateInv_trans hi64a hi64b
  have hi65 := qGateInv_trans hi65a hi65b
  have hi66 := qGateInv_trans hi66a hi66b
  have hBdOf : ∀ b, qGateInv b61 b → qGateInv b b66 → ∀ step, step ≤ 4096 * (k + 2) ^ 3 →
      b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W := by
    intro b h1 h2 step hst
    have hpb := qbPhases_bounds k
    have hb66_p4 : qGateInv b66 (qbP4Pure k b61 hdrOk acceptStepOk canStep nuClk0
        wkValid entOff).1 := by
      dsimp only [qbP4Pure]
      exact qGateInv_trans (qBuildAddConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
        (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
        (qGateInv_trans (qBuildAddConstBE_gateInv _ _ _)
        (qGateInv_trans (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)
        (qGateInv_trans (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)
        (qGateInv_trans (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)
        (qGateInv_trans (qWtFold_gateInv _ _ _ _ _ _ _ _)
        (qGateInv_trans (qBuildAddConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qFoldListPure_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
          (qBuildGateMask_gateInv _ _ _ _)))))))))))))
    exact qb_stepBd rfl hwBnd (qGateInv_trans hpb.1 (qGateInv_trans hpb.2.1 h1))
      (qGateInv_trans h2 hb66_p4) hst
  have h62to66 := qGateInv_trans hi62 (qGateInv_trans hi63 (qGateInv_trans hi64
    (qGateInv_trans hi65 hi66)))
  have hB62_bd : b61.gates.length + (8 + lQ) * (7 * entOff.length +
        jobSlice.length * (2 * entOff.length + 2)) ≤ maxGates ∧
      b61.nextWire + (8 + lQ) * (7 * entOff.length +
        jobSlice.length * (2 * entOff.length + 2)) < 2 ^ cfg.W :=
    hBdOf b61 (qGateInv_refl _) h62to66
      ((8 + lQ) * (7 * entOff.length + jobSlice.length * (2 * entOff.length + 2)))
      (by
        rw [hLentOff, hLjob]
        have h1 : 8 + lQ ≤ 5 * (k + 2) := by linarith only [hbwB.1]
        have h2 : 7 * bw + k * (2 * bw + 2) ≤ 65 * (k + 2) ^ 2 := by
          nlinarith only [hbwLe, qb_k2_le_cube k, qb_sq_le_cube k]
        have h3 : (8 + lQ) * (7 * bw + k * (2 * bw + 2)) ≤
            5 * (k + 2) * (65 * (k + 2) ^ 2) := Nat.mul_le_mul h1 h2
        have h4 : 5 * (k + 2) * (65 * (k + 2) ^ 2) = 325 * (k + 2) ^ 3 := by ring
        linarith only [h3, h4, qb_k2_le_cube k])
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base : List ℕ → (Fin 56 → ℕ) → Prop := fun _ env =>
    env rHdrOk = hdrOk ∧ env rAcceptStepOk = acceptStepOk ∧
    env rW0 = canStep ∧ env rT3 = nuClk0 ∧ env rW2 = wkValid
  let fBase : ∀ {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 → i ≠ rW2 →
      Base [] env → Base [] (Function.update env i v) := fun ho ha hW h3 h2 hb =>
    ⟨Function.update_of_ne ho.symm _ _ ▸ hb.1, Function.update_of_ne ha.symm _ _ ▸ hb.2.1,
     Function.update_of_ne hW.symm _ _ ▸ hb.2.2.1, Function.update_of_ne h3.symm _ _ ▸ hb.2.2.2.1,
     Function.update_of_ne h2.symm _ _ ▸ hb.2.2.2.2⟩
  let E0 := fun mem env => Base mem env ∧ hasA rT0 entOff mem env
  let E0a := fun mem env => E0 mem env ∧ env rA0 = 8 + lQ
  let E1 := fun mem env => Base mem env ∧ hasA rT0 entBits mem env
  let E1a := fun mem env => E1 mem env ∧ env rT1 = entBits.getD 0 0
  let E1b := fun mem env => E1a mem env ∧ env rT2 = entBits.getD 1 0
  let E2 := fun mem env => E1 mem env ∧ env rT1 = entBits.getD 0 0 ∧
    env rT2 = entBits.getD 1 0 ∧ env rW3 = wwOk
  let E2a := fun mem env => E2 mem env ∧ env rT4 = entBits.getD 2 0
  let E2b := fun mem env => E2a mem env ∧ env rT5 = entBits.getD 3 0
  let E3 := fun mem env => E2 mem env ∧ env rW4 = mdOk
  let E3a := fun mem env => E3 mem env ∧ env rT4 = entBits.getD 4 0
  let E3b := fun mem env => E3a mem env ∧ env rT5 = entBits.getD 5 0
  let E4 := fun mem env => E3 mem env ∧ env rW5 = mwOk
  let E4a := fun mem env => E4 mem env ∧ env rT4 = entBits.getD 6 0
  let E4b := fun mem env => E4a mem env ∧ env rT5 = entBits.getD 7 0
  let Δ61 := 24576 * (k + 2) ^ 3 + 865000 * (k + 2) ^ 2 + 467500 * (k + 2) + 47000
  let stepEnt := (5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 1200 +
    (5 * (k + 2)) * (k + 2) * 2200 + (5 * (k + 2)) * (7 * (k + 2)) * 3200 +
    (5 * (k + 2)) * 1700 + 410
  have hBnd : s0.mem.length + Δ61 + 22 + stepEnt + 200 + 4 * 850 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; dsimp only [Δ61, stepEnt]
    have hcu : (5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 1200 = 42000 * (k + 2) ^ 3 := by ring
    nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem, hcu]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have hmEnt : ∀ idx (hidx : idx < 8), idx < entBits.length := fun idx hidx => by omega
  have hLdSafe : ∀ (j : ℕ) (hj : j < 8) mem env,
      hasA rT0 entBits mem env →
      (MiniExpr.bin .add (.var rT0) (.const j) : MiniExpr 56).safe cfg witBits mem env ∧
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).safe cfg witBits mem env ∧
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).eval cfg witBits mem env =
        entBits.getD j 0 := by
    intro j hj mem env ha
    have hjL := hmEnt j hj
    have hjW : j < 2 ^ cfg.W :=
      lt_of_lt_of_le (by omega : j < 32) (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
    have hls := arrOk_loadSafe ha.2 hjL
    have haW : env rT0 + j < 2 ^ cfg.W := by have := ha.2.2.1; omega
    refine ⟨⟨Or.inl rfl, trivial, hjW, haW⟩, ⟨⟨Or.inl rfl, trivial, hjW, haW⟩, hls.1, hls.2.1⟩, ?_⟩
    dsimp only [MiniExpr.eval, miniBinEval]; rw [hls.2.2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjL]; rfl
  have hs62 : MiniStateOk lib (qbSet rA0 (.bin .add (.const 8) (.var rLQ))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ61 b61 E0)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ61 + 22) b61 E0a) 11 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        rw [hb1.hlQ]; have hk_ := qb_k2_le_cube k
        exact ⟨Or.inl rfl, (by linarith only [hwBnd, hk_]), trivial,
          (by linarith only [hwBnd, hk_, hbwB.1])⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1,
          fA (by decide) (hfrB hfr) hex.2⟩,
         by rw [Function.update_self]
            dsimp only [MiniExpr.eval, miniBinEval]; rw [hb1.hlQ]⟩)
  have h62 : MiniStateOk lib (qbCallB offs.offQBEntFold rT0
        [.var rT0, .var rBw, .var rInit, .var rK, .var rA0]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ61 + 22) b61 E0a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ61 + 22 + stepEnt) b62 E1)
      ((5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 700 + (5 * (k + 2)) * (k + 2) * 1730 +
        (5 * (k + 2)) * (7 * (k + 2)) * 2450 + (5 * (k + 2)) * 4060 +
        (k + 2) * (7 * (k + 2)) * 700 + (k + 2) * 1730 + (7 * (k + 2)) * 2450 + 4200) := by
    rw [show Δ61 + 22 + stepEnt =
        (Δ61 + 22) + (5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 1200 + (5 * (k + 2)) * (k +
          2) * 2200 + (5 * (k + 2)) * (7 * (k + 2)) * 3200 + (5 * (k + 2)) * 1700 + 410 by
      dsimp only [stepEnt]; ring]
    exact qbStep_entFold (qbConstOff := 0) (qbGateOff := 0) (qbFoldOff := 0) (qbEqOff := 0)
      (qbEqCOff := 0) (qbAddOff := 0) (maxM := 5 * (k + 2)) (maxK := k + 2) (maxBw := 7 * (k + 2))
      (by decide) hSpec.hEnt (by decide) (by decide) (by
        rw [show ∀ x, x + (5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 1200 + (5 * (k + 2)) * (k + 2) *
          2200 + (5 * (k + 2)) * (7 * (k + 2)) * 3200 + (5 * (k + 2)) * 1700 + 420 = x + stepEnt +
          10 from fun x => by dsimp only [stepEnt]; ring]
        linarith only [hBnd]) hB62_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 0) (len := k)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        simp only [Nat.add_zero] at hsub; rw [hlHE] at hsub
        have hmBd : 8 + lQ ≤ 5 * (k + 2) := by have := hbwB.1; omega
        have hmW : 8 + lQ < 2 ^ cfg.W := by
          have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_, hbwB.1]
        exact ⟨trivial, trivial, trivial, trivial, trivial,
          by rw [hbwE, hLentOff], by rw [hb1.hk, hLjob], hex.2,
          by rw [hLentOff]; exact hbwLe, 
          (by rw [hLjob]; exact Nat.le_add_right k 2), hmBd, hmW,
          hex.1.2.2, hsub, hex.1.2.1, hb1.hInitLo⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1.1,
         (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩)
  have hcuT : (5 * (k + 2)) * (k + 2) * (7 * (k + 2)) * 700 = 24500 * (k + 2) ^ 3 := by ring
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi, hex⟩ =>
      ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi,
       ⟨hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2.1, hex.2.2.2.2.2.2⟩,
       ⟨hex.1, hex.2.1⟩⟩) (fun _ h => h) (by nlinarith only [hcuT])
    (fun {code_} hxt_ => miniStateOk_seq hs62 (miniStateOk_seq h62
      (qbP4A_tail offs hSpec hMem kNext Post tNext hNext)) hxt_))
    hext hc hrel hlen hpc hStart hcont

end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
