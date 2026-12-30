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

public import Superlinear.ComputationBridge.T5ScheduleSubP4b

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

private def QBP4C1_qb (k : ℕ) : QCircuitBuilder :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let entBits := (qb4_s66 k).2.1
  let b73 := QBP4BC_qb k
  let uWt := (initW.drop (2 * k + 1 + 4 * lQ)).take (2 * (k + 1))
  let vWt := (initW.drop (2 * k + cfgBits + 1 + 4 * lQ)).take (2 * (k + 1))
  let _p_b74 := (List.range (k + 1)).foldl
    (qWtStep uKHW uWt vWt (entBits.getD 0 0) (entBits.getD 1 0)) (b73, 1)
  _p_b74.1

private def QBP4C1_ex (_cfg : MiniCfg) (k _gatesPtr : ℕ)
    (_mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let s66 := qb4_s66 k
  let entBits := s66.2.1
  let b73 := QBP4BC_qb k
  let uWt := (initW.drop (2 * k + 1 + 4 * lQ)).take (2 * (k + 1))
  let vWt := (initW.drop (2 * k + cfgBits + 1 + 4 * lQ)).take (2 * (k + 1))
  let _p_b74 := (List.range (k + 1)).foldl
    (qWtStep uKHW uWt vWt (entBits.getD 0 0) (entBits.getD 1 0)) (b73, 1)
  (env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧
    env rW0 = p2.2.2.2.1 ∧ env rT3 = p2.2.2.2.2.1 ∧ env rW2 = p3.2.1 ∧
    env rW3 = s66.2.2.1 ∧ env rW4 = s66.2.2.2.1 ∧ env rW5 = s66.2.2.2.2.1 ∧
    env rW6 = s66.2.2.2.2.2 ∧ env rW7 = (qb4_b69 k).2.1 ∧ env rW8 = (qb4_b69 k).2.2 ∧
    env rW9 = (qb4_b71 k).2 ∧ env rW10 = (qb4_b72 k).2 ∧ env rW11 = (qb4_b73 k).2) ∧
    env rW12 = _p_b74.2 ∧ env rA2 = k + 1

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
private theorem qb_seqMini_assoc (b1 b2 b3 : List MiniInstr) :
    seqMini (seqMini b1 b2) b3 = seqMini b1 (seqMini b2 b3) := by
  simp only [seqMini, shiftMiniBlock, List.map_append, List.map_map, List.append_assoc,
    List.length_append, List.length_map, Function.comp_def, shiftMiniLocal_add]

private theorem qb_seq_triple {lib a b c d_ r : List MiniInstr} {cfg : MiniCfg}
    {d w : ℕ → Bool} {P Q : MiniState → Prop} {t : ℕ}
    (h : MiniStateOk lib (seqMini (seqMini a (seqMini b (seqMini c d_))) r) cfg d w P Q t) :
    MiniStateOk lib (seqMini a (seqMini b (seqMini c (seqMini d_ r)))) cfg d w P Q t := by
  rw [qb_seqMini_assoc, qb_seqMini_assoc, qb_seqMini_assoc] at h
  exact h

private theorem qb4_c_time (k : ℕ) :
    18 + (18 + (11 + ((k + 2) * (7 * (k + 2)) * 700 + (k + 2) * 4520 +
      7 * (k + 2) * 700 + 4660 + (2400 * (k + 2) + 6600)))) ≤
      5000 * (k + 2) ^ 2 + 12000 * (k + 2) + 12000 := by
  have hsq : (k + 2) * (7 * (k + 2)) * 700 = 4900 * (k + 2) ^ 2 := by ring
  rw [hsq]; omega

private theorem qb4_p2_len (k : ℕ) :
    let lQ := Nat.clog 2 (k + 2)
    (qbP2Pure k).2.2.2.2.2.2.length =
      max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4)) := by
  dsimp only [qbP2Pure]
  have h1 : ((((List.range (2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1)))).map
      (2 + ·)).drop (2 * k + 1)).take (Nat.clog 2 (k + 2))).length ≤
      max (2 * Nat.clog 2 (k + 2) + 4)
        (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4)) :=
    le_trans (List.length_take_le _ _) (le_trans (by omega) (le_max_left _ _))
  exact padBE_length _ _ h1

attribute [local irreducible] qbP2Pure in
private theorem qb4_p3_len (k : ℕ) :
    let lQ := Nat.clog 2 (k + 2)
    let p2 := qbP2Pure k
    (qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2).2.2.length =
      max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4)) := by
  dsimp only [qbP3Pure]
  simp only [qBuildAddConstBE_len, qBuildMulConstBE_len, qAddVecCInBE_zero_len,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  have hu := qb4_p2_len k
  have hbw2 := (buildQStep_bw_bounds k).2.2.1
  dsimp only at hu hbw2 ⊢
  rw [hu]; omega

private theorem qb4_ent_lt_core (k bw : ℕ) {cfg : MiniCfg}
    (hwBnd : 65536 * (k + 2) ^ 3 < 2 ^ cfg.W) (hbwLe : bw ≤ 7 * (k + 2))
    (entOff jobSlice : List ℕ) (b : QCircuitBuilder) (idx : ℕ) (hidx : idx < 2)
    (heL : entOff.length = bw) (hjL : jobSlice.length ≤ k)
    (hbL : b.nextWire ≤ 2 + 23 * (k + 2) + 8192 * (k + 2) ^ 3) :
    ((List.range (8 + Nat.clog 2 (k + 2))).foldl (qEntStep entOff jobSlice) (b, [])).2.getD
      idx 0 < 2 ^ cfg.W := by
  have hst := qEntFold_stats entOff jobSlice b (List.range (8 + Nat.clog 2 (k + 2)))
  have hL' : idx < ((List.range (8 + Nat.clog 2 (k + 2))).foldl
      (qEntStep entOff jobSlice) (b, [])).2.length := by
    rw [hst.2.2.1, List.length_range]; omega
  have hlt := hst.2.2.2 idx hL'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL', Option.getD_some]
  rw [heL, List.length_range] at hlt
  have hbwB := (buildQStep_bw_bounds k).1
  have hsg : 7 * bw + jobSlice.length * (2 * bw + 2) ≤ 65 * (k + 2) ^ 2 := by
    nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe, hjL]
  have hprod : (8 + Nat.clog 2 (k + 2)) * (7 * bw + jobSlice.length * (2 * bw + 2)) ≤
      5 * (k + 2) * (65 * (k + 2) ^ 2) := Nat.mul_le_mul (by linarith only [hbwB]) hsg
  have hcu : 5 * (k + 2) * (65 * (k + 2) ^ 2) = 325 * (k + 2) ^ 3 := by ring
  have hk_ := qb_k2_le_cube k
  have htop : b.nextWire + 325 * (k + 2) ^ 3 < 2 ^ cfg.W := by
    linarith only [hbL, hk_, hwBnd]
  have h1L : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
  exact lt_trans hlt (lt_of_le_of_lt
    (max_le_max_left 1 (Nat.add_le_add_left (hcu ▸ hprod) _)) (max_lt h1L htop))

attribute [local irreducible] qbP2Pure qbP3Pure qbP4Pure in
private theorem qb4_ent_lt (k : ℕ) {cfg : MiniCfg}
    (hwBnd : 65536 * (k + 2) ^ 3 < 2 ^ cfg.W) (idx : ℕ) (hidx : idx < 2) :
    (qb4_s66 k).2.1.getD idx 0 < 2 ^ cfg.W := by
  let hqb := qbPhases_bounds k
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  have hp3 := hqb.2.2.2.2 p3.1 (qGateInv_trans hqb.1 hqb.2.1) hqb.2.2.1
  have hlH0 : 2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1)) ≤ 23 * (k + 2) := by
    linarith only [(buildQStep_bw_bounds k).1]
  dsimp only [qb4_s66]
  exact qb4_ent_lt_core k _ hwBnd (buildQStep_bw_bounds k).2.2.2 p3.2.2 _ p3.1 idx hidx
    (qb4_p3_len k) (List.length_take_le _ _) (by linarith only [hp3.1, hp3.2, hlH0])

attribute [local irreducible] qbP2Pure qbP3Pure in
private theorem qbP4C_tail {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hOrig : orig.mem.length ≤ s0.mem.length)
    (hMutB : ∀ a, OuterMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [
        qbSet rA0 (.bin .add (.var rUBase) (.bin .add (.bin .add (.const 1)
          (.bin .mul (.const 4) (.var rLQ))) (.bin .mul (.const 2) (.var rA2)))),
        qbCallB offs.offQBAddConstBE rT0 [.var rA0, .var rA2, .const 1],
        qbSet rA1 (.bin .add (.var rVBase) (.bin .add (.bin .add (.const 1)
          (.bin .mul (.const 4) (.var rLQ))) (.bin .mul (.const 2) (.var rA2)))),
        qbCallB offs.offQBEqVec rT0 [.var rA1, .var rT0, .var rA2],
        qbG offs.offQBGate rW1 (.var rT3) (.var rT0) 8,
        qbAndFold offs.offQBGate rT0
          [rW0, rW1, rW2, rW3, rW4, rW5, rW6, rW7, rW8, rW9, rW10, rW11, rW12],
        qbG offs.offQBGate rT0 (.var rAcceptStepOk) (.var rT0) 14,
        qbG offs.offQBGate rT0 (.var rHdrOk) (.var rT0) 8,
        qbSet rT1 (.load (.bin .add (.var rBPtr) (.const 1))),
        qbAlloc rT2 (.const 3),
        qbStore (.var rT2) (.var rT1),
        qbStore (.bin .add (.var rT2) (.const 1)) (.var rT0),
        qbStore (.bin .add (.var rT2) (.const 2)) (.var rGPtr),
        seqMini ((MiniExpr.var rT2 : MiniExpr 56).compile 0) freeFrameProg])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs ((66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 856000 * (k + 2) + 86000) +
          94 + ((k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 7300 + 560))
        (QBP4C1_qb k) (QBP4C1_ex cfg k gatesPtr))
      (fun s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => False ∨ (fp ≤ a ∧ a < fp + 56)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + qbBuildBodyMem k ∧
        QBuildQStepPost cfg orig.mem s'.mem [k] res)
      (2400 * (k + 2) + 6600) := by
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
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let uWt := (initW.drop (2 * k + 1 + 4 * lQ)).take (2 * (k + 1))
  let vWt := (initW.drop (2 * k + cfgBits + 1 + 4 * lQ)).take (2 * (k + 1))
  let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
  let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
  let vClk := (initW.drop (2 * k + cfgBits + uClkOff)).take (k + 1)
  let s66 := qb4_s66 k
  let entBits := s66.2.1
  let wwOk := s66.2.2.1; let mdOk := s66.2.2.2.1
  let mwOk := s66.2.2.2.2.1; let mkOk := s66.2.2.2.2.2
  let nsOk := (qb4_b69 k).2.1; let vStOk := (qb4_b69 k).2.2
  let dhOk := (qb4_b71 k).2; let whOk := (qb4_b72 k).2
  let b73 := QBP4BC_qb k; let khOk := (qb4_b73 k).2
  let _p_b74 := (List.range (k + 1)).foldl
    (qWtStep uKHW uWt vWt (entBits.getD 0 0) (entBits.getD 1 0)) (b73, 1)
  let b74 := _p_b74.1; let wtOk := _p_b74.2
  let _p_b74a := qBuildAddConstBE b74 uClk 1
  let b74a := _p_b74a.1; let uClkP1 := _p_b74a.2
  let _p_b74b := qBuildEqVec b74a vClk uClkP1
  let b74b := _p_b74b.1; let vClkEq := _p_b74b.2
  let _p_b74c := qBuildGateMask b74b p2.2.2.2.2.1 vClkEq 8
  let b74c := _p_b74c.1; let clkStepOk := _p_b74c.2
  let _p_b75 := qFoldListPure b74c
    [p2.2.2.2.1, clkStepOk, p3.2.1, wwOk, mdOk, mwOk, mkOk, nsOk, vStOk, dhOk, whOk, khOk, wtOk]
    8 1
  let b75 := _p_b75.1; let realStepOk := _p_b75.2
  let _p_b76 := qBuildGateMask b75 p2.2.2.1 realStepOk 14
  let b76 := _p_b76.1; let stepOrAccept := _p_b76.2
  let _p_b77 := qBuildGateMask b76 p2.2.1 stepOrAccept 8
  let b77 := _p_b77.1; let outW := _p_b77.2
  have hbwB := buildQStep_bw_bounds k
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hLuKH : uKHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLuWt : uWt.length = 2 * (k + 1) := by
    simp [uWt, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLvWt : vWt.length = 2 * (k + 1) := by
    simp [vWt, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLuCk : uClk.length = k + 1 := by
    simp [uClk, initW, List.length_take]; dsimp only [lHalf, cfgBits, uClkOff]; omega
  have hLvCk : vClk.length = k + 1 := by
    simp [vClk, initW, List.length_take]; dsimp only [lHalf, cfgBits, uClkOff]; omega
  have hLuCP : uClkP1.length = k + 1 := (qBuildAddConstBE_len b74 uClk 1).trans hLuCk
  have h61_73 : qGateInv p3.1 b73 := qb4_h61_73 k
  have hi74 : qGateInv b73 b74 := qWtFold_gateInv _ _ _ _ _ _ _ _
  have hi74a : qGateInv b74 b74a := qBuildAddConstBE_gateInv _ _ _
  have hi74b : qGateInv b74a b74b := qBuildEqVec_gateInv _ _ _
  have hi74c : qGateInv b74b b74c := qBuildGateMask_gateInv _ _ _ _
  have hi75 : qGateInv b74c b75 := qFoldListPure_gateInv _ _ _ _
  have hi76 : qGateInv b75 b76 := qBuildGateMask_gateInv _ _ _ _
  have hi77 : qGateInv b76 b77 := qBuildGateMask_gateInv _ _ _ _
  have hb77_p4 : qGateInv b77 (qbP4Pure k p3.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1
      p3.2.1 p3.2.2).1 := by
    dsimp only [b77, b76, b75, b74c, b74b, b74a, b74, b73, _p_b77, _p_b76, _p_b75,
      _p_b74c, _p_b74b, _p_b74a, _p_b74, QBP4BC_qb, qb4_b73, qb4_b72, qb4_b71, qb4_b69,
      qb4_s73, qb4_s72, qb4_s71, qb4_s69, qb4_s66, qbP4Pure]
    exact qGateInv_refl _
  have hBdOf : ∀ b, qGateInv b73 b → qGateInv b b77 → ∀ step, step ≤ 4096 * (k + 2) ^ 3 →
      b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W :=
    fun b h1 h2 step hst =>
      let hpb := qbPhases_bounds k
      qb_stepBd rfl hwBnd (qGateInv_trans hpb.1 (qGateInv_trans hpb.2.1
        (qGateInv_trans h61_73 h1))) (qGateInv_trans h2 hb77_p4) hst
  have h74to77 := qGateInv_trans hi74 (qGateInv_trans hi74a (qGateInv_trans hi74b
    (qGateInv_trans hi74c (qGateInv_trans hi75 (qGateInv_trans hi76 hi77)))))
  have hB74a_bd : b74.gates.length + 7 * uClk.length ≤ maxGates ∧
      b74.nextWire + 7 * uClk.length < 2 ^ cfg.W :=
    hBdOf b74 hi74 (qGateInv_trans hi74a (qGateInv_trans hi74b (qGateInv_trans hi74c
      (qGateInv_trans hi75 (qGateInv_trans hi76 hi77))))) (7 * uClk.length)
      (by
        rw [hLuCk]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB74b_bd : b74a.gates.length + 2 * vClk.length ≤ maxGates ∧
      b74a.nextWire + 2 * vClk.length < 2 ^ cfg.W :=
    hBdOf b74a (qGateInv_trans hi74 hi74a) (qGateInv_trans hi74b (qGateInv_trans hi74c
      (qGateInv_trans hi75 (qGateInv_trans hi76 hi77)))) (2 * vClk.length)
      (by
        rw [hLvCk]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB74c_bd : b74b.gates.length + 1 ≤ maxGates ∧ b74b.nextWire + 1 < 2 ^ cfg.W :=
    hBdOf b74b (qGateInv_trans hi74 (qGateInv_trans hi74a hi74b))
      (qGateInv_trans hi74c (qGateInv_trans hi75 (qGateInv_trans hi76 hi77))) 1
      (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB75_bd : b74c.gates.length + 13 ≤ maxGates ∧ b74c.nextWire + 13 < 2 ^ cfg.W :=
    hBdOf b74c (qGateInv_trans hi74 (qGateInv_trans hi74a (qGateInv_trans hi74b hi74c)))
      (qGateInv_trans hi75 (qGateInv_trans hi76 hi77)) 13
      (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB76_bd : b75.gates.length + 1 ≤ maxGates ∧ b75.nextWire + 1 < 2 ^ cfg.W :=
    hBdOf b75 (qGateInv_trans hi74 (qGateInv_trans hi74a (qGateInv_trans hi74b
      (qGateInv_trans hi74c hi75)))) (qGateInv_trans hi76 hi77) 1
      (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB77_bd : b76.gates.length + 1 ≤ maxGates ∧ b76.nextWire + 1 < 2 ^ cfg.W :=
    hBdOf b76 (qGateInv_trans hi74 (qGateInv_trans hi74a (qGateInv_trans hi74b
      (qGateInv_trans hi74c (qGateInv_trans hi75 hi76))))) hi77 1
      (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let W12Keep : (Fin 56 → ℕ) → Prop := fun env =>
    env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧
    env rW0 = p2.2.2.2.1 ∧ env rT3 = p2.2.2.2.2.1 ∧ env rW2 = p3.2.1 ∧
    env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk ∧
    env rW7 = nsOk ∧ env rW8 = vStOk ∧ env rW9 = dhOk ∧ env rW10 = whOk ∧ env rW11 = khOk
  let Base0 := fun env => W12Keep env ∧ env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0
  let Base0a := fun env => Base0 env ∧ env rA0 = env rInit + (2 * k + 1 + 4 * lQ)
  let Base0b := fun env => Base0a env ∧ env rA1 = env rInit + (2 * k + cfgBits + 1 + 4 * lQ)
  let Base0c := fun env => Base0b env ∧ env rA2 = k + 1
  let W12Done := fun env => W12Keep env ∧ env rW12 = wtOk ∧ env rA2 = k + 1
  let W12a := fun env => W12Done env ∧ env rA0 = env rInit + (2 * k + uClkOff)
  let W12b := fun mem env => W12Done env ∧ hasA rT0 uClkP1 mem env
  let W12c := fun mem env => W12b mem env ∧ env rA1 = env rInit + (2 * k + cfgBits + uClkOff)
  let W12d := fun env => W12Done env ∧ env rT0 = vClkEq
  let AllW := fun env => W12Keep env ∧ env rW12 = wtOk ∧ env rW1 = clkStepOk
  let F1 : (Fin 56 → ℕ) → Prop := fun env =>
    env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rT0 = realStepOk
  let F2 : (Fin 56 → ℕ) → Prop := fun env => env rHdrOk = p2.2.1 ∧ env rT0 = stepOrAccept
  let F3 : (Fin 56 → ℕ) → Prop := fun env => env rT0 = outW
  let F4 : (Fin 56 → ℕ) → Prop := fun env => env rT0 = outW ∧ env rT1 = b77.gates.length
  let F5 : List ℕ → (Fin 56 → ℕ) → Prop := fun mem env => env rT2 = env rT2 ∧
    gatesPtr + 3 * maxGates ≤ env rT2 ∧ ArrOk cfg mem (env rT2) [b77.gates.length, outW, gatesPtr]
  let Δ73 := 66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 856000 * (k + 2) + 86000
  let stepWt := (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 7300 + 560
  let stepAddC := (k + 2) * 3200 + 860
  let stepEqU := (k + 2) * 1050 + 660
  have hBnd : s0.mem.length + Δ73 + 94 + stepWt + 100 + stepAddC + stepEqU +
      5400 + 1300 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; dsimp only [Δ73, stepWt, stepAddC, stepEqU]
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h4W : 4 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hW12Keep_up : ∀ {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 → i ≠ rW2 →
      i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rW7 → i ≠ rW8 → i ≠ rW9 →
      i ≠ rW10 → i ≠ rW11 → W12Keep env → W12Keep (Function.update env i v) :=
    fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hw =>
      ⟨Function.update_of_ne h0.symm _ _ ▸ hw.1, Function.update_of_ne h1.symm _ _ ▸ hw.2.1,
       Function.update_of_ne h2.symm _ _ ▸ hw.2.2.1, Function.update_of_ne h3.symm _ _ ▸ hw.2.2.2.1,
       Function.update_of_ne h4.symm _ _ ▸ hw.2.2.2.2.1,
       Function.update_of_ne h5.symm _ _ ▸ hw.2.2.2.2.2.1,
       Function.update_of_ne h6.symm _ _ ▸ hw.2.2.2.2.2.2.1,
       Function.update_of_ne h7.symm _ _ ▸ hw.2.2.2.2.2.2.2.1,
       Function.update_of_ne h8.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h9.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h10.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h11.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h12.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h13.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  let ΔA := Δ73 + 94 + stepWt
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hW12Done_up : ∀ {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 → i ≠ rW2 →
      i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rW7 → i ≠ rW8 → i ≠ rW9 →
      i ≠ rW10 → i ≠ rW11 → i ≠ rW12 → i ≠ rA2 →
      W12Done env → W12Done (Function.update env i v) :=
    fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hw =>
      ⟨hW12Keep_up h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hw.1,
       Function.update_of_ne h14.symm _ _ ▸ hw.2.1, Function.update_of_ne h15.symm _ _ ▸ hw.2.2⟩
  have hsUC : MiniStateOk lib (qbSet rA0 (.bin .add (.var rUBase) (.bin .add (.bin .add (.const 1)
        (.bin .mul (.const 4) (.var rLQ))) (.bin .mul (.const 2) (.var rA2)))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ73 + 94 + stepWt) b74 (fun _ env => W12Done env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 50) b74 (fun _ env => W12a env)) 25 := by
    rw [show ΔA + 50 =
        (Δ73 + 94 + stepWt) + 50 by
      dsimp only [ΔA]]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        rw [hb1.huB, hb1.hlQ, hex.2.2]
        refine ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, ⟨Or.inl rfl, h1W,
          ⟨Or.inr (Or.inr (Or.inl rfl)), h4W, trivial, (by linarith only [hi2])⟩,
          (by linarith only [hi2])⟩,
          ⟨Or.inr (Or.inr (Or.inl rfl)), h2W, trivial, (by linarith only [hi2])⟩,
          (by linarith only [hi2])⟩, (by linarith only [hi2])⟩)
      (fun s s' env _ _ hb1 hex =>
        ⟨hW12Done_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hex, by
          rw [Function.update_self, Function.update_of_ne (by decide)]
          dsimp only [MiniExpr.eval, miniBinEval]
          rw [hb1.huB, hb1.hlQ, hex.2.2]; dsimp only [uClkOff]; ring⟩)
  have h74a : MiniStateOk lib (qbCallB offs.offQBAddConstBE rT0 [.var rA0, .var rA2, .const 1])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 50) b74 (fun _ env => W12a env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 50 + stepAddC) b74a W12b) ((k + 2) * 1750 + 2030) := by
    rw [show ΔA + 50 + stepAddC =
        (ΔA + 50) + (k + 2) * 3200 + 860 by
      dsimp only [stepAddC]; ring]
    exact qbStep_addConst (by decide) hSpec.hAddC (by decide) (by decide) (by
        try dsimp only [ΔA]
        rw [show ∀ x, x + (k + 2) * 3200 + 870 = x + stepAddC + 10 from fun x =>
          by dsimp only [stepAddC]; ring]
        linarith only [hBnd]) hB74a_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 2 * k + uClkOff) (len := k + 1)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits, uClkOff]; linarith only []) hb1.hInitArr
        rw [← hex.2, hlHE] at hsub
        have hlo : gatesPtr + 3 * maxGates ≤ env rA0 := by
          rw [hex.2]; exact Nat.le_trans hb1.hInitLo (Nat.le_add_right _ _)
        exact ⟨trivial, trivial, h1W, by rw [hex.1.2.2, hLuCk], rfl, 
          (by rw [hLuCk]; exact Nat.le_succ (k + 1)), h1W,
          hsub, hlo⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨hW12Done_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hex.1,
         (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩)
  have hsVC : MiniStateOk lib (qbSet rA1 (.bin .add (.var rVBase) (.bin .add (.bin .add (.const 1)
        (.bin .mul (.const 4) (.var rLQ))) (.bin .mul (.const 2) (.var rA2)))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 50 + stepAddC) b74a W12b)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 100 + stepAddC) b74a W12c) 25 := by
    rw [show ΔA + 100 + stepAddC =
        (ΔA + 50 + stepAddC) + 50 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ, hex.1.2.2]
        refine ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, ⟨Or.inl rfl, h1W,
          ⟨Or.inr (Or.inr (Or.inl rfl)), h4W, trivial, (by linarith only [hi2])⟩,
          (by linarith only [hi2])⟩,
          ⟨Or.inr (Or.inr (Or.inl rfl)), h2W, trivial, (by linarith only [hi2])⟩,
          (by linarith only [hi2])⟩, (by linarith only [hi2])⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨hW12Done_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) hex.1,
          fA (by decide) (hfrB hfr) hex.2⟩,
         by
           rw [Function.update_self, Function.update_of_ne (by decide)]
           dsimp only [MiniExpr.eval, miniBinEval]
           rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ, hex.1.2.2]; dsimp only [uClkOff]; ring⟩)
  have h74b : MiniStateOk lib (qbCallB offs.offQBEqVec rT0 [.var rA1, .var rT0, .var rA2])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 100 + stepAddC) b74a W12c)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 100 + stepAddC + stepEqU) b74b (fun _ env => W12d env))
      ((k + 2) * 600 + 870) := by
    rw [show ΔA + 100 + stepAddC + stepEqU =
        (ΔA + 100 + stepAddC) + (k + 2) * 1050 + 660 by
      dsimp only [stepEqU]; ring]
    exact qbStep_eqVec (by decide) hSpec.hEq (by decide) (by decide) (by
        try dsimp only [ΔA]
        rw [show ∀ x, x + (k + 2) * 1050 + 670 = x + stepEqU + 10 from fun x =>
          by dsimp only [stepEqU]; ring]
        linarith only [hBnd]) hB74b_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsubV := arrOk_subrange (lo := 2 * k + cfgBits + uClkOff) (len := k + 1)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits, uClkOff]; linarith only []) hb1.hInitArr
        rw [← hex.2, hlHE] at hsubV
        have hlo1 : gatesPtr + 3 * maxGates ≤ env rA1 := by
          rw [hex.2]; exact Nat.le_trans hb1.hInitLo (Nat.le_add_right _ _)
        exact ⟨trivial, trivial, trivial, by rw [hex.1.1.2.2, hLvCk], by rw [hLvCk, hLuCP],
          
          (by rw [hLvCk]; exact Nat.le_succ (k + 1)), hsubV, hex.1.2.2, hlo1, hex.1.2.1⟩)
      (fun s s' env hfr _ hex =>
        ⟨hW12Done_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hex.1.1,
         Function.update_self _ _ _⟩)
  let ΔB := ΔA + 100 + stepAddC + stepEqU
  have h74c : MiniStateOk lib (qbG offs.offQBGate rW1 (.var rT3) (.var rT0) 8)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 100 + stepAddC + stepEqU) b74b (fun _ env => W12d env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410) b74c (fun _ env => AllW env)) 220 := by
    rw [show ΔB + 410 =
        (ΔA + 100 + stepAddC + stepEqU) + 410 by
      dsimp only [ΔB]]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
        try dsimp only [ΔB, ΔA]
        linarith only [hBnd]) hB74c_bd
      (fun _ _ _ hex => ⟨hex.1.1.2.2.2.1, hex.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨hW12Keep_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hex.1.1,
         (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.1), Function.update_self _ _ _⟩)
  have h75 : MiniStateOk lib (qbAndFold offs.offQBGate rT0
        [rW0, rW1, rW2, rW3, rW4, rW5, rW6, rW7, rW8, rW9, rW10, rW11, rW12])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410) b74c (fun _ env => AllW env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410 + 12 + 13 * 410) b75 (fun _ env => F1 env)) (6 + 13 * 220) :=
    qb_mono_del (Δ1 := ΔB + 410 + 12 + 13 * 410)
      (E1 := fun _ env => AllW env ∧ env rT0 = realStepOk)
      le_rfl (fun _ _ hex => ⟨hex.1.1.1, hex.1.1.2.1, hex.2⟩)
      (qbStep_andFoldEnv (by decide)
        [rW0, rW1, rW2, rW3, rW4, rW5, rW6, rW7, rW8, rW9, rW10, rW11, rW12] (by decide)
        hSpec.hGate (by
            try dsimp only [ΔB, ΔA]
            try dsimp only [List.length_cons, List.length_nil]
            linarith only [hBnd]) hB75_bd rfl
        (fun _ env _ hex => by
          let wk := hex.1
          dsimp only [List.map]
          rw [wk.2.2.1, hex.2.2, wk.2.2.2.2.1, wk.2.2.2.2.2.1, wk.2.2.2.2.2.2.1,
            wk.2.2.2.2.2.2.2.1, wk.2.2.2.2.2.2.2.2.1, wk.2.2.2.2.2.2.2.2.2.1,
            wk.2.2.2.2.2.2.2.2.2.2.1, wk.2.2.2.2.2.2.2.2.2.2.2.1,
            wk.2.2.2.2.2.2.2.2.2.2.2.2.1, wk.2.2.2.2.2.2.2.2.2.2.2.2.2, hex.2.1])
        (fun s s' env _ _ _ hex =>
          ⟨hW12Keep_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hex.1,
           (by rw [Function.update_of_ne (by decide)]; exact hex.2.1),
           (by rw [Function.update_of_ne (by decide)]; exact hex.2.2)⟩))
  have h76 : MiniStateOk lib (qbG offs.offQBGate rT0 (.var rAcceptStepOk) (.var rT0) 14)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410 + 12 + 13 * 410) b75 (fun _ env => F1 env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410 + 12 + 13 * 410 + 410) b76 (fun _ env => F2 env)) 220 :=
    qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
        try dsimp only [ΔB, ΔA]
        linarith only [hBnd]) hB76_bd
      (fun _ _ _ hex => ⟨hex.2.1, hex.2.2⟩)
      (fun s s' env _ _ hex => ⟨(by rw [Function.update_of_ne (by decide)]; exact hex.1),
        Function.update_self _ _ _⟩)
  have h77 : MiniStateOk lib (qbG offs.offQBGate rT0 (.var rHdrOk) (.var rT0) 8)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410 + 12 + 13 * 410 + 410) b76 (fun _ env => F2 env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410 + 12 + 13 * 410 + 820) b77 (fun _ env => F3 env)) 220 := by
    rw [show ΔB + 410 + 12 + 13 * 410 + 820 =
        (ΔB + 410 + 12 + 13 * 410 + 410) + 410 by
      ring]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
        try dsimp only [ΔB, ΔA]
        linarith only [hBnd]) hB77_bd
      (fun _ _ _ hex => ⟨hex.1, hex.2⟩)
      (fun s s' env _ _ _ => Function.update_self _ _ _)
  let ΔC := ΔB + 410 + 12 + 13 * 410 + 820
  have hsNG : MiniStateOk lib (qbSet rT1 (.load (.bin .add (.var rBPtr) (.const 1))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔC b77
        (fun _ env => F3 env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔC + 24) b77 (fun _ env => F4 env)) 12 := by
    intro c' he' o' ms1 b1 rem1 hc1 hr1 hl1 hp1
      ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp', hb2', hgi, hex⟩ hcont1
    let P0 : MiniState → Prop := fun s =>
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs ΔC s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates b77 ∧ env rT0 = outW ∧ s = ms1
    have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut)
      (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rT1)
      (e := .load (.bin .add (.var rBPtr) (.const 1))) (P := P0) (envOf := readEnv fp 56)
      (Δ := ΔC)
      (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔC + 24) b77 (fun _ env => F4 env))
      (fun s ⟨hf, hbmS, _, _⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmS := hf.2.2
        rcases hbmS with ⟨hb1L, hb2L, _, hbm1, _⟩
        have hsf : (MiniExpr.load (.bin .add (.var rBPtr) (.const 1)) : MiniExpr 56).safe
            cfg witBits s.mem env := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          refine ⟨⟨Or.inl rfl, trivial, h1W, by rw [hb1.hb]; omega⟩, ?_, ?_⟩ <;>
            rw [hb1.hb] <;> omega
        exact ⟨hf, hsf, by dsimp only [MiniExpr.memCost]; omega⟩)
      (fun s s' ⟨hf, hbmS, hoW, hseq⟩ hf' hfr => by
        subst hseq
        rw [miniFrameOk_readEnv_eq hf.1] at hf'
        have hbm' := builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmS
        have hg1 : s.mem.getD (bPtr + 1) 0 = b77.gates.length := hbmS.2.2.2.2.2.2.2.2.2.2.2.1
        have huLH : Function.update env rT1
            ((MiniExpr.load (.bin .add (.var rBPtr) (.const 1)) : MiniExpr 56).eval
              cfg witBits s.mem env) rLHalf = env rLHalf :=
          Function.update_of_ne (by decide) _ _
        refine ⟨Mut, Function.update env rT1 _, hOut, hBM, ⟨hf'.1, hf'.2.1,
          by have := hf'.2.2; dsimp only [MiniExpr.memCost] at this; omega⟩, hbm',
          qbBase1_update (by decide) _ (qbBase1_frame hfr (fun a ha => by omega) hb1),
          hs0b, hfp', hb2', by rw [huLH]; exact hgi,
          (by rw [Function.update_of_ne (by decide)]; exact hoW), ?_⟩
        rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]
        rw [hb1.hb, hg1])
    unfold qbSet at hr1 hl1 hcont1
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide) hStep)
      he' hc1 hr1 hl1 hp1 ⟨hmf, hbm, hex, rfl⟩ hcont1
  have hTri : MiniStateOk lib (seqMini (qbAlloc rT2 (.const 3))
        (seqMini (qbStore (.var rT2) (.var rT1))
          (seqMini (qbStore (.bin .add (.var rT2) (.const 1)) (.var rT0))
            (qbStore (.bin .add (.var rT2) (.const 2)) (.var rGPtr)))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔC + 24) b77 (fun _ env => F4 env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 24 + 73) b77 F5) 40 :=
    qbStep_allocTriple (iPtr := rT2) (r0 := rT1) (r1 := rT0) (r2 := rGPtr) (by decide) (by decide)
      (by decide) (by decide) (by
        try dsimp only [ΔC, ΔB, ΔA]
        linarith only [hBnd])
      (fun s s' env ptr _ hb1 hex hg har => by
        rw [hex.2, hex.1, hb1.hg] at har
        exact ⟨rfl, hg, (by rw [Function.update_self]; exact har)⟩)
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var rT2 : MiniExpr 56).compile 0) freeFrameProg)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 24 + 73) b77 F5)
      (fun s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => False ∨ (fp ≤ a ∧ a < fp + 56)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + qbBuildBodyMem k ∧
        QBuildQStepPost cfg orig.mem s'.mem [k] res) 6 := by
    intro c' he' o' ms1 b1 rem1 hc1 hr1 hl1 hp1
      ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp', hb2', hgi, hex⟩ hcont1
    let P0 : MiniState → Prop := fun s =>
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs
        (ΔC + 24 + 73) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates b77 ∧
      gatesPtr + 3 * maxGates ≤ env rT2 ∧
        ArrOk cfg s.mem (env rT2) [b77.gates.length, outW, gatesPtr]
    have hR : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      mutStateOk_returnExpr_shrink (lib := lib) (cfg := cfg)
      (Mut := Mut) (OrigMut := fun _ => False) (OuterMut := OuterMut)
      (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 56) (s0 := s0)
      (vs := vs) (cs := cs) (e := (.var rT2 : MiniExpr 56)) (P := P0) (envOf := readEnv fp 56)
      (Δ := ΔC + 24 + 73) (PostMem := fun _ _ m' r' => QBuildQStepPost cfg orig.mem m' [k] r')
      (args := [k]) hOut hMutB
      (fun s ⟨hf, _⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [MiniExpr.memCost]
        exact ⟨hf, trivial, by omega⟩)
      (fun s s' ⟨hf, hbmS, hgmS, harrS⟩ _ hfrSelf _ => by
        have hev : (MiniExpr.var rT2 : MiniExpr 56).eval cfg witBits s.mem (readEnv fp 56 s) =
            env rT2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hev]
        have heqP := buildQStepCircuit_eq_phases k
        dsimp only at heqP
        have hpEq : b77 = (qbP4Pure k p3.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1
            p3.2.1 p3.2.2).1 := rfl
        have hoEq : outW = (qbP4Pure k p3.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1
            p3.2.1 p3.2.2).2 := rfl
        have harr' : ArrOk cfg s'.mem (env rT2)
            [(buildQStepCircuit k).1.length, (buildQStepCircuit k).2, gatesPtr] := by
          rw [heqP, ← hpEq, ← hoEq]
          exact arrOk_frameFalse hfrSelf harrS
        have hgm' : QCircuitGatesMemOk cfg s'.mem gatesPtr (buildQStepCircuit k).1 := by
          rw [heqP, ← hpEq]
          exact qCircuitGatesMemOk_frameFalse hfrSelf (qCircuitGatesMemOk_of_builderMemOk hbmS)
        exact ⟨k, env rT2, gatesPtr, rfl, rfl, by omega, by omega, harr', hgm'⟩)
    refine (miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
      (by decide) hR) he' hc1 hr1 hl1 hp1 ⟨hmf, hbm, hex.2.1, hex.2.2⟩ hcont1
    have hmc : (MiniExpr.var rT2 : MiniExpr 56).memCost = 8 := rfl
    have hExp : ΔC + 24 + 73 + 8 + 4 ≤ qbBuildBodyMem k := by
      dsimp only [ΔC, ΔB, ΔA, Δ73, stepWt, stepAddC, stepEqU, qbBuildBodyMem]
      nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem, hBnd, hbwLe]
    exact ⟨res, hok, hfr, by omega, hpost⟩
  have hSeq : MiniStateOk _ _ _ _ _ _ _ _ :=
    miniStateOk_seq hsUC (miniStateOk_seq h74a (miniStateOk_seq hsVC (miniStateOk_seq h74b
    (miniStateOk_seq h74c (miniStateOk_seq h75 (miniStateOk_seq h76 (miniStateOk_seq h77
    (miniStateOk_seq hsNG (qb_seq_triple (miniStateOk_seq hTri hRet))))))))))
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (by linarith only []) hSeq)
    hext hc hrel hlen hpc hStart hcont

attribute [local irreducible] qbP2Pure qbP3Pure in
private theorem qbP4C_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hOrig : orig.mem.length ≤ s0.mem.length)
    (hMutB : ∀ a, OuterMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [
        qbSet rA0 (.bin .add (.var rUBase) (.bin .add (.const 1) (.bin .mul (.const 4) (.var
          rLQ)))),
        qbSet rA1 (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 4) (.var
          rLQ)))),
        qbSet rA2 (.bin .add (.var rK) (.const 1)),
        qbCallB offs.offQBWtFold rW12
          [.var rUKHW, .var rBw, .var rA0, .var rA1, .var rT1, .var rT2, .var rA2],
        qbSet rA0 (.bin .add (.var rUBase) (.bin .add (.bin .add (.const 1)
          (.bin .mul (.const 4) (.var rLQ))) (.bin .mul (.const 2) (.var rA2)))),
        qbCallB offs.offQBAddConstBE rT0 [.var rA0, .var rA2, .const 1],
        qbSet rA1 (.bin .add (.var rVBase) (.bin .add (.bin .add (.const 1)
          (.bin .mul (.const 4) (.var rLQ))) (.bin .mul (.const 2) (.var rA2)))),
        qbCallB offs.offQBEqVec rT0 [.var rA1, .var rT0, .var rA2],
        qbG offs.offQBGate rW1 (.var rT3) (.var rT0) 8,
        qbAndFold offs.offQBGate rT0
          [rW0, rW1, rW2, rW3, rW4, rW5, rW6, rW7, rW8, rW9, rW10, rW11, rW12],
        qbG offs.offQBGate rT0 (.var rAcceptStepOk) (.var rT0) 14,
        qbG offs.offQBGate rT0 (.var rHdrOk) (.var rT0) 8,
        qbSet rT1 (.load (.bin .add (.var rBPtr) (.const 1))),
        qbAlloc rT2 (.const 3),
        qbStore (.var rT2) (.var rT1),
        qbStore (.bin .add (.var rT2) (.const 1)) (.var rT0),
        qbStore (.bin .add (.var rT2) (.const 2)) (.var rGPtr),
        seqMini ((MiniExpr.var rT2 : MiniExpr 56).compile 0) freeFrameProg])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 856000 * (k + 2) + 86000)
        (QBP4BC_qb k) (QBP4BC_ex cfg k gatesPtr))
      (fun s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => False ∨ (fp ≤ a ∧ a < fp + 56)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + qbBuildBodyMem k ∧
        QBuildQStepPost cfg orig.mem s'.mem [k] res)
      (5000 * (k + 2) ^ 2 + 12000 * (k + 2) + 12000) := by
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
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let uWt := (initW.drop (2 * k + 1 + 4 * lQ)).take (2 * (k + 1))
  let vWt := (initW.drop (2 * k + cfgBits + 1 + 4 * lQ)).take (2 * (k + 1))
  let s66 := qb4_s66 k
  let entBits := s66.2.1
  let wwOk := s66.2.2.1; let mdOk := s66.2.2.2.1
  let mwOk := s66.2.2.2.2.1; let mkOk := s66.2.2.2.2.2
  let nsOk := (qb4_b69 k).2.1; let vStOk := (qb4_b69 k).2.2
  let dhOk := (qb4_b71 k).2; let whOk := (qb4_b72 k).2
  let b73 := QBP4BC_qb k; let khOk := (qb4_b73 k).2
  let _p_b74 := (List.range (k + 1)).foldl
    (qWtStep uKHW uWt vWt (entBits.getD 0 0) (entBits.getD 1 0)) (b73, 1)
  let b74 := _p_b74.1; let wtOk := _p_b74.2
  have hbwB := buildQStep_bw_bounds k
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hLuKH : uKHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLuWt : uWt.length = 2 * (k + 1) := by
    simp [uWt, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLvWt : vWt.length = 2 * (k + 1) := by
    simp [vWt, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hB74_bd : b73.gates.length + (k + 1) * (2 * uKHW.length + 12) ≤ maxGates ∧
      b73.nextWire + (k + 1) * (2 * uKHW.length + 12) < 2 ^ cfg.W :=
    let hpb := qbPhases_bounds k
    qb_stepBd rfl hwBnd (qGateInv_trans hpb.1 (qGateInv_trans hpb.2.1 (qb4_h61_73 k)))
      (qb4_h73_p4 k)
      (by rw [hLuKH]; nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  let W12Keep : (Fin 56 → ℕ) → Prop := fun env =>
    env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧
    env rW0 = p2.2.2.2.1 ∧ env rT3 = p2.2.2.2.2.1 ∧ env rW2 = p3.2.1 ∧
    env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk ∧
    env rW7 = nsOk ∧ env rW8 = vStOk ∧ env rW9 = dhOk ∧ env rW10 = whOk ∧ env rW11 = khOk
  let Base0 := fun env => W12Keep env ∧ env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0
  let Base0a := fun env => Base0 env ∧ env rA0 = env rInit + (2 * k + 1 + 4 * lQ)
  let Base0b := fun env => Base0a env ∧ env rA1 = env rInit + (2 * k + cfgBits + 1 + 4 * lQ)
  let Base0c := fun env => Base0b env ∧ env rA2 = k + 1
  let W12Done := fun env => W12Keep env ∧ env rW12 = wtOk ∧ env rA2 = k + 1
  let Δ73 := 66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 856000 * (k + 2) + 86000
  let stepWt := (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 7300 + 560
  have hBnd : s0.mem.length + Δ73 + 94 + stepWt + 100 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; dsimp only [Δ73, stepWt]
    have hsq : (k + 2) * (7 * (k + 2)) = 7 * (k + 2) ^ 2 := by ring
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem, hsq]
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h4W : 4 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hW12Keep_up : ∀ {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 → i ≠ rW2 →
      i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rW7 → i ≠ rW8 → i ≠ rW9 →
      i ≠ rW10 → i ≠ rW11 → W12Keep env → W12Keep (Function.update env i v) :=
    fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hw =>
      ⟨Function.update_of_ne h0.symm _ _ ▸ hw.1, Function.update_of_ne h1.symm _ _ ▸ hw.2.1,
       Function.update_of_ne h2.symm _ _ ▸ hw.2.2.1, Function.update_of_ne h3.symm _ _ ▸ hw.2.2.2.1,
       Function.update_of_ne h4.symm _ _ ▸ hw.2.2.2.2.1,
       Function.update_of_ne h5.symm _ _ ▸ hw.2.2.2.2.2.1,
       Function.update_of_ne h6.symm _ _ ▸ hw.2.2.2.2.2.2.1,
       Function.update_of_ne h7.symm _ _ ▸ hw.2.2.2.2.2.2.2.1,
       Function.update_of_ne h8.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h9.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h10.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h11.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h12.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h13.symm _ _ ▸ hw.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hsUWt : MiniStateOk lib (qbSet rA0 (.bin .add (.var rUBase)
        (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ))))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ73 b73
        (fun _ env => Base0 env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ73 + 36) b73 (fun _ env => Base0a env)) 18 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        rw [hb1.huB, hb1.hlQ]
        exact ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, h1W, ⟨Or.inr (Or.inr (Or.inl rfl)), h4W, trivial,
          (by linarith only [hi2])⟩, (by linarith only [hi2])⟩,
          (by linarith only [hi2])⟩)
      (fun s s' env _ _ hb1 hex =>
        ⟨⟨hW12Keep_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hex.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.2)⟩,
         by rw [Function.update_self, Function.update_of_ne (by decide)]
            dsimp only [MiniExpr.eval, miniBinEval, lQ]; rw [hb1.huB, hb1.hlQ]; ring⟩)
  have hsVWt : MiniStateOk lib (qbSet rA1 (.bin .add (.var rVBase)
        (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ))))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ73 + 36) b73 (fun _ env => Base0a env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ73 + 72) b73 (fun _ env => Base0b env)) 18 := by
    rw [show Δ73 + 72 =
        (Δ73 + 36) + 36 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ]
        exact ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, h1W, ⟨Or.inr (Or.inr (Or.inl rfl)), h4W, trivial,
          (by linarith only [hi2])⟩, (by linarith only [hi2])⟩,
          (by linarith only [hi2])⟩)
      (fun s s' env _ _ hb1 hex =>
        ⟨⟨⟨hW12Keep_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hex.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by rw [Function.update_self, Function.update_of_ne (by decide)]
            dsimp only [MiniExpr.eval, miniBinEval, lQ]; rw [hb1.hvB, hb1.huB, hb1.hcfg,
              hb1.hlQ]; ring⟩)
  have hsKP1 : MiniStateOk lib (qbSet rA2 (.bin .add (.var rK) (.const 1))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ73 + 72) b73 (fun _ env => Base0b env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ73 + 94) b73 (fun _ env => Base0c env)) 11 := by
    rw [show Δ73 + 94 =
        (Δ73 + 72) + 22 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        rw [hb1.hk]
        exact ⟨Or.inl rfl, trivial, h1W,
          (by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_])⟩)
      (fun s s' env _ _ hb1 hex =>
        ⟨⟨⟨⟨hW12Keep_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hex.1.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.1.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.1.2.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hb1.hk]⟩)
  have h74 : MiniStateOk lib (qbCallB offs.offQBWtFold rW12
        [.var rUKHW, .var rBw, .var rA0, .var rA1, .var rT1, .var rT2, .var rA2])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ73 + 94) b73 (fun _ env => Base0c env))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ73 + 94 + stepWt) b74 (fun _ env => W12Done env))
      ((k + 2) * (7 * (k + 2)) * 700 + (k + 2) * 4520 + (7 * (k + 2)) * 700 + 4660) := by
    rw [show Δ73 + 94 + stepWt =
        (Δ73 + 94) + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 7300 + 560 by
      dsimp only [stepWt]; ring]
    exact qbStep_wtFold (qbConstOff := 0) (qbEqOff := 0) (maxKP1 := k + 2) (maxBw := 7 * (k + 2))
      (by decide) hSpec.hWt (by decide) (by decide) (by
        rw [show ∀ x, x + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 7300 + 570 = x + stepWt + 10
          from fun x => by dsimp only [stepWt]; ring]
        linarith only [hBnd]) hB74_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsubU := arrOk_subrange (lo := 2 * k + 1 + 4 * lQ) (len := 2 * (k + 1))
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        rw [← hex.1.1.2, hlHE] at hsubU
        have hsubV := arrOk_subrange (lo := 2 * k + cfgBits + 1 + 4 * lQ) (len := 2 * (k + 1))
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        rw [← hex.1.2, hlHE] at hsubV
        have hlo0 : gatesPtr + 3 * maxGates ≤ env rA0 := by
          rw [hex.1.1.2]; exact Nat.le_trans hb1.hInitLo (Nat.le_add_right _ _)
        have hlo1 : gatesPtr + 3 * maxGates ≤ env rA1 := by
          rw [hex.1.2]; exact Nat.le_trans hb1.hInitLo (Nat.le_add_right _ _)
        have hmEBW : ∀ idx, idx < 2 → entBits.getD idx 0 < 2 ^ cfg.W :=
          qb4_ent_lt k hwBnd
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, by rw [hbwE, hLuKH],
          hex.1.1.1.2.1, hex.1.1.1.2.2, hex.2, by rw [hLuKH]; exact hbwLe, by omega,
          hmEBW 0 (by decide), hmEBW 1 (by decide),
          hLuWt, hLvWt, (by
            have h_ := hb1.hUKArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          hsubU, hsubV, hb1.hUKLo, hlo0, hlo1⟩)
      (fun s s' env hfr _ hex =>
        ⟨hW12Keep_up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hex.1.1.1.1, Function.update_self _ _ _,
         (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩)
  have hSeq : MiniStateOk _ _ _ _ _ _ _ _ :=
    miniStateOk_seq hsUWt (miniStateOk_seq hsVWt (miniStateOk_seq hsKP1 (miniStateOk_seq h74
      (qbP4C_tail offs hSpec hOrig hMutB hMem))))
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi, hex⟩ =>
      let ⟨x0, x1, x2, x3, x4, t1, t2, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩ := hex
      ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi,
       ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩, t1, t2⟩)
    (fun _ h => h) (qb4_c_time k) hSeq) hext hc hrel hlen hpc hStart hcont

attribute [local irreducible] qbP2Pure qbP3Pure qbP4Pure qBuildConstVecBE
  QBP4AB_qb QBP4AB_ex QBP4BC_qb QBP4BC_ex in
theorem qbP4_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hOrig : orig.mem.length ≤ s0.mem.length)
    (hMutB : ∀ a, OuterMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib (qbP4Body offs) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 865000 * (k + 2) ^ 2 + 467500 * (k + 2) + 47000)
        (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2).1
        (fun mem env =>
          let p2 := qbP2Pure k
          let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) p3.2.2 ∧
          env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rW0 = p2.2.2.2.1 ∧
          env rT3 = p2.2.2.2.2.1 ∧ env rW2 = p3.2.1))
      (fun s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => False ∨ (fp ≤ a ∧ a < fp + 56)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + qbBuildBodyMem k ∧
        QBuildQStepPost cfg orig.mem s'.mem [k] res)
      (24500 * (k + 2) ^ 3 + 104300 * (k + 2) ^ 2 + 263200 * (k + 2) + 65100) :=
  miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (by linarith only [])
    (qbP4A_execOk offs hSpec hMem _ _ _
      (qbP4B_execOk offs hSpec hMem _ _ _ (qbP4C_execOk offs hSpec hOrig hMutB hMem)))

end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
