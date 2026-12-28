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
private def QBP3AB_qb (k : ℕ) : QCircuitBuilder :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let p2 := qbP2Pure k
  let dLenW := pad ((initW.drop lQ).take lQ)
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let wtHiArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c
  let wtLoArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)
  let _p_b35 := qTapeSymCore p2.1 uDHW dLenW vec1 p2.2.2.2.2.2.1
    ((initW.drop 0).take k) true
  let b35 := _p_b35.1
  let _p_b49 := qTapeSymCore b35 uWHW vecK vec1 p2.2.2.2.2.2.1
    ((initW.drop k).take k) false
  let b49 := _p_b49.1
  let _p_b50 := qBuildSelectFromArray b49 uKHW wtHiArr
  let b50 := _p_b50.1; let wksHi := _p_b50.2
  let _p_b51 := qBuildSelectFromArray b50 uKHW wtLoArr
  let b51 := _p_b51.1; let wksLo := _p_b51.2
  let _p_b52 := qBuildGateMask b51 wksHi wksLo 8
  let b52 := _p_b52.1; let wkValid1 := _p_b52.2
  (qBuildGateMask b52 wkValid1 wkValid1 3).1
private def QBP3AB_ex (cfg : MiniCfg) (k gatesPtr : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let p2 := qbP2Pure k
  let dLenW := pad ((initW.drop lQ).take lQ)
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let wtHiArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c
  let wtLoArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)
  let _p_b35 := qTapeSymCore p2.1 uDHW dLenW vec1 p2.2.2.2.2.2.1
    ((initW.drop 0).take k) true
  let b35 := _p_b35.1; let dsHi := _p_b35.2.1; let dsLo := _p_b35.2.2
  let _p_b49 := qTapeSymCore b35 uWHW vecK vec1 p2.2.2.2.2.2.1
    ((initW.drop k).take k) false
  let b49 := _p_b49.1; let wsHi := _p_b49.2.1; let wsLo := _p_b49.2.2
  let _p_b50 := qBuildSelectFromArray b49 uKHW wtHiArr
  let b50 := _p_b50.1; let wksHi := _p_b50.2
  let _p_b51 := qBuildSelectFromArray b50 uKHW wtLoArr
  let b51 := _p_b51.1; let wksLo := _p_b51.2
  let _p_b52 := qBuildGateMask b51 wksHi wksLo 8
  let b52 := _p_b52.1; let wkValid1 := _p_b52.2
  let _p_wkValid := qBuildGateMask b52 wkValid1 wkValid1 3
  let wkValid := _p_wkValid.2
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) p2.2.2.2.2.2.2 ∧
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT1 ∧
    ArrOk cfg mem (env rT1) (pad [dsHi, dsLo]) ∧
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT2 ∧
    ArrOk cfg mem (env rT2) (pad [wsHi, wsLo]) ∧
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT4 ∧
    ArrOk cfg mem (env rT4) (pad [wksHi, wksLo]) ∧
  env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rW0 = p2.2.2.2.1 ∧
  env rT3 = p2.2.2.2.2.1 ∧ env rW2 = wkValid

private def QBP3A1_qb (k : ℕ) : QCircuitBuilder :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let p2 := qbP2Pure k
  let dLenW := pad ((initW.drop lQ).take lQ)
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let _p_b35 := qTapeSymCore p2.1 uDHW dLenW vec1 p2.2.2.2.2.2.1
    ((initW.drop 0).take k) true
  let b35 := _p_b35.1
  let _p_b49 := qTapeSymCore b35 uWHW vecK vec1 p2.2.2.2.2.2.1
    ((initW.drop k).take k) false
  let b49 := _p_b49.1
  b49

private def QBP3A1_ex (cfg : MiniCfg) (k gatesPtr : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let p2 := qbP2Pure k
  let dLenW := pad ((initW.drop lQ).take lQ)
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let _p_b35 := qTapeSymCore p2.1 uDHW dLenW vec1 p2.2.2.2.2.2.1
    ((initW.drop 0).take k) true
  let b35 := _p_b35.1; let dsHi := _p_b35.2.1; let dsLo := _p_b35.2.2
  let _p_b49 := qTapeSymCore b35 uWHW vecK vec1 p2.2.2.2.2.2.1
    ((initW.drop k).take k) false
  let wsHi := _p_b49.2.1; let wsLo := _p_b49.2.2
  (((gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
      ArrOk cfg mem (env rT0) p2.2.2.2.2.2.2) ∧
    (gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rHdrW ∧
      ArrOk cfg mem (env rHdrW) p2.2.2.2.2.2.1) ∧
    env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧
    env rW0 = p2.2.2.2.1 ∧ env rT3 = p2.2.2.2.2.1) ∧
    (gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT1 ∧
      ArrOk cfg mem (env rT1) (pad [dsHi, dsLo])) ∧
    env rA4 = bw - 2) ∧
  (gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT2 ∧
    ArrOk cfg mem (env rT2) (pad [wsHi, wsLo]))

private def QBP3A1_del (k : ℕ) : ℕ :=
  let Δ20 := 24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 185500 * (k + 2) + 22000
  let stepTS := (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 +
    (7 * (k + 2)) * 11500 + 8290
  let stepCP := 7 * (k + 2) + 2 * 110 + 340
  (Δ20 + stepTS + 22 + stepCP) + 28 + stepTS + stepCP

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

private theorem qb_seq_pair {lib a b c r : List MiniInstr} {cfg : MiniCfg}
    {d w : ℕ → Bool} {P Q : MiniState → Prop} {t : ℕ}
    (h : MiniStateOk lib (seqMini (seqMini a (seqMini b c)) r) cfg d w P Q t) :
    MiniStateOk lib (seqMini a (seqMini b (seqMini c r))) cfg d w P Q t := by
  rw [qb_seqMini_assoc, qb_seqMini_assoc] at h
  exact h

private theorem qbP3A_tail {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 235000 * (k + 2) ^ 2 + 355500 * (k + 2) + 43000)
        (QBP3AB_qb k) (QBP3AB_ex cfg k gatesPtr))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbSet rA0 (.bin .add (.var rK) (.const 1)),
        qbCallB offs.offQBSelectArr rT4 [.var rUKHW, .var rBw, .var rWtHi, .var rA0],
        qbCallB offs.offQBSelectArr rT5 [.var rUKHW, .var rBw, .var rWtLo, .var rA0],
        qbG offs.offQBGate rT6 (.var rT4) (.var rT5) 8,
        qbG offs.offQBGate rW2 (.var rT6) (.var rT6) 3,
        qbAlloc rT6 (.const 2),
        qbStore (.var rT6) (.var rT4),
        qbStore (.bin .add (.var rT6) (.const 1)) (.var rT5),
        qbCall offs.offQBCopyPad rT4 [.var rT6, .const 0, .const 2, .var rA4, .var rBw],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP3A1_del k) (QBP3A1_qb k) (QBP3A1_ex cfg k gatesPtr))
      Post (9900 * (k + 2) ^ 2 + 14000 * (k + 2) + 5000 + tNext) := by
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
  let b20 := p2.1; let hdrOk := p2.2.1; let acceptStepOk := p2.2.2.1
  let canStep := p2.2.2.2.1; let nuClk0 := p2.2.2.2.2.1
  let hdrW := p2.2.2.2.2.2.1; let uStW := p2.2.2.2.2.2.2
  let jobSlice := (initW.drop 0).take k
  let yVec := (initW.drop k).take k
  let dLenW := pad ((initW.drop lQ).take lQ)
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let wtHiArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c
  let wtLoArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)
  let _p_b35 := qTapeSymCore b20 uDHW dLenW vec1 hdrW jobSlice true
  let b35 := _p_b35.1; let dsHi := _p_b35.2.1; let dsLo := _p_b35.2.2
  let _p_b49 := qTapeSymCore b35 uWHW vecK vec1 hdrW yVec false
  let b49 := _p_b49.1; let wsHi := _p_b49.2.1; let wsLo := _p_b49.2.2
  let _p_b50 := qBuildSelectFromArray b49 uKHW wtHiArr
  let b50 := _p_b50.1; let wksHi := _p_b50.2
  let _p_b51 := qBuildSelectFromArray b50 uKHW wtLoArr
  let b51 := _p_b51.1; let wksLo := _p_b51.2
  let _p_b52 := qBuildGateMask b51 wksHi wksLo 8
  let b52 := _p_b52.1; let wkValid1 := _p_b52.2
  let _p_b53 := qBuildGateMask b52 wkValid1 wkValid1 3
  let b53 := _p_b53.1; let wkValid := _p_b53.2
  have hbwB := buildQStep_bw_bounds k
  have hbw2 : 2 ≤ bw := hbwB.2.2.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hL1 : vec1.length = bw := by simp [vec1, qBuildConstVecBE]
  have hLK : vecK.length = bw := by simp [vecK, qBuildConstVecBE]
  have hLDL : dLenW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLUD : uDHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLUW : uWHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLUK : uKHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLhdr : hdrW.length = bw := by
    dsimp only [hdrW, p2, qbP2Pure]
    rw [qBuildAddConstBE_len, qBuildMulConstBE_len]
    exact padBE_length bw _ (by simp [List.length_take]; omega)
  have hLjob : jobSlice.length = k := by
    simp [jobSlice, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLy : yVec.length = k := by
    simp [yVec, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hi35 : qGateInv b20 b35 := qTapeSymCore_gateInv _ _ _ _ _ _ _
  have hi49 : qGateInv b35 b49 := qTapeSymCore_gateInv _ _ _ _ _ _ _
  have hi50 : qGateInv b49 b50 := qBuildSelectFromArray_gateInv _ _ _
  have hi51 : qGateInv b50 b51 := qBuildSelectFromArray_gateInv _ _ _
  have hi52 : qGateInv b51 b52 := qBuildGateMask_gateInv _ _ _ _
  have hi53 : qGateInv b52 b53 := qBuildGateMask_gateInv _ _ _ _
  have hBdOf : ∀ b, qGateInv b20 b → qGateInv b b53 → ∀ step, step ≤ 4096 * (k + 2) ^ 3 →
      b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W := by
    intro b h1 h2 step hst
    have hpb := qbPhases_bounds k
    have hb53_p3 : qGateInv b53 (qbP3Pure k b20 hdrW uStW).1 := by
      dsimp only [qbP3Pure]
      exact qGateInv_trans (qBuildMulConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildMulConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildMulConstBE_gateInv _ _ _)
        (qGateInv_trans (qAddVecCInBE_gateInv _ _ _ _)
        (qGateInv_trans (qAddVecCInBE_gateInv _ _ _ _)
        (qGateInv_trans (qAddVecCInBE_gateInv _ _ _ _)
        (qGateInv_trans (qBuildMulConstBE_gateInv _ _ _)
          (qBuildAddConstBE_gateInv _ _ _)))))))
    exact qb_stepBd rfl hwBnd (qGateInv_trans hpb.1 h1)
      (qGateInv_trans h2 (qGateInv_trans hb53_p3 hpb.2.2.1)) hst
  have h35to53 := qGateInv_trans hi35 (qGateInv_trans hi49 (qGateInv_trans hi50
    (qGateInv_trans hi51 (qGateInv_trans hi52 hi53))))
  have hB50_bd : b49.gates.length + wtHiArr.length * (2 * uKHW.length + 2) ≤ maxGates ∧
      b49.nextWire + wtHiArr.length * (2 * uKHW.length + 2) < 2 ^ cfg.W :=
    hBdOf b49 (qGateInv_trans hi35 hi49) (qGateInv_trans hi50 (qGateInv_trans hi51
      (qGateInv_trans hi52 hi53))) (wtHiArr.length * (2 * uKHW.length + 2))
      (by
        rw [hLUK]; simp only [wtHiArr, List.length_map, List.length_range]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB51_bd : b50.gates.length + wtLoArr.length * (2 * uKHW.length + 2) ≤ maxGates ∧
      b50.nextWire + wtLoArr.length * (2 * uKHW.length + 2) < 2 ^ cfg.W :=
    hBdOf b50 (qGateInv_trans hi35 (qGateInv_trans hi49 hi50))
      (qGateInv_trans hi51 (qGateInv_trans hi52 hi53))
      (wtLoArr.length * (2 * uKHW.length + 2))
      (by
        rw [hLUK]; simp only [wtLoArr, List.length_map, List.length_range]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB52_bd : b51.gates.length + 1 ≤ maxGates ∧ b51.nextWire + 1 < 2 ^ cfg.W :=
    hBdOf b51 (qGateInv_trans hi35 (qGateInv_trans hi49 (qGateInv_trans hi50 hi51)))
      (qGateInv_trans hi52 hi53) 1 (by linarith only [qb_k2_le_cube k])
  have hB53_bd : b52.gates.length + 1 ≤ maxGates ∧ b52.nextWire + 1 < 2 ^ cfg.W :=
    hBdOf b52 (qGateInv_trans hi35 (qGateInv_trans hi49 (qGateInv_trans hi50
      (qGateInv_trans hi51 hi52)))) hi53 1 (by linarith only [qb_k2_le_cube k])
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base := fun mem env => hasA rT0 uStW mem env ∧ hasA rHdrW hdrW mem env ∧
    env rHdrOk = hdrOk ∧ env rAcceptStepOk = acceptStepOk ∧ env rW0 = canStep ∧ env rT3 = nuClk0
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) :=
    fun h0 hw ho ha hW h3 hfr hb =>
      ⟨fA h0.symm hfr hb.1, fA hw.symm hfr hb.2.1, Function.update_of_ne ho.symm _ _ ▸ hb.2.2.1,
       Function.update_of_ne ha.symm _ _ ▸ hb.2.2.2.1,
       Function.update_of_ne hW.symm _ _ ▸ hb.2.2.2.2.1,
       Function.update_of_ne h3.symm _ _ ▸ hb.2.2.2.2.2⟩
  let E1 := fun mem env => Base mem env ∧ hasA rT1 [dsHi, dsLo] mem env
  let E1a := fun mem env => E1 mem env ∧ env rA4 = bw - 2
  let E2 := fun mem env => Base mem env ∧ hasA rT1 (pad [dsHi, dsLo]) mem env ∧ env rA4 = bw - 2
  let E2a := fun mem env => E2 mem env ∧ env rA0 = env rInit + k
  let E3 := fun mem env => E2 mem env ∧ hasA rT2 [wsHi, wsLo] mem env
  let E4 := fun mem env => E2 mem env ∧ hasA rT2 (pad [wsHi, wsLo]) mem env
  let E4a := fun mem env => E4 mem env ∧ env rA0 = k + 1
  let E5 := fun mem env => E4 mem env ∧ env rA0 = k + 1 ∧ env rT4 = wksHi
  let E6 := fun mem env => E4 mem env ∧ env rT4 = wksHi ∧ env rT5 = wksLo
  let E7 := fun mem env => E6 mem env ∧ env rT6 = wkValid1
  let E8 := fun mem env => E6 mem env ∧ env rW2 = wkValid
  let E9 := fun mem env => Base mem env ∧ hasA rT1 (pad [dsHi, dsLo]) mem env ∧ env rA4 = bw - 2 ∧
    hasA rT2 (pad [wsHi, wsLo]) mem env ∧ env rW2 = wkValid ∧ hasA rT6 [wksHi, wksLo] mem env
  let Δ20 := 24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 185500 * (k + 2) + 22000
  let stepTS := (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + (7 * (k + 2)) * 11500 + 8290
  let stepCP := 7 * (k + 2) + 2 * 110 + 340
  let stepSel := (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + 690
  have hBnd : s0.mem.length + Δ20 + 2 * stepTS + 3 * stepCP + 2 * stepSel + 22 + 28 + 22 +
      1020 + 50 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; dsimp only [Δ20, stepTS, stepCP, stepSel]
    nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem, hbwLe]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have _h0W : ∀ {mem env}, (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  let ΔA := Δ20 + stepTS + 22 + stepCP
  have hE2F : ∀ {s s' env i v}, rT0 ≠ i → rHdrW ≠ i → rHdrOk ≠ i → rAcceptStepOk ≠ i →
      rW0 ≠ i → rT3 ≠ i → rT1 ≠ i → rA4 ≠ i →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E2 s.mem env → E2 s'.mem (Function.update env i v) := fun h0 hw ho ha hW h3 h1 h4 hfr hex =>
    ⟨fBase h0.symm hw.symm ho.symm ha.symm hW.symm h3.symm hfr hex.1,
     fA h1 hfr hex.2.1, Function.update_of_ne h4 _ _ ▸ hex.2.2⟩
  let ΔB := ΔA + 28 + stepTS + stepCP
  have hE4F : ∀ {s s' env i v}, rT0 ≠ i → rHdrW ≠ i → rHdrOk ≠ i → rAcceptStepOk ≠ i →
      rW0 ≠ i → rT3 ≠ i → rT1 ≠ i → rA4 ≠ i → rT2 ≠ i →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E4 s.mem env → E4 s'.mem (Function.update env i v) :=
        fun h0 hw ho ha hW h3 h1 h4 h2 hfr hex =>
    ⟨hE2F h0 hw ho ha hW h3 h1 h4 hfr hex.1, fA h2 hfr hex.2⟩
  have hsKP1 : MiniStateOk lib (qbSet rA0 (.bin .add (.var rK) (.const 1))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 28 + stepTS + stepCP) b49 E4)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 22) b49 E4a) 11 := by
    rw [show ΔB + 22 =
        (ΔA + 28 + stepTS + stepCP) + 22 by
      dsimp only [ΔB]]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        rw [hb1.hk]
        exact ⟨Or.inl rfl, trivial, h1W,
          (by have hk_ := qb_k2_le_cube k; linarith only [hb1.hwBnd, hk_])⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨hE4F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (hfrB hfr) hex,
         by rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hb1.hk]⟩)
  have h50 : MiniStateOk lib (qbCallB offs.offQBSelectArr rT4
        [.var rUKHW, .var rBw, .var rWtHi, .var rA0]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 22) b49 E4a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 22 + stepSel) b50 E5)
      ((k + 2) * (7 * (k + 2)) * 700 + (k + 2) * 1730 + (7 * (k + 2)) * 700 + 1985) := by
    rw [show ΔB + 22 + stepSel =
        (ΔB + 22) + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + 690 by
      dsimp only [stepSel]; ring]
    exact qbStep_selectArr (_qbConstOff := 0) (_qbEqOff := 0) (maxArrLen := k + 2) (maxIdxLen := 7 *
      (k + 2)) (by decide) hSpec.hSel (by decide) (by decide) (by
        try dsimp only [ΔB, ΔA]
        rw [show ∀ x, x + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + 700 = x + stepSel + 10
          from fun x => by dsimp only [stepSel]; ring]
        linarith only [hBnd]) hB50_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hLWH : wtHiArr.length = k + 1 := by simp [wtHiArr]
        exact ⟨trivial, trivial, trivial, trivial, by rw [hbwE, hLUK], by rw [hex.2, hLWH],
          by rw [hLUK]; exact hbwLe, 
          (by rw [hLWH]; exact Nat.le_succ (k + 1)),
          (by
            have h_ := hb1.hUKArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          (by have h_ := hb1.hWtHArr; rw [hb1.hlQ] at h_; exact h_),
          hb1.hUKLo, hb1.hWtHLo⟩)
      (fun s s' env hfr _ hex =>
        ⟨hE4F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hfr hex.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2), Function.update_self _ _ _⟩)
  have h51 : MiniStateOk lib (qbCallB offs.offQBSelectArr rT5
        [.var rUKHW, .var rBw, .var rWtLo, .var rA0]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 22 + stepSel) b50 E5)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 22 + 2 * stepSel) b51 E6)
      ((k + 2) * (7 * (k + 2)) * 700 + (k + 2) * 1730 + (7 * (k + 2)) * 700 + 1985) := by
    rw [show ΔB + 22 + 2 * stepSel =
        (ΔB + 22 + stepSel) + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + 690 by
      dsimp only [stepSel]; ring]
    exact qbStep_selectArr (_qbConstOff := 0) (_qbEqOff := 0) (maxArrLen := k + 2) (maxIdxLen := 7 *
      (k + 2)) (by decide) hSpec.hSel (by decide) (by decide) (by
        try dsimp only [ΔB, ΔA]
        rw [show ∀ x, x + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + 700 = x + stepSel + 10
          from fun x => by dsimp only [stepSel]; ring]
        linarith only [hBnd]) hB51_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hLWL : wtLoArr.length = k + 1 := by simp [wtLoArr]
        exact ⟨trivial, trivial, trivial, trivial, by rw [hbwE, hLUK], by rw [hex.2.1, hLWL],
          by rw [hLUK]; exact hbwLe, 
          (by rw [hLWL]; exact Nat.le_succ (k + 1)),
          (by
            have h_ := hb1.hUKArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          (by have h_ := hb1.hWtLArr; rw [hb1.hlQ] at h_; exact h_),
          hb1.hUKLo, hb1.hWtLLo⟩)
      (fun s s' env hfr _ hex =>
        ⟨hE4F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hfr hex.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.2), Function.update_self _ _ _⟩)
  have h52 : MiniStateOk lib (qbG offs.offQBGate rT6 (.var rT4) (.var rT5) 8)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 22 + 2 * stepSel) b51 E6)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 432 + 2 * stepSel) b52 E7) 220 := by
    rw [show ΔB + 432 + 2 * stepSel =
        (ΔB + 22 + 2 * stepSel) + 410 by
      ring]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
        try dsimp only [ΔB, ΔA]
        linarith only [hBnd]) hB52_bd
      (fun _ _ _ hex => ⟨hex.2.1, hex.2.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨hE4F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) hfr hex.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.2)⟩,
         Function.update_self _ _ _⟩)
  have h53 : MiniStateOk lib (qbG offs.offQBGate rW2 (.var rT6) (.var rT6) 3)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 432 + 2 * stepSel) b52 E7)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 842 + 2 * stepSel) b53 E8) 220 := by
    rw [show ΔB + 842 + 2 * stepSel =
        (ΔB + 432 + 2 * stepSel) + 410 by
      ring]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
        try dsimp only [ΔB, ΔA]
        linarith only [hBnd]) hB53_bd
      (fun _ _ _ hex => ⟨hex.2, hex.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨hE4F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) hfr hex.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.2)⟩,
         Function.update_self _ _ _⟩)
  have hPair : MiniStateOk lib (seqMini (qbAlloc rT6 (.const 2)) (seqMini (qbStore (.var rT6)
        (.var rT4)) (qbStore (.bin .add (.var rT6) (.const 1)) (.var rT5))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 842 + 2 * stepSel) b53 E8)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 894 + 2 * stepSel) b53 E9) 32 := by
    rw [show ΔB + 894 + 2 * stepSel =
        (ΔB + 842 + 2 * stepSel) + 52 by
      ring]
    exact qbStep_allocPair (iPtr := rT6) (r0 := rT4) (r1 := rT5) (by decide) (by decide) (by decide)
      (by
        try dsimp only [ΔB, ΔA]
        linarith only [hBnd])
      (fun s s' env ptr hfr _ hex hg har => by
        rw [hex.1.2.1, hex.1.2.2] at har
        have he4 := hE4F (i := rT6) (v := ptr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
          (by decide) (by decide) (by decide) hfr hex.1.1
        exact ⟨he4.1.1, he4.1.2.1, he4.1.2.2, he4.2,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2),
          (by rw [Function.update_self]; exact hg),
          (by rw [Function.update_self]; exact har)⟩)
  have hpWK : MiniStateOk lib (qbCall offs.offQBCopyPad rT4
        [.var rT6, .const 0, .const 2, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 894 + 2 * stepSel) b53 E9)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (24576 * (k + 2) ^ 3 + 235000 * (k + 2) ^ 2 + 355500 * (k + 2) + 43000) b53
        (QBP3AB_ex cfg k gatesPtr))
      (2 * 65 + 160) :=
    qb_mono_del (Δ1 := (ΔB + 894 + 2 * stepSel) + 7 * (k + 2) + 2 * 110 + 340)
      (by dsimp only [ΔB, ΔA, Δ20, stepTS, stepCP, stepSel]
          nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
      (fun _ _ h => h)
      (qbStep_copyPad (maxCopy := 2) (maxDst := 7 * (k + 2)) (xs := [wksHi, wksLo]) (by decide)
        hSpec.hCopy (by decide) (by decide) (by
          try dsimp only [ΔB, ΔA]
          rw [show ∀ x, x + 7 * (k + 2) + 2 * 110 + 350 = x + stepCP + 10 from fun x =>
            by dsimp only [stepCP]; ring]
          linarith only [hBnd])
        (fun mem env hb1 hex => by
          dsimp only [MiniExpr.eval]
          have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
          have h0s : (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env := by
            dsimp only [MiniExpr.safe]; exact Nat.two_pow_pos cfg.W
          have h2s : (MiniExpr.const 2 : MiniExpr 56).safe cfg witBits mem env := by
            dsimp only [MiniExpr.safe]; exact h2W
          have hA4 : env rA4 = bw - 2 := hex.2.2.1
          exact ⟨trivial, h0s, h2s, trivial, trivial, rfl, hA4, hbwE,
            by dsimp only [List.length_cons, List.length_nil]; exact (Nat.sub_add_cancel hbw2).le,
            le_rfl, hbwLe,
            by have hk1 := qb_k2_le_cube k; linarith only [hb1.hwBnd, hk1, hbwLe],
            by simpa [Nat.add_zero] using hex.2.2.2.2.2.2⟩)
        (fun s s' env oP hfr _ hex hg har => by
          have har' : ArrOk cfg s'.mem oP (pad [wksHi, wksLo]) := by
            have hp := qbCopyPadSpec_padBE [wksHi, wksLo] bw 2 rfl hbw2
            dsimp only [qbCopyPadList] at hp
            simpa [hp, pad] using har
          have hB := fBase (i := rT4) (v := oP) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) hfr hex.1
          exact ⟨hB.1.1, hB.1.2, (fA (by decide) hfr hex.2.1).1, (fA (by decide) hfr hex.2.1).2,
            (fA (by decide) hfr hex.2.2.2.1).1, (fA (by decide) hfr hex.2.2.2.1).2,
            (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har'),
            hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2,
            (by rw [Function.update_of_ne (by decide)]; exact hex.2.2.2.2.1)⟩))
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h)
    (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
    (fun {code_} hxt_ => miniStateOk_seq hsKP1 (miniStateOk_seq h50
      (miniStateOk_seq h51 (miniStateOk_seq h52 (miniStateOk_seq h53
      (qb_seq_pair (miniStateOk_seq hPair (miniStateOk_seq hpWK hNext))))))) hxt_))
    hext hc hrel hlen hpc hStart hcont

private theorem qbP3A_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 235000 * (k + 2) ^ 2 + 355500 * (k + 2) + 43000)
        (QBP3AB_qb k)
        (QBP3AB_ex cfg k gatesPtr))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbCallB offs.offQBTapeSym rT1
          [.var rUDHW, .var rDLenW, .var rVec1, .var rHdrW, .var rBw, .var rInit, .var rK, .const
            1],
        qbSet rA4 (.bin .sub (.var rBw) (.const 2)),
        qbCall offs.offQBCopyPad rT1 [.var rT1, .const 0, .const 2, .var rA4, .var rBw],
        qbSet rA0 (.bin .add (.var rInit) (.var rK)),
        qbCallB offs.offQBTapeSym rT2
          [.var rUWHW, .var rVecK, .var rVec1, .var rHdrW, .var rBw, .var rA0, .var rK, .const 0],
        qbCall offs.offQBCopyPad rT2 [.var rT2, .const 0, .const 2, .var rA4, .var rBw],
        qbSet rA0 (.bin .add (.var rK) (.const 1)),
        qbCallB offs.offQBSelectArr rT4 [.var rUKHW, .var rBw, .var rWtHi, .var rA0],
        qbCallB offs.offQBSelectArr rT5 [.var rUKHW, .var rBw, .var rWtLo, .var rA0],
        qbG offs.offQBGate rT6 (.var rT4) (.var rT5) 8,
        qbG offs.offQBGate rW2 (.var rT6) (.var rT6) 3,
        qbAlloc rT6 (.const 2),
        qbStore (.var rT6) (.var rT4),
        qbStore (.bin .add (.var rT6) (.const 1)) (.var rT5),
        qbCall offs.offQBCopyPad rT4 [.var rT6, .const 0, .const 2, .var rA4, .var rBw],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 185500 * (k + 2) + 22000)
        (qbP2Pure k).1
        (fun mem env =>
          let p2 := qbP2Pure k
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) p2.2.2.2.2.2.2 ∧
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rHdrW ∧
            ArrOk cfg mem (env rHdrW) p2.2.2.2.2.2.1 ∧
          env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rW0 = p2.2.2.2.1 ∧
          env rT3 = p2.2.2.2.2.1))
      Post (20000 * (k + 2) ^ 2 + 120000 * (k + 2) + 30000 + tNext) := by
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
  let b20 := p2.1; let hdrOk := p2.2.1; let acceptStepOk := p2.2.2.1
  let canStep := p2.2.2.2.1; let nuClk0 := p2.2.2.2.2.1
  let hdrW := p2.2.2.2.2.2.1; let uStW := p2.2.2.2.2.2.2
  let jobSlice := (initW.drop 0).take k
  let yVec := (initW.drop k).take k
  let dLenW := pad ((initW.drop lQ).take lQ)
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let wtHiArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c
  let wtLoArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)
  let _p_b35 := qTapeSymCore b20 uDHW dLenW vec1 hdrW jobSlice true
  let b35 := _p_b35.1; let dsHi := _p_b35.2.1; let dsLo := _p_b35.2.2
  let _p_b49 := qTapeSymCore b35 uWHW vecK vec1 hdrW yVec false
  let b49 := _p_b49.1; let wsHi := _p_b49.2.1; let wsLo := _p_b49.2.2
  let _p_b50 := qBuildSelectFromArray b49 uKHW wtHiArr
  let b50 := _p_b50.1; let wksHi := _p_b50.2
  let _p_b51 := qBuildSelectFromArray b50 uKHW wtLoArr
  let b51 := _p_b51.1; let wksLo := _p_b51.2
  let _p_b52 := qBuildGateMask b51 wksHi wksLo 8
  let b52 := _p_b52.1; let wkValid1 := _p_b52.2
  let _p_b53 := qBuildGateMask b52 wkValid1 wkValid1 3
  let b53 := _p_b53.1; let wkValid := _p_b53.2
  have hbwB := buildQStep_bw_bounds k
  have hbw2 : 2 ≤ bw := hbwB.2.2.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hL1 : vec1.length = bw := by simp [vec1, qBuildConstVecBE]
  have hLK : vecK.length = bw := by simp [vecK, qBuildConstVecBE]
  have hLDL : dLenW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLUD : uDHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLUW : uWHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLUK : uKHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLhdr : hdrW.length = bw := by
    dsimp only [hdrW, p2, qbP2Pure]
    rw [qBuildAddConstBE_len, qBuildMulConstBE_len]
    exact padBE_length bw _ (by simp [List.length_take]; omega)
  have hLjob : jobSlice.length = k := by
    simp [jobSlice, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLy : yVec.length = k := by
    simp [yVec, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hi35 : qGateInv b20 b35 := qTapeSymCore_gateInv _ _ _ _ _ _ _
  have hi49 : qGateInv b35 b49 := qTapeSymCore_gateInv _ _ _ _ _ _ _
  have hi50 : qGateInv b49 b50 := qBuildSelectFromArray_gateInv _ _ _
  have hi51 : qGateInv b50 b51 := qBuildSelectFromArray_gateInv _ _ _
  have hi52 : qGateInv b51 b52 := qBuildGateMask_gateInv _ _ _ _
  have hi53 : qGateInv b52 b53 := qBuildGateMask_gateInv _ _ _ _
  have hBdOf : ∀ b, qGateInv b20 b → qGateInv b b53 → ∀ step, step ≤ 4096 * (k + 2) ^ 3 →
      b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W := by
    intro b h1 h2 step hst
    have hpb := qbPhases_bounds k
    have hb53_p3 : qGateInv b53 (qbP3Pure k b20 hdrW uStW).1 := by
      dsimp only [qbP3Pure]
      exact qGateInv_trans (qBuildMulConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildMulConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildMulConstBE_gateInv _ _ _)
        (qGateInv_trans (qAddVecCInBE_gateInv _ _ _ _)
        (qGateInv_trans (qAddVecCInBE_gateInv _ _ _ _)
        (qGateInv_trans (qAddVecCInBE_gateInv _ _ _ _)
        (qGateInv_trans (qBuildMulConstBE_gateInv _ _ _)
          (qBuildAddConstBE_gateInv _ _ _)))))))
    exact qb_stepBd rfl hwBnd (qGateInv_trans hpb.1 h1)
      (qGateInv_trans h2 (qGateInv_trans hb53_p3 hpb.2.2.1)) hst
  have h35to53 := qGateInv_trans hi35 (qGateInv_trans hi49 (qGateInv_trans hi50
    (qGateInv_trans hi51 (qGateInv_trans hi52 hi53))))
  have hB35_bd : b20.gates.length + 25 * uDHW.length +
      jobSlice.length * (2 * uDHW.length + 2) + 9 ≤ maxGates ∧
      b20.nextWire + 25 * uDHW.length +
      jobSlice.length * (2 * uDHW.length + 2) + 9 < 2 ^ cfg.W := by
    have := hBdOf b20 (qGateInv_refl _) h35to53
      (25 * uDHW.length + jobSlice.length * (2 * uDHW.length + 2) + 9)
      (by
        rw [hLUD, hLjob]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hB49_bd : b35.gates.length + 25 * uWHW.length +
      yVec.length * (2 * uWHW.length + 2) + 9 ≤ maxGates ∧
      b35.nextWire + 25 * uWHW.length +
      yVec.length * (2 * uWHW.length + 2) + 9 < 2 ^ cfg.W := by
    have := hBdOf b35 hi35 (qGateInv_trans hi49 (qGateInv_trans hi50
      (qGateInv_trans hi51 (qGateInv_trans hi52 hi53))))
      (25 * uWHW.length + yVec.length * (2 * uWHW.length + 2) + 9)
      (by
        rw [hLUW, hLy]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base := fun mem env => hasA rT0 uStW mem env ∧ hasA rHdrW hdrW mem env ∧
    env rHdrOk = hdrOk ∧ env rAcceptStepOk = acceptStepOk ∧ env rW0 = canStep ∧ env rT3 = nuClk0
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) :=
    fun h0 hw ho ha hW h3 hfr hb =>
      ⟨fA h0.symm hfr hb.1, fA hw.symm hfr hb.2.1, Function.update_of_ne ho.symm _ _ ▸ hb.2.2.1,
       Function.update_of_ne ha.symm _ _ ▸ hb.2.2.2.1,
       Function.update_of_ne hW.symm _ _ ▸ hb.2.2.2.2.1,
       Function.update_of_ne h3.symm _ _ ▸ hb.2.2.2.2.2⟩
  let E1 := fun mem env => Base mem env ∧ hasA rT1 [dsHi, dsLo] mem env
  let E1a := fun mem env => E1 mem env ∧ env rA4 = bw - 2
  let E2 := fun mem env => Base mem env ∧ hasA rT1 (pad [dsHi, dsLo]) mem env ∧ env rA4 = bw - 2
  let E2a := fun mem env => E2 mem env ∧ env rA0 = env rInit + k
  let E3 := fun mem env => E2 mem env ∧ hasA rT2 [wsHi, wsLo] mem env
  let E4 := fun mem env => E2 mem env ∧ hasA rT2 (pad [wsHi, wsLo]) mem env
  let E4a := fun mem env => E4 mem env ∧ env rA0 = k + 1
  let E5 := fun mem env => E4 mem env ∧ env rA0 = k + 1 ∧ env rT4 = wksHi
  let E6 := fun mem env => E4 mem env ∧ env rT4 = wksHi ∧ env rT5 = wksLo
  let E7 := fun mem env => E6 mem env ∧ env rT6 = wkValid1
  let E8 := fun mem env => E6 mem env ∧ env rW2 = wkValid
  let E9 := fun mem env => Base mem env ∧ hasA rT1 (pad [dsHi, dsLo]) mem env ∧ env rA4 = bw - 2 ∧
    hasA rT2 (pad [wsHi, wsLo]) mem env ∧ env rW2 = wkValid ∧ hasA rT6 [wksHi, wksLo] mem env
  let Δ20 := 24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 185500 * (k + 2) + 22000
  let stepTS := (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + (7 * (k + 2)) * 11500 + 8290
  let stepCP := 7 * (k + 2) + 2 * 110 + 340
  let stepSel := (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + 690
  have hBnd : s0.mem.length + Δ20 + 2 * stepTS + 3 * stepCP + 2 * stepSel + 22 + 28 + 22 +
      1020 + 50 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; dsimp only [Δ20, stepTS, stepCP, stepSel]
    nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem, hbwLe]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have _h0W : ∀ {mem env}, (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h35 : MiniStateOk lib (qbCallB offs.offQBTapeSym rT1 [.var rUDHW, .var rDLenW, .var rVec1,
        .var rHdrW, .var rBw, .var rInit, .var rK, .const 1]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ20 b20 Base)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ20 + stepTS) b35 E1) ((k + 2) * (7 * (k + 2)) * 700 + (k + 2) * 1730 +
        (7 * (k + 2)) * 7050 + 11850) := by
    rw [show Δ20 + stepTS =
        Δ20 + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + (7 * (k + 2)) * 11500 + 8290 by
      dsimp only [stepTS]; ring]
    exact qbStep_tapeSym (maxK := k + 2) (maxBw := 7 * (k + 2)) (useHdr := 1) (by decide) hSpec.hTS
      (by decide) (by decide) (by
        rw [show ∀ x, x + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + (7 * (k + 2)) * 11500 +
          8300 = x + stepTS + 10 from fun x => by dsimp only [stepTS]; ring]
        linarith only [hBnd]) hB35_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 0) (len := k)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        simp only [Nat.add_zero] at hsub; rw [hlHE] at hsub
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, h1W,
          by rw [hbwE, hLUD], by rw [hLUD, hLDL], by rw [hLUD, hL1], by rw [hLUD, hLhdr],
          by rw [hb1.hk, hLjob], rfl, by rw [hLUD]; exact hbwLe, 
          (by rw [hLjob]; exact Nat.le_add_right k 2), h1W,
          (by
            have h_ := hb1.hUDArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          (by
            have h_ := hb1.hDLArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          (by have h_ := hb1.hV1Arr; rw [hbwE] at h_; exact h_), hex.2.1.2, hsub,
          hb1.hUDLo, hb1.hDLLo, hb1.hV1Lo, hex.2.1.1, hb1.hInitLo⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex,
          (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩)
  have hsP2 : MiniStateOk lib (qbSet rA4 (.bin .sub (.var rBw) (.const 2))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ20 + stepTS) b35 E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ20 + stepTS + 22) b35 E1a) 11 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun _ _ _ _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        exact ⟨Or.inr (Or.inl rfl), trivial, h2W, trivial⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (hfrB hfr) hex.1,
          fA (by decide) (hfrB hfr) hex.2⟩,
         by rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]
            rw [hb1.hbw, hb1.hlQ]⟩)
  have hpDS : MiniStateOk lib (qbCall offs.offQBCopyPad rT1
        [.var rT1, .const 0, .const 2, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ20 + stepTS + 22) b35 E1a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ20 + stepTS + 22 + stepCP) b35 E2) (2 * 65 + 160) := by
    rw [show Δ20 + stepTS + 22 + stepCP =
        (Δ20 + stepTS + 22) + 7 * (k + 2) + 2 * 110 + 340 by
      dsimp only [stepCP]; ring]
    exact qbStep_copyPad (maxCopy := 2) (maxDst := 7 * (k + 2)) (xs := [dsHi, dsLo]) (by decide)
      hSpec.hCopy (by decide) (by decide) (by
        rw [show ∀ x, x + 7 * (k + 2) + 2 * 110 + 350 = x + stepCP + 10 from fun x =>
          by dsimp only [stepCP]; ring]
        linarith only [hBnd])
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have h0s : (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env := by
          dsimp only [MiniExpr.safe]; exact Nat.two_pow_pos cfg.W
        have h2s : (MiniExpr.const 2 : MiniExpr 56).safe cfg witBits mem env := by
          dsimp only [MiniExpr.safe]; exact h2W
        exact ⟨trivial, h0s, h2s, trivial, trivial, rfl, hex.2, hbwE,
          by dsimp only [List.length_cons, List.length_nil]; exact (Nat.sub_add_cancel hbw2).le,
          le_rfl, hbwLe,
          by have hk1 := qb_k2_le_cube k; linarith only [hb1.hwBnd, hk1, hbwLe],
          by simpa [Nat.add_zero] using hex.1.2.2⟩)
      (fun s s' env oP hfr hb1 hex hg har => by
        have har' : ArrOk cfg s'.mem oP (pad [dsHi, dsLo]) := by
          have hp := qbCopyPadSpec_padBE [dsHi, dsLo] bw 2 rfl hbw2
          dsimp only [qbCopyPadList] at hp
          simpa [hp, pad] using har
        exact ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            hfr hex.1.1,
          ⟨(by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har')⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩)
  let ΔA := Δ20 + stepTS + 22 + stepCP
  have hE2F : ∀ {s s' env i v}, rT0 ≠ i → rHdrW ≠ i → rHdrOk ≠ i → rAcceptStepOk ≠ i →
      rW0 ≠ i → rT3 ≠ i → rT1 ≠ i → rA4 ≠ i →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E2 s.mem env → E2 s'.mem (Function.update env i v) := fun h0 hw ho ha hW h3 h1 h4 hfr hex =>
    ⟨fBase h0.symm hw.symm ho.symm ha.symm hW.symm h3.symm hfr hex.1,
     fA h1 hfr hex.2.1, Function.update_of_ne h4 _ _ ▸ hex.2.2⟩
  have hsY : MiniStateOk lib (qbSet rA0 (.bin .add (.var rInit) (.var rK))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ20 + stepTS + 22 + stepCP) b35 E2)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 28) b35 E2a) 14 := by
    rw [show ΔA + 28 =
        (Δ20 + stepTS + 22 + stepCP) + 28 by
      dsimp only [ΔA]]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        exact ⟨Or.inl rfl, trivial, trivial, by
          rw [hb1.hk]; linarith only [hi2]⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨hE2F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (hfrB hfr) hex,
         by
           rw [Function.update_self, Function.update_of_ne (by decide)]
           dsimp only [MiniExpr.eval, miniBinEval]; rw [hb1.hk]⟩)
  have h49 : MiniStateOk lib (qbCallB offs.offQBTapeSym rT2 [.var rUWHW, .var rVecK, .var rVec1,
        .var rHdrW, .var rBw, .var rA0, .var rK, .const 0]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 28) b35 E2a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 28 + stepTS) b49 E3) ((k + 2) * (7 * (k + 2)) * 700 + (k + 2) * 1730 +
        (7 * (k + 2)) * 7050 + 11850) := by
    rw [show ΔA + 28 + stepTS =
        (ΔA + 28) + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + (7 * (k + 2)) * 11500 +
          8290 by
      dsimp only [stepTS]; ring]
    exact qbStep_tapeSym (maxK := k + 2) (maxBw := 7 * (k + 2)) (useHdr := 0) (by decide) hSpec.hTS
      (by decide) (by decide) (by
        try dsimp only [ΔA]
        rw [show ∀ x, x + (k + 2) * (7 * (k + 2)) * 1200 + (k + 2) * 2200 + (7 * (k + 2)) * 11500 +
          8300 = x + stepTS + 10 from fun x => by dsimp only [stepTS]; ring]
        linarith only [hBnd]) hB49_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := k) (len := k)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        rw [← hex.2, hlHE] at hsub
        have hlo : gatesPtr + 3 * maxGates ≤ env rA0 := by
          rw [hex.2]; exact Nat.le_trans hb1.hInitLo (Nat.le_add_right _ _)
        have h0s : (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env := by
          dsimp only [MiniExpr.safe]; exact Nat.two_pow_pos cfg.W
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, h0s,
          by rw [hbwE, hLUW], by rw [hLUW, hLK], by rw [hLUW, hL1], by rw [hLUW, hLhdr],
          by rw [hb1.hk, hLy], rfl, by rw [hLUW]; exact hbwLe, 
          (by rw [hLy]; exact Nat.le_add_right k 2), Nat.two_pow_pos cfg.W,
          (by
            have h_ := hb1.hUWArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          (by have h_ := hb1.hVKArr; rw [hbwE] at h_; exact h_),
          (by have h_ := hb1.hV1Arr; rw [hbwE] at h_; exact h_),
          hex.1.1.2.1.2, hsub, hb1.hUWLo, hb1.hVKLo, hb1.hV1Lo, hex.1.1.2.1.1, hlo⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨hE2F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hfr hex.1,
          (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩)
  have hpWS : MiniStateOk lib (qbCall offs.offQBCopyPad rT2
        [.var rT2, .const 0, .const 2, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 28 + stepTS) b49 E3)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 28 + stepTS + stepCP) b49 E4) (2 * 65 + 160) := by
    rw [show ΔA + 28 + stepTS + stepCP =
        (ΔA + 28 + stepTS) + 7 * (k + 2) + 2 * 110 + 340 by
      dsimp only [stepCP]; ring]
    exact qbStep_copyPad (maxCopy := 2) (maxDst := 7 * (k + 2)) (xs := [wsHi, wsLo]) (by decide)
      hSpec.hCopy (by decide) (by decide) (by
        try dsimp only [ΔA]
        rw [show ∀ x, x + 7 * (k + 2) + 2 * 110 + 350 = x + stepCP + 10 from fun x =>
          by dsimp only [stepCP]; ring]
        linarith only [hBnd])
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have h0s : (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env := by
          dsimp only [MiniExpr.safe]; exact Nat.two_pow_pos cfg.W
        have h2s : (MiniExpr.const 2 : MiniExpr 56).safe cfg witBits mem env := by
          dsimp only [MiniExpr.safe]; exact h2W
        exact ⟨trivial, h0s, h2s, trivial, trivial, rfl, hex.1.2.2, hbwE,
          by dsimp only [List.length_cons, List.length_nil]; exact (Nat.sub_add_cancel hbw2).le,
          le_rfl, hbwLe,
          by have hk1 := qb_k2_le_cube k; linarith only [hb1.hwBnd, hk1, hbwLe],
          by simpa [Nat.add_zero] using hex.2.2⟩)
      (fun s s' env oP hfr hb1 hex hg har => by
        have har' : ArrOk cfg s'.mem oP (pad [wsHi, wsLo]) := by
          have hp := qbCopyPadSpec_padBE [wsHi, wsLo] bw 2 rfl hbw2
          dsimp only [qbCopyPadList] at hp
          simpa [hp, pad] using har
        exact ⟨hE2F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hfr hex.1,
          (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har')⟩)
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi, hex⟩ =>
      ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi,
       ⟨hex.1, hex.2.1⟩, ⟨hex.2.2.1, hex.2.2.2.1⟩,
       hex.2.2.2.2.1, hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2⟩)
    (fun _ h => h) (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
    (fun {code_} hxt_ => miniStateOk_seq h35 (miniStateOk_seq hsP2
      (miniStateOk_seq hpDS (miniStateOk_seq hsY (miniStateOk_seq h49
      (miniStateOk_seq hpWS (qbP3A_tail offs hSpec hMem kNext Post tNext hNext)))))) hxt_))
    hext hc hrel hlen hpc hStart hcont

private theorem qbP3B_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [
        qbCallB offs.offQBMulConstBE rT0 [.var rT0, .var rBw, .const 48],
        qbCallB offs.offQBMulConstBE rT1 [.var rT1, .var rBw, .const 12],
        qbCallB offs.offQBMulConstBE rT2 [.var rT2, .var rBw, .const 3],
        qbCallB offs.offQBAddVecCInBE rT0 [.var rT0, .var rT1, .var rBw, .const 0],
        qbCallB offs.offQBAddVecCInBE rT0 [.var rT0, .var rT2, .var rBw, .const 0],
        qbCallB offs.offQBAddVecCInBE rT0 [.var rT0, .var rT4, .var rBw, .const 0],
        qbSet rA0 (.bin .add (.const 8) (.var rLQ)),
        qbCallB offs.offQBMulConstBE rT0 [.var rT0, .var rBw, .var rA0],
        qbSet rA0 (.bin .mul (.const 3) (.var rLQ)),
        qbCallB offs.offQBAddConstBE rT0 [.var rT0, .var rBw, .var rA0]])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 235000 * (k + 2) ^ 2 + 355500 * (k + 2) + 43000)
        (QBP3AB_qb k) (QBP3AB_ex cfg k gatesPtr))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 865000 * (k + 2) ^ 2 + 467500 * (k + 2) + 47000)
        (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2).1
        (fun mem env =>
          let p2 := qbP2Pure k
          let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) p3.2.2 ∧
          env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rW0 = p2.2.2.2.1 ∧
          env rT3 = p2.2.2.2.2.1 ∧ env rW2 = p3.2.1))
      (350000 * (k + 2) ^ 2 + 155000 * (k + 2) + 17000) := by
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
  let b20 := p2.1; let hdrOk := p2.2.1; let acceptStepOk := p2.2.2.1
  let canStep := p2.2.2.2.1; let nuClk0 := p2.2.2.2.2.1
  let hdrW := p2.2.2.2.2.2.1; let uStW := p2.2.2.2.2.2.2
  let dLenW := pad ((initW.drop lQ).take lQ)
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let wtHiArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c
  let wtLoArr := (List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)
  let _p_b35 := qTapeSymCore b20 uDHW dLenW vec1 hdrW ((initW.drop 0).take k) true
  let b35 := _p_b35.1; let dsHi := _p_b35.2.1; let dsLo := _p_b35.2.2
  let _p_b49 := qTapeSymCore b35 uWHW vecK vec1 hdrW ((initW.drop k).take k) false
  let b49 := _p_b49.1; let wsHi := _p_b49.2.1; let wsLo := _p_b49.2.2
  let _p_b50 := qBuildSelectFromArray b49 uKHW wtHiArr
  let b50 := _p_b50.1; let wksHi := _p_b50.2
  let _p_b51 := qBuildSelectFromArray b50 uKHW wtLoArr
  let b51 := _p_b51.1; let wksLo := _p_b51.2
  let _p_b52 := qBuildGateMask b51 wksHi wksLo 8
  let b52 := _p_b52.1; let wkValid1 := _p_b52.2
  let _p_b53 := qBuildGateMask b52 wkValid1 wkValid1 3
  let b53 := _p_b53.1; let wkValid := _p_b53.2
  let dsPad := pad [dsHi, dsLo]
  let wsPad := pad [wsHi, wsLo]
  let wkPad := pad [wksHi, wksLo]
  let _p_b54 := qBuildMulConstBE b53 uStW 48
  let b54 := _p_b54.1; let st48 := _p_b54.2
  let _p_b55 := qBuildMulConstBE b54 dsPad 12
  let b55 := _p_b55.1; let ds12 := _p_b55.2
  let _p_b56 := qBuildMulConstBE b55 wsPad 3
  let b56 := _p_b56.1; let ws3 := _p_b56.2
  let _p_b57 := qAddVecCInBE b56 st48 ds12 0
  let b57 := _p_b57.1; let e1 := _p_b57.2
  let _p_b58 := qAddVecCInBE b57 e1 ws3 0
  let b58 := _p_b58.1; let e2 := _p_b58.2
  let _p_b59 := qAddVecCInBE b58 e2 wkPad 0
  let b59 := _p_b59.1; let entIdx := _p_b59.2
  let _p_b60 := qBuildMulConstBE b59 entIdx (8 + lQ)
  let b60 := _p_b60.1; let entMul := _p_b60.2
  let _p_b61 := qBuildAddConstBE b60 entMul (3 * lQ)
  let b61 := _p_b61.1; let entOff := _p_b61.2
  have hbwB := buildQStep_bw_bounds k
  have hbw2 : 2 ≤ bw := hbwB.2.2.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hLuStW : uStW.length = bw := padBE_length bw _ (by simp [List.length_take]; omega)
  have hLds : dsPad.length = bw := padBE_length bw _ (by simp; omega)
  have hLws : wsPad.length = bw := padBE_length bw _ (by simp; omega)
  have hLwk : wkPad.length = bw := padBE_length bw _ (by simp; omega)
  have hLst48 : st48.length = bw := (qBuildMulConstBE_len b53 uStW 48).trans hLuStW
  have hLds12 : ds12.length = bw := (qBuildMulConstBE_len b54 dsPad 12).trans hLds
  have hLws3 : ws3.length = bw := (qBuildMulConstBE_len b55 wsPad 3).trans hLws
  have hLe1 : e1.length = bw :=
    (qAddVecCInBE_zero_len b56 st48 ds12).trans (by rw [hLst48, hLds12, min_self])
  have hLe2 : e2.length = bw :=
    (qAddVecCInBE_zero_len b57 e1 ws3).trans (by rw [hLe1, hLws3, min_self])
  have hLeIdx : entIdx.length = bw :=
    (qAddVecCInBE_zero_len b58 e2 wkPad).trans (by rw [hLe2, hLwk, min_self])
  have hLeMul : entMul.length = bw := (qBuildMulConstBE_len b59 entIdx (8 + lQ)).trans hLeIdx
  have h053 : qGateInv b20 b53 :=
    qGateInv_trans (qTapeSymCore_gateInv _ _ _ _ _ _ _)
      (qGateInv_trans (qTapeSymCore_gateInv _ _ _ _ _ _ _)
      (qGateInv_trans (qBuildSelectFromArray_gateInv _ _ _)
      (qGateInv_trans (qBuildSelectFromArray_gateInv _ _ _)
      (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _) (qBuildGateMask_gateInv _ _ _ _)))))
  have hi54 : qGateInv b53 b54 := qBuildMulConstBE_gateInv _ _ _
  have hi55 : qGateInv b54 b55 := qBuildMulConstBE_gateInv _ _ _
  have hi56 : qGateInv b55 b56 := qBuildMulConstBE_gateInv _ _ _
  have hi57 : qGateInv b56 b57 := qAddVecCInBE_gateInv _ _ _ _
  have hi58 : qGateInv b57 b58 := qAddVecCInBE_gateInv _ _ _ _
  have hi59 : qGateInv b58 b59 := qAddVecCInBE_gateInv _ _ _ _
  have hi60 : qGateInv b59 b60 := qBuildMulConstBE_gateInv _ _ _
  have hi61 : qGateInv b60 b61 := qBuildAddConstBE_gateInv _ _ _
  have hBdOf : ∀ b, qGateInv b53 b → qGateInv b b61 → ∀ step, step ≤ 4096 * (k + 2) ^ 3 →
      b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W := by
    intro b h1 h2 step hst
    have hpb := qbPhases_bounds k
    have hb61_p3 : b61 = (qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2).1 := rfl
    exact qb_stepBd rfl hwBnd (qGateInv_trans hpb.1 (qGateInv_trans h053 h1))
      (qGateInv_trans h2 (hb61_p3 ▸ hpb.2.2.1)) hst
  have h54to61 := qGateInv_trans hi54 (qGateInv_trans hi55 (qGateInv_trans hi56
    (qGateInv_trans hi57 (qGateInv_trans hi58 (qGateInv_trans hi59
    (qGateInv_trans hi60 hi61))))))
  have hB54_bd : b53.gates.length + 7 * uStW.length * uStW.length ≤ maxGates ∧
      b53.nextWire + 7 * uStW.length * uStW.length < 2 ^ cfg.W :=
    hBdOf b53 (qGateInv_refl _) h54to61 (7 * uStW.length * uStW.length)
      (by
        rw [hLuStW]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe, hbwB.1])
  have hB55_bd : b54.gates.length + 7 * dsPad.length * dsPad.length ≤ maxGates ∧
      b54.nextWire + 7 * dsPad.length * dsPad.length < 2 ^ cfg.W :=
    hBdOf b54 hi54 (qGateInv_trans hi55 (qGateInv_trans hi56 (qGateInv_trans hi57
      (qGateInv_trans hi58 (qGateInv_trans hi59 (qGateInv_trans hi60 hi61))))))
      (7 * dsPad.length * dsPad.length) (by
        rw [hLds]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB56_bd : b55.gates.length + 7 * wsPad.length * wsPad.length ≤ maxGates ∧
      b55.nextWire + 7 * wsPad.length * wsPad.length < 2 ^ cfg.W :=
    hBdOf b55 (qGateInv_trans hi54 hi55) (qGateInv_trans hi56 (qGateInv_trans hi57
      (qGateInv_trans hi58 (qGateInv_trans hi59 (qGateInv_trans hi60 hi61)))))
      (7 * wsPad.length * wsPad.length) (by
        rw [hLws]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB57_bd : b56.gates.length + 7 * st48.length ≤ maxGates ∧
      b56.nextWire + 7 * st48.length < 2 ^ cfg.W :=
    hBdOf b56 (qGateInv_trans hi54 (qGateInv_trans hi55 hi56)) (qGateInv_trans hi57
      (qGateInv_trans hi58 (qGateInv_trans hi59 (qGateInv_trans hi60 hi61))))
      (7 * st48.length) (by
        rw [hLst48]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB58_bd : b57.gates.length + 7 * e1.length ≤ maxGates ∧
      b57.nextWire + 7 * e1.length < 2 ^ cfg.W :=
    hBdOf b57 (qGateInv_trans hi54 (qGateInv_trans hi55 (qGateInv_trans hi56 hi57)))
      (qGateInv_trans hi58 (qGateInv_trans hi59 (qGateInv_trans hi60 hi61)))
      (7 * e1.length) (by
        rw [hLe1]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB59_bd : b58.gates.length + 7 * e2.length ≤ maxGates ∧
      b58.nextWire + 7 * e2.length < 2 ^ cfg.W :=
    hBdOf b58 (qGateInv_trans hi54 (qGateInv_trans hi55 (qGateInv_trans hi56
      (qGateInv_trans hi57 hi58)))) (qGateInv_trans hi59 (qGateInv_trans hi60 hi61))
      (7 * e2.length) (by
        rw [hLe2]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB60_bd : b59.gates.length + 7 * entIdx.length * entIdx.length ≤ maxGates ∧
      b59.nextWire + 7 * entIdx.length * entIdx.length < 2 ^ cfg.W :=
    hBdOf b59 (qGateInv_trans hi54 (qGateInv_trans hi55 (qGateInv_trans hi56
      (qGateInv_trans hi57 (qGateInv_trans hi58 hi59))))) (qGateInv_trans hi60 hi61)
      (7 * entIdx.length * entIdx.length) (by
        rw [hLeIdx]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB61_bd : b60.gates.length + 7 * entMul.length ≤ maxGates ∧
      b60.nextWire + 7 * entMul.length < 2 ^ cfg.W :=
    hBdOf b60 (qGateInv_trans hi54 (qGateInv_trans hi55 (qGateInv_trans hi56
      (qGateInv_trans hi57 (qGateInv_trans hi58 (qGateInv_trans hi59 hi60)))))) hi61
      (7 * entMul.length) (by
        rw [hLeMul]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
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
  let E0 := fun mem env => Base mem env ∧ hasA rT0 uStW mem env ∧ hasA rT1 dsPad mem env ∧
    hasA rT2 wsPad mem env ∧ hasA rT4 wkPad mem env
  let E1 := fun mem env => Base mem env ∧ hasA rT0 st48 mem env ∧ hasA rT1 dsPad mem env ∧
    hasA rT2 wsPad mem env ∧ hasA rT4 wkPad mem env
  let E2 := fun mem env => Base mem env ∧ hasA rT0 st48 mem env ∧ hasA rT1 ds12 mem env ∧
    hasA rT2 wsPad mem env ∧ hasA rT4 wkPad mem env
  let E3 := fun mem env => Base mem env ∧ hasA rT0 st48 mem env ∧ hasA rT1 ds12 mem env ∧
    hasA rT2 ws3 mem env ∧ hasA rT4 wkPad mem env
  let E4 := fun mem env => Base mem env ∧ hasA rT0 e1 mem env ∧
    hasA rT2 ws3 mem env ∧ hasA rT4 wkPad mem env
  let E5 := fun mem env => Base mem env ∧ hasA rT0 e2 mem env ∧ hasA rT4 wkPad mem env
  let E6 := fun mem env => Base mem env ∧ hasA rT0 entIdx mem env
  let E6a := fun mem env => E6 mem env ∧ env rA0 = 8 + lQ
  let E7 := fun mem env => Base mem env ∧ hasA rT0 entMul mem env
  let E7a := fun mem env => E7 mem env ∧ env rA0 = 3 * lQ
  let Δ53 := 24576 * (k + 2) ^ 3 + 235000 * (k + 2) ^ 2 + 355500 * (k + 2) + 43000
  let stepMul := (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 365
  let stepAdd := (7 * (k + 2)) * 3050 + 390
  let stepAddC := (7 * (k + 2)) * 3200 + 860
  have hBnd : s0.mem.length + Δ53 + 4 * stepMul + 3 * stepAdd + 44 + stepAddC + 20 ≤
      cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; dsimp only [Δ53, stepMul, stepAdd, stepAddC]
    nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem, hbwLe]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have h0W : ∀ {mem env}, (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h3W : ∀ {mem env}, (MiniExpr.const 3 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h12W : ∀ {mem env}, (MiniExpr.const 12 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h48W : ∀ {mem env}, (MiniExpr.const 48 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h54 : MiniStateOk lib (qbCallB offs.offQBMulConstBE rT0 [.var rT0, .var rBw, .const 48])
      cfg dataBits witBits (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs Δ53 b53 E0)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ53 + stepMul) b54 E1) ((7 * (k + 2)) ^ 2 * 1750 + (7 * (k + 2)) * 3800 + 2180) := by
    rw [show Δ53 + stepMul =
        Δ53 + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 365 by
      dsimp only [stepMul]; ring]
    rw [show (7 * (k + 2)) ^ 2 =
        (7 * (k + 2)) * (7 * (k + 2)) from sq _]
    exact qbStep_mulConst (maxLen := 7 * (k + 2)) (by decide) hSpec.hMulC (by decide) (by decide)
      (by
        rw [show ∀ x, x + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 380 = x +
          stepMul + 15 from fun x => by dsimp only [stepMul]; ring]
        linarith only [hBnd]) hB54_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        exact ⟨trivial, trivial, h48W, by rw [hbwE, hLuStW], rfl, by rw [hLuStW]; exact hbwLe,
          (by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]), hex.2.1.2, hex.2.1.1⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1,
         ⟨(by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩,
         fA (by decide) hfr hex.2.2.1, fA (by decide) hfr hex.2.2.2.1,
         fA (by decide) hfr hex.2.2.2.2⟩)
  have h55 : MiniStateOk lib (qbCallB offs.offQBMulConstBE rT1 [.var rT1, .var rBw, .const 12])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ53 + stepMul) b54 E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 2 * stepMul) b55 E2)
      ((7 * (k + 2)) ^ 2 * 1750 + (7 * (k + 2)) * 3800 + 2180) := by
    rw [show Δ53 + 2 * stepMul =
        (Δ53 + stepMul) + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 365 by
      dsimp only [stepMul]; ring]
    rw [show (7 * (k + 2)) ^ 2 =
        (7 * (k + 2)) * (7 * (k + 2)) from sq _]
    exact qbStep_mulConst (maxLen := 7 * (k + 2)) (by decide) hSpec.hMulC (by decide) (by decide)
      (by
        rw [show ∀ x, x + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 380 = x +
          stepMul + 15 from fun x => by dsimp only [stepMul]; ring]
        linarith only [hBnd]) hB55_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        exact ⟨trivial, trivial, h12W, by rw [hbwE, hLds], rfl, by rw [hLds]; exact hbwLe,
          (by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]), hex.2.2.1.2, hex.2.2.1.1⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1,
         fA (by decide) hfr hex.2.1,
         ⟨(by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩,
         fA (by decide) hfr hex.2.2.2.1, fA (by decide) hfr hex.2.2.2.2⟩)
  have h56 : MiniStateOk lib (qbCallB offs.offQBMulConstBE rT2 [.var rT2, .var rBw, .const 3])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 2 * stepMul) b55 E2)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 3 * stepMul) b56 E3)
      ((7 * (k + 2)) ^ 2 * 1750 + (7 * (k + 2)) * 3800 + 2180) := by
    rw [show Δ53 + 3 * stepMul =
        (Δ53 + 2 * stepMul) + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 365 by
      dsimp only [stepMul]; ring]
    rw [show (7 * (k + 2)) ^ 2 =
        (7 * (k + 2)) * (7 * (k + 2)) from sq _]
    exact qbStep_mulConst (maxLen := 7 * (k + 2)) (by decide) hSpec.hMulC (by decide) (by decide)
      (by
        rw [show ∀ x, x + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 380 = x +
          stepMul + 15 from fun x => by dsimp only [stepMul]; ring]
        linarith only [hBnd]) hB56_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        exact ⟨trivial, trivial, h3W, by rw [hbwE, hLws], rfl, by rw [hLws]; exact hbwLe,
          (by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]), hex.2.2.2.1.2,
            hex.2.2.2.1.1⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1,
         fA (by decide) hfr hex.2.1, fA (by decide) hfr hex.2.2.1,
         ⟨(by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩,
         fA (by decide) hfr hex.2.2.2.2⟩)
  have h57 : MiniStateOk lib
      (qbCallB offs.offQBAddVecCInBE rT0 [.var rT0, .var rT1, .var rBw, .const 0])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 3 * stepMul) b56 E3)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 3 * stepMul + stepAdd) b57 E4) ((7 * (k + 2)) * 1650 + 1780) := by
    rw [show Δ53 + 3 * stepMul + stepAdd =
        (Δ53 + 3 * stepMul) + (7 * (k + 2)) * 3050 + 390 by
      dsimp only [stepAdd]; ring]
    exact qbStep_addVecCIn (by decide) hSpec.hAdd (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 3050 + 400 = x + stepAdd + 10 from fun x =>
          by dsimp only [stepAdd]; ring]
        linarith only [hBnd]) hB57_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, h0W, by rw [hbwE, hLst48], by rw [hLst48, hLds12],
          rfl, by rw [hLst48]; exact hbwLe, Nat.two_pow_pos cfg.W, hex.2.1.2, hex.2.2.1.2,
          hex.2.1.1, hex.2.2.1.1⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1,
         ⟨(by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩,
         fA (by decide) hfr hex.2.2.2.1, fA (by decide) hfr hex.2.2.2.2⟩)
  have h58 : MiniStateOk lib
      (qbCallB offs.offQBAddVecCInBE rT0 [.var rT0, .var rT2, .var rBw, .const 0])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 3 * stepMul + stepAdd) b57 E4)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 3 * stepMul + 2 * stepAdd) b58 E5) ((7 * (k + 2)) * 1650 + 1780) := by
    rw [show Δ53 + 3 * stepMul + 2 * stepAdd =
        (Δ53 + 3 * stepMul + stepAdd) + (7 * (k + 2)) * 3050 + 390 by
      dsimp only [stepAdd]; ring]
    exact qbStep_addVecCIn (by decide) hSpec.hAdd (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 3050 + 400 = x + stepAdd + 10 from fun x =>
          by dsimp only [stepAdd]; ring]
        linarith only [hBnd]) hB58_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, h0W, by rw [hbwE, hLe1], by rw [hLe1, hLws3],
          rfl, by rw [hLe1]; exact hbwLe, Nat.two_pow_pos cfg.W, hex.2.1.2, hex.2.2.1.2,
          hex.2.1.1, hex.2.2.1.1⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1,
         ⟨(by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩,
         fA (by decide) hfr hex.2.2.2⟩)
  have h59 : MiniStateOk lib
      (qbCallB offs.offQBAddVecCInBE rT0 [.var rT0, .var rT4, .var rBw, .const 0])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 3 * stepMul + 2 * stepAdd) b58 E5)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 3 * stepMul + 3 * stepAdd) b59 E6) ((7 * (k + 2)) * 1650 + 1780) := by
    rw [show Δ53 + 3 * stepMul + 3 * stepAdd =
        (Δ53 + 3 * stepMul + 2 * stepAdd) + (7 * (k + 2)) * 3050 + 390 by
      dsimp only [stepAdd]; ring]
    exact qbStep_addVecCIn (by decide) hSpec.hAdd (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 3050 + 400 = x + stepAdd + 10 from fun x =>
          by dsimp only [stepAdd]; ring]
        linarith only [hBnd]) hB59_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, h0W, by rw [hbwE, hLe2], by rw [hLe2, hLwk],
          rfl, by rw [hLe2]; exact hbwLe, Nat.two_pow_pos cfg.W, hex.2.1.2, hex.2.2.2,
          hex.2.1.1, hex.2.2.1⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1,
         (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩)
  let ΔC := Δ53 + 3 * stepMul + 3 * stepAdd
  have hs60 : MiniStateOk lib (qbSet rA0 (.bin .add (.const 8) (.var rLQ))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ53 + 3 * stepMul + 3 * stepAdd) b59 E6)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 22) b59 E6a) 11 := by
    rw [show ΔC + 22 =
        (Δ53 + 3 * stepMul + 3 * stepAdd) + 22 by
      dsimp only [ΔC]]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔC]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        rw [hb1.hlQ]; have hk_ := qb_k2_le_cube k
        exact ⟨Or.inl rfl, (by linarith only [hwBnd, hk_]), trivial,
          (by linarith only [hwBnd, hk_, hbwB.1])⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1,
          fA (by decide) (hfrB hfr) hex.2⟩,
         by rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hb1.hlQ]⟩)
  have h60 : MiniStateOk lib (qbCallB offs.offQBMulConstBE rT0 [.var rT0, .var rBw, .var rA0])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 22) b59 E6a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 22 + stepMul) b60 E7)
      ((7 * (k + 2)) ^ 2 * 1750 + (7 * (k + 2)) * 3800 + 2180) := by
    rw [show ΔC + 22 + stepMul =
        (ΔC + 22) + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 365 by
      dsimp only [stepMul]; ring]
    rw [show (7 * (k + 2)) ^ 2 =
        (7 * (k + 2)) * (7 * (k + 2)) from sq _]
    exact qbStep_mulConst (maxLen := 7 * (k + 2)) (by decide) hSpec.hMulC (by decide) (by decide)
      (by
        try dsimp only [ΔC]
        rw [show ∀ x, x + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 380 = x +
          stepMul + 15 from fun x => by dsimp only [stepMul]; ring]
        linarith only [hBnd]) hB60_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have h8W : 8 + lQ < 2 ^ cfg.W :=
          (by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_, hbwB.1])
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hLeIdx], hex.2, by rw [hLeIdx]; exact hbwLe,
          h8W, hex.1.2.2, hex.1.2.1⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1.1,
         (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩)
  have hs61 : MiniStateOk lib (qbSet rA0 (.bin .mul (.const 3) (.var rLQ))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 22 + stepMul) b60 E7)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 44 + stepMul) b60 E7a) 11 := by
    rw [show ΔC + 44 + stepMul =
        (ΔC + 22 + stepMul) + 22 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔC]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        rw [hb1.hlQ]; have hk_ := qb_k2_le_cube k
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), (by linarith only [hwBnd, hk_]), trivial,
          (by linarith only [hwBnd, hk_, hbwB.1])⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1,
          fA (by decide) (hfrB hfr) hex.2⟩,
         by rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hb1.hlQ]⟩)
  have h61 : MiniStateOk lib (qbCallB offs.offQBAddConstBE rT0 [.var rT0, .var rBw, .var rA0])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 44 + stepMul) b60 E7a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (24576 * (k + 2) ^ 3 + 865000 * (k + 2) ^ 2 + 467500 * (k + 2) + 47000) b61
        (fun mem env => gatesPtr + 3 * maxGates ≤ env rT0 ∧ ArrOk cfg mem (env rT0) entOff ∧
          env rHdrOk = hdrOk ∧ env rAcceptStepOk = acceptStepOk ∧ env rW0 = canStep ∧
          env rT3 = nuClk0 ∧ env rW2 = wkValid))
      ((7 * (k + 2)) * 1750 + 2030) :=
    qb_mono_del (Δ1 := (ΔC + 44 + stepMul) + (7 * (k + 2)) * 3200 + 860)
      (by dsimp only [ΔC, Δ53, stepMul, stepAdd]
          nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
      (fun _ _ h => h)
      (qbStep_addConst (maxLen := 7 * (k + 2)) (c := 3 * lQ) (by decide) hSpec.hAddC (by decide)
        (by decide) (by
          try dsimp only [ΔC]
          rw [show ∀ x, x + (7 * (k + 2)) * 3200 + 870 = x + stepAddC + 10 from fun x =>
            by dsimp only [stepAddC]; ring]
          linarith only [hBnd]) hB61_bd
        (fun mem env hb1 hex => by
          dsimp only [MiniExpr.eval]
          have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
          have h3lW : 3 * lQ < 2 ^ cfg.W :=
            (by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_, hbwB.1])
          exact ⟨trivial, trivial, trivial, by rw [hbwE, hLeMul], hex.2,
            by rw [hLeMul]; exact hbwLe,
            h3lW, hex.1.2.2, hex.1.2.1⟩)
        (fun s s' env oP hfr _ hex hg har =>
          let hb := fBase (by decide) (by decide) (by decide) (by decide) (by decide) hex.1.1
          ⟨(by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har),
           hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩))
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun s ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi, hex⟩ =>
      ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi,
       ⟨hex.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.2.1,
        hex.2.2.2.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.2.2.2⟩,
       ⟨hex.1, hex.2.1⟩, ⟨hex.2.2.1, hex.2.2.2.1⟩, ⟨hex.2.2.2.2.1, hex.2.2.2.2.2.1⟩,
       ⟨hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1⟩⟩)
    (fun _ h => h) (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
    (fun {code_} hxt_ => miniStateOk_seq h54 (miniStateOk_seq h55 (miniStateOk_seq h56
      (miniStateOk_seq h57 (miniStateOk_seq h58 (miniStateOk_seq h59 (miniStateOk_seq hs60
      (miniStateOk_seq h60 (miniStateOk_seq hs61 h61)))))))) hxt_))
    hext hc hrel hlen hpc hStart hcont
attribute [local irreducible] qbP2Pure qbP3Pure qbP4Pure qBuildConstVecBE
  QBP3AB_qb QBP3AB_ex in
theorem qbP3_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib (qbP3Body offs) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 185500 * (k + 2) + 22000)
        (qbP2Pure k).1
        (fun mem env =>
          let p2 := qbP2Pure k
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) p2.2.2.2.2.2.2 ∧
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rHdrW ∧
            ArrOk cfg mem (env rHdrW) p2.2.2.2.2.2.1 ∧
          env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rW0 = p2.2.2.2.1 ∧
          env rT3 = p2.2.2.2.2.1))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 865000 * (k + 2) ^ 2 + 467500 * (k + 2) + 47000)
        (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2).1
        (fun mem env =>
          let p2 := qbP2Pure k
          let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) p3.2.2 ∧
          env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rW0 = p2.2.2.2.1 ∧
          env rT3 = p2.2.2.2.2.1 ∧ env rW2 = p3.2.1))
      (370000 * (k + 2) ^ 2 + 275000 * (k + 2) + 47000) :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
    (qbP3A_execOk offs hSpec hMem _ _ _ (qbP3B_execOk offs hSpec hMem))
end BuildQStepCircuit
end Superlinear.ComputationBridge.T5ScheduleSubroutines
