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

private def QBP2A1_qb (k : ℕ) : QCircuitBuilder :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let vProgW := pad ((initW.drop 0).take lQ)
  let dLenW := pad ((initW.drop lQ).take lQ)
  let hLenW := pad ((initW.drop (2 * lQ)).take lQ)
  let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
  let b2 := (qBuildLtVecBE b0 (qBuildConstVecBE bw 0) vProgW).1
  let b3 := (qBuildLtVecBE b2 vProgW (qBuildConstVecBE bw (k + 1))).1
  let b4 := (qBuildLtVecBE b3 dLenW (qBuildConstVecBE bw (k + 1))).1
  (qBuildLtVecBE b4 hLenW (qBuildConstVecBE bw (k + 1))).1

private def QBP2A1_ex (cfg : MiniCfg) (k gatesPtr : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let uStW := pad ((initW.drop (2 * k + 1)).take lQ)
  let vProgW := pad ((initW.drop 0).take lQ)
  let dLenW := pad ((initW.drop lQ).take lQ)
  let hLenW := pad ((initW.drop (2 * lQ)).take lQ)
  let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
  let kGe2 := if k < 2 then 0 else 1
  let p2 := qBuildLtVecBE b0 (qBuildConstVecBE bw 0) vProgW
  let p3 := qBuildLtVecBE p2.1 vProgW (qBuildConstVecBE bw (k + 1))
  let p4 := qBuildLtVecBE p3.1 dLenW (qBuildConstVecBE bw (k + 1))
  let p5 := qBuildLtVecBE p4.1 hLenW (qBuildConstVecBE bw (k + 1))
  (((((gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) uStW) ∧
    env rT1 = kGe2) ∧ env rT2 = p2.2) ∧ env rT4 = p3.2) ∧ env rT5 = p4.2) ∧ env rT6 = p5.2

def QBP2AB_qb (k : ℕ) : QCircuitBuilder :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let vProgW := pad ((initW.drop 0).take lQ)
  let dLenW := pad ((initW.drop lQ).take lQ)
  let hLenW := pad ((initW.drop (2 * lQ)).take lQ)
  let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
  let _p_b2 := qBuildLtVecBE b0 (qBuildConstVecBE bw 0) vProgW
  let b2 := _p_b2.1; let vPos := _p_b2.2
  let _p_b3 := qBuildLtVecBE b2 vProgW (qBuildConstVecBE bw (k + 1))
  let b3 := _p_b3.1; let vLeK := _p_b3.2
  let _p_b4 := qBuildLtVecBE b3 dLenW (qBuildConstVecBE bw (k + 1))
  let b4 := _p_b4.1; let dLeK := _p_b4.2
  let _p_b5 := qBuildLtVecBE b4 hLenW (qBuildConstVecBE bw (k + 1))
  let b5 := _p_b5.1; let hLeK := _p_b5.2
  let _p_b6 := qBuildMulConstBE b5 vProgW (48 * (8 + lQ))
  let b6 := _p_b6.1; let v48 := _p_b6.2
  let _p_b7 := qBuildAddConstBE b6 v48 (3 * lQ)
  let b7 := _p_b7.1; let hdrW := _p_b7.2
  let _p_b8 := qAddVecCInBE b7 hdrW dLenW 0
  let b8 := _p_b8.1; let totW := _p_b8.2
  let _p_b9 := qBuildLtVecBE b8 totW (qBuildConstVecBE bw (k + 1))
  let b9 := _p_b9.1; let totLeK := _p_b9.2
  let _p_b10 := (List.range k).foldl
    (qMaskFoldStep totW ((initW.drop 0).take k)) (b9, 1)
  let b10 := _p_b10.1; let padOk := _p_b10.2
  let _p_b11 := (List.range k).foldl
    (qMaskFoldStep hLenW ((initW.drop k).take k)) (b10, 1)
  let b11 := _p_b11.1; let yMaskOk := _p_b11.2
  let kGe2 := if k < 2 then 0 else 1
  (qFoldListPure b11 [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk] 8 1).1
def QBP2AB_ex (cfg : MiniCfg) (k gatesPtr : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let vProgW := pad ((initW.drop 0).take lQ)
  let dLenW := pad ((initW.drop lQ).take lQ)
  let hLenW := pad ((initW.drop (2 * lQ)).take lQ)
  let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
  let _p_b2 := qBuildLtVecBE b0 (qBuildConstVecBE bw 0) vProgW
  let b2 := _p_b2.1; let vPos := _p_b2.2
  let _p_b3 := qBuildLtVecBE b2 vProgW (qBuildConstVecBE bw (k + 1))
  let b3 := _p_b3.1; let vLeK := _p_b3.2
  let _p_b4 := qBuildLtVecBE b3 dLenW (qBuildConstVecBE bw (k + 1))
  let b4 := _p_b4.1; let dLeK := _p_b4.2
  let _p_b5 := qBuildLtVecBE b4 hLenW (qBuildConstVecBE bw (k + 1))
  let b5 := _p_b5.1; let hLeK := _p_b5.2
  let _p_b6 := qBuildMulConstBE b5 vProgW (48 * (8 + lQ))
  let b6 := _p_b6.1; let v48 := _p_b6.2
  let _p_b7 := qBuildAddConstBE b6 v48 (3 * lQ)
  let b7 := _p_b7.1; let hdrW := _p_b7.2
  let _p_b8 := qAddVecCInBE b7 hdrW dLenW 0
  let b8 := _p_b8.1; let totW := _p_b8.2
  let _p_b9 := qBuildLtVecBE b8 totW (qBuildConstVecBE bw (k + 1))
  let b9 := _p_b9.1; let totLeK := _p_b9.2
  let _p_b10 := (List.range k).foldl
    (qMaskFoldStep totW ((initW.drop 0).take k)) (b9, 1)
  let b10 := _p_b10.1; let padOk := _p_b10.2
  let _p_b11 := (List.range k).foldl
    (qMaskFoldStep hLenW ((initW.drop k).take k)) (b10, 1)
  let b11 := _p_b11.1; let yMaskOk := _p_b11.2
  let kGe2 := if k < 2 then 0 else 1
  let _p_hdrOk := qFoldListPure b11
    [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk] 8 1
  let hdrOk := _p_hdrOk.2
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
  ArrOk cfg mem (env rT0) (pad ((initW.drop (2 * k + 1)).take lQ)) ∧
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rHdrW ∧
  ArrOk cfg mem (env rHdrW) hdrW ∧
  env rHdrOk = hdrOk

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

private theorem qbP2A_tail {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 155500 * (k + 2) + 14000)
        (QBP2AB_qb k) (QBP2AB_ex cfg k gatesPtr))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbSet rA0 (.bin .mul (.const 48) (.bin .add (.const 8) (.var rLQ))),
        qbCallB offs.offQBMulConstBE rT7 [.var rVProgW, .var rBw, .var rA0],
        qbSet rA0 (.bin .mul (.const 3) (.var rLQ)),
        qbCallB offs.offQBAddConstBE rHdrW [.var rT7, .var rBw, .var rA0],
        qbCallB offs.offQBAddVecCInBE rT7 [.var rHdrW, .var rDLenW, .var rBw, .const 0],
        qbCallB offs.offQBLtVecBE rT8 [.var rT7, .var rVecKP1, .var rBw],
        qbCallB offs.offQBMaskFold rT7 [.var rT7, .var rBw, .var rInit, .var rK],
        qbSet rA0 (.bin .add (.var rInit) (.var rK)),
        qbCallB offs.offQBMaskFold rT9 [.var rHLenW, .var rBw, .var rA0, .var rK],
        qbAndFold offs.offQBGate rHdrOk [rT1, rT2, rT4, rT5, rT6, rT8, rT7, rT9],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs ((24576 * (k + 2) ^ 3 + 5500 * (k + 2) + 4600) + 26 +
          4 * ((7 * (k + 2)) * 2600 + 370))
        (QBP2A1_qb k) (QBP2A1_ex cfg k gatesPtr))
      Post (107000 * (k + 2) ^ 2 + 86000 * (k + 2) + 15000 + tNext) := by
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
  let yVec := (initW.drop k).take k
  let vProgW := pad ((initW.drop 0).take lQ)
  let dLenW := pad ((initW.drop lQ).take lQ)
  let hLenW := pad ((initW.drop (2 * lQ)).take lQ)
  let uStW := pad ((initW.drop (2 * k + 1)).take lQ)
  let vec0 := qBuildConstVecBE bw 0
  let vecKP1 := qBuildConstVecBE bw (k + 1)
  let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
  let _p_b2 := qBuildLtVecBE b0 vec0 vProgW
  let b2 := _p_b2.1; let vPos := _p_b2.2
  let _p_b3 := qBuildLtVecBE b2 vProgW vecKP1
  let b3 := _p_b3.1; let vLeK := _p_b3.2
  let _p_b4 := qBuildLtVecBE b3 dLenW vecKP1
  let b4 := _p_b4.1; let dLeK := _p_b4.2
  let _p_b5 := qBuildLtVecBE b4 hLenW vecKP1
  let b5 := _p_b5.1; let hLeK := _p_b5.2
  let _p_b6 := qBuildMulConstBE b5 vProgW (48 * (8 + lQ))
  let b6 := _p_b6.1; let v48 := _p_b6.2
  let _p_b7 := qBuildAddConstBE b6 v48 (3 * lQ)
  let b7 := _p_b7.1; let hdrW := _p_b7.2
  let _p_b8 := qAddVecCInBE b7 hdrW dLenW 0
  let b8 := _p_b8.1; let totW := _p_b8.2
  let _p_b9 := qBuildLtVecBE b8 totW vecKP1
  let b9 := _p_b9.1; let totLeK := _p_b9.2
  let _p_b10 := (List.range k).foldl (qMaskFoldStep totW jobSlice) (b9, 1)
  let b10 := _p_b10.1; let padOk := _p_b10.2
  let _p_b11 := (List.range k).foldl (qMaskFoldStep hLenW yVec) (b10, 1)
  let b11 := _p_b11.1; let yMaskOk := _p_b11.2
  let kGe2 := if k < 2 then 0 else 1
  have hbwB := buildQStep_bw_bounds k
  have hlQbw : lQ ≤ bw := hbwB.2.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hL0 : vec0.length = bw := by simp [vec0, qBuildConstVecBE]
  have hLKP1 : vecKP1.length = bw := by simp [vecKP1, qBuildConstVecBE]
  have hLVP : vProgW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLDL : dLenW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLHL : hLenW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLv48 : v48.length = bw :=
    (qBuildMulConstBE_gates_len b5 vProgW (48 * (8 + lQ))).2.trans hLVP
  have hLhdr : hdrW.length = bw :=
    (qBuildAddConstBE_gates_len b6 v48 (3 * lQ)).2.trans hLv48
  have hLtot : totW.length = bw := by
    exact (qAddVecCInBE_zero_len b7 hdrW dLenW).trans (by rw [hLhdr, hLDL, min_self])
  have hLjob : jobSlice.length = k := by
    simp [jobSlice, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLy : yVec.length = k := by
    simp [yVec, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hp4_eq : qbP2Pure k = (
      let (b12, hdrOk) := qFoldListPure b11
        [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk] 8 1
      let cfgSink := [1] ++ List.replicate (cfgBits - 1) 0
      let (b13, vIsSink) := qBuildEqVec b12
        ((initW.drop (2 * k + cfgBits)).take cfgBits) cfgSink
      let uSt := (initW.drop (2 * k + 1)).take lQ
      let (b14, uStEqV) := qBuildEqVec b13 uSt ((initW.drop 0).take lQ)
      let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
      let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
      let (b14a, nuClk0) := qBuildGateMask b14 (uClk.getD 0 0) (uClk.getD 0 0) 3
      let (b14b, uClkLowZero) := qBuildEqConstBE b14a (uClk.drop 1) 0
      let (b14c, uClkLePow) := qBuildGateMask b14b nuClk0 uClkLowZero 14
      let (b14d, uAccOk) := qBuildGateMask b14c uStEqV uClkLePow 8
      let uHalt := initW.getD (2 * k) 0
      let vHalt := initW.getD (2 * k + cfgBits) 0
      let (b15, isAcceptLike) := qBuildGateMask b14d uHalt uAccOk 14
      let (b16, acceptStepOk) := qBuildGateMask b15 isAcceptLike vIsSink 8
      let (b17, uStLtV) := qBuildLtVecBE b16 uStW vProgW
      let (b18, nuHalt) := qBuildGateMask b17 uHalt uHalt 3
      let (b19, nvHalt) := qBuildGateMask b18 vHalt vHalt 3
      let (b20, canStep) := qFoldListPure b19 [nuHalt, nvHalt, uStLtV] 8 1
      (b20, hdrOk, acceptStepOk, canStep, nuClk0, hdrW, uStW)) := by
    dsimp only [qbP2Pure]
  have hInv0 : ∀ b, qGateInv b0 b → qGateInv b (qbP2Pure k).1 → ∀ step,
      step ≤ 4096 * (k + 2) ^ 3 →
        b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W :=
    fun b h0b hbp step hst => by
      have hpb := qbPhases_bounds k
      exact qb_stepBd rfl hwBnd h0b (qGateInv_trans hbp (qGateInv_trans hpb.2.1 hpb.2.2.1)) hst
  --Wait: use hpb.2.1 and hpb.2.2.1 directly!
  have hBdOf : ∀ b, qGateInv b0 b → qGateInv b b11 → ∀ step, step ≤ 4096 * (k + 2) ^ 3 →
      b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W := by
    intro b h0b hb11 step hst
    have hpb := qbPhases_bounds k
    have hb11_p2 : qGateInv b11 (qbP2Pure k).1 := by
      rw [hp4_eq]
      exact qGateInv_trans (qFoldListPure_gateInv _ _ _ _)
        (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
        (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildEqConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
          (qFoldListPure_gateInv _ _ _ _))))))))))))
    exact qb_stepBd rfl hwBnd h0b
      (qGateInv_trans hb11 (qGateInv_trans hb11_p2 (qGateInv_trans hpb.2.1 hpb.2.2.1))) hst
  have hi2 : qGateInv b0 b2 := qBuildLtVecBE_gateInv _ _ _
  have hi3 : qGateInv b2 b3 := qBuildLtVecBE_gateInv _ _ _
  have hi4 : qGateInv b3 b4 := qBuildLtVecBE_gateInv _ _ _
  have hi5 : qGateInv b4 b5 := qBuildLtVecBE_gateInv _ _ _
  have hi6 : qGateInv b5 b6 := qBuildMulConstBE_gateInv _ _ _
  have hi7 : qGateInv b6 b7 := qBuildAddConstBE_gateInv _ _ _
  have hi8 : qGateInv b7 b8 := qAddVecCInBE_gateInv _ _ _ _
  have hi9 : qGateInv b8 b9 := qBuildLtVecBE_gateInv _ _ _
  have hi10 : qGateInv b9 b10 := qMaskFold_gateInv _ _ _ _ _
  have hi11 : qGateInv b10 b11 := qMaskFold_gateInv _ _ _ _ _
  have h011 := qGateInv_trans hi2 (qGateInv_trans hi3 (qGateInv_trans hi4 (qGateInv_trans hi5
    (qGateInv_trans hi6 (qGateInv_trans hi7 (qGateInv_trans hi8 (qGateInv_trans hi9
    (qGateInv_trans hi10 hi11))))))))
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let E0 := fun mem env => hasA rT0 uStW mem env
  let E1 := fun mem env => E0 mem env ∧ env rT1 = kGe2
  let E2 := fun mem env => E1 mem env ∧ env rT2 = vPos
  let E3 := fun mem env => E2 mem env ∧ env rT4 = vLeK
  let E4 := fun mem env => E3 mem env ∧ env rT5 = dLeK
  let E5 := fun mem env => E4 mem env ∧ env rT6 = hLeK
  let E5a := fun mem env => E5 mem env ∧ env rA0 = 48 * (8 + lQ)
  let E6 := fun mem env => E5 mem env ∧ hasA rT7 v48 mem env
  let E6a := fun mem env => E6 mem env ∧ env rA0 = 3 * lQ
  let E7 := fun mem env => E5 mem env ∧ hasA rHdrW hdrW mem env ∧ hasA rT7 v48 mem env
  let E8 := fun mem env => E5 mem env ∧ hasA rHdrW hdrW mem env ∧ hasA rT7 totW mem env
  let E9 := fun mem env => E5 mem env ∧ hasA rHdrW hdrW mem env ∧
    hasA rT7 totW mem env ∧ env rT8 = totLeK
  let E10 := fun mem env => E5 mem env ∧ hasA rHdrW hdrW mem env ∧
    env rT8 = totLeK ∧ env rT7 = padOk
  let E10a := fun mem env => E10 mem env ∧ env rA0 = env rInit + k
  let E11 := fun mem env => E10 mem env ∧ env rT9 = yMaskOk
  let Δ1 := 24576 * (k + 2) ^ 3 + 5500 * (k + 2) + 4600
  let stepLt := (7 * (k + 2)) * 2600 + 370
  let stepMul := (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 365
  let stepAddC := (7 * (k + 2)) * 3200 + 860
  let stepAdd := (7 * (k + 2)) * 3050 + 390
  let stepMask := (k + 2) * (7 * (k + 2)) * 2700 + (k + 2) * 2400 + 990
  have hBnd : s0.mem.length + Δ1 + 26 + 4 * stepLt + 26 + stepMul + 22 + stepAddC +
      stepAdd + stepLt + stepMask + 28 + stepMask + 20 + 8 * 420 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    dsimp only [Δ1, stepLt, stepMul, stepAddC, stepAdd, stepMask]
    nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem, hbwLe]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have hB6_bd : b5.gates.length + 7 * vProgW.length * vProgW.length ≤ maxGates ∧
      b5.nextWire + 7 * vProgW.length * vProgW.length < 2 ^ cfg.W :=
    hBdOf b5 (qGateInv_trans hi2 (qGateInv_trans hi3 (qGateInv_trans hi4 hi5)))
      (qGateInv_trans hi6 (qGateInv_trans hi7 (qGateInv_trans hi8 (qGateInv_trans hi9
      (qGateInv_trans hi10 hi11)))))
      (7 * vProgW.length * vProgW.length) (by
        rw [hLVP]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB7_bd : b6.gates.length + 7 * v48.length ≤ maxGates ∧
      b6.nextWire + 7 * v48.length < 2 ^ cfg.W :=
    hBdOf b6 (qGateInv_trans hi2 (qGateInv_trans hi3 (qGateInv_trans hi4 (qGateInv_trans hi5 hi6))))
      (qGateInv_trans hi7 (qGateInv_trans hi8 (qGateInv_trans hi9 (qGateInv_trans hi10 hi11))))
      (7 * v48.length) (by
        rw [hLv48]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB8_bd : b7.gates.length + 7 * hdrW.length ≤ maxGates ∧
      b7.nextWire + 7 * hdrW.length < 2 ^ cfg.W :=
    hBdOf b7 (qGateInv_trans hi2 (qGateInv_trans hi3 (qGateInv_trans hi4
      (qGateInv_trans hi5 (qGateInv_trans hi6 hi7)))))
      (qGateInv_trans hi8 (qGateInv_trans hi9 (qGateInv_trans hi10 hi11)))
      (7 * hdrW.length) (by
        rw [hLhdr]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB9_bd : b8.gates.length + 6 * totW.length ≤ maxGates ∧
      b8.nextWire + 6 * totW.length < 2 ^ cfg.W :=
    hBdOf b8 (qGateInv_trans hi2 (qGateInv_trans hi3 (qGateInv_trans hi4
      (qGateInv_trans hi5 (qGateInv_trans hi6 (qGateInv_trans hi7 hi8))))))
      (qGateInv_trans hi9 (qGateInv_trans hi10 hi11))
      (6 * totW.length) (by
        rw [hLtot]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB10_bd : b9.gates.length + jobSlice.length * (6 * totW.length + 4) ≤ maxGates ∧
      b9.nextWire + jobSlice.length * (6 * totW.length + 4) < 2 ^ cfg.W :=
    hBdOf b9 (qGateInv_trans hi2 (qGateInv_trans hi3 (qGateInv_trans hi4
      (qGateInv_trans hi5 (qGateInv_trans hi6 (qGateInv_trans hi7 (qGateInv_trans hi8 hi9)))))))
      (qGateInv_trans hi10 hi11) (jobSlice.length * (6 * totW.length + 4))
      (by
        rw [hLjob, hLtot]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB11_bd : b10.gates.length + yVec.length * (6 * hLenW.length + 4) ≤ maxGates ∧
      b10.nextWire + yVec.length * (6 * hLenW.length + 4) < 2 ^ cfg.W :=
    hBdOf b10 (qGateInv_trans hi2 (qGateInv_trans hi3 (qGateInv_trans hi4
      (qGateInv_trans hi5 (qGateInv_trans hi6 (qGateInv_trans hi7
      (qGateInv_trans hi8 (qGateInv_trans hi9 hi10)))))))) hi11
      (yVec.length * (6 * hLenW.length + 4))
      (by
        rw [hLy, hLHL]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB12_bd : b11.gates.length + 8 ≤ maxGates ∧ b11.nextWire + 8 < 2 ^ cfg.W :=
    hBdOf b11 h011 (qGateInv_refl _) 8 (by
      nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hE5F : ∀ {s s' env i v}, rT0 ≠ i → rT1 ≠ i → rT2 ≠ i → rT4 ≠ i → rT5 ≠ i → rT6 ≠ i →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E5 s.mem env → E5 s'.mem (Function.update env i v) :=
    fun h0 h1 h2 h4 h5 h6 hfr hex =>
      ⟨⟨⟨⟨⟨fA h0 hfr hex.1.1.1.1.1, Function.update_of_ne h1 _ _ ▸ hex.1.1.1.1.2⟩,
        Function.update_of_ne h2 _ _ ▸ hex.1.1.1.2⟩,
        Function.update_of_ne h4 _ _ ▸ hex.1.1.2⟩,
        Function.update_of_ne h5 _ _ ▸ hex.1.2⟩,
        Function.update_of_ne h6 _ _ ▸ hex.2⟩
  let ΔA := Δ1 + 26 + 4 * stepLt
  have hS6s : MiniStateOk lib
      (qbSet rA0 (.bin .mul (.const 48) (.bin .add (.const 8) (.var rLQ))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26 + 4 * stepLt) b5 E5)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 26) b5 E5a) 13 := by
    rw [show ΔA + 26 =
        (Δ1 + 26 + 4 * stepLt) + 26 by
      dsimp only [ΔA]]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hW := hb1.hwBnd; have hQ := hb1.hlQ; have hQ2 := hbwB.1
        have hk1 := qb_k2_le_cube k
        rw [hQ]
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), (by linarith only [hW, hk1]),
          ⟨Or.inl rfl, (by linarith only [hW, hk1]), trivial,
            (by linarith only [hW, hQ2, hk1])⟩, (by linarith only [hW, hQ2, hk1])⟩)
      (fun s s' env hfr _ hb1 hex => ⟨hE5F (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (hfrB hfr) hex, by
          rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hb1.hlQ]⟩)
  have hS6 : MiniStateOk lib (qbCallB offs.offQBMulConstBE rT7 [.var rVProgW, .var rBw, .var rA0])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 26) b5 E5a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 26 + stepMul) b6 E6) ((7 * (k + 2)) ^ 2 * 1750 + (7 * (k + 2)) * 3800 +
          2180) := by
    rw [show ΔA + 26 + stepMul =
        (ΔA + 26) + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 365 by
      dsimp only [stepMul]; ring]
    rw [show (7 * (k + 2)) ^ 2 =
        (7 * (k + 2)) * (7 * (k + 2)) from sq _]
    exact qbStep_mulConst (maxLen := 7 * (k + 2)) (by decide) hSpec.hMulC (by decide) (by decide)
      (by
        try dsimp only [ΔA]
        rw [show ∀ x, x + (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 380 = x +
          stepMul + 15 from fun x => by dsimp only [stepMul]; ring]
        linarith only [hBnd]) hB6_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have h48W : 48 * (8 + lQ) < 2 ^ cfg.W := by
          have hW := hb1.hwBnd; have hQ := hbwB.1; have hk1 := qb_k2_le_cube k
          linarith only [hW, hQ, hk1]
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hLVP], hex.2, by rw [hLVP]; exact hbwLe,
          h48W, (by
            have h_ := hb1.hVPArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
              hb1.hVPLo⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1,
          (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩)
  have hS7s : MiniStateOk lib (qbSet rA0 (.bin .mul (.const 3) (.var rLQ)))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 26 + stepMul) b6 E6)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 26 + stepMul + 22) b6 E6a) 11 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hW := hb1.hwBnd; have hQ := hb1.hlQ; have hQ2 := hbwB.1
        have hk1 := qb_k2_le_cube k
        rw [hQ]
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), (by linarith only [hW, hk1]), trivial,
          (by linarith only [hW, hQ2, hk1])⟩)
      (fun s s' env hfr _ hb1 hex => ⟨⟨hE5F (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (hfrB hfr) hex.1,
        fA (by decide) (hfrB hfr) hex.2⟩, by
          rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hb1.hlQ]⟩)
  have hS7 : MiniStateOk lib (qbCallB offs.offQBAddConstBE rHdrW [.var rT7, .var rBw, .var rA0])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 26 + stepMul + 22) b6 E6a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 48 + stepMul + stepAddC) b7 E7) ((7 * (k + 2)) * 1750 + 2030) := by
    rw [show ΔA + 48 + stepMul + stepAddC =
        (ΔA + 26 + stepMul + 22) + (7 * (k + 2)) * 3200 + 860 by
      dsimp only [stepAddC]; ring]
    exact qbStep_addConst (by decide) hSpec.hAddC (by decide) (by decide) (by
        try dsimp only [ΔA]
        rw [show ∀ x, x + (7 * (k + 2)) * 3200 + 870 = x + stepAddC + 10 from fun x =>
          by dsimp only [stepAddC]; ring]
        linarith only [hBnd]) hB7_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have h3W : 3 * lQ < 2 ^ cfg.W := by
          have hW := hb1.hwBnd; have hQ := hbwB.1; have hk1 := qb_k2_le_cube k
          linarith only [hW, hQ, hk1]
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hLv48], hex.2, by rw [hLv48]; exact hbwLe,
          h3W, hex.1.2.2, hex.1.2.1⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1.1,
          ⟨(by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩,
          fA (by decide) hfr hex.1.2⟩)
  have hS8 : MiniStateOk lib
      (qbCallB offs.offQBAddVecCInBE rT7 [.var rHdrW, .var rDLenW, .var rBw, .const 0])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 48 + stepMul + stepAddC) b7 E7)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 48 + stepMul + stepAddC + stepAdd) b8 E8) ((7 * (k + 2)) * 1650 + 1780) := by
    rw [show ΔA + 48 + stepMul + stepAddC + stepAdd =
        (ΔA + 48 + stepMul + stepAddC) + (7 * (k + 2)) * 3050 + 390 by
      dsimp only [stepAdd]; ring]
    exact qbStep_addVecCIn (by decide) hSpec.hAdd (by decide) (by decide) (by
        try dsimp only [ΔA]
        rw [show ∀ x, x + (7 * (k + 2)) * 3050 + 400 = x + stepAdd + 10 from fun x =>
          by dsimp only [stepAdd]; ring]
        linarith only [hBnd]) hB8_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have h0W : (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env := by
          dsimp only [MiniExpr.safe]; exact Nat.two_pow_pos cfg.W
        exact ⟨trivial, trivial, trivial, h0W, by rw [hbwE, hLhdr], by rw [hLhdr, hLDL],
          rfl, by rw [hLhdr]; exact hbwLe, Nat.two_pow_pos cfg.W, hex.2.1.2,
          (by
            have h_ := hb1.hDLArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])), hex.2.1.1,
              hb1.hDLLo⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1,
          fA (by decide) hfr hex.2.1, (by rw [Function.update_self]; exact hg),
          (by rw [Function.update_self]; exact har)⟩)
  have hS9 : MiniStateOk lib (qbCallB offs.offQBLtVecBE rT8 [.var rT7, .var rVecKP1, .var rBw])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 48 + stepMul + stepAddC + stepAdd) b8 E8)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 48 + stepMul + stepAddC + stepAdd + stepLt) b9 E9)
      ((7 * (k + 2)) * 1400 + 1520) := by
    rw [show ΔA + 48 + stepMul + stepAddC + stepAdd + stepLt =
        (ΔA + 48 + stepMul + stepAddC + stepAdd) + (7 * (k + 2)) * 2600 + 370 by
      dsimp only [stepLt]; ring]
    exact qbStep_ltVecBE (by decide) hSpec.hLt (by decide) (by decide) (by
        try dsimp only [ΔA]
        rw [show ∀ x, x + (7 * (k + 2)) * 2600 + 380 = x + stepLt + 10 from fun x =>
          by dsimp only [stepLt]; ring]
        linarith only [hBnd]) hB9_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hLtot], by rw [hLtot, hLKP1],
          by rw [hLtot]; exact hbwLe, hex.2.2.2,
          (by have h_ := hb1.hVK1Arr; rw [hbwE] at h_; exact h_),
          hex.2.2.1, hb1.hVK1Lo⟩)
      (fun s s' env hfr _ hex =>
        ⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1,
          fA (by decide) hfr hex.2.1, fA (by decide) hfr hex.2.2, Function.update_self _ _ _⟩)
  have hS10 : MiniStateOk lib (qbCallB offs.offQBMaskFold rT7 [.var rT7, .var rBw, .var rInit,
    .var rK])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 48 + stepMul + stepAddC + stepAdd + stepLt) b9 E9)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 48 + stepMul + stepAddC + stepAdd + stepLt + stepMask) b10 E10)
      ((k + 2) * (7 * (k + 2)) * 1460 + (k + 2) * 2650 + (7 * (k + 2)) * 1460 + 2790) := by
    have h10Eq : ((List.range jobSlice.length).foldl (qMaskFoldStep totW jobSlice) (b9, 1)) =
        (b10, padOk) := by rw [hLjob]
    have hs : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      qbStep_maskFold (iOut := rT7) (by decide) (vecE := .var rT7) (bwE := .var rBw)
      (wsE := .var rInit) (kE := .var rK) (vecW := totW) (ws := jobSlice)
      hSpec.hMask (by decide) (by decide) (by
          try dsimp only [ΔA]
          rw [show ∀ x, x + (k + 2) * (7 * (k + 2)) * 2700 + (k + 2) * 2400 + 1000 = x + stepMask +
            10 from fun x => by dsimp only [stepMask]; ring]
          linarith only [hBnd]) hB10_bd (OuterMut := OuterMut)
      (fp := fp) (k := k) (bPtr := bPtr) (gatesPtr := gatesPtr) (maxGates := maxGates)
      (s0 := s0) (vs := vs) (cs := cs) (Δ := ΔA + 48 + stepMul + stepAddC + stepAdd + stepLt)
      (qb := b9) (maxBw := 7 * (k + 2)) (maxK := k + 2)
      (E1 := E9) (E2 := fun mem env => E5 mem env ∧ hasA rHdrW hdrW mem env ∧
        env rT8 = totLeK ∧ env rT7 = ((List.range jobSlice.length).foldl
          (qMaskFoldStep totW jobSlice) (b9, 1)).2)
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 0) (len := k)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        simp only [Nat.add_zero] at hsub
        rw [hlHE] at hsub
        exact ⟨trivial, trivial, trivial, trivial, by rw [hbwE, hLtot], by rw [hb1.hk, hLjob],
          by rw [hLtot]; exact hbwLe, 
          (by rw [hLjob]; exact Nat.le_add_right k 2), hex.2.2.1.2, hsub,
          hex.2.2.1.1, hb1.hInitLo⟩)
      (fun s s' env hfr _ hex =>
        ⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1,
          fA (by decide) hfr hex.2.1, (by rw [Function.update_of_ne (by decide)]; exact hex.2.2.2),
          by rw [Function.update_self, hLjob]⟩)
    rw [h10Eq] at hs
    rw [show ΔA + 48 + stepMul + stepAddC + stepAdd + stepLt + stepMask =
        (ΔA + 48 + stepMul + stepAddC + stepAdd + stepLt) +
        (k + 2) * (7 * (k + 2)) * 2700 + (k + 2) * 2400 + 990 by
      dsimp only [stepMask]; ring]
    exact fun {_} h => hs h
  have hS11s : MiniStateOk lib (qbSet rA0 (.bin .add (.var rInit) (.var rK)))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 48 + stepMul + stepAddC + stepAdd + stepLt + stepMask) b10 E10)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 76 + stepMul + stepAddC + stepAdd + stepLt + stepMask) b10 E10a) 14 := by
    rw [show ΔA + 76 + stepMul + stepAddC + stepAdd + stepLt + stepMask =
        (ΔA + 48 + stepMul + stepAddC + stepAdd + stepLt + stepMask) + 28 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        exact ⟨Or.inl rfl, trivial, trivial, by
          rw [hb1.hk]; linarith only [hi2]⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (hfrB hfr) hex.1, fA (by decide) (hfrB hfr) hex.2.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.2.2)⟩,
         by rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]
            rw [Function.update_of_ne (by decide), hb1.hk]⟩)
  have hS11 : MiniStateOk lib (qbCallB offs.offQBMaskFold rT9 [.var rHLenW, .var rBw, .var rA0,
    .var rK])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 76 + stepMul + stepAddC + stepAdd + stepLt + stepMask) b10 E10a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 76 + stepMul + stepAddC + stepAdd + stepLt + 2 * stepMask) b11 E11)
      ((k + 2) * (7 * (k + 2)) * 1460 + (k + 2) * 2650 + (7 * (k + 2)) * 1460 + 2790) := by
    have h11Eq : ((List.range yVec.length).foldl (qMaskFoldStep hLenW yVec) (b10, 1)) =
        (b11, yMaskOk) := by rw [hLy]
    have hs : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      qbStep_maskFold (iOut := rT9) (by decide) (vecE := .var rHLenW) (bwE := .var rBw)
      (wsE := .var rA0) (kE := .var rK) (vecW := hLenW) (ws := yVec)
      hSpec.hMask (by decide) (by decide) (by
          try dsimp only [ΔA]
          rw [show ∀ x, x + (k + 2) * (7 * (k + 2)) * 2700 + (k + 2) * 2400 + 1000 = x + stepMask +
            10 from fun x => by dsimp only [stepMask]; ring]
          linarith only [hBnd]) hB11_bd (OuterMut := OuterMut)
      (fp := fp) (k := k) (bPtr := bPtr) (gatesPtr := gatesPtr) (maxGates := maxGates)
      (s0 := s0) (vs := vs) (cs := cs)
      (Δ := ΔA + 76 + stepMul + stepAddC + stepAdd + stepLt + stepMask)
      (qb := b10) (maxBw := 7 * (k + 2)) (maxK := k + 2)
      (E1 := E10a) (E2 := fun mem env => E10 mem env ∧
        env rT9 = ((List.range yVec.length).foldl
          (qMaskFoldStep hLenW yVec) (b10, 1)).2)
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
        exact ⟨trivial, trivial, trivial, trivial, by rw [hbwE, hLHL], by rw [hb1.hk, hLy],
          by rw [hLHL]; exact hbwLe, 
          (by rw [hLy]; exact Nat.le_add_right k 2),
          (by
            have h_ := hb1.hHLArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])), hsub,
              hb1.hHLLo, hlo⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1.1,
          fA (by decide) hfr hex.1.2.1, (by
            rw [Function.update_of_ne (by decide)]; exact hex.1.2.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.2.2)⟩,
         by rw [Function.update_self, hLy]⟩)
    rw [h11Eq] at hs
    rw [show ΔA + 76 + stepMul + stepAddC + stepAdd + stepLt + 2 * stepMask =
        (ΔA + 76 + stepMul + stepAddC + stepAdd + stepLt + stepMask) +
        (k + 2) * (7 * (k + 2)) * 2700 + (k + 2) * 2400 + 990 by
      dsimp only [stepMask]; ring]
    exact fun {_} h => hs h
  have hS12 : MiniStateOk lib (qbAndFold offs.offQBGate rHdrOk
        [rT1, rT2, rT4, rT5, rT6, rT8, rT7, rT9]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 76 + stepMul + stepAddC + stepAdd + stepLt + 2 * stepMask) b11 E11)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 155500 * (k + 2) + 14000) (QBP2AB_qb k)
        (QBP2AB_ex cfg k gatesPtr))
      (6 + 8 * 220) :=
    qb_mono_del (Δ1 := ΔA + 76 + stepMul + stepAddC + stepAdd + stepLt + 2 * stepMask +
        12 + 8 * 410)
      (E1 := fun mem env => E11 mem env ∧ env rHdrOk = (qFoldListPure b11
        [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk] 8 1).2)
      (by dsimp only [ΔA, Δ1, stepLt, stepMul, stepAddC, stepAdd, stepMask]
          nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
      (fun _ _ hex => ⟨hex.1.1.1.1.1.1.1.1.1, hex.1.1.1.1.1.1.1.1.2,
        hex.1.1.2.1.1, hex.1.1.2.1.2, hex.2⟩)
      (qbStep_andFoldEnv (by decide) [rT1, rT2, rT4, rT5, rT6, rT8, rT7, rT9] (by decide)
        hSpec.hGate (by
            try dsimp only [ΔA]
            try dsimp only [List.length_cons, List.length_nil]
            linarith only [hBnd]) hB12_bd rfl
        (fun mem env _ hex => by
          let e10 := hex.1; let e5 := e10.1; let e4 := e5.1; let e3 := e4.1
          let e2 := e3.1; let e1 := e2.1
          dsimp only [List.map]
          rw [e1.2, e2.2, e3.2, e4.2, e5.2, e10.2.2.1, e10.2.2.2, hex.2])
        (fun s s' env _ hfr _ hex =>
          ⟨⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              hfr hex.1.1,
            fA (by decide) hfr hex.1.2.1,
            (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.2.1),
            (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.2.2)⟩,
           (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩))
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h)
    (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
    (fun {code_} hxt_ => miniStateOk_seq hS6s (miniStateOk_seq hS6 (miniStateOk_seq hS7s
      (miniStateOk_seq hS7 (miniStateOk_seq hS8 (miniStateOk_seq hS9 (miniStateOk_seq hS10
      (miniStateOk_seq hS11s (miniStateOk_seq hS11
      (miniStateOk_seq hS12 hNext))))))))) hxt_)) hext hc hrel hlen hpc hStart hcont

theorem qbP2A_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 155500 * (k + 2) + 14000)
        (QBP2AB_qb k)
        (QBP2AB_ex cfg k gatesPtr))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbSet rT1 (.bin .eq (.bin .lt (.var rK) (.const 2)) (.const 0)),
        qbCallB offs.offQBLtVecBE rT2 [.var rVec0, .var rVProgW, .var rBw],
        qbCallB offs.offQBLtVecBE rT4 [.var rVProgW, .var rVecKP1, .var rBw],
        qbCallB offs.offQBLtVecBE rT5 [.var rDLenW, .var rVecKP1, .var rBw],
        qbCallB offs.offQBLtVecBE rT6 [.var rHLenW, .var rVecKP1, .var rBw],
        qbSet rA0 (.bin .mul (.const 48) (.bin .add (.const 8) (.var rLQ))),
        qbCallB offs.offQBMulConstBE rT7 [.var rVProgW, .var rBw, .var rA0],
        qbSet rA0 (.bin .mul (.const 3) (.var rLQ)),
        qbCallB offs.offQBAddConstBE rHdrW [.var rT7, .var rBw, .var rA0],
        qbCallB offs.offQBAddVecCInBE rT7 [.var rHdrW, .var rDLenW, .var rBw, .const 0],
        qbCallB offs.offQBLtVecBE rT8 [.var rT7, .var rVecKP1, .var rBw],
        qbCallB offs.offQBMaskFold rT7 [.var rT7, .var rBw, .var rInit, .var rK],
        qbSet rA0 (.bin .add (.var rInit) (.var rK)),
        qbCallB offs.offQBMaskFold rT9 [.var rHLenW, .var rBw, .var rA0, .var rK],
        qbAndFold offs.offQBGate rHdrOk [rT1, rT2, rT4, rT5, rT6, rT8, rT7, rT9],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 5500 * (k + 2) + 4600)
        ⟨2 + (2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1))), []⟩
        (fun mem env =>
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
          ArrOk cfg mem (env rT0)
            (qbCopyPadList
              ((((List.range (env rLHalf)).map (2 + ·)).drop (2 * k + 1)).take (env rLQ))
              (env rBw) (env rLQ))))
      Post (110000 * (k + 2) ^ 2 + 126000 * (k + 2) + 22000 + tNext) := by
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
  let yVec := (initW.drop k).take k
  let vProgW := pad ((initW.drop 0).take lQ)
  let dLenW := pad ((initW.drop lQ).take lQ)
  let hLenW := pad ((initW.drop (2 * lQ)).take lQ)
  let uStW := pad ((initW.drop (2 * k + 1)).take lQ)
  let vec0 := qBuildConstVecBE bw 0
  let vecKP1 := qBuildConstVecBE bw (k + 1)
  let b0 : QCircuitBuilder := ⟨2 + lHalf, []⟩
  let _p_b2 := qBuildLtVecBE b0 vec0 vProgW
  let b2 := _p_b2.1; let vPos := _p_b2.2
  let _p_b3 := qBuildLtVecBE b2 vProgW vecKP1
  let b3 := _p_b3.1; let vLeK := _p_b3.2
  let _p_b4 := qBuildLtVecBE b3 dLenW vecKP1
  let b4 := _p_b4.1; let dLeK := _p_b4.2
  let _p_b5 := qBuildLtVecBE b4 hLenW vecKP1
  let b5 := _p_b5.1; let hLeK := _p_b5.2
  let _p_b6 := qBuildMulConstBE b5 vProgW (48 * (8 + lQ))
  let b6 := _p_b6.1; let v48 := _p_b6.2
  let _p_b7 := qBuildAddConstBE b6 v48 (3 * lQ)
  let b7 := _p_b7.1; let hdrW := _p_b7.2
  let _p_b8 := qAddVecCInBE b7 hdrW dLenW 0
  let b8 := _p_b8.1; let totW := _p_b8.2
  let _p_b9 := qBuildLtVecBE b8 totW vecKP1
  let b9 := _p_b9.1; let totLeK := _p_b9.2
  let _p_b10 := (List.range k).foldl (qMaskFoldStep totW jobSlice) (b9, 1)
  let b10 := _p_b10.1; let padOk := _p_b10.2
  let _p_b11 := (List.range k).foldl (qMaskFoldStep hLenW yVec) (b10, 1)
  let b11 := _p_b11.1; let yMaskOk := _p_b11.2
  let kGe2 := if k < 2 then 0 else 1
  have hbwB := buildQStep_bw_bounds k
  have hlQbw : lQ ≤ bw := hbwB.2.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hL0 : vec0.length = bw := by simp [vec0, qBuildConstVecBE]
  have hLKP1 : vecKP1.length = bw := by simp [vecKP1, qBuildConstVecBE]
  have hLVP : vProgW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLDL : dLenW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLHL : hLenW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLv48 : v48.length = bw :=
    (qBuildMulConstBE_gates_len b5 vProgW (48 * (8 + lQ))).2.trans hLVP
  have hLhdr : hdrW.length = bw :=
    (qBuildAddConstBE_gates_len b6 v48 (3 * lQ)).2.trans hLv48
  have hLtot : totW.length = bw := by
    exact (qAddVecCInBE_zero_len b7 hdrW dLenW).trans (by rw [hLhdr, hLDL, min_self])
  have hLjob : jobSlice.length = k := by
    simp [jobSlice, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLy : yVec.length = k := by
    simp [yVec, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hp4_eq : qbP2Pure k = (
      let (b12, hdrOk) := qFoldListPure b11
        [kGe2, vPos, vLeK, dLeK, hLeK, totLeK, padOk, yMaskOk] 8 1
      let cfgSink := [1] ++ List.replicate (cfgBits - 1) 0
      let (b13, vIsSink) := qBuildEqVec b12
        ((initW.drop (2 * k + cfgBits)).take cfgBits) cfgSink
      let uSt := (initW.drop (2 * k + 1)).take lQ
      let (b14, uStEqV) := qBuildEqVec b13 uSt ((initW.drop 0).take lQ)
      let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
      let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
      let (b14a, nuClk0) := qBuildGateMask b14 (uClk.getD 0 0) (uClk.getD 0 0) 3
      let (b14b, uClkLowZero) := qBuildEqConstBE b14a (uClk.drop 1) 0
      let (b14c, uClkLePow) := qBuildGateMask b14b nuClk0 uClkLowZero 14
      let (b14d, uAccOk) := qBuildGateMask b14c uStEqV uClkLePow 8
      let uHalt := initW.getD (2 * k) 0
      let vHalt := initW.getD (2 * k + cfgBits) 0
      let (b15, isAcceptLike) := qBuildGateMask b14d uHalt uAccOk 14
      let (b16, acceptStepOk) := qBuildGateMask b15 isAcceptLike vIsSink 8
      let (b17, uStLtV) := qBuildLtVecBE b16 uStW vProgW
      let (b18, nuHalt) := qBuildGateMask b17 uHalt uHalt 3
      let (b19, nvHalt) := qBuildGateMask b18 vHalt vHalt 3
      let (b20, canStep) := qFoldListPure b19 [nuHalt, nvHalt, uStLtV] 8 1
      (b20, hdrOk, acceptStepOk, canStep, nuClk0, hdrW, uStW)) := by
    dsimp only [qbP2Pure]
  have hInv0 : ∀ b, qGateInv b0 b → qGateInv b (qbP2Pure k).1 → ∀ step,
      step ≤ 4096 * (k + 2) ^ 3 →
        b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W :=
    fun b h0b hbp step hst => by
      have hpb := qbPhases_bounds k
      exact qb_stepBd rfl hwBnd h0b (qGateInv_trans hbp (qGateInv_trans hpb.2.1 hpb.2.2.1)) hst
  --Wait: use hpb.2.1 and hpb.2.2.1 directly!
  have hBdOf : ∀ b, qGateInv b0 b → qGateInv b b11 → ∀ step, step ≤ 4096 * (k + 2) ^ 3 →
      b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W := by
    intro b h0b hb11 step hst
    have hpb := qbPhases_bounds k
    have hb11_p2 : qGateInv b11 (qbP2Pure k).1 := by
      rw [hp4_eq]
      exact qGateInv_trans (qFoldListPure_gateInv _ _ _ _)
        (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
        (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildEqConstBE_gateInv _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
        (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
          (qFoldListPure_gateInv _ _ _ _))))))))))))
    exact qb_stepBd rfl hwBnd h0b
      (qGateInv_trans hb11 (qGateInv_trans hb11_p2 (qGateInv_trans hpb.2.1 hpb.2.2.1))) hst
  have hi2 : qGateInv b0 b2 := qBuildLtVecBE_gateInv _ _ _
  have hi3 : qGateInv b2 b3 := qBuildLtVecBE_gateInv _ _ _
  have hi4 : qGateInv b3 b4 := qBuildLtVecBE_gateInv _ _ _
  have hi5 : qGateInv b4 b5 := qBuildLtVecBE_gateInv _ _ _
  have hi6 : qGateInv b5 b6 := qBuildMulConstBE_gateInv _ _ _
  have hi7 : qGateInv b6 b7 := qBuildAddConstBE_gateInv _ _ _
  have hi8 : qGateInv b7 b8 := qAddVecCInBE_gateInv _ _ _ _
  have hi9 : qGateInv b8 b9 := qBuildLtVecBE_gateInv _ _ _
  have hi10 : qGateInv b9 b10 := qMaskFold_gateInv _ _ _ _ _
  have hi11 : qGateInv b10 b11 := qMaskFold_gateInv _ _ _ _ _
  have h011 := qGateInv_trans hi2 (qGateInv_trans hi3 (qGateInv_trans hi4 (qGateInv_trans hi5
    (qGateInv_trans hi6 (qGateInv_trans hi7 (qGateInv_trans hi8 (qGateInv_trans hi9
    (qGateInv_trans hi10 hi11))))))))
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let E0 := fun mem env => hasA rT0 uStW mem env
  let E1 := fun mem env => E0 mem env ∧ env rT1 = kGe2
  let E2 := fun mem env => E1 mem env ∧ env rT2 = vPos
  let E3 := fun mem env => E2 mem env ∧ env rT4 = vLeK
  let E4 := fun mem env => E3 mem env ∧ env rT5 = dLeK
  let E5 := fun mem env => E4 mem env ∧ env rT6 = hLeK
  let E5a := fun mem env => E5 mem env ∧ env rA0 = 48 * (8 + lQ)
  let E6 := fun mem env => E5 mem env ∧ hasA rT7 v48 mem env
  let E6a := fun mem env => E6 mem env ∧ env rA0 = 3 * lQ
  let E7 := fun mem env => E5 mem env ∧ hasA rHdrW hdrW mem env ∧ hasA rT7 v48 mem env
  let E8 := fun mem env => E5 mem env ∧ hasA rHdrW hdrW mem env ∧ hasA rT7 totW mem env
  let E9 := fun mem env => E5 mem env ∧ hasA rHdrW hdrW mem env ∧
    hasA rT7 totW mem env ∧ env rT8 = totLeK
  let E10 := fun mem env => E5 mem env ∧ hasA rHdrW hdrW mem env ∧
    env rT8 = totLeK ∧ env rT7 = padOk
  let E10a := fun mem env => E10 mem env ∧ env rA0 = env rInit + k
  let E11 := fun mem env => E10 mem env ∧ env rT9 = yMaskOk
  let Δ1 := 24576 * (k + 2) ^ 3 + 5500 * (k + 2) + 4600
  let stepLt := (7 * (k + 2)) * 2600 + 370
  let stepMul := (7 * (k + 2)) * (7 * (k + 2)) * 3200 + (7 * (k + 2)) * 900 + 365
  let stepAddC := (7 * (k + 2)) * 3200 + 860
  let stepAdd := (7 * (k + 2)) * 3050 + 390
  let stepMask := (k + 2) * (7 * (k + 2)) * 2700 + (k + 2) * 2400 + 990
  have hBnd : s0.mem.length + Δ1 + 26 + 4 * stepLt + 26 + stepMul + 22 + stepAddC +
      stepAdd + stepLt + stepMask + 28 + stepMask + 20 + 8 * 420 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    dsimp only [Δ1, stepLt, stepMul, stepAddC, stepAdd, stepMask]
    nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem, hbwLe]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have hS1 : MiniStateOk lib (qbSet rT1 (.bin .eq (.bin .lt (.var rK) (.const 2)) (.const 0)))
      cfg dataBits witBits (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs Δ1 b0 E0)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26) b0 E1) 13 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have _hW := hb1.hwBnd; have _hk := qb_k2_le_cube k
        exact ⟨by decide, ⟨by decide, trivial,
          (by linarith only [_hW, _hk]), trivial⟩, Nat.two_pow_pos cfg.W, trivial⟩)
      (fun s s' env hfr _ hb1 hex => ⟨fA (by decide) (hfrB hfr) hex, by
        simp only [Function.update_self, MiniExpr.eval, miniBinEval, hb1.hk]
        by_cases h : k < 2 <;> simp [h, kGe2]⟩)
  have hB2_bd : b0.gates.length + 6 * vec0.length ≤ maxGates ∧
      b0.nextWire + 6 * vec0.length < 2 ^ cfg.W :=
    hBdOf b0 (qGateInv_refl _) h011 (6 * vec0.length)
      (by
        rw [hL0]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB3_bd : b2.gates.length + 6 * vProgW.length ≤ maxGates ∧
      b2.nextWire + 6 * vProgW.length < 2 ^ cfg.W :=
    hBdOf b2 hi2 (qGateInv_trans hi3 (qGateInv_trans hi4 (qGateInv_trans hi5
      (qGateInv_trans hi6 (qGateInv_trans hi7 (qGateInv_trans hi8 (qGateInv_trans hi9
      (qGateInv_trans hi10 hi11)))))))) (6 * vProgW.length)
      (by
        rw [hLVP]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB4_bd : b3.gates.length + 6 * dLenW.length ≤ maxGates ∧
      b3.nextWire + 6 * dLenW.length < 2 ^ cfg.W :=
    hBdOf b3 (qGateInv_trans hi2 hi3) (qGateInv_trans hi4 (qGateInv_trans hi5
      (qGateInv_trans hi6 (qGateInv_trans hi7 (qGateInv_trans hi8 (qGateInv_trans hi9
      (qGateInv_trans hi10 hi11))))))) (6 * dLenW.length)
      (by
        rw [hLDL]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hB5_bd : b4.gates.length + 6 * hLenW.length ≤ maxGates ∧
      b4.nextWire + 6 * hLenW.length < 2 ^ cfg.W :=
    hBdOf b4 (qGateInv_trans hi2 (qGateInv_trans hi3 hi4))
      (qGateInv_trans hi5 (qGateInv_trans hi6 (qGateInv_trans hi7 (qGateInv_trans hi8
      (qGateInv_trans hi9 (qGateInv_trans hi10 hi11))))))
      (6 * hLenW.length) (by
        rw [hLHL]
        nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k, hbwLe])
  have hS2 : MiniStateOk lib (qbCallB offs.offQBLtVecBE rT2 [.var rVec0, .var rVProgW, .var rBw])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26) b0 E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26 + stepLt) b2 E2) ((7 * (k + 2)) * 1400 + 1520) := by
    rw [show Δ1 + 26 + stepLt =
        (Δ1 + 26) + (7 * (k + 2)) * 2600 + 370 by
      dsimp only [stepLt]; ring]
    exact qbStep_ltVecBE (by decide) hSpec.hLt (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 2600 + 380 = x + stepLt + 10 from fun x =>
          by dsimp only [stepLt]; ring]
        linarith only [hBnd]) hB2_bd
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hL0], by rw [hL0, hLVP],
          by rw [hL0]; exact hbwLe,
          (by have h_ := hb1.hV0Arr; rw [hbwE] at h_; exact h_),
          (by
            have h_ := hb1.hVPArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          hb1.hV0Lo, hb1.hVPLo⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨fA (by decide) hfr hex.1, (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
          Function.update_self _ _ _⟩)
  have hS3 : MiniStateOk lib (qbCallB offs.offQBLtVecBE rT4 [.var rVProgW, .var rVecKP1, .var rBw])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26 + stepLt) b2 E2)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26 + 2 * stepLt) b3 E3) ((7 * (k + 2)) * 1400 + 1520) := by
    rw [show Δ1 + 26 + 2 * stepLt =
        (Δ1 + 26 + stepLt) + (7 * (k + 2)) * 2600 + 370 by
      dsimp only [stepLt]; ring]
    exact qbStep_ltVecBE (by decide) hSpec.hLt (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 2600 + 380 = x + stepLt + 10 from fun x =>
          by dsimp only [stepLt]; ring]
        linarith only [hBnd]) hB3_bd
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hLVP], by rw [hLVP, hLKP1],
          by rw [hLVP]; exact hbwLe, (by
            have h_ := hb1.hVPArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          (by have h_ := hb1.hVK1Arr; rw [hbwE] at h_; exact h_), hb1.hVPLo, hb1.hVK1Lo⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨⟨fA (by decide) hfr hex.1.1, (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩, Function.update_self _ _ _⟩)
  have hS4 : MiniStateOk lib (qbCallB offs.offQBLtVecBE rT5 [.var rDLenW, .var rVecKP1, .var rBw])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26 + 2 * stepLt) b3 E3)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26 + 3 * stepLt) b4 E4) ((7 * (k + 2)) * 1400 + 1520) := by
    rw [show Δ1 + 26 + 3 * stepLt =
        (Δ1 + 26 + 2 * stepLt) + (7 * (k + 2)) * 2600 + 370 by
      dsimp only [stepLt]; ring]
    exact qbStep_ltVecBE (by decide) hSpec.hLt (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 2600 + 380 = x + stepLt + 10 from fun x =>
          by dsimp only [stepLt]; ring]
        linarith only [hBnd]) hB4_bd
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hLDL], by rw [hLDL, hLKP1],
          by rw [hLDL]; exact hbwLe, (by
            have h_ := hb1.hDLArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          (by have h_ := hb1.hVK1Arr; rw [hbwE] at h_; exact h_), hb1.hDLLo, hb1.hVK1Lo⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨⟨⟨fA (by decide) hfr hex.1.1.1, (by
          rw [Function.update_of_ne (by decide)]; exact hex.1.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩, Function.update_self _ _ _⟩)
  have hS5 : MiniStateOk lib (qbCallB offs.offQBLtVecBE rT6 [.var rHLenW, .var rVecKP1, .var rBw])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26 + 3 * stepLt) b4 E4)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ1 + 26 + 4 * stepLt) b5 E5) ((7 * (k + 2)) * 1400 + 1520) := by
    rw [show Δ1 + 26 + 4 * stepLt =
        (Δ1 + 26 + 3 * stepLt) + (7 * (k + 2)) * 2600 + 370 by
      dsimp only [stepLt]; ring]
    exact qbStep_ltVecBE (by decide) hSpec.hLt (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 2600 + 380 = x + stepLt + 10 from fun x =>
          by dsimp only [stepLt]; ring]
        linarith only [hBnd]) hB5_bd
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hLHL], by rw [hLHL, hLKP1],
          by rw [hLHL]; exact hbwLe, (by
            have h_ := hb1.hHLArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          (by have h_ := hb1.hVK1Arr; rw [hbwE] at h_; exact h_), hb1.hHLLo, hb1.hVK1Lo⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨⟨⟨⟨fA (by decide) hfr hex.1.1.1.1, (by
          rw [Function.update_of_ne (by decide)]; exact hex.1.1.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩, Function.update_self _ _ _⟩)
  refine (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    ?_ (fun _ h => h)
    (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
    (fun {code_} hxt_ => miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hS3
      (miniStateOk_seq hS4 (miniStateOk_seq hS5
        (qbP2A_tail offs hSpec hMem kNext Post tNext hNext))))) hxt_))
    hext hc hrel hlen hpc hStart hcont
  · intro s ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi, hex⟩
    have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
    have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
    refine ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2',
      hgi, hex.1, ?_⟩
    dsimp only [qbCopyPadList] at hex
    rw [hbwE, hb1.hlQ, hlHE] at hex
    have hlenU : ((initW.drop (2 * k + 1)).take lQ).length = lQ := by
      simp [initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
    have hsubP : List.replicate (bw - lQ) 0 ++ ((initW.drop (2 * k + 1)).take lQ) = uStW := by
      dsimp only [uStW, pad]; rw [hlenU]
    rw [← hsubP]; exact hex.2


end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
