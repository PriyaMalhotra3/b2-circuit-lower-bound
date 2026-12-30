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

public import Superlinear.ComputationBridge.T5ScheduleSubP2a

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

def qb2_st12 (k : ℕ) : QCircuitBuilder × ℕ × List ℕ :=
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
  let _p_b3 := qBuildLtVecBE _p_b2.1 vProgW (qBuildConstVecBE bw (k + 1))
  let _p_b4 := qBuildLtVecBE _p_b3.1 dLenW (qBuildConstVecBE bw (k + 1))
  let _p_b5 := qBuildLtVecBE _p_b4.1 hLenW (qBuildConstVecBE bw (k + 1))
  let _p_b6 := qBuildMulConstBE _p_b5.1 vProgW (48 * (8 + lQ))
  let _p_b7 := qBuildAddConstBE _p_b6.1 _p_b6.2 (3 * lQ)
  let _p_b8 := qAddVecCInBE _p_b7.1 _p_b7.2 dLenW 0
  let _p_b9 := qBuildLtVecBE _p_b8.1 _p_b8.2 (qBuildConstVecBE bw (k + 1))
  let _p_b10 := (List.range k).foldl
    (qMaskFoldStep _p_b8.2 ((initW.drop 0).take k)) (_p_b9.1, 1)
  let _p_b11 := (List.range k).foldl
    (qMaskFoldStep hLenW ((initW.drop k).take k)) (_p_b10.1, 1)
  let kGe2 := if k < 2 then 0 else 1
  let _p_b12 := qFoldListPure _p_b11.1
    [kGe2, _p_b2.2, _p_b3.2, _p_b4.2, _p_b5.2, _p_b9.2, _p_b10.2, _p_b11.2] 8 1
  (_p_b12.1, _p_b12.2, _p_b7.2)

def qb2_s14 (k : ℕ) (b12 : QCircuitBuilder) : QCircuitBuilder × ℕ × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  let _p_b13 := qBuildEqVec b12
    ((initW.drop (2 * k + cfgBits)).take cfgBits) ([1] ++ List.replicate (cfgBits - 1) 0)
  let _p_b14 := qBuildEqVec _p_b13.1
    ((initW.drop (2 * k + 1)).take lQ) ((initW.drop 0).take lQ)
  (_p_b14.1, _p_b13.2, _p_b14.2)

def qb2_s14b (k : ℕ) (b14 : QCircuitBuilder) : QCircuitBuilder × ℕ × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
  let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
  let _p_b14a := qBuildGateMask b14 (uClk.getD 0 0) (uClk.getD 0 0) 3
  let _p_b14b := qBuildEqConstBE _p_b14a.1 (uClk.drop 1) 0
  (_p_b14b.1, _p_b14a.2, _p_b14b.2)

def qb2_s16 (k : ℕ) (b14b : QCircuitBuilder) (vIsSink uStEqV nuClk0 uClkLowZero : ℕ) :
    QCircuitBuilder × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  let _p_b14c := qBuildGateMask b14b nuClk0 uClkLowZero 14
  let _p_b14d := qBuildGateMask _p_b14c.1 uStEqV _p_b14c.2 8
  let _p_b15 := qBuildGateMask _p_b14d.1 (initW.getD (2 * k) 0) _p_b14d.2 14
  let _p_b16 := qBuildGateMask _p_b15.1 _p_b15.2 vIsSink 8
  (_p_b16.1, _p_b16.2)

def qb2_step16 (k : ℕ) (b12 : QCircuitBuilder) : QCircuitBuilder × ℕ × ℕ :=
  let s14 := qb2_s14 k b12
  let s14b := qb2_s14b k s14.1
  let s16 := qb2_s16 k s14b.1 s14.2.1 s14.2.2 s14b.2.1 s14b.2.2
  (s16.1, s14b.2.1, s16.2)

private def qb2_ab_ex (cfg : MiniCfg) (k gatesPtr : ℕ) (hdrOk : ℕ) (hdrW : List ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
  ArrOk cfg mem (env rT0) (pad ((initW.drop (2 * k + 1)).take lQ)) ∧
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rHdrW ∧
  ArrOk cfg mem (env rHdrW) hdrW ∧ env rHdrOk = hdrOk

private def qb2_base_ex (cfg : MiniCfg) (k gatesPtr : ℕ) (hdrOk : ℕ) (hdrW : List ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  (gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
    ArrOk cfg mem (env rT0) (pad ((initW.drop (2 * k + 1)).take lQ))) ∧
  (gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rHdrW ∧
    ArrOk cfg mem (env rHdrW) hdrW) ∧ env rHdrOk = hdrOk

private def QBP2B0_del (k : ℕ) : ℕ :=
  (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 155500 * (k + 2) + 14000) +
  ((7 * (k + 2)) * 1050 + 660) + 22 + ((k + 2) * 1050 + 660) + 74

private def QBP2B1_del (k : ℕ) : ℕ :=
  QBP2B0_del k + 432 + ((k + 2) * 1200 + 1120)

def qb2_bc_ex (cfg : MiniCfg) (k gatesPtr : ℕ) (hdrOk nuClk0 acceptStepOk : ℕ) (hdrW : List ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
  ArrOk cfg mem (env rT0) (pad ((initW.drop (2 * k + 1)).take lQ)) ∧
  gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rHdrW ∧
  ArrOk cfg mem (env rHdrW) hdrW ∧
  env rHdrOk = hdrOk ∧ env rT3 = nuClk0 ∧ env rAcceptStepOk = acceptStepOk

def QBP2BC_qb (k : ℕ) : QCircuitBuilder := (qb2_step16 k (qb2_st12 k).1).1

def QBP2BC_ex (cfg : MiniCfg) (k gatesPtr : ℕ) (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let s12 := qb2_st12 k
  let s16 := qb2_step16 k s12.1
  qb2_bc_ex cfg k gatesPtr s12.2.1 s16.2.1 s16.2.2 s12.2.2 mem env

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
theorem qb2_h0_12 (k : ℕ) :
    let lQ := Nat.clog 2 (k + 2)
    let lHalf := 2 * k + 3 * (1 + 4 * lQ + 3 * (k + 1))
    qGateInv ⟨2 + lHalf, []⟩ (qb2_st12 k).1 := by
  dsimp only [qb2_st12]
  exact qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
    (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
    (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
    (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
    (qGateInv_trans (qBuildMulConstBE_gateInv _ _ _)
    (qGateInv_trans (qBuildAddConstBE_gateInv _ _ _)
    (qGateInv_trans (qAddVecCInBE_gateInv _ _ _ _)
    (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
    (qGateInv_trans (qMaskFold_gateInv _ _ _ _ _)
    (qGateInv_trans (qMaskFold_gateInv _ _ _ _ _)
      (qFoldListPure_gateInv _ _ _ _))))))))))

theorem qb2_h12_14 (k : ℕ) (b12 : QCircuitBuilder) :
    qGateInv b12 (qb2_s14 k b12).1 := by
  dsimp only [qb2_s14]
  exact qGateInv_trans (qBuildEqVec_gateInv _ _ _) (qBuildEqVec_gateInv _ _ _)

theorem qb2_h14_14b (k : ℕ) (b14 : QCircuitBuilder) :
    qGateInv b14 (qb2_s14b k b14).1 := by
  dsimp only [qb2_s14b]
  exact qGateInv_trans (qBuildGateMask_gateInv _ _ _ _) (qBuildEqConstBE_gateInv _ _ _)

theorem qb2_h14b_16 (k : ℕ) (b14b : QCircuitBuilder) (a b c d : ℕ) :
    qGateInv b14b (qb2_s16 k b14b a b c d).1 := by
  dsimp only [qb2_s16]
  exact qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
      (qBuildGateMask_gateInv _ _ _ _)))

theorem qb2_h12_16 (k : ℕ) (b12 : QCircuitBuilder) :
    qGateInv b12 (qb2_step16 k b12).1 :=
  qGateInv_trans (qb2_h12_14 k b12)
    (qGateInv_trans (qb2_h14_14b k _) (qb2_h14b_16 k _ _ _ _ _))

theorem qb2_h0_16 (k : ℕ) :
    let lQ := Nat.clog 2 (k + 2)
    let lHalf := 2 * k + 3 * (1 + 4 * lQ + 3 * (k + 1))
    qGateInv ⟨2 + lHalf, []⟩ (QBP2BC_qb k) :=
  qGateInv_trans (qb2_h0_12 k) (qb2_h12_16 k _)

theorem qb2_h16_p2 (k : ℕ) :
    qGateInv (QBP2BC_qb k) (qbP2Pure k).1 := by
  dsimp only [QBP2BC_qb, qb2_step16, qb2_s16, qb2_s14b, qb2_s14, qb2_st12, qbP2Pure]
  exact qGateInv_trans (qBuildLtVecBE_gateInv _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
      (qFoldListPure_gateInv _ _ _ _)))

private theorem qb2_bdOf (k : ℕ) {cfg : MiniCfg}
    (hwBnd : 65536 * (k + 2) ^ 3 < 2 ^ cfg.W)
    (b : QCircuitBuilder) (h1 : qGateInv (qb2_st12 k).1 b) (h2 : qGateInv b (QBP2BC_qb k))
    (step : ℕ) (hst : step ≤ 4096 * (k + 2) ^ 3) :
    b.gates.length + step ≤ 8192 * (k + 2) ^ 3 ∧ b.nextWire + step < 2 ^ cfg.W :=
  let hpb := qbPhases_bounds k
  qb_stepBd rfl hwBnd (qGateInv_trans (qb2_h0_12 k) h1)
    (qGateInv_trans h2 (qGateInv_trans (qb2_h16_p2 k) (qGateInv_trans hpb.2.1 hpb.2.2.1))) hst

attribute [local irreducible] qbP2Pure qbP3Pure qbP4Pure

private theorem qbP2B_t2_core {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (b14b : QCircuitBuilder) (hdrOk : ℕ) (hdrW : List ℕ)
    (vIsSink uStEqV nuClk0 uClkLowZero : ℕ)
    (hBd : ∀ b, qGateInv b14b b →
      qGateInv b (qb2_s16 k b14b vIsSink uStEqV nuClk0 uClkLowZero).1 →
      ∀ step, step ≤ 4096 * (k + 2) ^ 3 → 65536 * (k + 2) ^ 3 < 2 ^ cfg.W →
      b.gates.length + step ≤ 8192 * (k + 2) ^ 3 ∧ b.nextWire + step < 2 ^ cfg.W)
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 166000 * (k + 2) + 19000)
        (qb2_s16 k b14b vIsSink uStEqV nuClk0 uClkLowZero).1
        (qb2_bc_ex cfg k gatesPtr hdrOk nuClk0
          (qb2_s16 k b14b vIsSink uStEqV nuClk0 uClkLowZero).2 hdrW))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbG offs.offQBGate rT5 (.var rT3) (.var rT5) 14,
        qbG offs.offQBGate rT2 (.var rT2) (.var rT5) 8,
        qbSet rT5 (.load (.var rUBase)),
        qbG offs.offQBGate rT2 (.var rT5) (.var rT2) 14,
        qbG offs.offQBGate rAcceptStepOk (.var rT2) (.var rT1) 8,
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP2B1_del k) b14b (fun mem env =>
          ((qb2_base_ex cfg k gatesPtr hdrOk hdrW mem env ∧ env rT1 = vIsSink) ∧
            env rT2 = uStEqV) ∧ env rT3 = nuClk0 ∧ env rT5 = uClkLowZero))
      Post (900 + tNext) := by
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
  let uStW := pad ((initW.drop (2 * k + 1)).take lQ)
  let _p_b14c := qBuildGateMask b14b nuClk0 uClkLowZero 14
  let b14c := _p_b14c.1; let uClkLePow := _p_b14c.2
  let _p_b14d := qBuildGateMask b14c uStEqV uClkLePow 8
  let b14d := _p_b14d.1; let uAccOk := _p_b14d.2
  let uHalt := initW.getD (2 * k) 0
  let _p_b15 := qBuildGateMask b14d uHalt uAccOk 14
  let b15 := _p_b15.1; let isAcceptLike := _p_b15.2
  let _p_b16 := qBuildGateMask b15 isAcceptLike vIsSink 8
  let b16 := _p_b16.1; let acceptStepOk := _p_b16.2
  have hi14c : qGateInv b14b b14c := qBuildGateMask_gateInv _ _ _ _
  have hi14d : qGateInv b14c b14d := qBuildGateMask_gateInv _ _ _ _
  have hi15 : qGateInv b14d b15 := qBuildGateMask_gateInv _ _ _ _
  have hi16 : qGateInv b15 b16 := qBuildGateMask_gateInv _ _ _ _
  have h1le : 1 ≤ 4096 * (k + 2) ^ 3 := by linarith only [qb_k2_le_cube k]
  have hB14c_bd : b14b.gates.length + 1 ≤ maxGates ∧ b14b.nextWire + 1 < 2 ^ cfg.W :=
    hBd b14b (qGateInv_refl _) (qGateInv_trans hi14c
      (qGateInv_trans hi14d (qGateInv_trans hi15 hi16))) 1 h1le hwBnd
  have hB14d_bd : b14c.gates.length + 1 ≤ maxGates ∧ b14c.nextWire + 1 < 2 ^ cfg.W :=
    hBd b14c hi14c (qGateInv_trans hi14d (qGateInv_trans hi15 hi16)) 1 h1le hwBnd
  have hB15_bd : b14d.gates.length + 1 ≤ maxGates ∧ b14d.nextWire + 1 < 2 ^ cfg.W :=
    hBd b14d (qGateInv_trans hi14c hi14d) (qGateInv_trans hi15 hi16) 1 h1le hwBnd
  have hB16_bd : b15.gates.length + 1 ≤ maxGates ∧ b15.nextWire + 1 < 2 ^ cfg.W :=
    hBd b15 (qGateInv_trans hi14c (qGateInv_trans hi14d hi15)) hi16 1 h1le hwBnd
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base := qb2_base_ex cfg k gatesPtr hdrOk hdrW
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) := fun h0 h1 h2 hfr hb =>
    ⟨fA h0.symm hfr hb.1, fA h1.symm hfr hb.2.1, Function.update_of_ne h2.symm _ _ ▸ hb.2.2⟩
  let E1 := fun mem env => Base mem env ∧ env rT1 = vIsSink
  let E2 := fun mem env => E1 mem env ∧ env rT2 = uStEqV
  let fE1 : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk → i ≠ rT1 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E1 s.mem env → E1 s'.mem (Function.update env i v) := fun h0 hw ho h1 hfr hex =>
    ⟨fBase h0 hw ho hfr hex.1, Function.update_of_ne h1.symm _ _ ▸ hex.2⟩
  let fE2 : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk → i ≠ rT1 → i ≠ rT2 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E2 s.mem env → E2 s'.mem (Function.update env i v) := fun h0 hw ho h1 h2 hfr hex =>
    ⟨fE1 h0 hw ho h1 hfr hex.1, Function.update_of_ne h2.symm _ _ ▸ hex.2⟩
  let E4 := fun mem env => E2 mem env ∧ env rT3 = nuClk0 ∧ env rT5 = uClkLowZero
  let E5 := fun mem env => E2 mem env ∧ env rT3 = nuClk0 ∧ env rT5 = uClkLePow
  let E6 := fun mem env => Base mem env ∧ env rT1 = vIsSink ∧ env rT3 = nuClk0 ∧ env rT2 = uAccOk
  let E6a := fun mem env => E6 mem env ∧ env rT5 = uHalt
  let E7 := fun mem env => Base mem env ∧ env rT1 = vIsSink ∧ env rT3 = nuClk0 ∧
    env rT2 = isAcceptLike
  let Δ12 := 24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 155500 * (k + 2) + 14000
  let stepEqV := (7 * (k + 2)) * 1050 + 660
  let stepEqU := (k + 2) * 1050 + 660
  let stepEqC := (k + 2) * 1200 + 1120
  have hBnd : s0.mem.length + Δ12 + stepEqV + 22 + stepEqU + 54 + 20 + 420 + 22 + stepEqC +
      5 * 420 + 20 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    dsimp only [Δ12, stepEqV, stepEqU, stepEqC]
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  let ΔB := Δ12 + stepEqV + 22 + stepEqU + 74
  have h14c : MiniStateOk lib (qbG offs.offQBGate rT5 (.var rT3) (.var rT5) 14)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 432 + stepEqC) b14b E4)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 842 + stepEqC) b14c E5) 220 := by
    rw [show ΔB + 842 + stepEqC =
        (ΔB + 432 + stepEqC) + 410 by
      ring]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
        try dsimp only [ΔB]
        linarith only [hBnd]) hB14c_bd
      (fun _ _ _ hex => ⟨hex.2.1, hex.2.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨fE2 (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.1), Function.update_self _ _ _⟩)
  have h14d : MiniStateOk lib (qbG offs.offQBGate rT2 (.var rT2) (.var rT5) 8)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 842 + stepEqC) b14c E5)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 1252 + stepEqC) b14d E6) 220 := by
    rw [show ΔB + 1252 + stepEqC =
        (ΔB + 842 + stepEqC) + 410 by
      ring]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
        try dsimp only [ΔB]
        linarith only [hBnd]) hB14d_bd
      (fun _ _ _ hex => ⟨hex.1.2, hex.2.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨fBase (by decide) (by decide) (by decide) hfr hex.1.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.1.2),
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.1), Function.update_self _ _ _⟩)
  have hsUH : MiniStateOk lib (qbSet rT5 (.load (.var rUBase))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 1252 + stepEqC) b14d E6)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 1272 + stepEqC) b14d E6a) 10 := by
    rw [show ΔB + 1272 + stepEqC =
        (ΔB + 1252 + stepEqC) + 20 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔB]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hls := arrOk_loadSafe hb1.hInitArr (idx := 2 * k)
          (by simp [hlHE]; dsimp only [lHalf, cfgBits]; linarith only [])
        dsimp only [MiniExpr.safe, MiniExpr.eval]; rw [hb1.huB]
        exact ⟨trivial, hls.1, hls.2.1⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (hfrB hfr) hex.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.2.2.2)⟩, by
          have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
          have hls := arrOk_loadSafe hb1.hInitArr (idx := 2 * k)
            (by simp [hlHE]; dsimp only [lHalf, cfgBits]; linarith only [])
          rw [Function.update_self]; dsimp only [MiniExpr.eval]; rw [hb1.huB, hls.2.2]
          simp [uHalt, initW, List.getD_eq_getElem?_getD,
            show 2 * k < lHalf by dsimp only [lHalf, cfgBits]; linarith only []]⟩)
  have h15 : MiniStateOk lib (qbG offs.offQBGate rT2 (.var rT5) (.var rT2) 14)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 1272 + stepEqC) b14d E6a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 1682 + stepEqC) b15 E7) 220 := by
    rw [show ΔB + 1682 + stepEqC =
        (ΔB + 1272 + stepEqC) + 410 by
      ring]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
        try dsimp only [ΔB]
        linarith only [hBnd]) hB15_bd
      (fun _ _ _ hex => ⟨hex.2, hex.1.2.2.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨fBase (by decide) (by decide) (by decide) hfr hex.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.1),
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2.2.1),
            Function.update_self _ _ _⟩)
  have h16 : MiniStateOk lib (qbG offs.offQBGate rAcceptStepOk (.var rT2) (.var rT1) 8)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 1682 + stepEqC) b15 E7)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 166000 * (k + 2) + 19000) b16
        (qb2_bc_ex cfg k gatesPtr hdrOk nuClk0 acceptStepOk hdrW))
      220 :=
    qb_mono_del (Δ1 := ΔB + 1682 + stepEqC + 410)
      (by dsimp only [ΔB, Δ12, stepEqV, stepEqU, stepEqC]
          linarith only [qb_k2_le_cube k, qb_sq_le_cube k])
      (fun _ _ h => h)
      (qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
          try dsimp only [ΔB]
          linarith only [hBnd]) hB16_bd
        (fun _ _ _ hex => ⟨hex.2.2.2, hex.2.1⟩)
        (fun s s' env hfr _ hex =>
          let b := fBase (by decide) (by decide) (by decide) hfr hex.1
          ⟨b.1.1, b.1.2, b.2.1.1, b.2.1.2, b.2.2,
           (by rw [Function.update_of_ne (by decide)]; exact hex.2.2.1),
             Function.update_self _ _ _⟩))
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (by linarith only [])
    (fun {code_} hxt_ => miniStateOk_seq h14c (miniStateOk_seq h14d
      (miniStateOk_seq hsUH (miniStateOk_seq h15 (miniStateOk_seq h16 hNext)))) hxt_))
    hext hc hrel hlen hpc hStart hcont
private theorem qbP2B_t1_core {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (b14 : QCircuitBuilder) (hdrOk : ℕ) (hdrW : List ℕ) (vIsSink uStEqV : ℕ)
    (hBd : ∀ b, qGateInv b14 b → qGateInv b (qb2_s14b k b14).1 →
      ∀ step, step ≤ 4096 * (k + 2) ^ 3 → 65536 * (k + 2) ^ 3 < 2 ^ cfg.W →
      b.gates.length + step ≤ 8192 * (k + 2) ^ 3 ∧ b.nextWire + step < 2 ^ cfg.W)
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP2B1_del k) (qb2_s14b k b14).1 (fun mem env =>
          ((qb2_base_ex cfg k gatesPtr hdrOk hdrW mem env ∧ env rT1 = vIsSink) ∧
            env rT2 = uStEqV) ∧ env rT3 = (qb2_s14b k b14).2.1 ∧
            env rT5 = (qb2_s14b k b14).2.2))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbG offs.offQBGate rT3 (.var rT5) (.var rT5) 3,
        qbSet rA0 (.bin .add (.var rT4) (.const 1)),
        qbCallB offs.offQBEqConstBE rT5 [.var rA0, .var rK, .const 0],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP2B0_del k) b14 (fun mem env =>
          let lQ := Nat.clog 2 (k + 2)
          let lHalf := 2 * k + 3 * (1 + 4 * lQ + 3 * (k + 1))
          let initW := (List.range lHalf).map (2 + ·)
          let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
          let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
          (((qb2_base_ex cfg k gatesPtr hdrOk hdrW mem env ∧ env rT1 = vIsSink) ∧
            env rT2 = uStEqV) ∧ env rT4 = env rInit + (2 * k + uClkOff)) ∧
            env rT5 = uClk.getD 0 0))
      Post (700 * (k + 2) + 1500 + tNext) := by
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
  let uStW := pad ((initW.drop (2 * k + 1)).take lQ)
  let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
  let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
  let _p_b14a := qBuildGateMask b14 (uClk.getD 0 0) (uClk.getD 0 0) 3
  let b14a := _p_b14a.1; let nuClk0 := _p_b14a.2
  let _p_b14b := qBuildEqConstBE b14a (uClk.drop 1) 0
  let b14b := _p_b14b.1; let uClkLowZero := _p_b14b.2
  have hLuCk : (uClk.drop 1).length = k := by
    simp [uClk, initW, List.length_take]; dsimp only [lHalf, cfgBits, uClkOff]; omega
  have hDropCk : uClk.drop 1 = (initW.drop (2 * k + uClkOff + 1)).take k := by
    dsimp only [uClk]; simp only [List.drop_take, List.drop_drop, Nat.add_sub_cancel]
  have hi14a : qGateInv b14 b14a := qBuildGateMask_gateInv _ _ _ _
  have hi14b : qGateInv b14a b14b := qBuildEqConstBE_gateInv _ _ _
  have hB14a_bd : b14.gates.length + 1 ≤ maxGates ∧ b14.nextWire + 1 < 2 ^ cfg.W :=
    hBd b14 (qGateInv_refl _) (qGateInv_trans hi14a hi14b) 1
      (by linarith only [qb_k2_le_cube k]) hwBnd
  have hB14b_bd : b14a.gates.length + 2 * (uClk.drop 1).length ≤ maxGates ∧
      b14a.nextWire + 2 * (uClk.drop 1).length < 2 ^ cfg.W :=
    hBd b14a hi14a hi14b (2 * (uClk.drop 1).length)
      (by rw [hLuCk]; linarith only [qb_k2_le_cube k]) hwBnd
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base := qb2_base_ex cfg k gatesPtr hdrOk hdrW
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) := fun h0 h1 h2 hfr hb =>
    ⟨fA h0.symm hfr hb.1, fA h1.symm hfr hb.2.1, Function.update_of_ne h2.symm _ _ ▸ hb.2.2⟩
  let E1 := fun mem env => Base mem env ∧ env rT1 = vIsSink
  let E2 := fun mem env => E1 mem env ∧ env rT2 = uStEqV
  let fE1 : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk → i ≠ rT1 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E1 s.mem env → E1 s'.mem (Function.update env i v) := fun h0 hw ho h1 hfr hex =>
    ⟨fBase h0 hw ho hfr hex.1, Function.update_of_ne h1.symm _ _ ▸ hex.2⟩
  let fE2 : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk → i ≠ rT1 → i ≠ rT2 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E2 s.mem env → E2 s'.mem (Function.update env i v) := fun h0 hw ho h1 h2 hfr hex =>
    ⟨fE1 h0 hw ho h1 hfr hex.1, Function.update_of_ne h2.symm _ _ ▸ hex.2⟩
  let E2a := fun mem env => E2 mem env ∧ env rT4 = env rInit + (2 * k + uClkOff)
  let E2b := fun mem env => E2a mem env ∧ env rT5 = uClk.getD 0 0
  let E3 := fun mem env => E2a mem env ∧ env rT3 = nuClk0
  let E3a := fun mem env => E3 mem env ∧ env rA0 = env rInit + (2 * k + uClkOff + 1)
  let E4 := fun mem env => E2 mem env ∧ env rT3 = nuClk0 ∧ env rT5 = uClkLowZero
  let Δ12 := 24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 155500 * (k + 2) + 14000
  let stepEqV := (7 * (k + 2)) * 1050 + 660
  let stepEqU := (k + 2) * 1050 + 660
  let stepEqC := (k + 2) * 1200 + 1120
  have hBnd : s0.mem.length + Δ12 + stepEqV + 22 + stepEqU + 54 + 20 + 420 + 22 + stepEqC +
      5 * 420 + 20 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    dsimp only [Δ12, stepEqV, stepEqU, stepEqC]
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  let ΔB := Δ12 + stepEqV + 22 + stepEqU + 74
  have h14a : MiniStateOk lib (qbG offs.offQBGate rT3 (.var rT5) (.var rT5) 3)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV + 22 + stepEqU + 74) b14 E2b)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410) b14a E3) 220 := by
    rw [show ΔB + 410 =
        (Δ12 + stepEqV + 22 + stepEqU + 74) + 410 by
      dsimp only [ΔB]]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by
        try dsimp only [ΔB]
        linarith only [hBnd]) hB14a_bd
      (fun _ _ _ hex => ⟨hex.2, hex.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨fE2 (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩, Function.update_self _ _ _⟩)
  have hs14b : MiniStateOk lib (qbSet rA0 (.bin .add (.var rT4) (.const 1)))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410) b14a E3)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410 + 22) b14a E3a) 11 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔB]; linarith only [hBnd])
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        rw [hex.1.2]
        exact ⟨Or.inl rfl, trivial, by have hk_ := qb_k2_le_cube k; linarith only [hb1.hwBnd, hk_],
          (by dsimp only [uClkOff]; linarith only [hi2])⟩)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨⟨fE2 (by decide) (by decide) (by decide) (by decide) (by decide) (hfrB hfr) hex.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩, by
          rw [Function.update_self, Function.update_of_ne (by decide)]
          dsimp only [MiniExpr.eval, miniBinEval]; rw [hex.1.2]; omega⟩)
  have h14b : MiniStateOk lib (qbCallB offs.offQBEqConstBE rT5 [.var rA0, .var rK, .const 0])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 410 + 22) b14a E3a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + 432 + stepEqC) b14b E4) ((k + 2) * 700 + 1170) := by
    rw [show ΔB + 432 + stepEqC =
        (ΔB + 410 + 22) + (k + 2) * 1200 + 1120 by
      dsimp only [stepEqC]; ring]
    exact qbStep_eqConstBE (qbGateOff := 0) (qbFoldOff := 0) (by decide) hSpec.hEqC (by decide)
      (by decide) (by
        try dsimp only [ΔB]
        rw [show ∀ x, x + (k + 2) * 1200 + 1130 = x + stepEqC + 10 from fun x =>
          by dsimp only [stepEqC]; ring]
        linarith only [hBnd]) hB14b_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 2 * k + uClkOff + 1) (len := k)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits, uClkOff]; linarith only []) hb1.hInitArr
        rw [← hex.2, hlHE, ← hDropCk] at hsub
        have hlo : gatesPtr + 3 * maxGates ≤ env rA0 := by
          rw [hex.2]; exact Nat.le_trans hb1.hInitLo (Nat.le_add_right _ _)
        have h0W : (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env := by
          dsimp only [MiniExpr.safe]; exact Nat.two_pow_pos cfg.W
        exact ⟨trivial, trivial, h0W, by rw [hb1.hk, hLuCk], rfl, 
          (by rw [hLuCk]; exact Nat.le_add_right k 2),
          by have hk_ := qb_k2_le_cube k; linarith only [hb1.hwBnd, hk_], hsub, hlo⟩)
      (fun s s' env hfr _ hex =>
        ⟨fE2 (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2), Function.update_self _ _ _⟩)
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (by linarith only [])
    (fun {code_} hxt_ => miniStateOk_seq h14a (miniStateOk_seq hs14b
      (miniStateOk_seq h14b hNext)) hxt_))
    hext hc hrel hlen hpc hStart hcont
private theorem qbP2B_t0_core {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (b12 : QCircuitBuilder) (hdrOk : ℕ) (hdrW : List ℕ)
    (hBd : ∀ b, qGateInv b12 b → qGateInv b (qb2_s14 k b12).1 →
      ∀ step, step ≤ 4096 * (k + 2) ^ 3 → 65536 * (k + 2) ^ 3 < 2 ^ cfg.W →
      b.gates.length + step ≤ 8192 * (k + 2) ^ 3 ∧ b.nextWire + step < 2 ^ cfg.W)
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP2B0_del k) (qb2_s14 k b12).1 (fun mem env =>
          let lQ := Nat.clog 2 (k + 2)
          let lHalf := 2 * k + 3 * (1 + 4 * lQ + 3 * (k + 1))
          let initW := (List.range lHalf).map (2 + ·)
          let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
          let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
          (((qb2_base_ex cfg k gatesPtr hdrOk hdrW mem env ∧
            env rT1 = (qb2_s14 k b12).2.1) ∧
            env rT2 = (qb2_s14 k b12).2.2) ∧ env rT4 = env rInit + (2 * k + uClkOff)) ∧
            env rT5 = uClk.getD 0 0))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbCallB offs.offQBEqVec rT1 [.var rVBase, .var rCfgSink, .var rCfgBits],
        qbSet rA0 (.bin .add (.var rUBase) (.const 1)),
        qbCallB offs.offQBEqVec rT2 [.var rA0, .var rInit, .var rLQ],
        qbSet rT4 (.bin .add (.var rUBase)
          (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
            (.bin .mul (.const 2) (.bin .add (.var rK) (.const 1))))),
        qbSet rT5 (.load (.var rT4)),
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 155500 * (k + 2) + 14000)
        b12 (qb2_ab_ex cfg k gatesPtr hdrOk hdrW))
      Post (4800 * (k + 2) + 1800 + tNext) := by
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
  let uStW := pad ((initW.drop (2 * k + 1)).take lQ)
  let cfgSink := [1] ++ List.replicate (cfgBits - 1) 0
  let vSlice := (initW.drop (2 * k + cfgBits)).take cfgBits
  let _p_b13 := qBuildEqVec b12 vSlice cfgSink
  let b13 := _p_b13.1; let vIsSink := _p_b13.2
  let uSt := (initW.drop (2 * k + 1)).take lQ
  let vProg := (initW.drop 0).take lQ
  let _p_b14 := qBuildEqVec b13 uSt vProg
  let b14 := _p_b14.1; let uStEqV := _p_b14.2
  let uClkOff := 1 + 4 * lQ + 2 * (k + 1)
  let uClk := (initW.drop (2 * k + uClkOff)).take (k + 1)
  have hbwB := buildQStep_bw_bounds k
  have hcfgL : cfgBits ≤ 7 * (k + 2) := by dsimp only [cfgBits]; linarith only [hbwB.1]
  have hLvSl : vSlice.length = cfgBits := by
    dsimp only [vSlice, initW]
    rw [List.length_take, List.length_drop, List.length_map, List.length_range]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le (by dsimp only [lHalf, cfgBits]; linarith only []))
  have hLCfg : cfgSink.length = cfgBits := by
    dsimp only [cfgSink]
    rw [List.length_append, List.length_singleton, List.length_replicate]
    exact Nat.add_sub_of_le (by dsimp only [cfgBits]; linarith only [])
  have hLuSt : uSt.length = lQ := by
    dsimp only [uSt, initW]
    rw [List.length_take, List.length_drop, List.length_map, List.length_range]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le (by dsimp only [lHalf, cfgBits]; linarith only []))
  have hLvPr : vProg.length = lQ := by
    dsimp only [vProg, initW]
    rw [List.length_take, List.length_drop, List.length_map, List.length_range, Nat.sub_zero]
    exact Nat.min_eq_left (by dsimp only [lHalf, cfgBits]; linarith only [])
  have hCk0 : uClk.getD 0 0 = initW.getD (2 * k + uClkOff) 0 := by
    dsimp only [uClk]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (Nat.zero_lt_succ k), List.getElem?_drop, Nat.add_zero]
  have hi13 : qGateInv b12 b13 := qBuildEqVec_gateInv _ _ _
  have hi14 : qGateInv b13 b14 := qBuildEqVec_gateInv _ _ _
  have hB13_bd : b12.gates.length + 2 * vSlice.length ≤ maxGates ∧
      b12.nextWire + 2 * vSlice.length < 2 ^ cfg.W :=
    hBd b12 (qGateInv_refl _) (qGateInv_trans hi13 hi14) (2 * vSlice.length)
      (by rw [hLvSl]; linarith only [qb_k2_le_cube k, hcfgL]) hwBnd
  have hB14_bd : b13.gates.length + 2 * uSt.length ≤ maxGates ∧
      b13.nextWire + 2 * uSt.length < 2 ^ cfg.W :=
    hBd b13 hi13 hi14 (2 * uSt.length)
      (by rw [hLuSt]; linarith only [qb_k2_le_cube k, hbwB.1]) hwBnd
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base := qb2_base_ex cfg k gatesPtr hdrOk hdrW
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) := fun h0 h1 h2 hfr hb =>
    ⟨fA h0.symm hfr hb.1, fA h1.symm hfr hb.2.1, Function.update_of_ne h2.symm _ _ ▸ hb.2.2⟩
  let E0 := Base
  let E1 := fun mem env => Base mem env ∧ env rT1 = vIsSink
  let E2 := fun mem env => E1 mem env ∧ env rT2 = uStEqV
  let E1a := fun mem env => E1 mem env ∧ env rA0 = env rInit + (2 * k + 1)
  let E2a := fun mem env => E2 mem env ∧ env rT4 = env rInit + (2 * k + uClkOff)
  let E2b := fun mem env => E2a mem env ∧ env rT5 = uClk.getD 0 0
  let fE1 : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk → i ≠ rT1 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E1 s.mem env → E1 s'.mem (Function.update env i v) := fun h0 hw ho h1 hfr hex =>
    ⟨fBase h0 hw ho hfr hex.1, Function.update_of_ne h1.symm _ _ ▸ hex.2⟩
  let fE2 : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk → i ≠ rT1 → i ≠ rT2 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E2 s.mem env → E2 s'.mem (Function.update env i v) := fun h0 hw ho h1 h2 hfr hex =>
    ⟨fE1 h0 hw ho h1 hfr hex.1, Function.update_of_ne h2.symm _ _ ▸ hex.2⟩
  let Δ12 := 24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 155500 * (k + 2) + 14000
  let stepEqV := (7 * (k + 2)) * 1050 + 660
  let stepEqU := (k + 2) * 1050 + 660
  let stepEqC := (k + 2) * 1200 + 1120
  have hBnd : s0.mem.length + Δ12 + stepEqV + 22 + stepEqU + 54 + 20 + 420 + 22 + stepEqC +
      5 * 420 + 20 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    dsimp only [Δ12, stepEqV, stepEqU, stepEqC]
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have h13 : MiniStateOk lib (qbCallB offs.offQBEqVec rT1 [.var rVBase, .var rCfgSink,
    .var rCfgBits])
      cfg dataBits witBits (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs Δ12 b12 E0)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV) b13 E1) ((7 * (k + 2)) * 600 + 870) := by
    rw [show Δ12 + stepEqV =
        Δ12 + (7 * (k + 2)) * 1050 + 660 by
      dsimp only [stepEqV]; ring]
    exact qbStep_eqVec (by decide) hSpec.hEq (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 1050 + 670 = x + stepEqV + 10 from fun x =>
          by dsimp only [stepEqV]; ring]
        linarith only [hBnd]) hB13_bd
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.eval]
        have hcfgE : env rCfgBits = cfgBits := by rw [hb1.hcfg, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 2 * k + cfgBits) (len := cfgBits)
          (by rw [List.length_map, List.length_range, hlHE]; dsimp only [lHalf, cfgBits]; linarith
            only []) hb1.hInitArr
        have hva : env rVBase = env rInit + (2 * k + cfgBits) := by
          rw [hb1.hvB, hb1.huB, hcfgE]; ring
        rw [← hva, hlHE] at hsub
        have hvlo : gatesPtr + 3 * maxGates ≤ env rVBase := by
          rw [hva]; exact Nat.le_trans hb1.hInitLo (Nat.le_add_right _ _)
        exact ⟨trivial, trivial, trivial, by rw [hcfgE, hLvSl], by rw [hLvSl, hLCfg],
          by rw [hLvSl]; exact hcfgL, hsub,
          (by have h_ := hb1.hSinkArr; rw [hcfgE] at h_; exact h_), hvlo, hb1.hSinkLo⟩)
      (fun s s' env hfr _ hex =>
        ⟨fBase (by decide) (by decide) (by decide) hfr hex, Function.update_self _ _ _⟩)
  have h14s : MiniStateOk lib (qbSet rA0 (.bin .add (.var rUBase) (.const 1)))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV) b13 E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV + 22) b13 E1a) 11 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        exact ⟨Or.inl rfl, trivial, by have hk_ := qb_k2_le_cube k; linarith only [hb1.hwBnd, hk_],
          by rw [hb1.huB]; linarith only [hi2]⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (hfrB hfr) hex.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by
           rw [Function.update_self, Function.update_of_ne (by decide)]
           dsimp only [MiniExpr.eval, miniBinEval]; rw [hb1.huB]; omega⟩)
  have h14 : MiniStateOk lib (qbCallB offs.offQBEqVec rT2 [.var rA0, .var rInit, .var rLQ])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV + 22) b13 E1a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV + 22 + stepEqU) b14 E2) ((k + 2) * 600 + 870) := by
    rw [show Δ12 + stepEqV + 22 + stepEqU =
        (Δ12 + stepEqV + 22) + (k + 2) * 1050 + 660 by
      dsimp only [stepEqU]; ring]
    exact qbStep_eqVec (by decide) hSpec.hEq (by decide) (by decide) (by
        rw [show ∀ x, x + (k + 2) * 1050 + 670 = x + stepEqU + 10 from fun x =>
          by dsimp only [stepEqU]; ring]
        linarith only [hBnd]) hB14_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsubU := arrOk_subrange (lo := 2 * k + 1) (len := lQ)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        rw [← hex.2, hlHE] at hsubU
        have hsubV := arrOk_subrange (lo := 0) (len := lQ)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        simp only [Nat.add_zero] at hsubV; rw [hlHE] at hsubV
        have hlo : gatesPtr + 3 * maxGates ≤ env rA0 := by
          rw [hex.2]; exact Nat.le_trans hb1.hInitLo (Nat.le_add_right _ _)
        exact ⟨trivial, trivial, trivial, by rw [hb1.hlQ, hLuSt], by rw [hLuSt, hLvPr],
          by rw [hLuSt]; exact hbwB.1, hsubU, hsubV, hlo, hb1.hInitLo⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) hfr hex.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩, Function.update_self _ _ _⟩)
  have hsUC : MiniStateOk lib (qbSet rT4 (.bin .add (.var rUBase)
        (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
          (.bin .mul (.const 2) (.bin .add (.var rK) (.const 1))))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV + 22 + stepEqU) b14 E2)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV + 22 + stepEqU + 54) b14 E2a) 27 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        rw [hb1.huB, hb1.hlQ, hb1.hk]
        have hl : ∀ x,
            x ≤ env rInit + (2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1))) →
            x < 2 ^ cfg.W := fun x hx => by linarith only [hi2, hx]
        exact ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, ⟨Or.inl rfl, hl _ (by linarith only []),
          ⟨Or.inr (Or.inr (Or.inl rfl)), hl _ (by linarith only []), trivial,
            hl _ (by linarith only [])⟩, hl _ (by linarith only [])⟩,
          ⟨Or.inr (Or.inr (Or.inl rfl)), hl _ (by linarith only []),
            ⟨Or.inl rfl, trivial, hl _ (by linarith only []), hl _ (by linarith only [])⟩,
            hl _ (by linarith only [])⟩, hl _ (by linarith only [])⟩,
          hl _ (by linarith only [])⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨fE2 (by decide) (by decide) (by decide) (by decide) (by decide) (hfrB hfr) hex, by
          rw [Function.update_self, Function.update_of_ne (by decide)]
          dsimp only [MiniExpr.eval, miniBinEval]
          rw [hb1.huB, hb1.hlQ, hb1.hk]; dsimp only [uClkOff]; ring⟩)
  have hsUC0 : MiniStateOk lib (qbSet rT5 (.load (.var rT4))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV + 22 + stepEqU + 54) b14 E2a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ12 + stepEqV + 22 + stepEqU + 74) b14 E2b) 10 := by
    rw [show Δ12 + stepEqV + 22 + stepEqU + 74 =
        (Δ12 + stepEqV + 22 + stepEqU + 54) + 20 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 hex => by
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hls := arrOk_loadSafe hb1.hInitArr (idx := 2 * k + uClkOff)
          (by simp [hlHE]; dsimp only [lHalf, cfgBits, uClkOff]; linarith only [])
        dsimp only [MiniExpr.safe, MiniExpr.eval]; rw [hex.2]
        exact ⟨trivial, hls.1, hls.2.1⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨fE2 (by decide) (by decide) (by decide) (by decide) (by decide) (hfrB hfr) hex.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩, by
          have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
          have hls := arrOk_loadSafe hb1.hInitArr (idx := 2 * k + uClkOff)
            (by simp [hlHE]; dsimp only [lHalf, cfgBits, uClkOff]; linarith only [])
          rw [Function.update_self]; dsimp only [MiniExpr.eval]; rw [hex.2, hls.2.2]
          rw [hCk0]; simp [initW, List.getD_eq_getElem?_getD,
            show 2 * k + uClkOff < lHalf by
              dsimp only [lHalf, cfgBits, uClkOff]; linarith only []]⟩)
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi, hex⟩ =>
      ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi,
        ⟨hex.1, hex.2.1⟩, ⟨hex.2.2.1, hex.2.2.2.1⟩, hex.2.2.2.2⟩)
    (fun _ h => h) (by linarith only [])
    (fun {code_} hxt_ => miniStateOk_seq h13 (miniStateOk_seq h14s
      (miniStateOk_seq h14 (miniStateOk_seq hsUC (miniStateOk_seq hsUC0 hNext)))) hxt_))
    hext hc hrel hlen hpc hStart hcont
private theorem qb2_ab_qb_eq (k : ℕ) : QBP2AB_qb k = (qb2_st12 k).1 := rfl
private theorem qb2_ab_ex_eq (cfg : MiniCfg) (k gatesPtr : ℕ) :
    QBP2AB_ex cfg k gatesPtr =
      qb2_ab_ex cfg k gatesPtr (qb2_st12 k).2.1 (qb2_st12 k).2.2 := rfl
attribute [local irreducible] qb2_st12 qb2_s14 qb2_s14b qb2_s16 qb2_ab_ex
  qb2_base_ex qb2_bc_ex QBP2B0_del QBP2B1_del in
theorem qbP2B_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 166000 * (k + 2) + 19000)
        (QBP2BC_qb k)
        (QBP2BC_ex cfg k gatesPtr))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbCallB offs.offQBEqVec rT1 [.var rVBase, .var rCfgSink, .var rCfgBits],
        qbSet rA0 (.bin .add (.var rUBase) (.const 1)),
        qbCallB offs.offQBEqVec rT2 [.var rA0, .var rInit, .var rLQ],
        qbSet rT4 (.bin .add (.var rUBase)
          (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
            (.bin .mul (.const 2) (.bin .add (.var rK) (.const 1))))),
        qbSet rT5 (.load (.var rT4)),
        qbG offs.offQBGate rT3 (.var rT5) (.var rT5) 3,
        qbSet rA0 (.bin .add (.var rT4) (.const 1)),
        qbCallB offs.offQBEqConstBE rT5 [.var rA0, .var rK, .const 0],
        qbG offs.offQBGate rT5 (.var rT3) (.var rT5) 14,
        qbG offs.offQBGate rT2 (.var rT2) (.var rT5) 8,
        qbSet rT5 (.load (.var rUBase)),
        qbG offs.offQBGate rT2 (.var rT5) (.var rT2) 14,
        qbG offs.offQBGate rAcceptStepOk (.var rT2) (.var rT1) 8,
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 155500 * (k + 2) + 14000)
        (QBP2AB_qb k) (QBP2AB_ex cfg k gatesPtr))
      Post (6000 * (k + 2) + 4500 + tNext) := by
  rw [qb2_ab_qb_eq, qb2_ab_ex_eq]
  let s12 := qb2_st12 k
  let s14 := qb2_s14 k s12.1
  let s14b := qb2_s14b k s14.1
  have h01 := qb2_h12_14 k s12.1
  have h12 := qb2_h14_14b k s14.1
  have h23 := qb2_h14b_16 k s14b.1 s14.2.1 s14.2.2 s14b.2.1 s14b.2.2
  intro code hext
  refine miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) ?_
    (qbP2B_t0_core offs s12.1 s12.2.1 s12.2.2
      (fun b hb1 hb2 st hst hw => qb2_bdOf k hw b hb1
        (qGateInv_trans hb2 (qGateInv_trans h12 h23)) st hst)
      hSpec hMem _ Post _
      (qbP2B_t1_core offs s14.1 s12.2.1 s12.2.2 s14.2.1 s14.2.2
        (fun b hb1 hb2 st hst hw => qb2_bdOf k hw b
          (qGateInv_trans h01 hb1) (qGateInv_trans hb2 h23) st hst)
        hSpec hMem _ Post _
        (qbP2B_t2_core offs s14b.1 s12.2.1 s12.2.2 s14.2.1 s14.2.2 s14b.2.1 s14b.2.2
          (fun b hb1 hb2 st hst hw => qb2_bdOf k hw b
            (qGateInv_trans (qGateInv_trans h01 h12) hb1) hb2 st hst)
          hSpec hMem kNext Post tNext hNext))) hext
  omega

end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
