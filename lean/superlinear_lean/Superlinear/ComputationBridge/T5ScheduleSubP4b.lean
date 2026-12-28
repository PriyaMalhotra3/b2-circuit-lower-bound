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

public import Superlinear.ComputationBridge.T5ScheduleSubP4a

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

def qb4_s66 (k : ℕ) : QCircuitBuilder × List ℕ × ℕ × ℕ × ℕ × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let _p_b62 := (List.range (8 + lQ)).foldl (qEntStep p3.2.2 ((initW.drop 0).take k)) (p3.1, [])
  let nb := fun bi x y =>
    let (bi1, xy) := qBuildGateMask bi x y 8
    qBuildGateMask bi1 xy xy 3
  let _p_b63 := nb _p_b62.1 (_p_b62.2.getD 0 0) (_p_b62.2.getD 1 0)
  let _p_b64 := nb _p_b63.1 (_p_b62.2.getD 2 0) (_p_b62.2.getD 3 0)
  let _p_b65 := nb _p_b64.1 (_p_b62.2.getD 4 0) (_p_b62.2.getD 5 0)
  let _p_b66 := nb _p_b65.1 (_p_b62.2.getD 6 0) (_p_b62.2.getD 7 0)
  (_p_b66.1, _p_b62.2, _p_b63.2, _p_b64.2, _p_b65.2, _p_b66.2)

def qb4_s69 (k : ℕ) (b66 : QCircuitBuilder) (entBits : List ℕ) : QCircuitBuilder × ℕ × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let vProgW := pad ((initW.drop 0).take lQ)
  let vSt := (initW.drop (2 * k + cfgBits + 1)).take lQ
  let _p_b67 := qBuildAddConstBE b66 vProgW 2
  let nsSlice := (entBits.drop 8).take lQ
  let _p_b68 := qBuildLtVecBE _p_b67.1 (pad nsSlice) _p_b67.2
  let _p_b69 := qBuildEqVec _p_b68.1 vSt nsSlice
  (_p_b69.1, _p_b68.2, _p_b69.2)

def qb4_s71 (k : ℕ) (b69 : QCircuitBuilder) (entBits : List ℕ) : QCircuitBuilder × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let dLenW := pad ((initW.drop lQ).take lQ)
  let vec0 := qBuildConstVecBE bw 0
  let vec1 := qBuildConstVecBE bw 1
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let vDHW := pad ((initW.drop (2 * k + cfgBits + 1 + lQ)).take lQ)
  let _p_b70 := qBuildAddConstBE b69 dLenW 1
  qStepHeadCore _p_b70.1 uDHW _p_b70.2 vDHW vec0 vec1 (entBits.getD 2 0) (entBits.getD 3 0)

def qb4_s72 (k : ℕ) (b71 : QCircuitBuilder) (entBits : List ℕ) : QCircuitBuilder × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let vec0 := qBuildConstVecBE bw 0
  let vec1 := qBuildConstVecBE bw 1
  let vecKP1 := qBuildConstVecBE bw (k + 1)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let vWHW := pad ((initW.drop (2 * k + cfgBits + 1 + 2 * lQ)).take lQ)
  qStepHeadCore b71 uWHW vecKP1 vWHW vec0 vec1 (entBits.getD 4 0) (entBits.getD 5 0)

def qb4_s73 (k : ℕ) (b72 : QCircuitBuilder) (entBits : List ℕ) : QCircuitBuilder × ℕ :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let initW := (List.range lHalf).map (2 + ·)
  let pad : List ℕ → List ℕ := fun xs => List.replicate (bw - xs.length) 0 ++ xs
  let vec0 := qBuildConstVecBE bw 0
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let vKHW := pad ((initW.drop (2 * k + cfgBits + 1 + 3 * lQ)).take lQ)
  qStepHeadCore b72 uKHW vecK vKHW vec0 vec1 (entBits.getD 6 0) (entBits.getD 7 0)

def qb4_b69 (k : ℕ) := qb4_s69 k (qb4_s66 k).1 (qb4_s66 k).2.1
def qb4_b71 (k : ℕ) := qb4_s71 k (qb4_b69 k).1 (qb4_s66 k).2.1
def qb4_b72 (k : ℕ) := qb4_s72 k (qb4_b71 k).1 (qb4_s66 k).2.1
def qb4_b73 (k : ℕ) := qb4_s73 k (qb4_b72 k).1 (qb4_s66 k).2.1

def qb4_base_ex (cfg : MiniCfg) (k gatesPtr : ℕ) (entBits : List ℕ)
    (hdrOk accOk canSt nuClk0 wkVal wwOk mdOk mwOk mkOk : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  env rHdrOk = hdrOk ∧ env rAcceptStepOk = accOk ∧
  env rW0 = canSt ∧ env rT3 = nuClk0 ∧ env rW2 = wkVal ∧
  env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0 ∧
  env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk ∧
  (gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) entBits)

def qb4_bc_ex (entBits : List ℕ)
    (hdrOk accOk canSt nuClk0 wkVal wwOk mdOk mwOk mkOk nsOk vStOk dhOk whOk khOk : ℕ)
    (env : Fin 56 → ℕ) : Prop :=
  env rHdrOk = hdrOk ∧ env rAcceptStepOk = accOk ∧ env rW0 = canSt ∧
  env rT3 = nuClk0 ∧ env rW2 = wkVal ∧
  env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0 ∧
  env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk ∧
  env rW7 = nsOk ∧ env rW8 = vStOk ∧ env rW9 = dhOk ∧ env rW10 = whOk ∧
  env rW11 = khOk

def QBP4BC_qb (k : ℕ) : QCircuitBuilder := (qb4_b73 k).1

def QBP4BC_ex (_cfg : MiniCfg) (k _gatesPtr : ℕ) (_mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  let s66 := qb4_s66 k
  qb4_bc_ex s66.2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p3.2.1
    s66.2.2.1 s66.2.2.2.1 s66.2.2.2.2.1 s66.2.2.2.2.2
    (qb4_b69 k).2.1 (qb4_b69 k).2.2 (qb4_b71 k).2 (qb4_b72 k).2 (qb4_b73 k).2 env

private def QBP4B0_del (k : ℕ) : ℕ :=
  let Δ66 := 66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000
  let stepAddC := (7 * (k + 2)) * 3200 + 860
  let stepCP := 7 * (k + 2) + (k + 2) * 110 + 340
  let stepLt := (7 * (k + 2)) * 2600 + 370
  let stepEqU := (k + 2) * 1050 + 660
  (Δ66 + stepAddC + 28 + stepCP + stepLt) + 44 + stepEqU

private def QBP4B1_del (k : ℕ) : ℕ :=
  let stepAddC := (7 * (k + 2)) * 3200 + 860
  let stepCP := 7 * (k + 2) + (k + 2) * 110 + 340
  let stepSH := (7 * (k + 2)) * 15000 + 10000
  QBP4B0_del k + stepAddC + 80 + stepCP + stepSH

private def QBP4B2_del (k : ℕ) : ℕ :=
  let stepCP := 7 * (k + 2) + (k + 2) * 110 + 340
  let stepSH := (7 * (k + 2)) * 15000 + 10000
  QBP4B1_del k + 84 + stepCP + stepSH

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
private theorem qb_nb_gateInv (b : QCircuitBuilder) (x y : ℕ) :
    qGateInv b (let (bi1, xy) := qBuildGateMask b x y 8; qBuildGateMask bi1 xy xy 3).1 :=
  qGateInv_trans (qBuildGateMask_gateInv b x y 8) (qBuildGateMask_gateInv _ _ _ 3)

attribute [local irreducible] qbP2Pure qbP3Pure

theorem qb4_h61_66 (k : ℕ) :
    let p2 := qbP2Pure k
    let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
    qGateInv p3.1 (qb4_s66 k).1 := by
  dsimp only [qb4_s66]
  exact qGateInv_trans (qEntFold_gateInv _ _ _ _)
    (qGateInv_trans (qb_nb_gateInv _ _ _)
    (qGateInv_trans (qb_nb_gateInv _ _ _)
    (qGateInv_trans (qb_nb_gateInv _ _ _)
      (qb_nb_gateInv _ _ _))))

theorem qb4_h66_69 (k : ℕ) (b66 : QCircuitBuilder) (e : List ℕ) :
    qGateInv b66 (qb4_s69 k b66 e).1 := by
  dsimp only [qb4_s69]
  exact qGateInv_trans (qBuildAddConstBE_gateInv _ _ _)
    (qGateInv_trans (qBuildLtVecBE_gateInv _ _ _) (qBuildEqVec_gateInv _ _ _))

theorem qb4_h69_71 (k : ℕ) (b69 : QCircuitBuilder) (e : List ℕ) :
    qGateInv b69 (qb4_s71 k b69 e).1 := by
  dsimp only [qb4_s71]
  exact qGateInv_trans (qBuildAddConstBE_gateInv _ _ _) (qStepHeadCore_gateInv _ _ _ _ _ _ _ _)

theorem qb4_h71_72 (k : ℕ) (b71 : QCircuitBuilder) (e : List ℕ) :
    qGateInv b71 (qb4_s72 k b71 e).1 :=
  qStepHeadCore_gateInv _ _ _ _ _ _ _ _

theorem qb4_h72_73 (k : ℕ) (b72 : QCircuitBuilder) (e : List ℕ) :
    qGateInv b72 (qb4_s73 k b72 e).1 :=
  qStepHeadCore_gateInv _ _ _ _ _ _ _ _

theorem qb4_h61_73 (k : ℕ) :
    let p2 := qbP2Pure k
    let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
    qGateInv p3.1 (QBP4BC_qb k) :=
  qGateInv_trans (qb4_h61_66 k)
    (qGateInv_trans (qb4_h66_69 k _ _)
    (qGateInv_trans (qb4_h69_71 k _ _)
    (qGateInv_trans (qb4_h71_72 k _ _) (qb4_h72_73 k _ _))))

theorem qb4_h73_p4 (k : ℕ) :
    let p2 := qbP2Pure k
    let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
    qGateInv (QBP4BC_qb k) (qbP4Pure k p3.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1
      p3.2.1 p3.2.2).1 := by
  dsimp only [QBP4BC_qb, qb4_b73, qb4_b72, qb4_b71, qb4_b69, qb4_s73, qb4_s72, qb4_s71,
    qb4_s69, qb4_s66, qbP4Pure]
  exact qGateInv_trans (qWtFold_gateInv _ _ _ _ _ _ _ _)
    (qGateInv_trans (qBuildAddConstBE_gateInv _ _ _)
    (qGateInv_trans (qBuildEqVec_gateInv _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
    (qGateInv_trans (qFoldListPure_gateInv _ _ _ _)
    (qGateInv_trans (qBuildGateMask_gateInv _ _ _ _)
      (qBuildGateMask_gateInv _ _ _ _))))))

theorem qb4_lentB (k : ℕ) : (qb4_s66 k).2.1.length = 8 + Nat.clog 2 (k + 2) := by
  dsimp only [qb4_s66]
  refine Eq.trans (qEntFold_stats _ _ _ _).2.2.1
    (List.length_range (n := 8 + Nat.clog 2 (k + 2)))

private theorem qb4_bdOf (k : ℕ) {cfg : MiniCfg}
    (hwBnd : 65536 * (k + 2) ^ 3 < 2 ^ cfg.W)
    (b : QCircuitBuilder) (h1 : qGateInv (qb4_s66 k).1 b) (h2 : qGateInv b (QBP4BC_qb k))
    (step : ℕ) (hst : step ≤ 4096 * (k + 2) ^ 3) :
    b.gates.length + step ≤ 8192 * (k + 2) ^ 3 ∧ b.nextWire + step < 2 ^ cfg.W := by
  have hpb := qbPhases_bounds k
  exact qb_stepBd rfl hwBnd (qGateInv_trans hpb.1 (qGateInv_trans hpb.2.1
    (qGateInv_trans (qb4_h61_66 k) h1))) (qGateInv_trans h2 (qb4_h73_p4 k)) hst

private theorem qbP4B_t3_core {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (b72 : QCircuitBuilder) (entBits : List ℕ) (hdrOk accOk canSt nuClk0 wkVal wwOk mdOk mwOk mkOk
      : ℕ)
    (nsOk vStOk dhOk whOk : ℕ)
    (hLentB : entBits.length = 8 + Nat.clog 2 (k + 2))
    (hBd : ∀ step, step ≤ 4096 * (k + 2) ^ 3 → 65536 * (k + 2) ^ 3 < 2 ^ cfg.W →
      b72.gates.length + step ≤ 8192 * (k + 2) ^ 3 ∧ b72.nextWire + step < 2 ^ cfg.W)
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 856000 * (k + 2) + 86000)
        (qb4_s73 k b72 entBits).1
        (fun _ env => qb4_bc_ex entBits hdrOk accOk canSt nuClk0 wkVal
          wwOk mdOk mwOk mkOk nsOk vStOk dhOk whOk (qb4_s73 k b72 entBits).2 env))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 3) (.var
          rLQ)))),
        qbCall offs.offQBCopyPad rT5 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rT6 (.load (.bin .add (.var rT0) (.const 6))),
        qbSet rT7 (.load (.bin .add (.var rT0) (.const 7))),
        qbCallB offs.offQBStepHead rW11
          [.var rUKHW, .var rVecK, .var rT5, .var rT6, .var rT7, .var rBw, .var rVec0, .var rVec1],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP4B2_del k) b72 (fun mem env =>
          let lQ := Nat.clog 2 (k + 2)
          let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
          (qb4_base_ex cfg k gatesPtr entBits hdrOk accOk canSt nuClk0 wkVal
            wwOk mdOk mwOk mkOk mem env ∧ env rW7 = nsOk) ∧
          env rW8 = vStOk ∧ env rA4 = bw - lQ ∧ env rW9 = dhOk ∧ env rW10 = whOk))
      Post (57900 * (k + 2) + 13200 + tNext) := by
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
  have hbwB := buildQStep_bw_bounds k
  have hlQbw : lQ ≤ bw := hbwB.2.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  let vec0 := qBuildConstVecBE bw 0
  let vec1 := qBuildConstVecBE bw 1
  let vecK := qBuildConstVecBE bw k
  let uKHW := pad ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
  let vKHW := pad ((initW.drop (2 * k + cfgBits + 1 + 3 * lQ)).take lQ)
  let _p_b73 := qStepHeadCore b72 uKHW vecK vKHW vec0 vec1 (entBits.getD 6 0) (entBits.getD 7 0)
  let b73 := _p_b73.1; let khOk := _p_b73.2
  have hL0 : vec0.length = bw := by simp [vec0, qBuildConstVecBE]
  have hL1 : vec1.length = bw := by simp [vec1, qBuildConstVecBE]
  have hLK : vecK.length = bw := by simp [vecK, qBuildConstVecBE]
  have hLuKH : uKHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLvKH : vKHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hB73_bd : b72.gates.length + 33 * uKHW.length + 14 ≤ maxGates ∧
      b72.nextWire + 33 * uKHW.length + 14 < 2 ^ cfg.W := by
    have := hBd (33 * uKHW.length + 14)
      (by rw [hLuKH]; linarith only [qb_k2_le_cube k, hbwLe]) hwBnd
    dsimp only [maxGates]
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base : List ℕ → (Fin 56 → ℕ) → Prop := fun mem env =>
    env rHdrOk = hdrOk ∧ env rAcceptStepOk = accOk ∧
    env rW0 = canSt ∧ env rT3 = nuClk0 ∧ env rW2 = wkVal ∧
    env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0 ∧
    env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk ∧ hasA rT0 entBits mem env
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 → i ≠ rW2 →
      i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) :=
    fun _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hfr hb =>
      ⟨Function.update_of_ne h0.symm _ _ ▸ hb.1, Function.update_of_ne h1.symm _ _ ▸ hb.2.1,
       Function.update_of_ne h2.symm _ _ ▸ hb.2.2.1, Function.update_of_ne h3.symm _ _ ▸ hb.2.2.2.1,
       Function.update_of_ne h4.symm _ _ ▸ hb.2.2.2.2.1,
       Function.update_of_ne h5.symm _ _ ▸ hb.2.2.2.2.2.1,
       Function.update_of_ne h6.symm _ _ ▸ hb.2.2.2.2.2.2.1,
       Function.update_of_ne h7.symm _ _ ▸ hb.2.2.2.2.2.2.2.1,
       Function.update_of_ne h8.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h9.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h10.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.2.2.1,
       fA h11.symm hfr hb.2.2.2.2.2.2.2.2.2.2.2⟩
  let E2 := fun mem env => Base mem env ∧ env rW7 = nsOk
  let E3 := fun mem env => E2 mem env ∧ env rW8 = vStOk
  let E5 := fun mem env => E2 mem env ∧ env rW8 = vStOk ∧ env rA4 = bw - lQ ∧ env rW9 = dhOk
  let E6 := fun mem env => E2 mem env ∧ env rW8 = vStOk ∧ env rA4 = bw - lQ ∧
    env rW9 = dhOk ∧ env rW10 = whOk
  let E6a := fun mem env => E6 mem env ∧ env rA0 = env rInit + (2 * k + cfgBits + 1 + 3 * lQ)
  let E6b := fun mem env => E6 mem env ∧ hasA rT5 vKHW mem env
  let E6c := fun mem env => E6b mem env ∧ env rT6 = entBits.getD 6 0
  let E6d := fun mem env => E6c mem env ∧ env rT7 = entBits.getD 7 0
  let Δ66 := 66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000
  let stepAddC := (7 * (k + 2)) * 3200 + 860
  let stepCP := 7 * (k + 2) + (k + 2) * 110 + 340
  let stepLt := (7 * (k + 2)) * 2600 + 370
  let stepEqU := (k + 2) * 1050 + 660
  let stepSH := (7 * (k + 2)) * 15000 + 10000
  have hBnd : s0.mem.length + Δ66 + 2 * stepAddC + 4 * stepCP + stepLt + stepEqU +
      3 * stepSH + 360 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    dsimp only [Δ66, stepAddC, stepCP, stepLt, stepEqU, stepSH]
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have hmEnt : ∀ idx (hidx : idx < 8), idx < entBits.length := fun idx hidx => by
    have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < k + 2); omega
  have hLdSafe : ∀ (j : ℕ) (hj : j < 8) mem env, hasA rT0 entBits mem env →
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).safe cfg witBits mem env ∧
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).eval cfg witBits mem env =
        entBits.getD j 0 := by
    intro j hj mem env ha
    have hjL := hmEnt j hj
    have hjW : j < 2 ^ cfg.W :=
      lt_of_lt_of_le (by omega : j < 32) (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
    have hls := arrOk_loadSafe ha.2 hjL
    have haW : env rT0 + j < 2 ^ cfg.W := by have := ha.2.2.1; omega
    refine ⟨⟨⟨Or.inl rfl, trivial, hjW, haW⟩, hls.1, hls.2.1⟩, ?_⟩
    dsimp only [MiniExpr.eval, miniBinEval]; rw [hls.2.2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjL]; rfl
  have hmEntW : ∀ (j0 j1 : ℕ) (h0 : j0 < 8) (h1 : j1 < 8) mem env, hasA rT0 entBits mem env →
      entBits.getD j0 0 < 2 ^ cfg.W ∧ entBits.getD j1 0 < 2 ^ cfg.W :=
    fun j0 j1 h0 h1 mem env ha =>
      ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j0 h0)] using
          (ha.2.2.2 j0 (hmEnt j0 h0)).2.2,
       by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j1 h1)] using
          (ha.2.2.2 j1 (hmEnt j1 h1)).2.2⟩
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h8W : 8 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0s : ∀ {mem env}, (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h8s : ∀ {mem env}, (MiniExpr.const 8 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  let ΔA := Δ66 + stepAddC + 28 + stepCP + stepLt
  let ΔB := ΔA + 44 + stepEqU
  have hE3F : ∀ {s s' env i v}, 24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 →
      i ≠ rW2 → i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      i ≠ rW7 → i ≠ rW8 → i ≠ rA4 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      (E3 s.mem env ∧ env rA4 = bw - lQ) →
      (E3 s'.mem (Function.update env i v) ∧ Function.update env i v rA4 = bw - lQ) :=
    fun hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hfr hex =>
      ⟨⟨⟨fBase hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hfr hex.1.1.1,
        Function.update_of_ne h12.symm _ _ ▸ hex.1.1.2⟩,
        Function.update_of_ne h13.symm _ _ ▸ hex.1.2⟩,
       Function.update_of_ne h14.symm _ _ ▸ hex.2⟩
  let ΔC := ΔB + stepAddC + 80 + stepCP + stepSH
  have hE5F : ∀ {s s' env i v}, 24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 →
      i ≠ rW2 → i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      i ≠ rW7 → i ≠ rW8 → i ≠ rA4 → i ≠ rW9 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E5 s.mem env → E5 s'.mem (Function.update env i v) :=
    fun hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hfr hex =>
      let hf := hE3F hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hfr
        ⟨⟨hex.1, hex.2.1⟩, hex.2.2.1⟩
      ⟨hf.1.1, hf.1.2, hf.2, Function.update_of_ne h15.symm _ _ ▸ hex.2.2.2⟩
  let ΔD := ΔC + 84 + stepCP + stepSH
  have hE6F : ∀ {s s' env i v}, 24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 →
      i ≠ rW2 → i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      i ≠ rW7 → i ≠ rW8 → i ≠ rA4 → i ≠ rW9 → i ≠ rW10 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E6 s.mem env → E6 s'.mem (Function.update env i v) :=
    fun hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hfr hex =>
      let hf := hE5F hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hfr
        ⟨hex.1, hex.2.1, hex.2.2.1, hex.2.2.2.1⟩
      ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, Function.update_of_ne h16.symm _ _ ▸ hex.2.2.2.2⟩
  have hsVK : MiniStateOk lib
      (qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 3) (.var rLQ)))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 84 + stepCP + stepSH) b72 E6)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔD + 36) b72 E6a) 18 := by
    rw [show ΔD + 36 =
        (ΔC + 84 + stepCP + stepSH) + 36 by
      dsimp only [ΔD]]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔD, ΔC, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        have h3W : 3 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
          (Nat.pow_le_pow_right (by decide) cfg.hW5)
        rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ]
        exact ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, h1W, ⟨Or.inr (Or.inr (Or.inl rfl)), h3W, trivial,
          (by linarith only [hi2])⟩, (by linarith only [hi2])⟩,
          (by linarith only [hi2])⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨hE6F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (hfrB hfr) hex, by
          rw [Function.update_self, Function.update_of_ne (by decide)]
          dsimp only [MiniExpr.eval, miniBinEval]
          rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ]; ring⟩)
  have hpVK : MiniStateOk lib (qbCall offs.offQBCopyPad rT5
        [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔD + 36) b72 E6a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔD + 36 + stepCP) b72 E6b) ((k + 2) * 65 + 160) := by
    rw [show ΔD + 36 + stepCP =
        (ΔD + 36) + 7 * (k + 2) + (k + 2) * 110 + 340 by
      dsimp only [stepCP]; ring]
    exact qbStep_copyPad (maxCopy := k + 2) (maxDst := 7 * (k + 2)) (xs := ((initW.drop (2 * k +
      cfgBits + 1 + 3 * lQ)).take lQ)) (by decide) hSpec.hCopy (by decide) (by decide) (by
        try dsimp only [ΔD, ΔC, ΔB, ΔA]
        rw [show ∀ x, x + 7 * (k + 2) + (k + 2) * 110 + 350 = x + stepCP + 10 from fun x =>
          by dsimp only [stepCP]; ring]
        linarith only [hBnd])
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 2 * k + cfgBits + 1 + 3 * lQ) (len := lQ)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        rw [← hex.2, hlHE] at hsub
        have hlkw : ((initW.drop (2 * k + cfgBits + 1 + 3 * lQ)).take lQ).length = lQ := by
          simp [initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
        exact ⟨trivial, h0s, trivial, trivial, trivial, by rw [hb1.hlQ, hlkw],
          hex.1.2.2.1, hbwE, by rw [hlkw]; exact (Nat.sub_add_cancel hlQbw).le,
          by rw [hlkw]; exact hbwB.1, hbwLe,
          by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_, hbwLe], hsub⟩)
      (fun s s' env oP hfr hb1 hex hg har => by
        have hlkw : ((initW.drop (2 * k + cfgBits + 1 + 3 * lQ)).take lQ).length = lQ := by
          simp [initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
        have har' : ArrOk cfg s'.mem oP vKHW := by
          have hp := qbCopyPadSpec_padBE _ bw lQ hlkw hlQbw
          rw [hp] at har; dsimp only [qbCopyPadList] at har
          dsimp only [vKHW, pad]; rw [hlkw]; exact har
        exact ⟨hE6F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1,
          (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har')⟩)
  have hlK0 : MiniStateOk lib (qbSet rT6 (.load (.bin .add (.var rT0) (.const 6))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔD + 36 + stepCP) b72 E6b)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔD + 60 + stepCP) b72 E6c) 12 := by
    rw [show ΔD + 60 + stepCP =
        (ΔD + 36 + stepCP) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔD, ΔC, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 6 (by decide) mem env
        hex.1.1.1.2.2.2.2.2.2.2.2.2.2.2).1)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨hE6F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (hfrB hfr) hex.1,
          fA (by decide) (hfrB hfr) hex.2⟩,
         by rw [Function.update_self]
            exact (hLdSafe 6 (by decide) s.mem env hex.1.1.1.2.2.2.2.2.2.2.2.2.2.2).2⟩)
  have hlK1 : MiniStateOk lib (qbSet rT7 (.load (.bin .add (.var rT0) (.const 7))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔD + 60 + stepCP) b72 E6c)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔD + 84 + stepCP) b72 E6d) 12 := by
    rw [show ΔD + 84 + stepCP =
        (ΔD + 60 + stepCP) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔD, ΔC, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 7 (by decide) mem env
        hex.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2).1)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨⟨hE6F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (hfrB hfr) hex.1.1,
           fA (by decide) (hfrB hfr) hex.1.2⟩, (by
             rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by rw [Function.update_self]
            exact (hLdSafe 7 (by decide) s.mem env hex.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2).2⟩)
  have h73 : MiniStateOk lib (qbCallB offs.offQBStepHead rW11
        [.var rUKHW, .var rVecK, .var rT5, .var rT6, .var rT7, .var rBw, .var rVec0, .var rVec1])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔD + 84 + stepCP) b72 E6d)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 856000 * (k + 2) + 86000) b73
        (fun _ env => qb4_bc_ex entBits hdrOk accOk canSt nuClk0 wkVal
          wwOk mdOk mwOk mkOk nsOk vStOk dhOk whOk khOk env))
      ((7 * (k + 2)) * 8250 + 12925) :=
    qb_mono_del (Δ1 := (ΔD + 84 + stepCP) + (7 * (k + 2)) * 15000 + 10000)
      (by dsimp only [ΔD, ΔC, ΔB, ΔA, Δ66, stepAddC, stepCP, stepLt, stepEqU, stepSH]
          nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
      (fun _ _ h => h)
      (qbStep_stepHead (maxBw := 7 * (k + 2)) (by decide) hSpec.hSH (by decide) (by decide) (by
          try dsimp only [ΔD, ΔC, ΔB, ΔA]
          rw [show ∀ x, x + (7 * (k + 2)) * 15000 + 10010 = x + stepSH + 10 from fun x =>
            by dsimp only [stepSH]; ring]
          linarith only [hBnd]) hB73_bd
        (fun mem env hb1 hex => by
          dsimp only [MiniExpr.eval]
          have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
          have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
          have hm67 := hmEntW 6 7 (by decide) (by decide) mem env
            hex.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            by rw [hbwE, hLuKH], by rw [hLuKH, hLK], by rw [hLuKH, hLvKH], by rw [hLuKH, hL0],
            by rw [hLuKH, hL1], hex.1.2, hex.2, by rw [hLuKH]; exact hbwLe, hm67.1, hm67.2,
            (by
              have h_ := hb1.hUKArr; rw [hbwE, hb1.hlQ, hlHE] at h_
              exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
            (by have h_ := hb1.hVKArr; rw [hbwE] at h_; exact h_), hex.1.1.2.2,
            (by have h_ := hb1.hV0Arr; rw [hbwE] at h_; exact h_),
            (by have h_ := hb1.hV1Arr; rw [hbwE] at h_; exact h_),
            hb1.hUKLo, hb1.hVKLo, hex.1.1.2.1, hb1.hV0Lo, hb1.hV1Lo⟩)
        (fun s s' env hfr _ hex =>
          let hf := hE6F (i := rW11) (v := khOk) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hfr hex.1.1.1
          let b := hf.1.1
          ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1,
           b.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.1,
           b.2.2.2.2.2.2.2.2.2.2.1, hf.1.2, hf.2.1, hf.2.2.2.1, hf.2.2.2.2,
           Function.update_self _ _ _⟩))
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (by linarith only [])
    (fun {code_} hxt_ => miniStateOk_seq hsVK (miniStateOk_seq hpVK
      (miniStateOk_seq hlK0 (miniStateOk_seq hlK1 (miniStateOk_seq h73 hNext)))) hxt_))
    hext hc hrel hlen hpc hStart hcont
private theorem qbP4B_t2_core {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (b71 : QCircuitBuilder) (entBits : List ℕ) (hdrOk accOk canSt nuClk0 wkVal wwOk mdOk mwOk mkOk
      : ℕ)
    (nsOk vStOk dhOk : ℕ)
    (hLentB : entBits.length = 8 + Nat.clog 2 (k + 2))
    (hBd : ∀ step, step ≤ 4096 * (k + 2) ^ 3 → 65536 * (k + 2) ^ 3 < 2 ^ cfg.W →
      b71.gates.length + step ≤ 8192 * (k + 2) ^ 3 ∧ b71.nextWire + step < 2 ^ cfg.W)
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP4B2_del k) (qb4_s72 k b71 entBits).1 (fun mem env =>
          let lQ := Nat.clog 2 (k + 2)
          let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
          (qb4_base_ex cfg k gatesPtr entBits hdrOk accOk canSt nuClk0 wkVal
            wwOk mdOk mwOk mkOk mem env ∧ env rW7 = nsOk) ∧
          env rW8 = vStOk ∧ env rA4 = bw - lQ ∧ env rW9 = dhOk ∧
          env rW10 = (qb4_s72 k b71 entBits).2))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 2) (.var
          rLQ)))),
        qbCall offs.offQBCopyPad rT5 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rT6 (.load (.bin .add (.var rT0) (.const 4))),
        qbSet rT7 (.load (.bin .add (.var rT0) (.const 5))),
        qbCallB offs.offQBStepHead rW10
          [.var rUWHW, .var rVecKP1, .var rT5, .var rT6, .var rT7, .var rBw,
           .var rVec0, .var rVec1],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP4B1_del k) b71 (fun mem env =>
          let lQ := Nat.clog 2 (k + 2)
          let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
          (qb4_base_ex cfg k gatesPtr entBits hdrOk accOk canSt nuClk0 wkVal
            wwOk mdOk mwOk mkOk mem env ∧ env rW7 = nsOk) ∧
          env rW8 = vStOk ∧ env rA4 = bw - lQ ∧ env rW9 = dhOk))
      Post (57900 * (k + 2) + 13200 + tNext) := by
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
  have hbwB := buildQStep_bw_bounds k
  have hlQbw : lQ ≤ bw := hbwB.2.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  let vec0 := qBuildConstVecBE bw 0
  let vec1 := qBuildConstVecBE bw 1
  let vecKP1 := qBuildConstVecBE bw (k + 1)
  let uWHW := pad ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
  let vWHW := pad ((initW.drop (2 * k + cfgBits + 1 + 2 * lQ)).take lQ)
  let _p_b72 := qStepHeadCore b71 uWHW vecKP1 vWHW vec0 vec1 (entBits.getD 4 0) (entBits.getD 5 0)
  let b72 := _p_b72.1; let whOk := _p_b72.2
  have hL0 : vec0.length = bw := by simp [vec0, qBuildConstVecBE]
  have hL1 : vec1.length = bw := by simp [vec1, qBuildConstVecBE]
  have hLKP1 : vecKP1.length = bw := by simp [vecKP1, qBuildConstVecBE]
  have hLuWH : uWHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLvWH : vWHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hB72_bd : b71.gates.length + 33 * uWHW.length + 14 ≤ maxGates ∧
      b71.nextWire + 33 * uWHW.length + 14 < 2 ^ cfg.W := by
    have := hBd (33 * uWHW.length + 14)
      (by rw [hLuWH]; linarith only [qb_k2_le_cube k, hbwLe]) hwBnd
    dsimp only [maxGates]
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base : List ℕ → (Fin 56 → ℕ) → Prop := fun mem env =>
    env rHdrOk = hdrOk ∧ env rAcceptStepOk = accOk ∧
    env rW0 = canSt ∧ env rT3 = nuClk0 ∧ env rW2 = wkVal ∧
    env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0 ∧
    env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk ∧ hasA rT0 entBits mem env
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 → i ≠ rW2 →
      i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) :=
    fun _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hfr hb =>
      ⟨Function.update_of_ne h0.symm _ _ ▸ hb.1, Function.update_of_ne h1.symm _ _ ▸ hb.2.1,
       Function.update_of_ne h2.symm _ _ ▸ hb.2.2.1, Function.update_of_ne h3.symm _ _ ▸ hb.2.2.2.1,
       Function.update_of_ne h4.symm _ _ ▸ hb.2.2.2.2.1,
       Function.update_of_ne h5.symm _ _ ▸ hb.2.2.2.2.2.1,
       Function.update_of_ne h6.symm _ _ ▸ hb.2.2.2.2.2.2.1,
       Function.update_of_ne h7.symm _ _ ▸ hb.2.2.2.2.2.2.2.1,
       Function.update_of_ne h8.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h9.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h10.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.2.2.1,
       fA h11.symm hfr hb.2.2.2.2.2.2.2.2.2.2.2⟩
  let E2 := fun mem env => Base mem env ∧ env rW7 = nsOk
  let E3 := fun mem env => E2 mem env ∧ env rW8 = vStOk
  let E5 := fun mem env => E2 mem env ∧ env rW8 = vStOk ∧ env rA4 = bw - lQ ∧ env rW9 = dhOk
  let E5a := fun mem env => E5 mem env ∧ env rA0 = env rInit + (2 * k + cfgBits + 1 + 2 * lQ)
  let E5b := fun mem env => E5 mem env ∧ hasA rT5 vWHW mem env
  let E5c := fun mem env => E5b mem env ∧ env rT6 = entBits.getD 4 0
  let E5d := fun mem env => E5c mem env ∧ env rT7 = entBits.getD 5 0
  let E6 := fun mem env => E2 mem env ∧ env rW8 = vStOk ∧ env rA4 = bw - lQ ∧
    env rW9 = dhOk ∧ env rW10 = whOk
  let Δ66 := 66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000
  let stepAddC := (7 * (k + 2)) * 3200 + 860
  let stepCP := 7 * (k + 2) + (k + 2) * 110 + 340
  let stepLt := (7 * (k + 2)) * 2600 + 370
  let stepEqU := (k + 2) * 1050 + 660
  let stepSH := (7 * (k + 2)) * 15000 + 10000
  have hBnd : s0.mem.length + Δ66 + 2 * stepAddC + 4 * stepCP + stepLt + stepEqU +
      3 * stepSH + 360 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    dsimp only [Δ66, stepAddC, stepCP, stepLt, stepEqU, stepSH]
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have hmEnt : ∀ idx (hidx : idx < 8), idx < entBits.length := fun idx hidx => by
    have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < k + 2); omega
  have hLdSafe : ∀ (j : ℕ) (hj : j < 8) mem env, hasA rT0 entBits mem env →
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).safe cfg witBits mem env ∧
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).eval cfg witBits mem env =
        entBits.getD j 0 := by
    intro j hj mem env ha
    have hjL := hmEnt j hj
    have hjW : j < 2 ^ cfg.W :=
      lt_of_lt_of_le (by omega : j < 32) (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
    have hls := arrOk_loadSafe ha.2 hjL
    have haW : env rT0 + j < 2 ^ cfg.W := by have := ha.2.2.1; omega
    refine ⟨⟨⟨Or.inl rfl, trivial, hjW, haW⟩, hls.1, hls.2.1⟩, ?_⟩
    dsimp only [MiniExpr.eval, miniBinEval]; rw [hls.2.2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjL]; rfl
  have hmEntW : ∀ (j0 j1 : ℕ) (h0 : j0 < 8) (h1 : j1 < 8) mem env, hasA rT0 entBits mem env →
      entBits.getD j0 0 < 2 ^ cfg.W ∧ entBits.getD j1 0 < 2 ^ cfg.W :=
    fun j0 j1 h0 h1 mem env ha =>
      ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j0 h0)] using
          (ha.2.2.2 j0 (hmEnt j0 h0)).2.2,
       by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j1 h1)] using
          (ha.2.2.2 j1 (hmEnt j1 h1)).2.2⟩
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h8W : 8 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0s : ∀ {mem env}, (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h8s : ∀ {mem env}, (MiniExpr.const 8 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  let ΔA := Δ66 + stepAddC + 28 + stepCP + stepLt
  let ΔB := ΔA + 44 + stepEqU
  have hE3F : ∀ {s s' env i v}, 24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 →
      i ≠ rW2 → i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      i ≠ rW7 → i ≠ rW8 → i ≠ rA4 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      (E3 s.mem env ∧ env rA4 = bw - lQ) →
      (E3 s'.mem (Function.update env i v) ∧ Function.update env i v rA4 = bw - lQ) :=
    fun hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hfr hex =>
      ⟨⟨⟨fBase hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hfr hex.1.1.1,
        Function.update_of_ne h12.symm _ _ ▸ hex.1.1.2⟩,
        Function.update_of_ne h13.symm _ _ ▸ hex.1.2⟩,
       Function.update_of_ne h14.symm _ _ ▸ hex.2⟩
  let ΔC := ΔB + stepAddC + 80 + stepCP + stepSH
  have hE5F : ∀ {s s' env i v}, 24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 →
      i ≠ rW2 → i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      i ≠ rW7 → i ≠ rW8 → i ≠ rA4 → i ≠ rW9 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      E5 s.mem env → E5 s'.mem (Function.update env i v) :=
    fun hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hfr hex =>
      let hf := hE3F hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hfr
        ⟨⟨hex.1, hex.2.1⟩, hex.2.2.1⟩
      ⟨hf.1.1, hf.1.2, hf.2, Function.update_of_ne h15.symm _ _ ▸ hex.2.2.2⟩
  have hsVW : MiniStateOk lib
      (qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 2) (.var rLQ)))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 80 + stepCP + stepSH) b71 E5)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 36) b71 E5a) 18 := by
    rw [show ΔC + 36 =
        (ΔB + stepAddC + 80 + stepCP + stepSH) + 36 by
      dsimp only [ΔC]]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔC, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ]
        exact ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, h1W, ⟨Or.inr (Or.inr (Or.inl rfl)), h2W, trivial,
          (by linarith only [hi2])⟩, (by linarith only [hi2])⟩,
          (by linarith only [hi2])⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (hfrB hfr) hex, by
          rw [Function.update_self, Function.update_of_ne (by decide)]
          dsimp only [MiniExpr.eval, miniBinEval]
          rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ]; ring⟩)
  have hpVW : MiniStateOk lib (qbCall offs.offQBCopyPad rT5
        [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 36) b71 E5a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 36 + stepCP) b71 E5b) ((k + 2) * 65 + 160) := by
    rw [show ΔC + 36 + stepCP =
        (ΔC + 36) + 7 * (k + 2) + (k + 2) * 110 + 340 by
      dsimp only [stepCP]; ring]
    exact qbStep_copyPad (maxCopy := k + 2) (maxDst := 7 * (k + 2)) (xs := ((initW.drop (2 * k +
      cfgBits + 1 + 2 * lQ)).take lQ)) (by decide) hSpec.hCopy (by decide) (by decide) (by
        try dsimp only [ΔC, ΔB, ΔA]
        rw [show ∀ x, x + 7 * (k + 2) + (k + 2) * 110 + 350 = x + stepCP + 10 from fun x =>
          by dsimp only [stepCP]; ring]
        linarith only [hBnd])
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 2 * k + cfgBits + 1 + 2 * lQ) (len := lQ)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        rw [← hex.2, hlHE] at hsub
        have hlvw : ((initW.drop (2 * k + cfgBits + 1 + 2 * lQ)).take lQ).length = lQ := by
          simp [initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
        exact ⟨trivial, h0s, trivial, trivial, trivial, by rw [hb1.hlQ, hlvw], hex.1.2.2.1, hbwE,
          by rw [hlvw]; exact (Nat.sub_add_cancel hlQbw).le,
          by rw [hlvw]; exact hbwB.1, hbwLe,
          by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_, hbwLe], hsub⟩)
      (fun s s' env oP hfr hb1 hex hg har => by
        have hlvw : ((initW.drop (2 * k + cfgBits + 1 + 2 * lQ)).take lQ).length = lQ := by
          simp [initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
        have har' : ArrOk cfg s'.mem oP vWHW := by
          have hp := qbCopyPadSpec_padBE _ bw lQ hlvw hlQbw
          rw [hp] at har; dsimp only [qbCopyPadList] at har
          dsimp only [vWHW, pad]; rw [hlvw]; exact har
        exact ⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) hfr hex.1,
          (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har')⟩)
  have hlW2 : MiniStateOk lib (qbSet rT6 (.load (.bin .add (.var rT0) (.const 4))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 36 + stepCP) b71 E5b)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 60 + stepCP) b71 E5c) 12 := by
    rw [show ΔC + 60 + stepCP =
        (ΔC + 36 + stepCP) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔC, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 4 (by decide) mem env
        hex.1.1.1.2.2.2.2.2.2.2.2.2.2.2).1)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (hfrB hfr) hex.1, fA (by decide) (hfrB hfr) hex.2⟩,
         by rw [Function.update_self]
            exact (hLdSafe 4 (by decide) s.mem env hex.1.1.1.2.2.2.2.2.2.2.2.2.2.2).2⟩)
  have hlW3 : MiniStateOk lib (qbSet rT7 (.load (.bin .add (.var rT0) (.const 5))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 60 + stepCP) b71 E5c)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 84 + stepCP) b71 E5d) 12 := by
    rw [show ΔC + 84 + stepCP =
        (ΔC + 60 + stepCP) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔC, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 5 (by decide) mem env
        hex.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2).1)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨⟨hE5F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (hfrB hfr) hex.1.1,
           fA (by decide) (hfrB hfr) hex.1.2⟩, (by
             rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by rw [Function.update_self]
            exact (hLdSafe 5 (by decide) s.mem env hex.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2).2⟩)
  have h72 : MiniStateOk lib (qbCallB offs.offQBStepHead rW10
        [.var rUWHW, .var rVecKP1, .var rT5, .var rT6, .var rT7, .var rBw,
         .var rVec0, .var rVec1])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 84 + stepCP) b71 E5d)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔC + 84 + stepCP + stepSH) b72 E6) ((7 * (k + 2)) * 8250 + 12925) := by
    rw [show ΔC + 84 + stepCP + stepSH =
        (ΔC + 84 + stepCP) + (7 * (k + 2)) * 15000 + 10000 by
      dsimp only [stepSH]; ring]
    exact qbStep_stepHead (by decide) hSpec.hSH (by decide) (by decide) (by
        try dsimp only [ΔC, ΔB, ΔA]
        rw [show ∀ x, x + (7 * (k + 2)) * 15000 + 10010 = x + stepSH + 10 from fun x =>
          by dsimp only [stepSH]; ring]
        linarith only [hBnd]) hB72_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hm45 := hmEntW 4 5 (by decide) (by decide) mem env
          hex.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          by rw [hbwE, hLuWH], by rw [hLuWH, hLKP1], by rw [hLuWH, hLvWH], by rw [hLuWH, hL0],
          by rw [hLuWH, hL1], hex.1.2, hex.2, by rw [hLuWH]; exact hbwLe, hm45.1, hm45.2,
          (by
            have h_ := hb1.hUWArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          (by have h_ := hb1.hVK1Arr; rw [hbwE] at h_; exact h_), hex.1.1.2.2,
          (by have h_ := hb1.hV0Arr; rw [hbwE] at h_; exact h_),
          (by have h_ := hb1.hV1Arr; rw [hbwE] at h_; exact h_),
          hb1.hUWLo, hb1.hVK1Lo, hex.1.1.2.1, hb1.hV0Lo, hb1.hV1Lo⟩)
      (fun s s' env hfr _ hex =>
        have hf5 := hE5F (i := rW10) (v := whOk) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1.1.1
        ⟨hf5.1, hf5.2.1, hf5.2.2.1, hf5.2.2.2, Function.update_self _ _ _⟩)
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (by linarith only [])
    (fun {code_} hxt_ => miniStateOk_seq hsVW (miniStateOk_seq hpVW
      (miniStateOk_seq hlW2 (miniStateOk_seq hlW3 (miniStateOk_seq h72 hNext)))) hxt_))
    hext hc hrel hlen hpc hStart hcont
private theorem qbP4B_t1_core {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (b69 : QCircuitBuilder) (entBits : List ℕ) (hdrOk accOk canSt nuClk0 wkVal wwOk mdOk mwOk mkOk
      : ℕ)
    (nsOk vStOk : ℕ)
    (hLentB : entBits.length = 8 + Nat.clog 2 (k + 2))
    (hBd : ∀ b, qGateInv b69 b → qGateInv b (qb4_s71 k b69 entBits).1 →
      ∀ step, step ≤ 4096 * (k + 2) ^ 3 → 65536 * (k + 2) ^ 3 < 2 ^ cfg.W →
      b.gates.length + step ≤ 8192 * (k + 2) ^ 3 ∧ b.nextWire + step < 2 ^ cfg.W)
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP4B1_del k) (qb4_s71 k b69 entBits).1 (fun mem env =>
          let lQ := Nat.clog 2 (k + 2)
          let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
          (qb4_base_ex cfg k gatesPtr entBits hdrOk accOk canSt nuClk0 wkVal
            wwOk mdOk mwOk mkOk mem env ∧ env rW7 = nsOk) ∧
          env rW8 = vStOk ∧ env rA4 = bw - lQ ∧ env rW9 = (qb4_s71 k b69 entBits).2))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbCallB offs.offQBAddConstBE rT4 [.var rDLenW, .var rBw, .const 1],
        qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.var rLQ))),
        qbCall offs.offQBCopyPad rT5 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rT6 (.load (.bin .add (.var rT0) (.const 2))),
        qbSet rT7 (.load (.bin .add (.var rT0) (.const 3))),
        qbCallB offs.offQBStepHead rW9
          [.var rUDHW, .var rT4, .var rT5, .var rT6, .var rT7, .var rBw, .var rVec0, .var rVec1],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP4B0_del k) b69 (fun mem env =>
          let lQ := Nat.clog 2 (k + 2)
          let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
          ((qb4_base_ex cfg k gatesPtr entBits hdrOk accOk canSt nuClk0 wkVal
            wwOk mdOk mwOk mkOk mem env ∧ env rW7 = nsOk) ∧ env rW8 = vStOk) ∧
          env rA4 = bw - lQ))
      Post (70100 * (k + 2) + 15200 + tNext) := by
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
  have hbwB := buildQStep_bw_bounds k
  have hlQbw : lQ ≤ bw := hbwB.2.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  let dLenW := pad ((initW.drop lQ).take lQ)
  let vec0 := qBuildConstVecBE bw 0
  let vec1 := qBuildConstVecBE bw 1
  let uDHW := pad ((initW.drop (2 * k + 1 + lQ)).take lQ)
  let vDHW := pad ((initW.drop (2 * k + cfgBits + 1 + lQ)).take lQ)
  let _p_b70 := qBuildAddConstBE b69 dLenW 1
  let b70 := _p_b70.1; let dMax := _p_b70.2
  let _p_b71 := qStepHeadCore b70 uDHW dMax vDHW vec0 vec1 (entBits.getD 2 0) (entBits.getD 3 0)
  let b71 := _p_b71.1; let dhOk := _p_b71.2
  have hLDL : dLenW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLdMax : dMax.length = bw := (qBuildAddConstBE_len b69 dLenW 1).trans hLDL
  have hL0 : vec0.length = bw := by simp [vec0, qBuildConstVecBE]
  have hL1 : vec1.length = bw := by simp [vec1, qBuildConstVecBE]
  have hLuDH : uDHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLvDH : vDHW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hi70 : qGateInv b69 b70 := qBuildAddConstBE_gateInv _ _ _
  have hi71 : qGateInv b70 b71 := qStepHeadCore_gateInv _ _ _ _ _ _ _ _
  have hB70_bd : b69.gates.length + 7 * dLenW.length ≤ maxGates ∧
      b69.nextWire + 7 * dLenW.length < 2 ^ cfg.W :=
    hBd b69 (qGateInv_refl _) (qGateInv_trans hi70 hi71) (7 * dLenW.length)
      (by rw [hLDL]; linarith only [qb_k2_le_cube k, hbwLe]) hwBnd
  have hB71_bd : b70.gates.length + 33 * uDHW.length + 14 ≤ maxGates ∧
      b70.nextWire + 33 * uDHW.length + 14 < 2 ^ cfg.W := by
    have := hBd b70 hi70 hi71 (33 * uDHW.length + 14)
      (by rw [hLuDH]; linarith only [qb_k2_le_cube k, hbwLe]) hwBnd
    dsimp only [maxGates]
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base : List ℕ → (Fin 56 → ℕ) → Prop := fun mem env =>
    env rHdrOk = hdrOk ∧ env rAcceptStepOk = accOk ∧
    env rW0 = canSt ∧ env rT3 = nuClk0 ∧ env rW2 = wkVal ∧
    env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0 ∧
    env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk ∧ hasA rT0 entBits mem env
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 → i ≠ rW2 →
      i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) :=
    fun _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hfr hb =>
      ⟨Function.update_of_ne h0.symm _ _ ▸ hb.1, Function.update_of_ne h1.symm _ _ ▸ hb.2.1,
       Function.update_of_ne h2.symm _ _ ▸ hb.2.2.1, Function.update_of_ne h3.symm _ _ ▸ hb.2.2.2.1,
       Function.update_of_ne h4.symm _ _ ▸ hb.2.2.2.2.1,
       Function.update_of_ne h5.symm _ _ ▸ hb.2.2.2.2.2.1,
       Function.update_of_ne h6.symm _ _ ▸ hb.2.2.2.2.2.2.1,
       Function.update_of_ne h7.symm _ _ ▸ hb.2.2.2.2.2.2.2.1,
       Function.update_of_ne h8.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h9.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h10.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.2.2.1,
       fA h11.symm hfr hb.2.2.2.2.2.2.2.2.2.2.2⟩
  let E2 := fun mem env => Base mem env ∧ env rW7 = nsOk
  let E3 := fun mem env => E2 mem env ∧ env rW8 = vStOk
  let E4 := fun mem env => E3 mem env ∧ hasA rT4 dMax mem env ∧ env rA4 = bw - lQ
  -- Wait: note b70 writes rT4 before sVD, and sPLQ already set rA4 = bw - lQ which is preserved
  -- through b68..b70!
  let E4' := fun mem env => E2 mem env ∧ env rW8 = vStOk ∧ env rA4 = bw - lQ ∧ hasA rT4 dMax mem env
  let E4a := fun mem env => E4' mem env ∧ env rA0 = env rInit + (2 * k + cfgBits + 1 + lQ)
  let E4b := fun mem env => E4' mem env ∧ hasA rT5 vDHW mem env
  let E4c := fun mem env => E4b mem env ∧ env rT6 = entBits.getD 2 0
  let E4d := fun mem env => E4c mem env ∧ env rT7 = entBits.getD 3 0
  let E5 := fun mem env => E2 mem env ∧ env rW8 = vStOk ∧ env rA4 = bw - lQ ∧ env rW9 = dhOk
  let Δ66 := 66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000
  let stepAddC := (7 * (k + 2)) * 3200 + 860
  let stepCP := 7 * (k + 2) + (k + 2) * 110 + 340
  let stepLt := (7 * (k + 2)) * 2600 + 370
  let stepEqU := (k + 2) * 1050 + 660
  let stepSH := (7 * (k + 2)) * 15000 + 10000
  have hBnd : s0.mem.length + Δ66 + 2 * stepAddC + 4 * stepCP + stepLt + stepEqU +
      3 * stepSH + 360 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    dsimp only [Δ66, stepAddC, stepCP, stepLt, stepEqU, stepSH]
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have hmEnt : ∀ idx (hidx : idx < 8), idx < entBits.length := fun idx hidx => by
    have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < k + 2); omega
  have hLdSafe : ∀ (j : ℕ) (hj : j < 8) mem env, hasA rT0 entBits mem env →
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).safe cfg witBits mem env ∧
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).eval cfg witBits mem env =
        entBits.getD j 0 := by
    intro j hj mem env ha
    have hjL := hmEnt j hj
    have hjW : j < 2 ^ cfg.W :=
      lt_of_lt_of_le (by omega : j < 32) (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
    have hls := arrOk_loadSafe ha.2 hjL
    have haW : env rT0 + j < 2 ^ cfg.W := by have := ha.2.2.1; omega
    refine ⟨⟨⟨Or.inl rfl, trivial, hjW, haW⟩, hls.1, hls.2.1⟩, ?_⟩
    dsimp only [MiniExpr.eval, miniBinEval]; rw [hls.2.2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjL]; rfl
  have hmEntW : ∀ (j0 j1 : ℕ) (h0 : j0 < 8) (h1 : j1 < 8) mem env, hasA rT0 entBits mem env →
      entBits.getD j0 0 < 2 ^ cfg.W ∧ entBits.getD j1 0 < 2 ^ cfg.W :=
    fun j0 j1 h0 h1 mem env ha =>
      ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j0 h0)] using
          (ha.2.2.2 j0 (hmEnt j0 h0)).2.2,
       by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j1 h1)] using
          (ha.2.2.2 j1 (hmEnt j1 h1)).2.2⟩
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h8W : 8 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0s : ∀ {mem env}, (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h8s : ∀ {mem env}, (MiniExpr.const 8 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  let ΔA := Δ66 + stepAddC + 28 + stepCP + stepLt
  let ΔB := ΔA + 44 + stepEqU
  have hE3F : ∀ {s s' env i v}, 24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 →
      i ≠ rW2 → i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      i ≠ rW7 → i ≠ rW8 → i ≠ rA4 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      (E3 s.mem env ∧ env rA4 = bw - lQ) →
      (E3 s'.mem (Function.update env i v) ∧ Function.update env i v rA4 = bw - lQ) :=
    fun hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hfr hex =>
      ⟨⟨⟨fBase hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hfr hex.1.1.1,
        Function.update_of_ne h12.symm _ _ ▸ hex.1.1.2⟩,
        Function.update_of_ne h13.symm _ _ ▸ hex.1.2⟩,
       Function.update_of_ne h14.symm _ _ ▸ hex.2⟩
  have h70 : MiniStateOk lib (qbCallB offs.offQBAddConstBE rT4 [.var rDLenW, .var rBw, .const 1])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 44 + stepEqU) b69 (fun mem env => E3 mem env ∧ env rA4 = bw - lQ))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC) b70 E4') ((7 * (k + 2)) * 1750 + 2030) := by
    rw [show ΔB + stepAddC =
        (ΔA + 44 + stepEqU) + (7 * (k + 2)) * 3200 + 860 by
      dsimp only [ΔB, ΔA, stepAddC]; ring]
    exact qbStep_addConst (by decide) hSpec.hAddC (by decide) (by decide) (by
        try dsimp only [ΔB, ΔA]
        rw [show ∀ x, x + (7 * (k + 2)) * 3200 + 870 = x + stepAddC + 10 from fun x =>
          by dsimp only [stepAddC]; ring]
        linarith only [hBnd]) hB70_bd
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        exact ⟨trivial, trivial, h1W, by rw [hbwE, hLDL], rfl, by rw [hLDL]; exact hbwLe, h1W,
          (by
            have h_ := hb1.hDLArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
              hb1.hDLLo⟩)
      (fun s s' env oP hfr _ hex hg har => by
        have hf3 := hE3F (i := rT4) (v := oP) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex
        exact ⟨hf3.1.1, hf3.1.2, hf3.2, (by rw [Function.update_self]; exact hg),
          (by rw [Function.update_self]; exact har)⟩)
  have hsVD : MiniStateOk lib (qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.var
    rLQ))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC) b70 E4')
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 32) b70 E4a) 16 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ]
        exact ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, h1W, trivial,
          (by linarith only [hi2])⟩, (by linarith only [hi2])⟩)
      (fun s s' env hfr _ hb1 hex => by
        have hf3 (v : ℕ) := hE3F (i := rA0) (v := v) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hfrB hfr) ⟨⟨hex.1, hex.2.1⟩, hex.2.2.1⟩
        exact ⟨⟨(hf3 _).1.1, (hf3 _).1.2, (hf3 _).2, fA (by decide) (hfrB hfr) hex.2.2.2⟩, by
          rw [Function.update_self, Function.update_of_ne (by decide)]
          dsimp only [MiniExpr.eval, miniBinEval]
          rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ]; ring⟩)
  have hpVD : MiniStateOk lib (qbCall offs.offQBCopyPad rT5
        [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 32) b70 E4a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 32 + stepCP) b70 E4b) ((k + 2) * 65 + 160) := by
    rw [show ΔB + stepAddC + 32 + stepCP =
        (ΔB + stepAddC + 32) + 7 * (k + 2) + (k + 2) * 110 + 340 by
      dsimp only [stepCP]; ring]
    exact qbStep_copyPad (maxCopy := k + 2) (maxDst := 7 * (k + 2)) (xs := ((initW.drop (2 * k +
      cfgBits + 1 + lQ)).take lQ)) (by decide) hSpec.hCopy (by decide) (by decide) (by
        try dsimp only [ΔB, ΔA]
        rw [show ∀ x, x + 7 * (k + 2) + (k + 2) * 110 + 350 = x + stepCP + 10 from fun x =>
          by dsimp only [stepCP]; ring]
        linarith only [hBnd])
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 2 * k + cfgBits + 1 + lQ) (len := lQ)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        rw [← hex.2, hlHE] at hsub
        have hlvd : ((initW.drop (2 * k + cfgBits + 1 + lQ)).take lQ).length = lQ := by
          simp [initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
        exact ⟨trivial, h0s, trivial, trivial, trivial, by rw [hb1.hlQ, hlvd], hex.1.2.2.1, hbwE,
          by rw [hlvd]; exact (Nat.sub_add_cancel hlQbw).le,
          by rw [hlvd]; exact hbwB.1, hbwLe,
          by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_, hbwLe], hsub⟩)
      (fun s s' env oP hfr hb1 hex hg har => by
        have hlvd : ((initW.drop (2 * k + cfgBits + 1 + lQ)).take lQ).length = lQ := by
          simp [initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
        have har' : ArrOk cfg s'.mem oP vDHW := by
          have hp := qbCopyPadSpec_padBE _ bw lQ hlvd hlQbw
          rw [hp] at har; dsimp only [qbCopyPadList] at har
          dsimp only [vDHW, pad]; rw [hlvd]; exact har
        have hf3 := hE3F (i := rT5) (v := oP) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) hfr
          ⟨⟨hex.1.1, hex.1.2.1⟩, hex.1.2.2.1⟩
        exact ⟨⟨hf3.1.1, hf3.1.2, hf3.2, fA (by decide) hfr hex.1.2.2.2⟩,
          (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har')⟩)
  have hlD0 : MiniStateOk lib (qbSet rT6 (.load (.bin .add (.var rT0) (.const 2))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 32 + stepCP) b70 E4b)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 56 + stepCP) b70 E4c) 12 := by
    rw [show ΔB + stepAddC + 56 + stepCP =
        (ΔB + stepAddC + 32 + stepCP) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 2 (by decide) mem env
        hex.1.1.1.2.2.2.2.2.2.2.2.2.2.2).1)
      (fun s s' env hfr _ _ hex => by
        have hf3 (v : ℕ) := hE3F (i := rT6) (v := v) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hfrB hfr) ⟨⟨hex.1.1, hex.1.2.1⟩, hex.1.2.2.1⟩
        exact ⟨⟨⟨(hf3 _).1.1, (hf3 _).1.2, (hf3 _).2, fA (by decide) (hfrB hfr) hex.1.2.2.2⟩,
          fA (by decide) (hfrB hfr) hex.2⟩, by
          rw [Function.update_self]
          exact (hLdSafe 2 (by decide) s.mem env hex.1.1.1.2.2.2.2.2.2.2.2.2.2.2).2⟩)
  have hlD1 : MiniStateOk lib (qbSet rT7 (.load (.bin .add (.var rT0) (.const 3))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 56 + stepCP) b70 E4c)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 80 + stepCP) b70 E4d) 12 := by
    rw [show ΔB + stepAddC + 80 + stepCP =
        (ΔB + stepAddC + 56 + stepCP) + 24 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔB, ΔA]; linarith only [hBnd])
      (fun mem env _ hex => (hLdSafe 3 (by decide) mem env
        hex.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2).1)
      (fun s s' env hfr _ _ hex => by
        have hf3 (v : ℕ) := hE3F (i := rT7) (v := v) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hfrB hfr)
          ⟨⟨hex.1.1.1, hex.1.1.2.1⟩, hex.1.1.2.2.1⟩
        exact ⟨⟨⟨⟨(hf3 _).1.1, (hf3 _).1.2, (hf3 _).2, fA (by decide) (hfrB hfr) hex.1.1.2.2.2⟩,
            fA (by decide) (hfrB hfr) hex.1.2⟩, (by
              rw [Function.update_of_ne (by decide)]; exact hex.2)⟩,
         by rw [Function.update_self]
            exact (hLdSafe 3 (by decide) s.mem env hex.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2).2⟩)
  have h71 : MiniStateOk lib (qbCallB offs.offQBStepHead rW9
        [.var rUDHW, .var rT4, .var rT5, .var rT6, .var rT7, .var rBw, .var rVec0, .var rVec1])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 80 + stepCP) b70 E4d)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔB + stepAddC + 80 + stepCP + stepSH) b71 E5) ((7 * (k + 2)) * 8250 + 12925) := by
    rw [show ΔB + stepAddC + 80 + stepCP + stepSH =
        (ΔB + stepAddC + 80 + stepCP) + (7 * (k + 2)) * 15000 + 10000 by
      dsimp only [stepSH]; ring]
    exact qbStep_stepHead (by decide) hSpec.hSH (by decide) (by decide) (by
        try dsimp only [ΔB, ΔA]
        rw [show ∀ x, x + (7 * (k + 2)) * 15000 + 10010 = x + stepSH + 10 from fun x =>
          by dsimp only [stepSH]; ring]
        linarith only [hBnd]) hB71_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hm23 := hmEntW 2 3 (by decide) (by decide) mem env
          hex.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          by rw [hbwE, hLuDH], by rw [hLuDH, hLdMax], by rw [hLuDH, hLvDH], by rw [hLuDH, hL0],
          by rw [hLuDH, hL1], hex.1.2, hex.2, by rw [hLuDH]; exact hbwLe, hm23.1, hm23.2,
          (by
            have h_ := hb1.hUDArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
          hex.1.1.1.2.2.2.2, hex.1.1.2.2,
          (by have h_ := hb1.hV0Arr; rw [hbwE] at h_; exact h_),
          (by have h_ := hb1.hV1Arr; rw [hbwE] at h_; exact h_),
          hb1.hUDLo, hex.1.1.1.2.2.2.1, hex.1.1.2.1, hb1.hV0Lo, hb1.hV1Lo⟩)
      (fun s s' env hfr _ hex => by
        have hf3 := hE3F (i := rW9) (v := dhOk) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) hfr
          ⟨⟨hex.1.1.1.1, hex.1.1.1.2.1⟩, hex.1.1.1.2.2.1⟩
        exact ⟨hf3.1.1, hf3.1.2, hf3.2, Function.update_self _ _ _⟩)
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (by linarith only [])
    (fun {code_} hxt_ => miniStateOk_seq h70 (miniStateOk_seq hsVD
      (miniStateOk_seq hpVD (miniStateOk_seq hlD0 (miniStateOk_seq hlD1
      (miniStateOk_seq h71 hNext))))) hxt_))
    hext hc hrel hlen hpc hStart hcont
private theorem qbP4B_t0_core {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (b66 : QCircuitBuilder) (entBits : List ℕ) (hdrOk accOk canSt nuClk0 wkVal wwOk mdOk mwOk mkOk
      : ℕ)
    (hLentB : entBits.length = 8 + Nat.clog 2 (k + 2))
    (hBd : ∀ b, qGateInv b66 b → qGateInv b (qb4_s69 k b66 entBits).1 →
      ∀ step, step ≤ 4096 * (k + 2) ^ 3 → 65536 * (k + 2) ^ 3 < 2 ^ cfg.W →
      b.gates.length + step ≤ 8192 * (k + 2) ^ 3 ∧ b.nextWire + step < 2 ^ cfg.W)
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (QBP4B0_del k) (qb4_s69 k b66 entBits).1 (fun mem env =>
          let lQ := Nat.clog 2 (k + 2)
          let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
          ((qb4_base_ex cfg k gatesPtr entBits hdrOk accOk canSt nuClk0 wkVal
            wwOk mdOk mwOk mkOk mem env ∧ env rW7 = (qb4_s69 k b66 entBits).2.1) ∧
            env rW8 = (qb4_s69 k b66 entBits).2.2) ∧ env rA4 = bw - lQ))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbCallB offs.offQBAddConstBE rT4 [.var rVProgW, .var rBw, .const 2],
        qbSet rA4 (.bin .sub (.var rBw) (.var rLQ)),
        qbCall offs.offQBCopyPad rT5 [.var rT0, .const 8, .var rLQ, .var rA4, .var rBw],
        qbCallB offs.offQBLtVecBE rW7 [.var rT5, .var rT4, .var rBw],
        qbSet rA0 (.bin .add (.var rVBase) (.const 1)),
        qbSet rA1 (.bin .add (.var rT0) (.const 8)),
        qbCallB offs.offQBEqVec rW8 [.var rA0, .var rA1, .var rLQ],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000) b66
        (fun mem env =>
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧ ArrOk cfg mem (env rT0) entBits ∧
          env rHdrOk = hdrOk ∧ env rAcceptStepOk = accOk ∧ env rW0 = canSt ∧
          env rT3 = nuClk0 ∧ env rW2 = wkVal ∧
          env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0 ∧
          env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk))
      Post (26100 * (k + 2) + 5400 + tNext) := by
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
  have hbwB := buildQStep_bw_bounds k
  have hlQbw : lQ ≤ bw := hbwB.2.1
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  let vProgW := pad ((initW.drop 0).take lQ)
  let vSt := (initW.drop (2 * k + cfgBits + 1)).take lQ
  let _p_b67 := qBuildAddConstBE b66 vProgW 2
  let b67 := _p_b67.1; let vp2 := _p_b67.2
  let nsSlice := (entBits.drop 8).take lQ
  let _p_b68 := qBuildLtVecBE b67 (pad nsSlice) vp2
  let b68 := _p_b68.1; let nsOk := _p_b68.2
  let _p_b69 := qBuildEqVec b68 vSt nsSlice
  let b69 := _p_b69.1; let vStOk := _p_b69.2
  have hLns : nsSlice.length = lQ := by simp [nsSlice, List.length_take]; omega
  have hLnsW : (pad nsSlice).length = bw := padBE_length bw _ (by rw [hLns]; exact hlQbw)
  have hLvSt : vSt.length = lQ := by
    simp [vSt, initW, List.length_take]; dsimp only [lHalf, cfgBits]; omega
  have hLVP : vProgW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLvp2 : vp2.length = bw := (qBuildAddConstBE_len b66 vProgW 2).trans hLVP
  have hi67 : qGateInv b66 b67 := qBuildAddConstBE_gateInv _ _ _
  have hi68 : qGateInv b67 b68 := qBuildLtVecBE_gateInv _ _ _
  have hi69 : qGateInv b68 b69 := qBuildEqVec_gateInv _ _ _
  have h67to69 := qGateInv_trans hi67 (qGateInv_trans hi68 hi69)
  have hB67_bd : b66.gates.length + 7 * vProgW.length ≤ maxGates ∧
      b66.nextWire + 7 * vProgW.length < 2 ^ cfg.W :=
    hBd b66 (qGateInv_refl _) h67to69 (7 * vProgW.length)
      (by rw [hLVP]; linarith only [qb_k2_le_cube k, hbwLe]) hwBnd
  have hB68_bd : b67.gates.length + 6 * (pad nsSlice).length ≤ maxGates ∧
      b67.nextWire + 6 * (pad nsSlice).length < 2 ^ cfg.W :=
    hBd b67 hi67 (qGateInv_trans hi68 hi69) (6 * (pad nsSlice).length)
      (by rw [hLnsW]; linarith only [qb_k2_le_cube k, hbwLe]) hwBnd
  have hB69_bd : b68.gates.length + 2 * vSt.length ≤ maxGates ∧
      b68.nextWire + 2 * vSt.length < 2 ^ cfg.W :=
    hBd b68 (qGateInv_trans hi67 hi68) hi69 (2 * vSt.length)
      (by rw [hLvSt]; linarith only [qb_k2_le_cube k, hbwB.1]) hwBnd
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base : List ℕ → (Fin 56 → ℕ) → Prop := fun mem env =>
    env rHdrOk = hdrOk ∧ env rAcceptStepOk = accOk ∧
    env rW0 = canSt ∧ env rT3 = nuClk0 ∧ env rW2 = wkVal ∧
    env rT1 = entBits.getD 0 0 ∧ env rT2 = entBits.getD 1 0 ∧
    env rW3 = wwOk ∧ env rW4 = mdOk ∧ env rW5 = mwOk ∧ env rW6 = mkOk ∧ hasA rT0 entBits mem env
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      24 ≤ i.1 → i ≠ rHdrOk → i ≠ rAcceptStepOk → i ≠ rW0 → i ≠ rT3 → i ≠ rW2 →
      i ≠ rT1 → i ≠ rT2 → i ≠ rW3 → i ≠ rW4 → i ≠ rW5 → i ≠ rW6 → i ≠ rT0 →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) :=
    fun _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hfr hb =>
      ⟨Function.update_of_ne h0.symm _ _ ▸ hb.1, Function.update_of_ne h1.symm _ _ ▸ hb.2.1,
       Function.update_of_ne h2.symm _ _ ▸ hb.2.2.1, Function.update_of_ne h3.symm _ _ ▸ hb.2.2.2.1,
       Function.update_of_ne h4.symm _ _ ▸ hb.2.2.2.2.1,
       Function.update_of_ne h5.symm _ _ ▸ hb.2.2.2.2.2.1,
       Function.update_of_ne h6.symm _ _ ▸ hb.2.2.2.2.2.2.1,
       Function.update_of_ne h7.symm _ _ ▸ hb.2.2.2.2.2.2.2.1,
       Function.update_of_ne h8.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h9.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.2.1,
       Function.update_of_ne h10.symm _ _ ▸ hb.2.2.2.2.2.2.2.2.2.2.1,
       fA h11.symm hfr hb.2.2.2.2.2.2.2.2.2.2.2⟩
  let E1 := fun mem env => Base mem env ∧ hasA rT4 vp2 mem env
  let E1a := fun mem env => E1 mem env ∧ env rA4 = bw - lQ
  let E1b := fun mem env => E1 mem env ∧ hasA rT5 (pad nsSlice) mem env
  let E2 := fun mem env => Base mem env ∧ env rW7 = nsOk
  let E2a := fun mem env => E2 mem env ∧ env rA0 = env rInit + (2 * k + cfgBits + 1)
  let E2b := fun mem env => E2a mem env ∧ env rA1 = env rT0 + 8
  let E3 := fun mem env => E2 mem env ∧ env rW8 = vStOk
  let Δ66 := 66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000
  let stepAddC := (7 * (k + 2)) * 3200 + 860
  let stepCP := 7 * (k + 2) + (k + 2) * 110 + 340
  let stepLt := (7 * (k + 2)) * 2600 + 370
  let stepEqU := (k + 2) * 1050 + 660
  let stepSH := (7 * (k + 2)) * 15000 + 10000
  have hBnd : s0.mem.length + Δ66 + 2 * stepAddC + 4 * stepCP + stepLt + stepEqU +
      3 * stepSH + 360 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    dsimp only [Δ66, stepAddC, stepCP, stepLt, stepEqU, stepSH]
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have hmEnt : ∀ idx (hidx : idx < 8), idx < entBits.length := fun idx hidx => by
    have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < k + 2); omega
  have hLdSafe : ∀ (j : ℕ) (hj : j < 8) mem env, hasA rT0 entBits mem env →
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).safe cfg witBits mem env ∧
      (MiniExpr.load (.bin .add (.var rT0) (.const j)) : MiniExpr 56).eval cfg witBits mem env =
        entBits.getD j 0 := by
    intro j hj mem env ha
    have hjL := hmEnt j hj
    have hjW : j < 2 ^ cfg.W :=
      lt_of_lt_of_le (by omega : j < 32) (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
    have hls := arrOk_loadSafe ha.2 hjL
    have haW : env rT0 + j < 2 ^ cfg.W := by have := ha.2.2.1; omega
    refine ⟨⟨⟨Or.inl rfl, trivial, hjW, haW⟩, hls.1, hls.2.1⟩, ?_⟩
    dsimp only [MiniExpr.eval, miniBinEval]; rw [hls.2.2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjL]; rfl
  have hmEntW : ∀ (j0 j1 : ℕ) (h0 : j0 < 8) (h1 : j1 < 8) mem env, hasA rT0 entBits mem env →
      entBits.getD j0 0 < 2 ^ cfg.W ∧ entBits.getD j1 0 < 2 ^ cfg.W :=
    fun j0 j1 h0 h1 mem env ha =>
      ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j0 h0)] using
          (ha.2.2.2 j0 (hmEnt j0 h0)).2.2,
       by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmEnt j1 h1)] using
          (ha.2.2.2 j1 (hmEnt j1 h1)).2.2⟩
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h8W : 8 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0s : ∀ {mem env}, (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h8s : ∀ {mem env}, (MiniExpr.const 8 : MiniExpr 56).safe cfg witBits mem env :=
    fun {_ _} => by
      dsimp only [MiniExpr.safe]; have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_]
  have h67 : MiniStateOk lib (qbCallB offs.offQBAddConstBE rT4 [.var rVProgW, .var rBw, .const 2])
      cfg dataBits witBits (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs Δ66 b66 Base)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ66 + stepAddC) b67 E1) ((7 * (k + 2)) * 1750 + 2030) := by
    rw [show Δ66 + stepAddC =
        Δ66 + (7 * (k + 2)) * 3200 + 860 by
      dsimp only [stepAddC]; ring]
    exact qbStep_addConst (by decide) hSpec.hAddC (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 3200 + 870 = x + stepAddC + 10 from fun x =>
          by dsimp only [stepAddC]; ring]
        linarith only [hBnd]) hB67_bd
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        exact ⟨trivial, trivial, h2W, by rw [hbwE, hLVP], rfl, by rw [hLVP]; exact hbwLe, h2W,
          (by
            have h_ := hb1.hVPArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])),
              hb1.hVPLo⟩)
      (fun s s' env oP hfr _ hex hg har =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex,
         (by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har)⟩)
  have hsPLQ : MiniStateOk lib (qbSet rA4 (.bin .sub (.var rBw) (.var rLQ))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ66 + stepAddC) b67 E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ66 + stepAddC + 28) b67 E1a) 14 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun _ _ _ _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        exact ⟨Or.inr (Or.inl rfl), trivial, trivial, trivial⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hfrB
              hfr) hex.1,
          fA (by decide) (hfrB hfr) hex.2⟩,
         by rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]
            rw [hb1.hbw, hb1.hlQ]⟩)
  have hpNs : MiniStateOk lib (qbCall offs.offQBCopyPad rT5
        [.var rT0, .const 8, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ66 + stepAddC + 28) b67 E1a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ66 + stepAddC + 28 + stepCP) b67 (fun mem env => E1b mem env ∧ env rA4 = bw - lQ))
      ((k + 2) * 65 + 160) := by
    rw [show Δ66 + stepAddC + 28 + stepCP =
        (Δ66 + stepAddC + 28) + 7 * (k + 2) + (k + 2) * 110 + 340 by
      dsimp only [stepCP]; ring]
    exact qbStep_copyPad (maxCopy := k + 2) (maxDst := 7 * (k + 2)) (xs := nsSlice) (by decide)
      hSpec.hCopy (by decide) (by decide) (by
        rw [show ∀ x, x + 7 * (k + 2) + (k + 2) * 110 + 350 = x + stepCP + 10 from fun x =>
          by dsimp only [stepCP]; ring]
        linarith only [hBnd])
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hsub := arrOk_subrange (lo := 8) (len := lQ) (by omega)
          hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2
        exact ⟨trivial, h8s, trivial, trivial, trivial, by rw [hb1.hlQ, hLns], hex.2, hbwE,
          by rw [hLns]; exact (Nat.sub_add_cancel hlQbw).le, by rw [hLns]; exact hbwB.1,
          hbwLe, by have hk_ := qb_k2_le_cube k; linarith only [hwBnd, hk_, hbwLe], hsub⟩)
      (fun s s' env oP hfr hb1 hex hg har => by
        have har' : ArrOk cfg s'.mem oP (pad nsSlice) := by
          have hp := qbCopyPadSpec_padBE nsSlice bw lQ hLns hlQbw
          rw [hp] at har; dsimp only [qbCopyPadList] at har
          dsimp only [pad]; rw [hLns]; exact har
        exact ⟨⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            hfr hex.1.1,
          fA (by decide) hfr hex.1.2⟩,
          ⟨(by rw [Function.update_self]; exact hg), (by rw [Function.update_self]; exact har')⟩⟩,
         (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩)
  have h68 : MiniStateOk lib (qbCallB offs.offQBLtVecBE rW7 [.var rT5, .var rT4, .var rBw])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ66 + stepAddC + 28 + stepCP) b67 (fun mem env => E1b mem env ∧ env rA4 = bw - lQ))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ66 + stepAddC + 28 + stepCP + stepLt) b68
        (fun mem env => E2 mem env ∧ env rA4 = bw - lQ)) ((7 * (k + 2)) * 1400 + 1520) := by
    rw [show Δ66 + stepAddC + 28 + stepCP + stepLt =
        (Δ66 + stepAddC + 28 + stepCP) + (7 * (k + 2)) * 2600 + 370 by
      dsimp only [stepLt]; ring]
    exact qbStep_ltVecBE (by decide) hSpec.hLt (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 2600 + 380 = x + stepLt + 10 from fun x =>
          by dsimp only [stepLt]; ring]
        linarith only [hBnd]) hB68_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hLnsW], by rw [hLnsW, hLvp2],
          by rw [hLnsW]; exact hbwLe, hex.1.2.2, hex.1.1.2.2, hex.1.2.1, hex.1.1.2.1⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1.1.1,
          Function.update_self _ _ _⟩,
         (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩)
  let ΔA := Δ66 + stepAddC + 28 + stepCP + stepLt
  have hsVS : MiniStateOk lib (qbSet rA0 (.bin .add (.var rVBase) (.const
    1))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ66 + stepAddC + 28 + stepCP + stepLt) b68
        (fun mem env => E2 mem env ∧ env rA4 = bw - lQ))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔA + 22) b68 (fun mem env => E2a mem env ∧ env rA4 = bw - lQ)) 11 := by
    rw [show ΔA + 22 =
        (Δ66 + stepAddC + 28 + stepCP + stepLt) + 22 by
      dsimp only [ΔA]]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb1.hInitArr.2.1
        rw [hb1.hlH, hb1.hcfg, hb1.hlQ, List.length_map, List.length_range] at hi2
        rw [hb1.hvB, hb1.huB, hb1.hcfg, hb1.hlQ]
        exact ⟨Or.inl rfl, trivial, h1W, (by linarith only [hi2])⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (hfrB hfr) hex.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩,
         by rw [Function.update_self, Function.update_of_ne (by decide)]
            dsimp only [MiniExpr.eval, miniBinEval, lQ]; rw [hb1.hvB, hb1.huB, hb1.hcfg,
              hb1.hlQ]; ring⟩,
         (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩)
  have hsNS : MiniStateOk lib (qbSet rA1 (.bin .add (.var rT0) (.const 8))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔA + 22) b68 (fun mem env => E2a mem env ∧ env rA4 = bw - lQ))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔA + 44) b68 (fun mem env => E2b mem env ∧ env rA4 = bw - lQ)) 11 := by
    rw [show ΔA + 44 =
        (ΔA + 22) + 22 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost, ΔA]; linarith only [hBnd])
      (fun _ _ _ hex => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have h21 := hex.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact ⟨Or.inl rfl, trivial, h8W, by omega⟩)
      (fun s s' env hfr _ _ hex =>
        ⟨⟨⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (hfrB hfr) hex.1.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩,
         by rw [Function.update_self, Function.update_of_ne (by decide)]; rfl⟩,
         (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩)
  have h69 : MiniStateOk lib (qbCallB offs.offQBEqVec rW8 [.var rA0, .var rA1, .var rLQ])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔA + 44) b68 (fun mem env => E2b mem env ∧ env rA4 = bw - lQ))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (ΔA + 44 + stepEqU) b69 (fun mem env => E3 mem env ∧ env rA4 = bw - lQ))
      ((k + 2) * 600 + 870) := by
    rw [show ΔA + 44 + stepEqU =
        (ΔA + 44) + (k + 2) * 1050 + 660 by
      dsimp only [stepEqU]; ring]
    exact qbStep_eqVec (by decide) hSpec.hEq (by decide) (by decide) (by
        try dsimp only [ΔA]
        rw [show ∀ x, x + (k + 2) * 1050 + 670 = x + stepEqU + 10 from fun x =>
          by dsimp only [stepEqU]; ring]
        linarith only [hBnd]) hB69_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hsubV := arrOk_subrange (lo := 2 * k + cfgBits + 1) (len := lQ)
          (by
            rw [List.length_map, List.length_range, hlHE]
            dsimp only [lHalf, cfgBits]; linarith only []) hb1.hInitArr
        rw [← hex.1.1.2, hlHE] at hsubV
        have hsubN := arrOk_subrange (lo := 8) (len := lQ) (by omega)
          hex.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2
        rw [← hex.1.2] at hsubN
        have hlo0 : gatesPtr + 3 * maxGates ≤ env rA0 := by
          rw [hex.1.1.2]; exact Nat.le_trans hb1.hInitLo (Nat.le_add_right _ _)
        have hlo1 : gatesPtr + 3 * maxGates ≤ env rA1 := by
          rw [hex.1.2]; have := hex.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1; omega
        exact ⟨trivial, trivial, trivial, by rw [hb1.hlQ, hLvSt], by rw [hLvSt, hLns],
          by rw [hLvSt]; exact hbwB.1, hsubV, hsubN, hlo0, hlo1⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            hfr hex.1.1.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.1.1.2)⟩,
         Function.update_self _ _ _⟩,
         (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩)
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi, hex⟩ =>
      let ⟨hle, harr, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := hex
      ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi,
       x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, ⟨hle, harr⟩⟩)
    (fun _ h => h) (by linarith only [])
    (fun {code_} hxt_ => miniStateOk_seq h67 (miniStateOk_seq hsPLQ
      (miniStateOk_seq hpNs (miniStateOk_seq h68 (miniStateOk_seq hsVS
      (miniStateOk_seq hsNS (miniStateOk_seq h69 hNext)))))) hxt_))
    hext hc hrel hlen hpc hStart hcont
theorem qbP4B_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem)
    (kNext : List MiniInstr) (Post : MiniState → Prop) (tNext : ℕ)
    (hNext : MiniStateOk lib kNext cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 856000 * (k + 2) + 86000)
        (QBP4BC_qb k)
        (QBP4BC_ex cfg k gatesPtr))
      Post tNext) :
    MiniStateOk lib
      (qbSeqs [
        qbCallB offs.offQBAddConstBE rT4 [.var rVProgW, .var rBw, .const 2],
        qbSet rA4 (.bin .sub (.var rBw) (.var rLQ)),
        qbCall offs.offQBCopyPad rT5 [.var rT0, .const 8, .var rLQ, .var rA4, .var rBw],
        qbCallB offs.offQBLtVecBE rW7 [.var rT5, .var rT4, .var rBw],
        qbSet rA0 (.bin .add (.var rVBase) (.const 1)),
        qbSet rA1 (.bin .add (.var rT0) (.const 8)),
        qbCallB offs.offQBEqVec rW8 [.var rA0, .var rA1, .var rLQ],
        qbCallB offs.offQBAddConstBE rT4 [.var rDLenW, .var rBw, .const 1],
        qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.var rLQ))),
        qbCall offs.offQBCopyPad rT5 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rT6 (.load (.bin .add (.var rT0) (.const 2))),
        qbSet rT7 (.load (.bin .add (.var rT0) (.const 3))),
        qbCallB offs.offQBStepHead rW9
          [.var rUDHW, .var rT4, .var rT5, .var rT6, .var rT7, .var rBw, .var rVec0, .var rVec1],
        qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 2) (.var
          rLQ)))),
        qbCall offs.offQBCopyPad rT5 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rT6 (.load (.bin .add (.var rT0) (.const 4))),
        qbSet rT7 (.load (.bin .add (.var rT0) (.const 5))),
        qbCallB offs.offQBStepHead rW10
          [.var rUWHW, .var rVecKP1, .var rT5, .var rT6, .var rT7, .var rBw,
           .var rVec0, .var rVec1],
        qbSet rA0 (.bin .add (.var rVBase) (.bin .add (.const 1) (.bin .mul (.const 3) (.var
          rLQ)))),
        qbCall offs.offQBCopyPad rT5 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rT6 (.load (.bin .add (.var rT0) (.const 6))),
        qbSet rT7 (.load (.bin .add (.var rT0) (.const 7))),
        qbCallB offs.offQBStepHead rW11
          [.var rUKHW, .var rVecK, .var rT5, .var rT6, .var rT7, .var rBw, .var rVec0, .var rVec1],
        kNext])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (66576 * (k + 2) ^ 3 + 988000 * (k + 2) ^ 2 + 476000 * (k + 2) + 51000)
        (QBP4AB_qb k) (QBP4AB_ex cfg k gatesPtr))
      Post (212000 * (k + 2) + 47000 + tNext) := by
  let s66 := qb4_s66 k
  let s69 := qb4_b69 k
  let s71 := qb4_b71 k
  let s72 := qb4_b72 k
  let p2 := qbP2Pure k
  let p3 := qbP3Pure k p2.1 p2.2.2.2.2.2.1 p2.2.2.2.2.2.2
  have h01 := qb4_h66_69 k s66.1 s66.2.1
  have h12 := qb4_h69_71 k s69.1 s66.2.1
  have h23 := qb4_h71_72 k s71.1 s66.2.1
  have h34 := qb4_h72_73 k s72.1 s66.2.1
  intro code hext
  refine miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) ?_
    (qbP4B_t0_core offs s66.1 s66.2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1
      p3.2.1 s66.2.2.1 s66.2.2.2.1 s66.2.2.2.2.1 s66.2.2.2.2.2
      (qb4_lentB k) (fun b hb1 hb2 st hst hw => qb4_bdOf k hw b hb1
        (qGateInv_trans hb2 (qGateInv_trans h12 (qGateInv_trans h23 h34))) st hst)
      hSpec hMem _ Post _
      (qbP4B_t1_core offs s69.1 s66.2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1
        p3.2.1 s66.2.2.1 s66.2.2.2.1 s66.2.2.2.2.1 s66.2.2.2.2.2 s69.2.1 s69.2.2
        (qb4_lentB k) (fun b hb1 hb2 st hst hw => qb4_bdOf k hw b
          (qGateInv_trans h01 hb1) (qGateInv_trans hb2 (qGateInv_trans h23 h34)) st hst)
        hSpec hMem _ Post _
        (qbP4B_t2_core offs s71.1 s66.2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1
          p3.2.1 s66.2.2.1 s66.2.2.2.1 s66.2.2.2.2.1 s66.2.2.2.2.2 s69.2.1 s69.2.2 s71.2
          (qb4_lentB k) (fun st hst hw => qb4_bdOf k hw _
            (qGateInv_trans h01 h12) (qGateInv_trans h23 h34) st hst)
          hSpec hMem _ Post _
          (qbP4B_t3_core offs s72.1 s66.2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1
            p3.2.1 s66.2.2.1 s66.2.2.2.1 s66.2.2.2.2.1 s66.2.2.2.2.2
            s69.2.1 s69.2.2 s71.2 s72.2
            (qb4_lentB k) (fun st hst hw => qb4_bdOf k hw _
              (qGateInv_trans h01 (qGateInv_trans h12 h23)) h34 st hst)
            hSpec hMem kNext Post tNext hNext)))) hext
  omega
end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
