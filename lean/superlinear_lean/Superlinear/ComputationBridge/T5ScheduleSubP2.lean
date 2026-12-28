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

public import Superlinear.ComputationBridge.T5ScheduleSubP2b

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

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

private theorem qbP2C_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [
        qbCallB offs.offQBLtVecBE rT1 [.var rT0, .var rVProgW, .var rBw],
        qbSet rT2 (.load (.var rUBase)),
        qbG offs.offQBGate rT2 (.var rT2) (.var rT2) 3,
        qbSet rT4 (.load (.var rVBase)),
        qbG offs.offQBGate rT4 (.var rT4) (.var rT4) 3,
        qbAndFold offs.offQBGate rW0 [rT2, rT4, rT1]])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 166000 * (k + 2) + 19000)
        (QBP2BC_qb k) (QBP2BC_ex cfg k gatesPtr))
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
      (10000 * (k + 2) + 3000) := by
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
  let vProgW := pad ((initW.drop 0).take lQ)
  let uStW := pad ((initW.drop (2 * k + 1)).take lQ)
  let s12 := qb2_st12 k
  let hdrOk := s12.2.1; let hdrW := s12.2.2
  let s16 := qb2_step16 k s12.1
  let b16 := s16.1; let nuClk0 := s16.2.1; let acceptStepOk := s16.2.2
  let uHalt := initW.getD (2 * k) 0
  let vHalt := initW.getD (2 * k + cfgBits) 0
  let _p_b17 := qBuildLtVecBE b16 uStW vProgW
  let b17 := _p_b17.1; let uStLtV := _p_b17.2
  let _p_b18 := qBuildGateMask b17 uHalt uHalt 3
  let b18 := _p_b18.1; let nuHalt := _p_b18.2
  let _p_b19 := qBuildGateMask b18 vHalt vHalt 3
  let b19 := _p_b19.1; let nvHalt := _p_b19.2
  let _p_b20 := qFoldListPure b19 [nuHalt, nvHalt, uStLtV] 8 1
  let b20 := _p_b20.1; let canStep := _p_b20.2
  have hbwB := buildQStep_bw_bounds k
  have hbwLe : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hLuStW : uStW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have hLvPrW : vProgW.length = bw := padBE_length bw _ (by simp [initW, List.length_take]; omega)
  have h016 : qGateInv ⟨2 + lHalf, []⟩ b16 := qb2_h0_16 k
  have hi17 : qGateInv b16 b17 := qBuildLtVecBE_gateInv _ _ _
  have hi18 : qGateInv b17 b18 := qBuildGateMask_gateInv _ _ _ _
  have hi19 : qGateInv b18 b19 := qBuildGateMask_gateInv _ _ _ _
  have hi20 : qGateInv b19 b20 := qFoldListPure_gateInv _ _ _ _
  have hBdOf : ∀ b, qGateInv b16 b → qGateInv b b20 → ∀ step, step ≤ 4096 * (k + 2) ^ 3 →
      b.gates.length + step ≤ maxGates ∧ b.nextWire + step < 2 ^ cfg.W := by
    intro b h1 h2 step hst
    have hpb := qbPhases_bounds k
    have hb20_p2 : b20 = (qbP2Pure k).1 := rfl
    exact qb_stepBd rfl hwBnd (qGateInv_trans h016 h1)
      (qGateInv_trans h2 (hb20_p2 ▸ qGateInv_trans hpb.2.1 hpb.2.2.1)) hst
  have hB17_bd : b16.gates.length + 6 * uStW.length ≤ maxGates ∧
      b16.nextWire + 6 * uStW.length < 2 ^ cfg.W :=
    hBdOf b16 (qGateInv_refl _) (qGateInv_trans hi17 (qGateInv_trans hi18
      (qGateInv_trans hi19 hi20))) (6 * uStW.length)
      (by
        rw [hLuStW]
        linarith only [qb_k2_le_cube k, hbwLe])
  have hB18_bd : b17.gates.length + 1 ≤ maxGates ∧ b17.nextWire + 1 < 2 ^ cfg.W :=
    hBdOf b17 hi17 (qGateInv_trans hi18 (qGateInv_trans hi19 hi20)) 1
      (by
        linarith only [qb_k2_le_cube k, hbwLe])
  have hB19_bd : b18.gates.length + 1 ≤ maxGates ∧ b18.nextWire + 1 < 2 ^ cfg.W :=
    hBdOf b18 (qGateInv_trans hi17 hi18) (qGateInv_trans hi19 hi20) 1
      (by linarith only [qb_k2_le_cube k])
  have hB20_bd : b19.gates.length + 3 ≤ maxGates ∧ b19.nextWire + 3 < 2 ^ cfg.W :=
    hBdOf b19 (qGateInv_trans hi17 (qGateInv_trans hi18 hi19)) hi20 3
      (by linarith only [qb_k2_le_cube k])
  let hasA := fun (r : Fin 56) (xs : List ℕ) mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) xs
  let fA : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i r : Fin 56} {v : ℕ} {xs : List ℕ},
      r ≠ i → MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      hasA r xs s.mem env → hasA r xs s'.mem (Function.update env i v) := fun hne hfr ha => by
    dsimp only [hasA]; rw [Function.update_of_ne hne]
    exact ⟨ha.1, qbArr_frameB hfr hfp hb2 ha.1 ha.2⟩
  let Base := fun mem env => hasA rT0 uStW mem env ∧ hasA rHdrW hdrW mem env ∧
    env rHdrOk = hdrOk ∧ env rT3 = nuClk0 ∧ env rAcceptStepOk = acceptStepOk
  let fBase : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {v : ℕ},
      i ≠ rT0 → i ≠ rHdrW → i ≠ rHdrOk → i ≠ rT3 → i ≠ rAcceptStepOk →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      Base s.mem env → Base s'.mem (Function.update env i v) := fun h0 h1 h2 h3 h4 hfr hb =>
    ⟨fA h0.symm hfr hb.1, fA h1.symm hfr hb.2.1, Function.update_of_ne h2.symm _ _ ▸ hb.2.2.1,
     Function.update_of_ne h3.symm _ _ ▸ hb.2.2.2.1, Function.update_of_ne h4.symm _ _ ▸ hb.2.2.2.2⟩
  let E1 := fun mem env => Base mem env ∧ env rT1 = uStLtV
  let E1a := fun mem env => E1 mem env ∧ env rT2 = uHalt
  let E2 := fun mem env => E1 mem env ∧ env rT2 = nuHalt
  let E2a := fun mem env => E2 mem env ∧ env rT4 = vHalt
  let E3 := fun mem env => E2 mem env ∧ env rT4 = nvHalt
  let Δ16 := 24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 166000 * (k + 2) + 19000
  let stepLt := (7 * (k + 2)) * 2600 + 370
  have hBnd : s0.mem.length + Δ16 + stepLt + 20 + 420 + 20 + 420 + 20 + 3 * 420 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; dsimp only [Δ16, stepLt]
    linarith only [qb_k2_le_cube k, qb_sq_le_cube k, hMem]
  have hfrB : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' := fun h =>
    ⟨h.1, fun a ha hna hne => h.2 a ha (fun hf => hna (Or.inr hf)) hne⟩
  have h17 : MiniStateOk lib (qbCallB offs.offQBLtVecBE rT1 [.var rT0, .var rVProgW, .var rBw])
      cfg dataBits witBits (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs Δ16 b16 Base)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt) b17 E1) ((7 * (k + 2)) * 1400 + 1520) := by
    rw [show Δ16 + stepLt =
        Δ16 + (7 * (k + 2)) * 2600 + 370 by
      dsimp only [stepLt]; ring]
    exact qbStep_ltVecBE (by decide) hSpec.hLt (by decide) (by decide) (by
        rw [show ∀ x, x + (7 * (k + 2)) * 2600 + 380 = x + stepLt + 10 from fun x =>
          by dsimp only [stepLt]; ring]
        linarith only [hBnd]) hB17_bd
      (fun mem env hb1 hex => by
        dsimp only [MiniExpr.eval]
        have hbwE : env rBw = bw := by rw [hb1.hbw, hb1.hlQ]
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        exact ⟨trivial, trivial, trivial, by rw [hbwE, hLuStW], by rw [hLuStW, hLvPrW],
          by rw [hLuStW]; exact hbwLe, hex.1.2,
          (by
            have h_ := hb1.hVPArr; rw [hbwE, hb1.hlQ, hlHE] at h_
            exact qb_arr_init_pad h_ (by dsimp only [lHalf, cfgBits]; linarith only [])), hex.1.1,
              hb1.hVPLo⟩)
      (fun s s' env hfr _ hex =>
        ⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex,
          Function.update_self _ _ _⟩)
  have hsUH : MiniStateOk lib (qbSet rT2 (.load (.var rUBase))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt) b17 E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt + 20) b17 E1a) 10 :=
    qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hls := arrOk_loadSafe hb1.hInitArr (idx := 2 * k)
          (by simp [hlHE]; dsimp only [lHalf, cfgBits]; linarith only [])
        dsimp only [MiniExpr.safe, MiniExpr.eval]; rw [hb1.huB]; exact ⟨trivial, hls.1, hls.2.1⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) (hfrB hfr) hex.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩, by
          have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
          have hls := arrOk_loadSafe hb1.hInitArr (idx := 2 * k)
            (by simp [hlHE]; dsimp only [lHalf, cfgBits]; linarith only [])
          rw [Function.update_self]; dsimp only [MiniExpr.eval]; rw [hb1.huB, hls.2.2]
          simp [uHalt, initW, List.getD_eq_getElem?_getD,
            show 2 * k < lHalf by dsimp only [lHalf, cfgBits]; linarith only []]⟩)
  have h18 : MiniStateOk lib (qbG offs.offQBGate rT2 (.var rT2) (.var rT2) 3)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt + 20) b17 E1a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt + 430) b18 E2) 220 := by
    rw [show Δ16 + stepLt + 430 =
        (Δ16 + stepLt + 20) + 410 by
      ring]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by linarith only [hBnd]) hB18_bd
      (fun _ _ _ hex => ⟨hex.2, hex.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩, Function.update_self _ _ _⟩)
  have hsVH : MiniStateOk lib (qbSet rT4 (.load (.var rVBase))) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt + 430) b18 E2)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt + 450) b18 E2a) 10 := by
    rw [show Δ16 + stepLt + 450 =
        (Δ16 + stepLt + 430) + 20 by
      ring]
    exact qbStep_setVar (by decide) (by decide) (by decide)
      (by dsimp only [MiniExpr.memCost]; linarith only [hBnd])
      (fun mem env hb1 _ => by
        have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
        have hcfgE : env rCfgBits = cfgBits := by rw [hb1.hcfg, hb1.hlQ]
        have hls := arrOk_loadSafe hb1.hInitArr (idx := 2 * k + cfgBits)
          (by simp [hlHE]; dsimp only [lHalf, cfgBits]; linarith only [])
        dsimp only [MiniExpr.safe, MiniExpr.eval]; rw [hb1.hvB, hb1.huB, hcfgE, Nat.add_assoc]
        exact ⟨trivial, hls.1, hls.2.1⟩)
      (fun s s' env hfr _ hb1 hex =>
        ⟨⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide)
            (hfrB hfr) hex.1.1,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩, by
          have hlHE : env rLHalf = lHalf := by rw [hb1.hlH, hb1.hcfg, hb1.hlQ]
          have hcfgE : env rCfgBits = cfgBits := by rw [hb1.hcfg, hb1.hlQ]
          have hls := arrOk_loadSafe hb1.hInitArr (idx := 2 * k + cfgBits)
            (by simp [hlHE]; dsimp only [lHalf, cfgBits]; linarith only [])
          rw [Function.update_self]; dsimp only [MiniExpr.eval]
          rw [hb1.hvB, hb1.huB, hcfgE, show env rInit + 2 * k + cfgBits =
            env rInit + (2 * k + cfgBits) by omega, hls.2.2]
          simp [vHalt, initW, List.getD_eq_getElem?_getD,
            show 2 * k + cfgBits < lHalf by dsimp only [lHalf, cfgBits]; linarith only []]⟩)
  have h19 : MiniStateOk lib (qbG offs.offQBGate rT4 (.var rT4) (.var rT4) 3)
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt + 450) b18 E2a)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt + 860) b19 E3) 220 := by
    rw [show Δ16 + stepLt + 860 =
        (Δ16 + stepLt + 450) + 410 by
      ring]
    exact qbStep_gateVar (by decide) hSpec.hGate (by decide) (by linarith only [hBnd]) hB19_bd
      (fun _ _ _ hex => ⟨hex.2, hex.2⟩)
      (fun s s' env hfr _ hex =>
        ⟨⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1.1.1,
           (by rw [Function.update_of_ne (by decide)]; exact hex.1.1.2)⟩,
          (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩, Function.update_self _ _ _⟩)
  have h20 : MiniStateOk lib (qbAndFold offs.offQBGate rW0 [rT2, rT4, rT1]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (Δ16 + stepLt + 860) b19 E3)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs (24576 * (k + 2) ^ 3 + 200000 * (k + 2) ^ 2 + 185500 * (k + 2) + 22000)
        (qbP2Pure k).1
        (fun mem env =>
          let p2 := qbP2Pure k
          gatesPtr + 3 * maxGates ≤ env rT0 ∧ ArrOk cfg mem (env rT0) p2.2.2.2.2.2.2 ∧
          gatesPtr + 3 * maxGates ≤ env rHdrW ∧
            ArrOk cfg mem (env rHdrW) p2.2.2.2.2.2.1 ∧
          env rHdrOk = p2.2.1 ∧ env rAcceptStepOk = p2.2.2.1 ∧ env rW0 = p2.2.2.2.1 ∧
          env rT3 = p2.2.2.2.2.1))
      (6 + 3 * 220) :=
    qb_mono_del (Δ1 := Δ16 + stepLt + 860 + 12 + 3 * 410)
      (E1 := fun mem env => E3 mem env ∧ env rW0 =
        (qFoldListPure b19 [nuHalt, nvHalt, uStLtV] 8 1).2)
      (by dsimp only [Δ16, stepLt]
          nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
      (fun _ _ hex =>
        let e3 := hex.1; let e2 := e3.1; let e1 := e2.1; let b := e1.1
        ⟨b.1.1, b.1.2, b.2.1.1, b.2.1.2, b.2.2.1, b.2.2.2.2, hex.2, b.2.2.2.1⟩)
      (qbStep_andFoldEnv (by decide) [rT2, rT4, rT1] (by decide) hSpec.hGate (by
          try dsimp only [List.length_cons, List.length_nil]
          linarith only [hBnd])
          hB20_bd rfl
          (fun _ env _ hex => by
            dsimp only [List.map]
            rw [hex.1.2, hex.2, hex.1.1.2])
          (fun s s' env _ hfr _ hex =>
            ⟨⟨⟨fBase (by decide) (by decide) (by decide) (by decide) (by decide) hfr hex.1.1.1,
               (by rw [Function.update_of_ne (by decide)]; exact hex.1.1.2)⟩,
              (by rw [Function.update_of_ne (by decide)]; exact hex.1.2)⟩,
             (by rw [Function.update_of_ne (by decide)]; exact hex.2)⟩))
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun s ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi, hex⟩ =>
      ⟨Mut, env, hO, hBM, hmf, hbm, hb1, hs0, hfp', hb2', hgi,
       ⟨hex.1, hex.2.1⟩, ⟨hex.2.2.1, hex.2.2.2.1⟩,
       hex.2.2.2.2.1, hex.2.2.2.2.2.1, hex.2.2.2.2.2.2⟩) (fun _ h => h)
         (by nlinarith only [qb_k2_le_cube k, qb_sq_le_cube k])
    (fun {code_} hxt_ => miniStateOk_seq h17 (miniStateOk_seq hsUH (miniStateOk_seq h18
      (miniStateOk_seq hsVH (miniStateOk_seq h19 h20)))) hxt_))
    hext hc hrel hlen hpc hStart hcont
attribute [local irreducible] qbP2Pure qbP3Pure qbP4Pure qBuildConstVecBE
  QBP2AB_qb QBP2AB_ex QBP2BC_qb QBP2BC_ex in
theorem qbP2_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib (qbP2Body offs) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 5500 * (k + 2) + 4600)
        ⟨2 + (2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1))), []⟩
        (fun mem env =>
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
          ArrOk cfg mem (env rT0)
            (qbCopyPadList
              ((((List.range (env rLHalf)).map (2 + ·)).drop (2 * k + 1)).take (env rLQ))
              (env rBw) (env rLQ))))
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
      (110000 * (k + 2) ^ 2 + 142000 * (k + 2) + 29500) :=
  miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (by linarith only [])
    (qbP2A_execOk offs hSpec hMem _ _ _
      (qbP2B_execOk offs hSpec hMem _ _ _ (qbP2C_execOk offs hSpec hMem)))

end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
