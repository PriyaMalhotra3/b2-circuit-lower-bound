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

public import Superlinear.ComputationBridge.T5SchedulePart4b

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

theorem miniFrameOk_env_lt {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {s : MiniState} {fp K : ℕ} {env : Fin K → ℕ}
    {stk vs cs : List ℕ}
    (hf : MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs) (r : Fin K) :
    env r < 2 ^ cfg.W :=
  hf.1.hMemLt (env r) (List.mem_of_getElem? (hf.2.2.2 r))

theorem qbStep_gateVar {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ : ℕ}
    {qb : QCircuitBuilder} {iOut r1 r2 : Fin 56} (hi : 24 ≤ iOut.1)
    {w1 w2 mask : ℕ}
    (hG : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hMask : mask < 16)
    (hMax : s0.mem.length + Δ + 420 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 1 ≤ maxGates ∧ qb.nextWire + 1 < 2 ^ cfg.W)
    {Extra1 Extra2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → Extra1 mem env →
      env r1 = w1 ∧ env r2 = w2)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 56))
        s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env →
      Extra1 s.mem env →
      Extra2 s'.mem (Function.update env iOut (qBuildGateMask qb w1 w2 mask).2)) :
    MiniStateOk lib (qbG qbGateOff iOut (.var r1) (.var r2) mask) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb Extra1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs (Δ + 410)
        (qBuildGateMask qb w1 w2 mask).1 Extra2) 220 := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  have hw1W := miniFrameOk_env_lt hmf.1 r1
  have hw2W := miniFrameOk_env_lt hmf.1 r2
  have hp := hPre ms.mem env hb1 hex
  exact qbStep_gate (w1 := w1) (w2 := w2) (mask := mask) hi hG
    (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost]) hMask
    hMax hBd
    (fun mem env' hb' hex' => by
      have hp' := hPre mem env' hb' hex'
      exact ⟨trivial, trivial, hp'.1, hp'.2, by omega, by omega⟩)
    hPost hext hc hrel hlen hpc ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩
    hcont

def qbCopyPadList (xs : List ℕ) (bw lQ : ℕ) : List ℕ :=
  List.replicate (bw - lQ) 0 ++ xs

theorem qbCopyPadSpec_padBE (xs : List ℕ) (bw lQ : ℕ) (hl : xs.length = lQ) (hb : lQ ≤ bw) :
    qbCopyPadSpec xs (bw - lQ) bw = qbCopyPadList xs bw lQ := by
  dsimp only [qbCopyPadSpec, qbCopyPadList]
  have hz : bw - (bw - lQ) - xs.length = 0 := by omega
  rw [hz, List.replicate_zero, List.append_nil]

def QBState0Ex (cfg : MiniCfg) (OuterMut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp k bPtr gatesPtr maxGates : ℕ) (s0 : MiniState) (vs cs : List ℕ) (Δ : ℕ)
    (Extra : List ℕ → (Fin 56 → ℕ) → Prop) (s : MiniState) : Prop :=
  ∃ Mut env,
    (∀ a, OuterMut a → Mut a) ∧
    (∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + env rLHalf, []⟩ ∧
    QBBase0 cfg s.mem k bPtr gatesPtr maxGates env ∧
    s0.mem.length ≤ bPtr ∧ fp + 56 ≤ bPtr ∧ bPtr + 2 ≤ gatesPtr ∧
    Extra s.mem env

private theorem qb0_setVar {lib : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ extraM timeB : ℕ}
    {i : Fin 56} (hi : 12 ≤ i.1) (hiU : i ≠ rUBase) (hiV : i ≠ rVBase) {e : MiniExpr 56}
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hM : e.memCost + 10 ≤ extraM) (hT : e.timeCost + 5 ≤ timeB)
    (hMax : s0.mem.length + Δ + e.memCost + 14 ≤ cfg.maxMem)
    (hPre : ∀ mem env, QBBase0 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      e.safe cfg witBits mem env)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      QBBase0 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      E2 s'.mem (Function.update env i (e.eval cfg witBits s.mem env))) :
    MiniStateOk lib (qbSet i e) cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ E1)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + extraM) E2) timeB := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb0, hs0b, hfp, hb2, hex⟩ hcont
  have hStep : MiniStateOk lib (seqMini (e.compile 0) (setLocalProg 0 i.1)) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + env rLHalf, []⟩ ∧
        QBBase0 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + extraM) E2) (e.timeCost + 5) :=
    mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut)
    (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := i) (e := e)
    (P := fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + env rLHalf, []⟩ ∧
      QBBase0 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env)
    (envOf := readEnv fp 56) (Δ := Δ)
    (Q := QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + extraM) E2)
    (fun s ⟨hf, hbmS, hb0S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have := hf.2.2
      exact ⟨hf, hPre s.mem env hb0S hexS, by omega⟩)
    (fun s s' ⟨hf, hbmS, hb0S, hexS⟩ hf' hfr => by
      rw [miniFrameOk_readEnv_eq hf.1] at hf'
      have huLH : Function.update env i (e.eval cfg witBits s.mem env) rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      refine ⟨Mut, Function.update env i (e.eval cfg witBits s.mem env), hOut, hBM,
        ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, ?_, ?_, hs0b, hfp, hb2,
        hPost s s' env hfr hb0S hexS⟩
      · rw [huLH]; exact builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmS
      · have hu1 : ∀ r : Fin 56, r.1 < 12 →
            Function.update env i (e.eval cfg witBits s.mem env) r = env r := fun r hr =>
          Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega) _ _
        have hbF := qbBase0_frame hfr (fun a ha => by omega) hb0S
        refine ⟨by rw [hu1 rK (by decide)]; exact hbF.hk,
          by rw [hu1 rLQ (by decide)]; exact hbF.hlQ,
          by rw [hu1 rCfgBits (by decide), hu1 rLQ (by decide)]; exact hbF.hcfg,
          by rw [huLH, hu1 rCfgBits (by decide)]; exact hbF.hlH,
          by rw [hu1 rBw (by decide), hu1 rLQ (by decide)]; exact hbF.hbw,
          by rw [hu1 rMaxG (by decide)]; exact hbF.hmax,
          by rw [hu1 rBPtr (by decide)]; exact hbF.hb,
          by rw [hu1 rGPtr (by decide)]; exact hbF.hg,
          by rw [Function.update_of_ne hiU.symm, hu1 rInit (by decide)]; exact hbF.huB,
          by rw [Function.update_of_ne hiV.symm, Function.update_of_ne hiU.symm,
            hu1 rCfgBits (by decide)]; exact hbF.hvB,
          hbF.hwBnd, hbF.hbDisj,
          by rw [hu1 rInit (by decide)]; exact hbF.hInitLo,
          by rw [hu1 rWtHi (by decide)]; exact hbF.hWtHLo,
          by rw [hu1 rWtLo (by decide)]; exact hbF.hWtLLo,
          by rw [hu1 rCfgSink (by decide)]; exact hbF.hSinkLo,
          by rw [hu1 rInit (by decide), huLH]; exact hbF.hInitArr,
          by rw [hu1 rWtHi (by decide), hu1 rLQ (by decide)]; exact hbF.hWtHArr,
          by rw [hu1 rWtLo (by decide), hu1 rLQ (by decide)]; exact hbF.hWtLArr,
          by rw [hu1 rCfgSink (by decide), hu1 rCfgBits (by decide)]; exact hbF.hSinkArr⟩)
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hT hStep)
    hext hc hrel hlen hpc ⟨hmf, hbm, hb0, hex⟩ hcont

private theorem qb0_constBE {lib : List MiniInstr} {qbConstBEOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ Δ' maxLen : ℕ}
    {iOut : Fin 56} (hi : 12 ≤ iOut.1) (hiU : iOut ≠ rUBase) (hiV : iOut ≠ rVBase)
    {valE : MiniExpr 56} {val : ℕ}
    (hConst : MiniSubSpec qbConstBECode lib qbConstBEOff cfg dataBits witBits
      (fun _ a => QBConstBEPre cfg a) (fun m0 a m' r' => QBConstBEPost cfg m0 m' a r')
      (fun a => qbConstBEMem (a.getD 0 0)) (fun a => qbConstBETime (a.getD 0 0)))
    (hAM : argsMemCost [.var rBw, valE] ≤ 16)
    (hAT : argsTimeCost [.var rBw, valE] ≤ 8)
    (hBw : max (2 * Nat.clog 2 (k + 2) + 4)
      (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4)) ≤ maxLen)
    (hMax : s0.mem.length + Δ + maxLen * 100 + 275 ≤ cfg.maxMem)
    (hΔ : Δ + maxLen * 100 + 265 = Δ')
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase0 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      valE.safe cfg witBits mem env ∧ valE.eval cfg witBits mem env = val ∧ val < 2 ^ cfg.W)
    (hPost : ∀ s s' env outPtr,
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      QBBase0 cfg s.mem k bPtr gatesPtr maxGates env →
      E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ outPtr →
      ArrOk cfg s'.mem outPtr (qBuildConstVecBE (env rBw) val) →
      E2 s'.mem (Function.update env iOut outPtr)) :
    MiniStateOk lib (qbCall qbConstBEOff iOut [.var rBw, valE]) cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ E1)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ' E2)
      (maxLen * 60 + 135) := by
  subst Δ'
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb0, hs0b, hfp, hb2, hex⟩ hcont
  have hbwW := miniFrameOk_env_lt hmf.1 rBw
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callConstBE hConst hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (lenE := .var rBw) (valE := valE) (P := fun s =>
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + env rLHalf, []⟩ ∧
      QBBase0 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env)
    (envOf := readEnv fp 56) (Δ := Δ) (maxLen := maxLen)
    (Q := QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxLen * 100 + 265) E2)
    (fun s ⟨hf, hbmS, hb0S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb0S hexS
      have hmS := hf.2.2
      have hbwL : env rBw ≤ maxLen := by
        rw [hb0S.hbw, hb0S.hlQ]; exact hBw
      have hbwW' : env rBw < 2 ^ cfg.W := miniFrameOk_env_lt hf.1 rBw
      refine ⟨hf, trivial, hp.1, hbwL, hbwW', by rw [hp.2.1]; exact hp.2.2, by omega⟩)
    (fun s s' outPtr ⟨hf, hbmS, hb0S, hexS⟩ hf' hfr hsle harr => by
      rw [miniFrameOk_readEnv_eq hf.1] at hf' harr
      have hp := hPre s.mem env hb0S hexS
      dsimp only [MiniExpr.eval] at harr; rw [hp.2.1] at harr
      have huLH : Function.update env iOut outPtr rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      have hbm' := builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmS
      have hgOut : gatesPtr + 3 * maxGates ≤ outPtr := le_trans hbmS.2.2.2.2.1 hsle
      refine ⟨Mut, Function.update env iOut outPtr, hOut, hBM, hf', by rw [huLH]; exact hbm',
        ?_, hs0b, hfp, hb2, hPost s s' env outPtr hfr hb0S hexS hgOut harr⟩
      have hu1 : ∀ r : Fin 56, r.1 < 12 → Function.update env iOut outPtr r = env r := fun r hr =>
        Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega) _ _
      have hbF := qbBase0_frame hfr (fun a ha => by omega) hb0S
      refine ⟨by rw [hu1 rK (by decide)]; exact hbF.hk,
        by rw [hu1 rLQ (by decide)]; exact hbF.hlQ,
        by rw [hu1 rCfgBits (by decide), hu1 rLQ (by decide)]; exact hbF.hcfg,
        by rw [huLH, hu1 rCfgBits (by decide)]; exact hbF.hlH,
        by rw [hu1 rBw (by decide), hu1 rLQ (by decide)]; exact hbF.hbw,
        by rw [hu1 rMaxG (by decide)]; exact hbF.hmax,
        by rw [hu1 rBPtr (by decide)]; exact hbF.hb,
        by rw [hu1 rGPtr (by decide)]; exact hbF.hg,
        by rw [Function.update_of_ne hiU.symm, hu1 rInit (by decide)]; exact hbF.huB,
        by rw [Function.update_of_ne hiV.symm, Function.update_of_ne hiU.symm,
          hu1 rCfgBits (by decide)]; exact hbF.hvB,
        hbF.hwBnd, hbF.hbDisj,
        by rw [hu1 rInit (by decide)]; exact hbF.hInitLo,
        by rw [hu1 rWtHi (by decide)]; exact hbF.hWtHLo,
        by rw [hu1 rWtLo (by decide)]; exact hbF.hWtLLo,
        by rw [hu1 rCfgSink (by decide)]; exact hbF.hSinkLo,
        by rw [hu1 rInit (by decide), huLH]; exact hbF.hInitArr,
        by rw [hu1 rWtHi (by decide), hu1 rLQ (by decide)]; exact hbF.hWtHArr,
        by rw [hu1 rWtLo (by decide), hu1 rLQ (by decide)]; exact hbF.hWtLArr,
        by rw [hu1 rCfgSink (by decide), hu1 rCfgBits (by decide)]; exact hbF.hSinkArr⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb0, hex⟩ hcont

private theorem qb0_copyPad {lib : List MiniInstr} {qbCopyPadOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {Δ Δ' maxCopy maxDst : ℕ} {iOut srcR padR : Fin 56}
    (hi : 12 ≤ iOut.1) (hiU : iOut ≠ rUBase) (hiV : iOut ≠ rVBase)
    (hCopy : MiniSubSpec qbCopyPadCode lib qbCopyPadOff cfg dataBits witBits
      (QBCopyPadPre cfg) (fun m0 a m' r' => QBCopyPadPost cfg m0 m' a r')
      (fun a => qbCopyPadMem (a.getD 2 0) (a.getD 4 0))
      (fun a => qbCopyPadTime (a.getD 2 0)))
    (hMax : s0.mem.length + Δ + maxDst + maxCopy * 110 + 350 ≤ cfg.maxMem)
    (hΔ : Δ + maxDst + maxCopy * 110 + 340 = Δ')
    {xs : List ℕ} {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase0 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      xs.length = env rLQ ∧ env padR = env rBw - env rLQ ∧
      env rLQ ≤ maxCopy ∧ env rBw ≤ maxDst ∧ ArrOk cfg mem (env srcR) xs)
    (hPost : ∀ s s' env outPtr,
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      QBBase0 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ outPtr →
      ArrOk cfg s'.mem outPtr (qbCopyPadList xs (env rBw) (env rLQ)) →
      E2 s'.mem (Function.update env iOut outPtr)) :
    MiniStateOk lib (qbCall qbCopyPadOff iOut
        [.var srcR, .const 0, .var rLQ, .var padR, .var rBw]) cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ E1)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ' E2)
      (maxCopy * 65 + 160) := by
  subst Δ'
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb0, hs0b, hfp, hb2, hex⟩ hcont
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callCopyPad hCopy (by simp [argsMemCost, MiniExpr.memCost])
    (by simp [argsTimeCost, MiniExpr.timeCost]) (Mut := Mut)
    (OrigMut := fun _ => False) (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
    (iOut := iOut) (srcE := .var srcR) (startE := .const 0) (copyE := .var rLQ)
    (padE := .var padR) (dstE := .var rBw)
    (P := fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + env rLHalf, []⟩ ∧
      QBBase0 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env)
    (envOf := readEnv fp 56) (Δ := Δ) (maxCopy := maxCopy) (maxDst := maxDst)
    (Q := QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxDst + maxCopy * 110 + 340) E2)
    (fun s ⟨hf, hbmS, hb0S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      dsimp only [MiniExpr.eval]
      have hp := hPre s.mem env hb0S hexS
      have hbwB := buildQStep_bw_bounds k
      have hlQbw : env rLQ ≤ env rBw := by rw [hb0S.hbw, hb0S.hlQ]; exact hbwB.2.1
      have hbwW := miniFrameOk_env_lt hf.1 rBw
      have hsrcA := hp.2.2.2.2
      have h0W : (MiniExpr.const 0 : MiniExpr 56).safe cfg witBits s.mem env := by
        dsimp only [MiniExpr.safe]; omega
      refine ⟨hf, trivial, h0W, trivial, trivial, trivial, by rw [hp.2.1]; omega,
        hp.2.2.1, hp.2.2.2.1, hbwW, by have := hsrcA.2.1; rw [hp.1] at this; omega,
        fun j hj => by
          rw [← hp.1] at hj
          have g := hsrcA.2.2 j hj
          exact ⟨by have := hsrcA.1; omega, by simpa using g.1,
            by simpa [List.getD_eq_getElem?_getD, Nat.add_zero] using
              show s.mem.getD (env srcR + j) 0 < 2 ^ cfg.W by rw [g.2.1]; exact g.2.2⟩,
        by have := hf.2.2; omega⟩)
    (fun s s' outPtr ⟨hf, hbmS, hb0S, hexS⟩ hf' hfr hsle harr => by
      rw [miniFrameOk_readEnv_eq hf.1] at hf' harr
      dsimp only [MiniExpr.eval] at harr
      have hp := hPre s.mem env hb0S hexS
      have hbwB := buildQStep_bw_bounds k
      have hlQbw : env rLQ ≤ env rBw := by rw [hb0S.hbw, hb0S.hlQ]; exact hbwB.2.1
      have harr1 := harr xs hp.1 (by simpa [Nat.add_zero] using hp.2.2.2.2)
      rw [hp.2.1, qbCopyPadSpec_padBE xs (env rBw) (env rLQ) hp.1 hlQbw] at harr1
      have huLH : Function.update env iOut outPtr rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      have hbm' := builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmS
      have hgOut : gatesPtr + 3 * maxGates ≤ outPtr := le_trans hbmS.2.2.2.2.1 hsle
      refine ⟨Mut, Function.update env iOut outPtr, hOut, hBM, hf', by rw [huLH]; exact hbm',
        ?_, hs0b, hfp, hb2, hPost s s' env outPtr hfr hb0S hexS hgOut harr1⟩
      have hu1 : ∀ r : Fin 56, r.1 < 12 → Function.update env iOut outPtr r = env r := fun r hr =>
        Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega) _ _
      have hbF := qbBase0_frame hfr (fun a ha => by omega) hb0S
      refine ⟨by rw [hu1 rK (by decide)]; exact hbF.hk,
        by rw [hu1 rLQ (by decide)]; exact hbF.hlQ,
        by rw [hu1 rCfgBits (by decide), hu1 rLQ (by decide)]; exact hbF.hcfg,
        by rw [huLH, hu1 rCfgBits (by decide)]; exact hbF.hlH,
        by rw [hu1 rBw (by decide), hu1 rLQ (by decide)]; exact hbF.hbw,
        by rw [hu1 rMaxG (by decide)]; exact hbF.hmax,
        by rw [hu1 rBPtr (by decide)]; exact hbF.hb,
        by rw [hu1 rGPtr (by decide)]; exact hbF.hg,
        by rw [Function.update_of_ne hiU.symm, hu1 rInit (by decide)]; exact hbF.huB,
        by rw [Function.update_of_ne hiV.symm, Function.update_of_ne hiU.symm,
          hu1 rCfgBits (by decide)]; exact hbF.hvB,
        hbF.hwBnd, hbF.hbDisj,
        by rw [hu1 rInit (by decide)]; exact hbF.hInitLo,
        by rw [hu1 rWtHi (by decide)]; exact hbF.hWtHLo,
        by rw [hu1 rWtLo (by decide)]; exact hbF.hWtLLo,
        by rw [hu1 rCfgSink (by decide)]; exact hbF.hSinkLo,
        by rw [hu1 rInit (by decide), huLH]; exact hbF.hInitArr,
        by rw [hu1 rWtHi (by decide), hu1 rLQ (by decide)]; exact hbF.hWtHArr,
        by rw [hu1 rWtLo (by decide), hu1 rLQ (by decide)]; exact hbF.hWtLArr,
        by rw [hu1 rCfgSink (by decide), hu1 rCfgBits (by decide)]; exact hbF.hSinkArr⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb0, hex⟩ hcont

private def QBP1EP (cfg : MiniCfg) (k gatesPtr maxGates : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  ((((gatesPtr + 3 * maxGates ≤ env rVec0 ∧
      ArrOk cfg mem (env rVec0) (qBuildConstVecBE bw 0)) ∧
    gatesPtr + 3 * maxGates ≤ env rVec1 ∧
      ArrOk cfg mem (env rVec1) (qBuildConstVecBE bw 1)) ∧
    gatesPtr + 3 * maxGates ≤ env rVecK ∧
      ArrOk cfg mem (env rVecK) (qBuildConstVecBE bw k)) ∧
    gatesPtr + 3 * maxGates ≤ env rVecKP1 ∧
      ArrOk cfg mem (env rVecKP1) (qBuildConstVecBE bw (k + 1))) ∧
  env rA4 = bw - lQ

attribute [local irreducible] qbCall qbSet qBuildConstVecBE in
private theorem qbP1_consts {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [qbCall offs.offQBConstBE rVec0 [.var rBw, .const 0],
        qbCall offs.offQBConstBE rVec1 [.var rBw, .const 1],
        qbCall offs.offQBConstBE rVecK [.var rBw, .var rK],
        qbSet rA0 (.bin .add (.var rK) (.const 1)),
        qbCall offs.offQBConstBE rVecKP1 [.var rBw, .var rA0],
        qbSet rA4 (.bin .sub (.var rBw) (.var rLQ))])
      cfg dataBits witBits
      (QBState0 cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800))
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800 +
          4 * (7 * (k + 2) * 100 + 265) + 50)
        (QBP1EP cfg k gatesPtr (8192 * (k + 2) ^ 3)))
      (4 * (7 * (k + 2) * 60 + 135) + 25) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hStart hcont
  have ⟨_, _, _, _, _, _, _, _, hfpB, hbg⟩ := hStart
  let lQ := Nat.clog 2 (k + 2)
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  let Δ0 := 24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800
  let stepC := 7 * (k + 2) * 100 + 265
  let stepP := 7 * (k + 2) + (k + 2) * 110 + 340
  have hbwB := buildQStep_bw_bounds k
  have hbwMax : max (2 * Nat.clog 2 (k + 2) + 4)
      (Nat.clog 2 (48 * (k + 2) * (8 + Nat.clog 2 (k + 2)) + k + 4)) ≤ 7 * (k + 2) :=
    hbwB.2.2.2
  have hk13 : k + 2 ≤ (k + 2) ^ 3 := qb_k2_le_cube k
  have hMemBnd : s0.mem.length + Δ0 + 4 * stepC + 7 * stepP + 300 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem, Δ0, stepC, stepP] at hMem ⊢
    linarith only [hMem, hk13]
  have h0W : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  let E0 := fun (_ : List ℕ) (_ : Fin 56 → ℕ) => True
  let E1 := fun mem (env : Fin 56 → ℕ) =>
    gatesPtr + 3 * maxGates ≤ env rVec0 ∧ ArrOk cfg mem (env rVec0) (qBuildConstVecBE bw 0)
  let E2 := fun mem (env : Fin 56 → ℕ) => E1 mem env ∧
    gatesPtr + 3 * maxGates ≤ env rVec1 ∧ ArrOk cfg mem (env rVec1) (qBuildConstVecBE bw 1)
  let E3 := fun mem (env : Fin 56 → ℕ) => E2 mem env ∧
    gatesPtr + 3 * maxGates ≤ env rVecK ∧ ArrOk cfg mem (env rVecK) (qBuildConstVecBE bw k)
  let E3a := fun mem (env : Fin 56 → ℕ) => E3 mem env ∧ env rA0 = k + 1
  let E4 := fun mem (env : Fin 56 → ℕ) => E3 mem env ∧
    gatesPtr + 3 * maxGates ≤ env rVecKP1 ∧
      ArrOk cfg mem (env rVecKP1) (qBuildConstVecBE bw (k + 1))
  let EP := fun mem (env : Fin 56 → ℕ) => E4 mem env ∧ env rA4 = bw - lQ
  have hc0 : MiniStateOk lib (qbCall offs.offQBConstBE rVec0 [.var rBw, .const 0])
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ0 E0)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + stepC) E1)
      (7 * (k + 2) * 60 + 135) :=
    qb0_constBE (by decide) (by decide) (by decide) (val := 0) hSpec.hConst (by decide) (by decide)
      hbwMax (by dsimp only [stepC, stepP] at hMemBnd ⊢; linarith only [hMemBnd])
      (by dsimp only [stepC]; ring)
      (fun mem env hb0 _ => ⟨by dsimp only [MiniExpr.safe]; exact h0W, rfl, h0W⟩)
      (fun s s' env oP hfr hb0 _ hg har => by
        refine ⟨by rw [Function.update_self]; exact hg, ?_⟩
        rw [Function.update_self]; dsimp only [bw, lQ]
        rw [← hb0.hlQ, ← hb0.hbw]; exact har)
  have hc1 : MiniStateOk lib (qbCall offs.offQBConstBE rVec1 [.var rBw, .const 1])
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + stepC) E1)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + 2 * stepC) E2)
      (7 * (k + 2) * 60 + 135) :=
    qb0_constBE (by decide) (by decide) (by decide)
      (valE := .const 1) (val := 1) hSpec.hConst (by decide)
        (by decide) hbwMax (by dsimp only [stepC, stepP] at hMemBnd ⊢; linarith only [hMemBnd])
        (by dsimp only [stepC]; ring)
        (fun mem env hb0 _ => ⟨by dsimp only [MiniExpr.safe]; have := hb0.hwBnd; omega, rfl,
          by have := hb0.hwBnd; omega⟩)
        (fun s s' env oP hfr hb0 hex hg har => by
          refine ⟨⟨?_, ?_⟩, (by rw [Function.update_self]; exact hg), ?_⟩
          · rw [Function.update_of_ne (by decide)]; exact hex.1
          · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.2
          · rw [Function.update_self]; dsimp only [bw, lQ]
            rw [← hb0.hlQ, ← hb0.hbw]; exact har)
  have hck : MiniStateOk lib (qbCall offs.offQBConstBE rVecK [.var rBw, .var rK])
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + 2 * stepC) E2)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + 3 * stepC) E3)
      (7 * (k + 2) * 60 + 135) :=
    qb0_constBE (by decide) (by decide) (by decide)
      (valE := .var rK) (val := k) hSpec.hConst (by decide)
        (by decide) hbwMax (by dsimp only [stepC, stepP] at hMemBnd ⊢; linarith only [hMemBnd])
        (by dsimp only [stepC]; ring)
        (fun mem env hb0 _ => ⟨trivial, hb0.hk, by have := hb0.hwBnd; omega⟩)
        (fun s s' env oP hfr hb0 hex hg har => by
          refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, (by rw [Function.update_self]; exact hg), ?_⟩
          · rw [Function.update_of_ne (by decide)]; exact hex.1.1
          · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.1.2
          · rw [Function.update_of_ne (by decide)]; exact hex.2.1
          · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.2.2
          · rw [Function.update_self]; dsimp only [bw, lQ]
            rw [← hb0.hlQ, ← hb0.hbw]; exact har)
  have hsk1 : MiniStateOk lib (qbSet rA0 (.bin .add (.var rK) (.const 1)))
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + 3 * stepC) E3)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + 3 * stepC + 22) E3a) 11 :=
    qb0_setVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by dsimp only [stepC, stepP, MiniExpr.memCost] at hMemBnd ⊢; linarith only [hMemBnd])
      (fun mem env hb0 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        rw [hb0.hk]; exact ⟨Or.inl rfl, trivial, by have := hb0.hwBnd; omega,
          by have := hb0.hwBnd; omega⟩)
      (fun s s' env hfr hb0 hex => by
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · rw [Function.update_of_ne (by decide)]; exact hex.1.1.1
        · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.1.1.2
        · rw [Function.update_of_ne (by decide)]; exact hex.1.2.1
        · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.1.2.2
        · rw [Function.update_of_ne (by decide)]; exact hex.2.1
        · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.2.2
        · rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hb0.hk])
  have hck1 : MiniStateOk lib (qbCall offs.offQBConstBE rVecKP1 [.var rBw, .var rA0])
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + 3 * stepC + 22) E3a)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + 4 * stepC + 22) E4)
      (7 * (k + 2) * 60 + 135) :=
    qb0_constBE (by decide) (by decide) (by decide)
      (valE := .var rA0) (val := k + 1) hSpec.hConst (by decide)
        (by decide) hbwMax (by dsimp only [stepC, stepP] at hMemBnd ⊢; linarith only [hMemBnd])
        (by dsimp only [stepC]; ring)
        (fun mem env hb0 hex => ⟨trivial, hex.2, by have := hb0.hwBnd; omega⟩)
        (fun s s' env oP hfr hb0 hex hg har => by
          refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, (by rw [Function.update_self]; exact hg), ?_⟩
          · rw [Function.update_of_ne (by decide)]; exact hex.1.1.1.1
          · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.1.1.1.2
          · rw [Function.update_of_ne (by decide)]; exact hex.1.1.2.1
          · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.1.1.2.2
          · rw [Function.update_of_ne (by decide)]; exact hex.1.2.1
          · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.1.2.2
          · rw [Function.update_self]; dsimp only [bw, lQ]
            rw [← hb0.hlQ, ← hb0.hbw]; exact har)
  have hsPad : MiniStateOk lib (qbSet rA4 (.bin .sub (.var rBw) (.var rLQ)))
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + 4 * stepC + 22) E4)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ0 + 4 * stepC + 50) EP) 14 := by
    rw [show Δ0 + 4 * stepC + 50 = (Δ0 + 4 * stepC + 22) + 28 by ring]
    exact qb0_setVar (extraM := 28) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by dsimp only [stepC, stepP, MiniExpr.memCost] at hMemBnd ⊢; linarith only [hMemBnd])
      (fun _ _ _ _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe]
        exact ⟨Or.inr (Or.inl rfl), trivial, trivial, trivial⟩)
      (fun s s' env hfr hb0 hex => by
        refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · rw [Function.update_of_ne (by decide)]; exact hex.1.1.1.1
        · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.1.1.1.2
        · rw [Function.update_of_ne (by decide)]; exact hex.1.1.2.1
        · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.1.1.2.2
        · rw [Function.update_of_ne (by decide)]; exact hex.1.2.1
        · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.1.2.2
        · rw [Function.update_of_ne (by decide)]; exact hex.2.1
        · rw [Function.update_of_ne (by decide)]; exact qbArr_frameF hfr (by omega) hex.2.2
        · rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]
          rw [hb0.hbw, hb0.hlQ])
  exact (miniStateOk_mono (c' := 4 * (7 * (k + 2) * 60 + 135) + 25)
    (fun s (hs : QBState0 cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates
        s0 vs cs Δ0 s) => by
      rcases hs with ⟨Mut, env, hO, hBM, hmf, hbm, hb0, hs0, hfp, hb2⟩
      exact ⟨Mut, env, hO, hBM, hmf, hbm, hb0, hs0, hfp, hb2, trivial⟩)
    (fun _ h => h) (by linarith only)
    (miniStateOk_seq hc0 (miniStateOk_seq hc1 (miniStateOk_seq hck
      (miniStateOk_seq hsk1 (miniStateOk_seq hck1 hsPad))))))
    hext hc hrel hlen hpc hStart hcont

private def QBP1HasArr (cfg : MiniCfg) (k gatesPtr maxGates : ℕ)
    (r : Fin 56) (sl : List ℕ) (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  gatesPtr + 3 * maxGates ≤ env r ∧ ArrOk cfg mem (env r) (qbCopyPadList sl bw lQ)

private def QBP1EH (cfg : MiniCfg) (k gatesPtr maxGates : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  ((QBP1EP cfg k gatesPtr maxGates mem env ∧
    QBP1HasArr cfg k gatesPtr maxGates rVProgW ((initW.drop 0).take lQ) mem env) ∧
    QBP1HasArr cfg k gatesPtr maxGates rDLenW ((initW.drop lQ).take lQ) mem env) ∧
    QBP1HasArr cfg k gatesPtr maxGates rHLenW ((initW.drop (2 * lQ)).take lQ) mem env

private theorem qbP1_ehFrame {cfg : MiniCfg} {fp bPtr gatesPtr k maxGates : ℕ}
    {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {oP : ℕ}
    (hi : 19 ≤ i.1) (hne : i ≠ rA4)
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s')
    (hfpB : fp + 56 ≤ bPtr) (hbg : bPtr + 2 ≤ gatesPtr)
    (hex : QBP1EH cfg k gatesPtr maxGates s.mem env) :
    QBP1EH cfg k gatesPtr maxGates s'.mem (Function.update env i oP) := by
  have hn : ∀ r : Fin 56, r.1 < 19 → r ≠ i := fun r hr h => by
    have := congrArg Fin.val h; omega
  have hha : ∀ (r : Fin 56) (sl : List ℕ), r.1 < 19 →
      QBP1HasArr cfg k gatesPtr maxGates r sl s.mem env →
      QBP1HasArr cfg k gatesPtr maxGates r sl s'.mem (Function.update env i oP) :=
    fun r _ hr ⟨hg, ha⟩ =>
      ⟨by rw [Function.update_of_ne (hn r hr)]; exact hg,
       by rw [Function.update_of_ne (hn r hr)]; exact qbArr_frameF hfr (by omega) ha⟩
  have he : QBP1EP cfg k gatesPtr maxGates s'.mem (Function.update env i oP) :=
    ⟨⟨⟨⟨⟨by rw [Function.update_of_ne (hn rVec0 (by decide))]; exact hex.1.1.1.1.1.1.1.1,
      by rw [Function.update_of_ne (hn rVec0 (by decide))]
         exact qbArr_frameF hfr (by have := hex.1.1.1.1.1.1.1.1; omega) hex.1.1.1.1.1.1.1.2⟩,
      by rw [Function.update_of_ne (hn rVec1 (by decide))]; exact hex.1.1.1.1.1.1.2.1,
      by rw [Function.update_of_ne (hn rVec1 (by decide))]
         exact qbArr_frameF hfr (by have := hex.1.1.1.1.1.1.2.1; omega) hex.1.1.1.1.1.1.2.2⟩,
      by rw [Function.update_of_ne (hn rVecK (by decide))]; exact hex.1.1.1.1.1.2.1,
      by rw [Function.update_of_ne (hn rVecK (by decide))]
         exact qbArr_frameF hfr (by have := hex.1.1.1.1.1.2.1; omega) hex.1.1.1.1.1.2.2⟩,
      by rw [Function.update_of_ne (hn rVecKP1 (by decide))]; exact hex.1.1.1.1.2.1,
      by rw [Function.update_of_ne (hn rVecKP1 (by decide))]
         exact qbArr_frameF hfr (by have := hex.1.1.1.1.2.1; omega) hex.1.1.1.1.2.2⟩,
      by rw [Function.update_of_ne hne.symm]; exact hex.1.1.1.2⟩
  exact ⟨⟨⟨he, hha rVProgW _ (by decide) hex.1.1.2⟩,
    hha rDLenW _ (by decide) hex.1.2⟩, hha rHLenW _ (by decide) hex.2⟩

attribute [local irreducible] qbCall qbSet qBuildConstVecBE in
private theorem qbP1_padsA {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [qbCall offs.offQBCopyPad rVProgW
          [.var rInit, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rA0 (.bin .add (.var rInit) (.var rLQ)),
        qbCall offs.offQBCopyPad rDLenW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rA0 (.bin .add (.var rInit) (.bin .mul (.const 2) (.var rLQ))),
        qbCall offs.offQBCopyPad rHLenW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]])
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800 +
          4 * (7 * (k + 2) * 100 + 265) + 50)
        (QBP1EP cfg k gatesPtr (8192 * (k + 2) ^ 3)))
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800 +
          4 * (7 * (k + 2) * 100 + 265) + 50 +
          3 * (7 * (k + 2) + (k + 2) * 110 + 340) + 60)
        (QBP1EH cfg k gatesPtr (8192 * (k + 2) ^ 3)))
      (3 * ((k + 2) * 65 + 160) + 30) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hStart hcont
  have ⟨_, _, _, _, _, _, _, _, hfpB, hbg, _⟩ := hStart
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  let Δ0 := 24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800
  let stepC := 7 * (k + 2) * 100 + 265
  let stepP := 7 * (k + 2) + (k + 2) * 110 + 340
  have hbwB := buildQStep_bw_bounds k
  have hlQL : lQ ≤ k + 2 := hbwB.1
  have hbwL : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hk13 : k + 2 ≤ (k + 2) ^ 3 := qb_k2_le_cube k
  have hMemBnd : s0.mem.length + Δ0 + 4 * stepC + 7 * stepP + 300 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem, Δ0, stepC, stepP] at hMem ⊢
    linarith only [hMem, hk13]
  let initW := (List.range lHalf).map (2 + ·)
  let EP := QBP1EP cfg k gatesPtr maxGates
  let hasArr := QBP1HasArr cfg k gatesPtr maxGates
  let EV := fun mem (env : Fin 56 → ℕ) => EP mem env ∧
    hasArr rVProgW ((initW.drop 0).take lQ) mem env
  let ED := fun mem (env : Fin 56 → ℕ) => EV mem env ∧
    hasArr rDLenW ((initW.drop lQ).take lQ) mem env
  let EH := QBP1EH cfg k gatesPtr maxGates
  have hHasFrame : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {r i : Fin 56} {sl : List ℕ} {oP : ℕ},
      r ≠ i → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      fp + 56 ≤ bPtr → bPtr + 2 ≤ gatesPtr →
      hasArr r sl s.mem env → hasArr r sl s'.mem (Function.update env i oP) :=
    fun {s s' env r i sl oP} hne hfr hfp _ ⟨hg, ha⟩ =>
      ⟨by rw [Function.update_of_ne hne]; exact hg,
       by rw [Function.update_of_ne hne]; exact qbArr_frameF hfr (by omega) ha⟩
  have hcpEP : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {oP : ℕ},
      16 ≤ i.1 → i ≠ rA4 → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      fp + 56 ≤ bPtr → bPtr + 2 ≤ gatesPtr →
      EP s.mem env → EP s'.mem (Function.update env i oP) :=
    fun {s s' env i oP} hi hne hfr hfp _ hex => by
      have hn : ∀ r : Fin 56, r.1 < 16 → r ≠ i := fun r hr h => by
        have := congrArg Fin.val h; omega
      refine ⟨⟨⟨⟨⟨by rw [Function.update_of_ne (hn rVec0 (by decide))]; exact hex.1.1.1.1.1,
        by rw [Function.update_of_ne (hn rVec0 (by decide))]
           exact qbArr_frameF hfr (by have := hex.1.1.1.1.1; omega) hex.1.1.1.1.2⟩,
        by rw [Function.update_of_ne (hn rVec1 (by decide))]; exact hex.1.1.1.2.1,
        by rw [Function.update_of_ne (hn rVec1 (by decide))]
           exact qbArr_frameF hfr (by have := hex.1.1.1.2.1; omega) hex.1.1.1.2.2⟩,
        by rw [Function.update_of_ne (hn rVecK (by decide))]; exact hex.1.1.2.1,
        by rw [Function.update_of_ne (hn rVecK (by decide))]
           exact qbArr_frameF hfr (by have := hex.1.1.2.1; omega) hex.1.1.2.2⟩,
        by rw [Function.update_of_ne (hn rVecKP1 (by decide))]; exact hex.1.2.1,
        by rw [Function.update_of_ne (hn rVecKP1 (by decide))]
           exact qbArr_frameF hfr (by have := hex.1.2.1; omega) hex.1.2.2⟩,
        by rw [Function.update_of_ne hne.symm]; exact hex.2⟩
  have hEVF : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {oP : ℕ},
      17 ≤ i.1 → i ≠ rA4 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      EV s.mem env → EV s'.mem (Function.update env i oP) := fun hi hne hfr hex =>
    ⟨hcpEP (by omega) hne hfr hfpB hbg hex.1,
     hHasFrame (fun h => by subst h; exact absurd hi (by decide)) hfr hfpB hbg hex.2⟩
  have hEDF : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {oP : ℕ},
      18 ≤ i.1 → i ≠ rA4 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      ED s.mem env → ED s'.mem (Function.update env i oP) := fun hi hne hfr hex =>
    ⟨hEVF (by omega) hne hfr hex.1,
     hHasFrame (fun h => by subst h; exact absurd hi (by decide)) hfr hfpB hbg hex.2⟩
  let ΔCP0 := Δ0 + 4 * stepC + 50
  have hpVP : MiniStateOk lib (qbCall offs.offQBCopyPad rVProgW
        [.var rInit, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP0 EP)
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP0 + stepP) EV)
      ((k + 2) * 65 + 160) :=
    qb0_copyPad (iOut := rVProgW) (srcR := rInit) (padR := rA4)
      (by decide) (by decide) (by decide) hSpec.hCopy (maxCopy := k + 2) (maxDst := 7 * (k + 2))
      (by dsimp only [ΔCP0, stepC, stepP] at hMemBnd ⊢; linarith only [hMemBnd])
      (by dsimp only [stepP]; ring)
      (xs := (initW.drop 0).take lQ)
      (fun mem env hb0 hex => by
        have hlo : 0 + lQ ≤ lHalf := by dsimp only [lHalf, cfgBits]; omega
        have hlHE : env rLHalf = lHalf := by rw [hb0.hlH, hb0.hcfg, hb0.hlQ]
        have hsub := arrOk_subrange (lo := 0) (len := lQ)
          (by rw [List.length_map, List.length_range, hlHE]; exact hlo) hb0.hInitArr
        simp only [Nat.add_zero] at hsub
        rw [hlHE] at hsub; dsimp only [initW]
        exact ⟨by
            simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
            rw [hb0.hlQ]; dsimp only [lQ, lHalf, cfgBits] at hlo ⊢; omega,
          by rw [hex.2, hb0.hbw, hb0.hlQ], by rw [hb0.hlQ]; exact hlQL,
          by rw [hb0.hbw, hb0.hlQ]; exact hbwL, hsub⟩)
      (fun s s' env oP hfr hb0 hex hg har => by
        refine ⟨hcpEP (by decide) (by decide) hfr hfpB hbg hex,
          (by rw [Function.update_self]; exact hg), ?_⟩
        rw [Function.update_self]
        have hbwE : env rBw = bw := hb0.hbw.trans (by rw [hb0.hlQ])
        rw [hbwE, hb0.hlQ] at har; exact har)
  let ΔCP1 := ΔCP0 + stepP + 28
  have hsDL : MiniStateOk lib (qbSet rA0 (.bin .add (.var rInit) (.var rLQ)))
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP0 + stepP) EV)
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP1
        (fun mem env => EV mem env ∧ env rA0 = env rInit + lQ)) 14 :=
    qb0_setVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        dsimp only [ΔCP1, ΔCP0, stepC, stepP] at hMemBnd ⊢
        dsimp only [MiniExpr.memCost]
        linarith only [hMemBnd])
      (fun mem env hb0 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb0.hInitArr.2.1
        rw [hb0.hlH, hb0.hcfg, hb0.hlQ, List.length_map, List.length_range] at hi2
        exact ⟨Or.inl rfl, trivial, trivial, by
          rw [hb0.hlQ]; omega⟩)
      (fun s s' env hfr hb0 hex => by
        refine ⟨hEVF (by decide) (by decide) hfr hex, ?_⟩
        rw [Function.update_self, Function.update_of_ne (by decide)]
        dsimp only [MiniExpr.eval, miniBinEval]; rw [hb0.hlQ])
  have hpDL : MiniStateOk lib (qbCall offs.offQBCopyPad rDLenW
        [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP1
        (fun mem env => EV mem env ∧ env rA0 = env rInit + lQ))
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP1 + stepP) ED)
      ((k + 2) * 65 + 160) :=
    qb0_copyPad (iOut := rDLenW) (srcR := rA0) (padR := rA4)
      (by decide) (by decide) (by decide) hSpec.hCopy (maxCopy := k + 2) (maxDst := 7 * (k + 2))
      (by dsimp only [ΔCP1, ΔCP0, stepC, stepP] at hMemBnd ⊢; linarith only [hMemBnd])
      (by dsimp only [stepP]; ring)
      (xs := (initW.drop lQ).take lQ)
      (fun mem env hb0 ⟨hev, ha0⟩ => by
        have hlo : lQ + lQ ≤ lHalf := by dsimp only [lHalf, cfgBits]; omega
        have hlHE : env rLHalf = lHalf := by rw [hb0.hlH, hb0.hcfg, hb0.hlQ]
        have hsub := arrOk_subrange (lo := lQ) (len := lQ)
          (by rw [List.length_map, List.length_range, hlHE]; exact hlo) hb0.hInitArr
        rw [← ha0, hlHE] at hsub; dsimp only [initW]
        exact ⟨by
            simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
            rw [hb0.hlQ]; dsimp only [lQ, lHalf, cfgBits] at hlo ⊢; omega,
          by rw [hev.1.2, hb0.hbw, hb0.hlQ], by rw [hb0.hlQ]; exact hlQL,
          by rw [hb0.hbw, hb0.hlQ]; exact hbwL, hsub⟩)
      (fun s s' env oP hfr hb0 ⟨hev, _⟩ hg har => by
        refine ⟨hEVF (by decide) (by decide) hfr hev, (by rw [Function.update_self]; exact hg), ?_⟩
        rw [Function.update_self]
        have hbwE : env rBw = bw := hb0.hbw.trans (by rw [hb0.hlQ])
        rw [hbwE, hb0.hlQ] at har; exact har)
  let ΔCP2 := ΔCP1 + stepP + 32
  have hsHL : MiniStateOk lib (qbSet rA0
        (.bin .add (.var rInit) (.bin .mul (.const 2) (.var rLQ))))
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP1 + stepP) ED)
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP2
        (fun mem env => ED mem env ∧ env rA0 = env rInit + 2 * lQ)) 16 :=
    qb0_setVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        dsimp only [ΔCP2, ΔCP1, ΔCP0, stepC, stepP] at hMemBnd ⊢
        dsimp only [MiniExpr.memCost]
        linarith only [hMemBnd])
      (fun mem env hb0 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb0.hInitArr.2.1
        rw [hb0.hlH, hb0.hcfg, hb0.hlQ, List.length_map, List.length_range] at hi2
        have h2w : 2 < 2 ^ cfg.W := by have := hb0.hwBnd; omega
        have hlqq := hb0.hlQ
        exact ⟨Or.inl rfl, trivial, ⟨Or.inr (Or.inr (Or.inl rfl)), h2w, trivial,
          by omega⟩, by omega⟩)
      (fun s s' env hfr hb0 hex => by
        refine ⟨hEDF (by decide) (by decide) hfr hex, ?_⟩
        rw [Function.update_self, Function.update_of_ne (by decide)]
        dsimp only [MiniExpr.eval, miniBinEval]; rw [hb0.hlQ])
  have hpHL : MiniStateOk lib (qbCall offs.offQBCopyPad rHLenW
        [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP2
        (fun mem env => ED mem env ∧ env rA0 = env rInit + 2 * lQ))
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP2 + stepP) EH)
      ((k + 2) * 65 + 160) :=
    qb0_copyPad (iOut := rHLenW) (srcR := rA0) (padR := rA4)
      (by decide) (by decide) (by decide) hSpec.hCopy (maxCopy := k + 2) (maxDst := 7 * (k + 2))
      (by
        dsimp only [ΔCP2, ΔCP1, ΔCP0, stepC, stepP] at hMemBnd ⊢; linarith only [hMemBnd])
      (by dsimp only [stepP]; ring)
      (xs := (initW.drop (2 * lQ)).take lQ)
      (fun mem env hb0 ⟨hed, ha0⟩ => by
        have hlo : 2 * lQ + lQ ≤ lHalf := by dsimp only [lHalf, cfgBits]; omega
        have hlHE : env rLHalf = lHalf := by rw [hb0.hlH, hb0.hcfg, hb0.hlQ]
        have hsub := arrOk_subrange (lo := 2 * lQ) (len := lQ)
          (by rw [List.length_map, List.length_range, hlHE]; exact hlo) hb0.hInitArr
        rw [← ha0, hlHE] at hsub; dsimp only [initW]
        exact ⟨by
            simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
            rw [hb0.hlQ]; dsimp only [lQ, lHalf, cfgBits] at hlo ⊢; omega,
          by rw [hed.1.1.2, hb0.hbw, hb0.hlQ], by rw [hb0.hlQ]; exact hlQL,
          by rw [hb0.hbw, hb0.hlQ]; exact hbwL, hsub⟩)
      (fun s s' env oP hfr hb0 ⟨hed, _⟩ hg har => by
        refine ⟨hEDF (by decide) (by decide) hfr hed, (by rw [Function.update_self]; exact hg), ?_⟩
        rw [Function.update_self]
        have hbwE : env rBw = bw := hb0.hbw.trans (by rw [hb0.hlQ])
        rw [hbwE, hb0.hlQ] at har; exact har)
  have hΔ : ΔCP2 + stepP = ΔCP0 + 3 * stepP + 60 := by dsimp only [ΔCP2, ΔCP1]; ring
  have hSeq : MiniStateOk lib _ cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP0 EP)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP2 + stepP) EH) _ :=
    miniStateOk_seq hpVP (miniStateOk_seq hsDL (miniStateOk_seq hpDL
      (miniStateOk_seq hsHL hpHL)))
  rw [hΔ] at hSeq
  exact (miniStateOk_mono (c' := 3 * ((k + 2) * 65 + 160) + 30)
    (fun _ h => h) (fun _ h => h) (by linarith only) hSeq)
    hext hc hrel hlen hpc hStart hcont

private def QBP1EUD (cfg : MiniCfg) (k gatesPtr maxGates : ℕ)
    (mem : List ℕ) (env : Fin 56 → ℕ) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let initW := (List.range lHalf).map (2 + ·)
  (QBP1EH cfg k gatesPtr maxGates mem env ∧
    QBP1HasArr cfg k gatesPtr maxGates rT0 ((initW.drop (2 * k + 1)).take lQ) mem env) ∧
    QBP1HasArr cfg k gatesPtr maxGates rUDHW ((initW.drop (2 * k + 1 + lQ)).take lQ) mem env

private theorem qbP1_initSlice {cfg : MiniCfg} {mem : List ℕ}
    {k bPtr gatesPtr maxGates : ℕ} {env : Fin 56 → ℕ} {srcR : Fin 56} {lo : ℕ}
    (hb0 : QBBase0 cfg mem k bPtr gatesPtr maxGates env)
    (hlo : lo + Nat.clog 2 (k + 2) ≤ 2 * k + 1 + 4 * Nat.clog 2 (k + 2))
    (haddr : env rInit + lo = env srcR)
    (hrA4 : env rA4 = env rBw - env rLQ) :
    let lQ := Nat.clog 2 (k + 2)
    let lHalf := 2 * k + 3 * (1 + 4 * lQ + 3 * (k + 1))
    let xs := (((List.range lHalf).map (2 + ·)).drop lo).take lQ
    xs.length = env rLQ ∧ env rA4 = env rBw - env rLQ ∧
    env rLQ ≤ k + 2 ∧ env rBw ≤ 7 * (k + 2) ∧ ArrOk cfg mem (env srcR) xs := by
  intro lQ lHalf xs
  have hloH : lo + lQ ≤ lHalf := by dsimp only [lHalf, lQ]; omega
  have hlHE : env rLHalf = lHalf := by rw [hb0.hlH, hb0.hcfg, hb0.hlQ]
  have hsub := arrOk_subrange (lo := lo) (len := lQ)
    (by rw [List.length_map, List.length_range, hlHE]; exact hloH) hb0.hInitArr
  rw [haddr, hlHE] at hsub
  have hbwB := buildQStep_bw_bounds k
  have hlen : xs.length = lQ := by
    dsimp only [xs]
    rw [List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  exact ⟨hlen.trans hb0.hlQ.symm, hrA4, by rw [hb0.hlQ]; exact hbwB.1,
    by rw [hb0.hbw, hb0.hlQ]; exact hbwB.2.2.2, hsub⟩

private theorem qbP1_eh_rA4 {cfg : MiniCfg} {k g m : ℕ} {mem : List ℕ} {env : Fin 56 → ℕ}
    (h : QBP1EH cfg k g m mem env) :
    let lQ := Nat.clog 2 (k + 2)
    env rA4 = max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4)) - lQ :=
  h.1.1.1.2

private theorem qbP1_eud_rA4 {cfg : MiniCfg} {k g m : ℕ} {mem : List ℕ} {env : Fin 56 → ℕ}
    (h : QBP1EUD cfg k g m mem env) :
    let lQ := Nat.clog 2 (k + 2)
    env rA4 = max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4)) - lQ :=
  h.1.1.1.1.1.2

private theorem qbP1_eudFrame {cfg : MiniCfg} {fp bPtr gatesPtr k maxGates : ℕ}
    {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {oP : ℕ}
    (hi : 20 ≤ i.1) (hnT : i ≠ rT0) (hnA : i ≠ rA4)
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s')
    (hfpB : fp + 56 ≤ bPtr) (hbg : bPtr + 2 ≤ gatesPtr)
    (hex : QBP1EUD cfg k gatesPtr maxGates s.mem env) :
    QBP1EUD cfg k gatesPtr maxGates s'.mem (Function.update env i oP) := by
  have hha : ∀ (r : Fin 56) (sl : List ℕ), r ≠ i →
      QBP1HasArr cfg k gatesPtr maxGates r sl s.mem env →
      QBP1HasArr cfg k gatesPtr maxGates r sl s'.mem (Function.update env i oP) :=
    fun _ _ hne ⟨hg, ha⟩ =>
      ⟨by rw [Function.update_of_ne hne]; exact hg,
       by rw [Function.update_of_ne hne]; exact qbArr_frameF hfr (by omega) ha⟩
  exact ⟨⟨qbP1_ehFrame (by omega) hnA hfr hfpB hbg hex.1.1,
    hha rT0 _ hnT.symm hex.1.2⟩,
    hha rUDHW _ (fun h => by subst h; exact absurd hi (by decide)) hex.2⟩

attribute [local irreducible] qbCall qbSet qBuildConstVecBE in
private theorem qbP1_padsB {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [qbSet rA0 (.bin .add (.var rUBase) (.const 1)),
        qbCall offs.offQBCopyPad rT0 [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rA0 (.bin .add (.var rUBase) (.bin .add (.const 1) (.var rLQ))),
        qbCall offs.offQBCopyPad rUDHW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]])
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800 +
          4 * (7 * (k + 2) * 100 + 265) + 50 +
          3 * (7 * (k + 2) + (k + 2) * 110 + 340) + 60)
        (QBP1EH cfg k gatesPtr (8192 * (k + 2) ^ 3)))
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800 +
          4 * (7 * (k + 2) * 100 + 265) + 50 +
          5 * (7 * (k + 2) + (k + 2) * 110 + 340) + 114)
        (QBP1EUD cfg k gatesPtr (8192 * (k + 2) ^ 3)))
      (2 * ((k + 2) * 65 + 160) + 28) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hStart hcont
  have ⟨_, _, _, _, _, _, _, _, hfpB, hbg, _⟩ := hStart
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  let Δ0 := 24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800
  let stepC := 7 * (k + 2) * 100 + 265
  let stepP := 7 * (k + 2) + (k + 2) * 110 + 340
  have hk13 : k + 2 ≤ (k + 2) ^ 3 := qb_k2_le_cube k
  have hMemBnd : s0.mem.length + Δ0 + 4 * stepC + 7 * stepP + 300 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem, Δ0, stepC, stepP] at hMem ⊢
    linarith only [hMem, hk13]
  let initW := (List.range lHalf).map (2 + ·)
  let hasArr := QBP1HasArr cfg k gatesPtr maxGates
  let EH := QBP1EH cfg k gatesPtr maxGates
  let EUS := fun mem (env : Fin 56 → ℕ) => EH mem env ∧
    hasArr rT0 ((initW.drop (2 * k + 1)).take lQ) mem env
  let EUD := QBP1EUD cfg k gatesPtr maxGates
  have hHasFrame : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {r i : Fin 56} {sl : List ℕ} {oP : ℕ},
      r ≠ i → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      fp + 56 ≤ bPtr → bPtr + 2 ≤ gatesPtr →
      hasArr r sl s.mem env → hasArr r sl s'.mem (Function.update env i oP) :=
    fun {s s' env r i sl oP} hne hfr hfp _ ⟨hg, ha⟩ =>
      ⟨by rw [Function.update_of_ne hne]; exact hg,
       by rw [Function.update_of_ne hne]; exact qbArr_frameF hfr (by omega) ha⟩
  have hEHF : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {oP : ℕ},
      19 ≤ i.1 → i ≠ rA4 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      EH s.mem env → EH s'.mem (Function.update env i oP) :=
    fun hi hne hfr hex => qbP1_ehFrame hi hne hfr hfpB hbg hex
  have hUSF : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {oP : ℕ},
      19 ≤ i.1 → i ≠ rT0 → i ≠ rA4 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      EUS s.mem env → EUS s'.mem (Function.update env i oP) := fun hi hnT hnA hfr hex =>
    ⟨hEHF hi hnA hfr hex.1, hHasFrame hnT.symm hfr hfpB hbg hex.2⟩
  let ΔCP0 := Δ0 + 4 * stepC + 50
  let ΔCP2e := ΔCP0 + 3 * stepP + 60
  let ΔCP3 := ΔCP2e + 22
  have hsUS : MiniStateOk lib (qbSet rA0 (.bin .add (.var rUBase) (.const 1)))
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP2e) EH)
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP3
        (fun mem env => EH mem env ∧ env rA0 = env rUBase + 1)) 12 :=
    qb0_setVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        dsimp only [ΔCP3, ΔCP2e, ΔCP0, stepC, stepP] at hMemBnd ⊢
        dsimp only [MiniExpr.memCost]; linarith only [hMemBnd])
      (fun mem env hb0 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb0.hInitArr.2.1
        rw [hb0.hlH, hb0.hcfg, hb0.hlQ, List.length_map, List.length_range] at hi2
        have h1w : 1 < 2 ^ cfg.W := by have := hb0.hwBnd; omega
        have hub := hb0.huB
        exact ⟨Or.inl rfl, trivial, h1w, by omega⟩)
      (fun s s' env hfr hb0 hex => by
        refine ⟨hEHF (by decide) (by decide) hfr hex, ?_⟩
        rw [Function.update_self]; rfl)
  have hpUS : MiniStateOk lib (qbCall offs.offQBCopyPad rT0
        [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP3
        (fun mem env => EH mem env ∧ env rA0 = env rUBase + 1))
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP3 + stepP) EUS)
      ((k + 2) * 65 + 160) :=
    qb0_copyPad (iOut := rT0) (srcR := rA0) (padR := rA4)
      (by decide) (by decide) (by decide) hSpec.hCopy (maxCopy := k + 2) (maxDst := 7 * (k + 2))
      (by
        dsimp only [ΔCP3, ΔCP2e, ΔCP0, stepC, stepP] at hMemBnd ⊢
        linarith only [hMemBnd])
      (by dsimp only [stepP]; ring)
      (xs := (initW.drop (2 * k + 1)).take lQ)
      (fun mem env hb0 ⟨heh, ha0⟩ =>
        qbP1_initSlice hb0 (by linarith only [])
          (by rw [ha0, hb0.huB]; simp only [Nat.add_assoc])
          (by rw [qbP1_eh_rA4 heh, hb0.hbw, hb0.hlQ]))
      (fun s s' env oP hfr hb0 ⟨heh, _⟩ hg har => by
        refine ⟨hEHF (by decide) (by decide) hfr heh, (by rw [Function.update_self]; exact hg), ?_⟩
        rw [Function.update_self]
        have hbwE : env rBw = bw := hb0.hbw.trans (by rw [hb0.hlQ])
        rw [hbwE, hb0.hlQ] at har; exact har)
  let ΔCP4 := ΔCP3 + stepP + 32
  have hsUD : MiniStateOk lib (qbSet rA0
        (.bin .add (.var rUBase) (.bin .add (.const 1) (.var rLQ))))
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP3 + stepP) EUS)
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP4
        (fun mem env => EUS mem env ∧ env rA0 = env rUBase + (1 + lQ))) 16 :=
    qb0_setVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        dsimp only [ΔCP4, ΔCP3, ΔCP2e, ΔCP0, stepC, stepP] at hMemBnd ⊢
        dsimp only [MiniExpr.memCost]; linarith only [hMemBnd])
      (fun mem env hb0 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb0.hInitArr.2.1
        rw [hb0.hlH, hb0.hcfg, hb0.hlQ, List.length_map, List.length_range] at hi2
        have h1w : 1 < 2 ^ cfg.W := by have := hb0.hwBnd; omega
        have hub := hb0.huB; have hlqq := hb0.hlQ
        exact ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, h1w, trivial,
          by omega⟩, by omega⟩)
      (fun s s' env hfr hb0 hex => by
        refine ⟨hUSF (by decide) (by decide) (by decide) hfr hex, ?_⟩
        rw [Function.update_self, Function.update_of_ne (by decide)]
        dsimp only [MiniExpr.eval, miniBinEval]; rw [hb0.hlQ])
  have hpUD : MiniStateOk lib (qbCall offs.offQBCopyPad rUDHW
        [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP4
        (fun mem env => EUS mem env ∧ env rA0 = env rUBase + (1 + lQ)))
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP4 + stepP) EUD)
      ((k + 2) * 65 + 160) :=
    qb0_copyPad (iOut := rUDHW) (srcR := rA0) (padR := rA4)
      (by decide) (by decide) (by decide) hSpec.hCopy (maxCopy := k + 2) (maxDst := 7 * (k + 2))
      (by
        dsimp only [ΔCP4, ΔCP3, ΔCP2e, ΔCP0, stepC, stepP] at hMemBnd ⊢
        linarith only [hMemBnd])
      (by dsimp only [stepP]; ring)
      (xs := (initW.drop (2 * k + 1 + lQ)).take lQ)
      (fun mem env hb0 ⟨heus, ha0⟩ =>
        qbP1_initSlice hb0 (by dsimp only [lQ]; linarith only [])
          (by rw [ha0, hb0.huB]; simp only [Nat.add_assoc])
          (by rw [qbP1_eh_rA4 heus.1, hb0.hbw, hb0.hlQ]))
      (fun s s' env oP hfr hb0 ⟨heus, _⟩ hg har => by
        refine ⟨hUSF (by decide) (by decide) (by decide) hfr heus,
          (by rw [Function.update_self]; exact hg), ?_⟩
        rw [Function.update_self]
        have hbwE : env rBw = bw := hb0.hbw.trans (by rw [hb0.hlQ])
        rw [hbwE, hb0.hlQ] at har; exact har)
  have hΔ : ΔCP4 + stepP = ΔCP0 + 5 * stepP + 114 := by
    dsimp only [ΔCP4, ΔCP3, ΔCP2e]; ring
  have hSeq : MiniStateOk lib _ cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP2e EH)
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP4 + stepP) EUD) _ :=
    miniStateOk_seq hsUS (miniStateOk_seq hpUS (miniStateOk_seq hsUD hpUD))
  rw [hΔ] at hSeq
  exact (miniStateOk_mono (c' := 2 * ((k + 2) * 65 + 160) + 28)
    (fun _ h => h) (fun _ h => h) (by linarith only) hSeq)
    hext hc hrel hlen hpc hStart hcont

attribute [local irreducible] qbCall qbSet qBuildConstVecBE in
private theorem qbP1_padsC {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [qbSet rA0 (.bin .add (.var rUBase)
          (.bin .add (.const 1) (.bin .mul (.const 2) (.var rLQ)))),
        qbCall offs.offQBCopyPad rUWHW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw],
        qbSet rA0 (.bin .add (.var rUBase)
          (.bin .add (.const 1) (.bin .mul (.const 3) (.var rLQ)))),
        qbCall offs.offQBCopyPad rUKHW [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]])
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800 +
          4 * (7 * (k + 2) * 100 + 265) + 50 +
          5 * (7 * (k + 2) + (k + 2) * 110 + 340) + 114)
        (QBP1EUD cfg k gatesPtr (8192 * (k + 2) ^ 3)))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 5500 * (k + 2) + 4600)
        ⟨2 + (2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1))), []⟩
        (fun mem env =>
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
          ArrOk cfg mem (env rT0)
            (qbCopyPadList
              ((((List.range (env rLHalf)).map (2 + ·)).drop (2 * k + 1)).take (env rLQ))
              (env rBw) (env rLQ))))
      (2 * ((k + 2) * 65 + 160) + 36) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hStart hcont
  have ⟨_, _, _, _, _, _, _, _, hfpB, hbg, _⟩ := hStart
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  let Δ0 := 24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800
  let stepC := 7 * (k + 2) * 100 + 265
  let stepP := 7 * (k + 2) + (k + 2) * 110 + 340
  have hk13 : k + 2 ≤ (k + 2) ^ 3 := qb_k2_le_cube k
  have hMemBnd : s0.mem.length + Δ0 + 4 * stepC + 7 * stepP + 300 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem, Δ0, stepC, stepP] at hMem ⊢
    linarith only [hMem, hk13]
  let initW := (List.range lHalf).map (2 + ·)
  let hasArr := QBP1HasArr cfg k gatesPtr maxGates
  let EUD := QBP1EUD cfg k gatesPtr maxGates
  let EUW := fun mem (env : Fin 56 → ℕ) => EUD mem env ∧
    hasArr rUWHW ((initW.drop (2 * k + 1 + 2 * lQ)).take lQ) mem env
  let EUK := fun mem (env : Fin 56 → ℕ) => EUW mem env ∧
    hasArr rUKHW ((initW.drop (2 * k + 1 + 3 * lQ)).take lQ) mem env
  have hHasFrame : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {r i : Fin 56} {sl : List ℕ} {oP : ℕ},
      r ≠ i → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      fp + 56 ≤ bPtr → bPtr + 2 ≤ gatesPtr →
      hasArr r sl s.mem env → hasArr r sl s'.mem (Function.update env i oP) :=
    fun {s s' env r i sl oP} hne hfr hfp _ ⟨hg, ha⟩ =>
      ⟨by rw [Function.update_of_ne hne]; exact hg,
       by rw [Function.update_of_ne hne]; exact qbArr_frameF hfr (by omega) ha⟩
  have hUDF : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {oP : ℕ},
      20 ≤ i.1 → i ≠ rT0 → i ≠ rA4 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      EUD s.mem env → EUD s'.mem (Function.update env i oP) :=
    fun hi hnT hnA hfr hex => qbP1_eudFrame hi hnT hnA hfr hfpB hbg hex
  have hUWF : ∀ {s s' : MiniState} {env : Fin 56 → ℕ} {i : Fin 56} {oP : ℕ},
      21 ≤ i.1 → i ≠ rT0 → i ≠ rA4 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      EUW s.mem env → EUW s'.mem (Function.update env i oP) := fun hi hnT hnA hfr hex =>
    ⟨hUDF (by omega) hnT hnA hfr hex.1,
     hHasFrame (fun h => by subst h; exact absurd hi (by decide)) hfr hfpB hbg hex.2⟩
  let ΔCP0 := Δ0 + 4 * stepC + 50
  let ΔCP4e := ΔCP0 + 5 * stepP + 114
  let ΔCP5 := ΔCP4e + 36
  have hsUW : MiniStateOk lib (qbSet rA0
        (.bin .add (.var rUBase) (.bin .add (.const 1) (.bin .mul (.const 2) (.var rLQ)))))
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP4e) EUD)
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP5
        (fun mem env => EUD mem env ∧ env rA0 = env rUBase + (1 + 2 * lQ))) 18 :=
    qb0_setVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        dsimp only [ΔCP5, ΔCP4e, ΔCP0, stepC, stepP] at hMemBnd ⊢
        dsimp only [MiniExpr.memCost]; linarith only [hMemBnd])
      (fun mem env hb0 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb0.hInitArr.2.1
        rw [hb0.hlH, hb0.hcfg, hb0.hlQ, List.length_map, List.length_range] at hi2
        have h2w : 2 < 2 ^ cfg.W := by have := hb0.hwBnd; omega
        have hub := hb0.huB; have hlqq := hb0.hlQ
        exact ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, by omega, ⟨Or.inr (Or.inr (Or.inl rfl)),
          h2w, trivial, by omega⟩, by omega⟩, by omega⟩)
      (fun s s' env hfr hb0 hex => by
        refine ⟨hUDF (by decide) (by decide) (by decide) hfr hex, ?_⟩
        rw [Function.update_self, Function.update_of_ne (by decide)]
        dsimp only [MiniExpr.eval, miniBinEval]; rw [hb0.hlQ])
  have hpUW : MiniStateOk lib (qbCall offs.offQBCopyPad rUWHW
        [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP5
        (fun mem env => EUD mem env ∧ env rA0 = env rUBase + (1 + 2 * lQ)))
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP5 + stepP) EUW)
      ((k + 2) * 65 + 160) :=
    qb0_copyPad (iOut := rUWHW) (srcR := rA0) (padR := rA4)
      (by decide) (by decide) (by decide) hSpec.hCopy (maxCopy := k + 2) (maxDst := 7 * (k + 2))
      (by
        dsimp only [ΔCP5, ΔCP4e, ΔCP0, stepC, stepP] at hMemBnd ⊢
        linarith only [hMemBnd])
      (by dsimp only [stepP]; ring)
      (xs := (initW.drop (2 * k + 1 + 2 * lQ)).take lQ)
      (fun mem env hb0 ⟨heud, ha0⟩ =>
        qbP1_initSlice hb0 (by dsimp only [lQ]; linarith only [])
          (by rw [ha0, hb0.huB]; simp only [Nat.add_assoc])
          (by rw [qbP1_eud_rA4 heud, hb0.hbw, hb0.hlQ]))
      (fun s s' env oP hfr hb0 ⟨heud, _⟩ hg har => by
        refine ⟨hUDF (by decide) (by decide) (by decide) hfr heud,
          (by rw [Function.update_self]; exact hg), ?_⟩
        rw [Function.update_self]
        have hbwE : env rBw = bw := hb0.hbw.trans (by rw [hb0.hlQ])
        rw [hbwE, hb0.hlQ] at har; exact har)
  let ΔCP6 := ΔCP5 + stepP + 36
  have hsUK : MiniStateOk lib (qbSet rA0
        (.bin .add (.var rUBase) (.bin .add (.const 1) (.bin .mul (.const 3) (.var rLQ)))))
      cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP5 + stepP) EUW)
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP6
        (fun mem env => EUW mem env ∧ env rA0 = env rUBase + (1 + 3 * lQ))) 18 :=
    qb0_setVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        dsimp only [ΔCP6, ΔCP5, ΔCP4e, ΔCP0, stepC, stepP] at hMemBnd ⊢
        dsimp only [MiniExpr.memCost]; linarith only [hMemBnd])
      (fun mem env hb0 _ => by
        dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
        have hi2 := hb0.hInitArr.2.1
        rw [hb0.hlH, hb0.hcfg, hb0.hlQ, List.length_map, List.length_range] at hi2
        have h3w : 3 < 2 ^ cfg.W := by have := hb0.hwBnd; omega
        have hub := hb0.huB; have hlqq := hb0.hlQ
        exact ⟨Or.inl rfl, trivial, ⟨Or.inl rfl, by omega, ⟨Or.inr (Or.inr (Or.inl rfl)),
          h3w, trivial, by omega⟩, by omega⟩, by omega⟩)
      (fun s s' env hfr hb0 hex => by
        refine ⟨hUWF (by decide) (by decide) (by decide) hfr hex, ?_⟩
        rw [Function.update_self, Function.update_of_ne (by decide)]
        dsimp only [MiniExpr.eval, miniBinEval]; rw [hb0.hlQ])
  have hpUK : MiniStateOk lib (qbCall offs.offQBCopyPad rUKHW
        [.var rA0, .const 0, .var rLQ, .var rA4, .var rBw]) cfg dataBits witBits
      (QBState0Ex cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs ΔCP6
        (fun mem env => EUW mem env ∧ env rA0 = env rUBase + (1 + 3 * lQ)))
      (QBState0Ex _ OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (ΔCP6 + stepP) EUK)
      ((k + 2) * 65 + 160) :=
    qb0_copyPad (iOut := rUKHW) (srcR := rA0) (padR := rA4)
      (by decide) (by decide) (by decide) hSpec.hCopy (maxCopy := k + 2) (maxDst := 7 * (k + 2))
      (by
        dsimp only [ΔCP6, ΔCP5, ΔCP4e, ΔCP0, stepC, stepP] at hMemBnd ⊢
        linarith only [hMemBnd])
      (by dsimp only [stepP]; ring)
      (xs := (initW.drop (2 * k + 1 + 3 * lQ)).take lQ)
      (fun mem env hb0 ⟨heuw, ha0⟩ =>
        qbP1_initSlice hb0 (by dsimp only [lQ]; linarith only [])
          (by rw [ha0, hb0.huB]; simp only [Nat.add_assoc])
          (by rw [qbP1_eud_rA4 heuw.1, hb0.hbw, hb0.hlQ]))
      (fun s s' env oP hfr hb0 ⟨heuw, _⟩ hg har => by
        refine ⟨hUWF (by decide) (by decide) (by decide) hfr heuw,
          (by rw [Function.update_self]; exact hg), ?_⟩
        rw [Function.update_self]
        have hbwE : env rBw = bw := hb0.hbw.trans (by rw [hb0.hlQ])
        rw [hbwE, hb0.hlQ] at har; exact har)
  exact (miniStateOk_mono (c' := 2 * ((k + 2) * 65 + 160) + 36)
    (fun _ h => h)
    (fun s ⟨Mut, env, hO, hBM, hmf, hbm, hb0, hs0, hfp, hb2, heuk⟩ => by
      have hbwEq : env rBw = bw := hb0.hbw.trans (by rw [hb0.hlQ])
      have hlHEq : env rLHalf = lHalf := by rw [hb0.hlH, hb0.hcfg, hb0.hlQ]
      let eUW := heuk.1; let eUD := eUW.1; let eUS := eUD.1; let eH := eUS.1
      let eD := eH.1; let eV := eD.1; let eP := eV.1; let e4 := eP.1
      let e3 := e4.1; let e2 := e3.1; let e1 := e2.1
      have hb1 : QBBase1 cfg s.mem k bPtr gatesPtr maxGates env :=
        ⟨hb0, e1.1, e2.2.1, e3.2.1, e4.2.1,
         eV.2.1, eD.2.1, eH.2.1, eUD.2.1, eUW.2.1, heuk.2.1,
         by rw [hbwEq]; exact e1.2, by rw [hbwEq]; exact e2.2.2,
         by rw [hbwEq]; exact e3.2.2, by rw [hbwEq]; exact e4.2.2,
         by rw [hbwEq, hb0.hlQ, hlHEq]; exact eV.2.2,
         by rw [hbwEq, hb0.hlQ, hlHEq]; exact eD.2.2,
         by rw [hbwEq, hb0.hlQ, hlHEq]; exact eH.2.2,
         by rw [hbwEq, hb0.hlQ, hlHEq]; exact eUD.2.2,
         by rw [hbwEq, hb0.hlQ, hlHEq]; exact eUW.2.2,
         by rw [hbwEq, hb0.hlQ, hlHEq]; exact heuk.2.2⟩
      have hDel : ΔCP6 + stepP ≤ 24576 * (k + 2) ^ 3 + 5500 * (k + 2) + 4600 := by
        dsimp only [ΔCP6, ΔCP5, ΔCP4e, ΔCP0, Δ0, stepC, stepP]
        linarith only []
      refine ⟨Mut, env, hO, hBM,
        ⟨hmf.1, hmf.2.1, by have := hmf.2.2; linarith only [this, hDel]⟩,
        by rw [hlHEq] at hbm; exact hbm, hb1, hs0, hfp, hb2,
        by rw [hlHEq]; exact qGateInv_refl _, ?_⟩
      exact ⟨eUS.2.1, by rw [hbwEq, hb0.hlQ, hlHEq]; exact eUS.2.2⟩)
    (by linarith only)
    (miniStateOk_seq hsUW (miniStateOk_seq hpUW (miniStateOk_seq hsUK hpUK))))
    hext hc hrel hlen hpc hStart hcont

attribute [local irreducible] qbCall qbSet qBuildConstVecBE in
theorem qbP1_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib (qbP1Body offs) cfg dataBits witBits
      (QBState0 cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 5500 * (k + 2) + 4600)
        ⟨2 + (2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1))), []⟩
        (fun mem env =>
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
          ArrOk cfg mem (env rT0)
            (qbCopyPadList
              ((((List.range (env rLHalf)).map (2 + ·)).drop (2 * k + 1)).take (env rLQ))
              (env rBw) (env rLQ))))
      (2200 * (k + 2) + 1800) := by
  have hAll : MiniStateOk lib _ cfg dataBits witBits
      (QBState0 cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
        s0 vs cs (24576 * (k + 2) ^ 3 + 5500 * (k + 2) + 4600)
        ⟨2 + (2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1))), []⟩
        (fun mem env =>
          gatesPtr + 3 * (8192 * (k + 2) ^ 3) ≤ env rT0 ∧
          ArrOk cfg mem (env rT0)
            (qbCopyPadList
              ((((List.range (env rLHalf)).map (2 + ·)).drop (2 * k + 1)).take (env rLQ))
              (env rBw) (env rLQ))))
      (2200 * (k + 2) + 1800) :=
    miniStateOk_mono (c' := 2200 * (k + 2) + 1800) (fun _ h => h) (fun _ h => h)
      (by linarith only)
      (miniStateOk_seq (qbP1_consts offs hSpec hMem)
        (miniStateOk_seq (qbP1_padsA offs hSpec hMem)
          (miniStateOk_seq (qbP1_padsB offs hSpec hMem) (qbP1_padsC offs hSpec hMem))))
  rwa [qbSeqs_append, qbSeqs_append, qbSeqs_append] at hAll

end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
