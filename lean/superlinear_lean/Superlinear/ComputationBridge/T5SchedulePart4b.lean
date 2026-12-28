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

public import Superlinear.ComputationBridge.T5SchedulePart4a

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

theorem qb_k2_le_cube (k : ℕ) : k + 2 ≤ (k + 2) ^ 3 := by
  have h1 : 1 ≤ (k + 2) * (k + 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  calc k + 2 = (k + 2) * 1 := (Nat.mul_one _).symm
    _ ≤ (k + 2) * ((k + 2) * (k + 2)) := Nat.mul_le_mul_left _ h1
    _ = (k + 2) ^ 3 := by ring

structure QBBase0 (cfg : MiniCfg) (mem : List ℕ) (k bPtr gatesPtr maxGates : ℕ)
    (env : Fin 56 → ℕ) : Prop where
  hk : env rK = k
  hlQ : env rLQ = Nat.clog 2 (k + 2)
  hcfg : env rCfgBits = 1 + 4 * env rLQ + 3 * (k + 1)
  hlH : env rLHalf = 2 * k + 3 * env rCfgBits
  hbw : env rBw =
    max (2 * env rLQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + env rLQ) + k + 4))
  hmax : env rMaxG = maxGates
  hb : env rBPtr = bPtr
  hg : env rGPtr = gatesPtr
  huB : env rUBase = env rInit + 2 * k
  hvB : env rVBase = env rUBase + env rCfgBits
  hwBnd : 65536 * (k + 2) ^ 3 < 2 ^ cfg.W
  hbDisj : bPtr + 2 ≤ gatesPtr
  hInitLo : gatesPtr + 3 * maxGates ≤ env rInit
  hWtHLo : gatesPtr + 3 * maxGates ≤ env rWtHi
  hWtLLo : gatesPtr + 3 * maxGates ≤ env rWtLo
  hSinkLo : gatesPtr + 3 * maxGates ≤ env rCfgSink
  hInitArr : ArrOk cfg mem (env rInit) ((List.range (env rLHalf)).map (2 + ·))
  hWtHArr : ArrOk cfg mem (env rWtHi)
    ((List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * env rLQ + 2 * c)
  hWtLArr : ArrOk cfg mem (env rWtLo)
    ((List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * env rLQ + (2 * c + 1))
  hSinkArr : ArrOk cfg mem (env rCfgSink) ([1] ++ List.replicate (env rCfgBits - 1) 0)

structure QBBase1 (cfg : MiniCfg) (mem : List ℕ) (k bPtr gatesPtr maxGates : ℕ)
    (env : Fin 56 → ℕ) extends QBBase0 cfg mem k bPtr gatesPtr maxGates env where
  hV0Lo : gatesPtr + 3 * maxGates ≤ env rVec0
  hV1Lo : gatesPtr + 3 * maxGates ≤ env rVec1
  hVKLo : gatesPtr + 3 * maxGates ≤ env rVecK
  hVK1Lo : gatesPtr + 3 * maxGates ≤ env rVecKP1
  hVPLo : gatesPtr + 3 * maxGates ≤ env rVProgW
  hDLLo : gatesPtr + 3 * maxGates ≤ env rDLenW
  hHLLo : gatesPtr + 3 * maxGates ≤ env rHLenW
  hUDLo : gatesPtr + 3 * maxGates ≤ env rUDHW
  hUWLo : gatesPtr + 3 * maxGates ≤ env rUWHW
  hUKLo : gatesPtr + 3 * maxGates ≤ env rUKHW
  hV0Arr : ArrOk cfg mem (env rVec0) (qBuildConstVecBE (env rBw) 0)
  hV1Arr : ArrOk cfg mem (env rVec1) (qBuildConstVecBE (env rBw) 1)
  hVKArr : ArrOk cfg mem (env rVecK) (qBuildConstVecBE (env rBw) k)
  hVK1Arr : ArrOk cfg mem (env rVecKP1) (qBuildConstVecBE (env rBw) (k + 1))
  hVPArr : ArrOk cfg mem (env rVProgW)
    (List.replicate (env rBw - env rLQ) 0 ++
      ((((List.range (env rLHalf)).map (2 + ·)).drop 0).take (env rLQ)))
  hDLArr : ArrOk cfg mem (env rDLenW)
    (List.replicate (env rBw - env rLQ) 0 ++
      ((((List.range (env rLHalf)).map (2 + ·)).drop (env rLQ)).take (env rLQ)))
  hHLArr : ArrOk cfg mem (env rHLenW)
    (List.replicate (env rBw - env rLQ) 0 ++
      ((((List.range (env rLHalf)).map (2 + ·)).drop (2 * env rLQ)).take (env rLQ)))
  hUDArr : ArrOk cfg mem (env rUDHW)
    (List.replicate (env rBw - env rLQ) 0 ++
      ((((List.range (env rLHalf)).map (2 + ·)).drop (2 * k + 1 + env rLQ)).take (env rLQ)))
  hUWArr : ArrOk cfg mem (env rUWHW)
    (List.replicate (env rBw - env rLQ) 0 ++
      ((((List.range (env rLHalf)).map (2 + ·)).drop (2 * k + 1 + 2 * env rLQ)).take (env rLQ)))
  hUKArr : ArrOk cfg mem (env rUKHW)
    (List.replicate (env rBw - env rLQ) 0 ++
      ((((List.range (env rLHalf)).map (2 + ·)).drop (2 * k + 1 + 3 * env rLQ)).take (env rLQ)))

private theorem qbArr_frame {cfg : MiniCfg} {_Mut : ℕ → Prop} {s0 s1 : MiniState}
    {fp bPtr gatesPtr maxGates ptr : ℕ} {xs : List ℕ}
    (hfr : MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 56))
      s0 s1)
    (hfp : fp + 56 ≤ bPtr) (hb : bPtr + 2 ≤ gatesPtr) (hg : gatesPtr + 3 * maxGates ≤ ptr)
    (ha : ArrOk cfg s0.mem ptr xs) :
    ArrOk cfg s1.mem ptr xs :=
  arrOk_frameDisj hfr (fun _ _ h => by rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega)
    ha

theorem qbArr_frameF {cfg : MiniCfg} {s0 s1 : MiniState} {fp ptr : ℕ} {xs : List ℕ}
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s0 s1)
    (hfp : fp + 56 ≤ ptr) (ha : ArrOk cfg s0.mem ptr xs) : ArrOk cfg s1.mem ptr xs :=
  arrOk_frameDisj hfr (fun _ _ h => by omega) ha

theorem qbBase0_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {k bPtr gatesPtr maxGates : ℕ} {env : Fin 56 → ℕ}
    (hfr : MemFrame cfg.M Mut s0 s1)
    (hdisj : ∀ a, gatesPtr + 3 * maxGates ≤ a → ¬ Mut a)
    (hb : QBBase0 cfg s0.mem k bPtr gatesPtr maxGates env) :
    QBBase0 cfg s1.mem k bPtr gatesPtr maxGates env :=
  ⟨hb.hk, hb.hlQ, hb.hcfg, hb.hlH, hb.hbw, hb.hmax, hb.hb, hb.hg, hb.huB, hb.hvB, hb.hwBnd,
   hb.hbDisj, hb.hInitLo, hb.hWtHLo, hb.hWtLLo, hb.hSinkLo,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hInitLo; omega)) hb.hInitArr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hWtHLo; omega)) hb.hWtHArr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hWtLLo; omega)) hb.hWtLArr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hSinkLo; omega)) hb.hSinkArr⟩

private theorem qbBase0_update {cfg : MiniCfg} {mem : List ℕ}
    {k bPtr gatesPtr maxGates : ℕ} {env : Fin 56 → ℕ} {j : Fin 56} (hj : 24 ≤ j.1) (v : ℕ)
    (hb : QBBase0 cfg mem k bPtr gatesPtr maxGates env) :
    QBBase0 cfg mem k bPtr gatesPtr maxGates (Function.update env j v) := by
  have hu : ∀ r : Fin 56, r.1 < 12 → Function.update env j v r = env r := by
    intro r hr
    rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]
  have hu2 : Function.update env j v rUBase = env rUBase := by
    have hne : rUBase ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp only [rUBase] at this; omega
    rw [Function.update_of_ne hne]
  have hu3 : Function.update env j v rVBase = env rVBase := by
    have hne : rVBase ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp only [rVBase] at this; omega
    rw [Function.update_of_ne hne]
  refine ⟨by rw [hu rK (by decide)]; exact hb.hk,
   by rw [hu rLQ (by decide)]; exact hb.hlQ,
   by rw [hu rCfgBits (by decide), hu rLQ (by decide)]; exact hb.hcfg,
   by rw [hu rLHalf (by decide), hu rCfgBits (by decide)]; exact hb.hlH,
   by rw [hu rBw (by decide), hu rLQ (by decide)]; exact hb.hbw,
   by rw [hu rMaxG (by decide)]; exact hb.hmax,
   by rw [hu rBPtr (by decide)]; exact hb.hb,
   by rw [hu rGPtr (by decide)]; exact hb.hg,
   by rw [hu2, hu rInit (by decide)]; exact hb.huB,
   by rw [hu3, hu2, hu rCfgBits (by decide)]; exact hb.hvB,
   hb.hwBnd, hb.hbDisj,
   by rw [hu rInit (by decide)]; exact hb.hInitLo,
   by rw [hu rWtHi (by decide)]; exact hb.hWtHLo,
   by rw [hu rWtLo (by decide)]; exact hb.hWtLLo,
   by rw [hu rCfgSink (by decide)]; exact hb.hSinkLo,
   by rw [hu rInit (by decide), hu rLHalf (by decide)]; exact hb.hInitArr,
   by rw [hu rWtHi (by decide), hu rLQ (by decide)]; exact hb.hWtHArr,
   by rw [hu rWtLo (by decide), hu rLQ (by decide)]; exact hb.hWtLArr,
   by rw [hu rCfgSink (by decide), hu rCfgBits (by decide)]; exact hb.hSinkArr⟩

theorem qbBase1_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {k bPtr gatesPtr maxGates : ℕ} {env : Fin 56 → ℕ}
    (hfr : MemFrame cfg.M Mut s0 s1)
    (hdisj : ∀ a, gatesPtr + 3 * maxGates ≤ a → ¬ Mut a)
    (hb : QBBase1 cfg s0.mem k bPtr gatesPtr maxGates env) :
    QBBase1 cfg s1.mem k bPtr gatesPtr maxGates env :=
  ⟨qbBase0_frame hfr hdisj hb.toQBBase0,
   hb.hV0Lo, hb.hV1Lo, hb.hVKLo, hb.hVK1Lo, hb.hVPLo, hb.hDLLo, hb.hHLLo,
   hb.hUDLo, hb.hUWLo, hb.hUKLo,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hV0Lo; omega)) hb.hV0Arr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hV1Lo; omega)) hb.hV1Arr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hVKLo; omega)) hb.hVKArr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hVK1Lo; omega)) hb.hVK1Arr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hVPLo; omega)) hb.hVPArr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hDLLo; omega)) hb.hDLArr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hHLLo; omega)) hb.hHLArr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hUDLo; omega)) hb.hUDArr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hUWLo; omega)) hb.hUWArr,
   arrOk_frameDisj hfr (fun _ _ => hdisj _ (by have := hb.hUKLo; omega)) hb.hUKArr⟩

theorem qbBase1_update {cfg : MiniCfg} {mem : List ℕ}
    {k bPtr gatesPtr maxGates : ℕ} {env : Fin 56 → ℕ} {j : Fin 56} (hj : 24 ≤ j.1) (v : ℕ)
    (hb : QBBase1 cfg mem k bPtr gatesPtr maxGates env) :
    QBBase1 cfg mem k bPtr gatesPtr maxGates (Function.update env j v) := by
  have hu : ∀ r : Fin 56, r.1 < 24 → Function.update env j v r = env r := by
    intro r hr
    rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]
  refine ⟨qbBase0_update (by omega) v hb.toQBBase0,
   by rw [hu rVec0 (by decide)]; exact hb.hV0Lo,
   by rw [hu rVec1 (by decide)]; exact hb.hV1Lo,
   by rw [hu rVecK (by decide)]; exact hb.hVKLo,
   by rw [hu rVecKP1 (by decide)]; exact hb.hVK1Lo,
   by rw [hu rVProgW (by decide)]; exact hb.hVPLo,
   by rw [hu rDLenW (by decide)]; exact hb.hDLLo,
   by rw [hu rHLenW (by decide)]; exact hb.hHLLo,
   by rw [hu rUDHW (by decide)]; exact hb.hUDLo,
   by rw [hu rUWHW (by decide)]; exact hb.hUWLo,
   by rw [hu rUKHW (by decide)]; exact hb.hUKLo,
   by rw [hu rVec0 (by decide), hu rBw (by decide)]; exact hb.hV0Arr,
   by rw [hu rVec1 (by decide), hu rBw (by decide)]; exact hb.hV1Arr,
   by rw [hu rVecK (by decide), hu rBw (by decide)]; exact hb.hVKArr,
   by rw [hu rVecKP1 (by decide), hu rBw (by decide)]; exact hb.hVK1Arr,
   by rw [hu rVProgW (by decide), hu rBw (by decide), hu rLQ (by decide), hu rLHalf (by decide)]
      exact hb.hVPArr,
   by rw [hu rDLenW (by decide), hu rBw (by decide), hu rLQ (by decide), hu rLHalf (by decide)]
      exact hb.hDLArr,
   by rw [hu rHLenW (by decide), hu rBw (by decide), hu rLQ (by decide), hu rLHalf (by decide)]
      exact hb.hHLArr,
   by rw [hu rUDHW (by decide), hu rBw (by decide), hu rLQ (by decide), hu rLHalf (by decide)]
      exact hb.hUDArr,
   by rw [hu rUWHW (by decide), hu rBw (by decide), hu rLQ (by decide), hu rLHalf (by decide)]
      exact hb.hUWArr,
   by rw [hu rUKHW (by decide), hu rBw (by decide), hu rLQ (by decide), hu rLHalf (by decide)]
      exact hb.hUKArr⟩

def QBState (cfg : MiniCfg) (OuterMut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp k bPtr gatesPtr maxGates : ℕ) (s0 : MiniState) (vs cs : List ℕ) (Δ : ℕ)
    (qb : QCircuitBuilder) (Extra : List ℕ → (Fin 56 → ℕ) → Prop) (s : MiniState) : Prop :=
  ∃ Mut env,
    (∀ a, OuterMut a → Mut a) ∧
    (∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧
    s0.mem.length ≤ bPtr ∧ fp + 56 ≤ bPtr ∧ bPtr + 2 ≤ gatesPtr ∧
    qGateInv ⟨2 + env rLHalf, []⟩ qb ∧
    Extra s.mem env

theorem qbStep_setVar {lib : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ extraM timeB : ℕ}
    {qb : QCircuitBuilder} {i : Fin 56} (hi : 24 ≤ i.1) {e : MiniExpr 56}
    {Extra1 Extra2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hM : e.memCost + 10 ≤ extraM) (hT : e.timeCost + 5 ≤ timeB)
    (hMax : s0.mem.length + Δ + e.memCost + 14 ≤ cfg.maxMem)
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → Extra1 mem env →
      e.safe cfg witBits mem env)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 56) s s' →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env →
      Extra1 s.mem env →
      Extra2 s'.mem (Function.update env i (e.eval cfg witBits s.mem env))) :
    MiniStateOk lib (qbSet i e) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb Extra1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + extraM) qb Extra2) timeB := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ Extra1 s.mem env
  have hStep : MiniStateOk lib (seqMini (e.compile 0) (setLocalProg 0 i.1)) cfg dataBits witBits
      P0 (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + extraM) qb Extra2) (e.timeCost + 5) :=
    mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut)
    (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := i) (e := e)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + extraM) qb Extra2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have := hf.2.2
      exact ⟨hf, hPre s.mem env hb1S hexS, by omega⟩)
    (fun s s' ⟨hf, hbmS, hb1S, hexS⟩ hf' hfr => by
      rw [miniFrameOk_readEnv_eq hf.1] at hf'
      refine ⟨Mut, Function.update env i (e.eval cfg witBits s.mem env), hOut, hBM,
        ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
        builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmS,
        qbBase1_update hi _ (qbBase1_frame hfr (fun a ha => by omega) hb1S),
        hs0b, hfp, hb2, by
          have hu : Function.update env i (e.eval cfg witBits s.mem env) rLHalf = env rLHalf := by
            rw [Function.update_of_ne (fun h => by
              have := congrArg Fin.val h; dsimp only [rLHalf] at this; omega)]
          rw [hu]; exact hgi,
        hPost s s' env hfr hbmS hb1S hexS⟩)
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hT hStep)
    hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_gate {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {w1E w2E : MiniExpr 56} {w1 w2 mask : ℕ}
    (hG : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG, w1E, w2E, .const mask] ≤ 48)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG, w1E, w2E, .const mask] ≤ 24)
    (hMask : mask < 16)
    (hMax : s0.mem.length + Δ + 420 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 1 ≤ maxGates ∧ qb.nextWire + 1 < 2 ^ cfg.W)
    {Extra1 Extra2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → Extra1 mem env →
      w1E.safe cfg witBits mem env ∧ w2E.safe cfg witBits mem env ∧
      w1E.eval cfg witBits mem env = w1 ∧ w2E.eval cfg witBits mem env = w2 ∧
      w1 < 2 ^ cfg.W ∧ w2 < 2 ^ cfg.W)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 56))
        s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env →
      Extra1 s.mem env →
      Extra2 s'.mem (Function.update env iOut (qBuildGateMask qb w1 w2 mask).2)) :
    MiniStateOk lib (qbG qbGateOff iOut w1E w2E mask) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb Extra1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs (Δ + 410)
        (qBuildGateMask qb w1 w2 mask).1 Extra2) 220 := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ Extra1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callGate hG hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG)
    (w1E := w1E) (w2E := w2E) (maskE := .const mask)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + 410) (qBuildGateMask qb w1 w2 mask).1 Extra2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hs := hPre s.mem env hb1S hexS
      have hmskS : (MiniExpr.const mask : MiniExpr 56).safe cfg witBits s.mem env :=
        lt_trans hMask (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5))
      have hmS := hf.2.2
      dsimp only
      rw [hb1S.hb, hb1S.hg, hb1S.hmax, hs.2.2.1, hs.2.2.2.1]
      exact ⟨qb, hf, hs.1, hs.2.1, hmskS, hs.2.2.2.2.1, hs.2.2.2.2.2, hMask, hbmS,
        hBd.1, hBd.2, hBM, by omega⟩)
    (fun s s' qbS ⟨hf, hbmS, hb1S, hexS⟩ hbmS' hf' hfr hbm' => by
      rw [miniFrameOk_readEnv_eq hf.1] at hf' hfr hbm' hbmS'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hs := hPre s.mem env hb1S hexS
      have hmV : (MiniExpr.const mask : MiniExpr 56).eval cfg witBits s.mem env = mask := rfl
      rw [hs.2.2.1, hs.2.2.2.1, hmV] at hbm'
      have hNw : qb.nextWire = (qBuildGateMask qb w1 w2 mask).2 := rfl
      rw [hNw] at hf'
      refine ⟨Mut, Function.update env iOut (qBuildGateMask qb w1 w2 mask).2, hOut, hBM,
        hf', hbm', qbBase1_update hi _ (qbBase1_frame hfr (fun a ha => by
          have := hfp; have := hb1S.hbDisj
          intro hm; rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega) hb1S),
        hs0b, hfp, hb2, by
          have hu : Function.update env iOut (qBuildGateMask qb w1 w2 mask).2 rLHalf =
              env rLHalf :=
            Function.update_of_ne (fun h => by
              have hrl : rLHalf.1 < 12 := by decide
              have := congrArg Fin.val h; omega) _ _
          rw [hu]; exact qGateInv_trans hgi (qBuildGateMask_gateInv _ _ _ _),
        hPost s s' env hfr hb1S hexS⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_notBoth {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ : ℕ}
    {qb : QCircuitBuilder} {iOut xReg yReg : Fin 56}
    (hG : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hiO : 24 ≤ iOut.1) (_hx : xReg ≠ rT9) (_hy : yReg ≠ rT9) (_hiT : iOut ≠ rT9)
    {x y : ℕ}
    (hMax : s0.mem.length + Δ + 850 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 2 ≤ maxGates ∧ qb.nextWire + 2 < 2 ^ cfg.W)
    {Extra1 Extra2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → Extra1 mem env →
      env xReg = x ∧ env yReg = y ∧ x < 2 ^ cfg.W ∧ y < 2 ^ cfg.W)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 56))
        s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env →
      Extra1 s.mem env →
      let (qb1, w1) := qBuildGateMask qb x y 8
      let (_qb2, w2) := qBuildGateMask qb1 w1 w1 3
      Extra2 s'.mem (Function.update (Function.update env rT9 w1) iOut w2)) :
    MiniStateOk lib (qbNotBoth qbGateOff iOut (.var xReg) (.var yReg)) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb Extra1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs (Δ + 820)
        (let (qb1, w1) := qBuildGateMask qb x y 8; (qBuildGateMask qb1 w1 w1 3).1) Extra2)
      440 := by
  let r1 := qBuildGateMask qb x y 8
  let r2 := qBuildGateMask r1.1 r1.2 r1.2 3
  let MidExtra : List ℕ → (Fin 56 → ℕ) → Prop := fun mem env =>
    ∃ s1 env0,
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 56))
        s1 { mem := mem, pc := 0, sp := 0, csp := 0 } ∧
      QBBase1 cfg s1.mem k bPtr gatesPtr maxGates env0 ∧ Extra1 s1.mem env0 ∧
      env = Function.update env0 rT9 r1.2
  have h1 : MiniStateOk lib (qbG qbGateOff rT9 (.var xReg) (.var yReg) 8) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb Extra1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs (Δ + 410)
        r1.1 MidExtra) 220 :=
    qbStep_gate (w1 := x) (w2 := y) (mask := 8) (by decide) hG
      (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
      (by decide)
      (by omega) (by omega)
      (fun mem env hb hex => by
        obtain ⟨hxE, hyE, hxW, hyW⟩ := hPre mem env hb hex
        exact ⟨trivial, trivial, hxE, hyE, hxW, hyW⟩)
      (fun s s' env hfr hb hex => ⟨s, env, ⟨hfr.1, fun a ha hna hne => hfr.2 a ha hna hne⟩,
        hb, hex, rfl⟩)
  have h1W : r1.2 < 2 ^ cfg.W := by
    have hgn : r1.2 = qb.nextWire := by simp [r1, qBuildGateMask, qBuildGate]
    omega
  have h1B : r1.1.gates.length + 1 ≤ maxGates ∧ r1.1.nextWire + 1 < 2 ^ cfg.W := by
    have hg : r1.1.gates.length = qb.gates.length + 1 ∧ r1.1.nextWire = qb.nextWire + 1 := by
      simp [r1, qBuildGateMask, qBuildGate]
    omega
  have h2 : MiniStateOk lib (qbG qbGateOff iOut (.var rT9) (.var rT9) 3) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs (Δ + 410)
        r1.1 MidExtra)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs (Δ + 820)
        r2.1 Extra2) 220 :=
    qbStep_gate (w1 := r1.2) (w2 := r1.2) (mask := 3) hiO hG (by decide) (by decide) (by decide)
      (by linarith only [hMax]) h1B
      (fun mem env hb ⟨_, env0, _, _, _, henv⟩ => by
        subst henv; dsimp only [MiniExpr.safe, MiniExpr.eval]; rw [Function.update_self]
        exact ⟨trivial, trivial, rfl, rfl, h1W, h1W⟩)
      (fun s s' env hfr2 hb2 ⟨s1, env0, hfr1, hb1, hex1, henv⟩ => by
        subst henv
        have hfr12 : MemFrame cfg.M
            (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 56)) s1 s' :=
          ⟨le_trans hfr1.1 hfr2.1, fun a ha hna hneM =>
            (hfr2.2 a (lt_of_lt_of_le ha hfr1.1) hna hneM).trans (hfr1.2 a ha hna hneM)⟩
        exact hPost s1 s' env0 hfr12 hb1 hex1)
  intro code_ hxt_
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq h1 h2) hxt_

theorem qbStep_andFold {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hiO : 24 ≤ iOut.1) (regs : List (Fin 56))
    (hNoSelf : iOut ∉ regs)
    (hG : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hMax : s0.mem.length + Δ + 20 + regs.length * 420 ≤ cfg.maxMem)
    (hBd : qb.gates.length + regs.length ≤ maxGates ∧ qb.nextWire + regs.length < 2 ^ cfg.W)
    {ExtraBase : List ℕ → (Fin 56 → ℕ) → Prop}
    {ws : List ℕ} (hWsLen : ws.length = regs.length)
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → ExtraBase mem env →
      regs.map env = ws ∧ ∀ w ∈ ws, w < 2 ^ cfg.W)
    (hExtraFrame : ∀ s s' env v,
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 56))
        s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → ExtraBase s.mem env →
      ExtraBase s'.mem (Function.update env iOut v)) :
    MiniStateOk lib (qbAndFold qbGateOff iOut regs) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb ExtraBase)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 12 + regs.length * 410) (qFoldListPure qb ws 8 1).1
        (fun mem env => ExtraBase mem env ∧ env iOut = (qFoldListPure qb ws 8 1).2))
      (6 + regs.length * 220) := by
  have hFoldAux : ∀ (rs : List (Fin 56)) (vs0 : List ℕ) (qb0 : QCircuitBuilder) (init0 Δ0 : ℕ),
      iOut ∉ rs → vs0.length = rs.length → init0 < 2 ^ cfg.W →
      s0.mem.length + Δ0 + 8 + rs.length * 420 ≤ cfg.maxMem →
      qb0.gates.length + rs.length ≤ maxGates ∧ qb0.nextWire + rs.length < 2 ^ cfg.W →
      (∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → ExtraBase mem env →
        rs.map env = vs0 ∧ ∀ w ∈ vs0, w < 2 ^ cfg.W) →
      MiniStateOk lib (qbAndFoldList qbGateOff iOut rs) cfg dataBits witBits
        (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ0 qb0
          (fun mem env => ExtraBase mem env ∧ env iOut = init0))
        (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
          (Δ0 + rs.length * 410) (qFoldListPure qb0 vs0 8 init0).1
          (fun mem env => ExtraBase mem env ∧ env iOut = (qFoldListPure qb0 vs0 8 init0).2))
        (rs.length * 220) := by
    intro rs
    induction rs with
    | nil =>
      intro vs0 qb0 init0 Δ0 _ hL _ _ _ _
      cases vs0 with
      | nil =>
        simp only [qbAndFoldList, List.length_nil, Nat.zero_mul, Nat.add_zero, qFoldListPure]
        exact miniStateOk_nil
      | cons => cases hL
    | cons r rs ih =>
      intro vs0 qb0 init0 Δ0 hNo hL hInitW hM0 hB0 hPre0
      cases vs0 with
      | nil => cases hL
      | cons v vs1 =>
        simp only [List.length_cons] at hL hM0 hB0 ⊢
        have hNoR : r ≠ iOut := fun h => hNo (by simp [h])
        have hNoS : iOut ∉ rs := fun h => hNo (List.mem_cons_of_mem r h)
        let qb1 := (qBuildGateMask qb0 init0 v 8).1
        let w1 := (qBuildGateMask qb0 init0 v 8).2
        have h1G : qb1.gates.length = qb0.gates.length + 1 := by
          simp [qb1, qBuildGateMask, qBuildGate]
        have h1N : qb1.nextWire = qb0.nextWire + 1 := by
          simp [qb1, qBuildGateMask, qBuildGate]
        have hw1W : w1 < 2 ^ cfg.W := by
          have : w1 = qb0.nextWire := by simp [w1, qBuildGateMask, qBuildGate]
          omega
        have hStep1 : MiniStateOk lib (qbG qbGateOff iOut (.var iOut) (.var r) 8)
            cfg dataBits witBits
            (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ0 qb0
              (fun mem env => ExtraBase mem env ∧ env iOut = init0))
            (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
              (Δ0 + 410) qb1 (fun mem env => ExtraBase mem env ∧ env iOut = w1)) 220 :=
          qbStep_gate (w1 := init0) (w2 := v) (mask := 8) hiO hG
            (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
            (by decide) (by omega) (by omega)
            (fun mem env hb ⟨hexB, hi⟩ => by
              have hp := hPre0 mem env hb hexB
              simp only [List.map_cons, List.cons.injEq] at hp
              exact ⟨trivial, trivial, hi, hp.1.1, hInitW, hp.2 v (by simp)⟩)
            (fun s s' env hfr hb ⟨hexB, _⟩ =>
              ⟨hExtraFrame s s' env w1 hfr hb hexB, Function.update_self _ _ _⟩)
        have hIH : MiniStateOk lib (qbAndFoldList qbGateOff iOut rs) cfg dataBits witBits
            (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
              (Δ0 + 410) qb1 (fun mem env => ExtraBase mem env ∧ env iOut = w1))
            (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
              (Δ0 + 410 + rs.length * 410) (qFoldListPure qb1 vs1 8 w1).1
              (fun mem env => ExtraBase mem env ∧ env iOut = (qFoldListPure qb1 vs1 8 w1).2))
            (rs.length * 220) :=
          ih vs1 qb1 w1 (Δ0 + 410) hNoS (by omega) hw1W (by omega) (by omega)
          (fun mem env hb hexB => by
            have hp := hPre0 mem env hb hexB
            simp only [List.map_cons, List.cons.injEq] at hp
            exact ⟨hp.1.2, fun w hw => hp.2 w (List.mem_cons_of_mem v hw)⟩)
        intro code_ hxt_
        refine miniStateOk_mono (fun _ h => h) ?_ ?_ (miniStateOk_seq hStep1 hIH) hxt_
        · intro s hs
          simpa [qb1, w1, qFoldListPure, Nat.add_mul, Nat.one_mul, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm] using hs
        · omega
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide : 1 < 32) (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
  have hInitSet : MiniStateOk lib (qbSet iOut (.const 1)) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb ExtraBase)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 12) qb (fun mem env => ExtraBase mem env ∧ env iOut = 1)) 6 :=
    qbStep_setVar hiO (by decide) (by decide)
      (by have hmc : (MiniExpr.const 1 : MiniExpr 56).memCost = 2 := rfl; omega)
      (fun _ _ _ _ => by dsimp only [MiniExpr.safe]; exact h1W)
      (fun s s' env hfr _ hb hex =>
        ⟨hExtraFrame s s' env 1
          ⟨hfr.1, fun a ha hna hne => hfr.2 a ha (fun h => hna (Or.inr h)) hne⟩ hb hex,
         Function.update_self _ _ _⟩)
  have hRest : MiniStateOk lib (qbAndFoldList qbGateOff iOut regs) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 12) qb (fun mem env => ExtraBase mem env ∧ env iOut = 1))
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 12 + regs.length * 410) (qFoldListPure qb ws 8 1).1
        (fun mem env => ExtraBase mem env ∧ env iOut = (qFoldListPure qb ws 8 1).2))
      (regs.length * 220) :=
    hFoldAux regs ws qb 1 (Δ + 12) hNoSelf hWsLen h1W (by omega) hBd hPre
  intro code_ hxt_
  refine miniStateOk_mono (fun _ h => h) ?_ ?_ (miniStateOk_seq hInitSet hRest) hxt_
  · intro s hs; simpa [Nat.add_assoc] using hs
  · omega

def QBState0 (cfg : MiniCfg) (OuterMut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp k bPtr gatesPtr maxGates : ℕ) (s0 : MiniState) (vs cs : List ℕ) (Δ : ℕ)
    (s : MiniState) : Prop :=
  ∃ Mut env,
    (∀ a, OuterMut a → Mut a) ∧
    (∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + env rLHalf, []⟩ ∧
    QBBase0 cfg s.mem k bPtr gatesPtr maxGates env ∧
    s0.mem.length ≤ bPtr ∧ fp + 56 ≤ bPtr ∧ bPtr + 2 ≤ gatesPtr

private def QBP0PostBuilder (cfg : MiniCfg) (OuterMut : ℕ → Prop)
    (dataBits witBits : ℕ → Bool) (fp k : ℕ) (s0 : MiniState) (vs cs : List ℕ)
    (s : MiniState) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  ∃ Mut env bPtr gatesPtr,
    (∀ a, OuterMut a → Mut a) ∧
    (∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs
      (24576 * (k + 2) ^ 3 + 360) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
    env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
    env rBw = bw ∧ env rMaxG = maxGates ∧ env rBPtr = bPtr ∧ env rGPtr = gatesPtr ∧
    s0.mem.length ≤ bPtr ∧ fp + 56 ≤ bPtr ∧ bPtr + 2 ≤ gatesPtr ∧
    gatesPtr + 3 * maxGates ≤ s.mem.length

private def QBP0PostInit (cfg : MiniCfg) (OuterMut : ℕ → Prop)
    (dataBits witBits : ℕ → Bool) (fp k : ℕ) (s0 : MiniState) (vs cs : List ℕ)
    (s : MiniState) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  ∃ Mut env bPtr gatesPtr,
    (∀ a, OuterMut a → Mut a) ∧
    (∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs
      (24576 * (k + 2) ^ 3 + 71 * lHalf + 470) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
    env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
    env rBw = bw ∧ env rMaxG = maxGates ∧ env rBPtr = bPtr ∧ env rGPtr = gatesPtr ∧
    env rUBase = env rInit + 2 * k ∧ env rVBase = env rUBase + cfgBits ∧
    s0.mem.length ≤ bPtr ∧ fp + 56 ≤ bPtr ∧ bPtr + 2 ≤ gatesPtr ∧
    gatesPtr + 3 * maxGates ≤ env rInit ∧
    ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
    env rInit + lHalf ≤ s.mem.length

private theorem of_ite_eq_zero {p : Prop} {d : Decidable p}
    (h : @ite ℕ p d 1 0 = 0) : ¬ p := fun hp => by
  cases d with
  | isTrue _ => exact one_ne_zero h
  | isFalse hn => exact hn hp

private theorem of_ite_ne_zero {p : Prop} {d : Decidable p}
    (h : @ite ℕ p d 1 0 ≠ 0) : p := by
  cases d with
  | isTrue hp => exact hp
  | isFalse _ => exact absurd rfl h

private theorem qbP0_s8to9 {lib : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hkW : 65536 * (k + 2) ^ 3 < 2 ^ cfg.W)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [qbAlloc rInit (.var rLHalf), qbSet rT2 (.const 0),
        whileMini ((MiniExpr.bin .lt (.var rT2) (.var rLHalf) : MiniExpr 56).compile 0)
          (seqMini (qbStore (.bin .add (.var rInit) (.var rT2)) (.bin .add (.const 2) (.var rT2)))
            (qbSet rT2 (.bin .add (.var rT2) (.const 1)))),
        qbSet rUBase (.bin .add (.var rInit) (.bin .mul (.const 2) (.var rK))),
        qbSet rVBase (.bin .add (.var rUBase) (.var rCfgBits))])
      cfg dataBits witBits
      (QBP0PostBuilder cfg OuterMut dataBits witBits fp k s0 vs cs)
      (QBP0PostInit cfg OuterMut dataBits witBits fp k s0 vs cs) (1200 * (k + 2) + 120) := by
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  have hbwB := buildQStep_bw_bounds k
  have hlQL : lQ ≤ k + 2 := hbwB.1
  have hcfgL : cfgBits ≤ 7 * (k + 2) := by dsimp only [cfgBits]; omega
  have hlHL : lHalf ≤ 23 * (k + 2) := by dsimp only [lHalf, cfgBits]; omega
  have hK3 : 8 ≤ (k + 2) ^ 3 := by
    have h2K : 2 ≤ k + 2 := by omega
    calc 8 = 2 * 2 * 2 := rfl
      _ ≤ (k + 2) * (k + 2) * (k + 2) := Nat.mul_le_mul (Nat.mul_le_mul h2K h2K) h2K
      _ = (k + 2) ^ 3 := by ring
  have hk13 : k + 2 ≤ (k + 2) ^ 3 := by
    have h1 : 1 ≤ (k + 2) * (k + 2) := Nat.mul_pos (by omega) (by omega)
    calc k + 2 = (k + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 2) * ((k + 2) * (k + 2)) := Nat.mul_le_mul_left _ h1
      _ = (k + 2) ^ 3 := by ring
  have hMemBnd :
      s0.mem.length + (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) + 100 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; linarith only [hMem, hk13]
  have h2W : 2 < 2 ^ cfg.W := by omega
  let PostInit := QBP0PostInit cfg OuterMut dataBits witBits fp k s0 vs cs
  intro code hext off ms b rem hc hrel hlen hpc
    ⟨Mut, env, bPtr, gatesPtr, hOut, hBM, hmf, hbm, hkE, hlQE, hcfgE, hlHE, hbwE, hmaxE,
      heB, heG, hs0b, hfpB, hbDisj, hgLen⟩ hcont
  let P8a : MiniState → Prop := fun s => ∃ initPtr,
    let MutI := fun a => Mut a ∨ (initPtr ≤ a ∧ a < initPtr + lHalf)
    MutFrameInv cfg MutI (fun _ => False) dataBits witBits fp 56 s0
      (Function.update env rInit initPtr) vs cs
      (24576 * (k + 2) ^ 3 + lHalf + 380) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
    gatesPtr + 3 * maxGates ≤ initPtr ∧ initPtr + lHalf ≤ s.mem.length
  have h8a : MiniStateOk lib (qbAlloc rInit (.var rLHalf)) cfg dataBits witBits
      (fun s => s = ms) P8a 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := Mut)
        (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rInit)
        (lenE := .var rLHalf) (P := fun s => s = ms) (envOf := fun _ => env)
        (Δ := 24576 * (k + 2) ^ 3 + 360) (Q := P8a)
        (fun s hs => by
          subst s; have := hmf.2.2; dsimp only [MiniExpr.eval, MiniExpr.memCost]
          rw [hlHE]; have := hMemBnd; have := hK3; exact ⟨hmf, trivial, by omega⟩)
        (fun s s' ptr hs hp1 _ hf' hfr hz => by
          subst s
          dsimp only [MiniExpr.eval, MiniExpr.memCost] at hf' hz
          rw [hlHE] at hf' hz
          have hpl : ptr + lHalf ≤ s'.mem.length := by
            have := hz (lHalf - 1) (by dsimp only [lHalf, cfgBits]; omega)
            have hlt := getElem?_some_lt this
            omega
          refine ⟨ptr, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
            builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
            le_trans hgLen hp1, hpl⟩))
  have h8to9 : MiniStateOk lib
      (qbSeqs [qbSet rT2 (.const 0),
        whileMini ((MiniExpr.bin .lt (.var rT2) (.var rLHalf) : MiniExpr 56).compile 0)
          (seqMini (qbStore (.bin .add (.var rInit) (.var rT2))
            (.bin .add (.const 2) (.var rT2)))
            (qbSet rT2 (.bin .add (.var rT2) (.const 1)))),
        qbSet rUBase (.bin .add (.var rInit) (.bin .mul (.const 2) (.var rK))),
        qbSet rVBase (.bin .add (.var rUBase) (.var rCfgBits))])
      cfg dataBits witBits P8a PostInit (1200 * (k + 2) + 100) := by
    intro c2 he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨initPtr, hmfI, hbmI, hgI, hlenI⟩ hco2
    let MutI := fun a => Mut a ∨ (initPtr ≤ a ∧ a < initPtr + lHalf)
    let envI := Function.update env rInit initPtr
    have heI : envI rInit = initPtr := Function.update_self _ _ _
    have heK : envI rK = k := by
      dsimp only [envI];
      rw [Function.update_of_ne (by decide)];
      exact hkE
    have heLQ : envI rLQ = lQ := by
      dsimp only [envI]; rw [Function.update_of_ne (by decide)]; exact hlQE
    have heCfg : envI rCfgBits = cfgBits := by
      dsimp only [envI]; rw [Function.update_of_ne (by decide)]; exact hcfgE
    have heLH : envI rLHalf = lHalf := by
      dsimp only [envI]; rw [Function.update_of_ne (by decide)]; exact hlHE
    have heBw : envI rBw = bw := by
      dsimp only [envI]; rw [Function.update_of_ne (by decide)]; exact hbwE
    have heMax : envI rMaxG = maxGates := by
      dsimp only [envI]; rw [Function.update_of_ne (by decide)]; exact hmaxE
    have heB : envI rBPtr = bPtr := by
      dsimp only [envI]; rw [Function.update_of_ne (by decide)]; exact heB
    have heG : envI rGPtr = gatesPtr := by
      dsimp only [envI]; rw [Function.update_of_ne (by decide)]; exact heG
    have hBMI : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
        MutI a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False) :=
      fun a ha => ⟨Or.inl (hBM a ha).1, (hBM a ha).2⟩
    let Inv1 : ℕ → MiniState → Prop := fun idx s =>
      idx ≤ lHalf ∧
      MutFrameInv cfg MutI (fun _ => False) dataBits witBits fp 56 s0
        (Function.update envI rT2 idx) vs cs
        (24576 * (k + 2) ^ 3 + lHalf + 392 + idx * 70) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
      initPtr + lHalf ≤ s.mem.length ∧
      ∀ j, j < idx → s.mem.getD (initPtr + j) 0 = 2 + j
    have h8b : MiniStateOk lib (qbSet rT2 (.const 0)) cfg dataBits witBits
        (fun s => s = m2) (Inv1 0) 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := MutI)
          (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rT2)
          (e := .const 0) (P := fun s => s = m2) (envOf := fun _ => envI)
          (Δ := 24576 * (k + 2) ^ 3 + lHalf + 380) (Q := Inv1 0)
          (fun s hs => by
            subst s; have := hmfI.2.2; have := hMemBnd; have := hK3; have := hlHL
            have h0W : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
            exact ⟨hmfI, h0W, by dsimp only [MiniExpr.memCost]; omega⟩)
          (fun s s' hs hf' hfr => by
            subst s
            have hmc0 : (MiniExpr.const 0 : MiniExpr 56).memCost = 2 := rfl
            refine ⟨Nat.zero_le _, ⟨hf'.1, hf'.2.1, by
              have := hf'.2.2; rw [hmc0] at this; omega⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBMI a ha).2.1) hbmI,
              le_trans hlenI hfr.1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩))
    let cond1 : MiniExpr 56 := .bin .lt (.var rT2) (.var rLHalf)
    let Inv1Ex : MiniState → Prop := fun s => ∃ idx, Inv1 idx s
    let BodyPre1 : MiniState → Prop := fun s => ∃ idx, idx < lHalf ∧
      MutFrameInv cfg MutI (fun _ => False) dataBits witBits fp 56 s0
        (Function.update envI rT2 idx) vs cs
        (24576 * (k + 2) ^ 3 + lHalf + 410 + idx * 70) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
      initPtr + lHalf ≤ s.mem.length ∧
      ∀ j, j < idx → s.mem.getD (initPtr + j) 0 = 2 + j
    let Var1 : MiniState → ℕ := fun s => lHalf - s.mem.getD (fp + rT2.1) 0
    have hBody1 : MiniExecBlockOk lib (seqMini
        (qbStore (.bin .add (.var rInit) (.var rT2)) (.bin .add (.const 2) (.var rT2)))
        (qbSet rT2 (.bin .add (.var rT2) (.const 1))))
        cfg dataBits witBits BodyPre1 (fun sc s' => Inv1Ex s' ∧ Var1 s' < Var1 sc)
        (fun _ => 38) := by
      intro cb heb ob mb bb rb hcb hrb hlb hpb
        ⟨idx, hlt, hmfB, hbmB, hlB, hprB⟩ hcb2
      let envIdx := Function.update envI rT2 idx
      have huvL : envIdx rLHalf = lHalf := by
        dsimp only [envIdx]; rw [Function.update_of_ne (by decide)]; exact heLH
      have huvI : envIdx rInit = initPtr := by
        dsimp only [envIdx]; rw [Function.update_of_ne (by decide)]; exact heI
      have huvT : envIdx rT2 = idx := Function.update_self _ _ _
      have hVarSc : Var1 mb = lHalf - idx := by
        have hg := hmfB.1.2.2.2 rT2
        simp only [Var1, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
      have hmMaxB : mb.mem.length ≤ s0.mem.length +
          (24576 * (k + 2) ^ 3 + lHalf + 410 + lHalf * 70) := by
        have := hmfB.2.2; have : idx * 70 ≤ lHalf * 70 := Nat.mul_le_mul_right 70 (by omega)
        omega
      let Mid1 : MiniState → Prop := fun s =>
        MutFrameInv cfg MutI (fun _ => False) dataBits witBits fp 56 s0 envIdx vs cs
          (24576 * (k + 2) ^ 3 + lHalf + 440 + idx * 70) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
        initPtr + lHalf ≤ s.mem.length ∧
        ∀ j, j < idx + 1 → s.mem.getD (initPtr + j) 0 = 2 + j
      have hSt : MiniStateOk lib
          (qbStore (.bin .add (.var rInit) (.var rT2)) (.bin .add (.const 2) (.var rT2)))
          cfg dataBits witBits (fun s => s = mb) Mid1 16 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by dsimp only [MiniExpr.timeCost]; omega)
          (mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := MutI)
            (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
            (addrE := .bin .add (.var rInit) (.var rT2))
            (valE := .bin .add (.const 2) (.var rT2))
            (P := fun s => s = mb) (envOf := fun _ => envIdx)
            (Δ := 24576 * (k + 2) ^ 3 + lHalf + 410 + idx * 70) (Q := Mid1)
            (fun s hs => by
              subst s
              have hSlt : mb.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
              have haS : (MiniExpr.bin .add (.var rInit) (.var rT2) : MiniExpr 56).safe
                  cfg witBits mb.mem envIdx := by
                dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [huvI, huvT]; exact ⟨Or.inl rfl, trivial, trivial, by omega⟩
              have hvS : (MiniExpr.bin .add (.const 2) (.var rT2) : MiniExpr 56).safe
                  cfg witBits mb.mem envIdx := by
                dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [huvT]; exact ⟨Or.inl rfl, h2W, trivial, by omega⟩
              refine ⟨hmfB, haS, hvS, by dsimp only [MiniExpr.memCost]; omega, ?_⟩
              dsimp only [MiniExpr.eval, miniBinEval]; rw [huvI, huvT]
              exact ⟨Or.inr (by omega), by omega, Or.inr (by omega), by omega⟩)
            (fun s s' hs hf' hsle _ hpres hval => by
              subst s
              dsimp only [MiniExpr.eval, miniBinEval] at hf' hpres hval
              rw [huvI, huvT] at hpres hval
              have heqAt : ∀ u, u < initPtr → u ≠ cfg.M → s'.mem.getD u 0 = mb.mem.getD u 0 := by
                intro u hu hne
                have hp := hpres u (by omega) (by omega) hne
                rw [List.getD_eq_getElem?_getD, hp, ← List.getD_eq_getElem?_getD]
              have hbm' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ := by
                rcases hbmB with ⟨hb1, hb2, hm0, hm1, hg1, hg2, hgm, hdj, hgl, hnw, hg0, hg1',
                  _⟩
                exact ⟨le_trans hb1 hsle, hb2, hm0, hm1, le_trans hg1 hsle, hg2, hgm, hdj, hgl,
                  hnw, by rw [heqAt bPtr (by omega) hm0, hg0],
                  by rw [heqAt (bPtr + 1) (by omega) hm1, hg1'], fun j hj => by cases hj⟩
              refine ⟨⟨hf'.1, hf'.2.1, (by
                  have := hf'.2.2; dsimp only [MiniExpr.memCost] at *; omega)⟩,
                hbm', le_trans hlB hsle, fun j hj => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hji | rfl
              · rw [List.getD_eq_getElem?_getD, hpres (initPtr + j) (by omega) (by omega)
                  (by have := hmfB.1.2.1; have := cfg.minAddr_ge; omega),
                  ← List.getD_eq_getElem?_getD, hprB j hji]
              · simp [List.getD_eq_getElem?_getD, hval]))
      have hInc : MiniStateOk lib (qbSet rT2 (.bin .add (.var rT2) (.const 1)))
          cfg dataBits witBits Mid1 (fun s' => Inv1Ex s' ∧ Var1 s' < Var1 mb) 11 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by dsimp only [MiniExpr.timeCost]; omega)
          (mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := MutI)
            (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rT2)
            (e := .bin .add (.var rT2) (.const 1)) (P := Mid1)
            (envOf := fun _ => envIdx)
            (Δ := 24576 * (k + 2) ^ 3 + lHalf + 440 + idx * 70)
            (Q := fun s' => Inv1Ex s' ∧ Var1 s' < Var1 mb)
            (fun s ⟨hfM, _, _, _⟩ => by
              have := hfM.2.2
              have hsf : (MiniExpr.bin .add (.var rT2) (.const 1) : MiniExpr 56).safe
                  cfg witBits s.mem envIdx := by
                dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [huvT]; exact ⟨Or.inl rfl, trivial, by omega, by omega⟩
              exact ⟨hfM, hsf, by dsimp only [MiniExpr.memCost]; omega⟩)
            (fun s s' ⟨_, hbmM, hlM, hprM⟩ hf' hfr => by
              dsimp only [MiniExpr.eval, miniBinEval] at hf'
              rw [huvT] at hf'
              have hupd : Function.update envIdx rT2 (idx + 1) =
                  Function.update envI rT2 (idx + 1) := by
                dsimp only [envIdx]; rw [Function.update_idem]
              rw [hupd] at hf'
              have hgVar : Var1 s' = lHalf - (idx + 1) := by
                have hg := hf'.1.2.2.2 rT2
                simp only [Var1, List.getD_eq_getElem?_getD, hg, Function.update_self,
                  Option.getD_some]
              refine ⟨⟨idx + 1, hlt, ⟨hf'.1, hf'.2.1, by
                have := hf'.2.2; dsimp only [MiniExpr.memCost] at *
                rw [Nat.succ_mul]; omega⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBMI a ha).2.1) hbmM,
                le_trans hlM hfr.1, fun j hj => by
                  have hgp := hfr.2 (initPtr + j) (by omega) (by omega)
                    (by have := hmfB.1.2.1; have := cfg.minAddr_ge; omega)
                  rw [List.getD_eq_getElem?_getD, hgp, ← List.getD_eq_getElem?_getD]
                  exact hprM j hj⟩, by omega⟩))
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_seq hSt hInc)) heb hcb hrb hlb hpb rfl hcb2
    let PostW1 : MiniState → Prop := fun s =>
      lHalf ≤ lHalf ∧
      MutFrameInv cfg MutI (fun _ => False) dataBits witBits fp 56 s0
        (Function.update envI rT2 lHalf) vs cs
        (24576 * (k + 2) ^ 3 + lHalf + 410 + lHalf * 70) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
      initPtr + lHalf ≤ s.mem.length ∧
      ∀ j, j < lHalf → s.mem.getD (initPtr + j) 0 = 2 + j
    have hW1 : MiniStateOk lib
        (whileMini (cond1.compile 0) (seqMini
          (qbStore (.bin .add (.var rInit) (.var rT2)) (.bin .add (.const 2) (.var rT2)))
          (qbSet rT2 (.bin .add (.var rT2) (.const 1)))))
        cfg dataBits witBits (Inv1 0) PostW1 ((lHalf + 1) * 49) := by
      intro cw hew ow mw bw0 rw hcw hrw hlw hpw hInv0 hcwo
      have hW : MiniExecBlockOk lib _ cfg dataBits witBits _ _ _ :=
        miniStateOk_whileExpr Inv1Ex BodyPre1 PostW1 Var1 (readEnv fp 56) cond1
        38 vs cs
        (fun s ⟨idx, hle, hmfW, _, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hmfW.1]
          have := hmfW.2.2; have hidxM : idx * 70 ≤ lHalf * 70 := Nat.mul_le_mul_right 70 hle
          have hcm : cond1.memCost = 18 := rfl
          exact ⟨hmfW.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
        hBody1
        (fun s s1 ⟨idx, hle, hmfW, hbmW, hlW, hprW⟩ hfr hs1 hf1 hevz => by
          rw [miniFrameOk_readEnv_eq hmfW.1] at hevz hf1
          have heq : idx = lHalf := by
            dsimp only [cond1, MiniExpr.eval, miniBinEval] at hevz
            have hne := of_ite_eq_zero hevz
            rw [Function.update_self, Function.update_of_ne (by decide), heLH] at hne; omega
          subst idx
          exact ⟨le_rfl, ⟨hf1, memFrame_false_to_mutFrame hmfW.2.1 hfr,
            by have := hmfW.2.2; have hcm : cond1.memCost = 18 := rfl; omega⟩,
            builderMemOk_frameFalse hfr hbmW,
            le_trans hlW hfr.1, fun j hj => by
              have hg := hfr.2 (initPtr + j) (by omega) (fun x => x)
                (by have := hmfW.1.2.1; have := cfg.minAddr_ge; omega)
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
              exact hprW j hj⟩)
        (fun s s1 ⟨idx, hle, hmfW, hbmW, hlW, hprW⟩ hfr hs1 hf1 hevnz => by
          rw [miniFrameOk_readEnv_eq hmfW.1] at hevnz hf1
          have hlt : idx < lHalf := by
            dsimp only [cond1, MiniExpr.eval, miniBinEval] at hevnz
            have hlt_ := of_ite_ne_zero hevnz
            rwa [Function.update_self, Function.update_of_ne (by decide), heLH] at hlt_
          have hV1 : Var1 s = lHalf - idx := by
            have hg := hmfW.1.2.2.2 rT2
            simp only [Var1, List.getD_eq_getElem?_getD, hg, Function.update_self,
              Option.getD_some]
          have hV2 : Var1 s1 = lHalf - idx := by
            have hg := hf1.2.2.2 rT2
            simp only [Var1, List.getD_eq_getElem?_getD, hg, Function.update_self,
              Option.getD_some]
          refine ⟨⟨idx, hlt, ⟨hf1, memFrame_false_to_mutFrame hmfW.2.1 hfr,
            by have := hmfW.2.2; have hcm : cond1.memCost = 18 := rfl; omega⟩,
            builderMemOk_frameFalse hfr hbmW,
            le_trans hlW hfr.1, fun j hj => by
              have hg := hfr.2 (initPtr + j) (by omega) (fun x => x)
                (by have := hmfW.1.2.1; have := cfg.minAddr_ge; omega)
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
              exact hprW j hj⟩, by omega⟩)
        (fun _ s' _ ⟨idx, hle, hmfW, _, _, _⟩ =>
          ⟨by have := hmfW.1.2.1; omega,
           by have := hmfW.2.2; have := Nat.mul_le_mul_right 70 hle; omega⟩)
        (fun _ p ⟨idx, hlt, ⟨hf, hf0, hl⟩, hbm', h1, h2⟩ =>
          ⟨idx, hlt, ⟨miniFrameOk_with_pc p hf, hf0, hl⟩, hbm', h1, h2⟩)
        (fun s p => rfl)
        (fun _ p ⟨idx, hle, ⟨hf, hf0, hl⟩, hbm', h1, h2⟩ =>
          ⟨idx, hle, ⟨miniFrameOk_with_pc p hf, hf0, hl⟩, hbm', h1, h2⟩)
        (fun _ p ⟨hle, ⟨hf, hf0, hl⟩, hbm', h1, h2⟩ =>
          ⟨hle, ⟨miniFrameOk_with_pc p hf, hf0, hl⟩, hbm', h1, h2⟩)
        (fun _ ⟨idx, hlt, hmfW, _, _, _⟩ => by
          have hg := hmfW.1.2.2.2 rT2
          simp only [Var1, List.getD_eq_getElem?_getD, hg, Function.update_self,
            Option.getD_some]; omega)
      have hct : cond1.timeCost = 9 := rfl
      exact (miniExecBlockOk_mono (Cost' := fun _ => (lHalf + 1) * 49)
        (fun _ h => h) (fun _ _ _ h => h)
        (fun s _ => Nat.mul_le_mul (Nat.add_le_add_right (Nat.sub_le _ _) 1)
          (by rw [hct])) hW) hew hcw hrw hlw hpw ⟨0, hInv0⟩ hcwo
    have h9a : MiniStateOk lib
        (qbSet rUBase (.bin .add (.var rInit) (.bin .mul (.const 2) (.var rK))))
        cfg dataBits witBits PostW1
        (fun s => ∃ envU, MutFrameInv cfg MutI (fun _ => False) dataBits witBits fp 56 s0
          envU vs cs (24576 * (k + 2) ^ 3 + 71 * lHalf + 442) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
          envU rK = k ∧ envU rLQ = lQ ∧ envU rCfgBits = cfgBits ∧ envU rLHalf = lHalf ∧
          envU rBw = bw ∧ envU rMaxG = maxGates ∧ envU rBPtr = bPtr ∧ envU rGPtr = gatesPtr ∧
          envU rInit = initPtr ∧ envU rUBase = initPtr + 2 * k ∧
          ArrOk cfg s.mem initPtr ((List.range lHalf).map (2 + ·)) ∧
          initPtr + lHalf ≤ s.mem.length) 18 := by
      intro c9 he9 o9 m9 b9 r9 hc9 hr9 hl9 hp9 ⟨_, hmfL, hbmL, hlenL, hprL⟩ hco9
      let envL := Function.update envI rT2 lHalf
      have hlI : envL rInit = initPtr := by
        dsimp only [envL]; rw [Function.update_of_ne (by decide)]; exact heI
      have hlK : envL rK = k := by
        dsimp only [envL]; rw [Function.update_of_ne (by decide)]; exact heK
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by dsimp only [MiniExpr.timeCost]; omega)
        (mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := MutI)
          (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rUBase)
          (e := .bin .add (.var rInit) (.bin .mul (.const 2) (.var rK)))
          (P := fun s => s = m9) (envOf := fun _ => envL)
          (Δ := 24576 * (k + 2) ^ 3 + lHalf + 410 + lHalf * 70)
          (Q := fun s => ∃ envU, MutFrameInv cfg MutI (fun _ => False) dataBits witBits fp 56 s0
            envU vs cs (24576 * (k + 2) ^ 3 + 71 * lHalf + 442) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
            envU rK = k ∧ envU rLQ = lQ ∧ envU rCfgBits = cfgBits ∧ envU rLHalf = lHalf ∧
            envU rBw = bw ∧ envU rMaxG = maxGates ∧ envU rBPtr = bPtr ∧ envU rGPtr = gatesPtr ∧
            envU rInit = initPtr ∧ envU rUBase = initPtr + 2 * k ∧
            ArrOk cfg s.mem initPtr ((List.range lHalf).map (2 + ·)) ∧
            initPtr + lHalf ≤ s.mem.length)
          (fun s hs => by
            subst s
            have hSlt : m9.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
              have := hmfL.2.2; omega) cfg.hMaxW
            have heS : (MiniExpr.bin .add (.var rInit) (.bin .mul (.const 2) (.var rK)) :
                MiniExpr 56).safe cfg witBits m9.mem envL := by
              dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
              rw [hlI, hlK]
              exact ⟨Or.inl rfl, trivial, ⟨Or.inr (Or.inr (Or.inl rfl)), h2W, trivial,
                by omega⟩, by dsimp only [lHalf, cfgBits] at *; omega⟩
            have := hmfL.2.2; exact ⟨hmfL, heS, by dsimp only [MiniExpr.memCost]; omega⟩)
          (fun s s' hs hf' hfr => by
            subst s
            dsimp only [MiniExpr.eval, miniBinEval] at hf'; rw [hlI, hlK] at hf'
            have hSlt : s'.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
              have := hf'.2.2; dsimp only [MiniExpr.memCost] at *; omega) cfg.hMaxW
            have hArr : ArrOk cfg s'.mem initPtr ((List.range lHalf).map (2 + ·)) := by
              refine ⟨by
                  simp only [List.length_map, List.length_range]
                  exact le_trans hlenL hfr.1,
                by simp only [List.length_map, List.length_range]; have := hfr.1; omega,
                fun j hj => ?_⟩
              simp only [List.length_map, List.length_range] at hj
              have hg := hfr.2 (initPtr + j) (by omega) (by omega)
                (by have := hmfL.1.2.1; have := cfg.minAddr_ge; omega)
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hprL j hj]
              simp only [List.getElem_map, List.getElem_range]
              exact ⟨by have := hmfL.1.2.1; have := cfg.minAddr_ge; omega, trivial, by omega⟩
            refine ⟨_, ⟨hf'.1, hf'.2.1, by
              have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBMI a ha).2.1) hbmL, ?_⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Function.update_self _ _ _, hArr,
              le_trans hlenL hfr.1⟩
            · rw [Function.update_of_ne (by decide)]; exact hlK
            · dsimp only [envL]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact heLQ
            · dsimp only [envL]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact heCfg
            · dsimp only [envL]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact heLH
            · dsimp only [envL]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact heBw
            · dsimp only [envL]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact heMax
            · dsimp only [envL]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact heB
            · dsimp only [envL]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact heG
            · rw [Function.update_of_ne (by decide)]; exact hlI)))
        he9 hc9 hr9 hl9 hp9 rfl hco9
    have h9b : MiniStateOk lib (qbSet rVBase (.bin .add (.var rUBase) (.var rCfgBits)))
        cfg dataBits witBits
        (fun s => ∃ envU, MutFrameInv cfg MutI (fun _ => False) dataBits witBits fp 56 s0
          envU vs cs (24576 * (k + 2) ^ 3 + 71 * lHalf + 442) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
          envU rK = k ∧ envU rLQ = lQ ∧ envU rCfgBits = cfgBits ∧ envU rLHalf = lHalf ∧
          envU rBw = bw ∧ envU rMaxG = maxGates ∧ envU rBPtr = bPtr ∧ envU rGPtr = gatesPtr ∧
          envU rInit = initPtr ∧ envU rUBase = initPtr + 2 * k ∧
          ArrOk cfg s.mem initPtr ((List.range lHalf).map (2 + ·)) ∧
          initPtr + lHalf ≤ s.mem.length)
        PostInit 14 := by
      intro cV heV oV mV bV rV hcV hrV hlV hpV
        ⟨envU, hmfU, hbmU, huK, huLQ, huCfg, huLH, huBw, huMax, huB, huG, huI, huU, hArr,
          hlenU⟩ hcoV
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by dsimp only [MiniExpr.timeCost]; omega)
        (mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := MutI)
          (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rVBase)
          (e := .bin .add (.var rUBase) (.var rCfgBits)) (P := fun s => s = mV)
          (envOf := fun _ => envU) (Δ := 24576 * (k + 2) ^ 3 + 71 * lHalf + 442)
          (Q := PostInit)
          (fun s hs => by
            subst s
            have heS : (MiniExpr.bin .add (.var rUBase) (.var rCfgBits) : MiniExpr 56).safe
                cfg witBits mV.mem envU := by
              dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
              rw [huU, huCfg]
              have := hArr.2.1; simp only [List.length_map, List.length_range] at this
              exact ⟨Or.inl rfl, trivial, trivial, by dsimp only [lHalf] at *; omega⟩
            have := hmfU.2.2
            exact ⟨hmfU, heS, by dsimp only [MiniExpr.memCost]; omega⟩)
          (fun s s' hs hf' hfr => by
            subst s
            dsimp only [MiniExpr.eval, miniBinEval] at hf'; rw [huU, huCfg] at hf'
            refine ⟨MutI, Function.update envU rVBase (initPtr + 2 * k + cfgBits),
              bPtr, gatesPtr, fun a ha => Or.inl (hOut a ha), hBMI,
              ⟨hf'.1, hf'.2.1, by have := hf'.2.2; dsimp only [MiniExpr.memCost] at *; omega⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBMI a ha).2.1) hbmU, ?_⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs0b, hfpB, hbDisj, ?_, ?_,
              by rw [Function.update_of_ne (by decide), huI]; exact le_trans hlenU hfr.1⟩
            · rw [Function.update_of_ne (by decide)]; exact huK
            · rw [Function.update_of_ne (by decide)]; exact huLQ
            · rw [Function.update_of_ne (by decide)]; exact huCfg
            · rw [Function.update_of_ne (by decide)]; exact huLH
            · rw [Function.update_of_ne (by decide)]; exact huBw
            · rw [Function.update_of_ne (by decide)]; exact huMax
            · rw [Function.update_of_ne (by decide)]; exact huB
            · rw [Function.update_of_ne (by decide)]; exact huG
            · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), huI]
              exact huU
            · rw [Function.update_self, Function.update_of_ne (by decide), huU]
            · rw [Function.update_of_ne (by decide), huI]; exact hgI
            · rw [Function.update_of_ne (by decide), huI]
              exact arrOk_frameDisj hfr (fun _ _ h => by
                have := hmfU.1.2.1; omega) hArr)))
        heV hcV hrV hlV hpV rfl hcoV
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by
      have hlt1 : (lHalf + 1) * 49 ≤ 1127 * (k + 2) + 49 := by linarith only [hlHL]
      omega)
      (miniStateOk_seq h8b (miniStateOk_seq hW1 (miniStateOk_seq h9a h9b))))
      he2 hc2 hr2 hl2 hp2 rfl hco2
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only)
    (miniStateOk_seq h8a h8to9)) hext hc hrel hlen hpc rfl hcont

theorem qbSeqs_append (a b : List (List MiniInstr)) :
    seqMini (qbSeqs a) (qbSeqs b) = qbSeqs (a ++ b) := by
  induction a with
  | nil => simp [qbSeqs, seqMini]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => simp [qbSeqs, seqMini_nil_right]
      | cons z zs => rfl
    | cons y ys =>
      change seqMini (seqMini x (qbSeqs (y :: ys))) (qbSeqs b) =
        seqMini x (qbSeqs (y :: (ys ++ b)))
      rw [← List.cons_append, ← ih]
      simp only [seqMini, shiftMiniBlock, List.map_append, List.append_assoc,
        List.length_append, List.length_map, List.map_map]
      congr 2; exact List.map_congr_left fun ins _ => (shiftMiniLocal_add _ _ ins).symm

private def QBP0PostPre10 (cfg : MiniCfg) (OuterMut : ℕ → Prop)
    (dataBits witBits : ℕ → Bool) (fp k : ℕ) (s0 : MiniState)
    (vs cs : List ℕ) (s : MiniState) : Prop :=
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  let ΔInit := 24576 * (k + 2) ^ 3 + 71 * lHalf + 470
  let uBase2 := 2 + 2 * k + 1 + 4 * lQ
  ∃ (env : Fin 56 → ℕ) (bPtr gatesPtr : ℕ),
    (env rUBase = env rInit + 2 * k ∧ env rVBase = env rUBase + cfgBits ∧
     s0.mem.length ≤ bPtr ∧ fp + 56 ≤ bPtr ∧ bPtr + 2 ≤ gatesPtr ∧
     gatesPtr + 3 * maxGates ≤ env rInit) ∧
    (∃ Mut2 env2 wtHiPtr wtLoPtr,
      (∀ a, OuterMut a → Mut2 a) ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut2 a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
      (∀ j, j < k + 1 → Mut2 (wtHiPtr + j) ∧ Mut2 (wtLoPtr + j)) ∧
      MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0 env2 vs cs
        (ΔInit + 2 * (k + 1) + 114) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
      env2 rK = k ∧ env2 rLQ = lQ ∧ env2 rCfgBits = cfgBits ∧ env2 rLHalf = lHalf ∧
      env2 rBw = bw ∧ env2 rMaxG = maxGates ∧ env2 rBPtr = bPtr ∧ env2 rGPtr = gatesPtr ∧
      env2 rInit = env rInit ∧ env2 rUBase = env rUBase ∧ env2 rVBase = env rVBase ∧
      env2 rT1 = k + 1 ∧ env2 rWtHi = wtHiPtr ∧ env2 rWtLo = wtLoPtr ∧
      env2 rT0 = uBase2 ∧ env2 rT2 = 0 ∧
      gatesPtr + 3 * maxGates ≤ wtHiPtr ∧ gatesPtr + 3 * maxGates ≤ wtLoPtr ∧
      wtHiPtr + (k + 1) ≤ wtLoPtr ∧ wtLoPtr + (k + 1) ≤ s.mem.length ∧
      fp + 56 ≤ wtHiPtr ∧
      ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
      env rInit + lHalf ≤ wtHiPtr)

private theorem qbP0_s10pre {lib : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hkW : 65536 * (k + 2) ^ 3 < 2 ^ cfg.W)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [qbSet rT1 (.bin .add (.var rK) (.const 1)), qbAlloc rWtHi (.var rT1),
        qbAlloc rWtLo (.var rT1),
        qbSet rT0 (.bin .add (.bin .add (.const 3) (.bin .mul (.const 2) (.var rK)))
          (.bin .mul (.const 4) (.var rLQ))),
        qbSet rT2 (.const 0)])
      cfg dataBits witBits
      (QBP0PostInit cfg OuterMut dataBits witBits fp k s0 vs cs)
      (QBP0PostPre10 cfg OuterMut dataBits witBits fp k s0 vs cs)
      57 := by
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  have hbwB := buildQStep_bw_bounds k
  have hlQL : lQ ≤ k + 2 := hbwB.1
  have hcfgL : cfgBits ≤ 7 * (k + 2) := by dsimp only [cfgBits]; omega
  have hlHL : lHalf ≤ 23 * (k + 2) := by dsimp only [lHalf, cfgBits]; omega
  have hK3 : 8 ≤ (k + 2) ^ 3 := by
    have h2K : 2 ≤ k + 2 := by omega
    calc 8 = 2 * 2 * 2 := rfl
      _ ≤ (k + 2) * (k + 2) * (k + 2) := Nat.mul_le_mul (Nat.mul_le_mul h2K h2K) h2K
      _ = (k + 2) ^ 3 := by ring
  have hk13 : k + 2 ≤ (k + 2) ^ 3 := by
    have h1 : 1 ≤ (k + 2) * (k + 2) := Nat.mul_pos (by omega) (by omega)
    calc k + 2 = (k + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 2) * ((k + 2) * (k + 2)) := Nat.mul_le_mul_left _ h1
      _ = (k + 2) ^ 3 := by ring
  have hMemBnd :
      s0.mem.length + (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) + 100 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; linarith only [hMem, hk13]
  have h2W : 2 < 2 ^ cfg.W := by omega
  intro code hext off ms b rem hc hrel hlen hpc
    ⟨Mut, env, bPtr, gatesPtr, hOut, hBM, hmf, hbm, hkE, hlQE, hcfgE, hlHE, hbwE, hmaxE,
      heB, heG, heU, heV, hs0b, hfpB, hbDisj, hgInit, hInitArr, hInitLen⟩ hcont
  let ΔInit := 24576 * (k + 2) ^ 3 + 71 * lHalf + 470
  let uBase2 := 2 + 2 * k + 1 + 4 * lQ
  have hInitBound : ArrOk cfg ms.mem (env rInit) ((List.range lHalf).map (2 + ·)) := hInitArr
  let PostPre10 : MiniState → Prop := fun s => ∃ Mut2 env2 wtHiPtr wtLoPtr,
    (∀ a, OuterMut a → Mut2 a) ∧
    (∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut2 a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
    (∀ j, j < k + 1 → Mut2 (wtHiPtr + j) ∧ Mut2 (wtLoPtr + j)) ∧
    MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0 env2 vs cs
      (ΔInit + 2 * (k + 1) + 114) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
    env2 rK = k ∧ env2 rLQ = lQ ∧ env2 rCfgBits = cfgBits ∧ env2 rLHalf = lHalf ∧
    env2 rBw = bw ∧ env2 rMaxG = maxGates ∧ env2 rBPtr = bPtr ∧ env2 rGPtr = gatesPtr ∧
    env2 rInit = env rInit ∧ env2 rUBase = env rUBase ∧ env2 rVBase = env rVBase ∧
    env2 rT1 = k + 1 ∧ env2 rWtHi = wtHiPtr ∧ env2 rWtLo = wtLoPtr ∧
    env2 rT0 = uBase2 ∧ env2 rT2 = 0 ∧
    gatesPtr + 3 * maxGates ≤ wtHiPtr ∧ gatesPtr + 3 * maxGates ≤ wtLoPtr ∧
    wtHiPtr + (k + 1) ≤ wtLoPtr ∧ wtLoPtr + (k + 1) ≤ s.mem.length ∧
    fp + 56 ≤ wtHiPtr ∧
    ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
    env rInit + lHalf ≤ wtHiPtr
  have hPre10 : MiniStateOk lib
      (qbSeqs [qbSet rT1 (.bin .add (.var rK) (.const 1)), qbAlloc rWtHi (.var rT1),
        qbAlloc rWtLo (.var rT1),
        qbSet rT0 (.bin .add (.bin .add (.const 3) (.bin .mul (.const 2) (.var rK)))
          (.bin .mul (.const 4) (.var rLQ))),
        qbSet rT2 (.const 0)])
      cfg dataBits witBits (fun s => s = ms) PostPre10 57 := by
    intro cp hep op mp bp rp hcp hrp hlp hpp hmp hcontp
    subst mp
    let S1 : MiniState → Prop := fun s =>
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0
        (Function.update env rT1 (k + 1)) vs cs (ΔInit + 22) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
      ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
      env rInit + lHalf ≤ s.mem.length
    have hs10a : MiniStateOk lib (qbSet rT1 (.bin .add (.var rK) (.const 1)))
        cfg dataBits witBits (fun s => s = ms) S1 11 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by dsimp only [MiniExpr.timeCost]; omega)
        (mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut)
          (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rT1)
          (e := .bin .add (.var rK) (.const 1)) (P := fun s => s = ms)
          (envOf := fun _ => env) (Δ := ΔInit) (Q := S1)
          (fun s hs => by
            subst s
            have hsf : (MiniExpr.bin .add (.var rK) (.const 1) : MiniExpr 56).safe
                cfg witBits ms.mem env := by
              dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
              rw [hkE]; exact ⟨Or.inl rfl, trivial, by omega, by omega⟩
            have := hmf.2.2; exact ⟨hmf, hsf, by dsimp only [MiniExpr.memCost]; omega⟩)
          (fun s s' hs hf' hfr => by
            subst s
            dsimp only [MiniExpr.eval, miniBinEval] at hf'; rw [hkE] at hf'
            refine ⟨⟨hf'.1, hf'.2.1, by
              have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
              qbArr_frameF hfr (by omega) hInitArr, le_trans hInitLen hfr.1⟩))
    let S2 : MiniState → Prop := fun s => ∃ wtHiPtr,
      let MutA := fun a => Mut a ∨ (wtHiPtr ≤ a ∧ a < wtHiPtr + (k + 1))
      let envA := Function.update (Function.update env rT1 (k + 1)) rWtHi wtHiPtr
      MutFrameInv cfg MutA (fun _ => False) dataBits witBits fp 56 s0 envA vs cs
        (ΔInit + (k + 1) + 42) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
      ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
      gatesPtr + 3 * maxGates ≤ wtHiPtr ∧ wtHiPtr + (k + 1) ≤ s.mem.length ∧
      env rInit + lHalf ≤ wtHiPtr
    have hs10b : MiniStateOk lib (qbAlloc rWtHi (.var rT1)) cfg dataBits witBits S1 S2 10 := by
      intro cb heb ob mb bb rb hcb hrb hlb hpb ⟨hf1, hbm1, hia1, hil1⟩ hcb2
      let env1 := Function.update env rT1 (k + 1)
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := Mut)
          (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rWtHi)
          (lenE := .var rT1) (P := fun s => s = mb) (envOf := fun _ => env1)
          (Δ := ΔInit + 22) (Q := S2)
          (fun s hs => by
            subst s; dsimp only [MiniExpr.eval, env1]; rw [Function.update_self]
            have := hf1.2.2; have := hMemBnd; have := hK3; have := hlHL
            exact ⟨hf1, trivial, by dsimp only [ΔInit, MiniExpr.memCost] at *; omega⟩)
          (fun s s' ptr hs hp1 _ hf' hfr hz => by
            subst s; dsimp only [MiniExpr.eval, env1] at hf' hp1 hz
            rw [Function.update_self] at hf' hz
            have hlenP : ptr + (k + 1) ≤ s'.mem.length := by
              have := hz k (by omega)
              have := (List.getElem?_eq_some_iff.mp this).1; omega
            refine ⟨ptr, ⟨hf'.1, hf'.2.1, by
              have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm1,
              qbArr_frameF hfr (by omega) hia1,
              by omega, hlenP, le_trans hil1 hp1⟩)))
        heb hcb hrb hlb hpb rfl hcb2
    let S3 : MiniState → Prop := fun s => ∃ wtHiPtr wtLoPtr,
      let MutA := fun a => Mut a ∨ (wtHiPtr ≤ a ∧ a < wtHiPtr + (k + 1))
      let MutB := fun a => MutA a ∨ (wtLoPtr ≤ a ∧ a < wtLoPtr + (k + 1))
      let envB := Function.update
        (Function.update (Function.update env rT1 (k + 1)) rWtHi wtHiPtr) rWtLo wtLoPtr
      MutFrameInv cfg MutB (fun _ => False) dataBits witBits fp 56 s0 envB vs cs
        (ΔInit + 2 * (k + 1) + 62) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
      ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
      gatesPtr + 3 * maxGates ≤ wtHiPtr ∧ wtHiPtr + (k + 1) ≤ wtLoPtr ∧
      wtLoPtr + (k + 1) ≤ s.mem.length ∧ env rInit + lHalf ≤ wtHiPtr
    have hs10c : MiniStateOk lib (qbAlloc rWtLo (.var rT1)) cfg dataBits witBits S2 S3 10 := by
      intro cb heb ob mb bb rb hcb hrb hlb hpb ⟨wtHiPtr, hf2, hbm2, hia2, hgw, hwl, hil2⟩ hcb2
      let MutA := fun a => Mut a ∨ (wtHiPtr ≤ a ∧ a < wtHiPtr + (k + 1))
      let envA := Function.update (Function.update env rT1 (k + 1)) rWtHi wtHiPtr
      have haT1 : envA rT1 = k + 1 := by
        dsimp only [envA]; rw [Function.update_of_ne (by decide), Function.update_self]
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := MutA)
          (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rWtLo)
          (lenE := .var rT1) (P := fun s => s = mb) (envOf := fun _ => envA)
          (Δ := ΔInit + (k + 1) + 42) (Q := S3)
          (fun s hs => by
            subst s; dsimp only [MiniExpr.eval]; rw [haT1]
            have := hf2.2.2; have := hMemBnd; have := hK3; have := hlHL
            exact ⟨hf2, trivial, by dsimp only [ΔInit, MiniExpr.memCost] at *; omega⟩)
          (fun s s' ptr hs hp1 _ hf' hfr hz => by
            subst s; dsimp only [MiniExpr.eval] at hf' hp1 hz; rw [haT1] at hf' hz
            have hlenP : ptr + (k + 1) ≤ s'.mem.length := by
              have := hz k (by omega)
              have := (List.getElem?_eq_some_iff.mp this).1; omega
            refine ⟨wtHiPtr, ptr, ⟨hf'.1, hf'.2.1, by
              have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm2,
              qbArr_frameF hfr (by omega) hia2, hgw, le_trans hwl hp1, hlenP, hil2⟩)))
        heb hcb hrb hlb hpb rfl hcb2
    have hs10de : MiniStateOk lib
        (seqMini (qbSet rT0 (.bin .add (.bin .add (.const 3) (.bin .mul (.const 2) (.var rK)))
            (.bin .mul (.const 4) (.var rLQ))))
          (qbSet rT2 (.const 0)))
        cfg dataBits witBits S3 PostPre10 26 := by
      intro cb heb ob mb bb rb hcb hrb hlb hpb
        ⟨wtHiPtr, wtLoPtr, hf3, hbm3, hia3, hgw, hhl, hlenL, hil2⟩ hcb2
      let MutB := fun a =>
        (Mut a ∨ (wtHiPtr ≤ a ∧ a < wtHiPtr + (k + 1))) ∨
        (wtLoPtr ≤ a ∧ a < wtLoPtr + (k + 1))
      let envB := Function.update
        (Function.update (Function.update env rT1 (k + 1)) rWtHi wtHiPtr) rWtLo wtLoPtr
      have hbR : ∀ r : Fin 56, r.1 < 9 → envB r = env r := fun r hr => by
        dsimp only [envB]
        have hwl : rWtLo.1 = 10 := rfl
        have hwh : rWtHi.1 = 9 := rfl
        have ht1 : rT1.1 = 41 := rfl
        rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega),
          Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega),
          Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]
      let S4 : MiniState → Prop := fun s =>
        MutFrameInv cfg MutB (fun _ => False) dataBits witBits fp 56 s0
          (Function.update envB rT0 uBase2) vs cs (ΔInit + 2 * (k + 1) + 102) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
        ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
        wtLoPtr + (k + 1) ≤ s.mem.length
      have h10d : MiniStateOk lib
          (qbSet rT0 (.bin .add (.bin .add (.const 3) (.bin .mul (.const 2) (.var rK)))
            (.bin .mul (.const 4) (.var rLQ))))
          cfg dataBits witBits (fun s => s = mb) S4 20 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by dsimp only [MiniExpr.timeCost]; omega)
          (mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := MutB)
            (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rT0)
            (e := .bin .add (.bin .add (.const 3) (.bin .mul (.const 2) (.var rK)))
              (.bin .mul (.const 4) (.var rLQ)))
            (P := fun s => s = mb) (envOf := fun _ => envB)
            (Δ := ΔInit + 2 * (k + 1) + 62) (Q := S4)
            (fun s hs => by
              subst s
              have heS : (MiniExpr.bin .add
                  (.bin .add (.const 3) (.bin .mul (.const 2) (.var rK)))
                  (.bin .mul (.const 4) (.var rLQ)) : MiniExpr 56).safe
                  cfg witBits mb.mem envB := by
                dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [hbR rK (by decide), hbR rLQ (by decide), hkE, hlQE]
                exact ⟨Or.inl rfl, ⟨Or.inl rfl, by omega, ⟨Or.inr (Or.inr (Or.inl rfl)),
                  by omega, trivial, by omega⟩, by omega⟩,
                  ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, trivial, by omega⟩, by omega⟩
              have := hf3.2.2; exact ⟨hf3, heS, by dsimp only [MiniExpr.memCost]; omega⟩)
            (fun s s' hs hf' hfr => by
              subst s
              dsimp only [MiniExpr.eval, miniBinEval] at hf'
              rw [hbR rK (by decide), hbR rLQ (by decide), hkE, hlQE] at hf'
              have huEq : 3 + 2 * k + 4 * lQ = uBase2 := by dsimp only [uBase2]; omega
              rw [huEq] at hf'
              exact ⟨⟨hf'.1, hf'.2.1, by
                have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm3,
                qbArr_frameF hfr (by omega) hia3, le_trans hlenL hfr.1⟩))
      have h10e : MiniStateOk lib (qbSet rT2 (.const 0)) cfg dataBits witBits S4 PostPre10 6 := by
        intro ce hee oe me be re hce hre hle hpe ⟨hf4, hbm4, hia4, hlen4⟩ hcoe
        exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := MutB)
            (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rT2)
            (e := .const 0) (P := fun s => s = me)
            (envOf := fun _ => Function.update envB rT0 uBase2)
            (Δ := ΔInit + 2 * (k + 1) + 102)
            (Q := fun s => ∃ Mut2 env2 wtHiPtr wtLoPtr,
              (∀ a, OuterMut a → Mut2 a) ∧
              (∀ a, BuilderMut bPtr gatesPtr maxGates a →
                Mut2 a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
              (∀ j, j < k + 1 → Mut2 (wtHiPtr + j) ∧ Mut2 (wtLoPtr + j)) ∧
              MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0 env2 vs cs
                (ΔInit + 2 * (k + 1) + 114) s ∧
              BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
              env2 rK = k ∧ env2 rLQ = lQ ∧ env2 rCfgBits = cfgBits ∧ env2 rLHalf = lHalf ∧
              env2 rBw = bw ∧ env2 rMaxG = maxGates ∧ env2 rBPtr = bPtr ∧
              env2 rGPtr = gatesPtr ∧ env2 rInit = env rInit ∧ env2 rUBase = env rUBase ∧
              env2 rVBase = env rVBase ∧ env2 rT1 = k + 1 ∧ env2 rWtHi = wtHiPtr ∧
              env2 rWtLo = wtLoPtr ∧ env2 rT0 = uBase2 ∧ env2 rT2 = 0 ∧
              gatesPtr + 3 * maxGates ≤ wtHiPtr ∧ gatesPtr + 3 * maxGates ≤ wtLoPtr ∧
              wtHiPtr + (k + 1) ≤ wtLoPtr ∧ wtLoPtr + (k + 1) ≤ s.mem.length ∧
              fp + 56 ≤ wtHiPtr ∧
              ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
              env rInit + lHalf ≤ wtHiPtr)
            (fun s hs => by
              subst s; have := hf4.2.2; have := hMemBnd; have := hK3; have := hlHL
              have := h2W
              exact ⟨hf4, by dsimp only [MiniExpr.safe]; omega,
                by dsimp only [ΔInit, MiniExpr.memCost] at *; omega⟩)
            (fun s s' hs hf' hfr => by
              subst s
              let envF := Function.update (Function.update envB rT0 uBase2) rT2 0
              have hMutO : ∀ a, OuterMut a → MutB a := fun a ha => Or.inl (Or.inl (hOut a ha))
              have hBMB : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
                  MutB a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False) :=
                fun a ha => ⟨Or.inl (Or.inl (hBM a ha).1), (hBM a ha).2⟩
              have heF : ∀ r : Fin 56, r.1 < 9 → envF r = env r := fun r hr => by
                dsimp only [envF]
                have ht2 : rT2.1 = 42 := rfl
                have ht0 : rT0.1 = 40 := rfl
                rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega),
                  Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega),
                  hbR r hr]
              refine ⟨MutB, envF, wtHiPtr, wtLoPtr, hMutO, hBMB,
                fun j hj => ⟨Or.inl (Or.inr (by omega)), Or.inr (by omega)⟩,
                ⟨hf'.1, hf'.2.1, by
                  have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBMB a ha).2.1) hbm4, ?_⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                hgw, by omega, hhl, le_trans hlen4 hfr.1, by omega,
                qbArr_frameF hfr (by omega) hia4, hil2⟩
              · rw [heF rK (by decide)]; exact hkE
              · rw [heF rLQ (by decide)]; exact hlQE
              · rw [heF rCfgBits (by decide)]; exact hcfgE
              · rw [heF rLHalf (by decide)]; exact hlHE
              · rw [heF rBw (by decide)]; exact hbwE
              · rw [heF rMaxG (by decide)]; exact hmaxE
              · rw [heF rBPtr (by decide)]; exact heB
              · rw [heF rGPtr (by decide)]; exact heG
              · rw [heF rInit (by decide)]
              · dsimp only [envF, envB]
                rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_of_ne (by decide)]
              · dsimp only [envF, envB]
                rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_of_ne (by decide)]
              · dsimp only [envF, envB]
                rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_self]
              · dsimp only [envF, envB]
                rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_of_ne (by decide), Function.update_self]
              · dsimp only [envF, envB]
                rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
                exact Function.update_self _ _ _
              · dsimp only [envF]
                rw [Function.update_of_ne (by decide)]; exact Function.update_self _ _ _
              · exact Function.update_self _ _ _)))
          hee hce hre hle hpe rfl hcoe
      exact (miniStateOk_seq h10d h10e) heb hcb hrb hlb hpb rfl hcb2
    exact (miniStateOk_seq hs10a (miniStateOk_seq hs10b (miniStateOk_seq hs10c hs10de)))
      hep hcp hrp hlp hpp rfl hcontp
  exact (miniStateOk_mono (fun _ h => h)
    (fun _ h => ⟨env, bPtr, gatesPtr, ⟨heU, heV, hs0b, hfpB, hbDisj, hgInit⟩, h⟩)
    le_rfl hPre10) hext hc hrel hlen hpc rfl hcont

private theorem qbP0_s10to11 {lib : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hkW : 65536 * (k + 2) ^ 3 < 2 ^ cfg.W)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib
      (qbSeqs [qbSet rT1 (.bin .add (.var rK) (.const 1)), qbAlloc rWtHi (.var rT1),
        qbAlloc rWtLo (.var rT1),
        qbSet rT0 (.bin .add (.bin .add (.const 3) (.bin .mul (.const 2) (.var rK)))
          (.bin .mul (.const 4) (.var rLQ))),
        qbSet rT2 (.const 0),
        whileMini ((MiniExpr.bin .lt (.var rT2) (.var rT1) : MiniExpr 56).compile 0)
          (qbSeqs [
            qbStore (.bin .add (.var rWtHi) (.var rT2))
              (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))),
            qbStore (.bin .add (.var rWtLo) (.var rT2))
              (.bin .add (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))) (.const 1)),
            qbSet rT2 (.bin .add (.var rT2) (.const 1))]),
        qbAlloc rCfgSink (.var rCfgBits), qbStore (.var rCfgSink) (.const 1)])
      cfg dataBits witBits (QBP0PostInit cfg OuterMut dataBits witBits fp k s0 vs cs)
      (fun s => ∃ bPtr gatesPtr,
        QBState0 cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
          s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
      (80 * (k + 2) + 100) := by
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  have hbwB := buildQStep_bw_bounds k
  have hlQL : lQ ≤ k + 2 := hbwB.1
  have hcfgL : cfgBits ≤ 7 * (k + 2) := by dsimp only [cfgBits]; omega
  have hlHL : lHalf ≤ 23 * (k + 2) := by dsimp only [lHalf, cfgBits]; omega
  have hK3 : 8 ≤ (k + 2) ^ 3 := by
    have h2K : 2 ≤ k + 2 := by omega
    calc 8 = 2 * 2 * 2 := rfl
      _ ≤ (k + 2) * (k + 2) * (k + 2) := Nat.mul_le_mul (Nat.mul_le_mul h2K h2K) h2K
      _ = (k + 2) ^ 3 := by ring
  have hk13 : k + 2 ≤ (k + 2) ^ 3 := by
    have h1 : 1 ≤ (k + 2) * (k + 2) := Nat.mul_pos (by omega) (by omega)
    calc k + 2 = (k + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 2) * ((k + 2) * (k + 2)) := Nat.mul_le_mul_left _ h1
      _ = (k + 2) ^ 3 := by ring
  have hMemBnd :
      s0.mem.length + (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) + 100 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem; linarith only [hMem, hk13]
  have h2W : 2 < 2 ^ cfg.W := by omega
  let ΔInit := 24576 * (k + 2) ^ 3 + 71 * lHalf + 470
  let uBase2 := 2 + 2 * k + 1 + 4 * lQ
  -- Loop 2 and cfgSink allocation
  have hLoop2And11 : MiniStateOk lib
      (qbSeqs [
        whileMini ((MiniExpr.bin .lt (.var rT2) (.var rT1) : MiniExpr 56).compile 0)
          (qbSeqs [
            qbStore (.bin .add (.var rWtHi) (.var rT2))
              (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))),
            qbStore (.bin .add (.var rWtLo) (.var rT2))
              (.bin .add (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))) (.const 1)),
            qbSet rT2 (.bin .add (.var rT2) (.const 1))]),
        qbAlloc rCfgSink (.var rCfgBits), qbStore (.var rCfgSink) (.const 1)])
      cfg dataBits witBits
      (QBP0PostPre10 cfg OuterMut dataBits witBits fp k s0 vs cs)
      (fun s => ∃ bP gP,
        QBState0 cfg OuterMut dataBits witBits fp k bP gP (8192 * (k + 2) ^ 3)
          s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
      (80 * (k + 2) + 40) := by
    intro cw hew ow mw bw0 rw hcw hrw hlw hpw
      ⟨env, bPtr, gatesPtr, ⟨heU, heV, hs0b, hfpB, hbDisj, hgInit⟩,
        Mut2, env2, wtHiPtr, wtLoPtr, hO2, hBM2, hMutW, hmf2, hbm2,
        hk2, hlQ2, hcfg2, hlH2, hbw2, hmax2, hb2, hg2, hi2, hu2, hv2,
        ht12, hwh2, hwl2, ht02, ht22, hgw2, hgwl2, hwdisj, hwlen, hfpW, hInitA2, hil2⟩ hcwo
    let Inv2 : ℕ → MiniState → Prop := fun idx s =>
      idx ≤ k + 1 ∧
      MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0
        (Function.update env2 rT2 idx) vs cs (ΔInit + 2 * (k + 1) + 114 + idx * 124) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
      ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
      wtLoPtr + (k + 1) ≤ s.mem.length ∧
      (∀ j, j < idx →
        s.mem.getD (wtHiPtr + j) 0 = uBase2 + 2 * j ∧
        s.mem.getD (wtLoPtr + j) 0 = uBase2 + 2 * j + 1)
    let cond2 : MiniExpr 56 := .bin .lt (.var rT2) (.var rT1)
    let Inv2Ex : MiniState → Prop := fun s => ∃ idx, Inv2 idx s
    let BodyPre2 : MiniState → Prop := fun s => ∃ idx, idx < k + 1 ∧
      MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0
        (Function.update env2 rT2 idx) vs cs (ΔInit + 2 * (k + 1) + 132 + idx * 124) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
      ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
      wtLoPtr + (k + 1) ≤ s.mem.length ∧
      (∀ j, j < idx →
        s.mem.getD (wtHiPtr + j) 0 = uBase2 + 2 * j ∧
        s.mem.getD (wtLoPtr + j) 0 = uBase2 + 2 * j + 1)
    let Var2 : MiniState → ℕ := fun s => k + 1 - s.mem.getD (fp + rT2.1) 0
    have hBody2 : MiniExecBlockOk lib
        (qbSeqs [
          qbStore (.bin .add (.var rWtHi) (.var rT2))
            (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))),
          qbStore (.bin .add (.var rWtLo) (.var rT2))
            (.bin .add (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))) (.const 1)),
          qbSet rT2 (.bin .add (.var rT2) (.const 1))])
        cfg dataBits witBits BodyPre2 (fun sc s' => Inv2Ex s' ∧ Var2 s' < Var2 sc)
        (fun _ => 56) := by
      intro cb heb ob mb bb rb hcb hrb hlb hpb
        ⟨idx, hlt, hmfB, hbmB, hiaB, hwlB, hprB⟩ hcb2
      let envIdx := Function.update env2 rT2 idx
      have hVarSc : Var2 mb = k + 1 - idx := by
        have hg := hmfB.1.2.2.2 rT2
        simp only [Var2, List.getD_eq_getElem?_getD, hg, Function.update_self,
          Option.getD_some]
      have hrWH : envIdx rWtHi = wtHiPtr := by
        dsimp only [envIdx]; rw [Function.update_of_ne (by decide)]; exact hwh2
      have hrWL : envIdx rWtLo = wtLoPtr := by
        dsimp only [envIdx]; rw [Function.update_of_ne (by decide)]; exact hwl2
      have hrT0 : envIdx rT0 = uBase2 := by
        dsimp only [envIdx]; rw [Function.update_of_ne (by decide)]; exact ht02
      have hrT2 : envIdx rT2 = idx := Function.update_self _ _ _
      have hMaxB : mb.mem.length ≤ s0.mem.length +
          (ΔInit + 2 * (k + 1) + 132 + (k + 1) * 124) := by
        have := hmfB.2.2; have := Nat.mul_le_mul_right 124 (by omega : idx ≤ k + 1); omega
      have hSltB : mb.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
        dsimp only [ΔInit] at hMaxB; omega) cfg.hMaxW
      have hvalW : uBase2 + 2 * idx + 1 < 2 ^ cfg.W := by dsimp only [uBase2]; omega
      let Mid2a : MiniState → Prop := fun s =>
        MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0 envIdx vs cs
          (ΔInit + 2 * (k + 1) + 172 + idx * 124) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
        ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
        wtLoPtr + (k + 1) ≤ s.mem.length ∧
        s.mem.getD (wtHiPtr + idx) 0 = uBase2 + 2 * idx ∧
        (∀ j, j < idx →
          s.mem.getD (wtHiPtr + j) 0 = uBase2 + 2 * j ∧
          s.mem.getD (wtLoPtr + j) 0 = uBase2 + 2 * j + 1)
      have hSt1 : MiniStateOk lib
          (qbStore (.bin .add (.var rWtHi) (.var rT2))
            (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))))
          cfg dataBits witBits (fun s => s = mb) Mid2a 21 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by dsimp only [MiniExpr.timeCost]; omega)
          (mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := Mut2)
            (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
            (addrE := .bin .add (.var rWtHi) (.var rT2))
            (valE := .bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2)))
            (P := fun s => s = mb) (envOf := fun _ => envIdx)
            (Δ := ΔInit + 2 * (k + 1) + 132 + idx * 124) (Q := Mid2a)
            (fun s hs => by
              subst s
              have haS : (MiniExpr.bin .add (.var rWtHi) (.var rT2) : MiniExpr 56).safe
                  cfg witBits mb.mem envIdx := by
                dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [hrWH, hrT2]; exact ⟨Or.inl rfl, trivial, trivial, by omega⟩
              have hvS : (MiniExpr.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2)) :
                  MiniExpr 56).safe cfg witBits mb.mem envIdx := by
                dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [hrT0, hrT2]; exact ⟨Or.inl rfl, trivial,
                  ⟨Or.inr (Or.inr (Or.inl rfl)), h2W, trivial, by omega⟩, by omega⟩
              have := hmfB.2.2
              refine ⟨hmfB, haS, hvS, by dsimp only [MiniExpr.memCost, ΔInit] at *; omega, ?_⟩
              dsimp only [MiniExpr.eval, miniBinEval]; rw [hrWH, hrT2]
              exact ⟨(hMutW idx hlt).1, by omega,
                Or.inr (by have := hiaB.1; omega), by omega⟩)
            (fun s s' hs hf' hsle _ hpres hval => by
              subst s
              dsimp only [MiniExpr.eval, miniBinEval] at hf' hpres hval
              simp only [hrWH, hrT0, hrT2] at hpres hval
              have heqAt : ∀ u, u < wtHiPtr → u ≠ cfg.M → s'.mem.getD u 0 = mb.mem.getD u 0 :=
                fun u hu hne => by
                  have hp := hpres u (by omega) (by omega) hne
                  rw [List.getD_eq_getElem?_getD, hp, ← List.getD_eq_getElem?_getD]
              have hbm' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ := by
                rcases hbmB with ⟨hb1, hb2', hm0, hm1, hg1, hg2, hgm, hdj, hgl, hnw, hg0, hg1',
                  _⟩
                exact ⟨le_trans hb1 hsle, hb2', hm0, hm1, le_trans hg1 hsle, hg2, hgm, hdj, hgl,
                  hnw, by rw [heqAt bPtr (by omega) hm0, hg0],
                  by rw [heqAt (bPtr + 1) (by omega) hm1, hg1'], fun j hj => by cases hj⟩
              have hia' : ArrOk cfg s'.mem (env rInit) ((List.range lHalf).map (2 + ·)) := by
                refine ⟨le_trans hiaB.1 hsle, hiaB.2.1, fun j hj => ?_⟩
                have g := hiaB.2.2 j hj
                refine ⟨g.1, ?_, g.2.2⟩
                simp only [List.length_map, List.length_range] at hj
                have hp := hpres (env rInit + j) (by
                  have := hiaB.1; simp only [List.length_map, List.length_range] at this; omega)
                  (by omega)
                  g.1
                rw [List.getD_eq_getElem?_getD, hp, ← List.getD_eq_getElem?_getD, g.2.1]
              refine ⟨⟨hf'.1, hf'.2.1, by
                have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
                hbm', hia', le_trans hwlB hsle,
                by simp [List.getD_eq_getElem?_getD, hval], fun j hj => ?_⟩
              have hp1 := hpres (wtHiPtr + j) (by omega) (by omega)
                (by have := hmfB.1.2.1; have := cfg.minAddr_ge; omega)
              have hp2 := hpres (wtLoPtr + j) (by omega) (by omega)
                (by have := hmfB.1.2.1; have := cfg.minAddr_ge; omega)
              exact ⟨by rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]
                        exact (hprB j hj).1,
                     by rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]
                        exact (hprB j hj).2⟩))
      let Mid2b : MiniState → Prop := fun s =>
        MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0 envIdx vs cs
          (ΔInit + 2 * (k + 1) + 216 + idx * 124) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
        ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
        wtLoPtr + (k + 1) ≤ s.mem.length ∧
        (∀ j, j < idx + 1 →
          s.mem.getD (wtHiPtr + j) 0 = uBase2 + 2 * j ∧
          s.mem.getD (wtLoPtr + j) 0 = uBase2 + 2 * j + 1)
      have hSt2 : MiniStateOk lib
          (qbStore (.bin .add (.var rWtLo) (.var rT2))
            (.bin .add (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))) (.const 1)))
          cfg dataBits witBits Mid2a Mid2b 24 := by
        intro c2 he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2
          ⟨hf2a, hbm2a, hia2a, hwl2a, hhI, hpr2a⟩ hco2
        exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by dsimp only [MiniExpr.timeCost]; omega)
          (mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := Mut2)
            (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
            (addrE := .bin .add (.var rWtLo) (.var rT2))
            (valE := .bin .add (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2)))
              (.const 1))
            (P := fun s => s = m2) (envOf := fun _ => envIdx)
            (Δ := ΔInit + 2 * (k + 1) + 172 + idx * 124) (Q := Mid2b)
            (fun s hs => by
              subst s
              have hMax2a : m2.mem.length ≤ s0.mem.length +
                  (ΔInit + 2 * (k + 1) + 172 + (k + 1) * 124) := by
                have := hf2a.2.2; have := Nat.mul_le_mul_right 124 (by omega : idx ≤ k + 1)
                omega
              have hSlt2a : m2.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
                dsimp only [ΔInit] at hMax2a; omega) cfg.hMaxW
              have haS : (MiniExpr.bin .add (.var rWtLo) (.var rT2) : MiniExpr 56).safe
                  cfg witBits m2.mem envIdx := by
                dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [hrWL, hrT2]; exact ⟨Or.inl rfl, trivial, trivial, by omega⟩
              have hvS : (MiniExpr.bin .add
                  (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))) (.const 1) :
                  MiniExpr 56).safe cfg witBits m2.mem envIdx := by
                dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [hrT0, hrT2]; exact ⟨Or.inl rfl, ⟨Or.inl rfl, trivial,
                  ⟨Or.inr (Or.inr (Or.inl rfl)), h2W, trivial, by omega⟩, by omega⟩,
                  by omega, by omega⟩
              have := hf2a.2.2
              refine ⟨hf2a, haS, hvS, by dsimp only [MiniExpr.memCost, ΔInit] at *; omega, ?_⟩
              dsimp only [MiniExpr.eval, miniBinEval]; rw [hrWL, hrT2]
              exact ⟨(hMutW idx hlt).2, by omega,
                Or.inr (by have := hia2a.1; omega), by omega⟩)
            (fun s s' hs hf' hsle _ hpres hval => by
              subst s
              dsimp only [MiniExpr.eval, miniBinEval] at hf' hpres hval
              simp only [hrWL, hrT0, hrT2] at hpres hval
              have heqAt : ∀ u, u < wtHiPtr → u ≠ cfg.M → s'.mem.getD u 0 = m2.mem.getD u 0 :=
                fun u hu hne => by
                  have hp := hpres u (by omega) (by omega) hne
                  rw [List.getD_eq_getElem?_getD, hp, ← List.getD_eq_getElem?_getD]
              have hbm' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ := by
                rcases hbm2a with ⟨hb1, hb2', hm0, hm1, hg1, hg2, hgm, hdj, hgl, hnw, hg0, hg1',
                  _⟩
                exact ⟨le_trans hb1 hsle, hb2', hm0, hm1, le_trans hg1 hsle, hg2, hgm, hdj, hgl,
                  hnw, by rw [heqAt bPtr (by omega) hm0, hg0],
                  by rw [heqAt (bPtr + 1) (by omega) hm1, hg1'], fun j hj => by cases hj⟩
              have hia' : ArrOk cfg s'.mem (env rInit) ((List.range lHalf).map (2 + ·)) := by
                refine ⟨le_trans hia2a.1 hsle, hia2a.2.1, fun j hj => ?_⟩
                have g := hia2a.2.2 j hj
                refine ⟨g.1, ?_, g.2.2⟩
                simp only [List.length_map, List.length_range] at hj
                have hp := hpres (env rInit + j) (by
                  have := hia2a.1; simp only [List.length_map, List.length_range] at this; omega)
                  (by omega)
                  g.1
                rw [List.getD_eq_getElem?_getD, hp, ← List.getD_eq_getElem?_getD, g.2.1]
              refine ⟨⟨hf'.1, hf'.2.1, by
                have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
                hbm', hia', le_trans hwl2a hsle, fun j hj => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hji | hje
              · have hp1 := hpres (wtHiPtr + j) (by omega) (by omega)
                  (by have := hf2a.1.2.1; have := cfg.minAddr_ge; omega)
                have hp2 := hpres (wtLoPtr + j) (by omega) (by omega)
                  (by have := hf2a.1.2.1; have := cfg.minAddr_ge; omega)
                exact ⟨by rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]
                          exact (hpr2a j hji).1,
                       by rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]
                          exact (hpr2a j hji).2⟩
              · subst j
                have hp1 := hpres (wtHiPtr + idx) (by omega) (by omega)
                  (by have := hf2a.1.2.1; have := cfg.minAddr_ge; omega)
                exact ⟨by rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD, hhI],
                       by simp [List.getD_eq_getElem?_getD, hval]⟩)))
          he2 hc2 hr2 hl2 hp2 rfl hco2
      have hInc2 : MiniStateOk lib (qbSet rT2 (.bin .add (.var rT2) (.const 1)))
          cfg dataBits witBits Mid2b (fun s' => Inv2Ex s' ∧ Var2 s' < Var2 mb) 11 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by dsimp only [MiniExpr.timeCost]; omega)
          (mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut2)
            (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rT2)
            (e := .bin .add (.var rT2) (.const 1)) (P := Mid2b)
            (envOf := fun _ => envIdx)
            (Δ := ΔInit + 2 * (k + 1) + 216 + idx * 124)
            (Q := fun s' => Inv2Ex s' ∧ Var2 s' < Var2 mb)
            (fun s ⟨hfM, _, _, _, _⟩ => by
              have := hfM.2.2
              have hsf : (MiniExpr.bin .add (.var rT2) (.const 1) : MiniExpr 56).safe
                  cfg witBits s.mem envIdx := by
                dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
                rw [hrT2]; exact ⟨Or.inl rfl, trivial, by omega, by omega⟩
              exact ⟨hfM, hsf, by dsimp only [MiniExpr.memCost, ΔInit] at *; omega⟩)
            (fun s s' ⟨_, hbmM, hiaM, hlM, hprM⟩ hf' hfr => by
              dsimp only [MiniExpr.eval, miniBinEval] at hf'; rw [hrT2] at hf'
              have hupd : Function.update envIdx rT2 (idx + 1) =
                  Function.update env2 rT2 (idx + 1) := by
                dsimp only [envIdx]; rw [Function.update_idem]
              rw [hupd] at hf'
              have hgVar : Var2 s' = k + 1 - (idx + 1) := by
                have hg := hf'.1.2.2.2 rT2
                simp only [Var2, List.getD_eq_getElem?_getD, hg, Function.update_self,
                  Option.getD_some]
              refine ⟨⟨idx + 1, hlt, ⟨hf'.1, hf'.2.1, by
                have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM2 a ha).2.1) hbmM,
                qbArr_frameF hfr (by omega) hiaM, le_trans hlM hfr.1, fun j hj => by
                  have hp1 := hfr.2 (wtHiPtr + j) (by omega) (by omega)
                    (by have := hmfB.1.2.1; have := cfg.minAddr_ge; omega)
                  have hp2 := hfr.2 (wtLoPtr + j) (by omega) (by omega)
                    (by have := hmfB.1.2.1; have := cfg.minAddr_ge; omega)
                  exact ⟨by rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]
                            exact (hprM j hj).1,
                         by rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]
                            exact (hprM j hj).2⟩⟩, by omega⟩))
      exact (miniStateOk_seq hSt1 (miniStateOk_seq hSt2 hInc2))
        heb hcb hrb hlb hpb rfl hcb2
    have hW2 : MiniStateOk lib
        (whileMini (cond2.compile 0) (qbSeqs [
          qbStore (.bin .add (.var rWtHi) (.var rT2))
            (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))),
          qbStore (.bin .add (.var rWtLo) (.var rT2))
            (.bin .add (.bin .add (.var rT0) (.bin .mul (.const 2) (.var rT2))) (.const 1)),
          qbSet rT2 (.bin .add (.var rT2) (.const 1))]))
        cfg dataBits witBits (Inv2 0)
          (fun s => k + 1 ≤ k + 1 ∧
            MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0
              (Function.update env2 rT2 (k + 1)) vs cs
              (ΔInit + 2 * (k + 1) + 132 + (k + 1) * 124) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
            ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
            wtLoPtr + (k + 1) ≤ s.mem.length ∧
            ∀ j, j < k + 1 → s.mem.getD (wtHiPtr + j) 0 = uBase2 + 2 * j ∧
              s.mem.getD (wtLoPtr + j) 0 = uBase2 + 2 * j + 1)
          ((k + 2) * 67) := by
      intro cwl hewl owl mwl bwl rwl hcwl hrwl hlwl hpwl hInv0 hcwol
      let PostW2 : MiniState → Prop := fun s => k + 1 ≤ k + 1 ∧
        MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0
          (Function.update env2 rT2 (k + 1)) vs cs
          (ΔInit + 2 * (k + 1) + 132 + (k + 1) * 124) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
        ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
        wtLoPtr + (k + 1) ≤ s.mem.length ∧
        ∀ j, j < k + 1 → s.mem.getD (wtHiPtr + j) 0 = uBase2 + 2 * j ∧
          s.mem.getD (wtLoPtr + j) 0 = uBase2 + 2 * j + 1
      have hW : MiniExecBlockOk lib _ cfg dataBits witBits _ _ _ :=
        miniStateOk_whileExpr Inv2Ex BodyPre2 PostW2 Var2 (readEnv fp 56)
        cond2 56 vs cs
        (fun s ⟨idx, hle, hmfW, _, _, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hmfW.1]
          have := hmfW.2.2; have := Nat.mul_le_mul_right 124 hle
          have hcm : cond2.memCost = 18 := rfl
          exact ⟨hmfW.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
            by dsimp only [ΔInit] at *; omega⟩)
        hBody2
        (fun s s1 ⟨idx, hle, hmfW, hbmW, hiaW, hlW, hprW⟩ hfr hs1 hf1 hevz => by
          rw [miniFrameOk_readEnv_eq hmfW.1] at hevz hf1
          have heq : idx = k + 1 := by
            dsimp only [cond2, MiniExpr.eval, miniBinEval] at hevz
            have hne := of_ite_eq_zero hevz
            rw [Function.update_self, Function.update_of_ne (by decide), ht12] at hne; omega
          subst idx
          exact ⟨le_rfl, ⟨hf1, memFrame_false_to_mutFrame hmfW.2.1 hfr,
            by have := hmfW.2.2; have hcm : cond2.memCost = 18 := rfl; omega⟩,
            builderMemOk_frameFalse hfr hbmW,
            arrOk_frameDisj hfr (fun _ _ h => h.elim) hiaW, le_trans hlW hfr.1, fun j hj => by
              have hp1 := hfr.2 (wtHiPtr + j) (by omega) (fun x => x)
                (by have := hmfW.1.2.1; have := cfg.minAddr_ge; omega)
              have hp2 := hfr.2 (wtLoPtr + j) (by omega) (fun x => x)
                (by have := hmfW.1.2.1; have := cfg.minAddr_ge; omega)
              exact ⟨by rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]
                        exact (hprW j hj).1,
                     by rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]
                        exact (hprW j hj).2⟩⟩)
        (fun s s1 ⟨idx, hle, hmfW, hbmW, hiaW, hlW, hprW⟩ hfr hs1 hf1 hevnz => by
          rw [miniFrameOk_readEnv_eq hmfW.1] at hevnz hf1
          have hlt : idx < k + 1 := by
            dsimp only [cond2, MiniExpr.eval, miniBinEval] at hevnz
            have hlt_ := of_ite_ne_zero hevnz
            rwa [Function.update_self, Function.update_of_ne (by decide), ht12] at hlt_
          have hV1 : Var2 s = k + 1 - idx := by
            have hg := hmfW.1.2.2.2 rT2
            simp only [Var2, List.getD_eq_getElem?_getD, hg, Function.update_self,
              Option.getD_some]
          have hV2 : Var2 s1 = k + 1 - idx := by
            have hg := hf1.2.2.2 rT2
            simp only [Var2, List.getD_eq_getElem?_getD, hg, Function.update_self,
              Option.getD_some]
          refine ⟨⟨idx, hlt, ⟨hf1, memFrame_false_to_mutFrame hmfW.2.1 hfr,
            by have := hmfW.2.2; have hcm : cond2.memCost = 18 := rfl; omega⟩,
            builderMemOk_frameFalse hfr hbmW,
            arrOk_frameDisj hfr (fun _ _ h => h.elim) hiaW, le_trans hlW hfr.1, fun j hj => by
              have hp1 := hfr.2 (wtHiPtr + j) (by omega) (fun x => x)
                (by have := hmfW.1.2.1; have := cfg.minAddr_ge; omega)
              have hp2 := hfr.2 (wtLoPtr + j) (by omega) (fun x => x)
                (by have := hmfW.1.2.1; have := cfg.minAddr_ge; omega)
              exact ⟨by rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]
                        exact (hprW j hj).1,
                     by rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]
                        exact (hprW j hj).2⟩⟩, by omega⟩)
        (fun _ s' _ ⟨idx, hle, hmfW, _, _, _, _⟩ =>
          ⟨by have := hmfW.1.2.1; omega,
           by have := hmfW.2.2; have := Nat.mul_le_mul_right 124 hle
              dsimp only [ΔInit] at *; omega⟩)
        (fun _ p ⟨idx, hlt, ⟨hf, hf0, hl⟩, a1, a2, a3, a4⟩ =>
          ⟨idx, hlt, ⟨miniFrameOk_with_pc p hf, hf0, hl⟩, a1, a2, a3, a4⟩)
        (fun s p => rfl)
        (fun _ p ⟨idx, hle, ⟨hf, hf0, hl⟩, a1, a2, a3, a4⟩ =>
          ⟨idx, hle, ⟨miniFrameOk_with_pc p hf, hf0, hl⟩, a1, a2, a3, a4⟩)
        (fun _ p ⟨hle, ⟨hf, hf0, hl⟩, a1, a2, a3, a4⟩ =>
          ⟨hle, ⟨miniFrameOk_with_pc p hf, hf0, hl⟩, a1, a2, a3, a4⟩)
        (fun _ ⟨idx, hlt, hmfW, _, _, _, _⟩ => by
          have hg := hmfW.1.2.2.2 rT2
          simp only [Var2, List.getD_eq_getElem?_getD, hg, Function.update_self,
            Option.getD_some]; omega)
      have hct : cond2.timeCost = 9 := rfl
      exact (miniExecBlockOk_mono (Cost' := fun _ => (k + 2) * 67)
        (fun _ h => h) (fun _ _ _ h => h)
        (fun s _ => Nat.mul_le_mul (Nat.add_le_add_right (Nat.sub_le _ _) 1)
          (by rw [hct])) hW) hewl hcwl hrwl hlwl hpwl ⟨0, hInv0⟩ hcwol
    have hInvStart : Inv2 0 mw := by
      refine ⟨Nat.zero_le _, ?_, hbm2, hInitA2, hwlen, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      have hup : Function.update env2 rT2 0 = env2 := by
        funext j; by_cases hj : j = rT2
        · subst hj; rw [Function.update_self]; exact ht22.symm
        · exact Function.update_of_ne hj _ _
      rw [hup]; exact ⟨hmf2.1, hmf2.2.1, by
        have h := hmf2.2.2; dsimp only [ΔInit, lHalf, cfgBits, lQ]; linarith only [h]⟩
    have hSink : MiniStateOk lib
        (seqMini (qbAlloc rCfgSink (.var rCfgBits)) (qbStore (.var rCfgSink) (.const 1)))
        cfg dataBits witBits
        (fun s => k + 1 ≤ k + 1 ∧
          MutFrameInv cfg Mut2 (fun _ => False) dataBits witBits fp 56 s0
            (Function.update env2 rT2 (k + 1)) vs cs
            (ΔInit + 2 * (k + 1) + 132 + (k + 1) * 124) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
          ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
          wtLoPtr + (k + 1) ≤ s.mem.length ∧
          ∀ j, j < k + 1 → s.mem.getD (wtHiPtr + j) 0 = uBase2 + 2 * j ∧
            s.mem.getD (wtLoPtr + j) 0 = uBase2 + 2 * j + 1)
        (fun s => ∃ bP gP,
          QBState0 cfg OuterMut dataBits witBits fp k bP gP (8192 * (k + 2) ^ 3)
            s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
        22 := by
      intro cs1 hes os1 ms1 bs1 rs1 hcs1 hrs1 hls1 hps1 ⟨_, hmfW, hbmW, hiaW, hwlW, hprW⟩ hcos1
      let envW := Function.update env2 rT2 (k + 1)
      have hwCfg : envW rCfgBits = cfgBits := by
        dsimp only [envW]; rw [Function.update_of_ne (by decide)]; exact hcfg2
      let P11a : MiniState → Prop := fun s => ∃ sinkPtr,
        let MutS := fun a => Mut2 a ∨ (sinkPtr ≤ a ∧ a < sinkPtr + cfgBits)
        let envS := Function.update envW rCfgSink sinkPtr
        MutFrameInv cfg MutS (fun _ => False) dataBits witBits fp 56 s0 envS vs cs
          (ΔInit + 2 * (k + 1) + 132 + (k + 1) * 124 + cfgBits + 20) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
        ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
        gatesPtr + 3 * maxGates ≤ sinkPtr ∧ sinkPtr + cfgBits ≤ s.mem.length ∧
        wtLoPtr + (k + 1) ≤ sinkPtr ∧
        (∀ j, j < cfgBits → s.mem[sinkPtr + j]? = some 0) ∧
        (∀ j, j < k + 1 →
          s.mem.getD (wtHiPtr + j) 0 = uBase2 + 2 * j ∧
          s.mem.getD (wtLoPtr + j) 0 = uBase2 + 2 * j + 1)
      have h11a : MiniStateOk lib (qbAlloc rCfgSink (.var rCfgBits)) cfg dataBits witBits
          (fun s => s = ms1) P11a 10 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := Mut2)
            (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rCfgSink)
            (lenE := .var rCfgBits) (P := fun s => s = ms1) (envOf := fun _ => envW)
            (Δ := ΔInit + 2 * (k + 1) + 132 + (k + 1) * 124) (Q := P11a)
            (fun s hs => by
              subst s; dsimp only [MiniExpr.eval]; rw [hwCfg]
              exact ⟨hmfW, trivial, by
                have h := hmfW.2.2; dsimp only [ΔInit, MiniExpr.memCost] at h ⊢
                linarith only [h, hMemBnd, hlHL, hcfgL]⟩)
            (fun s s' ptr hs hp1 _ hf' hfr hz => by
              subst s; dsimp only [MiniExpr.eval] at hf' hp1 hz; rw [hwCfg] at hf' hz
              have hsl : ptr + cfgBits ≤ s'.mem.length := by
                have := hz (cfgBits - 1) (by dsimp only [cfgBits]; omega)
                have := (List.getElem?_eq_some_iff.mp this).1; omega
              refine ⟨ptr, ⟨hf'.1, hf'.2.1, by
                have h := hf'.2.2; dsimp only [MiniExpr.memCost] at h; linarith only [h]⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM2 a ha).2.1) hbmW,
                qbArr_frameF hfr (by omega) hiaW, by omega, hsl, le_trans hwlW hp1, hz,
                fun j hj => by
                  have hp1' := hfr.2 (wtHiPtr + j) (by omega) (by omega)
                    (by have := hmfW.1.2.1; have := cfg.minAddr_ge; omega)
                  have hp2' := hfr.2 (wtLoPtr + j) (by omega) (by omega)
                    (by have := hmfW.1.2.1; have := cfg.minAddr_ge; omega)
                  exact ⟨by rw [List.getD_eq_getElem?_getD, hp1', ← List.getD_eq_getElem?_getD]
                            exact (hprW j hj).1,
                         by rw [List.getD_eq_getElem?_getD, hp2', ← List.getD_eq_getElem?_getD]
                            exact (hprW j hj).2⟩⟩))
      have h11b : MiniStateOk lib (qbStore (.var rCfgSink) (.const 1)) cfg dataBits witBits
          P11a (fun s => ∃ bP gP,
            QBState0 cfg OuterMut dataBits witBits fp k bP gP (8192 * (k + 2) ^ 3)
              s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
          12 := by
        intro cs2 hes2 os2 ms2 bs2 rs2 hcs2 hrs2 hls2 hps2
          ⟨sinkPtr, hfS, hbmS, hiaS, hgS, hlenS, hwlS, hzS, hprS⟩ hcos2
        let MutS := fun a => Mut2 a ∨ (sinkPtr ≤ a ∧ a < sinkPtr + cfgBits)
        let envS := Function.update envW rCfgSink sinkPtr
        have hsSink : envS rCfgSink = sinkPtr := Function.update_self _ _ _
        exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by dsimp only [MiniExpr.timeCost]; omega)
          (mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := MutS)
            (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
            (addrE := .var rCfgSink) (valE := .const 1)
            (P := fun s => s = ms2) (envOf := fun _ => envS)
            (Δ := ΔInit + 2 * (k + 1) + 132 + (k + 1) * 124 + cfgBits + 20)
            (Q := fun s => ∃ bP gP,
              QBState0 cfg OuterMut dataBits witBits fp k bP gP (8192 * (k + 2) ^ 3)
                s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
            (fun s hs => by
              subst s; dsimp only [MiniExpr.eval, MiniExpr.memCost, MiniExpr.safe]; rw [hsSink]
              refine ⟨hfS, trivial, by omega,
                by have h := hfS.2.2; dsimp only [ΔInit] at h
                   linarith only [h, hMemBnd, hlHL, hcfgL],
                Or.inr (by dsimp only [cfgBits]; omega),
                by omega, Or.inr (by have := hiaS.1; have := cfg.minAddr_ge; omega),
                by dsimp only [cfgBits] at hlenS; omega⟩)
            (fun s s' hs hf' hsle _ hpres hval => by
              subst s; dsimp only [MiniExpr.eval] at hf' hpres hval
              rw [hsSink] at hpres hval
              have heS : ∀ r : Fin 56, r.1 < 11 → envS r = env2 r := fun r hr => by
                dsimp only [envS, envW]
                have hcs : rCfgSink.1 = 11 := rfl
                have ht2v : rT2.1 = 42 := rfl
                rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega),
                  Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]
              have heqU : ∀ u, u < sinkPtr → u ≠ cfg.M → s'.mem.getD u 0 = ms2.mem.getD u 0 :=
                fun u hu hne => by
                  have hp := hpres u (by omega) (by omega) hne
                  rw [List.getD_eq_getElem?_getD, hp, ← List.getD_eq_getElem?_getD]
              have hbm' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ := by
                rcases hbmS with ⟨hb1, hb2', hm0, hm1, hg1, hg2, hgm, hdj, hgl, hnw, hg0, hg1',
                  _⟩
                exact ⟨le_trans hb1 hsle, hb2', hm0, hm1, le_trans hg1 hsle, hg2, hgm, hdj, hgl,
                  hnw, by rw [heqU bPtr (by omega) hm0, hg0],
                  by rw [heqU (bPtr + 1) (by omega) hm1, hg1'], fun j hj => by cases hj⟩
              have hSlt : s'.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
                have := hf'.2.2; dsimp only [MiniExpr.memCost, ΔInit] at *; omega) cfg.hMaxW
              have hia' : ArrOk cfg s'.mem (env rInit) ((List.range lHalf).map (2 + ·)) := by
                refine ⟨le_trans hiaS.1 hsle, hiaS.2.1, fun j hj => ?_⟩
                have g := hiaS.2.2 j hj
                refine ⟨g.1, ?_, g.2.2⟩
                have hltL : env rInit + j < env rInit + lHalf := by
                  simp only [List.length_map, List.length_range] at hj; omega
                rw [heqU _ (by omega) g.1, g.2.1]
              have hWtHA : ArrOk cfg s'.mem wtHiPtr
                  ((List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + 2 * c) := by
                refine ⟨by simp; omega, by simp; omega, fun j hj => ?_⟩
                simp only [List.length_map, List.length_range] at hj
                have hneM : wtHiPtr + j ≠ cfg.M := by
                  have := hmfW.1.2.1; have := cfg.minAddr_ge; omega
                rw [heqU _ (by omega) hneM, (hprS j hj).1]
                simp only [List.getElem_map, List.getElem_range]
                exact ⟨hneM, rfl, by omega⟩
              have hWtLA : ArrOk cfg s'.mem wtLoPtr
                  ((List.range (k + 1)).map fun c => 2 + 2 * k + 1 + 4 * lQ + (2 * c + 1)) := by
                refine ⟨by simp; omega, by simp; omega, fun j hj => ?_⟩
                simp only [List.length_map, List.length_range] at hj
                have hneM : wtLoPtr + j ≠ cfg.M := by
                  have := hmfW.1.2.1; have := cfg.minAddr_ge; omega
                rw [heqU _ (by omega) hneM, (hprS j hj).2]
                simp only [List.getElem_map, List.getElem_range]
                exact ⟨hneM, rfl, by omega⟩
              have hSinkA : ArrOk cfg s'.mem sinkPtr
                  ([1] ++ List.replicate (cfgBits - 1) 0) := by
                have hsl : ([1] ++ List.replicate (cfgBits - 1) 0).length = cfgBits := by
                  simp; dsimp only [cfgBits]; omega
                refine ⟨by rw [hsl]; exact le_trans hlenS hsle,
                  by rw [hsl]; omega, fun j hj => ?_⟩
                rw [hsl] at hj
                have hneM : sinkPtr + j ≠ cfg.M := by
                  have := hmfW.1.2.1; have := cfg.minAddr_ge; omega
                refine ⟨hneM, ?_, ?_⟩
                · cases j with
                  | zero =>
                    simp only [Nat.add_zero, List.getD_eq_getElem?_getD, hval]
                    rfl
                  | succ m =>
                    have hp := hpres (sinkPtr + (m + 1)) (by omega) (by omega) hneM
                    rw [List.getD_eq_getElem?_getD, hp, hzS (m + 1) hj, Option.getD_some]
                    simp [List.getElem_replicate]
                · cases j with
                  | zero =>
                    simp only [List.cons_append, List.getElem_cons_zero]
                    exact lt_trans one_lt_two h2W
                  | succ m => simp [List.getElem_replicate]
              have hb0 : QBBase0 cfg s'.mem k bPtr gatesPtr maxGates envS := by
                refine ⟨by rw [heS rK (by decide)]; exact hk2,
                  by rw [heS rLQ (by decide)]; exact hlQ2,
                  by rw [heS rCfgBits (by decide), heS rLQ (by decide), hlQ2]; exact hcfg2,
                  by rw [heS rLHalf (by decide), heS rCfgBits (by decide), hcfg2]; exact hlH2,
                  by rw [heS rBw (by decide), heS rLQ (by decide), hlQ2]; exact hbw2,
                  by rw [heS rMaxG (by decide)]; exact hmax2,
                  by rw [heS rBPtr (by decide)]; exact hb2,
                  by rw [heS rGPtr (by decide)]; exact hg2,
                  by rw [heS rInit (by decide), hi2]; dsimp only [envS, envW]
                     rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                       hu2]; exact heU,
                  by rw [heS rCfgBits (by decide), hcfg2]; dsimp only [envS, envW]
                     simp only [Function.update_of_ne (show rVBase ≠ rCfgSink by decide),
                       Function.update_of_ne (show rVBase ≠ rT2 by decide),
                       Function.update_of_ne (show rUBase ≠ rCfgSink by decide),
                       Function.update_of_ne (show rUBase ≠ rT2 by decide), hv2, hu2]
                     exact heV,
                  hkW, hbDisj, by rw [heS rInit (by decide), hi2]; exact hgInit,
                  by rw [heS rWtHi (by decide), hwh2]; exact hgw2,
                  by rw [heS rWtLo (by decide), hwl2]; exact hgwl2,
                  by rw [hsSink]; exact hgS,
                  by rw [heS rInit (by decide), hi2, heS rLHalf (by decide), hlH2]; exact hia',
                  by rw [heS rWtHi (by decide), hwh2, heS rLQ (by decide), hlQ2]; exact hWtHA,
                  by rw [heS rWtLo (by decide), hwl2, heS rLQ (by decide), hlQ2]; exact hWtLA,
                  by rw [hsSink, heS rCfgBits (by decide), hcfg2]; exact hSinkA⟩
              have hDel : ΔInit + 2 * (k + 1) + 132 + (k + 1) * 124 + cfgBits + 20 +
                  (MiniExpr.var rCfgSink : MiniExpr 56).memCost +
                  (MiniExpr.const 1 : MiniExpr 56).memCost ≤
                  24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800 := by
                have hc1 : (MiniExpr.var rCfgSink : MiniExpr 56).memCost = 8 := rfl
                have hc2 : (MiniExpr.const 1 : MiniExpr 56).memCost = 2 := rfl
                dsimp only [ΔInit]; linarith only [hlHL, hcfgL, hc1, hc2]
              have hBM' : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
                  MutS a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False) :=
                fun a ha => ⟨Or.inl (hBM2 a ha).1, (hBM2 a ha).2⟩
              refine ⟨bPtr, gatesPtr, MutS, envS, fun a ha => Or.inl (hO2 a ha), hBM',
                ⟨hf'.1, hf'.2.1, by have h := hf'.2.2; linarith only [h, hDel]⟩,
                ?_, hb0, hs0b, hfpB, hbDisj⟩
              rw [heS rLHalf (by decide), hlH2]; exact hbm')))
          hes2 hcs2 hrs2 hls2 hps2 rfl hcos2
      exact (miniStateOk_seq h11a h11b) hes hcs1 hrs1 hls1 hps1 rfl hcos1
    exact (miniStateOk_mono (c' := 80 * (k + 2) + 40)
      (fun _ h => h) (fun _ h => h) (by linarith only)
      (miniStateOk_seq hW2 hSink)) hew hcw hrw hlw hpw hInvStart hcwo
  have hPre : MiniStateOk lib _ cfg dataBits witBits
      (QBP0PostInit cfg OuterMut dataBits witBits fp k s0 vs cs)
      (QBP0PostPre10 cfg OuterMut dataBits witBits fp k s0 vs cs) 57 :=
    qbP0_s10pre hkW hMem
  have hAll : MiniStateOk lib _ cfg dataBits witBits
      (QBP0PostInit cfg OuterMut dataBits witBits fp k s0 vs cs)
      (fun s => ∃ bPtr gatesPtr,
        QBState0 cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
          s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
      (80 * (k + 2) + 100) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only)
      (miniStateOk_seq hPre hLoop2And11)
  rwa [qbSeqs_append] at hAll

theorem qbP0_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    (hkW : 65536 * (k + 2) ^ 3 < 2 ^ cfg.W)
    (hfpMin : cfg.minAddr ≤ fp) (hOrig : orig.mem.length + 2 = fp)
    (hfpS0 : fp + 56 ≤ s0.mem.length)
    (_hMutB : ∀ a, OuterMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hMem : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem) :
    MiniStateOk lib qbP0Body cfg dataBits witBits
      (fun s => MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0
        (fun j : Fin 56 => ([k] : List ℕ).getD j.1 0) vs cs 0 s)
      (fun s => ∃ bPtr gatesPtr,
        QBState0 cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
          s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
      (1500 * (k + 2) + 500) := by
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 3 * (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let bw := max (2 * lQ + 4) (Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4))
  let maxGates := 8192 * (k + 2) ^ 3
  have hbwB := buildQStep_bw_bounds k
  have hlQPos : 1 ≤ lQ := Nat.clog_pos (by decide) (by omega)
  have hlQL : lQ ≤ k + 2 := hbwB.1
  have hcfgL : cfgBits ≤ 7 * (k + 2) := by dsimp only [cfgBits]; omega
  have hlHL : lHalf ≤ 23 * (k + 2) := by dsimp only [lHalf, cfgBits]; omega
  have hbwL : bw ≤ 7 * (k + 2) := hbwB.2.2.2
  have hmaxW : maxGates < 2 ^ cfg.W := by dsimp only [maxGates]; omega
  have h3maxW : 3 * maxGates < 2 ^ cfg.W := by dsimp only [maxGates]; omega
  have hK3 : 8 ≤ (k + 2) ^ 3 := by
    have h2K : 2 ≤ k + 2 := by omega
    calc 8 = 2 ^ 3 := by decide
      _ ≤ (k + 2) ^ 3 := Nat.pow_le_pow_left h2K 3
  have hk13 : k + 2 ≤ (k + 2) ^ 3 := qb_k2_le_cube k
  have h48W : 48 * (k + 2) * (8 + lQ) + k + 4 < 2 ^ cfg.W := by
    have h8 : 8 + lQ ≤ 5 * (k + 2) := by omega
    have hm : 48 * (k + 2) * (8 + lQ) ≤ 48 * (k + 2) * (5 * (k + 2)) :=
      Nat.mul_le_mul_left _ h8
    have hsq : 48 * (k + 2) * (5 * (k + 2)) = 240 * ((k + 2) * (k + 2)) := by ring
    have hcub : 240 * ((k + 2) * (k + 2)) ≤ 240 * (k + 2) ^ 3 := by
      have : (k + 2) * (k + 2) ≤ (k + 2) ^ 3 := by
        calc (k + 2) * (k + 2) = 1 * ((k + 2) * (k + 2)) := (Nat.one_mul _).symm
          _ ≤ (k + 2) * ((k + 2) * (k + 2)) := Nat.mul_le_mul_right _ (by omega)
          _ = (k + 2) ^ 3 := by ring
      omega
    omega
  have hMemBnd :
      s0.mem.length + (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) + 100 ≤ cfg.maxMem := by
    dsimp only [qbBuildBodyMem] at hMem
    linarith only [hMem, hk13]
  have h2W : 2 < 2 ^ cfg.W := by omega
  have h4W : 4 < 2 ^ cfg.W := by omega
  have h8192W : 8192 < 2 ^ cfg.W := by omega
  have hs1to5 : MiniStateOk lib
      (qbSeqs [
        qbSet rLQ (.clog2 (.bin .add (.var rK) (.const 2))),
        qbSet rCfgBits (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
          (.bin .mul (.const 3) (.bin .add (.var rK) (.const 1)))),
        qbSet rLHalf (.bin .add (.bin .mul (.const 2) (.var rK))
          (.bin .mul (.const 3) (.var rCfgBits))),
        qbSet rT0 (.bin .add (.bin .mul (.const 2) (.var rLQ)) (.const 4)),
        qbSet rT1 (.clog2 (.bin .add (.bin .add
          (.bin .mul (.bin .mul (.const 48) (.bin .add (.var rK) (.const 2)))
            (.bin .add (.const 8) (.var rLQ)))
          (.var rK)) (.const 4))),
        seqMini ((MiniExpr.bin .lt (.var rT0) (.var rT1) : MiniExpr 56).compile 0)
          (ifJzMini (qbSet rBw (.var rT0)) (qbSet rBw (.var rT1))),
        qbSet rT0 (.bin .add (.var rK) (.const 2)),
        qbSet rMaxG (.bin .mul (.const 8192)
          (.bin .mul (.bin .mul (.var rT0) (.var rT0)) (.var rT0)))])
      cfg dataBits witBits
      (fun s => MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0
        (fun j : Fin 56 => ([k] : List ℕ).getD j.1 0) vs cs 0 s)
      (fun s => ∃ env,
        MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 300 s ∧
        env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
        env rBw = bw ∧ env rMaxG = maxGates) 200 := by
    let P1 : MiniState → Prop := fun s => ∃ env,
      MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 24 s ∧
      env rK = k ∧ env rLQ = lQ
    let P2 : MiniState → Prop := fun s => ∃ env,
      MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 68 s ∧
      env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits
    let P3 : MiniState → Prop := fun s => ∃ env,
      MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 104 s ∧
      env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf
    let P4a : MiniState → Prop := fun s => ∃ env,
      MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 132 s ∧
      env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
      env rT0 = 2 * lQ + 4
    let P4b : MiniState → Prop := fun s => ∃ env,
      MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 188 s ∧
      env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
      env rT0 = 2 * lQ + 4 ∧ env rT1 = Nat.clog 2 (48 * (k + 2) * (8 + lQ) + k + 4)
    let P4c : MiniState → Prop := fun s => ∃ env,
      MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 224 s ∧
      env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
      env rBw = bw
    let P5a : MiniState → Prop := fun s => ∃ env,
      MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 246 s ∧
      env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
      env rBw = bw ∧ env rT0 = k + 2
    have hmSet : ∀ {P Q : MiniState → Prop} {i : Fin 56} {e : MiniExpr 56} {Δ1 Δ2 : ℕ}
        (hSub : ∀ s, P s → ∃ env, MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits
          fp 56 s0 env vs cs Δ1 s ∧ e.safe cfg witBits s.mem env ∧
          Δ1 + e.memCost + 10 ≤ Δ2 ∧
          (∀ s', MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0
            (Function.update env i (e.eval cfg witBits s.mem env)) vs cs Δ2 s' → Q s')),
        Δ2 ≤ 300 → MiniStateOk lib (qbSet i e) cfg dataBits witBits P Q (e.timeCost + 5) := by
      intro P Q i e Δ1 Δ2 hSub h300 code hext off ms b rem hc hrel hlen hpc hp hcont
      obtain ⟨env, hmf, hsf, hdel, hq⟩ := hSub ms hp
      exact (mutStateOk_setVar (lib := lib) (cfg := cfg) (Mut := OuterMut)
        (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := i) (e := e)
        (P := fun s => MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0
          env vs cs Δ1 s ∧ e.safe cfg witBits s.mem env ∧ s = ms)
        (envOf := readEnv fp 56) (Δ := Δ1) (Q := Q)
        (fun s ⟨hf, hs, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2
          exact ⟨hf, hs, by omega⟩)
        (fun s s' ⟨hf, _, hsEq⟩ hf' _ => by
          subst hsEq
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          exact hq s' ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
        hext hc hrel hlen hpc ⟨hmf, hsf, rfl⟩ hcont
    have h1 : MiniStateOk lib (qbSet rLQ (.clog2 (.bin .add (.var rK) (.const 2))))
        cfg dataBits witBits
        (fun s => MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0
          (fun j : Fin 56 => ([k] : List ℕ).getD j.1 0) vs cs 0 s)
        P1 12 :=
      hmSet (Δ1 := 0) (Δ2 := 24) (fun s hmf => by
        let env0 : Fin 56 → ℕ := fun j => ([k] : List ℕ).getD j.1 0
        have hk0 : env0 rK = k := rfl
        have hsf : (MiniExpr.clog2 (.bin .add (.var rK) (.const 2)) : MiniExpr 56).safe
            cfg witBits s.mem env0 := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval]
          exact ⟨Or.inl rfl, trivial, h2W, by rw [hk0]; omega⟩
        refine ⟨env0, hmf, hsf, by decide, fun s' hf' => ⟨_, hf', ?_, ?_⟩⟩
        · rw [Function.update_of_ne (by decide)]; exact hk0
        · rw [Function.update_self]; dsimp only [MiniExpr.eval,
            miniBinEval]; rw [hk0]) (by omega)
    have h2 : MiniStateOk lib (qbSet rCfgBits
        (.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
          (.bin .mul (.const 3) (.bin .add (.var rK) (.const 1)))))
        cfg dataBits witBits P1 P2 22 :=
      hmSet (Δ1 := 24) (Δ2 := 68) (fun s ⟨env, hmf, hkE, hlQE⟩ => by
        have hsf : (MiniExpr.bin .add (.bin .add (.const 1) (.bin .mul (.const 4) (.var rLQ)))
            (.bin .mul (.const 3) (.bin .add (.var rK) (.const 1))) : MiniExpr 56).safe
            cfg witBits s.mem env := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [hkE, hlQE]
          refine ⟨Or.inl rfl, ⟨Or.inl rfl, by omega, ⟨Or.inr (Or.inr (Or.inl rfl)),
            by omega, trivial, by omega⟩, by omega⟩,
            ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, ⟨Or.inl rfl, trivial, by omega, by omega⟩,
              by omega⟩, by omega⟩
        refine ⟨env, hmf, hsf, by decide, fun s' hf' => ⟨_, hf', ?_, ?_, ?_⟩⟩
        · rw [Function.update_of_ne (by decide)]; exact hkE
        · rw [Function.update_of_ne (by decide)]; exact hlQE
        · rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval, cfgBits]
          rw [hkE, hlQE]) (by omega)
    have h3 : MiniStateOk lib (qbSet rLHalf
        (.bin .add (.bin .mul (.const 2) (.var rK)) (.bin .mul (.const 3) (.var rCfgBits))))
        cfg dataBits witBits P2 P3 18 :=
      hmSet (Δ1 := 68) (Δ2 := 104) (fun s ⟨env, hmf, hkE, hlQE, hcfgE⟩ => by
        have hsf : (MiniExpr.bin .add (.bin .mul (.const 2) (.var rK))
            (.bin .mul (.const 3) (.var rCfgBits)) : MiniExpr 56).safe cfg witBits s.mem env := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [hkE, hcfgE]
          refine ⟨Or.inl rfl, ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, trivial, by omega⟩,
            ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, trivial, by omega⟩, by omega⟩
        refine ⟨env, hmf, hsf, by decide, fun s' hf' => ⟨_, hf', ?_, ?_, ?_, ?_⟩⟩
        · rw [Function.update_of_ne (by decide)]; exact hkE
        · rw [Function.update_of_ne (by decide)]; exact hlQE
        · rw [Function.update_of_ne (by decide)]; exact hcfgE
        · rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval, lHalf]
          rw [hkE, hcfgE]) (by omega)
    have h4a : MiniStateOk lib (qbSet rT0
        (.bin .add (.bin .mul (.const 2) (.var rLQ)) (.const 4)))
        cfg dataBits witBits P3 P4a 13 :=
      hmSet (Δ1 := 104) (Δ2 := 132) (fun s ⟨env, hmf, hkE, hlQE, hcfgE, hlHE⟩ => by
        have hsf : (MiniExpr.bin .add (.bin .mul (.const 2) (.var rLQ)) (.const 4) :
            MiniExpr 56).safe cfg witBits s.mem env := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [hlQE]
          exact ⟨Or.inl rfl, ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, trivial, by omega⟩,
            by omega, by omega⟩
        refine ⟨env, hmf, hsf, by decide, fun s' hf' => ⟨_, hf', ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [Function.update_of_ne (by decide)]; exact hkE
        · rw [Function.update_of_ne (by decide)]; exact hlQE
        · rw [Function.update_of_ne (by decide)]; exact hcfgE
        · rw [Function.update_of_ne (by decide)]; exact hlHE
        · rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hlQE]) (by omega)
    have h4b : MiniStateOk lib (qbSet rT1 (.clog2 (.bin .add (.bin .add
        (.bin .mul (.bin .mul (.const 48) (.bin .add (.var rK) (.const 2)))
          (.bin .add (.const 8) (.var rLQ)))
        (.var rK)) (.const 4)))) cfg dataBits witBits P4a P4b 28 :=
      hmSet (Δ1 := 132) (Δ2 := 188) (fun s ⟨env, hmf, hkE, hlQE, hcfgE, hlHE, ht0E⟩ => by
        have hsf : (MiniExpr.clog2 (.bin .add (.bin .add
            (.bin .mul (.bin .mul (.const 48) (.bin .add (.var rK) (.const 2)))
              (.bin .add (.const 8) (.var rLQ)))
            (.var rK)) (.const 4)) : MiniExpr 56).safe cfg witBits s.mem env := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [hkE, hlQE]
          have h48a : 48 * (k + 2) < 2 ^ cfg.W := by
            calc 48 * (k + 2) = 48 * (k + 2) * 1 := (Nat.mul_one _).symm
              _ ≤ 48 * (k + 2) * (8 + lQ) := Nat.mul_le_mul_left _ (by omega)
              _ < 2 ^ cfg.W := by omega
          have h48b : 48 * (k + 2) * (8 + lQ) < 2 ^ cfg.W := by omega
          exact ⟨Or.inl rfl, ⟨Or.inl rfl, ⟨Or.inr (Or.inr (Or.inl rfl)),
            ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, ⟨Or.inl rfl, trivial, by omega, by omega⟩,
              h48a⟩,
            ⟨Or.inl rfl, by omega, trivial, by omega⟩, h48b⟩, trivial, by omega⟩, by omega,
            h48W⟩
        refine ⟨env, hmf, hsf, by decide, fun s' hf' => ⟨_, hf', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [Function.update_of_ne (by decide)]; exact hkE
        · rw [Function.update_of_ne (by decide)]; exact hlQE
        · rw [Function.update_of_ne (by decide)]; exact hcfgE
        · rw [Function.update_of_ne (by decide)]; exact hlHE
        · rw [Function.update_of_ne (by decide)]; exact ht0E
        · rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hkE, hlQE])
        (by omega)
    have h4c : MiniStateOk lib (seqMini ((MiniExpr.bin .lt (.var rT0) (.var rT1) :
        MiniExpr 56).compile 0) (ifJzMini (qbSet rBw (.var rT0)) (qbSet rBw (.var rT1))))
        cfg dataBits witBits P4b P4c 21 := by
      intro code hext off ms b rem hc hrel hlen hpc ⟨env, hmf, hkE, hlQE, hcfgE, hlHE, ht0E, ht1E⟩
        hcont
      let condE : MiniExpr 56 := .bin .lt (.var rT0) (.var rT1)
      have hIf : MiniStateOk lib _ cfg dataBits witBits _ P4c _ :=
        mut_ifOk (lib := lib) (bThen := qbSet rBw (.var rT0))
        (bElse := qbSet rBw (.var rT1)) (cfg := cfg) (Mut := OuterMut) (OrigMut := fun _ => False)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 56) (s0 := s0)
        (vs := vs) (cs := cs) (env := env) (Δ := 188) (BThen := 9) (BElse := 9)
        (condE := condE) (condProp := env rT0 < env rT1)
        (P := fun s => MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0
          env vs cs 188 s)
        (Q := P4c)
        (fun s hf => ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
          by have := hf.2.2; have : condE.memCost = 18 := rfl; omega,
          fun hev => by
            dsimp only [condE, MiniExpr.eval, miniBinEval] at hev
            by_contra hlt; simp [hlt] at hev,
          fun hev => by
            dsimp only [condE, MiniExpr.eval, miniBinEval] at hev
            by_contra hge; simp [hge] at hev⟩)
        (fun {c_} hx_ => (hmSet (e := .var rT0) (Δ1 := 188 + condE.memCost) (Δ2 := 224)
          (P := fun s => ¬(env rT0 < env rT1) ∧
            MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs
              (188 + condE.memCost) s)
          (Q := P4c)
          (fun s ⟨hnl, hf⟩ => ⟨env, hf, trivial, by decide, fun s' hf' => by
            refine ⟨_, hf', by rw [Function.update_of_ne (by decide)]; exact hkE,
              by rw [Function.update_of_ne (by decide)]; exact hlQE,
              by rw [Function.update_of_ne (by decide)]; exact hcfgE,
              by rw [Function.update_of_ne (by decide)]; exact hlHE, ?_⟩
            rw [Function.update_self]; dsimp only [MiniExpr.eval]
            have hle : env rT1 ≤ env rT0 := by omega
            dsimp only [bw]; rw [← ht0E, ← ht1E]; exact (Nat.max_eq_left hle).symm⟩)
          (by omega)) hx_)
        (fun {c_} hx_ => (hmSet (e := .var rT1) (Δ1 := 188 + condE.memCost) (Δ2 := 224)
          (P := fun s => (env rT0 < env rT1) ∧
            MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs
              (188 + condE.memCost) s)
          (Q := P4c)
          (fun s ⟨hlt, hf⟩ => ⟨env, hf, trivial, by decide, fun s' hf' => by
            refine ⟨_, hf', by rw [Function.update_of_ne (by decide)]; exact hkE,
              by rw [Function.update_of_ne (by decide)]; exact hlQE,
              by rw [Function.update_of_ne (by decide)]; exact hcfgE,
              by rw [Function.update_of_ne (by decide)]; exact hlHE, ?_⟩
            rw [Function.update_self]; dsimp only [MiniExpr.eval]
            dsimp only [bw]; rw [← ht0E, ← ht1E]; exact (Nat.max_eq_right (le_of_lt hlt)).symm⟩)
          (by omega)) hx_)
        (fun s ⟨env', hmf', _⟩ =>
          ⟨by have := hmf'.2.1.1; have := hfpS0; have := hfpMin; omega,
           by have := hmf'.2.2; have := hMemBnd; have := hK3; omega⟩)
        (fun s p ⟨env', hmf', hrest⟩ => ⟨env', mutFrameInv_with_pc p hmf', hrest⟩)
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have : condE.timeCost = 9 := rfl; omega) hIf)
        hext hc hrel hlen hpc hmf hcont
    have h5a : MiniStateOk lib (qbSet rT0 (.bin .add (.var rK) (.const 2)))
        cfg dataBits witBits P4c P5a 11 :=
      hmSet (Δ1 := 224) (Δ2 := 246) (fun s ⟨env, hmf, hkE, hlQE, hcfgE, hlHE, hbwE⟩ => by
        have hsf : (MiniExpr.bin .add (.var rK) (.const 2) : MiniExpr 56).safe
            cfg witBits s.mem env := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          exact ⟨Or.inl rfl, trivial, h2W, by rw [hkE]; omega⟩
        refine ⟨env, hmf, hsf, by decide, fun s' hf' => ⟨_, hf', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [Function.update_of_ne (by decide)]; exact hkE
        · rw [Function.update_of_ne (by decide)]; exact hlQE
        · rw [Function.update_of_ne (by decide)]; exact hcfgE
        · rw [Function.update_of_ne (by decide)]; exact hlHE
        · rw [Function.update_of_ne (by decide)]; exact hbwE
        · rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval]; rw [hkE]) (by omega)
    have h5b : MiniStateOk lib (qbSet rMaxG (.bin .mul (.const 8192)
        (.bin .mul (.bin .mul (.var rT0) (.var rT0)) (.var rT0))))
        cfg dataBits witBits P5a
        (fun s => ∃ env,
          MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 300 s ∧
          env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
          env rBw = bw ∧ env rMaxG = maxGates) 21 :=
      hmSet (i := rMaxG) (e := .bin .mul (.const 8192)
        (.bin .mul (.bin .mul (.var rT0) (.var rT0)) (.var rT0)))
        (Δ1 := 246) (Δ2 := 300) (fun s ⟨env, hmf, hkE, hlQE, hcfgE, hlHE, hbwE, ht0E⟩ => by
        have hsf : (MiniExpr.bin .mul (.const 8192)
            (.bin .mul (.bin .mul (.var rT0) (.var rT0)) (.var rT0)) : MiniExpr 56).safe
            cfg witBits s.mem env := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [ht0E]
          have hk2 : (k + 2) * (k + 2) < 2 ^ cfg.W := by
            calc (k + 2) * (k + 2) = 1 * ((k + 2) * (k + 2)) := (Nat.one_mul _).symm
              _ ≤ (k + 2) * ((k + 2) * (k + 2)) := Nat.mul_le_mul_right _ (by omega)
              _ = (k + 2) ^ 3 := by ring
              _ < 2 ^ cfg.W := by omega
          have hk3 : (k + 2) * (k + 2) * (k + 2) < 2 ^ cfg.W := by
            have heq : (k + 2) * (k + 2) * (k + 2) = (k + 2) ^ 3 := by ring
            omega
          have h8k : 8192 * ((k + 2) * (k + 2) * (k + 2)) < 2 ^ cfg.W := by
            have heq : (k + 2) * (k + 2) * (k + 2) = (k + 2) ^ 3 := by ring
            omega
          exact ⟨Or.inr (Or.inr (Or.inl rfl)), h8192W,
            ⟨Or.inr (Or.inr (Or.inl rfl)), ⟨Or.inr (Or.inr (Or.inl rfl)), trivial, trivial, hk2⟩,
              trivial, hk3⟩, h8k⟩
        refine ⟨env, hmf, hsf, by decide, fun s' hf' => ⟨_, hf', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [Function.update_of_ne (by decide)]; exact hkE
        · rw [Function.update_of_ne (by decide)]; exact hlQE
        · rw [Function.update_of_ne (by decide)]; exact hcfgE
        · rw [Function.update_of_ne (by decide)]; exact hlHE
        · rw [Function.update_of_ne (by decide)]; exact hbwE
        · rw [Function.update_self]; dsimp only [MiniExpr.eval, miniBinEval, maxGates]
          rw [ht0E]; ring) (by omega)
    intro code_ hxt_
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_seq h1 (miniStateOk_seq h2 (miniStateOk_seq h3 (miniStateOk_seq h4a
        (miniStateOk_seq h4b (miniStateOk_seq h4c (miniStateOk_seq h5a h5b)))))))) hxt_
  let PostBuilder : MiniState → Prop := fun s => ∃ Mut env bPtr gatesPtr,
    (∀ a, OuterMut a → Mut a) ∧
    (∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs
      (24576 * (k + 2) ^ 3 + 360) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
    env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
    env rBw = bw ∧ env rMaxG = maxGates ∧ env rBPtr = bPtr ∧ env rGPtr = gatesPtr ∧
    s0.mem.length ≤ bPtr ∧ fp + 56 ≤ bPtr ∧ bPtr + 2 ≤ gatesPtr ∧
    gatesPtr + 3 * maxGates ≤ s.mem.length
  have hs6to7 : MiniStateOk lib
      (qbSeqs [qbAlloc rBPtr (.const 2),
        qbStore (.var rBPtr) (.bin .add (.const 2) (.var rLHalf)),
        qbAlloc rGPtr (.bin .mul (.const 3) (.var rMaxG))])
      cfg dataBits witBits
      (fun s => ∃ env,
        MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0 env vs cs 300 s ∧
        env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
        env rBw = bw ∧ env rMaxG = maxGates)
      PostBuilder 40 := by
    intro code hext off ms b rem hc hrel hlen hpc ⟨env, hmf, hkE, hlQE, hcfgE, hlHE, hbwE, hmaxE⟩
      hcont
    let P6a : MiniState → Prop := fun s => ∃ bPtr,
      MutFrameInv cfg (fun a => OuterMut a ∨ (bPtr ≤ a ∧ a < bPtr + 2)) (fun _ => False)
        dataBits witBits fp 56 s0 (Function.update env rBPtr bPtr) vs cs 316 s ∧
      ms.mem.length ≤ bPtr ∧ bPtr + 2 ≤ s.mem.length ∧
      s.mem[bPtr]? = some 0 ∧ s.mem[bPtr + 1]? = some 0
    have h6a : MiniStateOk lib (qbAlloc rBPtr (.const 2)) cfg dataBits witBits
        (fun s => s = ms) P6a 7 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := OuterMut)
          (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rBPtr)
          (lenE := .const 2) (P := fun s => s = ms) (envOf := fun _ => env) (Δ := 300)
          (Q := P6a)
          (fun s hs => by
            subst hs; have := hmf.2.2; dsimp only [MiniExpr.eval, MiniExpr.memCost]
            have := hMemBnd; have := hK3; exact ⟨hmf, h2W, by omega⟩)
          (fun s s' ptr hs hp1 _ hf' _ hz => by
            subst hs
            dsimp only [MiniExpr.eval, MiniExpr.memCost] at hf' hp1 hz
            refine ⟨ptr, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hp1,
              by have := hz 1 (by decide); exact Nat.succ_le_of_lt (getElem?_some_lt this),
              hz 0 (by decide), hz 1 (by decide)⟩))
    let P6b : MiniState → Prop := fun s => ∃ bPtr,
      MutFrameInv cfg (fun a => OuterMut a ∨ (bPtr ≤ a ∧ a < bPtr + 2)) (fun _ => False)
        dataBits witBits fp 56 s0 (Function.update env rBPtr bPtr) vs cs 336 s ∧
      ms.mem.length ≤ bPtr ∧ bPtr + 2 ≤ s.mem.length ∧
      s.mem.getD bPtr 0 = 2 + lHalf ∧ s.mem.getD (bPtr + 1) 0 = 0
    have h6b : MiniStateOk lib (qbStore (.var rBPtr) (.bin .add (.const 2) (.var rLHalf)))
        cfg dataBits witBits P6a P6b 11 := by
      intro c2 he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨bPtr, hf2, hmb, hb2len, hz0, hz1⟩ hco2
      let MutB := fun a => OuterMut a ∨ (bPtr ≤ a ∧ a < bPtr + 2)
      let envB := Function.update env rBPtr bPtr
      have huL : envB rLHalf = lHalf := by
        dsimp only [envB]; rw [Function.update_of_ne (by decide)]; exact hlHE
      have huB : envB rBPtr = bPtr := Function.update_self _ _ _
      refine (miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
        (mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := MutB)
          (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
          (addrE := .var rBPtr) (valE := .bin .add (.const 2) (.var rLHalf))
          (P := fun s => s = m2) (envOf := fun _ => envB) (Δ := 316) (Q := P6b)
          (fun s hs => by
            subst hs
            have hvalS : (MiniExpr.bin .add (.const 2) (.var rLHalf) : MiniExpr 56).safe
                cfg witBits s.mem envB := by
              dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
              rw [huL]; exact ⟨Or.inl rfl, h2W, trivial, by omega⟩
            have hbm := hf2.2.2
            have hs0m := hmf.2.1.1
            have hbGe : s0.mem.length ≤ bPtr := le_trans hs0m hmb
            refine ⟨hf2, trivial, hvalS, by
              dsimp only [MiniExpr.memCost]; have := hMemBnd; have := hK3; omega, ?_⟩
            dsimp only [MiniExpr.eval]; rw [huB]
            exact ⟨Or.inr (by omega), by omega, Or.inr (by omega), by omega⟩)
          (fun s s' hs hf' hsle _ hpres hval => by
            subst hs
            dsimp only [MiniExpr.eval, miniBinEval] at hval hpres
            rw [huB] at hval hpres; rw [huL] at hval
            have hbm1 := hpres (bPtr + 1) (by omega) (by omega) (by
              have := hmf.1.2.1; have := cfg.minAddr_ge; have := hmf.2.1.1; omega)
            refine ⟨bPtr, ⟨hf'.1, hf'.2.1, by
                have hml := hf'.2.2; dsimp only [MiniExpr.memCost] at hml; omega⟩,
              hmb, le_trans hb2len hsle, ?_, ?_⟩
            · simp [List.getD_eq_getElem?_getD, hval]
            · simp only [List.getD_eq_getElem?_getD, hbm1, hz1, Option.getD_some])))
        he2 hc2 hr2 hl2 hp2 rfl hco2
      · dsimp only [MiniExpr.timeCost]; omega
    have h7 : MiniStateOk lib (qbAlloc rGPtr (.bin .mul (.const 3) (.var rMaxG)))
        cfg dataBits witBits P6b PostBuilder 12 := by
      intro c3 he3 o3 m3 b3 r3 hc3 hr3 hl3 hp3 ⟨bPtr, hf3, hmb, hb3len, hg0, hg1⟩ hco3
      let MutB := fun a => OuterMut a ∨ (bPtr ≤ a ∧ a < bPtr + 2)
      let envB := Function.update env rBPtr bPtr
      have huM : envB rMaxG = maxGates := by
        dsimp only [envB]; rw [Function.update_of_ne (by decide)]; exact hmaxE
      have huL : envB rLHalf = lHalf := by
        dsimp only [envB]; rw [Function.update_of_ne (by decide)]; exact hlHE
      have huB : envB rBPtr = bPtr := Function.update_self _ _ _
      refine (miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
        (mutStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := MutB)
          (OrigMut := fun _ => False) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := rGPtr)
          (lenE := .bin .mul (.const 3) (.var rMaxG))
          (P := fun s => s = m3) (envOf := fun _ => envB) (Δ := 336) (Q := PostBuilder)
          (fun s hs => by
            subst hs
            have hls : (MiniExpr.bin .mul (.const 3) (.var rMaxG) : MiniExpr 56).safe
                cfg witBits s.mem envB := by
              dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
              rw [huM]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, trivial, h3maxW⟩
            have := hf3.2.2; dsimp only [MiniExpr.eval, miniBinEval]; rw [huM]
            have hmc : (MiniExpr.bin .mul (.const 3) (.var rMaxG) : MiniExpr 56).memCost = 12 :=
              rfl
            exact ⟨hf3, hls, by
              dsimp only [maxGates] at *; have := hMemBnd; have := hK3; omega⟩)
          (fun s s' gatesPtr hs hp1 _ hf' hfr hz => by
            subst hs
            dsimp only [MiniExpr.eval, miniBinEval] at hf' hp1 hz
            rw [huM] at hf' hz
            have hg3len : gatesPtr + 3 * maxGates ≤ s'.mem.length := by
              rcases Nat.eq_zero_or_pos maxGates with hz0 | hpos
              · omega
              · have := hz (3 * maxGates - 1) (by omega)
                have hlt := getElem?_some_lt this
                omega
            have hs0b : s0.mem.length ≤ bPtr := le_trans hmf.2.1.1 hmb
            have hbg : bPtr + 2 ≤ gatesPtr := le_trans hb3len hp1
            have h3m : 3 * maxGates = 24576 * (k + 2) ^ 3 := by
              dsimp only [maxGates]; ring
            have hmcG : (MiniExpr.bin .mul (.const 3) (.var rMaxG) : MiniExpr 56).memCost = 12 :=
              rfl
            have hSlt : s'.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
              have := hf'.2.2; rw [hmcG, h3m] at this; have := hMemBnd; have := hK3; omega)
              cfg.hMaxW
            let MutG := fun a => MutB a ∨ (gatesPtr ≤ a ∧ a < gatesPtr + 3 * maxGates)
            let envG := Function.update envB rGPtr gatesPtr
            have hBMG : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
                MutG a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False) := by
              intro a ha; rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨Or.inl (Or.inr ⟨h1, h2⟩), by omega, by omega⟩
              · exact ⟨Or.inr ⟨h1, h2⟩, by omega, by omega⟩
            have hg0' : s'.mem.getD bPtr 0 = 2 + lHalf := by
              have := hfr.2 bPtr (by omega) (by omega) (by
                have := hmf.1.2.1; have := cfg.minAddr_ge; omega)
              rw [List.getD_eq_getElem?_getD, this, ← List.getD_eq_getElem?_getD, hg0]
            have hg1' : s'.mem.getD (bPtr + 1) 0 = 0 := by
              have := hfr.2 (bPtr + 1) (by omega) (by omega) (by
                have := hmf.1.2.1; have := cfg.minAddr_ge; omega)
              rw [List.getD_eq_getElem?_getD, this, ← List.getD_eq_getElem?_getD, hg1]
            have hbmOK : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ :=
              ⟨by omega, by omega, by have := hmf.1.2.1; have := cfg.minAddr_ge; omega,
               by have := hmf.1.2.1; have := cfg.minAddr_ge; omega, hg3len, by omega,
               fun a ha => by have := hmf.1.2.1; have := cfg.minAddr_ge; omega,
               Or.inl hbg, Nat.zero_le _,
               by dsimp only; linarith only [hlHL, hk13, hkW],
               hg0', hg1', fun j hj => by cases hj⟩
            have heK : envG rK = k := by
              dsimp only [envG, envB]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hkE
            have heLQ : envG rLQ = lQ := by
              dsimp only [envG, envB]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hlQE
            have heCfg : envG rCfgBits = cfgBits := by
              dsimp only [envG, envB]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hcfgE
            have heLH : envG rLHalf = lHalf := by
              dsimp only [envG, envB]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hlHE
            have heBw : envG rBw = bw := by
              dsimp only [envG, envB]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hbwE
            have heMax : envG rMaxG = maxGates := by
              dsimp only [envG, envB]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hmaxE
            have heB : envG rBPtr = bPtr := by
              dsimp only [envG, envB]; rw [Function.update_of_ne (by decide)]; exact huB
            have heG : envG rGPtr = gatesPtr := Function.update_self _ _ _
            refine ⟨MutG, envG, bPtr, gatesPtr, fun a ha => Or.inl (Or.inl ha), hBMG,
              ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmcG, h3m] at *; omega⟩,
              hbmOK, heK, heLQ, heCfg, heLH, heBw, heMax, heB, heG, hs0b, by omega, hbg, hg3len⟩)))
        he3 hc3 hr3 hl3 hp3 rfl hco3
      · dsimp only [MiniExpr.timeCost]; omega
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
      (miniStateOk_seq h6a (miniStateOk_seq h6b h7)))
      hext hc hrel hlen hpc rfl hcont
  let PostInit : MiniState → Prop := fun s => ∃ Mut env bPtr gatesPtr,
    (∀ a, OuterMut a → Mut a) ∧
    (∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False)) ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs
      (24576 * (k + 2) ^ 3 + 71 * lHalf + 470) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates ⟨2 + lHalf, []⟩ ∧
    env rK = k ∧ env rLQ = lQ ∧ env rCfgBits = cfgBits ∧ env rLHalf = lHalf ∧
    env rBw = bw ∧ env rMaxG = maxGates ∧ env rBPtr = bPtr ∧ env rGPtr = gatesPtr ∧
    env rUBase = env rInit + 2 * k ∧ env rVBase = env rUBase + cfgBits ∧
    s0.mem.length ≤ bPtr ∧ fp + 56 ≤ bPtr ∧ bPtr + 2 ≤ gatesPtr ∧
    gatesPtr + 3 * maxGates ≤ env rInit ∧
    ArrOk cfg s.mem (env rInit) ((List.range lHalf).map (2 + ·)) ∧
    env rInit + lHalf ≤ s.mem.length
  have hs8to9 : MiniStateOk lib _ cfg dataBits witBits
      (QBP0PostBuilder cfg OuterMut dataBits witBits fp k s0 vs cs)
      (QBP0PostInit cfg OuterMut dataBits witBits fp k s0 vs cs) (1200 * (k + 2) + 120) :=
    qbP0_s8to9 hkW hMem
  have hs10to11 : MiniStateOk lib _ cfg dataBits witBits
      (QBP0PostInit cfg OuterMut dataBits witBits fp k s0 vs cs)
      (fun s => ∃ bPtr gatesPtr,
        QBState0 cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
          s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
      (80 * (k + 2) + 100) :=
    qbP0_s10to11 hkW hMem
  have hAll : MiniStateOk lib _ cfg dataBits witBits
      (fun s => MutFrameInv cfg OuterMut (fun _ => False) dataBits witBits fp 56 s0
        (fun j : Fin 56 => ([k] : List ℕ).getD j.1 0) vs cs 0 s)
      (fun s => ∃ bPtr gatesPtr,
        QBState0 cfg OuterMut dataBits witBits fp k bPtr gatesPtr (8192 * (k + 2) ^ 3)
          s0 vs cs (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
      (1500 * (k + 2) + 500) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only)
      (miniStateOk_seq hs1to5 (miniStateOk_seq hs6to7 (miniStateOk_seq hs8to9 hs10to11)))
  rwa [qbSeqs_append, qbSeqs_append, qbSeqs_append] at hAll


end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
