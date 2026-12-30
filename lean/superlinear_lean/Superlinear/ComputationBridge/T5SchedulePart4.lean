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

public import Superlinear.ComputationBridge.T5SchedulePart4c

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

abbrev QBFrameMut (bPtr gatesPtr maxGates fp a : ℕ) : Prop :=
  BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 56)

private theorem not_builderMut_of_ge {bPtr gatesPtr maxGates a : ℕ}
    (hb : bPtr + 2 ≤ gatesPtr) (ha : gatesPtr + 3 * maxGates ≤ a) :
    ¬ BuilderMut bPtr gatesPtr maxGates a := fun h => by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem qbArr_frameB {cfg : MiniCfg} {s s' : MiniState}
    {fp bPtr gatesPtr maxGates ptr : ℕ} {xs : List ℕ}
    (hfr : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s')
    (hfp : fp + 56 ≤ bPtr) (hb : bPtr + 2 ≤ gatesPtr) (hlo : gatesPtr + 3 * maxGates ≤ ptr)
    (ha : ArrOk cfg s.mem ptr xs) : ArrOk cfg s'.mem ptr xs :=
  arrOk_frameDisj hfr (fun j _ h => by
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega) ha

private theorem qbBase1_frameB {cfg : MiniCfg} {s s' : MiniState}
    {k fp bPtr gatesPtr maxGates : ℕ} {env : Fin 56 → ℕ}
    (hfr : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s')
    (hfp : fp + 56 ≤ bPtr) (hb : bPtr + 2 ≤ gatesPtr)
    (hb1 : QBBase1 cfg s.mem k bPtr gatesPtr maxGates env) :
    QBBase1 cfg s'.mem k bPtr gatesPtr maxGates env :=
  qbBase1_frame hfr (fun a ha hm => by
    rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega) hb1

private theorem arrOk_unique {cfg : MiniCfg} {mem : List ℕ} {ptr : ℕ} {xs ys : List ℕ}
    (hlen : xs.length = ys.length) (hx : ArrOk cfg mem ptr xs) (hy : ArrOk cfg mem ptr ys) :
    xs = ys :=
  List.ext_getElem hlen fun j hj _ => by
    have gx := (hx.2.2 j hj).2.1
    have gy := (hy.2.2 j (hlen ▸ hj)).2.1
    rw [← gx, gy]

theorem arrOk_loadSafe {cfg : MiniCfg} {mem : List ℕ} {ptr idx : ℕ} {xs : List ℕ}
    (ha : ArrOk cfg mem ptr xs) (hidx : idx < xs.length) :
    ptr + idx < mem.length ∧ ptr + idx ≠ cfg.M ∧ mem.getD (ptr + idx) 0 = xs[idx] := by
  have g := ha.2.2 idx hidx
  have ha1 := ha.1
  exact ⟨by omega, g.1, g.2.1⟩

theorem qCircuitGatesMemOk_of_builderMemOk {cfg : MiniCfg} {mem : List ℕ}
    {gatesPtr maxGates bPtr : ℕ} {qb : QCircuitBuilder}
    (hbm : BuilderMemOk cfg mem bPtr gatesPtr maxGates qb) :
    QCircuitGatesMemOk cfg mem gatesPtr qb.gates := by
  rcases hbm with ⟨_, _, _, _, hg1, hg2, hgm, _, hgl, _, _, _, hgs⟩
  exact ⟨by omega, by omega, fun a ha => hgm a (by omega), hgs⟩

attribute [local irreducible] qbP2Pure qbP3Pure qbP4Pure in
theorem qb_stepBd {k maxGates step W : ℕ} {qb : QCircuitBuilder}
    (hMaxG : maxGates = 8192 * (k + 2) ^ 3)
    (hW : 65536 * (k + 2) ^ 3 < 2 ^ W)
    (hinv0 : qGateInv ⟨2 + (2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1))), []⟩ qb)
    (hinv4 : qGateInv qb
      (qbP4Pure k
        (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2).1
        (qbP2Pure k).2.1 (qbP2Pure k).2.2.1 (qbP2Pure k).2.2.2.1 (qbP2Pure k).2.2.2.2.1
        (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1 (qbP2Pure k).2.2.2.2.2.2).2.1
        (qbP3Pure k (qbP2Pure k).1 (qbP2Pure k).2.2.2.2.2.1
          (qbP2Pure k).2.2.2.2.2.2).2.2).1)
    (hStep : step ≤ 4096 * (k + 2) ^ 3) :
    qb.gates.length + step ≤ maxGates ∧ qb.nextWire + step < 2 ^ W := by
  have hpb := qbPhases_bounds k
  have hB := hpb.2.2.2.2 qb hinv0 hinv4
  have hlQL := (buildQStep_bw_bounds k).1
  have hlHL : 2 * k + 3 * (1 + 4 * Nat.clog 2 (k + 2) + 3 * (k + 1)) ≤ 23 * (k + 2) := by
    omega
  have hkCu : k + 2 ≤ (k + 2) ^ 3 := qb_k2_le_cube k
  have h1Cu : 1 ≤ (k + 2) ^ 3 := by omega
  have h23 : 2 + 23 * (k + 2) + 8192 * (k + 2) ^ 3 < 65536 * (k + 2) ^ 3 := by
    linarith only [hkCu, h1Cu]
  exact ⟨by omega, by omega⟩

theorem qbStep_copyPad {lib : List MiniInstr} {qbCopyPadOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {Δ maxCopy maxDst : ℕ} {qb : QCircuitBuilder}
    {iOut : Fin 56} (hi : 24 ≤ iOut.1) {srcE startE copyE padE dstE : MiniExpr 56}
    (hCopy : MiniSubSpec qbCopyPadCode lib qbCopyPadOff cfg dataBits witBits
      (QBCopyPadPre cfg) (fun m0 a m' r' => QBCopyPadPost cfg m0 m' a r')
      (fun a => qbCopyPadMem (a.getD 2 0) (a.getD 4 0))
      (fun a => qbCopyPadTime (a.getD 2 0)))
    (hAM : argsMemCost [srcE, startE, copyE, padE, dstE] ≤ 40)
    (hAT : argsTimeCost [srcE, startE, copyE, padE, dstE] ≤ 20)
    (hMax : s0.mem.length + Δ + maxDst + maxCopy * 110 + 350 ≤ cfg.maxMem)
    {xs : List ℕ} {lPad dLen : ℕ} {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      srcE.safe cfg witBits mem env ∧ startE.safe cfg witBits mem env ∧
      copyE.safe cfg witBits mem env ∧ padE.safe cfg witBits mem env ∧
      dstE.safe cfg witBits mem env ∧
      xs.length = copyE.eval cfg witBits mem env ∧
      padE.eval cfg witBits mem env = lPad ∧ dstE.eval cfg witBits mem env = dLen ∧
      lPad + xs.length ≤ dLen ∧ xs.length ≤ maxCopy ∧ dLen ≤ maxDst ∧ dLen < 2 ^ cfg.W ∧
      ArrOk cfg mem (srcE.eval cfg witBits mem env + startE.eval cfg witBits mem env) xs)
    (hPost : ∀ s s' env outPtr,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ outPtr →
      ArrOk cfg s'.mem outPtr (qbCopyPadSpec xs lPad dLen) →
      E2 s'.mem (Function.update env iOut outPtr)) :
    MiniStateOk lib (qbCall qbCopyPadOff iOut [srcE, startE, copyE, padE, dstE])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxDst + maxCopy * 110 + 340) qb E2) (maxCopy * 65 + 160) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callCopyPad hCopy hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (srcE := srcE) (startE := startE) (copyE := copyE) (padE := padE) (dstE := dstE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxCopy := maxCopy) (maxDst := maxDst)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxDst + maxCopy * 110 + 340) qb E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hsrc := hp.2.2.2.2.2.2.2.2.2.2.2.2
      have hmS := hf.2.2
      refine ⟨hf, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        by rw [hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, ← hp.2.2.2.2.2.1]
           exact hp.2.2.2.2.2.2.2.2.1,
        by rw [← hp.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.2.2.1,
        by rw [hp.2.2.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hp.2.2.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [← hp.2.2.2.2.2.1]; exact hsrc.2.1,
        fun j hj => by
          rw [← hp.2.2.2.2.2.1] at hj
          have g := hsrc.2.2 j hj
          exact ⟨by have := hsrc.1; omega, g.1,
            by rw [g.2.1]; exact g.2.2⟩,
        by omega⟩)
    (fun s s' outPtr ⟨hf, hbmS, hb1S, hexS⟩ hf' hfr hsle harr => by
      rw [miniFrameOk_readEnv_eq hf.1] at hf'
      have hp := hPre s.mem env hb1S hexS
      rw [miniFrameOk_readEnv_eq hf.1] at harr
      have harr1 := harr xs hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1] at harr1
      have hbm' := builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmS
      have hgOut : gatesPtr + 3 * maxGates ≤ outPtr := le_trans hbmS.2.2.2.2.1 hsle
      have hfrB : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' :=
        ⟨hfr.1, fun a ha hna hne => hfr.2 a ha (fun h => hna (Or.inr h)) hne⟩
      have huLH : Function.update env iOut outPtr rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      refine ⟨Mut, Function.update env iOut outPtr, hOut, hBM, hf', hbm',
        qbBase1_update hi _ (qbBase1_frame hfr (fun a ha => by omega) hb1S),
        hs0b, hfp, hb2, by rw [huLH]; exact hgi,
        hPost s s' env outPtr hfrB hb1S hexS hgOut harr1⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont
theorem qbStep_ltVecBE {lib : List MiniInstr} {qbGateOff qbLtOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxLen : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {xsE ysE nE : MiniExpr 56} {xs ys : List ℕ}
    (hLt : MiniMutSubSpec (qbLtVecBECode qbGateOff) lib qbLtOff cfg dataBits witBits
      builderMutOf (QBLtVecBEPre cfg) (QBLtVecBEPost cfg)
      (fun a => qbLtVecBEMem (a.getD 5 0)) (fun a => qbLtVecBETime (a.getD 5 0)))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, ysE, nE] ≤ 48)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, ysE, nE] ≤ 24)
    (hMax : s0.mem.length + Δ + maxLen * 2600 + 380 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 6 * xs.length ≤ maxGates ∧ qb.nextWire + 6 * xs.length < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      xsE.safe cfg witBits mem env ∧ ysE.safe cfg witBits mem env ∧
      nE.safe cfg witBits mem env ∧ nE.eval cfg witBits mem env = xs.length ∧
      xs.length = ys.length ∧ xs.length ≤ maxLen ∧
      ArrOk cfg mem (xsE.eval cfg witBits mem env) xs ∧
      ArrOk cfg mem (ysE.eval cfg witBits mem env) ys ∧
      gatesPtr + 3 * maxGates ≤ xsE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ ysE.eval cfg witBits mem env)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      E2 s'.mem (Function.update env iOut (qBuildLtVecBE qb xs ys).2)) :
    MiniStateOk lib (qbCallB qbLtOff iOut [xsE, ysE, nE]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxLen * 2600 + 370) (qBuildLtVecBE qb xs ys).1 E2) (maxLen * 1400 + 1520) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callLtVecBE hLt hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG) (xsE := xsE) (ysE := ysE) (nE := nE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxLen := maxLen)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxLen * 2600 + 370) (qBuildLtVecBE qb xs ys).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      exact ⟨qb, xs, ys, hf, hp.1, hp.2.1, hp.2.2.1,
        by rw [hp.2.2.2.1]; exact hp.2.2.2.2.2.1, hp.2.2.2.1.symm,
        by rw [hp.2.2.2.1, hp.2.2.2.2.1],
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by have := hp.2.2.2.2.2.2.2.2.1; omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by have := hp.2.2.2.2.2.2.2.2.2; omega),
        hbmS, by rw [hp.2.2.2.1]; exact hBd.1, by rw [hp.2.2.2.1]; exact hBd.2, hBM, by omega⟩)
    (fun s s' qbS xsS ysS ⟨hf, hbmS, hb1S, hexS⟩ hxl hyl hax hay hbmS' hf' hfr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hxl hyl hax hay hbmS' hf' hfr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      obtain rfl := (arrOk_unique (by rw [hxl, hp.2.2.2.1]) hax hp.2.2.2.2.2.2.1).symm
      obtain rfl := (arrOk_unique (by rw [hyl, hp.2.2.2.1, hp.2.2.2.2.1]) hay
        hp.2.2.2.2.2.2.2.1).symm
      have huLH : Function.update env iOut (qBuildLtVecBE qb xs ys).2 rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut (qBuildLtVecBE qb xs ys).2, hOut, hBM, hf', hbm',
        qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S), hs0b, hfp, hb2,
        by rw [huLH]; exact qGateInv_trans hgi (qBuildLtVecBE_gateInv _ _ _),
        hPost s s' env hfr hb1S hexS⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_eqVec {lib : List MiniInstr} {qbGateOff qbFoldOff qbEqOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxLen : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {xsE ysE nE : MiniExpr 56} {xs ys : List ℕ}
    (hEq : MiniMutSubSpec (qbEqVecCode qbGateOff qbFoldOff) lib qbEqOff cfg dataBits witBits
      builderMutOf (QBEqVecPre cfg) (QBEqVecPost cfg)
      (fun a => qbEqVecMem (a.getD 5 0)) (fun a => qbEqVecTime (a.getD 5 0)))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, ysE, nE] ≤ 48)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, ysE, nE] ≤ 24)
    (hMax : s0.mem.length + Δ + maxLen * 1050 + 670 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 2 * xs.length ≤ maxGates ∧ qb.nextWire + 2 * xs.length < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      xsE.safe cfg witBits mem env ∧ ysE.safe cfg witBits mem env ∧
      nE.safe cfg witBits mem env ∧ nE.eval cfg witBits mem env = xs.length ∧
      xs.length = ys.length ∧ xs.length ≤ maxLen ∧
      ArrOk cfg mem (xsE.eval cfg witBits mem env) xs ∧
      ArrOk cfg mem (ysE.eval cfg witBits mem env) ys ∧
      gatesPtr + 3 * maxGates ≤ xsE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ ysE.eval cfg witBits mem env)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      E2 s'.mem (Function.update env iOut (qBuildEqVec qb xs ys).2)) :
    MiniStateOk lib (qbCallB qbEqOff iOut [xsE, ysE, nE]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxLen * 1050 + 660) (qBuildEqVec qb xs ys).1 E2) (maxLen * 600 + 870) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callEqVec hEq hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG) (xsE := xsE) (ysE := ysE) (nE := nE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxLen := maxLen)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxLen * 1050 + 660) (qBuildEqVec qb xs ys).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      exact ⟨qb, xs, ys, hf, hp.1, hp.2.1, hp.2.2.1,
        by rw [hp.2.2.2.1]; exact hp.2.2.2.2.2.1, hp.2.2.2.1.symm,
        by rw [hp.2.2.2.1, hp.2.2.2.2.1],
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by have := hp.2.2.2.2.2.2.2.2.1; omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by have := hp.2.2.2.2.2.2.2.2.2; omega),
        hbmS, by rw [hp.2.2.2.1]; exact hBd.1, by rw [hp.2.2.2.1]; exact hBd.2, hBM, by omega⟩)
    (fun s s' qbS xsS ysS ⟨hf, hbmS, hb1S, hexS⟩ hxl hyl hax hay hbmS' hf' hfr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hxl hyl hax hay hbmS' hf' hfr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      obtain rfl := (arrOk_unique (by rw [hxl, hp.2.2.2.1]) hax hp.2.2.2.2.2.2.1).symm
      obtain rfl := (arrOk_unique (by rw [hyl, hp.2.2.2.1, hp.2.2.2.2.1]) hay
        hp.2.2.2.2.2.2.2.1).symm
      have huLH : Function.update env iOut (qBuildEqVec qb xs ys).2 rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut (qBuildEqVec qb xs ys).2, hOut, hBM, hf', hbm',
        qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S), hs0b, hfp, hb2,
        by rw [huLH]; exact qGateInv_trans hgi (qBuildEqVec_gateInv _ _ _),
        hPost s s' env hfr hb1S hexS⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_eqConstBE {lib : List MiniInstr}
    {qbConstOff qbGateOff qbFoldOff qbEqOff qbEqCOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxLen : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {xsE nE valE : MiniExpr 56} {xs : List ℕ} {val : ℕ}
    (hEqC : MiniMutSubSpec (qbEqConstBECode qbConstOff qbEqOff) lib qbEqCOff
      cfg dataBits witBits builderMutOf (QBEqConstBEPre cfg) (QBEqConstBEPost cfg)
      (fun a => qbEqConstBEMem (a.getD 4 0)) (fun a => qbEqConstBETime (a.getD 4 0)))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, nE, valE] ≤ 48)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, nE, valE] ≤ 24)
    (hMax : s0.mem.length + Δ + maxLen * 1200 + 1130 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 2 * xs.length ≤ maxGates ∧ qb.nextWire + 2 * xs.length < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      xsE.safe cfg witBits mem env ∧ nE.safe cfg witBits mem env ∧
      valE.safe cfg witBits mem env ∧
      nE.eval cfg witBits mem env = xs.length ∧ valE.eval cfg witBits mem env = val ∧
      xs.length ≤ maxLen ∧ val < 2 ^ cfg.W ∧
      ArrOk cfg mem (xsE.eval cfg witBits mem env) xs ∧
      gatesPtr + 3 * maxGates ≤ xsE.eval cfg witBits mem env)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      E2 s'.mem (Function.update env iOut (qBuildEqConstBE qb xs val).2)) :
    MiniStateOk lib (qbCallB qbEqCOff iOut [xsE, nE, valE]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxLen * 1200 + 1120) (qBuildEqConstBE qb xs val).1 E2)
      (maxLen * 700 + 1170) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callEqConstBE (_qbGateOff := qbGateOff) (_qbFoldOff := qbFoldOff)
    hEqC hAM hAT
    (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG) (xsE := xsE) (nE := nE) (valE := valE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxLen := maxLen)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxLen * 1200 + 1120) (qBuildEqConstBE qb xs val).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      exact ⟨qb, xs, hf, hp.1, hp.2.1, hp.2.2.1,
        by rw [hp.2.2.2.1]; exact hp.2.2.2.2.2.1, by rw [hp.2.2.2.2.1]; exact hp.2.2.2.2.2.2.1,
        hp.2.2.2.1.symm, hp.2.2.2.2.2.2.2.1,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by have := hp.2.2.2.2.2.2.2.2; omega),
        hbmS, by rw [hp.2.2.2.1]; exact hBd.1, by rw [hp.2.2.2.1]; exact hBd.2, hBM, by omega⟩)
    (fun s s' qbS xsS ⟨hf, hbmS, hb1S, hexS⟩ hxl hax hbmS' hf' hfr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hxl hax hbmS' hf' hfr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      obtain rfl := (arrOk_unique (by rw [hxl, hp.2.2.2.1]) hax hp.2.2.2.2.2.2.2.1).symm
      rw [hp.2.2.2.2.1] at hf' hbm'
      have huLH : Function.update env iOut (qBuildEqConstBE qb xs val).2 rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut (qBuildEqConstBE qb xs val).2, hOut, hBM, hf', hbm',
        qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S), hs0b, hfp, hb2,
        by rw [huLH]; exact qGateInv_trans hgi (qBuildEqConstBE_gateInv _ _ _),
        hPost s s' env hfr hb1S hexS⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_mulConst {lib : List MiniInstr}
    {qbCopyOff qbAddOff qbMulCOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxLen : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {xsE nE cE : MiniExpr 56} {xs : List ℕ} {c : ℕ}
    (hMulC : MiniMutSubSpec (qbMulConstBECode qbCopyOff qbAddOff) lib qbMulCOff
      cfg dataBits witBits builderMutOf (QBMulConstBEPre cfg) (QBMulConstBEPost cfg)
      (fun a => qbMulConstMem (a.getD 4 0)) (fun a => qbMulConstTime (a.getD 4 0)))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, nE, cE] ≤ 48)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, nE, cE] ≤ 24)
    (hMax : s0.mem.length + Δ + maxLen * maxLen * 3200 + maxLen * 900 + 380 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 7 * xs.length * xs.length ≤ maxGates ∧
      qb.nextWire + 7 * xs.length * xs.length < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      xsE.safe cfg witBits mem env ∧ nE.safe cfg witBits mem env ∧
      cE.safe cfg witBits mem env ∧
      nE.eval cfg witBits mem env = xs.length ∧ cE.eval cfg witBits mem env = c ∧
      xs.length ≤ maxLen ∧ c < 2 ^ cfg.W ∧
      ArrOk cfg mem (xsE.eval cfg witBits mem env) xs ∧
      gatesPtr + 3 * maxGates ≤ xsE.eval cfg witBits mem env)
    (hPost : ∀ s s' env outPtr,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ outPtr →
      ArrOk cfg s'.mem outPtr (qBuildMulConstBE qb xs c).2 →
      E2 s'.mem (Function.update env iOut outPtr)) :
    MiniStateOk lib (qbCallB qbMulCOff iOut [xsE, nE, cE]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxLen * maxLen * 3200 + maxLen * 900 + 365) (qBuildMulConstBE qb xs c).1 E2)
      (maxLen * maxLen * 1750 + maxLen * 3800 + 2180) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callMulConst hMulC hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG) (xsE := xsE) (nE := nE) (cE := cE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxLen := maxLen)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxLen * maxLen * 3200 + maxLen * 900 + 365) (qBuildMulConstBE qb xs c).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      exact ⟨qb, xs, hf, hp.1, hp.2.1, hp.2.2.1,
        by rw [hp.2.2.2.1]; exact hp.2.2.2.2.2.1, by rw [hp.2.2.2.2.1]; exact hp.2.2.2.2.2.2.1,
        hp.2.2.2.1.symm, hp.2.2.2.2.2.2.2.1,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by have := hp.2.2.2.2.2.2.2.2; omega),
        hbmS, by rw [hp.2.2.2.1]; exact hBd.1, by rw [hp.2.2.2.1]; exact hBd.2, hBM, by omega⟩)
    (fun s s' outPtr qbS xsS ⟨hf, hbmS, hb1S, hexS⟩ hxl hax hbmS' hf' hfr hsle harr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hxl hax hbmS' hf' hfr harr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      obtain rfl := (arrOk_unique (by rw [hxl, hp.2.2.2.1]) hax hp.2.2.2.2.2.2.2.1).symm
      rw [hp.2.2.2.2.1] at hbm' harr
      have hgOut : gatesPtr + 3 * maxGates ≤ outPtr := le_trans hbmS.2.2.2.2.1 hsle
      have huLH : Function.update env iOut outPtr rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut outPtr, hOut, hBM, hf', hbm',
        qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S), hs0b, hfp, hb2,
        by rw [huLH]; exact qGateInv_trans hgi (qBuildMulConstBE_gateInv _ _ _),
        hPost s s' env outPtr hfr hb1S hexS hgOut harr⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_addConst {lib : List MiniInstr}
    {qbConstOff qbAddOff qbAddCOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxLen : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {xsE nE cE : MiniExpr 56} {xs : List ℕ} {c : ℕ}
    (hAddC : MiniMutSubSpec (qbAddConstBECode qbConstOff qbAddOff) lib qbAddCOff
      cfg dataBits witBits builderMutOf (QBAddConstBEPre cfg) (QBAddConstBEPost cfg)
      (fun a => qbAddConstMem (a.getD 4 0)) (fun a => qbAddConstTime (a.getD 4 0)))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, nE, cE] ≤ 48)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, nE, cE] ≤ 24)
    (hMax : s0.mem.length + Δ + maxLen * 3200 + 870 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 7 * xs.length ≤ maxGates ∧ qb.nextWire + 7 * xs.length < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      xsE.safe cfg witBits mem env ∧ nE.safe cfg witBits mem env ∧
      cE.safe cfg witBits mem env ∧
      nE.eval cfg witBits mem env = xs.length ∧ cE.eval cfg witBits mem env = c ∧
      xs.length ≤ maxLen ∧ c < 2 ^ cfg.W ∧
      ArrOk cfg mem (xsE.eval cfg witBits mem env) xs ∧
      gatesPtr + 3 * maxGates ≤ xsE.eval cfg witBits mem env)
    (hPost : ∀ s s' env outPtr,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ outPtr →
      ArrOk cfg s'.mem outPtr (qBuildAddConstBE qb xs c).2 →
      E2 s'.mem (Function.update env iOut outPtr)) :
    MiniStateOk lib (qbCallB qbAddCOff iOut [xsE, nE, cE]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxLen * 3200 + 860) (qBuildAddConstBE qb xs c).1 E2) (maxLen * 1750 + 2030) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callAddConst hAddC hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG) (xsE := xsE) (nE := nE) (cE := cE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxLen := maxLen)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxLen * 3200 + 860) (qBuildAddConstBE qb xs c).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      exact ⟨qb, xs, hf, hp.1, hp.2.1, hp.2.2.1,
        by rw [hp.2.2.2.1]; exact hp.2.2.2.2.2.1, by rw [hp.2.2.2.2.1]; exact hp.2.2.2.2.2.2.1,
        hp.2.2.2.1.symm, hp.2.2.2.2.2.2.2.1,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by have := hp.2.2.2.2.2.2.2.2; omega),
        hbmS, by rw [hp.2.2.2.1]; exact hBd.1, by rw [hp.2.2.2.1]; exact hBd.2, hBM, by omega⟩)
    (fun s s' outPtr qbS xsS ⟨hf, hbmS, hb1S, hexS⟩ hxl hax hbmS' hf' hfr hsle harr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hxl hax hbmS' hf' hfr harr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      obtain rfl := (arrOk_unique (by rw [hxl, hp.2.2.2.1]) hax hp.2.2.2.2.2.2.2.1).symm
      rw [hp.2.2.2.2.1] at hbm' harr
      have hgOut : gatesPtr + 3 * maxGates ≤ outPtr := le_trans hbmS.2.2.2.2.1 hsle
      have huLH : Function.update env iOut outPtr rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut outPtr, hOut, hBM, hf', hbm',
        qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S), hs0b, hfp, hb2,
        by rw [huLH]; exact qGateInv_trans hgi (qBuildAddConstBE_gateInv _ _ _),
        hPost s s' env outPtr hfr hb1S hexS hgOut harr⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_addVecCIn {lib : List MiniInstr} {qbGateOff qbAddOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxLen : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {xsE ysE nE cInE : MiniExpr 56} {xs ys : List ℕ} {cIn : ℕ}
    (hAdd : MiniMutSubSpec (qbAddVecCInBECode qbGateOff) lib qbAddOff cfg dataBits witBits
      builderMutOf (QBAddVecCInPre cfg) (QBAddVecCInPost cfg)
      (fun a => qbAddVecMem (a.getD 5 0)) (fun a => qbAddVecTime (a.getD 5 0)))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, ysE, nE, cInE] ≤ 56)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG, xsE, ysE, nE, cInE] ≤ 28)
    (hMax : s0.mem.length + Δ + maxLen * 3050 + 400 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 7 * xs.length ≤ maxGates ∧ qb.nextWire + 7 * xs.length < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      xsE.safe cfg witBits mem env ∧ ysE.safe cfg witBits mem env ∧
      nE.safe cfg witBits mem env ∧ cInE.safe cfg witBits mem env ∧
      nE.eval cfg witBits mem env = xs.length ∧ xs.length = ys.length ∧
      cInE.eval cfg witBits mem env = cIn ∧ xs.length ≤ maxLen ∧ cIn < 2 ^ cfg.W ∧
      ArrOk cfg mem (xsE.eval cfg witBits mem env) xs ∧
      ArrOk cfg mem (ysE.eval cfg witBits mem env) ys ∧
      gatesPtr + 3 * maxGates ≤ xsE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ ysE.eval cfg witBits mem env)
    (hPost : ∀ s s' env outPtr,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ outPtr →
      ArrOk cfg s'.mem outPtr (qAddVecCInBE qb xs ys cIn).2 →
      E2 s'.mem (Function.update env iOut outPtr)) :
    MiniStateOk lib (qbCallB qbAddOff iOut [xsE, ysE, nE, cInE]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxLen * 3050 + 390) (qAddVecCInBE qb xs ys cIn).1 E2)
      (maxLen * 1650 + 1780) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callAddVecCIn hAdd hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG)
    (xsE := xsE) (ysE := ysE) (nE := nE) (cInE := cInE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxLen := maxLen)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxLen * 3050 + 390) (qAddVecCInBE qb xs ys cIn).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      exact ⟨qb, xs, ys, hf, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
        by rw [hp.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.1,
        by rw [hp.2.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.1.symm, by rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1],
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj
          (by have := hp.2.2.2.2.2.2.2.2.2.2.2.1; omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj
          (by have := hp.2.2.2.2.2.2.2.2.2.2.2.2; omega),
        hbmS, by rw [hp.2.2.2.2.1]; exact hBd.1, by rw [hp.2.2.2.2.1]; exact hBd.2, hBM,
        by omega⟩)
    (fun s s' outPtr qbS xsS ysS ⟨hf, hbmS, hb1S, hexS⟩ hxl hyl hax hay hbmS' hf' hfr hsle
        harr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hxl hyl hax hay hbmS' hf' hfr harr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      obtain rfl := (arrOk_unique (by rw [hxl, hp.2.2.2.2.1]) hax hp.2.2.2.2.2.2.2.2.2.1).symm
      obtain rfl := (arrOk_unique (by rw [hyl, hp.2.2.2.2.1, hp.2.2.2.2.2.1]) hay
        hp.2.2.2.2.2.2.2.2.2.2.1).symm
      rw [hp.2.2.2.2.2.2.1] at hbm' harr
      have hgOut : gatesPtr + 3 * maxGates ≤ outPtr := le_trans hbmS.2.2.2.2.1 hsle
      have huLH : Function.update env iOut outPtr rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut outPtr, hOut, hBM, hf', hbm',
        qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S), hs0b, hfp, hb2,
        by rw [huLH]; exact qGateInv_trans hgi (qAddVecCInBE_gateInv _ _ _ _),
        hPost s s' env outPtr hfr hb1S hexS hgOut harr⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_maskFold {lib : List MiniInstr}
    {qbConstOff qbGateOff qbLtOff qbMaskOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxBw maxK : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {vecE bwE wsE kE : MiniExpr 56} {vecW ws : List ℕ}
    (hMask : MiniMutSubSpec (qbMaskFoldCode qbConstOff qbGateOff qbLtOff) lib qbMaskOff
      cfg dataBits witBits builderMutOf (QBMaskFoldPre cfg) (QBMaskFoldPost cfg)
      (fun a => qbMaskFoldMem (a.getD 4 0) (a.getD 6 0))
      (fun a => qbMaskFoldTime (a.getD 4 0) (a.getD 6 0)))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG, vecE, bwE, wsE, kE] ≤ 56)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG, vecE, bwE, wsE, kE] ≤ 28)
    (hMax : s0.mem.length + Δ + maxK * maxBw * 2700 + maxK * 2400 + 1000 ≤ cfg.maxMem)
    (hBd : qb.gates.length + ws.length * (6 * vecW.length + 4) ≤ maxGates ∧
      qb.nextWire + ws.length * (6 * vecW.length + 4) < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      vecE.safe cfg witBits mem env ∧ bwE.safe cfg witBits mem env ∧
      wsE.safe cfg witBits mem env ∧ kE.safe cfg witBits mem env ∧
      bwE.eval cfg witBits mem env = vecW.length ∧ kE.eval cfg witBits mem env = ws.length ∧
      vecW.length ≤ maxBw ∧ ws.length ≤ maxK ∧
      ArrOk cfg mem (vecE.eval cfg witBits mem env) vecW ∧
      ArrOk cfg mem (wsE.eval cfg witBits mem env) ws ∧
      gatesPtr + 3 * maxGates ≤ vecE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ wsE.eval cfg witBits mem env)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      E2 s'.mem (Function.update env iOut
        ((List.range ws.length).foldl (qMaskFoldStep vecW ws) (qb, 1)).2)) :
    MiniStateOk lib (qbCallB qbMaskOff iOut [vecE, bwE, wsE, kE]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxK * maxBw * 2700 + maxK * 2400 + 990)
        ((List.range ws.length).foldl (qMaskFoldStep vecW ws) (qb, 1)).1 E2)
      (maxK * maxBw * 1460 + maxK * 2650 + maxBw * 1460 + 2790) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callMaskFold hMask hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG)
    (vecE := vecE) (bwE := bwE) (wsE := wsE) (kE := kE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxBw := maxBw) (maxK := maxK)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxK * maxBw * 2700 + maxK * 2400 + 990)
      ((List.range ws.length).foldl (qMaskFoldStep vecW ws) (qb, 1)).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      exact ⟨qb, vecW, ws, hf, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
        by rw [hp.2.2.2.2.1]; exact hp.2.2.2.2.2.2.1,
        by rw [hp.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.1.symm, hp.2.2.2.2.2.1.symm,
        hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj
          (by have := hp.2.2.2.2.2.2.2.2.2.2.1; omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj
          (by have := hp.2.2.2.2.2.2.2.2.2.2.2; omega),
        hbmS, by rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1]; exact hBd.1,
        by rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1]; exact hBd.2, hBM, by omega⟩)
    (fun s s' qbS vS wsS ⟨hf, hbmS, hb1S, hexS⟩ hvl hwl hav haw hbmS' hf' hfr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hvl hwl hav haw hbmS' hf' hfr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      obtain rfl := (arrOk_unique (by rw [hvl, hp.2.2.2.2.1]) hav hp.2.2.2.2.2.2.2.2.1).symm
      obtain rfl := (arrOk_unique (by rw [hwl, hp.2.2.2.2.2.1]) haw hp.2.2.2.2.2.2.2.2.2.1).symm
      rw [hp.2.2.2.2.2.1] at hf' hbm'
      have huLH : Function.update env iOut ((List.range ws.length).foldl
          (qMaskFoldStep vecW ws) (qb, 1)).2 rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut ((List.range ws.length).foldl
          (qMaskFoldStep vecW ws) (qb, 1)).2,
        hOut, hBM, hf', hbm', qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S),
        hs0b, hfp, hb2, by rw [huLH]; exact qGateInv_trans hgi (qMaskFold_gateInv _ _ _ _ _),
        hPost s s' env hfr hb1S hexS⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_selectArr {lib : List MiniInstr}
    {_qbConstOff qbGateOff qbFoldOff _qbEqOff qbEqCOff qbSelOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {Δ maxIdxLen maxArrLen : ℕ} {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {idxE idxLenE arrE arrLenE : MiniExpr 56} {idxBits arr : List ℕ}
    (hSel : MiniMutSubSpec (qbSelectArrCode qbGateOff qbFoldOff qbEqCOff) lib qbSelOff
      cfg dataBits witBits builderMutOf (QBSelectArrPre cfg) (QBSelectArrPost cfg)
      (fun a => qbSelectMem (a.getD 4 0) (a.getD 6 0))
      (fun a => qbSelectTime (a.getD 4 0) (a.getD 6 0)))
    (hAM : argsMemCost
      [.var rBPtr, .var rGPtr, .var rMaxG, idxE, idxLenE, arrE, arrLenE] ≤ 56)
    (hAT : argsTimeCost
      [.var rBPtr, .var rGPtr, .var rMaxG, idxE, idxLenE, arrE, arrLenE] ≤ 28)
    (hMax : s0.mem.length + Δ + maxArrLen * maxIdxLen * 1200 + maxArrLen * 2200 + 700 ≤
      cfg.maxMem)
    (hBd : qb.gates.length + arr.length * (2 * idxBits.length + 2) ≤ maxGates ∧
      qb.nextWire + arr.length * (2 * idxBits.length + 2) < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      idxE.safe cfg witBits mem env ∧ idxLenE.safe cfg witBits mem env ∧
      arrE.safe cfg witBits mem env ∧ arrLenE.safe cfg witBits mem env ∧
      idxLenE.eval cfg witBits mem env = idxBits.length ∧
      arrLenE.eval cfg witBits mem env = arr.length ∧
      idxBits.length ≤ maxIdxLen ∧ arr.length ≤ maxArrLen ∧
      ArrOk cfg mem (idxE.eval cfg witBits mem env) idxBits ∧
      ArrOk cfg mem (arrE.eval cfg witBits mem env) arr ∧
      gatesPtr + 3 * maxGates ≤ idxE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ arrE.eval cfg witBits mem env)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      E2 s'.mem (Function.update env iOut (qBuildSelectFromArray qb idxBits arr).2)) :
    MiniStateOk lib (qbCallB qbSelOff iOut [idxE, idxLenE, arrE, arrLenE]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxArrLen * maxIdxLen * 1200 + maxArrLen * 2200 + 690)
        (qBuildSelectFromArray qb idxBits arr).1 E2)
      (maxArrLen * maxIdxLen * 700 + maxArrLen * 1730 + maxIdxLen * 700 + 1985) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callSelectArr hSel hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG)
    (idxE := idxE) (idxLenE := idxLenE) (arrE := arrE) (arrLenE := arrLenE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxIdxLen := maxIdxLen) (maxArrLen := maxArrLen)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxArrLen * maxIdxLen * 1200 + maxArrLen * 2200 + 690)
      (qBuildSelectFromArray qb idxBits arr).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      exact ⟨qb, idxBits, arr, hf, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
        by rw [hp.2.2.2.2.1]; exact hp.2.2.2.2.2.2.1,
        by rw [hp.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.1.symm, hp.2.2.2.2.2.1.symm,
        hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj
          (by have := hp.2.2.2.2.2.2.2.2.2.2.1; omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj
          (by have := hp.2.2.2.2.2.2.2.2.2.2.2; omega),
        hbmS, by rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1]; exact hBd.1,
        by rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1]; exact hBd.2, hBM, by omega⟩)
    (fun s s' qbS iS aS ⟨hf, hbmS, hb1S, hexS⟩ hil hal hai haa hbmS' hf' hfr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hil hal hai haa hbmS' hf' hfr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      obtain rfl := (arrOk_unique (by rw [hil, hp.2.2.2.2.1]) hai hp.2.2.2.2.2.2.2.2.1).symm
      obtain rfl := (arrOk_unique (by rw [hal, hp.2.2.2.2.2.1]) haa hp.2.2.2.2.2.2.2.2.2.1).symm
      have huLH : Function.update env iOut (qBuildSelectFromArray qb idxBits arr).2 rLHalf =
          env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut (qBuildSelectFromArray qb idxBits arr).2,
        hOut, hBM, hf', hbm', qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S),
        hs0b, hfp, hb2, by rw [huLH]; exact qGateInv_trans hgi (qBuildSelectFromArray_gateInv _ _
          _),
        hPost s s' env hfr hb1S hexS⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

attribute [local irreducible] qTapeSymCore in
theorem qbStep_tapeSym {lib : List MiniInstr}
    {qbGateOff qbEqConstOff qbLtOff qbEqVecOff qbSubOff qbAddVecOff qbSelOff qbTapeOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxBw maxK : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {posE maxE oneE hdrE bwE tapeE kE useHdrE : MiniExpr 56}
    {posW maxW oneW hdrW tapeSlice : List ℕ} {useHdr : ℕ}
    (hTS : MiniMutSubSpec (qbTapeSymCode qbGateOff qbEqConstOff qbLtOff qbEqVecOff qbSubOff
        qbAddVecOff qbSelOff) lib qbTapeOff cfg dataBits witBits builderMutOf
      (QBTapeSymPre cfg) (QBTapeSymPost cfg)
      (fun a => qbTapeSymMem (a.getD 7 0) (a.getD 9 0))
      (fun a => qbTapeSymTime (a.getD 7 0) (a.getD 9 0)))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG,
      posE, maxE, oneE, hdrE, bwE, tapeE, kE, useHdrE] ≤ 88)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG,
      posE, maxE, oneE, hdrE, bwE, tapeE, kE, useHdrE] ≤ 44)
    (hMax : s0.mem.length + Δ + maxK * maxBw * 1200 + maxK * 2200 + maxBw * 11500 + 8300 ≤
      cfg.maxMem)
    (hBd : qb.gates.length + 25 * posW.length + tapeSlice.length * (2 * posW.length + 2) + 9 ≤
        maxGates ∧
      qb.nextWire + 25 * posW.length + tapeSlice.length * (2 * posW.length + 2) + 9 < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      posE.safe cfg witBits mem env ∧ maxE.safe cfg witBits mem env ∧
      oneE.safe cfg witBits mem env ∧ hdrE.safe cfg witBits mem env ∧
      bwE.safe cfg witBits mem env ∧ tapeE.safe cfg witBits mem env ∧
      kE.safe cfg witBits mem env ∧ useHdrE.safe cfg witBits mem env ∧
      bwE.eval cfg witBits mem env = posW.length ∧ maxW.length = posW.length ∧
      oneW.length = posW.length ∧ hdrW.length = posW.length ∧
      kE.eval cfg witBits mem env = tapeSlice.length ∧
      useHdrE.eval cfg witBits mem env = useHdr ∧
      posW.length ≤ maxBw ∧ tapeSlice.length ≤ maxK ∧ useHdr < 2 ^ cfg.W ∧
      ArrOk cfg mem (posE.eval cfg witBits mem env) posW ∧
      ArrOk cfg mem (maxE.eval cfg witBits mem env) maxW ∧
      ArrOk cfg mem (oneE.eval cfg witBits mem env) oneW ∧
      ArrOk cfg mem (hdrE.eval cfg witBits mem env) hdrW ∧
      ArrOk cfg mem (tapeE.eval cfg witBits mem env) tapeSlice ∧
      gatesPtr + 3 * maxGates ≤ posE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ maxE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ oneE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ hdrE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ tapeE.eval cfg witBits mem env)
    (hPost : ∀ s s' env pairPtr,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ pairPtr →
      let r := qTapeSymCore qb posW maxW oneW hdrW tapeSlice (useHdr ≠ 0)
      ArrOk cfg s'.mem pairPtr [r.2.1, r.2.2] →
      E2 s'.mem (Function.update env iOut pairPtr)) :
    MiniStateOk lib
      (qbCallB qbTapeOff iOut [posE, maxE, oneE, hdrE, bwE, tapeE, kE, useHdrE])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxK * maxBw * 1200 + maxK * 2200 + maxBw * 11500 + 8290)
        (qTapeSymCore qb posW maxW oneW hdrW tapeSlice (useHdr ≠ 0)).1 E2)
      (maxK * maxBw * 700 + maxK * 1730 + maxBw * 7050 + 11850) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callTapeSym hTS hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG)
    (posE := posE) (maxE := maxE) (oneE := oneE) (hdrE := hdrE) (bwE := bwE)
    (tapeE := tapeE) (kE := kE) (useHdrE := useHdrE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxBw := maxBw) (maxK := maxK)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxK * maxBw * 1200 + maxK * 2200 + maxBw * 11500 + 8290)
      (qTapeSymCore qb posW maxW oneW hdrW tapeSlice (useHdr ≠ 0)).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      rcases hp with ⟨s1, s2, s3, s4, s5, s6, s7, s8, eb, emx, eon, ehd, ek, euh, lB, lK, uW,
        ap, amx, aon, ahd, atp, gp, gmx, gon, ghd, gtp⟩
      exact ⟨qb, posW, maxW, oneW, hdrW, tapeSlice, hf, s1, s2, s3, s4, s5, s6, s7, s8,
        by rw [eb]; exact lB, by rw [ek]; exact lK, by rw [euh]; exact uW,
        eb.symm, by rw [eb]; exact emx, by rw [eb]; exact eon, by rw [eb]; exact ehd, ek.symm,
        ap, amx, aon, ahd, atp,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        hbmS, by rw [eb, ek]; exact hBd.1, by rw [eb, ek]; exact hBd.2, hBM,
        by linarith only [hmS, hMax]⟩)
    (fun s s' pairPtr qbS pS mxS oS hdS tS ⟨hf, hbmS, hb1S, hexS⟩ hpl hmxl hol hhl htl
        hap hamx hao hah hat hbmS' hf' hfr hsle harr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hpl hmxl hol hhl htl hap hamx hao hah hat
      simp only [miniFrameOk_readEnv_eq hf.1] at hbmS' hf' hfr harr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      rcases hp with ⟨_, _, _, _, _, _, _, _, eb, emx, eon, ehd, ek, euh, _, _, _,
        ap, amx, aon, ahd, atp, _⟩
      obtain rfl := (arrOk_unique (by rw [hpl, eb]) hap ap).symm
      obtain rfl := (arrOk_unique (by rw [hmxl, eb, emx]) hamx amx).symm
      obtain rfl := (arrOk_unique (by rw [hol, eb, eon]) hao aon).symm
      obtain rfl := (arrOk_unique (by rw [hhl, eb, ehd]) hah ahd).symm
      obtain rfl := (arrOk_unique (by rw [htl, ek]) hat atp).symm
      rw [euh] at hbm' harr
      have hgOut : gatesPtr + 3 * maxGates ≤ pairPtr := le_trans hbmS.2.2.2.2.1 hsle
      have huLH : Function.update env iOut pairPtr rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut pairPtr, hOut, hBM, hf', hbm',
        qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S), hs0b, hfp, hb2,
        by rw [huLH]; exact qGateInv_trans hgi (qTapeSymCore_gateInv _ _ _ _ _ _ _),
        hPost s s' env pairPtr hfr hb1S hexS hgOut harr⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_entFold {lib : List MiniInstr}
    {qbConstOff qbGateOff qbFoldOff qbEqOff qbEqCOff qbAddOff qbAddCOff qbSelOff qbEntOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {Δ maxBw maxK maxM : ℕ} {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {entOffE bwE jobE kE mE : MiniExpr 56} {entOff jobSlice : List ℕ} {m : ℕ}
    (hEnt : MiniMutSubSpec (qbEntFoldCode qbAddCOff qbSelOff) lib qbEntOff
      cfg dataBits witBits builderMutOf (QBEntFoldPre cfg) (QBEntFoldPost cfg)
      (fun a => qbEntFoldMem (a.getD 4 0) (a.getD 6 0) (a.getD 7 0))
      (fun a => qbEntFoldTime (a.getD 4 0) (a.getD 6 0) (a.getD 7 0)))
    (hAM : argsMemCost
      [.var rBPtr, .var rGPtr, .var rMaxG, entOffE, bwE, jobE, kE, mE] ≤ 64)
    (hAT : argsTimeCost
      [.var rBPtr, .var rGPtr, .var rMaxG, entOffE, bwE, jobE, kE, mE] ≤ 32)
    (hMax : s0.mem.length + Δ + maxM * maxK * maxBw * 1200 + maxM * maxK * 2200 +
      maxM * maxBw * 3200 + maxM * 1700 + 420 ≤ cfg.maxMem)
    (hBd : qb.gates.length + m * (7 * entOff.length + jobSlice.length * (2 * entOff.length + 2)) ≤
        maxGates ∧
      qb.nextWire + m * (7 * entOff.length + jobSlice.length * (2 * entOff.length + 2)) <
        2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      entOffE.safe cfg witBits mem env ∧ bwE.safe cfg witBits mem env ∧
      jobE.safe cfg witBits mem env ∧ kE.safe cfg witBits mem env ∧
      mE.safe cfg witBits mem env ∧
      bwE.eval cfg witBits mem env = entOff.length ∧
      kE.eval cfg witBits mem env = jobSlice.length ∧
      mE.eval cfg witBits mem env = m ∧
      entOff.length ≤ maxBw ∧ jobSlice.length ≤ maxK ∧ m ≤ maxM ∧ m < 2 ^ cfg.W ∧
      ArrOk cfg mem (entOffE.eval cfg witBits mem env) entOff ∧
      ArrOk cfg mem (jobE.eval cfg witBits mem env) jobSlice ∧
      gatesPtr + 3 * maxGates ≤ entOffE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ jobE.eval cfg witBits mem env)
    (hPost : ∀ s s' env outPtr,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ outPtr →
      ArrOk cfg s'.mem outPtr ((List.range m).foldl (qEntStep entOff jobSlice) (qb, [])).2 →
      E2 s'.mem (Function.update env iOut outPtr)) :
    MiniStateOk lib (qbCallB qbEntOff iOut [entOffE, bwE, jobE, kE, mE]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxM * maxK * maxBw * 1200 + maxM * maxK * 2200 +
          maxM * maxBw * 3200 + maxM * 1700 + 410)
        ((List.range m).foldl (qEntStep entOff jobSlice) (qb, [])).1 E2)
      (maxM * maxK * maxBw * 700 + maxM * maxK * 1730 + maxM * maxBw * 2450 +
        maxM * 4060 + maxK * maxBw * 700 + maxK * 1730 + maxBw * 2450 + 4200) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callEntFold (_qbConstBEOff := qbConstOff) (_qbGateOff := qbGateOff)
    (_qbFoldOff := qbFoldOff) (_qbEqVecOff := qbEqOff) (_qbEqConstBEOff := qbEqCOff)
    (_qbAddVecOff := qbAddOff) hEnt hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG)
    (entOffE := entOffE) (bwE := bwE) (jobE := jobE) (kE := kE) (mE := mE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxBw := maxBw) (maxK := maxK) (maxM := maxM)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxM * maxK * maxBw * 1200 + maxM * maxK * 2200 +
        maxM * maxBw * 3200 + maxM * 1700 + 410)
      ((List.range m).foldl (qEntStep entOff jobSlice) (qb, [])).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      rcases hp with ⟨s1, s2, s3, s4, s5, eb, ek, em, lb, lk, lm, mw, ae, aj, ge, gj⟩
      exact ⟨qb, entOff, jobSlice, hf, s1, s2, s3, s4, s5,
        by rw [eb]; exact lb, by rw [ek]; exact lk, by rw [em]; exact lm,
        by rw [em]; exact mw, eb.symm, ek.symm, ae, aj,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        hbmS, by rw [eb, ek, em]; exact hBd.1, by rw [eb, ek, em]; exact hBd.2, hBM, by omega⟩)
    (fun s s' outPtr qbS eS jS ⟨hf, hbmS, hb1S, hexS⟩ hel hjl hae haj hbmS' hf' hfr hsle
        harr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hel hjl hae haj hbmS' hf' hfr harr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      rcases hp with ⟨_, _, _, _, _, eb, ek, em, _, _, _, _, ae, aj, _⟩
      obtain rfl := (arrOk_unique (by rw [hel, eb]) hae ae).symm
      obtain rfl := (arrOk_unique (by rw [hjl, ek]) haj aj).symm
      rw [em] at hbm' harr
      have hgOut : gatesPtr + 3 * maxGates ≤ outPtr := le_trans hbmS.2.2.2.2.1 hsle
      have huLH : Function.update env iOut outPtr rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut outPtr, hOut, hBM, hf', hbm',
        qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S), hs0b, hfp, hb2,
        by rw [huLH]; exact qGateInv_trans hgi (qEntFold_gateInv _ _ _ _),
        hPost s s' env outPtr hfr hb1S hexS hgOut harr⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_stepHead {lib : List MiniInstr}
    {qbGateOff qbLtOff qbSubOff qbAddOff qbEqOff qbStepOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxBw : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {posE maxE nextE m0E m1E bwE zeroE oneE : MiniExpr 56}
    {posW maxW nextW zeroW oneW : List ℕ} {m0w m1w : ℕ}
    (hSH : MiniMutSubSpec (qbStepHeadCode qbGateOff qbLtOff qbSubOff qbAddOff qbEqOff)
      lib qbStepOff cfg dataBits witBits builderMutOf (QBStepHeadPre cfg) (QBStepHeadPost cfg)
      (fun a => qbStepHeadMem (a.getD 8 0)) (fun a => qbStepHeadTime (a.getD 8 0)))
    (hAM : argsMemCost [.var rBPtr, .var rGPtr, .var rMaxG,
      posE, maxE, nextE, m0E, m1E, bwE, zeroE, oneE] ≤ 88)
    (hAT : argsTimeCost [.var rBPtr, .var rGPtr, .var rMaxG,
      posE, maxE, nextE, m0E, m1E, bwE, zeroE, oneE] ≤ 44)
    (hMax : s0.mem.length + Δ + maxBw * 15000 + 10010 ≤ cfg.maxMem)
    (hBd : qb.gates.length + 33 * posW.length + 14 ≤ maxGates ∧
      qb.nextWire + 33 * posW.length + 14 < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      posE.safe cfg witBits mem env ∧ maxE.safe cfg witBits mem env ∧
      nextE.safe cfg witBits mem env ∧ m0E.safe cfg witBits mem env ∧
      m1E.safe cfg witBits mem env ∧ bwE.safe cfg witBits mem env ∧
      zeroE.safe cfg witBits mem env ∧ oneE.safe cfg witBits mem env ∧
      bwE.eval cfg witBits mem env = posW.length ∧ maxW.length = posW.length ∧
      nextW.length = posW.length ∧ zeroW.length = posW.length ∧ oneW.length = posW.length ∧
      m0E.eval cfg witBits mem env = m0w ∧ m1E.eval cfg witBits mem env = m1w ∧
      posW.length ≤ maxBw ∧ m0w < 2 ^ cfg.W ∧ m1w < 2 ^ cfg.W ∧
      ArrOk cfg mem (posE.eval cfg witBits mem env) posW ∧
      ArrOk cfg mem (maxE.eval cfg witBits mem env) maxW ∧
      ArrOk cfg mem (nextE.eval cfg witBits mem env) nextW ∧
      ArrOk cfg mem (zeroE.eval cfg witBits mem env) zeroW ∧
      ArrOk cfg mem (oneE.eval cfg witBits mem env) oneW ∧
      gatesPtr + 3 * maxGates ≤ posE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ maxE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ nextE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ zeroE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ oneE.eval cfg witBits mem env)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      E2 s'.mem (Function.update env iOut (qStepHeadCore qb posW maxW nextW zeroW oneW m0w
        m1w).2)) :
    MiniStateOk lib
      (qbCallB qbStepOff iOut [posE, maxE, nextE, m0E, m1E, bwE, zeroE, oneE])
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxBw * 15000 + 10000)
        (qStepHeadCore qb posW maxW nextW zeroW oneW m0w m1w).1 E2)
      (maxBw * 8250 + 12925) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callStepHead hSH hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG)
    (posE := posE) (maxE := maxE) (nextE := nextE) (m0E := m0E) (m1E := m1E)
    (bwE := bwE) (zeroE := zeroE) (oneE := oneE)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxBw := maxBw)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxBw * 15000 + 10000) (qStepHeadCore qb posW maxW nextW zeroW oneW m0w m1w).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      rcases hp with ⟨s1, s2, s3, s4, s5, s6, s7, s8, eb, emx, enx, ez, eo, em0, em1,
        lb, w0, w1, ap, amx, anx, az, ao, gp, gmx, gnx, gz, go⟩
      exact ⟨qb, posW, maxW, nextW, zeroW, oneW, hf, s1, s2, s3, s4, s5, s6, s7, s8,
        by rw [eb]; exact lb, by rw [em0]; exact w0, by rw [em1]; exact w1,
        eb.symm, by rw [eb]; exact emx, by rw [eb]; exact enx, by rw [eb]; exact ez,
        by rw [eb]; exact eo, ap, amx, anx, az, ao,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        hbmS, by rw [eb]; exact hBd.1, by rw [eb]; exact hBd.2, hBM, by omega⟩)
    (fun s s' qbS pS mxS nS zS oS ⟨hf, hbmS, hb1S, hexS⟩ hpl hmxl hnl hzl hol
        hap hamx han haz hao hbmS' hf' hfr hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hpl hmxl hnl hzl hol hap hamx han haz hao
      simp only [miniFrameOk_readEnv_eq hf.1] at hbmS' hf' hfr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      rcases hp with ⟨_, _, _, _, _, _, _, _, eb, emx, enx, ez, eo, em0, em1,
        _, _, _, ap, amx, anx, az, ao, _⟩
      obtain rfl := (arrOk_unique (by rw [hpl, eb]) hap ap).symm
      obtain rfl := (arrOk_unique (by rw [hmxl, eb, emx]) hamx amx).symm
      obtain rfl := (arrOk_unique (by rw [hnl, eb, enx]) han anx).symm
      obtain rfl := (arrOk_unique (by rw [hzl, eb, ez]) haz az).symm
      obtain rfl := (arrOk_unique (by rw [hol, eb, eo]) hao ao).symm
      rw [em0, em1] at hf' hbm'
      have huLH : Function.update env iOut
          (qStepHeadCore qb posW maxW nextW zeroW oneW m0w m1w).2 rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut
          (qStepHeadCore qb posW maxW nextW zeroW oneW m0w m1w).2,
        hOut, hBM, hf', hbm', qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S),
        hs0b, hfp, hb2, by rw [huLH]; exact qGateInv_trans hgi (qStepHeadCore_gateInv _ _ _ _ _ _ _
          _),
        hPost s s' env hfr hb1S hexS⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_wtFold {lib : List MiniInstr}
    {qbConstOff qbGateOff qbEqOff qbEqCOff qbMuxOff qbWtOff : ℕ}
    {cfg : MiniCfg} {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ maxBw maxKP1 : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hi : 24 ≤ iOut.1)
    {uKHE bwE uWtE vWtE ww0E ww1E kP1E : MiniExpr 56}
    {uKH uWt vWt : List ℕ} {ww0 ww1 kP1 : ℕ}
    (hWt : MiniMutSubSpec (qbWtFoldCode qbEqCOff qbMuxOff qbGateOff) lib qbWtOff
      cfg dataBits witBits builderMutOf (QBWtFoldPre cfg) (QBWtFoldPost cfg)
      (fun a => qbWtFoldMem (a.getD 4 0) (a.getD 9 0))
      (fun a => qbWtFoldTime (a.getD 4 0) (a.getD 9 0)))
    (hAM : argsMemCost
      [.var rBPtr, .var rGPtr, .var rMaxG, uKHE, bwE, uWtE, vWtE, ww0E, ww1E, kP1E] ≤ 80)
    (hAT : argsTimeCost
      [.var rBPtr, .var rGPtr, .var rMaxG, uKHE, bwE, uWtE, vWtE, ww0E, ww1E, kP1E] ≤ 40)
    (hMax : s0.mem.length + Δ + maxKP1 * maxBw * 1200 + maxKP1 * 7300 + 570 ≤ cfg.maxMem)
    (hBd : qb.gates.length + kP1 * (2 * uKH.length + 12) ≤ maxGates ∧
      qb.nextWire + kP1 * (2 * uKH.length + 12) < 2 ^ cfg.W)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → E1 mem env →
      uKHE.safe cfg witBits mem env ∧ bwE.safe cfg witBits mem env ∧
      uWtE.safe cfg witBits mem env ∧ vWtE.safe cfg witBits mem env ∧
      ww0E.safe cfg witBits mem env ∧ ww1E.safe cfg witBits mem env ∧
      kP1E.safe cfg witBits mem env ∧
      bwE.eval cfg witBits mem env = uKH.length ∧
      ww0E.eval cfg witBits mem env = ww0 ∧ ww1E.eval cfg witBits mem env = ww1 ∧
      kP1E.eval cfg witBits mem env = kP1 ∧
      uKH.length ≤ maxBw ∧ kP1 ≤ maxKP1 ∧ ww0 < 2 ^ cfg.W ∧ ww1 < 2 ^ cfg.W ∧
      uWt.length = 2 * kP1 ∧ vWt.length = 2 * kP1 ∧
      ArrOk cfg mem (uKHE.eval cfg witBits mem env) uKH ∧
      ArrOk cfg mem (uWtE.eval cfg witBits mem env) uWt ∧
      ArrOk cfg mem (vWtE.eval cfg witBits mem env) vWt ∧
      gatesPtr + 3 * maxGates ≤ uKHE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ uWtE.eval cfg witBits mem env ∧
      gatesPtr + 3 * maxGates ≤ vWtE.eval cfg witBits mem env)
    (hPost : ∀ s s' env,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      E2 s'.mem (Function.update env iOut
        ((List.range kP1).foldl (qWtStep uKH uWt vWt ww0 ww1) (qb, 1)).2)) :
    MiniStateOk lib
      (qbCallB qbWtOff iOut [uKHE, bwE, uWtE, vWtE, ww0E, ww1E, kP1E]) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + maxKP1 * maxBw * 1200 + maxKP1 * 7300 + 560)
        ((List.range kP1).foldl (qWtStep uKH uWt vWt ww0 ww1) (qb, 1)).1 E2)
      (maxKP1 * maxBw * 700 + maxKP1 * 4520 + maxBw * 700 + 4660) := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let P0 : MiniState → Prop := fun s =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 56 s0 env vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧ E1 s.mem env
  have hStep : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qb_callWtFold (_qbConstBEOff := qbConstOff) (_qbEqVecOff := qbEqOff)
    hWt hAM hAT (Mut := Mut) (OrigMut := fun _ => False)
    (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (iOut := iOut)
    (bReg := rBPtr) (gReg := rGPtr) (mReg := rMaxG)
    (uKHE := uKHE) (bwE := bwE) (uWtE := uWtE) (vWtE := vWtE)
    (ww0E := ww0E) (ww1E := ww1E) (kP1E := kP1E)
    (P := P0) (envOf := readEnv fp 56) (Δ := Δ) (maxBw := maxBw) (maxKP1 := maxKP1)
    (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
      (Δ + maxKP1 * maxBw * 1200 + maxKP1 * 7300 + 560)
      ((List.range kP1).foldl (qWtStep uKH uWt vWt ww0 ww1) (qb, 1)).1 E2)
    (fun s ⟨hf, hbmS, hb1S, hexS⟩ => by
      rw [miniFrameOk_readEnv_eq hf.1]
      have hp := hPre s.mem env hb1S hexS
      have hmS := hf.2.2
      dsimp only; rw [hb1S.hb, hb1S.hg, hb1S.hmax]
      rcases hp with ⟨s1, s2, s3, s4, s5, s6, s7, eb, ew0, ew1, ekp, lb, lkp, w0, w1, luw, lvw,
        akh, auw, avw, gkh, guw, gvw⟩
      exact ⟨qb, uKH, uWt, vWt, hf, s1, s2, s3, s4, s5, s6, s7,
        by rw [eb]; exact lb, by rw [ekp]; exact lkp, by rw [ew0]; exact w0,
        by rw [ew1]; exact w1, eb.symm, by rw [ekp]; exact luw, by rw [ekp]; exact lvw,
        akh, auw, avw,
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        fun j _ => not_builderMut_of_ge hb1S.hbDisj (by omega),
        hbmS, by rw [ekp, eb]; exact hBd.1, by rw [ekp, eb]; exact hBd.2, hBM, by omega⟩)
    (fun s s' qbS kS uS vS ⟨hf, hbmS, hb1S, hexS⟩ hkl hul hvl akhS auwS avwS hbmS' hf' hfr
        hbm' => by
      simp only [miniFrameOk_readEnv_eq hf.1] at hkl hul hvl akhS auwS avwS hbmS' hf' hfr hbm'
      rw [hb1S.hb, hb1S.hg, hb1S.hmax] at hfr hbm' hbmS'
      obtain rfl := builderMemOk_unique hbmS hbmS'
      have hp := hPre s.mem env hb1S hexS
      rcases hp with ⟨_, _, _, _, _, _, _, eb, ew0, ew1, ekp, _, _, _, _, luw, lvw,
        akh, auw, avw, _⟩
      obtain rfl := (arrOk_unique (by rw [hkl, eb]) akhS akh).symm
      obtain rfl := (arrOk_unique (by rw [hul, ekp, luw]) auwS auw).symm
      obtain rfl := (arrOk_unique (by rw [hvl, ekp, lvw]) avwS avw).symm
      rw [ew0, ew1, ekp] at hf' hbm'
      have huLH : Function.update env iOut ((List.range kP1).foldl
          (qWtStep uKH uWt vWt ww0 ww1) (qb, 1)).2 rLHalf = env rLHalf :=
        Function.update_of_ne (fun h => by
          have hrl : rLHalf.1 < 12 := by decide
          have := congrArg Fin.val h; omega) _ _
      exact ⟨Mut, Function.update env iOut ((List.range kP1).foldl
          (qWtStep uKH uWt vWt ww0 ww1) (qb, 1)).2,
        hOut, hBM, hf', hbm', qbBase1_update hi _ (qbBase1_frameB hfr hfp hb2 hb1S),
        hs0b, hfp, hb2, by rw [huLH]; exact qGateInv_trans hgi (qWtFold_gateInv _ _ _ _ _ _ _ _),
        hPost s s' env hfr hb1S hexS⟩)
  exact hStep hext hc hrel hlen hpc ⟨hmf, hbm, hb1, hex⟩ hcont

theorem qbStep_andFoldEnv {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ : ℕ}
    {qb : QCircuitBuilder} {iOut : Fin 56} (hiO : 24 ≤ iOut.1) (regs : List (Fin 56))
    (hNoSelf : iOut ∉ regs)
    (hG : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hMax : s0.mem.length + Δ + 20 + regs.length * 420 ≤ cfg.maxMem)
    (hBd : qb.gates.length + regs.length ≤ maxGates ∧ qb.nextWire + regs.length < 2 ^ cfg.W)
    {ExtraBase : List ℕ → (Fin 56 → ℕ) → Prop} {ws : List ℕ} (hWsLen : ws.length = regs.length)
    (hPre : ∀ mem env, QBBase1 cfg mem k bPtr gatesPtr maxGates env → ExtraBase mem env →
      regs.map env = ws)
    (hExtraFrame : ∀ s s' env v,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → ExtraBase s.mem env →
      ExtraBase s'.mem (Function.update env iOut v)) :
    MiniStateOk lib (qbAndFold qbGateOff iOut regs) cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb ExtraBase)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 12 + regs.length * 410) (qFoldListPure qb ws 8 1).1
        (fun mem env => ExtraBase mem env ∧ env iOut = (qFoldListPure qb ws 8 1).2))
      (6 + regs.length * 220) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hStart hcont
  obtain ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ := hStart
  have hwLt : ∀ w ∈ ws, w < 2 ^ cfg.W := by
    have hmap := hPre ms.mem env hb1 hex
    intro w hw; rw [← hmap, List.mem_map] at hw
    obtain ⟨r, _, rfl⟩ := hw; exact miniFrameOk_env_lt hmf.1 r
  exact qbStep_andFold hiO regs hNoSelf hG hMax hBd hWsLen
    (fun mem env' hb' hex' => ⟨hPre mem env' hb' hex', hwLt⟩)
    hExtraFrame hext hc hrel hlen hpc ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩
    hcont
theorem qbStep_allocPair {lib : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ : ℕ}
    {qb : QCircuitBuilder} {iPtr r0 r1 : Fin 56}
    (hi : 24 ≤ iPtr.1) (h0 : r0 ≠ iPtr) (h1 : r1 ≠ iPtr)
    (hMax : s0.mem.length + Δ + 64 ≤ cfg.maxMem)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPost : ∀ s s' env ptr,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ ptr →
      ArrOk cfg s'.mem ptr [env r0, env r1] →
      E2 s'.mem (Function.update env iPtr ptr)) :
    MiniStateOk lib
      (seqMini (qbAlloc iPtr (.const 2))
        (seqMini (qbStore (.var iPtr) (.var r0))
          (qbStore (.bin .add (.var iPtr) (.const 1)) (.var r1))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 52) qb E2) 32 := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let M1 := fun ptr (a : ℕ) => Mut a ∨ (ptr ≤ a ∧ a < ptr + 2)
  let P1 : MiniState → Prop := fun s => ∃ ptr,
    MutFrameInv cfg (M1 ptr) (fun _ => False) dataBits witBits fp 56 s0
      (Function.update env iPtr ptr) vs cs (Δ + 16) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧
    gatesPtr + 3 * maxGates ≤ ptr ∧ ptr + 2 ≤ s.mem.length ∧ ptr + 2 < 2 ^ cfg.W ∧
    ptr ≠ cfg.M ∧ ptr + 1 ≠ cfg.M ∧ s0.mem.length ≤ ptr ∧ ms.mem.length ≤ ptr ∧
    M1 ptr ptr ∧ M1 ptr (ptr + 1) ∧ E1 ms.mem env ∧
    MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s
  let P2 : MiniState → Prop := fun s => ∃ ptr,
    MutFrameInv cfg (M1 ptr) (fun _ => False) dataBits witBits fp 56 s0
      (Function.update env iPtr ptr) vs cs (Δ + 32) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧
    gatesPtr + 3 * maxGates ≤ ptr ∧ ptr + 2 ≤ s.mem.length ∧ ptr + 2 < 2 ^ cfg.W ∧
    ptr + 1 ≠ cfg.M ∧ s0.mem.length ≤ ptr + 1 ∧ ms.mem.length ≤ ptr ∧
    M1 ptr (ptr + 1) ∧ s.mem.getD ptr 0 = env r0 ∧ E1 ms.mem env ∧
    MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hvr0 : env r0 < 2 ^ cfg.W := miniFrameOk_env_lt hmf.1 r0
  have hvr1 : env r1 < 2 ^ cfg.W := miniFrameOk_env_lt hmf.1 r1
  have hA : MiniStateOk lib (qbAlloc iPtr (.const 2)) cfg dataBits witBits
      (fun s => s = ms) P1 7 :=
    mutStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := Mut) (OrigMut := fun _ => False)
      (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := iPtr) (lenE := .const 2)
      (P := fun s => s = ms) (envOf := readEnv fp 56) (Δ := Δ)
      (fun s hs => by
        subst s; rw [miniFrameOk_readEnv_eq hmf.1]; have := hmf.2.2
        exact ⟨hmf, h2W, by dsimp only [MiniExpr.eval, MiniExpr.memCost]; omega⟩)
      (fun s s' ptr hs hp1 _ hf' hfr hz => by
        subst s; rw [miniFrameOk_readEnv_eq hmf.1] at hf'
        dsimp only [MiniExpr.eval, MiniExpr.memCost] at hf' hp1 hz
        have hz1 := hz 1 (by decide)
        have hlt1 : ptr + 1 < s'.mem.length := by
          by_contra hnl
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hnl)] at hz1; cases hz1
        have hmemLt : s'.mem.length < 2 ^ cfg.W :=
          lt_of_le_of_lt (by have := hf'.2.2; dsimp only [MiniExpr.memCost] at *; omega) cfg.hMaxW
        have hfrB : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s' :=
          ⟨hfr.1, fun a ha hna hne => hfr.2 a ha (fun h => hna (Or.inr h)) hne⟩
        have hgm : gatesPtr + 3 * maxGates ≤ ptr := le_trans hbm.2.2.2.2.1 hp1
        have hm0 : s0.mem.length ≤ ptr := by omega
        have hcM : ∀ a, ptr ≤ a → a ≠ cfg.M := fun a ha => by
          have := hmf.1.2.1; have := cfg.minAddr_ge; omega
        exact ⟨ptr, hf', builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
          qbBase1_frameB hfrB hfp hb2 hb1, hgm, by omega, by omega,
          hcM ptr le_rfl, hcM (ptr + 1) (by omega), hm0, hp1, Or.inr ⟨le_rfl, by omega⟩,
          Or.inr ⟨by omega, by omega⟩, hex, hfrB⟩)
  have hS0 : MiniStateOk lib (qbStore (.var iPtr) (.var r0)) cfg dataBits witBits P1 P2 9 := by
    intro code' hext' off' ms1 b1 rem1 hc' hrel' hlen' hpc' ⟨ptr, hp1⟩ hcont'
    have hst : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := M1 ptr)
      (OrigMut := fun _ => False) (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
      (addrE := .var iPtr) (valE := .var r0) (P := fun s => s = ms1)
      (envOf := readEnv fp 56) (Δ := Δ + 16) (Q := P2)
      (fun s hs => by
        subst s; rcases hp1 with ⟨hf1, hbm1, hb1_1, hgm, hpl, hpW, hm0, hm1, hs0p, _,
          hmp0, hmp1, hex1, hfr1⟩
        rw [miniFrameOk_readEnv_eq hf1.1]; dsimp only [MiniExpr.eval]
        have hev : Function.update env iPtr ptr iPtr = ptr := Function.update_self _ _ _
        have hm1L := hf1.2.2
        have hnfp : ¬ (fp ≤ ptr ∧ ptr < fp + 56) := by omega
        exact ⟨hf1, trivial, trivial, by dsimp only [MiniExpr.memCost]; omega,
          by rw [hev]; exact hmp0, by rw [hev]; exact hnfp,
          Or.inr (by rw [hev]; exact hs0p), by rw [hev]; omega⟩)
      (fun s s' hs hf' hsle hl12 hpr hget => by
        subst s; rcases hp1 with ⟨hf1, hbm1, _, hgm, hpl, hpW, _, hm1, hs0p, hmsP,
          _, hmp1, hex1, hfr1⟩
        rw [miniFrameOk_readEnv_eq hf1.1] at hf' hpr hget
        have hev : Function.update env iPtr ptr iPtr = ptr := Function.update_self _ _ _
        have hr0v : Function.update env iPtr ptr r0 = env r0 := Function.update_of_ne h0 _ _
        dsimp only [MiniExpr.eval] at hpr hget; rw [hev] at hpr hget; rw [hr0v] at hget
        have hfrAll : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s' :=
          ⟨le_trans hfr1.1 hsle, fun a ha hna hne =>
            (hpr a (lt_of_lt_of_le ha hfr1.1) (by omega) hne).trans
              (hfr1.2 a ha hna hne)⟩
        have hbm' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb :=
          builderMemOk_frameDisj ⟨hsle, fun a ha hna hne => hpr a ha hna hne⟩
            (fun a ha (he : a = ptr) => by subst he; rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            hbm1
        have hDel : Δ + 16 + (MiniExpr.var iPtr : MiniExpr 56).memCost +
            (MiniExpr.var r0 : MiniExpr 56).memCost = Δ + 32 := by
          dsimp only [MiniExpr.memCost]
        rw [hDel] at hf'
        have hget0 : s'.mem.getD ptr 0 = env r0 := by
          rw [List.getD_eq_getElem?_getD, hget]; rfl
        exact ⟨ptr, hf', hbm', qbBase1_frameB hfrAll hfp hb2 hb1, hgm, le_trans hpl hsle,
          hpW, hm1, by omega, hmsP, hmp1, hget0, hex1, hfrAll⟩)
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by simp [MiniExpr.timeCost]) hst)
      hext' hc' hrel' hlen' hpc' rfl hcont'
  have hS1 : MiniStateOk lib (qbStore (.bin .add (.var iPtr) (.const 1)) (.var r1))
      cfg dataBits witBits P2
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 52) qb E2) 11 := by
    intro code' hext' off' ms2 b2 rem2 hc' hrel' hlen' hpc' ⟨ptr, hp2⟩ hcont'
    have hst : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := M1 ptr)
      (OrigMut := fun _ => False) (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
      (addrE := .bin .add (.var iPtr) (.const 1)) (valE := .var r1) (P := fun s => s = ms2)
      (envOf := readEnv fp 56) (Δ := Δ + 32)
      (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 52) qb E2)
      (fun s hs => by
        subst s; rcases hp2 with ⟨hf2, hbm2, _, hgm, hpl, hpW, hm1, hs0p1, _,
          hmp1, _, _, _⟩
        rw [miniFrameOk_readEnv_eq hf2.1]
        have hev : Function.update env iPtr ptr iPtr = ptr := Function.update_self _ _ _
        have hsf : (MiniExpr.bin .add (.var iPtr) (.const 1) : MiniExpr 56).safe
            cfg witBits ms2.mem (Function.update env iPtr ptr) := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [hev]; exact ⟨Or.inl rfl, trivial, h1W, by omega⟩
        have hev1 : (MiniExpr.bin .add (.var iPtr) (.const 1) : MiniExpr 56).eval
            cfg witBits ms2.mem (Function.update env iPtr ptr) = ptr + 1 := by
          dsimp only [MiniExpr.eval, miniBinEval]; rw [hev]
        have hm2L := hf2.2.2
        exact ⟨hf2, hsf, trivial, by dsimp only [MiniExpr.memCost]; omega,
          by rw [hev1]; exact hmp1, by rw [hev1]; omega,
          Or.inr (by rw [hev1]; exact hs0p1), by rw [hev1]; omega⟩)
      (fun s s' hs hf' hsle _ hpr hget => by
        subst s; rcases hp2 with ⟨hf2, hbm2, _, hgm, hpl, hpW, hm1, _, hmsP,
          _, hget0, hex2, hfr2⟩
        rw [miniFrameOk_readEnv_eq hf2.1] at hf' hpr hget
        have hev1 : (MiniExpr.bin .add (.var iPtr) (.const 1) : MiniExpr 56).eval
            cfg witBits ms2.mem (Function.update env iPtr ptr) = ptr + 1 := by
          dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self]
        have hr1v : Function.update env iPtr ptr r1 = env r1 := Function.update_of_ne h1 _ _
        rw [hev1] at hpr hget; dsimp only [MiniExpr.eval] at hget; rw [hr1v] at hget
        have hfrAll : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s' :=
          ⟨le_trans hfr2.1 hsle, fun a ha hna hne =>
            (hpr a (lt_of_lt_of_le ha hfr2.1) (by omega) hne).trans
              (hfr2.2 a ha hna hne)⟩
        have hbm' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb :=
          builderMemOk_frameDisj ⟨hsle, fun a ha hna hne => hpr a ha hna hne⟩
            (fun a ha (he : a = ptr + 1) => by subst he; rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            hbm2
        have hDel : Δ + 32 + (MiniExpr.bin .add (.var iPtr) (.const 1) : MiniExpr 56).memCost +
            (MiniExpr.var r1 : MiniExpr 56).memCost = Δ + 52 := by
          dsimp only [MiniExpr.memCost]
        rw [hDel] at hf'
        have hget0' : s'.mem.getD ptr 0 = env r0 := by
          have hpEq := hpr ptr (by omega) (by omega)
            (by have := hmf.1.2.1; have := cfg.minAddr_ge; omega)
          rw [List.getD_eq_getElem?_getD, hpEq, ← List.getD_eq_getElem?_getD, hget0]
        have hget1' : s'.mem.getD (ptr + 1) 0 = env r1 := by
          rw [List.getD_eq_getElem?_getD, hget]; rfl
        have hArr : ArrOk cfg s'.mem ptr [env r0, env r1] := by
          refine ⟨by simp; omega, by simp; omega, fun j hj => ?_⟩
          simp only [List.length_cons, List.length_nil] at hj
          have hcM : ptr + j ≠ cfg.M := by have := hmf.1.2.1; have := cfg.minAddr_ge; omega
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact ⟨hcM, by simpa using hget0', hvr0⟩
          · exact ⟨hcM, by simpa using hget1', hvr1⟩
        have hOutM : ∀ a, OuterMut a → M1 ptr a := fun a ha => Or.inl (hOut a ha)
        have hBMM : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
            M1 ptr a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False) := fun a ha =>
          ⟨Or.inl (hBM a ha).1, (hBM a ha).2⟩
        have huLH : Function.update env iPtr ptr rLHalf = env rLHalf :=
          Function.update_of_ne (fun h => by
            have hrl : rLHalf.1 < 12 := by decide
            have := congrArg Fin.val h; omega) _ _
        exact ⟨M1 ptr, Function.update env iPtr ptr, hOutM, hBMM, hf', hbm',
          qbBase1_update hi _ (qbBase1_frameB hfrAll hfp hb2 hb1), hs0b, hfp, hb2,
          by rw [huLH]; exact hgi, hPost ms s' env ptr hfrAll hb1 hex2 hgm hArr⟩)
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by simp [MiniExpr.timeCost]) hst)
      hext' hc' hrel' hlen' hpc' rfl hcont'
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hA (miniStateOk_seq hS0 hS1)))
    hext hc hrel hlen hpc rfl hcont

theorem qbStep_allocTriple {lib : List MiniInstr} {cfg : MiniCfg}
    {OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp k bPtr gatesPtr maxGates : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ : ℕ}
    {qb : QCircuitBuilder} {iPtr r0 r1 r2 : Fin 56}
    (hi : 24 ≤ iPtr.1) (h0 : r0 ≠ iPtr) (h1 : r1 ≠ iPtr) (h2 : r2 ≠ iPtr)
    (hMax : s0.mem.length + Δ + 85 ≤ cfg.maxMem)
    {E1 E2 : List ℕ → (Fin 56 → ℕ) → Prop}
    (hPost : ∀ s s' env ptr,
      MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) s s' →
      QBBase1 cfg s.mem k bPtr gatesPtr maxGates env → E1 s.mem env →
      gatesPtr + 3 * maxGates ≤ ptr →
      ArrOk cfg s'.mem ptr [env r0, env r1, env r2] →
      E2 s'.mem (Function.update env iPtr ptr)) :
    MiniStateOk lib
      (seqMini (qbAlloc iPtr (.const 3))
        (seqMini (qbStore (.var iPtr) (.var r0))
          (seqMini (qbStore (.bin .add (.var iPtr) (.const 1)) (.var r1))
            (qbStore (.bin .add (.var iPtr) (.const 2)) (.var r2)))))
      cfg dataBits witBits
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs Δ qb E1)
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 73) qb E2) 40 := by
  intro code hext off ms b remFuel hc hrel hlen hpc
    ⟨Mut, env, hOut, hBM, hmf, hbm, hb1, hs0b, hfp, hb2, hgi, hex⟩ hcont
  let M1 := fun ptr (a : ℕ) => Mut a ∨ (ptr ≤ a ∧ a < ptr + 3)
  let P1 : MiniState → Prop := fun s => ∃ ptr,
    MutFrameInv cfg (M1 ptr) (fun _ => False) dataBits witBits fp 56 s0
      (Function.update env iPtr ptr) vs cs (Δ + 17) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧
    gatesPtr + 3 * maxGates ≤ ptr ∧ ptr + 3 ≤ s.mem.length ∧ ptr + 3 < 2 ^ cfg.W ∧
    s0.mem.length ≤ ptr ∧ ms.mem.length ≤ ptr ∧
    M1 ptr ptr ∧ M1 ptr (ptr + 1) ∧ M1 ptr (ptr + 2) ∧ E1 ms.mem env ∧
    MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s
  let P2 : MiniState → Prop := fun s => ∃ ptr,
    MutFrameInv cfg (M1 ptr) (fun _ => False) dataBits witBits fp 56 s0
      (Function.update env iPtr ptr) vs cs (Δ + 33) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧
    gatesPtr + 3 * maxGates ≤ ptr ∧ ptr + 3 ≤ s.mem.length ∧ ptr + 3 < 2 ^ cfg.W ∧
    s0.mem.length ≤ ptr ∧ ms.mem.length ≤ ptr ∧ M1 ptr (ptr + 1) ∧ M1 ptr (ptr + 2) ∧
    s.mem.getD ptr 0 = env r0 ∧ E1 ms.mem env ∧
    MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s
  let P3 : MiniState → Prop := fun s => ∃ ptr,
    MutFrameInv cfg (M1 ptr) (fun _ => False) dataBits witBits fp 56 s0
      (Function.update env iPtr ptr) vs cs (Δ + 53) s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
    QBBase1 cfg s.mem k bPtr gatesPtr maxGates env ∧
    gatesPtr + 3 * maxGates ≤ ptr ∧ ptr + 3 ≤ s.mem.length ∧ ptr + 3 < 2 ^ cfg.W ∧
    s0.mem.length ≤ ptr ∧ ms.mem.length ≤ ptr ∧ M1 ptr (ptr + 2) ∧
    s.mem.getD ptr 0 = env r0 ∧ s.mem.getD (ptr + 1) 0 = env r1 ∧ E1 ms.mem env ∧
    MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h3W : 3 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hvr0 : env r0 < 2 ^ cfg.W := miniFrameOk_env_lt hmf.1 r0
  have hvr1 : env r1 < 2 ^ cfg.W := miniFrameOk_env_lt hmf.1 r1
  have hvr2 : env r2 < 2 ^ cfg.W := miniFrameOk_env_lt hmf.1 r2
  have hA : MiniStateOk lib (qbAlloc iPtr (.const 3)) cfg dataBits witBits (fun s => s = ms) P1 7 :=
    mutStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := Mut) (OrigMut := fun _ => False)
      (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs) (i := iPtr) (lenE := .const 3)
      (P := fun s => s = ms) (envOf := readEnv fp 56) (Δ := Δ)
      (fun s hs => by
        subst s; rw [miniFrameOk_readEnv_eq hmf.1]; have := hmf.2.2
        exact ⟨hmf, h3W, by dsimp only [MiniExpr.eval, MiniExpr.memCost]; omega⟩)
      (fun s s' ptr hs hp1 _ hf' hfr hz => by
        subst s; rw [miniFrameOk_readEnv_eq hmf.1] at hf'
        dsimp only [MiniExpr.eval, MiniExpr.memCost] at hf' hp1 hz
        have hz2 := hz 2 (by decide)
        have hlt2 : ptr + 2 < s'.mem.length := by
          by_contra hnl
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hnl)] at hz2; cases hz2
        have hmemLt : s'.mem.length < 2 ^ cfg.W :=
          lt_of_le_of_lt (by have := hf'.2.2; dsimp only [MiniExpr.memCost] at *; omega) cfg.hMaxW
        have hfrB : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s' :=
          ⟨hfr.1, fun a ha hna hne => hfr.2 a ha (fun h => hna (Or.inr h)) hne⟩
        have hgm : gatesPtr + 3 * maxGates ≤ ptr := le_trans hbm.2.2.2.2.1 hp1
        exact ⟨ptr, hf', builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
          qbBase1_frameB hfrB hfp hb2 hb1, hgm, by omega, by omega, by omega, hp1,
          Or.inr ⟨le_rfl, by omega⟩, Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩,
          hex, hfrB⟩)
  have hS0 : MiniStateOk lib (qbStore (.var iPtr) (.var r0)) cfg dataBits witBits P1 P2 9 := by
    intro code' hext' off' ms1 b1 rem1 hc' hrel' hlen' hpc' ⟨ptr, hp1⟩ hcont'
    have hst : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := M1 ptr)
      (OrigMut := fun _ => False) (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
      (addrE := .var iPtr) (valE := .var r0) (P := fun s => s = ms1)
      (envOf := readEnv fp 56) (Δ := Δ + 17) (Q := P2)
      (fun s hs => by
        subst s; rcases hp1 with ⟨hf1, _, _, hgm, hpl, hpW, hs0p, _,
          hmp0, _, _, _, _⟩
        rw [miniFrameOk_readEnv_eq hf1.1]; dsimp only [MiniExpr.eval]
        have hev : Function.update env iPtr ptr iPtr = ptr := Function.update_self _ _ _
        have hm1L := hf1.2.2
        exact ⟨hf1, trivial, trivial, by dsimp only [MiniExpr.memCost]; omega,
          by rw [hev]; exact hmp0, by rw [hev]; omega,
          Or.inr (by rw [hev]; exact hs0p), by rw [hev]; omega⟩)
      (fun s s' hs hf' hsle _ hpr hget => by
        subst s; rcases hp1 with ⟨hf1, hbm1, _, hgm, hpl, hpW, hs0p, hmsP,
          _, hmp1, hmp2, hex1, hfr1⟩
        rw [miniFrameOk_readEnv_eq hf1.1] at hf' hpr hget
        have hev : Function.update env iPtr ptr iPtr = ptr := Function.update_self _ _ _
        have hr0v : Function.update env iPtr ptr r0 = env r0 := Function.update_of_ne h0 _ _
        dsimp only [MiniExpr.eval] at hpr hget; rw [hev] at hpr hget; rw [hr0v] at hget
        have hfrAll : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s' :=
          ⟨le_trans hfr1.1 hsle, fun a ha hna hne =>
            (hpr a (lt_of_lt_of_le ha hfr1.1) (by omega) hne).trans
              (hfr1.2 a ha hna hne)⟩
        have hbm' := builderMemOk_frameDisj ⟨hsle, fun a ha hna hne => hpr a ha hna hne⟩
          (fun a ha (he : a = ptr) => by subst he; rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hbm1
        have hDel : Δ + 17 + (MiniExpr.var iPtr : MiniExpr 56).memCost +
            (MiniExpr.var r0 : MiniExpr 56).memCost = Δ + 33 := by
          dsimp only [MiniExpr.memCost]
        rw [hDel] at hf'
        have hget0 : s'.mem.getD ptr 0 = env r0 := by rw [List.getD_eq_getElem?_getD, hget]; rfl
        exact ⟨ptr, hf', hbm', qbBase1_frameB hfrAll hfp hb2 hb1, hgm, le_trans hpl hsle, hpW,
          hs0p, hmsP, hmp1, hmp2, hget0, hex1, hfrAll⟩)
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by simp [MiniExpr.timeCost]) hst)
      hext' hc' hrel' hlen' hpc' rfl hcont'
  have hS1 : MiniStateOk lib (qbStore (.bin .add (.var iPtr) (.const 1)) (.var r1))
      cfg dataBits witBits P2 P3 11 := by
    intro code' hext' off' ms2 b2 rem2 hc' hrel' hlen' hpc' ⟨ptr, hp2⟩ hcont'
    have hst : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := M1 ptr)
      (OrigMut := fun _ => False) (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
      (addrE := .bin .add (.var iPtr) (.const 1)) (valE := .var r1) (P := fun s => s = ms2)
      (envOf := readEnv fp 56) (Δ := Δ + 33) (Q := P3)
      (fun s hs => by
        subst s
        rcases hp2 with ⟨hf2, hbm2, _, hgm, hpl, hpW, hs0p, _, hmp1, _, _, _, _⟩
        rw [miniFrameOk_readEnv_eq hf2.1]
        have hev : Function.update env iPtr ptr iPtr = ptr := Function.update_self _ _ _
        have hsf : (MiniExpr.bin .add (.var iPtr) (.const 1) : MiniExpr 56).safe
            cfg witBits ms2.mem (Function.update env iPtr ptr) := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [hev]; exact ⟨Or.inl rfl, trivial, by omega, by omega⟩
        have hev1 : (MiniExpr.bin .add (.var iPtr) (.const 1) : MiniExpr 56).eval
            cfg witBits ms2.mem (Function.update env iPtr ptr) = ptr + 1 := by
          dsimp only [MiniExpr.eval, miniBinEval]; rw [hev]
        have hm2L := hf2.2.2
        exact ⟨hf2, hsf, trivial, by dsimp only [MiniExpr.memCost]; omega,
          by rw [hev1]; exact hmp1, by rw [hev1]; omega,
          Or.inr (by rw [hev1]; omega), by rw [hev1]; omega⟩)
      (fun s s' hs hf' hsle _ hpr hget => by
        subst s; rcases hp2 with ⟨hf2, hbm2, _, hgm, hpl, hpW, hs0p, hmsP,
          _, hmp2, hget0, hex2, hfr2⟩
        rw [miniFrameOk_readEnv_eq hf2.1] at hf' hpr hget
        have hev1 : (MiniExpr.bin .add (.var iPtr) (.const 1) : MiniExpr 56).eval
            cfg witBits ms2.mem (Function.update env iPtr ptr) = ptr + 1 := by
          dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self]
        have hr1v : Function.update env iPtr ptr r1 = env r1 := Function.update_of_ne h1 _ _
        rw [hev1] at hpr hget; dsimp only [MiniExpr.eval] at hget; rw [hr1v] at hget
        have hfrAll : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s' :=
          ⟨le_trans hfr2.1 hsle, fun a ha hna hne =>
            (hpr a (lt_of_lt_of_le ha hfr2.1) (by omega) hne).trans
              (hfr2.2 a ha hna hne)⟩
        have hbm' := builderMemOk_frameDisj ⟨hsle, fun a ha hna hne => hpr a ha hna hne⟩
          (fun a ha (he : a = ptr + 1) => by subst he; rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
          hbm2
        have hDel : Δ + 33 + (MiniExpr.bin .add (.var iPtr) (.const 1) : MiniExpr 56).memCost +
            (MiniExpr.var r1 : MiniExpr 56).memCost = Δ + 53 := by
          dsimp only [MiniExpr.memCost]
        rw [hDel] at hf'
        have hget0' : s'.mem.getD ptr 0 = env r0 := by
          have hpEq := hpr ptr (by omega) (by omega)
            (by have := hmf.1.2.1; have := cfg.minAddr_ge; omega)
          rw [List.getD_eq_getElem?_getD, hpEq, ← List.getD_eq_getElem?_getD, hget0]
        have hget1' : s'.mem.getD (ptr + 1) 0 = env r1 := by
          rw [List.getD_eq_getElem?_getD, hget]; rfl
        exact ⟨ptr, hf', hbm', qbBase1_frameB hfrAll hfp hb2 hb1, hgm, le_trans hpl hsle, hpW,
          hs0p, hmsP, hmp2, hget0', hget1', hex2, hfrAll⟩)
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by simp [MiniExpr.timeCost]) hst)
      hext' hc' hrel' hlen' hpc' rfl hcont'
  have hS2 : MiniStateOk lib (qbStore (.bin .add (.var iPtr) (.const 2)) (.var r2))
      cfg dataBits witBits P3
      (QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 73) qb E2) 11 := by
    intro code' hext' off' ms3 b3 rem3 hc' hrel' hlen' hpc' ⟨ptr, hp3⟩ hcont'
    have hst : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      mutStateOk_store_le (lib := lib) (cfg := cfg) (Mut := M1 ptr)
      (OrigMut := fun _ => False) (fp := fp) (K := 56) (s0 := s0) (vs := vs) (cs := cs)
      (addrE := .bin .add (.var iPtr) (.const 2)) (valE := .var r2) (P := fun s => s = ms3)
      (envOf := readEnv fp 56) (Δ := Δ + 53)
      (Q := QBState cfg OuterMut dataBits witBits fp k bPtr gatesPtr maxGates s0 vs cs
        (Δ + 73) qb E2)
      (fun s hs => by
        subst s
        rcases hp3 with ⟨hf3, _, _, hgm, hpl, hpW, hs0p, _, hmp2, _, _, _, _⟩
        rw [miniFrameOk_readEnv_eq hf3.1]
        have hev : Function.update env iPtr ptr iPtr = ptr := Function.update_self _ _ _
        have hsf : (MiniExpr.bin .add (.var iPtr) (.const 2) : MiniExpr 56).safe
            cfg witBits ms3.mem (Function.update env iPtr ptr) := by
          dsimp only [MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval, miniBinEval]
          rw [hev]; exact ⟨Or.inl rfl, trivial, h2W, by omega⟩
        have hev2 : (MiniExpr.bin .add (.var iPtr) (.const 2) : MiniExpr 56).eval
            cfg witBits ms3.mem (Function.update env iPtr ptr) = ptr + 2 := by
          dsimp only [MiniExpr.eval, miniBinEval]; rw [hev]
        have hm3L := hf3.2.2
        exact ⟨hf3, hsf, trivial, by dsimp only [MiniExpr.memCost]; omega,
          by rw [hev2]; exact hmp2, by rw [hev2]; omega,
          Or.inr (by rw [hev2]; omega), by rw [hev2]; omega⟩)
      (fun s s' hs hf' hsle _ hpr hget => by
        subst s; rcases hp3 with ⟨hf3, hbm3, _, hgm, hpl, hpW, hs0p, hmsP,
          _, hget0, hget1, hex3, hfr3⟩
        rw [miniFrameOk_readEnv_eq hf3.1] at hf' hpr hget
        have hev2 : (MiniExpr.bin .add (.var iPtr) (.const 2) : MiniExpr 56).eval
            cfg witBits ms3.mem (Function.update env iPtr ptr) = ptr + 2 := by
          dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_self]
        have hr2v : Function.update env iPtr ptr r2 = env r2 := Function.update_of_ne h2 _ _
        rw [hev2] at hpr hget; dsimp only [MiniExpr.eval] at hget; rw [hr2v] at hget
        have hfrAll : MemFrame cfg.M (QBFrameMut bPtr gatesPtr maxGates fp) ms s' :=
          ⟨le_trans hfr3.1 hsle, fun a ha hna hne =>
            (hpr a (lt_of_lt_of_le ha hfr3.1) (by omega) hne).trans
              (hfr3.2 a ha hna hne)⟩
        have hbm' := builderMemOk_frameDisj ⟨hsle, fun a ha hna hne => hpr a ha hna hne⟩
          (fun a ha (he : a = ptr + 2) => by subst he; rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
          hbm3
        have hDel : Δ + 53 + (MiniExpr.bin .add (.var iPtr) (.const 2) : MiniExpr 56).memCost +
            (MiniExpr.var r2 : MiniExpr 56).memCost = Δ + 73 := by
          dsimp only [MiniExpr.memCost]
        rw [hDel] at hf'
        have hget0' : s'.mem.getD ptr 0 = env r0 := by
          have hpEq := hpr ptr (by omega) (by omega)
            (by have := hmf.1.2.1; have := cfg.minAddr_ge; omega)
          rw [List.getD_eq_getElem?_getD, hpEq, ← List.getD_eq_getElem?_getD, hget0]
        have hget1' : s'.mem.getD (ptr + 1) 0 = env r1 := by
          have hpEq := hpr (ptr + 1) (by omega) (by omega)
            (by have := hmf.1.2.1; have := cfg.minAddr_ge; omega)
          rw [List.getD_eq_getElem?_getD, hpEq, ← List.getD_eq_getElem?_getD, hget1]
        have hget2' : s'.mem.getD (ptr + 2) 0 = env r2 := by
          rw [List.getD_eq_getElem?_getD, hget]; rfl
        have hArr : ArrOk cfg s'.mem ptr [env r0, env r1, env r2] := by
          refine ⟨by simp; omega, by simp; omega, fun j hj => ?_⟩
          simp only [List.length_cons, List.length_nil] at hj
          have hcM : ptr + j ≠ cfg.M := by have := hmf.1.2.1; have := cfg.minAddr_ge; omega
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · exact ⟨hcM, by simpa using hget0', hvr0⟩
          · exact ⟨hcM, by simpa using hget1', hvr1⟩
          · exact ⟨hcM, by simpa using hget2', hvr2⟩
        have hOutM : ∀ a, OuterMut a → M1 ptr a := fun a ha => Or.inl (hOut a ha)
        have hBMM : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
            M1 ptr a ∧ ¬ (fp ≤ a ∧ a < fp + 56) ∧ (a < s0.mem.length → False) := fun a ha =>
          ⟨Or.inl (hBM a ha).1, (hBM a ha).2⟩
        have huLH : Function.update env iPtr ptr rLHalf = env rLHalf :=
          Function.update_of_ne (fun h => by
            have hrl : rLHalf.1 < 12 := by decide
            have := congrArg Fin.val h; omega) _ _
        exact ⟨M1 ptr, Function.update env iPtr ptr, hOutM, hBMM, hf', hbm',
          qbBase1_update hi _ (qbBase1_frameB hfrAll hfp hb2 hb1), hs0b, hfp, hb2,
          by rw [huLH]; exact hgi, hPost ms s' env ptr hfrAll hb1 hex3 hgm hArr⟩)
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by simp [MiniExpr.timeCost]) hst)
      hext' hc' hrel' hlen' hpc' rfl hcont'
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hA (miniStateOk_seq hS0 (miniStateOk_seq hS1 hS2))))
    hext hc hrel hlen hpc rfl hcont


end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
