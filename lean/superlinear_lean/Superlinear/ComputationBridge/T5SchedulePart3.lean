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

public import Superlinear.ComputationBridge.T5SchedulePart2

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

/-- Big-endian shift-and-add multiplication by constant `qBuildMulConstBE qb xs c`.
Args: `[bPtr, gatesPtr, maxGates, xsPtr, n, c]`.
Locals (`K = 11`): `0..5: args, 6: accPtr, 7: bit, 8: cLen, 9: shPtr, 10: nxtPtr`. -/
def qbMulCond : MiniExpr 11 := .bin .lt (.var 7) (.var 4)
def qbMulBitValE : MiniExpr 11 := .bin .band (.bin .shr (.var 5) (.var 7)) (.const 1)

def qbMulBody (qbCopyPadOff qbAddVecOff : ℕ) : List MiniInstr :=
  let al := seqMini ((MiniExpr.var 4 : MiniExpr 11).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 6))
  let sBit := seqMini ((MiniExpr.const 0 : MiniExpr 11).compile 0) (setLocalProg 0 7)
  let sLen := seqMini ((MiniExpr.bin .sub (.var 4) (.var 7) : MiniExpr 11).compile 0)
    (setLocalProg 0 8)
  let cCopy := seqMini (compileArgs 0
      ([.var 3, .var 7, .var 8, .const 0, .var 4] : List (MiniExpr 11)))
    (seqMini [⟨.call, qbCopyPadOff⟩] (setLocalProg 0 9))
  let cAdd := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 6, .var 9, .var 4, .const 0] : List (MiniExpr 11)))
    (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 10))
  let mvAcc := seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 0) (setLocalProg 0 6)
  let ifBody := seqMini sLen (seqMini cCopy (seqMini cAdd mvAcc))
  let ifBr := seqMini (qbMulBitValE.compile 0) (ifJzMini [] ifBody)
  let inc := seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).compile 0)
    (setLocalProg 0 7)
  let lp := whileMini (qbMulCond.compile 0) (seqMini ifBr inc)
  let ret := seqMini ((MiniExpr.var 6 : MiniExpr 11).compile 0) freeFrameProg
  seqMini al (seqMini sBit (seqMini lp ret))

def qbMulConstBECode (qbCopyPadOff qbAddVecOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 11) (qbMulBody qbCopyPadOff qbAddVecOff)

def qbMulConstBodyMem (n : ℕ) : ℕ := n * n * 3200 + n * 900 + 200
def qbMulConstBodyTime (n : ℕ) : ℕ := n * n * 1750 + n * 3800 + 2100
def qbMulConstMem (n : ℕ) : ℕ := 11 + 4 + 14 * 6 + qbMulConstBodyMem n
def qbMulConstTime (n : ℕ) : ℕ := 2 + 6 * 6 + qbMulConstBodyTime n

def qbMulEnv (bPtr gatesPtr maxGates xsPtr n c accPtr bit cLen shPtr nxtPtr : ℕ) : Fin 11 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => xsPtr
  | ⟨4, _⟩ => n
  | ⟨5, _⟩ => c
  | ⟨6, _⟩ => accPtr
  | ⟨7, _⟩ => bit
  | ⟨8, _⟩ => cLen
  | ⟨9, _⟩ => shPtr
  | ⟨10, _⟩ => nxtPtr

def QBMulConstBEPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr n c qb xs,
    args = [bPtr, gatesPtr, maxGates, xsPtr, n, c] ∧
    c < 2 ^ cfg.W ∧ xs.length = n ∧
    ArrOk cfg mem xsPtr xs ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 7 * n * n ≤ maxGates ∧ qb.nextWire + 7 * n * n < 2 ^ cfg.W

def QBMulConstBEPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr n c outPtr,
    args = [bPtr, gatesPtr, maxGates, xsPtr, n, c] ∧ res = [outPtr] ∧
    m0.length ≤ outPtr ∧
    ∀ qb xs, xs.length = n →
      ArrOk cfg m0 xsPtr xs →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', outWs) := qBuildMulConstBE qb xs c
      ArrOk cfg mem outPtr outWs ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbMulConstBEPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBMulConstBEPre cfg m0.mem args) :
    QBMulConstBEPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, xP, n, c, qb, xs, ha, hc, hxl, hxa, hxd, hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, xP, n, c, qb, xs, ha, hc, hxl, arrOk_frameFalse hfr hxa, hxd,
    builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbMulConstBEPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBMulConstBEPre cfg m.mem args) :
    QBMulConstBEPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbMulConstBEPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbMulConstBEPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBMulConstBEPost cfg m1.mem args m2.mem res) :
    QBMulConstBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, n, c, oP, ha, hr, ho, hfn⟩
  exact ⟨bP, gP, mG, xP, n, c, oP, ha, hr, le_trans h01.1 ho,
    fun qb xs hxl hxa hqb =>
      hfn qb xs hxl (arrOk_frameFalse h01 hxa) (builderMemOk_frameFalse h01 hqb)⟩

theorem qbMulConstBEPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hfp0 : fp + K ≤ m0.mem.length)
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBMulConstBEPost cfg m0.mem args m1.mem res) :
    QBMulConstBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, n, c, oP, ha, hr, ho, hfn⟩
  refine ⟨bP, gP, mG, xP, n, c, oP, ha, hr, ho, fun qb xs hxl hxa hqb => ?_⟩
  have h1 := hfn qb xs hxl hxa hqb
  refine ⟨arrOk_frameDisj hfr (fun j hj => by omega) h1.1,
    builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbMulConstBE_execOk {lib : List MiniInstr}
    {qbCopyPadOff qbAddVecOff qbGateOff : ℕ} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hCopy : MiniSubSpec qbCopyPadCode lib qbCopyPadOff cfg dataBits witBits
      (QBCopyPadPre cfg) (fun m0 a m' r' => QBCopyPadPost cfg m0 m' a r')
      (fun a => qbCopyPadMem (a.getD 2 0) (a.getD 4 0))
      (fun a => qbCopyPadTime (a.getD 2 0)))
    (hAdd : MiniMutSubSpec (qbAddVecCInBECode qbGateOff) lib qbAddVecOff cfg dataBits witBits
      builderMutOf (QBAddVecCInPre cfg) (QBAddVecCInPost cfg)
      (fun a => qbAddVecMem (a.getD 5 0)) (fun a => qbAddVecTime (a.getD 5 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbMulConstBECode qbCopyPadOff qbAddVecOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBMulConstBEPre cfg s.mem args ∧
          s.mem.length + qbMulConstMem (args.getD 4 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbMulConstMem (args.getD 4 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBMulConstBEPost cfg s.mem args s'.mem res)
        (fun _ => qbMulConstTime (args.getD 4 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbMulConstBodyMem (a.getD 4 0)
  let bodyTime : List ℕ → ℕ := fun a => qbMulConstBodyTime (a.getD 4 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 6) (K := 11) bodyMem
    bodyTime (MutOf := builderMutOf)
    (PreMem := QBMulConstBEPre cfg) (PostMem := QBMulConstBEPost cfg)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, xsPtr, n, c, qb, xs, rfl,
    hcW, hxsL, hxsOrig, hxsD, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hxs0 := arrOk_frameFalse hfrOrig hxsOrig
  have henv0 : (fun j : Fin 11 =>
      ([bPtr, gatesPtr, maxGates, xsPtr, n, c] : List ℕ).getD j.1 0) =
      qbMulEnv bPtr gatesPtr maxGates xsPtr n c 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbMulConstBodyMem n ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h0W : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, xsPtr, n, c]
  have hBM_mut' : ∀ (Mut' : ℕ → Prop), (∀ a, Mut a → Mut' a) → ∀ a,
      BuilderMut bPtr gatesPtr maxGates a →
      Mut' a ∧ ¬ (fp ≤ a ∧ a < fp + 11) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun Mut' hSM a ha => ⟨hSM a (hmut0 a ha), by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  have hAl : MiniStateOk lib
      (seqMini ((MiniExpr.var 4 : MiniExpr 11).compile 0) (seqMini [⟨.alloc,
        0⟩] (setLocalProg 0 6)))
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 11 s0
          (qbMulEnv bPtr gatesPtr maxGates xsPtr n c 0 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧ ArrOk cfg s.mem xsPtr xs)
      (fun s => ∃ accInit Mut', (∀ a, Mut a → Mut' a) ∧ s0.mem.length ≤ accInit ∧
        MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 11 s0
          (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accInit 0 0 0 0) vs cs (n + 20) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accInit (List.replicate n 0)) 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_allocSet_le (i := 6) (lenE := .var 4) (envOf := readEnv fp 11) (Δ := 0)
        (fun s ⟨hf, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
          have hmc : (MiniExpr.var 4 : MiniExpr 11).memCost = 8 := rfl
          have hev4 : (MiniExpr.var 4 : MiniExpr 11).eval cfg witBits s.mem
              (qbMulEnv bPtr gatesPtr maxGates xsPtr n c 0 0 0 0 0) = n := rfl
          have hExp : n + 26 ≤ n * n * 3200 + n * 900 + 200 := by nlinarith only
          exact ⟨hf, trivial, by rw [hev4]; omega⟩)
        (fun s s' ptr ⟨hf, hbm, hxa⟩ hp1 hpLen hf' hfr hz => by
          have hev4 : (MiniExpr.var 4 : MiniExpr 11).eval cfg witBits s.mem (readEnv fp 11 s) =
              n := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev4] at hpLen hz
          have hupd : Function.update
              (qbMulEnv bPtr gatesPtr maxGates xsPtr n c 0 0 0 0 0) 6 ptr =
              qbMulEnv bPtr gatesPtr maxGates xsPtr n c ptr 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.var 4 : MiniExpr 11).memCost = 8 := rfl
          have hev4' : (MiniExpr.var 4 : MiniExpr 11).eval cfg witBits s.mem
              (qbMulEnv bPtr gatesPtr maxGates xsPtr n c 0 0 0 0 0) = n := rfl
          rw [miniFrameOk_readEnv_eq hf.1, hev4', hupd] at hf'
          have hS'W : s'.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
            have := hf'.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
            have hExp : n + 20 ≤ n * n * 3200 + n * 900 + 200 := by nlinarith only
            omega) cfg.hMaxW
          have hArrInit : ArrOk cfg s'.mem ptr (List.replicate n 0) :=
            arrOk_replicate_zero hpLen (by omega) fun j hj =>
              ⟨by have := hfpMin; have := cfg.minAddr_ge; have := hf.2.1.1; omega,
               getElem?_some_getD (hz j hj)⟩
          have hBM' := builderMemOk_frameDisj hfr (fun a ha => by
            have := hMutB a (hmut0 a ha); omega) hbm
          have hXS' := arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa
          refine ⟨ptr, fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n), fun _ h => Or.inl h,
            le_trans hf.2.1.1 hp1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
            hBM', hXS', hArrInit⟩))
  let stepΔ := 3161 * n + 838
  have hAfterAlloc : ∀ (accInit : ℕ) (Mut' : ℕ → Prop),
      (∀ a, Mut a → Mut' a) → s0.mem.length ≤ accInit →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 11).compile 0) (setLocalProg 0 7))
          (seqMini (whileMini (qbMulCond.compile 0)
              (seqMini (seqMini (qbMulBitValE.compile 0) (ifJzMini []
                  (seqMini (seqMini ((MiniExpr.bin .sub (.var 4) (.var 7) :
                        MiniExpr 11).compile 0) (setLocalProg 0 8))
                    (seqMini (seqMini (compileArgs 0
                            ([.var 3, .var 7, .var 8, .const 0, .var 4] : List (MiniExpr 11)))
                          (seqMini [⟨.call, qbCopyPadOff⟩] (setLocalProg 0 9)))
                      (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 6, .var 9,
                              .var 4, .const 0] : List (MiniExpr 11)))
                            (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 10)))
                        (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 0)
                          (setLocalProg 0 6)))))))
                (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).compile 0)
                  (setLocalProg 0 7))))
            (seqMini ((MiniExpr.var 6 : MiniExpr 11).compile 0) freeFrameProg)))
        cfg dataBits witBits
        (fun s => MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 11 s0
            (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accInit 0 0 0 0) vs cs (n + 20) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accInit (List.replicate n 0))
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 11)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBMulConstBEPost cfg orig.mem argsL s'.mem res)
        (n * n * 1750 + n * 3800 + 2050) := by
    intro accInit Mut' hSM hAccS0
    let St := fun accP bit cL sP nP Δ s =>
      MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 11 s0
        (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accP bit cL sP nP) vs cs Δ s
    have hSBit : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 11).compile 0) (setLocalProg 0 7))
        cfg dataBits witBits
        (fun s => St accInit 0 0 0 0 (n + 20) s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accInit (List.replicate n 0))
        (fun s => St accInit 0 0 0 0 (n + 32) s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accInit (List.replicate n 0)) 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 7) (e := .const 0) (envOf := readEnv fp 11) (Δ := n + 20)
          (fun s ⟨hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
            have hmc : (MiniExpr.const 0 : MiniExpr 11).memCost = 2 := rfl
            have hExp : n + 20 + 2 + 14 ≤ n * n * 3200 + n * 900 + 200 := by nlinarith only
            exact ⟨hf, h0W, by omega⟩)
          (fun s s' ⟨hf, hbm, hxa, haa⟩ hf' hfr => by
            have hev : (MiniExpr.const 0 : MiniExpr 11).eval cfg witBits s.mem
                (readEnv fp 11 s) = 0 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            have hupd : Function.update
                (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accInit 0 0 0 0) 7 0 =
                qbMulEnv bPtr gatesPtr maxGates xsPtr n c accInit 0 0 0 0 := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 11).memCost = 2 := rfl
            refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbm,
              arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa,
              arrOk_frameDisj hfr (fun j hj => by have := haa.1; omega) haa⟩))
    let curF := fun (bit : ℕ) => (List.range bit).foldl (qMulStep xs c) (qb, List.replicate n 0)
    let LoopInv : MiniState → Prop := fun s =>
      ∃ bit accPtr cL sP nP, bit ≤ n ∧ s0.mem.length ≤ accPtr ∧
        St accPtr bit cL sP nP (n + 32 + bit * stepΔ) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF bit).1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accPtr (curF bit).2
    let BodyPre : MiniState → Prop := fun s =>
      ∃ bit accPtr cL sP nP, bit < n ∧ s0.mem.length ≤ accPtr ∧
        St accPtr bit cL sP nP (n + 50 + bit * stepΔ) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF bit).1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accPtr (curF bit).2
    let LoopPost : MiniState → Prop := fun s =>
      ∃ accPtr cL sP nP, s0.mem.length ≤ accPtr ∧
        St accPtr n cL sP nP (n + 50 + n * stepΔ) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF n).1 ∧
        ArrOk cfg s.mem accPtr (curF n).2
    let Var : MiniState → ℕ := fun s => n - s.mem.getD (fp + 7) 0
    let ifBody := seqMini
      (seqMini ((MiniExpr.bin .sub (.var 4) (.var 7) : MiniExpr 11).compile 0)
        (setLocalProg 0 8))
      (seqMini (seqMini (compileArgs 0
              ([.var 3, .var 7, .var 8, .const 0, .var 4] : List (MiniExpr 11)))
            (seqMini [⟨.call, qbCopyPadOff⟩] (setLocalProg 0 9)))
        (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 6, .var 9, .var 4,
                .const 0] : List (MiniExpr 11)))
              (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 10)))
          (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 0) (setLocalProg 0 6))))
    let stepProg := seqMini (seqMini (qbMulBitValE.compile 0) (ifJzMini [] ifBody))
      (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).compile 0) (setLocalProg 0 7))
    have hBodyOk : MiniExecBlockOk lib stepProg cfg dataBits witBits
        BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => n * 1720 + 2000) := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨bit, accPtr, cL0, sP0, nP0, hbit, haccS0L, hf, hbm, hxa, haa⟩ hcont'
      have hVarSc : Var ms' = n - bit := by
        have hg := hf.1.2.2.2 ⟨7, by decide⟩
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
      let cur := curF bit
      let nxt := curF (bit + 1)
      have hNxtEq : nxt = qMulStep xs c cur bit := by
        dsimp only [nxt, cur, curF]; rw [List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      have hCurStats := qMulFold_stats xs c qb (List.range bit) (List.replicate n 0)
        (by simp [hxsL])
      rw [List.length_range, hxsL] at hCurStats
      let IfPost : MiniState → Prop := fun s =>
        ∃ acc' cL' sP' nP', s0.mem.length ≤ acc' ∧
          St acc' bit cL' sP' nP' (n + 848 + 3161 * n + bit * stepΔ) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem acc' nxt.2
      have hIf : MiniStateOk lib (seqMini (qbMulBitValE.compile 0) (ifJzMini [] ifBody))
          cfg dataBits witBits
          (fun s => St accPtr bit cL0 sP0 nP0 (n + 50 + bit * stepΔ) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accPtr cur.2)
          IfPost (n * 1715 + 1980) := by
        intro code_ hxt_
        refine (miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by have : qbMulBitValE.timeCost = 11 := rfl; rw [this]; omega)
          (miniStateOk_ifExpr (lib := lib) (bThen := []) (bElse := ifBody)
            (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 11)
            (P := fun s => St accPtr bit cL0 sP0 nP0 (n + 50 + bit * stepΔ) s ∧
              BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
              ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accPtr cur.2)
            (Q := IfPost) (BThen := 0) (BElse := n * 1715 + 1965)
            (fun _ => qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit cL0 sP0 nP0)
            qbMulBitValE vs cs
            (fun s ⟨hfL, _, _, _⟩ => by
              have := hfL.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
              have hmc : qbMulBitValE.memCost = 22 := rfl
              have hExp : n + 50 + bit * stepΔ + 22 + 12 ≤ n * n * 3200 + n * 900 + 200 := by
                have hst1 : (bit + 1) * stepΔ ≤ n * stepΔ := Nat.mul_le_mul_right _ hbit
                rw [Nat.add_mul, Nat.one_mul] at hst1
                dsimp only [stepΔ] at hst1 ⊢; nlinarith only [hst1]
              refine ⟨hfL.1, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, trivial,
                trivial⟩, h1W, trivial⟩, by omega⟩)
            (miniStateOk_mono (fun s ⟨sa, ⟨hfS, hbmS, hxaS, haaS⟩, hev0, hfs, hfr, hml⟩ => by
              have hev : qbMulBitValE.eval cfg witBits sa.mem
                  (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit cL0 sP0 nP0) =
                  if c.testBit bit then 1 else 0 := shr_and_one_eq_testBit c bit
              have hNotBit : ¬ c.testBit bit := by
                intro ht; rw [hev, if_pos ht] at hev0; exact one_ne_zero hev0
              have hNxtSkip : nxt = cur := by
                rw [hNxtEq]; dsimp only [qMulStep]; rw [if_neg hNotBit]
              have hmc : qbMulBitValE.memCost = 22 := rfl
              have hfL : St accPtr bit cL0 sP0 nP0 (n + 848 + 3161 * n + bit * stepΔ) s :=
                ⟨hfs, memFrame_false_to_mutFrame hfS.2.1 hfr, by have := hfS.2.2; omega⟩
              dsimp only [IfPost]
              rw [hNxtSkip]
              exact ⟨accPtr, cL0, sP0, nP0, haccS0L, hfL, builderMemOk_frameFalse hfr hbmS,
                arrOk_frameFalse hfr hxaS, arrOk_frameFalse hfr haaS⟩)
              (fun _ h => h) le_rfl miniStateOk_nil)
            (by
              have hBitPre : MiniStateOk lib ifBody cfg dataBits witBits
                  (fun s => c.testBit bit = true ∧
                    St accPtr bit cL0 sP0 nP0 (n + 72 + bit * stepΔ) s ∧
                    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
                    ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accPtr cur.2)
                  IfPost (n * 1715 + 1965) := by
                let InvE := fun aE cLE sPE nPE ΔE (curB : QCircuitBuilder) (curA : List ℕ)
                    (s : MiniState) =>
                  c.testBit bit = true ∧ s0.mem.length ≤ aE ∧
                  St aE bit cLE sPE nPE ΔE s ∧
                  BuilderMemOk cfg s.mem bPtr gatesPtr maxGates curB ∧
                  ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem aE curA
                have hSLen : MiniStateOk lib
                    (seqMini ((MiniExpr.bin .sub (.var 4) (.var 7) : MiniExpr 11).compile 0)
                      (setLocalProg 0 8)) cfg dataBits witBits
                    (InvE accPtr cL0 sP0 nP0 (n + 72 + bit * stepΔ) cur.1 cur.2)
                    (InvE accPtr (n - bit) sP0 nP0 (n + 100 + bit * stepΔ) cur.1 cur.2) 14 :=
                  miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
                    (mutStateOk_setVar (i := 8) (e := .bin .sub (.var 4) (.var 7))
                      (envOf := readEnv fp 11) (Δ := n + 72 + bit * stepΔ)
                      (fun s ⟨_, _, hfL, _⟩ => by
                        rw [miniFrameOk_readEnv_eq hfL.1]
                        have := hfL.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
                        have hmc : (MiniExpr.bin .sub (.var 4) (.var 7) : MiniExpr 11).memCost =
                            18 := rfl
                        have hExp : n + 72 + bit * stepΔ + 32 ≤
                            n * n * 3200 + n * 900 + 200 := by
                          have hst1 : (bit + 1) * stepΔ ≤ n * stepΔ :=
                            Nat.mul_le_mul_right _ hbit
                          rw [Nat.add_mul, Nat.one_mul] at hst1
                          dsimp only [stepΔ] at hst1 ⊢; nlinarith only [hst1]
                        exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, trivial, by
                          try dsimp only [MiniBinSafe, MiniExpr.eval, qbMulEnv]
                          try omega⟩, by omega⟩)
                      (fun s s' ⟨hbt, ha0, hfL, hbmL, hxaL, haaL⟩ hf' hfr => by
                        have hev : (MiniExpr.bin .sub (.var 4) (.var 7) : MiniExpr 11).eval cfg
                            witBits s.mem (readEnv fp 11 s) = n - bit := by
                          rw [miniFrameOk_readEnv_eq hfL.1]; rfl
                        have hupd : Function.update
                            (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit cL0 sP0 nP0)
                            8 (n - bit) =
                            qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit (n - bit)
                              sP0 nP0 := by funext j; fin_cases j <;> rfl
                        rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
                        have hmc : (MiniExpr.bin .sub (.var 4) (.var 7) : MiniExpr 11).memCost =
                            18 := rfl
                        refine ⟨hbt, ha0, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                          builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1)
                            hbmL,
                          arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                          arrOk_frameDisj hfr (fun j hj => by omega) haaL⟩))
                let shifted := xs.drop bit ++ List.replicate (min bit n) 0
                have hShLen : shifted.length = n := by dsimp only [shifted]; simp [hxsL]; omega
                have hShEq : qbCopyPadSpec ((xs.drop bit).take (n - bit)) 0 n = shifted := by
                  have ht : (xs.drop bit).take (n - bit) = xs.drop bit :=
                    List.take_of_length_le (by simp [hxsL])
                  rw [ht]
                  dsimp only [qbCopyPadSpec, shifted]
                  simp only [List.replicate_zero, List.nil_append, List.length_drop, hxsL]
                  have hm : min bit n = bit := Nat.min_eq_left (by omega)
                  rw [hm, show n - 0 - (n - bit) = bit by omega]
                have hCCopy : MiniStateOk lib
                    (seqMini (compileArgs 0
                        ([.var 3, .var 7, .var 8, .const 0, .var 4] : List (MiniExpr 11)))
                      (seqMini [⟨.call, qbCopyPadOff⟩] (setLocalProg 0 9)))
                    cfg dataBits witBits
                    (InvE accPtr (n - bit) sP0 nP0 (n + 100 + bit * stepΔ) cur.1 cur.2)
                    (fun s => ∃ shP, s0.mem.length ≤ shP ∧
                      InvE accPtr (n - bit) shP nP0 (n + 111 * n + 440 + bit * stepΔ)
                        cur.1 cur.2 s ∧ ArrOk cfg s.mem shP shifted)
                    (n * 65 + 160) :=
                  qb_callCopyPad hCopy (iOut := 9) (srcE := .var 3) (startE := .var 7)
                    (copyE := .var 8) (padE := .const 0) (dstE := .var 4)
                    (envOf := readEnv fp 11) (Δ := n + 100 + bit * stepΔ)
                    (maxCopy := n) (maxDst := n)
                    (by simp [argsMemCost, MiniExpr.memCost])
                    (by simp [argsTimeCost, MiniExpr.timeCost])
                    (fun s ⟨_, _, hfL, _, hxaL, _⟩ => by
                      rw [miniFrameOk_readEnv_eq hfL.1]
                      have := hfL.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
                      have hExp : n + 100 + bit * stepΔ + n + n * 110 + 350 ≤
                          n * n * 3200 + n * 900 + 200 := by
                        have hst1 : (bit + 1) * stepΔ ≤ n * stepΔ :=
                          Nat.mul_le_mul_right _ hbit
                        rw [Nat.add_mul, Nat.one_mul] at hst1
                        dsimp only [stepΔ] at hst1 ⊢; nlinarith only [hst1]
                      have hnW : n < 2 ^ cfg.W := by have := hxsOrig.2.1; omega
                      have hxsW : xsPtr + bit + (n - bit) < 2 ^ cfg.W := by
                        have := hxsOrig.2.1; omega
                      dsimp only [MiniExpr.eval, qbMulEnv]
                      refine ⟨hfL, trivial, trivial, trivial, h0W, trivial, by omega, by omega,
                        le_rfl, hnW, hxsW, fun j hj => ?_, by omega⟩
                      have h1 := hxaL.2.2 (bit + j) (by rw [hxsL]; omega)
                      refine ⟨by have := hxaL.1; rw [hxsL] at this; omega,
                        by rw [show xsPtr + bit + j = xsPtr + (bit + j) by omega]; exact h1.1,
                        by rw [show xsPtr + bit + j = xsPtr + (bit + j) by omega, h1.2.1]
                           exact h1.2.2⟩)
                    (fun s s' shPtr ⟨hbt, ha0, hfL, hbmL, hxaL, haaL⟩ hf' hfr ho hfn => by
                      have hevSrc : (MiniExpr.var 3 : MiniExpr 11).eval cfg witBits s.mem
                          (readEnv fp 11 s) = xsPtr := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
                      have hevSt : (MiniExpr.var 7 : MiniExpr 11).eval cfg witBits s.mem
                          (readEnv fp 11 s) = bit := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
                      have hevCp : (MiniExpr.var 8 : MiniExpr 11).eval cfg witBits s.mem
                          (readEnv fp 11 s) = n - bit := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
                      have hevPd : (MiniExpr.const 0 : MiniExpr 11).eval cfg witBits s.mem
                          (readEnv fp 11 s) = 0 := rfl
                      have hevDs : (MiniExpr.var 4 : MiniExpr 11).eval cfg witBits s.mem
                          (readEnv fp 11 s) = n := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
                      rw [hevSrc, hevSt, hevCp, hevPd, hevDs] at hfn
                      have hSubL : ((xs.drop bit).take (n - bit)).length = n - bit := by
                        simp [List.length_take, hxsL]; try omega
                      have hSubArr : ArrOk cfg s.mem (xsPtr + bit)
                          ((xs.drop bit).take (n - bit)) :=
                        arrOk_subrange (by rw [hxsL]; omega) hxaL
                      have harrSh := hfn _ hSubL hSubArr
                      rw [hShEq] at harrSh
                      have hupd : Function.update (readEnv fp 11 s) 9 shPtr =
                          qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit (n - bit)
                            shPtr nP0 := by
                              rw [miniFrameOk_readEnv_eq hfL.1];
                              funext j;
                              fin_cases j <;> rfl
                      rw [hupd] at hf'
                      have hExp : n + 100 + bit * stepΔ + n + n * 110 + 340 =
                          n + 111 * n + 440 + bit * stepΔ := by ring
                      refine ⟨shPtr, le_trans hfL.2.1.1 ho,
                        ⟨hbt, ha0, ⟨hf'.1, hf'.2.1,
                          by have := hf'.2.2; rw [hExp] at this; exact this⟩,
                          builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1)
                            hbmL,
                          arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                          arrOk_frameDisj hfr (fun j hj => by omega) haaL⟩, harrSh⟩)
                have hCAdd : MiniStateOk lib
                    (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 6, .var 9, .var 4,
                          .const 0] : List (MiniExpr 11)))
                      (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 10)))
                    cfg dataBits witBits
                    (fun s => ∃ shP, s0.mem.length ≤ shP ∧
                      InvE accPtr (n - bit) shP nP0 (n + 111 * n + 440 + bit * stepΔ)
                        cur.1 cur.2 s ∧ ArrOk cfg s.mem shP shifted)
                    (fun s => ∃ shP nxtP, s0.mem.length ≤ nxtP ∧
                      c.testBit bit = true ∧ s0.mem.length ≤ accPtr ∧
                      St accPtr bit (n - bit) shP nxtP (n + 3161 * n + 830 + bit * stepΔ) s ∧
                      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
                      ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem nxtP nxt.2)
                    (n * 1650 + 1780) :=
                  by
                    intro c2 he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨shPtr, hshS0, hInvS⟩ hcont2
                    exact (qb_callAddVecCIn hAdd (iOut := 10) (bReg := 0) (gReg := 1) (mReg := 2)
                      (xsE := .var 6) (ysE := .var 9) (nE := .var 4) (cInE := .const 0)
                      (P := fun s =>
                        InvE accPtr (n - bit) shPtr nP0 (n + 111 * n + 440 + bit * stepΔ)
                          cur.1 cur.2 s ∧ ArrOk cfg s.mem shPtr shifted)
                      (Q := fun s => ∃ shP nxtP, s0.mem.length ≤ nxtP ∧
                        c.testBit bit = true ∧ s0.mem.length ≤ accPtr ∧
                        St accPtr bit (n - bit) shP nxtP
                          (n + 3161 * n + 830 + bit * stepΔ) s ∧
                        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
                        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem nxtP nxt.2)
                      (envOf := readEnv fp 11) (Δ := n + 111 * n + 440 + bit * stepΔ)
                      (maxLen := n)
                      (by simp [argsMemCost, MiniExpr.memCost])
                      (by simp [argsTimeCost, MiniExpr.timeCost])
                      (fun s ⟨⟨hbt, ha0, hfL, hbmL, _, haaL⟩, hsaL⟩ => by
                        refine ⟨cur.1, cur.2, shifted, ?_⟩
                        rw [miniFrameOk_readEnv_eq hfL.1]
                        have := hfL.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
                        have hExp : n + 111 * n + 440 + bit * stepΔ + n * 3050 + 400 ≤
                            n * n * 3200 + n * 900 + 200 := by
                          have hst1 : (bit + 1) * stepΔ ≤ n * stepΔ :=
                            Nat.mul_le_mul_right _ hbit
                          rw [Nat.add_mul, Nat.one_mul] at hst1
                          dsimp only [stepΔ] at hst1 ⊢; nlinarith only [hst1]
                        have haD : ∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (accPtr + j) :=
                          fun j hj hbmA => by
                            have hlt := builderMemOk_mut_lt hqb0 hbmA; omega
                        have hsD : ∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (shPtr + j) :=
                          fun j hj hbmA => by
                            have hlt := builderMemOk_mut_lt hqb0 hbmA; omega
                        have hgl : cur.1.gates.length + 7 * n ≤ maxGates := by
                          have hmul : 7 * n * bit + 7 * n ≤ 7 * n * n := by
                            rw [← Nat.mul_add_one]
                            exact Nat.mul_le_mul_left (7 * n) hbit
                          have h0 := hCurStats.1
                          linarith only [h0, hmul, hngLt]
                        have hnw : cur.1.nextWire + 7 * n < 2 ^ cfg.W := by
                          have hmul : 7 * n * bit + 7 * n ≤ 7 * n * n := by
                            rw [← Nat.mul_add_one]
                            exact Nat.mul_le_mul_left (7 * n) hbit
                          have h0 := hCurStats.2.1
                          linarith only [h0, hmul, hnwW]
                        exact ⟨hfL, trivial, trivial, trivial, h0W, le_rfl, h0W, hCurStats.2.2,
                          hShLen, haaL, hsaL, haD, hsD, hbmL, hgl, hnw, hBM_mut' Mut' hSM,
                          by omega⟩)
                      (fun s s' nxtP qbL aL sL ⟨⟨hbt, ha0, hfL, hbmL, hxaL, haaL⟩, hsaL⟩
                          halL hslL halA hslA hbmQ hf' hfr ho harr' hbm' => by
                        rw [miniFrameOk_readEnv_eq hfL.1] at halL hslL halA hslA hbmQ hf' hfr hbm'
                        dsimp only [MiniExpr.eval, qbMulEnv] at halL hslL halA hslA
                        dsimp only [MiniExpr.eval, qbMulEnv] at hbmQ hf' harr' hbm'
                        have hqbEq : qbL = cur.1 := builderMemOk_unique hbmQ hbmL
                        have haEq : aL = cur.2 := List.ext_getElem
                          (halL.trans hCurStats.2.2.symm) fun j hj1 hj2 =>
                            (halA.2.2 j hj1).2.1.symm.trans (haaL.2.2 j hj2).2.1
                        have hsEq : sL = shifted := List.ext_getElem
                          (hslL.trans hShLen.symm) fun j hj1 hj2 =>
                            (hslA.2.2 j hj1).2.1.symm.trans (hsaL.2.2 j hj2).2.1
                        subst hqbEq haEq hsEq
                        have hEqNxt : qAddVecCInBE cur.1 cur.2 shifted 0 = nxt := by
                          rw [qAddVecCInBE_zero, hNxtEq]
                          dsimp only [qMulStep]; rw [if_pos hbt]; dsimp only [shifted]; rw [hxsL]
                        change ArrOk cfg s'.mem nxtP (qAddVecCInBE cur.1 cur.2 shifted 0).2 at harr'
                        change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
                          (qAddVecCInBE cur.1 cur.2 shifted 0).1 at hbm'
                        rw [hEqNxt] at harr' hbm'
                        have hupd : Function.update
                            (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit (n - bit)
                              shPtr nP0) 10 nxtP =
                            qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit (n - bit)
                              shPtr nxtP := by
                          funext j; fin_cases j <;> rfl
                        rw [hupd] at hf'
                        have hExp : n + 111 * n + 440 + bit * stepΔ + n * 3050 + 390 =
                            n + 3161 * n + 830 + bit * stepΔ := by ring
                        refine ⟨shPtr, nxtP, le_trans hfL.2.1.1 ho, hbt, ha0,
                          ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩,
                          hbm',
                          arrOk_frameDisj hfr (fun j hj => by
                            rintro (hbmA | hfpA)
                            · exact hxsD j (by rw [← hxsL]; exact hj) hbmA
                            · have := hxsOrig.1; omega) hxaL,
                          harr'⟩))
                      he2 hc2 hr2 hl2 hp2 hInvS hcont2
                have hMvAcc : MiniStateOk lib
                    (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 0) (setLocalProg 0 6))
                    cfg dataBits witBits
                    (fun s => ∃ shP nxtP, s0.mem.length ≤ nxtP ∧
                      c.testBit bit = true ∧ s0.mem.length ≤ accPtr ∧
                      St accPtr bit (n - bit) shP nxtP (n + 3161 * n + 830 + bit * stepΔ) s ∧
                      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
                      ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem nxtP nxt.2)
                    IfPost 9 :=
                  by
                    intro c2 he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨shP, nxtP, hnxS0, hInvE⟩ hcont2
                    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
                      (mutStateOk_setVar (i := 6) (e := .var 10) (envOf := readEnv fp 11)
                        (P := fun s => c.testBit bit = true ∧ s0.mem.length ≤ accPtr ∧
                          St accPtr bit (n - bit) shP nxtP
                            (n + 3161 * n + 830 + bit * stepΔ) s ∧
                          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
                          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem nxtP nxt.2)
                        (Q := IfPost)
                        (Δ := n + 3161 * n + 830 + bit * stepΔ)
                        (fun s ⟨_, _, hfL, _⟩ => by
                          rw [miniFrameOk_readEnv_eq hfL.1]
                          have := hfL.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
                          have hmc : (MiniExpr.var 10 : MiniExpr 11).memCost = 8 := rfl
                          have hExp : n + 3161 * n + 830 + bit * stepΔ + 22 ≤
                              n * n * 3200 + n * 900 + 200 := by
                            have hst1 : (bit + 1) * stepΔ ≤ n * stepΔ :=
                              Nat.mul_le_mul_right _ hbit
                            rw [Nat.add_mul, Nat.one_mul] at hst1
                            dsimp only [stepΔ] at hst1 ⊢; nlinarith only [hst1]
                          exact ⟨hfL, trivial, by omega⟩)
                        (fun s s' ⟨_, _, hfL, hbmL, hxaL, hnaL⟩ hf' hfr => by
                          have hev : (MiniExpr.var 10 : MiniExpr 11).eval cfg witBits s.mem
                              (readEnv fp 11 s) = nxtP := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
                          have hupd : Function.update (readEnv fp 11 s) 6 nxtP =
                              qbMulEnv bPtr gatesPtr maxGates xsPtr n c nxtP bit (n - bit)
                                shP nxtP := by
                                  rw [miniFrameOk_readEnv_eq hfL.1];
                                  funext j;
                                  fin_cases j <;> rfl
                          rw [hev, hupd] at hf'
                          have hmc : (MiniExpr.var 10 : MiniExpr 11).memCost = 8 := rfl
                          have hExp : n + 3161 * n + 830 + bit * stepΔ + 8 + 10 =
                              n + 848 + 3161 * n + bit * stepΔ := by ring
                          exact ⟨nxtP, n - bit, shP, nxtP, hnxS0,
                            ⟨hf'.1, hf'.2.1, by
                              have hml := hf'.2.2; rw [hmc, hExp] at hml; exact hml⟩,
                            builderMemOk_frameDisj hfr (fun a ha => by
                              rw [miniFrameOk_readEnv_eq hfL.1] at *
                              exact (hBM_mut' Mut' hSM a ha).2.1) hbmL,
                            arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                            arrOk_frameDisj hfr (fun j hj => by omega) hnaL⟩)))
                      he2 hc2 hr2 hl2 hp2 hInvE hcont2
                exact fun {code_} hxt_ => miniStateOk_mono
                  (P := InvE accPtr cL0 sP0 nP0 (n + 72 + bit * stepΔ) cur.1 cur.2)
                  (P' := fun s => c.testBit bit = true ∧
                    St accPtr bit cL0 sP0 nP0 (n + 72 + bit * stepΔ) s ∧
                    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
                    ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem accPtr cur.2)
                  (Q := IfPost) (Q' := IfPost)
                  (c := 14 + (n * 65 + 160 + (n * 1650 + 1780 + 9)))
                  (c' := n * 1715 + 1965)
                  (fun _ ⟨hbt, hSt, hB, hX, hA⟩ => ⟨hbt, haccS0L, hSt, hB, hX, hA⟩)
                  (fun _ h => h) (by omega)
                  (miniStateOk_seq hSLen (miniStateOk_seq hCCopy
                    (miniStateOk_seq hCAdd hMvAcc))) hxt_
              intro code_ hxt_
              exact (miniStateOk_mono
                (P' := fun s => ∃ sa,
                  (St accPtr bit cL0 sP0 nP0 (n + 50 + bit * stepΔ) sa ∧
                    BuilderMemOk cfg sa.mem bPtr gatesPtr maxGates cur.1 ∧
                    ArrOk cfg sa.mem xsPtr xs ∧ ArrOk cfg sa.mem accPtr cur.2) ∧
                  qbMulBitValE.eval cfg witBits sa.mem
                    (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit cL0 sP0 nP0) ≠ 0 ∧
                  MiniFrameOk cfg Mut' dataBits witBits s fp 11
                    (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit cL0 sP0 nP0) [] vs cs ∧
                  MemFrame cfg.M (fun _ => False) sa s ∧
                  s.mem.length ≤ sa.mem.length + qbMulBitValE.memCost)
                (fun s h => by
                  rcases h with ⟨sa, ⟨hfS, hbmS, hxaS, haaS⟩, hevnz, hfs, hfr, hml⟩
                  have hev : qbMulBitValE.eval cfg witBits sa.mem
                      (qbMulEnv bPtr gatesPtr maxGates xsPtr n c accPtr bit cL0 sP0 nP0) =
                      if c.testBit bit then 1 else 0 := shr_and_one_eq_testBit c bit
                  have hBit : c.testBit bit = true := by
                    by_contra hnb
                    have hbf : c.testBit bit = false := Bool.eq_false_iff.mpr hnb
                    rw [hev, hbf] at hevnz; exact hevnz rfl
                  have hmc : qbMulBitValE.memCost = 22 := rfl
                  exact ⟨hBit, ⟨hfs, memFrame_false_to_mutFrame hfS.2.1 hfr,
                    by have := hfS.2.2; omega⟩, builderMemOk_frameFalse hfr hbmS,
                    arrOk_frameFalse hfr hxaS, arrOk_frameFalse hfr haaS⟩)
                (fun _ h => h) le_rfl hBitPre) hxt_)
            (fun _ hip => by
              rcases hip with ⟨_, _, _, _, _, hfL, _, _, _⟩
              have hml := hfL.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
              have hbl : bit + 1 ≤ n := hbit
              have hst : bit * stepΔ ≤ (n - 1) * stepΔ := Nat.mul_le_mul_right _ (by omega)
              have hExp : n + 848 + 3161 * n + bit * stepΔ + 4 ≤
                  n * n * 3200 + n * 900 + 200 := by
                dsimp only [stepΔ] at hst ⊢
                nlinarith only [hst, hbl, Nat.zero_le (n * n), Nat.zero_le n]
              exact ⟨hfL.1.1.hLen, by linarith only [hml, hs0Max, hExp]⟩)
            (fun _ p ⟨a', cL', sP', nP', ha', hfL, hbm', hxa', haa'⟩ =>
              ⟨a', cL', sP', nP', ha', mutFrameInv_with_pc p hfL, hbm', hxa', haa'⟩))) hxt_
      have hInc : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).compile 0)
            (setLocalProg 0 7)) cfg dataBits witBits IfPost
          (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
        by
          intro c2 he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨acc', cL', sP', nP', haccS0', hfL, hbm',
            hxa', haa'⟩ hcont2
          exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
            (mutStateOk_setVar (i := 7) (e := .bin .add (.var 7) (.const 1))
              (envOf := readEnv fp 11) (Δ := n + 848 + 3161 * n + bit * stepΔ)
              (P := fun s => St acc' bit cL' sP' nP' (n + 848 + 3161 * n + bit * stepΔ) s ∧
                BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
                ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem acc' nxt.2)
              (fun s ⟨hfL0, _, _, _⟩ => by
                have hml := hfL0.2.2
                rw [miniFrameOk_readEnv_eq hfL0.1]
                dsimp only [qbMulConstBodyMem] at hs0Max
                have hmc : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).memCost = 12 := rfl
                have hst1 : (bit + 1) * stepΔ ≤ n * stepΔ := Nat.mul_le_mul_right _ hbit
                rw [Nat.add_mul, Nat.one_mul] at hst1
                have hExp : n + 848 + 3161 * n + bit * stepΔ + 26 ≤
                    n * n * 3200 + n * 900 + 200 := by
                  dsimp only [stepΔ] at hst1 ⊢
                  nlinarith only [hst1, Nat.zero_le (n * n), Nat.zero_le n]
                have hidxW : bit + 1 < 2 ^ cfg.W := by have := hxsOrig.2.1; omega
                have h7Eq : (qbMulEnv bPtr gatesPtr maxGates xsPtr n c acc' bit cL' sP' nP') 7 =
                    bit := rfl
                exact ⟨hfL0, ⟨by simp [isMiniBinOp], trivial, h1W, by
                  dsimp only [MiniBinSafe, MiniExpr.eval]; rw [h7Eq]; exact hidxW⟩,
                  by rw [hmc]; linarith only [hml, hs0Max, hExp]⟩)
              (fun s s' ⟨hfL0, hbm_s, hxa_s, haa_s⟩ hf' hfr => by
                have hev : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).eval cfg witBits
                    s.mem (readEnv fp 11 s) = bit + 1 := by rw [miniFrameOk_readEnv_eq hfL0.1]; rfl
                have hupd : Function.update (readEnv fp 11 s) 7 (bit + 1) =
                    qbMulEnv bPtr gatesPtr maxGates xsPtr n c acc' (bit + 1) cL' sP' nP' := by
                  rw [miniFrameOk_readEnv_eq hfL0.1]; funext j; fin_cases j <;> rfl
                rw [hev, hupd] at hf'
                have hmc : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).memCost = 12 := rfl
                have hExp : n + 848 + 3161 * n + bit * stepΔ + 12 + 10 =
                    n + 32 + (bit + 1) * stepΔ := by dsimp only [stepΔ]; ring
                have hVarS' : Var s' = n - (bit + 1) := by
                  have hg := hf'.1.2.2.2 ⟨7, by decide⟩
                  simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
                dsimp only [nxt] at hbm_s haa_s
                refine ⟨⟨bit + 1, acc', cL', sP', nP', hbit, haccS0',
                  ⟨hf'.1, hf'.2.1, by
                    have hml := hf'.2.2; rw [hmc, hExp] at hml; exact hml⟩,
                  builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbm_s,
                  arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa_s,
                  arrOk_frameDisj hfr (fun j hj => by omega) haa_s⟩,
                  by rw [hVarS', hVarSc]; omega⟩)))
            he2 hc2 hr2 hl2 hp2 ⟨hfL, hbm', hxa', haa'⟩ hcont2
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
        (miniStateOk_seq hIf hInc)) he' hc' hrel' hlen' hpc' ⟨hf, hbm, hxa, haa⟩ hcont'
    have hLoop : MiniStateOk lib (whileMini (qbMulCond.compile 0) stepProg)
        cfg dataBits witBits LoopInv LoopPost ((n + 1) * (n * 1720 + 2020)) :=
      have hTs : 9 + (n * 1720 + 2000) + 2 ≤ n * 1720 + 2020 := by omega
      miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
        (fun s _ => by
          have hcT : qbMulCond.timeCost = 9 := rfl
          have hSub : Var s ≤ n := Nat.sub_le _ _
          rw [hcT]; exact Nat.mul_le_mul (Nat.add_le_add_right hSub 1) hTs)
        (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 11) qbMulCond
          (n * 1720 + 2000) vs cs
          (fun s hi => by
            rcases hi with ⟨bit, _, _, _, _, hle, _, hf, _, _, _⟩
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
            have hcM : qbMulCond.memCost = 18 := rfl
            have hExp : n + 32 + bit * stepΔ + 18 + 12 ≤ n * n * 3200 + n * 900 + 200 := by
              have hst : bit * stepΔ ≤ n * stepΔ := Nat.mul_le_mul_right _ hle
              dsimp only [stepΔ] at hst ⊢; nlinarith only [hst]
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
          hBodyOk
          (fun s s1 ⟨bit, accP, cL, sP, nP, hle, haccS0, hf, hbm, _, haa⟩ hfr _ hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hEq : bit = n := by
              change (if bit < n then 1 else 0) = 0 at hev0
              by_contra hne; rw [if_pos (by omega)] at hev0; omega
            subst bit
            have hcM : qbMulCond.memCost = 18 := rfl
            exact ⟨accP, cL, sP, nP, haccS0,
              ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩,
              builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr haa⟩)
          (fun s s1 ⟨bit, accP, cL, sP, nP, hle, haccS0, hf, hbm, hxa, haa⟩ hfr _ hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hLt : bit < n := by
              change (if bit < n then 1 else 0) ≠ 0 at hevnz
              by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
            have hcM : qbMulCond.memCost = 18 := rfl
            have hVs : Var s = n - bit := by
              have hg := hf.1.2.2.2 ⟨7, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            have hVs1 : Var s1 = n - bit := by
              have hg := hfs.2.2.2 ⟨7, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            exact ⟨⟨bit, accP, cL, sP, nP, hLt, haccS0,
              ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩,
              builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hxa,
              arrOk_frameFalse hfr haa⟩, by omega⟩)
          (fun _ s' _ hi => by
            rcases hi with ⟨bit', _, _, _, _, hle', _, hf', _, _, _⟩
            have := hf'.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
            have hExp : n + 32 + bit' * stepΔ + 4 ≤ n * n * 3200 + n * 900 + 200 := by
              have hst : bit' * stepΔ ≤ n * stepΔ := Nat.mul_le_mul_right _ hle'
              dsimp only [stepΔ] at hst ⊢; nlinarith only [hst]
            exact ⟨hf'.1.1.hLen, by omega⟩)
          (fun _ p ⟨bit, a, b0, c0, d0, hlt, ha0, hf, hbm, hxa, haa⟩ =>
            ⟨bit, a, b0, c0, d0, hlt, ha0, mutFrameInv_with_pc p hf, hbm, hxa, haa⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨bit, a, b0, c0, d0, hle, ha0, hf, hbm, hxa, haa⟩ =>
            ⟨bit, a, b0, c0, d0, hle, ha0, mutFrameInv_with_pc p hf, hbm, hxa, haa⟩)
          (fun _ p ⟨a, b0, c0, d0, ha0, hf, hbm, haa⟩ =>
            ⟨a, b0, c0, d0, ha0, mutFrameInv_with_pc p hf, hbm, haa⟩)
          (fun _ hbp => by
            rcases hbp with ⟨bit, _, _, _, _, hlt, _, hf, _, _, _⟩
            have hg := hf.1.2.2.2 ⟨7, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
            exact Nat.sub_pos_of_lt hlt))
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 6 : MiniExpr 11).compile 0) freeFrameProg)
        cfg dataBits witBits LoopPost
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 11)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBMulConstBEPost cfg orig.mem argsL s'.mem res) 6 := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨accP, cL, sP, nP, haccS0, hlp⟩ hcont'
      have hR : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
        mutStateOk_returnExpr_shrink (lib := lib) hSM hMutB
        (P := fun s => St accP n cL sP nP (n + 50 + n * stepΔ) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF n).1 ∧
          ArrOk cfg s.mem accP (curF n).2)
        (e := (.var 6 : MiniExpr 11)) (envOf := readEnv fp 11) (Δ := n + 50 + n * stepΔ)
        (PostMem := fun _ a m' r' => QBMulConstBEPost cfg orig.mem a m' r') (args := argsL)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hml := hf.2.2; dsimp only [qbMulConstBodyMem] at hs0Max
          have hmc : (MiniExpr.var 6 : MiniExpr 11).memCost = 8 := rfl
          have hExp : n + 50 + n * stepΔ + 8 + 12 ≤ n * n * 3200 + n * 900 + 200 := by
            dsimp only [stepΔ]
            have hEq : n * (3161 * n + 838) = 3161 * (n * n) + 838 * n := by ring
            have h0 := Nat.zero_le (n * n)
            omega
          exact ⟨hf, trivial, by linarith only [hml, hs0Max, hmc, hExp]⟩)
        (fun s s' ⟨hf, hbm, haa⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 6 : MiniExpr 11).eval cfg witBits s.mem (readEnv fp 11 s) =
              accP := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, xsPtr, n, c, accP, rfl, rfl,
            le_trans hfrOrig.1 haccS0, fun qb1 xs1 hxl hxa hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          have hxsEq : xs1 = xs := List.ext_getElem (hxl.trans hxsL.symm) fun j hj1 hj2 =>
            (hxa.2.2 j hj1).2.1.symm.trans (hxsOrig.2.2 j hj2).2.1
          rw [hqbEq, hxsEq]
          have hMulEq : curF n = qBuildMulConstBE qb xs c := by
            dsimp only [curF, qBuildMulConstBE]; rw [hxsL]
            congr 1; funext acc bit
            dsimp only [qMulStep]; rw [hxsL]
          rw [← hMulEq]
          exact ⟨arrOk_frameFalse hfrSelf haa, builderMemOk_frameFalse hfrSelf hbm⟩)
      exact (miniStateOk_mono (fun _ h => h)
        (fun s' ⟨res, hok, hfr, hml, hpost⟩ => by
          have hmc : (MiniExpr.var 6 : MiniExpr 11).memCost = 8 := rfl
          have hExp : n + 50 + n * stepΔ + 8 + 4 ≤ n * n * 3200 + n * 900 + 200 := by
            dsimp only [stepΔ]
            have hEq : n * (3161 * n + 838) = 3161 * (n * n) + 838 * n := by ring
            have h0 := Nat.zero_le (n * n)
            omega
          exact ⟨res, hok, hfr, by
            dsimp only [bodyMem, argsL, qbMulConstBodyMem, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            omega, hpost⟩)
        (by decide) hR) he' hc' hrel' hlen' hpc' hlp hcont'
    intro code_ hxt_
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by have : 6 + (n + 1) * (n * 1720 + 2020) + 6 ≤ n * n * 1750 + n * 3800 + 2050 := by
            have hEq : (n + 1) * (n * 1720 + 2020) = 1720 * (n * n) + 3740 * n + 2020 := by ring
            have h0 := Nat.zero_le (n * n)
            omega
          exact this)
      (miniStateOk_seq hSBit (miniStateOk_seq
        (miniStateOk_mono (fun _ ⟨hf, hbm, hxa, haa⟩ => by
          exact ⟨0, accInit, 0, 0, 0, Nat.zero_le _, hAccS0, by simpa using hf, hbm, hxa, haa⟩)
          (fun _ h => h) le_rfl hLoop)
        hRet)) hxt_
  have hBodyAll : MiniStateOk lib (qbMulBody qbCopyPadOff qbAddVecOff) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 11 s0
          (qbMulEnv bPtr gatesPtr maxGates xsPtr n c 0 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧ ArrOk cfg s.mem xsPtr xs)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 11)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBMulConstBEPost cfg orig.mem argsL s'.mem res)
      (bodyTime argsL) := by
    have hBudT : 10 + (n * n * 1750 + n * 3800 + 2050) ≤ bodyTime argsL := by
      dsimp only [bodyTime, qbMulConstBodyTime, argsL, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; nlinarith only
    intro code_ hxt_
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h) hBudT
      (miniStateOk_seq hAl (fun {c2} he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨aI, M', hS, hS0, hRest⟩
          hcont2 =>
        hAfterAlloc aI M' hS hS0 he2 hc2 hr2 hl2 hp2 hRest hcont2)) hxt_
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hxs0⟩ hcont

theorem qb_callMulConst {lib : List MiniInstr}
    {qbCopyPadOff qbAddVecOff qbMulConstOff : ℕ} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hMulC : MiniMutSubSpec (qbMulConstBECode qbCopyPadOff qbAddVecOff) lib qbMulConstOff
      cfg dataBits witBits builderMutOf (QBMulConstBEPre cfg) (QBMulConstBEPost cfg)
      (fun a => qbMulConstMem (a.getD 4 0)) (fun a => qbMulConstTime (a.getD 4 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {xsE nE cE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxLen : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg, xsE, nE, cE] ≤ 48)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg, xsE, nE, cE] ≤ 24)
    (hP : ∀ s, P s → ∃ qb xs,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      let c := cE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      xsE.safe cfg witBits s.mem env ∧ nE.safe cfg witBits s.mem env ∧
      cE.safe cfg witBits s.mem env ∧
      n ≤ maxLen ∧ c < 2 ^ cfg.W ∧ xs.length = n ∧
      ArrOk cfg s.mem xsPtr xs ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 7 * n * n ≤ maxGates ∧ qb.nextWire + 7 * n * n < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxLen * maxLen * 3200 + maxLen * 900 + 380 ≤ cfg.maxMem)
    (hQ : ∀ s s' outPtr qb xs, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      let c := cE.eval cfg witBits s.mem env
      xs.length = n →
      ArrOk cfg s.mem xsPtr xs →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', outWs) := qBuildMulConstBE qb xs c
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut outPtr)
        vs cs (Δ + maxLen * maxLen * 3200 + maxLen * 900 + 365) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      s.mem.length ≤ outPtr →
      ArrOk cfg s'.mem outPtr outWs →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg, xsE, nE, cE])
        (seqMini [⟨.call, qbMulConstOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxLen * maxLen * 1750 + maxLen * 3800 + 2180) := by
  let argEs : List (MiniExpr K) := [.var bReg, .var gReg, .var mReg, xsE, nE, cE]
  have hAM : argsMemCost argEs ≤ 48 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 24 := hArgsTime
  have hTm :
      argsTimeCost argEs + (maxLen * maxLen * 1750 + maxLen * 3800 + 2145) + 7 ≤
        maxLen * maxLen * 1750 + maxLen * 3800 + 2180 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hMulC (fun _ _ _ hfr => qbMulConstBEPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbMulConstBEPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbMulConstBEPost_frame h01)
    (fun _ _ _ _ _ _ hfp0 hdisj hfr => qbMulConstBEPost_set hfp0 hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxLen * maxLen * 3200 + maxLen * 900 + 305)
    (maxTime := maxLen * maxLen * 1750 + maxLen * 3800 + 2145)
    (fun s hs => by
      obtain ⟨qb, xs, hf, hxs, hns, hcs, hle, hcW, hxl, hxa, hxd, hqb,
        hng, hnw, hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            nE.eval cfg witBits s.mem (envOf s), cE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hxs, hns, hcs]
      refine ⟨hf, hSafe, fun a ha => ?_,
        ⟨_, _, _, _, _, _, qb, xs, hEv, hcW, hxl, hxa, hxd, hqb, hng, hnw⟩,
        by
          have hsq : nE.eval cfg witBits s.mem (envOf s) *
              nE.eval cfg witBits s.mem (envOf s) ≤ maxLen * maxLen :=
            Nat.mul_le_mul hle hle
          rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, qbMulConstMem, qbMulConstBodyMem]
          nlinarith only [hle, hsq],
        by
          have hsq : nE.eval cfg witBits s.mem (envOf s) *
              nE.eval cfg witBits s.mem (envOf s) ≤ maxLen * maxLen :=
            Nat.mul_le_mul hle hle
          rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, qbMulConstTime, qbMulConstBodyTime]
          nlinarith only [hle, hsq, hAT],
        by
          have hsq : nE.eval cfg witBits s.mem (envOf s) *
              nE.eval cfg witBits s.mem (envOf s) ≤ maxLen * maxLen :=
            Nat.mul_le_mul hle hle
          rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, qbMulConstMem,
            qbMulConstBodyMem] at hmm ⊢
          nlinarith only [hle, hsq, hmm, hAM]⟩
      dsimp only [builderMutOf] at ha; rw [hEv] at ha; exact hmut a (by simpa using ha))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, xs, _, _, _, _, _, _, hxl, hxa, _, hqb, _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, xP, n', c', oP, ha, hr, ho, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            nE.eval cfg witBits s.mem (envOf s), cE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5⟩
      subst e0 e1 e2 e3 e4 e5; rw [hr] at hf'
      have hres := hfn qb xs hxl hxa hqb
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut oP) vs cs
          (Δ + maxLen * maxLen * 3200 + maxLen * 900 + 365) s' :=
        ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' oP qb xs hs hxl hxa hqb hf'' hfr' ho hres.1 hres.2))) hxt_

theorem qBuildEqVec_nextWire (b : QCircuitBuilder) (xs ys : List ℕ) :
    (qBuildEqVec b xs ys).1.nextWire = b.nextWire + 2 * min xs.length ys.length ∧
    (qBuildEqVec b xs ys).2 < max 2 (b.nextWire + 2 * min xs.length ys.length) := by
  dsimp only [qBuildEqVec]
  rw [qFoldListPure_and]
  have h1 : (xs.zip ys).foldl (fun (acc : QCircuitBuilder × List ℕ) p =>
      let (b1, w) := qBuildEq acc.1 p.1 p.2; (b1, acc.2 ++ [w])) (b, []) =
      qEqPairs b (xs.zip ys) := rfl
  rw [h1]
  have hs := qEqPairs_stats b (xs.zip ys)
  have hnw := qFoldListPure_nextWire (qEqPairs b (xs.zip ys)).1 (qEqPairs b (xs.zip ys)).2 8 1
  have ho := qFoldListPure_out_le (qEqPairs b (xs.zip ys)).1 (qEqPairs b (xs.zip ys)).2 8 1
  rw [hs.1, hs.2.2, List.length_zip] at hnw ho
  refine ⟨by omega, ?_⟩
  rcases ho with ho | ho <;> omega

theorem qBuildEqConstBE_nextWire (b : QCircuitBuilder) (xs : List ℕ) (val : ℕ) :
    (qBuildEqConstBE b xs val).1.nextWire ≤ b.nextWire + 2 * xs.length ∧
    (qBuildEqConstBE b xs val).2 < max 2 (b.nextWire + 2 * xs.length) := by
  dsimp only [qBuildEqConstBE]
  have h := qBuildEqVec_nextWire b xs (List.range xs.length |>.map fun idx =>
    if val.testBit (xs.length - 1 - idx) then 1 else 0)
  simp only [List.length_map, List.length_range, min_self] at h
  exact ⟨le_of_eq h.1, h.2⟩

theorem qBuildLtVecBE_nextWire (b : QCircuitBuilder) (xs ys : List ℕ) :
    (qBuildLtVecBE b xs ys).1.nextWire ≤ b.nextWire + 6 * xs.length ∧
    (qBuildLtVecBE b xs ys).2 < max 2 (b.nextWire + 6 * xs.length) := by
  rw [qbLtVecBE_fold_eq]
  have h := qbLtFold_stats b (xs.zip ys)
  have hzl : (xs.zip ys).length ≤ xs.length := by simp [List.length_zip]
  dsimp only
  exact ⟨by omega, by omega⟩

theorem qBuildAddVecBE_elems_lt (b : QCircuitBuilder) (xs ys : List ℕ) :
    ∀ w ∈ (qBuildAddVecBE b xs ys).2, w < b.nextWire + 7 * min xs.length ys.length := by
  intro w hw
  have h0 := qbAddFold_stats b (xs.zip ys).reverse 0
  rw [← qAddVecCInBE_zero] at hw
  dsimp only [qAddVecCInBE] at hw
  rw [List.mem_reverse] at hw
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have hlt := h0.2.2.2.2 j hj
  rw [List.length_reverse, List.length_zip] at hlt
  exact hlt

theorem qBuildAddConstBE_nextWire (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    (qBuildAddConstBE b xs c).1.nextWire = b.nextWire + 7 * xs.length ∧
    ∀ w ∈ (qBuildAddConstBE b xs c).2, w < b.nextWire + 7 * xs.length := by
  dsimp only [qBuildAddConstBE]
  have hnw := qBuildAddVecBE_nextWire b xs (qBuildConstVecBE xs.length c)
  have hel := qBuildAddVecBE_elems_lt b xs (qBuildConstVecBE xs.length c)
  have hcl : (qBuildConstVecBE xs.length c).length = xs.length := by simp [qBuildConstVecBE]
  rw [hcl, min_self] at hnw hel
  exact ⟨hnw, hel⟩

theorem qBuildSubVecBE_nextWire (b : QCircuitBuilder) (xs ys : List ℕ) :
    (qBuildSubVecBE b xs ys).1.nextWire ≤ b.nextWire + ys.length + 7 * xs.length ∧
    ∀ w ∈ (qBuildSubVecBE b xs ys).2, w < b.nextWire + ys.length + 7 * xs.length := by
  rw [qBuildSubVecBE_eq]
  dsimp only [qAddVecCInBE]
  have hn := qSubNotStep_stats b ys
  set r1 := ys.foldl qSubNotStep (b, [])
  have hadd := qbAddFold_stats r1.1 (xs.zip r1.2).reverse 1
  have hzl : (xs.zip r1.2).reverse.length ≤ xs.length := by
    rw [List.length_reverse, List.length_zip]; exact Nat.min_le_left _ _
  refine ⟨by change (qAddVecCInBE r1.1 xs r1.2 1).1.nextWire ≤ _; dsimp only [qAddVecCInBE]
             rw [hadd.2.1, hn.2.1]; omega, fun w hw => ?_⟩
  rw [List.mem_reverse] at hw
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have hlt : (List.foldl qbAddStep (r1.1, 1, []) (xs.zip r1.2).reverse).2.2[j]'hj <
      r1.1.nextWire + 7 * (xs.zip r1.2).reverse.length := hadd.2.2.2.2 j hj
  dsimp only [r1] at hlt
  rw [hn.2.1] at hlt
  have hle7 : 7 * (xs.zip r1.2).reverse.length ≤ 7 * xs.length := Nat.mul_le_mul_left 7 hzl
  dsimp only [r1] at hle7
  exact lt_of_lt_of_le hlt (by omega)

theorem qBuildMulConstBE_nextWire (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    (qBuildMulConstBE b xs c).1.nextWire ≤ b.nextWire + 7 * xs.length * xs.length ∧
    ∀ w ∈ (qBuildMulConstBE b xs c).2, w < max 1 (b.nextWire + 7 * xs.length * xs.length) := by
  dsimp only [qBuildMulConstBE]
  have h : ∀ (bs : List ℕ) (b0 : QCircuitBuilder) (acc0 : List ℕ), acc0.length = xs.length →
      (∀ w ∈ acc0, w < max 1 b0.nextWire) →
      let r := bs.foldl (fun (acc : QCircuitBuilder × List ℕ) bit =>
        if c.testBit bit then
          qBuildAddVecBE acc.1 acc.2 (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        else acc) (b0, acc0)
      r.1.nextWire ≤ b0.nextWire + 7 * xs.length * bs.length ∧
      r.2.length = xs.length ∧
      ∀ w ∈ r.2, w < max 1 r.1.nextWire := by
    intro bs
    induction bs with
    | nil => intro b0 acc0 ha hmem; exact ⟨le_rfl, ha, hmem⟩
    | cons bit bs ih =>
      intro b0 acc0 ha hmem
      simp only [List.foldl_cons, List.length_cons]
      split_ifs
      · have hsh : (xs.drop bit ++ List.replicate (min bit xs.length) 0).length = xs.length := by
          simp; omega
        have hadd := qBuildAddVecBE_gates_len b0 acc0
          (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        have hnw := qBuildAddVecBE_nextWire b0 acc0
          (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        have hel := qBuildAddVecBE_elems_lt b0 acc0
          (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        rw [ha, hsh, min_self] at hadd hnw hel
        have hsub := ih _ _ hadd.2 fun w hw => by
          have := hel w hw; rw [← hnw] at this; exact lt_of_lt_of_le this (le_max_right _ _)
        simp only [Prod.mk.eta] at hsub
        rw [Nat.mul_add, Nat.mul_one]
        have h1 := hsub.1; rw [hnw] at h1
        exact ⟨by omega, hsub.2.1, hsub.2.2⟩
      · have hsub := ih b0 acc0 ha hmem
        rw [Nat.mul_add, Nat.mul_one]
        have h1 := hsub.1
        exact ⟨by omega, hsub.2.1, hsub.2.2⟩
  have hr := h (List.range xs.length) b (List.replicate xs.length 0) (by simp) fun w hw => by
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; omega
  rw [List.length_range] at hr
  exact ⟨hr.1, fun w hw => lt_of_lt_of_le (hr.2.2 w hw) (by have := hr.1; omega)⟩

theorem qBuildMux_nextWire (b : QCircuitBuilder) (sel w1 w0 : ℕ) :
    (qBuildMux b sel w1 w0).1.nextWire = b.nextWire + 4 ∧
    (qBuildMux b sel w1 w0).2 = b.nextWire + 3 := by
  simp [qBuildMux, qBuildNot, qBuildAnd, qBuildOr, qBuildGate]

def qBuildAnd3 (b : QCircuitBuilder) (x y z : ℕ) : QCircuitBuilder × ℕ :=
  let (b1, t1) := qBuildGateMask b 1 x 8
  let (b2, t2) := qBuildGateMask b1 t1 y 8
  qBuildGateMask b2 t2 z 8

theorem qBuildAndList_three (b : QCircuitBuilder) (x y z : ℕ) :
    qBuildAndList b [x, y, z] = qBuildAnd3 b x y z := by
  simp [qBuildAndList, qBuildAnd3, qBuildAnd_eq_mask]

private theorem qb_callMux {lib : List MiniInstr} {qbGateOff qbMuxOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hMux : MiniMutSubSpec (qbMuxCode qbGateOff) lib qbMuxOff cfg dataBits witBits
      builderMutOf (QBMuxPre cfg) (QBMuxPost cfg) (fun _ => qbMuxMem) (fun _ => qbMuxTime))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {selE w1E w0E : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg, selE, w1E, w0E] ≤ 48)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg, selE, w1E, w0E] ≤ 24)
    (hP : ∀ s, P s → ∃ qb,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let sel := selE.eval cfg witBits s.mem env
      let w1 := w1E.eval cfg witBits s.mem env
      let w0 := w0E.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      selE.safe cfg witBits s.mem env ∧ w1E.safe cfg witBits s.mem env ∧
      w0E.safe cfg witBits s.mem env ∧
      sel < 2 ^ cfg.W ∧ w1 < 2 ^ cfg.W ∧ w0 < 2 ^ cfg.W ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 4 ≤ maxGates ∧ qb.nextWire + 4 < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + 2170 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let sel := selE.eval cfg witBits s.mem env
      let w1 := w1E.eval cfg witBits s.mem env
      let w0 := w0E.eval cfg witBits s.mem env
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildMux qb sel w1 w0
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + 2160) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg, selE, w1E, w0E])
        (seqMini [⟨.call, qbMuxOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q 1175 := by
  let argEs : List (MiniExpr K) := [.var bReg, .var gReg, .var mReg, selE, w1E, w0E]
  have hAM : argsMemCost argEs ≤ 48 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 24 := hArgsTime
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [qbMuxTime, qbMuxBodyTime]; omega)
    (mutStateOk_callMutSet hMux (fun _ _ _ hfr => qbMuxPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbMuxPre_callPush) (fun _ _ _ _ _ h01 _ => qbMuxPost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbMuxPost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := qbMuxMem) (maxTime := qbMuxTime)
    (fun s hs => by
      obtain ⟨qb, hf, hss, h1s, h0s, hsW, h1W, h0W, hqb, hng, hnw, hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, selE.eval cfg witBits s.mem (envOf s),
            w1E.eval cfg witBits s.mem (envOf s), w0E.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hss, h1s, h0s]
      refine ⟨hf, hSafe, fun a ha => ?_,
        ⟨_, _, _, _, _, _, qb, hEv, hsW, h1W, h0W, hqb, hng, hnw⟩,
        le_rfl, le_rfl, by dsimp only [qbMuxMem, qbMuxBodyMem] at hmm ⊢; omega⟩
      dsimp only [builderMutOf] at ha; rw [hEv] at ha; exact hmut a (by simpa using ha))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, _, _, _, _, _, _, _, hqb, _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, sl', w1', w0', rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, selE.eval cfg witBits s.mem (envOf s),
            w1E.eval cfg witBits s.mem (envOf s), w0E.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5⟩
      subst e0 e1 e2 e3 e4 e5 hr
      have hres := hfn qb hqb
      have hWOutEq : (qBuildMux qb (selE.eval cfg witBits s.mem (envOf s))
          (w1E.eval cfg witBits s.mem (envOf s))
          (w0E.eval cfg witBits s.mem (envOf s))).2 = rv := hres.1.symm
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut (qBuildMux qb (selE.eval cfg witBits s.mem (envOf s))
            (w1E.eval cfg witBits s.mem (envOf s))
            (w0E.eval cfg witBits s.mem (envOf s))).2) vs cs (Δ + 2160) s' := by
        rw [hWOutEq]
        exact ⟨hf'.1, hf'.2.1, by
          dsimp only [qbMuxMem, qbMuxBodyMem] at hml
          linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb hs hqb hf'' hfr' hres.2))) hxt_

def qSelectStep (idxBits : List ℕ) (acc : QCircuitBuilder × List ℕ) (p : ℕ × ℕ) :
    QCircuitBuilder × List ℕ :=
  let (b1, eqI) := qBuildEqConstBE acc.1 idxBits p.2
  let (b2, hit) := qBuildGateMask b1 eqI p.1 8
  (b2, acc.2 ++ [hit])

theorem qSelectFold_stats (idxBits : List ℕ) (b : QCircuitBuilder) (ps : List (ℕ × ℕ)) :
    (ps.foldl (qSelectStep idxBits) (b, [])).1.gates.length ≤
      b.gates.length + ps.length * (2 * idxBits.length + 1) ∧
    (ps.foldl (qSelectStep idxBits) (b, [])).1.nextWire ≤
      b.nextWire + ps.length * (2 * idxBits.length + 1) ∧
    (ps.foldl (qSelectStep idxBits) (b, [])).2.length = ps.length ∧
    ∀ j (hj : j < (ps.foldl (qSelectStep idxBits) (b, [])).2.length),
      (ps.foldl (qSelectStep idxBits) (b, [])).2[j]'hj <
        b.nextWire + ps.length * (2 * idxBits.length + 1) := by
  induction ps using List.reverseRecOn with
  | nil => exact ⟨by simp, by simp, by simp, fun j hj => by simp at hj⟩
  | append_singleton qs p ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [qSelectStep]
    have heqG := qBuildEqConstBE_gates_len (qs.foldl (qSelectStep idxBits) (b, [])).1 idxBits p.2
    have heqN := qBuildEqConstBE_nextWire (qs.foldl (qSelectStep idxBits) (b, [])).1 idxBits p.2
    simp only [qBuildGateMask, qBuildGate, List.length_append, List.length_singleton] at ih ⊢
    rw [Nat.add_mul, Nat.one_mul]
    refine ⟨by omega, by omega, by omega, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · rw [List.getElem_append_left hlt]
      have := ih.2.2.2 j hlt; omega
    · subst heq
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      have := heqN.1; omega

theorem qBuildSelectFromArray_eq (b : QCircuitBuilder) (idxBits arr : List ℕ) :
    qBuildSelectFromArray b idxBits arr =
      let (b', hits) := arr.zipIdx.foldl (qSelectStep idxBits) (b, [])
      qFoldListPure b' hits 14 0 := by
  dsimp only [qBuildSelectFromArray]
  have h1 : (fun (acc : QCircuitBuilder × List ℕ) (x : ℕ × ℕ) =>
      let (b1, eqI) := qBuildEqConstBE acc.1 idxBits x.2
      let (b2, hit) := qBuildAnd b1 eqI x.1
      (b2, acc.2 ++ [hit])) = qSelectStep idxBits := by
    funext acc x; dsimp only [qSelectStep]; rw [qBuildAnd_eq_mask]
  rw [h1, qFoldListPure_or]

theorem qBuildSelectFromArray_nextWire (b : QCircuitBuilder) (idxBits arr : List ℕ) :
    (qBuildSelectFromArray b idxBits arr).1.nextWire ≤
      b.nextWire + arr.length * (2 * idxBits.length + 2) ∧
    (qBuildSelectFromArray b idxBits arr).2 <
      max 1 (b.nextWire + arr.length * (2 * idxBits.length + 2)) := by
  rw [qBuildSelectFromArray_eq]
  have hs := qSelectFold_stats idxBits b arr.zipIdx
  rw [List.length_zipIdx] at hs
  have hnw := qFoldListPure_nextWire (arr.zipIdx.foldl (qSelectStep idxBits) (b, [])).1
    (arr.zipIdx.foldl (qSelectStep idxBits) (b, [])).2 14 0
  have ho := qFoldListPure_out_le (arr.zipIdx.foldl (qSelectStep idxBits) (b, [])).1
    (arr.zipIdx.foldl (qSelectStep idxBits) (b, [])).2 14 0
  rw [hs.2.2.1] at hnw ho
  have hmul : arr.length * (2 * idxBits.length + 1) + arr.length =
      arr.length * (2 * idxBits.length + 2) := by ring
  have h1 := hs.2.1
  have h2 : (qFoldListPure (arr.zipIdx.foldl (qSelectStep idxBits) (b, [])).1
      (arr.zipIdx.foldl (qSelectStep idxBits) (b, [])).2 14 0).1.nextWire ≤
      b.nextWire + arr.length * (2 * idxBits.length + 2) := by
    rw [← hmul, ← Nat.add_assoc, hnw]; exact Nat.add_le_add_right h1 _
  dsimp only
  refine ⟨h2, ?_⟩
  rcases ho with ho | ho
  · rw [ho]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  · have h3 : (qFoldListPure (arr.zipIdx.foldl (qSelectStep idxBits) (b, [])).1
        (arr.zipIdx.foldl (qSelectStep idxBits) (b, [])).2 14 0).2 <
        b.nextWire + arr.length * (2 * idxBits.length + 2) := by
      rw [← hmul, ← Nat.add_assoc]; exact Nat.lt_of_lt_of_le ho (Nat.add_le_add_right h1 _)
    exact Nat.lt_of_lt_of_le h3 (le_max_right _ _)

/-- Select element from wire array `arr` by index wire vector `idxBits`
(`qBuildSelectFromArray qb idxBits arr`).
Args: `[bPtr, gatesPtr, maxGates, idxPtr, idxLen, arrPtr, arrLen]`.
Locals (`K = 12`): `0..6: args, 7: hitsPtr, 8: idx, 9: eqI, 10: vw, 11: hit`. -/
def qbSelectCond : MiniExpr 12 := .bin .lt (.var 8) (.var 6)

def qbSelectBody (qbGateOff qbFoldOff qbEqConstBEOff : ℕ) : List MiniInstr :=
  let al := seqMini ((MiniExpr.var 6 : MiniExpr 12).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 7))
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 12).compile 0) (setLocalProg 0 8)
  let cEq := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 3, .var 4, .var 8] : List (MiniExpr 12)))
    (seqMini [⟨.call, qbEqConstBEOff⟩] (setLocalProg 0 9))
  let ldV := seqMini ((MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 12).compile 0)
    (setLocalProg 0 10)
  let cAnd := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 9, .var 10, .const 8] : List (MiniExpr 12)))
    (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 11))
  let st := seqMini ((MiniExpr.bin .add (.var 7) (.var 8) : MiniExpr 12).compile 0)
    (seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 1) [⟨.store, 0⟩])
  let inc := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 12).compile 0)
    (setLocalProg 0 8)
  let lp := whileMini (qbSelectCond.compile 0)
    (seqMini cEq (seqMini ldV (seqMini cAnd (seqMini st inc))))
  let cFold := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 7, .var 6, .const 14, .const 0] : List (MiniExpr 12)))
    (seqMini [⟨.call, qbFoldOff⟩] (setLocalProg 0 11))
  let ret := seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 0) freeFrameProg
  seqMini al (seqMini sIdx (seqMini lp (seqMini cFold ret)))

def qbSelectArrCode (qbGateOff qbFoldOff qbEqConstBEOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 12) (qbSelectBody qbGateOff qbFoldOff qbEqConstBEOff)

def qbSelectBodyMem (idxLen arrLen : ℕ) : ℕ := arrLen * idxLen * 1200 + arrLen * 2200 + 500
def qbSelectBodyTime (idxLen arrLen : ℕ) : ℕ :=
  arrLen * idxLen * 700 + arrLen * 1730 + idxLen * 700 + 1900
def qbSelectMem (idxLen arrLen : ℕ) : ℕ := 12 + 4 + 14 * 7 + qbSelectBodyMem idxLen arrLen
def qbSelectTime (idxLen arrLen : ℕ) : ℕ := 2 + 6 * 7 + qbSelectBodyTime idxLen arrLen

def qbSelectEnv (bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr idx eqI
    vw hit : ℕ) : Fin 12 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => idxPtr
  | ⟨4, _⟩ => idxLen
  | ⟨5, _⟩ => arrPtr
  | ⟨6, _⟩ => arrLen
  | ⟨7, _⟩ => hitsPtr
  | ⟨8, _⟩ => idx
  | ⟨9, _⟩ => eqI
  | ⟨10, _⟩ => vw
  | ⟨11, _⟩ => hit

def QBSelectArrPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen qb idxBits arr,
    args = [bPtr, gatesPtr, maxGates, idxPtr, idxLen, arrPtr, arrLen] ∧
    idxBits.length = idxLen ∧ arr.length = arrLen ∧
    ArrOk cfg mem idxPtr idxBits ∧ ArrOk cfg mem arrPtr arr ∧
    (∀ j, j < idxLen → ¬ BuilderMut bPtr gatesPtr maxGates (idxPtr + j)) ∧
    (∀ j, j < arrLen → ¬ BuilderMut bPtr gatesPtr maxGates (arrPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + arrLen * (2 * idxLen + 2) ≤ maxGates ∧
    qb.nextWire + arrLen * (2 * idxLen + 2) < 2 ^ cfg.W

def QBSelectArrPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen resW,
    args = [bPtr, gatesPtr, maxGates, idxPtr, idxLen, arrPtr, arrLen] ∧ res = [resW] ∧
    ∀ qb idxBits arr, idxBits.length = idxLen → arr.length = arrLen →
      ArrOk cfg m0 idxPtr idxBits → ArrOk cfg m0 arrPtr arr →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildSelectFromArray qb idxBits arr
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbSelectArrPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBSelectArrPre cfg m0.mem args) :
    QBSelectArrPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, iP, iL, aP, aL, qb, iB, arr, ha, hil, hal, hia, haa, hid, had,
    hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, iP, iL, aP, aL, qb, iB, arr, ha, hil, hal, arrOk_frameFalse hfr hia,
    arrOk_frameFalse hfr haa, hid, had, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbSelectArrPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBSelectArrPre cfg m.mem args) :
    QBSelectArrPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbSelectArrPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbSelectArrPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBSelectArrPost cfg m1.mem args m2.mem res) :
    QBSelectArrPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, iP, iL, aP, aL, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, iP, iL, aP, aL, rW, ha, hr, fun qb iB arr hil hal hia haa hqb =>
    hfn qb iB arr hil hal (arrOk_frameFalse h01 hia) (arrOk_frameFalse h01 haa)
      (builderMemOk_frameFalse h01 hqb)⟩

theorem qbSelectArrPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBSelectArrPost cfg m0.mem args m1.mem res) :
    QBSelectArrPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, iP, iL, aP, aL, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, iP, iL, aP, aL, rW, ha, hr, fun qb iB arr hil hal hia haa hqb => ?_⟩
  have h1 := hfn qb iB arr hil hal hia haa hqb
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbSelectArr_execOk {lib : List MiniInstr}
    {qbConstBEOff qbGateOff qbFoldOff qbEqVecOff qbEqConstBEOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hFold : MiniMutSubSpec (qbFoldCode qbGateOff) lib qbFoldOff cfg dataBits witBits
      builderMutOf (QBFoldPre cfg) (QBFoldPost cfg)
      (fun a => qbFoldMem (a.getD 4 0)) (fun a => qbFoldTime (a.getD 4 0)))
    (hEqC : MiniMutSubSpec (qbEqConstBECode qbConstBEOff qbEqVecOff) lib qbEqConstBEOff
      cfg dataBits witBits builderMutOf (QBEqConstBEPre cfg) (QBEqConstBEPost cfg)
      (fun a => qbEqConstBEMem (a.getD 4 0)) (fun a => qbEqConstBETime (a.getD 4 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbSelectArrCode qbGateOff qbFoldOff qbEqConstBEOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBSelectArrPre cfg s.mem args ∧
          s.mem.length + qbSelectMem (args.getD 4 0) (args.getD 6 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbSelectMem (args.getD 4 0) (args.getD 6 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBSelectArrPost cfg s.mem args s'.mem res)
        (fun _ => qbSelectTime (args.getD 4 0) (args.getD 6 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbSelectBodyMem (a.getD 4 0) (a.getD 6 0)
  let bodyTime : List ℕ → ℕ := fun a => qbSelectBodyTime (a.getD 4 0) (a.getD 6 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 7) (K := 12) bodyMem
    bodyTime (MutOf := builderMutOf) (PreMem := QBSelectArrPre cfg)
    (PostMem := QBSelectArrPost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, idxPtr, idxLen, arrPtr, arrLen, qb, idxBits, arr,
    rfl, hidxL, harrL, hidxOrig, harrOrig, hidxD, harrD, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hidx0 := arrOk_frameFalse hfrOrig hidxOrig
  have harr0 := arrOk_frameFalse hfrOrig harrOrig
  have henv0 : (fun j : Fin 12 =>
      ([bPtr, gatesPtr, maxGates, idxPtr, idxLen, arrPtr, arrLen] : List ℕ).getD j.1 0) =
      qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbSelectBodyMem idxLen arrLen ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0W : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h16W : 16 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, idxPtr, idxLen, arrPtr, arrLen]
  have hBM_mut' : ∀ (Mut' : ℕ → Prop), (∀ a, Mut a → Mut' a) → ∀ a,
      BuilderMut bPtr gatesPtr maxGates a →
      Mut' a ∧ ¬ (fp ≤ a ∧ a < fp + 12) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun Mut' hSM a ha => ⟨hSM a (hmut0 a ha), by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  have hAl : MiniStateOk lib
      (seqMini ((MiniExpr.var 6 : MiniExpr 12).compile 0) (seqMini [⟨.alloc,
        0⟩] (setLocalProg 0 7)))
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 12 s0
          (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen 0 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr)
      (fun s => ∃ hitsPtr Mut', (∀ a, Mut a → Mut' a) ∧ s0.mem.length ≤ hitsPtr ∧
        hitsPtr + arrLen ≤ s.mem.length ∧
        MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
          (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr 0 0 0 0)
          vs cs (arrLen + 20) s ∧
        (∀ j, j < arrLen → Mut' (hitsPtr + j) ∧ hitsPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr) 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_allocSet_le (i := 7) (lenE := .var 6) (envOf := readEnv fp 12) (Δ := 0)
        (fun s ⟨hf, _, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbSelectBodyMem] at hs0Max
          have hmc : (MiniExpr.var 6 : MiniExpr 12).memCost = 8 := rfl
          have hev6 : (MiniExpr.var 6 : MiniExpr 12).eval cfg witBits s.mem
              (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen 0 0 0 0 0) =
              arrLen := rfl
          have hExp : arrLen + 26 ≤ arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
            have h0 := Nat.zero_le (arrLen * idxLen * 1200); omega
          exact ⟨hf, trivial, by rw [hev6]; omega⟩)
        (fun s s' ptr ⟨hf, hbm, hix, har⟩ hp1 hpLen hf' hfr hz => by
          have hev6 : (MiniExpr.var 6 : MiniExpr 12).eval cfg witBits s.mem (readEnv fp 12 s) =
              arrLen := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev6] at hpLen hz
          have hupd : Function.update
              (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen 0 0 0 0 0) 7 ptr =
              qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen ptr 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.var 6 : MiniExpr 12).memCost = 8 := rfl
          have hev6' : (MiniExpr.var 6 : MiniExpr 12).eval cfg witBits s.mem
              (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen 0 0 0 0 0) =
              arrLen := rfl
          rw [miniFrameOk_readEnv_eq hf.1, hev6', hupd] at hf'
          have hBM' := builderMemOk_frameDisj hfr (fun a ha => by
            have := hMutB a (hmut0 a ha); omega) hbm
          have hIX' := arrOk_frameDisj hfr (fun j hj => by have := hidxOrig.1; omega) hix
          have hAR' := arrOk_frameDisj hfr (fun j hj => by have := harrOrig.1; omega) har
          refine ⟨ptr, fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + arrLen), fun _ h => Or.inl h,
            le_trans hf.2.1.1 hp1, hpLen, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, fun j hj =>
            ⟨Or.inr (by omega), by
              have := hfpMin; have := cfg.minAddr_ge; have := hf.2.1.1; omega⟩,
            hBM', hIX', hAR'⟩))
  let stepΔ := idxLen * 1200 + 1626
  have hAfterAlloc : ∀ (hitsPtr : ℕ) (Mut' : ℕ → Prop),
      (∀ a, Mut a → Mut' a) → s0.mem.length ≤ hitsPtr →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 12).compile 0) (setLocalProg 0 8))
          (seqMini (whileMini (qbSelectCond.compile 0)
              (seqMini (seqMini (compileArgs 0
                      ([.var 0, .var 1, .var 2, .var 3, .var 4, .var 8] : List (MiniExpr 12)))
                    (seqMini [⟨.call, qbEqConstBEOff⟩] (setLocalProg 0 9)))
                (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 5) (.var 8)) :
                        MiniExpr 12).compile 0) (setLocalProg 0 10))
                  (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 9, .var 10,
                          .const 8] : List (MiniExpr 12)))
                        (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 11)))
                    (seqMini (seqMini ((MiniExpr.bin .add (.var 7) (.var 8) :
                            MiniExpr 12).compile 0) (seqMini ((MiniExpr.var 11 :
                            MiniExpr 12).compile 1) [⟨.store, 0⟩]))
                      (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 12).compile 0)
                        (setLocalProg 0 8)))))))
            (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 7, .var 6, .const 14,
                    .const 0] : List (MiniExpr 12)))
                  (seqMini [⟨.call, qbFoldOff⟩] (setLocalProg 0 11)))
              (seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 0) freeFrameProg))))
        cfg dataBits witBits
        (fun s => hitsPtr + arrLen ≤ s.mem.length ∧
          MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
            (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr 0 0 0 0)
            vs cs (arrLen + 20) s ∧
          (∀ j, j < arrLen → Mut' (hitsPtr + j) ∧ hitsPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 12)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBSelectArrPost cfg orig.mem argsL s'.mem res)
        (arrLen * idxLen * 700 + arrLen * 1730 + idxLen * 700 + 1885) := by
    intro hitsPtr Mut' hSM hHitsS0
    let St := fun idx eqI vw hit Δ s =>
      MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
        (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr idx eqI vw hit)
        vs cs Δ s
    have hSIdx : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 12).compile 0) (setLocalProg 0 8))
        cfg dataBits witBits
        (fun s => hitsPtr + arrLen ≤ s.mem.length ∧ St 0 0 0 0 (arrLen + 20) s ∧
          (∀ j, j < arrLen → Mut' (hitsPtr + j) ∧ hitsPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr)
        (fun s => hitsPtr + arrLen ≤ s.mem.length ∧ St 0 0 0 0 (arrLen + 32) s ∧
          (∀ j, j < arrLen → Mut' (hitsPtr + j) ∧ hitsPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr) 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 8) (e := .const 0) (envOf := readEnv fp 12) (Δ := arrLen + 20)
          (fun s ⟨_, hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbSelectBodyMem] at hs0Max
            have hmc : (MiniExpr.const 0 : MiniExpr 12).memCost = 2 := rfl
            have hExp : arrLen + 36 ≤ arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
              have h0 := Nat.zero_le (arrLen * idxLen * 1200); omega
            exact ⟨hf, h0W, by omega⟩)
          (fun s s' ⟨hlS, hf, hm0, hbm, hia, haa⟩ hf' hfr => by
            have hev : (MiniExpr.const 0 : MiniExpr 12).eval cfg witBits s.mem
                (readEnv fp 12 s) = 0 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            have hupd : Function.update
                (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr 0 0 0 0)
                8 0 =
                qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr 0 0 0 0 := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 12).memCost = 2 := rfl
            refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hm0,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbm,
              arrOk_frameDisj hfr (fun j hj => by have := hidxOrig.1; omega) hia,
              arrOk_frameDisj hfr (fun j hj => by have := harrOrig.1; omega) haa⟩))
    let curF := fun (idx : ℕ) => (arr.zipIdx.take idx).foldl (qSelectStep idxBits) (qb, [])
    let LoopInv : MiniState → Prop := fun s =>
      ∃ idx eq0 vw0 hit0, ∃ (hle : idx ≤ arrLen), hitsPtr + arrLen ≤ s.mem.length ∧
        St idx eq0 vw0 hit0 (arrLen + 32 + idx * stepΔ) s ∧
        (∀ j, j < arrLen → Mut' (hitsPtr + j) ∧ hitsPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF idx).1 ∧
        ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr ∧
        ∀ j (hj : j < idx), s.mem.getD (hitsPtr + j) 0 =
          (curF idx).2[j]'(by
            have hs := (qSelectFold_stats idxBits qb (arr.zipIdx.take idx)).2.2.1
            rw [hs, List.length_take, List.length_zipIdx, harrL]
            exact Nat.lt_of_lt_of_le hj (Nat.le_min.mpr ⟨le_rfl, hle⟩))
    let BodyPre : MiniState → Prop := fun s =>
      ∃ idx eq0 vw0 hit0, ∃ (hidx : idx < arrLen), hitsPtr + arrLen ≤ s.mem.length ∧
        St idx eq0 vw0 hit0 (arrLen + 50 + idx * stepΔ) s ∧
        (∀ j, j < arrLen → Mut' (hitsPtr + j) ∧ hitsPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF idx).1 ∧
        ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr ∧
        ∀ j (hj : j < idx), s.mem.getD (hitsPtr + j) 0 =
          (curF idx).2[j]'(by
            have hs := (qSelectFold_stats idxBits qb (arr.zipIdx.take idx)).2.2.1
            rw [hs, List.length_take, List.length_zipIdx, harrL]
            exact Nat.lt_of_lt_of_le hj (Nat.le_min.mpr ⟨le_rfl, Nat.le_of_lt hidx⟩))
    let LoopPost : MiniState → Prop := fun s =>
      ∃ eq0 vw0 hit0, hitsPtr + arrLen ≤ s.mem.length ∧
        St arrLen eq0 vw0 hit0 (arrLen + 50 + arrLen * stepΔ) s ∧
        (∀ j, j < arrLen → Mut' (hitsPtr + j) ∧ hitsPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates
          (arr.zipIdx.foldl (qSelectStep idxBits) (qb, [])).1 ∧
        ArrOk cfg s.mem hitsPtr (arr.zipIdx.foldl (qSelectStep idxBits) (qb, [])).2
    let Var : MiniState → ℕ := fun s => arrLen - s.mem.getD (fp + 8) 0
    let stepProg := seqMini
      (seqMini (compileArgs 0
          ([.var 0, .var 1, .var 2, .var 3, .var 4, .var 8] : List (MiniExpr 12)))
        (seqMini [⟨.call, qbEqConstBEOff⟩] (setLocalProg 0 9)))
      (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 12).compile 0)
            (setLocalProg 0 10))
        (seqMini (seqMini (compileArgs 0
                ([.var 0, .var 1, .var 2, .var 9, .var 10, .const 8] : List (MiniExpr 12)))
              (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 11)))
          (seqMini (seqMini ((MiniExpr.bin .add (.var 7) (.var 8) : MiniExpr 12).compile 0)
                (seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 1) [⟨.store, 0⟩]))
            (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 12).compile 0)
              (setLocalProg 0 8)))))
    have hBodyOk : MiniExecBlockOk lib stepProg cfg dataBits witBits
        BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => idxLen * 700 + 1430) := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨idx, eq0, vw0, hit0, hidx, hlenS, hf, hm0, hbm, hia, haa, hpref⟩ hcont'
      have hVarSc : Var ms' = arrLen - idx := by
        have hg := hf.1.2.2.2 ⟨8, by decide⟩
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
      let vi := arr[idx]'(by rw [harrL]; exact hidx)
      set cur := curF idx
      let nxt := curF (idx + 1)
      have hTakeLen : (arr.zipIdx.take idx).length = idx := by
        rw [List.length_take, List.length_zipIdx, harrL]; omega
      have hCurStats := qSelectFold_stats idxBits qb (arr.zipIdx.take idx)
      have hTakeSucc : arr.zipIdx.take (idx + 1) = arr.zipIdx.take idx ++ [(vi, idx)] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_zipIdx, harrL]; exact hidx)]
        have hg : arr.zipIdx[idx]'(by rw [List.length_zipIdx, harrL]; exact hidx) = (vi, idx) :=
          by simp [vi]
        rw [hg]
      have hNxtEq : nxt = qSelectStep idxBits cur (vi, idx) := by
        dsimp only [nxt, cur, curF]
        rw [hTakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let q1 := qBuildEqConstBE cur.1 idxBits idx
      let q2 := qBuildGateMask q1.1 q1.2 vi 8
      have hQ2 : q2.1 = nxt.1 ∧ nxt.2 = cur.2 ++ [q2.2] := by
        rw [hNxtEq]; simp [qSelectStep, q1, q2]
      have hviP := haa.2.2 idx (by rw [harrL]; exact hidx)
      have hidxW : idx < 2 ^ cfg.W := by have := harrOrig.2.1; omega
      have hQ1S : q1.1.nextWire ≤ cur.1.nextWire + 2 * idxLen ∧
          q1.2 < max 2 (cur.1.nextWire + 2 * idxLen) ∧
          q1.1.gates.length ≤ cur.1.gates.length + 2 * idxLen := by
        have hnw1 := qBuildEqConstBE_nextWire cur.1 idxBits idx
        have hgl1 := qBuildEqConstBE_gates_len cur.1 idxBits idx
        rw [hidxL] at hnw1 hgl1
        exact ⟨hnw1.1, hnw1.2, hgl1⟩
      have hleM : idx * (2 * idxLen + 1) ≤ idx * (2 * idxLen + 2) :=
        Nat.mul_le_mul_left idx (by omega)
      have hQ1NW : q1.1.nextWire + 1 < 2 ^ cfg.W := by
        have hleI : idx + 1 ≤ arrLen := hidx
        have hmul : (idx + 1) * (2 * idxLen + 2) ≤ arrLen * (2 * idxLen + 2) :=
          Nat.mul_le_mul_right _ hleI
        have h1 := hCurStats.2.1; rw [hTakeLen, hidxL] at h1
        have hCur1 : cur.1.nextWire + 2 * idxLen + 2 ≤
            qb.nextWire + (idx + 1) * (2 * idxLen + 2) := by
          rw [Nat.add_mul, Nat.one_mul]; linarith only [h1]
        linarith only [hQ1S.1, hCur1, hmul, hnwW]
      have hCurNW : cur.1.nextWire + 2 * idxLen < 2 ^ cfg.W := by
        have hleI : idx + 1 ≤ arrLen := hidx
        have hmul : (idx + 1) * (2 * idxLen + 2) ≤ arrLen * (2 * idxLen + 2) :=
          Nat.mul_le_mul_right _ hleI
        have h1 := hCurStats.2.1; rw [hTakeLen, hidxL] at h1
        dsimp only [cur, curF]
        have : (idx + 1) * (2 * idxLen + 2) = idx * (2 * idxLen + 2) + (2 * idxLen + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hQ1W : q1.2 < 2 ^ cfg.W := by have := hQ1S.2.1; omega
      have hQ2W : q2.2 < 2 ^ cfg.W := by have : q2.2 = q1.1.nextWire := rfl; omega
      let Inv0 := fun eqA vwA hitA ΔA qbA kPr (s : MiniState) =>
        hitsPtr + arrLen ≤ s.mem.length ∧ St idx eqA vwA hitA ΔA s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qbA ∧
        ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr ∧
        (∀ j (hj : j < idx),
          s.mem.getD (hitsPtr + j) 0 = cur.2[j]'(by rw [hCurStats.2.2.1, hTakeLen]; exact hj)) ∧
        (kPr = true → s.mem.getD (hitsPtr + idx) 0 = q2.2)
      have hCEq : MiniStateOk lib
          (seqMini (compileArgs 0
              ([.var 0, .var 1, .var 2, .var 3, .var 4, .var 8] : List (MiniExpr 12)))
            (seqMini [⟨.call, qbEqConstBEOff⟩] (setLocalProg 0 9))) cfg dataBits witBits
          (Inv0 eq0 vw0 hit0 (arrLen + 50 + idx * stepΔ) cur.1 false)
          (Inv0 q1.2 vw0 hit0 (arrLen + 50 + idx * stepΔ + idxLen * 1200 + 1120) q1.1 false)
          (idxLen * 700 + 1170) :=
        qb_callEqConstBE hEqC (_qbGateOff := qbGateOff) (_qbFoldOff := qbFoldOff)
          (iOut := 9) (bReg := 0) (gReg := 1) (mReg := 2)
          (xsE := .var 3) (nE := .var 4) (valE := .var 8)
          (envOf := readEnv fp 12) (Δ := arrLen + 50 + idx * stepΔ) (maxLen := idxLen)
          (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
          (fun s ⟨_, hfL, hbmL, hiaL, _⟩ => by
            refine ⟨cur.1, idxBits, ?_⟩
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2; dsimp only [qbSelectBodyMem] at hs0Max
            have hleI : idx + 1 ≤ arrLen := hidx
            have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
              dsimp only [stepΔ]; ring
            have hExp : arrLen + 50 + idx * stepΔ + idxLen * 1200 + 1130 ≤
                arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
              have hIdxPlus : idx * stepΔ + stepΔ ≤ arrLen * stepΔ := by
                rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ hleI
              have hStepDef : stepΔ = idxLen * 1200 + 1626 := rfl
              linarith only [hIdxPlus, hArMul, hStepDef, hleI]
            have hgl : cur.1.gates.length + 2 * idxLen ≤ maxGates := by
              have h1 := hCurStats.1; rw [hTakeLen, hidxL] at h1
              have hmul : (idx + 1) * (2 * idxLen + 2) ≤ arrLen * (2 * idxLen + 2) :=
                Nat.mul_le_mul_right _ hleI
              dsimp only [cur, curF] at ⊢
              have : idx * (2 * idxLen + 1) + 2 * idxLen ≤ (idx + 1) * (2 * idxLen + 2) := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              omega
            have hnw : cur.1.nextWire + 2 * idxLen < 2 ^ cfg.W := hCurNW
            exact ⟨hfL, trivial, trivial, trivial, le_rfl, hidxW, hidxL, hiaL, hidxD, hbmL, hgl,
              hnw, hBM_mut' Mut' hSM, by linarith only [hml, hs0Max, hExp]⟩)
          (fun s s' qbL iL ⟨hlS, hfL, hbmCur, hiaL, haaL, hpr, _⟩ hxlL hiaQ hbmQ hf' hfr hbm' => by
            rw [miniFrameOk_readEnv_eq hfL.1] at hxlL hiaQ hbmQ hf' hfr hbm'
            dsimp only [qbSelectEnv, MiniExpr.eval] at hxlL hiaQ hf' hbm'
            have hqbEq : qbL = cur.1 := builderMemOk_unique hbmQ hbmCur
            have hiEq : iL = idxBits := List.ext_getElem (hxlL.trans hidxL.symm) fun j hj1 hj2 =>
              (hiaQ.2.2 j hj1).2.1.symm.trans (hiaL.2.2 j hj2).2.1
            subst hqbEq hiEq
            have hupd : Function.update (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr
                arrLen hitsPtr idx eq0 vw0 hit0) 9 q1.2 =
                qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr idx
                  q1.2 vw0 hit0 := by funext j; fin_cases j <;> rfl
            change MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
              (Function.update (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen
                hitsPtr idx eq0 vw0 hit0) 9 q1.2) vs cs
              (arrLen + 50 + idx * stepΔ + idxLen * 1200 + 1120) s' at hf'
            rw [hupd] at hf'
            refine ⟨le_trans hlS hfr.1, hf', hbm',
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact hidxD j (by rw [← hidxL]; exact hj) hb
                · have := hidxOrig.1; omega) hiaL,
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact harrD j (by rw [← harrL]; exact hj) hb
                · have := harrOrig.1; omega) haaL,
              fun j hj => by
                have hnoB : ¬ BuilderMut bPtr gatesPtr maxGates (hitsPtr + j) := by
                  have hltS := builderMemOk_mut_lt hqb0 (a := hitsPtr + j); intro hb
                  exact absurd (hltS hb) (by omega)
                have hdisjA : ¬ (BuilderMut bPtr gatesPtr maxGates (hitsPtr + j) ∨
                    (fp ≤ hitsPtr + j ∧ hitsPtr + j < fp + 12)) :=
                  fun h => h.elim hnoB (by omega)
                have hg := hfr.2 (hitsPtr + j) (by omega) hdisjA (hm0 j (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj,
              fun h => absurd h (by decide)⟩)
      have hLdV : MiniStateOk lib
          (seqMini ((MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 12).compile 0)
            (setLocalProg 0 10)) cfg dataBits witBits
          (Inv0 q1.2 vw0 hit0 (arrLen + 50 + idx * stepΔ + idxLen * 1200 + 1120) q1.1 false)
          (Inv0 q1.2 vi hit0 (arrLen + 80 + idx * stepΔ + idxLen * 1200 + 1120) q1.1 false) 15 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 10) (e := .load (.bin .add (.var 5) (.var 8)))
            (envOf := readEnv fp 12) (Δ := arrLen + 50 + idx * stepΔ + idxLen * 1200 + 1120)
            (fun s ⟨_, hfL, _, _, haaL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have hml := hfL.2.2; dsimp only [qbSelectBodyMem] at hs0Max
              have hleI : idx + 1 ≤ arrLen := hidx
              have hst : idx * stepΔ ≤ (arrLen - 1) * stepΔ := Nat.mul_le_mul_right _ (by omega)
              have hArStep : (arrLen - 1) * stepΔ + stepΔ = arrLen * stepΔ := by
                cases arrLen with
                | zero => exact absurd hidx (Nat.not_lt_zero _)
                | succ m => rw [Nat.add_sub_cancel, Nat.succ_mul]
              have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
                dsimp only [stepΔ]; ring
              have hExp : arrLen + 50 + idx * stepΔ + idxLen * 1200 + 1120 + 34 ≤
                  arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
                dsimp only [stepΔ] at hst hArStep ⊢
                linarith only [hst, hArStep, hArMul, hleI]
              have hmc : (MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 12).memCost =
                  20 := rfl
              have hvp := haaL.2.2 idx (by rw [harrL]; exact hidx)
              have haa21 := haaL.2.1
              have haa1 := haaL.1
              dsimp only [MiniExpr.safe, MiniBinSafe, MiniExpr.eval, miniBinEval, qbSelectEnv]
              exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial, by omega⟩,
                by omega, hviP.1⟩, by linarith only [hml, hs0Max, hExp, hmc]⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hiaL, haaL, hpr, _⟩ hf' hfr => by
              have hvp := haaL.2.2 idx (by rw [harrL]; exact hidx)
              have hev : (MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 12).eval cfg
                  witBits s.mem (readEnv fp 12 s) = vi := by
                rw [miniFrameOk_readEnv_eq hfL.1]; exact hvp.2.1
              have hupd : Function.update (readEnv fp 12 s) 10 vi =
                  qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr idx
                    q1.2 vi hit0 := by
                rw [miniFrameOk_readEnv_eq hfL.1]; funext j; fin_cases j <;> rfl
              rw [hev, hupd] at hf'
              have hmc : (MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 12).memCost =
                  20 := rfl
              refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL,
                arrOk_frameDisj hfr (fun j hj => by have := hidxOrig.1; omega) hiaL,
                arrOk_frameDisj hfr (fun j hj => by have := harrOrig.1; omega) haaL,
                fun j hj => by
                  have hg := hfr.2 (hitsPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                  exact hpr j hj,
                fun h => absurd h (by decide)⟩))
      have hCAnd : MiniStateOk lib
          (seqMini (compileArgs 0
              ([.var 0, .var 1, .var 2, .var 9, .var 10, .const 8] : List (MiniExpr 12)))
            (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 11))) cfg dataBits witBits
          (Inv0 q1.2 vi hit0 (arrLen + 80 + idx * stepΔ + idxLen * 1200 + 1120) q1.1 false)
          (Inv0 q1.2 vi q2.2 (arrLen + 490 + idx * stepΔ + idxLen * 1200 + 1120) q2.1 false) 220 :=
        qb_callGate hGate (iOut := 11) (bReg := 0) (gReg := 1) (mReg := 2)
          (w1E := .var 9) (w2E := .var 10) (maskE := .const 8)
          (envOf := readEnv fp 12) (Δ := arrLen + 80 + idx * stepΔ + idxLen * 1200 + 1120)
          (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
          (fun s ⟨_, hfL, hbmL, _, _, _⟩ => by
            refine ⟨q1.1, ?_⟩
            have hml := hfL.2.2
            rw [miniFrameOk_readEnv_eq hfL.1]
            dsimp only [qbSelectBodyMem] at hs0Max
            have hleI : idx + 1 ≤ arrLen := hidx
            have hst : idx * stepΔ ≤ (arrLen - 1) * stepΔ := Nat.mul_le_mul_right _ (by omega)
            have hArStep : (arrLen - 1) * stepΔ + stepΔ = arrLen * stepΔ := by
              cases arrLen with
              | zero => exact absurd hidx (Nat.not_lt_zero _)
              | succ m => rw [Nat.add_sub_cancel, Nat.succ_mul]
            have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
              dsimp only [stepΔ]; ring
            have hExp : arrLen + 80 + idx * stepΔ + idxLen * 1200 + 1120 + 420 ≤
                arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
              dsimp only [stepΔ] at hst hArStep ⊢
              linarith only [hst, hArStep, hArMul, hleI]
            have hgl : q1.1.gates.length + 1 ≤ maxGates := by
              have h1 := hCurStats.1; rw [hTakeLen, hidxL] at h1
              have hq1g := hQ1S.2.2
              have hmul : (idx + 1) * (2 * idxLen + 2) ≤ arrLen * (2 * idxLen + 2) :=
                Nat.mul_le_mul_right _ hleI
              have hStep : idx * (2 * idxLen + 2) + (2 * idxLen + 2) =
                  (idx + 1) * (2 * idxLen + 2) := by
                rw [Nat.add_mul, Nat.one_mul]
              have hLeStep : idx * (2 * idxLen + 1) + (2 * idxLen + 1) ≤
                  (idx + 1) * (2 * idxLen + 2) := by
                linarith only [hleM, hStep]
              linarith only [h1, hq1g, hLeStep, hmul, hngLt]
            dsimp only [MiniExpr.safe, MiniExpr.eval, qbSelectEnv]
            exact ⟨hfL, trivial, trivial, lt_trans (by decide) h16W, hQ1W, hviP.2.2, by decide,
              hbmL, hgl, hQ1NW, hBM_mut' Mut' hSM, by linarith only [hml, hs0Max, hExp]⟩)
          (fun s s' qbL ⟨hlS, hfL, hbmCur, hiaL, haaL, hpr, _⟩ hbmQ hf' hfr hbm' => by
            rw [miniFrameOk_readEnv_eq hfL.1] at hbmQ hf' hfr hbm'
            dsimp only [qbSelectEnv, MiniExpr.eval] at hbmQ hf' hfr hbm'
            have hqbEq : qbL = q1.1 := builderMemOk_unique hbmQ hbmCur
            subst hqbEq
            have hq2snd : q2.2 = q1.1.nextWire := by simp [q2, qBuildGateMask, qBuildGate]
            rw [← hq2snd] at hf'
            have hupd : Function.update (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr
                arrLen hitsPtr idx q1.2 vi hit0) 11 q2.2 =
                qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr idx
                  q1.2 vi q2.2 := by funext j; fin_cases j <;> rfl
            rw [hupd] at hf'
            refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by linarith only [hf'.2.2]⟩, hbm',
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact hidxD j (by rw [← hidxL]; exact hj) hb
                · have := hidxOrig.1; omega) hiaL,
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact harrD j (by rw [← harrL]; exact hj) hb
                · have := harrOrig.1; omega) haaL,
              fun j hj => by
                have hnoB : ¬ BuilderMut bPtr gatesPtr maxGates (hitsPtr + j) := by
                  have hltS := builderMemOk_mut_lt hqb0 (a := hitsPtr + j); intro hb
                  exact absurd (hltS hb) (by omega)
                have hdisjA : ¬ (BuilderMut bPtr gatesPtr maxGates (hitsPtr + j) ∨
                    (fp ≤ hitsPtr + j ∧ hitsPtr + j < fp + 12)) :=
                  fun h => h.elim hnoB (by omega)
                have hg := hfr.2 (hitsPtr + j) (by omega) hdisjA (hm0 j (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj,
              fun h => absurd h (by decide)⟩)
      have hSt : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 7) (.var 8) : MiniExpr 12).compile 0)
            (seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits
          (Inv0 q1.2 vi q2.2 (arrLen + 490 + idx * stepΔ + idxLen * 1200 + 1120) q2.1 false)
          (Inv0 q1.2 vi q2.2 (arrLen + 516 + idx * stepΔ + idxLen * 1200 + 1120) q2.1 true) 14 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_store_le (addrE := .bin .add (.var 7) (.var 8)) (valE := .var 11)
            (envOf := readEnv fp 12) (Δ := arrLen + 490 + idx * stepΔ + idxLen * 1200 + 1120)
            (fun s ⟨hlS, hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbSelectBodyMem] at hs0Max
              have hleI : idx + 1 ≤ arrLen := hidx
              have hst : idx * stepΔ ≤ (arrLen - 1) * stepΔ := Nat.mul_le_mul_right _ (by omega)
              have hArStep : (arrLen - 1) * stepΔ + stepΔ = arrLen * stepΔ := by
                cases arrLen with
                | zero => exact absurd hidx (Nat.not_lt_zero _)
                | succ m => rw [Nat.add_sub_cancel, Nat.succ_mul]
              have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
                dsimp only [stepΔ]; ring
              have hExp : arrLen + 490 + idx * stepΔ + idxLen * 1200 + 1120 + 38 ≤
                  arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
                dsimp only [stepΔ] at hst hArStep ⊢
                linarith only [hst, hArStep, hArMul, hleI]
              have ham : (MiniExpr.bin .add (.var 7) (.var 8) : MiniExpr 12).memCost = 18 := rfl
              have hvm : (MiniExpr.var 11 : MiniExpr 12).memCost = 8 := rfl
              have hSlt : s.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
              have hAddW : hitsPtr + idx < 2 ^ cfg.W := by omega
              have hAddL : hitsPtr + idx < s.mem.length := by omega
              have h7Eq : (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr
                  idx q1.2 vi q2.2) 7 = hitsPtr := rfl
              have h8Eq : (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr
                  idx q1.2 vi q2.2) 8 = idx := rfl
              dsimp only [MiniExpr.eval, miniBinEval]; rw [h7Eq, h8Eq]
              exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, trivial, hAddW⟩, trivial, by omega,
                (hm0 idx hidx).1, by omega, Or.inr (by omega), hAddL⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hiaL, haaL, hpr, _⟩ hf' hlenGe hml' hpres hval' => by
              have hevA : (MiniExpr.bin .add (.var 7) (.var 8) : MiniExpr 12).eval cfg witBits
                  s.mem (readEnv fp 12 s) = hitsPtr + idx := by
                rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hevV : (MiniExpr.var 11 : MiniExpr 12).eval cfg witBits s.mem
                  (readEnv fp 12 s) = q2.2 := by
                rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              rw [miniFrameOk_readEnv_eq hfL.1] at hf'
              rw [hevA] at hpres hval'; rw [hevV] at hval'
              have ham : (MiniExpr.bin .add (.var 7) (.var 8) : MiniExpr 12).memCost = 18 := rfl
              have hvm : (MiniExpr.var 11 : MiniExpr 12).memCost = 8 := rfl
              have hlS' : hitsPtr + arrLen ≤ s'.mem.length := le_trans hlS hlenGe
              have hBM' := builderMemOk_frameDisj
                ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
                (fun a ha hEq => by
                  rw [hEq] at ha
                  have := builderMemOk_mut_lt hqb0 ha
                  have := hHitsS0
                  omega) hbmL
              have hia' := arrOk_frameDisj ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
                (fun j hj hEq => by
                  have := hidxOrig.1; have := hfrOrig.1; have := hHitsS0; omega) hiaL
              have haa' := arrOk_frameDisj ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
                (fun j hj hEq => by
                  have := harrOrig.1; have := hfrOrig.1; have := hHitsS0; omega) haaL
              refine ⟨hlS', ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hBM', hia', haa',
                fun j hj => by
                  have hg := hpres (hitsPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                  exact hpr j hj,
                fun _ => getElem?_some_getD hval'⟩))
      have hInc : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 12).compile 0)
            (setLocalProg 0 8)) cfg dataBits witBits
          (Inv0 q1.2 vi q2.2 (arrLen + 516 + idx * stepΔ + idxLen * 1200 + 1120) q2.1 true)
          (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 8) (e := .bin .add (.var 8) (.const 1))
            (envOf := readEnv fp 12) (Δ := arrLen + 516 + idx * stepΔ + idxLen * 1200 + 1120)
            (fun s ⟨hlS, hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbSelectBodyMem] at hs0Max
              have hleI : idx + 1 ≤ arrLen := hidx
              have hst : idx * stepΔ ≤ (arrLen - 1) * stepΔ := Nat.mul_le_mul_right _ (by omega)
              have hArStep : (arrLen - 1) * stepΔ + stepΔ = arrLen * stepΔ := by
                cases arrLen with
                | zero => exact absurd hidx (Nat.not_lt_zero _)
                | succ m => rw [Nat.add_sub_cancel, Nat.succ_mul]
              have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
                dsimp only [stepΔ]; ring
              have hExp : arrLen + 516 + idx * stepΔ + idxLen * 1200 + 1120 + 26 ≤
                  arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
                dsimp only [stepΔ] at hst hArStep ⊢
                linarith only [hst, hArStep, hArMul, hleI]
              have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 12).memCost = 12 := rfl
              have hidx1W : idx + 1 < 2 ^ cfg.W := by
                have := harrOrig.2.1; rw [harrL] at this; omega
              exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, h1W, by
                dsimp only [MiniBinSafe, MiniExpr.eval, qbSelectEnv]; exact hidx1W⟩, by omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hiaL, haaL, hpr, hprIdx⟩ hf' hfr => by
              have hev : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 12).eval cfg witBits
                  s.mem (readEnv fp 12 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hupd : Function.update (readEnv fp 12 s) 8 (idx + 1) =
                  qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr (idx + 1)
                    q1.2 vi q2.2 := by
                rw [miniFrameOk_readEnv_eq hfL.1]; funext j; fin_cases j <;> rfl
              rw [hev, hupd] at hf'
              have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 12).memCost = 12 := rfl
              have hExp : arrLen + 516 + idx * stepΔ + idxLen * 1200 + 1120 + 12 + 10 =
                  arrLen + 32 + (idx + 1) * stepΔ := by dsimp only [stepΔ]; ring
              have hVarS' : Var s' = arrLen - (idx + 1) := by
                have hg := hf'.1.2.2.2 ⟨8, by decide⟩
                simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
              refine ⟨⟨idx + 1, q1.2, vi, q2.2, hidx, le_trans hlS hfr.1,
                ⟨hf'.1, hf'.2.1, by
                  have hml := hf'.2.2; rw [hmc, hExp] at hml; exact hml⟩,
                hm0,
                (by
                  change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates nxt.1
                  rw [← hQ2.1]
                  exact builderMemOk_frameDisj hfr
                    (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL),
                arrOk_frameDisj hfr (fun j hj => by have := hidxOrig.1; omega) hiaL,
                arrOk_frameDisj hfr (fun j hj => by have := harrOrig.1; omega) haaL,
                fun j hj => by
                  have hg := hfr.2 (hitsPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
                  · rw [hpr j hlt]
                    have hElem : (curF (idx + 1)).2[j]'(by
                        have hs :=
                          (qSelectFold_stats idxBits qb (arr.zipIdx.take (idx + 1))).2.2.1
                        rw [hs, List.length_take, List.length_zipIdx, harrL]
                        exact Nat.lt_of_lt_of_le hj (Nat.le_min.mpr ⟨le_rfl, hidx⟩)) =
                        cur.2[j]'(by rw [hCurStats.2.2.1, hTakeLen]; exact hlt) := by
                      simp only [nxt] at hQ2
                      simp only [hQ2.2]
                      exact List.getElem_append_left
                        (by rw [hCurStats.2.2.1, hTakeLen]; exact hlt)
                    exact hElem.symm
                  · have hL1 : cur.2.length = idx := by rw [hCurStats.2.2.1, hTakeLen]
                    have hprI := hprIdx rfl
                    rw [← heq] at hprI
                    rw [hprI]
                    have hElem : (curF (idx + 1)).2[j]'(by
                        have hs :=
                          (qSelectFold_stats idxBits qb (arr.zipIdx.take (idx + 1))).2.2.1
                        rw [hs, List.length_take, List.length_zipIdx, harrL]
                        exact Nat.lt_of_lt_of_le hj (Nat.le_min.mpr ⟨le_rfl, hidx⟩)) =
                        q2.2 := by
                      simp only [nxt] at hQ2
                      simp only [hQ2.2]
                      rw [List.getElem_append_right (by rw [hL1]; omega)]
                      have hSub0 : j - cur.2.length = 0 := by omega
                      simp only [hSub0, List.getElem_singleton]
                    exact hElem.symm⟩,
                by rw [hVarS', hVarSc]; omega⟩))
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
        (miniStateOk_seq hCEq (miniStateOk_seq hLdV (miniStateOk_seq hCAnd
          (miniStateOk_seq hSt hInc)))))
        he' hc' hrel' hlen' hpc' ⟨hlenS, hf, hbm, hia, haa, hpref, fun h => absurd h (by decide)⟩
        hcont'
    have hLoop : MiniStateOk lib (whileMini (qbSelectCond.compile 0) stepProg)
        cfg dataBits witBits LoopInv LoopPost ((arrLen + 1) * (idxLen * 700 + 1441)) :=
      have hTs : 9 + (idxLen * 700 + 1430) + 2 ≤ idxLen * 700 + 1441 := by omega
      miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
        (fun s _ => by
          have hcT : qbSelectCond.timeCost = 9 := rfl
          have hSub : Var s ≤ arrLen := Nat.sub_le _ _
          rw [hcT]; exact Nat.mul_le_mul (Nat.add_le_add_right hSub 1) hTs)
        (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 12) qbSelectCond
          (idxLen * 700 + 1430) vs cs
          (fun s hi => by
            rcases hi with ⟨idx, _, _, _, hle, _, hf, _, _, _, _, _⟩
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbSelectBodyMem] at hs0Max
            have hcM : qbSelectCond.memCost = 18 := rfl
            have hExp : arrLen + 32 + idx * stepΔ + 18 + 12 ≤
                arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
              have hst : idx * stepΔ ≤ arrLen * stepΔ := Nat.mul_le_mul_right _ hle
              have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
                dsimp only [stepΔ]; ring
              linarith only [hst, hArMul, Nat.zero_le arrLen]
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
          hBodyOk
          (fun s s1 ⟨idx, a0, b0, c0, hle, hlenS, hf, hm0, hbm, _, _, hpr⟩ hfr _ hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hEq : idx = arrLen := by
              change (if idx < arrLen then 1 else 0) = 0 at hev0
              by_contra hne; rw [if_pos (by omega)] at hev0; omega
            subst idx
            have hTake : arr.zipIdx.take arrLen = arr.zipIdx := by
              rw [← harrL, ← List.length_zipIdx, List.take_length]
            have hStats := qSelectFold_stats idxBits qb arr.zipIdx
            rw [List.length_zipIdx, harrL] at hStats
            have hcM : qbSelectCond.memCost = 18 := rfl
            have hlenS1 : hitsPtr + arrLen ≤ s1.mem.length := le_trans hlenS hfr.1
            have hS1W : s1.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
              have := hf.2.2; dsimp only [qbSelectBodyMem] at hs0Max
              have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
                dsimp only [stepΔ]; ring
              have hExp : arrLen + 32 + arrLen * stepΔ + 18 ≤
                  arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
                linarith only [hArMul, Nat.zero_le arrLen]
              omega) cfg.hMaxW
            refine ⟨a0, b0, c0, hlenS1,
              ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩,
              hm0, ?_, ?_⟩
            · rw [← hTake]; exact builderMemOk_frameFalse hfr hbm
            · refine ⟨by rw [hStats.2.2.1]; exact hlenS1,
                by rw [hStats.2.2.1]; exact by omega, fun q hq => ?_⟩
              rw [hStats.2.2.1] at hq
              have hm := memFrame_false_range_getD hfr
                (fun u hu => ⟨by omega, (hm0 u hu).2⟩) q hq
              have hinv := hpr q hq
              have hnwQ : (arr.zipIdx.foldl (qSelectStep idxBits) (qb, [])).2[q]'(by
                  rw [hStats.2.2.1]; exact hq) < 2 ^ cfg.W := by
                have hlt := hStats.2.2.2 q (by rw [hStats.2.2.1]; exact hq)
                have hMul : arrLen * (2 * idxBits.length + 1) ≤ arrLen * (2 * idxLen + 2) := by
                  rw [hidxL]; exact Nat.mul_le_mul_left arrLen (by omega)
                omega
              exact ⟨(hm0 q hq).2, (by
                rw [hm.2.2]
                have hTake : arr.zipIdx.take arrLen = arr.zipIdx :=
                  List.take_of_length_le (by rw [List.length_zipIdx, harrL])
                simpa only [curF, hTake] using hinv),
                hnwQ⟩)
          (fun s s1 ⟨idx, a0, b0, c0, hle, hlenS, hf, hm0, hbm, hia, haa, hpr⟩
              hfr _ hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hLt : idx < arrLen := by
              change (if idx < arrLen then 1 else 0) ≠ 0 at hevnz
              by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
            have hcM : qbSelectCond.memCost = 18 := rfl
            have hVs : Var s = arrLen - idx := by
              have hg := hf.1.2.2.2 ⟨8, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            have hVs1 : Var s1 = arrLen - idx := by
              have hg := hfs.2.2.2 ⟨8, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            refine ⟨⟨idx, a0, b0, c0, hLt, le_trans hlenS hfr.1,
              ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩, hm0,
              builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hia,
              arrOk_frameFalse hfr haa, fun j hj => ?_⟩, by omega⟩
            have hm := memFrame_false_range_getD hfr
              (fun u hu => ⟨by omega, (hm0 u hu).2⟩) j (by omega)
            rw [hm.2.2]; exact hpr j hj)
          (fun _ s' _ hi => by
            rcases hi with ⟨idx', _, _, _, hle', _, hf', _, _, _, _, _⟩
            have := hf'.2.2; dsimp only [qbSelectBodyMem] at hs0Max
            have hExp : arrLen + 32 + idx' * stepΔ + 4 ≤
                arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
              have hst : idx' * stepΔ ≤ arrLen * stepΔ := Nat.mul_le_mul_right _ hle'
              have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
                dsimp only [stepΔ]; ring
              linarith only [hst, hArMul, Nat.zero_le arrLen]
            exact ⟨hf'.1.1.hLen, by omega⟩)
          (fun _ p ⟨idx, a0, b0, c0, hlt, hl, hf, hm0, hbm, hia, haa, hpr⟩ =>
            ⟨idx, a0, b0, c0, hlt, hl, mutFrameInv_with_pc p hf, hm0, hbm, hia, haa, hpr⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨idx, a0, b0, c0, hle, hl, hf, hm0, hbm, hia, haa, hpr⟩ =>
            ⟨idx, a0, b0, c0, hle, hl, mutFrameInv_with_pc p hf, hm0, hbm, hia, haa, hpr⟩)
          (fun _ p ⟨a0, b0, c0, hl, hf, hm0, hbm, hha⟩ =>
            ⟨a0, b0, c0, hl, mutFrameInv_with_pc p hf, hm0, hbm, hha⟩)
          (fun _ hbp => by
            rcases hbp with ⟨idx, _, _, _, hlt, _, hf, _, _, _, _, _⟩
            have hg := hf.1.2.2.2 ⟨8, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
            exact Nat.sub_pos_of_lt hlt))
    set r1 := arr.zipIdx.foldl (qSelectStep idxBits) (qb, [])
    have hR1Stats := qSelectFold_stats idxBits qb arr.zipIdx
    rw [List.length_zipIdx, harrL] at hR1Stats
    let resP := qFoldListPure r1.1 r1.2 14 0
    have hCFold : MiniStateOk lib
        (seqMini (compileArgs 0
            ([.var 0, .var 1, .var 2, .var 7, .var 6, .const 14,
              .const 0] : List (MiniExpr 12)))
          (seqMini [⟨.call, qbFoldOff⟩] (setLocalProg 0 11))) cfg dataBits witBits
        LoopPost
        (fun s => ∃ eq0 vw0, St arrLen eq0 vw0 resP.2
            (arrLen * 501 + 430 + arrLen * stepΔ) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
        (arrLen * 280 + 430) :=
      qb_callFold hFold (iOut := 11) (bReg := 0) (gReg := 1) (mReg := 2)
        (wsE := .var 7) (lenE := .var 6) (maskE := .const 14) (initE := .const 0)
        (envOf := readEnv fp 12) (Δ := arrLen + 50 + arrLen * stepΔ) (maxLen := arrLen)
        (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
        (fun s ⟨a0, b0, c0, hl, hf, hm0, hbm, hha⟩ => by
          refine ⟨r1.1, r1.2, ?_⟩
          rw [miniFrameOk_readEnv_eq hf.1]
          have hml := hf.2.2; dsimp only [qbSelectBodyMem] at hs0Max
          have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
            dsimp only [stepΔ]; ring
          have hExp : arrLen + 50 + arrLen * stepΔ + arrLen * 500 + 390 ≤
              arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
            linarith only [hArMul, Nat.zero_le arrLen]
          have hmul : arrLen * (2 * idxLen + 1) + arrLen = arrLen * (2 * idxLen + 2) := by ring
          have hgl : r1.1.gates.length + arrLen ≤ maxGates := by
            have h1 := hR1Stats.1; rw [hidxL] at h1; dsimp only [r1]; omega
          have hnw : r1.1.nextWire + arrLen < 2 ^ cfg.W := by
            have h2 := hR1Stats.2.1; rw [hidxL] at h2; dsimp only [r1]; omega
          have hhaD : ∀ j, j < arrLen → ¬ BuilderMut bPtr gatesPtr maxGates (hitsPtr + j) :=
            fun j hj hbA => by have hlt := builderMemOk_mut_lt hqb0 hbA; omega
          have h14W : 14 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
          exact ⟨hf, trivial, trivial, h14W, h0W, le_rfl,
            by dsimp only [MiniExpr.eval]; decide, h0W,
            hR1Stats.2.2.1, hha, hhaD, hbm, hgl, hnw, hBM_mut' Mut' hSM,
            by linarith only [hml, hs0Max, hExp]⟩)
        (fun s s' qbL wsL ⟨a0, b0, c0, hl, hf, hm0, hbm, hha⟩ hwlL hwaL hbmL hf' _ hbm' => by
          rw [miniFrameOk_readEnv_eq hf.1] at hwlL hwaL hbmL hf' hbm'
          dsimp only [MiniExpr.eval, qbSelectEnv] at hwlL hwaL hf' hbm'
          have hqbEq : qbL = r1.1 := builderMemOk_unique hbmL hbm
          have hwsEq : wsL = r1.2 := List.ext_getElem (hwlL.trans hR1Stats.2.2.1.symm)
            fun j hj1 hj2 => (hwaL.2.2 j hj1).2.1.symm.trans (hha.2.2 j hj2).2.1
          subst hqbEq hwsEq
          change MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
            (Function.update (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen
              hitsPtr arrLen a0 b0 c0) 11 resP.2) vs cs
            (arrLen + 50 + arrLen * stepΔ + arrLen * 500 + 380) s' at hf'
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates resP.1 at hbm'
          have hupd : Function.update (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr
              arrLen hitsPtr arrLen a0 b0 c0) 11 resP.2 =
              qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen hitsPtr arrLen
                a0 b0 resP.2 := by funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hExp : arrLen + 50 + arrLen * stepΔ + arrLen * 500 + 380 =
              arrLen * 501 + 430 + arrLen * stepΔ := by ring
          exact ⟨a0, b0, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩,
            hbm'⟩)
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 0) freeFrameProg)
        cfg dataBits witBits
        (fun s => ∃ eq0 vw0, St arrLen eq0 vw0 resP.2
            (arrLen * 501 + 430 + arrLen * stepΔ) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 12)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBSelectArrPost cfg orig.mem argsL s'.mem res) 6 := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨eq0, vw0, hlp⟩ hcont'
      have hR : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
        mutStateOk_returnExpr_shrink (lib := lib) hSM hMutB
        (P := fun s => St arrLen eq0 vw0 resP.2 (arrLen * 501 + 430 + arrLen * stepΔ) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
        (e := (.var 11 : MiniExpr 12)) (envOf := readEnv fp 12)
        (Δ := arrLen * 501 + 430 + arrLen * stepΔ)
        (PostMem := fun _ a m' r' => QBSelectArrPost cfg orig.mem a m' r') (args := argsL)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbSelectBodyMem] at hs0Max
          have hmc : (MiniExpr.var 11 : MiniExpr 12).memCost = 8 := rfl
          have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
            dsimp only [stepΔ]; ring
          have hExp : arrLen * 501 + 430 + arrLen * stepΔ + 8 + 12 ≤
              arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
            linarith only [hArMul, Nat.zero_le arrLen]
          exact ⟨hf, trivial, by omega⟩)
        (fun s s' ⟨hf, hbm⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 11 : MiniExpr 12).eval cfg witBits s.mem (readEnv fp 12 s) =
              resP.2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, idxPtr, idxLen, arrPtr, arrLen, resP.2, rfl, rfl,
            fun qb1 iB1 a1 hil hal hia haa hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          have hiEq : iB1 = idxBits := List.ext_getElem (hil.trans hidxL.symm) fun j hj1 hj2 =>
            (hia.2.2 j hj1).2.1.symm.trans (hidxOrig.2.2 j hj2).2.1
          have haEq : a1 = arr := List.ext_getElem (hal.trans harrL.symm) fun j hj1 hj2 =>
            (haa.2.2 j hj1).2.1.symm.trans (harrOrig.2.2 j hj2).2.1
          rw [hqbEq, hiEq, haEq]
          have hEqSel := qBuildSelectFromArray_eq qb idxBits arr
          change resP = qBuildSelectFromArray qb idxBits arr at hEqSel
          rw [← hEqSel]
          exact ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
      exact (miniStateOk_mono (fun _ h => h)
        (fun s' ⟨res, hok, hfr, hml, hpost⟩ => by
          have hmc : (MiniExpr.var 11 : MiniExpr 12).memCost = 8 := rfl
          have hArMul : arrLen * stepΔ = arrLen * idxLen * 1200 + arrLen * 1626 := by
            dsimp only [stepΔ]; ring
          have hExp : arrLen * 501 + 430 + arrLen * stepΔ + 8 + 4 ≤
              arrLen * idxLen * 1200 + arrLen * 2200 + 500 := by
            linarith only [hArMul, Nat.zero_le arrLen]
          exact ⟨res, hok, hfr, (by
            dsimp only [bodyMem, argsL, qbSelectBodyMem, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            linarith only [hml, hmc, hExp]), hpost⟩)
        (by decide) hR) he' hc' hrel' hlen' hpc' hlp hcont'
    intro code_ hxt_
    refine (miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_seq hSIdx (miniStateOk_seq
        (miniStateOk_mono (fun _ ⟨hl, hf, hm0, hbm, hia, haa⟩ => ⟨0, 0, 0, 0, Nat.zero_le _, hl,
          by simpa using hf, hm0, by simpa [curF] using hbm, hia, haa,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩) (fun _ h => h) le_rfl hLoop)
        (miniStateOk_seq hCFold hRet)))) hxt_
    have hMul : (arrLen + 1) * (idxLen * 700 + 1441) =
        arrLen * idxLen * 700 + arrLen * 1441 + idxLen * 700 + 1441 := by ring
    linarith only [hMul, Nat.zero_le arrLen]
  have hBodyAll : MiniStateOk lib (qbSelectBody qbGateOff qbFoldOff qbEqConstBEOff)
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 12 s0
          (qbSelectEnv bPtr gatesPtr maxGates idxPtr idxLen arrPtr arrLen 0 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 12)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBSelectArrPost cfg orig.mem argsL s'.mem res)
      (bodyTime argsL) := by
    have hBudT : 10 + (arrLen * idxLen * 700 + arrLen * 1730 + idxLen * 700 + 1885) ≤
        bodyTime argsL := by
      dsimp only [bodyTime, qbSelectBodyTime, argsL, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      linarith only
    intro code_ hxt_
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h) hBudT
      (miniStateOk_seq hAl (fun {c2} he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨hP, M', hS, hS0, hRest⟩
          hcont2 =>
        hAfterAlloc hP M' hS hS0 he2 hc2 hr2 hl2 hp2 hRest hcont2)) hxt_
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hidx0, hmsEq ▸ harr0⟩ hcont

theorem qb_callSelectArr {lib : List MiniInstr}
    {qbGateOff qbFoldOff qbEqConstBEOff qbSelectOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hSel : MiniMutSubSpec (qbSelectArrCode qbGateOff qbFoldOff qbEqConstBEOff) lib qbSelectOff
      cfg dataBits witBits builderMutOf (QBSelectArrPre cfg) (QBSelectArrPost cfg)
      (fun a => qbSelectMem (a.getD 4 0) (a.getD 6 0))
      (fun a => qbSelectTime (a.getD 4 0) (a.getD 6 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {idxE idxLenE arrE arrLenE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxIdxLen maxArrLen : ℕ}
    (hArgsMem : argsMemCost
      [.var bReg, .var gReg, .var mReg, idxE, idxLenE, arrE, arrLenE] ≤ 56)
    (hArgsTime : argsTimeCost
      [.var bReg, .var gReg, .var mReg, idxE, idxLenE, arrE, arrLenE] ≤ 28)
    (hP : ∀ s, P s → ∃ qb idxBits arr,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let idxPtr := idxE.eval cfg witBits s.mem env
      let idxLen := idxLenE.eval cfg witBits s.mem env
      let arrPtr := arrE.eval cfg witBits s.mem env
      let arrLen := arrLenE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      idxE.safe cfg witBits s.mem env ∧ idxLenE.safe cfg witBits s.mem env ∧
      arrE.safe cfg witBits s.mem env ∧ arrLenE.safe cfg witBits s.mem env ∧
      idxLen ≤ maxIdxLen ∧ arrLen ≤ maxArrLen ∧
      idxBits.length = idxLen ∧ arr.length = arrLen ∧
      ArrOk cfg s.mem idxPtr idxBits ∧ ArrOk cfg s.mem arrPtr arr ∧
      (∀ j, j < idxLen → ¬ BuilderMut bPtr gatesPtr maxGates (idxPtr + j)) ∧
      (∀ j, j < arrLen → ¬ BuilderMut bPtr gatesPtr maxGates (arrPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + arrLen * (2 * idxLen + 2) ≤ maxGates ∧
      qb.nextWire + arrLen * (2 * idxLen + 2) < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxArrLen * maxIdxLen * 1200 + maxArrLen * 2200 + 700 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb idxBits arr, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let idxPtr := idxE.eval cfg witBits s.mem env
      let idxLen := idxLenE.eval cfg witBits s.mem env
      let arrPtr := arrE.eval cfg witBits s.mem env
      let arrLen := arrLenE.eval cfg witBits s.mem env
      idxBits.length = idxLen → arr.length = arrLen →
      ArrOk cfg s.mem idxPtr idxBits → ArrOk cfg s.mem arrPtr arr →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildSelectFromArray qb idxBits arr
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + maxArrLen * maxIdxLen * 1200 + maxArrLen * 2200 + 690) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib (seqMini (compileArgs 0
        [.var bReg, .var gReg, .var mReg, idxE, idxLenE, arrE, arrLenE])
        (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q
      (maxArrLen * maxIdxLen * 700 + maxArrLen * 1730 + maxIdxLen * 700 + 1985) := by
  let argEs : List (MiniExpr K) :=
    [.var bReg, .var gReg, .var mReg, idxE, idxLenE, arrE, arrLenE]
  have hAM : argsMemCost argEs ≤ 56 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 28 := hArgsTime
  have hTm :
      argsTimeCost argEs + (maxArrLen * maxIdxLen * 700 + maxArrLen * 1730 +
        maxIdxLen * 700 + 1945) + 7 ≤
        maxArrLen * maxIdxLen * 700 + maxArrLen * 1730 + maxIdxLen * 700 + 1985 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hSel (fun _ _ _ hfr => qbSelectArrPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbSelectArrPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbSelectArrPost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbSelectArrPost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxArrLen * maxIdxLen * 1200 + maxArrLen * 2200 + 620)
    (maxTime := maxArrLen * maxIdxLen * 700 + maxArrLen * 1730 + maxIdxLen * 700 + 1945)
    (fun s hs => by
      obtain ⟨qb, idxBits, arr, hf, hi, hil, ha, hal, hmi, hma, hixL, harL, hia, haa, hid, had,
        hqb, hng, hnw, hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, idxE.eval cfg witBits s.mem (envOf s),
            idxLenE.eval cfg witBits s.mem (envOf s), arrE.eval cfg witBits s.mem (envOf s),
            arrLenE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hi, hil, ha, hal]
      refine ⟨hf, hSafe, fun a ha' => ?_,
        ⟨_, _, _, _, _, _, _, qb, idxBits, arr, hEv, hixL, harL, hia, haa, hid, had, hqb,
          hng, hnw⟩,
        by
           let idxLen := idxLenE.eval cfg witBits s.mem (envOf s)
           let arrLen := arrLenE.eval cfg witBits s.mem (envOf s)
           rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
             Option.getD_some, qbSelectMem, qbSelectBodyMem]
           have hmul : arrLen * idxLen ≤ maxArrLen * maxIdxLen := Nat.mul_le_mul hma hmi
           nlinarith only [hma, hmi, hmul],
        by
           let idxLen := idxLenE.eval cfg witBits s.mem (envOf s)
           let arrLen := arrLenE.eval cfg witBits s.mem (envOf s)
           rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
             Option.getD_some, qbSelectTime, qbSelectBodyTime]
           have hmul : arrLen * idxLen ≤ maxArrLen * maxIdxLen := Nat.mul_le_mul hma hmi
           nlinarith only [hma, hmi, hmul, hAT],
        by
           let idxLen := idxLenE.eval cfg witBits s.mem (envOf s)
           let arrLen := arrLenE.eval cfg witBits s.mem (envOf s)
           rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
             Option.getD_some, qbSelectMem, qbSelectBodyMem] at hmm ⊢
           have hmul : arrLen * idxLen ≤ maxArrLen * maxIdxLen := Nat.mul_le_mul hma hmi
           nlinarith only [hma, hmi, hmul, hmm, hAM]⟩
      dsimp only [builderMutOf] at ha'; rw [hEv] at ha'; exact hmut a (by simpa using ha'))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, idxBits, arr, _, _, _, _, _, _, _, hixL, harL, hia, haa, _, _, hqb,
        _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, iP, iL, aP, aL, rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, idxE.eval cfg witBits s.mem (envOf s),
            idxLenE.eval cfg witBits s.mem (envOf s), arrE.eval cfg witBits s.mem (envOf s),
            arrLenE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      subst e0 e1 e2 e3 e4 e5 e6 hr
      have hres := hfn qb idxBits arr hixL harL hia haa hqb
      have hWOutEq : (qBuildSelectFromArray qb idxBits arr).2 = rv := hres.1.symm
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut (qBuildSelectFromArray qb idxBits arr).2) vs cs
          (Δ + maxArrLen * maxIdxLen * 1200 + maxArrLen * 2200 + 690) s' := by
        rw [hWOutEq]; exact ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb idxBits arr hs hixL harL hia haa hqb hf'' hfr' hres.2))) hxt_

def qMaskFoldStep (vecW ws : List ℕ) (acc : QCircuitBuilder × ℕ) (i : ℕ) :
    QCircuitBuilder × ℕ :=
  let (bi, iGe) := qBuildLtVecBE acc.1 vecW (qBuildConstVecBE vecW.length (i + 1))
  let (bi2, nw) := qBuildGateMask bi (ws.getD i 0) (ws.getD i 0) 3
  let (bi3, niGe) := qBuildGateMask bi2 iGe iGe 3
  let (bi4, okI) := qBuildGateMask bi3 niGe nw 14
  qBuildGateMask bi4 acc.2 okI 8

theorem qMaskFold_stats (vecW ws : List ℕ) (b : QCircuitBuilder) (initW : ℕ) (is : List ℕ) :
    (is.foldl (qMaskFoldStep vecW ws) (b, initW)).1.gates.length ≤
      b.gates.length + is.length * (6 * vecW.length + 4) ∧
    (is.foldl (qMaskFoldStep vecW ws) (b, initW)).1.nextWire ≤
      b.nextWire + is.length * (6 * vecW.length + 4) ∧
    (is.foldl (qMaskFoldStep vecW ws) (b, initW)).2 <
      max (initW + 1) (b.nextWire + is.length * (6 * vecW.length + 4)) := by
  induction is generalizing b initW with
  | nil => exact ⟨by simp, by simp, by simp⟩
  | cons i is ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hltG := qBuildLtVecBE_gates_len b vecW (qBuildConstVecBE vecW.length (i + 1))
    have hltN := qBuildLtVecBE_nextWire b vecW (qBuildConstVecBE vecW.length (i + 1))
    set r := qMaskFoldStep vecW ws (b, initW) i
    have hrG : r.1.gates.length ≤ b.gates.length + (6 * vecW.length + 4) := by
      dsimp only [r, qMaskFoldStep, qBuildGateMask, qBuildGate]
      simp only [List.length_append, List.length_singleton]; omega
    have hrN : r.1.nextWire ≤ b.nextWire + (6 * vecW.length + 4) := by
      dsimp only [r, qMaskFoldStep, qBuildGateMask, qBuildGate]
      omega
    have hrW : r.2 < b.nextWire + (6 * vecW.length + 4) := by
      dsimp only [r, qMaskFoldStep, qBuildGateMask, qBuildGate]
      omega
    have hsub := ih r.1 r.2
    rcases hsub with ⟨hs1, hs2, hs3⟩
    have hProd : (r.1, r.2) = r := rfl
    rw [hProd] at hs1 hs2 hs3
    rw [Nat.add_mul, Nat.one_mul]
    exact ⟨by omega, by omega, by omega⟩

/-- Range fold implementing `padOk` and `yMaskOk` in `buildQStepCircuit`.
Args: `[bPtr, gatesPtr, maxGates, vecPtr, bw, wsPtr, k]`.
Locals (`K = 14`): `0..6: args, 7: accW, 8: idx, 9: cPtr, 10: iGe, 11: wi, 12: nw, 13: niGe`. -/
def qbMaskFoldCond : MiniExpr 14 := .bin .lt (.var 8) (.var 6)

def qbMaskGate (qbGateOff iOut : ℕ) (w1E w2E maskE : MiniExpr 14) : List MiniInstr :=
  seqMini (compileArgs 0 [.var 0, .var 1, .var 2, w1E, w2E, maskE])
    (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 iOut))

def qbMaskFoldBody (qbConstBEOff qbGateOff qbLtOff : ℕ) : List MiniInstr :=
  let sAcc := seqMini ((MiniExpr.const 1 : MiniExpr 14).compile 0) (setLocalProg 0 7)
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 8)
  let sP1 := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0)
    (setLocalProg 0 9)
  let cConst := seqMini (compileArgs 0 ([.var 4, .var 9] : List (MiniExpr 14)))
    (seqMini [⟨.call, qbConstBEOff⟩] (setLocalProg 0 9))
  let cLt := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 3, .var 9, .var 4] : List (MiniExpr 14)))
    (seqMini [⟨.call, qbLtOff⟩] (setLocalProg 0 10))
  let ldW := seqMini ((MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 14).compile 0)
    (setLocalProg 0 11)
  let cNot1 := qbMaskGate qbGateOff 12 (.var 11) (.var 11) (.const 3)
  let cNot2 := qbMaskGate qbGateOff 13 (.var 10) (.var 10) (.const 3)
  let cOr := qbMaskGate qbGateOff 10 (.var 13) (.var 12) (.const 14)
  let cAnd := qbMaskGate qbGateOff 7 (.var 7) (.var 10) (.const 8)
  let inc := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0)
    (setLocalProg 0 8)
  let lp := whileMini (qbMaskFoldCond.compile 0)
    (seqMini sP1 (seqMini cConst (seqMini cLt (seqMini ldW
      (seqMini cNot1 (seqMini cNot2 (seqMini cOr (seqMini cAnd inc))))))))
  let ret := seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg
  seqMini sAcc (seqMini sIdx (seqMini lp ret))

def qbMaskFoldCode (qbConstBEOff qbGateOff qbLtOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 14) (qbMaskFoldBody qbConstBEOff qbGateOff qbLtOff)

def qbMaskFoldBodyMem (bw k : ℕ) : ℕ := k * bw * 2700 + k * 2400 + 800
def qbMaskFoldBodyTime (bw k : ℕ) : ℕ := k * bw * 1460 + k * 2650 + bw * 1460 + 2700
def qbMaskFoldMem (bw k : ℕ) : ℕ := 14 + 4 + 14 * 7 + qbMaskFoldBodyMem bw k
def qbMaskFoldTime (bw k : ℕ) : ℕ := 2 + 6 * 7 + qbMaskFoldBodyTime bw k

def qbMaskFoldEnv (bPtr gatesPtr maxGates vecPtr bw wsPtr k accW idx cPtr iGe wi
    nw niGe : ℕ) : Fin 14 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => vecPtr
  | ⟨4, _⟩ => bw
  | ⟨5, _⟩ => wsPtr
  | ⟨6, _⟩ => k
  | ⟨7, _⟩ => accW
  | ⟨8, _⟩ => idx
  | ⟨9, _⟩ => cPtr
  | ⟨10, _⟩ => iGe
  | ⟨11, _⟩ => wi
  | ⟨12, _⟩ => nw
  | ⟨13, _⟩ => niGe

def QBMaskFoldPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates vecPtr bw wsPtr k qb vecW ws,
    args = [bPtr, gatesPtr, maxGates, vecPtr, bw, wsPtr, k] ∧
    vecW.length = bw ∧ ws.length = k ∧
    ArrOk cfg mem vecPtr vecW ∧ ArrOk cfg mem wsPtr ws ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (vecPtr + j)) ∧
    (∀ j, j < k → ¬ BuilderMut bPtr gatesPtr maxGates (wsPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + k * (6 * bw + 4) ≤ maxGates ∧
    qb.nextWire + k * (6 * bw + 4) < 2 ^ cfg.W

def QBMaskFoldPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates vecPtr bw wsPtr k resW,
    args = [bPtr, gatesPtr, maxGates, vecPtr, bw, wsPtr, k] ∧ res = [resW] ∧
    ∀ qb vecW ws, vecW.length = bw → ws.length = k →
      ArrOk cfg m0 vecPtr vecW → ArrOk cfg m0 wsPtr ws →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := (List.range k).foldl (qMaskFoldStep vecW ws) (qb, 1)
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbMaskFoldPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBMaskFoldPre cfg m0.mem args) :
    QBMaskFoldPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, vP, bw, wP, k, qb, vW, ws, ha, hvl, hwl, hva, hwa, hvd, hwd,
    hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, vP, bw, wP, k, qb, vW, ws, ha, hvl, hwl, arrOk_frameFalse hfr hva,
    arrOk_frameFalse hfr hwa, hvd, hwd, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbMaskFoldPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBMaskFoldPre cfg m.mem args) :
    QBMaskFoldPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbMaskFoldPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbMaskFoldPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBMaskFoldPost cfg m1.mem args m2.mem res) :
    QBMaskFoldPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, vP, bw, wP, k, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, vP, bw, wP, k, rW, ha, hr, fun qb vW ws hvl hwl hva hwa hqb =>
    hfn qb vW ws hvl hwl (arrOk_frameFalse h01 hva) (arrOk_frameFalse h01 hwa)
      (builderMemOk_frameFalse h01 hqb)⟩

theorem qbMaskFoldPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBMaskFoldPost cfg m0.mem args m1.mem res) :
    QBMaskFoldPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, vP, bw, wP, k, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, vP, bw, wP, k, rW, ha, hr, fun qb vW ws hvl hwl hva hwa hqb => ?_⟩
  have h1 := hfn qb vW ws hvl hwl hva hwa hqb
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbMaskFold_execOk {lib : List MiniInstr}
    {qbConstBEOff qbGateOff qbLtOff : ℕ} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hConst : MiniSubSpec qbConstBECode lib qbConstBEOff cfg dataBits witBits
      (fun _ a => QBConstBEPre cfg a) (fun m0 a m' r' => QBConstBEPost cfg m0 m' a r')
      (fun a => qbConstBEMem (a.getD 0 0)) (fun a => qbConstBETime (a.getD 0 0)))
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hLt : MiniMutSubSpec (qbLtVecBECode qbGateOff) lib qbLtOff cfg dataBits witBits
      builderMutOf (QBLtVecBEPre cfg) (QBLtVecBEPost cfg)
      (fun a => qbLtVecBEMem (a.getD 5 0)) (fun a => qbLtVecBETime (a.getD 5 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbMaskFoldCode qbConstBEOff qbGateOff qbLtOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBMaskFoldPre cfg s.mem args ∧
          s.mem.length + qbMaskFoldMem (args.getD 4 0) (args.getD 6 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbMaskFoldMem (args.getD 4 0) (args.getD 6 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBMaskFoldPost cfg s.mem args s'.mem res)
        (fun _ => qbMaskFoldTime (args.getD 4 0) (args.getD 6 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbMaskFoldBodyMem (a.getD 4 0) (a.getD 6 0)
  let bodyTime : List ℕ → ℕ := fun a => qbMaskFoldBodyTime (a.getD 4 0) (a.getD 6 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 7) (K := 14) bodyMem
    bodyTime (MutOf := builderMutOf) (PreMem := QBMaskFoldPre cfg) (PostMem := QBMaskFoldPost cfg)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, vecPtr, bw, wsPtr, k, qb, vecW, ws,
    rfl, hvl, hwl, hvOrig, hwOrig, hvd, hwd, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hv0 := arrOk_frameFalse hfrOrig hvOrig
  have hw0 := arrOk_frameFalse hfrOrig hwOrig
  have henv0 : (fun j : Fin 14 =>
      ([bPtr, gatesPtr, maxGates, vecPtr, bw, wsPtr, k] : List ℕ).getD j.1 0) =
      qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k 0 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbMaskFoldBodyMem bw k ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h16W : 16 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have hbwW : bw < 2 ^ cfg.W := by have := hvOrig.2.1; omega
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, vecPtr, bw, wsPtr, k]
  have hBM_mut : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 14) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun a ha => ⟨hmut0 a ha, by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  let St := fun accW idx cP iG wi nw nG Δ s =>
    MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 14 s0
      (qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k accW idx cP iG wi nw nG) vs cs Δ s
  have hSAcc : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 14).compile 0) (setLocalProg 0 7))
      cfg dataBits witBits
      (fun s => St 0 0 0 0 0 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem vecPtr vecW ∧ ArrOk cfg s.mem wsPtr ws)
      (fun s => St 1 0 0 0 0 0 0 12 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem vecPtr vecW ∧ ArrOk cfg s.mem wsPtr ws) 6 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 7) (e := .const 1) (envOf := readEnv fp 14) (Δ := 0)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
          have hmc : (MiniExpr.const 1 : MiniExpr 14).memCost = 2 := rfl
          exact ⟨hf, h1W, by omega⟩)
        (fun s s' ⟨hf, hbm, hva, hwa⟩ hf' hfr => by
          have hev : (MiniExpr.const 1 : MiniExpr 14).eval cfg witBits s.mem (readEnv fp 14 s) =
              1 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update (readEnv fp 14 s) 7 1 =
              qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k 1 0 0 0 0 0 0 := by
            rw [miniFrameOk_readEnv_eq hf.1]; funext j; fin_cases j <;> rfl
          rw [hev, hupd] at hf'
          have hmc : (MiniExpr.const 1 : MiniExpr 14).memCost = 2 := rfl
          refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
            builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbm,
            arrOk_frameDisj hfr (fun j hj => by have := hvOrig.1; omega) hva,
            arrOk_frameDisj hfr (fun j hj => by have := hwOrig.1; omega) hwa⟩))
  have hSIdx : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 8))
      cfg dataBits witBits
      (fun s => St 1 0 0 0 0 0 0 12 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem vecPtr vecW ∧ ArrOk cfg s.mem wsPtr ws)
      (fun s => St 1 0 0 0 0 0 0 24 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem vecPtr vecW ∧ ArrOk cfg s.mem wsPtr ws) 6 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 8) (e := .const 0) (envOf := readEnv fp 14) (Δ := 12)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
          have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost = 2 := rfl
          exact ⟨hf, Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)), by omega⟩)
        (fun s s' ⟨hf, hbm, hva, hwa⟩ hf' hfr => by
          have hev : (MiniExpr.const 0 : MiniExpr 14).eval cfg witBits s.mem (readEnv fp 14 s) =
              0 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update (readEnv fp 14 s) 8 0 =
              qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k 1 0 0 0 0 0 0 := by
            rw [miniFrameOk_readEnv_eq hf.1]; funext j; fin_cases j <;> rfl
          rw [hev, hupd] at hf'
          have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost = 2 := rfl
          refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
            builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbm,
            arrOk_frameDisj hfr (fun j hj => by have := hvOrig.1; omega) hva,
            arrOk_frameDisj hfr (fun j hj => by have := hwOrig.1; omega) hwa⟩))
  let stepΔ := bw * 2700 + 2367
  let curF := fun (idx : ℕ) => (List.range idx).foldl (qMaskFoldStep vecW ws) (qb, 1)
  let LoopInv : MiniState → Prop := fun s =>
    ∃ idx c0 g0 w0 nw0 n0, idx ≤ k ∧
      St (curF idx).2 idx c0 g0 w0 nw0 n0 (24 + idx * stepΔ) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF idx).1 ∧
      ArrOk cfg s.mem vecPtr vecW ∧ ArrOk cfg s.mem wsPtr ws
  let BodyPre : MiniState → Prop := fun s =>
    ∃ idx c0 g0 w0 nw0 n0, idx < k ∧
      St (curF idx).2 idx c0 g0 w0 nw0 n0 (42 + idx * stepΔ) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF idx).1 ∧
      ArrOk cfg s.mem vecPtr vecW ∧ ArrOk cfg s.mem wsPtr ws
  let LoopPost : MiniState → Prop := fun s =>
    ∃ c0 g0 w0 nw0 n0,
      St (curF k).2 k c0 g0 w0 nw0 n0 (42 + k * stepΔ) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF k).1
  let Var : MiniState → ℕ := fun s => k - s.mem.getD (fp + 8) 0
  let stepProg := seqMini
    (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0) (setLocalProg 0 9))
    (seqMini (seqMini (compileArgs 0 ([.var 4, .var 9] : List (MiniExpr 14)))
          (seqMini [⟨.call, qbConstBEOff⟩] (setLocalProg 0 9)))
      (seqMini (seqMini (compileArgs 0
              ([.var 0, .var 1, .var 2, .var 3, .var 9, .var 4] : List (MiniExpr 14)))
            (seqMini [⟨.call, qbLtOff⟩] (setLocalProg 0 10)))
        (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 5) (.var 8)) :
                  MiniExpr 14).compile 0) (setLocalProg 0 11))
          (seqMini (qbMaskGate qbGateOff 12 (.var 11) (.var 11) (.const 3))
            (seqMini (qbMaskGate qbGateOff 13 (.var 10) (.var 10) (.const 3))
              (seqMini (qbMaskGate qbGateOff 10 (.var 13) (.var 12) (.const 14))
                (seqMini (qbMaskGate qbGateOff 7 (.var 7) (.var 10) (.const 8))
                  (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0)
                    (setLocalProg 0 8)))))))))
  have hBodyOk : MiniExecBlockOk lib stepProg cfg dataBits witBits
      BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => bw * 1460 + 2600) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
      ⟨idx, c0, g0, w0, nw0, n0, hidx, hf, hbm, hva, hwa⟩ hcont'
    have hVarSc : Var ms' = k - idx := by
      have hg := hf.1.2.2.2 ⟨8, by decide⟩
      simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
    let cur := curF idx
    let nxt := curF (idx + 1)
    have hNxtEq : nxt = qMaskFoldStep vecW ws cur idx := by
      dsimp only [nxt, cur, curF]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hCurStats := qMaskFold_stats vecW ws qb 1 (List.range idx)
    rw [List.length_range, hvl] at hCurStats
    have hleK : idx + 1 ≤ k := hidx
    have hstK : idx * stepΔ ≤ (k - 1) * stepΔ := Nat.mul_le_mul_right _ (by omega)
    have hmulG : (idx + 1) * (6 * bw + 4) ≤ k * (6 * bw + 4) := Nat.mul_le_mul_right _ hleK
    have hleStep : idx * (6 * bw + 4) ≤ (idx + 1) * (6 * bw + 4) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hCurW : cur.2 < 2 ^ cfg.W := by
      have h22 := hCurStats.2.2; dsimp only [cur, curF]; omega
    let wi := ws[idx]'(by rw [hwl]; exact hidx)
    have hwiEq : ws.getD idx 0 = wi := by simp [List.getD_eq_getElem?_getD, wi, hidx, hwl]
    have hwiP := hwa.2.2 idx (by rw [hwl]; exact hidx)
    let cvec := qBuildConstVecBE bw (idx + 1)
    let q1 := qBuildLtVecBE cur.1 vecW cvec
    let q2 := qBuildGateMask q1.1 wi wi 3
    let q3 := qBuildGateMask q2.1 q1.2 q1.2 3
    let q4 := qBuildGateMask q3.1 q3.2 q2.2 14
    let q5 := qBuildGateMask q4.1 cur.2 q4.2 8
    have hQ5 : q5 = nxt := by
      rw [hNxtEq]; dsimp only [qMaskFoldStep, q1, q2, q3, q4, q5, cvec]
      rw [hwiEq, hvl]
    have hQ1S : q1.1.nextWire ≤ cur.1.nextWire + 6 * bw ∧
        q1.2 < max 2 (cur.1.nextWire + 6 * bw) ∧
        q1.1.gates.length ≤ cur.1.gates.length + 6 * bw := by
      have hnw1 := qBuildLtVecBE_nextWire cur.1 vecW cvec
      have hgl1 := qBuildLtVecBE_gates_len cur.1 vecW cvec
      rw [hvl] at hnw1 hgl1
      exact ⟨hnw1.1, hnw1.2, hgl1⟩
    have hCurNW : cur.1.nextWire + 6 * bw + 4 < 2 ^ cfg.W := by
      have h2 := hCurStats.2.1
      dsimp only [cur, curF] at ⊢
      have : (List.foldl (qMaskFoldStep vecW ws) (qb, 1) (List.range idx)).1.nextWire +
          6 * bw + 4 ≤ qb.nextWire + (idx + 1) * (6 * bw + 4) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hQ1NW : q1.1.nextWire + 4 < 2 ^ cfg.W := by omega
    have hQ1G : q1.1.gates.length + 4 ≤ maxGates := by
      have h1 : cur.1.gates.length ≤ qb.gates.length + idx * (6 * bw + 4) := by
        simpa [cur, curF] using hCurStats.1
      have h2 : q1.1.gates.length ≤ cur.1.gates.length + 6 * bw := hQ1S.2.2
      linarith only [h1, h2, hleStep, hmulG, hngLt]
    have hQ1W : q1.2 < 2 ^ cfg.W := by have := hQ1S.2.1; omega
    have hQ2W : q2.2 < 2 ^ cfg.W := by have : q2.2 = q1.1.nextWire := rfl; omega
    have hQ3W : q3.2 < 2 ^ cfg.W := by have : q3.2 = q1.1.nextWire + 1 := rfl; omega
    have hQ4W : q4.2 < 2 ^ cfg.W := by have : q4.2 = q1.1.nextWire + 2 := rfl; omega
    let Inv0 := fun accA cA iGA wiA nwA nGA ΔA qbA (s : MiniState) =>
      St accA idx cA iGA wiA nwA nGA ΔA s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qbA ∧
      ArrOk cfg s.mem vecPtr vecW ∧ ArrOk cfg s.mem wsPtr ws
    have hSP1 : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0)
          (setLocalProg 0 9)) cfg dataBits witBits
        (Inv0 cur.2 c0 g0 w0 nw0 n0 (42 + idx * stepΔ) cur.1)
        (Inv0 cur.2 (idx + 1) g0 w0 nw0 n0 (64 + idx * stepΔ) cur.1) 11 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 9) (e := .bin .add (.var 8) (.const 1))
          (envOf := readEnv fp 14) (Δ := 42 + idx * stepΔ)
          (fun s ⟨hfL, _⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have := hfL.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
            have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).memCost = 12 := rfl
            have hExp : 42 + idx * stepΔ + 26 ≤ k * bw * 2700 + k * 2400 + 800 := by
              dsimp only [stepΔ] at hstK ⊢; nlinarith only [hstK, hleK]
            have hi1W : idx + 1 < 2 ^ cfg.W := by have := hwOrig.2.1; omega
            exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbMaskFoldEnv]; exact hi1W⟩, by omega⟩)
          (fun s s' ⟨hfL, hbmL, hvaL, hwaL⟩ hf' hfr => by
            have hev : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).eval cfg witBits
                s.mem (readEnv fp 14 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
            have hupd : Function.update (readEnv fp 14 s) 9 (idx + 1) =
                qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k cur.2 idx (idx + 1)
                  g0 w0 nw0 n0 := by
                    rw [miniFrameOk_readEnv_eq hfL.1];
                    funext j;
                    fin_cases j <;> rfl
            rw [hev, hupd] at hf'
            have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).memCost = 12 := rfl
            refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbmL,
              arrOk_frameDisj hfr (fun j hj => by have := hvOrig.1; omega) hvaL,
              arrOk_frameDisj hfr (fun j hj => by have := hwOrig.1; omega) hwaL⟩))
    have hCConst : MiniStateOk lib
        (seqMini (compileArgs 0 ([.var 4, .var 9] : List (MiniExpr 14)))
          (seqMini [⟨.call, qbConstBEOff⟩] (setLocalProg 0 9))) cfg dataBits witBits
        (Inv0 cur.2 (idx + 1) g0 w0 nw0 n0 (64 + idx * stepΔ) cur.1)
        (fun s => ∃ cPtr, s0.mem.length ≤ cPtr ∧
          Inv0 cur.2 cPtr g0 w0 nw0 n0 (329 + bw * 100 + idx * stepΔ) cur.1 s ∧
          ArrOk cfg s.mem cPtr cvec) (bw * 60 + 135) :=
      qb_callConstBE hConst (iOut := 9) (lenE := .var 4) (valE := .var 9)
        (envOf := readEnv fp 14) (Δ := 64 + idx * stepΔ) (maxLen := bw)
        (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
        (fun s ⟨hfL, _⟩ => by
          rw [miniFrameOk_readEnv_eq hfL.1]
          have hml := hfL.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
          have hExp : 64 + idx * stepΔ + bw * 100 + 275 ≤
              k * bw * 2700 + k * 2400 + 800 := by
            dsimp only [stepΔ] at hstK ⊢; nlinarith only [hstK, hleK]
          have hi1W : idx + 1 < 2 ^ cfg.W := by have := hwOrig.2.1; omega
          exact ⟨hfL, trivial, trivial, le_rfl, hbwW, hi1W,
            by linarith only [hml, hs0Max, hExp]⟩)
        (fun s s' cPtr ⟨hfL, hbmL, hvaL, hwaL⟩ hf' hfr ho harr => by
          have hevL : (MiniExpr.var 4 : MiniExpr 14).eval cfg witBits s.mem
              (readEnv fp 14 s) = bw := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
          have hevV : (MiniExpr.var 9 : MiniExpr 14).eval cfg witBits s.mem
              (readEnv fp 14 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
          rw [hevL, hevV] at harr
          have hupd : Function.update (readEnv fp 14 s) 9 cPtr =
              qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k cur.2 idx cPtr
                g0 w0 nw0 n0 := by rw [miniFrameOk_readEnv_eq hfL.1]; funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hExp : 64 + idx * stepΔ + bw * 100 + 265 = 329 + bw * 100 + idx * stepΔ := by ring
          exact ⟨cPtr, le_trans hfL.2.1.1 ho,
            ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbmL,
              arrOk_frameDisj hfr (fun j hj => by have := hvOrig.1; omega) hvaL,
              arrOk_frameDisj hfr (fun j hj => by have := hwOrig.1; omega) hwaL⟩, harr⟩)
    have hCLt : MiniStateOk lib
        (seqMini (compileArgs 0
            ([.var 0, .var 1, .var 2, .var 3, .var 9, .var 4] : List (MiniExpr 14)))
          (seqMini [⟨.call, qbLtOff⟩] (setLocalProg 0 10))) cfg dataBits witBits
        (fun s => ∃ cPtr, s0.mem.length ≤ cPtr ∧
          Inv0 cur.2 cPtr g0 w0 nw0 n0 (329 + bw * 100 + idx * stepΔ) cur.1 s ∧
          ArrOk cfg s.mem cPtr cvec)
        (fun s => ∃ cPtr, Inv0 cur.2 cPtr q1.2 w0 nw0 n0
          (699 + bw * 2700 + idx * stepΔ) q1.1 s) (bw * 1400 + 1520) :=
      by
        intro c2 he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨cPtr, _, hInvS⟩ hcont2
        have hCLtSub : MiniStateOk lib
            (seqMini (compileArgs 0
                ([.var 0, .var 1, .var 2, .var 3, .var 9, .var 4] : List (MiniExpr 14)))
              (seqMini [⟨.call, qbLtOff⟩] (setLocalProg 0 10))) cfg dataBits witBits
            (fun s => Inv0 cur.2 cPtr g0 w0 nw0 n0 (329 + bw * 100 + idx * stepΔ) cur.1 s ∧
              ArrOk cfg s.mem cPtr cvec)
            (Inv0 cur.2 cPtr q1.2 w0 nw0 n0 (699 + bw * 2700 + idx * stepΔ) q1.1)
            (bw * 1400 + 1520) :=
          qb_callLtVecBE hLt (OrigMut := builderMutOf argsL) (iOut := 10)
            (bReg := 0) (gReg := 1) (mReg := 2)
            (xsE := .var 3) (ysE := .var 9) (nE := .var 4)
            (envOf := readEnv fp 14) (Δ := 329 + bw * 100 + idx * stepΔ) (maxLen := bw)
            (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
            (fun s ⟨⟨hfL, hbmL, hvaL, _⟩, hcaL⟩ => by
              refine ⟨cur.1, vecW, cvec, ?_⟩
              rw [miniFrameOk_readEnv_eq hfL.1]
              have hml := hfL.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
              have hExp : 329 + bw * 100 + idx * stepΔ + bw * 2600 + 380 ≤
                  k * bw * 2700 + k * 2400 + 800 := by
                dsimp only [stepΔ] at hstK ⊢; nlinarith only [hstK, hleK]
              have hgl : cur.1.gates.length + 6 * bw ≤ maxGates := by
                have h1 := hCurStats.1
                dsimp only [cur, curF] at ⊢
                have : idx * (6 * bw + 4) + 6 * bw ≤ (idx + 1) * (6 * bw + 4) := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                omega
              have hnw : cur.1.nextWire + 6 * bw < 2 ^ cfg.W := by omega
              have hcD : ∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (cPtr + j) :=
                fun j hj hbA => by have hlt := builderMemOk_mut_lt hqb0 hbA; omega
              dsimp only [MiniExpr.eval, qbMaskFoldEnv]
              exact ⟨hfL, trivial, trivial, trivial, le_rfl, hvl,
                by simp [cvec, qBuildConstVecBE], hvaL, hcaL, hvd, hcD, hbmL, hgl, hnw,
                hBM_mut, by linarith only [hml, hs0Max, hExp]⟩)
            (fun s s' qbL vL cL ⟨⟨hfL, hbmL, hvaL, hwaL⟩, hcaL⟩ hvlL hclL hvaQ hcaQ hbmQ
                hf' hfr hbm' => by
              rw [miniFrameOk_readEnv_eq hfL.1] at hvlL hclL hvaQ hcaQ hbmQ hf' hfr hbm'
              dsimp only [qbMaskFoldEnv, MiniExpr.eval] at hvlL hclL hvaQ hcaQ
              have hqbEq : qbL = cur.1 := builderMemOk_unique hbmQ hbmL
              have hvEq : vL = vecW := List.ext_getElem (hvlL.trans hvl.symm) fun j hj1 hj2 =>
                (hvaQ.2.2 j hj1).2.1.symm.trans (hvaL.2.2 j hj2).2.1
              have hcLen : cvec.length = bw := by simp [cvec, qBuildConstVecBE]
              have hcEq : cL = cvec := List.ext_getElem (hclL.trans hcLen.symm) fun j hj1 hj2 =>
                (hcaQ.2.2 j hj1).2.1.symm.trans (hcaL.2.2 j hj2).2.1
              subst hqbEq hvEq hcEq
              change MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 14 s0
                (Function.update (qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k
                  cur.2 idx cPtr g0 w0 nw0 n0) 10 q1.2)
                vs cs (329 + bw * 100 + idx * stepΔ + bw * 2600 + 370) s' at hf'
              change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates q1.1 at hbm'
              have hupd : Function.update
                  (qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k cur.2 idx cPtr g0
                    w0 nw0 n0) 10 q1.2 =
                  qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k cur.2 idx cPtr
                    q1.2 w0 nw0 n0 := by funext j; fin_cases j <;> rfl
              rw [hupd] at hf'
              have hExp : 329 + bw * 100 + idx * stepΔ + bw * 2600 + 370 =
                  699 + bw * 2700 + idx * stepΔ := by ring
              exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩,
                hbm',
                arrOk_frameDisj hfr (fun j hj => by
                  rintro (hb | hf_)
                  · exact hvd j (by rw [← hvl]; exact hj) hb
                  · have := hvOrig.1; omega) hvaL,
                arrOk_frameDisj hfr (fun j hj => by
                  rintro (hb | hf_)
                  · exact hwd j (by rw [← hwl]; exact hj) hb
                  · have := hwOrig.1; omega) hwaL⟩)
        exact hCLtSub he2 hc2 hr2 hl2 hp2 hInvS (fun s' hpc' hp' => hcont2 s' hpc' ⟨cPtr, hp'⟩)
    have mkG : ∀ (cP : ℕ) (iOut w1R w2R : Fin 14) (maskV : ℕ) (qbA qbB : QCircuitBuilder)
        (wOut accA iGA wiA nwA nGA accB iGB wiB nwB nGB Δ0 Δ1 : ℕ),
        (qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k accA idx cP iGA wiA nwA nGA)
          w1R < 2 ^ cfg.W →
        (qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k accA idx cP iGA wiA nwA nGA)
          w2R < 2 ^ cfg.W →
        maskV < 16 → qbA.gates.length + 1 ≤ maxGates → qbA.nextWire + 1 < 2 ^ cfg.W →
        Δ0 + 420 ≤ k * bw * 2700 + k * 2400 + 800 → Δ1 = Δ0 + 410 →
        qBuildGateMask qbA
          ((qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k accA idx cP iGA wiA nwA nGA)
            w1R)
          ((qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k accA idx cP iGA wiA nwA nGA)
            w2R) maskV = (qbB, wOut) →
        Function.update
          (qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k accA idx cP iGA wiA nwA nGA)
          iOut wOut =
          qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k accB idx cP iGB wiB nwB nGB →
        MiniStateOk lib (qbMaskGate qbGateOff iOut.1 (.var w1R) (.var w2R) (.const maskV))
          cfg dataBits witBits
          (Inv0 accA cP iGA wiA nwA nGA Δ0 qbA)
          (Inv0 accB cP iGB wiB nwB nGB Δ1 qbB) 220 := by
      intro cP iOut w1R w2R maskV qbA qbB wOut accA iGA wiA nwA nGA accB iGB wiB nwB nGB Δ0 Δ1
        hw1W hw2W hmk hng hnw hBud hΔ hRes hUpd
      subst hΔ
      exact qb_callGate hGate (OrigMut := builderMutOf argsL) (iOut := iOut)
        (bReg := 0) (gReg := 1) (mReg := 2)
        (w1E := .var w1R) (w2E := .var w2R) (maskE := .const maskV)
        (envOf := readEnv fp 14) (Δ := Δ0)
        (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
        (fun s ⟨hfL, hbmL, _⟩ => by
          refine ⟨qbA, ?_⟩
          rw [miniFrameOk_readEnv_eq hfL.1]
          have hml := hfL.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
          exact ⟨hfL, trivial, trivial, lt_trans hmk h16W, hw1W, hw2W, hmk, hbmL, hng, hnw,
            hBM_mut, by linarith only [hml, hs0Max, hBud]⟩)
        (fun s s' qbL ⟨hfL, hbmL, hvaL, hwaL⟩ hbmQ hf' hfr hbm' => by
          rw [miniFrameOk_readEnv_eq hfL.1] at hbmQ hf' hbm' hfr
          have hqbEq := builderMemOk_unique hbmQ hbmL; subst hqbEq
          have hNw : qbL.nextWire = wOut := by
            have h2 := congrArg Prod.snd hRes
            simp only [qBuildGateMask, qBuildGate] at h2; exact h2
          rw [hNw] at hf'
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
            (qBuildGateMask qbL ((qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k accA idx
              cP iGA wiA nwA nGA) w1R) ((qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k
              accA idx cP iGA wiA nwA nGA) w2R) maskV).1 at hbm'
          rw [hRes] at hbm'
          rw [hUpd] at hf'
          refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hbm',
            arrOk_frameDisj hfr (fun j hj => by
              rintro (hb | hf_)
              · exact hvd j (by rw [← hvl]; exact hj) hb
              · have := hvOrig.1; omega) hvaL,
            arrOk_frameDisj hfr (fun j hj => by
              rintro (hb | hf_)
              · exact hwd j (by rw [← hwl]; exact hj) hb
              · have := hwOrig.1; omega) hwaL⟩)
    have hAfterLt : MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 14).compile 0)
              (setLocalProg 0 11))
          (seqMini (qbMaskGate qbGateOff 12 (.var 11) (.var 11) (.const 3))
            (seqMini (qbMaskGate qbGateOff 13 (.var 10) (.var 10) (.const 3))
              (seqMini (qbMaskGate qbGateOff 10 (.var 13) (.var 12) (.const 14))
                (seqMini (qbMaskGate qbGateOff 7 (.var 7) (.var 10) (.const 8))
                  (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0)
                    (setLocalProg 0 8)))))))
        cfg dataBits witBits
        (fun s => ∃ cPtr, Inv0 cur.2 cPtr q1.2 w0 nw0 n0
          (699 + bw * 2700 + idx * stepΔ) q1.1 s)
        (fun s' => LoopInv s' ∧ Var s' < Var ms') (bw * 0 + 906) := by
      intro c2 he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨cPtr, hInvL⟩ hcont2
      have hLdW : MiniStateOk lib
          (seqMini ((MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 14).compile 0)
            (setLocalProg 0 11)) cfg dataBits witBits
          (Inv0 cur.2 cPtr q1.2 w0 nw0 n0 (699 + bw * 2700 + idx * stepΔ) q1.1)
          (Inv0 cur.2 cPtr q1.2 wi nw0 n0 (729 + bw * 2700 + idx * stepΔ) q1.1) 15 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 11) (e := .load (.bin .add (.var 5) (.var 8)))
            (envOf := readEnv fp 14) (Δ := 699 + bw * 2700 + idx * stepΔ)
            (fun s ⟨hfL, _, _, hwaL⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
              have hExp : 699 + bw * 2700 + idx * stepΔ + 34 ≤
                  k * bw * 2700 + k * 2400 + 800 := by
                dsimp only [stepΔ] at hstK ⊢; nlinarith only [hstK, hleK]
              have hmc : (MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 14).memCost =
                  20 := rfl
              try dsimp only [MiniExpr.safe, MiniExpr.eval, MiniBinSafe, miniBinEval,
                qbMaskFoldEnv]
              exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial,
                by have := hwaL.2.1; rw [hwl] at this; omega⟩,
                by have := hwaL.1; rw [hwl] at this; omega, hwiP.1⟩, by omega⟩)
            (fun s s' ⟨hfL, hbmL, hvaL, hwaL⟩ hf' hfr => by
              have hwp := hwaL.2.2 idx (by rw [hwl]; exact hidx)
              have hev : (MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 14).eval cfg
                  witBits s.mem (readEnv fp 14 s) = wi := by
                rw [miniFrameOk_readEnv_eq hfL.1]; exact hwp.2.1
              have hupd : Function.update (readEnv fp 14 s) 11 wi =
                  qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k cur.2 idx cPtr
                    q1.2 wi nw0 n0 := by
                      rw [miniFrameOk_readEnv_eq hfL.1];
                      funext j;
                      fin_cases j <;> rfl
              rw [hev, hupd] at hf'
              have hmc : (MiniExpr.load (.bin .add (.var 5) (.var 8)) : MiniExpr 14).memCost =
                  20 := rfl
              refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbmL,
                arrOk_frameDisj hfr (fun j hj => by have := hvOrig.1; omega) hvaL,
                arrOk_frameDisj hfr (fun j hj => by have := hwOrig.1; omega) hwaL⟩))
      have hG1 : MiniStateOk _ _ _ _ _ _ _ _ :=
        mkG cPtr 12 11 11 3 q1.1 q2.1 q2.2 cur.2 q1.2 wi nw0 n0 cur.2 q1.2 wi q2.2 n0
        (729 + bw * 2700 + idx * stepΔ) (1139 + bw * 2700 + idx * stepΔ)
        hwiP.2.2 hwiP.2.2 (by decide) (by omega) (by omega)
        (by dsimp only [stepΔ] at hstK ⊢; nlinarith only [hstK, hleK]) (by ring) rfl
        (by funext j; fin_cases j <;> rfl)
      have hG2 : MiniStateOk _ _ _ _ _ _ _ _ :=
        mkG cPtr 13 10 10 3 q2.1 q3.1 q3.2 cur.2 q1.2 wi q2.2 n0 cur.2 q1.2 wi q2.2 q3.2
        (1139 + bw * 2700 + idx * stepΔ) (1549 + bw * 2700 + idx * stepΔ)
        hQ1W hQ1W (by decide)
        (by simp [q2, qBuildGateMask, qBuildGate]; omega)
        (by simp [q2, qBuildGateMask, qBuildGate]; omega)
        (by dsimp only [stepΔ] at hstK ⊢; nlinarith only [hstK, hleK]) (by ring) rfl
        (by funext j; fin_cases j <;> rfl)
      have hG3 : MiniStateOk _ _ _ _ _ _ _ _ :=
        mkG cPtr 10 13 12 14 q3.1 q4.1 q4.2 cur.2 q1.2 wi q2.2 q3.2 cur.2 q4.2 wi q2.2 q3.2
        (1549 + bw * 2700 + idx * stepΔ) (1959 + bw * 2700 + idx * stepΔ)
        hQ3W hQ2W (by decide)
        (by simp [q3, q2, qBuildGateMask, qBuildGate]; omega)
        (by simp [q3, q2, qBuildGateMask, qBuildGate]; omega)
        (by dsimp only [stepΔ] at hstK ⊢; nlinarith only [hstK, hleK]) (by ring) rfl
        (by funext j; fin_cases j <;> rfl)
      have hG4 : MiniStateOk _ _ _ _ _ _ _ _ :=
        mkG cPtr 7 7 10 8 q4.1 q5.1 q5.2 cur.2 q4.2 wi q2.2 q3.2 q5.2 q4.2 wi q2.2 q3.2
        (1959 + bw * 2700 + idx * stepΔ) (2369 + bw * 2700 + idx * stepΔ)
        hCurW hQ4W (by decide)
        (by simp [q4, q3, q2, qBuildGateMask, qBuildGate]; omega)
        (by simp [q4, q3, q2, qBuildGateMask, qBuildGate]; omega)
        (by dsimp only [stepΔ] at hstK ⊢; nlinarith only [hstK, hleK]) (by ring) rfl
        (by funext j; fin_cases j <;> rfl)
      have hInc : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0)
            (setLocalProg 0 8)) cfg dataBits witBits
          (Inv0 q5.2 cPtr q4.2 wi q2.2 q3.2 (2369 + bw * 2700 + idx * stepΔ) q5.1)
          (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 8) (e := .bin .add (.var 8) (.const 1))
            (envOf := readEnv fp 14) (Δ := 2369 + bw * 2700 + idx * stepΔ)
            (fun s ⟨hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
              have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).memCost = 12 := rfl
              have hExp : 2369 + bw * 2700 + idx * stepΔ + 26 ≤
                  k * bw * 2700 + k * 2400 + 800 := by
                dsimp only [stepΔ] at hstK ⊢; nlinarith only [hstK, hleK]
              have hidxW : idx + 1 < 2 ^ cfg.W := by have := hwOrig.2.1; omega
              exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, h1W, by
                dsimp only [MiniBinSafe, MiniExpr.eval, qbMaskFoldEnv]; exact hidxW⟩, by omega⟩)
            (fun s s' ⟨hfL, hbmL, hvaL, hwaL⟩ hf' hfr => by
              have hev : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).eval cfg witBits
                  s.mem (readEnv fp 14 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hupd : Function.update (readEnv fp 14 s) 8 (idx + 1) =
                  qbMaskFoldEnv bPtr gatesPtr maxGates vecPtr bw wsPtr k nxt.2 (idx + 1) cPtr
                    q4.2 wi q2.2 q3.2 := by
                rw [miniFrameOk_readEnv_eq hfL.1, hQ5]; funext j; fin_cases j <;> rfl
              rw [hev, hupd] at hf'
              have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).memCost = 12 := rfl
              have hExp : 2369 + bw * 2700 + idx * stepΔ + 12 + 10 =
                  24 + (idx + 1) * stepΔ := by dsimp only [stepΔ]; ring
              have hVarS' : Var s' = k - (idx + 1) := by
                have hg := hf'.1.2.2.2 ⟨8, by decide⟩
                simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
              refine ⟨⟨idx + 1, cPtr, q4.2, wi, q2.2, q3.2, hidx,
                ⟨hf'.1, hf'.2.1, by have hml := hf'.2.2; rw [hmc, hExp] at hml; exact hml⟩,
                (by
                  change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates nxt.1
                  rw [← hQ5]
                  exact builderMemOk_frameDisj hfr
                    (fun a ha => (hBM_mut a ha).2.1) hbmL),
                arrOk_frameDisj hfr (fun j hj => by have := hvOrig.1; omega) hvaL,
                arrOk_frameDisj hfr (fun j hj => by have := hwOrig.1; omega) hwaL⟩,
                by rw [hVarS', hVarSc]; omega⟩))
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
        (miniStateOk_seq hLdW (miniStateOk_seq hG1 (miniStateOk_seq hG2
          (miniStateOk_seq hG3 (miniStateOk_seq hG4 hInc))))))
        he2 hc2 hr2 hl2 hp2 hInvL hcont2
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
      (miniStateOk_seq hSP1 (miniStateOk_seq hCConst (miniStateOk_seq hCLt hAfterLt))))
      he' hc' hrel' hlen' hpc' ⟨hf, hbm, hva, hwa⟩ hcont'
  have hLoop : MiniStateOk lib (whileMini (qbMaskFoldCond.compile 0) stepProg)
      cfg dataBits witBits LoopInv LoopPost ((k + 1) * (bw * 1460 + 2620)) :=
    have hTs : 9 + (bw * 1460 + 2600) + 2 ≤ bw * 1460 + 2620 := by omega
    miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
      (fun s _ => by
        have hcT : qbMaskFoldCond.timeCost = 9 := rfl
        have hSub : Var s ≤ k := Nat.sub_le _ _
        rw [hcT]; exact Nat.mul_le_mul (Nat.add_le_add_right hSub 1) hTs)
      (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 14) qbMaskFoldCond
        (bw * 1460 + 2600) vs cs
        (fun s h => by
          rcases h with ⟨idx, _, _, _, _, _, hle, hf, _, _, _⟩
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
          have hcM : qbMaskFoldCond.memCost = 18 := rfl
          have hExp : 24 + idx * stepΔ + 18 + 12 ≤ k * bw * 2700 + k * 2400 + 800 := by
            have hst : idx * stepΔ ≤ k * stepΔ := Nat.mul_le_mul_right _ hle
            dsimp only [stepΔ] at hst ⊢; nlinarith only [hst]
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
        hBodyOk
        (fun s s1 h hfr _ hfs hev0 => by
          rcases h with ⟨idx, a0, b0, c0, d0, e0, hle, hf, hbm, _, _⟩
          rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
          have hEq : idx = k := by
            change (if idx < k then 1 else 0) = 0 at hev0
            by_contra hne; rw [if_pos (by omega)] at hev0; omega
          subst idx
          have hcM : qbMaskFoldCond.memCost = 18 := rfl
          exact ⟨a0, b0, c0, d0, e0,
            ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩,
            builderMemOk_frameFalse hfr hbm⟩)
        (fun s s1 h hfr _ hfs hevnz => by
          rcases h with ⟨idx, a0, b0, c0, d0, e0, hle, hf, hbm, hva, hwa⟩
          rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
          have hLt : idx < k := by
            change (if idx < k then 1 else 0) ≠ 0 at hevnz
            by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
          have hcM : qbMaskFoldCond.memCost = 18 := rfl
          have hVs : Var s = k - idx := by
            have hg := hf.1.2.2.2 ⟨8, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
          have hVs1 : Var s1 = k - idx := by
            have hg := hfs.2.2.2 ⟨8, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
          exact ⟨⟨idx, a0, b0, c0, d0, e0, hLt,
            ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩,
            builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hva,
            arrOk_frameFalse hfr hwa⟩, by omega⟩)
        (fun _ s' _ h => by
          rcases h with ⟨idx', _, _, _, _, _, hle', hf', _, _, _⟩
          have := hf'.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
          have hExp : 24 + idx' * stepΔ + 4 ≤ k * bw * 2700 + k * 2400 + 800 := by
            have hst : idx' * stepΔ ≤ k * stepΔ := Nat.mul_le_mul_right _ hle'
            dsimp only [stepΔ] at hst ⊢; nlinarith only [hst]
          exact ⟨hf'.1.1.hLen, by omega⟩)
        (fun _ p h => by
          rcases h with ⟨idx, a0, b0, c0, d0, e0, hlt, hf, hbm, hva, hwa⟩
          exact ⟨idx, a0, b0, c0, d0, e0, hlt, mutFrameInv_with_pc p hf, hbm, hva, hwa⟩)
        (fun _ _ => rfl)
        (fun _ p h => by
          rcases h with ⟨idx, a0, b0, c0, d0, e0, hle, hf, hbm, hva, hwa⟩
          exact ⟨idx, a0, b0, c0, d0, e0, hle, mutFrameInv_with_pc p hf, hbm, hva, hwa⟩)
        (fun _ p h => by
          rcases h with ⟨a0, b0, c0, d0, e0, hf, hbm⟩
          exact ⟨a0, b0, c0, d0, e0, mutFrameInv_with_pc p hf, hbm⟩)
        (fun _ h => by
          rcases h with ⟨idx, _, _, _, _, _, hlt, hf, _, _, _⟩
          have hg := hf.1.2.2.2 ⟨8, by decide⟩
          simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
          exact Nat.sub_pos_of_lt hlt))
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 14)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBMaskFoldPost cfg orig.mem argsL s'.mem res) 6 := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨a0, b0, c0, d0, e0, hlp⟩ hcont'
    have hR : MiniStateOk lib
        (seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg)
        cfg dataBits witBits
        (fun s => St (curF k).2 k a0 b0 c0 d0 e0 (42 + k * stepΔ) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF k).1)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 14)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + (42 + k * stepΔ) +
            (MiniExpr.var 7 : MiniExpr 14).memCost + 4 ∧
          QBMaskFoldPost cfg orig.mem argsL s'.mem res)
        ((MiniExpr.var 7 : MiniExpr 14).timeCost + 2) :=
      mutStateOk_returnExpr_shrink (lib := lib) (fun _ h => h) hMutB
      (P := fun s => St (curF k).2 k a0 b0 c0 d0 e0 (42 + k * stepΔ) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF k).1)
      (e := (.var 7 : MiniExpr 14)) (envOf := readEnv fp 14) (Δ := 42 + k * stepΔ)
      (PostMem := fun _ a m' r' => QBMaskFoldPost cfg orig.mem a m' r') (args := argsL)
      (fun s ⟨hf, _⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [qbMaskFoldBodyMem] at hs0Max
        have hmc : (MiniExpr.var 7 : MiniExpr 14).memCost = 8 := rfl
        have hExp : 42 + k * stepΔ + 8 + 12 ≤ k * bw * 2700 + k * 2400 + 800 := by
          dsimp only [stepΔ]; nlinarith only
        exact ⟨hf, trivial, by omega⟩)
      (fun s s' ⟨hf, hbm⟩ _ hfrSelf _ => by
        have hev : (MiniExpr.var 7 : MiniExpr 14).eval cfg witBits s.mem (readEnv fp 14 s) =
            (curF k).2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hev]
        refine ⟨bPtr, gatesPtr, maxGates, vecPtr, bw, wsPtr, k, (curF k).2, rfl, rfl,
          fun qb1 vW1 ws1 hvl1 hwl1 hva1 hwa1 hqb1 => ?_⟩
        have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
        have hvEq : vW1 = vecW := List.ext_getElem (hvl1.trans hvl.symm) fun j hj1 hj2 =>
          (hva1.2.2 j hj1).2.1.symm.trans (hvOrig.2.2 j hj2).2.1
        have hwEq : ws1 = ws := List.ext_getElem (hwl1.trans hwl.symm) fun j hj1 hj2 =>
          (hwa1.2.2 j hj1).2.1.symm.trans (hwOrig.2.2 j hj2).2.1
        subst hqbEq hvEq hwEq
        exact ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
    refine miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
      (by decide) hR he' hc' hrel' hlen' hpc' hlp hcont'
    have hmc : (MiniExpr.var 7 : MiniExpr 14).memCost = 8 := rfl
    have hExp : 42 + k * stepΔ + 8 + 4 ≤ k * bw * 2700 + k * 2400 + 800 := by
      dsimp only [stepΔ]; nlinarith only
    exact ⟨res, hok, hfr, by
      dsimp only [argsL, bodyMem, qbMaskFoldBodyMem, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      linarith only [hml, hmc, hExp], hpost⟩
  have hBodyAll : MiniStateOk lib (qbMaskFoldBody qbConstBEOff qbGateOff qbLtOff)
      cfg dataBits witBits
      (fun s => St 0 0 0 0 0 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem vecPtr vecW ∧ ArrOk cfg s.mem wsPtr ws)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 14)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBMaskFoldPost cfg orig.mem argsL s'.mem res)
      (bodyTime argsL) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [argsL, bodyTime, qbMaskFoldBodyTime, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]; nlinarith only [Nat.zero_le (k * bw)])
      (miniStateOk_seq hSAcc (miniStateOk_seq hSIdx (miniStateOk_seq
        (miniStateOk_mono (fun _ ⟨hf, hbm, hva, hwa⟩ => ⟨0, 0, 0, 0, 0, 0, Nat.zero_le _,
          by simpa [curF] using hf, by simpa [curF] using hbm, hva, hwa⟩)
          (fun _ h => h) le_rfl hLoop) hRet)))
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hv0, hmsEq ▸ hw0⟩ hcont

theorem qb_callMaskFold {lib : List MiniInstr}
    {qbConstBEOff qbGateOff qbLtOff qbMaskOff : ℕ} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hMask : MiniMutSubSpec (qbMaskFoldCode qbConstBEOff qbGateOff qbLtOff) lib qbMaskOff
      cfg dataBits witBits builderMutOf (QBMaskFoldPre cfg) (QBMaskFoldPost cfg)
      (fun a => qbMaskFoldMem (a.getD 4 0) (a.getD 6 0))
      (fun a => qbMaskFoldTime (a.getD 4 0) (a.getD 6 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {vecE bwE wsE kE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxBw maxK : ℕ}
    (hArgsMem : argsMemCost
      [.var bReg, .var gReg, .var mReg, vecE, bwE, wsE, kE] ≤ 56)
    (hArgsTime : argsTimeCost
      [.var bReg, .var gReg, .var mReg, vecE, bwE, wsE, kE] ≤ 28)
    (hP : ∀ s, P s → ∃ qb vecW ws,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let vecPtr := vecE.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let wsPtr := wsE.eval cfg witBits s.mem env
      let k := kE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      vecE.safe cfg witBits s.mem env ∧ bwE.safe cfg witBits s.mem env ∧
      wsE.safe cfg witBits s.mem env ∧ kE.safe cfg witBits s.mem env ∧
      bw ≤ maxBw ∧ k ≤ maxK ∧ vecW.length = bw ∧ ws.length = k ∧
      ArrOk cfg s.mem vecPtr vecW ∧ ArrOk cfg s.mem wsPtr ws ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (vecPtr + j)) ∧
      (∀ j, j < k → ¬ BuilderMut bPtr gatesPtr maxGates (wsPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + k * (6 * bw + 4) ≤ maxGates ∧
      qb.nextWire + k * (6 * bw + 4) < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxK * maxBw * 2700 + maxK * 2400 + 1000 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb vecW ws, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let vecPtr := vecE.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let wsPtr := wsE.eval cfg witBits s.mem env
      let k := kE.eval cfg witBits s.mem env
      vecW.length = bw → ws.length = k →
      ArrOk cfg s.mem vecPtr vecW → ArrOk cfg s.mem wsPtr ws →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := (List.range k).foldl (qMaskFoldStep vecW ws) (qb, 1)
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + maxK * maxBw * 2700 + maxK * 2400 + 990) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib (seqMini (compileArgs 0
        [.var bReg, .var gReg, .var mReg, vecE, bwE, wsE, kE])
        (seqMini [⟨.call, qbMaskOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q
      (maxK * maxBw * 1460 + maxK * 2650 + maxBw * 1460 + 2790) := by
  let argEs : List (MiniExpr K) :=
    [.var bReg, .var gReg, .var mReg, vecE, bwE, wsE, kE]
  have hAM : argsMemCost argEs ≤ 56 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 28 := hArgsTime
  have hTm :
      argsTimeCost argEs + (maxK * maxBw * 1460 + maxK * 2650 + maxBw * 1460 + 2750) + 7 ≤
        maxK * maxBw * 1460 + maxK * 2650 + maxBw * 1460 + 2790 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hMask (fun _ _ _ hfr => qbMaskFoldPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbMaskFoldPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbMaskFoldPost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbMaskFoldPost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxK * maxBw * 2700 + maxK * 2400 + 920)
    (maxTime := maxK * maxBw * 1460 + maxK * 2650 + maxBw * 1460 + 2750)
    (fun s hs => by
      obtain ⟨qb, vecW, ws, hf, hv, hbw, hw, hk, hmb, hmk, hvl, hwl, hva, hwa, hvd, hwd,
        hqb, hng, hnw, hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, vecE.eval cfg witBits s.mem (envOf s),
            bwE.eval cfg witBits s.mem (envOf s), wsE.eval cfg witBits s.mem (envOf s),
            kE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hv, hbw, hw, hk]
      refine ⟨hf, hSafe, fun a ha' => ?_,
        ⟨_, _, _, _, _, _, _, qb, vecW, ws, hEv, hvl, hwl, hva, hwa, hvd, hwd, hqb, hng, hnw⟩,
        by let bw := bwE.eval cfg witBits s.mem (envOf s)
           let k := kE.eval cfg witBits s.mem (envOf s)
           rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
             Option.getD_some, qbMaskFoldMem, qbMaskFoldBodyMem]
           have hmul : k * bw ≤ maxK * maxBw := Nat.mul_le_mul hmk hmb
           nlinarith only [hmk, hmb, hmul],
        by let bw := bwE.eval cfg witBits s.mem (envOf s)
           let k := kE.eval cfg witBits s.mem (envOf s)
           rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
             Option.getD_some, qbMaskFoldTime, qbMaskFoldBodyTime]
           have hmul : k * bw ≤ maxK * maxBw := Nat.mul_le_mul hmk hmb
           nlinarith only [hmk, hmb, hmul, hAT],
        by let bw := bwE.eval cfg witBits s.mem (envOf s)
           let k := kE.eval cfg witBits s.mem (envOf s)
           rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
             Option.getD_some, qbMaskFoldMem, qbMaskFoldBodyMem] at hmm ⊢
           have hmul : k * bw ≤ maxK * maxBw := Nat.mul_le_mul hmk hmb
           nlinarith only [hmk, hmb, hmul, hmm, hAM]⟩
      dsimp only [builderMutOf] at ha'; rw [hEv] at ha'; exact hmut a (by simpa using ha'))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, vecW, ws, _, _, _, _, _, _, _, hvl, hwl, hva, hwa, _, _, hqb, _, _, _, _⟩ :=
        hP s hs
      rcases hpost with ⟨bP, gP, mG, vP, bw', wP, k', rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, vecE.eval cfg witBits s.mem (envOf s),
            bwE.eval cfg witBits s.mem (envOf s), wsE.eval cfg witBits s.mem (envOf s),
            kE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      subst e0 e1 e2 e3 e4 e5 e6 hr
      have hres := hfn qb vecW ws hvl hwl hva hwa hqb
      have hWOutEq : ((List.range (kE.eval cfg witBits s.mem (envOf s))).foldl
          (qMaskFoldStep vecW ws) (qb, 1)).2 = rv := hres.1.symm
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut
            ((List.range (kE.eval cfg witBits s.mem (envOf s))).foldl
              (qMaskFoldStep vecW ws) (qb, 1)).2) vs cs
          (Δ + maxK * maxBw * 2700 + maxK * 2400 + 990) s' := by
        rw [hWOutEq]; exact ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb vecW ws hs hvl hwl hva hwa hqb hf'' hfr' hres.2))) hxt_

def qEntStep (entOff jobSlice : List ℕ) (acc : QCircuitBuilder × List ℕ) (j : ℕ) :
    QCircuitBuilder × List ℕ :=
  let (bi, offJ) := qBuildAddConstBE acc.1 entOff j
  let (bi2, bitJ) := qBuildSelectFromArray bi offJ jobSlice
  (bi2, acc.2 ++ [bitJ])

theorem qEntFold_stats (entOff jobSlice : List ℕ) (b : QCircuitBuilder) (js : List ℕ) :
    let stepG := 7 * entOff.length + jobSlice.length * (2 * entOff.length + 2)
    (js.foldl (qEntStep entOff jobSlice) (b, [])).1.gates.length ≤
      b.gates.length + js.length * stepG ∧
    (js.foldl (qEntStep entOff jobSlice) (b, [])).1.nextWire ≤
      b.nextWire + js.length * stepG ∧
    (js.foldl (qEntStep entOff jobSlice) (b, [])).2.length = js.length ∧
    ∀ i (hi : i < (js.foldl (qEntStep entOff jobSlice) (b, [])).2.length),
      (js.foldl (qEntStep entOff jobSlice) (b,
        [])).2[i]'hi < max 1 (b.nextWire + js.length * stepG) :=
  by
  intro stepG
  induction js using List.reverseRecOn with
  | nil => exact ⟨by simp, by simp, by simp, fun i hi => by simp at hi⟩
  | append_singleton qs j ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [qEntStep]
    set r := qs.foldl (qEntStep entOff jobSlice) (b, [])
    have haddG := (qBuildAddConstBE_gates_len r.1 entOff j).1
    have haddN := (qBuildAddConstBE_nextWire r.1 entOff j).1
    have haddL : (qBuildAddConstBE r.1 entOff j).2.length = entOff.length :=
      (qBuildAddConstBE_gates_len r.1 entOff j).2
    have hselG := qBuildSelectFromArray_gates_len (qBuildAddConstBE r.1 entOff j).1
      (qBuildAddConstBE r.1 entOff j).2 jobSlice
    have hselN := qBuildSelectFromArray_nextWire (qBuildAddConstBE r.1 entOff j).1
      (qBuildAddConstBE r.1 entOff j).2 jobSlice
    rw [haddL] at hselG hselN
    simp only [List.length_append, List.length_singleton] at ih ⊢
    rw [Nat.add_mul, Nat.one_mul]
    refine ⟨by omega, by omega, by omega, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · rw [List.getElem_append_left hlt]
      have := ih.2.2.2 i hlt
      exact lt_of_lt_of_le this (Nat.max_le.mpr
        ⟨le_max_left _ _, le_trans (Nat.add_le_add_left (by omega) _) (le_max_right _ _)⟩)
    · subst heq
      rw [List.getElem_append_right (by omega)]
      simp only [ih.2.2.1, Nat.sub_self, List.getElem_singleton]
      have := hselN.2; omega

/-- Build `entBits` (`m = 8 + lQ` wires) by folding `qBuildAddConstBE` and `qBuildSelectFromArray`.
Args: `[bPtr, gatesPtr, maxGates, entOffPtr, bw, jobPtr, k, m]`.
Locals (`K = 12`): `0..7: args, 8: entPtr, 9: idx, 10: offJPtr, 11: bitJ`. -/
def qbEntFoldCond : MiniExpr 12 := .bin .lt (.var 9) (.var 7)

def qbEntFoldBody (qbAddConstOff qbSelectOff : ℕ) : List MiniInstr :=
  let al := seqMini ((MiniExpr.var 7 : MiniExpr 12).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 8))
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 12).compile 0) (setLocalProg 0 9)
  let cAddC := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 3, .var 4, .var 9] : List (MiniExpr 12)))
    (seqMini [⟨.call, qbAddConstOff⟩] (setLocalProg 0 10))
  let cSel := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 10, .var 4, .var 5, .var 6] : List (MiniExpr 12)))
    (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 11))
  let st := seqMini ((MiniExpr.bin .add (.var 8) (.var 9) : MiniExpr 12).compile 0)
    (seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 1) [⟨.store, 0⟩])
  let inc := seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 12).compile 0)
    (setLocalProg 0 9)
  let lp := whileMini (qbEntFoldCond.compile 0)
    (seqMini cAddC (seqMini cSel (seqMini st inc)))
  let ret := seqMini ((MiniExpr.var 8 : MiniExpr 12).compile 0) freeFrameProg
  seqMini al (seqMini sIdx (seqMini lp ret))

def qbEntFoldCode (qbAddConstOff qbSelectOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 8 12) (qbEntFoldBody qbAddConstOff qbSelectOff)

def qbEntFoldBodyMem (bw k m : ℕ) : ℕ :=
  m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1700 + 200
def qbEntFoldBodyTime (bw k m : ℕ) : ℕ :=
  m * k * bw * 700 + m * k * 1730 + m * bw * 2450 + m * 4060 +
    k * bw * 700 + k * 1730 + bw * 2450 + 4100
def qbEntFoldMem (bw k m : ℕ) : ℕ := 12 + 4 + 14 * 8 + qbEntFoldBodyMem bw k m
def qbEntFoldTime (bw k m : ℕ) : ℕ := 2 + 6 * 8 + qbEntFoldBodyTime bw k m

def qbEntFoldEnv (bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr idx offJPtr
    bitJ : ℕ) : Fin 12 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => entOffPtr
  | ⟨4, _⟩ => bw
  | ⟨5, _⟩ => jobPtr
  | ⟨6, _⟩ => k
  | ⟨7, _⟩ => m
  | ⟨8, _⟩ => entPtr
  | ⟨9, _⟩ => idx
  | ⟨10, _⟩ => offJPtr
  | ⟨11, _⟩ => bitJ

def QBEntFoldPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates entOffPtr bw jobPtr k m qb entOff jobSlice,
    args = [bPtr, gatesPtr, maxGates, entOffPtr, bw, jobPtr, k, m] ∧
    m < 2 ^ cfg.W ∧ entOff.length = bw ∧ jobSlice.length = k ∧
    ArrOk cfg mem entOffPtr entOff ∧ ArrOk cfg mem jobPtr jobSlice ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (entOffPtr + j)) ∧
    (∀ j, j < k → ¬ BuilderMut bPtr gatesPtr maxGates (jobPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + m * (7 * bw + k * (2 * bw + 2)) ≤ maxGates ∧
    qb.nextWire + m * (7 * bw + k * (2 * bw + 2)) < 2 ^ cfg.W

def QBEntFoldPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr,
    args = [bPtr, gatesPtr, maxGates, entOffPtr, bw, jobPtr, k, m] ∧ res = [entPtr] ∧
    m0.length ≤ entPtr ∧
    ∀ qb entOff jobSlice, entOff.length = bw → jobSlice.length = k →
      ArrOk cfg m0 entOffPtr entOff → ArrOk cfg m0 jobPtr jobSlice →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', entBits) := (List.range m).foldl (qEntStep entOff jobSlice) (qb, [])
      ArrOk cfg mem entPtr entBits ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbEntFoldPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBEntFoldPre cfg m0.mem args) :
    QBEntFoldPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, eP, bw, jP, k, m, qb, eO, jS, ha, hmW, hel, hjl, hea, hja, hed,
    hjd, hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, eP, bw, jP, k, m, qb, eO, jS, ha, hmW, hel, hjl, arrOk_frameFalse hfr hea,
    arrOk_frameFalse hfr hja, hed, hjd, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbEntFoldPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBEntFoldPre cfg m.mem args) :
    QBEntFoldPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbEntFoldPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbEntFoldPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBEntFoldPost cfg m1.mem args m2.mem res) :
    QBEntFoldPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, eP, bw, jP, k, m, oP, ha, hr, ho, hfn⟩
  exact ⟨bP, gP, mG, eP, bw, jP, k, m, oP, ha, hr, le_trans h01.1 ho,
    fun qb eO jS hel hjl hea hja hqb =>
      hfn qb eO jS hel hjl (arrOk_frameFalse h01 hea) (arrOk_frameFalse h01 hja)
        (builderMemOk_frameFalse h01 hqb)⟩

theorem qbEntFoldPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hfp0 : fp + K ≤ m0.mem.length)
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBEntFoldPost cfg m0.mem args m1.mem res) :
    QBEntFoldPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, eP, bw, jP, k, m, oP, ha, hr, ho, hfn⟩
  refine ⟨bP, gP, mG, eP, bw, jP, k, m, oP, ha, hr, ho, fun qb eO jS hel hjl hea hja hqb => ?_⟩
  have h1 := hfn qb eO jS hel hjl hea hja hqb
  refine ⟨arrOk_frameDisj hfr (fun j hj => by omega) h1.1,
    builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbEntFold_execOk {lib : List MiniInstr}
    {qbConstBEOff qbGateOff qbFoldOff _qbEqVecOff qbEqConstBEOff qbAddVecOff qbAddConstOff
      qbSelectOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hAddC : MiniMutSubSpec (qbAddConstBECode qbConstBEOff qbAddVecOff) lib qbAddConstOff
      cfg dataBits witBits builderMutOf (QBAddConstBEPre cfg) (QBAddConstBEPost cfg)
      (fun a => qbAddConstMem (a.getD 4 0)) (fun a => qbAddConstTime (a.getD 4 0)))
    (hSel : MiniMutSubSpec (qbSelectArrCode qbGateOff qbFoldOff qbEqConstBEOff) lib qbSelectOff
      cfg dataBits witBits builderMutOf (QBSelectArrPre cfg) (QBSelectArrPost cfg)
      (fun a => qbSelectMem (a.getD 4 0) (a.getD 6 0))
      (fun a => qbSelectTime (a.getD 4 0) (a.getD 6 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbEntFoldCode qbAddConstOff qbSelectOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBEntFoldPre cfg s.mem args ∧
          s.mem.length + qbEntFoldMem (args.getD 4 0) (args.getD 6 0) (args.getD 7 0) + 4 ≤
            cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length +
            qbEntFoldMem (args.getD 4 0) (args.getD 6 0) (args.getD 7 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBEntFoldPost cfg s.mem args s'.mem res)
        (fun _ => qbEntFoldTime (args.getD 4 0) (args.getD 6 0) (args.getD 7 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbEntFoldBodyMem (a.getD 4 0) (a.getD 6 0) (a.getD 7 0)
  let bodyTime : List ℕ → ℕ := fun a => qbEntFoldBodyTime (a.getD 4 0) (a.getD 6 0) (a.getD 7 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 8) (K := 12) bodyMem
    bodyTime (MutOf := builderMutOf) (PreMem := QBEntFoldPre cfg) (PostMem := QBEntFoldPost cfg)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, entOffPtr, bw, jobPtr, k, m, qb, entOff,
    jobSlice, rfl, hmW, hel, hjl, heOrig, hjOrig, hed, hjd, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have he0 := arrOk_frameFalse hfrOrig heOrig
  have hj0 := arrOk_frameFalse hfrOrig hjOrig
  have henv0 : (fun j : Fin 12 =>
      ([bPtr, gatesPtr, maxGates, entOffPtr, bw, jobPtr, k, m] : List ℕ).getD j.1 0) =
      qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbEntFoldBodyMem bw k m ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h0W : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, entOffPtr, bw, jobPtr, k, m]
  have hBM_mut' : ∀ (Mut' : ℕ → Prop), (∀ a, Mut a → Mut' a) → ∀ a,
      BuilderMut bPtr gatesPtr maxGates a →
      Mut' a ∧ ¬ (fp ≤ a ∧ a < fp + 12) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun Mut' hSM a ha => ⟨hSM a (hmut0 a ha), by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  have hAl : MiniStateOk lib
      (seqMini ((MiniExpr.var 7 : MiniExpr 12).compile 0) (seqMini [⟨.alloc,
        0⟩] (setLocalProg 0 8)))
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 12 s0
          (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice)
      (fun s => ∃ entPtr Mut', (∀ a, Mut a → Mut' a) ∧ s0.mem.length ≤ entPtr ∧
        entPtr + m ≤ s.mem.length ∧
        MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
          (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr 0 0 0)
          vs cs (m + 20) s ∧
        (∀ j, j < m → Mut' (entPtr + j) ∧ entPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice) 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_allocSet_le (i := 8) (lenE := .var 7) (envOf := readEnv fp 12) (Δ := 0)
        (fun s ⟨hf, _, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
          have hmc : (MiniExpr.var 7 : MiniExpr 12).memCost = 8 := rfl
          have hev7 : (MiniExpr.var 7 : MiniExpr 12).eval cfg witBits s.mem
              (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m 0 0 0 0) = m := rfl
          have hExp : m + 26 ≤ qbEntFoldBodyMem bw k m := by
            dsimp only [qbEntFoldBodyMem]
            have h0 : 0 ≤ m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 := Nat.zero_le _
            omega
          exact ⟨hf, trivial, by rw [hev7]; omega⟩)
        (fun s s' ptr ⟨hf, hbm, hea, hja⟩ hp1 hpLen hf' hfr hz => by
          have hev7 : (MiniExpr.var 7 : MiniExpr 12).eval cfg witBits s.mem (readEnv fp 12 s) =
              m := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev7] at hpLen hz
          have hupd : Function.update
              (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m 0 0 0 0) 8 ptr =
              qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m ptr 0 0 0 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.var 7 : MiniExpr 12).memCost = 8 := rfl
          have hev7' : (MiniExpr.var 7 : MiniExpr 12).eval cfg witBits s.mem
              (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m 0 0 0 0) = m := rfl
          rw [miniFrameOk_readEnv_eq hf.1, hev7', hupd] at hf'
          have hBM' := builderMemOk_frameDisj hfr (fun a ha => by
            have := hMutB a (hmut0 a ha); omega) hbm
          have hE' := arrOk_frameDisj hfr (fun j hj => by have := heOrig.1; omega) hea
          have hJ' := arrOk_frameDisj hfr (fun j hj => by have := hjOrig.1; omega) hja
          refine ⟨ptr, fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + m), fun _ h => Or.inl h,
            le_trans hf.2.1.1 hp1, hpLen, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, fun j hj =>
            ⟨Or.inr (by omega), by
              have := hfpMin; have := cfg.minAddr_ge; have := hf.2.1.1; omega⟩,
            hBM', hE', hJ'⟩))
  let stepG := 7 * bw + k * (2 * bw + 2)
  let stepΔ := k * bw * 1200 + k * 2200 + bw * 3200 + 1616
  have hmStepΔ : m * stepΔ =
      m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1616 := by
    dsimp only [stepΔ]; ring
  have hAfterAlloc : ∀ (entPtr : ℕ) (Mut' : ℕ → Prop),
      (∀ a, Mut a → Mut' a) → s0.mem.length ≤ entPtr →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 12).compile 0) (setLocalProg 0 9))
          (seqMini (whileMini (qbEntFoldCond.compile 0)
              (seqMini (seqMini (compileArgs 0
                      ([.var 0, .var 1, .var 2, .var 3, .var 4, .var 9] : List (MiniExpr 12)))
                    (seqMini [⟨.call, qbAddConstOff⟩] (setLocalProg 0 10)))
                (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 10, .var 4,
                        .var 5, .var 6] : List (MiniExpr 12)))
                      (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 11)))
                  (seqMini (seqMini ((MiniExpr.bin .add (.var 8) (.var 9) :
                          MiniExpr 12).compile 0) (seqMini ((MiniExpr.var 11 :
                          MiniExpr 12).compile 1) [⟨.store, 0⟩]))
                    (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 12).compile 0)
                      (setLocalProg 0 9))))))
            (seqMini ((MiniExpr.var 8 : MiniExpr 12).compile 0) freeFrameProg)))
        cfg dataBits witBits
        (fun s => entPtr + m ≤ s.mem.length ∧
          MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
            (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr 0 0 0)
            vs cs (m + 20) s ∧
          (∀ j, j < m → Mut' (entPtr + j) ∧ entPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 12)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBEntFoldPost cfg orig.mem argsL s'.mem res)
        (qbEntFoldBodyTime bw k m - 10) := by
    intro entPtr Mut' hSM hEntS0
    let St := fun idx offJ bitJ Δ s =>
      MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
        (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr idx offJ bitJ)
        vs cs Δ s
    have hSIdx : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 12).compile 0) (setLocalProg 0 9))
        cfg dataBits witBits
        (fun s => entPtr + m ≤ s.mem.length ∧ St 0 0 0 (m + 20) s ∧
          (∀ j, j < m → Mut' (entPtr + j) ∧ entPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice)
        (fun s => entPtr + m ≤ s.mem.length ∧ St 0 0 0 (m + 32) s ∧
          (∀ j, j < m → Mut' (entPtr + j) ∧ entPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice) 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 9) (e := .const 0) (envOf := readEnv fp 12) (Δ := m + 20)
          (fun s ⟨_, hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
            have hmc : (MiniExpr.const 0 : MiniExpr 12).memCost = 2 := rfl
            have hExp : m + 36 ≤ qbEntFoldBodyMem bw k m := by
              dsimp only [qbEntFoldBodyMem]
              have h0 : 0 ≤ m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 := Nat.zero_le _
              omega
            exact ⟨hf, h0W, by omega⟩)
          (fun s s' ⟨hlS, hf, hm0, hbm, hea, hja⟩ hf' hfr => by
            have hev : (MiniExpr.const 0 : MiniExpr 12).eval cfg witBits s.mem
                (readEnv fp 12 s) = 0 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            have hupd : Function.update
                (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr 0 0 0)
                9 0 =
                qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr 0 0 0 := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 12).memCost = 2 := rfl
            refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hm0,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbm,
              arrOk_frameDisj hfr (fun j hj => by have := heOrig.1; omega) hea,
              arrOk_frameDisj hfr (fun j hj => by have := hjOrig.1; omega) hja⟩))
    let curF := fun (idx : ℕ) => (List.range idx).foldl (qEntStep entOff jobSlice) (qb, [])
    let LoopInv : MiniState → Prop := fun s =>
      ∃ idx off0 bit0, idx ≤ m ∧ entPtr + m ≤ s.mem.length ∧
        St idx off0 bit0 (m + 32 + idx * stepΔ) s ∧
        (∀ j, j < m → Mut' (entPtr + j) ∧ entPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF idx).1 ∧
        ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice ∧
        ∀ j (hj : j < idx), s.mem.getD (entPtr + j) 0 =
          (curF idx).2[j]'(by
            have hs := (qEntFold_stats entOff jobSlice qb (List.range idx)).2.2.1
            rw [hs, List.length_range]; exact hj)
    let BodyPre : MiniState → Prop := fun s =>
      ∃ idx off0 bit0, idx < m ∧ entPtr + m ≤ s.mem.length ∧
        St idx off0 bit0 (m + 50 + idx * stepΔ) s ∧
        (∀ j, j < m → Mut' (entPtr + j) ∧ entPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF idx).1 ∧
        ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice ∧
        ∀ j (hj : j < idx), s.mem.getD (entPtr + j) 0 =
          (curF idx).2[j]'(by
            have hs := (qEntFold_stats entOff jobSlice qb (List.range idx)).2.2.1
            rw [hs, List.length_range]; exact hj)
    let LoopPost : MiniState → Prop := fun s =>
      ∃ off0 bit0, entPtr + m ≤ s.mem.length ∧
        St m off0 bit0 (m + 50 + m * stepΔ) s ∧
        (∀ j, j < m → Mut' (entPtr + j) ∧ entPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF m).1 ∧
        ArrOk cfg s.mem entPtr (curF m).2
    let Var : MiniState → ℕ := fun s => m - s.mem.getD (fp + 9) 0
    let stepProg := seqMini
      (seqMini (compileArgs 0
          ([.var 0, .var 1, .var 2, .var 3, .var 4, .var 9] : List (MiniExpr 12)))
        (seqMini [⟨.call, qbAddConstOff⟩] (setLocalProg 0 10)))
      (seqMini (seqMini (compileArgs 0
              ([.var 0, .var 1, .var 2, .var 10, .var 4, .var 5, .var 6] : List (MiniExpr 12)))
            (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 11)))
        (seqMini (seqMini ((MiniExpr.bin .add (.var 8) (.var 9) : MiniExpr 12).compile 0)
              (seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 12).compile 0)
            (setLocalProg 0 9))))
    have hBodyOk : MiniExecBlockOk lib stepProg cfg dataBits witBits BodyPre
        (fun sc s' => LoopInv s' ∧ Var s' < Var sc)
        (fun _ => k * bw * 700 + k * 1730 + bw * 2450 + 4040) := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨idx, off0, bit0, hidx, hlenS, hf, hm0, hbm, hea, hja, hpref⟩ hcont'
      have hVarSc : Var ms' = m - idx := by
        have hg := hf.1.2.2.2 ⟨9, by decide⟩
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
      let cur := curF idx
      let nxt := curF (idx + 1)
      have hNxtEq : nxt = qEntStep entOff jobSlice cur idx := by
        dsimp only [nxt, cur, curF]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hCurStats := qEntFold_stats entOff jobSlice qb (List.range idx)
      rw [List.length_range, hel, hjl] at hCurStats
      have hleM : idx + 1 ≤ m := hidx
      have hstM : idx * stepΔ ≤ (m - 1) * stepΔ := Nat.mul_le_mul_right _ (by omega)
      have hmulG : (idx + 1) * stepG ≤ m * stepG := Nat.mul_le_mul_right _ hleM
      have hidxW : idx < 2 ^ cfg.W := by omega
      let q1 := qBuildAddConstBE cur.1 entOff idx
      let q2 := qBuildSelectFromArray q1.1 q1.2 jobSlice
      have hQ2 : q2.1 = nxt.1 ∧ nxt.2 = cur.2 ++ [q2.2] := by
        rw [hNxtEq]; simp [qEntStep, q1, q2]
      have hQ1G : q1.1.gates.length ≤ cur.1.gates.length + 7 * bw ∧
          q1.2.length = bw := by
        have h := qBuildAddConstBE_gates_len cur.1 entOff idx
        rw [hel] at h; exact h
      have hQ1N : q1.1.nextWire = cur.1.nextWire + 7 * bw := by
        have h := (qBuildAddConstBE_nextWire cur.1 entOff idx).1
        rw [hel] at h; exact h
      have hIdxStepΔ : idx * stepΔ + stepΔ ≤ m * stepΔ := by
        rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ hleM
      have hIdxStepG : idx * stepG + (7 * bw + k * (2 * bw + 2)) ≤ m * stepG := by
        have h0 : (idx + 1) * stepG ≤ m * stepG := Nat.mul_le_mul_right _ hleM
        dsimp only [stepG] at h0 ⊢; rw [Nat.add_mul, Nat.one_mul] at h0; exact h0
      have hCurG : cur.1.gates.length ≤ qb.gates.length + idx * stepG := by
        simpa [stepG] using hCurStats.1
      have hCurN : cur.1.nextWire ≤ qb.nextWire + idx * stepG := by
        simpa [stepG] using hCurStats.2.1
      have hmStepG : m * stepG = m * (7 * bw + k * (2 * bw + 2)) := rfl
      have hQ2W : q2.2 < 2 ^ cfg.W := by
        have h := (qBuildSelectFromArray_nextWire q1.1 q1.2 jobSlice).2
        rw [hQ1G.2, hQ1N, hjl] at h
        have h2 : (qBuildSelectFromArray q1.1 q1.2 jobSlice).2 <
            max 1 (cur.1.nextWire + 7 * bw + k * (2 * bw + 2)) := h
        have h3 : cur.1.nextWire + 7 * bw + k * (2 * bw + 2) < 2 ^ cfg.W := by
          linarith only [hCurN, hIdxStepG, hnwW, hmStepG]
        exact lt_of_lt_of_le h2 (max_le (le_of_lt h1W) (le_of_lt h3))
      let Inv0 := fun offA bitA ΔA qbA kPr (s : MiniState) =>
        entPtr + m ≤ s.mem.length ∧ St idx offA bitA ΔA s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qbA ∧
        ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice ∧
        (∀ j (hj : j < idx),
          s.mem.getD (entPtr + j) 0 = cur.2[j]'(by rw [hCurStats.2.2.1]; exact hj)) ∧
        (kPr = true → s.mem.getD (entPtr + idx) 0 = q2.2)
      have hCAddC : MiniStateOk lib
          (seqMini (compileArgs 0
              ([.var 0, .var 1, .var 2, .var 3, .var 4, .var 9] : List (MiniExpr 12)))
            (seqMini [⟨.call, qbAddConstOff⟩] (setLocalProg 0 10))) cfg dataBits witBits
          (Inv0 off0 bit0 (m + 50 + idx * stepΔ) cur.1 false)
          (fun s => ∃ offJ, s0.mem.length ≤ offJ ∧
            Inv0 offJ bit0 (m + 50 + idx * stepΔ + bw * 3200 + 860) q1.1 false s ∧
            ArrOk cfg s.mem offJ q1.2)
          (bw * 1750 + 2030) :=
        qb_callAddConst hAddC (iOut := 10) (bReg := 0) (gReg := 1) (mReg := 2)
          (xsE := .var 3) (nE := .var 4) (cE := .var 9)
          (envOf := readEnv fp 12) (Δ := m + 50 + idx * stepΔ) (maxLen := bw)
          (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
          (fun s ⟨_, hfL, hbmL, heaL, _⟩ => by
            refine ⟨cur.1, entOff, ?_⟩
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
            have hk0 : 0 ≤ k * bw * 1200 + k * 2200 := Nat.zero_le _
            have hStepDef : stepΔ = k * bw * 1200 + k * 2200 + bw * 3200 + 1616 := rfl
            have hExp : m + 50 + idx * stepΔ + bw * 3200 + 870 ≤
                m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1700 + 200 := by
              linarith only [hmStepΔ, hIdxStepΔ, hk0, hStepDef]
            have hk20 : 0 ≤ k * (2 * bw + 2) := Nat.zero_le _
            have hgl : cur.1.gates.length + 7 * bw ≤ maxGates := by
              linarith only [hCurG, hIdxStepG, hngLt, hmStepG, hk20]
            have hnw : cur.1.nextWire + 7 * bw < 2 ^ cfg.W := by
              linarith only [hCurN, hIdxStepG, hnwW, hmStepG, hk20]
            dsimp only [MiniExpr.eval, qbEntFoldEnv]
            exact ⟨hfL, trivial, trivial, trivial, le_rfl, hidxW, hel, heaL, hed, hbmL, hgl,
              hnw, hBM_mut' Mut' hSM, by linarith only [hml, hs0Max, hExp]⟩)
          (fun s s' offJ qbL eL ⟨hlS, hfL, hbmCur, heaL, hjaL, hpr, _⟩ helL heaQ hbmQ
              hf' hfr ho harr' hbm' => by
            rw [miniFrameOk_readEnv_eq hfL.1] at helL heaQ harr' hbmQ hf' hfr hbm'
            dsimp only [MiniExpr.eval, qbEntFoldEnv] at helL heaQ harr' hbm'
            have hqbEq : qbL = cur.1 := builderMemOk_unique hbmQ hbmCur
            have heEq : eL = entOff := List.ext_getElem (helL.trans hel.symm) fun j hj1 hj2 =>
              (heaQ.2.2 j hj1).2.1.symm.trans (heaL.2.2 j hj2).2.1
            subst hqbEq heEq
            change MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
              (Function.update (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m
                entPtr idx off0 bit0) 10 offJ) vs cs _ s' at hf'
            change ArrOk cfg s'.mem offJ q1.2 at harr'
            change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates q1.1 at hbm'
            have hupd : Function.update
                (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr idx
                  off0 bit0) 10 offJ =
                qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr idx
                  offJ bit0 := by funext j; fin_cases j <;> rfl
            rw [hupd] at hf'
            refine ⟨offJ, le_trans hfL.2.1.1 ho, ⟨le_trans hlS hfr.1,
              ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hbm',
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact hed j (by rw [← hel]; exact hj) hb
                · have := heOrig.1; omega) heaL,
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact hjd j (by rw [← hjl]; exact hj) hb
                · have := hjOrig.1; omega) hjaL,
              fun j hj => by
                have hnoB : ¬ BuilderMut bPtr gatesPtr maxGates (entPtr + j) := by
                  have hlt := builderMemOk_mut_lt hqb0 (a := entPtr + j); intro hb
                  exact absurd (hlt hb) (by omega)
                have hdisjA : ¬ (BuilderMut bPtr gatesPtr maxGates (entPtr + j) ∨
                    (fp ≤ entPtr + j ∧ entPtr + j < fp + 12)) :=
                  fun h => h.elim hnoB (by omega)
                have hg := hfr.2 (entPtr + j) (by omega) hdisjA (hm0 j (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj,
              fun h => absurd h (by decide)⟩, harr'⟩)
      have hAfterAdd : MiniStateOk lib
          (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 10, .var 4, .var 5,
                  .var 6] : List (MiniExpr 12)))
                (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 11)))
            (seqMini (seqMini ((MiniExpr.bin .add (.var 8) (.var 9) : MiniExpr 12).compile 0)
                  (seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 1) [⟨.store, 0⟩]))
              (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 12).compile 0)
                (setLocalProg 0 9))))
          cfg dataBits witBits
          (fun s => ∃ offJ, s0.mem.length ≤ offJ ∧
            Inv0 offJ bit0 (m + 50 + idx * stepΔ + bw * 3200 + 860) q1.1 false s ∧
            ArrOk cfg s.mem offJ q1.2)
          (fun s' => LoopInv s' ∧ Var s' < Var ms')
          (k * bw * 700 + k * 1730 + bw * 700 + 2010) := by
        intro c2 he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨offJ, hoffS0, hInvS⟩ hcont2
        have hCSel : MiniStateOk lib
            (seqMini (compileArgs 0
                ([.var 0, .var 1, .var 2, .var 10, .var 4, .var 5,
                  .var 6] : List (MiniExpr 12)))
              (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 11))) cfg dataBits witBits
            (fun s => Inv0 offJ bit0 (m + 50 + idx * stepΔ + bw * 3200 + 860) q1.1 false s ∧
              ArrOk cfg s.mem offJ q1.2)
            (Inv0 offJ q2.2 (m + 50 + idx * stepΔ + bw * 3200 + 860 +
              k * bw * 1200 + k * 2200 + 690) q2.1 false)
            (k * bw * 700 + k * 1730 + bw * 700 + 1985) :=
          qb_callSelectArr hSel (iOut := 11) (bReg := 0) (gReg := 1) (mReg := 2)
            (idxE := .var 10) (idxLenE := .var 4) (arrE := .var 5) (arrLenE := .var 6)
            (envOf := readEnv fp 12) (Δ := m + 50 + idx * stepΔ + bw * 3200 + 860)
            (maxIdxLen := bw) (maxArrLen := k)
            (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
            (fun s ⟨⟨_, hfL, hbmL, _, hjaL, _⟩, hoaL⟩ => by
              refine ⟨q1.1, q1.2, jobSlice, ?_⟩
              rw [miniFrameOk_readEnv_eq hfL.1]
              have hml := hfL.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
              have hStepDef : stepΔ = k * bw * 1200 + k * 2200 + bw * 3200 + 1616 := rfl
              have hExp : m + 50 + idx * stepΔ + bw * 3200 + 860 +
                  k * bw * 1200 + k * 2200 + 700 ≤
                  m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1700 + 200 := by
                linarith only [hmStepΔ, hIdxStepΔ, hStepDef]
              have hoaD : ∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (offJ + j) :=
                fun j hj hbA => by have hlt := builderMemOk_mut_lt hqb0 hbA; omega
              have hgl : q1.1.gates.length + k * (2 * bw + 2) ≤ maxGates := by
                linarith only [hCurG, hQ1G.1, hIdxStepG, hngLt, hmStepG]
              have hnw : q1.1.nextWire + k * (2 * bw + 2) < 2 ^ cfg.W := by
                linarith only [hCurN, hQ1N, hIdxStepG, hnwW, hmStepG]
              dsimp only [MiniExpr.eval, qbEntFoldEnv]
              exact ⟨hfL, trivial, trivial, trivial, trivial, le_rfl, le_rfl, hQ1G.2, hjl,
                hoaL, hjaL, hoaD, hjd, hbmL, hgl, hnw, hBM_mut' Mut' hSM,
                by linarith only [hml, hs0Max, hExp]⟩)
            (fun s s' qbL iL jL ⟨⟨hlS, hfL, hbmCur, heaL, hjaL, hpr, _⟩, hoaL⟩
                hilL hjlL hoaQ hjaQ hbmQ hf' hfr hbm' => by
              rw [miniFrameOk_readEnv_eq hfL.1] at hilL hjlL hoaQ hjaQ hbmQ hf' hfr hbm'
              dsimp only [MiniExpr.eval, qbEntFoldEnv] at hilL hjlL hoaQ hjaQ
              have hqbEq : qbL = q1.1 := builderMemOk_unique hbmQ hbmCur
              have hiEq : iL = q1.2 := List.ext_getElem (hilL.trans hQ1G.2.symm) fun j hj1 hj2 =>
                (hoaQ.2.2 j hj1).2.1.symm.trans (hoaL.2.2 j hj2).2.1
              have hjEq : jL = jobSlice := List.ext_getElem (hjlL.trans hjl.symm) fun j hj1 hj2 =>
                (hjaQ.2.2 j hj1).2.1.symm.trans (hjaL.2.2 j hj2).2.1
              subst hqbEq hiEq hjEq
              change MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 12 s0
                (Function.update (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m
                  entPtr idx offJ bit0) 11 q2.2) vs cs
                (m + 50 + idx * stepΔ + bw * 3200 + 860 + k * bw * 1200 + k * 2200 + 690) s' at hf'
              change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates q2.1 at hbm'
              have hupd : Function.update
                  (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr idx
                    offJ bit0) 11 q2.2 =
                  qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr idx
                    offJ q2.2 := by funext j; fin_cases j <;> rfl
              rw [hupd] at hf'
              dsimp only [qbEntFoldEnv] at hfr
              refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hbm',
                arrOk_frameDisj hfr (fun j hj => by
                  rintro (hb | hf_)
                  · exact hed j (by rw [← hel]; exact hj) hb
                  · have := heOrig.1; omega) heaL,
                arrOk_frameDisj hfr (fun j hj => by
                  rintro (hb | hf_)
                  · exact hjd j (by rw [← hjl]; exact hj) hb
                  · have := hjOrig.1; omega) hjaL,
                fun j hj => by
                  have hnoB : ¬ BuilderMut bPtr gatesPtr maxGates (entPtr + j) := by
                    have hlt := builderMemOk_mut_lt hqb0 (a := entPtr + j); intro hb
                    exact absurd (hlt hb) (by omega)
                  have hdisjA : ¬ (BuilderMut bPtr gatesPtr maxGates (entPtr + j) ∨
                      (fp ≤ entPtr + j ∧ entPtr + j < fp + 12)) :=
                    fun h => h.elim hnoB (by omega)
                  have hg := hfr.2 (entPtr + j) (by omega) hdisjA (hm0 j (by omega)).2
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                  exact hpr j hj,
                fun h => absurd h (by decide)⟩)
        have hSt : MiniStateOk lib
            (seqMini ((MiniExpr.bin .add (.var 8) (.var 9) : MiniExpr 12).compile 0)
              (seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 1) [⟨.store, 0⟩]))
            cfg dataBits witBits
            (Inv0 offJ q2.2 (m + 50 + idx * stepΔ + bw * 3200 + 860 +
              k * bw * 1200 + k * 2200 + 690) q2.1 false)
            (Inv0 offJ q2.2 (m + 50 + idx * stepΔ + bw * 3200 + 860 +
              k * bw * 1200 + k * 2200 + 716) q2.1 true) 14 :=
          miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
            (mutStateOk_store_le (addrE := .bin .add (.var 8) (.var 9)) (valE := .var 11)
              (envOf := readEnv fp 12) (Δ := m + 50 + idx * stepΔ + bw * 3200 + 860 +
                k * bw * 1200 + k * 2200 + 690)
              (fun s ⟨hlS, hfL, _⟩ => by
                rw [miniFrameOk_readEnv_eq hfL.1]
                have hml := hfL.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
                have hStepDef : stepΔ = k * bw * 1200 + k * 2200 + bw * 3200 + 1616 := rfl
                have hExp : m + 50 + idx * stepΔ + bw * 3200 + 860 + k * bw * 1200 +
                    k * 2200 + 690 + 38 ≤ qbEntFoldBodyMem bw k m := by
                  dsimp only [qbEntFoldBodyMem]
                  linarith only [hmStepΔ, hIdxStepΔ, hStepDef]
                have ham : (MiniExpr.bin .add (.var 8) (.var 9) : MiniExpr 12).memCost =
                    18 := rfl
                have hvm : (MiniExpr.var 11 : MiniExpr 12).memCost = 8 := rfl
                have hSlt : s.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
                have hAddW : entPtr + idx < 2 ^ cfg.W := by omega
                have hAddL : entPtr + idx < s.mem.length := by omega
                dsimp only [MiniExpr.eval, miniBinEval, qbEntFoldEnv]
                exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, trivial, hAddW⟩, trivial, by omega,
                  (hm0 idx hidx).1, by omega, Or.inr (by omega), hAddL⟩)
              (fun s s' ⟨hlS, hfL, hbmL, heaL, hjaL, hpr, _⟩ hf' hlenGe hml' hpres hval' => by
                have hevA : (MiniExpr.bin .add (.var 8) (.var 9) : MiniExpr 12).eval cfg witBits
                    s.mem (readEnv fp 12 s) = entPtr + idx := by
                  rw [miniFrameOk_readEnv_eq hfL.1]; rfl
                have hevV : (MiniExpr.var 11 : MiniExpr 12).eval cfg witBits s.mem
                    (readEnv fp 12 s) = q2.2 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
                rw [miniFrameOk_readEnv_eq hfL.1] at hf'
                rw [hevA] at hpres hval'; rw [hevV] at hval'
                have ham : (MiniExpr.bin .add (.var 8) (.var 9) : MiniExpr 12).memCost =
                    18 := rfl
                have hvm : (MiniExpr.var 11 : MiniExpr 12).memCost = 8 := rfl
                have hlS' : entPtr + m ≤ s'.mem.length := le_trans hlS hlenGe
                have hBM' := builderMemOk_frameDisj
                  ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
                  (fun a ha hEq => by
                    rw [hEq] at ha; exact absurd (builderMemOk_mut_lt hqb0 ha) (by omega)) hbmL
                have hea' := arrOk_frameDisj ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
                  (fun j hj hEq => by
                    have h1 := heOrig.1; rw [hel] at hj h1
                    have h0 : orig.mem.length ≤ s0.mem.length := hfrOrig.1
                    have h2 : s0.mem.length ≤ entPtr := hEntS0
                    omega) heaL
                have hja' := arrOk_frameDisj ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
                  (fun j hj hEq => by
                    have h1 := hjOrig.1; rw [hjl] at hj h1
                    have h0 : orig.mem.length ≤ s0.mem.length := hfrOrig.1
                    have h2 : s0.mem.length ≤ entPtr := hEntS0
                    omega) hjaL
                refine ⟨hlS', ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hBM', hea', hja',
                  fun j hj => by
                    have hg := hpres (entPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                    exact hpr j hj,
                  fun _ => getElem?_some_getD hval'⟩))
        have hInc : MiniStateOk lib
            (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 12).compile 0)
              (setLocalProg 0 9)) cfg dataBits witBits
            (Inv0 offJ q2.2 (m + 50 + idx * stepΔ + bw * 3200 + 860 +
              k * bw * 1200 + k * 2200 + 716) q2.1 true)
            (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
          miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
            (mutStateOk_setVar (i := 9) (e := .bin .add (.var 9) (.const 1))
              (envOf := readEnv fp 12) (Δ := m + 50 + idx * stepΔ + bw * 3200 + 860 +
                k * bw * 1200 + k * 2200 + 716)
              (fun s ⟨_, hfL, _⟩ => by
                rw [miniFrameOk_readEnv_eq hfL.1]
                have hml := hfL.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
                have hStepDef : stepΔ = k * bw * 1200 + k * 2200 + bw * 3200 + 1616 := rfl
                have hExp : m + 50 + idx * stepΔ + bw * 3200 + 860 + k * bw * 1200 +
                    k * 2200 + 716 + 26 ≤ qbEntFoldBodyMem bw k m := by
                  dsimp only [qbEntFoldBodyMem]
                  linarith only [hmStepΔ, hIdxStepΔ, hStepDef]
                have hmc : (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 12).memCost =
                    12 := rfl
                have hidx1W : idx + 1 < 2 ^ cfg.W := by omega
                dsimp only [qbEntFoldBodyMem] at hExp
                exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, h1W, by
                  dsimp only [MiniBinSafe, MiniExpr.eval, qbEntFoldEnv]; exact hidx1W⟩,
                  by linarith only [hml, hs0Max, hExp, hmc]⟩)
              (fun s s' ⟨hlS, hfL, hbmL, heaL, hjaL, hpr, hprIdx⟩ hf' hfr => by
                have hev : (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 12).eval cfg witBits
                    s.mem (readEnv fp 12 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
                have hupd : Function.update (readEnv fp 12 s) 9 (idx + 1) =
                    qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m entPtr (idx + 1)
                      offJ q2.2 := by
                  rw [miniFrameOk_readEnv_eq hfL.1]; funext j; fin_cases j <;> rfl
                rw [hev, hupd] at hf'
                have hmc : (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 12).memCost =
                    12 := rfl
                have hExp : m + 50 + idx * stepΔ + bw * 3200 + 860 + k * bw * 1200 +
                    k * 2200 + 716 + 12 + 10 = m + 32 + (idx + 1) * stepΔ := by
                  dsimp only [stepΔ]; ring
                have hVarS' : Var s' = m - (idx + 1) := by
                  have hg := hf'.1.2.2.2 ⟨9, by decide⟩
                  simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
                have hLenNxt := (qEntFold_stats entOff jobSlice qb (List.range (idx + 1))).2.2.1
                rw [List.length_range] at hLenNxt
                refine ⟨⟨idx + 1, offJ, q2.2, hidx, le_trans hlS hfr.1,
                  ⟨hf'.1, hf'.2.1, by
                    have hml := hf'.2.2; rw [hmc, hExp] at hml; exact hml⟩,
                  hm0,
                  (by
                    change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates nxt.1
                    rw [← hQ2.1]
                    exact (builderMemOk_frameDisj hfr
                      (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL)),
                  arrOk_frameDisj hfr (fun j hj => by have := heOrig.1; omega) heaL,
                  arrOk_frameDisj hfr (fun j hj => by have := hjOrig.1; omega) hjaL,
                  fun j hj => by
                    have hg := hfr.2 (entPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
                    · rw [hpr j hlt]
                      have hElem : (curF (idx + 1)).2[j]'(by rw [hLenNxt]; exact hj) =
                          cur.2[j]'(by rw [hCurStats.2.2.1]; exact hlt) := by
                        simp only [nxt] at hQ2
                        simp only [hQ2.2]
                        exact List.getElem_append_left (by rw [hCurStats.2.2.1]; exact hlt)
                      exact hElem.symm
                    · have hprI := hprIdx rfl
                      rw [← heq] at hprI; rw [hprI]
                      have hL1 : cur.2.length = j := by rw [hCurStats.2.2.1, heq]
                      have hElem : (curF (idx + 1)).2[j]'(by rw [hLenNxt]; exact hj) = q2.2 := by
                        simp only [nxt] at hQ2
                        simp only [hQ2.2]
                        rw [List.getElem_append_right (by rw [hL1])]
                        simp only [hL1, Nat.sub_self, List.getElem_singleton]
                      exact hElem.symm⟩,
                  by rw [hVarS', hVarSc]; omega⟩))
        exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only)
          (miniStateOk_seq hCSel (miniStateOk_seq hSt hInc)))
          he2 hc2 hr2 hl2 hp2 hInvS hcont2
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only)
        (miniStateOk_seq hCAddC hAfterAdd))
        he' hc' hrel' hlen' hpc' ⟨hlenS, hf, hbm, hea, hja, hpref, fun h => absurd h (by decide)⟩
        hcont'
    have hLoop : MiniStateOk lib (whileMini (qbEntFoldCond.compile 0) stepProg)
        cfg dataBits witBits LoopInv LoopPost
        ((m + 1) * (k * bw * 700 + k * 1730 + bw * 2450 + 4055)) :=
      have hTs : 9 + (k * bw * 700 + k * 1730 + bw * 2450 + 4040) + 2 ≤
          k * bw * 700 + k * 1730 + bw * 2450 + 4055 := by omega
      miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
        (fun s _ => by
          have hcT : qbEntFoldCond.timeCost = 9 := rfl
          have hSub : Var s ≤ m := Nat.sub_le _ _
          rw [hcT]; exact Nat.mul_le_mul (Nat.add_le_add_right hSub 1) hTs)
        (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 12) qbEntFoldCond
          (k * bw * 700 + k * 1730 + bw * 2450 + 4040) vs cs
          (fun s h => by
            rcases h with ⟨idx, _, _, hle, _, hf, _, _, _, _, _⟩
            rw [miniFrameOk_readEnv_eq hf.1]
            have hml := hf.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
            have hcM : qbEntFoldCond.memCost = 18 := rfl
            have hst : idx * stepΔ ≤ m * stepΔ := Nat.mul_le_mul_right _ hle
            have hExp : m + 32 + idx * stepΔ + 18 + 12 ≤
                m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1700 + 200 := by
              linarith only [hst, hmStepΔ]
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
              by linarith only [hml, hs0Max, hcM, hExp]⟩)
          hBodyOk
          (fun s s1 ⟨idx, o0, b0, hle, hlenS, hf, hm0, hbm, _, _, hpr⟩ hfr hml1 hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hEq : idx = m := by
              change (if idx < m then 1 else 0) = 0 at hev0
              by_contra hne; rw [if_pos (by omega)] at hev0; omega
            subst idx
            have hStats := qEntFold_stats entOff jobSlice qb (List.range m)
            rw [List.length_range, hel, hjl] at hStats
            have hcM : qbEntFoldCond.memCost = 18 := rfl
            have hlenS1 : entPtr + m ≤ s1.mem.length := le_trans hlenS hfr.1
            have hS1W : s1.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
              have hml := hf.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
              have hExp : m + 32 + m * stepΔ + 18 ≤
                  m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1700 + 200 := by
                linarith only [hmStepΔ]
              linarith only [hml1, hml, hs0Max, hcM, hExp]) cfg.hMaxW
            refine ⟨o0, b0, hlenS1,
              ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩,
              hm0, builderMemOk_frameFalse hfr hbm,
              ⟨by rw [hStats.2.2.1]; exact hlenS1, by rw [hStats.2.2.1]; exact by omega,
                fun q hq => ?_⟩⟩
            rw [hStats.2.2.1] at hq
            have hm := memFrame_false_range_getD hfr
              (fun u hu => ⟨by omega, (hm0 u hu).2⟩) q hq
            have hinv := hpr q hq
            have hnwQ : (curF m).2[q]'(by rw [hStats.2.2.1]; exact hq) < 2 ^ cfg.W := by
              have hlt := hStats.2.2.2 q (by rw [hStats.2.2.1]; exact hq)
              exact lt_of_lt_of_le hlt (max_le (le_of_lt h1W) (le_of_lt hnwW))
            exact ⟨(hm0 q hq).2, by rw [hm.2.2]; exact hinv, hnwQ⟩)
          (fun s s1 ⟨idx, o0, b0, hle, hlenS, hf, hm0, hbm, hea, hja, hpr⟩ hfr _ hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hLt : idx < m := by
              change (if idx < m then 1 else 0) ≠ 0 at hevnz
              by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
            have hcM : qbEntFoldCond.memCost = 18 := rfl
            have hVs : Var s = m - idx := by
              have hg := hf.1.2.2.2 ⟨9, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            have hVs1 : Var s1 = m - idx := by
              have hg := hfs.2.2.2 ⟨9, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            refine ⟨⟨idx, o0, b0, hLt, le_trans hlenS hfr.1,
              ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩,
              hm0, builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hea,
              arrOk_frameFalse hfr hja, fun j hj => ?_⟩, by omega⟩
            have hm := memFrame_false_range_getD hfr
              (fun u hu => ⟨by omega, (hm0 u hu).2⟩) j (by omega)
            rw [hm.2.2]; exact hpr j hj)
          (fun _ s' _ h => by
            rcases h with ⟨idx', _, _, hle', _, hf', _, _, _, _, _⟩
            have hml := hf'.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
            have hst : idx' * stepΔ ≤ m * stepΔ := Nat.mul_le_mul_right _ hle'
            have hExp : m + 32 + idx' * stepΔ + 4 ≤
                m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1700 + 200 := by
              linarith only [hst, hmStepΔ]
            exact ⟨hf'.1.1.hLen, by linarith only [hml, hs0Max, hExp]⟩)
          (fun _ p ⟨idx, o0, b0, hlt, hl, hf, hm0, hbm, hea, hja, hpr⟩ =>
            ⟨idx, o0, b0, hlt, hl, mutFrameInv_with_pc p hf, hm0, hbm, hea, hja, hpr⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨idx, o0, b0, hle, hl, hf, hm0, hbm, hea, hja, hpr⟩ =>
            ⟨idx, o0, b0, hle, hl, mutFrameInv_with_pc p hf, hm0, hbm, hea, hja, hpr⟩)
          (fun _ p ⟨o0, b0, hl, hf, hm0, hbm, hha⟩ =>
            ⟨o0, b0, hl, mutFrameInv_with_pc p hf, hm0, hbm, hha⟩)
          (fun _ h => by
            rcases h with ⟨idx, _, _, hlt, _, hf, _, _, _, _, _⟩
            have hg := hf.1.2.2.2 ⟨9, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
            exact Nat.sub_pos_of_lt hlt))
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 8 : MiniExpr 12).compile 0) freeFrameProg)
        cfg dataBits witBits LoopPost
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 12)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBEntFoldPost cfg orig.mem argsL s'.mem res) 6 := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨o0, b0, hlp⟩ hcont'
      have hR : MiniStateOk lib
          (seqMini ((MiniExpr.var 8 : MiniExpr 12).compile 0) freeFrameProg)
          cfg dataBits witBits
          (fun s => entPtr + m ≤ s.mem.length ∧ St m o0 b0 (m + 50 + m * stepΔ) s ∧
            (∀ j, j < m → Mut' (entPtr + j) ∧ entPtr + j ≠ cfg.M) ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF m).1 ∧
            ArrOk cfg s.mem entPtr (curF m).2)
          (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
            MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 12)) s0 s' ∧
            s'.mem.length ≤
              s0.mem.length + (m + 50 + m * stepΔ) + (MiniExpr.var 8 : MiniExpr 12).memCost + 4 ∧
            QBEntFoldPost cfg orig.mem argsL s'.mem res) 6 :=
        mutStateOk_returnExpr_shrink (lib := lib) hSM hMutB
        (P := fun s => entPtr + m ≤ s.mem.length ∧ St m o0 b0 (m + 50 + m * stepΔ) s ∧
          (∀ j, j < m → Mut' (entPtr + j) ∧ entPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF m).1 ∧
          ArrOk cfg s.mem entPtr (curF m).2)
        (e := (.var 8 : MiniExpr 12)) (envOf := readEnv fp 12) (Δ := m + 50 + m * stepΔ)
        (PostMem := fun _ a m' r' => QBEntFoldPost cfg orig.mem a m' r') (args := argsL)
        (fun s ⟨_, hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hml := hf.2.2; dsimp only [qbEntFoldBodyMem] at hs0Max
          have hmc : (MiniExpr.var 8 : MiniExpr 12).memCost = 8 := rfl
          have hExp : m + 50 + m * stepΔ + 8 + 12 ≤
              m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1700 + 200 := by
            linarith only [hmStepΔ]
          exact ⟨hf, trivial, by linarith only [hml, hs0Max, hmc, hExp]⟩)
        (fun s s' ⟨hlS, hf, hm0, hbm, hao⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 8 : MiniExpr 12).eval cfg witBits s.mem (readEnv fp 12 s) =
              entPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, entOffPtr, bw, jobPtr, k, m, entPtr, rfl, rfl,
            le_trans hfrOrig.1 hEntS0, fun qb1 eO1 jS1 hel1 hjl1 hea1 hja1 hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          have heEq : eO1 = entOff := List.ext_getElem (hel1.trans hel.symm) fun j hj1 hj2 =>
            (hea1.2.2 j hj1).2.1.symm.trans (heOrig.2.2 j hj2).2.1
          have hjEq : jS1 = jobSlice := List.ext_getElem (hjl1.trans hjl.symm) fun j hj1 hj2 =>
            (hja1.2.2 j hj1).2.1.symm.trans (hjOrig.2.2 j hj2).2.1
          subst hqbEq heEq hjEq
          exact ⟨arrOk_frameFalse hfrSelf hao, builderMemOk_frameFalse hfrSelf hbm⟩)
      refine miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
        (by decide) hR he' hc' hrel' hlen' hpc' hlp hcont'
      have hmc : (MiniExpr.var 8 : MiniExpr 12).memCost = 8 := rfl
      have hExp : m + 50 + m * stepΔ + 8 + 4 ≤
          m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1700 + 200 := by
        linarith only [hmStepΔ]
      have hBM : bodyMem argsL =
          m * k * bw * 1200 + m * k * 2200 + m * bw * 3200 + m * 1700 + 200 := rfl
      exact ⟨res, hok, hfr, by rw [hBM]; linarith only [hml, hmc, hExp], hpost⟩
    intro code_ hxt_
    refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_seq hSIdx (miniStateOk_seq
        (miniStateOk_mono (fun _ ⟨hl, hf, hm0, hbm, hea, hja⟩ => ⟨0, 0, 0, Nat.zero_le _, hl,
          by simpa [curF] using hf, hm0, by simpa [curF] using hbm, hea, hja,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩) (fun _ h => h) le_rfl hLoop) hRet)) hxt_
    have hMul : (m + 1) * (k * bw * 700 + k * 1730 + bw * 2450 + 4055) =
        m * k * bw * 700 + m * k * 1730 + m * bw * 2450 + m * 4055 +
          k * bw * 700 + k * 1730 + bw * 2450 + 4055 := by ring
    have hm5 : m * 4055 ≤ m * 4060 := Nat.mul_le_mul_left m (by decide)
    dsimp only [qbEntFoldBodyTime]
    omega
  have hBodyAll : MiniStateOk lib (qbEntFoldBody qbAddConstOff qbSelectOff) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 12 s0
          (qbEntFoldEnv bPtr gatesPtr maxGates entOffPtr bw jobPtr k m 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 12)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBEntFoldPost cfg orig.mem argsL s'.mem res)
      (bodyTime argsL) := by
    have hBudT : 10 + (m * k * bw * 700 + m * k * 1730 + m * bw * 2450 + m * 4060 +
        k * bw * 700 + k * 1730 + bw * 2450 + 4090) ≤ bodyTime argsL := by
      dsimp only [bodyTime, qbEntFoldBodyTime, argsL, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; omega
    intro code_ hxt_
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h) hBudT
      (miniStateOk_seq hAl (fun {c2} he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨eP, M', hS, hS0, hRest⟩
          hcont2 =>
        hAfterAlloc eP M' hS hS0 he2 hc2 hr2 hl2 hp2 hRest hcont2)) hxt_
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ he0, hmsEq ▸ hj0⟩ hcont

theorem qb_callEntFold {lib : List MiniInstr}
    {_qbConstBEOff _qbGateOff _qbFoldOff _qbEqVecOff _qbEqConstBEOff _qbAddVecOff qbAddConstOff
      qbSelectOff qbEntOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hEnt : MiniMutSubSpec (qbEntFoldCode qbAddConstOff qbSelectOff) lib qbEntOff
      cfg dataBits witBits builderMutOf (QBEntFoldPre cfg) (QBEntFoldPost cfg)
      (fun a => qbEntFoldMem (a.getD 4 0) (a.getD 6 0) (a.getD 7 0))
      (fun a => qbEntFoldTime (a.getD 4 0) (a.getD 6 0) (a.getD 7 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {entOffE bwE jobE kE mE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxBw maxK maxM : ℕ}
    (hArgsMem : argsMemCost
      [.var bReg, .var gReg, .var mReg, entOffE, bwE, jobE, kE, mE] ≤ 64)
    (hArgsTime : argsTimeCost
      [.var bReg, .var gReg, .var mReg, entOffE, bwE, jobE, kE, mE] ≤ 32)
    (hP : ∀ s, P s → ∃ qb entOff jobSlice,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let entOffPtr := entOffE.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let jobPtr := jobE.eval cfg witBits s.mem env
      let k := kE.eval cfg witBits s.mem env
      let m := mE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      entOffE.safe cfg witBits s.mem env ∧ bwE.safe cfg witBits s.mem env ∧
      jobE.safe cfg witBits s.mem env ∧ kE.safe cfg witBits s.mem env ∧
      mE.safe cfg witBits s.mem env ∧
      bw ≤ maxBw ∧ k ≤ maxK ∧ m ≤ maxM ∧ m < 2 ^ cfg.W ∧
      entOff.length = bw ∧ jobSlice.length = k ∧
      ArrOk cfg s.mem entOffPtr entOff ∧ ArrOk cfg s.mem jobPtr jobSlice ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (entOffPtr + j)) ∧
      (∀ j, j < k → ¬ BuilderMut bPtr gatesPtr maxGates (jobPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + m * (7 * bw + k * (2 * bw + 2)) ≤ maxGates ∧
      qb.nextWire + m * (7 * bw + k * (2 * bw + 2)) < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxM * maxK * maxBw * 1200 + maxM * maxK * 2200 +
        maxM * maxBw * 3200 + maxM * 1700 + 420 ≤ cfg.maxMem)
    (hQ : ∀ s s' outPtr qb entOff jobSlice, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let entOffPtr := entOffE.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let jobPtr := jobE.eval cfg witBits s.mem env
      let k := kE.eval cfg witBits s.mem env
      let m := mE.eval cfg witBits s.mem env
      entOff.length = bw → jobSlice.length = k →
      ArrOk cfg s.mem entOffPtr entOff → ArrOk cfg s.mem jobPtr jobSlice →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', entBits) := (List.range m).foldl (qEntStep entOff jobSlice) (qb, [])
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut outPtr)
        vs cs (Δ + maxM * maxK * maxBw * 1200 + maxM * maxK * 2200 +
          maxM * maxBw * 3200 + maxM * 1700 + 410) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      s.mem.length ≤ outPtr →
      ArrOk cfg s'.mem outPtr entBits →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib (seqMini (compileArgs 0
        [.var bReg, .var gReg, .var mReg, entOffE, bwE, jobE, kE, mE])
        (seqMini [⟨.call, qbEntOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q
      (maxM * maxK * maxBw * 700 + maxM * maxK * 1730 + maxM * maxBw * 2450 +
        maxM * 4060 + maxK * maxBw * 700 + maxK * 1730 + maxBw * 2450 + 4200) := by
  let argEs : List (MiniExpr K) :=
    [.var bReg, .var gReg, .var mReg, entOffE, bwE, jobE, kE, mE]
  have hAM : argsMemCost argEs ≤ 64 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 32 := hArgsTime
  have hTm :
      argsTimeCost argEs + (maxM * maxK * maxBw * 700 + maxM * maxK * 1730 +
        maxM * maxBw * 2450 + maxM * 4060 + maxK * maxBw * 700 + maxK * 1730 +
        maxBw * 2450 + 4155) + 7 ≤
        maxM * maxK * maxBw * 700 + maxM * maxK * 1730 + maxM * maxBw * 2450 +
        maxM * 4060 + maxK * maxBw * 700 + maxK * 1730 + maxBw * 2450 + 4200 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hEnt (fun _ _ _ hfr => qbEntFoldPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbEntFoldPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbEntFoldPost_frame h01)
    (fun _ _ _ _ _ _ hfp0 hdisj hfr => qbEntFoldPost_set hfp0 hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxM * maxK * maxBw * 1200 + maxM * maxK * 2200 +
      maxM * maxBw * 3200 + maxM * 1700 + 334)
    (maxTime := maxM * maxK * maxBw * 700 + maxM * maxK * 1730 + maxM * maxBw * 2450 +
      maxM * 4060 + maxK * maxBw * 700 + maxK * 1730 + maxBw * 2450 + 4155)
    (fun s hs => by
      obtain ⟨qb, entOff, jobSlice, hf, he, hbw, hj, hk, hm, hmb, hmk, hmm, hmW, hel, hjl,
        hea, hja, hed, hjd, hqb, hng, hnw, hmut, hmem⟩ := hP s hs
      let bw := bwE.eval cfg witBits s.mem (envOf s)
      let k := kE.eval cfg witBits s.mem (envOf s)
      let m := mE.eval cfg witBits s.mem (envOf s)
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, entOffE.eval cfg witBits s.mem (envOf s),
            bw, jobE.eval cfg witBits s.mem (envOf s), k, m] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, he, hbw, hj, hk, hm]
      have hkb : k * bw ≤ maxK * maxBw := Nat.mul_le_mul hmk hmb
      have hm1 : m * k ≤ maxM * maxK := Nat.mul_le_mul hmm hmk
      have hm2 : m * bw ≤ maxM * maxBw := Nat.mul_le_mul hmm hmb
      have hm3 : m * k * bw ≤ maxM * maxK * maxBw := Nat.mul_le_mul hm1 hmb
      refine ⟨hf, hSafe, fun a ha' => ?_,
        ⟨_, _, _, _, _, _, _, _, qb, entOff, jobSlice, hEv, hmW, hel, hjl, hea, hja, hed, hjd,
          hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbEntFoldMem, qbEntFoldBodyMem]
           linarith only [hm3, hm1, hm2, hmm],
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbEntFoldTime, qbEntFoldBodyTime]
           linarith only [hkb, hm3, hm1, hm2, hmm, hmk, hmb],
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbEntFoldMem, qbEntFoldBodyMem] at hmem ⊢
           linarith only [hm3, hm1, hm2, hmm, hmem, hAM]⟩
      dsimp only [builderMutOf] at ha'; rw [hEv] at ha'; exact hmut a (by simpa using ha'))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, entOff, jobSlice, _, _, _, _, _, _, _, _, _, _, hel, hjl, hea, hja,
        _, _, hqb, _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, eP, bw', jP, k', m', oP, ha, hr, ho, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, entOffE.eval cfg witBits s.mem (envOf s),
            bwE.eval cfg witBits s.mem (envOf s), jobE.eval cfg witBits s.mem (envOf s),
            kE.eval cfg witBits s.mem (envOf s), mE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
      subst e0 e1 e2 e3 e4 e5 e6 e7; rw [hr] at hf'
      have hres := hfn qb entOff jobSlice hel hjl hea hja hqb
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut oP) vs cs
          (Δ + maxM * maxK * maxBw * 1200 + maxM * maxK * 2200 +
            maxM * maxBw * 3200 + maxM * 1700 + 410) s' :=
        ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' oP qb entOff jobSlice hs hel hjl hea hja hqb hf'' hfr' ho hres.1 hres.2))) hxt_

def qWtStep (uKH uWt vWt : List ℕ) (ww0 ww1 : ℕ) (acc : QCircuitBuilder × ℕ) (c : ℕ) :
    QCircuitBuilder × ℕ :=
  let (bi1, atKh) := qBuildEqConstBE acc.1 uKH c
  let (bi2, expHi) := qBuildMux bi1 atKh ww0 (uWt.getD (2 * c) 0)
  let (bi3, expLo) := qBuildMux bi2 atKh ww1 (uWt.getD (2 * c + 1) 0)
  let (bi4, okHi) := qBuildGateMask bi3 (vWt.getD (2 * c) 0) expHi 9
  let (bi5, okLo) := qBuildGateMask bi4 (vWt.getD (2 * c + 1) 0) expLo 9
  let (bi6, okC) := qBuildGateMask bi5 okHi okLo 8
  qBuildGateMask bi6 acc.2 okC 8

theorem qWtFold_stats (uKH uWt vWt : List ℕ) (ww0 ww1 : ℕ) (b : QCircuitBuilder)
    (initW : ℕ) (cs : List ℕ) :
    (cs.foldl (qWtStep uKH uWt vWt ww0 ww1) (b, initW)).1.gates.length ≤
      b.gates.length + cs.length * (2 * uKH.length + 12) ∧
    (cs.foldl (qWtStep uKH uWt vWt ww0 ww1) (b, initW)).1.nextWire ≤
      b.nextWire + cs.length * (2 * uKH.length + 12) ∧
    (cs.foldl (qWtStep uKH uWt vWt ww0 ww1) (b, initW)).2 <
      max (initW + 1) (b.nextWire + cs.length * (2 * uKH.length + 12)) := by
  induction cs generalizing b initW with
  | nil => exact ⟨by simp, by simp, by simp⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have heqG := qBuildEqConstBE_gates_len b uKH c
    have heqN := qBuildEqConstBE_nextWire b uKH c
    have h1G : (qWtStep uKH uWt vWt ww0 ww1 (b, initW) c).1.gates.length ≤
        b.gates.length + (2 * uKH.length + 12) := by
      dsimp only [qWtStep, qBuildMux, qBuildNot, qBuildAnd, qBuildOr, qBuildGateMask, qBuildGate]
      simp only [List.length_append, List.length_singleton]; omega
    have h1N : (qWtStep uKH uWt vWt ww0 ww1 (b, initW) c).1.nextWire ≤
        b.nextWire + (2 * uKH.length + 12) := by
      dsimp only [qWtStep, qBuildMux, qBuildNot, qBuildAnd, qBuildOr, qBuildGateMask, qBuildGate]
      omega
    have h1W : (qWtStep uKH uWt vWt ww0 ww1 (b, initW) c).2 <
        b.nextWire + (2 * uKH.length + 12) := by
      dsimp only [qWtStep, qBuildMux, qBuildNot, qBuildAnd, qBuildOr, qBuildGateMask, qBuildGate]
      omega
    have hsub := ih (qWtStep uKH uWt vWt ww0 ww1 (b, initW) c).1
      (qWtStep uKH uWt vWt ww0 ww1 (b, initW) c).2
    have hProd : ((qWtStep uKH uWt vWt ww0 ww1 (b, initW) c).1,
        (qWtStep uKH uWt vWt ww0 ww1 (b, initW) c).2) =
        qWtStep uKH uWt vWt ww0 ww1 (b, initW) c := rfl
    rw [hProd] at hsub
    rw [Nat.add_mul, Nat.one_mul]
    exact ⟨by omega, by omega, by omega⟩

/-- Fold implementing `wtOk` over `k + 1` work symbols in `buildQStepCircuit`.
Args: `[bPtr, gatesPtr, maxGates, uKHPtr, bw, uWtPtr, vWtPtr, ww0, ww1, kP1]`.
Locals (`K = 19`): `0..9: args, 10: accW, 11: c, 12: c2, 13: atKh, 14: tmp,
15: expHi, 16: expLo, 17: okHi, 18: okLo`. -/
def qbWtFoldCond : MiniExpr 19 := .bin .lt (.var 11) (.var 9)

def qbWtCall5 (off iOut : ℕ) (a3 a4 a5 : MiniExpr 19) : List MiniInstr :=
  seqMini (compileArgs 0 [.var 0, .var 1, .var 2, a3, a4, a5])
    (seqMini [⟨.call, off⟩] (setLocalProg 0 iOut))

def qbWtLoad2 (ptrR : Fin 19) (add1 : Bool) : MiniExpr 19 :=
  let idxE := if add1 then MiniExpr.bin .add (.var 12) (.const 1) else .var 12
  .load (.bin .add (.var ptrR) idxE)

def qbWtFoldBody (qbEqConstBEOff qbMuxOff qbGateOff : ℕ) : List MiniInstr :=
  let sAcc := seqMini ((MiniExpr.const 1 : MiniExpr 19).compile 0) (setLocalProg 0 10)
  let sC := seqMini ((MiniExpr.const 0 : MiniExpr 19).compile 0) (setLocalProg 0 11)
  let cEq := qbWtCall5 qbEqConstBEOff 13 (.var 3) (.var 4) (.var 11)
  let sC2 := seqMini ((MiniExpr.bin .mul (.var 11) (.const 2) : MiniExpr 19).compile 0)
    (setLocalProg 0 12)
  let ldU0 := seqMini ((qbWtLoad2 5 false).compile 0) (setLocalProg 0 14)
  let cMux0 := qbWtCall5 qbMuxOff 15 (.var 13) (.var 7) (.var 14)
  let ldU1 := seqMini ((qbWtLoad2 5 true).compile 0) (setLocalProg 0 14)
  let cMux1 := qbWtCall5 qbMuxOff 16 (.var 13) (.var 8) (.var 14)
  let ldV0 := seqMini ((qbWtLoad2 6 false).compile 0) (setLocalProg 0 14)
  let cEq0 := qbWtCall5 qbGateOff 17 (.var 14) (.var 15) (.const 9)
  let ldV1 := seqMini ((qbWtLoad2 6 true).compile 0) (setLocalProg 0 14)
  let cEq1 := qbWtCall5 qbGateOff 18 (.var 14) (.var 16) (.const 9)
  let cAnd1 := qbWtCall5 qbGateOff 17 (.var 17) (.var 18) (.const 8)
  let cAnd2 := qbWtCall5 qbGateOff 10 (.var 10) (.var 17) (.const 8)
  let inc := seqMini ((MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 19).compile 0)
    (setLocalProg 0 11)
  let lp := whileMini (qbWtFoldCond.compile 0)
    (seqMini cEq (seqMini sC2 (seqMini ldU0 (seqMini cMux0 (seqMini ldU1
      (seqMini cMux1 (seqMini ldV0 (seqMini cEq0 (seqMini ldV1
        (seqMini cEq1 (seqMini cAnd1 (seqMini cAnd2 inc))))))))))))
  let ret := seqMini ((MiniExpr.var 10 : MiniExpr 19).compile 0) freeFrameProg
  seqMini sAcc (seqMini sC (seqMini lp ret))

def qbWtFoldCode (qbEqConstBEOff qbMuxOff qbGateOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 10 19) (qbWtFoldBody qbEqConstBEOff qbMuxOff qbGateOff)

def qbWtFoldBodyMem (bw kP1 : ℕ) : ℕ := kP1 * bw * 1200 + kP1 * 7300 + 300
def qbWtFoldBodyTime (bw kP1 : ℕ) : ℕ := kP1 * bw * 700 + kP1 * 4520 + bw * 700 + 4550
def qbWtFoldMem (bw kP1 : ℕ) : ℕ := 19 + 4 + 14 * 10 + qbWtFoldBodyMem bw kP1
def qbWtFoldTime (bw kP1 : ℕ) : ℕ := 2 + 6 * 10 + qbWtFoldBodyTime bw kP1

def qbWtFoldEnv (bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
    accW c c2 atKh tmp expHi expLo okHi okLo : ℕ) : Fin 19 → ℕ :=
  fun j => match j.1 with
  | 0 => bPtr | 1 => gatesPtr | 2 => maxGates | 3 => uKHPtr | 4 => bw
  | 5 => uWtPtr | 6 => vWtPtr | 7 => ww0 | 8 => ww1 | 9 => kP1
  | 10 => accW | 11 => c | 12 => c2 | 13 => atKh | 14 => tmp
  | 15 => expHi | 16 => expLo | 17 => okHi | _ => okLo

def QBWtFoldPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1 qb uKH uWt vWt,
    args = [bPtr, gatesPtr, maxGates, uKHPtr, bw, uWtPtr, vWtPtr, ww0, ww1, kP1] ∧
    ww0 < 2 ^ cfg.W ∧ ww1 < 2 ^ cfg.W ∧
    uKH.length = bw ∧ uWt.length = 2 * kP1 ∧ vWt.length = 2 * kP1 ∧
    ArrOk cfg mem uKHPtr uKH ∧ ArrOk cfg mem uWtPtr uWt ∧ ArrOk cfg mem vWtPtr vWt ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (uKHPtr + j)) ∧
    (∀ j, j < 2 * kP1 → ¬ BuilderMut bPtr gatesPtr maxGates (uWtPtr + j)) ∧
    (∀ j, j < 2 * kP1 → ¬ BuilderMut bPtr gatesPtr maxGates (vWtPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + kP1 * (2 * bw + 12) ≤ maxGates ∧
    qb.nextWire + kP1 * (2 * bw + 12) < 2 ^ cfg.W

def QBWtFoldPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1 resW,
    args = [bPtr, gatesPtr, maxGates, uKHPtr, bw, uWtPtr, vWtPtr, ww0, ww1, kP1] ∧
    res = [resW] ∧
    ∀ qb uKH uWt vWt, uKH.length = bw → uWt.length = 2 * kP1 → vWt.length = 2 * kP1 →
      ArrOk cfg m0 uKHPtr uKH → ArrOk cfg m0 uWtPtr uWt → ArrOk cfg m0 vWtPtr vWt →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := (List.range kP1).foldl (qWtStep uKH uWt vWt ww0 ww1) (qb, 1)
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbWtFoldPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBWtFoldPre cfg m0.mem args) :
    QBWtFoldPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, kP, bw, uP, vP, w0, w1, k1, qb, uKH, uW, vW,
    ha, hw0, hw1, hkl, hul, hvl, hka, hua, hva, hkd, hud, hvd, hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, kP, bw, uP, vP, w0, w1, k1, qb, uKH, uW, vW, ha, hw0, hw1, hkl, hul, hvl,
    arrOk_frameFalse hfr hka, arrOk_frameFalse hfr hua, arrOk_frameFalse hfr hva,
    hkd, hud, hvd, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbWtFoldPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBWtFoldPre cfg m.mem args) :
    QBWtFoldPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbWtFoldPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbWtFoldPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBWtFoldPost cfg m1.mem args m2.mem res) :
    QBWtFoldPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, kP, bw, uP, vP, w0, w1, k1, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, kP, bw, uP, vP, w0, w1, k1, rW, ha, hr,
    fun qb uKH uW vW hkl hul hvl hka hua hva hqb =>
      hfn qb uKH uW vW hkl hul hvl (arrOk_frameFalse h01 hka) (arrOk_frameFalse h01 hua)
        (arrOk_frameFalse h01 hva) (builderMemOk_frameFalse h01 hqb)⟩

theorem qbWtFoldPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBWtFoldPost cfg m0.mem args m1.mem res) :
    QBWtFoldPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, kP, bw, uP, vP, w0, w1, k1, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, kP, bw, uP, vP, w0, w1, k1, rW, ha, hr,
    fun qb uKH uW vW hkl hul hvl hka hua hva hqb => ?_⟩
  have h1 := hfn qb uKH uW vW hkl hul hvl hka hua hva hqb
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbWtFold_execOk {lib : List MiniInstr}
    {qbConstBEOff qbGateOff qbEqVecOff qbEqConstBEOff qbMuxOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hEqC : MiniMutSubSpec (qbEqConstBECode qbConstBEOff qbEqVecOff) lib qbEqConstBEOff
      cfg dataBits witBits builderMutOf (QBEqConstBEPre cfg) (QBEqConstBEPost cfg)
      (fun a => qbEqConstBEMem (a.getD 4 0)) (fun a => qbEqConstBETime (a.getD 4 0)))
    (hMux : MiniMutSubSpec (qbMuxCode qbGateOff) lib qbMuxOff cfg dataBits witBits
      builderMutOf (QBMuxPre cfg) (QBMuxPost cfg) (fun _ => qbMuxMem) (fun _ => qbMuxTime)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbWtFoldCode qbEqConstBEOff qbMuxOff qbGateOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBWtFoldPre cfg s.mem args ∧
          s.mem.length + qbWtFoldMem (args.getD 4 0) (args.getD 9 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbWtFoldMem (args.getD 4 0) (args.getD 9 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBWtFoldPost cfg s.mem args s'.mem res)
        (fun _ => qbWtFoldTime (args.getD 4 0) (args.getD 9 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbWtFoldBodyMem (a.getD 4 0) (a.getD 9 0)
  let bodyTime : List ℕ → ℕ := fun a => qbWtFoldBodyTime (a.getD 4 0) (a.getD 9 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 10) (K := 19) bodyMem
    bodyTime (MutOf := builderMutOf) (PreMem := QBWtFoldPre cfg) (PostMem := QBWtFoldPost cfg)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, uKHPtr, bw, uWtPtr, vWtPtr, ww0, ww1, kP1,
    qb, uKH, uWt, vWt, rfl, hw0W, hw1W, hkl, hul, hvl, hkOrig, huOrig, hvOrig,
    hkd, hud, hvd, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hk0 := arrOk_frameFalse hfrOrig hkOrig
  have hu0 := arrOk_frameFalse hfrOrig huOrig
  have hv0 := arrOk_frameFalse hfrOrig hvOrig
  have henv0 : (fun j : Fin 19 =>
      ([bPtr, gatesPtr, maxGates, uKHPtr, bw, uWtPtr, vWtPtr, ww0, ww1, kP1] : List ℕ).getD
        j.1 0) =
      qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
        0 0 0 0 0 0 0 0 0 := by
          funext ⟨j, hj⟩
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
          | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
          | _ + 19 => omega
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbWtFoldBodyMem bw kP1 ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h16W : 16 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, uKHPtr, bw, uWtPtr, vWtPtr, ww0, ww1, kP1]
  have hBM_mut : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 19) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun a ha => ⟨hmut0 a ha, by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  let St := fun accW c c2 atKh tmp expHi expLo okHi okLo Δ s =>
    MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 19 s0
      (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
        accW c c2 atKh tmp expHi expLo okHi okLo) vs cs Δ s
  have hPres : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a =>
      BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 19)) s s' →
      ArrOk cfg s.mem uKHPtr uKH → ArrOk cfg s.mem uWtPtr uWt → ArrOk cfg s.mem vWtPtr vWt →
      ArrOk cfg s'.mem uKHPtr uKH ∧ ArrOk cfg s'.mem uWtPtr uWt ∧ ArrOk cfg s'.mem vWtPtr vWt :=
    fun hfr hkA huA hvA =>
      ⟨arrOk_frameDisj hfr (fun j hj => by
          rintro (hb | hf_)
          · exact hkd j (by rw [← hkl]; exact hj) hb
          · have := hkOrig.1; omega) hkA,
        arrOk_frameDisj hfr (fun j hj => by
          rintro (hb | hf_)
          · exact hud j (by rw [← hul]; exact hj) hb
          · have := huOrig.1; omega) huA,
        arrOk_frameDisj hfr (fun j hj => by
          rintro (hb | hf_)
          · exact hvd j (by rw [← hvl]; exact hj) hb
          · have := hvOrig.1; omega) hvA⟩
  have hPresS : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 19) s s' →
      ArrOk cfg s.mem uKHPtr uKH → ArrOk cfg s.mem uWtPtr uWt → ArrOk cfg s.mem vWtPtr vWt →
      ArrOk cfg s'.mem uKHPtr uKH ∧ ArrOk cfg s'.mem uWtPtr uWt ∧ ArrOk cfg s'.mem vWtPtr vWt :=
    fun hfr hkA huA hvA =>
      ⟨arrOk_frameDisj hfr (fun j hj => by have := hkOrig.1; omega) hkA,
        arrOk_frameDisj hfr (fun j hj => by have := huOrig.1; omega) huA,
        arrOk_frameDisj hfr (fun j hj => by have := hvOrig.1; omega) hvA⟩
  have hSAcc : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 19).compile 0) (setLocalProg 0 10))
      cfg dataBits witBits
      (fun s => St 0 0 0 0 0 0 0 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem uKHPtr uKH ∧ ArrOk cfg s.mem uWtPtr uWt ∧ ArrOk cfg s.mem vWtPtr vWt)
      (fun s => St 1 0 0 0 0 0 0 0 0 12 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem uKHPtr uKH ∧ ArrOk cfg s.mem uWtPtr uWt ∧ ArrOk cfg s.mem vWtPtr vWt) 6 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 10) (e := .const 1) (envOf := readEnv fp 19) (Δ := 0)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbWtFoldBodyMem] at hs0Max
          have hmc : (MiniExpr.const 1 : MiniExpr 19).memCost = 2 := rfl
          exact ⟨hf, h1W, by omega⟩)
        (fun s s' ⟨hf, hbm, hkA, huA, hvA⟩ hf' hfr => by
          have hev : (MiniExpr.const 1 : MiniExpr 19).eval cfg witBits s.mem (readEnv fp 19 s) =
              1 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update (readEnv fp 19 s) 10 1 =
              qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                1 0 0 0 0 0 0 0 0 := by
                  rw [miniFrameOk_readEnv_eq hf.1];
                  funext j;
                  rcases j with ⟨j, hj⟩
                  match j with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
                  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
                  | _ + 19 => omega
          rw [hev, hupd] at hf'
          have hmc : (MiniExpr.const 1 : MiniExpr 19).memCost = 2 := rfl
          have hp := hPresS hfr hkA huA hvA
          exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
            builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbm, hp.1, hp.2.1, hp.2.2⟩))
  have hSC : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 19).compile 0) (setLocalProg 0 11))
      cfg dataBits witBits
      (fun s => St 1 0 0 0 0 0 0 0 0 12 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem uKHPtr uKH ∧ ArrOk cfg s.mem uWtPtr uWt ∧ ArrOk cfg s.mem vWtPtr vWt)
      (fun s => St 1 0 0 0 0 0 0 0 0 24 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem uKHPtr uKH ∧ ArrOk cfg s.mem uWtPtr uWt ∧ ArrOk cfg s.mem vWtPtr vWt) 6 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 11) (e := .const 0) (envOf := readEnv fp 19) (Δ := 12)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbWtFoldBodyMem] at hs0Max
          have hmc : (MiniExpr.const 0 : MiniExpr 19).memCost = 2 := rfl
          exact ⟨hf, Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)), by omega⟩)
        (fun s s' ⟨hf, hbm, hkA, huA, hvA⟩ hf' hfr => by
          have hev : (MiniExpr.const 0 : MiniExpr 19).eval cfg witBits s.mem (readEnv fp 19 s) =
              0 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update (readEnv fp 19 s) 11 0 =
              qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                1 0 0 0 0 0 0 0 0 := by
                  rw [miniFrameOk_readEnv_eq hf.1];
                  funext j;
                  rcases j with ⟨j, hj⟩
                  match j with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
                  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
                  | _ + 19 => omega
          rw [hev, hupd] at hf'
          have hmc : (MiniExpr.const 0 : MiniExpr 19).memCost = 2 := rfl
          have hp := hPresS hfr hkA huA hvA
          exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
            builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbm, hp.1, hp.2.1, hp.2.2⟩))
  let stepΔ := bw * 1200 + 7270
  have hmStepΔ : kP1 * stepΔ = kP1 * bw * 1200 + kP1 * 7270 := by
    dsimp only [stepΔ]; ring
  let curF := fun (c : ℕ) => (List.range c).foldl (qWtStep uKH uWt vWt ww0 ww1) (qb, 1)
  let LoopInv : MiniState → Prop := fun s =>
    ∃ c c20 ak0 t0 eH0 eL0 oH0 oL0, c ≤ kP1 ∧
      St (curF c).2 c c20 ak0 t0 eH0 eL0 oH0 oL0 (24 + c * stepΔ) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF c).1 ∧
      ArrOk cfg s.mem uKHPtr uKH ∧ ArrOk cfg s.mem uWtPtr uWt ∧ ArrOk cfg s.mem vWtPtr vWt
  let BodyPre : MiniState → Prop := fun s =>
    ∃ c c20 ak0 t0 eH0 eL0 oH0 oL0, c < kP1 ∧
      St (curF c).2 c c20 ak0 t0 eH0 eL0 oH0 oL0 (42 + c * stepΔ) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF c).1 ∧
      ArrOk cfg s.mem uKHPtr uKH ∧ ArrOk cfg s.mem uWtPtr uWt ∧ ArrOk cfg s.mem vWtPtr vWt
  let LoopPost : MiniState → Prop := fun s =>
    ∃ c20 ak0 t0 eH0 eL0 oH0 oL0,
      St (curF kP1).2 kP1 c20 ak0 t0 eH0 eL0 oH0 oL0 (42 + kP1 * stepΔ) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF kP1).1
  let Var : MiniState → ℕ := fun s => kP1 - s.mem.getD (fp + 11) 0
  let stepProg := seqMini (qbWtCall5 qbEqConstBEOff 13 (.var 3) (.var 4) (.var 11))
    (seqMini (seqMini ((MiniExpr.bin .mul (.var 11) (.const 2) : MiniExpr 19).compile 0)
        (setLocalProg 0 12))
      (seqMini (seqMini ((qbWtLoad2 5 false).compile 0) (setLocalProg 0 14))
        (seqMini (qbWtCall5 qbMuxOff 15 (.var 13) (.var 7) (.var 14))
          (seqMini (seqMini ((qbWtLoad2 5 true).compile 0) (setLocalProg 0 14))
            (seqMini (qbWtCall5 qbMuxOff 16 (.var 13) (.var 8) (.var 14))
              (seqMini (seqMini ((qbWtLoad2 6 false).compile 0) (setLocalProg 0 14))
                (seqMini (qbWtCall5 qbGateOff 17 (.var 14) (.var 15) (.const 9))
                  (seqMini (seqMini ((qbWtLoad2 6 true).compile 0) (setLocalProg 0 14))
                    (seqMini (qbWtCall5 qbGateOff 18 (.var 14) (.var 16) (.const 9))
                      (seqMini (qbWtCall5 qbGateOff 17 (.var 17) (.var 18) (.const 8))
                        (seqMini (qbWtCall5 qbGateOff 10 (.var 10) (.var 17) (.const 8))
                          (seqMini ((MiniExpr.bin .add (.var 11) (.const 1) :
                                MiniExpr 19).compile 0) (setLocalProg 0 11)))))))))))))
  have hBodyOk : MiniExecBlockOk lib stepProg cfg dataBits witBits
      BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => bw * 700 + 4506) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
      ⟨c, c20, ak0, t0, eH0, eL0, oH0, oL0, hcLt, hf, hbm, hkA, huA, hvA⟩ hcont'
    have hVarSc : Var ms' = kP1 - c := by
      have hg := hf.1.2.2.2 ⟨11, by decide⟩
      simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
    let cur := curF c
    let nxt := curF (c + 1)
    have hNxtEq : nxt = qWtStep uKH uWt vWt ww0 ww1 cur c := by
      dsimp only [nxt, cur, curF]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hCurStats := qWtFold_stats uKH uWt vWt ww0 ww1 qb 1 (List.range c)
    rw [List.length_range, hkl] at hCurStats
    have hleK : c + 1 ≤ kP1 := hcLt
    have hstK : c * stepΔ ≤ (kP1 - 1) * stepΔ := Nat.mul_le_mul_right _ (by omega)
    have hcStep : c * stepΔ + stepΔ ≤ kP1 * stepΔ := by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ hcLt
    have hmulG : (c + 1) * (2 * bw + 12) ≤ kP1 * (2 * bw + 12) := Nat.mul_le_mul_right _ hleK
    have hmulC : c * (2 * bw + 12) ≤ kP1 * (2 * bw + 12) :=
      Nat.mul_le_mul_right _ hcLt.le
    have hCurW : cur.2 < 2 ^ cfg.W := by
      have h1 := hCurStats.2.2
      exact lt_of_lt_of_le h1 (max_le (by omega) (by linarith only [hmulC, hnwW]))
    have hcW : c < 2 ^ cfg.W := by have := huOrig.2.1; omega
    have h2cW : c * 2 < 2 ^ cfg.W := by have := huOrig.2.1; omega
    let u0v := uWt[2 * c]'(by rw [hul]; omega)
    let u1v := uWt[2 * c + 1]'(by rw [hul]; omega)
    let v0v := vWt[2 * c]'(by rw [hvl]; omega)
    let v1v := vWt[2 * c + 1]'(by rw [hvl]; omega)
    have hu0P := huA.2.2 (2 * c) (by rw [hul]; omega)
    have hu1P := huA.2.2 (2 * c + 1) (by rw [hul]; omega)
    have hv0P := hvA.2.2 (2 * c) (by rw [hvl]; omega)
    have hv1P := hvA.2.2 (2 * c + 1) (by rw [hvl]; omega)
    have hu0D : uWt.getD (2 * c) 0 = u0v := by
      simp [List.getD_eq_getElem?_getD, u0v, (by rw [hul]; omega : 2 * c < uWt.length)]
    have hu1D : uWt.getD (2 * c + 1) 0 = u1v := by
      simp [List.getD_eq_getElem?_getD, u1v, (by rw [hul]; omega : 2 * c + 1 < uWt.length)]
    have hv0D : vWt.getD (2 * c) 0 = v0v := by
      simp [List.getD_eq_getElem?_getD, v0v, (by rw [hvl]; omega : 2 * c < vWt.length)]
    have hv1D : vWt.getD (2 * c + 1) 0 = v1v := by
      simp [List.getD_eq_getElem?_getD, v1v, (by rw [hvl]; omega : 2 * c + 1 < vWt.length)]
    let q1 := qBuildEqConstBE cur.1 uKH c
    let q2 := qBuildMux q1.1 q1.2 ww0 u0v
    let q3 := qBuildMux q2.1 q1.2 ww1 u1v
    let q4 := qBuildGateMask q3.1 v0v q2.2 9
    let q5 := qBuildGateMask q4.1 v1v q3.2 9
    let q6 := qBuildGateMask q5.1 q4.2 q5.2 8
    let q7 := qBuildGateMask q6.1 cur.2 q6.2 8
    have hQ7 : q7 = nxt := by
      rw [hNxtEq]; dsimp only [qWtStep]; rw [hu0D, hu1D, hv0D, hv1D]
    have hQ1S := qBuildEqConstBE_nextWire cur.1 uKH c
    have hQ1G := qBuildEqConstBE_gates_len cur.1 uKH c
    rw [hkl] at hQ1S hQ1G
    have hCNext : cur.1.nextWire ≤ qb.nextWire + c * (2 * bw + 12) := hCurStats.2.1
    have hCGate : cur.1.gates.length ≤ qb.gates.length + c * (2 * bw + 12) := hCurStats.1
    have hMulN1 : (c + 1) * (2 * bw + 12) = c * (2 * bw + 12) + (2 * bw + 12) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hQ1W : q1.2 < 2 ^ cfg.W := by
      have h1 := hQ1S.2
      exact lt_of_lt_of_le h1 (max_le (by omega)
        (by linarith only [hCNext, hMulN1, hmulG, hnwW]))
    have hQ1NW : q1.1.nextWire + 12 < 2 ^ cfg.W := by
      linarith only [hQ1S.1, hCNext, hMulN1, hmulG, hnwW]
    have hQ1Gl : q1.1.gates.length + 12 ≤ maxGates := by
      linarith only [hQ1G, hCGate, hMulN1, hmulG, hngLt]
    have hQ2S : q2.1.nextWire = q1.1.nextWire + 4 ∧ q2.2 = q1.1.nextWire + 3 ∧
        q2.1.gates.length = q1.1.gates.length + 4 :=
      ⟨(qBuildMux_nextWire q1.1 q1.2 ww0 u0v).1, (qBuildMux_nextWire q1.1 q1.2 ww0 u0v).2,
        qBuildMux_gates_len q1.1 q1.2 ww0 u0v⟩
    have hQ3S : q3.1.nextWire = q1.1.nextWire + 8 ∧ q3.2 = q1.1.nextWire + 7 ∧
        q3.1.gates.length = q1.1.gates.length + 8 := by
      have h := qBuildMux_nextWire q2.1 q1.2 ww1 u1v
      have hg := qBuildMux_gates_len q2.1 q1.2 ww1 u1v
      rw [h.1, h.2, hg, hQ2S.1, hQ2S.2.2]
      exact ⟨rfl, rfl, rfl⟩
    have hQ4S : q4.1.nextWire = q1.1.nextWire + 9 ∧ q4.2 = q1.1.nextWire + 8 ∧
        q4.1.gates.length = q1.1.gates.length + 9 := by
      simp [q4, qBuildGateMask, qBuildGate, hQ3S]
    have hQ5S : q5.1.nextWire = q1.1.nextWire + 10 ∧ q5.2 = q1.1.nextWire + 9 ∧
        q5.1.gates.length = q1.1.gates.length + 10 := by
      simp [q5, qBuildGateMask, qBuildGate, hQ4S]
    have hQ6S : q6.1.nextWire = q1.1.nextWire + 11 ∧ q6.2 = q1.1.nextWire + 10 ∧
        q6.1.gates.length = q1.1.gates.length + 11 := by
      simp [q6, qBuildGateMask, qBuildGate, hQ5S]
    let Inv0 := fun accA c2A akA tA eHA eLA oHA oLA ΔA qbA (s : MiniState) =>
      St accA c c2A akA tA eHA eLA oHA oLA ΔA s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qbA ∧
      ArrOk cfg s.mem uKHPtr uKH ∧ ArrOk cfg s.mem uWtPtr uWt ∧ ArrOk cfg s.mem vWtPtr vWt
    have hCEq : MiniStateOk lib (qbWtCall5 qbEqConstBEOff 13 (.var 3) (.var 4) (.var 11))
        cfg dataBits witBits
        (Inv0 cur.2 c20 ak0 t0 eH0 eL0 oH0 oL0 (42 + c * stepΔ) cur.1)
        (Inv0 cur.2 c20 q1.2 t0 eH0 eL0 oH0 oL0 (42 + c * stepΔ + bw * 1200 + 1120) q1.1)
        (bw * 700 + 1170) :=
      qb_callEqConstBE hEqC (_qbGateOff := qbGateOff) (_qbFoldOff := 0)
        (iOut := 13) (bReg := 0) (gReg := 1) (mReg := 2)
        (xsE := .var 3) (nE := .var 4) (valE := .var 11)
        (envOf := readEnv fp 19) (Δ := 42 + c * stepΔ) (maxLen := bw)
        (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
        (fun s ⟨hfL, hbmL, hkL, _⟩ => by
          refine ⟨cur.1, uKH, ?_⟩
          rw [miniFrameOk_readEnv_eq hfL.1]
          have hml := hfL.2.2; dsimp only [qbWtFoldBodyMem] at hs0Max
          have hStepDef : stepΔ = bw * 1200 + 7270 := rfl
          have hExp : 42 + c * stepΔ + bw * 1200 + 1130 ≤
              kP1 * bw * 1200 + kP1 * 7300 + 300 := by
            linarith only [hmStepΔ, hcStep, hStepDef]
          have hgl : cur.1.gates.length + 2 * bw ≤ maxGates := by
            linarith only [hCGate, hMulN1, hmulG, hngLt]
          have hnw : cur.1.nextWire + 2 * bw < 2 ^ cfg.W := by
            linarith only [hCNext, hMulN1, hmulG, hnwW]
          dsimp only [MiniExpr.eval, qbWtFoldEnv]
          exact ⟨hfL, trivial, trivial, trivial, le_rfl, hcW, hkl, hkL, hkd, hbmL, hgl, hnw,
            hBM_mut, by linarith only [hml, hs0Max, hExp]⟩)
        (fun s s' qbL kL ⟨hfL, hbmCur, hkL, huL, hvL⟩ hklL hkQ hbmQ hf' hfr hbm' => by
          rw [miniFrameOk_readEnv_eq hfL.1] at hklL hkQ hbmQ hf' hfr hbm'
          have hEv11 : (MiniExpr.var 11 : MiniExpr 19).eval cfg witBits s.mem
              (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                cur.2 c c20 ak0 t0 eH0 eL0 oH0 oL0) = c := rfl
          rw [hEv11] at hf' hbm'
          dsimp only [MiniExpr.eval, qbWtFoldEnv] at hklL hkQ hbmQ hf' hbm'
          have hqbEq : qbL = cur.1 := builderMemOk_unique hbmQ hbmCur
          have hkEq : kL = uKH := List.ext_getElem (hklL.trans hkl.symm) fun j hj1 hj2 =>
            (hkQ.2.2 j hj1).2.1.symm.trans (hkL.2.2 j hj2).2.1
          subst hqbEq hkEq
          change MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 19 s0
            (Function.update (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr
              ww0 ww1 kP1 cur.2 c c20 ak0 t0 eH0 eL0 oH0 oL0) 13 q1.2) vs cs _ s' at hf'
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates q1.1 at hbm'
          have hupd : Function.update (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr
                vWtPtr ww0 ww1 kP1 cur.2 c c20 ak0 t0 eH0 eL0 oH0 oL0) 13 q1.2 =
              qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                cur.2 c c20 q1.2 t0 eH0 eL0 oH0 oL0 := by
            funext ⟨j, hj⟩
            match j with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
            | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
            | _ + 19 => omega
          rw [hupd] at hf'
          have hp := hPres hfr hkL huL hvL
          exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hbm', hp.1, hp.2.1, hp.2.2⟩)
    have hSC2 : MiniStateOk lib
        (seqMini ((MiniExpr.bin .mul (.var 11) (.const 2) : MiniExpr 19).compile 0)
          (setLocalProg 0 12)) cfg dataBits witBits
        (Inv0 cur.2 c20 q1.2 t0 eH0 eL0 oH0 oL0 (42 + c * stepΔ + bw * 1200 + 1120) q1.1)
        (Inv0 cur.2 (2 * c) q1.2 t0 eH0 eL0 oH0 oL0 (64 + c * stepΔ + bw * 1200 + 1120) q1.1)
        11 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 12) (e := .bin .mul (.var 11) (.const 2))
          (envOf := readEnv fp 19) (Δ := 42 + c * stepΔ + bw * 1200 + 1120)
          (fun s ⟨hfL, _⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2
            have hmc : (MiniExpr.bin .mul (.var 11) (.const 2) : MiniExpr 19).memCost = 12 := rfl
            have hStepDef : stepΔ = bw * 1200 + 7270 := rfl
            have hExp : 42 + c * stepΔ + bw * 1200 + 1120 + 26 ≤ qbWtFoldBodyMem bw kP1 := by
              dsimp only [qbWtFoldBodyMem]
              linarith only [hmStepΔ, hcStep, hStepDef, Nat.zero_le kP1]
            exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, lt_of_lt_of_le (by decide) h32W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbWtFoldEnv]; exact h2cW⟩,
              by rw [hmc]; linarith only [hml, hs0Max, hExp]⟩)
          (fun s s' ⟨hfL, hbmL, hkL, huL, hvL⟩ hf' hfr => by
            have hev : (MiniExpr.bin .mul (.var 11) (.const 2) : MiniExpr 19).eval cfg witBits
                s.mem (readEnv fp 19 s) = 2 * c := by
              have hEv11 : (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                  cur.2 c c20 q1.2 t0 eH0 eL0 oH0 oL0) 11 = c := rfl
              rw [miniFrameOk_readEnv_eq hfL.1]; dsimp only [MiniExpr.eval, miniBinEval]
              rw [hEv11, Nat.mul_comm]
            have hupd : Function.update (readEnv fp 19 s) 12 (2 * c) =
                qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                  cur.2 c (2 * c) q1.2 t0 eH0 eL0 oH0 oL0 := by
              rw [miniFrameOk_readEnv_eq hfL.1]
              funext ⟨j, hj⟩
              match j with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
              | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
              | _ + 19 => omega
            rw [hev, hupd] at hf'
            have hmc : (MiniExpr.bin .mul (.var 11) (.const 2) : MiniExpr 19).memCost = 12 := rfl
            have hp := hPresS hfr hkL huL hvL
            exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbmL,
              hp.1, hp.2.1, hp.2.2⟩))
    have mkLd : ∀ (ptrR : Fin 19) (add1 : Bool) (outV accA tA eHA eLA oHA oLA Δ0 : ℕ)
        (qbA : QCircuitBuilder),
        (if ptrR = 5 then if add1 then u1v else u0v else if add1 then v1v else v0v) = outV →
        (ptrR = 5 ∨ ptrR = 6) →
        Δ0 + 38 ≤ qbWtFoldBodyMem bw kP1 →
        MiniStateOk lib (seqMini ((qbWtLoad2 ptrR add1).compile 0) (setLocalProg 0 14))
          cfg dataBits witBits
          (Inv0 accA (2 * c) q1.2 tA eHA eLA oHA oLA Δ0 qbA)
          (Inv0 accA (2 * c) q1.2 outV eHA eLA oHA oLA
            (Δ0 + (if add1 then 34 else 30)) qbA) (if add1 then 17 else 15) := by
      intro ptrR add1 outV accA tA eHA eLA oHA oLA Δ0 qbA hOut hPtr hBud
      refine miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by cases add1 <;> simp [qbWtLoad2, MiniExpr.timeCost])
        (mutStateOk_setVar (i := 14) (e := qbWtLoad2 ptrR add1) (envOf := readEnv fp 19)
          (Δ := Δ0)
          (fun s ⟨hfL, _, _, huL, hvL⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2
            have hmc : (qbWtLoad2 ptrR add1).memCost = if add1 then 24 else 20 := by
              cases add1 <;> rfl
            have hSafe : (qbWtLoad2 ptrR add1).safe cfg witBits s.mem
                (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                  accA c (2 * c) q1.2 tA eHA eLA oHA oLA) := by
              have hcl := hcLt
              have hE5 : (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                  accA c (2 * c) q1.2 tA eHA eLA oHA oLA) 5 = uWtPtr := rfl
              have hE6 : (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                  accA c (2 * c) q1.2 tA eHA eLA oHA oLA) 6 = vWtPtr := rfl
              have hE12 : (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                  accA c (2 * c) q1.2 tA eHA eLA oHA oLA) 12 = 2 * c := rfl
              rcases hPtr with rfl | rfl <;> cases add1
              · dsimp only [qbWtLoad2]
                simp only [Bool.false_eq_true, ↓reduceIte, MiniExpr.safe, MiniBinSafe,
                  MiniExpr.eval, miniBinEval]
                rw [hE5, hE12]
                have hu2 := huL.2.1; rw [hul] at hu2
                have hu1 := huL.1; rw [hul] at hu1
                refine ⟨⟨by simp [isMiniBinOp], trivial, trivial, by omega⟩, by omega, hu0P.1⟩
              · dsimp only [qbWtLoad2]
                simp only [↓reduceIte, MiniExpr.safe, MiniBinSafe,
                  MiniExpr.eval, miniBinEval]
                rw [hE5, hE12]
                have hu2 := huL.2.1; rw [hul] at hu2
                have hu1 := huL.1; rw [hul] at hu1
                refine ⟨⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], trivial, h1W,
                  by omega⟩, by omega⟩, by omega, hu1P.1⟩
              · dsimp only [qbWtLoad2]
                simp only [Bool.false_eq_true, ↓reduceIte, MiniExpr.safe, MiniBinSafe,
                  MiniExpr.eval, miniBinEval]
                rw [hE6, hE12]
                have hv2 := hvL.2.1; rw [hvl] at hv2
                have hv1 := hvL.1; rw [hvl] at hv1
                refine ⟨⟨by simp [isMiniBinOp], trivial, trivial, by omega⟩, by omega, hv0P.1⟩
              · dsimp only [qbWtLoad2]
                simp only [↓reduceIte, MiniExpr.safe, MiniBinSafe,
                  MiniExpr.eval, miniBinEval]
                rw [hE6, hE12]
                have hv2 := hvL.2.1; rw [hvl] at hv2
                have hv1 := hvL.1; rw [hvl] at hv1
                refine ⟨⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], trivial, h1W,
                  by omega⟩, by omega⟩, by omega, hv1P.1⟩
            exact ⟨hfL, hSafe, by
              rw [hmc]
              cases add1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
                linarith only [hml, hs0Max, hBud]⟩)
          (fun s s' ⟨hfL, hbmL, hkL, huL, hvL⟩ hf' hfr => by
            have hev : (qbWtLoad2 ptrR add1).eval cfg witBits s.mem (readEnv fp 19 s) = outV := by
              rw [miniFrameOk_readEnv_eq hfL.1, ← hOut]
              rcases hPtr with rfl | rfl <;> cases add1
              · exact (huL.2.2 (2 * c) (by rw [hul]; omega)).2.1
              · exact (huL.2.2 (2 * c + 1) (by rw [hul]; omega)).2.1
              · exact (hvL.2.2 (2 * c) (by rw [hvl]; omega)).2.1
              · exact (hvL.2.2 (2 * c + 1) (by rw [hvl]; omega)).2.1
            have hupd : Function.update (readEnv fp 19 s) 14 outV =
                qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                  accA c (2 * c) q1.2 outV eHA eLA oHA oLA := by
              rw [miniFrameOk_readEnv_eq hfL.1]
              funext ⟨j, hj⟩
              match j with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
              | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
              | _ + 19 => omega
            rw [hev, hupd] at hf'
            have hmc : (qbWtLoad2 ptrR add1).memCost = if add1 then 24 else 20 := by
              cases add1 <;> rfl
            have hp := hPresS hfr hkL huL hvL
            exact ⟨⟨hf'.1, hf'.2.1, by
              have hml := hf'.2.2; rw [hmc] at hml
              cases add1 <;>
                simp only [Bool.false_eq_true, ↓reduceIte] at hml ⊢ <;>
                omega⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbmL,
              hp.1, hp.2.1, hp.2.2⟩))
    have mkM : ∀ (iOut w1R : Fin 19) (qbA qbB : QCircuitBuilder) (wOut tA eHA eLA Δ0 : ℕ),
        (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
          cur.2 c (2 * c) q1.2 tA eHA eLA oH0 oL0) w1R < 2 ^ cfg.W →
        tA < 2 ^ cfg.W → qbA.gates.length + 4 ≤ maxGates → qbA.nextWire + 4 < 2 ^ cfg.W →
        Δ0 + 2170 ≤ qbWtFoldBodyMem bw kP1 →
        qBuildMux qbA q1.2
          ((qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
            cur.2 c (2 * c) q1.2 tA eHA eLA oH0 oL0) w1R) tA = (qbB, wOut) →
        Function.update
          (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
            cur.2 c (2 * c) q1.2 tA eHA eLA oH0 oL0) iOut wOut =
          qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
            cur.2 c (2 * c) q1.2 tA (if iOut = 15 then wOut else eHA)
            (if iOut = 16 then wOut else eLA) oH0 oL0 →
        MiniStateOk lib (qbWtCall5 qbMuxOff iOut.1 (.var 13) (.var w1R) (.var 14))
          cfg dataBits witBits
          (Inv0 cur.2 (2 * c) q1.2 tA eHA eLA oH0 oL0 Δ0 qbA)
          (Inv0 cur.2 (2 * c) q1.2 tA (if iOut = 15 then wOut else eHA)
            (if iOut = 16 then wOut else eLA) oH0 oL0 (Δ0 + 2160) qbB) 1175 := by
      intro iOut w1R qbA qbB wOut tA eHA eLA Δ0 hw1W htW hng hnw hBud hRes hUpd
      exact qb_callMux hMux (iOut := iOut) (bReg := 0) (gReg := 1) (mReg := 2)
        (selE := .var 13) (w1E := .var w1R) (w0E := .var 14)
        (envOf := readEnv fp 19) (Δ := Δ0)
        (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
        (fun s ⟨hfL, hbmL, _⟩ => by
          refine ⟨qbA, ?_⟩
          rw [miniFrameOk_readEnv_eq hfL.1]
          have hml := hfL.2.2
          exact ⟨hfL, trivial, trivial, trivial, hQ1W, hw1W, htW, hbmL, hng, hnw, hBM_mut,
            by linarith only [hml, hs0Max, hBud]⟩)
        (fun s s' qbL ⟨hfL, hbmL, hkL, huL, hvL⟩ hbmQ hf' hfr hbm' => by
          rw [miniFrameOk_readEnv_eq hfL.1] at hbmQ hf' hbm' hfr
          have hqbEq := builderMemOk_unique hbmQ hbmL; subst hqbEq
          have hW : (qBuildMux qbL q1.2
              ((qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                cur.2 c (2 * c) q1.2 tA eHA eLA oH0 oL0) w1R) tA).2 = wOut :=
            congrArg Prod.snd hRes
          have hB : (qBuildMux qbL q1.2
              ((qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                cur.2 c (2 * c) q1.2 tA eHA eLA oH0 oL0) w1R) tA).1 = qbB :=
            congrArg Prod.fst hRes
          change MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 19 s0
            (Function.update (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr
              ww0 ww1 kP1 cur.2 c (2 * c) q1.2 tA eHA eLA oH0 oL0) iOut
              (qBuildMux qbL q1.2 ((qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr
                vWtPtr ww0 ww1 kP1 cur.2 c (2 * c) q1.2 tA eHA eLA oH0 oL0) w1R) tA).2)
            vs cs (Δ0 + 2160) s' at hf'
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
            (qBuildMux qbL q1.2 ((qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr
              vWtPtr ww0 ww1 kP1 cur.2 c (2 * c) q1.2 tA eHA eLA oH0 oL0) w1R) tA).1 at hbm'
          rw [hW, hUpd] at hf'; rw [hB] at hbm'
          have hp := hPres hfr hkL huL hvL
          exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hbm', hp.1, hp.2.1, hp.2.2⟩)
    have mkG : ∀ (iOut w1R w2R : Fin 19) (maskV : ℕ) (qbA qbB : QCircuitBuilder)
        (wOut accA tA oHA oLA accB oHB oLB Δ0 : ℕ),
        (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
          accA c (2 * c) q1.2 tA q2.2 q3.2 oHA oLA) w1R < 2 ^ cfg.W →
        (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
          accA c (2 * c) q1.2 tA q2.2 q3.2 oHA oLA) w2R < 2 ^ cfg.W →
        maskV < 16 → qbA.gates.length + 1 ≤ maxGates → qbA.nextWire + 1 < 2 ^ cfg.W →
        Δ0 + 420 ≤ qbWtFoldBodyMem bw kP1 →
        qBuildGateMask qbA
          ((qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
            accA c (2 * c) q1.2 tA q2.2 q3.2 oHA oLA) w1R)
          ((qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
            accA c (2 * c) q1.2 tA q2.2 q3.2 oHA oLA) w2R) maskV = (qbB, wOut) →
        Function.update
          (qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
            accA c (2 * c) q1.2 tA q2.2 q3.2 oHA oLA) iOut wOut =
          qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
            accB c (2 * c) q1.2 tA q2.2 q3.2 oHB oLB →
        MiniStateOk lib (qbWtCall5 qbGateOff iOut.1 (.var w1R) (.var w2R) (.const maskV))
          cfg dataBits witBits
          (Inv0 accA (2 * c) q1.2 tA q2.2 q3.2 oHA oLA Δ0 qbA)
          (Inv0 accB (2 * c) q1.2 tA q2.2 q3.2 oHB oLB (Δ0 + 410) qbB) 220 := by
      intro iOut w1R w2R maskV qbA qbB wOut accA tA oHA oLA accB oHB oLB Δ0
        hw1W hw2W hmk hng hnw hBud hRes hUpd
      exact qb_callGate hGate (iOut := iOut) (bReg := 0) (gReg := 1) (mReg := 2)
        (w1E := .var w1R) (w2E := .var w2R) (maskE := .const maskV)
        (envOf := readEnv fp 19) (Δ := Δ0)
        (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
        (fun s ⟨hfL, hbmL, _⟩ => by
          refine ⟨qbA, ?_⟩
          rw [miniFrameOk_readEnv_eq hfL.1]
          have hml := hfL.2.2
          exact ⟨hfL, trivial, trivial, lt_trans hmk h16W, hw1W, hw2W, hmk, hbmL, hng, hnw,
            hBM_mut, by linarith only [hml, hs0Max, hBud]⟩)
        (fun s s' qbL ⟨hfL, hbmL, hkL, huL, hvL⟩ hbmQ hf' hfr hbm' => by
          rw [miniFrameOk_readEnv_eq hfL.1] at hbmQ hf' hbm' hfr
          have hqbEq := builderMemOk_unique hbmQ hbmL; subst hqbEq
          have hNw : qbL.nextWire = wOut := by
            have h2 := congrArg Prod.snd hRes
            simp only [qBuildGateMask, qBuildGate] at h2; exact h2
          rw [hNw, hUpd] at hf'
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
            (qBuildGateMask qbL ((qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr
              ww0 ww1 kP1 accA c (2 * c) q1.2 tA q2.2 q3.2 oHA oLA) w1R)
              ((qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                accA c (2 * c) q1.2 tA q2.2 q3.2 oHA oLA) w2R) maskV).1 at hbm'
          rw [hRes] at hbm'
          have hp := hPres hfr hkL huL hvL
          exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hbm', hp.1, hp.2.1, hp.2.2⟩)
    have hLU0 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkLd 5 false u0v cur.2 t0 eH0 eL0 oH0 oL0 (64 + c * stepΔ + bw * 1200 + 1120)
        q1.1 rfl (Or.inl rfl) (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1])
    have hM0 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkM 15 7 q1.1 q2.1 q2.2 u0v eH0 eL0 (94 + c * stepΔ + bw * 1200 + 1120)
        hw0W hu0P.2.2 (by linarith only [hQ1Gl]) (by linarith only [hQ1NW])
        (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1]) rfl
        (by funext ⟨j, hj⟩
            match j with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
            | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
            | _ + 19 => omega)
    have hLU1 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkLd 5 true u1v cur.2 u0v q2.2 eL0 oH0 oL0
        (2254 + c * stepΔ + bw * 1200 + 1120) q2.1 rfl (Or.inl rfl)
        (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1])
    have hM1 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkM 16 8 q2.1 q3.1 q3.2 u1v q2.2 eL0 (2288 + c * stepΔ + bw * 1200 + 1120)
        hw1W hu1P.2.2 (by linarith only [hQ1Gl, hQ2S.2.2])
        (by linarith only [hQ1NW, hQ2S.1])
        (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1]) rfl
        (by funext ⟨j, hj⟩
            match j with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
            | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
            | _ + 19 => omega)
    have hLV0 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkLd 6 false v0v cur.2 u1v q2.2 q3.2 oH0 oL0
        (4448 + c * stepΔ + bw * 1200 + 1120) q3.1 rfl (Or.inr rfl)
        (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1])
    have hG0 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkG 17 14 15 9 q3.1 q4.1 q4.2 cur.2 v0v oH0 oL0 cur.2 q4.2 oL0
        (4478 + c * stepΔ + bw * 1200 + 1120) hv0P.2.2
        (by change q2.2 < 2 ^ cfg.W; linarith only [hQ2S.2.1, hQ1NW])
        (by decide) (by linarith only [hQ1Gl, hQ3S.2.2]) (by linarith only [hQ1NW, hQ3S.1])
        (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1]) rfl
        (by funext ⟨j, hj⟩
            match j with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
            | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
            | _ + 19 => omega)
    have hLV1 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkLd 6 true v1v cur.2 v0v q2.2 q3.2 q4.2 oL0
        (4888 + c * stepΔ + bw * 1200 + 1120) q4.1 rfl (Or.inr rfl)
        (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1])
    have hG1 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkG 18 14 16 9 q4.1 q5.1 q5.2 cur.2 v1v q4.2 oL0 cur.2 q4.2 q5.2
        (4922 + c * stepΔ + bw * 1200 + 1120) hv1P.2.2
        (by change q3.2 < 2 ^ cfg.W; linarith only [hQ3S.2.1, hQ1NW])
        (by decide) (by linarith only [hQ1Gl, hQ4S.2.2]) (by linarith only [hQ1NW, hQ4S.1])
        (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1]) rfl
        (by funext ⟨j, hj⟩
            match j with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
            | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
            | _ + 19 => omega)
    have hG2 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkG 17 17 18 8 q5.1 q6.1 q6.2 cur.2 v1v q4.2 q5.2 cur.2 q6.2 q5.2
        (5332 + c * stepΔ + bw * 1200 + 1120)
        (by change q4.2 < 2 ^ cfg.W; linarith only [hQ4S.2.1, hQ1NW])
        (by change q5.2 < 2 ^ cfg.W; linarith only [hQ5S.2.1, hQ1NW])
        (by decide) (by linarith only [hQ1Gl, hQ5S.2.2]) (by linarith only [hQ1NW, hQ5S.1])
        (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1]) rfl
        (by funext ⟨j, hj⟩
            match j with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
            | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
            | _ + 19 => omega)
    have hG3 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkG 10 10 17 8 q6.1 q7.1 q7.2 cur.2 v1v q6.2 q5.2 q7.2 q6.2 q5.2
      (5742 + c * stepΔ + bw * 1200 + 1120) hCurW
      (by change q6.2 < 2 ^ cfg.W; linarith only [hQ6S.2.1, hQ1NW])
      (by decide) (by linarith only [hQ1Gl, hQ6S.2.2]) (by linarith only [hQ1NW, hQ6S.1])
      (by
          have hS : stepΔ = bw * 1200 + 7270 := rfl
          dsimp only [qbWtFoldBodyMem]
          linarith only [hmStepΔ, hcStep, hS, Nat.zero_le kP1]) rfl
      (by funext ⟨j, hj⟩
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
          | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
          | _ + 19 => omega)
    have hInc : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 19).compile 0)
          (setLocalProg 0 11)) cfg dataBits witBits
        (Inv0 q7.2 (2 * c) q1.2 v1v q2.2 q3.2 q6.2 q5.2 (6152 + c * stepΔ + bw * 1200 + 1120)
          q7.1)
        (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 11) (e := .bin .add (.var 11) (.const 1))
          (envOf := readEnv fp 19) (Δ := 6152 + c * stepΔ + bw * 1200 + 1120)
          (fun s ⟨hfL, _⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2
            have hmc : (MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 19).memCost = 12 := rfl
            have hStepDef : stepΔ = bw * 1200 + 7270 := rfl
            have hExp : 6152 + c * stepΔ + bw * 1200 + 1120 + 26 ≤ qbWtFoldBodyMem bw kP1 := by
              dsimp only [qbWtFoldBodyMem]
              linarith only [hmStepΔ, hcStep, hStepDef, Nat.zero_le kP1]
            exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, h1W,
              show c + 1 < 2 ^ cfg.W by
                have hpk := Nat.le_mul_of_pos_right kP1 (show 0 < 2 * bw + 12 by omega)
                linarith only [hcLt, hpk, hnwW]⟩,
              by rw [hmc]; linarith only [hml, hs0Max, hExp]⟩)
          (fun s s' ⟨hfL, hbmL, hkL, huL, hvL⟩ hf' hfr => by
            have hev : (MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 19).eval cfg witBits
                s.mem (readEnv fp 19 s) = c + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
            have hupd : Function.update (readEnv fp 19 s) 11 (c + 1) =
                qbWtFoldEnv bPtr gatesPtr maxGates uKHPtr bw uWtPtr vWtPtr ww0 ww1 kP1
                  nxt.2 (c + 1) (2 * c) q1.2 v1v q2.2 q3.2 q6.2 q5.2 := by
              rw [miniFrameOk_readEnv_eq hfL.1, hQ7]
              funext ⟨j, hj⟩
              match j with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
              | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
              | _ + 19 => omega
            rw [hev, hupd] at hf'
            have hmc : (MiniExpr.bin .add (.var 11) (.const 1) : MiniExpr 19).memCost = 12 := rfl
            have hExp : 6152 + c * stepΔ + bw * 1200 + 1120 + 12 + 10 =
                24 + (c + 1) * stepΔ := by dsimp only [stepΔ]; ring
            have hVarS' : Var s' = kP1 - (c + 1) := by
              have hg := hf'.1.2.2.2 ⟨11, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            have hp := hPresS hfr hkL huL hvL
            refine ⟨⟨c + 1, 2 * c, q1.2, v1v, q2.2, q3.2, q6.2, q5.2, hcLt,
              ⟨hf'.1, hf'.2.1, by have hml := hf'.2.2; rw [hmc, hExp] at hml; exact hml⟩,
              (by
                change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates nxt.1
                rw [← hQ7]
                exact (builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbmL)),
              hp.1, hp.2.1, hp.2.2⟩, by rw [hVarS', hVarSc]; omega⟩))
    have castΔ : ∀ {p P a c2 ak t eH eL oH oL d1 q B} (k : ℕ),
        d1 = k + c * stepΔ + bw * 1200 + 1120 →
        MiniStateOk lib p cfg dataBits witBits P (Inv0 a c2 ak t eH eL oH oL d1 q) B →
        MiniStateOk lib p cfg dataBits witBits P
          (Inv0 a c2 ak t eH eL oH oL (k + c * stepΔ + bw * 1200 + 1120) q) B :=
      fun _ hd h => hd ▸ h
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith only)
      (miniStateOk_seq hCEq (miniStateOk_seq hSC2
        (miniStateOk_seq (castΔ 94 (by simp only [Bool.false_eq_true, ↓reduceIte]; ring) hLU0)
        (miniStateOk_seq (castΔ 2254 (by ring) hM0)
        (miniStateOk_seq (castΔ 2288 (by simp only [↓reduceIte]; ring) hLU1)
        (miniStateOk_seq (castΔ 4448 (by ring) hM1)
        (miniStateOk_seq (castΔ 4478 (by simp only [Bool.false_eq_true, ↓reduceIte]; ring) hLV0)
        (miniStateOk_seq (castΔ 4888 (by ring) hG0)
        (miniStateOk_seq (castΔ 4922 (by simp only [↓reduceIte]; ring) hLV1)
        (miniStateOk_seq (castΔ 5332 (by ring) hG1)
        (miniStateOk_seq (castΔ 5742 (by ring) hG2)
        (miniStateOk_seq (castΔ 6152 (by ring) hG3) hInc)))))))))))))
      he' hc' hrel' hlen' hpc' ⟨hf, hbm, hkA, huA, hvA⟩ hcont'
  have hLoop : MiniStateOk lib (whileMini (qbWtFoldCond.compile 0) stepProg)
      cfg dataBits witBits LoopInv LoopPost ((kP1 + 1) * (bw * 700 + 4520)) := by
    have hTs : qbWtFoldCond.timeCost + (bw * 700 + 4506) + 2 ≤ bw * 700 + 4520 := by
      have hcT : qbWtFoldCond.timeCost = 9 := rfl; omega
    have hW : MiniExecBlockOk lib (whileMini (qbWtFoldCond.compile 0) stepProg)
        cfg dataBits witBits LoopInv (fun _ => LoopPost)
        (fun s => (Var s + 1) * (qbWtFoldCond.timeCost + (bw * 700 + 4506) + 2)) :=
      miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 19) qbWtFoldCond
        (bw * 700 + 4506) vs cs
        (fun s h => by
          obtain ⟨c, _, _, _, _, _, _, _, hle, hf, _, _, _, _⟩ := h
          rw [miniFrameOk_readEnv_eq hf.1]
          have hml := hf.2.2; dsimp only [qbWtFoldBodyMem] at hs0Max
          have hcM : qbWtFoldCond.memCost = 18 := rfl
          have hst : c * stepΔ ≤ kP1 * stepΔ := Nat.mul_le_mul_right _ hle
          have hExp : 24 + c * stepΔ + 18 + 12 ≤ kP1 * bw * 1200 + kP1 * 7300 + 300 := by
            linarith only [hst, hmStepΔ, Nat.zero_le (kP1 * bw)]
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
            by linarith only [hml, hs0Max, hcM, hExp]⟩)
        hBodyOk
        (fun s s1 ⟨c, a0, b0, c0, d0, e0, f0, g0, hle, hf, hbm, _, _, _⟩ hfr _ hfs hev0 => by
          rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
          have hEq : c = kP1 := by
            change (if c < kP1 then 1 else 0) = 0 at hev0
            by_contra hne; rw [if_pos (by omega)] at hev0; omega
          rw [hEq] at hf hfs hbm
          have hcM : qbWtFoldCond.memCost = 18 := rfl
          exact ⟨a0, b0, c0, d0, e0, f0, g0,
            ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩,
            builderMemOk_frameFalse hfr hbm⟩)
        (fun s s1 ⟨c, a0, b0, c0, d0, e0, f0, g0, hle, hf, hbm, hkA, huA, hvA⟩
            hfr _ hfs hevnz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
          have hLt : c < kP1 := by
            change (if c < kP1 then 1 else 0) ≠ 0 at hevnz
            by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
          have hcM : qbWtFoldCond.memCost = 18 := rfl
          have hVs : Var s = kP1 - c := by
            have hg := hf.1.2.2.2 ⟨11, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
          have hVs1 : Var s1 = kP1 - c := by
            have hg := hfs.2.2.2 ⟨11, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
          exact ⟨⟨c, a0, b0, c0, d0, e0, f0, g0, hLt,
            ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩,
            builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hkA,
            arrOk_frameFalse hfr huA, arrOk_frameFalse hfr hvA⟩, by omega⟩)
        (fun _ s' _ h => by
          obtain ⟨c', _, _, _, _, _, _, _, hle', hf', _, _, _, _⟩ := h
          have hml := hf'.2.2; dsimp only [qbWtFoldBodyMem] at hs0Max
          have hst : c' * stepΔ ≤ kP1 * stepΔ := Nat.mul_le_mul_right _ hle'
          have hExp : 24 + c' * stepΔ + 4 ≤ kP1 * bw * 1200 + kP1 * 7300 + 300 := by
            linarith only [hst, hmStepΔ, Nat.zero_le (kP1 * bw)]
          exact ⟨hf'.1.1.hLen, by linarith only [hml, hs0Max, hExp]⟩)
        (fun _ p ⟨c, a0, b0, c0, d0, e0, f0, g0, hlt, hf, hbm, hkA, huA, hvA⟩ =>
          ⟨c, a0, b0, c0, d0, e0, f0, g0, hlt, mutFrameInv_with_pc p hf, hbm, hkA, huA, hvA⟩)
        (fun _ _ => rfl)
        (fun _ p ⟨c, a0, b0, c0, d0, e0, f0, g0, hle, hf, hbm, hkA, huA, hvA⟩ =>
          ⟨c, a0, b0, c0, d0, e0, f0, g0, hle, mutFrameInv_with_pc p hf, hbm, hkA, huA, hvA⟩)
        (fun _ p ⟨a0, b0, c0, d0, e0, f0, g0, hf, hbm⟩ =>
          ⟨a0, b0, c0, d0, e0, f0, g0, mutFrameInv_with_pc p hf, hbm⟩)
        (fun _ h => by
          obtain ⟨c, _, _, _, _, _, _, _, hlt, hf, _, _, _, _⟩ := h
          have hg := hf.1.2.2.2 ⟨11, by decide⟩
          simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
          exact Nat.sub_pos_of_lt hlt)
    intro code_ hxt_
    exact (miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
      (fun s _ => Nat.mul_le_mul (Nat.add_le_add_right (Nat.sub_le _ _) 1) hTs) hW) hxt_
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 10 : MiniExpr 19).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 19)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBWtFoldPost cfg orig.mem argsL s'.mem res) 6 := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨a0, b0, c0, d0, e0, f0, g0, hlp⟩ hcont'
    have hR : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
      mutStateOk_returnExpr_shrink (lib := lib) (fun _ h => h) hMutB
      (P := fun s => St (curF kP1).2 kP1 a0 b0 c0 d0 e0 f0 g0 (42 + kP1 * stepΔ) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (curF kP1).1)
      (e := (.var 10 : MiniExpr 19)) (envOf := readEnv fp 19) (Δ := 42 + kP1 * stepΔ)
      (PostMem := fun _ a m' r' => QBWtFoldPost cfg orig.mem a m' r') (args := argsL)
      (fun s ⟨hf, _⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [qbWtFoldBodyMem] at hs0Max
        have hmc : (MiniExpr.var 10 : MiniExpr 19).memCost = 8 := rfl
        have hExp : 42 + kP1 * stepΔ + 8 + 12 ≤ qbWtFoldBodyMem bw kP1 := by
          dsimp only [qbWtFoldBodyMem]; linarith only [hmStepΔ, Nat.zero_le (kP1 * bw)]
        exact ⟨hf, trivial, by omega⟩)
      (fun s s' ⟨hf, hbm⟩ _ hfrSelf _ => by
        have hev : (MiniExpr.var 10 : MiniExpr 19).eval cfg witBits s.mem (readEnv fp 19 s) =
            (curF kP1).2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hev]
        refine ⟨bPtr, gatesPtr, maxGates, uKHPtr, bw, uWtPtr, vWtPtr, ww0, ww1, kP1, (curF kP1).2,
          rfl, rfl, fun qb1 uKH1 uW1 vW1 hkl1 hul1 hvl1 hk1 hu1 hv1 hqb1 => ?_⟩
        have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
        have hkEq : uKH1 = uKH := List.ext_getElem (hkl1.trans hkl.symm) fun j hj1 hj2 =>
          (hk1.2.2 j hj1).2.1.symm.trans (hkOrig.2.2 j hj2).2.1
        have huEq : uW1 = uWt := List.ext_getElem (hul1.trans hul.symm) fun j hj1 hj2 =>
          (hu1.2.2 j hj1).2.1.symm.trans (huOrig.2.2 j hj2).2.1
        have hvEq : vW1 = vWt := List.ext_getElem (hvl1.trans hvl.symm) fun j hj1 hj2 =>
          (hv1.2.2 j hj1).2.1.symm.trans (hvOrig.2.2 j hj2).2.1
        subst hqbEq hkEq huEq hvEq
        exact ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
    exact (miniStateOk_mono (fun _ h => h)
      (fun s' ⟨res, hok, hfr, hml, hpost⟩ => by
        have hmc : (MiniExpr.var 10 : MiniExpr 19).memCost = 8 := rfl
        have hExp : 42 + kP1 * stepΔ + 8 + 4 ≤ qbWtFoldBodyMem bw kP1 := by
          dsimp only [qbWtFoldBodyMem]; linarith only [hmStepΔ, Nat.zero_le (kP1 * bw)]
        exact ⟨res, hok, hfr, by dsimp only [bodyMem, argsL, qbWtFoldBodyMem, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; omega, hpost⟩)
      (by decide) hR) he' hc' hrel' hlen' hpc' hlp hcont'
  have hBodyAll : MiniStateOk lib (qbWtFoldBody qbEqConstBEOff qbMuxOff qbGateOff)
      cfg dataBits witBits
      (fun s => St 0 0 0 0 0 0 0 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem uKHPtr uKH ∧ ArrOk cfg s.mem uWtPtr uWt ∧ ArrOk cfg s.mem vWtPtr vWt)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 19)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBWtFoldPost cfg orig.mem argsL s'.mem res)
      (bodyTime argsL) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by
        dsimp only [bodyTime, qbWtFoldBodyTime, argsL, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hMul : (kP1 + 1) * (bw * 700 + 4520) =
            kP1 * bw * 700 + kP1 * 4520 + bw * 700 + 4520 := by ring
        linarith only [hMul])
      (miniStateOk_seq hSAcc (miniStateOk_seq hSC (miniStateOk_seq
        (miniStateOk_mono (fun _ ⟨hf, hbm, hkA, huA, hvA⟩ => ⟨0, 0, 0, 0, 0, 0, 0, 0,
          Nat.zero_le _, by simpa [curF] using hf, by simpa [curF] using hbm, hkA, huA, hvA⟩)
          (fun _ h => h) le_rfl hLoop) hRet)))
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hk0, hmsEq ▸ hu0,
    hmsEq ▸ hv0⟩ hcont
theorem qb_callWtFold {lib : List MiniInstr}
    {_qbConstBEOff qbGateOff _qbEqVecOff qbEqConstBEOff qbMuxOff qbWtOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hWt : MiniMutSubSpec (qbWtFoldCode qbEqConstBEOff qbMuxOff qbGateOff) lib qbWtOff
      cfg dataBits witBits builderMutOf (QBWtFoldPre cfg) (QBWtFoldPost cfg)
      (fun a => qbWtFoldMem (a.getD 4 0) (a.getD 9 0))
      (fun a => qbWtFoldTime (a.getD 4 0) (a.getD 9 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {uKHE bwE uWtE vWtE ww0E ww1E kP1E : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxBw maxKP1 : ℕ}
    (hArgsMem : argsMemCost
      [.var bReg, .var gReg, .var mReg, uKHE, bwE, uWtE, vWtE, ww0E, ww1E, kP1E] ≤ 80)
    (hArgsTime : argsTimeCost
      [.var bReg, .var gReg, .var mReg, uKHE, bwE, uWtE, vWtE, ww0E, ww1E, kP1E] ≤ 40)
    (hP : ∀ s, P s → ∃ qb uKH uWt vWt,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let uKHPtr := uKHE.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let uWtPtr := uWtE.eval cfg witBits s.mem env
      let vWtPtr := vWtE.eval cfg witBits s.mem env
      let ww0 := ww0E.eval cfg witBits s.mem env
      let ww1 := ww1E.eval cfg witBits s.mem env
      let kP1 := kP1E.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      uKHE.safe cfg witBits s.mem env ∧ bwE.safe cfg witBits s.mem env ∧
      uWtE.safe cfg witBits s.mem env ∧ vWtE.safe cfg witBits s.mem env ∧
      ww0E.safe cfg witBits s.mem env ∧ ww1E.safe cfg witBits s.mem env ∧
      kP1E.safe cfg witBits s.mem env ∧
      bw ≤ maxBw ∧ kP1 ≤ maxKP1 ∧ ww0 < 2 ^ cfg.W ∧ ww1 < 2 ^ cfg.W ∧
      uKH.length = bw ∧ uWt.length = 2 * kP1 ∧ vWt.length = 2 * kP1 ∧
      ArrOk cfg s.mem uKHPtr uKH ∧ ArrOk cfg s.mem uWtPtr uWt ∧ ArrOk cfg s.mem vWtPtr vWt ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (uKHPtr + j)) ∧
      (∀ j, j < 2 * kP1 → ¬ BuilderMut bPtr gatesPtr maxGates (uWtPtr + j)) ∧
      (∀ j, j < 2 * kP1 → ¬ BuilderMut bPtr gatesPtr maxGates (vWtPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + kP1 * (2 * bw + 12) ≤ maxGates ∧
      qb.nextWire + kP1 * (2 * bw + 12) < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxKP1 * maxBw * 1200 + maxKP1 * 7300 + 570 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb uKH uWt vWt, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let uKHPtr := uKHE.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let uWtPtr := uWtE.eval cfg witBits s.mem env
      let vWtPtr := vWtE.eval cfg witBits s.mem env
      let ww0 := ww0E.eval cfg witBits s.mem env
      let ww1 := ww1E.eval cfg witBits s.mem env
      let kP1 := kP1E.eval cfg witBits s.mem env
      uKH.length = bw → uWt.length = 2 * kP1 → vWt.length = 2 * kP1 →
      ArrOk cfg s.mem uKHPtr uKH → ArrOk cfg s.mem uWtPtr uWt → ArrOk cfg s.mem vWtPtr vWt →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := (List.range kP1).foldl (qWtStep uKH uWt vWt ww0 ww1) (qb, 1)
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + maxKP1 * maxBw * 1200 + maxKP1 * 7300 + 560) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib (seqMini (compileArgs 0
        [.var bReg, .var gReg, .var mReg, uKHE, bwE, uWtE, vWtE, ww0E, ww1E, kP1E])
        (seqMini [⟨.call, qbWtOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q
      (maxKP1 * maxBw * 700 + maxKP1 * 4520 + maxBw * 700 + 4660) := by
  let argEs : List (MiniExpr K) :=
    [.var bReg, .var gReg, .var mReg, uKHE, bwE, uWtE, vWtE, ww0E, ww1E, kP1E]
  have hAM : argsMemCost argEs ≤ 80 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 40 := hArgsTime
  have hTm :
      argsTimeCost argEs + (maxKP1 * maxBw * 700 + maxKP1 * 4520 + maxBw * 700 + 4612) + 7 ≤
        maxKP1 * maxBw * 700 + maxKP1 * 4520 + maxBw * 700 + 4660 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hWt (fun _ _ _ hfr => qbWtFoldPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbWtFoldPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbWtFoldPost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbWtFoldPost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxKP1 * maxBw * 1200 + maxKP1 * 7300 + 465)
    (maxTime := maxKP1 * maxBw * 700 + maxKP1 * 4520 + maxBw * 700 + 4612)
    (fun s hs => by
      obtain ⟨qb, uKH, uWt, vWt, hf, hu1, hbw, hu2, hv2, hw0, hw1, hk, hmb, hmk, hw0W, hw1W,
        hkl, hul, hvl, hka, hua, hva, hkd, hud, hvd, hqb, hng, hnw, hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, uKHE.eval cfg witBits s.mem (envOf s),
            bwE.eval cfg witBits s.mem (envOf s), uWtE.eval cfg witBits s.mem (envOf s),
            vWtE.eval cfg witBits s.mem (envOf s), ww0E.eval cfg witBits s.mem (envOf s),
            ww1E.eval cfg witBits s.mem (envOf s), kP1E.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hu1, hbw, hu2, hv2, hw0, hw1, hk]
      have hmul := Nat.mul_le_mul hmk hmb
      refine ⟨hf, hSafe, fun a ha' => ?_,
        ⟨_, _, _, _, _, _, _, _, _, _, qb, uKH, uWt, vWt, hEv, hw0W, hw1W, hkl, hul, hvl,
          hka, hua, hva, hkd, hud, hvd, hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbWtFoldMem, qbWtFoldBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbWtFoldTime, qbWtFoldBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbWtFoldMem, qbWtFoldBodyMem] at hmm ⊢; nlinarith⟩
      dsimp only [builderMutOf] at ha'; rw [hEv] at ha'; exact hmut a (by simpa using ha'))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, uKH, uWt, vWt, _, _, _, _, _, _, _, _, _, _, _, _,
        hkl, hul, hvl, hka, hua, hva, _, _, _, hqb, _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, kP, bw', uP, vP, w0', w1', k1', rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, uKHE.eval cfg witBits s.mem (envOf s),
            bwE.eval cfg witBits s.mem (envOf s), uWtE.eval cfg witBits s.mem (envOf s),
            vWtE.eval cfg witBits s.mem (envOf s), ww0E.eval cfg witBits s.mem (envOf s),
            ww1E.eval cfg witBits s.mem (envOf s), kP1E.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
      subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 hr
      have hres := hfn qb uKH uWt vWt hkl hul hvl hka hua hva hqb
      have hWOutEq : ((List.range (kP1E.eval cfg witBits s.mem (envOf s))).foldl
          (qWtStep uKH uWt vWt (ww0E.eval cfg witBits s.mem (envOf s))
            (ww1E.eval cfg witBits s.mem (envOf s))) (qb, 1)).2 = rv := hres.1.symm
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut
            ((List.range (kP1E.eval cfg witBits s.mem (envOf s))).foldl
              (qWtStep uKH uWt vWt (ww0E.eval cfg witBits s.mem (envOf s))
                (ww1E.eval cfg witBits s.mem (envOf s))) (qb, 1)).2) vs cs
          (Δ + maxKP1 * maxBw * 1200 + maxKP1 * 7300 + 560) s' := by
        rw [hWOutEq]; exact ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb uKH uWt vWt hs hkl hul hvl hka hua hva hqb hf'' hfr' hres.2))) hxt_

def qStepHeadCore (b : QCircuitBuilder) (posW maxW nextW zeroW oneW : List ℕ)
    (m0 m1 : ℕ) : QCircuitBuilder × ℕ :=
  let (b1, nm0) := qBuildGateMask b m0 m0 3
  let (b2, nm1) := qBuildGateMask b1 m1 m1 3
  let (b3, isLeft) := qBuildGateMask b2 nm0 nm1 8
  let (b4, isStay) := qBuildGateMask b3 nm0 m1 8
  let (b5, isRight) := qBuildGateMask b4 m0 nm1 8
  let (b6, posGt0) := qBuildLtVecBE b5 zeroW posW
  let (b7, posLtMax) := qBuildLtVecBE b6 posW maxW
  let (b8, pM1) := qBuildSubVecBE b7 posW oneW
  let (b9, pP1) := qAddVecCInBE b8 posW oneW 0
  let (b10, eqPM1) := qBuildEqVec b9 nextW pM1
  let (b11, eqStay) := qBuildEqVec b10 nextW posW
  let (b12, eqPP1) := qBuildEqVec b11 nextW pP1
  let (b13, okL) := qBuildAnd3 b12 isLeft posGt0 eqPM1
  let (b14, okS) := qBuildGateMask b13 isStay eqStay 8
  let (b15, okR) := qBuildAnd3 b14 isRight posLtMax eqPP1
  let (b16, okLS) := qBuildGateMask b15 okL okS 14
  qBuildGateMask b16 okLS okR 14

theorem qStepHeadCore_stats (b : QCircuitBuilder) (posW maxW nextW zeroW oneW : List ℕ)
    (m0 m1 bw : ℕ) (hpl : posW.length = bw) (hzl : zeroW.length = bw)
    (hol : oneW.length = bw) (hnl : nextW.length = bw) :
    (qStepHeadCore b posW maxW nextW zeroW oneW m0 m1).1.gates.length ≤
      b.gates.length + 33 * bw + 14 ∧
    (qStepHeadCore b posW maxW nextW zeroW oneW m0 m1).1.nextWire ≤
      b.nextWire + 33 * bw + 14 ∧
    (qStepHeadCore b posW maxW nextW zeroW oneW m0 m1).2 <
      b.nextWire + 33 * bw + 14 := by
  dsimp only [qStepHeadCore]
  set b5 := (qBuildGateMask (qBuildGateMask (qBuildGateMask (qBuildGateMask
    (qBuildGateMask b m0 m0 3).1 m1 m1 3).1 _ _ 8).1 _ m1 8).1 m0 _ 8).1
  have h5 : b5.gates.length = b.gates.length + 5 ∧ b5.nextWire = b.nextWire + 5 := by
    simp [b5, qBuildGateMask, qBuildGate]
  have h6G := qBuildLtVecBE_gates_len b5 zeroW posW
  have h6N := qBuildLtVecBE_nextWire b5 zeroW posW
  rw [hzl] at h6G h6N
  set b6 := (qBuildLtVecBE b5 zeroW posW).1
  have h7G := qBuildLtVecBE_gates_len b6 posW maxW
  have h7N := qBuildLtVecBE_nextWire b6 posW maxW
  rw [hpl] at h7G h7N
  set b7 := (qBuildLtVecBE b6 posW maxW).1
  have h8 := qBuildSubVecBE_gates_len b7 posW oneW
  have h8N := qBuildSubVecBE_nextWire b7 posW oneW
  simp only [hpl, hol, min_self] at h8 h8N
  set b8 := (qBuildSubVecBE b7 posW oneW).1
  have h9F := qbAddFold_stats b8 (posW.zip oneW).reverse 0
  have h9G : (qAddVecCInBE b8 posW oneW 0).1.gates.length = b8.gates.length + 7 * bw := by
    dsimp only [qAddVecCInBE]; rw [h9F.1, List.length_reverse, List.length_zip, hpl, hol, min_self]
  have h9N : (qAddVecCInBE b8 posW oneW 0).1.nextWire = b8.nextWire + 7 * bw := by
    dsimp only [qAddVecCInBE]; rw [h9F.2.1, List.length_reverse, List.length_zip, hpl, hol,
      min_self]
  set b9 := (qAddVecCInBE b8 posW oneW 0).1
  have h10G := qBuildEqVec_gates_len b9 nextW (qBuildSubVecBE b7 posW oneW).2
  have h10N := qBuildEqVec_nextWire b9 nextW (qBuildSubVecBE b7 posW oneW).2
  simp only [hnl, h8.2, min_self] at h10G h10N
  set b10 := (qBuildEqVec b9 nextW (qBuildSubVecBE b7 posW oneW).2).1
  have h11G := qBuildEqVec_gates_len b10 nextW posW
  have h11N := qBuildEqVec_nextWire b10 nextW posW
  rw [hnl] at h11G h11N
  set b11 := (qBuildEqVec b10 nextW posW).1
  have h12G := qBuildEqVec_gates_len b11 nextW (qAddVecCInBE b8 posW oneW 0).2
  have h12N := qBuildEqVec_nextWire b11 nextW (qAddVecCInBE b8 posW oneW 0).2
  rw [hnl] at h12G h12N
  simp only [qBuildAnd3, qBuildGateMask, qBuildGate, List.length_append,
    List.length_singleton] at h6G h6N h7G h7N h8 h8N h9G h9N h10G h10N h11G h11N h12G h12N ⊢
  refine ⟨by omega, by omega, by omega⟩

/-- Head transition check (`stepHeadCheck` in `buildQStepCircuit`).
Args (`11`): `[bPtr, gatesPtr, maxGates, posPtr, maxPtr, nextPtr, m0, m1, bw, zeroPtr, onePtr]`.
Locals (`K = 26`): `0..10: args, 11..25: temps`. -/
def qbStepCall6 (off iOut : ℕ) (a3 a4 a5 : MiniExpr 26) : List MiniInstr :=
  seqMini (compileArgs 0 [.var 0, .var 1, .var 2, a3, a4, a5])
    (seqMini [⟨.call, off⟩] (setLocalProg 0 iOut))

def qbStepAnd3 (qbGateOff : ℕ) (iOut xR yR zR : Fin 26) : List MiniInstr :=
  seqMini (qbStepCall6 qbGateOff iOut.1 (.const 1) (.var xR) (.const 8))
    (seqMini (qbStepCall6 qbGateOff iOut.1 (.var iOut) (.var yR) (.const 8))
      (qbStepCall6 qbGateOff iOut.1 (.var iOut) (.var zR) (.const 8)))

def qbStepHeadBody (qbGateOff qbLtOff qbSubOff qbAddVecOff qbEqVecOff : ℕ) : List MiniInstr :=
  let g1 := qbStepCall6 qbGateOff 11 (.var 6) (.var 6) (.const 3)
  let g2 := qbStepCall6 qbGateOff 12 (.var 7) (.var 7) (.const 3)
  let g3 := qbStepCall6 qbGateOff 13 (.var 11) (.var 12) (.const 8)
  let g4 := qbStepCall6 qbGateOff 14 (.var 11) (.var 7) (.const 8)
  let g5 := qbStepCall6 qbGateOff 15 (.var 6) (.var 12) (.const 8)
  let v1 := qbStepCall6 qbLtOff 16 (.var 9) (.var 3) (.var 8)
  let v2 := qbStepCall6 qbLtOff 17 (.var 3) (.var 4) (.var 8)
  let v3 := qbStepCall6 qbSubOff 18 (.var 3) (.var 10) (.var 8)
  let v4 := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 3, .var 10, .var 8, .const 0] : List (MiniExpr 26)))
    (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 19))
  let v5 := qbStepCall6 qbEqVecOff 20 (.var 5) (.var 18) (.var 8)
  let v6 := qbStepCall6 qbEqVecOff 21 (.var 5) (.var 3) (.var 8)
  let v7 := qbStepCall6 qbEqVecOff 22 (.var 5) (.var 19) (.var 8)
  let aL := qbStepAnd3 qbGateOff 23 13 16 20
  let gS := qbStepCall6 qbGateOff 24 (.var 14) (.var 21) (.const 8)
  let aR := qbStepAnd3 qbGateOff 25 15 17 22
  let gLS := qbStepCall6 qbGateOff 23 (.var 23) (.var 24) (.const 14)
  let gOut := qbStepCall6 qbGateOff 25 (.var 23) (.var 25) (.const 14)
  let ret := seqMini ((MiniExpr.var 25 : MiniExpr 26).compile 0) freeFrameProg
  seqMini g1 (seqMini g2 (seqMini g3 (seqMini g4 (seqMini g5 (seqMini v1 (seqMini v2
    (seqMini v3 (seqMini v4 (seqMini v5 (seqMini v6 (seqMini v7 (seqMini aL (seqMini gS
      (seqMini aR (seqMini gLS (seqMini gOut ret))))))))))))))))

def qbStepHeadCode (qbGateOff qbLtOff qbSubOff qbAddVecOff qbEqVecOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 11 26)
    (qbStepHeadBody qbGateOff qbLtOff qbSubOff qbAddVecOff qbEqVecOff)

def qbStepHeadBodyMem (bw : ℕ) : ℕ := bw * 15000 + 9700
def qbStepHeadBodyTime (bw : ℕ) : ℕ := bw * 8250 + 12800
def qbStepHeadMem (bw : ℕ) : ℕ := 26 + 4 + 14 * 11 + qbStepHeadBodyMem bw
def qbStepHeadTime (bw : ℕ) : ℕ := 2 + 6 * 11 + qbStepHeadBodyTime bw

def QBStepHeadPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates posPtr maxPtr nextPtr m0 m1 bw zeroPtr onePtr
      qb posW maxW nextW zeroW oneW,
    args = [bPtr, gatesPtr, maxGates, posPtr, maxPtr, nextPtr, m0, m1, bw, zeroPtr, onePtr] ∧
    m0 < 2 ^ cfg.W ∧ m1 < 2 ^ cfg.W ∧
    posW.length = bw ∧ maxW.length = bw ∧ nextW.length = bw ∧
    zeroW.length = bw ∧ oneW.length = bw ∧
    ArrOk cfg mem posPtr posW ∧ ArrOk cfg mem maxPtr maxW ∧ ArrOk cfg mem nextPtr nextW ∧
    ArrOk cfg mem zeroPtr zeroW ∧ ArrOk cfg mem onePtr oneW ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (posPtr + j)) ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (maxPtr + j)) ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (nextPtr + j)) ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (zeroPtr + j)) ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (onePtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 33 * bw + 14 ≤ maxGates ∧ qb.nextWire + 33 * bw + 14 < 2 ^ cfg.W

def QBStepHeadPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates posPtr maxPtr nextPtr m0w m1w bw zeroPtr onePtr resW,
    args = [bPtr, gatesPtr, maxGates, posPtr, maxPtr, nextPtr, m0w, m1w, bw, zeroPtr, onePtr] ∧
    res = [resW] ∧
    ∀ qb posW maxW nextW zeroW oneW,
      posW.length = bw → maxW.length = bw → nextW.length = bw →
      zeroW.length = bw → oneW.length = bw →
      ArrOk cfg m0 posPtr posW → ArrOk cfg m0 maxPtr maxW → ArrOk cfg m0 nextPtr nextW →
      ArrOk cfg m0 zeroPtr zeroW → ArrOk cfg m0 onePtr oneW →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qStepHeadCore qb posW maxW nextW zeroW oneW m0w m1w
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbStepHeadPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBStepHeadPre cfg m0.mem args) :
    QBStepHeadPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, pP, xP, nP, w0, w1, bw, zP, oP, qb, pW, xW, nW, zW, oW,
    ha, h0, h1, hpl, hxl, hnl, hzl, hol, hpa, hxa, hna, hza, hoa, hpd, hxd, hnd, hzd, hod,
    hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, pP, xP, nP, w0, w1, bw, zP, oP, qb, pW, xW, nW, zW, oW,
    ha, h0, h1, hpl, hxl, hnl, hzl, hol, arrOk_frameFalse hfr hpa, arrOk_frameFalse hfr hxa,
    arrOk_frameFalse hfr hna, arrOk_frameFalse hfr hza, arrOk_frameFalse hfr hoa,
    hpd, hxd, hnd, hzd, hod, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbStepHeadPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBStepHeadPre cfg m.mem args) :
    QBStepHeadPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbStepHeadPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbStepHeadPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBStepHeadPost cfg m1.mem args m2.mem res) :
    QBStepHeadPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, pP, xP, nP, w0, w1, bw, zP, oP, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, pP, xP, nP, w0, w1, bw, zP, oP, rW, ha, hr,
    fun qb pW xW nW zW oW hpl hxl hnl hzl hol hpa hxa hna hza hoa hqb =>
      hfn qb pW xW nW zW oW hpl hxl hnl hzl hol (arrOk_frameFalse h01 hpa)
        (arrOk_frameFalse h01 hxa) (arrOk_frameFalse h01 hna) (arrOk_frameFalse h01 hza)
        (arrOk_frameFalse h01 hoa) (builderMemOk_frameFalse h01 hqb)⟩

theorem qbStepHeadPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBStepHeadPost cfg m0.mem args m1.mem res) :
    QBStepHeadPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, pP, xP, nP, w0, w1, bw, zP, oP, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, pP, xP, nP, w0, w1, bw, zP, oP, rW, ha, hr,
    fun qb pW xW nW zW oW hpl hxl hnl hzl hol hpa hxa hna hza hoa hqb => ?_⟩
  have h1 := hfn qb pW xW nW zW oW hpl hxl hnl hzl hol hpa hxa hna hza hoa hqb
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

private theorem qbStepHead_gates {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {fp bPtr gatesPtr maxGates bw : ℕ}
    (St : (Fin 26 → ℕ) → QCircuitBuilder → ℕ → (MiniState → Prop) → MiniState → Prop)
    (e12 : Fin 26 → ℕ) (q12b : QCircuitBuilder) (w3 w4 w5 w6 w7 w10 w11 w12 : ℕ)
    (Q : MiniState → Prop)
    (he : e12 0 = bPtr ∧ e12 1 = gatesPtr ∧ e12 2 = maxGates ∧ e12 13 = w3 ∧ e12 14 = w4 ∧
      e12 15 = w5 ∧ e12 16 = w6 ∧ e12 17 = w7 ∧ e12 20 = w10 ∧ e12 21 = w11 ∧ e12 22 = w12)
    (hw : 1 < 2 ^ cfg.W ∧ w3 < 2 ^ cfg.W ∧ w4 < 2 ^ cfg.W ∧ w5 < 2 ^ cfg.W ∧
      w6 < 2 ^ cfg.W ∧ w7 < 2 ^ cfg.W ∧ w10 < 2 ^ cfg.W ∧ w11 < 2 ^ cfg.W ∧ w12 < 2 ^ cfg.W)
    (h12G9 : q12b.gates.length + 9 ≤ maxGates) (h12N9 : q12b.nextWire + 9 < 2 ^ cfg.W)
    (mkG : ∀ (env0 : Fin 26 → ℕ) (iOut : Fin 26) (w1E w2E : MiniExpr 26) (maskV : ℕ)
      (qb0 qb1 : QCircuitBuilder) (wOut Δ0 : ℕ) (ex : MiniState → Prop),
      env0 0 = bPtr → env0 1 = gatesPtr → env0 2 = maxGates →
      argsMemCost [.var 0, .var 1, .var 2, w1E, w2E, .const maskV] ≤ 48 →
      argsTimeCost [.var 0, .var 1, .var 2, w1E, w2E, .const maskV] ≤ 24 →
      (∀ mem, w1E.safe cfg witBits mem env0 ∧ w2E.safe cfg witBits mem env0 ∧
        w1E.eval cfg witBits mem env0 < 2 ^ cfg.W ∧
        w2E.eval cfg witBits mem env0 < 2 ^ cfg.W) →
      (∀ s s', MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨
          (fp ≤ a ∧ a < fp + 26)) s s' → ex s → ex s') →
      maskV < 16 → qb0.gates.length + 1 ≤ maxGates → qb0.nextWire + 1 < 2 ^ cfg.W →
      Δ0 + 420 ≤ qbStepHeadBodyMem bw →
      (∀ mem, qBuildGateMask qb0 (w1E.eval cfg witBits mem env0)
        (w2E.eval cfg witBits mem env0) maskV = (qb1, wOut)) →
      MiniStateOk lib (qbStepCall6 qbGateOff iOut.1 w1E w2E (.const maskV)) cfg dataBits witBits
        (St env0 qb0 Δ0 ex) (St (Function.update env0 iOut wOut) qb1 (Δ0 + 410) ex) 220) :
    let q13a := qBuildGateMask q12b 1 w3 8
    let q13b := qBuildGateMask q13a.1 q13a.2 w6 8
    let q13 := qBuildGateMask q13b.1 q13b.2 w10 8
    let q14 := qBuildGateMask q13.1 w4 w11 8
    let q15a := qBuildGateMask q14.1 1 w5 8
    let q15b := qBuildGateMask q15a.1 q15a.2 w7 8
    let q15 := qBuildGateMask q15b.1 q15b.2 w12 8
    let q16 := qBuildGateMask q15.1 q13.2 q14.2 14
    let q17 := qBuildGateMask q16.1 q16.2 q15.2 14
    let e21 := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
        e12 23 q13a.2) 23 q13b.2) 23 q13.2) 24 q14.2) 25 q15a.2) 25 q15b.2) 25 q15.2)
      23 q16.2) 25 q17.2
    MiniStateOk lib (seqMini ((MiniExpr.var 25 : MiniExpr 26).compile 0) freeFrameProg)
      cfg dataBits witBits (St e21 q17.1 (bw * 15000 + 9610) (fun _ => True)) Q 6 →
    MiniStateOk lib
      (seqMini (qbStepAnd3 qbGateOff 23 13 16 20)
        (seqMini (qbStepCall6 qbGateOff 24 (.var 14) (.var 21) (.const 8))
          (seqMini (qbStepAnd3 qbGateOff 25 15 17 22)
            (seqMini (qbStepCall6 qbGateOff 23 (.var 23) (.var 24) (.const 14))
              (seqMini (qbStepCall6 qbGateOff 25 (.var 23) (.var 25) (.const 14))
                (seqMini ((MiniExpr.var 25 : MiniExpr 26).compile 0) freeFrameProg))))))
      cfg dataBits witBits (St e12 q12b (bw * 15000 + 5920) (fun _ => True)) Q 1986 := by
  intro q13a q13b q13 q14 q15a q15b q15 q16 q17 e21 hRet
  let e13 := Function.update e12 23 q13a.2
  let e14 := Function.update e13 23 q13b.2
  let e15 := Function.update e14 23 q13.2
  let e16 := Function.update e15 24 q14.2
  let e17 := Function.update e16 25 q15a.2
  let e18 := Function.update e17 25 q15b.2
  let e19 := Function.update e18 25 q15.2
  let e20 := Function.update e19 23 q16.2
  have h13aS := qBuildGateMask_stats q12b 1 w3 8
  have h13bS := qBuildGateMask_stats q13a.1 q13a.2 w6 8
  have h13S := qBuildGateMask_stats q13b.1 q13b.2 w10 8
  have h14S := qBuildGateMask_stats q13.1 w4 w11 8
  have h15aS := qBuildGateMask_stats q14.1 1 w5 8
  have h15bS := qBuildGateMask_stats q15a.1 q15a.2 w7 8
  have h15S := qBuildGateMask_stats q15b.1 q15b.2 w12 8
  have h16S := qBuildGateMask_stats q15.1 q13.2 q14.2 14
  have hb0 : ∀ (e : Fin 26 → ℕ) (i : Fin 26) (v : ℕ), e 0 = bPtr → i ≠ 0 →
      Function.update e i v 0 = bPtr :=
    fun _ _ _ h hi => by rw [Function.update_of_ne hi.symm, h]
  have hg0 : ∀ (e : Fin 26 → ℕ) (i : Fin 26) (v : ℕ), e 1 = gatesPtr → i ≠ 1 →
      Function.update e i v 1 = gatesPtr :=
    fun _ _ _ h hi => by rw [Function.update_of_ne hi.symm, h]
  have hm0 : ∀ (e : Fin 26 → ℕ) (i : Fin 26) (v : ℕ), e 2 = maxGates → i ≠ 2 →
      Function.update e i v 2 = maxGates :=
    fun _ _ _ h hi => by rw [Function.update_of_ne hi.symm, h]
  have h13aW : q13a.2 < 2 ^ cfg.W := by linarith only [h13aS.2.2, h12N9]
  have h13bW : q13b.2 < 2 ^ cfg.W := by linarith only [h13aS.2.1, h13bS.2.2, h12N9]
  have h13W : q13.2 < 2 ^ cfg.W := by linarith only [h13aS.2.1, h13bS.2.1, h13S.2.2, h12N9]
  have h14W : q14.2 < 2 ^ cfg.W := by
    linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.2, h12N9]
  have h15aW : q15a.2 < 2 ^ cfg.W := by
    linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.1, h15aS.2.2, h12N9]
  have h15bW : q15b.2 < 2 ^ cfg.W := by
    linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.1, h15aS.2.1, h15bS.2.2, h12N9]
  have h15W : q15.2 < 2 ^ cfg.W := by
    linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.1, h15aS.2.1, h15bS.2.1,
      h15S.2.2, h12N9]
  have h16W : q16.2 < 2 ^ cfg.W := by
    linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.1, h15aS.2.1, h15bS.2.1,
      h15S.2.1, h16S.2.2, h12N9]
  have hG6 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e12 23 (.const 1) (.var 13) 8 q12b q13a.1 q13a.2 (bw * 15000 + 5920)
      (fun _ => True) he.1 he.2.1 he.2.2.1 (by decide) (by decide)
      (fun _ => by
        dsimp only [MiniExpr.safe, MiniExpr.eval]; rw [he.2.2.2.1]
        exact ⟨hw.1, trivial, hw.1, hw.2.1⟩)
      (fun _ _ _ _ => trivial) (by decide) (by linarith only [h12G9]) (by linarith only [h12N9])
      (by dsimp only [qbStepHeadBodyMem]; linarith only)
      (fun _ => by dsimp only [MiniExpr.eval]; rw [he.2.2.2.1])
  have hG7 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e13 23 (.var 23) (.var 16) 8 q13a.1 q13b.1 q13b.2 (bw * 15000 + 6330)
      (fun _ => True) (hb0 _ _ _ he.1 (by decide)) (hg0 _ _ _ he.2.1 (by decide))
      (hm0 _ _ _ he.2.2.1 (by decide)) (by decide) (by decide)
      (fun _ => by
        dsimp only [MiniExpr.safe, MiniExpr.eval, e13]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, he.2.2.2.2.2.2.1]; exact ⟨trivial, trivial, h13aW, hw.2.2.2.2.1⟩)
      (fun _ _ _ _ => trivial) (by decide) (by linarith only [h13aS.1, h12G9])
      (by linarith only [h13aS.2.1, h12N9]) (by dsimp only [qbStepHeadBodyMem]; linarith only)
      (fun _ => by
        dsimp only [MiniExpr.eval, e13]; simp only [Function.update_self,
          Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, he.2.2.2.2.2.2.1]; rfl)
  have hG8 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e14 23 (.var 23) (.var 20) 8 q13b.1 q13.1 q13.2 (bw * 15000 + 6740)
      (fun _ => True) (by simp only [e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.1])
      (by simp only [e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.1])
      (by simp only [e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.2.1]) (by decide) (by decide)
      (fun _ => by
        dsimp only [MiniExpr.safe, MiniExpr.eval, e14, e13]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, he.2.2.2.2.2.2.2.2.1]
        exact ⟨trivial, trivial, h13bW, hw.2.2.2.2.2.2.1⟩)
      (fun _ _ _ _ => trivial) (by decide) (by linarith only [h13aS.1, h13bS.1, h12G9])
      (by linarith only [h13aS.2.1, h13bS.2.1, h12N9])
      (by dsimp only [qbStepHeadBodyMem]; linarith only)
      (fun _ => by
        dsimp only [MiniExpr.eval, e14, e13]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, he.2.2.2.2.2.2.2.2.1]; rfl)
  have hG9 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e15 24 (.var 14) (.var 21) 8 q13.1 q14.1 q14.2 (bw * 15000 + 7150)
      (fun _ => True) (by simp only [e15, e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.1])
      (by simp only [e15, e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.1])
      (by simp only [e15, e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.2.1]) (by decide) (by decide)
      (fun _ => by
        dsimp only [MiniExpr.safe, MiniExpr.eval, e15, e14, e13]
        simp only [Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, he.2.2.2.2.1,
          he.2.2.2.2.2.2.2.2.2.1]
        exact ⟨trivial, trivial, hw.2.2.1, hw.2.2.2.2.2.2.2.1⟩)
      (fun _ _ _ _ => trivial) (by decide) (by linarith only [h13aS.1, h13bS.1, h13S.1, h12G9])
      (by linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h12N9])
      (by dsimp only [qbStepHeadBodyMem]; linarith only)
      (fun _ => by
        dsimp only [MiniExpr.eval, e15, e14, e13]
        simp only [Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, he.2.2.2.2.1,
          he.2.2.2.2.2.2.2.2.2.1]; rfl)
  have hG10 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e16 25 (.const 1) (.var 15) 8 q14.1 q15a.1 q15a.2 (bw * 15000 + 7560)
      (fun _ => True) (by simp only [e16, e15, e14, e13, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, he.1])
      (by simp only [e16, e15, e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.1])
      (by simp only [e16, e15, e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.2.1]) (by decide) (by decide)
      (fun _ => by
        dsimp only [MiniExpr.safe, MiniExpr.eval, e16, e15, e14, e13]
        simp only [Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, he.2.2.2.2.2.1]
        exact ⟨hw.1, trivial, hw.1, hw.2.2.2.1⟩)
      (fun _ _ _ _ => trivial) (by decide)
      (by linarith only [h13aS.1, h13bS.1, h13S.1, h14S.1, h12G9])
      (by linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.1, h12N9])
      (by dsimp only [qbStepHeadBodyMem]; linarith only)
      (fun _ => by
        dsimp only [MiniExpr.eval, e16, e15, e14, e13]
        simp only [Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
          he.2.2.2.2.2.1]; rfl)
  have hG11 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e17 25 (.var 25) (.var 17) 8 q15a.1 q15b.1 q15b.2 (bw * 15000 + 7970)
      (fun _ => True) (by simp only [e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, he.1])
      (by simp only [e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.1])
      (by simp only [e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.2.1]) (by decide) (by decide)
      (fun _ => by
        dsimp only [MiniExpr.safe, MiniExpr.eval, e17, e16, e15, e14, e13]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, he.2.2.2.2.2.2.2.1]
        exact ⟨trivial, trivial, h15aW, hw.2.2.2.2.2.1⟩)
      (fun _ _ _ _ => trivial) (by decide)
      (by linarith only [h13aS.1, h13bS.1, h13S.1, h14S.1, h15aS.1, h12G9])
      (by linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.1, h15aS.2.1, h12N9])
      (by dsimp only [qbStepHeadBodyMem]; linarith only)
      (fun _ => by
        dsimp only [MiniExpr.eval, e17, e16, e15, e14, e13]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, he.2.2.2.2.2.2.2.1]; rfl)
  have hG12 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e18 25 (.var 25) (.var 22) 8 q15b.1 q15.1 q15.2 (bw * 15000 + 8380)
      (fun _ => True) (by simp only [e18, e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, he.1])
      (by simp only [e18, e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.1])
      (by simp only [e18, e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.2.1])
      (by decide) (by decide)
      (fun _ => by
        dsimp only [MiniExpr.safe, MiniExpr.eval, e18, e17, e16, e15, e14, e13]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, he.2.2.2.2.2.2.2.2.2.2]
        exact ⟨trivial, trivial, h15bW, hw.2.2.2.2.2.2.2.2⟩)
      (fun _ _ _ _ => trivial) (by decide)
      (by linarith only [h13aS.1, h13bS.1, h13S.1, h14S.1, h15aS.1, h15bS.1, h12G9])
      (by linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.1, h15aS.2.1, h15bS.2.1, h12N9])
      (by dsimp only [qbStepHeadBodyMem]; linarith only)
      (fun _ => by
        dsimp only [MiniExpr.eval, e18, e17, e16, e15, e14, e13]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, he.2.2.2.2.2.2.2.2.2.2]; rfl)
  have hG13 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e19 23 (.var 23) (.var 24) 14 q15.1 q16.1 q16.2 (bw * 15000 + 8790)
      (fun _ => True) (by simp only [e19, e18, e17, e16, e15, e14, e13, Function.update_of_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true, he.1])
      (by simp only [e19, e18, e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, he.2.1])
      (by simp only [e19, e18, e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, he.2.2.1])
      (by decide) (by decide) (fun _ => ⟨trivial, trivial, h13W, h14W⟩)
      (fun _ _ _ _ => trivial) (by decide)
      (by linarith only [h13aS.1, h13bS.1, h13S.1, h14S.1, h15aS.1, h15bS.1, h15S.1, h12G9])
      (by linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.1, h15aS.2.1, h15bS.2.1,
        h15S.2.1, h12N9]) (by dsimp only [qbStepHeadBodyMem]; linarith only) (fun _ => rfl)
  have hG14 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e20 25 (.var 23) (.var 25) 14 q16.1 q17.1 q17.2 (bw * 15000 + 9200)
      (fun _ => True) (by simp only [e20, e19, e18, e17, e16, e15, e14, e13,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, he.1])
      (by simp only [e20, e19, e18, e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, he.2.1])
      (by simp only [e20, e19, e18, e17, e16, e15, e14, e13, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, he.2.2.1])
      (by decide) (by decide) (fun _ => ⟨trivial, trivial, h16W, h15W⟩)
      (fun _ _ _ _ => trivial) (by decide)
      (by linarith only [h13aS.1, h13bS.1, h13S.1, h14S.1, h15aS.1, h15bS.1, h15S.1, h16S.1,
        h12G9])
      (by linarith only [h13aS.2.1, h13bS.2.1, h13S.2.1, h14S.2.1, h15aS.2.1, h15bS.2.1,
        h15S.2.1, h16S.2.1, h12N9]) (by dsimp only [qbStepHeadBodyMem]; linarith only)
      (fun _ => rfl)
  have castS : ∀ {p P env q d1 ex B} (k : ℕ), d1 = bw * 15000 + k →
      MiniStateOk lib p cfg dataBits witBits P (St env q d1 ex) B →
      MiniStateOk lib p cfg dataBits witBits P (St env q (bw * 15000 + k) ex) B :=
    fun _ hd h => hd ▸ h
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq
      (miniStateOk_seq (castS 6330 (by ring) hG6)
        (miniStateOk_seq (castS 6740 (by ring) hG7) (castS 7150 (by ring) hG8)))
    (miniStateOk_seq (castS 7560 (by ring) hG9)
    (miniStateOk_seq
      (miniStateOk_seq (castS 7970 (by ring) hG10)
        (miniStateOk_seq (castS 8380 (by ring) hG11) (castS 8790 (by ring) hG12)))
    (miniStateOk_seq (castS 9200 (by ring) hG13)
    (miniStateOk_seq (castS 9610 (by ring) hG14) hRet)))))) hxt_

theorem qbStepHead_execOk {lib : List MiniInstr}
    {qbGateOff qbFoldOff qbLtOff qbSubOff qbAddVecOff qbEqVecOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hLt : MiniMutSubSpec (qbLtVecBECode qbGateOff) lib qbLtOff cfg dataBits witBits
      builderMutOf (QBLtVecBEPre cfg) (QBLtVecBEPost cfg)
      (fun a => qbLtVecBEMem (a.getD 5 0)) (fun a => qbLtVecBETime (a.getD 5 0)))
    (hSub : MiniMutSubSpec (qbSubVecBECode qbGateOff qbAddVecOff) lib qbSubOff
      cfg dataBits witBits builderMutOf (QBSubVecBEPre cfg) (QBSubVecBEPost cfg)
      (fun a => qbSubVecMem (a.getD 5 0)) (fun a => qbSubVecTime (a.getD 5 0)))
    (hAdd : MiniMutSubSpec (qbAddVecCInBECode qbGateOff) lib qbAddVecOff cfg dataBits witBits
      builderMutOf (QBAddVecCInPre cfg) (QBAddVecCInPost cfg)
      (fun a => qbAddVecMem (a.getD 5 0)) (fun a => qbAddVecTime (a.getD 5 0)))
    (hEq : MiniMutSubSpec (qbEqVecCode qbGateOff qbFoldOff) lib qbEqVecOff cfg dataBits witBits
      builderMutOf (QBEqVecPre cfg) (QBEqVecPost cfg)
      (fun a => qbEqVecMem (a.getD 5 0)) (fun a => qbEqVecTime (a.getD 5 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbStepHeadCode qbGateOff qbLtOff qbSubOff qbAddVecOff qbEqVecOff)
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBStepHeadPre cfg s.mem args ∧
          s.mem.length + qbStepHeadMem (args.getD 8 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbStepHeadMem (args.getD 8 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBStepHeadPost cfg s.mem args s'.mem res)
        (fun _ => qbStepHeadTime (args.getD 8 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbStepHeadBodyMem (a.getD 8 0)
  let bodyTime : List ℕ → ℕ := fun a => qbStepHeadBodyTime (a.getD 8 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 11) (K := 26) bodyMem
    bodyTime (MutOf := builderMutOf) (PreMem := QBStepHeadPre cfg) (PostMem := QBStepHeadPost cfg)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩ => by
      rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, posPtr, maxPtr, nextPtr, m0w, m1w, bw,
    zeroPtr, onePtr, qb, posW, maxW, nextW, zeroW, oneW, rfl, hm0W, hm1W,
    hpl, hxl, hnl, hzl, hol, hpOrig, hxOrig, hnOrig, hzOrig, hoOrig,
    hpd, hxd, hnd, hzd, hod, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hp0 := arrOk_frameFalse hfrOrig hpOrig
  have hx0 := arrOk_frameFalse hfrOrig hxOrig
  have hn0 := arrOk_frameFalse hfrOrig hnOrig
  have hz0 := arrOk_frameFalse hfrOrig hzOrig
  have ho0 := arrOk_frameFalse hfrOrig hoOrig
  let baseL : List ℕ := [bPtr, gatesPtr, maxGates, posPtr, maxPtr, nextPtr, m0w, m1w, bw,
    zeroPtr, onePtr]
  have henv0 : (fun j : Fin 26 => baseL.getD j.1 0) =
      fun j : Fin 26 => baseL.getD j.1 0 := rfl
  have hs0Max : s0.mem.length + qbStepHeadBodyMem bw ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0W : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h16W : 16 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have hBM_mut : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 26) ∧ (a < s0.mem.length → builderMutOf baseL a) :=
    fun a ha => ⟨hmut0 a ha, by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  let q1 := qBuildGateMask qb m0w m0w 3
  let q2 := qBuildGateMask q1.1 m1w m1w 3
  let q3 := qBuildGateMask q2.1 q1.2 q2.2 8
  let q4 := qBuildGateMask q3.1 q1.2 m1w 8
  let q5 := qBuildGateMask q4.1 m0w q2.2 8
  let q6 := qBuildLtVecBE q5.1 zeroW posW
  let q7 := qBuildLtVecBE q6.1 posW maxW
  let q8 := qBuildSubVecBE q7.1 posW oneW
  let q9 := qAddVecCInBE q8.1 posW oneW 0
  let q10 := qBuildEqVec q9.1 nextW q8.2
  let q11 := qBuildEqVec q10.1 nextW posW
  let q12 := qBuildEqVec q11.1 nextW q9.2
  let q13a := qBuildGateMask q12.1 1 q3.2 8
  let q13b := qBuildGateMask q13a.1 q13a.2 q6.2 8
  let q13 := qBuildGateMask q13b.1 q13b.2 q10.2 8
  let q14 := qBuildGateMask q13.1 q4.2 q11.2 8
  let q15a := qBuildGateMask q14.1 1 q5.2 8
  let q15b := qBuildGateMask q15a.1 q15a.2 q7.2 8
  let q15 := qBuildGateMask q15b.1 q15b.2 q12.2 8
  let q16 := qBuildGateMask q15.1 q13.2 q14.2 14
  let q17 := qBuildGateMask q16.1 q16.2 q15.2 14
  have hQ17Eq : q17 = qStepHeadCore qb posW maxW nextW zeroW oneW m0w m1w := rfl
  have h5S : q5.1.gates.length = qb.gates.length + 5 ∧ q5.1.nextWire = qb.nextWire + 5 ∧
      q1.2 < qb.nextWire + 5 ∧ q2.2 < qb.nextWire + 5 ∧ q3.2 < qb.nextWire + 5 ∧
      q4.2 < qb.nextWire + 5 ∧ q5.2 < qb.nextWire + 5 := by
    simp [q1, q2, q3, q4, q5, qBuildGateMask, qBuildGate]
  have h6G : q6.1.gates.length ≤ q5.1.gates.length + 6 * bw := by
    have h := qBuildLtVecBE_gates_len q5.1 zeroW posW; rw [hzl] at h; exact h
  have h6N : q6.1.nextWire ≤ q5.1.nextWire + 6 * bw ∧
      q6.2 < max 2 (q5.1.nextWire + 6 * bw) := by
    have h := qBuildLtVecBE_nextWire q5.1 zeroW posW; rw [hzl] at h; exact h
  have h7G : q7.1.gates.length ≤ q6.1.gates.length + 6 * bw := by
    have h := qBuildLtVecBE_gates_len q6.1 posW maxW; rw [hpl] at h; exact h
  have h7N : q7.1.nextWire ≤ q6.1.nextWire + 6 * bw ∧
      q7.2 < max 2 (q6.1.nextWire + 6 * bw) := by
    have h := qBuildLtVecBE_nextWire q6.1 posW maxW; rw [hpl] at h; exact h
  have h8G : q8.1.gates.length ≤ q7.1.gates.length + bw + 7 * bw ∧ q8.2.length = bw := by
    have h := qBuildSubVecBE_gates_len q7.1 posW oneW
    simp only [hpl, hol, min_self] at h; exact h
  have h8N : q8.1.nextWire ≤ q7.1.nextWire + bw + 7 * bw := by
    have h := qBuildSubVecBE_nextWire q7.1 posW oneW
    simp only [hpl, hol] at h; exact h.1
  have h9F := qbAddFold_stats q8.1 (posW.zip oneW).reverse 0
  have h9G : q9.1.gates.length = q8.1.gates.length + 7 * bw := by
    dsimp only [q9, qAddVecCInBE]
    rw [h9F.1, List.length_reverse, List.length_zip, hpl, hol, min_self]
  have h9N : q9.1.nextWire = q8.1.nextWire + 7 * bw := by
    dsimp only [q9, qAddVecCInBE]
    rw [h9F.2.1, List.length_reverse, List.length_zip, hpl, hol, min_self]
  have h9L : q9.2.length = bw := by
    dsimp only [q9, qAddVecCInBE]
    rw [List.length_reverse, h9F.2.2.2.1, List.length_reverse, List.length_zip, hpl, hol, min_self]
  have h8L : q8.2.length = bw := h8G.2
  have h10G : q10.1.gates.length ≤ q9.1.gates.length + 2 * bw := by
    have h := qBuildEqVec_gates_len q9.1 nextW q8.2; rw [hnl] at h; exact h
  have h10N : q10.1.nextWire = q9.1.nextWire + 2 * bw ∧
      q10.2 < max 2 (q9.1.nextWire + 2 * bw) := by
    have h := qBuildEqVec_nextWire q9.1 nextW q8.2; rw [hnl, h8L, min_self] at h; exact h
  have h11G : q11.1.gates.length ≤ q10.1.gates.length + 2 * bw := by
    have h := qBuildEqVec_gates_len q10.1 nextW posW; rw [hnl] at h; exact h
  have h11N : q11.1.nextWire = q10.1.nextWire + 2 * bw ∧
      q11.2 < max 2 (q10.1.nextWire + 2 * bw) := by
    have h := qBuildEqVec_nextWire q10.1 nextW posW; rw [hnl, hpl, min_self] at h; exact h
  have h12G : q12.1.gates.length ≤ q11.1.gates.length + 2 * bw := by
    have h := qBuildEqVec_gates_len q11.1 nextW q9.2; rw [hnl] at h; exact h
  have h12N : q12.1.nextWire = q11.1.nextWire + 2 * bw ∧
      q12.2 < max 2 (q11.1.nextWire + 2 * bw) := by
    have h := qBuildEqVec_nextWire q11.1 nextW q9.2; rw [hnl, h9L, min_self] at h; exact h
  have h1S := qBuildGateMask_stats qb m0w m0w 3
  have h2S := qBuildGateMask_stats q1.1 m1w m1w 3
  have h3S := qBuildGateMask_stats q2.1 q1.2 q2.2 8
  have h4S := qBuildGateMask_stats q3.1 q1.2 m1w 8
  have h2leW : 2 ≤ 2 ^ cfg.W := by linarith only [h32W]
  have hInW : q6.2 < 2 ^ cfg.W ∧ q7.2 < 2 ^ cfg.W ∧ q10.2 < 2 ^ cfg.W ∧
      q11.2 < 2 ^ cfg.W ∧ q12.2 < 2 ^ cfg.W ∧ q12.1.gates.length + 9 ≤ maxGates ∧
      q12.1.nextWire + 9 < 2 ^ cfg.W := by
    refine ⟨lt_of_lt_of_le h6N.2 (max_le h2leW (by linarith only [h5S.2.1, hnwW])),
      lt_of_lt_of_le h7N.2 (max_le h2leW (by linarith only [h5S.2.1, h6N.1, hnwW])),
      lt_of_lt_of_le h10N.2 (max_le h2leW
        (by linarith only [h5S.2.1, h6N.1, h7N.1, h8N, h9N, hnwW])),
      lt_of_lt_of_le h11N.2 (max_le h2leW
        (by linarith only [h5S.2.1, h6N.1, h7N.1, h8N, h9N, h10N.1, hnwW])),
      lt_of_lt_of_le h12N.2 (max_le h2leW
        (by linarith only [h5S.2.1, h6N.1, h7N.1, h8N, h9N, h10N.1, h11N.1, hnwW])),
      by linarith only [h5S.1, h6G, h7G, h8G.1, h9G, h10G, h11G, h12G, hngLt],
      by linarith only [h5S.2.1, h6N.1, h7N.1, h8N, h9N, h10N.1, h11N.1, h12N.1, hnwW]⟩
  let InArrs := fun (s : MiniState) =>
    ArrOk cfg s.mem posPtr posW ∧ ArrOk cfg s.mem maxPtr maxW ∧
    ArrOk cfg s.mem nextPtr nextW ∧ ArrOk cfg s.mem zeroPtr zeroW ∧ ArrOk cfg s.mem onePtr oneW
  have hInArrsPres : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a =>
      BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 26)) s s' →
      InArrs s → InArrs s' := fun hfr ⟨hp, hx, hn, hz, ho⟩ =>
    ⟨arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact hpd j (by rw [← hpl]; exact hj) hb
        · have := hpOrig.1; omega) hp,
      arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact hxd j (by rw [← hxl]; exact hj) hb
        · have := hxOrig.1; omega) hx,
      arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact hnd j (by rw [← hnl]; exact hj) hb
        · have := hnOrig.1; omega) hn,
      arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact hzd j (by rw [← hzl]; exact hj) hb
        · have := hzOrig.1; omega) hz,
      arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact hod j (by rw [← hol]; exact hj) hb
        · have := hoOrig.1; omega) ho⟩
  let St := fun (env0 : Fin 26 → ℕ) (qb0 : QCircuitBuilder) (Δ0 : ℕ)
      (ex : MiniState → Prop) (s : MiniState) =>
    MutFrameInv cfg Mut (builderMutOf baseL) dataBits witBits fp 26 s0 env0 vs cs Δ0 s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb0 ∧ ex s
  have hArgsEq : ∀ env0 : Fin 26 → ℕ,
      (∀ j : Fin 11, env0 ⟨j.1, by omega⟩ = baseL.getD j.1 0) →
      env0 0 = bPtr ∧ env0 1 = gatesPtr ∧ env0 2 = maxGates :=
    fun env0 heq => ⟨heq ⟨0, by decide⟩, heq ⟨1, by decide⟩, heq ⟨2, by decide⟩⟩
  have mkG : ∀ (env0 : Fin 26 → ℕ) (iOut : Fin 26) (w1E w2E : MiniExpr 26) (maskV : ℕ)
      (qb0 qb1 : QCircuitBuilder) (wOut Δ0 : ℕ) (ex : MiniState → Prop),
      env0 0 = bPtr → env0 1 = gatesPtr → env0 2 = maxGates →
      argsMemCost [.var 0, .var 1, .var 2, w1E, w2E, .const maskV] ≤ 48 →
      argsTimeCost [.var 0, .var 1, .var 2, w1E, w2E, .const maskV] ≤ 24 →
      (∀ mem, w1E.safe cfg witBits mem env0 ∧ w2E.safe cfg witBits mem env0 ∧
        w1E.eval cfg witBits mem env0 < 2 ^ cfg.W ∧
        w2E.eval cfg witBits mem env0 < 2 ^ cfg.W) →
      (∀ s s', MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨
          (fp ≤ a ∧ a < fp + 26)) s s' → ex s → ex s') →
      maskV < 16 → qb0.gates.length + 1 ≤ maxGates → qb0.nextWire + 1 < 2 ^ cfg.W →
      Δ0 + 420 ≤ qbStepHeadBodyMem bw →
      (∀ mem, qBuildGateMask qb0 (w1E.eval cfg witBits mem env0)
        (w2E.eval cfg witBits mem env0) maskV = (qb1, wOut)) →
      MiniStateOk lib (qbStepCall6 qbGateOff iOut.1 w1E w2E (.const maskV)) cfg dataBits witBits
        (St env0 qb0 Δ0 ex) (St (Function.update env0 iOut wOut) qb1 (Δ0 + 410) ex) 220 := by
    intro env0 iOut w1E w2E maskV qb0 qb1 wOut Δ0 ex hb0 hg0 hm0 ham hat hws hexp hmk hng hnw
      hBud hRes
    exact qb_callGate hGate (iOut := iOut) (bReg := 0) (gReg := 1) (mReg := 2)
      (w1E := w1E) (w2E := w2E) (maskE := .const maskV) (envOf := readEnv fp 26) (Δ := Δ0)
      ham hat
      (fun s ⟨hfL, hbmL, _⟩ => by
        refine ⟨qb0, ?_⟩
        rw [miniFrameOk_readEnv_eq hfL.1]
        have hml := hfL.2.2; dsimp only [qbStepHeadBodyMem] at hs0Max hBud
        have hw := hws s.mem
        dsimp only; rw [hb0, hg0, hm0]
        exact ⟨hfL, hw.1, hw.2.1, lt_trans hmk h16W, hw.2.2.1, hw.2.2.2, hmk, hbmL, hng, hnw,
          hBM_mut, by linarith only [hml, hs0Max, hBud]⟩)
      (fun s s' qbL ⟨hfL, hbmL, hexL⟩ hbmQ hf' hfr hbm' => by
        rw [miniFrameOk_readEnv_eq hfL.1] at hbmQ hf' hfr hbm'
        rw [hb0, hg0, hm0] at hbmQ hfr hbm'
        have hqbEq := builderMemOk_unique hbmQ hbmL; subst hqbEq
        have hNw := congrArg Prod.snd (hRes s.mem)
        simp only [qBuildGateMask, qBuildGate] at hNw
        change MutFrameInv cfg Mut (builderMutOf baseL) dataBits witBits fp 26 s0
          (Function.update env0 iOut qbL.nextWire) vs cs (Δ0 + 410) s' at hf'
        rw [hNw] at hf'
        change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
          (qBuildGateMask qbL (w1E.eval cfg witBits s.mem env0)
            (w2E.eval cfg witBits s.mem env0) maskV).1 at hbm'
        rw [hRes s.mem] at hbm'
        exact ⟨⟨hf'.1, hf'.2.1, by linarith only [hf'.2.2]⟩, hbm', hexp s s' hfr hexL⟩)
  let e0 : Fin 26 → ℕ := fun j => baseL.getD j.1 0
  let e1 := Function.update e0 11 q1.2
  let e2 := Function.update e1 12 q2.2
  let e3 := Function.update e2 13 q3.2
  let e4 := Function.update e3 14 q4.2
  let e5 := Function.update e4 15 q5.2
  have hG1 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e0 11 (.var 6) (.var 6) 3 qb q1.1 q1.2 0 InArrs rfl rfl rfl
    (by decide) (by decide)
    (fun _ => ⟨trivial, trivial, hm0W, hm0W⟩) (fun _ _ hfr h => hInArrsPres hfr h) (by decide)
    (by omega) (by omega) (by dsimp only [qbStepHeadBodyMem]; linarith only) (fun _ => rfl)
  have hG2 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e1 12 (.var 7) (.var 7) 3 q1.1 q2.1 q2.2 410 InArrs rfl rfl rfl
    (by decide) (by decide)
    (fun _ => ⟨trivial, trivial, hm1W, hm1W⟩) (fun _ _ hfr h => hInArrsPres hfr h) (by decide)
    (by linarith only [h1S.1, hngLt])
    (by linarith only [h1S.2.1, hnwW])
    (by dsimp only [qbStepHeadBodyMem]; linarith only) (fun _ => rfl)
  have hG3 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e2 13 (.var 11) (.var 12) 8 q2.1 q3.1 q3.2 820 InArrs rfl rfl rfl
    (by decide) (by decide)
    (fun _ => ⟨trivial, trivial, by change q1.2 < 2 ^ cfg.W; linarith only [h1S.2.2, hnwW],
      by change q2.2 < 2 ^ cfg.W; linarith only [h1S.2.1, h2S.2.2, hnwW]⟩)
    (fun _ _ hfr h => hInArrsPres hfr h)
    (by decide) (by linarith only [h1S.1, h2S.1, hngLt])
    (by linarith only [h1S.2.1, h2S.2.1, hnwW])
    (by dsimp only [qbStepHeadBodyMem]; linarith only) (fun _ => rfl)
  have hG4 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e3 14 (.var 11) (.var 7) 8 q3.1 q4.1 q4.2 1230 InArrs rfl rfl rfl
    (by decide) (by decide)
    (fun _ => ⟨trivial, trivial, by change q1.2 < 2 ^ cfg.W; linarith only [h1S.2.2, hnwW], hm1W⟩)
    (fun _ _ hfr h => hInArrsPres hfr h)
    (by decide) (by linarith only [h1S.1, h2S.1, h3S.1, hngLt])
    (by linarith only [h1S.2.1, h2S.2.1, h3S.2.1, hnwW])
    (by dsimp only [qbStepHeadBodyMem]; linarith only) (fun _ => rfl)
  have hG5 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e4 15 (.var 6) (.var 12) 8 q4.1 q5.1 q5.2 1640 InArrs rfl rfl rfl
    (by decide) (by decide)
    (fun _ => ⟨trivial, trivial, hm0W,
      show q2.2 < 2 ^ cfg.W by linarith only [h1S.2.1, h2S.2.2, hnwW]⟩)
    (fun _ _ hfr h => hInArrsPres hfr h)
    (by decide) (by linarith only [h1S.1, h2S.1, h3S.1, h4S.1, hngLt])
    (by linarith only [h1S.2.1, h2S.2.1, h3S.2.1, h4S.2.1, hnwW])
    (by dsimp only [qbStepHeadBodyMem]; linarith only) (fun _ => rfl)
  let e6 := Function.update e5 16 q6.2
  let e7 := Function.update e6 17 q7.2
  have mkLt : ∀ (env0 : Fin 26 → ℕ) (iOut xR yR : Fin 26) (qb0 qb1 : QCircuitBuilder)
      (wOut Δ0 : ℕ) (xs ys : List ℕ),
      env0 0 = bPtr → env0 1 = gatesPtr → env0 2 = maxGates → env0 8 = bw →
      xs.length = bw → ys.length = bw →
      (∀ s, InArrs s → ArrOk cfg s.mem (env0 xR) xs ∧ ArrOk cfg s.mem (env0 yR) ys) →
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (env0 xR + j)) →
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (env0 yR + j)) →
      qb0.gates.length + 6 * bw ≤ maxGates → qb0.nextWire + 6 * bw < 2 ^ cfg.W →
      Δ0 + bw * 2600 + 380 ≤ qbStepHeadBodyMem bw →
      qBuildLtVecBE qb0 xs ys = (qb1, wOut) →
      MiniStateOk lib (qbStepCall6 qbLtOff iOut.1 (.var xR) (.var yR) (.var 8))
        cfg dataBits witBits (St env0 qb0 Δ0 InArrs)
        (St (Function.update env0 iOut wOut) qb1 (Δ0 + bw * 2600 + 370) InArrs)
        (bw * 1400 + 1520) := by
    intro env0 iOut xR yR qb0 qb1 wOut Δ0 xs ys hb0 hg0 hm0 h8l hxl hyl hxyA hxd hyd hng hnw
      hBud hRes
    exact qb_callLtVecBE hLt (iOut := iOut) (bReg := 0) (gReg := 1) (mReg := 2)
      (xsE := .var xR) (ysE := .var yR) (nE := .var 8) (envOf := readEnv fp 26) (Δ := Δ0)
      (maxLen := bw)
      (by simp [argsMemCost, MiniExpr.memCost])
      (by simp [argsTimeCost, MiniExpr.timeCost])
      (fun s ⟨hfL, hbmL, hiaL⟩ => by
        refine ⟨qb0, xs, ys, ?_⟩
        rw [miniFrameOk_readEnv_eq hfL.1]
        have hml := hfL.2.2; dsimp only [qbStepHeadBodyMem] at hs0Max hBud
        have hxy := hxyA s hiaL
        have hEx : (MiniExpr.var xR : MiniExpr 26).eval cfg witBits s.mem env0 = env0 xR := by
          rfl
        have hEy : (MiniExpr.var yR : MiniExpr 26).eval cfg witBits s.mem env0 = env0 yR := by
          rfl
        have hE8 : (MiniExpr.var 8 : MiniExpr 26).eval cfg witBits s.mem env0 = env0 8 := rfl
        dsimp only; rw [hb0, hg0, hm0, hE8, h8l, hEx, hEy]
        exact ⟨hfL, trivial, trivial, trivial, le_rfl, hxl, hyl, hxy.1, hxy.2, hxd, hyd, hbmL,
          hng, hnw, hBM_mut, by linarith only [hml, hs0Max, hBud]⟩)
      (fun s s' qbL xsL ysL ⟨hfL, hbmL, hiaL⟩ hxlL hylL hxaQ hyaQ hbmQ hf' hfr hbm' => by
        rw [miniFrameOk_readEnv_eq hfL.1] at hxlL hylL hxaQ hyaQ hbmQ hf' hfr hbm'
        rw [hb0, hg0, hm0] at hfr hbm' hbmQ
        have hEx : (MiniExpr.var xR : MiniExpr 26).eval cfg witBits s.mem env0 = env0 xR := by
          rfl
        have hEy : (MiniExpr.var yR : MiniExpr 26).eval cfg witBits s.mem env0 = env0 yR := by
          rfl
        have hE8 : (MiniExpr.var 8 : MiniExpr 26).eval cfg witBits s.mem env0 = env0 8 := rfl
        rw [hEx] at hxaQ; rw [hEy] at hyaQ; rw [hE8, h8l] at hxlL hylL
        have hxy := hxyA s hiaL
        have hqbEq : qbL = qb0 := builderMemOk_unique hbmQ hbmL
        have hxEq : xsL = xs := List.ext_getElem (hxlL.trans hxl.symm) fun j hj1 hj2 =>
          (hxaQ.2.2 j hj1).2.1.symm.trans (hxy.1.2.2 j hj2).2.1
        have hyEq : ysL = ys := List.ext_getElem (hylL.trans hyl.symm) fun j hj1 hj2 =>
          (hyaQ.2.2 j hj1).2.1.symm.trans (hxy.2.2.2 j hj2).2.1
        subst hqbEq hxEq hyEq
        change MutFrameInv cfg Mut (builderMutOf baseL) dataBits witBits fp 26 s0
          (Function.update env0 iOut (qBuildLtVecBE qbL xsL ysL).2) vs cs
          (Δ0 + bw * 2600 + 370) s' at hf'
        change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
          (qBuildLtVecBE qbL xsL ysL).1 at hbm'
        rw [hRes] at hf' hbm'
        exact ⟨⟨hf'.1, hf'.2.1, by linarith only [hf'.2.2]⟩, hbm', hInArrsPres hfr hiaL⟩)
  have hV1 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkLt e5 16 9 3 q5.1 q6.1 q6.2 2050 zeroW posW rfl rfl rfl rfl hzl hpl
    (fun s h => ⟨h.2.2.2.1, h.1⟩) hzd hpd (by linarith only [h5S.1, hngLt])
    (by linarith only [h5S.2.1, hnwW]) (by dsimp only [qbStepHeadBodyMem]; linarith only) rfl
  have hV2 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkLt e6 17 3 4 q6.1 q7.1 q7.2 (bw * 2600 + 2420) posW maxW rfl rfl rfl rfl hpl hxl
    (fun s h => ⟨h.1, h.2.1⟩) hpd hxd (by linarith only [h5S.1, h6G, hngLt])
    (by linarith only [h5S.2.1, h6N.1, hnwW])
    (by dsimp only [qbStepHeadBodyMem]; linarith only) rfl
  have hV3 : MiniStateOk lib (qbStepCall6 qbSubOff 18 (.var 3) (.var 10) (.var 8))
      cfg dataBits witBits (St e7 q7.1 (bw * 5200 + 2790) InArrs)
      (fun s => ∃ pM1Ptr, s0.mem.length ≤ pM1Ptr ∧
        St (Function.update e7 18 pM1Ptr) q8.1 (bw * 8800 + 3550)
          (fun s => InArrs s ∧ ArrOk cfg s.mem pM1Ptr q8.2) s) (bw * 2000 + 2230) :=
    qb_callSubVec hSub (iOut := 18) (bReg := 0) (gReg := 1) (mReg := 2)
      (xsE := .var 3) (ysE := .var 10) (nE := .var 8)
      (envOf := readEnv fp 26) (Δ := bw * 5200 + 2790) (maxLen := bw)
      (by decide) (by decide)
      (fun s ⟨hfL, hbmL, hiaL⟩ => by
        refine ⟨q7.1, posW, oneW, ?_⟩
        rw [miniFrameOk_readEnv_eq hfL.1]
        have hml := hfL.2.2; dsimp only [qbStepHeadBodyMem] at hs0Max
        exact ⟨hfL, trivial, trivial, trivial, le_rfl, hpl, hol, hiaL.1, hiaL.2.2.2.2,
          hpd, hod, hbmL,
          show q7.1.gates.length + 8 * bw ≤ maxGates by linarith only [h5S.1, h6G, h7G, hngLt],
          show q7.1.nextWire + 8 * bw < 2 ^ cfg.W by linarith only [h5S.2.1, h6N.1, h7N.1, hnwW],
          hBM_mut,
          by linarith only [hml, hs0Max]⟩)
      (fun s s' outPtr qbL xsL ysL ⟨hfL, hbmL, hiaL⟩ hxlL hylL hxaQ hyaQ hbmQ
          hf' hfr ho harr' hbm' => by
        rw [miniFrameOk_readEnv_eq hfL.1] at hxlL hylL hxaQ hyaQ hbmQ hf' hfr hbm'
        have hqbEq : qbL = q7.1 := builderMemOk_unique hbmQ hbmL
        have hxEq : xsL = posW := List.ext_getElem (hxlL.trans hpl.symm) fun j hj1 hj2 =>
          (hxaQ.2.2 j hj1).2.1.symm.trans (hiaL.1.2.2 j hj2).2.1
        have hyEq : ysL = oneW := List.ext_getElem (hylL.trans hol.symm) fun j hj1 hj2 =>
          (hyaQ.2.2 j hj1).2.1.symm.trans (hiaL.2.2.2.2.2.2 j hj2).2.1
        subst hqbEq hxEq hyEq
        have hExp : bw * 5200 + 2790 + bw * 3600 + 760 = bw * 8800 + 3550 := by ring
        refine ⟨outPtr, le_trans hfL.2.1.1 ho,
          ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩, hbm',
            hInArrsPres hfr hiaL, harr'⟩⟩)
  have hAfterV3 : ∀ pM1Ptr : ℕ, s0.mem.length ≤ pM1Ptr →
      MiniStateOk lib
        (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 3, .var 10, .var 8,
                .const 0] : List (MiniExpr 26)))
              (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 19)))
          (seqMini (qbStepCall6 qbEqVecOff 20 (.var 5) (.var 18) (.var 8))
            (seqMini (qbStepCall6 qbEqVecOff 21 (.var 5) (.var 3) (.var 8))
              (seqMini (qbStepCall6 qbEqVecOff 22 (.var 5) (.var 19) (.var 8))
                (seqMini (qbStepAnd3 qbGateOff 23 13 16 20)
                  (seqMini (qbStepCall6 qbGateOff 24 (.var 14) (.var 21) (.const 8))
                    (seqMini (qbStepAnd3 qbGateOff 25 15 17 22)
                      (seqMini (qbStepCall6 qbGateOff 23 (.var 23) (.var 24) (.const 14))
                        (seqMini (qbStepCall6 qbGateOff 25 (.var 23) (.var 25) (.const 14))
                          (seqMini ((MiniExpr.var 25 : MiniExpr 26).compile 0)
                            freeFrameProg))))))))))
        cfg dataBits witBits
        (St (Function.update e7 18 pM1Ptr) q8.1 (bw * 8800 + 3550)
          (fun s => InArrs s ∧ ArrOk cfg s.mem pM1Ptr q8.2))
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf baseL a ∨ (fp ≤ a ∧ a < fp + 26)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem baseL ∧
          QBStepHeadPost cfg orig.mem baseL s'.mem res)
        (bw * 3450 + 6380) := by
    intro pM1Ptr hpM1S0
    let e8 := Function.update e7 18 pM1Ptr
    let ArrM1 := fun (s : MiniState) => InArrs s ∧ ArrOk cfg s.mem pM1Ptr q8.2
    have hArrM1Pres : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a =>
        BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 26)) s s' →
        ArrM1 s → ArrM1 s' := fun hfr ⟨hia, hm1⟩ =>
      ⟨hInArrsPres hfr hia, arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact absurd (builderMemOk_mut_lt hqb0 hb) (by omega)
        · omega) hm1⟩
    have hV4 : MiniStateOk lib
        (seqMini (compileArgs 0
            ([.var 0, .var 1, .var 2, .var 3, .var 10, .var 8,
              .const 0] : List (MiniExpr 26)))
          (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 19))) cfg dataBits witBits
        (St e8 q8.1 (bw * 8800 + 3550) ArrM1)
        (fun s => ∃ pP1Ptr, s0.mem.length ≤ pP1Ptr ∧
          St (Function.update e8 19 pP1Ptr) q9.1 (bw * 11850 + 3940)
            (fun s => ArrM1 s ∧ ArrOk cfg s.mem pP1Ptr q9.2) s) (bw * 1650 + 1780) :=
      qb_callAddVecCIn hAdd (iOut := 19) (bReg := 0) (gReg := 1) (mReg := 2)
        (xsE := .var 3) (ysE := .var 10) (nE := .var 8) (cInE := .const 0)
        (envOf := readEnv fp 26) (Δ := bw * 8800 + 3550) (maxLen := bw)
        (by decide) (by decide)
        (fun s ⟨hfL, hbmL, hiaL, _⟩ => by
          refine ⟨q8.1, posW, oneW, ?_⟩
          rw [miniFrameOk_readEnv_eq hfL.1]
          have hml := hfL.2.2; dsimp only [qbStepHeadBodyMem] at hs0Max
          exact ⟨hfL, trivial, trivial, trivial, h0W, le_rfl, h0W, hpl, hol,
            hiaL.1, hiaL.2.2.2.2, hpd, hod, hbmL,
            show q8.1.gates.length + 7 * bw ≤ maxGates by
              linarith only [h5S.1, h6G, h7G, h8G.1, hngLt],
            show q8.1.nextWire + 7 * bw < 2 ^ cfg.W by
              linarith only [h5S.2.1, h6N.1, h7N.1, h8N, hnwW], hBM_mut,
            by linarith only [hml, hs0Max]⟩)
        (fun s s' outPtr qbL xsL ysL ⟨hfL, hbmL, hiaL, hm1L⟩ hxlL hylL hxaQ hyaQ hbmQ
            hf' hfr ho harr' hbm' => by
          rw [miniFrameOk_readEnv_eq hfL.1] at hxlL hylL hxaQ hyaQ hbmQ hf' hfr hbm'
          have hqbEq : qbL = q8.1 := builderMemOk_unique hbmQ hbmL
          have hxEq : xsL = posW := List.ext_getElem (hxlL.trans hpl.symm) fun j hj1 hj2 =>
            (hxaQ.2.2 j hj1).2.1.symm.trans (hiaL.1.2.2 j hj2).2.1
          have hyEq : ysL = oneW := List.ext_getElem (hylL.trans hol.symm) fun j hj1 hj2 =>
            (hyaQ.2.2 j hj1).2.1.symm.trans (hiaL.2.2.2.2.2.2 j hj2).2.1
          subst hqbEq hxEq hyEq
          dsimp only [MiniExpr.eval] at harr' hbm'
          have hExp : bw * 8800 + 3550 + bw * 3050 + 390 = bw * 11850 + 3940 := by ring
          refine ⟨outPtr, le_trans hfL.2.1.1 ho,
            ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩, hbm',
              hArrM1Pres hfr ⟨hiaL, hm1L⟩, harr'⟩⟩)
    have hAfterV4 : ∀ pP1Ptr : ℕ, s0.mem.length ≤ pP1Ptr →
        MiniStateOk lib
          (seqMini (qbStepCall6 qbEqVecOff 20 (.var 5) (.var 18) (.var 8))
            (seqMini (qbStepCall6 qbEqVecOff 21 (.var 5) (.var 3) (.var 8))
              (seqMini (qbStepCall6 qbEqVecOff 22 (.var 5) (.var 19) (.var 8))
                (seqMini (qbStepAnd3 qbGateOff 23 13 16 20)
                  (seqMini (qbStepCall6 qbGateOff 24 (.var 14) (.var 21) (.const 8))
                    (seqMini (qbStepAnd3 qbGateOff 25 15 17 22)
                      (seqMini (qbStepCall6 qbGateOff 23 (.var 23) (.var 24) (.const 14))
                        (seqMini (qbStepCall6 qbGateOff 25 (.var 23) (.var 25) (.const 14))
                          (seqMini ((MiniExpr.var 25 : MiniExpr 26).compile 0)
                            freeFrameProg)))))))))
          cfg dataBits witBits
          (St (Function.update e8 19 pP1Ptr) q9.1 (bw * 11850 + 3940)
            (fun s => ArrM1 s ∧ ArrOk cfg s.mem pP1Ptr q9.2))
          (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
            MemFrame cfg.M (fun a => builderMutOf baseL a ∨ (fp ≤ a ∧ a < fp + 26)) s0 s' ∧
            s'.mem.length ≤ s0.mem.length + bodyMem baseL ∧
            QBStepHeadPost cfg orig.mem baseL s'.mem res)
          (bw * 1800 + 4596) := by
      intro pP1Ptr hpP1S0
      let e9 := Function.update e8 19 pP1Ptr
      let ArrP1 := fun (s : MiniState) => ArrM1 s ∧ ArrOk cfg s.mem pP1Ptr q9.2
      have hArrP1Pres : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a =>
          BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 26)) s s' →
          ArrP1 s → ArrP1 s' := fun hfr ⟨hm1, hp1⟩ =>
        ⟨hArrM1Pres hfr hm1, arrOk_frameDisj hfr (fun j hj => by
          rintro (hb | hf_)
          · exact absurd (builderMemOk_mut_lt hqb0 hb) (by omega)
          · omega) hp1⟩
      have mkEq : ∀ (env0 : Fin 26 → ℕ) (iOut yR : Fin 26) (qb0 qb1 : QCircuitBuilder)
          (wOut Δ0 : ℕ) (ys : List ℕ) (ex : MiniState → Prop),
          env0 0 = bPtr → env0 1 = gatesPtr → env0 2 = maxGates → env0 5 = nextPtr →
          env0 8 = bw → ys.length = bw →
          (∀ s, ex s → ArrOk cfg s.mem nextPtr nextW ∧ ArrOk cfg s.mem (env0 yR) ys) →
          (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (env0 yR + j)) →
          (∀ s s', MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨
              (fp ≤ a ∧ a < fp + 26)) s s' → ex s → ex s') →
          qb0.gates.length + 2 * bw ≤ maxGates → qb0.nextWire + 2 * bw < 2 ^ cfg.W →
          Δ0 + bw * 1050 + 670 ≤ qbStepHeadBodyMem bw →
          qBuildEqVec qb0 nextW ys = (qb1, wOut) →
          MiniStateOk lib (qbStepCall6 qbEqVecOff iOut.1 (.var 5) (.var yR) (.var 8))
            cfg dataBits witBits (St env0 qb0 Δ0 ex)
            (St (Function.update env0 iOut wOut) qb1 (Δ0 + bw * 1050 + 660) ex)
            (bw * 600 + 870) := by
        intro env0 iOut yR qb0 qb1 wOut Δ0 ys ex hb0 hg0 hm0 h5l h8l hyl hxyA hyd hexp hng hnw
          hBud hRes
        exact qb_callEqVec hEq (iOut := iOut) (bReg := 0) (gReg := 1) (mReg := 2)
          (xsE := .var 5) (ysE := .var yR) (nE := .var 8)
          (envOf := readEnv fp 26) (Δ := Δ0) (maxLen := bw)
          (by simp [argsMemCost, MiniExpr.memCost])
          (by simp [argsTimeCost, MiniExpr.timeCost])
          (fun s ⟨hfL, hbmL, hexL⟩ => by
            refine ⟨qb0, nextW, ys, ?_⟩
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2; dsimp only [qbStepHeadBodyMem] at hs0Max hBud
            have hxy := hxyA s hexL
            dsimp only [MiniExpr.eval]; rw [hb0, hg0, hm0, h5l, h8l]
            exact ⟨hfL, trivial, trivial, trivial, le_rfl, hnl, hyl, hxy.1, hxy.2, hnd, hyd,
              hbmL, hng, hnw, hBM_mut, by linarith only [hml, hs0Max, hBud]⟩)
          (fun s s' qbL xsL ysL ⟨hfL, hbmL, hexL⟩ hxlL hylL hxaQ hyaQ hbmQ hf' hfr hbm' => by
            rw [miniFrameOk_readEnv_eq hfL.1] at hxlL hylL hxaQ hyaQ hbmQ hf' hfr hbm'
            rw [hb0, hg0, hm0] at hbmQ hfr hbm'
            dsimp only [MiniExpr.eval] at hxaQ hyaQ hxlL hylL
            rw [h5l] at hxaQ; rw [h8l] at hxlL hylL
            have hxy := hxyA s hexL
            have hqbEq : qbL = qb0 := builderMemOk_unique hbmQ hbmL
            have hxEq : xsL = nextW := List.ext_getElem (hxlL.trans hnl.symm) fun j hj1 hj2 =>
              (hxaQ.2.2 j hj1).2.1.symm.trans (hxy.1.2.2 j hj2).2.1
            have hyEq : ysL = ys := List.ext_getElem (hylL.trans hyl.symm) fun j hj1 hj2 =>
              (hyaQ.2.2 j hj1).2.1.symm.trans (hxy.2.2.2 j hj2).2.1
            subst hqbEq hxEq hyEq
            change MutFrameInv cfg Mut (builderMutOf baseL) dataBits witBits fp 26 s0
              (Function.update env0 iOut (qBuildEqVec qbL xsL ysL).2) vs cs
              (Δ0 + bw * 1050 + 660) s' at hf'
            change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
              (qBuildEqVec qbL xsL ysL).1 at hbm'
            rw [hRes] at hf' hbm'
            exact ⟨⟨hf'.1, hf'.2.1, by linarith only [hf'.2.2]⟩, hbm', hexp s s' hfr hexL⟩)
      let e10 := Function.update e9 20 q10.2
      let e11 := Function.update e10 21 q11.2
      let e12 := Function.update e11 22 q12.2
      have hV5 : MiniStateOk _ _ _ _ _ _ _ _ :=
        mkEq e9 20 18 q9.1 q10.1 q10.2 (bw * 11850 + 3940) q8.2 ArrP1 rfl rfl rfl rfl
        rfl h8G.2 (fun s h => ⟨h.1.1.2.2.1, h.1.2⟩)
        (fun j _ hb => by
          rw [show e9 18 = pM1Ptr from rfl] at hb
          exact absurd (builderMemOk_mut_lt hqb0 hb) (by omega))
        (fun _ _ hfr h => hArrP1Pres hfr h)
        (by linarith only [h5S.1, h6G, h7G, h8G.1, h9G, hngLt])
        (by linarith only [h5S.2.1, h6N.1, h7N.1, h8N, h9N, hnwW])
        (by dsimp only [qbStepHeadBodyMem]; linarith only) rfl
      have hV6 : MiniStateOk _ _ _ _ _ _ _ _ :=
        mkEq e10 21 3 q10.1 q11.1 q11.2 (bw * 12900 + 4600) posW ArrP1 rfl rfl rfl rfl
        rfl hpl (fun s h => ⟨h.1.1.2.2.1, h.1.1.1⟩) hpd
        (fun _ _ hfr h => hArrP1Pres hfr h)
        (by linarith only [h5S.1, h6G, h7G, h8G.1, h9G, h10G, hngLt])
        (by linarith only [h5S.2.1, h6N.1, h7N.1, h8N, h9N, h10N.1, hnwW])
        (by dsimp only [qbStepHeadBodyMem]; linarith only) rfl
      have hV7 : MiniStateOk _ _ _ _ _ _ _ _ :=
        mkEq e11 22 19 q11.1 q12.1 q12.2 (bw * 13950 + 5260) q9.2 ArrP1
        rfl rfl rfl rfl rfl h9L (fun s h => ⟨h.1.1.2.2.1, h.2⟩)
        (fun j _ hb => by
          rw [show e11 19 = pP1Ptr from rfl] at hb
          exact absurd (builderMemOk_mut_lt hqb0 hb) (by omega))
        (fun _ _ hfr h => hArrP1Pres hfr h)
        (by linarith only [h5S.1, h6G, h7G, h8G.1, h9G, h10G, h11G, hngLt])
        (by linarith only [h5S.2.1, h6N.1, h7N.1, h8N, h9N, h10N.1, h11N.1, hnwW])
        (by dsimp only [qbStepHeadBodyMem]; linarith only) rfl
      let e13 := Function.update e12 23 q13a.2
      let e14 := Function.update e13 23 q13b.2
      let e15 := Function.update e14 23 q13.2
      let e16 := Function.update e15 24 q14.2
      let e17 := Function.update e16 25 q15a.2
      let e18 := Function.update e17 25 q15b.2
      let e19 := Function.update e18 25 q15.2
      let e20 := Function.update e19 23 q16.2
      let e21 := Function.update e20 25 q17.2
      have h12G9 := hInW.2.2.2.2.2.1; have h12N9 := hInW.2.2.2.2.2.2
      have hq3W : q3.2 < 2 ^ cfg.W := by linarith only [h5S.2.2.2.2.1, hnwW]
      have hq4W : q4.2 < 2 ^ cfg.W := by linarith only [h5S.2.2.2.2.2.1, hnwW]
      have hq5W : q5.2 < 2 ^ cfg.W := by linarith only [h5S.2.2.2.2.2.2, hnwW]
      have hRet : MiniStateOk lib
          (seqMini ((MiniExpr.var 25 : MiniExpr 26).compile 0) freeFrameProg)
          cfg dataBits witBits (St e21 q17.1 (bw * 15000 + 9610) (fun _ => True))
          (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
            MemFrame cfg.M (fun a => builderMutOf baseL a ∨ (fp ≤ a ∧ a < fp + 26)) s0 s' ∧
            s'.mem.length ≤ s0.mem.length + bodyMem baseL ∧
            QBStepHeadPost cfg orig.mem baseL s'.mem res) 6 := by
        intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' hst hcont'
        have hR : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
          mutStateOk_returnExpr_shrink (lib := lib) (fun _ h => h) hMutB
          (P := St e21 q17.1 (bw * 15000 + 9610) (fun _ => True))
          (e := (.var 25 : MiniExpr 26)) (envOf := readEnv fp 26)
          (Δ := bw * 15000 + 9610)
          (PostMem := fun _ a m' r' => QBStepHeadPost cfg orig.mem a m' r') (args := baseL)
          (fun s ⟨hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbStepHeadBodyMem] at hs0Max
            have hmc : (MiniExpr.var 25 : MiniExpr 26).memCost = 8 := rfl
            exact ⟨hf, trivial, by rw [hmc]; linarith only [this, hs0Max]⟩)
          (fun s s' ⟨hf, hbm, _⟩ _ hfrSelf _ => by
            have hev : (MiniExpr.var 25 : MiniExpr 26).eval cfg witBits s.mem (readEnv fp 26 s) =
                q17.2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            rw [hev]
            refine ⟨bPtr, gatesPtr, maxGates, posPtr, maxPtr, nextPtr, m0w, m1w, bw, zeroPtr,
              onePtr, q17.2, rfl, rfl, fun qb1 p1 x1 n1 z1 o1 hpl1 hxl1 hnl1 hzl1 hol1
                hp1 hx1 hn1 hz1 ho1 hqb1 => ?_⟩
            have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
            have hpEq : p1 = posW := List.ext_getElem (hpl1.trans hpl.symm) fun j hj1 hj2 =>
              (hp1.2.2 j hj1).2.1.symm.trans (hpOrig.2.2 j hj2).2.1
            have hxEq : x1 = maxW := List.ext_getElem (hxl1.trans hxl.symm) fun j hj1 hj2 =>
              (hx1.2.2 j hj1).2.1.symm.trans (hxOrig.2.2 j hj2).2.1
            have hnEq : n1 = nextW := List.ext_getElem (hnl1.trans hnl.symm) fun j hj1 hj2 =>
              (hn1.2.2 j hj1).2.1.symm.trans (hnOrig.2.2 j hj2).2.1
            have hzEq : z1 = zeroW := List.ext_getElem (hzl1.trans hzl.symm) fun j hj1 hj2 =>
              (hz1.2.2 j hj1).2.1.symm.trans (hzOrig.2.2 j hj2).2.1
            have hoEq : o1 = oneW := List.ext_getElem (hol1.trans hol.symm) fun j hj1 hj2 =>
              (ho1.2.2 j hj1).2.1.symm.trans (hoOrig.2.2 j hj2).2.1
            subst hqbEq hpEq hxEq hnEq hzEq hoEq
            rw [← hQ17Eq]
            exact ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
        refine (miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
          (by decide) hR) he' hc' hrel' hlen' hpc' hst hcont'
        have hmc : (MiniExpr.var 25 : MiniExpr 26).memCost = 8 := rfl
        have hBM : bodyMem baseL = qbStepHeadBodyMem bw := rfl
        exact ⟨res, hok, hfr,
          by rw [hBM]; dsimp only [qbStepHeadBodyMem]; linarith only [hml, hmc], hpost⟩
      have hV7' : MiniStateOk lib (qbStepCall6 qbEqVecOff 22 (.var 5) (.var 19) (.var 8))
          cfg dataBits witBits (St e11 q11.1 (bw * 13950 + 5260) ArrP1)
          (St e12 q12.1 (bw * 15000 + 5920) (fun _ => True)) (bw * 600 + 870) :=
        miniStateOk_mono (fun _ h => h)
          (fun _ h => ⟨⟨h.1.1, h.1.2.1, by linarith only [h.1.2.2]⟩, h.2.1, trivial⟩)
          le_rfl hV7
      have hV6' : MiniStateOk lib (qbStepCall6 qbEqVecOff 21 (.var 5) (.var 3) (.var 8))
          cfg dataBits witBits (St e10 q10.1 (bw * 12900 + 4600) ArrP1)
          (St e11 q11.1 (bw * 13950 + 5260) ArrP1) (bw * 600 + 870) :=
        miniStateOk_mono (fun _ h => h)
          (fun _ h => ⟨⟨h.1.1, h.1.2.1, by linarith only [h.1.2.2]⟩, h.2.1, h.2.2⟩) le_rfl hV6
      have hV5' : MiniStateOk lib (qbStepCall6 qbEqVecOff 20 (.var 5) (.var 18) (.var 8))
          cfg dataBits witBits (St e9 q9.1 (bw * 11850 + 3940) ArrP1)
          (St e10 q10.1 (bw * 12900 + 4600) ArrP1) (bw * 600 + 870) :=
        miniStateOk_mono (fun _ h => h)
          (fun _ h => ⟨⟨h.1.1, h.1.2.1, by linarith only [h.1.2.2]⟩, h.2.1, h.2.2⟩) le_rfl hV5
      have hGates : MiniStateOk lib _ cfg dataBits witBits _ _ 1986 :=
        qbStepHead_gates St e12 q12.1 q3.2 q4.2 q5.2 q6.2 q7.2 q10.2 q11.2 q12.2 _
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          ⟨h1W, hq3W, hq4W, hq5W, hInW.1, hInW.2.1, hInW.2.2.1, hInW.2.2.2.1,
            hInW.2.2.2.2.1⟩ h12G9 h12N9 mkG hRet
      intro code_ hxt_
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only)
        (miniStateOk_seq hV5' (miniStateOk_seq hV6' (miniStateOk_seq hV7' hGates)))) hxt_
    intro code_ hxt_
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only)
      (miniStateOk_seq hV4 fun {c2} he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2
        ⟨pP1Ptr, hP1S0, hSt⟩ hcont2 =>
        hAfterV4 pP1Ptr hP1S0 he2 hc2 hr2 hl2 hp2 hSt hcont2)) hxt_
  have hV2' : MiniStateOk lib (qbStepCall6 qbLtOff 17 (.var 3) (.var 4) (.var 8))
      cfg dataBits witBits (St e6 q6.1 (bw * 2600 + 2420) InArrs)
      (St e7 q7.1 (bw * 5200 + 2790) InArrs) (bw * 1400 + 1520) :=
    miniStateOk_mono (fun _ h => h)
      (fun _ h => ⟨⟨h.1.1, h.1.2.1, by linarith only [h.1.2.2]⟩, h.2.1, h.2.2⟩) le_rfl hV2
  have hV1' : MiniStateOk lib (qbStepCall6 qbLtOff 16 (.var 9) (.var 3) (.var 8))
      cfg dataBits witBits (St e5 q5.1 2050 InArrs)
      (St e6 q6.1 (bw * 2600 + 2420) InArrs) (bw * 1400 + 1520) :=
    miniStateOk_mono (fun _ h => h)
      (fun _ h => ⟨⟨h.1.1, h.1.2.1, by linarith only [h.1.2.2]⟩, h.2.1, h.2.2⟩) le_rfl hV1
  have castS0 : ∀ {p P env q d1 ex B} (k : ℕ), d1 = k →
      MiniStateOk lib p cfg dataBits witBits P (St env q d1 ex) B →
      MiniStateOk lib p cfg dataBits witBits P (St env q k ex) B := fun _ hd h => hd ▸ h
  have hBodyAll : MiniStateOk lib
      (qbStepHeadBody qbGateOff qbLtOff qbSubOff qbAddVecOff qbEqVecOff) cfg dataBits witBits
      (St e0 qb 0 InArrs)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf baseL a ∨ (fp ≤ a ∧ a < fp + 26)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem baseL ∧
        QBStepHeadPost cfg orig.mem baseL s'.mem res) (bodyTime baseL) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [bodyTime, baseL, qbStepHeadBodyTime, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]; linarith only)
      (miniStateOk_seq (castS0 410 (by decide) hG1)
        (miniStateOk_seq (castS0 820 (by decide) hG2)
        (miniStateOk_seq (castS0 1230 (by decide) hG3)
        (miniStateOk_seq (castS0 1640 (by decide) hG4)
        (miniStateOk_seq (castS0 2050 (by decide) hG5)
        (miniStateOk_seq hV1' (miniStateOk_seq hV2'
          (miniStateOk_seq hV3 fun {c2} he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2
            ⟨pM1Ptr, hM1S0, hSt⟩ hcont2 => hAfterV3 pM1Ptr hM1S0 he2 hc2 hr2 hl2 hp2 hSt
              hcont2))))))))
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hp0, hmsEq ▸ hx0,
    hmsEq ▸ hn0, hmsEq ▸ hz0, hmsEq ▸ ho0⟩ hcont

theorem qb_callStepHead {lib : List MiniInstr}
    {qbGateOff qbLtOff qbSubOff qbAddVecOff qbEqVecOff qbStepOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hSH : MiniMutSubSpec (qbStepHeadCode qbGateOff qbLtOff qbSubOff qbAddVecOff qbEqVecOff)
      lib qbStepOff cfg dataBits witBits builderMutOf (QBStepHeadPre cfg) (QBStepHeadPost cfg)
      (fun a => qbStepHeadMem (a.getD 8 0)) (fun a => qbStepHeadTime (a.getD 8 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K}
    {posE maxE nextE m0E m1E bwE zeroE oneE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxBw : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg,
      posE, maxE, nextE, m0E, m1E, bwE, zeroE, oneE] ≤ 88)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg,
      posE, maxE, nextE, m0E, m1E, bwE, zeroE, oneE] ≤ 44)
    (hP : ∀ s, P s → ∃ qb posW maxW nextW zeroW oneW,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let posPtr := posE.eval cfg witBits s.mem env
      let maxPtr := maxE.eval cfg witBits s.mem env
      let nextPtr := nextE.eval cfg witBits s.mem env
      let m0w := m0E.eval cfg witBits s.mem env
      let m1w := m1E.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let zeroPtr := zeroE.eval cfg witBits s.mem env
      let onePtr := oneE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      posE.safe cfg witBits s.mem env ∧ maxE.safe cfg witBits s.mem env ∧
      nextE.safe cfg witBits s.mem env ∧ m0E.safe cfg witBits s.mem env ∧
      m1E.safe cfg witBits s.mem env ∧ bwE.safe cfg witBits s.mem env ∧
      zeroE.safe cfg witBits s.mem env ∧ oneE.safe cfg witBits s.mem env ∧
      bw ≤ maxBw ∧ m0w < 2 ^ cfg.W ∧ m1w < 2 ^ cfg.W ∧
      posW.length = bw ∧ maxW.length = bw ∧ nextW.length = bw ∧
      zeroW.length = bw ∧ oneW.length = bw ∧
      ArrOk cfg s.mem posPtr posW ∧ ArrOk cfg s.mem maxPtr maxW ∧ ArrOk cfg s.mem nextPtr nextW ∧
      ArrOk cfg s.mem zeroPtr zeroW ∧ ArrOk cfg s.mem onePtr oneW ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (posPtr + j)) ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (maxPtr + j)) ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (nextPtr + j)) ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (zeroPtr + j)) ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (onePtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 33 * bw + 14 ≤ maxGates ∧ qb.nextWire + 33 * bw + 14 < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxBw * 15000 + 10010 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb posW maxW nextW zeroW oneW, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let posPtr := posE.eval cfg witBits s.mem env
      let maxPtr := maxE.eval cfg witBits s.mem env
      let nextPtr := nextE.eval cfg witBits s.mem env
      let m0w := m0E.eval cfg witBits s.mem env
      let m1w := m1E.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let zeroPtr := zeroE.eval cfg witBits s.mem env
      let onePtr := oneE.eval cfg witBits s.mem env
      posW.length = bw → maxW.length = bw → nextW.length = bw →
      zeroW.length = bw → oneW.length = bw →
      ArrOk cfg s.mem posPtr posW → ArrOk cfg s.mem maxPtr maxW → ArrOk cfg s.mem nextPtr nextW →
      ArrOk cfg s.mem zeroPtr zeroW → ArrOk cfg s.mem onePtr oneW →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qStepHeadCore qb posW maxW nextW zeroW oneW m0w m1w
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + maxBw * 15000 + 10000) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg,
        posE, maxE, nextE, m0E, m1E, bwE, zeroE, oneE])
        (seqMini [⟨.call, qbStepOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxBw * 8250 + 12925) := by
  let argEs : List (MiniExpr K) :=
    [.var bReg, .var gReg, .var mReg, posE, maxE, nextE, m0E, m1E, bwE, zeroE, oneE]
  have hAM : argsMemCost argEs ≤ 88 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 44 := hArgsTime
  have hTm :
      argsTimeCost argEs + (maxBw * 8250 + 12870) + 7 ≤ maxBw * 8250 + 12925 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hSH (fun _ _ _ hfr => qbStepHeadPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbStepHeadPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbStepHeadPost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbStepHeadPost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxBw * 15000 + 9900) (maxTime := maxBw * 8250 + 12870)
    (fun s hs => by
      obtain ⟨qb, posW, maxW, nextW, zeroW, oneW, hf, hps, hxs, hns, hm0s, hm1s, hbws,
        hzs, hos, hmb, hm0w, hm1w, hpl, hxl, hnl, hzl, hol, hpa, hxa, hna, hza, hoa,
        hpd, hxd, hnd, hzd, hod, hqb, hng, hnw, hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, posE.eval cfg witBits s.mem (envOf s),
            maxE.eval cfg witBits s.mem (envOf s), nextE.eval cfg witBits s.mem (envOf s),
            m0E.eval cfg witBits s.mem (envOf s), m1E.eval cfg witBits s.mem (envOf s),
            bwE.eval cfg witBits s.mem (envOf s), zeroE.eval cfg witBits s.mem (envOf s),
            oneE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hps, hxs, hns, hm0s, hm1s, hbws, hzs, hos]
      refine ⟨hf, hSafe, fun a ha' => ?_,
        ⟨_, _, _, _, _, _, _, _, _, _, _, qb, posW, maxW, nextW, zeroW, oneW, hEv,
          hm0w, hm1w, hpl, hxl, hnl, hzl, hol, hpa, hxa, hna, hza, hoa,
          hpd, hxd, hnd, hzd, hod, hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbStepHeadMem, qbStepHeadBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbStepHeadTime, qbStepHeadBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbStepHeadMem, qbStepHeadBodyMem] at hmm ⊢; nlinarith⟩
      dsimp only [builderMutOf] at ha'; rw [hEv] at ha'; exact hmut a (by simpa using ha'))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, posW, maxW, nextW, zeroW, oneW, _, _, _, _, _, _, _, _, _, _, _, _,
        hpl, hxl, hnl, hzl, hol, hpa, hxa, hna, hza, hoa, _, _, _, _, _, hqb, _, _, _, _⟩ :=
        hP s hs
      rcases hpost with ⟨bP, gP, mG, pP, xP, nP, w0', w1', bw', zP, oP, rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, posE.eval cfg witBits s.mem (envOf s),
            maxE.eval cfg witBits s.mem (envOf s), nextE.eval cfg witBits s.mem (envOf s),
            m0E.eval cfg witBits s.mem (envOf s), m1E.eval cfg witBits s.mem (envOf s),
            bwE.eval cfg witBits s.mem (envOf s), zeroE.eval cfg witBits s.mem (envOf s),
            oneE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
      subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hr
      have hres := hfn qb posW maxW nextW zeroW oneW hpl hxl hnl hzl hol
        hpa hxa hna hza hoa hqb
      have hWOutEq : (qStepHeadCore qb posW maxW nextW zeroW oneW
          (m0E.eval cfg witBits s.mem (envOf s))
          (m1E.eval cfg witBits s.mem (envOf s))).2 = rv := hres.1.symm
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut (qStepHeadCore qb posW maxW nextW zeroW oneW
            (m0E.eval cfg witBits s.mem (envOf s))
            (m1E.eval cfg witBits s.mem (envOf s))).2)
          vs cs (Δ + maxBw * 15000 + 10000) s' := by
        rw [hWOutEq]; exact ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb posW maxW nextW zeroW oneW hs hpl hxl hnl hzl hol
        hpa hxa hna hza hoa hqb hf'' hfr' hres.2))) hxt_

def qTapeSymCore (b : QCircuitBuilder) (posW maxW oneW hdrW tapeSlice : List ℕ)
    (useHdr : Bool) : QCircuitBuilder × ℕ × ℕ :=
  let (b1, pos0) := qBuildEqConstBE b posW 0
  let (b2, ndPos0) := qBuildGateMask b1 pos0 pos0 3
  let (b3, pLe) := qBuildLtVecBE b2 posW maxW
  let (b4, pEq) := qBuildEqVec b3 posW maxW
  let (b5, pLeEq) := qBuildGateMask b4 pLe pEq 14
  let (b6, inBody) := qBuildGateMask b5 ndPos0 pLeEq 8
  let (b7, sub1) := qBuildSubVecBE b6 posW oneW
  let (b8, idxVec) := if useHdr then qAddVecCInBE b7 hdrW sub1 0 else (b7, sub1)
  let (b9, bitW) := qBuildSelectFromArray b8 idxVec tapeSlice
  let (b10, nBit) := qBuildGateMask b9 bitW bitW 3
  let (b11, nLeEq) := qBuildGateMask b10 pLeEq pLeEq 3
  let (b12, body1) := qBuildGateMask b11 inBody bitW 8
  let (b13, body0) := qBuildGateMask b12 inBody nBit 8
  let (b14, sHi) := qBuildGateMask b13 nLeEq body1 14
  let (b15, sLo) := qBuildGateMask b14 nLeEq body0 14
  (b15, sHi, sLo)

theorem qTapeSymCore_stats (b : QCircuitBuilder) (posW maxW oneW hdrW tapeSlice : List ℕ)
    (useHdr : Bool) (bw k : ℕ) (hpl : posW.length = bw) (hol : oneW.length = bw)
    (hhl : hdrW.length = bw) (htl : tapeSlice.length = k) :
    let r := qTapeSymCore b posW maxW oneW hdrW tapeSlice useHdr
    r.1.gates.length ≤ b.gates.length + 25 * bw + k * (2 * bw + 2) + 9 ∧
    r.1.nextWire ≤ b.nextWire + 25 * bw + k * (2 * bw + 2) + 9 ∧
    r.2.1 < max 2 (b.nextWire + 25 * bw + k * (2 * bw + 2) + 9) ∧
    r.2.2 < max 2 (b.nextWire + 25 * bw + k * (2 * bw + 2) + 9) := by
  dsimp only [qTapeSymCore]
  have h1G := qBuildEqConstBE_gates_len b posW 0
  have h1N := qBuildEqConstBE_nextWire b posW 0; rw [hpl] at h1G h1N
  set b2 := (qBuildGateMask (qBuildEqConstBE b posW 0).1 _ _ 3).1
  have h2 : b2.gates.length ≤ b.gates.length + 2 * bw + 1 ∧
      b2.nextWire ≤ b.nextWire + 2 * bw + 1 := by
    simp [b2, qBuildGateMask, qBuildGate]; omega
  have h3G := qBuildLtVecBE_gates_len b2 posW maxW
  have h3N := qBuildLtVecBE_nextWire b2 posW maxW; rw [hpl] at h3G h3N
  have h4G := qBuildEqVec_gates_len (qBuildLtVecBE b2 posW maxW).1 posW maxW
  have h4N := qBuildEqVec_nextWire (qBuildLtVecBE b2 posW maxW).1 posW maxW; rw [hpl] at h4G h4N
  set b6 := (qBuildGateMask (qBuildGateMask (qBuildEqVec (qBuildLtVecBE b2 posW maxW).1 posW
    maxW).1 _ _ 14).1 _ _ 8).1
  have h6 : b6.gates.length ≤ b.gates.length + 10 * bw + 3 ∧
      b6.nextWire ≤ b.nextWire + 10 * bw + 3 := by
    simp [b6, qBuildGateMask, qBuildGate]; omega
  have h7 := qBuildSubVecBE_gates_len b6 posW oneW
  have h7N := qBuildSubVecBE_nextWire b6 posW oneW; simp only [hpl, hol, min_self] at h7 h7N
  set r8 := if useHdr then qAddVecCInBE (qBuildSubVecBE b6 posW oneW).1 hdrW
    (qBuildSubVecBE b6 posW oneW).2 0 else ((qBuildSubVecBE b6 posW oneW).1,
    (qBuildSubVecBE b6 posW oneW).2)
  have h8 : r8.1.gates.length ≤ b.gates.length + 25 * bw + 3 ∧
      r8.1.nextWire ≤ b.nextWire + 25 * bw + 3 ∧ r8.2.length = bw := by
    dsimp only [r8]; split_ifs
    · have hadd := qbAddFold_stats (qBuildSubVecBE b6 posW oneW).1
        (hdrW.zip (qBuildSubVecBE b6 posW oneW).2).reverse 0
      dsimp only [qAddVecCInBE]
      have hrl : (hdrW.zip (qBuildSubVecBE b6 posW oneW).2).reverse.length = bw := by
        rw [List.length_reverse, List.length_zip, hhl, h7.2, min_self]
      rw [hadd.1, hadd.2.1, hrl]
      rw [List.length_reverse, hadd.2.2.2.1, hrl]
      omega
    · dsimp only; exact ⟨by omega, by omega, h7.2⟩
  have h9G := qBuildSelectFromArray_gates_len r8.1 r8.2 tapeSlice
  have h9N := qBuildSelectFromArray_nextWire r8.1 r8.2 tapeSlice
  rw [h8.2.2, htl] at h9G h9N
  simp only [qBuildGateMask, qBuildGate, List.length_append, List.length_singleton]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Read one tape symbol `(sHi, sLo)` into a 2-word allocated pair `[sHi, sLo]`.
Args (`11`): `[bPtr, gatesPtr, maxGates, posPtr, maxPtr, onePtr, hdrPtr, bw, tapePtr, k,
  useHdr]`.
Locals (`K = 19`): `0..10: args, 11: pLeEq, 12: inBody, 13: sub1Ptr, 14: idxPtr, 15: bitW,
16: nLeEq, 17: tmp, 18: pairPtr`. -/
def qbTapeCall6 (off iOut : ℕ) (a3 a4 a5 : MiniExpr 19) : List MiniInstr :=
  seqMini (compileArgs 0 [.var 0, .var 1, .var 2, a3, a4, a5])
    (seqMini [⟨.call, off⟩] (setLocalProg 0 iOut))

def qbTapeSymBody (qbGateOff qbEqConstOff qbLtOff qbEqVecOff qbSubOff qbAddVecOff
    qbSelectOff : ℕ) : List MiniInstr :=
  let cEq0 := qbTapeCall6 qbEqConstOff 11 (.var 3) (.var 7) (.const 0)
  let gNd0 := qbTapeCall6 qbGateOff 12 (.var 11) (.var 11) (.const 3)
  let cLt := qbTapeCall6 qbLtOff 17 (.var 3) (.var 4) (.var 7)
  let cEq := qbTapeCall6 qbEqVecOff 11 (.var 3) (.var 4) (.var 7)
  let gOr := qbTapeCall6 qbGateOff 11 (.var 17) (.var 11) (.const 14)
  let gAnd := qbTapeCall6 qbGateOff 12 (.var 12) (.var 11) (.const 8)
  let cSub := qbTapeCall6 qbSubOff 13 (.var 3) (.var 5) (.var 7)
  let sIdx := seqMini ((MiniExpr.var 13 : MiniExpr 19).compile 0) (setLocalProg 0 14)
  let cAddH := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 6, .var 13, .var 7, .const 0] : List (MiniExpr 19)))
    (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 14))
  let ifHdr := seqMini ((MiniExpr.var 10 : MiniExpr 19).compile 0) (ifJzMini [] cAddH)
  let cSel := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 14, .var 7, .var 8, .var 9] : List (MiniExpr 19)))
    (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 15))
  let gNBit := qbTapeCall6 qbGateOff 17 (.var 15) (.var 15) (.const 3)
  let gNLe := qbTapeCall6 qbGateOff 16 (.var 11) (.var 11) (.const 3)
  let gB1 := qbTapeCall6 qbGateOff 15 (.var 12) (.var 15) (.const 8)
  let gB0 := qbTapeCall6 qbGateOff 17 (.var 12) (.var 17) (.const 8)
  let gSHi := qbTapeCall6 qbGateOff 15 (.var 16) (.var 15) (.const 14)
  let gSLo := qbTapeCall6 qbGateOff 17 (.var 16) (.var 17) (.const 14)
  let al := seqMini ((MiniExpr.const 2 : MiniExpr 19).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 18))
  let st0 := seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0)
    (seqMini ((MiniExpr.var 15 : MiniExpr 19).compile 1) [⟨.store, 0⟩])
  let st1 := seqMini ((MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 19).compile 0)
    (seqMini ((MiniExpr.var 17 : MiniExpr 19).compile 1) [⟨.store, 0⟩])
  let ret := seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0) freeFrameProg
  seqMini cEq0 (seqMini gNd0 (seqMini cLt (seqMini cEq (seqMini gOr (seqMini gAnd
    (seqMini cSub (seqMini sIdx (seqMini ifHdr (seqMini cSel (seqMini gNBit (seqMini gNLe
      (seqMini gB1 (seqMini gB0 (seqMini gSHi (seqMini gSLo (seqMini al
        (seqMini st0 (seqMini st1 ret))))))))))))))))))

def qbTapeSymCode (qbGateOff qbEqConstOff qbLtOff qbEqVecOff qbSubOff qbAddVecOff
    qbSelectOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 11 19) (qbTapeSymBody qbGateOff qbEqConstOff qbLtOff qbEqVecOff
    qbSubOff qbAddVecOff qbSelectOff)

def qbTapeSymBodyMem (bw k : ℕ) : ℕ := k * bw * 1200 + k * 2200 + bw * 11500 + 8000
def qbTapeSymBodyTime (bw k : ℕ) : ℕ := k * bw * 700 + k * 1730 + bw * 7050 + 11700
def qbTapeSymMem (bw k : ℕ) : ℕ := 19 + 4 + 14 * 11 + qbTapeSymBodyMem bw k
def qbTapeSymTime (bw k : ℕ) : ℕ := 2 + 6 * 11 + qbTapeSymBodyTime bw k

def QBTapeSymPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates posPtr maxPtr onePtr hdrPtr bw tapePtr k useHdr
      qb posW maxW oneW hdrW tapeSlice,
    args = [bPtr, gatesPtr, maxGates, posPtr, maxPtr, onePtr, hdrPtr, bw, tapePtr, k, useHdr] ∧
    useHdr < 2 ^ cfg.W ∧ posW.length = bw ∧ maxW.length = bw ∧ oneW.length = bw ∧
    hdrW.length = bw ∧ tapeSlice.length = k ∧
    ArrOk cfg mem posPtr posW ∧ ArrOk cfg mem maxPtr maxW ∧ ArrOk cfg mem onePtr oneW ∧
    ArrOk cfg mem hdrPtr hdrW ∧ ArrOk cfg mem tapePtr tapeSlice ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (posPtr + j)) ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (maxPtr + j)) ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (onePtr + j)) ∧
    (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (hdrPtr + j)) ∧
    (∀ j, j < k → ¬ BuilderMut bPtr gatesPtr maxGates (tapePtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 25 * bw + k * (2 * bw + 2) + 9 ≤ maxGates ∧
    qb.nextWire + 25 * bw + k * (2 * bw + 2) + 9 < 2 ^ cfg.W

def QBTapeSymPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates posPtr maxPtr onePtr hdrPtr bw tapePtr k useHdr pairPtr,
    args = [bPtr, gatesPtr, maxGates, posPtr, maxPtr, onePtr, hdrPtr, bw, tapePtr, k, useHdr] ∧
    res = [pairPtr] ∧ m0.length ≤ pairPtr ∧
    ∀ qb posW maxW oneW hdrW tapeSlice,
      posW.length = bw → maxW.length = bw → oneW.length = bw → hdrW.length = bw →
      tapeSlice.length = k →
      ArrOk cfg m0 posPtr posW → ArrOk cfg m0 maxPtr maxW → ArrOk cfg m0 onePtr oneW →
      ArrOk cfg m0 hdrPtr hdrW → ArrOk cfg m0 tapePtr tapeSlice →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', sHi, sLo) := qTapeSymCore qb posW maxW oneW hdrW tapeSlice (useHdr ≠ 0)
      ArrOk cfg mem pairPtr [sHi, sLo] ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbTapeSymPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBTapeSymPre cfg m0.mem args) :
    QBTapeSymPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, pP, xP, oP, hP, bw, tP, k, uH, qb, pW, xW, oW, hW, tS,
    ha, huW, hpl, hxl, hol, hhl, htl, hpa, hxa, hoa, hha, hta, hpd, hxd, hod, hhd, htd,
    hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, pP, xP, oP, hP, bw, tP, k, uH, qb, pW, xW, oW, hW, tS,
    ha, huW, hpl, hxl, hol, hhl, htl, arrOk_frameFalse hfr hpa, arrOk_frameFalse hfr hxa,
    arrOk_frameFalse hfr hoa, arrOk_frameFalse hfr hha, arrOk_frameFalse hfr hta,
    hpd, hxd, hod, hhd, htd, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbTapeSymPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBTapeSymPre cfg m.mem args) :
    QBTapeSymPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbTapeSymPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbTapeSymPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBTapeSymPost cfg m1.mem args m2.mem res) :
    QBTapeSymPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, pP, xP, oP, hP, bw, tP, k, uH, rP, ha, hr, ho, hfn⟩
  exact ⟨bP, gP, mG, pP, xP, oP, hP, bw, tP, k, uH, rP, ha, hr, le_trans h01.1 ho,
    fun qb pW xW oW hW tS hpl hxl hol hhl htl hpa hxa hoa hha hta hqb =>
      hfn qb pW xW oW hW tS hpl hxl hol hhl htl (arrOk_frameFalse h01 hpa)
        (arrOk_frameFalse h01 hxa) (arrOk_frameFalse h01 hoa) (arrOk_frameFalse h01 hha)
        (arrOk_frameFalse h01 hta) (builderMemOk_frameFalse h01 hqb)⟩

theorem qbTapeSymPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hfp0 : fp + K ≤ m0.mem.length)
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBTapeSymPost cfg m0.mem args m1.mem res) :
    QBTapeSymPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, pP, xP, oP, hP, bw, tP, k, uH, rP, ha, hr, ho, hfn⟩
  refine ⟨bP, gP, mG, pP, xP, oP, hP, bw, tP, k, uH, rP, ha, hr, ho,
    fun qb pW xW oW hW tS hpl hxl hol hhl htl hpa hxa hoa hha hta hqb => ?_⟩
  have h1 := hfn qb pW xW oW hW tS hpl hxl hol hhl htl hpa hxa hoa hha hta hqb
  refine ⟨arrOk_frameDisj hfr (fun j hj => by
    simp only [List.length_cons, List.length_nil] at hj; omega) h1.1,
    builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

private theorem qbTapeSym_afterPair {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {OrigMut Mut' : ℕ → Prop} {fp bPtr gatesPtr maxGates bw k : ℕ}
    {s0 : MiniState} {vs cs : List ℕ}
    (e15 : Fin 19 → ℕ) (q15b : QCircuitBuilder) (w14 w15 pairPtr : ℕ)
    (Q : MiniState → Prop)
    (hPairS0 : s0.mem.length ≤ pairPtr) (hfpS0 : fp + 19 ≤ s0.mem.length) (h1W : 1 < 2 ^ cfg.W)
    (hw14W : w14 < 2 ^ cfg.W) (hw15W : w15 < 2 ^ cfg.W)
    (hs0Max : s0.mem.length + qbTapeSymBodyMem bw k ≤ cfg.maxMem)
    (he15 : e15 15 = w14 ∧ e15 17 = w15)
    (hbmMutLt : ∀ a, BuilderMut bPtr gatesPtr maxGates a → a < s0.mem.length)
    (hRet : MiniStateOk lib (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0) freeFrameProg)
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut' OrigMut dataBits witBits fp 19 s0
          (Function.update e15 18 pairPtr) vs cs
          (k * bw * 1200 + k * 2200 + bw * 11500 + 7758) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates q15b ∧
        ArrOk cfg s.mem pairPtr [w14, w15]) Q 6) :
    MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0)
            (seqMini ((MiniExpr.var 15 : MiniExpr 19).compile 1) [⟨.store, 0⟩]))
        (seqMini (seqMini ((MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 19).compile 0)
              (seqMini ((MiniExpr.var 17 : MiniExpr 19).compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0) freeFrameProg)))
      cfg dataBits witBits
      (fun s => pairPtr + 2 ≤ s.mem.length ∧
        MutFrameInv cfg Mut' OrigMut dataBits witBits fp 19 s0
          (Function.update e15 18 pairPtr) vs cs
          (k * bw * 1200 + k * 2200 + bw * 11500 + 7722) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates q15b ∧
        (∀ j, j < 2 → Mut' (pairPtr + j) ∧ pairPtr + j ≠ cfg.M)) Q 28 := by
  let e16 := Function.update e15 18 pairPtr
  let StP := fun (Δ0 : ℕ) (ex : MiniState → Prop) (s : MiniState) =>
    MutFrameInv cfg Mut' OrigMut dataBits witBits fp 19 s0 e16 vs cs Δ0 s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates q15b ∧ ex s
  have he16_15 : e16 15 = w14 := by
    dsimp only [e16]; rw [Function.update_of_ne (by decide), he15.1]
  have he16_17 : e16 17 = w15 := by
    dsimp only [e16]; rw [Function.update_of_ne (by decide), he15.2]
  have he16_18 : e16 18 = pairPtr := Function.update_self 18 pairPtr e15
  have hS0 : MiniStateOk lib
      (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0)
        (seqMini ((MiniExpr.var 15 : MiniExpr 19).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits
      (fun s => pairPtr + 2 ≤ s.mem.length ∧
        StP (k * bw * 1200 + k * 2200 + bw * 11500 + 7722)
          (fun _ => ∀ j, j < 2 → Mut' (pairPtr + j) ∧ pairPtr + j ≠ cfg.M) s)
      (fun s => pairPtr + 2 ≤ s.mem.length ∧
        StP (k * bw * 1200 + k * 2200 + bw * 11500 + 7738)
          (fun s => (∀ j, j < 2 → Mut' (pairPtr + j) ∧ pairPtr + j ≠ cfg.M) ∧
            s.mem.getD pairPtr 0 = w14) s) 9 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_store_le (addrE := .var 18) (valE := .var 15) (envOf := readEnv fp 19)
        (Δ := k * bw * 1200 + k * 2200 + bw * 11500 + 7722)
        (fun s ⟨hlS, hfL, _, hm2⟩ => by
          rw [miniFrameOk_readEnv_eq hfL.1]
          have hml := hfL.2.2
          have hExp : k * bw * 1200 + k * 2200 + bw * 11500 + 7722 + 28 ≤
              qbTapeSymBodyMem bw k := by dsimp only [qbTapeSymBodyMem]; linarith only
          have h0m := hm2 0 (by decide)
          have hEvA : (MiniExpr.var 18 : MiniExpr 19).eval cfg witBits s.mem e16 = pairPtr :=
            he16_18
          rw [hEvA]
          have hMemOk : s.mem.length + (MiniExpr.var 18 : MiniExpr 19).memCost +
              (MiniExpr.var 15 : MiniExpr 19).memCost + 12 ≤ cfg.maxMem := by
            have hc18 : (MiniExpr.var 18 : MiniExpr 19).memCost = 8 := rfl
            have hc15 : (MiniExpr.var 15 : MiniExpr 19).memCost = 8 := rfl
            rw [hc18, hc15]; linarith only [hml, hs0Max, hExp]
          exact ⟨hfL, trivial, trivial, hMemOk, by simpa using h0m.1,
            by omega, Or.inr (by omega), by omega⟩)
        (fun s s' ⟨hlS, hfL, hbmL, hm2⟩ hf' hlenGe _ hpres hval' => by
          have hevA : (MiniExpr.var 18 : MiniExpr 19).eval cfg witBits s.mem
              (readEnv fp 19 s) = pairPtr := by rw [miniFrameOk_readEnv_eq hfL.1]; exact he16_18
          have hevV : (MiniExpr.var 15 : MiniExpr 19).eval cfg witBits s.mem
              (readEnv fp 19 s) = w14 := by rw [miniFrameOk_readEnv_eq hfL.1]; exact he16_15
          rw [miniFrameOk_readEnv_eq hfL.1] at hf'
          rw [hevA] at hpres hval'
          rw [hevV] at hval'
          have hc18 : (MiniExpr.var 18 : MiniExpr 19).memCost = 8 := rfl
          have hc15 : (MiniExpr.var 15 : MiniExpr 19).memCost = 8 := rfl
          have hBM' := builderMemOk_frameDisj
            ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
            (fun a ha hEq => by rw [hEq] at ha; exact absurd (hbmMutLt _ ha) (by omega)) hbmL
          exact ⟨le_trans hlS hlenGe,
            ⟨hf'.1, hf'.2.1, by have h := hf'.2.2; rw [hc18, hc15] at h; linarith only [h]⟩,
            hBM', hm2, getElem?_some_getD hval'⟩))
  have hS1 : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 19).compile 0)
        (seqMini ((MiniExpr.var 17 : MiniExpr 19).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits
      (fun s => pairPtr + 2 ≤ s.mem.length ∧
        StP (k * bw * 1200 + k * 2200 + bw * 11500 + 7738)
          (fun s => (∀ j, j < 2 → Mut' (pairPtr + j) ∧ pairPtr + j ≠ cfg.M) ∧
            s.mem.getD pairPtr 0 = w14) s)
      (StP (k * bw * 1200 + k * 2200 + bw * 11500 + 7758)
        (fun s => ArrOk cfg s.mem pairPtr [w14, w15])) 11 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_store_le (addrE := .bin .add (.var 18) (.const 1)) (valE := .var 17)
        (envOf := readEnv fp 19) (Δ := k * bw * 1200 + k * 2200 + bw * 11500 + 7738)
        (fun s ⟨hlS, hfL, _, hm2, _⟩ => by
          rw [miniFrameOk_readEnv_eq hfL.1]
          have hml := hfL.2.2
          have hExp : k * bw * 1200 + k * 2200 + bw * 11500 + 7738 + 32 ≤
              qbTapeSymBodyMem bw k := by dsimp only [qbTapeSymBodyMem]; linarith only
          have hmc : (MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 19).memCost = 12 := rfl
          have hSlt : s.mem.length < 2 ^ cfg.W :=
            lt_of_le_of_lt (by linarith only [hml, hs0Max, hExp]) cfg.hMaxW
          have h1m := hm2 1 (by decide)
          have hMemOk : s.mem.length +
              (MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 19).memCost +
              (MiniExpr.var 17 : MiniExpr 19).memCost + 12 ≤ cfg.maxMem := by
            have hc17 : (MiniExpr.var 17 : MiniExpr 19).memCost = 8 := rfl
            rw [hmc, hc17]; linarith only [hml, hs0Max, hExp]
          dsimp only [MiniExpr.eval, miniBinEval, MiniExpr.safe]
          rw [he16_18]
          exact ⟨hfL,
            ⟨by simp [isMiniBinOp], trivial, h1W, show pairPtr + 1 < 2 ^ cfg.W by omega⟩,
            trivial, hMemOk, h1m.1, by omega, Or.inr (by omega), by omega⟩)
        (fun s s' ⟨hlS, hfL, hbmL, hm2, hg0⟩ hf' hlenGe _ hpres hval' => by
          have hevA : (MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 19).eval cfg witBits
              s.mem (readEnv fp 19 s) = pairPtr + 1 := by
            rw [miniFrameOk_readEnv_eq hfL.1]; dsimp only [MiniExpr.eval, miniBinEval]; rw [he16_18]
          have hevV : (MiniExpr.var 17 : MiniExpr 19).eval cfg witBits s.mem
              (readEnv fp 19 s) = w15 := by rw [miniFrameOk_readEnv_eq hfL.1]; exact he16_17
          rw [miniFrameOk_readEnv_eq hfL.1] at hf'
          rw [hevA] at hpres hval'
          rw [hevV] at hval'
          have hmc : (MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 19).memCost = 12 := rfl
          have hc17 : (MiniExpr.var 17 : MiniExpr 19).memCost = 8 := rfl
          have hBM' := builderMemOk_frameDisj
            ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
            (fun a ha hEq => by rw [hEq] at ha; exact absurd (hbmMutLt _ ha) (by omega)) hbmL
          have hS'W : s'.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
            have hml' := hf'.2.2
            have hExp : k * bw * 1200 + k * 2200 + bw * 11500 + 7738 + 12 + 8 ≤
                qbTapeSymBodyMem bw k := by dsimp only [qbTapeSymBodyMem]; linarith only
            rw [hmc, hc17] at hml'; linarith only [hml', hs0Max, hExp]) cfg.hMaxW
          have hgP0 := hpres pairPtr (by omega) (by omega) (by simpa using (hm2 0 (by decide)).2)
          have hp0' : s'.mem.getD pairPtr 0 = w14 := by
            rw [List.getD_eq_getElem?_getD, hgP0, ← List.getD_eq_getElem?_getD]; exact hg0
          have hp1' : s'.mem.getD (pairPtr + 1) 0 = w15 := getElem?_some_getD hval'
          have harrP : ArrOk cfg s'.mem pairPtr [w14, w15] := by
            refine ⟨by simpa using le_trans hlS hlenGe,
              by simpa using show pairPtr + 2 < 2 ^ cfg.W by omega, fun j hj => ?_⟩
            rcases j with _ | _ | j'
            · exact ⟨(hm2 0 (by decide)).2, hp0', hw14W⟩
            · exact ⟨(hm2 1 (by decide)).2, hp1', hw15W⟩
            · simp at hj
          exact ⟨⟨hf'.1, hf'.2.1, by have h := hf'.2.2; rw [hmc, hc17] at h; linarith only [h]⟩,
            hBM', harrP⟩))
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hS0 (miniStateOk_seq hS1 hRet))) hxt_

private theorem qbTapeSym_gates {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {fp bPtr gatesPtr maxGates bw k tailB : ℕ}
    (St : (Fin 19 → ℕ) → QCircuitBuilder → ℕ → (MiniState → Prop) → MiniState → Prop)
    (e9 : Fin 19 → ℕ) (q9b : QCircuitBuilder) (w5 w6 w9 : ℕ)
    (tailProg : List MiniInstr) (Q : MiniState → Prop)
    (he : e9 0 = bPtr ∧ e9 1 = gatesPtr ∧ e9 2 = maxGates ∧
      e9 11 = w5 ∧ e9 12 = w6 ∧ e9 15 = w9)
    (hw5 : w5 < 2 ^ cfg.W) (hw6 : w6 < 2 ^ cfg.W) (hw9 : w9 < 2 ^ cfg.W)
    (h9G6 : q9b.gates.length + 6 ≤ maxGates) (h9N6 : q9b.nextWire + 6 < 2 ^ cfg.W)
    (mkG : ∀ (env0 : Fin 19 → ℕ) (iOut w1R w2R : Fin 19) (maskV : ℕ)
      (qb0 qb1 : QCircuitBuilder) (wOut Δ0 : ℕ) (ex : MiniState → Prop),
      env0 0 = bPtr → env0 1 = gatesPtr → env0 2 = maxGates →
      env0 w1R < 2 ^ cfg.W → env0 w2R < 2 ^ cfg.W →
      (∀ s s', MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨
          (fp ≤ a ∧ a < fp + 19)) s s' → ex s → ex s') →
      maskV < 16 → qb0.gates.length + 1 ≤ maxGates → qb0.nextWire + 1 < 2 ^ cfg.W →
      Δ0 + 420 ≤ qbTapeSymBodyMem bw k →
      qBuildGateMask qb0 (env0 w1R) (env0 w2R) maskV = (qb1, wOut) →
      MiniStateOk lib (qbTapeCall6 qbGateOff iOut.1 (.var w1R) (.var w2R) (.const maskV))
        cfg dataBits witBits (St env0 qb0 Δ0 ex)
        (St (Function.update env0 iOut wOut) qb1 (Δ0 + 410) ex) 220) :
    let q10 := qBuildGateMask q9b w9 w9 3
    let q11 := qBuildGateMask q10.1 w5 w5 3
    let q12 := qBuildGateMask q11.1 w6 w9 8
    let q13 := qBuildGateMask q12.1 w6 q10.2 8
    let q14 := qBuildGateMask q13.1 q11.2 q12.2 14
    let q15 := qBuildGateMask q14.1 q11.2 q13.2 14
    let e15 := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update e9 17 q10.2) 16 q11.2) 15 q12.2) 17 q13.2)
      15 q14.2) 17 q15.2
    let base := k * bw * 1200 + k * 2200 + bw * 11500
    MiniStateOk lib tailProg cfg dataBits witBits
      (St e15 q15.1 (base + 7706) (fun _ => True)) Q tailB →
    MiniStateOk lib
      (seqMini (qbTapeCall6 qbGateOff 17 (.var 15) (.var 15) (.const 3))
        (seqMini (qbTapeCall6 qbGateOff 16 (.var 11) (.var 11) (.const 3))
          (seqMini (qbTapeCall6 qbGateOff 15 (.var 12) (.var 15) (.const 8))
            (seqMini (qbTapeCall6 qbGateOff 17 (.var 12) (.var 17) (.const 8))
              (seqMini (qbTapeCall6 qbGateOff 15 (.var 16) (.var 15) (.const 14))
                (seqMini (qbTapeCall6 qbGateOff 17 (.var 16) (.var 17) (.const 14))
                  tailProg))))))
      cfg dataBits witBits (St e9 q9b (base + 5246) (fun _ => True)) Q (1320 + tailB) := by
  intro q10 q11 q12 q13 q14 q15 e15 base hTail
  let e10 := Function.update e9 17 q10.2
  let e11 := Function.update e10 16 q11.2
  let e12 := Function.update e11 15 q12.2
  let e13 := Function.update e12 17 q13.2
  let e14 := Function.update e13 15 q14.2
  have h10S := qBuildGateMask_stats q9b w9 w9 3
  have h11S := qBuildGateMask_stats q10.1 w5 w5 3
  have h12S := qBuildGateMask_stats q11.1 w6 w9 8
  have h13S := qBuildGateMask_stats q12.1 w6 q10.2 8
  have h14S := qBuildGateMask_stats q13.1 q11.2 q12.2 14
  have hq10W : q10.2 < 2 ^ cfg.W := by linarith only [h10S.2.2, h9N6]
  have hq11W : q11.2 < 2 ^ cfg.W := by linarith only [h10S.2.1, h11S.2.2, h9N6]
  have hq12W : q12.2 < 2 ^ cfg.W := by linarith only [h10S.2.1, h11S.2.1, h12S.2.2, h9N6]
  have hq13W : q13.2 < 2 ^ cfg.W := by
    linarith only [h10S.2.1, h11S.2.1, h12S.2.1, h13S.2.2, h9N6]
  have hG4 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e9 17 15 15 3 q9b q10.1 q10.2 (base + 5246) (fun _ => True)
      he.1 he.2.1 he.2.2.1 (by rw [he.2.2.2.2.2]; exact hw9) (by rw [he.2.2.2.2.2]; exact hw9)
      (fun _ _ _ _ => trivial) (by decide) (by linarith only [h9G6]) (by linarith only [h9N6])
      (by dsimp only [base, qbTapeSymBodyMem]; linarith only) (by rw [he.2.2.2.2.2])
  have hG5 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e10 16 11 11 3 q10.1 q11.1 q11.2 (base + 5656) (fun _ => True)
      (by dsimp only [e10]; rw [Function.update_of_ne (by decide), he.1])
      (by dsimp only [e10]; rw [Function.update_of_ne (by decide), he.2.1])
      (by dsimp only [e10]; rw [Function.update_of_ne (by decide), he.2.2.1])
      (by dsimp only [e10]; rw [Function.update_of_ne (by decide), he.2.2.2.1]; exact hw5)
      (by dsimp only [e10]; rw [Function.update_of_ne (by decide), he.2.2.2.1]; exact hw5)
      (fun _ _ _ _ => trivial) (by decide) (by linarith only [h10S.1, h9G6])
      (by linarith only [h10S.2.1, h9N6])
      (by dsimp only [base, qbTapeSymBodyMem]; linarith only)
      (by dsimp only [e10]; rw [Function.update_of_ne (by decide), he.2.2.2.1])
  have hG6 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e11 15 12 15 8 q11.1 q12.1 q12.2 (base + 6066) (fun _ => True)
      (by simp only [e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, he.1])
      (by simp only [e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.1])
      (by simp only [e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.2.1])
      (by simp only [e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.2.2.2.1]; exact hw6)
      (by simp only [e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.2.2.2.2]; exact hw9)
      (fun _ _ _ _ => trivial) (by decide) (by linarith only [h10S.1, h11S.1, h9G6])
      (by linarith only [h10S.2.1, h11S.2.1, h9N6])
      (by dsimp only [base, qbTapeSymBodyMem]; linarith only)
      (by simp only [e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.2.2.2.1, he.2.2.2.2.2]; rfl)
  have hG7 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e12 17 12 17 8 q12.1 q13.1 q13.2 (base + 6476) (fun _ => True)
      (by simp only [e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.1])
      (by simp only [e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.1])
      (by simp only [e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.2.1])
      (by simp only [e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        he.2.2.2.2.1]; exact hw6)
      (show q10.2 < 2 ^ cfg.W from hq10W)
      (fun _ _ _ _ => trivial) (by decide) (by linarith only [h10S.1, h11S.1, h12S.1, h9G6])
      (by linarith only [h10S.2.1, h11S.2.1, h12S.2.1, h9N6])
      (by dsimp only [base, qbTapeSymBodyMem]; linarith only)
      (by simp only [e12, e11, e10, Function.update_self, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, he.2.2.2.2.1]; rfl)
  have hG8 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e13 15 16 15 14 q13.1 q14.1 q14.2 (base + 6886) (fun _ => True)
      (by simp only [e13, e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.1])
      (by simp only [e13, e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.1])
      (by simp only [e13, e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.2.1])
      (show q11.2 < 2 ^ cfg.W from hq11W) (show q12.2 < 2 ^ cfg.W from hq12W)
      (fun _ _ _ _ => trivial) (by decide)
      (by linarith only [h10S.1, h11S.1, h12S.1, h13S.1, h9G6])
      (by linarith only [h10S.2.1, h11S.2.1, h12S.2.1, h13S.2.1, h9N6])
      (by dsimp only [base, qbTapeSymBodyMem]; linarith only) rfl
  have hG9 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e14 17 16 17 14 q14.1 q15.1 q15.2 (base + 7296) (fun _ => True)
      (by simp only [e14, e13, e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.1])
      (by simp only [e14, e13, e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.1])
      (by simp only [e14, e13, e12, e11, e10, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, he.2.2.1])
      (show q11.2 < 2 ^ cfg.W from hq11W) (show q13.2 < 2 ^ cfg.W from hq13W)
      (fun _ _ _ _ => trivial) (by decide)
      (by linarith only [h10S.1, h11S.1, h12S.1, h13S.1, h14S.1, h9G6])
      (by linarith only [h10S.2.1, h11S.2.1, h12S.2.1, h13S.2.1, h14S.2.1, h9N6])
      (by dsimp only [base, qbTapeSymBodyMem]; linarith only) rfl
  have castT : ∀ {p P env q d1 ex B} (c : ℕ), d1 = base + c →
      MiniStateOk lib p cfg dataBits witBits P (St env q d1 ex) B →
      MiniStateOk lib p cfg dataBits witBits P (St env q (base + c) ex) B :=
    fun _ hd h => hd ▸ h
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq (castT 5656 (by ring) hG4)
    (miniStateOk_seq (castT 6066 (by ring) hG5)
    (miniStateOk_seq (castT 6476 (by ring) hG6)
    (miniStateOk_seq (castT 6886 (by ring) hG7)
    (miniStateOk_seq (castT 7296 (by ring) hG8)
    (miniStateOk_seq (castT 7706 (by ring) hG9) hTail))))))) hxt_

theorem qbTapeSym_execOk {lib : List MiniInstr}
    {qbConstBEOff qbGateOff qbFoldOff qbEqConstOff qbLtOff qbEqVecOff qbSubOff qbAddVecOff
      qbSelectOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hEqC : MiniMutSubSpec (qbEqConstBECode qbConstBEOff qbEqVecOff) lib qbEqConstOff
      cfg dataBits witBits builderMutOf (QBEqConstBEPre cfg) (QBEqConstBEPost cfg)
      (fun a => qbEqConstBEMem (a.getD 4 0)) (fun a => qbEqConstBETime (a.getD 4 0)))
    (hLt : MiniMutSubSpec (qbLtVecBECode qbGateOff) lib qbLtOff cfg dataBits witBits
      builderMutOf (QBLtVecBEPre cfg) (QBLtVecBEPost cfg)
      (fun a => qbLtVecBEMem (a.getD 5 0)) (fun a => qbLtVecBETime (a.getD 5 0)))
    (hEq : MiniMutSubSpec (qbEqVecCode qbGateOff qbFoldOff) lib qbEqVecOff cfg dataBits witBits
      builderMutOf (QBEqVecPre cfg) (QBEqVecPost cfg)
      (fun a => qbEqVecMem (a.getD 5 0)) (fun a => qbEqVecTime (a.getD 5 0)))
    (hSub : MiniMutSubSpec (qbSubVecBECode qbGateOff qbAddVecOff) lib qbSubOff
      cfg dataBits witBits builderMutOf (QBSubVecBEPre cfg) (QBSubVecBEPost cfg)
      (fun a => qbSubVecMem (a.getD 5 0)) (fun a => qbSubVecTime (a.getD 5 0)))
    (hAdd : MiniMutSubSpec (qbAddVecCInBECode qbGateOff) lib qbAddVecOff cfg dataBits witBits
      builderMutOf (QBAddVecCInPre cfg) (QBAddVecCInPost cfg)
      (fun a => qbAddVecMem (a.getD 5 0)) (fun a => qbAddVecTime (a.getD 5 0)))
    (hSel : MiniMutSubSpec (qbSelectArrCode qbGateOff qbFoldOff qbEqConstOff) lib qbSelectOff
      cfg dataBits witBits builderMutOf (QBSelectArrPre cfg) (QBSelectArrPost cfg)
      (fun a => qbSelectMem (a.getD 4 0) (a.getD 6 0))
      (fun a => qbSelectTime (a.getD 4 0) (a.getD 6 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbTapeSymCode qbGateOff qbEqConstOff qbLtOff qbEqVecOff qbSubOff
          qbAddVecOff qbSelectOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBTapeSymPre cfg s.mem args ∧
          s.mem.length + qbTapeSymMem (args.getD 7 0) (args.getD 9 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbTapeSymMem (args.getD 7 0) (args.getD 9 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBTapeSymPost cfg s.mem args s'.mem res)
        (fun _ => qbTapeSymTime (args.getD 7 0) (args.getD 9 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbTapeSymBodyMem (a.getD 7 0) (a.getD 9 0)
  let bodyTime : List ℕ → ℕ := fun a => qbTapeSymBodyTime (a.getD 7 0) (a.getD 9 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 11) (K := 19) bodyMem
    bodyTime (MutOf := builderMutOf) (PreMem := QBTapeSymPre cfg) (PostMem := QBTapeSymPost cfg)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩ => by
      rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, posPtr, maxPtr, onePtr, hdrPtr, bw, tapePtr, k,
    useHdr, qb, posW, maxW, oneW, hdrW, tapeSlice, rfl, huW, hpl, hxl, hol, hhl, htl,
    hpOrig, hxOrig, hoOrig, hhOrig, htOrig, hpd, hxd, hod, hhd, htd, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hp0 := arrOk_frameFalse hfrOrig hpOrig
  have hx0 := arrOk_frameFalse hfrOrig hxOrig
  have ho0 := arrOk_frameFalse hfrOrig hoOrig
  have hh0 := arrOk_frameFalse hfrOrig hhOrig
  have ht0 := arrOk_frameFalse hfrOrig htOrig
  let baseL : List ℕ := [bPtr, gatesPtr, maxGates, posPtr, maxPtr, onePtr, hdrPtr, bw,
    tapePtr, k, useHdr]
  have hs0Max : s0.mem.length + qbTapeSymBodyMem bw k ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0W : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h16W : 16 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have hBM_mut' : ∀ (Mut' : ℕ → Prop), (∀ a, Mut a → Mut' a) → ∀ a,
      BuilderMut bPtr gatesPtr maxGates a →
      Mut' a ∧ ¬ (fp ≤ a ∧ a < fp + 19) ∧ (a < s0.mem.length → builderMutOf baseL a) :=
    fun Mut' hSM a ha => ⟨hSM a (hmut0 a ha), by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  let useB : Bool := decide (useHdr ≠ 0)
  let q1 := qBuildEqConstBE qb posW 0
  let q2 := qBuildGateMask q1.1 q1.2 q1.2 3
  let q3 := qBuildLtVecBE q2.1 posW maxW
  let q4 := qBuildEqVec q3.1 posW maxW
  let q5 := qBuildGateMask q4.1 q3.2 q4.2 14
  let q6 := qBuildGateMask q5.1 q2.2 q5.2 8
  let q7 := qBuildSubVecBE q6.1 posW oneW
  let q8 := if useB then qAddVecCInBE q7.1 hdrW q7.2 0 else (q7.1, q7.2)
  let q9 := qBuildSelectFromArray q8.1 q8.2 tapeSlice
  let q10 := qBuildGateMask q9.1 q9.2 q9.2 3
  let q11 := qBuildGateMask q10.1 q5.2 q5.2 3
  let q12 := qBuildGateMask q11.1 q6.2 q9.2 8
  let q13 := qBuildGateMask q12.1 q6.2 q10.2 8
  let q14 := qBuildGateMask q13.1 q11.2 q12.2 14
  let q15 := qBuildGateMask q14.1 q11.2 q13.2 14
  have hCoreEq : (q15.1, q14.2, q15.2) =
      qTapeSymCore qb posW maxW oneW hdrW tapeSlice (useHdr ≠ 0) := rfl
  have h1G : q1.1.gates.length ≤ qb.gates.length + 2 * bw := by
    have h := qBuildEqConstBE_gates_len qb posW 0; rw [hpl] at h; exact h
  have h1N : q1.1.nextWire ≤ qb.nextWire + 2 * bw ∧ q1.2 < max 2 (qb.nextWire + 2 * bw) := by
    have h := qBuildEqConstBE_nextWire qb posW 0; rw [hpl] at h; exact h
  have h2St := qBuildGateMask_stats q1.1 q1.2 q1.2 3
  have h2S : q2.1.gates.length ≤ qb.gates.length + 2 * bw + 1 ∧
      q2.1.nextWire ≤ qb.nextWire + 2 * bw + 1 ∧ q2.2 < qb.nextWire + 2 * bw + 1 :=
    ⟨by linarith only [h2St.1, h1G], by linarith only [h2St.2.1, h1N.1],
     by linarith only [h2St.2.2, h1N.1]⟩
  have h3G : q3.1.gates.length ≤ q2.1.gates.length + 6 * bw := by
    have h := qBuildLtVecBE_gates_len q2.1 posW maxW; rw [hpl] at h; exact h
  have h3N : q3.1.nextWire ≤ q2.1.nextWire + 6 * bw ∧
      q3.2 < max 2 (q2.1.nextWire + 6 * bw) := by
    have h := qBuildLtVecBE_nextWire q2.1 posW maxW; rw [hpl] at h; exact h
  have h4G : q4.1.gates.length ≤ q3.1.gates.length + 2 * bw := by
    have h := qBuildEqVec_gates_len q3.1 posW maxW; rw [hpl] at h; exact h
  have h4N : q4.1.nextWire ≤ q3.1.nextWire + 2 * bw ∧
      q4.2 < max 2 (q3.1.nextWire + 2 * bw) := by
    have h := qBuildEqVec_nextWire q3.1 posW maxW; rw [hpl, hxl, min_self] at h
    exact ⟨le_of_eq h.1, h.2⟩
  have h5St := qBuildGateMask_stats q4.1 q3.2 q4.2 14
  have h6St := qBuildGateMask_stats q5.1 q2.2 q5.2 8
  have h6S : q6.1.gates.length ≤ qb.gates.length + 10 * bw + 3 ∧
      q6.1.nextWire ≤ qb.nextWire + 10 * bw + 3 ∧
      q5.2 < qb.nextWire + 10 * bw + 3 ∧ q6.2 < qb.nextWire + 10 * bw + 3 :=
    ⟨by linarith only [h6St.1, h5St.1, h4G, h3G, h2S.1],
     by linarith only [h6St.2.1, h5St.2.1, h4N.1, h3N.1, h2S.2.1],
     by linarith only [h5St.2.2, h4N.1, h3N.1, h2S.2.1],
     by linarith only [h6St.2.2, h5St.2.1, h4N.1, h3N.1, h2S.2.1]⟩
  have h7G : q7.1.gates.length ≤ q6.1.gates.length + 8 * bw ∧ q7.2.length = bw := by
    have h := qBuildSubVecBE_gates_len q6.1 posW oneW
    simp only [hpl, hol, min_self] at h
    change q7.1.gates.length ≤ q6.1.gates.length + bw + 7 * bw ∧ q7.2.length = bw at h
    exact ⟨by omega, h.2⟩
  have h7N : q7.1.nextWire ≤ q6.1.nextWire + 8 * bw := by
    have h := qBuildSubVecBE_nextWire q6.1 posW oneW
    simp only [hpl, hol] at h
    change q7.1.nextWire ≤ q6.1.nextWire + bw + 7 * bw ∧ _ at h
    omega
  have h8F := qbAddFold_stats q7.1 (hdrW.zip q7.2).reverse 0
  have h8S : q8.1.gates.length ≤ qb.gates.length + 25 * bw + 3 ∧
      q8.1.nextWire ≤ qb.nextWire + 25 * bw + 3 ∧ q8.2.length = bw := by
    dsimp only [q8]; split_ifs
    · dsimp only [qAddVecCInBE]
      have hrl : (hdrW.zip q7.2).reverse.length = bw := by
        rw [List.length_reverse, List.length_zip, hhl, h7G.2, min_self]
      rw [h8F.1, h8F.2.1, hrl]
      rw [List.length_reverse, h8F.2.2.2.1, hrl]
      omega
    · dsimp only; exact ⟨by omega, by omega, h7G.2⟩
  have h9G : q9.1.gates.length ≤ q8.1.gates.length + k * (2 * bw + 2) := by
    have h := qBuildSelectFromArray_gates_len q8.1 q8.2 tapeSlice
    rw [h8S.2.2, htl] at h; exact h
  have h9N : q9.1.nextWire ≤ q8.1.nextWire + k * (2 * bw + 2) ∧
      q9.2 < max 1 (q8.1.nextWire + k * (2 * bw + 2)) := by
    have h := qBuildSelectFromArray_nextWire q8.1 q8.2 tapeSlice
    rw [h8S.2.2, htl] at h; exact h
  have h2leW : 2 ≤ 2 ^ cfg.W := by linarith only [h32W]
  have h1leW : 1 ≤ 2 ^ cfg.W := by linarith only [h32W]
  have hK0 := Nat.zero_le (k * (2 * bw + 2))
  have hWireLt : q1.2 < 2 ^ cfg.W ∧ q3.2 < 2 ^ cfg.W ∧ q4.2 < 2 ^ cfg.W ∧
      q9.2 < 2 ^ cfg.W ∧ q9.1.gates.length + 6 ≤ maxGates ∧
      q9.1.nextWire + 6 < 2 ^ cfg.W :=
    ⟨lt_of_lt_of_le h1N.2 (max_le h2leW (by linarith only [hnwW, hK0])),
     lt_of_lt_of_le h3N.2 (max_le h2leW (by linarith only [h2S.2.1, hnwW, hK0])),
     lt_of_lt_of_le h4N.2 (max_le h2leW (by linarith only [h2S.2.1, h3N.1, hnwW, hK0])),
     lt_of_lt_of_le h9N.2 (max_le h1leW (by linarith only [h8S.2.1, hnwW])),
     by linarith only [h8S.1, h9G, hngLt],
     by linarith only [h8S.2.1, h9N.1, hnwW]⟩
  let InArrs := fun (s : MiniState) =>
    ArrOk cfg s.mem posPtr posW ∧ ArrOk cfg s.mem maxPtr maxW ∧
    ArrOk cfg s.mem onePtr oneW ∧ ArrOk cfg s.mem hdrPtr hdrW ∧
    ArrOk cfg s.mem tapePtr tapeSlice
  have hInArrsPres : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a =>
      BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 19)) s s' →
      InArrs s → InArrs s' := fun hfr ⟨hp, hx, ho, hh, ht⟩ =>
    ⟨arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact hpd j (by rw [← hpl]; exact hj) hb
        · have := hpOrig.1; omega) hp,
      arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact hxd j (by rw [← hxl]; exact hj) hb
        · have := hxOrig.1; omega) hx,
      arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact hod j (by rw [← hol]; exact hj) hb
        · have := hoOrig.1; omega) ho,
      arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact hhd j (by rw [← hhl]; exact hj) hb
        · have := hhOrig.1; omega) hh,
      arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact htd j (by rw [← htl]; exact hj) hb
        · have := htOrig.1; omega) ht⟩
  let St := fun (Mut' : ℕ → Prop) (env0 : Fin 19 → ℕ) (qb0 : QCircuitBuilder) (Δ0 : ℕ)
      (ex : MiniState → Prop) (s : MiniState) =>
    MutFrameInv cfg Mut' (builderMutOf baseL) dataBits witBits fp 19 s0 env0 vs cs Δ0 s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb0 ∧ ex s
  have mkG : ∀ (env0 : Fin 19 → ℕ) (iOut w1R w2R : Fin 19) (maskV : ℕ)
      (qb0 qb1 : QCircuitBuilder) (wOut Δ0 : ℕ) (ex : MiniState → Prop),
      env0 0 = bPtr → env0 1 = gatesPtr → env0 2 = maxGates →
      env0 w1R < 2 ^ cfg.W → env0 w2R < 2 ^ cfg.W →
      (∀ s s', MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨
          (fp ≤ a ∧ a < fp + 19)) s s' → ex s → ex s') →
      maskV < 16 → qb0.gates.length + 1 ≤ maxGates → qb0.nextWire + 1 < 2 ^ cfg.W →
      Δ0 + 420 ≤ qbTapeSymBodyMem bw k →
      qBuildGateMask qb0 (env0 w1R) (env0 w2R) maskV = (qb1, wOut) →
      MiniStateOk lib (qbTapeCall6 qbGateOff iOut.1 (.var w1R) (.var w2R) (.const maskV))
        cfg dataBits witBits (St Mut env0 qb0 Δ0 ex)
        (St Mut (Function.update env0 iOut wOut) qb1 (Δ0 + 410) ex) 220 := by
    intro env0 iOut w1R w2R maskV qb0 qb1 wOut Δ0 ex hb0 hg0 hm0 hw1W hw2W hexp hmk hng hnw
      hBud hRes
    exact qb_callGate hGate (iOut := iOut) (bReg := 0) (gReg := 1) (mReg := 2)
      (w1E := .var w1R) (w2E := .var w2R) (maskE := .const maskV)
      (envOf := readEnv fp 19) (Δ := Δ0)
      (by simp [argsMemCost, MiniExpr.memCost])
      (by simp [argsTimeCost, MiniExpr.timeCost])
      (fun s ⟨hfL, hbmL, _⟩ => by
        refine ⟨qb0, ?_⟩
        rw [miniFrameOk_readEnv_eq hfL.1]
        have hml := hfL.2.2
        have he1 : (MiniExpr.var w1R : MiniExpr 19).eval cfg witBits s.mem env0 = env0 w1R := rfl
        have he2 : (MiniExpr.var w2R : MiniExpr 19).eval cfg witBits s.mem env0 = env0 w2R := rfl
        dsimp only
        rw [hb0, hg0, hm0, he1, he2]
        dsimp only [MiniExpr.safe, MiniExpr.eval]
        exact ⟨hfL, trivial, trivial, lt_trans hmk h16W, hw1W, hw2W, hmk, hbmL, hng, hnw,
          hBM_mut' Mut (fun _ h => h), by linarith only [hml, hs0Max, hBud]⟩)
      (fun s s' qbL ⟨hfL, hbmL, hexL⟩ hbmQ hf' hfr hbm' => by
        rw [miniFrameOk_readEnv_eq hfL.1] at hbmQ hf' hfr hbm'
        rw [hb0, hg0, hm0] at hbmQ hfr hbm'
        have hqbEq := builderMemOk_unique hbmQ hbmL; subst hqbEq
        have he1 : (MiniExpr.var w1R : MiniExpr 19).eval cfg witBits s.mem env0 = env0 w1R := rfl
        have he2 : (MiniExpr.var w2R : MiniExpr 19).eval cfg witBits s.mem env0 = env0 w2R := rfl
        have heM : (MiniExpr.const maskV : MiniExpr 19).eval cfg witBits s.mem env0 = maskV := rfl
        have hNw := congrArg Prod.snd hRes
        simp only [qBuildGateMask, qBuildGate] at hNw
        change MutFrameInv cfg Mut (builderMutOf baseL) dataBits witBits fp 19 s0
          (Function.update env0 iOut qbL.nextWire) vs cs (Δ0 + 410) s' at hf'
        rw [hNw] at hf'
        change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
          (qBuildGateMask qbL (env0 w1R) (env0 w2R) maskV).1 at hbm'
        rw [hRes] at hbm'
        exact ⟨⟨hf'.1, hf'.2.1, by linarith only [hf'.2.2]⟩, hbm', hexp s s' hfr hexL⟩)
  let e0 : Fin 19 → ℕ := fun j => baseL.getD j.1 0
  let e1 := Function.update e0 11 q1.2
  let e2 := Function.update e1 12 q2.2
  let e3 := Function.update e2 17 q3.2
  let e4 := Function.update e3 11 q4.2
  let e5 := Function.update e4 11 q5.2
  let e6 := Function.update e5 12 q6.2
  have hC1 : MiniStateOk lib (qbTapeCall6 qbEqConstOff 11 (.var 3) (.var 7) (.const 0))
      cfg dataBits witBits (St Mut e0 qb 0 InArrs)
      (St Mut e1 q1.1 (bw * 1200 + 1120) InArrs) (bw * 700 + 1170) :=
    qb_callEqConstBE hEqC (_qbGateOff := qbGateOff) (_qbFoldOff := qbFoldOff)
      (iOut := 11) (bReg := 0) (gReg := 1) (mReg := 2)
      (xsE := .var 3) (nE := .var 7) (valE := .const 0)
      (envOf := readEnv fp 19) (Δ := 0) (maxLen := bw)
      (by decide) (by decide)
      (fun s ⟨hfL, hbmL, hiaL⟩ => by
        refine ⟨qb, posW, ?_⟩
        rw [miniFrameOk_readEnv_eq hfL.1]
        have hml := hfL.2.2
        have hExp : bw * 1200 + 1130 ≤ qbTapeSymBodyMem bw k := by
          dsimp only [qbTapeSymBodyMem]
          have h0 : 0 ≤ k * bw := Nat.zero_le _
          nlinarith only [h0]
        have h0 : 0 ≤ k * (2 * bw + 2) := Nat.zero_le _
        have he02 : e0 2 = maxGates := rfl
        have he07 : (MiniExpr.var 7 : MiniExpr 19).eval cfg witBits s.mem e0 = bw := rfl
        exact ⟨hfL, trivial, trivial, h0W, le_rfl, h0W, hpl, hiaL.1, hpd, hbmL,
          by rw [he02, he07]; linarith only [hngLt, h0, Nat.zero_le bw],
          by rw [he07]; linarith only [hnwW, h0, Nat.zero_le bw],
          hBM_mut' Mut (fun _ h => h), by linarith only [hml, hs0Max, hExp]⟩)
      (fun s s' qbL pL ⟨hfL, hbmL, hiaL⟩ hplL hpaQ hbmQ hf' hfr hbm' => by
        rw [miniFrameOk_readEnv_eq hfL.1] at hplL hpaQ hbmQ hf' hfr hbm'
        have hqbEq := builderMemOk_unique hbmQ hbmL
        have hpEq : pL = posW := List.ext_getElem (hplL.trans hpl.symm) fun j hj1 hj2 =>
          (hpaQ.2.2 j hj1).2.1.symm.trans (hiaL.1.2.2 j hj2).2.1
        subst hqbEq hpEq
        have hC : (MiniExpr.const 0 : MiniExpr 19).eval cfg witBits s.mem e0 = 0 := rfl
        rw [hC] at hf' hbm'
        exact ⟨⟨hf'.1, hf'.2.1, by linarith only [hf'.2.2]⟩, hbm', hInArrsPres hfr hiaL⟩)
  have hG1 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e1 12 11 11 3 q1.1 q2.1 q2.2 (bw * 1200 + 1120) InArrs rfl rfl rfl
    hWireLt.1 hWireLt.1 (fun _ _ hfr h => hInArrsPres hfr h) (by decide)
    (by
      have h0 : 0 ≤ k * (2 * bw + 2) := Nat.zero_le _
      linarith only [h1G, hngLt, h0, Nat.zero_le bw])
    (by
      have h0 : 0 ≤ k * (2 * bw + 2) := Nat.zero_le _
      linarith only [h1N.1, hnwW, h0, Nat.zero_le bw])
    (by dsimp only [qbTapeSymBodyMem]; linarith only [Nat.zero_le (k * bw), Nat.zero_le k]) rfl
  have hC2 : MiniStateOk lib (qbTapeCall6 qbLtOff 17 (.var 3) (.var 4) (.var 7))
      cfg dataBits witBits (St Mut e2 q2.1 (bw * 1200 + 1530) InArrs)
      (St Mut e3 q3.1 (bw * 3800 + 1900) InArrs) (bw * 1400 + 1520) :=
    qb_callLtVecBE hLt (iOut := 17) (bReg := 0) (gReg := 1) (mReg := 2)
      (xsE := .var 3) (ysE := .var 4) (nE := .var 7)
      (envOf := readEnv fp 19) (Δ := bw * 1200 + 1530) (maxLen := bw)
      (by decide) (by decide)
      (fun s ⟨hfL, hbmL, hiaL⟩ => by
        refine ⟨q2.1, posW, maxW, ?_⟩
        rw [miniFrameOk_readEnv_eq hfL.1]
        have hml := hfL.2.2
        have hExp : bw * 1200 + 1530 + bw * 2600 + 380 ≤ qbTapeSymBodyMem bw k := by
          dsimp only [qbTapeSymBodyMem]; linarith only [Nat.zero_le (k * bw), Nat.zero_le k]
        exact ⟨hfL, trivial, trivial, trivial, le_rfl, hpl, hxl, hiaL.1, hiaL.2.1, hpd, hxd,
          hbmL,
          show q2.1.gates.length + 6 * bw ≤ maxGates by linarith only [h2S.1, hngLt, hK0],
          show q2.1.nextWire + 6 * bw < 2 ^ cfg.W by linarith only [h2S.2.1, hnwW, hK0],
          hBM_mut' Mut (fun _ h => h),
          by linarith only [hml, hs0Max, hExp]⟩)
      (fun s s' qbL pL mL ⟨hfL, hbmL, hiaL⟩ hplL hxlL hpaQ hxaQ hbmQ hf' hfr hbm' => by
        rw [miniFrameOk_readEnv_eq hfL.1] at hplL hxlL hpaQ hxaQ hbmQ hf' hfr hbm'
        have hqbEq := builderMemOk_unique hbmQ hbmL
        have hpEq : pL = posW := List.ext_getElem (hplL.trans hpl.symm) fun j hj1 hj2 =>
          (hpaQ.2.2 j hj1).2.1.symm.trans (hiaL.1.2.2 j hj2).2.1
        have hxEq : mL = maxW := List.ext_getElem (hxlL.trans hxl.symm) fun j hj1 hj2 =>
          (hxaQ.2.2 j hj1).2.1.symm.trans (hiaL.2.1.2.2 j hj2).2.1
        subst hqbEq hpEq hxEq
        have hExp : bw * 1200 + 1530 + bw * 2600 + 370 = bw * 3800 + 1900 := by ring
        exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩, hbm',
          hInArrsPres hfr hiaL⟩)
  have hC3 : MiniStateOk lib (qbTapeCall6 qbEqVecOff 11 (.var 3) (.var 4) (.var 7))
      cfg dataBits witBits (St Mut e3 q3.1 (bw * 3800 + 1900) InArrs)
      (St Mut e4 q4.1 (bw * 4850 + 2560) InArrs) (bw * 600 + 870) :=
    qb_callEqVec hEq (iOut := 11) (bReg := 0) (gReg := 1) (mReg := 2)
      (xsE := .var 3) (ysE := .var 4) (nE := .var 7)
      (envOf := readEnv fp 19) (Δ := bw * 3800 + 1900) (maxLen := bw)
      (by decide) (by decide)
      (fun s ⟨hfL, hbmL, hiaL⟩ => by
        refine ⟨q3.1, posW, maxW, ?_⟩
        rw [miniFrameOk_readEnv_eq hfL.1]
        have hml := hfL.2.2
        have hExp : bw * 3800 + 1900 + bw * 1050 + 670 ≤ qbTapeSymBodyMem bw k := by
          dsimp only [qbTapeSymBodyMem]; linarith only [Nat.zero_le (k * bw), Nat.zero_le k]
        exact ⟨hfL, trivial, trivial, trivial, le_rfl, hpl, hxl, hiaL.1, hiaL.2.1, hpd, hxd,
          hbmL,
          show q3.1.gates.length + 2 * bw ≤ maxGates by linarith only [h2S.1, h3G, hngLt, hK0],
          show q3.1.nextWire + 2 * bw < 2 ^ cfg.W by linarith only [h2S.2.1, h3N.1, hnwW, hK0],
          hBM_mut' Mut (fun _ h => h),
          by linarith only [hml, hs0Max, hExp]⟩)
      (fun s s' qbL pL mL ⟨hfL, hbmL, hiaL⟩ hplL hxlL hpaQ hxaQ hbmQ hf' hfr hbm' => by
        rw [miniFrameOk_readEnv_eq hfL.1] at hplL hxlL hpaQ hxaQ hbmQ hf' hfr hbm'
        have hqbEq := builderMemOk_unique hbmQ hbmL
        have hpEq : pL = posW := List.ext_getElem (hplL.trans hpl.symm) fun j hj1 hj2 =>
          (hpaQ.2.2 j hj1).2.1.symm.trans (hiaL.1.2.2 j hj2).2.1
        have hxEq : mL = maxW := List.ext_getElem (hxlL.trans hxl.symm) fun j hj1 hj2 =>
          (hxaQ.2.2 j hj1).2.1.symm.trans (hiaL.2.1.2.2 j hj2).2.1
        subst hqbEq hpEq hxEq
        have hExp : bw * 3800 + 1900 + bw * 1050 + 660 = bw * 4850 + 2560 := by ring
        exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩, hbm',
          hInArrsPres hfr hiaL⟩)
  have hG2 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e4 11 17 11 14 q4.1 q5.1 q5.2 (bw * 4850 + 2560) InArrs rfl rfl rfl
    hWireLt.2.1 hWireLt.2.2.1 (fun _ _ hfr h => hInArrsPres hfr h) (by decide)
    (by linarith only [h2S.1, h3G, h4G, hngLt, hK0])
    (by linarith only [h2S.2.1, h3N.1, h4N.1, hnwW, hK0])
    (by dsimp only [qbTapeSymBodyMem]; linarith only [Nat.zero_le (k * bw), Nat.zero_le k]) rfl
  have hG3 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkG e5 12 12 11 8 q5.1 q6.1 q6.2 (bw * 4850 + 2970) InArrs rfl rfl rfl
    (by change q2.2 < 2 ^ cfg.W; linarith only [h2S.2.2, hnwW, hK0])
    (by change q5.2 < 2 ^ cfg.W; linarith only [h6S.2.2.1, hnwW, hK0])
    (fun _ _ hfr h => hInArrsPres hfr h) (by decide)
    (by linarith only [h5St.1, h2S.1, h3G, h4G, hngLt, hK0])
    (by linarith only [h5St.2.1, h2S.2.1, h3N.1, h4N.1, hnwW, hK0])
    (by dsimp only [qbTapeSymBodyMem]; linarith only [Nat.zero_le (k * bw), Nat.zero_le k]) rfl
  have hC4 : MiniStateOk lib (qbTapeCall6 qbSubOff 13 (.var 3) (.var 5) (.var 7))
      cfg dataBits witBits (St Mut e6 q6.1 (bw * 4850 + 3380) InArrs)
      (fun s => ∃ sub1Ptr, s0.mem.length ≤ sub1Ptr ∧
        St Mut (Function.update e6 13 sub1Ptr) q7.1 (bw * 8450 + 4140)
          (fun s => InArrs s ∧ ArrOk cfg s.mem sub1Ptr q7.2) s) (bw * 2000 + 2230) :=
    qb_callSubVec hSub (iOut := 13) (bReg := 0) (gReg := 1) (mReg := 2)
      (xsE := .var 3) (ysE := .var 5) (nE := .var 7)
      (envOf := readEnv fp 19) (Δ := bw * 4850 + 3380) (maxLen := bw)
      (by decide) (by decide)
      (fun s ⟨hfL, hbmL, hiaL⟩ => by
        refine ⟨q6.1, posW, oneW, ?_⟩
        rw [miniFrameOk_readEnv_eq hfL.1]
        have hml := hfL.2.2
        have hExp : bw * 4850 + 3380 + bw * 3600 + 770 ≤ qbTapeSymBodyMem bw k := by
          dsimp only [qbTapeSymBodyMem]; linarith only [Nat.zero_le (k * bw), Nat.zero_le k]
        exact ⟨hfL, trivial, trivial, trivial, le_rfl, hpl, hol, hiaL.1, hiaL.2.2.1,
          hpd, hod, hbmL,
          show q6.1.gates.length + 8 * bw ≤ maxGates by linarith only [h6S.1, hngLt, hK0],
          show q6.1.nextWire + 8 * bw < 2 ^ cfg.W by linarith only [h6S.2.1, hnwW, hK0],
          hBM_mut' Mut (fun _ h => h),
          by linarith only [hml, hs0Max, hExp]⟩)
      (fun s s' outPtr qbL pL oL ⟨hfL, hbmL, hiaL⟩ hplL holL hpaQ hoaQ hbmQ
          hf' hfr ho harr' hbm' => by
        rw [miniFrameOk_readEnv_eq hfL.1] at hplL holL hpaQ hoaQ hbmQ hf' hfr hbm'
        have hqbEq := builderMemOk_unique hbmQ hbmL
        have hpEq : pL = posW := List.ext_getElem (hplL.trans hpl.symm) fun j hj1 hj2 =>
          (hpaQ.2.2 j hj1).2.1.symm.trans (hiaL.1.2.2 j hj2).2.1
        have hoEq : oL = oneW := List.ext_getElem (holL.trans hol.symm) fun j hj1 hj2 =>
          (hoaQ.2.2 j hj1).2.1.symm.trans (hiaL.2.2.1.2.2 j hj2).2.1
        subst hqbEq hpEq hoEq
        have hExp : bw * 4850 + 3380 + bw * 3600 + 760 = bw * 8450 + 4140 := by ring
        refine ⟨outPtr, le_trans hfL.2.1.1 ho,
          ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩, hbm',
            hInArrsPres hfr hiaL, harr'⟩⟩)
  have hAfterSub1 : ∀ sub1Ptr : ℕ, s0.mem.length ≤ sub1Ptr →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.var 13 : MiniExpr 19).compile 0) (setLocalProg 0 14))
          (seqMini (seqMini ((MiniExpr.var 10 : MiniExpr 19).compile 0)
                (ifJzMini [] (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 6, .var 13,
                        .var 7, .const 0] : List (MiniExpr 19)))
                      (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 14)))))
            (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 14, .var 7, .var 8,
                    .var 9] : List (MiniExpr 19)))
                  (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 15)))
              (seqMini (qbTapeCall6 qbGateOff 17 (.var 15) (.var 15) (.const 3))
                (seqMini (qbTapeCall6 qbGateOff 16 (.var 11) (.var 11) (.const 3))
                  (seqMini (qbTapeCall6 qbGateOff 15 (.var 12) (.var 15) (.const 8))
                    (seqMini (qbTapeCall6 qbGateOff 17 (.var 12) (.var 17) (.const 8))
                      (seqMini (qbTapeCall6 qbGateOff 15 (.var 16) (.var 15) (.const 14))
                        (seqMini (qbTapeCall6 qbGateOff 17 (.var 16) (.var 17) (.const 14))
                          (seqMini (seqMini ((MiniExpr.const 2 : MiniExpr 19).compile 0)
                                (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 18)))
                            (seqMini (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0)
                                  (seqMini ((MiniExpr.var 15 : MiniExpr 19).compile 1)
                                    [⟨.store, 0⟩]))
                              (seqMini (seqMini ((MiniExpr.bin .add (.var 18) (.const 1) :
                                        MiniExpr 19).compile 0)
                                    (seqMini ((MiniExpr.var 17 : MiniExpr 19).compile 1)
                                      [⟨.store, 0⟩]))
                                (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0)
                                  freeFrameProg)))))))))))))
        cfg dataBits witBits
        (St Mut (Function.update e6 13 sub1Ptr) q7.1 (bw * 8450 + 4140)
          (fun s => InArrs s ∧ ArrOk cfg s.mem sub1Ptr q7.2))
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf baseL a ∨ (fp ≤ a ∧ a < fp + 19)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem baseL ∧
          QBTapeSymPost cfg orig.mem baseL s'.mem res)
        (k * bw * 700 + k * 1730 + bw * 2350 + 5135) := by
    intro sub1Ptr hSubS0
    let e7 := Function.update e6 13 sub1Ptr
    let ArrS1 := fun (s : MiniState) => InArrs s ∧ ArrOk cfg s.mem sub1Ptr q7.2
    have hArrS1Pres : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a =>
        BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + 19)) s s' →
        ArrS1 s → ArrS1 s' := fun hfr ⟨hia, hs1⟩ =>
      ⟨hInArrsPres hfr hia, arrOk_frameDisj hfr (fun j hj => by
        rintro (hb | hf_)
        · exact absurd (builderMemOk_mut_lt hqb0 hb) (by omega)
        · omega) hs1⟩
    let e8i := Function.update e7 14 sub1Ptr
    have hSIdx : MiniStateOk lib
        (seqMini ((MiniExpr.var 13 : MiniExpr 19).compile 0) (setLocalProg 0 14))
        cfg dataBits witBits (St Mut e7 q7.1 (bw * 8450 + 4140) ArrS1)
        (St Mut e8i q7.1 (bw * 8450 + 4158) ArrS1) 9 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 14) (e := .var 13) (envOf := readEnv fp 19)
          (Δ := bw * 8450 + 4140)
          (fun s ⟨hfL, _⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2
            have hmc : (MiniExpr.var 13 : MiniExpr 19).memCost = 8 := rfl
            have hExp : bw * 8450 + 4140 + 22 ≤ qbTapeSymBodyMem bw k := by
              dsimp only [qbTapeSymBodyMem]; linarith only [Nat.zero_le (k * bw), Nat.zero_le k]
            exact ⟨hfL, trivial, by rw [hmc]; linarith only [hml, hs0Max, hExp]⟩)
          (fun s s' ⟨hfL, hbmL, haS1⟩ hf' hfr => by
            have hev : (MiniExpr.var 13 : MiniExpr 19).eval cfg witBits s.mem (readEnv fp 19 s) =
                sub1Ptr := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
            rw [hev, miniFrameOk_readEnv_eq hfL.1] at hf'
            have hmc : (MiniExpr.var 13 : MiniExpr 19).memCost = 8 := rfl
            refine ⟨⟨hf'.1, hf'.2.1,
                by have h := hf'.2.2; rw [hmc] at h; linarith only [h]⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut (fun _ h => h) a ha).2.1)
                hbmL,
              hArrS1Pres ⟨hfr.1, fun a ha hne => hfr.2 a ha (fun h => hne (Or.inr h))⟩ haS1⟩))
    let IfPost : MiniState → Prop := fun s => ∃ idxPtr, s0.mem.length ≤ idxPtr ∧
      St Mut (Function.update e8i 14 idxPtr) q8.1 (bw * 11500 + 4556)
        (fun s => ArrS1 s ∧ ArrOk cfg s.mem idxPtr q8.2) s
    have hIf : MiniStateOk lib
        (seqMini ((MiniExpr.var 10 : MiniExpr 19).compile 0)
          (ifJzMini [] (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 6, .var 13,
              .var 7, .const 0] : List (MiniExpr 19)))
            (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 14)))))
        cfg dataBits witBits (St Mut e8i q7.1 (bw * 8450 + 4158) ArrS1)
        IfPost (bw * 1650 + 1786) := by
      intro code_ hxt_
      refine (miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have : (MiniExpr.var 10 : MiniExpr 19).timeCost = 4 := rfl; rw [this]; omega)
        (miniStateOk_ifExpr (lib := lib) (bThen := [])
          (bElse := seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 6, .var 13, .var 7,
              .const 0] : List (MiniExpr 19)))
            (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 14)))
          (P := St Mut e8i q7.1 (bw * 8450 + 4158) ArrS1) (Q := IfPost)
          (BThen := 0) (BElse := bw * 1650 + 1780) (fun _ => e8i) (.var 10) vs cs
          (fun s ⟨hfL, _⟩ => by
            have hml := hfL.2.2
            have hmc : (MiniExpr.var 10 : MiniExpr 19).memCost = 8 := rfl
            have hExp : bw * 8450 + 4158 + 8 + 12 ≤ qbTapeSymBodyMem bw k := by
              dsimp only [qbTapeSymBodyMem]; linarith only [Nat.zero_le (k * bw), Nat.zero_le k]
            exact ⟨hfL.1, trivial, by rw [hmc]; linarith only [hml, hs0Max, hExp]⟩)
          (miniStateOk_mono (P := IfPost)
            (P' := fun s => ∃ sa, St Mut e8i q7.1 (bw * 8450 + 4158) ArrS1 sa ∧
              (MiniExpr.var 10 : MiniExpr 19).eval cfg witBits sa.mem e8i = 0 ∧
              MiniFrameOk cfg Mut dataBits witBits s fp 19 e8i [] vs cs ∧
              MemFrame cfg.M (fun _ => False) sa s ∧
              s.mem.length ≤ sa.mem.length + (MiniExpr.var 10 : MiniExpr 19).memCost)
            (fun s ⟨sa, ⟨hfS, hbmS, haS1⟩, hev0, hfs, hfr, hml⟩ => by
            have hU0 : useHdr = 0 := hev0
            have hBF : useB = false := by dsimp only [useB]; simp [hU0]
            have hmc : (MiniExpr.var 10 : MiniExpr 19).memCost = 8 := rfl
            have hInv : MutFrameInv cfg Mut (builderMutOf baseL) dataBits witBits fp 19 s0
                (Function.update e8i 14 sub1Ptr) vs cs (bw * 11500 + 4556) s := by
              have hUpd : Function.update e8i 14 sub1Ptr = e8i := by
                funext ⟨j, hj⟩; match j with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
                | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
                | _ + 19 => omega
              rw [hUpd]
              have hInv0 : MutFrameInv cfg Mut (builderMutOf baseL) dataBits witBits fp 19 s0
                  e8i vs cs (bw * 8450 + 4166) s :=
                ⟨hfs, memFrame_false_to_mutFrame hfS.2.1 hfr,
                  by have := hfS.2.2; linarith only [this, hml, hmc]⟩
              exact mutFrameInv_mono_delta (by linarith only) hInv0
            have hQ8 : q8 = (q7.1, q7.2) := by dsimp only [q8]; rw [hBF]; rfl
            dsimp only [IfPost]; rw [hQ8]
            exact ⟨sub1Ptr, hSubS0, hInv, builderMemOk_frameFalse hfr hbmS,
              hArrS1Pres ⟨hfr.1, fun a ha _ hneM => hfr.2 a ha (fun h => h.elim) hneM⟩ haS1,
              arrOk_frameFalse hfr haS1.2⟩) (fun _ h => h) le_rfl miniStateOk_nil)
          (by
            have hCallAdd : MiniStateOk lib
                (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 6, .var 13, .var 7,
                    .const 0] : List (MiniExpr 19)))
                  (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 14)))
                cfg dataBits witBits
                (fun s => useB = true ∧ St Mut e8i q7.1 (bw * 8450 + 4166) ArrS1 s)
                IfPost (bw * 1650 + 1780) :=
              qb_callAddVecCIn hAdd (iOut := 14) (bReg := 0) (gReg := 1) (mReg := 2)
                (xsE := .var 6) (ysE := .var 13) (nE := .var 7) (cInE := .const 0)
                (envOf := readEnv fp 19) (Δ := bw * 8450 + 4166) (maxLen := bw)
                (by decide)
                (by decide)
                (fun s ⟨hBT, hfL, hbmL, haS1⟩ => by
                  refine ⟨q7.1, hdrW, q7.2, ?_⟩
                  rw [miniFrameOk_readEnv_eq hfL.1]
                  have hml := hfL.2.2
                  have hExp : bw * 8450 + 4166 + bw * 3050 + 400 ≤ qbTapeSymBodyMem bw k := by
                    dsimp only [qbTapeSymBodyMem]
                    linarith only [Nat.zero_le (k * bw), Nat.zero_le k]
                  have hs1D : ∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (sub1Ptr + j) :=
                    fun j hj hb => absurd (builderMemOk_mut_lt hqb0 hb) (by omega)
                  have hgl : q7.1.gates.length + 7 * bw ≤ maxGates := by
                    have h1 : q8 = qAddVecCInBE q7.1 hdrW q7.2 0 := by
                      dsimp only [q8]; rw [if_pos hBT]
                    have h2 : q8.1.gates.length = q7.1.gates.length + 7 * bw := by
                      rw [h1]; dsimp only [qAddVecCInBE]
                      rw [h8F.1, List.length_reverse, List.length_zip, hhl, h7G.2, min_self]
                    omega
                  have hnw : q7.1.nextWire + 7 * bw < 2 ^ cfg.W := by
                    have h1 : q8 = qAddVecCInBE q7.1 hdrW q7.2 0 := by
                      dsimp only [q8]; rw [if_pos hBT]
                    have h2 : q8.1.nextWire = q7.1.nextWire + 7 * bw := by
                      rw [h1]; dsimp only [qAddVecCInBE]
                      rw [h8F.2.1, List.length_reverse, List.length_zip, hhl, h7G.2, min_self]
                    omega
                  exact ⟨hfL, trivial, trivial, trivial, h0W, le_rfl, h0W, hhl, h7G.2,
                    haS1.1.2.2.2.1, haS1.2, hhd, hs1D, hbmL, hgl, hnw,
                    hBM_mut' Mut (fun _ h => h), by linarith only [hml, hs0Max, hExp]⟩)
                (fun s s' outPtr qbL hL s1L ⟨hBT, hfL, hbmL, haS1⟩ hhlL hs1L hhaQ hs1Q hbmQ
                    hf' hfr ho harr' hbm' => by
                  rw [miniFrameOk_readEnv_eq hfL.1] at hhlL hs1L hhaQ hs1Q hbmQ hf' hfr hbm'
                  have hqbEq := builderMemOk_unique hbmQ hbmL
                  have hhEq : hL = hdrW := List.ext_getElem (hhlL.trans hhl.symm) fun j hj1 hj2 =>
                    (hhaQ.2.2 j hj1).2.1.symm.trans (haS1.1.2.2.2.1.2.2 j hj2).2.1
                  have hs1Eq : s1L = q7.2 := List.ext_getElem (hs1L.trans h7G.2.symm)
                    fun j hj1 hj2 => (hs1Q.2.2 j hj1).2.1.symm.trans (haS1.2.2.2 j hj2).2.1
                  subst hqbEq hL s1L
                  have hQ8 : qAddVecCInBE q7.1 hdrW q7.2 0 = q8 := by
                    dsimp only [q8]; rw [if_pos hBT]
                  change ArrOk cfg s'.mem outPtr (qAddVecCInBE q7.1 hdrW q7.2 0).2 at harr'
                  change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
                    (qAddVecCInBE q7.1 hdrW q7.2 0).1 at hbm'
                  rw [hQ8] at harr' hbm'
                  have hExp : bw * 8450 + 4166 + bw * 3050 + 390 = bw * 11500 + 4556 := by ring
                  refine ⟨outPtr, le_trans hfL.2.1.1 ho,
                    ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩, hbm',
                      hArrS1Pres hfr haS1, harr'⟩⟩)
            intro code_ hxt_
            exact (miniStateOk_mono
              (P := fun s => useB = true ∧ St Mut e8i q7.1 (bw * 8450 + 4166) ArrS1 s)
              (P' := fun s => ∃ sa, St Mut e8i q7.1 (bw * 8450 + 4158) ArrS1 sa ∧
                (MiniExpr.var 10 : MiniExpr 19).eval cfg witBits sa.mem e8i ≠ 0 ∧
                MiniFrameOk cfg Mut dataBits witBits s fp 19 e8i [] vs cs ∧
                MemFrame cfg.M (fun _ => False) sa s ∧
                s.mem.length ≤ sa.mem.length + (MiniExpr.var 10 : MiniExpr 19).memCost)
              (fun s ⟨sa, ⟨hfS, hbmS, haS1⟩, hevnz, hfs, hfr, hml⟩ => by
              have hBT : useB = true := decide_eq_true (show useHdr ≠ 0 from hevnz)
              have hmc : (MiniExpr.var 10 : MiniExpr 19).memCost = 8 := rfl
              exact ⟨hBT, ⟨hfs, memFrame_false_to_mutFrame hfS.2.1 hfr,
                  by have := hfS.2.2; omega⟩,
                builderMemOk_frameFalse hfr hbmS,
                hArrS1Pres ⟨hfr.1, fun a ha _ hneM => hfr.2 a ha (fun h => h.elim) hneM⟩
                  haS1⟩)
              (fun _ h => h) le_rfl hCallAdd) hxt_)
          (fun _ ⟨idxP, _, hfL, _⟩ => by
            have hml := hfL.2.2
            have hExp : bw * 11500 + 4556 + 4 ≤ qbTapeSymBodyMem bw k := by
              dsimp only [qbTapeSymBodyMem]; linarith only [Nat.zero_le (k * bw), Nat.zero_le k]
            exact ⟨hfL.1.1.hLen, by linarith only [hml, hs0Max, hExp]⟩)
          (fun _ p ⟨idxP, hiS0, hfL, hbmL, haS1, hiaL⟩ =>
            ⟨idxP, hiS0, mutFrameInv_with_pc p hfL, hbmL, haS1, hiaL⟩))) hxt_
    have hAfterIdx : ∀ idxPtr : ℕ, s0.mem.length ≤ idxPtr →
        MiniStateOk lib
          (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 14, .var 7, .var 8,
                  .var 9] : List (MiniExpr 19)))
                (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 15)))
            (seqMini (qbTapeCall6 qbGateOff 17 (.var 15) (.var 15) (.const 3))
              (seqMini (qbTapeCall6 qbGateOff 16 (.var 11) (.var 11) (.const 3))
                (seqMini (qbTapeCall6 qbGateOff 15 (.var 12) (.var 15) (.const 8))
                  (seqMini (qbTapeCall6 qbGateOff 17 (.var 12) (.var 17) (.const 8))
                    (seqMini (qbTapeCall6 qbGateOff 15 (.var 16) (.var 15) (.const 14))
                      (seqMini (qbTapeCall6 qbGateOff 17 (.var 16) (.var 17) (.const 14))
                        (seqMini (seqMini ((MiniExpr.const 2 : MiniExpr 19).compile 0)
                              (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 18)))
                          (seqMini (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0)
                                (seqMini ((MiniExpr.var 15 : MiniExpr 19).compile 1)
                                  [⟨.store, 0⟩]))
                            (seqMini (seqMini ((MiniExpr.bin .add (.var 18) (.const 1) :
                                      MiniExpr 19).compile 0)
                                  (seqMini ((MiniExpr.var 17 : MiniExpr 19).compile 1)
                                    [⟨.store, 0⟩]))
                              (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0)
                                freeFrameProg)))))))))))
          cfg dataBits witBits
          (St Mut (Function.update e8i 14 idxPtr) q8.1 (bw * 11500 + 4556)
            (fun s => ArrS1 s ∧ ArrOk cfg s.mem idxPtr q8.2))
          (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
            MemFrame cfg.M (fun a => builderMutOf baseL a ∨ (fp ≤ a ∧ a < fp + 19)) s0 s' ∧
            s'.mem.length ≤ s0.mem.length + bodyMem baseL ∧
            QBTapeSymPost cfg orig.mem baseL s'.mem res)
          (k * bw * 700 + k * 1730 + bw * 700 + 3340) := by
      intro idxPtr hIdxS0
      let e8 := Function.update e8i 14 idxPtr
      let e9 := Function.update e8 15 q9.2
      have hCSel : MiniStateOk lib
          (seqMini (compileArgs 0
              ([.var 0, .var 1, .var 2, .var 14, .var 7, .var 8,
                .var 9] : List (MiniExpr 19)))
            (seqMini [⟨.call, qbSelectOff⟩] (setLocalProg 0 15))) cfg dataBits witBits
          (St Mut e8 q8.1 (bw * 11500 + 4556) (fun s => ArrS1 s ∧ ArrOk cfg s.mem idxPtr q8.2))
          (St Mut e9 q9.1 (k * bw * 1200 + k * 2200 + bw * 11500 + 5246) (fun _ => True))
          (k * bw * 700 + k * 1730 + bw * 700 + 1985) :=
        qb_callSelectArr hSel (iOut := 15) (bReg := 0) (gReg := 1) (mReg := 2)
          (idxE := .var 14) (idxLenE := .var 7) (arrE := .var 8) (arrLenE := .var 9)
          (envOf := readEnv fp 19) (Δ := bw * 11500 + 4556)
          (maxIdxLen := bw) (maxArrLen := k)
          (by decide) (by decide)
          (fun s ⟨hfL, hbmL, haS1, hiaL⟩ => by
            refine ⟨q8.1, q8.2, tapeSlice, ?_⟩
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2
            have hExp : bw * 11500 + 4556 + k * bw * 1200 + k * 2200 + 700 ≤
                qbTapeSymBodyMem bw k := by dsimp only [qbTapeSymBodyMem]; linarith only
            have hiD : ∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (idxPtr + j) :=
              fun j hj hb => absurd (builderMemOk_mut_lt hqb0 hb) (by omega)
            exact ⟨hfL, trivial, trivial, trivial, trivial, le_rfl, le_rfl, h8S.2.2, htl, hiaL,
              haS1.1.2.2.2.2, hiD, htd, hbmL,
              show q8.1.gates.length + k * (2 * bw + 2) ≤ maxGates by
                linarith only [h8S.1, hngLt],
              show q8.1.nextWire + k * (2 * bw + 2) < 2 ^ cfg.W by
                linarith only [h8S.2.1, hnwW],
              hBM_mut' Mut (fun _ h => h), by linarith only [hml, hs0Max, hExp]⟩)
          (fun s s' qbL iL tL ⟨hfL, hbmL, haS1, hiaL⟩ hilL htlL hiaQ htaQ hbmQ
              hf' hfr hbm' => by
            rw [miniFrameOk_readEnv_eq hfL.1] at hilL htlL hiaQ htaQ hbmQ hf' hfr hbm'
            have hqbEq := builderMemOk_unique hbmQ hbmL
            have hiEq : iL = q8.2 := List.ext_getElem (hilL.trans h8S.2.2.symm) fun j hj1 hj2 =>
              (hiaQ.2.2 j hj1).2.1.symm.trans (hiaL.2.2 j hj2).2.1
            have htEq : tL = tapeSlice := List.ext_getElem (htlL.trans htl.symm) fun j hj1 hj2 =>
              (htaQ.2.2 j hj1).2.1.symm.trans (haS1.1.2.2.2.2.2.2 j hj2).2.1
            subst hqbEq hiEq htEq
            have hExp : bw * 11500 + 4556 + k * bw * 1200 + k * 2200 + 690 =
                k * bw * 1200 + k * 2200 + bw * 11500 + 5246 := by ring
            exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩, hbm',
              trivial⟩)
      let e10 := Function.update e9 17 q10.2
      let e11 := Function.update e10 16 q11.2
      let e12 := Function.update e11 15 q12.2
      let e13 := Function.update e12 17 q13.2
      let e14 := Function.update e13 15 q14.2
      let e15 := Function.update e14 17 q15.2
      have h10St := qBuildGateMask_stats q9.1 q9.2 q9.2 3
      have h11St := qBuildGateMask_stats q10.1 q5.2 q5.2 3
      have h12St := qBuildGateMask_stats q11.1 q6.2 q9.2 8
      have h13St := qBuildGateMask_stats q12.1 q6.2 q10.2 8
      have h14St := qBuildGateMask_stats q13.1 q11.2 q12.2 14
      have h9G6 := hWireLt.2.2.2.2.1; have h9N6 := hWireLt.2.2.2.2.2
      have hq5W : q5.2 < 2 ^ cfg.W := by linarith only [h6S.2.2.1, hnwW, hK0]
      have hq6W : q6.2 < 2 ^ cfg.W := by linarith only [h6S.2.2.2, hnwW, hK0]
      have h15St := qBuildGateMask_stats q14.1 q11.2 q13.2 14
      have hAlP : MiniStateOk lib
          (seqMini ((MiniExpr.const 2 : MiniExpr 19).compile 0)
            (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 18))) cfg dataBits witBits
          (St Mut e15 q15.1 (k * bw * 1200 + k * 2200 + bw * 11500 + 7706) (fun _ => True))
          (fun s => ∃ pairPtr Mut', (∀ a, Mut a → Mut' a) ∧ s0.mem.length ≤ pairPtr ∧
            pairPtr + 2 ≤ s.mem.length ∧
            St Mut' (Function.update e15 18 pairPtr) q15.1
              (k * bw * 1200 + k * 2200 + bw * 11500 + 7722)
              (fun s => (∀ j, j < 2 → Mut' (pairPtr + j) ∧ pairPtr + j ≠ cfg.M)) s) 7 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_allocSet (i := 18) (lenE := .const 2) (envOf := readEnv fp 19)
            (Δ := k * bw * 1200 + k * 2200 + bw * 11500 + 7706)
            (fun s ⟨hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have hml := hfL.2.2
              have hmc : (MiniExpr.const 2 : MiniExpr 19).memCost = 2 := rfl
              have hExp : k * bw * 1200 + k * 2200 + bw * 11500 + 7706 + 22 ≤
                  qbTapeSymBodyMem bw k := by dsimp only [qbTapeSymBodyMem]; linarith only
              exact ⟨hfL, h2W,
                by dsimp only [MiniExpr.eval]; rw [hmc]; linarith only [hml, hs0Max, hExp]⟩)
            (fun s s' ptr ⟨hfL, hbmL, _⟩ hp1 _ hf' hfr hz => by
              rw [miniFrameOk_readEnv_eq hfL.1] at hf'
              have hmc : (MiniExpr.const 2 : MiniExpr 19).memCost = 2 := rfl
              have hpLen : ptr + 2 ≤ s'.mem.length :=
                Nat.succ_le_of_lt (getElem?_some_lt (hz 1 (by dsimp only [MiniExpr.eval]; decide)))
              refine ⟨ptr, fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + 2), fun _ h => Or.inl h,
                le_trans hfL.2.1.1 hp1, hpLen,
                ⟨hf'.1, hf'.2.1, by
                  have h := hf'.2.2; dsimp only [MiniExpr.eval] at h
                  rw [hmc] at h; linarith only [h]⟩,
                builderMemOk_frameDisj hfr (fun a ha => by
                  have := hMutB a (hmut0 a ha); omega) hbmL,
                fun j hj => ⟨Or.inr (by omega), by
                  intro hEqM; have hm := cfg.minAddr_ge; have hl := hfL.2.1.1
                  linarith only [hm, hl, hfpMin, hfpS0, hp1, hEqM]⟩⟩))
      have hAfterPair : ∀ (pairPtr : ℕ) (Mut' : ℕ → Prop),
          (∀ a, Mut a → Mut' a) → s0.mem.length ≤ pairPtr →
          MiniStateOk lib
            (seqMini (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0)
                  (seqMini ((MiniExpr.var 15 : MiniExpr 19).compile 1) [⟨.store, 0⟩]))
              (seqMini (seqMini ((MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 19).compile 0)
                    (seqMini ((MiniExpr.var 17 : MiniExpr 19).compile 1) [⟨.store, 0⟩]))
                (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0) freeFrameProg)))
            cfg dataBits witBits
            (fun s => pairPtr + 2 ≤ s.mem.length ∧
              St Mut' (Function.update e15 18 pairPtr) q15.1
                (k * bw * 1200 + k * 2200 + bw * 11500 + 7722)
                (fun s => (∀ j, j < 2 → Mut' (pairPtr + j) ∧ pairPtr + j ≠ cfg.M)) s)
            (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
              MemFrame cfg.M (fun a => builderMutOf baseL a ∨ (fp ≤ a ∧ a < fp + 19)) s0 s' ∧
              s'.mem.length ≤ s0.mem.length + bodyMem baseL ∧
              QBTapeSymPost cfg orig.mem baseL s'.mem res) 28 := by
        intro pairPtr Mut' hSM hPairS0
        let e16 := Function.update e15 18 pairPtr
        have hRet : MiniStateOk lib
            (seqMini ((MiniExpr.var 18 : MiniExpr 19).compile 0) freeFrameProg)
            cfg dataBits witBits
            (St Mut' e16 q15.1 (k * bw * 1200 + k * 2200 + bw * 11500 + 7758)
              (fun s => ArrOk cfg s.mem pairPtr [q14.2, q15.2]))
            (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
              MemFrame cfg.M (fun a => builderMutOf baseL a ∨ (fp ≤ a ∧ a < fp + 19)) s0 s' ∧
              s'.mem.length ≤ s0.mem.length + bodyMem baseL ∧
              QBTapeSymPost cfg orig.mem baseL s'.mem res) 6 := by
          intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' hst hcont'
          have hR : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
            mutStateOk_returnExpr_shrink (lib := lib) hSM hMutB
            (P := St Mut' e16 q15.1 (k * bw * 1200 + k * 2200 + bw * 11500 + 7758)
              (fun s => ArrOk cfg s.mem pairPtr [q14.2, q15.2]))
            (e := (.var 18 : MiniExpr 19)) (envOf := readEnv fp 19)
            (Δ := k * bw * 1200 + k * 2200 + bw * 11500 + 7758)
            (PostMem := fun _ a m' r' => QBTapeSymPost cfg orig.mem a m' r') (args := baseL)
            (fun s ⟨hf, _⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hml := hf.2.2
              have hmc : (MiniExpr.var 18 : MiniExpr 19).memCost = 8 := rfl
              have hExp : k * bw * 1200 + k * 2200 + bw * 11500 + 7758 + 8 + 12 ≤
                  qbTapeSymBodyMem bw k := by dsimp only [qbTapeSymBodyMem]; linarith only
              exact ⟨hf, trivial, by rw [hmc]; linarith only [hml, hs0Max, hExp]⟩)
            (fun s s' ⟨hf, hbm, hao⟩ _ hfrSelf _ => by
              have hev : (MiniExpr.var 18 : MiniExpr 19).eval cfg witBits s.mem (readEnv fp 19 s) =
                  pairPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
              rw [hev]
              refine ⟨bPtr, gatesPtr, maxGates, posPtr, maxPtr, onePtr, hdrPtr, bw, tapePtr, k,
                useHdr, pairPtr, rfl, rfl, le_trans hfrOrig.1 hPairS0,
                fun qb1 p1 x1 o1 h1 t1 hpl1 hxl1 hol1 hhl1 htl1 hp1 hx1 ho1 hh1 ht1 hqb1 => ?_⟩
              have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
              have hpEq : p1 = posW := List.ext_getElem (hpl1.trans hpl.symm) fun j hj1 hj2 =>
                (hp1.2.2 j hj1).2.1.symm.trans (hpOrig.2.2 j hj2).2.1
              have hxEq : x1 = maxW := List.ext_getElem (hxl1.trans hxl.symm) fun j hj1 hj2 =>
                (hx1.2.2 j hj1).2.1.symm.trans (hxOrig.2.2 j hj2).2.1
              have hoEq : o1 = oneW := List.ext_getElem (hol1.trans hol.symm) fun j hj1 hj2 =>
                (ho1.2.2 j hj1).2.1.symm.trans (hoOrig.2.2 j hj2).2.1
              have hhEq : h1 = hdrW := List.ext_getElem (hhl1.trans hhl.symm) fun j hj1 hj2 =>
                (hh1.2.2 j hj1).2.1.symm.trans (hhOrig.2.2 j hj2).2.1
              have htEq : t1 = tapeSlice := List.ext_getElem (htl1.trans htl.symm) fun j hj1 hj2 =>
                (ht1.2.2 j hj1).2.1.symm.trans (htOrig.2.2 j hj2).2.1
              subst hqbEq hpEq hxEq hoEq hhEq htEq
              rw [← hCoreEq]
              exact ⟨arrOk_frameFalse hfrSelf hao, builderMemOk_frameFalse hfrSelf hbm⟩)
          refine (miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
            (by decide) hR) he' hc' hrel' hlen' hpc' hst hcont'
          have hmc : (MiniExpr.var 18 : MiniExpr 19).memCost = 8 := rfl
          have hExp : k * bw * 1200 + k * 2200 + bw * 11500 + 7758 + 8 + 4 ≤
              qbTapeSymBodyMem bw k := by dsimp only [qbTapeSymBodyMem]; linarith only
          have hBM : bodyMem baseL = qbTapeSymBodyMem bw k := rfl
          exact ⟨res, hok, hfr, by rw [hBM]; rw [hmc] at hml; linarith only [hml, hExp], hpost⟩
        intro code_ hxt_
        exact (qbTapeSym_afterPair e15 q15.1 q14.2 q15.2 pairPtr _ hPairS0 hfpS0 h1W
          (by linarith only [h10St.2.1, h11St.2.1, h12St.2.1, h13St.2.1, h14St.2.2, h9N6])
          (by linarith only [h10St.2.1, h11St.2.1, h12St.2.1, h13St.2.1, h14St.2.1,
            h15St.2.2, h9N6]) hs0Max ⟨rfl, rfl⟩ (fun _ ha => builderMemOk_mut_lt hqb0 ha) hRet)
          hxt_
      have hGates : MiniStateOk lib _ cfg dataBits witBits _ _ (1320 + (7 + 28)) :=
        qbTapeSym_gates (St Mut) e9 q9.1 q5.2 q6.2 q9.2 _ _
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hq5W hq6W hWireLt.2.2.2.1 h9G6 h9N6 mkG
          (miniStateOk_seq hAlP
            fun {c2} he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨pP, M', hS, hS0, hlP, hSt⟩ hcont2 =>
              hAfterPair pP M' hS hS0 he2 hc2 hr2 hl2 hp2 ⟨hlP, hSt⟩ hcont2)
      intro code_ hxt_
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only)
        (miniStateOk_seq hCSel hGates)) hxt_
    intro code_ hxt_
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only)
      (miniStateOk_seq hSIdx (miniStateOk_seq hIf
        fun {c2} he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨idxP, hIS0, hSt⟩ hcont2 =>
          hAfterIdx idxP hIS0 he2 hc2 hr2 hl2 hp2 hSt hcont2))) hxt_
  have castT0 : ∀ {p P env q d1 ex B} (d2 : ℕ), d1 = d2 →
      MiniStateOk lib p cfg dataBits witBits P (St Mut env q d1 ex) B →
      MiniStateOk lib p cfg dataBits witBits P (St Mut env q d2 ex) B := fun _ hd h => hd ▸ h
  have hBodyAll : MiniStateOk lib (qbTapeSymBody qbGateOff qbEqConstOff qbLtOff qbEqVecOff
      qbSubOff qbAddVecOff qbSelectOff) cfg dataBits witBits (St Mut e0 qb 0 InArrs)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf baseL a ∨ (fp ≤ a ∧ a < fp + 19)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem baseL ∧
        QBTapeSymPost cfg orig.mem baseL s'.mem res) (bodyTime baseL) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [bodyTime, baseL, qbTapeSymBodyTime, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]; linarith only)
      (miniStateOk_seq hC1
      (miniStateOk_seq (castT0 (bw * 1200 + 1530) (by ring) hG1)
      (miniStateOk_seq hC2 (miniStateOk_seq hC3
      (miniStateOk_seq (castT0 (bw * 4850 + 2970) (by ring) hG2)
      (miniStateOk_seq (castT0 (bw * 4850 + 3380) (by ring) hG3)
      (miniStateOk_seq hC4
          fun {c2} he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨s1P, hS1S0, hSt⟩ hcont2 =>
            hAfterSub1 s1P hS1S0 he2 hc2 hr2 hl2 hp2 hSt hcont2)))))))
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hp0, hmsEq ▸ hx0,
    hmsEq ▸ ho0, hmsEq ▸ hh0, hmsEq ▸ ht0⟩ hcont

theorem qb_callTapeSym {lib : List MiniInstr}
    {qbGateOff qbEqConstOff qbLtOff qbEqVecOff qbSubOff qbAddVecOff qbSelectOff qbTapeOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hTS : MiniMutSubSpec (qbTapeSymCode qbGateOff qbEqConstOff qbLtOff qbEqVecOff qbSubOff
        qbAddVecOff qbSelectOff) lib qbTapeOff cfg dataBits witBits builderMutOf
      (QBTapeSymPre cfg) (QBTapeSymPost cfg)
      (fun a => qbTapeSymMem (a.getD 7 0) (a.getD 9 0))
      (fun a => qbTapeSymTime (a.getD 7 0) (a.getD 9 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K}
    {posE maxE oneE hdrE bwE tapeE kE useHdrE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxBw maxK : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg,
      posE, maxE, oneE, hdrE, bwE, tapeE, kE, useHdrE] ≤ 88)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg,
      posE, maxE, oneE, hdrE, bwE, tapeE, kE, useHdrE] ≤ 44)
    (hP : ∀ s, P s → ∃ qb posW maxW oneW hdrW tapeSlice,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let posPtr := posE.eval cfg witBits s.mem env
      let maxPtr := maxE.eval cfg witBits s.mem env
      let onePtr := oneE.eval cfg witBits s.mem env
      let hdrPtr := hdrE.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let tapePtr := tapeE.eval cfg witBits s.mem env
      let k := kE.eval cfg witBits s.mem env
      let useHdr := useHdrE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      posE.safe cfg witBits s.mem env ∧ maxE.safe cfg witBits s.mem env ∧
      oneE.safe cfg witBits s.mem env ∧ hdrE.safe cfg witBits s.mem env ∧
      bwE.safe cfg witBits s.mem env ∧ tapeE.safe cfg witBits s.mem env ∧
      kE.safe cfg witBits s.mem env ∧ useHdrE.safe cfg witBits s.mem env ∧
      bw ≤ maxBw ∧ k ≤ maxK ∧ useHdr < 2 ^ cfg.W ∧
      posW.length = bw ∧ maxW.length = bw ∧ oneW.length = bw ∧ hdrW.length = bw ∧
      tapeSlice.length = k ∧
      ArrOk cfg s.mem posPtr posW ∧ ArrOk cfg s.mem maxPtr maxW ∧ ArrOk cfg s.mem onePtr oneW ∧
      ArrOk cfg s.mem hdrPtr hdrW ∧ ArrOk cfg s.mem tapePtr tapeSlice ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (posPtr + j)) ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (maxPtr + j)) ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (onePtr + j)) ∧
      (∀ j, j < bw → ¬ BuilderMut bPtr gatesPtr maxGates (hdrPtr + j)) ∧
      (∀ j, j < k → ¬ BuilderMut bPtr gatesPtr maxGates (tapePtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 25 * bw + k * (2 * bw + 2) + 9 ≤ maxGates ∧
      qb.nextWire + 25 * bw + k * (2 * bw + 2) + 9 < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxK * maxBw * 1200 + maxK * 2200 + maxBw * 11500 + 8300 ≤ cfg.maxMem)
    (hQ : ∀ s s' pairPtr qb posW maxW oneW hdrW tapeSlice, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let posPtr := posE.eval cfg witBits s.mem env
      let maxPtr := maxE.eval cfg witBits s.mem env
      let onePtr := oneE.eval cfg witBits s.mem env
      let hdrPtr := hdrE.eval cfg witBits s.mem env
      let bw := bwE.eval cfg witBits s.mem env
      let tapePtr := tapeE.eval cfg witBits s.mem env
      let k := kE.eval cfg witBits s.mem env
      let useHdr := useHdrE.eval cfg witBits s.mem env
      posW.length = bw → maxW.length = bw → oneW.length = bw → hdrW.length = bw →
      tapeSlice.length = k →
      ArrOk cfg s.mem posPtr posW → ArrOk cfg s.mem maxPtr maxW → ArrOk cfg s.mem onePtr oneW →
      ArrOk cfg s.mem hdrPtr hdrW → ArrOk cfg s.mem tapePtr tapeSlice →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', sHi, sLo) := qTapeSymCore qb posW maxW oneW hdrW tapeSlice (useHdr ≠ 0)
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut pairPtr)
        vs cs (Δ + maxK * maxBw * 1200 + maxK * 2200 + maxBw * 11500 + 8290) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      s.mem.length ≤ pairPtr →
      ArrOk cfg s'.mem pairPtr [sHi, sLo] →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg,
        posE, maxE, oneE, hdrE, bwE, tapeE, kE, useHdrE])
        (seqMini [⟨.call, qbTapeOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q
      (maxK * maxBw * 700 + maxK * 1730 + maxBw * 7050 + 11850) := by
  let argEs : List (MiniExpr K) :=
    [.var bReg, .var gReg, .var mReg, posE, maxE, oneE, hdrE, bwE, tapeE, kE, useHdrE]
  have hAM : argsMemCost argEs ≤ 88 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 44 := hArgsTime
  have hTm :
      argsTimeCost argEs + (maxK * maxBw * 700 + maxK * 1730 + maxBw * 7050 + 11790) + 7 ≤
        maxK * maxBw * 700 + maxK * 1730 + maxBw * 7050 + 11850 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hTS (fun _ _ _ hfr => qbTapeSymPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbTapeSymPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbTapeSymPost_frame h01)
    (fun _ _ _ _ _ _ hfp0 hdisj hfr => qbTapeSymPost_set hfp0 hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxK * maxBw * 1200 + maxK * 2200 + maxBw * 11500 + 8190)
    (maxTime := maxK * maxBw * 700 + maxK * 1730 + maxBw * 7050 + 11790)
    (fun s hs => by
      obtain ⟨qb, posW, maxW, oneW, hdrW, tapeSlice, hf, hps, hxs, hos, hhs, hbws, hts, hks,
        hus, hmb, hmk, huW, hpl, hxl, hol, hhl, htl, hpa, hxa, hoa, hha, hta,
        hpd, hxd, hod, hhd, htd, hqb, hng, hnw, hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, posE.eval cfg witBits s.mem (envOf s),
            maxE.eval cfg witBits s.mem (envOf s), oneE.eval cfg witBits s.mem (envOf s),
            hdrE.eval cfg witBits s.mem (envOf s), bwE.eval cfg witBits s.mem (envOf s),
            tapeE.eval cfg witBits s.mem (envOf s), kE.eval cfg witBits s.mem (envOf s),
            useHdrE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hps, hxs, hos, hhs, hbws, hts, hks, hus]
      have hmul := Nat.mul_le_mul hmk hmb
      refine ⟨hf, hSafe, fun a ha' => ?_,
        ⟨_, _, _, _, _, _, _, _, _, _, _, qb, posW, maxW, oneW, hdrW, tapeSlice, hEv, huW,
          hpl, hxl, hol, hhl, htl, hpa, hxa, hoa, hha, hta, hpd, hxd, hod, hhd, htd,
          hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbTapeSymMem, qbTapeSymBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbTapeSymTime, qbTapeSymBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbTapeSymMem, qbTapeSymBodyMem] at hmm ⊢; nlinarith⟩
      dsimp only [builderMutOf] at ha'; rw [hEv] at ha'; exact hmut a (by simpa using ha'))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, posW, maxW, oneW, hdrW, tapeSlice, _, _, _, _, _, _, _, _, _, _, _, _,
        hpl, hxl, hol, hhl, htl, hpa, hxa, hoa, hha, hta, _, _, _, _, _, hqb, _, _, _, _⟩ :=
        hP s hs
      rcases hpost with ⟨bP, gP, mG, pP, xP, oP, hP, bw', tP, k', uH', rP, ha, hr, ho, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, posE.eval cfg witBits s.mem (envOf s),
            maxE.eval cfg witBits s.mem (envOf s), oneE.eval cfg witBits s.mem (envOf s),
            hdrE.eval cfg witBits s.mem (envOf s), bwE.eval cfg witBits s.mem (envOf s),
            tapeE.eval cfg witBits s.mem (envOf s), kE.eval cfg witBits s.mem (envOf s),
            useHdrE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
      subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10; rw [hr] at hf'
      have hres := hfn qb posW maxW oneW hdrW tapeSlice hpl hxl hol hhl htl
        hpa hxa hoa hha hta hqb
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut rP) vs cs
          (Δ + maxK * maxBw * 1200 + maxK * 2200 + maxBw * 11500 + 8290) s' :=
        ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' rP qb posW maxW oneW hdrW tapeSlice hs hpl hxl hol hhl htl
        hpa hxa hoa hha hta hqb hf'' hfr' ho hres.1 hres.2))) hxt_


end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
