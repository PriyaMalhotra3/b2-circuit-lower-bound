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

public import Superlinear.ComputationBridge.T5SchedulePart1

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section MiniMutHelper

/-- Mutable-heap subroutine contract inside `lib` at `entryOff`. Caller passes proof that all
addresses in `MutOf args` lie in `Mut`; subroutine guarantees `MemFrame cfg.M (MutOf args)`. -/
def MiniMutSubSpec (sub lib : List MiniInstr) (entryOff : ℕ) (cfg : MiniCfg)
    (dataBits witBits : ℕ → Bool)
    (MutOf : List ℕ → ℕ → Prop)
    (PreMem : List ℕ → List ℕ → Prop)
    (PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop)
    (MemExtra TimeCost : List ℕ → ℕ) : Prop :=
  entryOff + sub.length + 1 ≤ lib.length ∧
  MiniRelocatesTo (sub ++ [⟨.ret, 0⟩]) lib entryOff ∧
  ∀ {code : List MiniInstr} {ms : MiniState} {b : Bool} {remFuel : ℕ}
    {r : ℕ} {args vs cs : List ℕ} {Mut : ℕ → Prop},
    code.length = cfg.codeLen →
    CodeExtends lib code →
    ms.pc = entryOff →
    MiniMachineOk cfg Mut dataBits witBits ms (args ++ vs) (r :: cs) →
    (∀ a, MutOf args a → Mut a) →
    PreMem ms.mem args →
    ms.mem.length + MemExtra args + 4 ≤ cfg.maxMem →
    (∀ ms' res, ms'.pc = r →
      MiniMachineOk cfg Mut dataBits witBits ms' (res ++ vs) cs →
      MemFrame cfg.M (MutOf args) ms ms' →
      ms'.mem.length ≤ ms.mem.length + MemExtra args →
      PostMem ms.mem args ms'.mem res →
      MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms' b remFuel) →
    MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms b (TimeCost args + 1 + remFuel)

theorem miniMutSubSpec_mono_lib {sub lib1 lib2 : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {MutOf : List ℕ → ℕ → Prop}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hext : CodeExtends lib1 lib2)
    (h : MiniMutSubSpec sub lib1 entryOff cfg dataBits witBits MutOf PreMem PostMem
      MemExtra TimeCost) :
    MiniMutSubSpec sub lib2 entryOff cfg dataBits witBits MutOf PreMem PostMem
      MemExtra TimeCost :=
  ⟨le_trans h.1 hext.1, miniRelocatesTo_of_codeExtends h.2.1 hext,
    fun hc h2 => h.2.2 hc (codeExtends_trans hext h2)⟩

theorem miniMutSubSpec_of_execBlockOk {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (MutOf : List ℕ → ℕ → Prop)
    (PreMem : List ℕ → List ℕ → Prop)
    (PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop)
    (MemExtra TimeCost : List ℕ → ℕ)
    (hLen : entryOff + sub.length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (sub ++ [⟨.ret, 0⟩]) lib entryOff)
    (hOk : ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib sub cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, MutOf args a → Mut a) ∧
          PreMem s.mem args ∧ s.mem.length + MemExtra args + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (MutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + MemExtra args ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => TimeCost args)) :
    MiniMutSubSpec sub lib entryOff cfg dataBits witBits MutOf PreMem PostMem
      MemExtra TimeCost := by
  refine ⟨hLen, hRel, fun {code ms b remFuel r args vs cs Mut} hc hext hpc hok hmut hpre hmm
      hcont => ?_⟩
  have hrelCode := miniRelocatesTo_of_codeExtends hRel hext
  have hlenSub : entryOff + sub.length + 1 ≤ cfg.codeLen := by have := hext.1; omega
  have hrelSub : MiniRelocatesTo sub code entryOff := by
    refine ⟨by have := hrelCode.1; simp at this; omega, fun i hi => ?_⟩
    have hi' : i < (sub ++ ([⟨.ret, 0⟩] : List MiniInstr)).length := by simp; omega
    simpa [List.getElem_append_left hi] using hrelCode.2 i hi'
  have hiRet : code[entryOff + sub.length]? = some ⟨.ret, 0⟩ := by
    have hidx : sub.length < (sub ++ ([⟨.ret, 0⟩] : List MiniInstr)).length := by simp
    simpa [shiftMiniLocal] using hrelCode.2 sub.length hidx
  rw [show TimeCost args + 1 + remFuel = TimeCost args + (1 + remFuel) by omega]
  refine (hOk Mut args vs r cs hext) hc hrelSub hlenSub hpc ⟨hok, hmut, hpre, hmm⟩ ?_
  rintro s1 hpc1 ⟨res, hok1, hf1, hml1, hmm1, hpost1⟩
  obtain ⟨_, hrD, _, hcsp0, hcsp1Lt, _⟩ := miniStack_pop cfg.one_le_minAddr hok1.hCStack
  have hpc1Lt : s1.pc < code.length := by have := hrelCode.1; simp at this; omega
  have hpc1W : s1.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code s1 := by
    refine ⟨by rw [hc]; exact hok1.hLen, hpc1Lt, hpc1W, hmm1,
      lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    have hbang : code[s1.pc]! = ⟨.ret, 0⟩ := by
      have : code[s1.pc]? = some ⟨.ret, 0⟩ := by rwa [hpc1]
      rw [List.getElem!_eq_getElem?_getD, this]; rfl
    rw [hbang]; exact ⟨hcsp0, hcsp1Lt⟩
  obtain ⟨_, hok2, _, _⟩ := miniMachineOk_callPop hok1
  let ms' := { (miniCallPop s1).2 with pc := r }
  have hstep : stepMini cfg.M cfg.wLen code s1 = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    have hcodeRet : code[s1.pc]? = some ⟨.ret, 0⟩ := by rwa [hpc1]
    rw [hcodeRet]; dsimp only [miniCallPop]; rw [hrD]
  have hf2 : MemFrame cfg.M (fun _ => False) s1 ms' :=
    ⟨le_of_eq (by simp [ms', miniCallPop]), fun _ _ _ _ => by simp [ms', miniCallPop]⟩
  have hfAll : MemFrame cfg.M (MutOf args) ms ms' :=
    ⟨le_trans hf1.1 hf2.1, fun a ha hna hneM =>
      (hf2.2 a (lt_of_lt_of_le ha hf1.1) (fun h => h) hneM).trans (hf1.2 a ha hna hneM)⟩
  have hml2 : ms'.mem.length ≤ ms.mem.length + MemExtra args := by
    have : ms'.mem.length = s1.mem.length := by simp [ms', miniCallPop]
    omega
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep
    (hcont ms' res rfl hok2 hfAll hml2 (by simpa [ms', miniCallPop] using hpost1))

theorem miniMutSubSpec_appendSubLib {lib sub : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (MutOf : List ℕ → ℕ → Prop)
    (PreMem : List ℕ → List ℕ → Prop)
    (PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop)
    (MemExtra TimeCost : List ℕ → ℕ)
    (hOk : ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk (appendSubLib lib sub) sub cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, MutOf args a → Mut a) ∧
          PreMem s.mem args ∧ s.mem.length + MemExtra args + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (MutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + MemExtra args ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => TimeCost args)) :
    MiniMutSubSpec sub (appendSubLib lib sub) lib.length cfg dataBits witBits MutOf PreMem PostMem
      MemExtra TimeCost :=
  miniMutSubSpec_of_execBlockOk MutOf PreMem PostMem MemExtra TimeCost
    (appendSubLib_len_le lib sub) miniRelocatesTo_append_right hOk

theorem miniMutBlockOk_call {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop}
    {MutOf : List ℕ → ℕ → Prop}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniMutSubSpec sub lib entryOff cfg dataBits witBits MutOf PreMem PostMem
      MemExtra TimeCost)
    (hPrePush : ∀ m a vs cs pc0, MiniMachineOk cfg Mut dataBits witBits
      { m with pc := pc0 } (a ++ vs) cs → PreMem m.mem a →
      PreMem (miniCallPush cfg.M (pc0 + 1) m).mem a)
    (hPostFrame : ∀ m0 m1 m2 a res,
      MemFrame cfg.M (fun _ => False) m0 m1 → MemFrame cfg.M (MutOf a) m1 m2 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (args vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.call, entryOff⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) cs ∧
        (∀ a, MutOf args a → Mut a) ∧
        PreMem s.mem args ∧ s.mem.length + MemExtra args + 6 ≤ cfg.maxMem)
      (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (MutOf args) s s' ∧
        s'.mem.length ≤ s.mem.length + MemExtra args + 2 ∧
        PostMem s.mem args s'.mem res)
      (fun _ => TimeCost args + 2) := by
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hok, hmut, hpre, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hentryW : entryOff < 2 ^ cfg.W := by
    have := hSub.1; have := hext.1; have := cfg.hCLW; omega
  have hcodePc : code[ms.pc]? = some ⟨.call, entryOff⟩ := by
    simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.call, entryOff⟩ := by
    rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, by omega,
      lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨hentryW, by omega⟩
  obtain ⟨hok1, hf1, hm1⟩ := miniMachineOk_callPush hok hpcW (by omega) entryOff
  let ms1 := { miniCallPush cfg.M (ms.pc + 1) ms with pc := entryOff }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms1 := by
    dsimp only [stepMini, ms1]; rw [hcodePc]
  have hpre1 : PreMem ms1.mem args := by
    have hmsEq : { ms with pc := ms.pc } = ms := by cases ms; rfl
    exact hPrePush ms args vs cs ms.pc (hmsEq ▸ hok) hpre
  have hmm1 : ms1.mem.length + MemExtra args + 4 ≤ cfg.maxMem := by
    have : ms1.mem.length = ms.mem.length + 2 := hm1; omega
  have hcall := hSub.2.2 hc hext rfl hok1 hmut hpre1 hmm1 (fun ms' res hpc' hok' hf2 hml2 hpost2 =>
    have hfAll : MemFrame cfg.M (MutOf args) ms ms' :=
      ⟨le_trans hf1.1 hf2.1, fun a ha hna hneM =>
        (hf2.2 a (lt_of_lt_of_le ha hf1.1) hna hneM).trans (hf1.2 a ha (fun h => h) hneM)⟩
    have hpostOut : PostMem ms.mem args ms'.mem res := hPostFrame ms ms1 ms' args res hf1 hf2 hpost2
    have hmlOut : ms'.mem.length ≤ ms.mem.length + MemExtra args + 2 := by
      have : ms1.mem.length = ms.mem.length + 2 := hm1; omega
    hcont ms' (by simpa [hpc] using hpc') ⟨res, hok', hfAll, hmlOut, hpostOut⟩)
  exact miniHaltsWith_mono (by dsimp only; omega) (miniHaltsWith_step hsafe hstep hcall)

theorem miniMutFrameOk_call {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    {MutOf : List ℕ → ℕ → Prop}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniMutSubSpec sub lib entryOff cfg dataBits witBits MutOf PreMem PostMem
      MemExtra TimeCost)
    (hPrePush : ∀ m a vs0 cs0 pc0, MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits
      { m with pc := pc0 } (a ++ vs0) cs0 → PreMem m.mem a →
      PreMem (miniCallPush cfg.M (pc0 + 1) m).mem a)
    (hPostFrame : ∀ m0 m1 m2 a res,
      MemFrame cfg.M (fun _ => False) m0 m1 → MemFrame cfg.M (MutOf a) m1 m2 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (env : Fin K → ℕ) (args stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.call, entryOff⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (args ++ stk) vs cs ∧
        (∀ a, MutOf args a → Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K)) ∧
        PreMem s.mem args ∧ s.mem.length + MemExtra args + 6 ≤ cfg.maxMem)
      (fun s s' => ∃ res, MiniFrameOk cfg Mut dataBits witBits s' fp K env (res ++ stk) vs cs ∧
        MemFrame cfg.M (MutOf args) s s' ∧
        s'.mem.length ≤ s.mem.length + MemExtra args + 2 ∧
        PostMem s.mem args s'.mem res)
      (fun _ => TimeCost args + 2) := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hmut, hpre, hmm⟩ hcont
  refine miniMutBlockOk_call (Mut := frameMut Mut fp K) hSub hPrePush hPostFrame
    args (stk ++ [fp] ++ vs) cs hext hc hrel hlen hpc
    ⟨by simpa [List.append_assoc] using hfok.1, fun a ha => Or.inl (hmut a ha).1, hpre, hmm⟩
    (fun ms' hpc' ⟨res, hok', hf', hml', hpost'⟩ => ?_)
  have hMinGe := cfg.minAddr_ge
  have hfpMin := hfok.2.1
  have hfpLen : fp + K ≤ ms'.mem.length := le_trans hfok.2.2.1 hf'.1
  have henv' : ∀ j : Fin K, ms'.mem[fp + j.1]? = some (env j) := by
    intro j
    have hjLt : fp + j.1 < ms.mem.length := by have := hfok.2.2.1; omega
    have hnf : ¬ MutOf args (fp + j.1) := fun h => (hmut (fp + j.1) h).2 (by omega)
    exact (hf'.2 (fp + j.1) hjLt hnf (by omega)).trans (hfok.2.2.2 j)
  exact hcont ms' hpc'
    ⟨res, ⟨by simpa [List.append_assoc] using hok', hfpMin, hfpLen, henv'⟩, hf', hml', hpost'⟩

theorem memFrame_false_to_mutFrame {M : ℕ} {P : ℕ → Prop} {s0 s1 s2 : MiniState}
    (hf01 : MemFrame M P s0 s1) (hf12 : MemFrame M (fun _ => False) s1 s2) :
    MemFrame M P s0 s2 :=
  ⟨le_trans hf01.1 hf12.1, fun a ha hna hneM =>
    (hf12.2 a (lt_of_lt_of_le ha hf01.1) (fun h => h) hneM).trans (hf01.2 a ha hna hneM)⟩

theorem memFrame_mut_to_mutFrame {M fp K : ℕ} {OrigMut : ℕ → Prop} {s0 s1 s2 : MiniState}
    (hf01 : MemFrame M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s1)
    (hf12 : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s1 s2) :
    MemFrame M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s2 :=
  ⟨le_trans hf01.1 hf12.1, fun a ha hna hneM =>
    (hf12.2 a (lt_of_lt_of_le ha hf01.1) (fun h => hna (Or.inr h)) hneM).trans
      (hf01.2 a ha hna hneM)⟩

theorem memFrame_set_mut {M fp K addr val : ℕ} {OrigMut : ℕ → Prop}
    {s0 ms m2 s' : MiniState}
    (hf0 : MemFrame M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 ms)
    (hfr12 : MemFrame M (fun _ => False) ms m2)
    (hge0 : OrigMut addr ∨ s0.mem.length ≤ addr)
    (hset : s'.mem = m2.mem.set addr val) :
    MemFrame M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s' := by
  refine ⟨by rw [hset, List.length_set]; exact le_trans hf0.1 hfr12.1, fun a ha hna hneM => ?_⟩
  have hneAddr : a ≠ addr := by
    rintro rfl
    rcases hge0 with ho | hle
    · exact hna (Or.inl ho)
    · omega
  rw [hset, List.getElem?_set_ne hneAddr.symm]
  have haMs : a < ms.mem.length := lt_of_lt_of_le ha hf0.1
  exact (hfr12.2 a haMs (fun h => h) hneM).trans (hf0.2 a ha hna hneM)

theorem memFrame_of_mut_alloc_frame {M fp K : ℕ} {OrigMut ChildMut : ℕ → Prop}
    {sEntry s0 s1 : MiniState}
    (hf0 : MemFrame M (fun _ => False) sEntry s0)
    (hfp : fp = sEntry.mem.length + 2)
    (hToChild : ∀ a, a < sEntry.mem.length → OrigMut a → ChildMut a)
    (hf01 : MemFrame M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s1) :
    MemFrame M ChildMut sEntry s1 := by
  refine ⟨le_trans hf0.1 hf01.1, fun a ha hnc hneM => ?_⟩
  have ha0 : a < s0.mem.length := lt_of_lt_of_le ha hf0.1
  have hnot : ¬ (OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) := by
    rintro (ho | hfr)
    · exact hnc (hToChild a ha ho)
    · rw [hfp] at hfr; omega
  exact (hf01.2 a ha0 hnot hneM).trans (hf0.2 a ha (fun h => h) hneM)

/-- Mutable-frame invariant inside a subroutine body starting from post-alloc state `s0`. -/
def MutFrameInv (cfg : MiniCfg) (Mut OrigMut : ℕ → Prop)
    (dataBits witBits : ℕ → Bool) (fp K : ℕ) (s0 : MiniState)
    (env : Fin K → ℕ) (vs cs : List ℕ) (memDelta : ℕ) (s : MiniState) : Prop :=
  MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
  MemFrame cfg.M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s ∧
  s.mem.length ≤ s0.mem.length + memDelta

theorem mutFrameInv_with_pc {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} {Δ : ℕ} {s : MiniState} (p : ℕ)
    (h : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s) :
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ { s with pc := p } :=
  ⟨miniFrameOk_with_pc p h.1, h.2.1, h.2.2⟩

theorem mutStateOk_setVar {lib : List MiniInstr} {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {i : Fin K} {e : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      e.safe cfg witBits s.mem (envOf s) ∧ s.mem.length + e.memCost + 14 ≤ cfg.maxMem)
    (hQ : ∀ s s', P s →
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
        (Function.update (envOf s) i (e.eval cfg witBits s.mem (envOf s))) vs cs
        (Δ + e.memCost + 10) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → Q s') :
    MiniStateOk lib (seqMini (e.compile 0) (setLocalProg 0 i.1)) cfg dataBits witBits P Q
      (e.timeCost + 5) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  have ⟨⟨hf, hf0, hml⟩, hs, hmm⟩ := hP ms hp
  exact (miniFrameOk_setVar (envOf ms) i e vs cs)
    hext hc hrel hlen hpc ⟨hf, hs, hmm⟩ fun ms' hpc' ⟨hf', hfr', hml'⟩ =>
    hcont ms' hpc' (hQ ms ms' hp ⟨hf', memFrame_mut_to_mutFrame hf0 hfr', by omega⟩ hfr')

theorem mutStateOk_allocSet {lib : List MiniInstr} {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {i : Fin K} {lenE : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      lenE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + lenE.eval cfg witBits s.mem (envOf s) + lenE.memCost + 18 ≤ cfg.maxMem)
    (hQ : ∀ s s' ptr, P s →
      let n := lenE.eval cfg witBits s.mem (envOf s)
      let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
      s.mem.length ≤ ptr → ptr ≤ s.mem.length + lenE.memCost →
      MutFrameInv cfg Mut' OrigMut dataBits witBits fp K s0 (Function.update (envOf s) i ptr)
        vs cs (Δ + n + lenE.memCost + 12) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      (∀ j, j < n → s'.mem[ptr + j]? = some 0) → Q s') :
    MiniStateOk lib (seqMini (lenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1)))
      cfg dataBits witBits P Q (lenE.timeCost + 6) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  have ⟨⟨hf, hf0, hml⟩, hsl, hmm⟩ := hP ms hp
  exact (miniFrameOk_allocSet (envOf ms) i lenE vs cs)
    hext hc hrel hlen hpc ⟨hf, hsl, hmm⟩
    fun ms' hpc' ⟨ptr, hp1, hp2, hf', hfr', hml', hz⟩ =>
      hcont ms' hpc' (hQ ms ms' ptr hp hp1 hp2
        ⟨hf', memFrame_mut_to_mutFrame hf0 hfr', by omega⟩ hfr' hz)

theorem mutStateOk_store {lib : List MiniInstr} {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {addrE valE : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      addrE.safe cfg witBits s.mem (envOf s) ∧
      valE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + addrE.memCost + valE.memCost + 12 ≤ cfg.maxMem ∧
      let addr := addrE.eval cfg witBits s.mem (envOf s)
      Mut addr ∧ ¬ (fp ≤ addr ∧ addr < fp + K) ∧
      (OrigMut addr ∨ s0.mem.length ≤ addr) ∧ addr < s.mem.length)
    (hQ : ∀ s s', P s →
      let addr := addrE.eval cfg witBits s.mem (envOf s)
      let val := valE.eval cfg witBits s.mem (envOf s)
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs
        (Δ + addrE.memCost + valE.memCost) s' →
      s'.mem.length ≤ s.mem.length + addrE.memCost + valE.memCost →
      (∀ idx, idx < s.mem.length → idx ≠ addr → idx ≠ cfg.M → s'.mem[idx]? = s.mem[idx]?) →
      s'.mem[addr]? = some val → Q s') :
    MiniStateOk lib
      (seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits P Q (addrE.timeCost + valE.timeCost + 1) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, hsA, hsV, hmm, hmut, hnout, hge0, hltMs⟩ := hP ms hp
  let addr := addrE.eval cfg witBits ms.mem (envOf ms)
  let val := valE.eval cfg witBits ms.mem (envOf ms)
  have h1 : MiniExecBlockOk lib (addrE.compile 0) cfg dataBits witBits
      (fun s => s = ms ∧ P s)
      (fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
      (fun _ => addrE.timeCost) :=
    (miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (envOf ms) addrE [] vs cs)
      |> miniExecBlockOk_mono (Pre' := fun s => s = ms ∧ P s)
        (Post' := fun _ s1 =>
          MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
        (fun _ h => by rw [h.1]; exact ⟨hf, hsA, by omega⟩)
        (fun _ _ ⟨heq, _⟩ ⟨hf1, hfr1, hm1⟩ =>
          ⟨by rw [heq] at hf1; exact hf1, by rw [heq] at hfr1; exact hfr1,
            by rw [heq] at hm1; exact hm1⟩)
        (fun _ _ => le_rfl)
  have h2 : MiniExecBlockOk lib (seqMini (valE.compile 1) [⟨.store, 0⟩]) cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
      (fun _ s' => MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf ms) vs cs
        (Δ + addrE.memCost + valE.memCost) s' ∧
        s'.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost ∧
        (∀ idx, idx < ms.mem.length → idx ≠ addr → idx ≠ cfg.M → s'.mem[idx]? = ms.mem[idx]?) ∧
        s'.mem[addr]? = some val)
      (fun _ => valE.timeCost + 1) := by
    have hVexpr : MiniExecBlockOk lib (valE.compile 1) cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K (envOf ms) [addr] vs cs ∧
          valE.safe cfg witBits s.mem (envOf ms) ∧ s.mem.length + valE.memCost + 12 ≤ cfg.maxMem)
        (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (envOf ms)
          (valE.eval cfg witBits s.mem (envOf ms) :: [addr]) vs cs ∧
          MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + valE.memCost)
        (fun _ => valE.timeCost) :=
      miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (envOf ms) valE [addr] vs cs
    have hSt : MiniExecBlockOk lib [⟨.store, 0⟩] cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K (envOf ms) [val, addr] vs cs ∧
          s.mem.length + 4 ≤ cfg.maxMem ∧ Mut addr ∧ ¬ (fp ≤ addr ∧ addr < fp + K))
        (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (envOf ms) [] vs cs ∧
          MemFrame cfg.M Mut s s' ∧ s'.mem.length = s.mem.length ∧
          s'.mem = s.mem.set addr val)
        (fun _ => 1) :=
      miniFrameOk_store (lib := lib) (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (envOf ms) (addr := addr)
        (val := val) [] vs cs
    have hV : MiniExecBlockOk lib (valE.compile 1) cfg dataBits witBits
        (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
        (fun _ m2 =>
          MiniFrameOk cfg Mut dataBits witBits m2 fp K (envOf ms) [val, addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms m2 ∧
          m2.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost)
        (fun _ => valE.timeCost) :=
      miniExecBlockOk_mono
        (fun s1 ⟨hf1, hfr1, hm1⟩ => ⟨hf1, (miniExpr_eval_memFrame hfr1 valE hsV).2, by omega⟩)
        (fun s1 m2 ⟨_, hfr1, hm1⟩ ⟨hf2, hfr2, hm2⟩ => by
          have hevV := (miniExpr_eval_memFrame hfr1 valE hsV).1
          change valE.eval cfg witBits s1.mem (envOf ms) = val at hevV
          rw [hevV] at hf2
          exact ⟨hf2, memFrame_trans hfr1 hfr2 (fun _ _ h => h), by omega⟩)
        (fun _ _ => le_rfl) hVexpr
    have hS : MiniExecBlockOk lib [⟨.store, 0⟩] cfg dataBits witBits
        (fun m2 =>
          MiniFrameOk cfg Mut dataBits witBits m2 fp K (envOf ms) [val, addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms m2 ∧
          m2.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost)
        (fun _ s' => MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf ms) vs cs
          (Δ + addrE.memCost + valE.memCost) s' ∧
          s'.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost ∧
          (∀ idx, idx < ms.mem.length → idx ≠ addr → idx ≠ cfg.M →
            s'.mem[idx]? = ms.mem[idx]?) ∧
          s'.mem[addr]? = some val)
        (fun _ => 1) :=
      miniExecBlockOk_mono
        (fun m2 ⟨hf2, _, hm12⟩ => ⟨hf2, by omega, hmut, hnout⟩)
        (fun m2 s' ⟨_, hfr12, hm12⟩ ⟨hf', _, hm', hset'⟩ => by
          have hfrAll := memFrame_set_mut hf0 hfr12 hge0 hset'
          have hltAddr : addr < m2.mem.length := lt_of_lt_of_le hltMs hfr12.1
          refine ⟨⟨hf', hfrAll, by omega⟩, by omega,
            fun idx hltIdx hne hneM => ?_, by rw [hset']; simp [hltAddr]⟩
          rw [hset', List.getElem?_set_ne hne.symm]
          exact hfr12.2 idx hltIdx (fun h => h) hneM)
        (fun _ _ => le_rfl) hSt
    intro c2 he2
    exact miniExecBlockOk_seq hV hS (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl) he2
  have h12 : MiniExecBlockOk lib
      (seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits (fun s => s = ms ∧ P s) (fun _ s' => Q s')
      (fun _ => addrE.timeCost + valE.timeCost + 1) :=
    fun {c'} he' =>
      miniExecBlockOk_seq (PostSeq := fun _ s' => Q s') h1 h2 (fun _ _ _ h => h)
        (fun s _ s' ⟨heqS, hsP⟩ _ ⟨hfInv, hlen', hpres, hval⟩ => by
          subst heqS; exact hQ s s' hsP hfInv hlen' hpres hval)
        (fun _ _ => by omega) (fun _ _ _ _ => le_rfl) he'
  exact miniHaltsWith_mono (by omega) (h12 hext hc hrel hlen hpc ⟨rfl, hp⟩ hcont)

theorem mem_len_le_of_store {cfg : MiniCfg} {s s' : MiniState} {addr val : ℕ}
    (hmin : cfg.minAddr ≤ s.mem.length) (haddr : addr < s.mem.length)
    (hpres : ∀ idx, idx < s.mem.length → idx ≠ addr → idx ≠ cfg.M →
      s'.mem[idx]? = s.mem[idx]?)
    (hval : s'.mem[addr]? = some val) : s.mem.length ≤ s'.mem.length := by
  have hM : cfg.M < s.mem.length - 1 := by have := cfg.minAddr_ge; omega
  have h1 : 1 ≤ s.mem.length := by omega
  by_cases heq : s.mem.length - 1 = addr
  · rw [← heq] at hval; have hlt := getElem?_some_lt hval; omega
  · have hs := hpres (s.mem.length - 1) (by omega) heq (by omega)
    rw [List.getElem?_eq_getElem (l := s.mem) (by omega)] at hs
    have hlt := getElem?_some_lt hs; omega

theorem miniFrameOk_allocSet_le {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} (env : Fin K → ℕ)
    (i : Fin K) (lenE : MiniExpr K) (vs cs : List ℕ) :
    MiniExecBlockOk lib
      (seqMini (lenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1))) cfg
      dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        lenE.safe cfg witBits s.mem env ∧
        s.mem.length + lenE.eval cfg witBits s.mem env + lenE.memCost + 18 ≤ cfg.maxMem)
      (fun s s' =>
        let n := lenE.eval cfg witBits s.mem env
        ∃ ptr, s.mem.length ≤ ptr ∧ ptr + n ≤ s'.mem.length ∧
          let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
          MiniFrameOk cfg Mut' dataBits witBits s' fp K (Function.update env i ptr) [] vs cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
          s'.mem.length ≤ s.mem.length + n + lenE.memCost + 12 ∧
          ∀ j, j < n → s'.mem[ptr + j]? = some 0)
      (fun _ => lenE.timeCost + 6) := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
  let n (s : MiniState) := lenE.eval cfg witBits s.mem env
  let PreA : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      lenE.safe cfg witBits s.mem env ∧
      s.mem.length + n s + lenE.memCost + 18 ≤ cfg.maxMem
  let Pre1 : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      lenE.safe cfg witBits s.mem env ∧ s.mem.length + lenE.memCost + 12 ≤ cfg.maxMem
  let Mid1 : MiniState → MiniState → Prop := fun s0 s1 =>
    MiniFrameOk cfg Mut dataBits witBits s1 fp K env [n s0] vs cs ∧
    MemFrame cfg.M (fun _ => False) s0 s1 ∧
    s1.mem.length ≤ s0.mem.length + lenE.memCost
  let Post23 : MiniState → MiniState → MiniState → Prop := fun s0 _ s3 =>
    ∃ ptr, s0.mem.length ≤ ptr ∧ ptr + n s0 ≤ s3.mem.length ∧
      let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n s0)
      MiniFrameOk cfg Mut' dataBits witBits s3 fp K (Function.update env i ptr) [] vs cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s3 ∧
      s3.mem.length ≤ s0.mem.length + n s0 + lenE.memCost + 12 ∧
      ∀ j, j < n s0 → s3.mem[ptr + j]? = some 0
  have h23 : ∀ s0, PreA s0 →
      MiniExecBlockOk lib (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1)) cfg dataBits witBits
        (Mid1 s0) (Post23 s0) (fun _ => 6) := by
    intro s0 ⟨hf0, _, hmm0⟩ code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' hp' hcont'
    let Pre2 : MiniState → Prop := fun s1 =>
      MiniFrameOk cfg Mut dataBits witBits s1 fp K env [n s0] vs cs ∧
        s1.mem.length + n s0 + 4 ≤ cfg.maxMem
    exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
      Pre2 (Post23 s0) (fun _ => 6) (Pre := Mid1 s0) (B1 := fun _ => 1) (B2 := fun _ => 5)
      (miniFrameOk_alloc env (n := n s0) [] vs cs)
      (fun s1 ⟨_, _, hm1⟩ =>
        let ptr := s1.mem.length
        let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n s0)
        miniExecBlockOk_mono
          (fun s2 ⟨hf2, _, hm2, _⟩ => ⟨hf2, by omega⟩)
          (fun _ _ _ h => h)
          (fun _ _ => le_rfl)
          (miniFrameOk_setLocal (Mut := Mut') (fp := fp) env i (v := ptr) [] vs cs))
      (fun s1 ⟨hf1, _, hm1⟩ => ⟨hf1, by omega⟩)
      (fun _ _ _ hm => hm)
      (fun s1 s2 s3 ⟨_, hf01, hm1⟩ ⟨_, hf12, hm2, hz2⟩ ⟨hf3, hf23, hm3⟩ => by
        let ptr := s1.mem.length
        have hMinGe := cfg.minAddr_ge
        have hf02 : MemFrame cfg.M (fun _ => False) s0 s2 :=
          memFrame_trans hf01 hf12 (fun _ _ h => h)
        have hf03 : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s3 :=
          ⟨le_trans hf02.1 hf23.1, fun a ha hna hneM =>
            (hf23.2 a (lt_of_lt_of_le ha hf02.1) hna hneM).trans (hf02.2 a ha (fun h => h) hneM)⟩
        have hz3 : ∀ j, j < n s0 → s3.mem[ptr + j]? = some 0 := by
          intro j hj
          have hlt2 : ptr + j < s2.mem.length := by omega
          have hptrLo : fp + K ≤ s1.mem.length := le_trans hf0.2.2.1 hf01.1
          have hnot : ¬ (fp ≤ ptr + j ∧ ptr + j < fp + K) := by dsimp only [ptr]; omega
          have hneM : ptr + j ≠ cfg.M := by have := hf0.2.1; dsimp only [ptr]; omega
          exact (hf23.2 (ptr + j) hlt2 hnot hneM).trans (hz2 j hj)
        exact ⟨ptr, hf01.1, by have := hf23.1; dsimp only [ptr]; omega, hf3, hf03, by omega, hz3⟩)
      (fun _ _ => by omega)
      (fun _ _ _ _ => by omega)) hext' hc' hrel' hlen' hpc' hp' hcont'
  exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
    Pre1 (fun s0 s3 => Post23 s0 s0 s3) (fun _ => lenE.timeCost + 6) (Pre := PreA)
    (B1 := fun _ => lenE.timeCost) (B2 := fun _ => 6)
    (miniFrameOk_expr env lenE [] vs cs) h23
    (fun _ ⟨hf0, hsL, hmm0⟩ => ⟨hf0, hsL, by omega⟩)
    (fun _ _ _ hm => hm)
    (fun _ _ _ _ _ h => h)
    (fun _ _ => by omega)
    (fun _ _ _ _ => by omega))
    hext hc hrel hlen hpc hp hcont

theorem miniStateOk_allocSet_le {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {i : Fin K} {lenE : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      lenE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + lenE.eval cfg witBits s.mem (envOf s) + lenE.memCost + 18 ≤ cfg.maxMem)
    (hQ : ∀ s s' ptr, P s →
      let n := lenE.eval cfg witBits s.mem (envOf s)
      let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
      s.mem.length ≤ ptr → ptr + n ≤ s'.mem.length →
      FrameInv cfg Mut' dataBits witBits fp K s0 (Function.update (envOf s) i ptr) vs cs
        (Δ + n + lenE.memCost + 12) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      (∀ j, j < n → s'.mem[ptr + j]? = some 0) → Q s') :
    MiniStateOk lib (seqMini (lenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1)))
      cfg dataBits witBits P Q (lenE.timeCost + 6) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  have ⟨⟨hf, hf0, hml⟩, hsl, hmm⟩ := hP ms hp
  exact (miniFrameOk_allocSet_le (envOf ms) i lenE vs cs)
    hext hc hrel hlen hpc ⟨hf, hsl, hmm⟩
    fun ms' hpc' ⟨ptr, hp1, hp2, hf', hfr', hml', hz⟩ =>
      hcont ms' hpc' (hQ ms ms' ptr hp hp1 hp2
        ⟨hf', memFrame_frameMut_trans hf0 hfr', by omega⟩ hfr' hz)

theorem mutStateOk_allocSet_le {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {i : Fin K} {lenE : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      lenE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + lenE.eval cfg witBits s.mem (envOf s) + lenE.memCost + 18 ≤ cfg.maxMem)
    (hQ : ∀ s s' ptr, P s →
      let n := lenE.eval cfg witBits s.mem (envOf s)
      let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
      s.mem.length ≤ ptr → ptr + n ≤ s'.mem.length →
      MutFrameInv cfg Mut' OrigMut dataBits witBits fp K s0 (Function.update (envOf s) i ptr)
        vs cs (Δ + n + lenE.memCost + 12) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      (∀ j, j < n → s'.mem[ptr + j]? = some 0) → Q s') :
    MiniStateOk lib (seqMini (lenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1)))
      cfg dataBits witBits P Q (lenE.timeCost + 6) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  have ⟨⟨hf, hf0, hml⟩, hsl, hmm⟩ := hP ms hp
  exact (miniFrameOk_allocSet_le (envOf ms) i lenE vs cs)
    hext hc hrel hlen hpc ⟨hf, hsl, hmm⟩
    fun ms' hpc' ⟨ptr, hp1, hp2, hf', hfr', hml', hz⟩ =>
      hcont ms' hpc' (hQ ms ms' ptr hp hp1 hp2
        ⟨hf', memFrame_mut_to_mutFrame hf0 hfr', by omega⟩ hfr' hz)

theorem mutStateOk_store_le {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {addrE valE : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      addrE.safe cfg witBits s.mem (envOf s) ∧
      valE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + addrE.memCost + valE.memCost + 12 ≤ cfg.maxMem ∧
      let addr := addrE.eval cfg witBits s.mem (envOf s)
      Mut addr ∧ ¬ (fp ≤ addr ∧ addr < fp + K) ∧
      (OrigMut addr ∨ s0.mem.length ≤ addr) ∧ addr < s.mem.length)
    (hQ : ∀ s s', P s →
      let addr := addrE.eval cfg witBits s.mem (envOf s)
      let val := valE.eval cfg witBits s.mem (envOf s)
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs
        (Δ + addrE.memCost + valE.memCost) s' →
      s.mem.length ≤ s'.mem.length →
      s'.mem.length ≤ s.mem.length + addrE.memCost + valE.memCost →
      (∀ idx, idx < s.mem.length → idx ≠ addr → idx ≠ cfg.M → s'.mem[idx]? = s.mem[idx]?) →
      s'.mem[addr]? = some val → Q s') :
    MiniStateOk lib
      (seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits P Q (addrE.timeCost + valE.timeCost + 1) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, hsA, hsV, hmm, hmut, hnout, hge0, hltMs⟩ := hP ms hp
  let addr := addrE.eval cfg witBits ms.mem (envOf ms)
  let val := valE.eval cfg witBits ms.mem (envOf ms)
  have h1 : MiniExecBlockOk lib (addrE.compile 0) cfg dataBits witBits
      (fun s => s = ms ∧ P s)
      (fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
      (fun _ => addrE.timeCost) :=
    (miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (envOf ms) addrE [] vs cs)
      |> miniExecBlockOk_mono (Pre' := fun s => s = ms ∧ P s)
        (Post' := fun _ s1 =>
          MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
        (fun _ h => by rw [h.1]; exact ⟨hf, hsA, by omega⟩)
        (fun _ _ ⟨heq, _⟩ ⟨hf1, hfr1, hm1⟩ =>
          ⟨by rw [heq] at hf1; exact hf1, by rw [heq] at hfr1; exact hfr1,
            by rw [heq] at hm1; exact hm1⟩)
        (fun _ _ => le_rfl)
  have h2 : MiniExecBlockOk lib (seqMini (valE.compile 1) [⟨.store, 0⟩]) cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
      (fun _ s' => MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf ms) vs cs
        (Δ + addrE.memCost + valE.memCost) s' ∧
        ms.mem.length ≤ s'.mem.length ∧
        s'.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost ∧
        (∀ idx, idx < ms.mem.length → idx ≠ addr → idx ≠ cfg.M → s'.mem[idx]? = ms.mem[idx]?) ∧
        s'.mem[addr]? = some val)
      (fun _ => valE.timeCost + 1) := by
    have hVexpr : MiniExecBlockOk lib (valE.compile 1) cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K (envOf ms) [addr] vs cs ∧
          valE.safe cfg witBits s.mem (envOf ms) ∧ s.mem.length + valE.memCost + 12 ≤ cfg.maxMem)
        (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (envOf ms)
          (valE.eval cfg witBits s.mem (envOf ms) :: [addr]) vs cs ∧
          MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length + valE.memCost)
        (fun _ => valE.timeCost) :=
      miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (envOf ms) valE [addr] vs cs
    have hSt : MiniExecBlockOk lib [⟨.store, 0⟩] cfg dataBits witBits
        (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K (envOf ms) [val, addr] vs cs ∧
          s.mem.length + 4 ≤ cfg.maxMem ∧ Mut addr ∧ ¬ (fp ≤ addr ∧ addr < fp + K))
        (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (envOf ms) [] vs cs ∧
          MemFrame cfg.M Mut s s' ∧ s'.mem.length = s.mem.length ∧
          s'.mem = s.mem.set addr val)
        (fun _ => 1) :=
      miniFrameOk_store (lib := lib) (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (envOf ms) (addr := addr)
        (val := val) [] vs cs
    have hV : MiniExecBlockOk lib (valE.compile 1) cfg dataBits witBits
        (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + addrE.memCost)
        (fun _ m2 =>
          MiniFrameOk cfg Mut dataBits witBits m2 fp K (envOf ms) [val, addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms m2 ∧
          m2.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost)
        (fun _ => valE.timeCost) :=
      miniExecBlockOk_mono
        (fun s1 ⟨hf1, hfr1, hm1⟩ => ⟨hf1, (miniExpr_eval_memFrame hfr1 valE hsV).2, by omega⟩)
        (fun s1 m2 ⟨_, hfr1, hm1⟩ ⟨hf2, hfr2, hm2⟩ => by
          have hevV := (miniExpr_eval_memFrame hfr1 valE hsV).1
          change valE.eval cfg witBits s1.mem (envOf ms) = val at hevV
          rw [hevV] at hf2
          exact ⟨hf2, memFrame_trans hfr1 hfr2 (fun _ _ h => h), by omega⟩)
        (fun _ _ => le_rfl) hVexpr
    have hS : MiniExecBlockOk lib [⟨.store, 0⟩] cfg dataBits witBits
        (fun m2 =>
          MiniFrameOk cfg Mut dataBits witBits m2 fp K (envOf ms) [val, addr] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms m2 ∧
          m2.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost)
        (fun _ s' => MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf ms) vs cs
          (Δ + addrE.memCost + valE.memCost) s' ∧
          ms.mem.length ≤ s'.mem.length ∧
          s'.mem.length ≤ ms.mem.length + addrE.memCost + valE.memCost ∧
          (∀ idx, idx < ms.mem.length → idx ≠ addr → idx ≠ cfg.M →
            s'.mem[idx]? = ms.mem[idx]?) ∧
          s'.mem[addr]? = some val)
        (fun _ => 1) :=
      miniExecBlockOk_mono
        (fun m2 ⟨hf2, _, hm12⟩ => ⟨hf2, by omega, hmut, hnout⟩)
        (fun m2 s' ⟨_, hfr12, hm12⟩ ⟨hf', _, hm', hset'⟩ => by
          have hfrAll := memFrame_set_mut hf0 hfr12 hge0 hset'
          have hltAddr : addr < m2.mem.length := lt_of_lt_of_le hltMs hfr12.1
          have hLenEq : s'.mem.length = m2.mem.length := by rw [hset', List.length_set]
          have := hfr12.1; have := hm'; have := hm12
          refine ⟨⟨hf', hfrAll, by omega⟩, by omega, by omega,
            fun idx hltIdx hne hneM => ?_, by rw [hset']; simp [hltAddr]⟩
          rw [hset', List.getElem?_set_ne hne.symm]
          exact hfr12.2 idx hltIdx (fun h => h) hneM)
        (fun _ _ => le_rfl) hSt
    intro c2 he2
    exact miniExecBlockOk_seq hV hS (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl) he2
  have h12 : MiniExecBlockOk lib
      (seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits (fun s => s = ms ∧ P s) (fun _ s' => Q s')
      (fun _ => addrE.timeCost + valE.timeCost + 1) :=
    fun {c'} he' =>
      miniExecBlockOk_seq (PostSeq := fun _ s' => Q s') h1 h2 (fun _ _ _ h => h)
        (fun s _ s' ⟨heqS, hsP⟩ _ ⟨hfInv, hgeL, hlen', hpres, hval⟩ => by
          subst heqS; exact hQ s s' hsP hfInv hgeL hlen' hpres hval)
        (fun _ _ => by omega) (fun _ _ _ _ => le_rfl) he'
  exact miniHaltsWith_mono (by omega) (h12 hext hc hrel hlen hpc ⟨rfl, hp⟩ hcont)

theorem mutStateOk_callSet {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hPreFrame : ∀ (m0 m1 : MiniState) a, MemFrame cfg.M (fun _ => False) m0 m1 →
      PreMem m0.mem a → PreMem m1.mem a)
    (hPrePush : ∀ (m : MiniState) a vs0 cs0 pc0,
      MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits { m with pc := pc0 } (a ++ vs0) cs0 →
      PreMem m.mem a → PreMem (miniCallPush cfg.M (pc0 + 1) m).mem a)
    (hPostFrame : ∀ (m0 m1 m2 : MiniState) a res,
      MemFrame cfg.M (fun _ => False) m0 m1 → MemFrame cfg.M (fun _ => False) m1 m2 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (hPostSet : ∀ (m0 m1 m2 : MiniState) a res, cfg.minAddr ≤ fp → fp + K ≤ m0.mem.length →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2 →
      PostMem m0.mem a m1.mem res → PostMem m0.mem a m2.mem res)
    (hResOne : ∀ m0 args m1 res, PostMem m0 args m1 res → res.length = 1)
    {i : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ maxExtra maxTime : ℕ}
    (hP : ∀ s, P s →
      let args := evalArgs cfg witBits s.mem (envOf s) argEs
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      argsSafe cfg witBits s.mem (envOf s) argEs ∧
      PreMem s.mem args ∧ MemExtra args ≤ maxExtra ∧ TimeCost args ≤ maxTime ∧
      s.mem.length + argsMemCost argEs + MemExtra args + 20 ≤ cfg.maxMem)
    (hQ : ∀ s s' retVal, P s →
      let args := evalArgs cfg witBits s.mem (envOf s) argEs
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
        (Function.update (envOf s) i retVal) vs cs
        (Δ + argsMemCost argEs + maxExtra + 12) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      PostMem s.mem args s'.mem [retVal] → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 argEs) (seqMini [⟨.call, entryOff⟩] (setLocalProg 0 i.1)))
      cfg dataBits witBits P Q (argsTimeCost argEs + maxTime + 7) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, has, hpre, hex, htm, hmm⟩ := hP ms hp
  refine miniHaltsWith_mono (by dsimp only; omega)
    ((miniFrameOk_callSet hSub hPreFrame hPrePush hPostFrame hPostSet hResOne
        (envOf ms) i argEs vs cs)
      hext hc hrel hlen hpc ⟨hf, has, hpre, hmm⟩ fun ms' hpc' ⟨rv, hf', hfr', hml', hp'⟩ =>
      hcont ms' hpc' (hQ ms ms' rv hp
        ⟨hf', memFrame_mut_to_mutFrame hf0 hfr', by omega⟩ hfr' hp'))

theorem mutStateOk_callMutSet {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ}
    {ChildMutOf : List ℕ → ℕ → Prop}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniMutSubSpec sub lib entryOff cfg dataBits witBits ChildMutOf PreMem PostMem
      MemExtra TimeCost)
    (hPreFrame : ∀ (m0 m1 : MiniState) a, MemFrame cfg.M (fun _ => False) m0 m1 →
      PreMem m0.mem a → PreMem m1.mem a)
    (hPrePush : ∀ (m : MiniState) a vs0 cs0 pc0,
      MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits { m with pc := pc0 } (a ++ vs0) cs0 →
      PreMem m.mem a → PreMem (miniCallPush cfg.M (pc0 + 1) m).mem a)
    (hPostFrame : ∀ (m0 m1 m2 : MiniState) a res,
      MemFrame cfg.M (fun _ => False) m0 m1 → MemFrame cfg.M (ChildMutOf a) m1 m2 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (hPostSet : ∀ (m0 m1 m2 : MiniState) a res, cfg.minAddr ≤ fp → fp + K ≤ m0.mem.length →
      (∀ x, ChildMutOf a x → ¬ (fp ≤ x ∧ x < fp + K)) →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2 →
      PostMem m0.mem a m1.mem res → PostMem m0.mem a m2.mem res)
    (hResOne : ∀ m0 args m1 res, PostMem m0 args m1 res → res.length = 1)
    {i : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ maxExtra maxTime : ℕ}
    (hP : ∀ s, P s →
      let args := evalArgs cfg witBits s.mem (envOf s) argEs
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      argsSafe cfg witBits s.mem (envOf s) argEs ∧
      (∀ a, ChildMutOf args a → Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧
        (a < s0.mem.length → OrigMut a)) ∧
      PreMem s.mem args ∧ MemExtra args ≤ maxExtra ∧ TimeCost args ≤ maxTime ∧
      s.mem.length + argsMemCost argEs + MemExtra args + 20 ≤ cfg.maxMem)
    (hQ : ∀ s s' retVal, P s →
      let args := evalArgs cfg witBits s.mem (envOf s) argEs
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
        (Function.update (envOf s) i retVal) vs cs
        (Δ + argsMemCost argEs + maxExtra + 12) s' →
      MemFrame cfg.M (fun a => ChildMutOf args a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      PostMem s.mem args s'.mem [retVal] → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 argEs) (seqMini [⟨.call, entryOff⟩] (setLocalProg 0 i.1)))
      cfg dataBits witBits P Q (argsTimeCost argEs + maxTime + 7) := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, has, hcm, hpre, hex, htm, hmm⟩ := hP ms hp
  let args := evalArgs cfg witBits ms.mem (envOf ms) argEs
  let env := envOf ms
  have hme : MemExtra args ≤ maxExtra := hex
  have hte : TimeCost args ≤ maxTime := htm
  have hmms : ms.mem.length + argsMemCost argEs + MemExtra args + 20 ≤ cfg.maxMem := hmm
  have h1 : MiniExecBlockOk lib (compileArgs 0 argEs) cfg dataBits witBits
      (fun s => s = ms ∧ P s)
      (fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env args vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + argsMemCost argEs)
      (fun _ => argsTimeCost argEs) :=
    (miniFrameOk_compileArgs (Mut := Mut) (fp := fp) env argEs [] vs cs)
      |> miniExecBlockOk_mono (Pre' := fun s => s = ms ∧ P s)
        (Post' := fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env args vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧
          s1.mem.length ≤ ms.mem.length + argsMemCost argEs)
        (fun _ h => by rw [h.1]; exact ⟨hf, has, by omega⟩)
        (fun _ _ ⟨heq, _⟩ ⟨hf1, hfr1, hm1⟩ =>
          ⟨by rw [heq] at hf1; simpa only [List.append_nil] using hf1,
           by rw [heq] at hfr1; exact hfr1,
           by rw [heq] at hm1; exact hm1⟩)
        (fun _ _ => le_rfl)
  have h2 : MiniExecBlockOk lib [⟨.call, entryOff⟩] cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env args vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + argsMemCost argEs)
      (fun _ s2 => ∃ rv, MiniFrameOk cfg Mut dataBits witBits s2 fp K env [rv] vs cs ∧
        MemFrame cfg.M (ChildMutOf args) ms s2 ∧
        s2.mem.length ≤ ms.mem.length + argsMemCost argEs + MemExtra args + 2 ∧
        PostMem ms.mem args s2.mem [rv])
      (fun _ => TimeCost args + 2) :=
    (miniMutFrameOk_call (Mut := Mut) (fp := fp) hSub hPrePush hPostFrame env args [] vs cs)
      |> miniExecBlockOk_mono
        (Pre' := fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K env args vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧
          s1.mem.length ≤ ms.mem.length + argsMemCost argEs)
        (Post' := fun _ s2 => ∃ rv,
          MiniFrameOk cfg Mut dataBits witBits s2 fp K env [rv] vs cs ∧
          MemFrame cfg.M (ChildMutOf args) ms s2 ∧
          s2.mem.length ≤ ms.mem.length + argsMemCost argEs + MemExtra args + 2 ∧
          PostMem ms.mem args s2.mem [rv])
        (fun s1 ⟨hf1, hfr1, _⟩ => ⟨by simpa only [List.append_nil] using hf1,
          fun a ha => ⟨(hcm a ha).1, (hcm a ha).2.1⟩,
          hPreFrame ms s1 args hfr1 hpre, by omega⟩)
        (fun s1 s2 ⟨_, hfr01, hm1⟩ ⟨res, hf2, hfr12, hm2, hp12⟩ => by
          obtain ⟨rv, hrv⟩ := List.length_eq_one_iff.mp (hResOne _ _ _ _ hp12)
          subst hrv
          have hf02 : MemFrame cfg.M (ChildMutOf args) ms s2 :=
            ⟨le_trans hfr01.1 hfr12.1, fun a ha hna hneM =>
              (hfr12.2 a (lt_of_lt_of_le ha hfr01.1) hna hneM).trans
                (hfr01.2 a ha (fun h => h) hneM)⟩
          exact ⟨rv, hf2, hf02, by omega, hPostFrame ms s1 s2 args [rv] hfr01 hfr12 hp12⟩)
        (fun _ _ => le_rfl)
  have h3 : MiniExecBlockOk lib (setLocalProg 0 i.1) cfg dataBits witBits
      (fun s2 => ∃ rv, MiniFrameOk cfg Mut dataBits witBits s2 fp K env [rv] vs cs ∧
        MemFrame cfg.M (ChildMutOf args) ms s2 ∧
        s2.mem.length ≤ ms.mem.length + argsMemCost argEs + MemExtra args + 2 ∧
        PostMem ms.mem args s2.mem [rv])
      (fun _ s3 => Q s3)
      (fun _ => 5) := by
    intro c3 he3 off3 ms3 b3 rem3 hc3 hrel3 hlen3 hpc3 ⟨rv, hf2, hf02, hm2, hp02⟩ hcont3
    exact (miniFrameOk_setLocal (lib := lib) (cfg := cfg) (Mut := Mut)
      (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := K) env i (v := rv) [] vs cs)
      he3 hc3 hrel3 hlen3 hpc3 ⟨hf2, by omega⟩
      (fun s3 hpc3 ⟨hf3, hfr23, hm3⟩ => by
        have hfrMs3 : MemFrame cfg.M (fun a => ChildMutOf args a ∨ (fp ≤ a ∧ a < fp + K)) ms s3 :=
          ⟨le_trans hf02.1 hfr23.1, fun a ha hna hneM =>
            (hfr23.2 a (lt_of_lt_of_le ha hf02.1) (fun h => hna (Or.inr h)) hneM).trans
              (hf02.2 a ha (fun h => hna (Or.inl h)) hneM)⟩
        have hfrS03 : MemFrame cfg.M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s3 :=
          ⟨le_trans hf0.1 hfrMs3.1, fun a ha hna hneM => by
            have hna' : ¬ (ChildMutOf args a ∨ (fp ≤ a ∧ a < fp + K)) := by
              rintro (hc' | hf_)
              · exact hna (Or.inl ((hcm a hc').2.2 ha))
              · exact hna (Or.inr hf_)
            exact (hfrMs3.2 a (lt_of_lt_of_le ha hf0.1) hna' hneM).trans (hf0.2 a ha hna hneM)⟩
        have hp3 := hPostSet ms ms3 s3 args [rv] hf.2.1 hf.2.2.1 (fun x hx => (hcm x hx).2.1)
          hfr23 hp02
        exact hcont3 s3 hpc3 (hQ ms s3 rv hp ⟨hf3, hfrS03, by omega⟩ hfrMs3 hp3))
  refine miniHaltsWith_mono (by dsimp only; omega)
    (miniExecBlockOk_seq h1
      (miniExecBlockOk_seq h2 h3 (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
        (fun _ _ => by omega) (fun _ _ _ _ => le_rfl))
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ => by omega)
      (fun _ _ _ _ => le_rfl) hext hc hrel hlen hpc ⟨rfl, hp⟩ hcont)

theorem mut_ifOk {lib bThen bElse : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {env : Fin K → ℕ} {Δ BThen BElse : ℕ} {condE : MiniExpr K}
    {condProp : Prop} {P Q : MiniState → Prop}
    (hP : ∀ s, P s → MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      condE.safe cfg witBits s.mem env ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem ∧
      (condE.eval cfg witBits s.mem env = 0 → ¬ condProp) ∧
      (condE.eval cfg witBits s.mem env ≠ 0 → condProp))
    (hThen : MiniStateOk lib bThen cfg dataBits witBits
      (fun s => ¬ condProp ∧ MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
        (Δ + condE.memCost) s) Q BThen)
    (hElse : MiniStateOk lib bElse cfg dataBits witBits
      (fun s => condProp ∧ MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
        (Δ + condE.memCost) s) Q BElse)
    (hQSafe : ∀ s, Q s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hQPc : ∀ s p, Q s → Q { s with pc := p }) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse)) cfg dataBits witBits
      P Q (condE.timeCost + max BThen BElse + 2) := by
  refine miniStateOk_ifExpr (lib := lib) (bThen := bThen) (bElse := bElse)
    (P := P) (Q := Q) (BThen := BThen) (BElse := BElse) (fun _ => env) condE vs cs
    (fun s hp => let h := hP s hp; ⟨h.1.1, h.2.1, h.2.2.1⟩)
    (miniStateOk_mono (fun s ⟨sa, hpa, hev0, hfa, hfr, hml⟩ => by
      have ha := hP sa hpa
      have hInv : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
          (Δ + condE.memCost) s :=
        ⟨hfa, memFrame_false_to_mutFrame ha.1.2.1 hfr, by have := ha.1.2.2; omega⟩
      exact ⟨ha.2.2.2.1 hev0, hInv⟩) (fun _ h => h) le_rfl hThen)
    (miniStateOk_mono (fun s ⟨sa, hpa, hevnz, hfa, hfr, hml⟩ => by
      have ha := hP sa hpa
      have hInv : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
          (Δ + condE.memCost) s :=
        ⟨hfa, memFrame_false_to_mutFrame ha.1.2.1 hfr, by have := ha.1.2.2; omega⟩
      exact ⟨ha.2.2.2.2 hevnz, hInv⟩) (fun _ h => h) le_rfl hElse)
    hQSafe hQPc

theorem mut_ifSkipOk {lib body : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {env : Fin K → ℕ} {Δ B : ℕ} {condE : MiniExpr K}
    {condProp : Prop} {P Q : MiniState → Prop}
    (hP : ∀ s, P s → MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      condE.safe cfg witBits s.mem env ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem ∧
      (condE.eval cfg witBits s.mem env = 0 → ¬ condProp) ∧
      (condE.eval cfg witBits s.mem env ≠ 0 → condProp))
    (hSkip : ∀ s, ¬ condProp →
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs (Δ + condE.memCost) s → Q s)
    (hRun : MiniStateOk lib body cfg dataBits witBits
      (fun s => condProp ∧ MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs
        (Δ + condE.memCost) s) Q B)
    (hQSafe : ∀ s, Q s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hQPc : ∀ s p, Q s → Q { s with pc := p }) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini [] body)) cfg dataBits witBits
      P Q (condE.timeCost + B + 2) :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h) (by simp)
    (mut_ifOk hP (miniStateOk_mono (fun s ⟨hn, hf⟩ => hSkip s hn hf) (fun _ h => h) le_rfl
      miniStateOk_nil) hRun hQSafe hQPc)

theorem mutStateOk_returnExpr_shrink {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut OrigMut OuterMut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {e : MiniExpr K} {P : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop} {args : List ℕ}
    (hSubMut : ∀ a, OuterMut a → Mut a)
    (hBound : ∀ a, OuterMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hP : ∀ s, P s → MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      e.safe cfg witBits s.mem (envOf s) ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem)
    (hPost : ∀ s s', P s →
      MemFrame cfg.M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s' →
      MemFrame cfg.M (fun _ => False) s s' →
      s'.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 →
      PostMem s0.mem args s'.mem [e.eval cfg witBits s.mem (envOf s)]) :
    MiniStateOk lib (seqMini (e.compile 0) freeFrameProg) cfg dataBits witBits P
      (fun s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 ∧
        PostMem s0.mem args s'.mem res)
      (e.timeCost + 2) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  obtain ⟨⟨hf, hf0, hml⟩, hs, hmm⟩ := hP ms hp
  let resVal := e.eval cfg witBits ms.mem (envOf ms)
  have h1 : MiniExecBlockOk lib (e.compile 0) cfg dataBits witBits
      (fun s => s = ms ∧ P s)
      (fun _ s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [resVal] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + e.memCost)
      (fun _ => e.timeCost) :=
    (miniFrameOk_expr (lib := lib) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (envOf ms) e [] vs cs)
      |> miniExecBlockOk_mono (Pre' := fun s => s = ms ∧ P s)
        (Post' := fun _ s1 =>
          MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [resVal] vs cs ∧
          MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + e.memCost)
        (fun _ h => by rw [h.1]; exact ⟨hf, hs, by omega⟩)
        (fun _ _ ⟨heq, _⟩ ⟨hf1, hfr1, hm1⟩ =>
          ⟨by rw [heq] at hf1; exact hf1, by rw [heq] at hfr1; exact hfr1,
            by rw [heq] at hm1; exact hm1⟩)
        (fun _ _ => le_rfl)
  have h2 : MiniExecBlockOk lib freeFrameProg cfg dataBits witBits
      (fun s1 => MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf ms) [resVal] vs cs ∧
        MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length ≤ ms.mem.length + e.memCost)
      (fun _ s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 ∧
        PostMem s0.mem args s'.mem res)
      (fun _ => 2) :=
    miniExecBlockOk_mono
      (fun s1 ⟨hf1, _, hm1⟩ => ⟨hf1, by omega⟩)
      (fun s1 s2 ⟨_, hms1, hm1⟩ ⟨hok2, hfr2, hm2⟩ => by
        have hfrAll : MemFrame cfg.M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s2 :=
          memFrame_false_to_mutFrame (memFrame_false_to_mutFrame hf0 hms1) hfr2
        have hfrSelf : MemFrame cfg.M (fun _ => False) ms s2 :=
          memFrame_trans hms1 hfr2 (fun _ _ h => h)
        have hml0' : s2.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 := by omega
        exact ⟨[resVal], by simpa using hok2, hfrAll, hml0',
          hPost ms s2 hp hfrAll hfrSelf hml0'⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk
        (miniFrameOk_freeFrame_shrink (envOf ms) resVal vs cs hSubMut hBound))
  refine miniHaltsWith_mono (by omega)
    (miniExecBlockOk_seq h1 h2 (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ => by omega) (fun _ _ _ _ => le_rfl)
      hext hc hrel hlen hpc ⟨rfl, hp⟩ hcont)

theorem miniMutExecBlockOk_frameSubBody_mem {lib : List MiniInstr} {nArgs K : ℕ}
    (bodyMem bodyTime : List ℕ → ℕ)
    {body : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {MutOf : List ℕ → ℕ → Prop}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    (hArgsK : nArgs ≤ K)
    (hPreArgs : ∀ mem args, PreMem mem args → args.length = nArgs)
    (hBody : ∀ (Mut : ℕ → Prop) (args vs cs : List ℕ) (fp : ℕ) (orig s0 : MiniState),
      args.length = nArgs → cfg.minAddr ≤ fp → orig.mem.length + 2 = fp →
      fp + K ≤ s0.mem.length → (∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp) →
      (∀ a, MutOf args a → Mut a) →
      MemFrame cfg.M (fun _ => False) orig s0 → PreMem orig.mem args →
      MiniStateOk lib body cfg dataBits witBits
        (fun s => MutFrameInv cfg Mut (MutOf args) dataBits witBits fp K s0
            (fun j : Fin K => args.getD j.1 0) vs cs 0 s ∧
          s.mem.length + bodyMem args ≤ cfg.maxMem)
        (fun s' => ∃ res,
          MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => MutOf args a ∨ (fp ≤ a ∧ a < fp + K)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem args ∧
          PostMem orig.mem args s'.mem res)
        (bodyTime args)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (seqMini (allocFrameProg nArgs K) body) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, MutOf args a → Mut a) ∧
          PreMem s.mem args ∧
          s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (MutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => 2 + 6 * nArgs + bodyTime args) := by
  intro Mut args vs r cs code hext off ms b remFuel hc hrel hlen hpc
    ⟨hok0, hmut0, hpre0, hmm0⟩ hcont
  have hArgsLen : args.length = nArgs := hPreArgs ms.mem args hpre0
  let fp := ms.mem.length + 2
  let env0 : Fin K → ℕ := fun j : Fin K => args.getD j.1 0
  have hfpMin : cfg.minAddr ≤ fp := by have := hok0.hLen; dsimp only [fp]; omega
  have hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp := by
    intro a ha; have := hok0.hMutBound a ha; dsimp only [fp]; omega
  let PreA : MiniState → Prop := fun s =>
    MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
      s = ms ∧ (∀ a, MutOf args a → Mut a) ∧ PreMem s.mem args ∧
      s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem
  let MidA : MiniState → MiniState → Prop := fun _ s1 =>
    MutFrameInv cfg Mut (MutOf args) dataBits witBits fp K s1 env0 vs (r :: cs) 0 s1 ∧
    MemFrame cfg.M (fun _ => False) ms s1 ∧
    s1.mem.length = ms.mem.length + K + 4 + 14 * nArgs ∧
    s1.mem.length + bodyMem args ≤ cfg.maxMem
  let PostOut : MiniState → MiniState → Prop := fun s s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
      MemFrame cfg.M (MutOf args) s s' ∧
      s'.mem.length ≤ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) ∧
      s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res
  have hAllocExec : MiniExecBlockOk lib (allocFrameProg nArgs K) cfg dataBits witBits
      PreA MidA (fun _ => 2 + 6 * nArgs) := by
    intro c' _ off' ms' b' rem' hc' hrel' hlen' hpc' ⟨hok', hmEq, _, _, hmm'⟩ hcont'
    refine miniHaltsWith_mono (by dsimp only; rw [hArgsLen])
      (miniBlockOk_allocFrame (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) args K
        (by rw [hArgsLen]; exact hArgsK) vs (r :: cs)
        hc' (by simpa [hArgsLen] using hrel') (by simpa [hArgsLen] using hlen')
        hpc' ⟨hok', by rw [hArgsLen]; omega⟩ (fun s1 hpc1 ⟨hf1, hfr1, hm1, _⟩ => ?_))
    have henvEq : (fun j : Fin K => if h : j.1 < args.length then args[j.1]'h else 0) = env0 :=
      by
      funext j; simp only [env0, List.getD_eq_getElem?_getD]
      split_ifs with hj
      · rw [List.getElem?_eq_getElem hj]; rfl
      · rw [List.getElem?_eq_none (by omega)]; rfl
    rw [henvEq, hmEq] at hf1
    rw [hArgsLen, hmEq] at hm1
    have hfrMs : MemFrame cfg.M (fun _ => False) ms s1 := hmEq ▸ hfr1
    exact hcont' s1 (by simpa [hArgsLen] using hpc1)
      ⟨⟨hf1, memFrame_refl cfg.M _ s1, le_rfl⟩, hfrMs, hm1, by rw [hmEq] at hmm'; omega⟩
  exact (miniExecBlockOk_seq
    (Pre1 := PreA) (Pre2 := fun s1 => ∃ s0, MidA s0 s1)
    (Post1 := MidA) (Post2 := fun s1 s' => ∃ s0, MidA s0 s1 ∧ PostOut ms s')
    (PostSeq := PostOut) (B1 := fun _ => 2 + 6 * nArgs) (B2 := fun _ => bodyTime args)
    (BSeq := fun _ => 2 + 6 * nArgs + bodyTime args)
    hAllocExec
    (fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨s0, hmid⟩ hcont' =>
      (hBody Mut args vs (r :: cs) fp ms ms' hArgsLen hfpMin rfl
        (by dsimp only [fp]; omega) hMutB hmut0 hmid.2.1 hpre0)
        he' hc' hrel' hlen' hpc' ⟨hmid.1, hmid.2.2.2⟩
        fun s2 hpc2 ⟨res, hok2, hf12, hml2, hp2⟩ =>
          have hfMs2 : MemFrame cfg.M (MutOf args) ms s2 :=
            memFrame_of_mut_alloc_frame hmid.2.1 rfl (fun _ _ h => h) hf12
          hcont' s2 hpc2 ⟨s0, hmid, res, hok2, hfMs2, by omega, by omega, hp2⟩)
    (fun s0 s1 _ hmid => ⟨s0, hmid⟩)
    (fun s s1 s2 ⟨_, hmEq, _, _, _⟩ ⟨_, _, hm1, _⟩ ⟨_, _, res, hok2, hfMs2, hml2, hmm2, hp2⟩ =>
      by subst hmEq; exact ⟨res, hok2, hfMs2, hml2, hmm2, hp2⟩)
    (fun _ _ => by omega)
    (fun _ _ _ _ => by omega))
    hext hc hrel hlen hpc ⟨hok0, rfl, hmut0, hpre0, hmm0⟩ hcont

theorem miniMutExecBlockOk_frameSubBody_mem_at {lib : List MiniInstr} {nArgs K : ℕ}
    (bodyMem bodyTime : List ℕ → ℕ)
    {body : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {MutOf : List ℕ → ℕ → Prop}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    (hArgsK : nArgs ≤ K)
    (hPreArgs : ∀ mem args, PreMem mem args → args.length = nArgs)
    (hBody : ∀ (Mut : ℕ → Prop) (args vs cs : List ℕ) (fp : ℕ) (orig s0 : MiniState),
      args.length = nArgs → cfg.minAddr ≤ fp → orig.mem.length + 2 = fp →
      fp + K ≤ s0.mem.length → (∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp) →
      (∀ a, MutOf args a → Mut a) →
      MemFrame cfg.M (fun _ => False) orig s0 → PreMem orig.mem args →
      MiniStateOk lib body cfg dataBits witBits
        (fun s => s = s0 ∧ MutFrameInv cfg Mut (MutOf args) dataBits witBits fp K s0
            (fun j : Fin K => args.getD j.1 0) vs cs 0 s ∧
          s.mem.length + bodyMem args ≤ cfg.maxMem)
        (fun s' => ∃ res,
          MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => MutOf args a ∨ (fp ≤ a ∧ a < fp + K)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem args ∧
          PostMem orig.mem args s'.mem res)
        (bodyTime args)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (seqMini (allocFrameProg nArgs K) body) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, MutOf args a → Mut a) ∧ PreMem s.mem args ∧
          s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (MutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => 2 + 6 * nArgs + bodyTime args) := by
  intro Mut args vs r cs code hext off ms b remFuel hc hrel hlen hpc
    ⟨hok0, hmut0, hpre0, hmm0⟩ hcont
  have hArgsLen : args.length = nArgs := hPreArgs ms.mem args hpre0
  let fp := ms.mem.length + 2
  let env0 : Fin K → ℕ := fun j : Fin K => args.getD j.1 0
  have hfpMin : cfg.minAddr ≤ fp := by have := hok0.hLen; dsimp only [fp]; omega
  have hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp := by
    intro a ha; have := hok0.hMutBound a ha; dsimp only [fp]; omega
  let PreA : MiniState → Prop := fun s =>
    MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
      s = ms ∧ (∀ a, MutOf args a → Mut a) ∧ PreMem s.mem args ∧
      s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem
  let MidA : MiniState → MiniState → Prop := fun _ s1 =>
    MutFrameInv cfg Mut (MutOf args) dataBits witBits fp K s1 env0 vs (r :: cs) 0 s1 ∧
    MemFrame cfg.M (fun _ => False) ms s1 ∧
    s1.mem.length = ms.mem.length + K + 4 + 14 * nArgs ∧
    s1.mem.length + bodyMem args ≤ cfg.maxMem
  let PostOut : MiniState → MiniState → Prop := fun s s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
      MemFrame cfg.M (MutOf args) s s' ∧
      s'.mem.length ≤ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) ∧
      s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res
  have hAllocExec : MiniExecBlockOk lib (allocFrameProg nArgs K) cfg dataBits witBits
      PreA MidA (fun _ => 2 + 6 * nArgs) := by
    intro c' _ off' ms' b' rem' hc' hrel' hlen' hpc' ⟨hok', hmEq, _, _, hmm'⟩ hcont'
    refine miniHaltsWith_mono (by dsimp only; rw [hArgsLen])
      (miniBlockOk_allocFrame (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) args K
        (by rw [hArgsLen]; exact hArgsK) vs (r :: cs)
        hc' (by simpa [hArgsLen] using hrel') (by simpa [hArgsLen] using hlen')
        hpc' ⟨hok', by rw [hArgsLen]; omega⟩ (fun s1 hpc1 ⟨hf1, hfr1, hm1, _⟩ => ?_))
    have henvEq : (fun j : Fin K => if h : j.1 < args.length then args[j.1]'h else 0) = env0 := by
      funext j; simp only [env0, List.getD_eq_getElem?_getD]
      split_ifs with hj
      · rw [List.getElem?_eq_getElem hj]; rfl
      · rw [List.getElem?_eq_none (by omega)]; rfl
    rw [henvEq, hmEq] at hf1
    rw [hArgsLen, hmEq] at hm1
    have hfrMs : MemFrame cfg.M (fun _ => False) ms s1 := hmEq ▸ hfr1
    exact hcont' s1 (by simpa [hArgsLen] using hpc1)
      ⟨⟨hf1, memFrame_refl cfg.M _ s1, le_rfl⟩, hfrMs, hm1, by rw [hmEq] at hmm'; omega⟩
  exact (miniExecBlockOk_seq
    (Pre1 := PreA) (Pre2 := fun s1 => ∃ s0, MidA s0 s1)
    (Post1 := MidA) (Post2 := fun s1 s' => ∃ s0, MidA s0 s1 ∧ PostOut ms s')
    (PostSeq := PostOut) (B1 := fun _ => 2 + 6 * nArgs) (B2 := fun _ => bodyTime args)
    (BSeq := fun _ => 2 + 6 * nArgs + bodyTime args)
    hAllocExec
    (fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨s0, hmid⟩ hcont' =>
      (hBody Mut args vs (r :: cs) fp ms ms' hArgsLen hfpMin rfl
        (by dsimp only [fp]; omega) hMutB hmut0 hmid.2.1 hpre0)
        he' hc' hrel' hlen' hpc' ⟨rfl, hmid.1, hmid.2.2.2⟩
        fun s2 hpc2 ⟨res, hok2, hf12, hml2, hp2⟩ =>
          have hfMs2 : MemFrame cfg.M (MutOf args) ms s2 :=
            memFrame_of_mut_alloc_frame hmid.2.1 rfl (fun _ _ h => h) hf12
          hcont' s2 hpc2 ⟨s0, hmid, res, hok2, hfMs2, by omega, by omega, hp2⟩)
    (fun s0 s1 _ hmid => ⟨s0, hmid⟩)
    (fun s s1 s2 ⟨_, hmEq, _, _, _⟩ ⟨_, _, hm1, _⟩ ⟨_, _, res, hok2, hfMs2, hml2, hmm2, hp2⟩ =>
      by subst hmEq; exact ⟨res, hok2, hfMs2, hml2, hmm2, hp2⟩)
    (fun _ _ => by omega)
    (fun _ _ _ _ => by omega))
    hext hc hrel hlen hpc ⟨hok0, rfl, hmut0, hpre0, hmm0⟩ hcont

end MiniMutHelper

section BuildQStepCircuit

/-- Array invariant: `mem[ptr .. ptr + xs.length)` agrees elementwise with `xs`, avoids `cfg.M`,
and has addresses & entries `< 2 ^ cfg.W`. -/
def ArrOk (cfg : MiniCfg) (mem : List ℕ) (ptr : ℕ) (xs : List ℕ) : Prop :=
  ptr + xs.length ≤ mem.length ∧ ptr + xs.length < 2 ^ cfg.W ∧
  ∀ j (hj : j < xs.length), ptr + j ≠ cfg.M ∧ mem.getD (ptr + j) 0 = xs[j] ∧ xs[j] < 2 ^ cfg.W

theorem arrOk_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState} {ptr : ℕ} {xs : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) s0 s1) (ha : ArrOk cfg s0.mem ptr xs) :
    ArrOk cfg s1.mem ptr xs := by
  refine ⟨le_trans ha.1 hfr.1, ha.2.1, fun j hj => ?_⟩
  have h1 := ha.2.2 j hj
  have hlen0 := ha.1
  have hlt : ptr + j < s0.mem.length := by omega
  have hg := hfr.2 (ptr + j) hlt (fun h => h) h1.1
  refine ⟨h1.1, ?_, h1.2.2⟩
  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
  exact h1.2.1

theorem arrOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {ptr : ℕ} {xs : List ℕ}
    (hfr : MemFrame cfg.M Mut s0 s1)
    (hdisj : ∀ j, j < xs.length → ¬ Mut (ptr + j))
    (ha : ArrOk cfg s0.mem ptr xs) :
    ArrOk cfg s1.mem ptr xs := by
  refine ⟨le_trans ha.1 hfr.1, ha.2.1, fun j hj => ?_⟩
  have h1 := ha.2.2 j hj
  have hlen0 := ha.1
  have hlt : ptr + j < s0.mem.length := by omega
  have hg := hfr.2 (ptr + j) hlt (hdisj j hj) h1.1
  refine ⟨h1.1, ?_, h1.2.2⟩
  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
  exact h1.2.1

theorem arrOk_callPush {cfg : MiniCfg} {m : MiniState} {retPC ptr : ℕ} {xs : List ℕ}
    (ha : ArrOk cfg m.mem ptr xs) :
    ArrOk cfg (miniCallPush cfg.M retPC m).mem ptr xs :=
  arrOk_frameFalse (memFrame_callPush cfg.M retPC m.pc m) ha

theorem arrOk_subrange {cfg : MiniCfg} {mem : List ℕ} {ptr lo len : ℕ} {xs : List ℕ}
    (hbd : lo + len ≤ xs.length) (ha : ArrOk cfg mem ptr xs) :
    ArrOk cfg mem (ptr + lo) ((xs.drop lo).take len) := by
  have hlen : ((xs.drop lo).take len).length = len := by simp [List.length_take]; omega
  refine ⟨by rw [hlen]; have := ha.1; omega, by rw [hlen]; have := ha.2.1; omega, fun j hj => ?_⟩
  rw [hlen] at hj
  have h1 := ha.2.2 (lo + j) (by omega)
  have hget : ((xs.drop lo).take len)[j]'(by simp [List.length_take]; omega) =
      xs[lo + j]'(by omega) := by simp [List.getElem_take, List.getElem_drop]
  rw [hget, show ptr + lo + j = ptr + (lo + j) by omega]
  exact h1

/-- Mutable memory footprint of a `QCircuitBuilder` stored at `(bPtr, gatesPtr, maxGates)`. -/
def BuilderMut (bPtr gatesPtr maxGates a : ℕ) : Prop :=
  (bPtr ≤ a ∧ a < bPtr + 2) ∨ (gatesPtr ≤ a ∧ a < gatesPtr + 3 * maxGates)

def builderMutOf (args : List ℕ) (a : ℕ) : Prop :=
  BuilderMut (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) a

/-- Memory representation invariant of a `QCircuitBuilder` `qb` at `(bPtr, gatesPtr, maxGates)`. -/
def BuilderMemOk (cfg : MiniCfg) (mem : List ℕ)
    (bPtr gatesPtr maxGates : ℕ) (qb : QCircuitBuilder) : Prop :=
  bPtr + 2 ≤ mem.length ∧ bPtr + 2 < 2 ^ cfg.W ∧
  bPtr ≠ cfg.M ∧ bPtr + 1 ≠ cfg.M ∧
  gatesPtr + 3 * maxGates ≤ mem.length ∧ gatesPtr + 3 * maxGates < 2 ^ cfg.W ∧
  (∀ a, gatesPtr ≤ a ∧ a < gatesPtr + 3 * maxGates → a ≠ cfg.M) ∧
  (bPtr + 2 ≤ gatesPtr ∨ gatesPtr + 3 * maxGates ≤ bPtr) ∧
  qb.gates.length ≤ maxGates ∧
  qb.nextWire < 2 ^ cfg.W ∧
  mem.getD bPtr 0 = qb.nextWire ∧
  mem.getD (bPtr + 1) 0 = qb.gates.length ∧
  ∀ j (hj : j < qb.gates.length),
    mem.getD (gatesPtr + 3 * j) 0 = qb.gates[j].in1 ∧
    mem.getD (gatesPtr + 3 * j + 1) 0 = qb.gates[j].in2 ∧
    mem.getD (gatesPtr + 3 * j + 2) 0 = gateMask qb.gates[j] ∧
    qb.gates[j].in1 < 2 ^ cfg.W ∧ qb.gates[j].in2 < 2 ^ cfg.W

theorem builderMemOk_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState}
    {bPtr gatesPtr maxGates : ℕ} {qb : QCircuitBuilder}
    (hfr : MemFrame cfg.M (fun _ => False) s0 s1)
    (hb : BuilderMemOk cfg s0.mem bPtr gatesPtr maxGates qb) :
    BuilderMemOk cfg s1.mem bPtr gatesPtr maxGates qb := by
  rcases hb with ⟨hb1, hb2, hm0, hm1, hg1, hg2, hgm, hdisj, hgl, hnw, hget0, hget1, hgates⟩
  have heqAt : ∀ a, a < s0.mem.length → a ≠ cfg.M → s1.mem.getD a 0 = s0.mem.getD a 0 :=
    fun a ha hne => by
      have h := hfr.2 a ha (fun x => x) hne
      rw [List.getD_eq_getElem?_getD, h, ← List.getD_eq_getElem?_getD]
  refine ⟨le_trans hb1 hfr.1, hb2, hm0, hm1, le_trans hg1 hfr.1, hg2, hgm, hdisj, hgl, hnw,
    by rw [heqAt bPtr (by omega) hm0, hget0],
    by rw [heqAt (bPtr + 1) (by omega) hm1, hget1], fun j hj => ?_⟩
  have g := hgates j hj
  have ha0 := hgm (gatesPtr + 3 * j) (by omega)
  have ha1 := hgm (gatesPtr + 3 * j + 1) (by omega)
  have ha2 := hgm (gatesPtr + 3 * j + 2) (by omega)
  refine ⟨?_, ?_, ?_, g.2.2.2.1, g.2.2.2.2⟩
  · rw [heqAt _ (by omega) ha0]; exact g.1
  · rw [heqAt _ (by omega) ha1]; exact g.2.1
  · rw [heqAt _ (by omega) ha2]; exact g.2.2.1

theorem builderMemOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {bPtr gatesPtr maxGates : ℕ} {qb : QCircuitBuilder}
    (hfr : MemFrame cfg.M Mut s0 s1)
    (hdisjM : ∀ a, BuilderMut bPtr gatesPtr maxGates a → ¬ Mut a)
    (hb : BuilderMemOk cfg s0.mem bPtr gatesPtr maxGates qb) :
    BuilderMemOk cfg s1.mem bPtr gatesPtr maxGates qb := by
  rcases hb with ⟨hb1, hb2, hm0, hm1, hg1, hg2, hgm, hdisj, hgl, hnw, hget0, hget1, hgates⟩
  have heqAt : ∀ a, a < s0.mem.length → BuilderMut bPtr gatesPtr maxGates a → a ≠ cfg.M →
      s1.mem.getD a 0 = s0.mem.getD a 0 := fun a ha hbm hne => by
    have h := hfr.2 a ha (hdisjM a hbm) hne
    rw [List.getD_eq_getElem?_getD, h, ← List.getD_eq_getElem?_getD]
  refine ⟨le_trans hb1 hfr.1, hb2, hm0, hm1, le_trans hg1 hfr.1, hg2, hgm, hdisj, hgl, hnw,
    by rw [heqAt bPtr (by omega) (Or.inl (by omega)) hm0, hget0],
    by rw [heqAt (bPtr + 1) (by omega) (Or.inl (by omega)) hm1, hget1], fun j hj => ?_⟩
  have g := hgates j hj
  have ha0 := hgm (gatesPtr + 3 * j) (by omega)
  have ha1 := hgm (gatesPtr + 3 * j + 1) (by omega)
  have ha2 := hgm (gatesPtr + 3 * j + 2) (by omega)
  refine ⟨?_, ?_, ?_, g.2.2.2.1, g.2.2.2.2⟩
  · rw [heqAt _ (by omega) (Or.inr (by omega)) ha0]; exact g.1
  · rw [heqAt _ (by omega) (Or.inr (by omega)) ha1]; exact g.2.1
  · rw [heqAt _ (by omega) (Or.inr (by omega)) ha2]; exact g.2.2.1

theorem builderMemOk_callPush {cfg : MiniCfg} {m : MiniState}
    {retPC bPtr gatesPtr maxGates : ℕ} {qb : QCircuitBuilder}
    (hb : BuilderMemOk cfg m.mem bPtr gatesPtr maxGates qb) :
    BuilderMemOk cfg (miniCallPush cfg.M retPC m).mem bPtr gatesPtr maxGates qb :=
  builderMemOk_frameFalse (memFrame_callPush cfg.M retPC m.pc m) hb

theorem builderMemOk_unique {cfg : MiniCfg} {mem : List ℕ}
    {bPtr gatesPtr maxGates : ℕ} {qb1 qb2 : QCircuitBuilder}
    (h1 : BuilderMemOk cfg mem bPtr gatesPtr maxGates qb1)
    (h2 : BuilderMemOk cfg mem bPtr gatesPtr maxGates qb2) :
    qb1 = qb2 := by
  rcases h1 with ⟨_, _, _, _, _, _, _, _, _, _, hnw1, hlen1, hg1⟩
  rcases h2 with ⟨_, _, _, _, _, _, _, _, _, _, hnw2, hlen2, hg2⟩
  have hNext : qb1.nextWire = qb2.nextWire := hnw1.symm.trans hnw2
  have hLen : qb1.gates.length = qb2.gates.length := hlen1.symm.trans hlen2
  have hGates : qb1.gates = qb2.gates := by
    refine List.ext_getElem hLen fun j hj1 hj2 => ?_
    have g1 := hg1 j hj1
    have g2 := hg2 j hj2
    have hi1 : qb1.gates[j].in1 = qb2.gates[j].in1 := g1.1.symm.trans g2.1
    have hi2 : qb1.gates[j].in2 = qb2.gates[j].in2 := g1.2.1.symm.trans g2.2.1
    have hm : gateMask qb1.gates[j] = gateMask qb2.gates[j] := g1.2.2.1.symm.trans g2.2.2.1
    have tb1 := qGateMask_testBit qb1.gates[j].tt00 qb1.gates[j].tt01
      qb1.gates[j].tt10 qb1.gates[j].tt11
    have tb2 := qGateMask_testBit qb2.gates[j].tt00 qb2.gates[j].tt01
      qb2.gates[j].tt10 qb2.gates[j].tt11
    change qGateMask qb1.gates[j].tt00 qb1.gates[j].tt01 qb1.gates[j].tt10 qb1.gates[j].tt11 =
      qGateMask qb2.gates[j].tt00 qb2.gates[j].tt01 qb2.gates[j].tt10 qb2.gates[j].tt11 at hm
    have ht0 : qb1.gates[j].tt00 = qb2.gates[j].tt00 := by rw [← tb1.1, hm, tb2.1]
    have ht1 : qb1.gates[j].tt01 = qb2.gates[j].tt01 := by rw [← tb1.2.1, hm, tb2.2.1]
    have ht2 : qb1.gates[j].tt10 = qb2.gates[j].tt10 := by rw [← tb1.2.2.1, hm, tb2.2.2.1]
    have ht3 : qb1.gates[j].tt11 = qb2.gates[j].tt11 := by rw [← tb1.2.2.2, hm, tb2.2.2.2]
    cases hq1 : qb1.gates[j]
    cases hq2 : qb2.gates[j]
    simp only [hq1, hq2] at hi1 hi2 ht0 ht1 ht2 ht3
    subst hi1 hi2 ht0 ht1 ht2 ht3; rfl
  cases qb1; cases qb2; simp only [QCircuitBuilder.mk.injEq]; exact ⟨hNext, hGates⟩

theorem builderMemOk_mut_lt {cfg : MiniCfg} {mem : List ℕ}
    {bPtr gatesPtr maxGates : ℕ} {qb : QCircuitBuilder}
    (hb : BuilderMemOk cfg mem bPtr gatesPtr maxGates qb)
    {a : ℕ} (ha : BuilderMut bPtr gatesPtr maxGates a) : a < mem.length := by
  rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩
  · have := hb.1; omega
  · have := hb.2.2.2.2.1; omega

theorem shr_and_one_eq_testBit (x bit : ℕ) :
    (x >>> bit) &&& 1 = if x.testBit bit then 1 else 0 := by
  induction bit generalizing x with
  | zero =>
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.testBit_zero, h]
  | succ k ih =>
    have hs : x >>> (k + 1) = (x / 2) >>> k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
    rw [hs, Nat.testBit_succ]
    exact ih (x / 2)

/-- Allocate and fill big-endian bit vector `qBuildConstVecBE len val`.
Args: `[len, val]`. Locals (`K = 4`): `0: len`, `1: val`, `2: outPtr`, `3: idx`. -/
def qbConstBECond : MiniExpr 4 := .bin .lt (.var 3) (.var 0)
def qbConstBEValE : MiniExpr 4 :=
  .bin .band (.bin .shr (.var 1) (.bin .sub (.bin .sub (.var 0) (.const 1)) (.var 3))) (.const 1)

def qbConstBEBody : List MiniInstr :=
  let al := seqMini ((MiniExpr.var 0 : MiniExpr 4).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 2))
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 3)
  let st := seqMini ((MiniExpr.bin .add (.var 2) (.var 3) : MiniExpr 4).compile 0)
    (seqMini (qbConstBEValE.compile 1) [⟨.store, 0⟩])
  let inc := seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 4).compile 0)
    (setLocalProg 0 3)
  let lp := whileMini (qbConstBECond.compile 0) (seqMini st inc)
  let ret := seqMini ((MiniExpr.var 2 : MiniExpr 4).compile 0) freeFrameProg
  seqMini al (seqMini sIdx (seqMini lp ret))

def qbConstBECode : List MiniInstr := seqMini (allocFrameProg 2 4) qbConstBEBody
def qbConstBEBodyMem (len : ℕ) : ℕ := len * 100 + 200
def qbConstBEBodyTime (len : ℕ) : ℕ := len * 60 + 100
def qbConstBEMem (len : ℕ) : ℕ := 4 + 4 + 14 * 2 + qbConstBEBodyMem len
def qbConstBETime (len : ℕ) : ℕ := 2 + 6 * 2 + qbConstBEBodyTime len

def qbConstBEEnv (len val outPtr idx : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => len
  | ⟨1, _⟩ => val
  | ⟨2, _⟩ => outPtr
  | ⟨3, _⟩ => idx

def QBConstBEPre (cfg : MiniCfg) (args : List ℕ) : Prop :=
  ∃ len val, args = [len, val] ∧ len < 2 ^ cfg.W ∧ val < 2 ^ cfg.W

def QBConstBEPost (cfg : MiniCfg) (m0 mem : List ℕ) (args res : List ℕ) : Prop :=
  ∃ len val outPtr, args = [len, val] ∧ res = [outPtr] ∧ m0.length ≤ outPtr ∧
    ArrOk cfg mem outPtr (qBuildConstVecBE len val)

theorem qbConstBE_execOk {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib qbConstBECode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          QBConstBEPre cfg args ∧ s.mem.length + qbConstBEMem (args.getD 0 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + qbConstBEMem (args.getD 0 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBConstBEPost cfg s.mem s'.mem args res)
        (fun _ => qbConstBETime (args.getD 0 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbConstBEBodyMem (a.getD 0 0)
  let bodyTime : List ℕ → ℕ := fun a => qbConstBEBodyTime (a.getD 0 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 2) (K := 4) bodyMem bodyTime
    (PreMem := fun _ a => QBConstBEPre cfg a)
    (PostMem := fun m0 a m' res => QBConstBEPost cfg m0 m' a res) (by decide)
    (fun _ _ ⟨_, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin _ hfpS0 hMutB hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨len, val, rfl, hlenW, hvalW⟩
  have henv0 : (fun j : Fin 4 => ([len, val] : List ℕ).getD j.1 0) =
      qbConstBEEnv len val 0 0 := by funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbConstBEBodyMem len ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos cfg.W
  have hAl : MiniStateOk lib
      (seqMini ((MiniExpr.var 0 : MiniExpr 4).compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 2)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0 (qbConstBEEnv len val 0 0) vs cs 0 s)
      (fun s => ∃ outPtr Mut', (∀ a, Mut a → Mut' a) ∧ (∀ a, Mut' a → cfg.minAddr ≤ a) ∧
        s0.mem.length ≤ outPtr ∧ outPtr + len ≤ s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr 0) vs cs
          (len + 20) s ∧
        (∀ j, j < len → Mut' (outPtr + j) ∧ s.mem.getD (outPtr + j) 0 = 0)) 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_allocSet_le (i := 2) (lenE := .var 0) (envOf := readEnv fp 4) (Δ := 0)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbConstBEBodyMem] at hs0Max
          have hmc : (MiniExpr.var 0 : MiniExpr 4).memCost = 8 := rfl
          have hev0 : (MiniExpr.var 0 : MiniExpr 4).eval cfg witBits s.mem
              (qbConstBEEnv len val 0 0) = len := rfl
          exact ⟨hf, trivial, by rw [hev0, hmc]; omega⟩)
        (fun s s' ptr hf hp1 hpLen hf' _ hz => by
          have hev0 : (MiniExpr.var 0 : MiniExpr 4).eval cfg witBits s.mem
              (readEnv fp 4 s) = len := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev0] at hpLen hz
          have hupd : Function.update (qbConstBEEnv len val 0 0) 2 ptr =
              qbConstBEEnv len val ptr 0 := by funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.var 0 : MiniExpr 4).memCost = 8 := rfl
          have hev0' : (MiniExpr.var 0 : MiniExpr 4).eval cfg witBits s.mem
              (qbConstBEEnv len val 0 0) = len := rfl
          rw [miniFrameOk_readEnv_eq hf.1, hev0', hupd] at hf'
          refine ⟨ptr, fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + len), fun _ h => Or.inl h,
            fun a ha => by
              rcases ha with hm | hr
              · exact (hMutB a hm).1
              · have := hp1; have := hf.2.1.1; have := hfpMin; have := hf.1.2.1; omega,
            le_trans hf.2.1.1 hp1, hpLen,
            ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩,
            fun j hj => ⟨Or.inr (by omega), getElem?_some_getD (hz j hj)⟩⟩))
  let hextAfter : ∀ (outPtr : ℕ) (Mut' : ℕ → Prop),
      (∀ a, Mut a → Mut' a) → s0.mem.length ≤ outPtr →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 3))
          (seqMini (whileMini (qbConstBECond.compile 0)
              (seqMini (seqMini ((MiniExpr.bin .add (.var 2) (.var 3) : MiniExpr 4).compile 0)
                  (seqMini (qbConstBEValE.compile 1) [⟨.store, 0⟩]))
                (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 4).compile 0)
                  (setLocalProg 0 3))))
            (seqMini ((MiniExpr.var 2 : MiniExpr 4).compile 0) freeFrameProg)))
        cfg dataBits witBits
        (fun s => outPtr + len ≤ s.mem.length ∧
          FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr 0) vs cs
            (len + 20) s ∧
          (∀ j, j < len → Mut' (outPtr + j)))
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 4) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem [len, val] ∧
          QBConstBEPost cfg orig.mem s'.mem [len, val] res)
        (len * 60 + 90) := by
    intro outPtr Mut' hSubMut hOutS0
    have hSIdx : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 3))
        cfg dataBits witBits
        (fun s => outPtr + len ≤ s.mem.length ∧
          FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr 0) vs cs
            (len + 20) s ∧
          (∀ j, j < len → Mut' (outPtr + j)))
        (fun s => outPtr + len ≤ s.mem.length ∧
          FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr 0) vs cs
            (len + 32) s ∧
          (∀ j, j < len → Mut' (outPtr + j))) 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := 3) (e := (.const 0 : MiniExpr 4)) (envOf := readEnv fp 4)
          (Δ := len + 20)
          (fun s ⟨_, hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbConstBEBodyMem] at hs0Max
            have hmc : (MiniExpr.const 0 : MiniExpr 4).memCost = 2 := rfl
            exact ⟨hf, h0W, by omega⟩)
          (fun s s' ⟨hlenS, hf, hmo⟩ hf' hfr => by
            have hev : (MiniExpr.const 0 : MiniExpr 4).eval cfg witBits s.mem
                (qbConstBEEnv len val outPtr 0) = 0 := rfl
            have hupd : Function.update (qbConstBEEnv len val outPtr 0) 3 0 =
                qbConstBEEnv len val outPtr 0 := by funext j; fin_cases j <;> rfl
            rw [miniFrameOk_readEnv_eq hf.1, hev, hupd] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 4).memCost = 2 := rfl
            exact ⟨le_trans hlenS hfr.1,
              ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩, hmo⟩))
    let LoopInv : MiniState → Prop := fun s =>
      ∃ idx, idx ≤ len ∧ outPtr + len ≤ s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr idx) vs cs
          (len + 32 + idx * 94) s ∧
        (∀ j, j < len → Mut' (outPtr + j)) ∧
        (∀ j, j < idx → outPtr + j ≠ cfg.M ∧
          s.mem.getD (outPtr + j) 0 = if val.testBit (len - 1 - j) then 1 else 0)
    let BodyPre : MiniState → Prop := fun s =>
      ∃ idx, idx < len ∧ outPtr + len ≤ s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr idx) vs cs
          (len + 50 + idx * 94) s ∧
        (∀ j, j < len → Mut' (outPtr + j)) ∧
        (∀ j, j < idx → outPtr + j ≠ cfg.M ∧
          s.mem.getD (outPtr + j) 0 = if val.testBit (len - 1 - j) then 1 else 0)
    let LoopPost : MiniState → Prop := fun s =>
      outPtr + len ≤ s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr len) vs cs
          (len + 50 + len * 94) s ∧
        (∀ j, j < len → outPtr + j ≠ cfg.M ∧
          s.mem.getD (outPtr + j) 0 = if val.testBit (len - 1 - j) then 1 else 0)
    let Var : MiniState → ℕ := fun s => len - s.mem.getD (fp + 3) 0
    have hBodyOk : MiniExecBlockOk lib
        (seqMini (seqMini ((MiniExpr.bin .add (.var 2) (.var 3) : MiniExpr 4).compile 0)
            (seqMini (qbConstBEValE.compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 4).compile 0)
            (setLocalProg 0 3)))
        cfg dataBits witBits BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => 43) := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx, hidx, hlenS, hf, hmo, hpref⟩ hcont'
      have hVarSc : Var ms' = len - idx := by
        have hg := hf.1.2.2.2 ⟨3, by decide⟩
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
      let addrE : MiniExpr 4 := .bin .add (.var 2) (.var 3)
      have haMem : addrE.memCost = 18 := rfl
      have hvMem : qbConstBEValE.memCost = 36 := rfl
      have hStore : MiniStateOk lib
          (seqMini (addrE.compile 0) (seqMini (qbConstBEValE.compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits
          (fun s => outPtr + len ≤ s.mem.length ∧
            FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr idx) vs cs
              (len + 50 + idx * 94) s ∧
            (∀ j, j < idx → outPtr + j ≠ cfg.M ∧
              s.mem.getD (outPtr + j) 0 = if val.testBit (len - 1 - j) then 1 else 0))
          (fun s => outPtr + len ≤ s.mem.length ∧
            FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr idx) vs cs
              (len + 104 + idx * 94) s ∧
            s.mem.getD (outPtr + idx) 0 = (if val.testBit (len - 1 - idx) then 1 else 0) ∧
            (∀ j, j < idx → outPtr + j ≠ cfg.M ∧
              s.mem.getD (outPtr + j) 0 = if val.testBit (len - 1 - j) then 1 else 0)) 30 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_store (addrE := addrE) (valE := qbConstBEValE) (envOf := readEnv fp 4)
            (Δ := len + 50 + idx * 94)
            (fun s ⟨hlenS0, hf0L, _⟩ => by
              rw [miniFrameOk_readEnv_eq hf0L.1]
              have := hf0L.2.2; dsimp only [qbConstBEBodyMem] at hs0Max
              have hSlt : s.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
              have hAddW : outPtr + idx < 2 ^ cfg.W := by omega
              have hAddL : outPtr + idx < s.mem.length := by omega
              have hNout : ¬ (fp ≤ outPtr + idx ∧ outPtr + idx < fp + 4) := by omega
              refine ⟨hf0L, ⟨by simp [isMiniBinOp], trivial, trivial, hAddW⟩,
                ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp],
                  ⟨by simp [isMiniBinOp], trivial, h1W, trivial⟩, trivial, trivial⟩, trivial⟩,
                  h1W, trivial⟩,
                by have hMul : idx * 94 ≤ len * 100 :=
                     Nat.mul_le_mul (le_of_lt hidx) (by decide)
                   have hExp : len + 50 + idx * 94 + 18 + 36 + 12 ≤ len * 100 + 200 := by omega
                   rw [haMem, hvMem]; omega,
                hmo idx hidx, hNout,
                by have := hfpMin; have := hfpS0; have := hOutS0; have := cfg.minAddr_ge
                   dsimp only [addrE, MiniExpr.eval, miniBinEval, qbConstBEEnv]; omega, hAddL⟩)
            (fun s s' ⟨hlenS0, hf0L, hprefS⟩ hf' hml' hpres hval' => by
              have hevA : addrE.eval cfg witBits s.mem (readEnv fp 4 s) = outPtr + idx := by
                rw [miniFrameOk_readEnv_eq hf0L.1]; rfl
              have hevV : qbConstBEValE.eval cfg witBits s.mem (readEnv fp 4 s) =
                  if val.testBit (len - 1 - idx) then 1 else 0 := by
                rw [miniFrameOk_readEnv_eq hf0L.1]
                exact shr_and_one_eq_testBit val (len - 1 - idx)
              rw [miniFrameOk_readEnv_eq hf0L.1] at hf'
              rw [hevA] at hpres hval'
              rw [hevV] at hval'
              have hle := mem_len_le_of_store (addr := outPtr + idx) hf0L.1.1.hLen
                (by omega) hpres hval'
              have hlenS' : outPtr + len ≤ s'.mem.length := le_trans hlenS0 hle
              refine ⟨hlenS', ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                getElem?_some_getD hval', fun j hj => ⟨(hprefS j hj).1, ?_⟩⟩
              have hjLt : outPtr + j < s.mem.length := by omega
              have hjNe : outPtr + j ≠ outPtr + idx := by omega
              rw [List.getD_eq_getElem?_getD, hpres _ hjLt hjNe (hprefS j hj).1,
                ← List.getD_eq_getElem?_getD]
              exact (hprefS j hj).2))
      have hInc : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 4).compile 0)
            (setLocalProg 0 3))
          cfg dataBits witBits
          (fun s => outPtr + len ≤ s.mem.length ∧
            FrameInv cfg Mut' dataBits witBits fp 4 s0 (qbConstBEEnv len val outPtr idx) vs cs
              (len + 104 + idx * 94) s ∧
            s.mem.getD (outPtr + idx) 0 = (if val.testBit (len - 1 - idx) then 1 else 0) ∧
            (∀ j, j < idx → outPtr + j ≠ cfg.M ∧
              s.mem.getD (outPtr + j) 0 = if val.testBit (len - 1 - j) then 1 else 0))
          (fun s' => LoopInv s' ∧ Var s' < Var ms') 13 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (i := 3) (e := .bin .add (.var 3) (.const 1))
            (envOf := readEnv fp 4) (Δ := len + 104 + idx * 94)
            (fun s ⟨_, hf0L, _⟩ => by
              rw [miniFrameOk_readEnv_eq hf0L.1]
              have := hf0L.2.2; dsimp only [qbConstBEBodyMem] at hs0Max
              have hSlt : s.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
              have hmc : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 4).memCost = 12 := rfl
              exact ⟨hf0L, ⟨by simp [isMiniBinOp], trivial, h1W,
                by dsimp only [MiniBinSafe, MiniExpr.eval, qbConstBEEnv]; omega⟩, by omega⟩)
            (fun s s' ⟨hlenS0, hf0L, hidxV, hpr⟩ hf' hfr => by
              have hev : (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 4).eval cfg witBits s.mem
                  (readEnv fp 4 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hf0L.1]; rfl
              have hupd : Function.update (qbConstBEEnv len val outPtr idx) 3 (idx + 1) =
                  qbConstBEEnv len val outPtr (idx + 1) := by funext j; fin_cases j <;> rfl
              rw [hev, miniFrameOk_readEnv_eq hf0L.1, hupd] at hf'
              have hExp : len + 104 + idx * 94 + 12 + 10 = len + 32 + (idx + 1) * 94 := by ring
              have hVarS' : Var s' = len - (idx + 1) := by
                have hg := hf'.1.2.2.2 ⟨3, by decide⟩
                simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
              have hmc1 :
                  (MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 4).memCost = 12 := rfl
              refine ⟨⟨idx + 1, hidx, le_trans hlenS0 hfr.1,
                ⟨hf'.1, hf'.2.1, by
                  have := hf'.2.2; rw [hmc1, hExp] at this; exact this⟩, hmo, fun j hj => ?_⟩,
                by rw [hVarS', hVarSc]; omega⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | hEq
              · have hnf : ¬ (fp ≤ outPtr + j ∧ outPtr + j < fp + 4) := by omega
                have hg := hfr.2 (outPtr + j) (by omega) hnf (hpr j hlt).1
                refine ⟨(hpr j hlt).1, ?_⟩
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact (hpr j hlt).2
              · have := cfg.minAddr_ge
                have hneM : outPtr + j ≠ cfg.M := by have := hf0L.1.2.1; omega
                have hnf : ¬ (fp ≤ outPtr + j ∧ outPtr + j < fp + 4) := by omega
                have hg := hfr.2 (outPtr + j) (by omega) hnf hneM
                refine ⟨hneM, ?_⟩
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hEq ▸ hidxV))
      exact (miniStateOk_seq hStore hInc) he' hc' hrel' hlen' hpc' ⟨hlenS, hf, hpref⟩ hcont'
    have hLoop : MiniStateOk lib (whileMini (qbConstBECond.compile 0)
        (seqMini (seqMini ((MiniExpr.bin .add (.var 2) (.var 3) : MiniExpr 4).compile 0)
            (seqMini (qbConstBEValE.compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 4).compile 0)
            (setLocalProg 0 3))))
        cfg dataBits witBits LoopInv LoopPost ((len + 1) * 54) :=
      miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
        (fun s _ => by
          have hcT : qbConstBECond.timeCost = 9 := rfl
          have hSub : Var s ≤ len := Nat.sub_le _ _
          rw [hcT]; exact Nat.mul_le_mul_right 54 (by omega))
        (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 4) qbConstBECond 43
          vs cs
          (fun s ⟨idx, hle, hlenS, hf, _, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbConstBEBodyMem] at hs0Max
            have hcM : qbConstBECond.memCost = 18 := rfl
            have hMul : idx * 94 ≤ len * 100 := Nat.mul_le_mul hle (by decide)
            have hExp : len + 32 + idx * 94 + 18 + 12 ≤ len * 100 + 200 := by omega
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
          hBodyOk
          (fun s s1 ⟨idx, hle, hlenS, hf, hmo, hpref⟩ hfr _ hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hEq : idx = len := by
              change (if idx < len then 1 else 0) = 0 at hev0
              by_contra hne; rw [if_pos (by omega)] at hev0; omega
            subst hEq
            have hcM : qbConstBECond.memCost = 18 := rfl
            refine ⟨le_trans hlenS hfr.1,
              ⟨hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩,
              fun j hj => ?_⟩
            have hm := memFrame_false_range_getD hfr (fun u hu => ⟨by omega, (hpref u hu).1⟩) j hj
            exact ⟨(hpref j hj).1, by rw [hm.2.2]; exact (hpref j hj).2⟩)
          (fun s s1 ⟨idx, hle, hlenS, hf, hmo, hpref⟩ hfr _ hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hLt : idx < len := by
              change (if idx < len then 1 else 0) ≠ 0 at hevnz
              by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
            have hcM : qbConstBECond.memCost = 18 := rfl
            have hVs : Var s = len - idx := by
              have hg := hf.1.2.2.2 ⟨3, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            have hVs1 : Var s1 = len - idx := by
              have hg := hfs.2.2.2 ⟨3, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            refine ⟨⟨idx, hLt, le_trans hlenS hfr.1,
              ⟨hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, hmo,
              fun j hj => ?_⟩, by omega⟩
            have hm := memFrame_false_range_getD hfr (fun u hu => ⟨by omega, (hpref u hu).1⟩) j hj
            exact ⟨(hpref j hj).1, by rw [hm.2.2]; exact (hpref j hj).2⟩)
          (fun _ s' ⟨idx, hle, _, _⟩ ⟨idx', hle', _, hf', _, _⟩ => by
            have := hf'.2.2; dsimp only [qbConstBEBodyMem] at hs0Max
            have hMul : idx' * 94 ≤ len * 100 := Nat.mul_le_mul hle' (by decide)
            have hExp : len + 32 + idx' * 94 + 4 ≤ len * 100 + 200 := by omega
            exact ⟨hf'.1.1.hLen, by omega⟩)
          (fun _ p ⟨idx, hlt, hl, hf, hmo, hpr⟩ => ⟨idx, hlt, hl, frameInv_with_pc p hf, hmo, hpr⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨idx, hle, hl, hf, hmo, hpr⟩ => ⟨idx, hle, hl, frameInv_with_pc p hf, hmo, hpr⟩)
          (fun _ p ⟨hl, hf, hpr⟩ => ⟨hl, frameInv_with_pc p hf, hpr⟩)
          (fun _ ⟨idx, hlt, _, hf, _, _⟩ => by
            have hg := hf.1.2.2.2 ⟨3, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
            exact Nat.sub_pos_of_lt hlt))
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 2 : MiniExpr 4).compile 0) freeFrameProg)
        cfg dataBits witBits LoopPost
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 4) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem [len, val] ∧
          QBConstBEPost cfg orig.mem s'.mem [len, val] res) 6 :=
      miniStateOk_mono (fun _ h => h)
        (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ⟨res, hok, hfr, by
          dsimp only [bodyMem, qbConstBEBodyMem, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          have hmc : (MiniExpr.var 2 : MiniExpr 4).memCost = 8 := rfl
          have hMul : len * 94 ≤ len * 100 := Nat.mul_le_mul_left len (by decide)
          have hExp : len + 50 + len * 94 + 8 + 4 ≤ len * 100 + 200 := by omega
          omega, hpost⟩)
        (by decide)
        (miniStateOk_returnExpr_shrink_pres hSubMut hMutB
          (e := (.var 2 : MiniExpr 4)) (envOf := readEnv fp 4)
          (Δ := len + 50 + len * 94)
          (PostMem := fun _ a m' r' => QBConstBEPost cfg orig.mem m' a r')
          (args := [len, val])
          (fun s ⟨hlenS, hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbConstBEBodyMem] at hs0Max
            have hmc : (MiniExpr.var 2 : MiniExpr 4).memCost = 8 := rfl
            have hMul : len * 94 ≤ len * 100 := Nat.mul_le_mul_left len (by decide)
            have hExp : len + 50 + len * 94 + 8 + 12 ≤ len * 100 + 200 := by omega
            exact ⟨hf, trivial, by omega⟩)
          (fun s s' ⟨hlenS, hf, hpr⟩ _ hfrSelf hml => by
            have hev : (MiniExpr.var 2 : MiniExpr 4).eval cfg witBits s.mem
                (readEnv fp 4 s) = outPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            rw [hev]
            have hmc : (MiniExpr.var 2 : MiniExpr 4).memCost = 8 := rfl
            have hMul : len * 94 ≤ len * 100 := Nat.mul_le_mul_left len (by decide)
            have hExp : len + 50 + len * 94 + 8 + 4 ≤ len * 100 + 200 := by omega
            have hSlt : s'.mem.length < 2 ^ cfg.W :=
              lt_of_le_of_lt (by dsimp only [qbConstBEBodyMem] at hs0Max; omega) cfg.hMaxW
            have hvecLen : (qBuildConstVecBE len val).length = len := by
              simp [qBuildConstVecBE]
            refine ⟨len, val, outPtr, rfl, rfl, le_trans hfrOrig.1 hOutS0,
              by rw [hvecLen]; exact le_trans hlenS hfrSelf.1,
              by have := hfrSelf.1; rw [hvecLen]; omega, fun j hj => ?_⟩
            rw [hvecLen] at hj
            have hm := memFrame_false_range_getD hfrSelf
              (fun u hu => ⟨by omega, (hpr u hu).1⟩) j hj
            have hget : (qBuildConstVecBE len val)[j]'(by
                simp only [qBuildConstVecBE, List.length_map, List.length_range]; exact hj) =
                if val.testBit (len - 1 - j) then 1 else 0 := by
              simp only [qBuildConstVecBE, List.getElem_map, List.getElem_range]
            rw [hget, hm.2.2]
            refine ⟨(hpr j hj).1, (hpr j hj).2, ?_⟩
            split_ifs
            · exact h1W
            · exact h0W))
    intro code_ hxt_
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by
        have hMul : (len + 1) * 54 ≤ (len + 1) * 60 := Nat.mul_le_mul_left _ (by decide)
        have : (len + 1) * 60 = len * 60 + 60 := by ring
        omega)
      (miniStateOk_seq hSIdx (miniStateOk_seq
        (miniStateOk_mono (fun s ⟨hl, hf, hm⟩ => ⟨0, Nat.zero_le _, hl,
          ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩, hm, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
          (fun _ h => h) le_rfl hLoop) hRet)) hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by
      dsimp only [bodyTime, qbConstBEBodyTime, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      omega)
    (miniStateOk_seq hAl (fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨outPtr, Mut', hSM, _, hO, hL, hf', hmu⟩ hcont' =>
      (hextAfter outPtr Mut' hSM hO) he' hc' hrel' hlen' hpc'
        ⟨hL, hf', fun j hj => (hmu j hj).1⟩ hcont')))
    hext hc hrel hlen hpc hf0 hcont

/-- Copy `copyLen` elements starting at `srcPtr + startOff` into a newly allocated array of
length `dstLen` at offset `leftPad`, leaving remaining words `0`. Covers `padBE`, slice, and
shift-drop operations. Args: `[srcPtr, startOff, copyLen, leftPad, dstLen]`.
Locals (`K = 7`): `0: srcPtr`, `1: startOff`, `2: copyLen`, `3: leftPad`, `4: dstLen`,
`5: outPtr`, `6: j`. -/
def qbCopyPadCond : MiniExpr 7 := .bin .lt (.var 6) (.var 2)
def qbCopyPadAddrE : MiniExpr 7 := .bin .add (.var 5) (.bin .add (.var 3) (.var 6))
def qbCopyPadValE : MiniExpr 7 := .load (.bin .add (.var 0) (.bin .add (.var 1) (.var 6)))

def qbCopyPadBody : List MiniInstr :=
  let al := seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 5))
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 6)
  let st := seqMini (qbCopyPadAddrE.compile 0) (seqMini (qbCopyPadValE.compile 1) [⟨.store, 0⟩])
  let inc := seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).compile 0)
    (setLocalProg 0 6)
  let lp := whileMini (qbCopyPadCond.compile 0) (seqMini st inc)
  let ret := seqMini ((MiniExpr.var 5 : MiniExpr 7).compile 0) freeFrameProg
  seqMini al (seqMini sIdx (seqMini lp ret))

def qbCopyPadCode : List MiniInstr := seqMini (allocFrameProg 5 7) qbCopyPadBody
def qbCopyPadBodyMem (copyLen dstLen : ℕ) : ℕ := dstLen + copyLen * 110 + 200
def qbCopyPadBodyTime (copyLen : ℕ) : ℕ := copyLen * 65 + 100
def qbCopyPadMem (copyLen dstLen : ℕ) : ℕ := 7 + 4 + 14 * 5 + qbCopyPadBodyMem copyLen dstLen
def qbCopyPadTime (copyLen : ℕ) : ℕ := 2 + 6 * 5 + qbCopyPadBodyTime copyLen

def qbCopyPadEnv (srcPtr startOff copyLen leftPad dstLen outPtr j : ℕ) : Fin 7 → ℕ
  | ⟨0, _⟩ => srcPtr
  | ⟨1, _⟩ => startOff
  | ⟨2, _⟩ => copyLen
  | ⟨3, _⟩ => leftPad
  | ⟨4, _⟩ => dstLen
  | ⟨5, _⟩ => outPtr
  | ⟨6, _⟩ => j

def qbCopyPadSpec (xs : List ℕ) (leftPad dstLen : ℕ) : List ℕ :=
  List.replicate leftPad 0 ++ xs ++ List.replicate (dstLen - leftPad - xs.length) 0

private theorem qbCopyPadSpec_getElem (xs : List ℕ) (leftPad dstLen j : ℕ)
    (hbd : leftPad + xs.length ≤ dstLen) (hj : j < dstLen)
    (hLt : j < (qbCopyPadSpec xs leftPad dstLen).length) :
    (qbCopyPadSpec xs leftPad dstLen)[j]'hLt =
      if j < leftPad then 0
      else if j < leftPad + xs.length then xs.getD (j - leftPad) 0 else 0 := by
  have _ := hbd
  have _ := hj
  dsimp only [qbCopyPadSpec] at hLt ⊢
  have hL1 : (List.replicate leftPad 0 ++ xs).length = leftPad + xs.length := by
    rw [List.length_append, List.length_replicate]
  have hL0 : (List.replicate leftPad 0).length = leftPad := List.length_replicate
  by_cases hj1 : j < leftPad
  · have ha1 : j < (List.replicate leftPad 0 ++ xs).length := by rw [hL1]; omega
    have ha2 : j < (List.replicate leftPad 0).length := by rw [hL0]; exact hj1
    rw [List.getElem_append_left ha1, List.getElem_append_left ha2, List.getElem_replicate,
      if_pos hj1]
  · by_cases hj2 : j < leftPad + xs.length
    · have ha1 : j < (List.replicate leftPad 0 ++ xs).length := by rw [hL1]; exact hj2
      have ha2 : (List.replicate leftPad 0).length ≤ j := by rw [hL0]; omega
      rw [List.getElem_append_left ha1, List.getElem_append_right ha2]
      simp only [List.length_replicate, if_neg hj1, if_pos hj2]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · have ha1 : (List.replicate leftPad 0 ++ xs).length ≤ j := by rw [hL1]; omega
      rw [List.getElem_append_right ha1, List.getElem_replicate, if_neg hj1, if_neg hj2]

def QBCopyPadPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ srcPtr startOff copyLen leftPad dstLen,
    args = [srcPtr, startOff, copyLen, leftPad, dstLen] ∧
    leftPad + copyLen ≤ dstLen ∧ dstLen < 2 ^ cfg.W ∧
    srcPtr + startOff + copyLen < 2 ^ cfg.W ∧
    ∀ j, j < copyLen →
      srcPtr + startOff + j < mem.length ∧
      srcPtr + startOff + j ≠ cfg.M ∧ mem.getD (srcPtr + startOff + j) 0 < 2 ^ cfg.W

def QBCopyPadPost (cfg : MiniCfg) (m0 mem : List ℕ) (args res : List ℕ) : Prop :=
  ∃ srcPtr startOff copyLen leftPad dstLen outPtr,
    args = [srcPtr, startOff, copyLen, leftPad, dstLen] ∧ res = [outPtr] ∧
    m0.length ≤ outPtr ∧
    ∀ xs : List ℕ, xs.length = copyLen →
      ArrOk cfg m0 (srcPtr + startOff) xs →
      ArrOk cfg mem outPtr (qbCopyPadSpec xs leftPad dstLen)

theorem qbCopyPadPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBCopyPadPre cfg m0.mem args) :
    QBCopyPadPre cfg m1.mem args := by
  rcases hp with ⟨sP, sO, cL, lP, dL, ha, h1, h2, h3, hs⟩
  refine ⟨sP, sO, cL, lP, dL, ha, h1, h2, h3, fun j hj => ?_⟩
  have hm := memFrame_false_range_getD hfr (fun u hu => ⟨(hs u hu).1, (hs u hu).2.1⟩) j hj
  exact ⟨hm.1, hm.2.1, by rw [hm.2.2]; exact (hs j hj).2.2⟩

theorem qbCopyPadPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBCopyPadPre cfg m.mem args) :
    QBCopyPadPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbCopyPadPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbCopyPadPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBCopyPadPost cfg m1.mem m2.mem args res) :
    QBCopyPadPost cfg m0.mem m2.mem args res := by
  rcases hp with ⟨sP, sO, cL, lP, dL, oP, ha, hr, ho, hfn⟩
  exact ⟨sP, sO, cL, lP, dL, oP, ha, hr, le_trans h01.1 ho,
    fun xs hlen harr => hfn xs hlen (arrOk_frameFalse h01 harr)⟩

theorem qbCopyPad_execOk {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib qbCopyPadCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          QBCopyPadPre cfg s.mem args ∧
          s.mem.length + qbCopyPadMem (args.getD 2 0) (args.getD 4 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + qbCopyPadMem (args.getD 2 0) (args.getD 4 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBCopyPadPost cfg s.mem s'.mem args res)
        (fun _ => qbCopyPadTime (args.getD 2 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbCopyPadBodyMem (a.getD 2 0) (a.getD 4 0)
  let bodyTime : List ℕ → ℕ := fun a => qbCopyPadBodyTime (a.getD 2 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 5) (K := 7) bodyMem bodyTime
    (PreMem := QBCopyPadPre cfg) (PostMem := fun m0 a m' res => QBCopyPadPost cfg m0 m' a res)
    (by decide) (fun _ _ ⟨_, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin _ hfpS0 hMutB hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨srcPtr, startOff, copyLen, leftPad, dstLen, rfl, hbd, hdstW, hsrcW, hsrc⟩
  have henv0 : (fun j : Fin 7 => ([srcPtr, startOff, copyLen, leftPad,
    dstLen] : List ℕ).getD j.1 0) =
      qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbCopyPadBodyMem copyLen dstLen ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h0W : 0 < 2 ^ cfg.W := Nat.two_pow_pos cfg.W
  have hS0SrcEq : ∀ {MutA : ℕ → Prop} {env : Fin 7 → ℕ} {Δ s j}, j < copyLen →
      FrameInv cfg MutA dataBits witBits fp 7 s0 env vs cs Δ s →
      srcPtr + (startOff + j) < s.mem.length ∧ srcPtr + (startOff + j) ≠ cfg.M ∧
        s.mem.getD (srcPtr + (startOff + j)) 0 = orig.mem.getD (srcPtr + startOff + j) 0 := by
    intro MutA env Δ s j hj hf
    have h1 := hsrc j hj
    have hlt0 : srcPtr + startOff + j < s0.mem.length := lt_of_lt_of_le h1.1 hfrOrig.1
    have hg0 := hfrOrig.2 _ h1.1 (fun x => x) h1.2.1
    have hnf : ¬ (fp ≤ srcPtr + startOff + j ∧ srcPtr + startOff + j < fp + 7) := by omega
    have hgf := hf.2.1.2 _ hlt0 hnf h1.2.1
    have := hf.2.1.1
    refine ⟨by omega, by omega, ?_⟩
    rw [show srcPtr + (startOff + j) = srcPtr + startOff + j by omega,
      List.getD_eq_getElem?_getD, hgf, hg0, ← List.getD_eq_getElem?_getD]
  have hAl : MiniStateOk lib
      (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 5)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 7 s0
        (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen 0 0) vs cs 0 s)
      (fun s => ∃ outPtr Mut', (∀ a, Mut a → Mut' a) ∧ s0.mem.length ≤ outPtr ∧
        outPtr + dstLen ≤ s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 7 s0
          (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr 0) vs cs
          (dstLen + 20) s ∧
        (∀ j, j < dstLen → Mut' (outPtr + j) ∧ s.mem.getD (outPtr + j) 0 = 0)) 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_allocSet_le (i := 5) (lenE := .var 4) (envOf := readEnv fp 7) (Δ := 0)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbCopyPadBodyMem] at hs0Max
          have hmc : (MiniExpr.var 4 : MiniExpr 7).memCost = 8 := rfl
          have hev4 : (MiniExpr.var 4 : MiniExpr 7).eval cfg witBits s.mem
              (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen 0 0) = dstLen := rfl
          exact ⟨hf, trivial, by rw [hev4, hmc]; omega⟩)
        (fun s s' ptr hf hp1 hpLen hf' _ hz => by
          have hev4 : (MiniExpr.var 4 : MiniExpr 7).eval cfg witBits s.mem
              (readEnv fp 7 s) = dstLen := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev4] at hpLen hz
          have hupd : Function.update (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen 0 0)
              5 ptr = qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen ptr 0 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.var 4 : MiniExpr 7).memCost = 8 := rfl
          have hev4' : (MiniExpr.var 4 : MiniExpr 7).eval cfg witBits s.mem
              (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen 0 0) = dstLen := rfl
          rw [miniFrameOk_readEnv_eq hf.1, hev4', hupd] at hf'
          refine ⟨ptr, fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + dstLen), fun _ h => Or.inl h,
            le_trans hf.2.1.1 hp1, hpLen,
            ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩,
            fun j hj => ⟨Or.inr (by omega), getElem?_some_getD (hz j hj)⟩⟩))
  let hextAfter : ∀ (outPtr : ℕ) (Mut' : ℕ → Prop),
      (∀ a, Mut a → Mut' a) → s0.mem.length ≤ outPtr →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 6))
          (seqMini (whileMini (qbCopyPadCond.compile 0)
              (seqMini (seqMini (qbCopyPadAddrE.compile 0)
                  (seqMini (qbCopyPadValE.compile 1) [⟨.store, 0⟩]))
                (seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).compile 0)
                  (setLocalProg 0 6))))
            (seqMini ((MiniExpr.var 5 : MiniExpr 7).compile 0) freeFrameProg)))
        cfg dataBits witBits
        (fun s => outPtr + dstLen ≤ s.mem.length ∧
          FrameInv cfg Mut' dataBits witBits fp 7 s0
            (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr 0) vs cs
            (dstLen + 20) s ∧
          (∀ j, j < dstLen → Mut' (outPtr + j) ∧ s.mem.getD (outPtr + j) 0 = 0))
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem [srcPtr, startOff, copyLen, leftPad, dstLen] ∧
          QBCopyPadPost cfg orig.mem s'.mem [srcPtr, startOff, copyLen, leftPad, dstLen] res)
        (copyLen * 65 + 90) := by
    intro outPtr Mut' hSubMut hOutS0
    have hSIdx : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 7).compile 0) (setLocalProg 0 6))
        cfg dataBits witBits
        (fun s => outPtr + dstLen ≤ s.mem.length ∧
          FrameInv cfg Mut' dataBits witBits fp 7 s0
            (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr 0) vs cs
            (dstLen + 20) s ∧
          (∀ j, j < dstLen → Mut' (outPtr + j) ∧ s.mem.getD (outPtr + j) 0 = 0))
        (fun s => outPtr + dstLen ≤ s.mem.length ∧
          FrameInv cfg Mut' dataBits witBits fp 7 s0
            (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr 0) vs cs
            (dstLen + 32) s ∧
          (∀ j, j < dstLen → Mut' (outPtr + j) ∧ s.mem.getD (outPtr + j) 0 = 0)) 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := 6) (e := (.const 0 : MiniExpr 7)) (envOf := readEnv fp 7)
          (Δ := dstLen + 20)
          (fun s ⟨_, hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbCopyPadBodyMem] at hs0Max
            have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
            exact ⟨hf, h0W, by omega⟩)
          (fun s s' ⟨hlenS, hf, hm0⟩ hf' hfr => by
            have hev : (MiniExpr.const 0 : MiniExpr 7).eval cfg witBits s.mem
                (readEnv fp 7 s) = 0 := rfl
            have hupd : Function.update
                (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr 0) 6 0 =
                qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr 0 := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 7).memCost = 2 := rfl
            refine ⟨le_trans hlenS hfr.1,
              ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩,
              fun j hj => ⟨(hm0 j hj).1, ?_⟩⟩
            have := hfpMin; have := hfpS0; have := hOutS0
            have hnf : ¬ (fp ≤ outPtr + j ∧ outPtr + j < fp + 7) := by omega
            have hneM : outPtr + j ≠ cfg.M := by have := hf.1.2.1; have := cfg.minAddr_ge; omega
            have hg := hfr.2 (outPtr + j) (by omega) hnf hneM
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
            exact (hm0 j hj).2))
    let LoopInv : MiniState → Prop := fun s =>
      ∃ idx, idx ≤ copyLen ∧ outPtr + dstLen ≤ s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 7 s0
          (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr idx) vs cs
          (dstLen + 32 + idx * 98) s ∧
        (∀ j, j < dstLen → Mut' (outPtr + j)) ∧
        (∀ j, j < leftPad + idx → outPtr + j ≠ cfg.M ∧
          s.mem.getD (outPtr + j) 0 =
            if j < leftPad then 0 else orig.mem.getD (srcPtr + startOff + (j - leftPad)) 0) ∧
        (∀ j, leftPad + idx ≤ j → j < dstLen →
          outPtr + j ≠ cfg.M ∧ s.mem.getD (outPtr + j) 0 = 0)
    let BodyPre : MiniState → Prop := fun s =>
      ∃ idx, idx < copyLen ∧ outPtr + dstLen ≤ s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 7 s0
          (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr idx) vs cs
          (dstLen + 50 + idx * 98) s ∧
        (∀ j, j < dstLen → Mut' (outPtr + j)) ∧
        (∀ j, j < leftPad + idx → outPtr + j ≠ cfg.M ∧
          s.mem.getD (outPtr + j) 0 =
            if j < leftPad then 0 else orig.mem.getD (srcPtr + startOff + (j - leftPad)) 0) ∧
        (∀ j, leftPad + idx ≤ j → j < dstLen →
          outPtr + j ≠ cfg.M ∧ s.mem.getD (outPtr + j) 0 = 0)
    let LoopPost : MiniState → Prop := fun s =>
      outPtr + dstLen ≤ s.mem.length ∧
        FrameInv cfg Mut' dataBits witBits fp 7 s0
          (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr copyLen) vs cs
          (dstLen + 50 + copyLen * 98) s ∧
        (∀ j, j < leftPad + copyLen → outPtr + j ≠ cfg.M ∧
          s.mem.getD (outPtr + j) 0 =
            if j < leftPad then 0 else orig.mem.getD (srcPtr + startOff + (j - leftPad)) 0) ∧
        (∀ j, leftPad + copyLen ≤ j → j < dstLen →
          outPtr + j ≠ cfg.M ∧ s.mem.getD (outPtr + j) 0 = 0)
    let Var : MiniState → ℕ := fun s => copyLen - s.mem.getD (fp + 6) 0
    have hBodyOk : MiniExecBlockOk lib
        (seqMini (seqMini (qbCopyPadAddrE.compile 0)
            (seqMini (qbCopyPadValE.compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 6)))
        cfg dataBits witBits BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => 43) := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨idx, hidx, hlenS, hf, hmo, hpref, hsuf⟩ hcont'
      have hVarSc : Var ms' = copyLen - idx := by
        have hg := hf.1.2.2.2 ⟨6, by decide⟩
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
      have haMem : qbCopyPadAddrE.memCost = 28 := rfl
      have hvMem : qbCopyPadValE.memCost = 30 := rfl
      have hStore : MiniStateOk lib
          (seqMini (qbCopyPadAddrE.compile 0) (seqMini (qbCopyPadValE.compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits
          (fun s => outPtr + dstLen ≤ s.mem.length ∧
            FrameInv cfg Mut' dataBits witBits fp 7 s0
              (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr idx) vs cs
              (dstLen + 50 + idx * 98) s ∧
            (∀ j, j < leftPad + idx → outPtr + j ≠ cfg.M ∧
              s.mem.getD (outPtr + j) 0 =
                if j < leftPad then 0
                else orig.mem.getD (srcPtr + startOff + (j - leftPad)) 0) ∧
            (∀ j, leftPad + idx ≤ j → j < dstLen →
              outPtr + j ≠ cfg.M ∧ s.mem.getD (outPtr + j) 0 = 0))
          (fun s => outPtr + dstLen ≤ s.mem.length ∧
            FrameInv cfg Mut' dataBits witBits fp 7 s0
              (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr idx) vs cs
              (dstLen + 108 + idx * 98) s ∧
            (∀ j, j < leftPad + (idx + 1) → outPtr + j ≠ cfg.M ∧
              s.mem.getD (outPtr + j) 0 =
                if j < leftPad then 0
                else orig.mem.getD (srcPtr + startOff + (j - leftPad)) 0) ∧
            (∀ j, leftPad + (idx + 1) ≤ j → j < dstLen →
              outPtr + j ≠ cfg.M ∧ s.mem.getD (outPtr + j) 0 = 0)) 30 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_store (addrE := qbCopyPadAddrE) (valE := qbCopyPadValE)
            (envOf := readEnv fp 7) (Δ := dstLen + 50 + idx * 98)
            (fun s ⟨hlenS0, hf0L, _, _⟩ => by
              rw [miniFrameOk_readEnv_eq hf0L.1]
              have := hf0L.2.2; dsimp only [qbCopyPadBodyMem] at hs0Max
              have hMul : idx * 98 ≤ copyLen * 110 :=
                Nat.mul_le_mul (le_of_lt hidx) (by decide)
              have hExp : dstLen + 50 + idx * 98 + 28 + 30 + 12 ≤
                  dstLen + copyLen * 110 + 200 := by omega
              have hSlt : s.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
              have hAddW : outPtr + (leftPad + idx) < 2 ^ cfg.W := by omega
              have hAddL : outPtr + (leftPad + idx) < s.mem.length := by omega
              have hNout : ¬ (fp ≤ outPtr + (leftPad + idx) ∧ outPtr + (leftPad + idx) < fp + 7) :=
                by omega
              have hs0j := hS0SrcEq hidx hf0L
              refine ⟨hf0L, ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], trivial,
                trivial, by
                  dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, qbCopyPadEnv]; omega⟩,
                hAddW⟩,
                ⟨⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], trivial, trivial, by
                    dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, qbCopyPadEnv]; omega⟩,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, qbCopyPadEnv]; omega⟩,
                  hs0j.1, hs0j.2.1⟩,
                by omega, hmo (leftPad + idx) (by omega), hNout,
                by have := hfpMin; have := hfpS0; have := hOutS0; have := cfg.minAddr_ge
                   dsimp only [qbCopyPadAddrE, MiniExpr.eval, miniBinEval, qbCopyPadEnv]
                   omega, hAddL⟩)
            (fun s s' ⟨hlenS0, hf0L, hprefS, hsufS⟩ hf' hml' hpres hval' => by
              have hs0j := hS0SrcEq hidx hf0L
              have hevA : qbCopyPadAddrE.eval cfg witBits s.mem (readEnv fp 7 s) =
                  outPtr + (leftPad + idx) := by rw [miniFrameOk_readEnv_eq hf0L.1]; rfl
              have hevV : qbCopyPadValE.eval cfg witBits s.mem (readEnv fp 7 s) =
                  orig.mem.getD (srcPtr + startOff + idx) 0 := by
                rw [miniFrameOk_readEnv_eq hf0L.1]; exact hs0j.2.2
              rw [miniFrameOk_readEnv_eq hf0L.1] at hf'
              rw [hevA] at hpres hval'
              rw [hevV] at hval'
              have hle := mem_len_le_of_store (addr := outPtr + (leftPad + idx)) hf0L.1.1.hLen
                (by omega) hpres hval'
              have hlenS' : outPtr + dstLen ≤ s'.mem.length := le_trans hlenS0 hle
              have hneM_idx : outPtr + (leftPad + idx) ≠ cfg.M :=
                (hsufS (leftPad + idx) le_rfl (by omega)).1
              refine ⟨hlenS', ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                fun j hj => ?_, fun j hj1 hj2 => ?_⟩
              · rcases (by omega : j < leftPad + idx ∨ j = leftPad + idx) with hlt | hEq
                · refine ⟨(hprefS j hlt).1, ?_⟩
                  have hjLt : outPtr + j < s.mem.length := by omega
                  have hjNe : outPtr + j ≠ outPtr + (leftPad + idx) := by omega
                  rw [List.getD_eq_getElem?_getD, hpres _ hjLt hjNe (hprefS j hlt).1,
                    ← List.getD_eq_getElem?_getD]
                  exact (hprefS j hlt).2
                · subst hEq
                  refine ⟨hneM_idx, ?_⟩
                  rw [if_neg (by omega), show leftPad + idx - leftPad = idx by omega]
                  exact getElem?_some_getD hval'
              · have hsu := hsufS j (by omega) hj2
                refine ⟨hsu.1, ?_⟩
                have hjLt : outPtr + j < s.mem.length := by omega
                have hjNe : outPtr + j ≠ outPtr + (leftPad + idx) := by omega
                rw [List.getD_eq_getElem?_getD, hpres _ hjLt hjNe hsu.1,
                  ← List.getD_eq_getElem?_getD]
                exact hsu.2))
      have hInc : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 6))
          cfg dataBits witBits
          (fun s => outPtr + dstLen ≤ s.mem.length ∧
            FrameInv cfg Mut' dataBits witBits fp 7 s0
              (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr idx) vs cs
              (dstLen + 108 + idx * 98) s ∧
            (∀ j, j < leftPad + (idx + 1) → outPtr + j ≠ cfg.M ∧
              s.mem.getD (outPtr + j) 0 =
                if j < leftPad then 0
                else orig.mem.getD (srcPtr + startOff + (j - leftPad)) 0) ∧
            (∀ j, leftPad + (idx + 1) ≤ j → j < dstLen →
              outPtr + j ≠ cfg.M ∧ s.mem.getD (outPtr + j) 0 = 0))
          (fun s' => LoopInv s' ∧ Var s' < Var ms') 13 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (i := 6) (e := .bin .add (.var 6) (.const 1))
            (envOf := readEnv fp 7) (Δ := dstLen + 108 + idx * 98)
            (fun s ⟨_, hf0L, _⟩ => by
              rw [miniFrameOk_readEnv_eq hf0L.1]
              have := hf0L.2.2; dsimp only [qbCopyPadBodyMem] at hs0Max
              have hMul : idx * 98 ≤ copyLen * 110 :=
                Nat.mul_le_mul (le_of_lt hidx) (by decide)
              have hExp : dstLen + 108 + idx * 98 + 12 + 14 ≤
                  dstLen + copyLen * 110 + 200 := by omega
              have hmc : (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).memCost = 12 := rfl
              exact ⟨hf0L, ⟨by simp [isMiniBinOp], trivial, h1W,
                by dsimp only [MiniBinSafe, MiniExpr.eval, qbCopyPadEnv]; omega⟩, by omega⟩)
            (fun s s' ⟨hlenS0, hf0L, hp1, hs1⟩ hf' hfr => by
              have hev : (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).eval cfg witBits s.mem
                  (readEnv fp 7 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hf0L.1]; rfl
              have hupd : Function.update
                  (qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr idx) 6 (idx + 1) =
                  qbCopyPadEnv srcPtr startOff copyLen leftPad dstLen outPtr (idx + 1) := by
                funext j; fin_cases j <;> rfl
              rw [hev, miniFrameOk_readEnv_eq hf0L.1, hupd] at hf'
              have hExp : dstLen + 108 + idx * 98 + 12 + 10 = dstLen + 32 + (idx + 1) * 98 := by
                ring
              have hVarS' : Var s' = copyLen - (idx + 1) := by
                have hg := hf'.1.2.2.2 ⟨6, by decide⟩
                simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
              have hmc1 :
                  (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).memCost = 12 := rfl
              refine ⟨⟨idx + 1, hidx, le_trans hlenS0 hfr.1,
                ⟨hf'.1, hf'.2.1, by
                  have := hf'.2.2; rw [hmc1, hExp] at this; exact this⟩, hmo,
                fun j hj => ?_, fun j hj1 hj2 => ?_⟩, by rw [hVarS', hVarSc]; omega⟩
              · have hnf : ¬ (fp ≤ outPtr + j ∧ outPtr + j < fp + 7) := by omega
                have hg := hfr.2 (outPtr + j) (by omega) hnf (hp1 j hj).1
                refine ⟨(hp1 j hj).1, ?_⟩
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact (hp1 j hj).2
              · have hnf : ¬ (fp ≤ outPtr + j ∧ outPtr + j < fp + 7) := by omega
                have hg := hfr.2 (outPtr + j) (by omega) hnf (hs1 j hj1 hj2).1
                refine ⟨(hs1 j hj1 hj2).1, ?_⟩
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact (hs1 j hj1 hj2).2))
      exact (miniStateOk_seq hStore hInc) he' hc' hrel' hlen' hpc' ⟨hlenS, hf, hpref, hsuf⟩ hcont'
    have hLoop : MiniStateOk lib (whileMini (qbCopyPadCond.compile 0)
        (seqMini (seqMini (qbCopyPadAddrE.compile 0)
            (seqMini (qbCopyPadValE.compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 7).compile 0)
            (setLocalProg 0 6))))
        cfg dataBits witBits LoopInv LoopPost ((copyLen + 1) * 54) :=
      miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
        (fun s _ => by
          have hcT : qbCopyPadCond.timeCost = 9 := rfl
          have hSub : Var s ≤ copyLen := Nat.sub_le _ _
          rw [hcT]; exact Nat.mul_le_mul_right 54 (by omega))
        (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 7) qbCopyPadCond 43
          vs cs
          (fun s ⟨idx, hle, hlenS, hf, _, _, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbCopyPadBodyMem] at hs0Max
            have hcM : qbCopyPadCond.memCost = 18 := rfl
            have hMul : idx * 98 ≤ copyLen * 110 :=
              Nat.mul_le_mul (by omega) (by decide)
            have hExp : dstLen + 32 + idx * 98 + 18 + 12 ≤
                dstLen + copyLen * 110 + 200 := by omega
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
          hBodyOk
          (fun s s1 ⟨idx, hle, hlenS, hf, hmo, hpr, hsu⟩ hfr _ hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hEq : idx = copyLen := by
              change (if idx < copyLen then 1 else 0) = 0 at hev0
              by_contra hne; rw [if_pos (by omega)] at hev0; omega
            subst hEq
            have hcM : qbCopyPadCond.memCost = 18 := rfl
            refine ⟨le_trans hlenS hfr.1,
              ⟨hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩,
              fun j hj => ?_, fun j hj1 hj2 => ?_⟩
            · have hm := memFrame_false_range_getD hfr
                (fun u hu => ⟨by omega, (hpr u hu).1⟩) j hj
              exact ⟨(hpr j hj).1, by rw [hm.2.2]; exact (hpr j hj).2⟩
            · have hm := memFrame_false_range_getD hfr (ptr := outPtr) (len := dstLen)
                (fun u hu => ⟨by omega, by
                  rcases Nat.lt_or_ge u (leftPad + idx) with hu1 | hu2
                  · exact (hpr u hu1).1
                  · exact (hsu u hu2 hu).1⟩) j hj2
              exact ⟨(hsu j hj1 hj2).1, by rw [hm.2.2]; exact (hsu j hj1 hj2).2⟩)
          (fun s s1 ⟨idx, hle, hlenS, hf, hmo, hpr, hsu⟩ hfr _ hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hLt : idx < copyLen := by
              change (if idx < copyLen then 1 else 0) ≠ 0 at hevnz
              by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
            have hcM : qbCopyPadCond.memCost = 18 := rfl
            have hVs : Var s = copyLen - idx := by
              have hg := hf.1.2.2.2 ⟨6, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            have hVs1 : Var s1 = copyLen - idx := by
              have hg := hfs.2.2.2 ⟨6, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            refine ⟨⟨idx, hLt, le_trans hlenS hfr.1,
              ⟨hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, hmo,
              fun j hj => ?_, fun j hj1 hj2 => ?_⟩, by omega⟩
            · have hm := memFrame_false_range_getD hfr
                (fun u hu => ⟨by omega, (hpr u hu).1⟩) j hj
              exact ⟨(hpr j hj).1, by rw [hm.2.2]; exact (hpr j hj).2⟩
            · have hm := memFrame_false_range_getD hfr (ptr := outPtr) (len := dstLen)
                (fun u hu => ⟨by omega, by
                  rcases Nat.lt_or_ge u (leftPad + idx) with hu1 | hu2
                  · exact (hpr u hu1).1
                  · exact (hsu u hu2 hu).1⟩) j hj2
              exact ⟨(hsu j hj1 hj2).1, by rw [hm.2.2]; exact (hsu j hj1 hj2).2⟩)
          (fun _ s' ⟨idx, hle, _, _⟩ ⟨idx', hle', _, hf', _, _, _⟩ => by
            have := hf'.2.2; dsimp only [qbCopyPadBodyMem] at hs0Max
            have hMul : idx' * 98 ≤ copyLen * 110 :=
              Nat.mul_le_mul (by omega) (by decide)
            have hExp : dstLen + 32 + idx' * 98 + 4 ≤
                dstLen + copyLen * 110 + 200 := by omega
            exact ⟨hf'.1.1.hLen, by omega⟩)
          (fun _ p ⟨idx, hlt, hl, hf, hm, hpr, hsu⟩ =>
            ⟨idx, hlt, hl, frameInv_with_pc p hf, hm, hpr, hsu⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨idx, hle, hl, hf, hm, hpr, hsu⟩ =>
            ⟨idx, hle, hl, frameInv_with_pc p hf, hm, hpr, hsu⟩)
          (fun _ p ⟨hl, hf, hpr, hsu⟩ => ⟨hl, frameInv_with_pc p hf, hpr, hsu⟩)
          (fun _ ⟨idx, hlt, _, hf, _, _, _⟩ => by
            have hg := hf.1.2.2.2 ⟨6, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
            exact Nat.sub_pos_of_lt hlt))
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 5 : MiniExpr 7).compile 0) freeFrameProg)
        cfg dataBits witBits LoopPost
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem [srcPtr, startOff, copyLen, leftPad, dstLen] ∧
          QBCopyPadPost cfg orig.mem s'.mem [srcPtr, startOff, copyLen, leftPad, dstLen] res) 6 :=
      miniStateOk_mono (fun _ h => h)
        (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ⟨res, hok, hfr, by
          dsimp only [bodyMem, qbCopyPadBodyMem, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          have hmc : (MiniExpr.var 5 : MiniExpr 7).memCost = 8 := rfl
          have hMul : copyLen * 98 ≤ copyLen * 110 :=
            Nat.mul_le_mul_left copyLen (by decide)
          have hExp : dstLen + 50 + copyLen * 98 + 8 + 4 ≤
              dstLen + copyLen * 110 + 200 := by omega
          omega, hpost⟩)
        (by decide)
        (miniStateOk_returnExpr_shrink_pres hSubMut hMutB
          (e := (.var 5 : MiniExpr 7)) (envOf := readEnv fp 7)
          (Δ := dstLen + 50 + copyLen * 98)
          (PostMem := fun _ a m' r' => QBCopyPadPost cfg orig.mem m' a r')
          (args := [srcPtr, startOff, copyLen, leftPad, dstLen])
          (fun s ⟨hlenS, hf, _, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbCopyPadBodyMem] at hs0Max
            have hmc : (MiniExpr.var 5 : MiniExpr 7).memCost = 8 := rfl
            have hMul : copyLen * 98 ≤ copyLen * 110 :=
              Nat.mul_le_mul_left copyLen (by decide)
            have hExp : dstLen + 50 + copyLen * 98 + 8 + 12 ≤
                dstLen + copyLen * 110 + 200 := by omega
            exact ⟨hf, trivial, by omega⟩)
          (fun s s' ⟨hlenS, hf, hpr, hsu⟩ _ hfrSelf hml => by
            have hev : (MiniExpr.var 5 : MiniExpr 7).eval cfg witBits s.mem
                (readEnv fp 7 s) = outPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            rw [hev]
            have hmc : (MiniExpr.var 5 : MiniExpr 7).memCost = 8 := rfl
            have hMul : copyLen * 98 ≤ copyLen * 110 :=
              Nat.mul_le_mul_left copyLen (by decide)
            have hExp : dstLen + 50 + copyLen * 98 + 8 + 4 ≤
                dstLen + copyLen * 110 + 200 := by omega
            have hSlt : s'.mem.length < 2 ^ cfg.W :=
              lt_of_le_of_lt (by dsimp only [qbCopyPadBodyMem] at hs0Max; omega) cfg.hMaxW
            refine ⟨srcPtr, startOff, copyLen, leftPad, dstLen, outPtr, rfl, rfl,
              le_trans hfrOrig.1 hOutS0, fun xs hxsLen hxsArr => ?_⟩
            have hspLen : (qbCopyPadSpec xs leftPad dstLen).length = dstLen := by
              dsimp only [qbCopyPadSpec]; simp; omega
            have hle' : outPtr + dstLen ≤ s'.mem.length := le_trans hlenS hfrSelf.1
            refine ⟨by rw [hspLen]; exact hle',
              by rw [hspLen]; omega, fun j hj => ?_⟩
            rw [hspLen] at hj
            have hneM : outPtr + j ≠ cfg.M := by
              have := hfpMin; have := hf.1.2.1; have := cfg.minAddr_ge; omega
            have hm := memFrame_false_range_getD hfrSelf (ptr := outPtr) (len := dstLen)
              (fun u hu => ⟨by omega, by
                have := hfpMin; have := hf.1.2.1; have := cfg.minAddr_ge; omega⟩) j hj
            rw [hm.2.2, qbCopyPadSpec_getElem xs leftPad dstLen j (by omega) hj]
            by_cases hj1 : j < leftPad
            · rw [if_pos hj1]
              exact ⟨hneM, (hpr j (by omega)).2.trans (if_pos hj1), h0W⟩
            · by_cases hj2 : j < leftPad + copyLen
              · have hj2' : j < leftPad + xs.length := by omega
                have hgetXs : xs.getD (j - leftPad) 0 = xs[j - leftPad]'(by omega) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some]
                rw [if_neg hj1, if_pos hj2', hgetXs]
                have hx := hxsArr.2.2 (j - leftPad) (by omega)
                refine ⟨hneM, ?_, hx.2.2⟩
                rw [(hpr j hj2).2, if_neg hj1, hx.2.1]
              · have hj2' : ¬ j < leftPad + xs.length := by omega
                rw [if_neg hj1, if_neg hj2']
                exact ⟨hneM, (hsu j (by omega) hj).2, h0W⟩))
    intro code_ hxt_
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by
        have hMul : (copyLen + 1) * 54 ≤ (copyLen + 1) * 65 :=
          Nat.mul_le_mul_left _ (by decide)
        have : (copyLen + 1) * 65 = copyLen * 65 + 65 := by ring
        omega)
      (miniStateOk_seq hSIdx (miniStateOk_seq
        (miniStateOk_mono (fun s ⟨hl, hf, hm⟩ => ⟨0, Nat.zero_le _, hl,
          ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩, fun j hj => (hm j hj).1,
          fun j hj => ⟨by have := hfpMin; have := hf.1.2.1; have := cfg.minAddr_ge; omega,
            by simp only [Nat.add_zero] at hj; rw [if_pos hj]; exact (hm j (by omega)).2⟩,
          fun j hj1 hj2 => ⟨by
            have := hfpMin; have := hf.1.2.1; have := cfg.minAddr_ge; omega, (hm j hj2).2⟩⟩)
          (fun _ h => h) le_rfl hLoop) hRet)) hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by
      dsimp only [bodyTime, qbCopyPadBodyTime, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      omega)
    (miniStateOk_seq hAl (fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨outPtr, Mut', hSM, hO, hL, hf', hmu⟩ hcont' =>
      (hextAfter outPtr Mut' hSM hO) he' hc' hrel' hlen' hpc' ⟨hL, hf', hmu⟩ hcont')))
    hext hc hrel hlen hpc hf0 hcont

/-- Append one gate `(w1, w2, mask)` to `(bPtr, gatesPtr)` and return the output wire index.
Args: `[bPtr, gatesPtr, maxGates, w1, w2, mask]`.
Locals (`K = 9`): `0: bPtr, 1: gatesPtr, 2: maxGates, 3: w1, 4: w2, 5: mask, 6: wOut, 7: ng,
8: addr`. -/
def qbGateBody : List MiniInstr :=
  let sW := seqMini ((MiniExpr.load (.var 0) : MiniExpr 9).compile 0) (setLocalProg 0 6)
  let sNg := seqMini ((MiniExpr.load (.bin .add (.var 0) (.const 1)) : MiniExpr 9).compile 0)
    (setLocalProg 0 7)
  let sAd := seqMini
    ((MiniExpr.bin .add (.var 1) (.bin .mul (.const 3) (.var 7)) : MiniExpr 9).compile 0)
    (setLocalProg 0 8)
  let st0 := seqMini ((MiniExpr.var 8 : MiniExpr 9).compile 0)
    (seqMini ((MiniExpr.var 3 : MiniExpr 9).compile 1) [⟨.store, 0⟩])
  let st1 := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 9).compile 0)
    (seqMini ((MiniExpr.var 4 : MiniExpr 9).compile 1) [⟨.store, 0⟩])
  let st2 := seqMini ((MiniExpr.bin .add (.var 8) (.const 2) : MiniExpr 9).compile 0)
    (seqMini ((MiniExpr.var 5 : MiniExpr 9).compile 1) [⟨.store, 0⟩])
  let stNg := seqMini ((MiniExpr.bin .add (.var 0) (.const 1) : MiniExpr 9).compile 0)
    (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 9).compile 1) [⟨.store, 0⟩])
  let stW := seqMini ((MiniExpr.var 0 : MiniExpr 9).compile 0)
    (seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 9).compile 1) [⟨.store, 0⟩])
  let ret := seqMini ((MiniExpr.var 6 : MiniExpr 9).compile 0) freeFrameProg
  seqMini sW (seqMini sNg (seqMini sAd (seqMini st0 (seqMini st1 (seqMini st2
    (seqMini stNg (seqMini stW ret)))))))

def qbGateCode : List MiniInstr := seqMini (allocFrameProg 6 9) qbGateBody
def qbGateBodyMem : ℕ := 250
def qbGateBodyTime : ℕ := 150
def qbGateMem : ℕ := 9 + 4 + 14 * 6 + qbGateBodyMem
def qbGateTime : ℕ := 2 + 6 * 6 + qbGateBodyTime

def qbGateEnv (bPtr gatesPtr maxGates w1 w2 mask wOut ng addr : ℕ) : Fin 9 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => w1
  | ⟨4, _⟩ => w2
  | ⟨5, _⟩ => mask
  | ⟨6, _⟩ => wOut
  | ⟨7, _⟩ => ng
  | ⟨8, _⟩ => addr

def QBGatePre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates w1 w2 mask qb,
    args = [bPtr, gatesPtr, maxGates, w1, w2, mask] ∧
    w1 < 2 ^ cfg.W ∧ w2 < 2 ^ cfg.W ∧ mask < 16 ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 1 ≤ maxGates ∧ qb.nextWire + 1 < 2 ^ cfg.W

def QBGatePost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates w1 w2 mask resW,
    args = [bPtr, gatesPtr, maxGates, w1, w2, mask] ∧ res = [resW] ∧
    ∀ qb, BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildGateMask qb w1 w2 mask
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbGatePre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBGatePre cfg m0.mem args) :
    QBGatePre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, w1, w2, msk, qb, ha, h1, h2, h3, hqb, hg, hnw⟩
  exact ⟨bP, gP, mG, w1, w2, msk, qb, ha, h1, h2, h3, builderMemOk_frameFalse hfr hqb, hg, hnw⟩

theorem qbGatePre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBGatePre cfg m.mem args) :
    QBGatePre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbGatePre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbGatePost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBGatePost cfg m1.mem args m2.mem res) :
    QBGatePost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, w1, w2, msk, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, w1, w2, msk, rW, ha, hr, fun qb hqb =>
    hfn qb (builderMemOk_frameFalse h01 hqb)⟩

theorem qbGatePost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBGatePost cfg m0.mem args m1.mem res) :
    QBGatePost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, w1, w2, msk, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, w1, w2, msk, rW, ha, hr, fun qb hqb => ?_⟩
  have h1 := hfn qb hqb
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

private theorem qGateMask_mask_eq (mask : ℕ) (h : mask < 16) :
    qGateMask (mask.testBit 0) (mask.testBit 1) (mask.testBit 2) (mask.testBit 3) = mask := by
  rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3 ∨ mask = 4 ∨
      mask = 5 ∨ mask = 6 ∨ mask = 7 ∨ mask = 8 ∨ mask = 9 ∨ mask = 10 ∨
      mask = 11 ∨ mask = 12 ∨ mask = 13 ∨ mask = 14 ∨ mask = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem qbGate_execOk {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib qbGateCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBGatePre cfg s.mem args ∧ s.mem.length + qbGateMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbGateMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBGatePost cfg s.mem args s'.mem res)
        (fun _ => qbGateTime) := by
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 6) (K := 9)
    (fun _ => qbGateBodyMem) (fun _ => qbGateBodyTime) (MutOf := builderMutOf)
    (PreMem := QBGatePre cfg) (PostMem := QBGatePost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin _ hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, w1, w2, mask, qb, rfl, hw1W, hw2W, hmsk16,
    hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have henv0 : (fun j : Fin 9 => ([bPtr, gatesPtr, maxGates, w1, w2, mask] : List ℕ).getD j.1 0) =
      qbGateEnv bPtr gatesPtr maxGates w1 w2 mask 0 0 0 := by funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbGateBodyMem ≤ cfg.maxMem := by
    have := hf0.2.1.1; omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h3W : 3 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have hmskW : mask < 2 ^ cfg.W := lt_of_lt_of_le hmsk16 (by omega)
  have hBMut : ∀ a, BuilderMut bPtr gatesPtr maxGates a → Mut a := fun a ha => hmut0 a ha
  have hBNout : ∀ a, BuilderMut bPtr gatesPtr maxGates a → ¬ (fp ≤ a ∧ a < fp + 9) := fun a ha =>
    by have := hMutB a (hBMut a ha); omega
  obtain ⟨hbLen, hbW, hbm0, hbm1, hgLen, hgW, hgm, hdisj, hqbLen, hqbW, hgetNW, hgetNG,
    hgates0⟩ := id hqb0
  let ng := qb.gates.length
  let wOut := qb.nextWire
  let addr := gatesPtr + 3 * ng
  have hAddrW : addr < 2 ^ cfg.W := by omega
  have hAddrM : addr < s0.mem.length := by omega
  have hBM_b0 : BuilderMut bPtr gatesPtr maxGates bPtr := Or.inl (by omega)
  have hBM_b1 : BuilderMut bPtr gatesPtr maxGates (bPtr + 1) := Or.inl (by omega)
  have hBM_g0 : BuilderMut bPtr gatesPtr maxGates addr := Or.inr (by omega)
  have hBM_g1 : BuilderMut bPtr gatesPtr maxGates (addr + 1) := Or.inr (by omega)
  have hBM_g2 : BuilderMut bPtr gatesPtr maxGates (addr + 2) := Or.inr (by omega)
  let St := fun wO nG ad Δ s =>
    MutFrameInv cfg Mut (builderMutOf [bPtr, gatesPtr, maxGates, w1, w2, mask])
      dataBits witBits fp 9 s0 (qbGateEnv bPtr gatesPtr maxGates w1 w2 mask wO nG ad) vs cs Δ s
  have hSW : MiniStateOk lib
      (seqMini ((MiniExpr.load (.var 0) : MiniExpr 9).compile 0) (setLocalProg 0 6))
      cfg dataBits witBits
      (fun s => St 0 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb)
      (fun s => St wOut 0 0 20 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb) 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 6) (e := .load (.var 0)) (envOf := readEnv fp 9) (Δ := 0)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbGateBodyMem] at hs0Max
          have hmc : (MiniExpr.load (.var 0) : MiniExpr 9).memCost = 10 := rfl
          exact ⟨hf, ⟨trivial, by
            dsimp only [MiniExpr.eval, qbGateEnv]
            exact Nat.lt_of_lt_of_le (by omega) hf.2.1.1, hbm0⟩, by omega⟩)
        (fun s s' ⟨hf, hbm⟩ hf' hfr => by
          have heq0 : s.mem.getD bPtr 0 = wOut := hbm.2.2.2.2.2.2.2.2.2.2.1
          have hev : (MiniExpr.load (.var 0) : MiniExpr 9).eval cfg witBits s.mem
              (readEnv fp 9 s) = wOut := by rw [miniFrameOk_readEnv_eq hf.1]; exact heq0
          have hupd : Function.update (qbGateEnv bPtr gatesPtr maxGates w1 w2 mask 0 0 0) 6 wOut =
              qbGateEnv bPtr gatesPtr maxGates w1 w2 mask wOut 0 0 := by
                funext j;
                fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf', builderMemOk_frameDisj hfr hBNout hbm⟩))
  have hSNg : MiniStateOk lib
      (seqMini ((MiniExpr.load (.bin .add (.var 0) (.const 1)) : MiniExpr 9).compile 0)
        (setLocalProg 0 7))
      cfg dataBits witBits
      (fun s => St wOut 0 0 20 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb)
      (fun s => St wOut ng 0 44 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb) 12 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 7) (e := .load (.bin .add (.var 0) (.const 1)))
        (envOf := readEnv fp 9) (Δ := 20)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbGateBodyMem] at hs0Max
          have hmc : (MiniExpr.load (.bin .add (.var 0) (.const 1)) : MiniExpr 9).memCost = 14 :=
            rfl
          exact ⟨hf, ⟨⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, qbGateEnv]; omega⟩,
            by simpa [MiniExpr.eval, miniBinEval, qbGateEnv] using
              Nat.lt_of_lt_of_le (by omega) hf.2.1.1,
            by simpa [MiniExpr.eval, miniBinEval, qbGateEnv] using hbm1⟩, by omega⟩)
        (fun s s' ⟨hf, hbm⟩ hf' hfr => by
          have heq1 : s.mem.getD (bPtr + 1) 0 = ng := hbm.2.2.2.2.2.2.2.2.2.2.2.1
          have hev : (MiniExpr.load (.bin .add (.var 0) (.const 1)) : MiniExpr 9).eval cfg
              witBits s.mem (readEnv fp 9 s) = ng := by
            rw [miniFrameOk_readEnv_eq hf.1]; exact heq1
          have hupd : Function.update (qbGateEnv bPtr gatesPtr maxGates w1 w2 mask wOut 0 0)
              7 ng = qbGateEnv bPtr gatesPtr maxGates w1 w2 mask wOut ng 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf', builderMemOk_frameDisj hfr hBNout hbm⟩))
  have hSAd : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 1) (.bin .mul (.const 3) (.var 7)) : MiniExpr 9).compile
          0) (setLocalProg 0 8))
      cfg dataBits witBits
      (fun s => St wOut ng 0 44 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb)
      (fun s => St wOut ng addr 76 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb) 16 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 8)
        (e := .bin .add (.var 1) (.bin .mul (.const 3) (.var 7)))
        (envOf := readEnv fp 9) (Δ := 44)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbGateBodyMem] at hs0Max
          have hmc : (MiniExpr.bin .add (.var 1) (.bin .mul (.const 3) (.var 7)) :
              MiniExpr 9).memCost = 22 := rfl
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial,
            ⟨by simp [isMiniBinOp], h3W, trivial, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbGateEnv]; omega⟩,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, qbGateEnv]; exact hAddrW⟩,
            by omega⟩)
        (fun s s' ⟨hf, hbm⟩ hf' hfr => by
          have hev : (MiniExpr.bin .add (.var 1) (.bin .mul (.const 3) (.var 7)) :
              MiniExpr 9).eval cfg witBits s.mem (readEnv fp 9 s) = addr := by
            rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update (qbGateEnv bPtr gatesPtr maxGates w1 w2 mask wOut ng 0)
              8 addr = qbGateEnv bPtr gatesPtr maxGates w1 w2 mask wOut ng addr := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf', builderMemOk_frameDisj hfr hBNout hbm⟩))
  let GatesPre := fun (nWrite : ℕ) (s : MiniState) =>
    (∀ j (hj : j < ng),
      s.mem.getD (gatesPtr + 3 * j) 0 = qb.gates[j].in1 ∧
      s.mem.getD (gatesPtr + 3 * j + 1) 0 = qb.gates[j].in2 ∧
      s.mem.getD (gatesPtr + 3 * j + 2) 0 = gateMask qb.gates[j] ∧
      qb.gates[j].in1 < 2 ^ cfg.W ∧ qb.gates[j].in2 < 2 ^ cfg.W) ∧
    (0 < nWrite → s.mem.getD addr 0 = w1) ∧
    (1 < nWrite → s.mem.getD (addr + 1) 0 = w2) ∧
    (2 < nWrite → s.mem.getD (addr + 2) 0 = mask)
  have hSt0 : MiniStateOk lib
      (seqMini ((MiniExpr.var 8 : MiniExpr 9).compile 0)
        (seqMini ((MiniExpr.var 3 : MiniExpr 9).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits
      (fun s => St wOut ng addr 76 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb)
      (fun s => St wOut ng addr 92 s ∧ GatesPre 1 s) 9 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_store (addrE := .var 8) (valE := .var 3) (envOf := readEnv fp 9) (Δ := 76)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbGateBodyMem] at hs0Max
          have hm1 : (MiniExpr.var 8 : MiniExpr 9).memCost = 8 := rfl
          have hm2 : (MiniExpr.var 3 : MiniExpr 9).memCost = 8 := rfl
          exact ⟨hf, trivial, trivial, by omega, hBMut _ hBM_g0, hBNout _ hBM_g0,
            Or.inl hBM_g0, Nat.lt_of_lt_of_le hAddrM hf.2.1.1⟩)
        (fun s s' ⟨hf, hbm⟩ hf' _ hpres hval' => by
          have hevA : (MiniExpr.var 8 : MiniExpr 9).eval cfg witBits s.mem (readEnv fp 9 s) =
              addr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hevV : (MiniExpr.var 3 : MiniExpr 9).eval cfg witBits s.mem (readEnv fp 9 s) =
              w1 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          rw [hevA] at hpres hval'
          rw [hevV] at hval'
          have hm1 : (MiniExpr.var 8 : MiniExpr 9).memCost = 8 := rfl
          have hm2 : (MiniExpr.var 3 : MiniExpr 9).memCost = 8 := rfl
          refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, fun j hj => ?_,
            fun _ => getElem?_some_getD hval', fun h => by omega, fun h => by omega⟩
          have g := hbm.2.2.2.2.2.2.2.2.2.2.2.2 j hj
          have := hf.2.1.1; dsimp only [ng, addr] at *
          have hp0 := hpres (gatesPtr + 3 * j) (by omega) (by omega) (hgm _ (by omega))
          have hp1 := hpres (gatesPtr + 3 * j + 1) (by omega) (by omega) (hgm _ (by omega))
          have hp2 := hpres (gatesPtr + 3 * j + 2) (by omega) (by omega) (hgm _ (by omega))
          refine ⟨?_, ?_, ?_, g.2.2.2.1, g.2.2.2.2⟩
          · rw [List.getD_eq_getElem?_getD, hp0, ← List.getD_eq_getElem?_getD]; exact g.1
          · rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]; exact g.2.1
          · rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]; exact g.2.2.1))
  have hSt1 : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 9).compile 0)
        (seqMini ((MiniExpr.var 4 : MiniExpr 9).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits
      (fun s => St wOut ng addr 92 s ∧ GatesPre 1 s)
      (fun s => St wOut ng addr 112 s ∧ GatesPre 2 s) 11 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_store (addrE := .bin .add (.var 8) (.const 1)) (valE := .var 4)
        (envOf := readEnv fp 9) (Δ := 92)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbGateBodyMem] at hs0Max
          have hm1 : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 9).memCost = 12 := rfl
          have hm2 : (MiniExpr.var 4 : MiniExpr 9).memCost = 8 := rfl
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbGateEnv]; omega⟩,
            trivial, by omega, hBMut _ hBM_g1, hBNout _ hBM_g1, Or.inl hBM_g1,
            by simpa [MiniExpr.eval, miniBinEval, qbGateEnv] using
              Nat.lt_of_lt_of_le (by omega) hf.2.1.1⟩)
        (fun s s' ⟨hf, hgp⟩ hf' _ hpres hval' => by
          have hevA : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 9).eval cfg witBits s.mem
              (readEnv fp 9 s) = addr + 1 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hevV : (MiniExpr.var 4 : MiniExpr 9).eval cfg witBits s.mem (readEnv fp 9 s) =
              w2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          rw [hevA] at hpres hval'
          rw [hevV] at hval'
          have hm1 : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 9).memCost = 12 := rfl
          have hm2 : (MiniExpr.var 4 : MiniExpr 9).memCost = 8 := rfl
          have := hf.2.1.1; dsimp only [ng, addr] at *
          have hpa := hpres addr (by omega) (by omega) (hgm addr (by omega))
          refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, fun j hj => ?_, fun _ => ?_,
            fun _ => getElem?_some_getD hval', fun h => by omega⟩
          · have g := hgp.1 j hj
            have hp0 := hpres (gatesPtr + 3 * j) (by omega) (by omega) (hgm _ (by omega))
            have hp1 := hpres (gatesPtr + 3 * j + 1) (by omega) (by omega) (hgm _ (by omega))
            have hp2 := hpres (gatesPtr + 3 * j + 2) (by omega) (by omega) (hgm _ (by omega))
            refine ⟨?_, ?_, ?_, g.2.2.2.1, g.2.2.2.2⟩
            · rw [List.getD_eq_getElem?_getD, hp0, ← List.getD_eq_getElem?_getD]; exact g.1
            · rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]; exact g.2.1
            · rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]; exact g.2.2.1
          · rw [List.getD_eq_getElem?_getD, hpa, ← List.getD_eq_getElem?_getD]
            exact hgp.2.1 (by decide)))
  have hSt2 : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 8) (.const 2) : MiniExpr 9).compile 0)
        (seqMini ((MiniExpr.var 5 : MiniExpr 9).compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits
      (fun s => St wOut ng addr 112 s ∧ GatesPre 2 s)
      (fun s => St wOut ng addr 132 s ∧ GatesPre 3 s) 11 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_store (addrE := .bin .add (.var 8) (.const 2)) (valE := .var 5)
        (envOf := readEnv fp 9) (Δ := 112)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbGateBodyMem] at hs0Max
          have hm1 : (MiniExpr.bin .add (.var 8) (.const 2) : MiniExpr 9).memCost = 12 := rfl
          have hm2 : (MiniExpr.var 5 : MiniExpr 9).memCost = 8 := rfl
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h2W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbGateEnv]; omega⟩,
            trivial, by omega, hBMut _ hBM_g2, hBNout _ hBM_g2, Or.inl hBM_g2,
            by simpa [MiniExpr.eval, miniBinEval, qbGateEnv] using
              Nat.lt_of_lt_of_le (by omega) hf.2.1.1⟩)
        (fun s s' ⟨hf, hgp⟩ hf' _ hpres hval' => by
          have hevA : (MiniExpr.bin .add (.var 8) (.const 2) : MiniExpr 9).eval cfg witBits s.mem
              (readEnv fp 9 s) = addr + 2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hevV : (MiniExpr.var 5 : MiniExpr 9).eval cfg witBits s.mem (readEnv fp 9 s) =
              mask := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          rw [hevA] at hpres hval'
          rw [hevV] at hval'
          have hm1 : (MiniExpr.bin .add (.var 8) (.const 2) : MiniExpr 9).memCost = 12 := rfl
          have hm2 : (MiniExpr.var 5 : MiniExpr 9).memCost = 8 := rfl
          have := hf.2.1.1; dsimp only [ng, addr] at *
          have hpa0 := hpres addr (by omega) (by omega) (hgm addr (by omega))
          have hpa1 := hpres (addr + 1) (by omega) (by omega) (hgm (addr + 1) (by omega))
          refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, fun j hj => ?_, fun _ => ?_,
            fun _ => ?_, fun _ => getElem?_some_getD hval'⟩
          · have g := hgp.1 j hj
            have hp0 := hpres (gatesPtr + 3 * j) (by omega) (by omega) (hgm _ (by omega))
            have hp1 := hpres (gatesPtr + 3 * j + 1) (by omega) (by omega) (hgm _ (by omega))
            have hp2 := hpres (gatesPtr + 3 * j + 2) (by omega) (by omega) (hgm _ (by omega))
            refine ⟨?_, ?_, ?_, g.2.2.2.1, g.2.2.2.2⟩
            · rw [List.getD_eq_getElem?_getD, hp0, ← List.getD_eq_getElem?_getD]; exact g.1
            · rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]; exact g.2.1
            · rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]; exact g.2.2.1
          · rw [List.getD_eq_getElem?_getD, hpa0, ← List.getD_eq_getElem?_getD]
            exact hgp.2.1 (by decide)
          · rw [List.getD_eq_getElem?_getD, hpa1, ← List.getD_eq_getElem?_getD]
            exact hgp.2.2.1 (by decide)))
  let qb' := (qBuildGateMask qb w1 w2 mask).1
  have hStNg : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 0) (.const 1) : MiniExpr 9).compile 0)
        (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 9).compile 1)
          [⟨.store, 0⟩]))
      cfg dataBits witBits
      (fun s => St wOut ng addr 132 s ∧ GatesPre 3 s)
      (fun s => St wOut ng addr 156 s ∧ GatesPre 3 s ∧ s.mem.getD (bPtr + 1) 0 = ng + 1) 13 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_store (addrE := .bin .add (.var 0) (.const 1))
        (valE := .bin .add (.var 7) (.const 1)) (envOf := readEnv fp 9) (Δ := 132)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbGateBodyMem] at hs0Max
          have hm1 : (MiniExpr.bin .add (.var 0) (.const 1) : MiniExpr 9).memCost = 12 := rfl
          have hm2 : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 9).memCost = 12 := rfl
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbGateEnv]; omega⟩,
            ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbGateEnv]; omega⟩,
            by omega, hBMut _ hBM_b1, hBNout _ hBM_b1, Or.inl hBM_b1,
            by simpa [MiniExpr.eval, miniBinEval, qbGateEnv] using
              Nat.lt_of_lt_of_le (by omega) hf.2.1.1⟩)
        (fun s s' ⟨hf, hgp⟩ hf' _ hpres hval' => by
          have hevA : (MiniExpr.bin .add (.var 0) (.const 1) : MiniExpr 9).eval cfg witBits s.mem
              (readEnv fp 9 s) = bPtr + 1 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hevV : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 9).eval cfg witBits s.mem
              (readEnv fp 9 s) = ng + 1 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          rw [hevA] at hpres hval'
          rw [hevV] at hval'
          have hm1 : (MiniExpr.bin .add (.var 0) (.const 1) : MiniExpr 9).memCost = 12 := rfl
          have hm2 : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 9).memCost = 12 := rfl
          have := hf.2.1.1; have := hdisj; have := hngLt; dsimp only [ng, addr] at *
          have hpa0 := hpres addr (by omega) (by omega) (hgm addr (by omega))
          have hpa1 := hpres (addr + 1) (by omega) (by omega) (hgm (addr + 1) (by omega))
          have hpa2 := hpres (addr + 2) (by omega) (by omega) (hgm (addr + 2) (by omega))
          refine ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, ⟨fun j hj => ?_, fun _ => ?_,
            fun _ => ?_, fun _ => ?_⟩, getElem?_some_getD hval'⟩
          · have g := hgp.1 j hj
            have hp0 := hpres (gatesPtr + 3 * j) (by omega) (by omega) (hgm _ (by omega))
            have hp1 := hpres (gatesPtr + 3 * j + 1) (by omega) (by omega) (hgm _ (by omega))
            have hp2 := hpres (gatesPtr + 3 * j + 2) (by omega) (by omega) (hgm _ (by omega))
            refine ⟨?_, ?_, ?_, g.2.2.2.1, g.2.2.2.2⟩
            · rw [List.getD_eq_getElem?_getD, hp0, ← List.getD_eq_getElem?_getD]; exact g.1
            · rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]; exact g.2.1
            · rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]; exact g.2.2.1
          · rw [List.getD_eq_getElem?_getD, hpa0, ← List.getD_eq_getElem?_getD]
            exact hgp.2.1 (by decide)
          · rw [List.getD_eq_getElem?_getD, hpa1, ← List.getD_eq_getElem?_getD]
            exact hgp.2.2.1 (by decide)
          · rw [List.getD_eq_getElem?_getD, hpa2, ← List.getD_eq_getElem?_getD]
            exact hgp.2.2.2 (by decide)))
  have hStW : MiniStateOk lib
      (seqMini ((MiniExpr.var 0 : MiniExpr 9).compile 0)
        (seqMini ((MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 9).compile 1)
          [⟨.store, 0⟩]))
      cfg dataBits witBits
      (fun s => St wOut ng addr 156 s ∧ GatesPre 3 s ∧ s.mem.getD (bPtr + 1) 0 = ng + 1)
      (fun s => St wOut ng addr 176 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb') 11 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_store (addrE := .var 0) (valE := .bin .add (.var 6) (.const 1))
        (envOf := readEnv fp 9) (Δ := 156)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbGateBodyMem] at hs0Max
          have hm1 : (MiniExpr.var 0 : MiniExpr 9).memCost = 8 := rfl
          have hm2 : (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 9).memCost = 12 := rfl
          exact ⟨hf, trivial, ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbGateEnv]; omega⟩,
            by omega, hBMut _ hBM_b0, hBNout _ hBM_b0, Or.inl hBM_b0,
            by simpa [MiniExpr.eval, miniBinEval, qbGateEnv] using
              Nat.lt_of_lt_of_le (by omega) hf.2.1.1⟩)
        (fun s s' ⟨hf, hgp, hngEq⟩ hf' _ hpres hval' => by
          have hevA : (MiniExpr.var 0 : MiniExpr 9).eval cfg witBits s.mem (readEnv fp 9 s) =
              bPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hevV : (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 9).eval cfg witBits s.mem
              (readEnv fp 9 s) = wOut + 1 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          rw [hevA] at hpres hval'
          rw [hevV] at hval'
          have hm1 : (MiniExpr.var 0 : MiniExpr 9).memCost = 8 := rfl
          have hm2 : (MiniExpr.bin .add (.var 6) (.const 1) : MiniExpr 9).memCost = 12 := rfl
          have := hf.2.1.1; have := hdisj; have := hngLt; dsimp only [ng, addr] at *
          have hpb1 := hpres (bPtr + 1) (by omega) (by omega) hbm1
          have hng' : s'.mem.getD (bPtr + 1) 0 = ng + 1 := by
            rw [List.getD_eq_getElem?_getD, hpb1, ← List.getD_eq_getElem?_getD, hngEq]
          have hqbm : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' := by
            have hqbLen' : qb'.gates.length = ng + 1 := by
              dsimp only [qb', qBuildGateMask, qBuildGate, ng]
              rw [List.length_append, List.length_singleton]
            refine ⟨le_trans hbLen hf'.2.1.1, hbW, hbm0, hbm1, le_trans hgLen hf'.2.1.1, hgW, hgm,
              hdisj, by rw [hqbLen']; exact hngLt,
              by dsimp only [qb', qBuildGateMask, qBuildGate]; exact hnwW,
              getElem?_some_getD hval', by rw [hqbLen']; exact hng', fun j hj => ?_⟩
            rw [hqbLen'] at hj
            rcases (by omega : j < ng ∨ j = ng) with hlt | hEq
            · have g := hgp.1 j hlt
              have hp0 := hpres (gatesPtr + 3 * j) (by omega) (by omega) (hgm _ (by omega))
              have hp1 := hpres (gatesPtr + 3 * j + 1) (by omega) (by omega) (hgm _ (by omega))
              have hp2 := hpres (gatesPtr + 3 * j + 2) (by omega) (by omega) (hgm _ (by omega))
              have hgetJ : qb'.gates[j] = qb.gates[j] := by
                simp [qb', qBuildGateMask, qBuildGate, List.getElem_append_left hlt]
              rw [hgetJ]
              refine ⟨?_, ?_, ?_, g.2.2.2.1, g.2.2.2.2⟩
              · rw [List.getD_eq_getElem?_getD, hp0, ← List.getD_eq_getElem?_getD]; exact g.1
              · rw [List.getD_eq_getElem?_getD, hp1, ← List.getD_eq_getElem?_getD]; exact g.2.1
              · rw [List.getD_eq_getElem?_getD, hp2, ← List.getD_eq_getElem?_getD]; exact g.2.2.1
            · subst hEq
              have hpa0 := hpres addr (by omega) (by omega) (hgm addr (by omega))
              have hpa1 := hpres (addr + 1) (by omega) (by omega) (hgm (addr + 1) (by omega))
              have hpa2 := hpres (addr + 2) (by omega) (by omega) (hgm (addr + 2) (by omega))
              have hgetN : qb'.gates[ng] = ⟨w1, w2, mask.testBit 0, mask.testBit 1,
                  mask.testBit 2, mask.testBit 3⟩ := by
                simp only [qb', qBuildGateMask, qBuildGate, ng,
                  List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
              have hMaskEq : gateMask ⟨w1, w2, mask.testBit 0, mask.testBit 1, mask.testBit 2,
                  mask.testBit 3⟩ = mask :=
                qGateMask_mask_eq mask hmsk16
              rw [hgetN]
              refine ⟨?_, ?_, ?_, hw1W, hw2W⟩
              · rw [List.getD_eq_getElem?_getD, hpa0, ← List.getD_eq_getElem?_getD]
                exact hgp.2.1 (by decide)
              · rw [List.getD_eq_getElem?_getD, hpa1, ← List.getD_eq_getElem?_getD]
                exact hgp.2.2.1 (by decide)
              · rw [List.getD_eq_getElem?_getD, hpa2, ← List.getD_eq_getElem?_getD, hMaskEq]
                exact hgp.2.2.2 (by decide)
          exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hqbm⟩))
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 6 : MiniExpr 9).compile 0) freeFrameProg)
      cfg dataBits witBits
      (fun s => St wOut ng addr 176 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb')
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf [bPtr, gatesPtr, maxGates, w1, w2, mask] a ∨
          (fp ≤ a ∧ a < fp + 9)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + qbGateBodyMem ∧
        QBGatePost cfg orig.mem [bPtr, gatesPtr, maxGates, w1, w2, mask] s'.mem res) 6 := by
    have hRetRaw : MiniStateOk lib
        (seqMini ((MiniExpr.var 6 : MiniExpr 9).compile 0) freeFrameProg) cfg dataBits witBits
        (fun s => St wOut ng addr 176 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb')
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf [bPtr, gatesPtr, maxGates, w1, w2, mask] a ∨
            (fp ≤ a ∧ a < fp + 9)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + 176 + (MiniExpr.var 6 : MiniExpr 9).memCost + 4 ∧
          QBGatePost cfg orig.mem [bPtr, gatesPtr, maxGates, w1, w2, mask] s'.mem res)
        ((MiniExpr.var 6 : MiniExpr 9).timeCost + 2) :=
      mutStateOk_returnExpr_shrink (fun _ h => h) hMutB
        (e := (.var 6 : MiniExpr 9)) (envOf := readEnv fp 9) (Δ := 176)
        (PostMem := fun _ a m' r' => QBGatePost cfg orig.mem a m' r')
        (args := [bPtr, gatesPtr, maxGates, w1, w2, mask])
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbGateBodyMem] at hs0Max
          have hmc : (MiniExpr.var 6 : MiniExpr 9).memCost = 8 := rfl
          exact ⟨hf, trivial, by omega⟩)
        (fun s s' ⟨hf, hbm⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 6 : MiniExpr 9).eval cfg witBits s.mem (readEnv fp 9 s) =
              wOut := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, w1, w2, mask, wOut, rfl, rfl, fun qb1 hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          subst hqbEq
          refine ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
    intro code_ hxt_
    exact miniStateOk_mono (fun _ h => h)
      (fun s' ⟨res, hok, hfr, hml, hpost⟩ =>
        ⟨res, hok, hfr, by
          have hmc : (MiniExpr.var 6 : MiniExpr 9).memCost = 8 := rfl
          dsimp only [qbGateBodyMem]; omega, hpost⟩)
      (by decide) hRetRaw hxt_
  exact (miniStateOk_mono
    (P' := fun s => s = s0 ∧ St 0 0 0 0 s ∧ s.mem.length + qbGateBodyMem ≤ cfg.maxMem)
    (fun s ⟨hs, hf, _⟩ => ⟨hf, hs ▸ hqb0⟩) (fun _ h => h)
    (by dsimp only [qbGateBodyTime]; omega)
    (miniStateOk_seq hSW (miniStateOk_seq hSNg (miniStateOk_seq hSAd
      (miniStateOk_seq hSt0 (miniStateOk_seq hSt1 (miniStateOk_seq hSt2
        (miniStateOk_seq hStNg (miniStateOk_seq hStW hRet)))))))))
    hext hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont

theorem qb_callGate {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {w1E w2E maskE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg, w1E, w2E, maskE] ≤ 48)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg, w1E, w2E, maskE] ≤ 24)
    (hP : ∀ s, P s → ∃ qb,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let w1 := w1E.eval cfg witBits s.mem env
      let w2 := w2E.eval cfg witBits s.mem env
      let mask := maskE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      w1E.safe cfg witBits s.mem env ∧ w2E.safe cfg witBits s.mem env ∧
      maskE.safe cfg witBits s.mem env ∧
      w1 < 2 ^ cfg.W ∧ w2 < 2 ^ cfg.W ∧ mask < 16 ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 1 ≤ maxGates ∧ qb.nextWire + 1 < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + 420 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let w1 := w1E.eval cfg witBits s.mem env
      let w2 := w2E.eval cfg witBits s.mem env
      let mask := maskE.eval cfg witBits s.mem env
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildGateMask qb w1 w2 mask
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + 410) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg, w1E, w2E, maskE])
        (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q 220 := by
  let argEs : List (MiniExpr K) := [.var bReg, .var gReg, .var mReg, w1E, w2E, maskE]
  have hCall : MiniStateOk lib
      (seqMini (compileArgs 0 argEs)
        (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (argsTimeCost argEs + qbGateTime + 7) :=
    mutStateOk_callMutSet hGate (fun _ _ _ hfr => qbGatePre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbGatePre_callPush) (fun _ _ _ _ _ h01 _ => qbGatePost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbGatePost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := qbGateMem) (maxTime := qbGateTime)
    (fun s hs => by
      obtain ⟨qb, hf, hw1s, hw2s, hmsks, hw1W, hw2W, hmsk16, hqb, hng, hnw, hmut, hmm⟩ :=
        hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, w1E.eval cfg witBits s.mem (envOf s),
            w2E.eval cfg witBits s.mem (envOf s), maskE.eval cfg witBits s.mem (envOf s)] := by
        rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hw1s, hw2s, hmsks]
      refine ⟨hf, hSafe, fun a ha => ?_,
        ⟨_, _, _, _, _, _, qb, hEv, hw1W, hw2W, hmsk16, hqb, hng, hnw⟩,
        le_rfl, le_rfl, by
          have : argsMemCost argEs ≤ 48 := hArgsMem
          dsimp only [qbGateMem, qbGateBodyMem] at hmm ⊢; omega⟩
      dsimp only [builderMutOf] at ha; rw [hEv] at ha
      exact hmut a (by simpa using ha))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, _, _, _, _, _, _, _, hqb, _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, w1', w2', msk', rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, w1E.eval cfg witBits s.mem (envOf s),
            w2E.eval cfg witBits s.mem (envOf s), maskE.eval cfg witBits s.mem (envOf s)] := by
        rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5⟩
      subst e0 e1 e2 e3 e4 e5 hr
      have hres := hfn qb hqb
      have hWOutEq : (qBuildGateMask qb (w1E.eval cfg witBits s.mem (envOf s))
          (w2E.eval cfg witBits s.mem (envOf s))
          (maskE.eval cfg witBits s.mem (envOf s))).2 = rv := by
        dsimp only [qBuildGateMask, qBuildGate] at hres ⊢
        exact hres.1.symm
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut (qBuildGateMask qb (w1E.eval cfg witBits s.mem
            (envOf s)) (w2E.eval cfg witBits s.mem (envOf s))
            (maskE.eval cfg witBits s.mem (envOf s))).2)
          vs cs (Δ + 410) s' := by
        rw [hWOutEq]
        exact ⟨hf'.1, hf'.2.1, by
          have hml := hf'.2.2; dsimp only [qbGateMem, qbGateBodyMem] at hml; linarith⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb hs hqb hf'' hfr' hres.2)
  have hAT : argsTimeCost argEs ≤ 24 := hArgsTime
  intro code_ hxt_
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [qbGateTime, qbGateBodyTime]; omega) hCall hxt_

/-- Build 4-gate mux `qBuildMux qb sel w1 w0` using `qbGateOff`.
Args: `[bPtr, gatesPtr, maxGates, sel, w1, w0]`.
Locals (`K = 10`): `0: bPtr, 1: gatesPtr, 2: maxGates, 3: sel, 4: w1, 5: w0`,
`6: ns, 7: a1, 8: a0, 9: out`. -/
def qbMuxCall (qbGateOff iOut : ℕ) (w1E w2E maskE : MiniExpr 10) : List MiniInstr :=
  seqMini (compileArgs 0 [.var 0, .var 1, .var 2, w1E, w2E, maskE])
    (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 iOut))

def qbMuxBody (qbGateOff : ℕ) : List MiniInstr :=
  let c1 := qbMuxCall qbGateOff 6 (.var 3) (.var 3) (.const 3)
  let c2 := qbMuxCall qbGateOff 7 (.var 3) (.var 4) (.const 8)
  let c3 := qbMuxCall qbGateOff 8 (.var 6) (.var 5) (.const 8)
  let c4 := qbMuxCall qbGateOff 9 (.var 7) (.var 8) (.const 14)
  let ret := seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg
  seqMini c1 (seqMini c2 (seqMini c3 (seqMini c4 ret)))

def qbMuxCode (qbGateOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 10) (qbMuxBody qbGateOff)
def qbMuxBodyMem : ℕ := 2000
def qbMuxBodyTime : ℕ := 1100
def qbMuxMem : ℕ := 10 + 4 + 14 * 6 + qbMuxBodyMem
def qbMuxTime : ℕ := 2 + 6 * 6 + qbMuxBodyTime

def qbMuxEnv (bPtr gatesPtr maxGates sel w1 w0 ns a1 a0 out : ℕ) : Fin 10 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => sel
  | ⟨4, _⟩ => w1
  | ⟨5, _⟩ => w0
  | ⟨6, _⟩ => ns
  | ⟨7, _⟩ => a1
  | ⟨8, _⟩ => a0
  | ⟨9, _⟩ => out

def QBMuxPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates sel w1 w0 qb,
    args = [bPtr, gatesPtr, maxGates, sel, w1, w0] ∧
    sel < 2 ^ cfg.W ∧ w1 < 2 ^ cfg.W ∧ w0 < 2 ^ cfg.W ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 4 ≤ maxGates ∧ qb.nextWire + 4 < 2 ^ cfg.W

def QBMuxPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates sel w1 w0 resW,
    args = [bPtr, gatesPtr, maxGates, sel, w1, w0] ∧ res = [resW] ∧
    ∀ qb, BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildMux qb sel w1 w0
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbMuxPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBMuxPre cfg m0.mem args) :
    QBMuxPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, sel, w1, w0, qb, ha, hs, h1, h0, hqb, hg, hnw⟩
  exact ⟨bP, gP, mG, sel, w1, w0, qb, ha, hs, h1, h0, builderMemOk_frameFalse hfr hqb, hg, hnw⟩

theorem qbMuxPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBMuxPre cfg m.mem args) :
    QBMuxPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbMuxPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbMuxPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBMuxPost cfg m1.mem args m2.mem res) :
    QBMuxPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, sel, w1, w0, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, sel, w1, w0, rW, ha, hr, fun qb hqb =>
    hfn qb (builderMemOk_frameFalse h01 hqb)⟩

theorem qbMuxPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBMuxPost cfg m0.mem args m1.mem res) :
    QBMuxPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, sel, w1, w0, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, sel, w1, w0, rW, ha, hr, fun qb hqb => ?_⟩
  have h1 := hfn qb hqb
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbMux_execOk {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbMuxCode qbGateOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBMuxPre cfg s.mem args ∧ s.mem.length + qbMuxMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbMuxMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBMuxPost cfg s.mem args s'.mem res)
        (fun _ => qbMuxTime) := by
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 6) (K := 10)
    (fun _ => qbMuxBodyMem) (fun _ => qbMuxBodyTime) (MutOf := builderMutOf)
    (PreMem := QBMuxPre cfg) (PostMem := QBMuxPost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin _ hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, sel, w1, w0, qb, rfl, hselW, hw1W, hw0W,
    hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have henv0 : (fun j : Fin 10 => ([bPtr, gatesPtr, maxGates, sel, w1, w0] : List ℕ).getD j.1 0) =
      qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 0 0 0 0 := by funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbMuxBodyMem ≤ cfg.maxMem := by
    have := hf0.2.1.1; omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hBM : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 10) ∧ (a < s0.mem.length → builderMutOf
        [bPtr, gatesPtr, maxGates, sel, w1, w0] a) := fun a ha =>
    ⟨hmut0 a ha, by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  let b1p := qBuildNot qb sel
  let b2p := qBuildAnd b1p.1 sel w1
  let b3p := qBuildAnd b2p.1 b1p.2 w0
  let b4p := qBuildOr b3p.1 b2p.2 b3p.2
  have hb1 : qBuildGateMask qb sel sel 3 = b1p := qBuildNot_eq_mask qb sel
  have hb2 : qBuildGateMask b1p.1 sel w1 8 = b2p := qBuildAnd_eq_mask b1p.1 sel w1
  have hb3 : qBuildGateMask b2p.1 b1p.2 w0 8 = b3p := qBuildAnd_eq_mask b2p.1 b1p.2 w0
  have hb4 : qBuildGateMask b3p.1 b2p.2 b3p.2 14 = b4p := qBuildOr_eq_mask b3p.1 b2p.2 b3p.2
  have hbmEq : b4p = qBuildMux qb sel w1 w0 := rfl
  have hb1Stats : b1p.1.gates.length = qb.gates.length + 1 ∧ b1p.1.nextWire = qb.nextWire + 1 ∧
      b1p.2 = qb.nextWire := by simp [b1p, qBuildNot, qBuildGate]
  have hb2Stats : b2p.1.gates.length = qb.gates.length + 2 ∧ b2p.1.nextWire = qb.nextWire + 2 ∧
      b2p.2 = qb.nextWire + 1 := by simp [b2p, qBuildAnd, qBuildGate, hb1Stats]
  have hb3Stats : b3p.1.gates.length = qb.gates.length + 3 ∧ b3p.1.nextWire = qb.nextWire + 3 ∧
      b3p.2 = qb.nextWire + 2 := by simp [b3p, qBuildAnd, qBuildGate, hb2Stats]
  let St := fun ns a1 a0 out Δ qbCur s =>
    MutFrameInv cfg Mut (builderMutOf [bPtr, gatesPtr, maxGates, sel, w1, w0])
      dataBits witBits fp 10 s0 (qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 ns a1 a0 out) vs cs Δ s ∧
    BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qbCur
  have hC1 : MiniStateOk lib (qbMuxCall qbGateOff 6 (.var 3) (.var 3) (.const 3))
      cfg dataBits witBits (St 0 0 0 0 0 qb) (St b1p.2 0 0 0 410 b1p.1) 220 :=
    qb_callGate hGate (iOut := 6) (bReg := 0) (gReg := 1) (mReg := 2) (w1E := .var 3)
      (w2E := .var 3) (maskE := .const 3) (envOf := readEnv fp 10) (Δ := 0)
      (by decide) (by decide)
      (fun s ⟨hf, hbm⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [qbMuxBodyMem] at hs0Max
        exact ⟨qb, hf, trivial, trivial, lt_of_lt_of_le (by decide) h32W, hselW, hselW,
          by dsimp only [MiniExpr.eval]; decide, hbm,
          by dsimp only [qbMuxEnv]; omega, by omega, hBM, by omega⟩)
      (fun s s' qb1 ⟨hf, hbm⟩ hbm1 hf' _ hbm' => by
        rw [miniFrameOk_readEnv_eq hf.1] at hbm1 hf' hbm'
        have hEq := builderMemOk_unique hbm1 hbm
        rw [hEq] at hf' hbm'
        have hbmOut : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates b1p.1 := by
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
            (qBuildGateMask qb sel sel 3).1 at hbm'
          rw [hb1] at hbm'; exact hbm'
        have hNw : qb.nextWire = b1p.2 := by simp [b1p, qBuildNot, qBuildGate]
        rw [hNw] at hf'
        have hupd : Function.update (qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 0 0 0 0) 6 b1p.2 =
            qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 b1p.2 0 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        exact ⟨hf', hbmOut⟩)
  have hC2 : MiniStateOk lib (qbMuxCall qbGateOff 7 (.var 3) (.var 4) (.const 8))
      cfg dataBits witBits (St b1p.2 0 0 0 410 b1p.1) (St b1p.2 b2p.2 0 0 820 b2p.1) 220 :=
    qb_callGate hGate (iOut := 7) (bReg := 0) (gReg := 1) (mReg := 2) (w1E := .var 3)
      (w2E := .var 4) (maskE := .const 8) (envOf := readEnv fp 10) (Δ := 410)
      (by decide) (by decide)
      (fun s ⟨hf, hbm⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [qbMuxBodyMem] at hs0Max
        exact ⟨b1p.1, hf, trivial, trivial, lt_of_lt_of_le (by decide) h32W, hselW, hw1W,
          by dsimp only [MiniExpr.eval]; decide, hbm,
          by dsimp only [qbMuxEnv]; omega, by omega, hBM, by omega⟩)
      (fun s s' qb1 ⟨hf, hbm⟩ hbm1 hf' _ hbm' => by
        rw [miniFrameOk_readEnv_eq hf.1] at hbm1 hf' hbm'
        have hEq := builderMemOk_unique hbm1 hbm
        rw [hEq] at hf' hbm'
        have hbmOut : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates b2p.1 := by
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
            (qBuildGateMask b1p.1 sel w1 8).1 at hbm'
          rw [hb2] at hbm'; exact hbm'
        have hNw : b1p.1.nextWire = b2p.2 := by simp [b2p, qBuildAnd, qBuildGate]
        rw [hNw] at hf'
        have hupd : Function.update (qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 b1p.2 0 0 0) 7
            b2p.2 = qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 b1p.2 b2p.2 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        exact ⟨hf', hbmOut⟩)
  have hC3 : MiniStateOk lib (qbMuxCall qbGateOff 8 (.var 6) (.var 5) (.const 8))
      cfg dataBits witBits (St b1p.2 b2p.2 0 0 820 b2p.1)
      (St b1p.2 b2p.2 b3p.2 0 1230 b3p.1) 220 :=
    qb_callGate hGate (iOut := 8) (bReg := 0) (gReg := 1) (mReg := 2) (w1E := .var 6)
      (w2E := .var 5) (maskE := .const 8) (envOf := readEnv fp 10) (Δ := 820)
      (by decide) (by decide)
      (fun s ⟨hf, hbm⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [qbMuxBodyMem] at hs0Max
        exact ⟨b2p.1, hf, trivial, trivial, lt_of_lt_of_le (by decide) h32W,
          by dsimp only [MiniExpr.eval, qbMuxEnv]; omega, hw0W,
          by dsimp only [MiniExpr.eval]; decide, hbm,
          by dsimp only [qbMuxEnv]; omega, by omega, hBM, by omega⟩)
      (fun s s' qb1 ⟨hf, hbm⟩ hbm1 hf' _ hbm' => by
        rw [miniFrameOk_readEnv_eq hf.1] at hbm1 hf' hbm'
        have hEq := builderMemOk_unique hbm1 hbm
        rw [hEq] at hf' hbm'
        have hbmOut : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates b3p.1 := by
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
            (qBuildGateMask b2p.1 b1p.2 w0 8).1 at hbm'
          rw [hb3] at hbm'; exact hbm'
        have hNw : b2p.1.nextWire = b3p.2 := by simp [b3p, qBuildAnd, qBuildGate]
        rw [hNw] at hf'
        have hupd : Function.update (qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 b1p.2 b2p.2 0 0)
            8 b3p.2 = qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 b1p.2 b2p.2 b3p.2 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        exact ⟨hf', hbmOut⟩)
  have hC4 : MiniStateOk lib (qbMuxCall qbGateOff 9 (.var 7) (.var 8) (.const 14))
      cfg dataBits witBits (St b1p.2 b2p.2 b3p.2 0 1230 b3p.1)
      (St b1p.2 b2p.2 b3p.2 b4p.2 1640 b4p.1) 220 :=
    qb_callGate hGate (iOut := 9) (bReg := 0) (gReg := 1) (mReg := 2) (w1E := .var 7)
      (w2E := .var 8) (maskE := .const 14) (envOf := readEnv fp 10) (Δ := 1230)
      (by decide) (by decide)
      (fun s ⟨hf, hbm⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [qbMuxBodyMem] at hs0Max
        exact ⟨b3p.1, hf, trivial, trivial, lt_of_lt_of_le (by decide) h32W,
          by dsimp only [MiniExpr.eval, qbMuxEnv]; omega,
          by dsimp only [MiniExpr.eval, qbMuxEnv]; omega,
          by dsimp only [MiniExpr.eval]; decide, hbm,
          by dsimp only [qbMuxEnv]; omega, by omega, hBM, by omega⟩)
      (fun s s' qb1 ⟨hf, hbm⟩ hbm1 hf' _ hbm' => by
        rw [miniFrameOk_readEnv_eq hf.1] at hbm1 hf' hbm'
        have hEq := builderMemOk_unique hbm1 hbm
        rw [hEq] at hf' hbm'
        have hbmOut : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates b4p.1 := by
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
            (qBuildGateMask b3p.1 b2p.2 b3p.2 14).1 at hbm'
          rw [hb4] at hbm'; exact hbm'
        have hNw : b3p.1.nextWire = b4p.2 := by simp [b4p, qBuildOr, qBuildGate]
        rw [hNw] at hf'
        have hupd : Function.update (qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 b1p.2 b2p.2 b3p.2 0)
            9 b4p.2 = qbMuxEnv bPtr gatesPtr maxGates sel w1 w0 b1p.2 b2p.2 b3p.2 b4p.2 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        exact ⟨hf', hbmOut⟩)
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg)
      cfg dataBits witBits (St b1p.2 b2p.2 b3p.2 b4p.2 1640 b4p.1)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf [bPtr, gatesPtr, maxGates, sel, w1, w0] a ∨
          (fp ≤ a ∧ a < fp + 10)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + qbMuxBodyMem ∧
        QBMuxPost cfg orig.mem [bPtr, gatesPtr, maxGates, sel, w1, w0] s'.mem res) 6 := by
    have hRetRaw : MiniStateOk lib
        (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg) cfg dataBits witBits
        (St b1p.2 b2p.2 b3p.2 b4p.2 1640 b4p.1)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf [bPtr, gatesPtr, maxGates, sel, w1, w0] a ∨
            (fp ≤ a ∧ a < fp + 10)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + 1640 + (MiniExpr.var 9 : MiniExpr 10).memCost + 4 ∧
          QBMuxPost cfg orig.mem [bPtr, gatesPtr, maxGates, sel, w1, w0] s'.mem res)
        ((MiniExpr.var 9 : MiniExpr 10).timeCost + 2) :=
      mutStateOk_returnExpr_shrink (fun _ h => h) hMutB
        (e := (.var 9 : MiniExpr 10)) (envOf := readEnv fp 10) (Δ := 1640)
        (PostMem := fun _ a m' r' => QBMuxPost cfg orig.mem a m' r')
        (args := [bPtr, gatesPtr, maxGates, sel, w1, w0])
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbMuxBodyMem] at hs0Max
          have hmc : (MiniExpr.var 9 : MiniExpr 10).memCost = 8 := rfl
          exact ⟨hf, trivial, by omega⟩)
        (fun s s' ⟨hf, hbm⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 9 : MiniExpr 10).eval cfg witBits s.mem (readEnv fp 10 s) =
              b4p.2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, sel, w1, w0, b4p.2, rfl, rfl, fun qb1 hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          subst hqbEq
          refine ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
    intro code_ hxt_
    exact miniStateOk_mono (fun _ h => h)
      (fun s' ⟨res, hok, hfr, hml, hpost⟩ =>
        ⟨res, hok, hfr, by
          have hmc : (MiniExpr.var 9 : MiniExpr 10).memCost = 8 := rfl
          dsimp only [qbMuxBodyMem]; omega, hpost⟩)
      (by decide) hRetRaw hxt_
  exact (miniStateOk_mono
    (P' := fun s => s = s0 ∧ St 0 0 0 0 0 qb s ∧ s.mem.length + qbMuxBodyMem ≤ cfg.maxMem)
    (fun s ⟨hs, hst, _⟩ => ⟨hst.1, hs ▸ hst.2⟩) (fun _ h => h)
    (by dsimp only [qbMuxBodyTime]; omega)
    (miniStateOk_seq hC1 (miniStateOk_seq hC2 (miniStateOk_seq hC3 (miniStateOk_seq hC4 hRet)))))
    hext hc hrel hlen hpc ⟨hmsEq, ⟨hf0, hmsEq ▸ hqb0⟩, hmm0⟩ hcont

theorem qFoldListPure_snoc (b : QCircuitBuilder) (ws : List ℕ) (w mask initW : ℕ) :
    qFoldListPure b (ws ++ [w]) mask initW =
      qBuildGateMask (qFoldListPure b ws mask initW).1 (qFoldListPure b ws mask initW).2 w
        mask := by
  dsimp only [qFoldListPure]; rw [List.foldl_append]; rfl

theorem qFoldListPure_nextWire (b : QCircuitBuilder) (ws : List ℕ) (mask initW : ℕ) :
    (qFoldListPure b ws mask initW).1.nextWire = b.nextWire + ws.length := by
  induction ws generalizing b initW with
  | nil => simp [qFoldListPure]
  | cons x xs ih =>
    dsimp only [qFoldListPure, List.foldl_cons]
    have h1 := ih (qBuildGateMask b initW x mask).1 (qBuildGateMask b initW x mask).2
    have hnw : (qBuildGateMask b initW x mask).1.nextWire = b.nextWire + 1 := by
      simp [qBuildGateMask, qBuildGate]
    change (qFoldListPure (qBuildGateMask b initW x mask).1 xs mask
      (qBuildGateMask b initW x mask).2).1.nextWire = b.nextWire + (x :: xs).length
    rw [h1, hnw, List.length_cons]; omega

theorem qFoldListPure_out_le (b : QCircuitBuilder) (ws : List ℕ) (mask initW : ℕ) :
    (qFoldListPure b ws mask initW).2 = initW ∨
    (qFoldListPure b ws mask initW).2 < b.nextWire + ws.length := by
  induction ws using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton xs x _ =>
    rw [qFoldListPure_snoc]
    have hnw := qFoldListPure_nextWire b xs mask initW
    right; simp [qBuildGateMask, qBuildGate, hnw]

/-- Fold `qFoldListPure qb ws mask initW` over `mem[wsPtr .. wsPtr + len)`.
Args: `[bPtr, gatesPtr, maxGates, wsPtr, len, mask, initW]`.
Locals (`K = 10`): `0: bPtr, 1: gatesPtr, 2: maxGates, 3: wsPtr, 4: len, 5: mask, 6: initW`,
`7: acc, 8: idx, 9: w`. -/
def qbFoldCond : MiniExpr 10 := .bin .lt (.var 8) (.var 4)

def qbFoldBody (qbGateOff : ℕ) : List MiniInstr :=
  let sAcc := seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0) (setLocalProg 0 7)
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 10).compile 0) (setLocalProg 0 8)
  let ldW := seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 10).compile 0)
    (setLocalProg 0 9)
  let cG := seqMini
    (compileArgs 0 ([.var 0, .var 1, .var 2, .var 7, .var 9, .var 5] : List (MiniExpr 10)))
    (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 7))
  let inc := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 10).compile 0)
    (setLocalProg 0 8)
  let lp := whileMini (qbFoldCond.compile 0) (seqMini ldW (seqMini cG inc))
  let ret := seqMini ((MiniExpr.var 7 : MiniExpr 10).compile 0) freeFrameProg
  seqMini sAcc (seqMini sIdx (seqMini lp ret))

def qbFoldCode (qbGateOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 10) (qbFoldBody qbGateOff)
def qbFoldBodyMem (len : ℕ) : ℕ := len * 500 + 200
def qbFoldBodyTime (len : ℕ) : ℕ := len * 280 + 350
def qbFoldMem (len : ℕ) : ℕ := 10 + 4 + 14 * 7 + qbFoldBodyMem len
def qbFoldTime (len : ℕ) : ℕ := 2 + 6 * 7 + qbFoldBodyTime len

def qbFoldEnv (bPtr gatesPtr maxGates wsPtr len mask initW acc idx w : ℕ) : Fin 10 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => wsPtr
  | ⟨4, _⟩ => len
  | ⟨5, _⟩ => mask
  | ⟨6, _⟩ => initW
  | ⟨7, _⟩ => acc
  | ⟨8, _⟩ => idx
  | ⟨9, _⟩ => w

def QBFoldPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates wsPtr len mask initW qb ws,
    args = [bPtr, gatesPtr, maxGates, wsPtr, len, mask, initW] ∧
    mask < 16 ∧ initW < 2 ^ cfg.W ∧ ws.length = len ∧
    ArrOk cfg mem wsPtr ws ∧
    (∀ j, j < len → ¬ BuilderMut bPtr gatesPtr maxGates (wsPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + len ≤ maxGates ∧ qb.nextWire + len < 2 ^ cfg.W

def QBFoldPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates wsPtr len mask initW resW,
    args = [bPtr, gatesPtr, maxGates, wsPtr, len, mask, initW] ∧ res = [resW] ∧
    ∀ qb ws, ws.length = len → ArrOk cfg m0 wsPtr ws →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qFoldListPure qb ws mask initW
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbFoldPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBFoldPre cfg m0.mem args) :
    QBFoldPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, wP, ln, msk, iW, qb, ws, ha, hm, hi, hl, hwa, hwd, hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, wP, ln, msk, iW, qb, ws, ha, hm, hi, hl, arrOk_frameFalse hfr hwa, hwd,
    builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbFoldPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBFoldPre cfg m.mem args) :
    QBFoldPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbFoldPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbFoldPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBFoldPost cfg m1.mem args m2.mem res) :
    QBFoldPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, wP, ln, msk, iW, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, wP, ln, msk, iW, rW, ha, hr, fun qb ws hl ha0 hqb0 =>
    hfn qb ws hl (arrOk_frameFalse h01 ha0) (builderMemOk_frameFalse h01 hqb0)⟩

theorem qbFoldPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBFoldPost cfg m0.mem args m1.mem res) :
    QBFoldPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, wP, ln, msk, iW, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, wP, ln, msk, iW, rW, ha, hr, fun qb ws hl ha0 hqb0 => ?_⟩
  have h1 := hfn qb ws hl ha0 hqb0
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbFold_execOk {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbFoldCode qbGateOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBFoldPre cfg s.mem args ∧ s.mem.length + qbFoldMem (args.getD 4 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbFoldMem (args.getD 4 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBFoldPost cfg s.mem args s'.mem res)
        (fun _ => qbFoldTime (args.getD 4 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbFoldBodyMem (a.getD 4 0)
  let bodyTime : List ℕ → ℕ := fun a => qbFoldBodyTime (a.getD 4 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 7) (K := 10)
    bodyMem bodyTime (MutOf := builderMutOf) (PreMem := QBFoldPre cfg)
    (PostMem := QBFoldPost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hOrigFp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, wsPtr, len, mask, initW, qb, ws, rfl, hmsk16,
    hiW, hwsLen, hwsOrig, hwsDisj, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hws0 := arrOk_frameFalse hfrOrig hwsOrig
  have henv0 : (fun j : Fin 10 =>
      ([bPtr, gatesPtr, maxGates, wsPtr, len, mask, initW] : List ℕ).getD j.1 0) =
      qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW 0 0 0 := by
        funext j;
        fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbFoldBodyMem len ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have hBM : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 10) ∧ (a < s0.mem.length → builderMutOf
        [bPtr, gatesPtr, maxGates, wsPtr, len, mask, initW] a) := fun a ha =>
    ⟨hmut0 a ha, by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, wsPtr, len, mask, initW]
  have hWsPres : ∀ {Δ s}, MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 10 s0
      (qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW (s.mem.getD (fp + 7) 0)
        (s.mem.getD (fp + 8) 0) (s.mem.getD (fp + 9) 0)) vs cs Δ s → ArrOk cfg s.mem wsPtr ws := by
    intro Δ s hf
    exact arrOk_frameDisj hf.2.1 (fun j hj => by
      rintro (hb | hfp)
      · exact hwsDisj j (by rw [← hwsLen]; exact hj) hb
      · have := hwsOrig.1; omega) hws0
  let St := fun acc idx w Δ s =>
    MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 10 s0
      (qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW acc idx w) vs cs Δ s
  have hSAcc : MiniStateOk lib
      (seqMini ((MiniExpr.var 6 : MiniExpr 10).compile 0) (setLocalProg 0 7))
      cfg dataBits witBits
      (fun s => St 0 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem wsPtr ws)
      (fun s => St initW 0 0 18 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem wsPtr ws) 9 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 7) (e := .var 6) (envOf := readEnv fp 10) (Δ := 0)
        (fun s ⟨hf, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbFoldBodyMem] at hs0Max
          have hmc : (MiniExpr.var 6 : MiniExpr 10).memCost = 8 := rfl
          exact ⟨hf, trivial, by omega⟩)
        (fun s s' ⟨hf, hbm, hwa⟩ hf' hfr => by
          have hev : (MiniExpr.var 6 : MiniExpr 10).eval cfg witBits s.mem (readEnv fp 10 s) =
              initW := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hupd : Function.update
              (qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW 0 0 0) 7 initW =
              qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW initW 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf', builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
            arrOk_frameDisj hfr (fun j hj => by have := hwsOrig.1; omega) hwa⟩))
  have hSIdx : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 10).compile 0) (setLocalProg 0 8))
      cfg dataBits witBits
      (fun s => St initW 0 0 18 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem wsPtr ws)
      (fun s => St initW 0 0 30 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem wsPtr ws) 6 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 8) (e := (.const 0 : MiniExpr 10)) (envOf := readEnv fp 10)
        (Δ := 18)
        (fun s ⟨hf, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbFoldBodyMem] at hs0Max
          have hmc : (MiniExpr.const 0 : MiniExpr 10).memCost = 2 := rfl
          exact ⟨hf, Nat.two_pow_pos cfg.W, by omega⟩)
        (fun s s' ⟨hf, hbm, hwa⟩ hf' hfr => by
          have hev : (MiniExpr.const 0 : MiniExpr 10).eval cfg witBits s.mem
              (readEnv fp 10 s) = 0 := rfl
          have hupd : Function.update
              (qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW initW 0 0) 8 0 =
              qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW initW 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf', builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
            arrOk_frameDisj hfr (fun j hj => by have := hwsOrig.1; omega) hwa⟩))
  let LoopInv : MiniState → Prop := fun s =>
    ∃ idx w, idx ≤ len ∧
      let cur := qFoldListPure qb (ws.take idx) mask initW
      St cur.2 idx w (30 + idx * 480) s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem wsPtr ws
  let BodyPre : MiniState → Prop := fun s =>
    ∃ idx w, idx < len ∧
      let cur := qFoldListPure qb (ws.take idx) mask initW
      St cur.2 idx w (48 + idx * 480) s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem wsPtr ws
  let LoopPost : MiniState → Prop := fun s =>
    ∃ w, let cur := qFoldListPure qb ws mask initW
      St cur.2 len w (48 + len * 480) s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1
  let Var : MiniState → ℕ := fun s => len - s.mem.getD (fp + 8) 0
  have hBodyOk : MiniExecBlockOk lib
      (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 10).compile 0)
          (setLocalProg 0 9))
        (seqMini (seqMini (compileArgs 0
            ([.var 0, .var 1, .var 2, .var 7, .var 9, .var 5] : List (MiniExpr 10)))
            (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 7)))
          (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 10).compile 0)
            (setLocalProg 0 8))))
      cfg dataBits witBits BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => 246) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx, w0, hidx, hf, hbm, hwa⟩ hcont'
    have hVarSc : Var ms' = len - idx := by
      have hg := hf.1.2.2.2 ⟨8, by decide⟩
      simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
    let cur := qFoldListPure qb (ws.take idx) mask initW
    let nxt := qFoldListPure qb (ws.take (idx + 1)) mask initW
    have hTakeSucc : ws.take (idx + 1) = ws.take idx ++ [ws[idx]'(by rw [hwsLen]; exact hidx)] :=
      List.take_succ_eq_append_getElem (by rw [hwsLen]; exact hidx)
    have hNxtEq : nxt = qBuildGateMask cur.1 cur.2 (ws[idx]'(by rw [hwsLen]; exact hidx)) mask := by
      dsimp only [nxt, cur]; rw [hTakeSucc, qFoldListPure_snoc]
    have hCurLen : cur.1.gates.length = qb.gates.length + idx := by
      dsimp only [cur]; rw [qFoldListPure_gates_len, List.length_take, hwsLen]; omega
    have hCurNw : cur.1.nextWire = qb.nextWire + idx := by
      dsimp only [cur]; rw [qFoldListPure_nextWire, List.length_take, hwsLen]; omega
    have hCurOutW : cur.2 < 2 ^ cfg.W := by
      rcases qFoldListPure_out_le qb (ws.take idx) mask initW with h0 | h1
      · rw [h0]; exact hiW
      · rw [List.length_take, hwsLen] at h1
        have hMinLe : min idx len ≤ len := Nat.min_le_right idx len
        exact lt_of_lt_of_le h1 (by omega)
    let wi := ws[idx]'(by rw [hwsLen]; exact hidx)
    have hwiProp := hwa.2.2 idx (by rw [hwsLen]; exact hidx)
    have hMulStep : idx * 480 + 480 ≤ len * 480 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 480 hidx
    have hMulLen500 : len * 480 ≤ len * 500 := Nat.mul_le_mul_left len (by decide)
    have hLdW : MiniStateOk lib
        (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 10).compile 0)
          (setLocalProg 0 9))
        cfg dataBits witBits
        (fun s => St cur.2 idx w0 (48 + idx * 480) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧ ArrOk cfg s.mem wsPtr ws)
        (fun s => St cur.2 idx wi (78 + idx * 480) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧ ArrOk cfg s.mem wsPtr ws) 15 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 9) (e := .load (.bin .add (.var 3) (.var 8)))
          (envOf := readEnv fp 10) (Δ := 48 + idx * 480)
          (fun s ⟨hfL, _, hwaL⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have := hfL.2.2; dsimp only [qbFoldBodyMem] at hs0Max
            have hExp : 48 + idx * 480 + 34 ≤ len * 500 + 200 := by omega
            have hmc : (MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 10).memCost = 20 :=
              rfl
            have haddW : wsPtr + idx < 2 ^ cfg.W := by have := hwaL.2.1; omega
            have haddL : wsPtr + idx < s.mem.length := by have := hwaL.1; omega
            exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial, haddW⟩, haddL, hwiProp.1⟩,
              by omega⟩)
          (fun s s' ⟨hfL, hbmL, hwaL⟩ hf' hfr => by
            have hwaP := hwaL.2.2 idx (by rw [hwsLen]; exact hidx)
            have hev : (MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 10).eval cfg
                witBits s.mem (readEnv fp 10 s) = wi := by
              rw [miniFrameOk_readEnv_eq hfL.1]; exact hwaP.2.1
            have hupd : Function.update
                (qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW cur.2 idx w0) 9 wi =
                qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW cur.2 idx wi := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
            have hmc : (MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 10).memCost = 20 :=
              rfl
            have hBM' := builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmL
            have hWA' := arrOk_frameDisj hfr (fun j hj => by
              have := hwsOrig.1; omega) hwaL
            exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hBM', hWA'⟩))
    have hCG : MiniStateOk lib
        (seqMini (compileArgs 0 [.var 0, .var 1, .var 2, .var 7, .var 9, .var 5])
          (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 7)))
        cfg dataBits witBits
        (fun s => St cur.2 idx wi (78 + idx * 480) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧ ArrOk cfg s.mem wsPtr ws)
        (fun s => St nxt.2 idx wi (488 + idx * 480) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧ ArrOk cfg s.mem wsPtr ws) 220 :=
      qb_callGate hGate (iOut := 7) (bReg := 0) (gReg := 1) (mReg := 2) (w1E := .var 7)
        (w2E := .var 9) (maskE := .var 5) (envOf := readEnv fp 10) (Δ := 78 + idx * 480)
        (by decide) (by decide)
        (fun s ⟨hfL, hbmL, _⟩ => by
          rw [miniFrameOk_readEnv_eq hfL.1]
          have hml := hfL.2.2; dsimp only [qbFoldBodyMem] at hs0Max
          dsimp only [qbFoldEnv]
          have hExp : 78 + idx * 480 + 420 ≤ len * 500 + 200 := by omega
          exact ⟨cur.1, hfL, trivial, trivial, trivial, hCurOutW, hwiProp.2.2, hmsk16, hbmL,
            by omega, by omega, hBM, by linarith only [hml, hs0Max, hExp]⟩)
        (fun s s' qb1 ⟨hfL, hbmL, hwaL⟩ hbm1 hf' hfr hbm' => by
          rw [miniFrameOk_readEnv_eq hfL.1] at hbm1 hf' hbm' hfr
          rw [show 78 + idx * 480 + 410 = 488 + idx * 480 by omega] at hf'
          have hEq := builderMemOk_unique hbm1 hbmL; subst qb1
          have hNw : cur.1.nextWire = nxt.2 := by rw [hNxtEq]; simp [qBuildGateMask, qBuildGate]
          rw [hNw] at hf'
          dsimp only [qbFoldEnv, MiniExpr.eval] at hbm' hfr
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
            (qBuildGateMask cur.1 cur.2 ws[idx] mask).1 at hbm'
          rw [← hNxtEq] at hbm'
          have hupd : Function.update
              (qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW cur.2 idx wi) 7 nxt.2 =
              qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW nxt.2 idx wi := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hWA' := arrOk_frameDisj hfr (fun j hj => by
            rintro (hb | hf_)
            · exact hwsDisj j (by rw [← hwsLen]; exact hj) hb
            · have := hwsOrig.1; omega) hwaL
          exact ⟨hf', hbm', hWA'⟩)
    have hInc : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 10).compile 0)
          (setLocalProg 0 8))
        cfg dataBits witBits
        (fun s => St nxt.2 idx wi (488 + idx * 480) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧ ArrOk cfg s.mem wsPtr ws)
        (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 8) (e := .bin .add (.var 8) (.const 1))
          (envOf := readEnv fp 10) (Δ := 488 + idx * 480)
          (fun s ⟨hfL, _, _⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have := hfL.2.2; dsimp only [qbFoldBodyMem] at hs0Max
            have hExp : 488 + idx * 480 + 26 ≤ len * 500 + 200 := by omega
            have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 10).memCost = 12 := rfl
            have hSlt : s.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
            have hidxL : idx < 2 ^ cfg.W := by have := hwa.1; omega
            exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbFoldEnv]; omega⟩, by omega⟩)
          (fun s s' ⟨hfL, hbmL, hwaL⟩ hf' hfr => by
            have hev : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 10).eval cfg witBits s.mem
                (readEnv fp 10 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
            have hupd : Function.update
                (qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW nxt.2 idx wi) 8 (idx + 1) =
                qbFoldEnv bPtr gatesPtr maxGates wsPtr len mask initW nxt.2 (idx + 1) wi := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
            have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 10).memCost = 12 := rfl
            have hExp : 488 + idx * 480 + 12 + 10 = 30 + (idx + 1) * 480 := by ring
            have hBM' := builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmL
            have hWA' := arrOk_frameDisj hfr (fun j hj => by have := hwsOrig.1; omega) hwaL
            have hVarS' : Var s' = len - (idx + 1) := by
              have hg := hf'.1.2.2.2 ⟨8, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            refine ⟨⟨idx + 1, wi, hidx,
              ⟨hf'.1, hf'.2.1, by have hml := hf'.2.2; rw [hmc, hExp] at hml; exact hml⟩,
              hBM', hWA'⟩, by rw [hVarS', hVarSc]; omega⟩))
    exact (miniStateOk_seq hLdW (miniStateOk_seq hCG hInc)) he' hc' hrel' hlen' hpc'
      ⟨hf, hbm, hwa⟩ hcont'
  have hLoop : MiniStateOk lib (whileMini (qbFoldCond.compile 0)
      (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 10).compile 0)
          (setLocalProg 0 9))
        (seqMini (seqMini (compileArgs 0 [.var 0, .var 1, .var 2, .var 7, .var 9, .var 5])
            (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 7)))
          (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 10).compile 0)
            (setLocalProg 0 8)))))
      cfg dataBits witBits LoopInv LoopPost ((len + 1) * 260) :=
    have hTs : 9 + 246 + 2 ≤ 260 := by decide
    miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
      (fun s _ => by
        have hcT : qbFoldCond.timeCost = 9 := rfl
        have hSub : Var s ≤ len := Nat.sub_le _ _
        rw [hcT]; exact Nat.mul_le_mul (Nat.add_le_add_right hSub 1) hTs)
      (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 10) qbFoldCond 246
        vs cs
        (fun s h => by
          rcases h with ⟨idx, w0, hle, hf, _, _⟩
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbFoldBodyMem] at hs0Max
          have hcM : qbFoldCond.memCost = 18 := rfl
          have hMul := Nat.mul_le_mul_right 480 hle
          have hMulN : len * 480 ≤ len * 500 := Nat.mul_le_mul_left len (by decide)
          have hExp : 30 + idx * 480 + 18 + 12 ≤ len * 500 + 200 := by omega
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
        hBodyOk
        (fun s s1 h hfr _ hfs hev0 => by
          rcases h with ⟨idx, w0, hle, hf, hbm, _⟩
          rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
          have hEq : idx = len := by
            change (if idx < len then 1 else 0) = 0 at hev0
            by_contra hne; rw [if_pos (by omega)] at hev0; omega
          subst idx
          have hTake : ws.take len = ws := by rw [← hwsLen, List.take_length]
          rw [hTake] at hfs
          have hcM : qbFoldCond.memCost = 18 := rfl
          refine ⟨w0, ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩, ?_⟩
          rw [← hTake]; exact builderMemOk_frameFalse hfr hbm)
        (fun s s1 h hfr _ hfs hevnz => by
          rcases h with ⟨idx, w0, hle, hf, hbm, hwa⟩
          rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
          have hLt : idx < len := by
            change (if idx < len then 1 else 0) ≠ 0 at hevnz
            by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
          have hcM : qbFoldCond.memCost = 18 := rfl
          have hVs : Var s = len - idx := by
            have hg := hf.1.2.2.2 ⟨8, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
          have hVs1 : Var s1 = len - idx := by
            have hg := hfs.2.2.2 ⟨8, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
          refine ⟨⟨idx, w0, hLt, ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr,
            by have := hf.2.2; omega⟩, builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hwa⟩,
            by omega⟩)
        (fun _ s' _ h => by
          rcases h with ⟨idx', _, hle', hf', _, _⟩
          have := hf'.2.2; dsimp only [qbFoldBodyMem] at hs0Max
          have hMul := Nat.mul_le_mul_right 480 hle'
          have hMulN : len * 480 ≤ len * 500 := Nat.mul_le_mul_left len (by decide)
          have hExp : 30 + idx' * 480 + 4 ≤ len * 500 + 200 := by omega
          exact ⟨hf'.1.1.hLen, by omega⟩)
        (fun _ p h => by
          rcases h with ⟨idx, w0, hlt, hf, hbm, hwa⟩
          exact ⟨idx, w0, hlt, mutFrameInv_with_pc p hf, hbm, hwa⟩)
        (fun _ _ => rfl)
        (fun _ p h => by
          rcases h with ⟨idx, w0, hle, hf, hbm, hwa⟩
          exact ⟨idx, w0, hle, mutFrameInv_with_pc p hf, hbm, hwa⟩)
        (fun _ p h => by
          rcases h with ⟨w0, hf, hbm⟩
          exact ⟨w0, mutFrameInv_with_pc p hf, hbm⟩)
        (fun _ hbp => by
          rcases hbp with ⟨idx, _, hlt, hf, _, _⟩
          have hg := hf.1.2.2.2 ⟨8, by decide⟩
          simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
          exact Nat.sub_pos_of_lt hlt))
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 7 : MiniExpr 10).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 10)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBFoldPost cfg orig.mem argsL s'.mem res) 6 := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨w0, hlp⟩ hcont'
    let cur := qFoldListPure qb ws mask initW
    have hR : MiniStateOk lib
        (seqMini ((MiniExpr.var 7 : MiniExpr 10).compile 0) freeFrameProg)
        cfg dataBits witBits
        (fun s => St cur.2 len w0 (48 + len * 480) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 10)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + (48 + len * 480) +
            (MiniExpr.var 7 : MiniExpr 10).memCost + 4 ∧
          QBFoldPost cfg orig.mem argsL s'.mem res)
        ((MiniExpr.var 7 : MiniExpr 10).timeCost + 2) :=
      mutStateOk_returnExpr_shrink (lib := lib) (fun _ h => h) hMutB
      (P := fun s => St cur.2 len w0 (48 + len * 480) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1)
      (e := (.var 7 : MiniExpr 10)) (envOf := readEnv fp 10) (Δ := 48 + len * 480)
      (PostMem := fun _ a m' r' => QBFoldPost cfg orig.mem a m' r')
      (args := argsL)
      (fun s ⟨hf, _⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [qbFoldBodyMem] at hs0Max
        have hmc : (MiniExpr.var 7 : MiniExpr 10).memCost = 8 := rfl
        have hMulN : len * 480 ≤ len * 500 := Nat.mul_le_mul_left len (by decide)
        have hExp : 48 + len * 480 + 8 + 12 ≤ len * 500 + 200 := by omega
        exact ⟨hf, trivial, by omega⟩)
      (fun s s' ⟨hf, hbm⟩ _ hfrSelf _ => by
        have hev : (MiniExpr.var 7 : MiniExpr 10).eval cfg witBits s.mem (readEnv fp 10 s) =
            cur.2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hev]
        refine ⟨bPtr, gatesPtr, maxGates, wsPtr, len, mask, initW, cur.2, rfl, rfl,
          fun qb1 ws1 hlen1 hwa1 hqb1 => ?_⟩
        have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
        have hwsEq : ws1 = ws := List.ext_getElem (hlen1.trans hwsLen.symm) fun j hj1 hj2 =>
          (hwa1.2.2 j hj1).2.1.symm.trans (hwsOrig.2.2 j hj2).2.1
        subst hqbEq hwsEq
        exact ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
    refine miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
      (by decide) hR he' hc' hrel' hlen' hpc' hlp hcont'
    have hmc : (MiniExpr.var 7 : MiniExpr 10).memCost = 8 := rfl
    have hMulN : len * 480 ≤ len * 500 := Nat.mul_le_mul_left len (by decide)
    have hExp : 48 + len * 480 + 8 + 4 ≤ len * 500 + 200 := by omega
    exact ⟨res, hok, hfr, by dsimp only [argsL, bodyMem, qbFoldBodyMem, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; omega, hpost⟩
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [bodyTime, qbFoldBodyTime, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]; nlinarith only)
    (miniStateOk_seq hSAcc (miniStateOk_seq hSIdx (miniStateOk_seq
      (miniStateOk_mono (fun _ ⟨hf, hbm, hwa⟩ => ⟨0, 0, Nat.zero_le _, by
        simpa [qFoldListPure] using hf, by simpa [qFoldListPure] using hbm, hwa⟩)
        (fun _ h => h) le_rfl hLoop) hRet))))
    hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hws0⟩ hcont

theorem qb_callConstBE {lib : List MiniInstr} {qbConstBEOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hConst : MiniSubSpec qbConstBECode lib qbConstBEOff cfg dataBits witBits
      (fun _ a => QBConstBEPre cfg a) (fun m0 a m' r' => QBConstBEPost cfg m0 m' a r')
      (fun a => qbConstBEMem (a.getD 0 0)) (fun a => qbConstBETime (a.getD 0 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut : Fin K} {lenE valE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxLen : ℕ}
    (hArgsMem : argsMemCost [lenE, valE] ≤ 16)
    (hArgsTime : argsTimeCost [lenE, valE] ≤ 8)
    (hP : ∀ s, P s →
      let env := envOf s
      let len := lenE.eval cfg witBits s.mem env
      let val := valE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      lenE.safe cfg witBits s.mem env ∧ valE.safe cfg witBits s.mem env ∧
      len ≤ maxLen ∧ len < 2 ^ cfg.W ∧ val < 2 ^ cfg.W ∧
      s.mem.length + maxLen * 100 + 275 ≤ cfg.maxMem)
    (hQ : ∀ s s' outPtr, P s →
      let env := envOf s
      let len := lenE.eval cfg witBits s.mem env
      let val := valE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
        (Function.update env iOut outPtr) vs cs (Δ + maxLen * 100 + 265) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      s.mem.length ≤ outPtr →
      ArrOk cfg s'.mem outPtr (qBuildConstVecBE len val) → Q s') :
    MiniStateOk lib (seqMini (compileArgs 0 [lenE, valE])
        (seqMini [⟨.call, qbConstBEOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxLen * 60 + 135) := by
  let argEs : List (MiniExpr K) := [lenE, valE]
  have hAM : argsMemCost argEs ≤ 16 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 8 := hArgsTime
  have hTm : argsTimeCost argEs + (maxLen * 60 + 120) + 7 ≤ maxLen * 60 + 135 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callSet hConst (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h01 _ ⟨ln, v, oP, ha, hr, ho, harr⟩ =>
      ⟨ln, v, oP, ha, hr, le_trans h01.1 ho, harr⟩)
    (fun m0 m1 m2 a res _ hfp1 hfr ⟨ln, v, oP, ha, hr, ho, harr⟩ =>
      ⟨ln, v, oP, ha, hr, ho, arrOk_frameDisj hfr (fun j hj => by omega) harr⟩)
    (fun _ _ _ _ ⟨_, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxLen * 100 + 236) (maxTime := maxLen * 60 + 120)
    (fun s hs => by
      obtain ⟨hf, hls, hvs, hle, hlW, hvW, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [lenE.eval cfg witBits s.mem (envOf s), valE.eval cfg witBits s.mem (envOf s)] :=
        rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, hls, hvs]
      refine ⟨hf, hSafe, ⟨_, _, hEv, hlW, hvW⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
          qbConstBEMem, qbConstBEBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
          qbConstBETime, qbConstBEBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
          qbConstBEMem, qbConstBEBodyMem] at hmm ⊢; nlinarith⟩)
    (fun s s' rv hs hf' hfr ⟨ln, v, oP, ha, hr, ho, harr⟩ => by
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [lenE.eval cfg witBits s.mem (envOf s), valE.eval cfg witBits s.mem (envOf s)] :=
        rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1⟩
      subst e0 e1; rw [hr] at hf'
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut oP) vs cs (Δ + maxLen * 100 + 265) s' :=
        ⟨hf'.1, hf'.2.1, by have hml := hf'.2.2; linarith only [hml, hAM]⟩
      exact hQ s s' oP hs hf'' hfr ho harr))) hxt_

theorem qb_callCopyPad {lib : List MiniInstr} {qbCopyPadOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hCopy : MiniSubSpec qbCopyPadCode lib qbCopyPadOff cfg dataBits witBits
      (QBCopyPadPre cfg) (fun m0 a m' r' => QBCopyPadPost cfg m0 m' a r')
      (fun a => qbCopyPadMem (a.getD 2 0) (a.getD 4 0))
      (fun a => qbCopyPadTime (a.getD 2 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut : Fin K} {srcE startE copyE padE dstE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxCopy maxDst : ℕ}
    (hArgsMem : argsMemCost [srcE, startE, copyE, padE, dstE] ≤ 40)
    (hArgsTime : argsTimeCost [srcE, startE, copyE, padE, dstE] ≤ 20)
    (hP : ∀ s, P s →
      let env := envOf s
      let srcP := srcE.eval cfg witBits s.mem env
      let sOff := startE.eval cfg witBits s.mem env
      let cLen := copyE.eval cfg witBits s.mem env
      let lPad := padE.eval cfg witBits s.mem env
      let dLen := dstE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      srcE.safe cfg witBits s.mem env ∧ startE.safe cfg witBits s.mem env ∧
      copyE.safe cfg witBits s.mem env ∧ padE.safe cfg witBits s.mem env ∧
      dstE.safe cfg witBits s.mem env ∧
      lPad + cLen ≤ dLen ∧ cLen ≤ maxCopy ∧ dLen ≤ maxDst ∧
      dLen < 2 ^ cfg.W ∧ srcP + sOff + cLen < 2 ^ cfg.W ∧
      (∀ j, j < cLen → srcP + sOff + j < s.mem.length ∧ srcP + sOff + j ≠ cfg.M ∧
        s.mem.getD (srcP + sOff + j) 0 < 2 ^ cfg.W) ∧
      s.mem.length + maxDst + maxCopy * 110 + 350 ≤ cfg.maxMem)
    (hQ : ∀ s s' outPtr, P s →
      let env := envOf s
      let srcP := srcE.eval cfg witBits s.mem env
      let sOff := startE.eval cfg witBits s.mem env
      let cLen := copyE.eval cfg witBits s.mem env
      let lPad := padE.eval cfg witBits s.mem env
      let dLen := dstE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
        (Function.update env iOut outPtr) vs cs
        (Δ + maxDst + maxCopy * 110 + 340) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      s.mem.length ≤ outPtr →
      (∀ xs : List ℕ, xs.length = cLen → ArrOk cfg s.mem (srcP + sOff) xs →
        ArrOk cfg s'.mem outPtr (qbCopyPadSpec xs lPad dLen)) → Q s') :
    MiniStateOk lib (seqMini (compileArgs 0 [srcE, startE, copyE, padE, dstE])
        (seqMini [⟨.call, qbCopyPadOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxCopy * 65 + 160) := by
  let argEs : List (MiniExpr K) := [srcE, startE, copyE, padE, dstE]
  have hAM : argsMemCost argEs ≤ 40 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 20 := hArgsTime
  have hTm : argsTimeCost argEs + (maxCopy * 65 + 132) + 7 ≤ maxCopy * 65 + 160 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callSet hCopy (fun _ _ _ hfr => qbCopyPadPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbCopyPadPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbCopyPadPost_frame h01)
    (fun m0 m1 m2 a res _ hfp1 hfr ⟨sP, sO, cL, lP, dL, oP, ha, hr, ho, hfn⟩ =>
      ⟨sP, sO, cL, lP, dL, oP, ha, hr, ho, fun xs hl ha0 =>
        arrOk_frameDisj hfr (fun j hj => by omega) (hfn xs hl ha0)⟩)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxDst + maxCopy * 110 + 285) (maxTime := maxCopy * 65 + 132)
    (fun s hs => by
      obtain ⟨hf, hs0, hs1, hs2, hs3, hs4, hbd, hmc, hmd, hdW, hsrW, hsr, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [srcE.eval cfg witBits s.mem (envOf s), startE.eval cfg witBits s.mem (envOf s),
            copyE.eval cfg witBits s.mem (envOf s), padE.eval cfg witBits s.mem (envOf s),
            dstE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, hs0, hs1, hs2, hs3, hs4]
      refine ⟨hf, hSafe, ⟨_, _, _, _, _, hEv, hbd, hdW, hsrW, hsr⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbCopyPadMem, qbCopyPadBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbCopyPadTime, qbCopyPadBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbCopyPadMem, qbCopyPadBodyMem] at hmm ⊢; nlinarith⟩)
    (fun s s' rv hs hf' hfr ⟨sP, sO, cL, lP, dL, oP, ha, hr, ho, hfn⟩ => by
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [srcE.eval cfg witBits s.mem (envOf s), startE.eval cfg witBits s.mem (envOf s),
            copyE.eval cfg witBits s.mem (envOf s), padE.eval cfg witBits s.mem (envOf s),
            dstE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4⟩
      subst e0 e1 e2 e3 e4; rw [hr] at hf'
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut oP) vs cs (Δ + maxDst + maxCopy * 110 + 340) s' :=
        ⟨hf'.1, hf'.2.1, by have hml := hf'.2.2; linarith only [hml, hAM]⟩
      exact hQ s s' oP hs hf'' hfr ho hfn))) hxt_

theorem qb_callFold {lib : List MiniInstr} {qbGateOff qbFoldOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hFold : MiniMutSubSpec (qbFoldCode qbGateOff) lib qbFoldOff cfg dataBits witBits
      builderMutOf (QBFoldPre cfg) (QBFoldPost cfg)
      (fun a => qbFoldMem (a.getD 4 0)) (fun a => qbFoldTime (a.getD 4 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {wsE lenE maskE initE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxLen : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg, wsE, lenE, maskE, initE] ≤
      56)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg, wsE, lenE, maskE, initE] ≤
      28)
    (hP : ∀ s, P s → ∃ qb ws,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let wsPtr := wsE.eval cfg witBits s.mem env
      let len := lenE.eval cfg witBits s.mem env
      let mask := maskE.eval cfg witBits s.mem env
      let initW := initE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      wsE.safe cfg witBits s.mem env ∧ lenE.safe cfg witBits s.mem env ∧
      maskE.safe cfg witBits s.mem env ∧ initE.safe cfg witBits s.mem env ∧
      len ≤ maxLen ∧ mask < 16 ∧ initW < 2 ^ cfg.W ∧ ws.length = len ∧
      ArrOk cfg s.mem wsPtr ws ∧
      (∀ j, j < len → ¬ BuilderMut bPtr gatesPtr maxGates (wsPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + len ≤ maxGates ∧ qb.nextWire + len < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxLen * 500 + 390 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb ws, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let wsPtr := wsE.eval cfg witBits s.mem env
      let len := lenE.eval cfg witBits s.mem env
      let mask := maskE.eval cfg witBits s.mem env
      let initW := initE.eval cfg witBits s.mem env
      ws.length = len →
      ArrOk cfg s.mem wsPtr ws → BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qFoldListPure qb ws mask initW
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + maxLen * 500 + 380) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib (seqMini (compileArgs 0
        [.var bReg, .var gReg, .var mReg, wsE, lenE, maskE, initE])
        (seqMini [⟨.call, qbFoldOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxLen * 280 + 430) := by
  let argEs : List (MiniExpr K) :=
    [.var bReg, .var gReg, .var mReg, wsE, lenE, maskE, initE]
  have hAM : argsMemCost argEs ≤ 56 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 28 := hArgsTime
  have hTm : argsTimeCost argEs + (maxLen * 280 + 394) + 7 ≤ maxLen * 280 + 430 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hFold (fun _ _ _ hfr => qbFoldPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbFoldPre_callPush) (fun _ _ _ _ _ h01 _ => qbFoldPost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbFoldPost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxLen * 500 + 312) (maxTime := maxLen * 280 + 394)
    (fun s hs => by
      obtain ⟨qb, ws, hf, hws, hls, hms, his, hle, hmk, hiw, hwl, hwa, hwd, hqb, hng, hnw,
        hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, wsE.eval cfg witBits s.mem (envOf s),
            lenE.eval cfg witBits s.mem (envOf s), maskE.eval cfg witBits s.mem (envOf s),
            initE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hws, hls, hms, his]
      refine ⟨hf, hSafe, fun a ha => ?_,
        ⟨_, _, _, _, _, _, _, qb, ws, hEv, hmk, hiw, hwl, hwa, hwd, hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbFoldMem, qbFoldBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbFoldTime, qbFoldBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbFoldMem, qbFoldBodyMem] at hmm ⊢; nlinarith⟩
      dsimp only [builderMutOf] at ha; rw [hEv] at ha; exact hmut a (by simpa using ha))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, ws, _, _, _, _, _, _, _, _, hwl, hwa, _, hqb, _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, wP, ln, msk, iW, rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, wsE.eval cfg witBits s.mem (envOf s),
            lenE.eval cfg witBits s.mem (envOf s), maskE.eval cfg witBits s.mem (envOf s),
            initE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      subst e0 e1 e2 e3 e4 e5 e6 hr
      have hres := hfn qb ws hwl hwa hqb
      have hWOutEq : (qFoldListPure qb ws (maskE.eval cfg witBits s.mem (envOf s))
          (initE.eval cfg witBits s.mem (envOf s))).2 = rv := hres.1.symm
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut
            (qFoldListPure qb ws (maskE.eval cfg witBits s.mem (envOf s))
              (initE.eval cfg witBits s.mem (envOf s))).2) vs cs
          (Δ + maxLen * 500 + 380) s' := by
        have hml := hf'.2.2
        rw [hWOutEq]; exact ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb ws hs hwl hwa hqb hf'' hfr' hres.2))) hxt_

/-- Pairwise equality `qBuildEqVec qb xs ys` over `xsPtr[0..n)` and `ysPtr[0..n)`.
Args: `[bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n]`.
Locals (`K = 11`): `0..5: args, 6: eqsPtr, 7: idx, 8: wx, 9: wy, 10: w`. -/
def qbEqVecCond : MiniExpr 11 := .bin .lt (.var 7) (.var 5)

def qbEqVecBody (qbGateOff qbFoldOff : ℕ) : List MiniInstr :=
  let al := seqMini ((MiniExpr.var 5 : MiniExpr 11).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 6))
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 11).compile 0) (setLocalProg 0 7)
  let ldX := seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 7)) : MiniExpr 11).compile 0)
    (setLocalProg 0 8)
  let ldY := seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 11).compile 0)
    (setLocalProg 0 9)
  let cG := seqMini
    (compileArgs 0 ([.var 0, .var 1, .var 2, .var 8, .var 9, .const 9] : List (MiniExpr 11)))
    (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 10))
  let st := seqMini ((MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 11).compile 0)
    (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 1) [⟨.store, 0⟩])
  let inc := seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).compile 0)
    (setLocalProg 0 7)
  let lp := whileMini (qbEqVecCond.compile 0)
    (seqMini ldX (seqMini ldY (seqMini cG (seqMini st inc))))
  let cF := seqMini
    (compileArgs 0 ([.var 0, .var 1, .var 2, .var 6, .var 5, .const 8,
      .const 1] : List (MiniExpr 11)))
    (seqMini [⟨.call, qbFoldOff⟩] (setLocalProg 0 10))
  let ret := seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 0) freeFrameProg
  seqMini al (seqMini sIdx (seqMini lp (seqMini cF ret)))

def qbEqVecCode (qbGateOff qbFoldOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 11) (qbEqVecBody qbGateOff qbFoldOff)
def qbEqVecBodyMem (n : ℕ) : ℕ := n * 1050 + 500
def qbEqVecBodyTime (n : ℕ) : ℕ := n * 600 + 800
def qbEqVecMem (n : ℕ) : ℕ := 11 + 4 + 14 * 6 + qbEqVecBodyMem n
def qbEqVecTime (n : ℕ) : ℕ := 2 + 6 * 6 + qbEqVecBodyTime n

def qbEqVecEnv (bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr idx wx wy w : ℕ) : Fin 11 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => xsPtr
  | ⟨4, _⟩ => ysPtr
  | ⟨5, _⟩ => n
  | ⟨6, _⟩ => eqsPtr
  | ⟨7, _⟩ => idx
  | ⟨8, _⟩ => wx
  | ⟨9, _⟩ => wy
  | ⟨10, _⟩ => w

def QBEqVecPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr ysPtr n qb xs ys,
    args = [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n] ∧
    xs.length = n ∧ ys.length = n ∧ ArrOk cfg mem xsPtr xs ∧ ArrOk cfg mem ysPtr ys ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (ysPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 2 * n ≤ maxGates ∧ qb.nextWire + 2 * n < 2 ^ cfg.W

def QBEqVecPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr ysPtr n resW,
    args = [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n] ∧ res = [resW] ∧
    ∀ qb xs ys, xs.length = n → ys.length = n →
      ArrOk cfg m0 xsPtr xs → ArrOk cfg m0 ysPtr ys →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildEqVec qb xs ys
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbEqVecPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBEqVecPre cfg m0.mem args) :
    QBEqVecPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, qb, xs, ys, ha, hxL, hyL, hxa, hya, hxd, hyd, hqb,
    hng, hnw⟩
  exact ⟨bP, gP, mG, xP, yP, n, qb, xs, ys, ha, hxL, hyL, arrOk_frameFalse hfr hxa,
    arrOk_frameFalse hfr hya, hxd, hyd, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbEqVecPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBEqVecPre cfg m.mem args) :
    QBEqVecPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbEqVecPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbEqVecPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBEqVecPost cfg m1.mem args m2.mem res) :
    QBEqVecPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, xP, yP, n, rW, ha, hr, fun qb xs ys hxl hyl hxa hya hqb =>
    hfn qb xs ys hxl hyl (arrOk_frameFalse h01 hxa) (arrOk_frameFalse h01 hya)
      (builderMemOk_frameFalse h01 hqb)⟩

theorem qbEqVecPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBEqVecPost cfg m0.mem args m1.mem res) :
    QBEqVecPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, xP, yP, n, rW, ha, hr, fun qb xs ys hxl hyl hxa hya hqb => ?_⟩
  have h1 := hfn qb xs ys hxl hyl hxa hya hqb
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

def qEqPairs (b : QCircuitBuilder) (ps : List (ℕ × ℕ)) : QCircuitBuilder × List ℕ :=
  ps.foldl (fun (acc : QCircuitBuilder × List ℕ) p =>
    let (b1, w) := qBuildEq acc.1 p.1 p.2; (b1, acc.2 ++ [w])) (b, [])

theorem qEqPairs_snoc (b : QCircuitBuilder) (ps : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    qEqPairs b (ps ++ [p]) =
      let r := qEqPairs b ps
      let (b1, w) := qBuildGateMask r.1 p.1 p.2 9
      (b1, r.2 ++ [w]) := by
  dsimp only [qEqPairs]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, qBuildEq_eq_mask]

theorem qEqPairs_stats (b : QCircuitBuilder) (ps : List (ℕ × ℕ)) :
    (qEqPairs b ps).2.length = ps.length ∧
    (qEqPairs b ps).1.gates.length = b.gates.length + ps.length ∧
    (qEqPairs b ps).1.nextWire = b.nextWire + ps.length := by
  induction ps using List.reverseRecOn with
  | nil => simp [qEqPairs]
  | append_singleton qs p ih =>
    rw [qEqPairs_snoc]
    have hg : (qBuildGateMask (qEqPairs b qs).1 p.1 p.2 9).1.gates.length =
        (qEqPairs b qs).1.gates.length + 1 := by simp [qBuildGateMask, qBuildGate]
    have hnw : (qBuildGateMask (qEqPairs b qs).1 p.1 p.2 9).1.nextWire =
        (qEqPairs b qs).1.nextWire + 1 := by simp [qBuildGateMask, qBuildGate]
    simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
    refine ⟨by omega, by rw [hg]; omega, by rw [hnw]; omega⟩

theorem qEqPairs_elems_lt (b : QCircuitBuilder) (ps : List (ℕ × ℕ)) :
    ∀ j (hj : j < (qEqPairs b ps).2.length), (qEqPairs b ps).2[j]'hj < b.nextWire + ps.length := by
  induction ps using List.reverseRecOn with
  | nil => intro j hj; simp [qEqPairs] at hj
  | append_singleton qs p ih =>
    intro j hj
    have hSt := qEqPairs_stats b qs
    have hEq := qEqPairs_snoc b qs p
    have hj' : j < (qEqPairs b qs).2.length + 1 := by
      have hL : (qEqPairs b (qs ++ [p])).2.length = (qEqPairs b qs).2.length + 1 := by
        rw [hEq, List.length_append, List.length_singleton]
      omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hlt | heq
    · have hget : (qEqPairs b (qs ++ [p])).2[j]'hj = (qEqPairs b qs).2[j]'hlt := by
        simp only [hEq]; exact List.getElem_append_left hlt
      rw [hget]
      have := ih j hlt
      rw [List.length_append, List.length_singleton]
      omega
    · have hget : (qEqPairs b (qs ++ [p])).2[j]'hj =
          (qBuildGateMask (qEqPairs b qs).1 p.1 p.2 9).2 := by
        simp only [hEq] at hj ⊢
        rw [List.getElem_append_right (by omega : (qEqPairs b qs).2.length ≤ j)]
        have h2 : j - (qEqPairs b qs).2.length = 0 := by omega
        simp only [h2, List.getElem_singleton]
      have hnw : (qBuildGateMask (qEqPairs b qs).1 p.1 p.2 9).2 =
          (qEqPairs b qs).1.nextWire := by simp [qBuildGateMask, qBuildGate]
      rw [hget, hnw, hSt.2.2, List.length_append, List.length_singleton]
      omega

theorem qbEqVec_execOk {lib : List MiniInstr} {qbGateOff qbFoldOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hFold : MiniMutSubSpec (qbFoldCode qbGateOff) lib qbFoldOff cfg dataBits witBits
      builderMutOf (QBFoldPre cfg) (QBFoldPost cfg)
      (fun a => qbFoldMem (a.getD 4 0)) (fun a => qbFoldTime (a.getD 4 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbEqVecCode qbGateOff qbFoldOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBEqVecPre cfg s.mem args ∧
          s.mem.length + qbEqVecMem (args.getD 5 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbEqVecMem (args.getD 5 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBEqVecPost cfg s.mem args s'.mem res)
        (fun _ => qbEqVecTime (args.getD 5 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbEqVecBodyMem (a.getD 5 0)
  let bodyTime : List ℕ → ℕ := fun a => qbEqVecBodyTime (a.getD 5 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 6) (K := 11)
    bodyMem bodyTime (MutOf := builderMutOf) (PreMem := QBEqVecPre cfg)
    (PostMem := QBEqVecPost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hOrigFp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, qb, xs, ys, rfl, hxsL, hysL,
    hxsOrig, hysOrig, hxsD, hysD, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hxs0 := arrOk_frameFalse hfrOrig hxsOrig
  have hys0 := arrOk_frameFalse hfrOrig hysOrig
  have henv0 : (fun j : Fin 11 =>
      ([bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n] : List ℕ).getD j.1 0) =
      qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0 0 := by funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbEqVecBodyMem n ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n]
  have hBM_mut' : ∀ (Mut' : ℕ → Prop), (∀ a, Mut a → Mut' a) → ∀ a,
      BuilderMut bPtr gatesPtr maxGates a →
      Mut' a ∧ ¬ (fp ≤ a ∧ a < fp + 11) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun Mut' hSM a ha => ⟨hSM a (hmut0 a ha), by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  have hAl : MiniStateOk lib
      (seqMini ((MiniExpr.var 5 : MiniExpr 11).compile 0) (seqMini [⟨.alloc,
        0⟩] (setLocalProg 0 6)))
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 11 s0
          (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
      (fun s => ∃ eqsPtr Mut', (∀ a, Mut a → Mut' a) ∧ s0.mem.length ≤ eqsPtr ∧
        eqsPtr + n ≤ s.mem.length ∧
        MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 11 s0
          (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr 0 0 0 0) vs cs (n + 20) s ∧
        (∀ j, j < n → Mut' (eqsPtr + j) ∧ eqsPtr + j ≠ cfg.M ∧ s.mem.getD (eqsPtr + j) 0 = 0) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_allocSet_le (i := 6) (lenE := .var 5) (envOf := readEnv fp 11) (Δ := 0)
        (fun s ⟨hf, _, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
          have hmc : (MiniExpr.var 5 : MiniExpr 11).memCost = 8 := rfl
          have hev5 : (MiniExpr.var 5 : MiniExpr 11).eval cfg witBits s.mem
              (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0 0) = n := rfl
          exact ⟨hf, trivial, by rw [hev5, hmc]; omega⟩)
        (fun s s' ptr ⟨hf, hbm, hxa, hya⟩ hp1 hpLen hf' hfr hz => by
          have hev5 : (MiniExpr.var 5 : MiniExpr 11).eval cfg witBits s.mem
              (readEnv fp 11 s) = n := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev5] at hpLen hz
          have hupd : Function.update (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0 0)
              6 ptr = qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n ptr 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.var 5 : MiniExpr 11).memCost = 8 := rfl
          have hev5' : (MiniExpr.var 5 : MiniExpr 11).eval cfg witBits s.mem
              (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0 0) = n := rfl
          rw [miniFrameOk_readEnv_eq hf.1, hev5', hupd] at hf'
          have hBM' := builderMemOk_frameDisj hfr (fun a ha => by
            have := hMutB a (hmut0 a ha); omega) hbm
          have hXS' := arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa
          have hYS' := arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya
          refine ⟨ptr, fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n), fun _ h => Or.inl h,
            le_trans hf.2.1.1 hp1, hpLen,
            ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩, fun j hj =>
            ⟨Or.inr (by omega), by
                have := hfpMin; have := cfg.minAddr_ge; have := hf.2.1.1; omega,
              getElem?_some_getD (hz j hj)⟩, hBM', hXS', hYS'⟩))
  have hAfterAlloc : ∀ (eqsPtr : ℕ) (Mut' : ℕ → Prop),
      (∀ a, Mut a → Mut' a) → s0.mem.length ≤ eqsPtr →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 11).compile 0) (setLocalProg 0 7))
          (seqMini (whileMini (qbEqVecCond.compile 0)
              (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 7)) :
                    MiniExpr 11).compile 0) (setLocalProg 0 8))
                (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 7)) :
                      MiniExpr 11).compile 0) (setLocalProg 0 9))
                  (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 8, .var 9,
                        .const 9] : List (MiniExpr 11)))
                      (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 10)))
                    (seqMini (seqMini ((MiniExpr.bin .add (.var 6) (.var 7) :
                          MiniExpr 11).compile 0) (seqMini ((MiniExpr.var 10 :
                          MiniExpr 11).compile 1) [⟨.store, 0⟩]))
                      (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).compile 0)
                        (setLocalProg 0 7)))))))
            (seqMini (seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 6, .var 5, .const 8,
                  .const 1] : List (MiniExpr 11)))
                (seqMini [⟨.call, qbFoldOff⟩] (setLocalProg 0 10)))
              (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 0) freeFrameProg))))
        cfg dataBits witBits
        (fun s => eqsPtr + n ≤ s.mem.length ∧
          MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 11 s0
            (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr 0 0 0 0) vs cs (n + 20) s ∧
          (∀ j, j < n → Mut' (eqsPtr + j) ∧ eqsPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 11)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBEqVecPost cfg orig.mem argsL s'.mem res)
        (n * 600 + 790) := by
    intro eqsPtr Mut' hSM hEqS0
    let St := fun idx wx wy w Δ s =>
      MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 11 s0
        (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr idx wx wy w) vs cs Δ s
    have hSIdx : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 11).compile 0) (setLocalProg 0 7))
        cfg dataBits witBits
        (fun s => eqsPtr + n ≤ s.mem.length ∧ St 0 0 0 0 (n + 20) s ∧
          (∀ j, j < n → Mut' (eqsPtr + j) ∧ eqsPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s => eqsPtr + n ≤ s.mem.length ∧ St 0 0 0 0 (n + 32) s ∧
          (∀ j, j < n → Mut' (eqsPtr + j) ∧ eqsPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 7) (e := (.const 0 : MiniExpr 11)) (envOf := readEnv fp 11)
          (Δ := n + 20)
          (fun s ⟨_, hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
            have hmc : (MiniExpr.const 0 : MiniExpr 11).memCost = 2 := rfl
            exact ⟨hf, Nat.two_pow_pos cfg.W, by omega⟩)
          (fun s s' ⟨hlenS, hf, hm0, hbm, hxa, hya⟩ hf' hfr => by
            have hev : (MiniExpr.const 0 : MiniExpr 11).eval cfg witBits s.mem
                (readEnv fp 11 s) = 0 := rfl
            have hupd : Function.update
                (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr 0 0 0 0) 7 0 =
                qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr 0 0 0 0 := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            exact ⟨le_trans hlenS hfr.1, hf', hm0,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbm,
              arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa,
              arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya⟩))
    let LoopInv : MiniState → Prop := fun s =>
      ∃ idx wx wy w, ∃ (hleIdx : idx ≤ n), eqsPtr + n ≤ s.mem.length ∧
        let cur := qEqPairs qb ((xs.zip ys).take idx)
        St idx wx wy w (n + 32 + idx * 536) s ∧
        (∀ j, j < n → Mut' (eqsPtr + j) ∧ eqsPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        (∀ j (hj : j < idx),
          s.mem.getD (eqsPtr + j) 0 = cur.2[j]'(by
            rw [(qEqPairs_stats qb _).1, List.length_take, List.length_zip, hxsL, hysL,
              min_self, Nat.min_eq_left hleIdx]
            exact hj))
    let BodyPre : MiniState → Prop := fun s =>
      ∃ idx wx wy w, ∃ (hltIdx : idx < n), eqsPtr + n ≤ s.mem.length ∧
        let cur := qEqPairs qb ((xs.zip ys).take idx)
        St idx wx wy w (n + 50 + idx * 536) s ∧
        (∀ j, j < n → Mut' (eqsPtr + j) ∧ eqsPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        (∀ j (hj : j < idx),
          s.mem.getD (eqsPtr + j) 0 = cur.2[j]'(by
            rw [(qEqPairs_stats qb _).1, List.length_take, List.length_zip, hxsL, hysL,
              min_self, Nat.min_eq_left (Nat.le_of_lt hltIdx)]
            exact hj))
    let LoopPost : MiniState → Prop := fun s =>
      ∃ wx wy w, eqsPtr + n ≤ s.mem.length ∧
        let cur := qEqPairs qb (xs.zip ys)
        St n wx wy w (n + 50 + n * 536) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem eqsPtr cur.2
    let Var : MiniState → ℕ := fun s => n - s.mem.getD (fp + 7) 0
    have hBodyOk : MiniExecBlockOk lib
        (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 7)) : MiniExpr 11).compile 0)
            (setLocalProg 0 8))
          (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 7)) :
                MiniExpr 11).compile 0) (setLocalProg 0 9))
            (seqMini (seqMini (compileArgs 0
                  ([.var 0, .var 1, .var 2, .var 8, .var 9, .const 9] : List (MiniExpr 11)))
                (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 10)))
              (seqMini (seqMini ((MiniExpr.bin .add (.var 6) (.var 7) :
                    MiniExpr 11).compile 0) (seqMini ((MiniExpr.var 10 :
                    MiniExpr 11).compile 1) [⟨.store, 0⟩]))
                (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).compile 0)
                  (setLocalProg 0 7))))))
        cfg dataBits witBits BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => 280) :=
      by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨idx, wx0, wy0, w0, hidx, hlenS, hf, hm0, hbm, hxa, hya, hpref⟩ hcont'
      have hVarSc : Var ms' = n - idx := by
        have hg := hf.1.2.2.2 ⟨7, by decide⟩
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
      let xi := xs[idx]'(by rw [hxsL]; exact hidx)
      let yi := ys[idx]'(by rw [hysL]; exact hidx)
      let cur := qEqPairs qb ((xs.zip ys).take idx)
      let nxt := qEqPairs qb ((xs.zip ys).take (idx + 1))
      have hZipLen : (xs.zip ys).length = n := by simp [hxsL, hysL]
      have hTakeSucc : (xs.zip ys).take (idx + 1) =
          (xs.zip ys).take idx ++ [(xi, yi)] := by
        rw [List.take_succ_eq_append_getElem (by rw [hZipLen]; exact hidx)]
        simp [xi, yi, List.getElem_zip]
      have hNxtEq : nxt = let r := cur; let (b1, w) := qBuildGateMask r.1 xi yi 9;
          (b1, r.2 ++ [w]) := by dsimp only [nxt, cur]; rw [hTakeSucc, qEqPairs_snoc]
      have hCurStats := qEqPairs_stats qb ((xs.zip ys).take idx)
      have hTakeLen : ((xs.zip ys).take idx).length = idx := by
        rw [List.length_take, hZipLen];
        omega
      have hxiP := hxa.2.2 idx (by rw [hxsL]; exact hidx)
      have hyiP := hya.2.2 idx (by rw [hysL]; exact hidx)
      have hMul536 : idx * 536 + 536 ≤ n * 536 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 536 hidx
      have hMul536N : n * 536 ≤ n * 1049 := Nat.mul_le_mul_left n (by decide)
      have hLdX : MiniStateOk lib
          (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 7)) : MiniExpr 11).compile 0)
            (setLocalProg 0 8))
          cfg dataBits witBits
          (fun s => eqsPtr + n ≤ s.mem.length ∧ St idx wx0 wy0 w0 (n + 50 + idx * 536) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
            (∀ j (hj : j < idx), s.mem.getD (eqsPtr + j) 0 =
              cur.2[j]'(by rw [hCurStats.1, hTakeLen]; exact hj)))
          (fun s => eqsPtr + n ≤ s.mem.length ∧ St idx xi wy0 w0 (n + 80 + idx * 536) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
            (∀ j (hj : j < idx), s.mem.getD (eqsPtr + j) 0 =
              cur.2[j]'(by rw [hCurStats.1, hTakeLen]; exact hj))) 15 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 8) (e := .load (.bin .add (.var 3) (.var 7)))
            (envOf := readEnv fp 11) (Δ := n + 50 + idx * 536)
            (fun s ⟨_, hfL, _, hxaL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
              have hExp : n + 50 + idx * 536 + 34 ≤ n * 1050 + 450 := by omega
              have hmc : (MiniExpr.load (.bin .add (.var 3) (.var 7)) : MiniExpr 11).memCost =
                  20 := rfl
              exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial, by
                dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, qbEqVecEnv]
                have := hxaL.2.1; rw [← hxsL] at hidx; omega⟩, by
                dsimp only [MiniExpr.eval, miniBinEval, qbEqVecEnv]
                have := hxaL.1; rw [← hxsL] at hidx; omega, hxiP.1⟩, by omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hf' hfr => by
              have hxp := hxaL.2.2 idx (by rw [hxsL]; exact hidx)
              have hev : (MiniExpr.load (.bin .add (.var 3) (.var 7)) : MiniExpr 11).eval cfg
                  witBits s.mem (readEnv fp 11 s) = xi := by
                rw [miniFrameOk_readEnv_eq hfL.1]; exact hxp.2.1
              have hupd : Function.update
                  (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr idx wx0 wy0 w0) 8 xi =
                  qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr idx xi wy0 w0 := by
                funext j; fin_cases j <;> rfl
              rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
              have hmc : (MiniExpr.load (.bin .add (.var 3) (.var 7)) : MiniExpr 11).memCost =
                  20 := rfl
              refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL,
                arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL, fun j hj => by
                have hg := hfr.2 (eqsPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj⟩))
      have hLdY : MiniStateOk lib
          (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 11).compile 0)
            (setLocalProg 0 9))
          cfg dataBits witBits
          (fun s => eqsPtr + n ≤ s.mem.length ∧ St idx xi wy0 w0 (n + 80 + idx * 536) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
            (∀ j (hj : j < idx), s.mem.getD (eqsPtr + j) 0 =
              cur.2[j]'(by rw [hCurStats.1, hTakeLen]; exact hj)))
          (fun s => eqsPtr + n ≤ s.mem.length ∧ St idx xi yi w0 (n + 110 + idx * 536) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
            (∀ j (hj : j < idx), s.mem.getD (eqsPtr + j) 0 =
              cur.2[j]'(by rw [hCurStats.1, hTakeLen]; exact hj))) 15 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 9) (e := .load (.bin .add (.var 4) (.var 7)))
            (envOf := readEnv fp 11) (Δ := n + 80 + idx * 536)
            (fun s ⟨_, hfL, _, _, hyaL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
              have hExp : n + 80 + idx * 536 + 34 ≤ n * 1050 + 450 := by omega
              have hmc : (MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 11).memCost =
                  20 := rfl
              exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial, by
                dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, qbEqVecEnv]
                have := hyaL.2.1; rw [← hysL] at hidx; omega⟩, by
                dsimp only [MiniExpr.eval, miniBinEval, qbEqVecEnv]
                have := hyaL.1; rw [← hysL] at hidx; omega, hyiP.1⟩, by omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hf' hfr => by
              have hyp := hyaL.2.2 idx (by rw [hysL]; exact hidx)
              have hev : (MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 11).eval cfg
                  witBits s.mem (readEnv fp 11 s) = yi := by
                rw [miniFrameOk_readEnv_eq hfL.1]; exact hyp.2.1
              have hupd : Function.update
                  (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr idx xi wy0 w0) 9 yi =
                  qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr idx xi yi w0 := by
                funext j; fin_cases j <;> rfl
              rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
              have hmc : (MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 11).memCost =
                  20 := rfl
              refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL,
                arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL, fun j hj => by
                have hg := hfr.2 (eqsPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj⟩))
      let wNew := (qBuildGateMask cur.1 xi yi 9).2
      have hCG : MiniStateOk lib
          (seqMini (compileArgs 0 [.var 0, .var 1, .var 2, .var 8, .var 9, .const 9])
            (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 10)))
          cfg dataBits witBits
          (fun s => eqsPtr + n ≤ s.mem.length ∧ St idx xi yi w0 (n + 110 + idx * 536) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
            (∀ j (hj : j < idx), s.mem.getD (eqsPtr + j) 0 =
              cur.2[j]'(by rw [hCurStats.1, hTakeLen]; exact hj)))
          (fun s => eqsPtr + n ≤ s.mem.length ∧ St idx xi yi wNew (n + 520 + idx * 536) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
            (∀ j (hj : j < idx), s.mem.getD (eqsPtr + j) 0 =
              cur.2[j]'(by rw [hCurStats.1, hTakeLen]; exact hj))) 220 :=
        qb_callGate hGate (iOut := 10) (bReg := 0) (gReg := 1) (mReg := 2) (w1E := .var 8)
          (w2E := .var 9) (maskE := .const 9) (envOf := readEnv fp 11) (Δ := n + 110 + idx * 536)
          (by decide) (by decide)
          (fun s ⟨_, hfL, hbmL, _⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
            dsimp only [qbEqVecEnv]
            have hExp : n + 110 + idx * 536 + 420 ≤ n * 1050 + 450 := by
              linarith only [hMul536, hMul536N]
            have h1 : cur.1.gates.length = qb.gates.length + idx := by
              dsimp only [cur]; rw [hCurStats.2.1, hTakeLen]
            have h2 : cur.1.nextWire = qb.nextWire + idx := by
              dsimp only [cur]; rw [hCurStats.2.2, hTakeLen]
            have hNG : cur.1.gates.length + 1 ≤ maxGates := by rw [h1]; omega
            have hNW : cur.1.nextWire + 1 < 2 ^ cfg.W := by rw [h2]; omega
            exact ⟨cur.1, hfL, trivial, trivial, lt_of_lt_of_le (by decide) h32W, hxiP.2.2,
              hyiP.2.2, by dsimp only [MiniExpr.eval]; decide, hbmL, hNG, hNW, hBM_mut' Mut' hSM,
              by linarith only [hml, hs0Max, hExp]⟩)
          (fun s s' qb1 ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hbm1 hf' hfr hbm' => by
            rw [miniFrameOk_readEnv_eq hfL.1] at hbm1 hf' hbm' hfr
            rw [show n + 110 + idx * 536 + 410 = n + 520 + idx * 536 by omega] at hf'
            have hEq := builderMemOk_unique hbm1 hbmL; subst qb1
            have hNxt1 : (qBuildGateMask cur.1 xi yi 9).1 = nxt.1 := by rw [hNxtEq]
            dsimp only [qbEqVecEnv, MiniExpr.eval] at hbm' hfr
            change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
              (qBuildGateMask cur.1 xi yi 9).1 at hbm'
            rw [hNxt1] at hbm'
            have hNw : cur.1.nextWire = wNew := by simp [wNew, qBuildGateMask, qBuildGate]
            rw [hNw] at hf'
            have hupd : Function.update
                (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr idx xi yi w0) 10 wNew =
                qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr idx xi yi wNew := by
              funext j; fin_cases j <;> rfl
            rw [hupd] at hf'
            refine ⟨le_trans hlS hfr.1, hf', hbm',
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact hxsD j (by rw [← hxsL]; exact hj) hb
                · have := hxsOrig.1; omega) hxaL,
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact hysD j (by rw [← hysL]; exact hj) hb
                · have := hysOrig.1; omega) hyaL,
              fun j hj => by
                have hnf : ¬ (BuilderMut bPtr gatesPtr maxGates (eqsPtr + j) ∨
                    (fp ≤ eqsPtr + j ∧ eqsPtr + j < fp + 11)) := by
                  rintro (hb | hf_)
                  · have := builderMemOk_mut_lt hqb0 hb; omega
                  · omega
                have hg := hfr.2 (eqsPtr + j) (by omega) hnf (hm0 j (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj⟩)
      have hSt : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 11).compile 0)
            (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits
          (fun s => eqsPtr + n ≤ s.mem.length ∧ St idx xi yi wNew (n + 520 + idx * 536) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
            (∀ j (hj : j < idx), s.mem.getD (eqsPtr + j) 0 =
              cur.2[j]'(by rw [hCurStats.1, hTakeLen]; exact hj)))
          (fun s => eqsPtr + n ≤ s.mem.length ∧ St idx xi yi wNew (n + 546 + idx * 536) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
            (∀ j (hj : j < idx + 1), s.mem.getD (eqsPtr + j) 0 =
              nxt.2[j]'(by
                rw [hNxtEq, List.length_append, List.length_singleton, hCurStats.1, hTakeLen]
                exact hj))) 14 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_store_le (addrE := .bin .add (.var 6) (.var 7)) (valE := .var 10)
            (envOf := readEnv fp 11) (Δ := n + 520 + idx * 536)
            (fun s ⟨hlS, hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
              have hExp : n + 520 + idx * 536 + 18 + 8 + 12 ≤ n * 1050 + 450 := by
                linarith only [hMul536, hMul536N]
              have hm1 : (MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 11).memCost = 18 := rfl
              have hm2 : (MiniExpr.var 10 : MiniExpr 11).memCost = 8 := rfl
              have hSlt : s.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
              exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, trivial, by
                dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, qbEqVecEnv]; omega⟩,
                trivial, by omega,
                by dsimp only [MiniExpr.eval, miniBinEval, qbEqVecEnv]; exact (hm0 idx hidx).1,
                by dsimp only [MiniExpr.eval, miniBinEval, qbEqVecEnv]; omega,
                Or.inr (by dsimp only [MiniExpr.eval, miniBinEval, qbEqVecEnv]; omega),
                by dsimp only [MiniExpr.eval, miniBinEval, qbEqVecEnv]; omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hf' hle _ hpres hval' => by
              have hevA : (MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 11).eval cfg witBits
                  s.mem (readEnv fp 11 s) = eqsPtr + idx := by
                rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hevV : (MiniExpr.var 10 : MiniExpr 11).eval cfg witBits s.mem
                  (readEnv fp 11 s) = wNew := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              rw [miniFrameOk_readEnv_eq hfL.1] at hf'
              rw [hevA] at hpres hval'
              rw [hevV] at hval'
              have hm1 : (MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 11).memCost = 18 := rfl
              have hm2 : (MiniExpr.var 10 : MiniExpr 11).memCost = 8 := rfl
              have hBM' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates nxt.1 := by
                rcases hbmL with ⟨b1, b2, bm0, bm1, g1, g2, gm, dj, gl, nw, gn, gg, gs⟩
                have hnoB : ∀ a, BuilderMut bPtr gatesPtr maxGates a → a ≠ eqsPtr + idx := by
                  intro a ha heq; subst heq
                  have := builderMemOk_mut_lt hqb0 ha; omega
                have hEqAt : ∀ a, a < s.mem.length → BuilderMut bPtr gatesPtr maxGates a →
                    a ≠ cfg.M → s'.mem.getD a 0 = s.mem.getD a 0 := fun a ha hba hne => by
                  rw [List.getD_eq_getElem?_getD, hpres a ha (hnoB a hba) hne,
                    ← List.getD_eq_getElem?_getD]
                refine ⟨le_trans b1 hle, b2, bm0, bm1, le_trans g1 hle, g2, gm, dj, gl,
                  nw, by rw [hEqAt _ (by omega) (Or.inl (by omega)) bm0, gn],
                  by rw [hEqAt _ (by omega) (Or.inl (by omega)) bm1, gg], fun j hj => ?_⟩
                have g := gs j hj
                refine ⟨?_, ?_, ?_, g.2.2.2.1, g.2.2.2.2⟩
                · rw [hEqAt _ (by omega) (Or.inr (by omega)) (gm _ (by omega))]; exact g.1
                · rw [hEqAt _ (by omega) (Or.inr (by omega)) (gm _ (by omega))]; exact g.2.1
                · rw [hEqAt _ (by omega) (Or.inr (by omega)) (gm _ (by omega))]; exact g.2.2.1
              have hArrPres : ∀ {ptr arr}, ArrOk cfg s.mem ptr arr →
                  (∀ j, j < arr.length → ptr + j < s0.mem.length) → ArrOk cfg s'.mem ptr arr := by
                intro ptr arr ha hlt0
                refine ⟨le_trans ha.1 hle, ha.2.1, fun j hj => ?_⟩
                have h1 := ha.2.2 j hj
                have hne : ptr + j ≠ eqsPtr + idx := by have := hlt0 j hj; omega
                have hg := hpres (ptr + j) (by have := ha.1; omega) hne h1.1
                exact ⟨h1.1, (by
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                  exact h1.2.1), h1.2.2⟩
              refine ⟨le_trans hlS hle, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                hBM', hArrPres hxaL (fun j hj => by have := hxsOrig.1; omega),
                hArrPres hyaL (fun j hj => by have := hysOrig.1; omega), fun j hj => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
              · have hjNxt : j < nxt.2.length := by
                  rw [hNxtEq, List.length_append, List.length_singleton, hCurStats.1, hTakeLen]
                  exact hj
                have hget : nxt.2[j]'hjNxt =
                    cur.2[j]'(by rw [hCurStats.1, hTakeLen]; exact hlt) := by
                  simp only [hNxtEq] at hjNxt ⊢
                  exact List.getElem_append_left (by rw [hCurStats.1, hTakeLen]; exact hlt)
                rw [hget]
                have hg := hpres (eqsPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hlt
              · have hiNxt : j < nxt.2.length := by
                  rw [hNxtEq, List.length_append, List.length_singleton, hCurStats.1, hTakeLen]
                  exact hj
                have hget : nxt.2[j]'hiNxt = wNew := by
                  simp only [hNxtEq] at hiNxt ⊢
                  rw [List.getElem_append_right
                    (by rw [hCurStats.1, hTakeLen, heq] : cur.2.length ≤ j)]
                  have h2 : j - cur.2.length = 0 := by rw [hCurStats.1, hTakeLen, heq, Nat.sub_self]
                  simp only [h2, List.getElem_singleton]; rfl
                rw [hget, heq]; exact getElem?_some_getD hval'))
      have hInc : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).compile 0)
            (setLocalProg 0 7))
          cfg dataBits witBits
          (fun s => eqsPtr + n ≤ s.mem.length ∧ St idx xi yi wNew (n + 546 + idx * 536) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates nxt.1 ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
            (∀ j (hj : j < idx + 1), s.mem.getD (eqsPtr + j) 0 =
              nxt.2[j]'(by
                rw [hNxtEq, List.length_append, List.length_singleton, hCurStats.1, hTakeLen]
                exact hj)))
          (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 7) (e := .bin .add (.var 7) (.const 1))
            (envOf := readEnv fp 11) (Δ := n + 546 + idx * 536)
            (fun s ⟨_, hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
              have hExp : n + 546 + idx * 536 + 26 ≤ n * 1050 + 450 := by omega
              have hmc : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).memCost = 12 := rfl
              have hSlt : s.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
              have hidxW : idx < 2 ^ cfg.W := by omega
              exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, h1W, by
                dsimp only [MiniBinSafe, MiniExpr.eval, qbEqVecEnv]; omega⟩, by omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hf' hfr => by
              have hev : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).eval cfg witBits
                  s.mem (readEnv fp 11 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hupd : Function.update
                  (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr idx xi yi wNew)
                  7 (idx + 1) =
                  qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr (idx + 1) xi yi wNew :=
                by funext j; fin_cases j <;> rfl
              rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
              have hmc : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).memCost = 12 := rfl
              have hExp : n + 546 + idx * 536 + 12 + 10 = n + 32 + (idx + 1) * 536 := by ring
              have hVarS' : Var s' = n - (idx + 1) := by
                have hg := hf'.1.2.2.2 ⟨7, by decide⟩
                simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
              refine ⟨⟨idx + 1, xi, yi, wNew, hidx, le_trans hlS hfr.1,
                ⟨hf'.1, hf'.2.1, by have hml := hf'.2.2; rw [hmc, hExp] at hml; exact hml⟩, hm0,
                builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL,
                arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL, fun j hj => by
                have hg := hfr.2 (eqsPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj⟩, by rw [hVarS', hVarSc]; omega⟩))
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_seq hLdX (miniStateOk_seq hLdY (miniStateOk_seq hCG
          (miniStateOk_seq hSt hInc))))) he' hc' hrel' hlen' hpc'
        ⟨hlenS, hf, hbm, hxa, hya, hpref⟩ hcont'
    have hLoop : MiniStateOk lib (whileMini (qbEqVecCond.compile 0)
        (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 7)) : MiniExpr 11).compile 0)
            (setLocalProg 0 8))
          (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 7)) :
                MiniExpr 11).compile 0) (setLocalProg 0 9))
            (seqMini (seqMini (compileArgs 0
                  ([.var 0, .var 1, .var 2, .var 8, .var 9, .const 9] : List (MiniExpr 11)))
                (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 10)))
              (seqMini (seqMini ((MiniExpr.bin .add (.var 6) (.var 7) :
                    MiniExpr 11).compile 0) (seqMini ((MiniExpr.var 10 :
                    MiniExpr 11).compile 1) [⟨.store, 0⟩]))
                (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 11).compile 0)
                  (setLocalProg 0 7)))))))
        cfg dataBits witBits LoopInv LoopPost ((n + 1) * 300) :=
      have hTs : 9 + 280 + 2 ≤ 300 := by decide
      miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
        (fun s _ => by
          have hcT : qbEqVecCond.timeCost = 9 := rfl
          have hSub : Var s ≤ n := Nat.sub_le _ _
          rw [hcT]; exact Nat.mul_le_mul (Nat.add_le_add_right hSub 1) hTs)
        (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 11) qbEqVecCond 280
          vs cs
          (fun s hi => by
            rcases hi with ⟨idx, _, _, _, hle, _, hf, _, _, _, _, _⟩
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
            have hcM : qbEqVecCond.memCost = 18 := rfl
            have hMul : idx * 536 ≤ n * 536 := Nat.mul_le_mul_right 536 hle
            have hMulN : n * 536 ≤ n * 1049 := Nat.mul_le_mul_left n (by decide)
            have hExp : n + 32 + idx * 536 + 18 + 12 ≤ n * 1050 + 500 := by omega
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
          hBodyOk
          (fun s s1 ⟨idx, wx0, wy0, w0, hle, hlenS, hf, hm0, hbm, _, _, hpr⟩ hfr _ hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hEq : idx = n := by
              change (if idx < n then 1 else 0) = 0 at hev0
              by_contra hne; rw [if_pos (by omega)] at hev0; omega
            subst idx
            have hTake : (xs.zip ys).take n = xs.zip ys := by
              rw [show n = (xs.zip ys).length by simp [hxsL, hysL], List.take_length]
            have hStats := qEqPairs_stats qb (xs.zip ys)
            have hcM : qbEqVecCond.memCost = 18 := rfl
            have hlenS1 : eqsPtr + n ≤ s1.mem.length := le_trans hlenS hfr.1
            have hS1W : s1.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
              have := hf.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
              have hMulN : n * 536 ≤ n * 1049 := Nat.mul_le_mul_left n (by decide)
              have hExp : n + 32 + n * 536 + 18 ≤ n * 1050 + 500 := by omega
              omega) cfg.hMaxW
            refine ⟨wx0, wy0, w0, hlenS1,
              ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩, ?_, ?_⟩
            · rw [← hTake]; exact builderMemOk_frameFalse hfr hbm
            · have hEqL : (qEqPairs qb (xs.zip ys)).2.length = n := by
                rw [hStats.1]; simp [hxsL, hysL]
              refine ⟨by rw [hEqL]; exact hlenS1, by rw [hEqL]; exact by omega, fun j hj => ?_⟩
              rw [hEqL] at hj
              have hm := memFrame_false_range_getD hfr
                (fun u hu => ⟨by omega, (hm0 u hu).2⟩) j hj
              have hgetJ : s1.mem.getD (eqsPtr + j) 0 = (qEqPairs qb (xs.zip ys)).2[j]'(by
                  rw [hEqL]; exact hj) := by
                rw [hm.2.2]; simpa only [hTake] using hpr j hj
              have hnwL : (qEqPairs qb (xs.zip ys)).2[j]'(by rw [hEqL]; exact hj) <
                  2 ^ cfg.W := by
                have h1 := qEqPairs_elems_lt qb (xs.zip ys) j (by rw [hEqL]; exact hj)
                simp [hxsL, hysL] at h1; omega
              exact ⟨(hm0 j hj).2, hgetJ, hnwL⟩)
          (fun s s1 ⟨idx, wx0, wy0, w0, hle, hlenS, hf, hm0, hbm, hxa, hya, hpr⟩
              hfr _ hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hLt : idx < n := by
              change (if idx < n then 1 else 0) ≠ 0 at hevnz
              by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
            have hcM : qbEqVecCond.memCost = 18 := rfl
            have hVs : Var s = n - idx := by
              have hg := hf.1.2.2.2 ⟨7, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            have hVs1 : Var s1 = n - idx := by
              have hg := hfs.2.2.2 ⟨7, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            refine ⟨⟨idx, wx0, wy0, w0, hLt, le_trans hlenS hfr.1,
              ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩, hm0,
              builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hxa, arrOk_frameFalse hfr hya,
              fun j hj => ?_⟩, by omega⟩
            have hm := memFrame_false_range_getD hfr
              (fun u hu => ⟨by omega, (hm0 u hu).2⟩) j (by omega)
            rw [hm.2.2]; exact hpr j hj)
          (fun _ s' _ hi => by
            rcases hi with ⟨idx', _, _, _, hle', _, hf', _, _, _, _, _⟩
            have := hf'.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
            have hMul : idx' * 536 ≤ n * 536 := Nat.mul_le_mul_right 536 hle'
            have hMulN : n * 536 ≤ n * 1049 := Nat.mul_le_mul_left n (by decide)
            have hExp : n + 32 + idx' * 536 + 4 ≤ n * 1050 + 500 := by omega
            exact ⟨hf'.1.1.hLen, by omega⟩)
          (fun _ p ⟨idx, a, b, c, hlt, hl, hf, hm0, hbm, hxa, hya, hpr⟩ =>
            ⟨idx, a, b, c, hlt, hl, mutFrameInv_with_pc p hf, hm0, hbm, hxa, hya, hpr⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨idx, a, b, c, hle, hl, hf, hm0, hbm, hxa, hya, hpr⟩ =>
            ⟨idx, a, b, c, hle, hl, mutFrameInv_with_pc p hf, hm0, hbm, hxa, hya, hpr⟩)
          (fun _ p ⟨a, b, c, hl, hf, hbm, hxa⟩ => ⟨a, b, c, hl, mutFrameInv_with_pc p hf, hbm, hxa⟩)
          (fun _ hbp => by
            rcases hbp with ⟨idx, _, _, _, hlt, _, hf, _, _, _, _, _⟩
            have hg := hf.1.2.2.2 ⟨7, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
            exact Nat.sub_pos_of_lt hlt))
    let cur1 := qEqPairs qb (xs.zip ys)
    let resP := qBuildEqVec qb xs ys
    have hResPEq : resP = qFoldListPure cur1.1 cur1.2 8 1 := by
      dsimp only [resP, qBuildEqVec, cur1, qEqPairs]; exact qFoldListPure_and _ _
    have hCF : MiniStateOk lib
        (seqMini (compileArgs 0
            ([.var 0, .var 1, .var 2, .var 6, .var 5, .const 8, .const 1] : List (MiniExpr 11)))
          (seqMini [⟨.call, qbFoldOff⟩] (setLocalProg 0 10)))
        cfg dataBits witBits LoopPost
        (fun s => ∃ wx wy, St n wx wy resP.2 (n * 1037 + 430) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1) (n * 280 + 430) := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨wx0, wy0, w0, hlS, hf, hbm, hea⟩ hcont'
      have hStats := qEqPairs_stats qb (xs.zip ys)
      have hZipLen : (xs.zip ys).length = n := by simp [hxsL, hysL]
      exact qb_callFold hFold (iOut := 10) (bReg := 0) (gReg := 1) (mReg := 2)
        (wsE := .var 6) (lenE := .var 5) (maskE := .const 8) (initE := .const 1)
        (P := fun s => St n wx0 wy0 w0 (n + 50 + n * 536) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur1.1 ∧
          ArrOk cfg s.mem eqsPtr cur1.2)
        (Q := fun s => ∃ wx wy, St n wx wy resP.2 (n * 1037 + 430) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
        (envOf := readEnv fp 11) (Δ := n + 50 + n * 536) (maxLen := n)
        (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
        (fun s ⟨hfL, hbmL, heaL⟩ => by
          rw [miniFrameOk_readEnv_eq hfL.1]
          dsimp only [MiniExpr.eval, qbEqVecEnv, MiniExpr.safe]
          have hml := hfL.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
          have hMulN : n * 536 ≤ n * 549 := Nat.mul_le_mul_left n (by decide)
          have hExp : n + 50 + n * 536 + n * 500 + 390 ≤ n * 1050 + 500 := by
            linarith only [hMulN]
          exact ⟨cur1.1, cur1.2, hfL, trivial, trivial, lt_of_lt_of_le (by decide) h32W, h1W,
            le_rfl, (by decide), h1W, (by rw [hStats.1, hZipLen]), heaL,
            fun j hj hb => by have := hMutB _ (hmut0 _ hb); omega, hbmL,
            (by rw [hStats.2.1, hZipLen]; linarith only [hngLt]),
            (by rw [hStats.2.2, hZipLen]; linarith only [hnwW]),
            hBM_mut' Mut' hSM, by linarith only [hml, hs0Max, hExp]⟩)
        (fun s s' qb1 ws1 ⟨hfL, hbmL, heaL⟩ hwl1 hwa1 hbm1 hf' _ hbm' => by
          rw [miniFrameOk_readEnv_eq hfL.1] at hwl1 hwa1 hbm1 hf' hbm'
          dsimp only [MiniExpr.eval, qbEqVecEnv] at hwl1 hwa1 hbm1 hf' hbm'
          have hEq := builderMemOk_unique hbm1 hbmL
          have hwsL : ws1 = cur1.2 := List.ext_getElem
            (hwl1.trans (by rw [hStats.1, hZipLen])) fun j hj1 hj2 =>
              (hwa1.2.2 j hj1).2.1.symm.trans (heaL.2.2 j hj2).2.1
          subst hEq hwsL
          have hResPEq' := hResPEq
          dsimp only [qFoldListPure] at hResPEq'
          have hupd : Function.update
              (qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr n wx0 wy0 w0) 10
              (List.foldl (fun (acc : QCircuitBuilder × ℕ) w =>
                qBuildGateMask acc.1 acc.2 w 8) (cur1.1, 1) cur1.2).2 =
              qbEqVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqsPtr n wx0 wy0 resP.2 := by
            rw [← hResPEq']; funext j; fin_cases j <;> rfl
          rw [hupd] at hf'; rw [← hResPEq'] at hbm'
          exact ⟨wx0, wy0, ⟨hf'.1, hf'.2.1, by linarith only [hf'.2.2]⟩, hbm'⟩)
        he' hc' hrel' hlen' hpc' ⟨hf, hbm, hea⟩ hcont'
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 0) freeFrameProg)
        cfg dataBits witBits
        (fun s => ∃ wx wy, St n wx wy resP.2 (n * 1037 + 430) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 11)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBEqVecPost cfg orig.mem argsL s'.mem res) 6 := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨wx0, wy0, hlp⟩ hcont'
      have hR : MiniStateOk lib
          (seqMini ((MiniExpr.var 10 : MiniExpr 11).compile 0) freeFrameProg)
          cfg dataBits witBits
          (fun s => St n wx0 wy0 resP.2 (n * 1037 + 430) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
          (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
            MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 11)) s0 s' ∧
            s'.mem.length ≤
              s0.mem.length + (n * 1037 + 430) + (MiniExpr.var 10 : MiniExpr 11).memCost + 4 ∧
            QBEqVecPost cfg orig.mem argsL s'.mem res) 6 :=
        mutStateOk_returnExpr_shrink (lib := lib) hSM hMutB
        (P := fun s => St n wx0 wy0 resP.2 (n * 1037 + 430) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
        (e := (.var 10 : MiniExpr 11)) (envOf := readEnv fp 11) (Δ := n * 1037 + 430)
        (PostMem := fun _ a m' r' => QBEqVecPost cfg orig.mem a m' r') (args := argsL)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hml := hf.2.2; dsimp only [qbEqVecBodyMem] at hs0Max
          have hmc : (MiniExpr.var 10 : MiniExpr 11).memCost = 8 := rfl
          have hMulN : n * 1037 ≤ n * 1050 := Nat.mul_le_mul_left n (by decide)
          have hExp : n * 1037 + 430 + 8 + 12 ≤ n * 1050 + 500 := by linarith only [hMulN]
          exact ⟨hf, trivial, by linarith only [hml, hs0Max, hmc, hExp]⟩)
        (fun s s' ⟨hf, hbm⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 10 : MiniExpr 11).eval cfg witBits s.mem (readEnv fp 11 s) =
              resP.2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, resP.2, rfl, rfl,
            fun qb1 xs1 ys1 hxl hyl hxa hya hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          have hxsEq : xs1 = xs := List.ext_getElem (hxl.trans hxsL.symm) fun j hj1 hj2 =>
            (hxa.2.2 j hj1).2.1.symm.trans (hxsOrig.2.2 j hj2).2.1
          have hysEq : ys1 = ys := List.ext_getElem (hyl.trans hysL.symm) fun j hj1 hj2 =>
            (hya.2.2 j hj1).2.1.symm.trans (hysOrig.2.2 j hj2).2.1
          subst hqbEq hxsEq hysEq
          exact ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
      refine miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
        (by decide) hR he' hc' hrel' hlen' hpc' hlp hcont'
      have hmc : (MiniExpr.var 10 : MiniExpr 11).memCost = 8 := rfl
      have hMulN : n * 1037 ≤ n * 1050 := Nat.mul_le_mul_left n (by decide)
      have hExp : n * 1037 + 430 + 8 + 4 ≤ n * 1050 + 500 := by linarith only [hMulN]
      have hBM : bodyMem argsL = n * 1050 + 500 := rfl
      exact ⟨res, hok, hfr, by rw [hBM]; linarith only [hml, hmc, hExp], hpost⟩
    intro code_ hxt_
    refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_seq hSIdx (miniStateOk_seq
        (miniStateOk_mono (fun _ ⟨hl, hf, hm0, hbm, hxa, hya⟩ => ⟨0, 0, 0, 0, Nat.zero_le _, hl,
          by simpa [qEqPairs] using hf, hm0, by simpa [qEqPairs] using hbm, hxa, hya,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩) (fun _ h => h) le_rfl hLoop)
        (miniStateOk_seq hCF hRet))) hxt_
    linarith only
  refine (miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
    (miniStateOk_seq hAl (fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨eqsPtr, Mut', hSM, hO, hL, hf', hm0, hbm, hxa, hya⟩ hcont' =>
      (hAfterAlloc eqsPtr Mut' hSM hO) he' hc' hrel' hlen' hpc'
        ⟨hL, hf', fun j hj => ⟨(hm0 j hj).1, (hm0 j hj).2.1⟩, hbm, hxa, hya⟩ hcont')))
    hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hxs0, hmsEq ▸ hys0⟩ hcont
  try dsimp only [bodyTime, qbEqVecBodyTime, argsL, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  linarith only

theorem qb_callEqVec {lib : List MiniInstr} {qbGateOff qbFoldOff qbEqVecOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hEq : MiniMutSubSpec (qbEqVecCode qbGateOff qbFoldOff) lib qbEqVecOff cfg dataBits witBits
      builderMutOf (QBEqVecPre cfg) (QBEqVecPost cfg)
      (fun a => qbEqVecMem (a.getD 5 0)) (fun a => qbEqVecTime (a.getD 5 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {xsE ysE nE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxLen : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg, xsE, ysE, nE] ≤ 48)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg, xsE, ysE, nE] ≤ 24)
    (hP : ∀ s, P s → ∃ qb xs ys,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let ysPtr := ysE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      xsE.safe cfg witBits s.mem env ∧ ysE.safe cfg witBits s.mem env ∧
      nE.safe cfg witBits s.mem env ∧
      n ≤ maxLen ∧ xs.length = n ∧ ys.length = n ∧
      ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (ysPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 2 * n ≤ maxGates ∧ qb.nextWire + 2 * n < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxLen * 1050 + 670 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb xs ys, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let ysPtr := ysE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      xs.length = n → ys.length = n →
      ArrOk cfg s.mem xsPtr xs → ArrOk cfg s.mem ysPtr ys →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildEqVec qb xs ys
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + maxLen * 1050 + 660) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg, xsE, ysE, nE])
        (seqMini [⟨.call, qbEqVecOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxLen * 600 + 870) := by
  let argEs : List (MiniExpr K) := [.var bReg, .var gReg, .var mReg, xsE, ysE, nE]
  have hAM : argsMemCost argEs ≤ 48 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 24 := hArgsTime
  have hTm : argsTimeCost argEs + (maxLen * 600 + 838) + 7 ≤ maxLen * 600 + 870 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hEq (fun _ _ _ hfr => qbEqVecPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbEqVecPre_callPush) (fun _ _ _ _ _ h01 _ => qbEqVecPost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbEqVecPost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxLen * 1050 + 600) (maxTime := maxLen * 600 + 838)
    (fun s hs => by
      obtain ⟨qb, xs, ys, hf, hxs, hys, hns, hle, hxl, hyl, hxa, hya, hxd, hyd, hqb, hng, hnw,
        hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            ysE.eval cfg witBits s.mem (envOf s), nE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hxs, hys, hns]
      refine ⟨hf, hSafe, fun a ha => ?_,
        ⟨_, _, _, _, _, _, qb, xs, ys, hEv, hxl, hyl, hxa, hya, hxd, hyd, hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbEqVecMem, qbEqVecBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbEqVecTime, qbEqVecBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbEqVecMem, qbEqVecBodyMem] at hmm ⊢; nlinarith⟩
      dsimp only [builderMutOf] at ha; rw [hEv] at ha; exact hmut a (by simpa using ha))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, xs, ys, _, _, _, _, _, hxl, hyl, hxa, hya, _, _, hqb, _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, xP, yP, n', rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            ysE.eval cfg witBits s.mem (envOf s), nE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5⟩
      subst e0 e1 e2 e3 e4 e5 hr
      have hres := hfn qb xs ys hxl hyl hxa hya hqb
      have hWOutEq : (qBuildEqVec qb xs ys).2 = rv := hres.1.symm
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut (qBuildEqVec qb xs ys).2) vs cs
          (Δ + maxLen * 1050 + 660) s' := by
        have hml := hf'.2.2
        rw [hWOutEq]; exact ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb xs ys hs hxl hyl hxa hya hqb hf'' hfr' hres.2))) hxt_

/-- Compare wire vector `xs` against big-endian constant `val` (`qBuildEqConstBE qb xs val`).
Args: `[bPtr, gatesPtr, maxGates, xsPtr, n, val]`.
Locals (`K = 7`): `0..5: args, 6: tmp`. -/
def qbEqConstBEBody (qbConstBEOff qbEqVecOff : ℕ) : List MiniInstr :=
  let c1 := seqMini (compileArgs 0 ([.var 4, .var 5] : List (MiniExpr 7)))
    (seqMini [⟨.call, qbConstBEOff⟩] (setLocalProg 0 6))
  let c2 := seqMini
    (compileArgs 0 ([.var 0, .var 1, .var 2, .var 3, .var 6, .var 4] : List (MiniExpr 7)))
    (seqMini [⟨.call, qbEqVecOff⟩] (setLocalProg 0 6))
  let ret := seqMini ((MiniExpr.var 6 : MiniExpr 7).compile 0) freeFrameProg
  seqMini c1 (seqMini c2 ret)

def qbEqConstBECode (qbConstBEOff qbEqVecOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 7) (qbEqConstBEBody qbConstBEOff qbEqVecOff)
def qbEqConstBEBodyMem (n : ℕ) : ℕ := n * 1200 + 950
def qbEqConstBEBodyTime (n : ℕ) : ℕ := n * 700 + 1100
def qbEqConstBEMem (n : ℕ) : ℕ := 7 + 4 + 14 * 6 + qbEqConstBEBodyMem n
def qbEqConstBETime (n : ℕ) : ℕ := 2 + 6 * 6 + qbEqConstBEBodyTime n

def qbEqConstBEEnv (bPtr gatesPtr maxGates xsPtr n val tmp : ℕ) : Fin 7 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => xsPtr
  | ⟨4, _⟩ => n
  | ⟨5, _⟩ => val
  | ⟨6, _⟩ => tmp

def QBEqConstBEPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr n val qb xs,
    args = [bPtr, gatesPtr, maxGates, xsPtr, n, val] ∧
    val < 2 ^ cfg.W ∧ xs.length = n ∧ ArrOk cfg mem xsPtr xs ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 2 * n ≤ maxGates ∧ qb.nextWire + 2 * n < 2 ^ cfg.W

def QBEqConstBEPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr n val resW,
    args = [bPtr, gatesPtr, maxGates, xsPtr, n, val] ∧ res = [resW] ∧
    ∀ qb xs, xs.length = n → ArrOk cfg m0 xsPtr xs →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildEqConstBE qb xs val
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbEqConstBEPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBEqConstBEPre cfg m0.mem args) :
    QBEqConstBEPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, xP, n, v, qb, xs, ha, hv, hxl, hxa, hxd, hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, xP, n, v, qb, xs, ha, hv, hxl, arrOk_frameFalse hfr hxa, hxd,
    builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbEqConstBEPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBEqConstBEPre cfg m.mem args) :
    QBEqConstBEPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbEqConstBEPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbEqConstBEPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBEqConstBEPost cfg m1.mem args m2.mem res) :
    QBEqConstBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, n, v, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, xP, n, v, rW, ha, hr, fun qb xs hxl hxa hqb =>
    hfn qb xs hxl (arrOk_frameFalse h01 hxa) (builderMemOk_frameFalse h01 hqb)⟩

theorem qbEqConstBEPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBEqConstBEPost cfg m0.mem args m1.mem res) :
    QBEqConstBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, n, v, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, xP, n, v, rW, ha, hr, fun qb xs hxl hxa hqb => ?_⟩
  have h1 := hfn qb xs hxl hxa hqb
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbEqConstBE_execOk {lib : List MiniInstr} {qbConstBEOff qbGateOff qbFoldOff qbEqVecOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hConst : MiniSubSpec qbConstBECode lib qbConstBEOff cfg dataBits witBits
      (fun _ a => QBConstBEPre cfg a) (fun m0 a m' r' => QBConstBEPost cfg m0 m' a r')
      (fun a => qbConstBEMem (a.getD 0 0)) (fun a => qbConstBETime (a.getD 0 0)))
    (hEq : MiniMutSubSpec (qbEqVecCode qbGateOff qbFoldOff) lib qbEqVecOff cfg dataBits witBits
      builderMutOf (QBEqVecPre cfg) (QBEqVecPost cfg)
      (fun a => qbEqVecMem (a.getD 5 0)) (fun a => qbEqVecTime (a.getD 5 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbEqConstBECode qbConstBEOff qbEqVecOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBEqConstBEPre cfg s.mem args ∧
          s.mem.length + qbEqConstBEMem (args.getD 4 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbEqConstBEMem (args.getD 4 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBEqConstBEPost cfg s.mem args s'.mem res)
        (fun _ => qbEqConstBETime (args.getD 4 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbEqConstBEBodyMem (a.getD 4 0)
  let bodyTime : List ℕ → ℕ := fun a => qbEqConstBEBodyTime (a.getD 4 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 6) (K := 7)
    bodyMem bodyTime (MutOf := builderMutOf) (PreMem := QBEqConstBEPre cfg)
    (PostMem := QBEqConstBEPost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hOrigFp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, xsPtr, n, val, qb, xs, rfl, hvalW, hxsL,
    hxsOrig, hxsD, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hxs0 := arrOk_frameFalse hfrOrig hxsOrig
  have henv0 : (fun j : Fin 7 => ([bPtr, gatesPtr, maxGates, xsPtr, n, val] : List ℕ).getD j.1 0) =
      qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val 0 := by funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbEqConstBEBodyMem n ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, xsPtr, n, val]
  have hBM : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 7) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun a ha => ⟨hmut0 a ha, by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  let cvec := qBuildConstVecBE n val
  let resP := qBuildEqConstBE qb xs val
  have hResEq : resP = qBuildEqVec qb xs cvec := by
    dsimp only [resP, qBuildEqConstBE, cvec, qBuildConstVecBE]; rw [hxsL]
  have hC1 : MiniStateOk lib
      (seqMini (compileArgs 0 [.var 4, .var 5]) (seqMini [⟨.call,
        qbConstBEOff⟩] (setLocalProg 0 6)))
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 7 s0
          (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧ ArrOk cfg s.mem xsPtr xs)
      (fun s => ∃ csPtr, s0.mem.length ≤ csPtr ∧
        MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 7 s0
          (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val csPtr) vs cs (n * 100 + 265) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧ ArrOk cfg s.mem xsPtr xs ∧
        ArrOk cfg s.mem csPtr cvec) (n * 60 + 135) :=
    qb_callConstBE hConst (iOut := 6) (lenE := .var 4) (valE := .var 5)
      (envOf := readEnv fp 7) (Δ := 0) (maxLen := n) (by decide) (by decide)
      (fun s ⟨hf, _, hxa⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have := hf.2.2; dsimp only [qbEqConstBEBodyMem] at hs0Max
        dsimp only [MiniExpr.eval, qbEqConstBEEnv]
        have hml := hf.2.2
        exact ⟨hf, trivial, trivial, le_rfl, by have := hxa.2.1; omega, hvalW,
          by linarith only [hml, hs0Max]⟩)
      (fun s s' csPtr ⟨hf, hbm, hxa⟩ hf' hfr hsLe hca => by
        have hev4 : (MiniExpr.var 4 : MiniExpr 7).eval cfg witBits s.mem (readEnv fp 7 s) =
            n := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        have hev5 : (MiniExpr.var 5 : MiniExpr 7).eval cfg witBits s.mem (readEnv fp 7 s) =
            val := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hev4, hev5] at hca
        rw [miniFrameOk_readEnv_eq hf.1] at hf'
        have hupd : Function.update (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val 0) 6 csPtr =
            qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val csPtr := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have h0Add : 0 + n * 100 + 265 = n * 100 + 265 := by ring
        rw [h0Add] at hf'
        refine ⟨csPtr, le_trans hf.2.1.1 hsLe, hf',
          builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
          arrOk_frameDisj hfr (fun j hj h => absurd h.1 (Nat.not_le_of_gt
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj xsPtr)
              (Nat.le_trans hxsOrig.1 (Nat.le_trans (Nat.le_add_right _ 2)
                (le_of_eq hOrigFp)))))) hxa, hca⟩)
  have hC2 : MiniStateOk lib
      (seqMini (compileArgs 0
          ([.var 0, .var 1, .var 2, .var 3, .var 6, .var 4] : List (MiniExpr 7)))
        (seqMini [⟨.call, qbEqVecOff⟩] (setLocalProg 0 6)))
      cfg dataBits witBits
      (fun s => ∃ csPtr, s0.mem.length ≤ csPtr ∧
        MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 7 s0
          (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val csPtr) vs cs (n * 100 + 265) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧ ArrOk cfg s.mem xsPtr xs ∧
        ArrOk cfg s.mem csPtr cvec)
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 7 s0
          (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val resP.2) vs cs
          (n * 1150 + 925) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1) (n * 600 + 870) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨csPtr, hcs0, hms'⟩ hcont'
    exact qb_callEqVec hEq (iOut := 6) (bReg := 0) (gReg := 1) (mReg := 2)
      (xsE := .var 3) (ysE := .var 6) (nE := .var 4)
      (P := fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 7 s0
          (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val csPtr) vs cs
          (n * 100 + 265) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧ ArrOk cfg s.mem xsPtr xs ∧
        ArrOk cfg s.mem csPtr cvec)
      (Q := fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 7 s0
          (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val resP.2) vs cs
          (n * 1150 + 925) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
      (envOf := readEnv fp 7)
      (Δ := n * 100 + 265) (maxLen := n)
      (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
      (fun s ⟨hf, hbm, hxa, hca⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        dsimp only [MiniExpr.eval, qbEqConstBEEnv]
        have hml := hf.2.2; dsimp only [qbEqConstBEBodyMem] at hs0Max
        have hExp : n * 100 + 265 + n * 1050 + 670 ≤ n * 1200 + 950 := by linarith only
        exact ⟨qb, xs, cvec, hf, trivial, trivial, trivial, le_rfl, hxsL,
          (by simp [cvec, qBuildConstVecBE]), hxa, hca, hxsD,
          fun j hj hb => by have := (hBM _ hb).2.1; have := hMutB _ (hmut0 _ hb); omega,
          hbm, hngLt, hnwW, hBM, by linarith only [hml, hs0Max, hExp]⟩)
      (fun s s' qb1 xs1 ys1 ⟨hf, hbm, hxa, hca⟩ hxl1 hyl1 hxa1 hca1 hbm1 hf' _ hbm' => by
        rw [miniFrameOk_readEnv_eq hf.1] at hbm1 hf' hxa1 hca1 hxl1 hyl1 hbm'
        dsimp only [MiniExpr.eval, qbEqConstBEEnv] at hbm1 hf' hxa1 hca1 hxl1 hyl1 hbm'
        have hqbEq := builderMemOk_unique hbm1 hbm
        have hxsEq : xs1 = xs := List.ext_getElem (hxl1.trans hxsL.symm) fun j hj1 hj2 =>
          (hxa1.2.2 j hj1).2.1.symm.trans (hxa.2.2 j hj2).2.1
        have hcL : cvec.length = n := by simp [cvec, qBuildConstVecBE]
        have hysEq : ys1 = cvec := List.ext_getElem (hyl1.trans hcL.symm) fun j hj1 hj2 =>
          (hca1.2.2 j hj1).2.1.symm.trans (hca.2.2 j hj2).2.1
        subst qb1 xs1 ys1
        change MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 7 s0
          (Function.update (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val csPtr) 6
            (qBuildEqVec qb xs cvec).2) vs cs _ s' at hf'
        change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates (qBuildEqVec qb xs cvec).1 at hbm'
        have hupd : Function.update (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val csPtr) 6
            (qBuildEqVec qb xs cvec).2 =
            qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val resP.2 := by
          rw [← hResEq]; funext j; fin_cases j <;> rfl
        rw [hupd] at hf'; rw [← hResEq] at hbm'
        exact ⟨⟨hf'.1, hf'.2.1, by
          have hml := hf'.2.2
          have hMul : n * 100 + 265 + n * 1050 + 660 = n * 1150 + 925 := by ring
          rw [hMul] at hml; exact hml⟩, hbm'⟩)
      he' hc' hrel' hlen' hpc' hms' hcont'
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 6 : MiniExpr 7).compile 0) freeFrameProg)
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 7 s0
          (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val resP.2) vs cs
          (n * 1150 + 925) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 7)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBEqConstBEPost cfg orig.mem argsL s'.mem res) 6 := by
    have hR : MiniStateOk lib
        (seqMini ((MiniExpr.var 6 : MiniExpr 7).compile 0) freeFrameProg) cfg dataBits witBits
        (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 7 s0
            (qbEqConstBEEnv bPtr gatesPtr maxGates xsPtr n val resP.2) vs cs
            (n * 1150 + 925) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates resP.1)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 7)) s0 s' ∧
          s'.mem.length ≤
            s0.mem.length + (n * 1150 + 925) + (MiniExpr.var 6 : MiniExpr 7).memCost + 4 ∧
          QBEqConstBEPost cfg orig.mem argsL s'.mem res) 6 :=
      mutStateOk_returnExpr_shrink (lib := lib) (fun _ h => h) hMutB
        (e := (.var 6 : MiniExpr 7)) (envOf := readEnv fp 7) (Δ := n * 1150 + 925)
        (PostMem := fun _ a m' r' => QBEqConstBEPost cfg orig.mem a m' r') (args := argsL)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbEqConstBEBodyMem] at hs0Max
          have hmc : (MiniExpr.var 6 : MiniExpr 7).memCost = 8 := rfl
          have hExp : n * 1150 + 925 + 8 + 12 ≤ n * 1200 + 950 := by nlinarith
          exact ⟨hf, trivial, by omega⟩)
        (fun s s' ⟨hf, hbm⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 6 : MiniExpr 7).eval cfg witBits s.mem (readEnv fp 7 s) =
              resP.2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, xsPtr, n, val, resP.2, rfl, rfl,
            fun qb1 xs1 hxl hxa hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          have hxsEq : xs1 = xs := List.ext_getElem (hxl.trans hxsL.symm) fun j hj1 hj2 =>
            (hxa.2.2 j hj1).2.1.symm.trans (hxsOrig.2.2 j hj2).2.1
          subst hqbEq hxsEq
          exact ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
    intro code_ hxt_
    refine (miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
      le_rfl hR) hxt_
    have hmc : (MiniExpr.var 6 : MiniExpr 7).memCost = 8 := rfl
    have hBM : bodyMem argsL = qbEqConstBEBodyMem n := rfl
    rw [hmc] at hml
    exact ⟨res, hok, hfr, by
      rw [hBM]; dsimp only [qbEqConstBEBodyMem]
      have h1 : n * 1150 ≤ n * 1200 := Nat.mul_le_mul_left n (by decide)
      linarith only [hml, h1], hpost⟩
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [bodyTime, qbEqConstBEBodyTime, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]; nlinarith)
    (miniStateOk_seq hC1 (miniStateOk_seq hC2 hRet)))
    hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hxs0⟩ hcont

theorem qb_callEqConstBE {lib : List MiniInstr}
    {qbConstBEOff _qbGateOff _qbFoldOff qbEqVecOff qbEqConstBEOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hEqC : MiniMutSubSpec (qbEqConstBECode qbConstBEOff qbEqVecOff) lib qbEqConstBEOff
      cfg dataBits witBits builderMutOf (QBEqConstBEPre cfg) (QBEqConstBEPost cfg)
      (fun a => qbEqConstBEMem (a.getD 4 0)) (fun a => qbEqConstBETime (a.getD 4 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {xsE nE valE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxLen : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg, xsE, nE, valE] ≤ 48)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg, xsE, nE, valE] ≤ 24)
    (hP : ∀ s, P s → ∃ qb xs,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      let val := valE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      xsE.safe cfg witBits s.mem env ∧ nE.safe cfg witBits s.mem env ∧
      valE.safe cfg witBits s.mem env ∧
      n ≤ maxLen ∧ val < 2 ^ cfg.W ∧ xs.length = n ∧ ArrOk cfg s.mem xsPtr xs ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 2 * n ≤ maxGates ∧ qb.nextWire + 2 * n < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxLen * 1200 + 1130 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb xs, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let val := valE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      xs.length = n →
      ArrOk cfg s.mem xsPtr xs → BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildEqConstBE qb xs val
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + maxLen * 1200 + 1120) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg, xsE, nE, valE])
        (seqMini [⟨.call, qbEqConstBEOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxLen * 700 + 1170) := by
  let argEs : List (MiniExpr K) := [.var bReg, .var gReg, .var mReg, xsE, nE, valE]
  have hAM : argsMemCost argEs ≤ 48 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 24 := hArgsTime
  have hTm : argsTimeCost argEs + (maxLen * 700 + 1138) + 7 ≤ maxLen * 700 + 1170 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hEqC (fun _ _ _ hfr => qbEqConstBEPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbEqConstBEPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbEqConstBEPost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbEqConstBEPost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxLen * 1200 + 1060) (maxTime := maxLen * 700 + 1138)
    (fun s hs => by
      obtain ⟨qb, xs, hf, hxs, hns, hvs, hle, hvW, hxl, hxa, hxd, hqb, hng, hnw,
        hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            nE.eval cfg witBits s.mem (envOf s), valE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hxs, hns, hvs]
      refine ⟨hf, hSafe, fun a ha => ?_,
        ⟨_, _, _, _, _, _, qb, xs, hEv, hvW, hxl, hxa, hxd, hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbEqConstBEMem, qbEqConstBEBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbEqConstBETime, qbEqConstBEBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbEqConstBEMem, qbEqConstBEBodyMem] at hmm ⊢; nlinarith⟩
      dsimp only [builderMutOf] at ha; rw [hEv] at ha; exact hmut a (by simpa using ha))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, xs, _, _, _, _, _, _, hxl, hxa, _, hqb, _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, xP, n', v', rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            nE.eval cfg witBits s.mem (envOf s), valE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5⟩
      subst e0 e1 e2 e3 e4 e5 hr
      have hres := hfn qb xs hxl hxa hqb
      have hWOutEq :
          (qBuildEqConstBE qb xs (valE.eval cfg witBits s.mem (envOf s))).2 = rv := hres.1.symm
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut
            (qBuildEqConstBE qb xs (valE.eval cfg witBits s.mem (envOf s))).2) vs cs
          (Δ + maxLen * 1200 + 1120) s' := by
        have hml := hf'.2.2
        rw [hWOutEq]; exact ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb xs hs hxl hxa hqb hf'' hfr' hres.2))) hxt_

def qbLtStep (acc : QCircuitBuilder × ℕ × ℕ) (p : ℕ × ℕ) : QCircuitBuilder × ℕ × ℕ :=
  let (b1, nx) := qBuildGateMask acc.1 p.1 p.1 3
  let (b2, xLtY) := qBuildGateMask b1 nx p.2 8
  let (b3, addLt) := qBuildGateMask b2 acc.2.1 xLtY 8
  let (b4, lt') := qBuildGateMask b3 acc.2.2 addLt 14
  let (b5, xEqY) := qBuildGateMask b4 p.1 p.2 9
  let (b6, eq') := qBuildGateMask b5 acc.2.1 xEqY 8
  (b6, eq', lt')

theorem qbLtStep_eq (acc : QCircuitBuilder × ℕ × ℕ) (p : ℕ × ℕ) :
    qbLtStep acc p =
      let b0 := acc.1
      let eqSoFar := acc.2.1
      let ltSoFar := acc.2.2
      let (b1, nx) := qBuildNot b0 p.1
      let (b2, xLtY) := qBuildAnd b1 nx p.2
      let (b3, addLt) := qBuildAnd b2 eqSoFar xLtY
      let (b4, lt') := qBuildOr b3 ltSoFar addLt
      let (b5, xEqY) := qBuildEq b4 p.1 p.2
      let (b6, eq') := qBuildAnd b5 eqSoFar xEqY
      (b6, eq', lt') := by
  dsimp only [qbLtStep]
  rw [qBuildNot_eq_mask, qBuildAnd_eq_mask, qBuildAnd_eq_mask, qBuildOr_eq_mask,
    qBuildEq_eq_mask, qBuildAnd_eq_mask]

theorem qbLtVecBE_fold_eq (b : QCircuitBuilder) (xs ys : List ℕ) :
    qBuildLtVecBE b xs ys =
      let r := (xs.zip ys).foldl qbLtStep (b, 1, 0)
      (r.1, r.2.2) := by
  dsimp only [qBuildLtVecBE]
  have hf : (fun (acc : QCircuitBuilder × ℕ × ℕ) p =>
      let b0 := acc.1
      let eqSoFar := acc.2.1
      let ltSoFar := acc.2.2
      let (b1, nx) := qBuildNot b0 p.1
      let (b2, xLtY) := qBuildAnd b1 nx p.2
      let (b3, addLt) := qBuildAnd b2 eqSoFar xLtY
      let (b4, lt') := qBuildOr b3 ltSoFar addLt
      let (b5, xEqY) := qBuildEq b4 p.1 p.2
      let (b6, eq') := qBuildAnd b5 eqSoFar xEqY
      (b6, eq', lt')) = qbLtStep := by
    funext acc p; exact (qbLtStep_eq acc p).symm
  rw [hf]

theorem qbLtFold_stats (b : QCircuitBuilder) (ps : List (ℕ × ℕ)) :
    (ps.foldl qbLtStep (b, 1, 0)).1.gates.length = b.gates.length + 6 * ps.length ∧
    (ps.foldl qbLtStep (b, 1, 0)).1.nextWire = b.nextWire + 6 * ps.length ∧
    (ps.foldl qbLtStep (b, 1, 0)).2.1 < max 2 (b.nextWire + 6 * ps.length) ∧
    (ps.foldl qbLtStep (b, 1, 0)).2.2 < max 2 (b.nextWire + 6 * ps.length) := by
  induction ps using List.reverseRecOn with
  | nil => simp
  | append_singleton qs p ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [qbLtStep, qBuildGateMask, qBuildGate]
    simp only [List.length_append, List.length_singleton] at ih ⊢
    omega

/-- Big-endian `<` comparator `qBuildLtVecBE qb xs ys`.
Args: `[bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n]`.
Locals (`K = 14`): `0..5: args, 6: eqS, 7: ltS, 8: idx, 9: px, 10: py, 11: t1, 12: t2, 13: t3`. -/
def qbLtVecBECond : MiniExpr 14 := .bin .lt (.var 8) (.var 5)

def qbLtVecBECall (qbGateOff iOut : ℕ) (w1E w2E maskE : MiniExpr 14) : List MiniInstr :=
  seqMini (compileArgs 0 [.var 0, .var 1, .var 2, w1E, w2E, maskE])
    (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 iOut))

def qbLtVecBEBody (qbGateOff : ℕ) : List MiniInstr :=
  let sEq := seqMini ((MiniExpr.const 1 : MiniExpr 14).compile 0) (setLocalProg 0 6)
  let sLt := seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 7)
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 8)
  let ldX := seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 14).compile 0)
    (setLocalProg 0 9)
  let ldY := seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 8)) : MiniExpr 14).compile 0)
    (setLocalProg 0 10)
  let c1 := qbLtVecBECall qbGateOff 11 (.var 9) (.var 9) (.const 3)
  let c2 := qbLtVecBECall qbGateOff 11 (.var 11) (.var 10) (.const 8)
  let c3 := qbLtVecBECall qbGateOff 12 (.var 6) (.var 11) (.const 8)
  let c4 := qbLtVecBECall qbGateOff 7 (.var 7) (.var 12) (.const 14)
  let c5 := qbLtVecBECall qbGateOff 13 (.var 9) (.var 10) (.const 9)
  let c6 := qbLtVecBECall qbGateOff 6 (.var 6) (.var 13) (.const 8)
  let inc := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0)
    (setLocalProg 0 8)
  let step := seqMini ldX (seqMini ldY (seqMini c1 (seqMini c2 (seqMini c3
    (seqMini c4 (seqMini c5 (seqMini c6 inc)))))))
  let lp := whileMini (qbLtVecBECond.compile 0) step
  let ret := seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg
  seqMini sEq (seqMini sLt (seqMini sIdx (seqMini lp ret)))

def qbLtVecBECode (qbGateOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 14) (qbLtVecBEBody qbGateOff)
def qbLtVecBEBodyMem (n : ℕ) : ℕ := n * 2600 + 200
def qbLtVecBEBodyTime (n : ℕ) : ℕ := n * 1400 + 1450
def qbLtVecBEMem (n : ℕ) : ℕ := 14 + 4 + 14 * 6 + qbLtVecBEBodyMem n
def qbLtVecBETime (n : ℕ) : ℕ := 2 + 6 * 6 + qbLtVecBEBodyTime n

def qbLtVecBEEnv (bPtr gatesPtr maxGates xsPtr ysPtr n eqS ltS idx px py t1 t2 t3 : ℕ) :
    Fin 14 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => xsPtr
  | ⟨4, _⟩ => ysPtr
  | ⟨5, _⟩ => n
  | ⟨6, _⟩ => eqS
  | ⟨7, _⟩ => ltS
  | ⟨8, _⟩ => idx
  | ⟨9, _⟩ => px
  | ⟨10, _⟩ => py
  | ⟨11, _⟩ => t1
  | ⟨12, _⟩ => t2
  | ⟨13, _⟩ => t3

def QBLtVecBEPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr ysPtr n qb xs ys,
    args = [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n] ∧
    xs.length = n ∧ ys.length = n ∧ ArrOk cfg mem xsPtr xs ∧ ArrOk cfg mem ysPtr ys ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (ysPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 6 * n ≤ maxGates ∧ qb.nextWire + 6 * n < 2 ^ cfg.W

def QBLtVecBEPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr ysPtr n resW,
    args = [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n] ∧ res = [resW] ∧
    ∀ qb xs ys, xs.length = n → ys.length = n →
      ArrOk cfg m0 xsPtr xs → ArrOk cfg m0 ysPtr ys →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildLtVecBE qb xs ys
      resW = wOut ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbLtVecBEPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBLtVecBEPre cfg m0.mem args) :
    QBLtVecBEPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, qb, xs, ys, ha, hxL, hyL, hxa, hya, hxd, hyd, hqb,
    hng, hnw⟩
  exact ⟨bP, gP, mG, xP, yP, n, qb, xs, ys, ha, hxL, hyL, arrOk_frameFalse hfr hxa,
    arrOk_frameFalse hfr hya, hxd, hyd, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbLtVecBEPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBLtVecBEPre cfg m.mem args) :
    QBLtVecBEPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbLtVecBEPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbLtVecBEPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBLtVecBEPost cfg m1.mem args m2.mem res) :
    QBLtVecBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, rW, ha, hr, hfn⟩
  exact ⟨bP, gP, mG, xP, yP, n, rW, ha, hr, fun qb xs ys hxl hyl hxa hya hqb =>
    hfn qb xs ys hxl hyl (arrOk_frameFalse h01 hxa) (arrOk_frameFalse h01 hya)
      (builderMemOk_frameFalse h01 hqb)⟩

theorem qbLtVecBEPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBLtVecBEPost cfg m0.mem args m1.mem res) :
    QBLtVecBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, rW, ha, hr, hfn⟩
  refine ⟨bP, gP, mG, xP, yP, n, rW, ha, hr, fun qb xs ys hxl hyl hxa hya hqb => ?_⟩
  have h1 := hfn qb xs ys hxl hyl hxa hya hqb
  refine ⟨h1.1, builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbLtVecBE_execOk {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbLtVecBECode qbGateOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBLtVecBEPre cfg s.mem args ∧
          s.mem.length + qbLtVecBEMem (args.getD 5 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbLtVecBEMem (args.getD 5 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBLtVecBEPost cfg s.mem args s'.mem res)
        (fun _ => qbLtVecBETime (args.getD 5 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbLtVecBEBodyMem (a.getD 5 0)
  let bodyTime : List ℕ → ℕ := fun a => qbLtVecBEBodyTime (a.getD 5 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 6) (K := 14)
    bodyMem bodyTime (MutOf := builderMutOf) (PreMem := QBLtVecBEPre cfg)
    (PostMem := QBLtVecBEPost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hOrigFp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, qb, xs, ys, rfl, hxsL, hysL,
    hxsOrig, hysOrig, hxsD, hysD, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hxs0 := arrOk_frameFalse hfrOrig hxsOrig
  have hys0 := arrOk_frameFalse hfrOrig hysOrig
  have henv0 : (fun j : Fin 14 =>
      ([bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n] : List ℕ).getD j.1 0) =
      qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbLtVecBEBodyMem n ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h2W : 2 ≤ 2 ^ cfg.W := le_trans (by decide) h32W
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n]
  have hBM : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 14) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun a ha => ⟨hmut0 a ha, by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  let St := fun eqS ltS idx px py t1 t2 t3 Δ s =>
    MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 14 s0
      (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqS ltS idx px py t1 t2 t3) vs cs Δ s
  have hSEq : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 14).compile 0) (setLocalProg 0 6))
      cfg dataBits witBits
      (fun s => St 0 0 0 0 0 0 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
      (fun s => St 1 0 0 0 0 0 0 0 12 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 6 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 6) (e := (.const 1 : MiniExpr 14)) (envOf := readEnv fp 14)
        (Δ := 0)
        (fun s ⟨hf, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
          have hmc : (MiniExpr.const 1 : MiniExpr 14).memCost = 2 := rfl
          exact ⟨hf, h1W, by omega⟩)
        (fun s s' ⟨hf, hbm, hxa, hya⟩ hf' hfr => by
          have hev : (MiniExpr.const 1 : MiniExpr 14).eval cfg witBits s.mem
              (readEnv fp 14 s) = 1 := rfl
          have hupd : Function.update
              (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0 0 0 0 0) 6 1 =
              qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n 1 0 0 0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf', builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
            arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa,
            arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya⟩))
  have hSLt : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 7))
      cfg dataBits witBits
      (fun s => St 1 0 0 0 0 0 0 0 12 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
      (fun s => St 1 0 0 0 0 0 0 0 24 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 6 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 7) (e := (.const 0 : MiniExpr 14)) (envOf := readEnv fp 14)
        (Δ := 12)
        (fun s ⟨hf, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
          have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost = 2 := rfl
          exact ⟨hf, Nat.two_pow_pos cfg.W, by omega⟩)
        (fun s s' ⟨hf, hbm, hxa, hya⟩ hf' hfr => by
          have hev : (MiniExpr.const 0 : MiniExpr 14).eval cfg witBits s.mem
              (readEnv fp 14 s) = 0 := rfl
          have hupd : Function.update
              (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n 1 0 0 0 0 0 0 0) 7 0 =
              qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n 1 0 0 0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf', builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
            arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa,
            arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya⟩))
  have hSIdx : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 8))
      cfg dataBits witBits
      (fun s => St 1 0 0 0 0 0 0 0 24 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
      (fun s => St 1 0 0 0 0 0 0 0 36 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 6 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_setVar (i := 8) (e := (.const 0 : MiniExpr 14)) (envOf := readEnv fp 14)
        (Δ := 24)
        (fun s ⟨hf, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
          have hmc : (MiniExpr.const 0 : MiniExpr 14).memCost = 2 := rfl
          exact ⟨hf, Nat.two_pow_pos cfg.W, by omega⟩)
        (fun s s' ⟨hf, hbm, hxa, hya⟩ hf' hfr => by
          have hev : (MiniExpr.const 0 : MiniExpr 14).eval cfg witBits s.mem
              (readEnv fp 14 s) = 0 := rfl
          have hupd : Function.update
              (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n 1 0 0 0 0 0 0 0) 8 0 =
              qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n 1 0 0 0 0 0 0 0 := by
            funext j; fin_cases j <;> rfl
          rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
          exact ⟨hf', builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbm,
            arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa,
            arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya⟩))
  let LoopInv : MiniState → Prop := fun s =>
    ∃ idx px py t1 t2 t3, idx ≤ n ∧
      let cur := ((xs.zip ys).take idx).foldl qbLtStep (qb, 1, 0)
      St cur.2.1 cur.2.2 idx px py t1 t2 t3 (36 + idx * 2560) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
      ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys
  let BodyPre : MiniState → Prop := fun s =>
    ∃ idx px py t1 t2 t3, idx < n ∧
      let cur := ((xs.zip ys).take idx).foldl qbLtStep (qb, 1, 0)
      St cur.2.1 cur.2.2 idx px py t1 t2 t3 (54 + idx * 2560) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
      ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys
  let LoopPost : MiniState → Prop := fun s =>
    ∃ px py t1 t2 t3,
      let cur := (xs.zip ys).foldl qbLtStep (qb, 1, 0)
      St cur.2.1 cur.2.2 n px py t1 t2 t3 (54 + n * 2560) s ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1
  let Var : MiniState → ℕ := fun s => n - s.mem.getD (fp + 8) 0
  let stepProg :=
    seqMini (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 14).compile 0)
        (setLocalProg 0 9))
      (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 8)) : MiniExpr 14).compile 0)
          (setLocalProg 0 10))
        (seqMini (qbLtVecBECall qbGateOff 11 (.var 9) (.var 9) (.const 3))
          (seqMini (qbLtVecBECall qbGateOff 11 (.var 11) (.var 10) (.const 8))
            (seqMini (qbLtVecBECall qbGateOff 12 (.var 6) (.var 11) (.const 8))
              (seqMini (qbLtVecBECall qbGateOff 7 (.var 7) (.var 12) (.const 14))
                (seqMini (qbLtVecBECall qbGateOff 13 (.var 9) (.var 10) (.const 9))
                  (seqMini (qbLtVecBECall qbGateOff 6 (.var 6) (.var 13) (.const 8))
                    (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0)
                      (setLocalProg 0 8)))))))))
  have hBodyOk : MiniExecBlockOk lib stepProg cfg dataBits witBits
      BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => 1361) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx, px0, py0, t10, t20, t30, hidx,
      hf, hbm, hxa, hya⟩ hcont'
    have hVarSc : Var ms' = n - idx := by
      have hg := hf.1.2.2.2 ⟨8, by decide⟩
      simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
    let xi := xs[idx]'(by rw [hxsL]; exact hidx)
    let yi := ys[idx]'(by rw [hysL]; exact hidx)
    let cur := ((xs.zip ys).take idx).foldl qbLtStep (qb, 1, 0)
    let nxt := ((xs.zip ys).take (idx + 1)).foldl qbLtStep (qb, 1, 0)
    have hZipLen : (xs.zip ys).length = n := by simp [hxsL, hysL]
    have hTakeLen : ((xs.zip ys).take idx).length = idx := by rw [List.length_take, hZipLen]; omega
    have hCurStats := qbLtFold_stats qb ((xs.zip ys).take idx)
    have hGlEq : cur.1.gates.length = qb.gates.length + 6 * idx := by
      have h := hCurStats.1; rw [hTakeLen] at h; exact h
    have hNwEq : cur.1.nextWire = qb.nextWire + 6 * idx := by
      have h := hCurStats.2.1; rw [hTakeLen] at h; exact h
    have hNW : cur.1.nextWire + 6 < 2 ^ cfg.W := by rw [hNwEq]; omega
    have hGL : cur.1.gates.length + 6 ≤ maxGates := by rw [hGlEq]; omega
    have hTakeSucc : (xs.zip ys).take (idx + 1) =
        (xs.zip ys).take idx ++ [(xi, yi)] := by
      rw [List.take_succ_eq_append_getElem (by rw [hZipLen]; exact hidx)]
      simp [xi, yi, List.getElem_zip]
    have hNxtEq : nxt = qbLtStep cur (xi, yi) := by
      dsimp only [nxt, cur]; rw [hTakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let p1 := qBuildGateMask cur.1 xi xi 3
    let p2 := qBuildGateMask p1.1 p1.2 yi 8
    let p3 := qBuildGateMask p2.1 cur.2.1 p2.2 8
    let p4 := qBuildGateMask p3.1 cur.2.2 p3.2 14
    let p5 := qBuildGateMask p4.1 xi yi 9
    let p6 := qBuildGateMask p5.1 cur.2.1 p5.2 8
    have hP6 : p6.1 = nxt.1 ∧ p6.2 = nxt.2.1 ∧ p4.2 = nxt.2.2 := by
      rw [hNxtEq]; simp [qbLtStep, p1, p2, p3, p4, p5, p6]
    have hxiP := hxa.2.2 idx (by rw [hxsL]; exact hidx)
    have hyiP := hya.2.2 idx (by rw [hysL]; exact hidx)
    have hCurLtW : cur.2.1 < 2 ^ cfg.W ∧ cur.2.2 < 2 ^ cfg.W := by
      have hc21 := hCurStats.2.2.1; have hc22 := hCurStats.2.2.2
      rw [hTakeLen] at hc21 hc22
      have : max 2 (qb.nextWire + 6 * idx) ≤ 2 ^ cfg.W := by omega
      exact ⟨lt_of_lt_of_le hc21 this, lt_of_lt_of_le hc22 this⟩
    have hP1W : p1.2 < 2 ^ cfg.W ∧ p1.1.gates.length = cur.1.gates.length + 1 ∧
        p1.1.nextWire = cur.1.nextWire + 1 := by
      dsimp only [p1, qBuildGateMask, qBuildGate]
      exact ⟨lt_trans (Nat.lt_add_of_pos_right (by decide)) hNW, by simp, rfl⟩
    have hP2W : p2.2 < 2 ^ cfg.W ∧ p2.1.gates.length = cur.1.gates.length + 2 ∧
        p2.1.nextWire = cur.1.nextWire + 2 := by
      dsimp only [p2, qBuildGateMask, qBuildGate]
      refine ⟨lt_of_lt_of_le (by rw [hP1W.2.2]; omega) (Nat.le_of_lt hNW),
        by simp [hP1W.2.1], by rw [hP1W.2.2]⟩
    have hP3W : p3.2 < 2 ^ cfg.W ∧ p3.1.gates.length = cur.1.gates.length + 3 ∧
        p3.1.nextWire = cur.1.nextWire + 3 := by
      dsimp only [p3, qBuildGateMask, qBuildGate]
      refine ⟨lt_of_lt_of_le (by rw [hP2W.2.2]; omega) (Nat.le_of_lt hNW),
        by simp [hP2W.2.1], by rw [hP2W.2.2]⟩
    have hP4W : p4.2 < 2 ^ cfg.W ∧ p4.1.gates.length = cur.1.gates.length + 4 ∧
        p4.1.nextWire = cur.1.nextWire + 4 := by
      dsimp only [p4, qBuildGateMask, qBuildGate]
      refine ⟨lt_of_lt_of_le (by rw [hP3W.2.2]; omega) (Nat.le_of_lt hNW),
        by simp [hP3W.2.1], by rw [hP3W.2.2]⟩
    have hP5W : p5.2 < 2 ^ cfg.W ∧ p5.1.gates.length = cur.1.gates.length + 5 ∧
        p5.1.nextWire = cur.1.nextWire + 5 := by
      dsimp only [p5, qBuildGateMask, qBuildGate]
      refine ⟨lt_of_lt_of_le (by rw [hP4W.2.2]; omega) (Nat.le_of_lt hNW),
        by simp [hP4W.2.1], by rw [hP4W.2.2]⟩
    have hMulStep : idx * 2560 + 2560 ≤ n * 2560 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 2560 hidx
    have hMulN2600 : n * 2560 ≤ n * 2600 := Nat.mul_le_mul_left n (by decide)
    have hLdX : MiniStateOk lib
        (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 14).compile 0)
          (setLocalProg 0 9))
        cfg dataBits witBits
        (fun s => St cur.2.1 cur.2.2 idx px0 py0 t10 t20 t30 (54 + idx * 2560) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s => St cur.2.1 cur.2.2 idx xi py0 t10 t20 t30 (84 + idx * 2560) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 15 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 9) (e := .load (.bin .add (.var 3) (.var 8)))
          (envOf := readEnv fp 14) (Δ := 54 + idx * 2560)
          (fun s ⟨hfL, _, hxaL, _⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
            have hExp : 54 + idx * 2560 + 34 ≤ n * 2600 + 200 := by omega
            have hmc : (MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 14).memCost =
                20 := rfl
            exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial, by
              dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, qbLtVecBEEnv]
              have := hxaL.2.1; rw [← hxsL] at hidx; omega⟩, by
              dsimp only [MiniExpr.eval, miniBinEval, qbLtVecBEEnv]
              have := hxaL.1; rw [← hxsL] at hidx; omega, hxiP.1⟩, by omega⟩)
          (fun s s' ⟨hfL, hbmL, hxaL, hyaL⟩ hf' hfr => by
            have hxp := hxaL.2.2 idx (by rw [hxsL]; exact hidx)
            have hev : (MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 14).eval cfg
                witBits s.mem (readEnv fp 14 s) = xi := by
              rw [miniFrameOk_readEnv_eq hfL.1]; exact hxp.2.1
            have hupd : Function.update (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                cur.2.1 cur.2.2 idx px0 py0 t10 t20 t30) 9 xi =
                qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                  cur.2.1 cur.2.2 idx xi py0 t10 t20 t30 := by funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
            have hmc : (MiniExpr.load (.bin .add (.var 3) (.var 8)) : MiniExpr 14).memCost =
                20 := rfl
            exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmL,
              arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
              arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL⟩))
    have hLdY : MiniStateOk lib
        (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 8)) : MiniExpr 14).compile 0)
          (setLocalProg 0 10))
        cfg dataBits witBits
        (fun s => St cur.2.1 cur.2.2 idx xi py0 t10 t20 t30 (84 + idx * 2560) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s => St cur.2.1 cur.2.2 idx xi yi t10 t20 t30 (114 + idx * 2560) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 15 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 10) (e := .load (.bin .add (.var 4) (.var 8)))
          (envOf := readEnv fp 14) (Δ := 84 + idx * 2560)
          (fun s ⟨hfL, _, _, hyaL⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
            have hExp : 84 + idx * 2560 + 34 ≤ n * 2600 + 200 := by omega
            have hmc : (MiniExpr.load (.bin .add (.var 4) (.var 8)) : MiniExpr 14).memCost =
                20 := rfl
            exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial, by
              dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, qbLtVecBEEnv]
              have := hyaL.2.1; rw [← hysL] at hidx; omega⟩, by
              dsimp only [MiniExpr.eval, miniBinEval, qbLtVecBEEnv]
              have := hyaL.1; rw [← hysL] at hidx; omega, hyiP.1⟩, by omega⟩)
          (fun s s' ⟨hfL, hbmL, hxaL, hyaL⟩ hf' hfr => by
            have hyp := hyaL.2.2 idx (by rw [hysL]; exact hidx)
            have hev : (MiniExpr.load (.bin .add (.var 4) (.var 8)) : MiniExpr 14).eval cfg
                witBits s.mem (readEnv fp 14 s) = yi := by
              rw [miniFrameOk_readEnv_eq hfL.1]; exact hyp.2.1
            have hupd : Function.update (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                cur.2.1 cur.2.2 idx xi py0 t10 t20 t30) 10 yi =
                qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                  cur.2.1 cur.2.2 idx xi yi t10 t20 t30 := by funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
            have hmc : (MiniExpr.load (.bin .add (.var 4) (.var 8)) : MiniExpr 14).memCost =
                20 := rfl
            exact ⟨⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
              builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmL,
              arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
              arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL⟩))
    have mkGStep : ∀ (iOut w1R w2R : Fin 14) (maskV : ℕ)
        (qbA qbB : QCircuitBuilder) (wOut : ℕ)
        (eqS0 ltS0 t1a t2a t3a eqS1 ltS1 t1b t2b t3b Δ0 Δ1 : ℕ),
        (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqS0 ltS0 idx xi yi t1a t2a t3a) w1R <
          2 ^ cfg.W →
        (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqS0 ltS0 idx xi yi t1a t2a t3a) w2R <
          2 ^ cfg.W →
        maskV < 16 → qbA.gates.length + 1 ≤ maxGates → qbA.nextWire + 1 < 2 ^ cfg.W →
        Δ0 + 420 ≤ n * 2600 + 200 → Δ1 = Δ0 + 410 →
        qBuildGateMask qbA
          ((qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqS0 ltS0 idx xi yi t1a t2a t3a) w1R)
          ((qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqS0 ltS0 idx xi yi t1a t2a t3a) w2R)
          maskV = (qbB, wOut) →
        Function.update
          (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqS0 ltS0 idx xi yi t1a t2a t3a)
          iOut wOut =
          qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqS1 ltS1 idx xi yi t1b t2b t3b →
        MiniStateOk lib (qbLtVecBECall qbGateOff iOut.1 (.var w1R) (.var w2R) (.const maskV))
          cfg dataBits witBits
          (fun s => St eqS0 ltS0 idx xi yi t1a t2a t3a Δ0 s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qbA ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
          (fun s => St eqS1 ltS1 idx xi yi t1b t2b t3b Δ1 s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qbB ∧
            ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 220 := by
      intro iOut w1R w2R maskV qbA qbB wOut eqS0 ltS0 t1a t2a t3a eqS1 ltS1 t1b t2b t3b Δ0 Δ1
        hw1W hw2W hmsk hng hnw hBud hΔ hRes hUpd
      subst hΔ
      exact qb_callGate hGate (iOut := iOut) (bReg := 0) (gReg := 1) (mReg := 2)
        (w1E := .var w1R) (w2E := .var w2R) (maskE := .const maskV)
        (envOf := readEnv fp 14) (Δ := Δ0)
        (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
        (fun s ⟨hfL, hbmL, _⟩ => by
          rw [miniFrameOk_readEnv_eq hfL.1]
          have := hfL.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
          refine ⟨qbA, hfL, trivial, trivial, lt_of_lt_of_le hmsk (by omega), ?_, ?_, hmsk, hbmL,
            hng, hnw, hBM, by omega⟩
          · exact hw1W
          · exact hw2W)
        (fun s s' qb1 ⟨hfL, hbmL, hxaL, hyaL⟩ hbm1 hf' hfr hbm' => by
          rw [miniFrameOk_readEnv_eq hfL.1] at hbm1 hf' hbm' hfr
          dsimp only [qbLtVecBEEnv] at hfr
          have hEq := builderMemOk_unique hbm1 hbmL; subst qb1
          have hNw : qbA.nextWire = wOut := by
            have h2 := congrArg Prod.snd hRes
            simp only [qBuildGateMask, qBuildGate] at h2; exact h2
          rw [hNw] at hf'
          change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
            (qBuildGateMask qbA ((qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqS0 ltS0 idx
              xi yi t1a t2a t3a) w1R) ((qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n eqS0
              ltS0 idx xi yi t1a t2a t3a) w2R) maskV).1 at hbm'
          rw [hRes] at hbm'
          rw [hUpd] at hf'
          exact ⟨hf', hbm',
            arrOk_frameDisj hfr (fun j hj => by
              rintro (hb | hf_)
              · exact hxsD j (by rw [← hxsL]; exact hj) hb
              · have := hxsOrig.1; omega) hxaL,
            arrOk_frameDisj hfr (fun j hj => by
              rintro (hb | hf_)
              · exact hysD j (by rw [← hysL]; exact hj) hb
              · have := hysOrig.1; omega) hyaL⟩)
    have hC1 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkGStep 11 9 9 3 cur.1 p1.1 p1.2
      cur.2.1 cur.2.2 t10 t20 t30 cur.2.1 cur.2.2 p1.2 t20 t30
      (114 + idx * 2560) (524 + idx * 2560)
      hxiP.2.2 hxiP.2.2 (by decide) (by rw [hCurStats.1, hTakeLen]; omega)
      (by rw [hCurStats.2.1, hTakeLen]; omega) (by omega) (by ring) rfl
      (by funext j; fin_cases j <;> rfl)
    have hC2 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkGStep 11 11 10 8 p1.1 p2.1 p2.2
      cur.2.1 cur.2.2 p1.2 t20 t30 cur.2.1 cur.2.2 p2.2 t20 t30
      (524 + idx * 2560) (934 + idx * 2560)
      hP1W.1 hyiP.2.2 (by decide) (by rw [hP1W.2.1, hCurStats.1, hTakeLen]; omega)
      (by rw [hP1W.2.2, hCurStats.2.1, hTakeLen]; omega) (by omega) (by ring) rfl
      (by funext j; fin_cases j <;> rfl)
    have hC3 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkGStep 12 6 11 8 p2.1 p3.1 p3.2
      cur.2.1 cur.2.2 p2.2 t20 t30 cur.2.1 cur.2.2 p2.2 p3.2 t30
      (934 + idx * 2560) (1344 + idx * 2560)
      hCurLtW.1 hP2W.1 (by decide) (by rw [hP2W.2.1, hCurStats.1, hTakeLen]; omega)
      (by rw [hP2W.2.2, hCurStats.2.1, hTakeLen]; omega) (by omega) (by ring) rfl
      (by funext j; fin_cases j <;> rfl)
    have hC4 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkGStep 7 7 12 14 p3.1 p4.1 p4.2
      cur.2.1 cur.2.2 p2.2 p3.2 t30 cur.2.1 p4.2 p2.2 p3.2 t30
      (1344 + idx * 2560) (1754 + idx * 2560)
      hCurLtW.2 hP3W.1 (by decide) (by rw [hP3W.2.1, hCurStats.1, hTakeLen]; omega)
      (by rw [hP3W.2.2, hCurStats.2.1, hTakeLen]; omega) (by omega) (by ring) rfl
      (by funext j; fin_cases j <;> rfl)
    have hC5 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkGStep 13 9 10 9 p4.1 p5.1 p5.2
      cur.2.1 p4.2 p2.2 p3.2 t30 cur.2.1 p4.2 p2.2 p3.2 p5.2
      (1754 + idx * 2560) (2164 + idx * 2560)
      hxiP.2.2 hyiP.2.2 (by decide) (by rw [hP4W.2.1, hCurStats.1, hTakeLen]; omega)
      (by rw [hP4W.2.2, hCurStats.2.1, hTakeLen]; omega) (by omega) (by ring) rfl
      (by funext j; fin_cases j <;> rfl)
    have hC6 : MiniStateOk _ _ _ _ _ _ _ _ :=
      mkGStep 6 6 13 8 p5.1 p6.1 p6.2
      cur.2.1 p4.2 p2.2 p3.2 p5.2 p6.2 p4.2 p2.2 p3.2 p5.2
      (2164 + idx * 2560) (2574 + idx * 2560)
      hCurLtW.1 hP5W.1 (by decide) (by rw [hP5W.2.1, hCurStats.1, hTakeLen]; omega)
      (by rw [hP5W.2.2, hCurStats.2.1, hTakeLen]; omega) (by omega) (by ring) rfl
      (by funext j; fin_cases j <;> rfl)
    have hInc : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).compile 0)
          (setLocalProg 0 8))
        cfg dataBits witBits
        (fun s => St p6.2 p4.2 idx xi yi p2.2 p3.2 p5.2 (2574 + idx * 2560) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates p6.1 ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 8) (e := .bin .add (.var 8) (.const 1))
          (envOf := readEnv fp 14) (Δ := 2574 + idx * 2560)
          (fun s ⟨hfL, _, hxaL, _⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have hml := hfL.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
            have hExp : 2574 + idx * 2560 + 26 ≤ n * 2600 + 200 := by omega
            have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).memCost = 12 := rfl
            have hidxW : idx < 2 ^ cfg.W := by have := hxaL.2.1; omega
            exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, qbLtVecBEEnv]; omega⟩, by omega⟩)
          (fun s s' ⟨hfL, hbmL, hxaL, hyaL⟩ hf' hfr => by
            have hev : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).eval cfg witBits
                s.mem (readEnv fp 14 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
            have hupd : Function.update (qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                p6.2 p4.2 idx xi yi p2.2 p3.2 p5.2) 8 (idx + 1) =
                qbLtVecBEEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                  nxt.2.1 nxt.2.2 (idx + 1) xi yi p2.2 p3.2 p5.2 := by
              rw [hP6.2.1, hP6.2.2]; funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
            have hmc : (MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 14).memCost = 12 := rfl
            have hExp : 2574 + idx * 2560 + 12 + 10 = 36 + (idx + 1) * 2560 := by ring
            have hVarS' : Var s' = n - (idx + 1) := by
              have hg := hf'.1.2.2.2 ⟨8, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            refine ⟨⟨idx + 1, xi, yi, p2.2, p3.2, p5.2, hidx,
              ⟨hf'.1, hf'.2.1, by have hml := hf'.2.2; rw [hmc] at hml; rw [← hExp]; exact hml⟩,
              by rw [← hP6.1]; exact builderMemOk_frameDisj hfr (fun a ha => (hBM a ha).2.1) hbmL,
              arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
              arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL⟩,
              by rw [hVarS', hVarSc]; omega⟩))
    exact (miniStateOk_seq hLdX (miniStateOk_seq hLdY (miniStateOk_seq hC1
      (miniStateOk_seq hC2 (miniStateOk_seq hC3 (miniStateOk_seq hC4
        (miniStateOk_seq hC5 (miniStateOk_seq hC6 hInc))))))))
      he' hc' hrel' hlen' hpc' ⟨hf, hbm, hxa, hya⟩ hcont'
  have hLoop : MiniStateOk lib (whileMini (qbLtVecBECond.compile 0) stepProg)
      cfg dataBits witBits LoopInv LoopPost ((n + 1) * 1375) :=
    have hTs : 9 + 1361 + 2 ≤ 1375 := by decide
    miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
      (fun s _ => by
        have hcT : qbLtVecBECond.timeCost = 9 := rfl
        have hSub : Var s ≤ n := Nat.sub_le _ _
        rw [hcT]; exact Nat.mul_le_mul (Nat.add_le_add_right hSub 1) hTs)
      (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 14) qbLtVecBECond 1361
        vs cs
        (fun s hi => by
          rcases hi with ⟨idx, _, _, _, _, _, hle, hf, _, _, _⟩
          rw [miniFrameOk_readEnv_eq hf.1]
          have hml := hf.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
          have hcM : qbLtVecBECond.memCost = 18 := rfl
          have hMul : idx * 2560 ≤ n * 2560 := Nat.mul_le_mul_right 2560 hle
          have hMulN : n * 2560 ≤ n * 2600 := Nat.mul_le_mul_left n (by decide)
          have hExp : 36 + idx * 2560 + 18 + 12 ≤ n * 2600 + 200 := by omega
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
        hBodyOk
        (fun s s1 ⟨idx, a, b0, c, d, e, hle, hf, hbm, _, _⟩ hfr _ hfs hev0 => by
          rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
          have hEq : idx = n := by
            change (if idx < n then 1 else 0) = 0 at hev0
            by_contra hne; rw [if_pos (by omega)] at hev0; omega
          subst idx
          have hTake : (xs.zip ys).take n = xs.zip ys := by
            rw [show n = (xs.zip ys).length by simp [hxsL, hysL], List.take_length]
          have hcM : qbLtVecBECond.memCost = 18 := rfl
          refine ⟨a, b0, c, d, e, ?_, ?_⟩
          · rw [← hTake]
            exact ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, (by have := hf.2.2; omega)⟩
          · rw [← hTake]; exact builderMemOk_frameFalse hfr hbm)
        (fun s s1 ⟨idx, a, b0, c, d, e, hle, hf, hbm, hxa, hya⟩ hfr _ hfs hevnz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
          have hLt : idx < n := by
            change (if idx < n then 1 else 0) ≠ 0 at hevnz
            by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
          have hcM : qbLtVecBECond.memCost = 18 := rfl
          have hVs : Var s = n - idx := by
            have hg := hf.1.2.2.2 ⟨8, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
          have hVs1 : Var s1 = n - idx := by
            have hg := hfs.2.2.2 ⟨8, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
          exact ⟨⟨idx, a, b0, c, d, e, hLt, ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr,
            by have := hf.2.2; omega⟩, builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hxa,
            arrOk_frameFalse hfr hya⟩, by omega⟩)
        (fun _ s' _ hi => by
          rcases hi with ⟨idx', _, _, _, _, _, hle', hf', _, _, _⟩
          have := hf'.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
          have hMul : idx' * 2560 ≤ n * 2560 := Nat.mul_le_mul_right 2560 hle'
          have hMulN : n * 2560 ≤ n * 2600 := Nat.mul_le_mul_left n (by decide)
          have hExp : 36 + idx' * 2560 + 4 ≤ n * 2600 + 200 := by omega
          exact ⟨hf'.1.1.hLen, by omega⟩)
        (fun _ p ⟨idx, a, b0, c, d, e, hlt, hf, hm, hx, hy⟩ =>
          ⟨idx, a, b0, c, d, e, hlt, mutFrameInv_with_pc p hf, hm, hx, hy⟩)
        (fun _ _ => rfl)
        (fun _ p ⟨idx, a, b0, c, d, e, hle, hf, hm, hx, hy⟩ =>
          ⟨idx, a, b0, c, d, e, hle, mutFrameInv_with_pc p hf, hm, hx, hy⟩)
        (fun _ p ⟨a, b0, c, d, e, hf, hm⟩ => ⟨a, b0, c, d, e, mutFrameInv_with_pc p hf, hm⟩)
        (fun _ hbp => by
          rcases hbp with ⟨idx, _, _, _, _, _, hlt, hf, _, _, _⟩
          have hg := hf.1.2.2.2 ⟨8, by decide⟩
          simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
          exact Nat.sub_pos_of_lt hlt))
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 14)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBLtVecBEPost cfg orig.mem argsL s'.mem res) 6 := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨a, b0, c, d, e, hlp⟩ hcont'
    let cur := (xs.zip ys).foldl qbLtStep (qb, 1, 0)
    have hR : MiniStateOk lib
        (seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg)
        cfg dataBits witBits
        (fun s => St cur.2.1 cur.2.2 n a b0 c d e (54 + n * 2560) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 14)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + (54 + n * 2560) +
            (MiniExpr.var 7 : MiniExpr 14).memCost + 4 ∧
          QBLtVecBEPost cfg orig.mem argsL s'.mem res)
        ((MiniExpr.var 7 : MiniExpr 14).timeCost + 2) :=
      mutStateOk_returnExpr_shrink (lib := lib) (fun _ h => h) hMutB
        (P := fun s => St cur.2.1 cur.2.2 n a b0 c d e (54 + n * 2560) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1)
        (e := (.var 7 : MiniExpr 14)) (envOf := readEnv fp 14) (Δ := 54 + n * 2560)
        (PostMem := fun _ a m' r' => QBLtVecBEPost cfg orig.mem a m' r') (args := argsL)
        (fun s ⟨hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hml := hf.2.2; dsimp only [qbLtVecBEBodyMem] at hs0Max
          have hmc : (MiniExpr.var 7 : MiniExpr 14).memCost = 8 := rfl
          have hMulN : n * 2560 ≤ n * 2600 := Nat.mul_le_mul_left n (by decide)
          have hExp : 54 + n * 2560 + 8 + 12 ≤ n * 2600 + 200 := by linarith only [hMulN]
          exact ⟨hf, trivial, by linarith only [hml, hs0Max, hmc, hExp]⟩)
        (fun s s' ⟨hf, hbm⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 7 : MiniExpr 14).eval cfg witBits s.mem (readEnv fp 14 s) =
              cur.2.2 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, cur.2.2, rfl, rfl,
            fun qb1 xs1 ys1 hxl hyl hxa hya hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          have hxsEq : xs1 = xs := List.ext_getElem (hxl.trans hxsL.symm) fun j hj1 hj2 =>
            (hxa.2.2 j hj1).2.1.symm.trans (hxsOrig.2.2 j hj2).2.1
          have hysEq : ys1 = ys := List.ext_getElem (hyl.trans hysL.symm) fun j hj1 hj2 =>
            (hya.2.2 j hj1).2.1.symm.trans (hysOrig.2.2 j hj2).2.1
          subst hqbEq hxsEq hysEq
          rw [qbLtVecBE_fold_eq]
          exact ⟨rfl, builderMemOk_frameFalse hfrSelf hbm⟩)
    exact miniStateOk_mono (fun _ h => h)
      (fun s' ⟨res, hok, hfr, hml, hpost⟩ => by
        have hmc : (MiniExpr.var 7 : MiniExpr 14).memCost = 8 := rfl
        have hMulN : n * 2560 ≤ n * 2600 := Nat.mul_le_mul_left n (by decide)
        have hExp : 54 + n * 2560 + 8 + 4 ≤ n * 2600 + 200 := by linarith only [hMulN]
        exact ⟨res, hok, hfr, by
          dsimp only [argsL, bodyMem, qbLtVecBEBodyMem, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          linarith only [hml, hmc, hExp], hpost⟩)
      (by decide) hR he' hc' hrel' hlen' hpc' hlp hcont'
  have hBodyAll : MiniStateOk lib (qbLtVecBEBody qbGateOff) cfg dataBits witBits
      (fun s => St 0 0 0 0 0 0 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 14)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBLtVecBEPost cfg orig.mem argsL s'.mem res) (bodyTime argsL) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [argsL, bodyTime, qbLtVecBEBodyTime, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]; nlinarith only)
      (miniStateOk_seq hSEq (miniStateOk_seq hSLt (miniStateOk_seq hSIdx (miniStateOk_seq
        (miniStateOk_mono (fun _ ⟨hf, hbm, hxa, hya⟩ =>
          ⟨0, 0, 0, 0, 0, 0, Nat.zero_le _, hf, hbm, hxa, hya⟩)
          (fun _ h => h) le_rfl hLoop) hRet))))
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hxs0, hmsEq ▸ hys0⟩ hcont

theorem qb_callLtVecBE {lib : List MiniInstr} {qbGateOff qbLtOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hLt : MiniMutSubSpec (qbLtVecBECode qbGateOff) lib qbLtOff cfg dataBits witBits
      builderMutOf (QBLtVecBEPre cfg) (QBLtVecBEPost cfg)
      (fun a => qbLtVecBEMem (a.getD 5 0)) (fun a => qbLtVecBETime (a.getD 5 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {xsE ysE nE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxLen : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg, xsE, ysE, nE] ≤ 48)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg, xsE, ysE, nE] ≤ 24)
    (hP : ∀ s, P s → ∃ qb xs ys,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let ysPtr := ysE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      xsE.safe cfg witBits s.mem env ∧ ysE.safe cfg witBits s.mem env ∧
      nE.safe cfg witBits s.mem env ∧
      n ≤ maxLen ∧ xs.length = n ∧ ys.length = n ∧
      ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (ysPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 6 * n ≤ maxGates ∧ qb.nextWire + 6 * n < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxLen * 2600 + 380 ≤ cfg.maxMem)
    (hQ : ∀ s s' qb xs ys, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let ysPtr := ysE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      xs.length = n → ys.length = n →
      ArrOk cfg s.mem xsPtr xs → ArrOk cfg s.mem ysPtr ys →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', wOut) := qBuildLtVecBE qb xs ys
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut wOut)
        vs cs (Δ + maxLen * 2600 + 370) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg, xsE, ysE, nE])
        (seqMini [⟨.call, qbLtOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxLen * 1400 + 1520) := by
  let argEs : List (MiniExpr K) := [.var bReg, .var gReg, .var mReg, xsE, ysE, nE]
  have hAM : argsMemCost argEs ≤ 48 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 24 := hArgsTime
  have hTm : argsTimeCost argEs + (maxLen * 1400 + 1488) + 7 ≤ maxLen * 1400 + 1520 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hLt (fun _ _ _ hfr => qbLtVecBEPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbLtVecBEPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbLtVecBEPost_frame h01)
    (fun _ _ _ _ _ _ _ hdisj hfr => qbLtVecBEPost_set hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxLen * 2600 + 305) (maxTime := maxLen * 1400 + 1488)
    (fun s hs => by
      obtain ⟨qb, xs, ys, hf, hxs, hys, hns, hle, hxl, hyl, hxa, hya, hxd, hyd, hqb, hng, hnw,
        hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            ysE.eval cfg witBits s.mem (envOf s), nE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hxs, hys, hns]
      refine ⟨hf, hSafe, fun a ha => ?_,
        ⟨_, _, _, _, _, _, qb, xs, ys, hEv, hxl, hyl, hxa, hya, hxd, hyd, hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbLtVecBEMem, qbLtVecBEBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbLtVecBETime, qbLtVecBEBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbLtVecBEMem, qbLtVecBEBodyMem] at hmm ⊢; nlinarith⟩
      dsimp only [builderMutOf] at ha; rw [hEv] at ha; exact hmut a (by simpa using ha))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, xs, ys, _, _, _, _, _, hxl, hyl, hxa, hya, _, _, hqb, _, _, _, _⟩ := hP s hs
      rcases hpost with ⟨bP, gP, mG, xP, yP, n', rW, ha, hr, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            ysE.eval cfg witBits s.mem (envOf s), nE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5⟩
      subst e0 e1 e2 e3 e4 e5 hr
      have hres := hfn qb xs ys hxl hyl hxa hya hqb
      have hWOutEq : (qBuildLtVecBE qb xs ys).2 = rv := hres.1.symm
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut (qBuildLtVecBE qb xs ys).2) vs cs
          (Δ + maxLen * 2600 + 370) s' := by
        have hml := hf'.2.2
        rw [hWOutEq]; exact ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' qb xs ys hs hxl hyl hxa hya hqb hf'' hfr' hres.2))) hxt_

def qbAddStep (acc : QCircuitBuilder × ℕ × List ℕ) (p : ℕ × ℕ) : QCircuitBuilder × ℕ × List ℕ :=
  let (b0, cIn, rev) := acc
  let (b1, xXy) := qBuildGateMask b0 p.1 p.2 6
  let (b2, sumB) := qBuildGateMask b1 xXy cIn 6
  let (b3, ab) := qBuildGateMask b2 p.1 p.2 8
  let (b4, ac) := qBuildGateMask b3 p.1 cIn 8
  let (b5, bc) := qBuildGateMask b4 p.2 cIn 8
  let (b6, abAc) := qBuildGateMask b5 ab ac 14
  let (b7, cOut) := qBuildGateMask b6 abAc bc 14
  (b7, cOut, rev ++ [sumB])

def qAddVecCInBE (b : QCircuitBuilder) (xs ys : List ℕ) (cInit : ℕ) :
    QCircuitBuilder × List ℕ :=
  let (b', _, revOut) := (xs.zip ys).reverse.foldl qbAddStep (b, cInit, [])
  (b', revOut.reverse)

theorem qbAddStep_eq (acc : QCircuitBuilder × ℕ × List ℕ) (p : ℕ × ℕ) :
    qbAddStep acc p =
      let (b0, cIn, rev) := acc
      let (b1, xXy) := qBuildXor b0 p.1 p.2
      let (b2, sumB) := qBuildXor b1 xXy cIn
      let (b3, ab) := qBuildAnd b2 p.1 p.2
      let (b4, ac) := qBuildAnd b3 p.1 cIn
      let (b5, bc) := qBuildAnd b4 p.2 cIn
      let (b6, abAc) := qBuildOr b5 ab ac
      let (b7, cOut) := qBuildOr b6 abAc bc
      (b7, cOut, rev ++ [sumB]) := by
  dsimp only [qbAddStep]
  rw [qBuildXor_eq_mask, qBuildXor_eq_mask, qBuildAnd_eq_mask, qBuildAnd_eq_mask,
    qBuildAnd_eq_mask, qBuildOr_eq_mask, qBuildOr_eq_mask]

theorem qAddVecCInBE_zero (b : QCircuitBuilder) (xs ys : List ℕ) :
    qAddVecCInBE b xs ys 0 = qBuildAddVecBE b xs ys := by
  dsimp only [qAddVecCInBE, qBuildAddVecBE]
  have hf : qbAddStep = fun (acc : QCircuitBuilder × ℕ × List ℕ) p =>
      let (b0, cIn, rev) := acc
      let (b1, xXy) := qBuildXor b0 p.1 p.2
      let (b2, sumB) := qBuildXor b1 xXy cIn
      let (b3, ab) := qBuildAnd b2 p.1 p.2
      let (b4, ac) := qBuildAnd b3 p.1 cIn
      let (b5, bc) := qBuildAnd b4 p.2 cIn
      let (b6, abAc) := qBuildOr b5 ab ac
      let (b7, cOut) := qBuildOr b6 abAc bc
      (b7, cOut, rev ++ [sumB]) := by
    funext acc p; exact qbAddStep_eq acc p
  rw [hf]

theorem qbAddFold_stats (b : QCircuitBuilder) (ps : List (ℕ × ℕ)) (cInit : ℕ) :
    (ps.foldl qbAddStep (b, cInit, [])).1.gates.length = b.gates.length + 7 * ps.length ∧
    (ps.foldl qbAddStep (b, cInit, [])).1.nextWire = b.nextWire + 7 * ps.length ∧
    (ps.foldl qbAddStep (b, cInit, [])).2.1 < max (cInit + 1) (b.nextWire + 7 * ps.length) ∧
    (ps.foldl qbAddStep (b, cInit, [])).2.2.length = ps.length ∧
    (∀ j (hj : j < (ps.foldl qbAddStep (b, cInit, [])).2.2.length),
      (ps.foldl qbAddStep (b, cInit, [])).2.2[j]'hj < b.nextWire + 7 * ps.length) := by
  induction ps using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, by simp, by simp, by simp, fun j hj => by simp at hj⟩
  | append_singleton qs p ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize qs.foldl qbAddStep (b, cInit, []) = cur at ih ⊢
    dsimp only [qbAddStep, qBuildGateMask, qBuildGate]
    simp only [List.length_append, List.length_singleton] at ih ⊢
    rcases ih with ⟨ih1, ih2, _, ih4, ih5⟩
    have h3 : (qbAddStep cur p).2.1 < max (cInit + 1) (b.nextWire + 7 * (qs.length + 1)) := by
      dsimp only [qbAddStep, qBuildGateMask, qBuildGate]
      rw [ih2, Nat.mul_succ]; exact lt_of_lt_of_le (by omega) (le_max_right _ _)
    refine ⟨by rw [ih1]; ring, by rw [ih2]; ring, h3, by rw [ih4], fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · rw [List.getElem_append_left hlt]
      have hLe : b.nextWire + 7 * qs.length ≤ b.nextWire + 7 * (qs.length + 1) := by
        rw [Nat.mul_succ]; omega
      exact lt_of_lt_of_le (ih5 j hlt) hLe
    · rw [List.getElem_append_right heq.ge]
      have h2 : j - cur.2.2.length = 0 := by rw [heq, Nat.sub_self]
      simp only [h2, List.getElem_singleton]; rw [ih2, Nat.mul_succ]; omega

/-- Big-endian ripple-carry adder `qAddVecCInBE qb xs ys cInInit`.
Args: `[bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, cInInit]`.
Locals (`K = 16`): `0..6: args, 7: outPtr, 8: cIn, 9: idx, 10: p, 11: wx, 12: wy,
13: t1, 14: t2, 15: t3`. -/
def qbAddVecCond : MiniExpr 16 := .bin .lt (.var 9) (.var 5)
def qbAddVecPE : MiniExpr 16 := .bin .sub (.bin .sub (.var 5) (.const 1)) (.var 9)

def qbAddVecCall (qbGateOff iOut : ℕ) (w1E w2E maskE : MiniExpr 16) : List MiniInstr :=
  seqMini (compileArgs 0 [.var 0, .var 1, .var 2, w1E, w2E, maskE])
    (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 iOut))

def qbAddVecCInBEBody (qbGateOff : ℕ) : List MiniInstr :=
  let al := seqMini ((MiniExpr.var 5 : MiniExpr 16).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 7))
  let sCIn := seqMini ((MiniExpr.var 6 : MiniExpr 16).compile 0) (setLocalProg 0 8)
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 16).compile 0) (setLocalProg 0 9)
  let sP := seqMini (qbAddVecPE.compile 0) (setLocalProg 0 10)
  let ldX := seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 10)) : MiniExpr 16).compile 0)
    (setLocalProg 0 11)
  let ldY := seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 10)) : MiniExpr 16).compile 0)
    (setLocalProg 0 12)
  let c1 := qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 6)
  let c2 := qbAddVecCall qbGateOff 14 (.var 13) (.var 8) (.const 6)
  let st := seqMini ((MiniExpr.bin .add (.var 7) (.var 10) : MiniExpr 16).compile 0)
    (seqMini ((MiniExpr.var 14 : MiniExpr 16).compile 1) [⟨.store, 0⟩])
  let c3 := qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 8)
  let c4 := qbAddVecCall qbGateOff 14 (.var 11) (.var 8) (.const 8)
  let c5 := qbAddVecCall qbGateOff 15 (.var 12) (.var 8) (.const 8)
  let c6 := qbAddVecCall qbGateOff 13 (.var 13) (.var 14) (.const 14)
  let c7 := qbAddVecCall qbGateOff 8 (.var 13) (.var 15) (.const 14)
  let inc := seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 16).compile 0)
    (setLocalProg 0 9)
  let step := seqMini sP (seqMini ldX (seqMini ldY (seqMini c1 (seqMini c2 (seqMini st
    (seqMini c3 (seqMini c4 (seqMini c5 (seqMini c6 (seqMini c7 inc))))))))))
  let lp := whileMini (qbAddVecCond.compile 0) step
  let ret := seqMini ((MiniExpr.var 7 : MiniExpr 16).compile 0) freeFrameProg
  seqMini al (seqMini sCIn (seqMini sIdx (seqMini lp ret)))

def qbAddVecCInBECode (qbGateOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 16) (qbAddVecCInBEBody qbGateOff)
def qbAddVecBodyMem (n : ℕ) : ℕ := n * 3050 + 200
def qbAddVecBodyTime (n : ℕ) : ℕ := n * 1650 + 1700
def qbAddVecMem (n : ℕ) : ℕ := 16 + 4 + 14 * 7 + qbAddVecBodyMem n
def qbAddVecTime (n : ℕ) : ℕ := 2 + 6 * 7 + qbAddVecBodyTime n

def qbAddVecEnv (bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIn idx p wx wy
    t1 t2 t3 : ℕ) : Fin 16 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => xsPtr
  | ⟨4, _⟩ => ysPtr
  | ⟨5, _⟩ => n
  | ⟨6, _⟩ => cInInit
  | ⟨7, _⟩ => outPtr
  | ⟨8, _⟩ => cIn
  | ⟨9, _⟩ => idx
  | ⟨10, _⟩ => p
  | ⟨11, _⟩ => wx
  | ⟨12, _⟩ => wy
  | ⟨13, _⟩ => t1
  | ⟨14, _⟩ => t2
  | ⟨_, _⟩ => t3

def QBAddVecCInPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr ysPtr n cInInit qb xs ys,
    args = [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, cInInit] ∧
    cInInit < 2 ^ cfg.W ∧ xs.length = n ∧ ys.length = n ∧
    ArrOk cfg mem xsPtr xs ∧ ArrOk cfg mem ysPtr ys ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (ysPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 7 * n ≤ maxGates ∧ qb.nextWire + 7 * n < 2 ^ cfg.W

def QBAddVecCInPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr,
    args = [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, cInInit] ∧ res = [outPtr] ∧
    m0.length ≤ outPtr ∧
    ∀ qb xs ys, xs.length = n → ys.length = n →
      ArrOk cfg m0 xsPtr xs → ArrOk cfg m0 ysPtr ys →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', outWs) := qAddVecCInBE qb xs ys cInInit
      ArrOk cfg mem outPtr outWs ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbAddVecCInPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBAddVecCInPre cfg m0.mem args) :
    QBAddVecCInPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, cI, qb, xs, ys, ha, hc, hxl, hyl, hxa, hya, hxd, hyd,
    hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, xP, yP, n, cI, qb, xs, ys, ha, hc, hxl, hyl, arrOk_frameFalse hfr hxa,
    arrOk_frameFalse hfr hya, hxd, hyd, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbAddVecCInPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBAddVecCInPre cfg m.mem args) :
    QBAddVecCInPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbAddVecCInPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbAddVecCInPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBAddVecCInPost cfg m1.mem args m2.mem res) :
    QBAddVecCInPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, cI, oP, ha, hr, ho, hfn⟩
  exact ⟨bP, gP, mG, xP, yP, n, cI, oP, ha, hr, le_trans h01.1 ho,
    fun qb xs ys hxl hyl hxa hya hqb =>
      hfn qb xs ys hxl hyl (arrOk_frameFalse h01 hxa) (arrOk_frameFalse h01 hya)
        (builderMemOk_frameFalse h01 hqb)⟩

theorem qbAddVecCInPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hfp0 : fp + K ≤ m0.mem.length)
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBAddVecCInPost cfg m0.mem args m1.mem res) :
    QBAddVecCInPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, cI, oP, ha, hr, ho, hfn⟩
  refine ⟨bP, gP, mG, xP, yP, n, cI, oP, ha, hr, ho, fun qb xs ys hxl hyl hxa hya hqb => ?_⟩
  have h1 := hfn qb xs ys hxl hyl hxa hya hqb
  refine ⟨arrOk_frameDisj hfr (fun j hj => by omega) h1.1,
    builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

private theorem qbAddVec_gates3to7 {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (Inv0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → QCircuitBuilder → Bool → MiniState → Prop)
    (Post : MiniState → Prop)
    {bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr idx pVal xi yi
      curCIn q12 t30 curG curN : ℕ}
    {q2 q3 q4 q5 q6 q7 : QCircuitBuilder × ℕ}
    (hxi : xi < 2 ^ cfg.W) (hyi : yi < 2 ^ cfg.W) (hCurCInW : curCIn < 2 ^ cfg.W)
    (hGL : curG + 7 ≤ maxGates) (hNW : curN + 7 < 2 ^ cfg.W)
    (hQ2S : q2.2 < 2 ^ cfg.W ∧ q2.1.gates.length = curG + 2 ∧ q2.1.nextWire = curN + 2)
    (hQ3S : q3.2 < 2 ^ cfg.W ∧ q3.1.gates.length = curG + 3 ∧ q3.1.nextWire = curN + 3)
    (hQ4S : q4.2 < 2 ^ cfg.W ∧ q4.1.gates.length = curG + 4 ∧ q4.1.nextWire = curN + 4)
    (hQ5S : q5.2 < 2 ^ cfg.W ∧ q5.1.gates.length = curG + 5 ∧ q5.1.nextWire = curN + 5)
    (hQ6S : q6.2 < 2 ^ cfg.W ∧ q6.1.gates.length = curG + 6 ∧ q6.1.nextWire = curN + 6)
    (hq3 : qBuildGateMask q2.1 xi yi 8 = q3)
    (hq4 : qBuildGateMask q3.1 xi curCIn 8 = q4)
    (hq5 : qBuildGateMask q4.1 yi curCIn 8 = q5)
    (hq6 : qBuildGateMask q5.1 q3.2 q4.2 14 = q6)
    (hq7 : qBuildGateMask q6.1 q6.2 q5.2 14 = q7)
    (hMul3028 : idx * 3028 + 3028 ≤ n * 3028)
    (_hMulN3049 : n * 3028 ≤ n * 3049)
    (hmkG : ∀ (iOut w1R w2R : Fin 16) (maskV : ℕ) (qbA qbB : QCircuitBuilder) (wOut : ℕ)
        (cIa t1a t2a t3a cIb t1b t2b t3b Δ0 Δ1 : ℕ) (kPr : Bool),
        (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa idx pVal xi yi
          t1a t2a t3a) w1R < 2 ^ cfg.W →
        (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa idx pVal xi yi
          t1a t2a t3a) w2R < 2 ^ cfg.W →
        maskV < 16 → qbA.gates.length + 1 ≤ maxGates → qbA.nextWire + 1 < 2 ^ cfg.W →
        Δ0 + 420 ≤ n * 3050 + 200 → Δ1 = Δ0 + 410 →
        qBuildGateMask qbA
          ((qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa idx pVal xi yi
            t1a t2a t3a) w1R)
          ((qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa idx pVal xi yi
            t1a t2a t3a) w2R) maskV = (qbB, wOut) →
        Function.update (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa
            idx pVal xi yi t1a t2a t3a) iOut wOut =
          qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIb idx pVal xi yi
            t1b t2b t3b →
        MiniStateOk lib (qbAddVecCall qbGateOff iOut.1 (.var w1R) (.var w2R) (.const maskV))
          cfg dataBits witBits
          (Inv0 cIa pVal xi yi t1a t2a t3a Δ0 qbA kPr)
          (Inv0 cIb pVal xi yi t1b t2b t3b Δ1 qbB kPr) 220)
    (hInc : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 16).compile 0)
          (setLocalProg 0 9))
        cfg dataBits witBits
        (Inv0 q7.2 pVal xi yi q6.2 q4.2 q5.2 (n + 3056 + idx * 3028) q7.1 true)
        Post 11) :
    MiniStateOk lib
      (seqMini (qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 8))
        (seqMini (qbAddVecCall qbGateOff 14 (.var 11) (.var 8) (.const 8))
          (seqMini (qbAddVecCall qbGateOff 15 (.var 12) (.var 8) (.const 8))
            (seqMini (qbAddVecCall qbGateOff 13 (.var 13) (.var 14) (.const 14))
              (seqMini (qbAddVecCall qbGateOff 8 (.var 13) (.var 15) (.const 14))
                (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 16).compile 0)
                  (setLocalProg 0 9)))))))
      cfg dataBits witBits
      (Inv0 curCIn pVal xi yi q12 q2.2 t30 (n + 1006 + idx * 3028) q2.1 true) Post
      (220 + (220 + (220 + (220 + (220 + 11))))) := by
  have hC3 : MiniStateOk lib (qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 8))
      cfg dataBits witBits
      (Inv0 curCIn pVal xi yi q12 q2.2 t30 (n + 1006 + idx * 3028) q2.1 true)
      (Inv0 curCIn pVal xi yi q3.2 q2.2 t30 (n + 1416 + idx * 3028) q3.1 true) 220 :=
    hmkG 13 11 12 8 q2.1 q3.1 q3.2 curCIn q12 q2.2 t30 curCIn q3.2 q2.2 t30
      (n + 1006 + idx * 3028) (n + 1416 + idx * 3028) true hxi hyi (by decide)
      (by rw [hQ2S.2.1]; exact le_trans (by omega : curG + 2 + 1 ≤ curG + 7) hGL)
      (by rw [hQ2S.2.2]; exact lt_of_le_of_lt (by omega : curN + 2 + 1 ≤ curN + 7) hNW)
      (by linarith only [hMul3028]) (by ring) hq3
      (by funext j; rcases j with ⟨j, hj⟩
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
          | _ + 16 => omega)
  have hC4 : MiniStateOk lib (qbAddVecCall qbGateOff 14 (.var 11) (.var 8) (.const 8))
      cfg dataBits witBits
      (Inv0 curCIn pVal xi yi q3.2 q2.2 t30 (n + 1416 + idx * 3028) q3.1 true)
      (Inv0 curCIn pVal xi yi q3.2 q4.2 t30 (n + 1826 + idx * 3028) q4.1 true) 220 :=
    hmkG 14 11 8 8 q3.1 q4.1 q4.2 curCIn q3.2 q2.2 t30 curCIn q3.2 q4.2 t30
      (n + 1416 + idx * 3028) (n + 1826 + idx * 3028) true hxi hCurCInW (by decide)
      (by rw [hQ3S.2.1]; exact le_trans (by omega : curG + 3 + 1 ≤ curG + 7) hGL)
      (by rw [hQ3S.2.2]; exact lt_of_le_of_lt (by omega : curN + 3 + 1 ≤ curN + 7) hNW)
      (by linarith only [hMul3028]) (by ring) hq4
      (by funext j; rcases j with ⟨j, hj⟩
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
          | _ + 16 => omega)
  have hC5 : MiniStateOk lib (qbAddVecCall qbGateOff 15 (.var 12) (.var 8) (.const 8))
      cfg dataBits witBits
      (Inv0 curCIn pVal xi yi q3.2 q4.2 t30 (n + 1826 + idx * 3028) q4.1 true)
      (Inv0 curCIn pVal xi yi q3.2 q4.2 q5.2 (n + 2236 + idx * 3028) q5.1 true) 220 :=
    hmkG 15 12 8 8 q4.1 q5.1 q5.2 curCIn q3.2 q4.2 t30 curCIn q3.2 q4.2 q5.2
      (n + 1826 + idx * 3028) (n + 2236 + idx * 3028) true hyi hCurCInW (by decide)
      (by rw [hQ4S.2.1]; exact le_trans (by omega : curG + 4 + 1 ≤ curG + 7) hGL)
      (by rw [hQ4S.2.2]; exact lt_of_le_of_lt (by omega : curN + 4 + 1 ≤ curN + 7) hNW)
      (by linarith only [hMul3028]) (by ring) hq5
      (by funext j; rcases j with ⟨j, hj⟩
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
          | _ + 16 => omega)
  have hC6 : MiniStateOk lib (qbAddVecCall qbGateOff 13 (.var 13) (.var 14) (.const 14))
      cfg dataBits witBits
      (Inv0 curCIn pVal xi yi q3.2 q4.2 q5.2 (n + 2236 + idx * 3028) q5.1 true)
      (Inv0 curCIn pVal xi yi q6.2 q4.2 q5.2 (n + 2646 + idx * 3028) q6.1 true) 220 :=
    hmkG 13 13 14 14 q5.1 q6.1 q6.2 curCIn q3.2 q4.2 q5.2 curCIn q6.2 q4.2 q5.2
      (n + 2236 + idx * 3028) (n + 2646 + idx * 3028) true hQ3S.1 hQ4S.1 (by decide)
      (by rw [hQ5S.2.1]; exact le_trans (by omega : curG + 5 + 1 ≤ curG + 7) hGL)
      (by rw [hQ5S.2.2]; exact lt_of_le_of_lt (by omega : curN + 5 + 1 ≤ curN + 7) hNW)
      (by linarith only [hMul3028]) (by ring) hq6
      (by funext j; rcases j with ⟨j, hj⟩
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
          | _ + 16 => omega)
  have hC7 : MiniStateOk lib (qbAddVecCall qbGateOff 8 (.var 13) (.var 15) (.const 14))
      cfg dataBits witBits
      (Inv0 curCIn pVal xi yi q6.2 q4.2 q5.2 (n + 2646 + idx * 3028) q6.1 true)
      (Inv0 q7.2 pVal xi yi q6.2 q4.2 q5.2 (n + 3056 + idx * 3028) q7.1 true) 220 :=
    hmkG 8 13 15 14 q6.1 q7.1 q7.2 curCIn q6.2 q4.2 q5.2 q7.2 q6.2 q4.2 q5.2
      (n + 2646 + idx * 3028) (n + 3056 + idx * 3028) true hQ6S.1 hQ5S.1 (by decide)
      (by rw [hQ6S.2.1]; exact le_trans (by omega : curG + 6 + 1 ≤ curG + 7) hGL)
      (by rw [hQ6S.2.2]; exact lt_of_le_of_lt (by omega : curN + 6 + 1 ≤ curN + 7) hNW)
      (by linarith only [hMul3028]) (by ring) hq7
      (by funext j; rcases j with ⟨j, hj⟩
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
          | _ + 16 => omega)
  intro code_ hxt_
  exact (miniStateOk_seq hC3 (miniStateOk_seq hC4 (miniStateOk_seq hC5
    (miniStateOk_seq hC6 (miniStateOk_seq hC7 hInc))))) hxt_

private theorem qbAddVecEnv_upd9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a9' a10 a11 a12 a13 a14 a15 : ℕ) :
    Function.update (qbAddVecEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 9 a9' =
      qbAddVecEnv a0 a1 a2 a3 a4 a5 a6 a7 a8 a9' a10 a11 a12 a13 a14 a15 := by
  funext ⟨j, hj⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

private theorem qbAddVec_arr_step {cfg : MiniCfg} {fp n idx outPtr w2 : ℕ}
    {curL nxtL : List ℕ} {s s' : MiniState}
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 16) s s')
    (hlS : outPtr + n ≤ s.mem.length) (hidx : idx < n) (hOutFp : fp + 16 ≤ outPtr)
    (hm0 : ∀ j, j < n → outPtr + j ≠ cfg.M)
    (hCurLen : curL.length = idx) (hNxt : nxtL = curL ++ [w2])
    (hpr : ∀ j, j < idx + (if true then 1 else 0) →
      s.mem.getD (outPtr + (n - 1 - j)) 0 =
        if h : j < idx then curL[j]'(hCurLen ▸ h) else w2) :
    ∀ j (hj : j < idx + 1), s'.mem.getD (outPtr + (n - 1 - j)) 0 =
      nxtL[j]'(by rw [hNxt, List.length_append, List.length_singleton, hCurLen]; exact hj) := by
  intro j hj
  have hlt : n - 1 - j < n := by omega
  have hg := hfr.2 (outPtr + (n - 1 - j)) (by omega) (by omega) (hm0 _ hlt)
  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hpr j hj]
  subst hNxt
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hltj | rfl
  · rw [dif_pos hltj, List.getElem_append_left (hCurLen ▸ hltj)]
  · rw [dif_neg (lt_irrefl j), List.getElem_append_right (le_of_eq hCurLen)]
    simp only [Nat.sub_self, List.getElem_singleton, hCurLen]

theorem qBuildGateMask_stats (b : QCircuitBuilder) (w1 w2 m : ℕ) :
    (qBuildGateMask b w1 w2 m).1.gates.length = b.gates.length + 1 ∧
    (qBuildGateMask b w1 w2 m).1.nextWire = b.nextWire + 1 ∧
    (qBuildGateMask b w1 w2 m).2 = b.nextWire := by
  dsimp only [qBuildGateMask, qBuildGate]
  exact ⟨by simp only [List.length_append, List.length_singleton], rfl, rfl⟩

private theorem qbAddVec_exit_arr {cfg : MiniCfg} {outPtr n : ℕ} {resL : List ℕ}
    {s s1 : MiniState} {Mut' : ℕ → Prop}
    (hfr : MemFrame cfg.M (fun _ => False) s s1)
    (hlenS : outPtr + n ≤ s.mem.length) (hS1W : s1.mem.length < 2 ^ cfg.W)
    (hm0 : ∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M)
    (hResLen : resL.length = n)
    (hResLt : ∀ j (hj : j < resL.length), resL[j] < 2 ^ cfg.W)
    (hpr : ∀ j (hj : j < n), s.mem.getD (outPtr + (n - 1 - j)) 0 =
      resL[j]'(hResLen ▸ hj)) :
    ArrOk cfg s1.mem outPtr resL.reverse := by
  have hlenS1 : outPtr + n ≤ s1.mem.length := le_trans hlenS hfr.1
  have hOutL : resL.reverse.length = n := by rw [List.length_reverse, hResLen]
  refine ⟨hOutL ▸ hlenS1, hOutL ▸ lt_of_le_of_lt hlenS1 hS1W, fun q hq => ?_⟩
  rw [hOutL] at hq
  have hjm : n - 1 - q < n := by omega
  have hinv := hpr (n - 1 - q) hjm
  have hm := memFrame_false_range_getD hfr (fun u hu => ⟨by omega, (hm0 u hu).2⟩) q hq
  rw [show n - 1 - (n - 1 - q) = q by omega] at hinv
  have hgetR : resL.reverse[q]'(hOutL ▸ hq) = resL[n - 1 - q]'(hResLen ▸ hjm) := by
    rw [List.getElem_reverse]; simp only [hResLen]
  rw [hgetR]
  exact ⟨(hm0 q hq).2, by rw [hm.2.2, hinv], hResLt (n - 1 - q) (hResLen ▸ hjm)⟩

private theorem qbAddVec_while {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut' : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr : ℕ}
    {s0 : MiniState} {vs cs : List ℕ} {qb : QCircuitBuilder} {xs ys : List ℕ}
    {argsL : List ℕ} {stepProg : List MiniInstr}
    (hxsL : xs.length = n) (hysL : ys.length = n)
    (hnwW : qb.nextWire + 7 * n < 2 ^ cfg.W)
    (hs0Max : s0.mem.length + qbAddVecBodyMem n ≤ cfg.maxMem) :
    let St := fun cIn idx p wx wy t1 t2 t3 Δ s =>
      MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 16 s0
        (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIn idx p wx wy t1 t2 t3)
        vs cs Δ s
    let LoopInv := fun (s : MiniState) =>
      ∃ idx p0 wx0 wy0 t10 t20 t30, ∃ (hleIdx : idx ≤ n), outPtr + n ≤ s.mem.length ∧
        let cur := ((xs.zip ys).reverse.take idx).foldl qbAddStep (qb, cInInit, [])
        St cur.2.1 idx p0 wx0 wy0 t10 t20 t30 (n + 50 + idx * 3028) s ∧
        (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        (∀ j (hj : j < idx),
          s.mem.getD (outPtr + (n - 1 - j)) 0 = cur.2.2[j]'(by
            rw [(qbAddFold_stats qb _ cInInit).2.2.2.1, List.length_take, List.length_reverse,
              List.length_zip, hxsL, hysL, min_self, Nat.min_eq_left hleIdx]
            exact hj))
    let BodyPre := fun (s : MiniState) =>
      ∃ idx p0 wx0 wy0 t10 t20 t30, ∃ (hltIdx : idx < n), outPtr + n ≤ s.mem.length ∧
        let cur := ((xs.zip ys).reverse.take idx).foldl qbAddStep (qb, cInInit, [])
        St cur.2.1 idx p0 wx0 wy0 t10 t20 t30 (n + 68 + idx * 3028) s ∧
        (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        (∀ j (hj : j < idx),
          s.mem.getD (outPtr + (n - 1 - j)) 0 = cur.2.2[j]'(by
            rw [(qbAddFold_stats qb _ cInInit).2.2.2.1, List.length_take, List.length_reverse,
              List.length_zip, hxsL, hysL, min_self, Nat.min_eq_left (Nat.le_of_lt hltIdx)]
            exact hj))
    let LoopPost := fun (s : MiniState) =>
      ∃ p0 wx0 wy0 t10 t20 t30, outPtr + n ≤ s.mem.length ∧
        let cur := (xs.zip ys).reverse.foldl qbAddStep (qb, cInInit, [])
        St cur.2.1 n p0 wx0 wy0 t10 t20 t30 (n + 68 + n * 3028) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem outPtr cur.2.2.reverse
    let Var := fun (s : MiniState) => n - s.mem.getD (fp + 9) 0
    MiniExecBlockOk lib stepProg cfg dataBits witBits
      BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => 1615) →
    MiniStateOk lib (whileMini (qbAddVecCond.compile 0) stepProg)
      cfg dataBits witBits LoopInv LoopPost ((n + 1) * 1630) := by
  intro St LoopInv BodyPre LoopPost Var hBodyOk
  have hMulN : n * 3028 ≤ n * 3049 := Nat.mul_le_mul_left n (by decide)
  have hTs : qbAddVecCond.timeCost + 1615 + 2 ≤ 1630 := by decide
  have hcM : qbAddVecCond.memCost = 18 := rfl
  have hW : MiniExecBlockOk lib (whileMini (qbAddVecCond.compile 0) stepProg)
      cfg dataBits witBits LoopInv (fun _ => LoopPost)
      (fun s => (Var s + 1) * (qbAddVecCond.timeCost + 1615 + 2)) :=
    miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 16) qbAddVecCond 1615 vs cs
      (fun s h => by
        obtain ⟨idx, p0, wx0, wy0, t10, t20, t30, hle, hl, hf, hm0, hbm, hxa, hya, hpr⟩ := h
        rw [miniFrameOk_readEnv_eq hf.1]
        have hml := hf.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
        have hMul : idx * 3028 ≤ n * 3028 := Nat.mul_le_mul_right 3028 hle
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
          by rw [hcM]; linarith only [hml, hs0Max, hMul, hMulN]⟩)
      hBodyOk
      (fun s s1 h hfr hs1 hfs hev0 => by
        obtain ⟨idx, a, b0, c, d, e, f, hle, hlenS, hf, hm0, hbm, hxa, hya, hpr⟩ := h
        rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
        have hEq : idx = n := by
          change (if idx < n then 1 else 0) = 0 at hev0
          by_contra hne; rw [if_pos (by omega)] at hev0; omega
        subst idx
        have hRevLen : (xs.zip ys).reverse.length = n := by simp [hxsL, hysL]
        have hTake : (xs.zip ys).reverse.take n = (xs.zip ys).reverse := by
          rw [← hRevLen, List.take_length]
        have hStats := qbAddFold_stats qb (xs.zip ys).reverse cInInit
        have hlenS1 : outPtr + n ≤ s1.mem.length := le_trans hlenS hfr.1
        have hS1W : s1.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
          have hml := hf.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
          rw [hcM] at hs1; linarith only [hml, hs1, hs0Max, hMulN]) cfg.hMaxW
        have hResLen : ((xs.zip ys).reverse.foldl qbAddStep (qb, cInInit, [])).2.2.length = n := by
          rw [hStats.2.2.2.1, hRevLen]
        have hResLt : ∀ j (hj : j <
            ((xs.zip ys).reverse.foldl qbAddStep (qb, cInInit, [])).2.2.length),
            ((xs.zip ys).reverse.foldl qbAddStep (qb, cInInit, [])).2.2[j] < 2 ^ cfg.W :=
          fun j hj => by
            have h1 := hStats.2.2.2.2 j hj
            rw [hRevLen] at h1
            exact lt_trans h1 hnwW
        have hpr' : ∀ j (hj : j < n), s.mem.getD (outPtr + (n - 1 - j)) 0 =
            ((xs.zip ys).reverse.foldl qbAddStep (qb, cInInit, [])).2.2[j]'(hResLen ▸ hj) := by
          intro j hj; simpa only [hTake] using hpr j hj
        refine ⟨a, b0, c, d, e, f, hlenS1, ?_, ?_,
          qbAddVec_exit_arr hfr hlenS hS1W hm0 hResLen hResLt hpr'⟩
        · rw [← hTake]; exact ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr,
            by have hml := hf.2.2; rw [hcM] at hs1; linarith only [hml, hs1]⟩
        · rw [← hTake]; exact builderMemOk_frameFalse hfr hbm)
      (fun s s1 h hfr hs1 hfs hevnz => by
        obtain ⟨idx, a, b0, c, d, e, f, hle, hlenS, hf, hm0, hbm, hxa, hya, hpr⟩ := h
        rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
        have hLt : idx < n := by
          change (if idx < n then 1 else 0) ≠ 0 at hevnz
          by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
        have hVs : Var s = n - idx := by
          have hg := hf.1.2.2.2 ⟨9, by decide⟩
          simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
        have hVs1 : Var s1 = n - idx := by
          have hg := hfs.2.2.2 ⟨9, by decide⟩
          simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
        refine ⟨⟨idx, a, b0, c, d, e, f, hLt, le_trans hlenS hfr.1,
          ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr,
            by have hml := hf.2.2; rw [hcM] at hs1; linarith only [hml, hs1]⟩, hm0,
          builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hxa, arrOk_frameFalse hfr hya,
          fun j hj => ?_⟩, by omega⟩
        have hm := memFrame_false_range_getD hfr
          (fun u hu => ⟨by omega, (hm0 u hu).2⟩) (n - 1 - j) (by omega)
        rw [hm.2.2]; exact hpr j hj)
      (fun _ s' _ h => by
        obtain ⟨idx', _, _, _, _, _, _, hle', _, hf', _, _, _, _, _⟩ := h
        have hml := hf'.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
        have hMul : idx' * 3028 ≤ n * 3028 := Nat.mul_le_mul_right 3028 hle'
        exact ⟨hf'.1.1.hLen, by linarith only [hml, hs0Max, hMul, hMulN]⟩)
      (fun _ p h => by
        obtain ⟨idx, a, b0, c, d, e, f, hlt, hl, hf, hm0, hbm, hxa, hya, hpr⟩ := h
        exact ⟨idx, a, b0, c, d, e, f, hlt, hl, mutFrameInv_with_pc p hf, hm0, hbm, hxa, hya, hpr⟩)
      (fun _ _ => rfl)
      (fun _ p h => by
        obtain ⟨idx, a, b0, c, d, e, f, hle, hl, hf, hm0, hbm, hxa, hya, hpr⟩ := h
        exact ⟨idx, a, b0, c, d, e, f, hle, hl, mutFrameInv_with_pc p hf, hm0, hbm, hxa, hya, hpr⟩)
      (fun _ p h => by
        obtain ⟨a, b0, c, d, e, f, hl, hf, hbm, ho⟩ := h
        exact ⟨a, b0, c, d, e, f, hl, mutFrameInv_with_pc p hf, hbm, ho⟩)
      (fun _ h => by
        obtain ⟨idx, _, _, _, _, _, _, hlt, _, hf, _, _, _, _, _⟩ := h
        have hg := hf.1.2.2.2 ⟨9, by decide⟩
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
        exact Nat.sub_pos_of_lt hlt)
  intro code_ hxt_
  exact (miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
    (fun s _ => Nat.mul_le_mul (Nat.add_le_add_right (Nat.sub_le _ _) 1) hTs) hW) hxt_

theorem qbAddVecCInBE_execOk {lib : List MiniInstr} {qbGateOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbAddVecCInBECode qbGateOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBAddVecCInPre cfg s.mem args ∧
          s.mem.length + qbAddVecMem (args.getD 5 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbAddVecMem (args.getD 5 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBAddVecCInPost cfg s.mem args s'.mem res)
        (fun _ => qbAddVecTime (args.getD 5 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbAddVecBodyMem (a.getD 5 0)
  let bodyTime : List ℕ → ℕ := fun a => qbAddVecBodyTime (a.getD 5 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 7) (K := 16)
    bodyMem bodyTime (MutOf := builderMutOf) (PreMem := QBAddVecCInPre cfg)
    (PostMem := QBAddVecCInPost cfg) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hOrigFp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, cInInit, qb, xs, ys, rfl,
    hcW, hxsL, hysL, hxsOrig, hysOrig, hxsD, hysD, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hxs0 := arrOk_frameFalse hfrOrig hxsOrig
  have hys0 := arrOk_frameFalse hfrOrig hysOrig
  have henv0 : (fun j : Fin 16 =>
      ([bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, cInInit] : List ℕ).getD j.1 0) =
      qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit 0 0 0 0 0 0 0 0 0 := by
    funext ⟨j, hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
    | _ + 16 => omega
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbAddVecBodyMem n ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, cInInit]
  have hBM_mut' : ∀ (Mut' : ℕ → Prop), (∀ a, Mut a → Mut' a) → ∀ a,
      BuilderMut bPtr gatesPtr maxGates a →
      Mut' a ∧ ¬ (fp ≤ a ∧ a < fp + 16) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun Mut' hSM a ha => ⟨hSM a (hmut0 a ha), by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  have hAl : MiniStateOk lib
      (seqMini ((MiniExpr.var 5 : MiniExpr 16).compile 0) (seqMini [⟨.alloc,
        0⟩] (setLocalProg 0 7)))
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 16 s0
          (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit 0 0 0 0 0 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
      (fun s => ∃ outPtr Mut', (∀ a, Mut a → Mut' a) ∧ s0.mem.length ≤ outPtr ∧
        outPtr + n ≤ s.mem.length ∧
        MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 16 s0
          (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr 0 0 0 0 0 0 0 0)
          vs cs (n + 20) s ∧
        (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M ∧ s.mem.getD (outPtr + j) 0 = 0) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_allocSet_le (i := 7) (lenE := .var 5) (envOf := readEnv fp 16) (Δ := 0)
        (fun s ⟨hf, _, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
          have hmc : (MiniExpr.var 5 : MiniExpr 16).memCost = 8 := rfl
          have hev5 : (MiniExpr.var 5 : MiniExpr 16).eval cfg witBits s.mem
              (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit 0 0 0 0 0 0 0 0 0) =
              n := rfl
          exact ⟨hf, trivial, by rw [hev5, hmc]; omega⟩)
        (fun s s' ptr ⟨hf, hbm, hxa, hya⟩ hp1 hpLen hf' hfr hz => by
          have hev5 : (MiniExpr.var 5 : MiniExpr 16).eval cfg witBits s.mem
              (readEnv fp 16 s) = n := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev5] at hpLen hz
          have hupd : Function.update
              (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit 0 0 0 0 0 0 0 0 0)
              7 ptr =
              qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit ptr 0 0 0 0 0 0 0 0 := by
            funext ⟨j, hj⟩
            match j with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
            | _ + 16 => omega
          have hmc : (MiniExpr.var 5 : MiniExpr 16).memCost = 8 := rfl
          have hev5' : (MiniExpr.var 5 : MiniExpr 16).eval cfg witBits s.mem
              (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit 0 0 0 0 0 0 0 0 0) =
              n := rfl
          rw [miniFrameOk_readEnv_eq hf.1, hev5', hupd] at hf'
          have hBM' := builderMemOk_frameDisj hfr (fun a ha => by
            have := hMutB a (hmut0 a ha); omega) hbm
          have hXS' := arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa
          have hYS' := arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya
          refine ⟨ptr, fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n), fun _ h => Or.inl h,
            le_trans hf.2.1.1 hp1, hpLen,
            ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc] at this; omega⟩, fun j hj =>
            ⟨Or.inr (by omega), by
                have := hfpMin; have := cfg.minAddr_ge; have := hf.2.1.1; omega,
              getElem?_some_getD (hz j hj)⟩, hBM', hXS', hYS'⟩))
  let hAfterAlloc : ∀ (outPtr : ℕ) (Mut' : ℕ → Prop),
      (∀ a, Mut a → Mut' a) → s0.mem.length ≤ outPtr →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.var 6 : MiniExpr 16).compile 0) (setLocalProg 0 8))
          (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 16).compile 0) (setLocalProg 0 9))
            (seqMini (whileMini (qbAddVecCond.compile 0)
                (seqMini (seqMini (qbAddVecPE.compile 0) (setLocalProg 0 10))
                  (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 10)) :
                        MiniExpr 16).compile 0) (setLocalProg 0 11))
                    (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 10)) :
                          MiniExpr 16).compile 0) (setLocalProg 0 12))
                      (seqMini (qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 6))
                        (seqMini (qbAddVecCall qbGateOff 14 (.var 13) (.var 8) (.const 6))
                          (seqMini (seqMini ((MiniExpr.bin .add (.var 7) (.var 10) :
                                MiniExpr 16).compile 0) (seqMini ((MiniExpr.var 14 :
                                MiniExpr 16).compile 1) [⟨.store, 0⟩]))
                            (seqMini (qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 8))
                              (seqMini (qbAddVecCall qbGateOff 14 (.var 11) (.var 8) (.const 8))
                                (seqMini (qbAddVecCall qbGateOff 15 (.var 12) (.var 8) (.const 8))
                                  (seqMini (qbAddVecCall qbGateOff 13 (.var 13) (.var 14)
                                      (.const 14))
                                    (seqMini (qbAddVecCall qbGateOff 8 (.var 13) (.var 15)
                                        (.const 14))
                                      (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) :
                                            MiniExpr 16).compile 0) (setLocalProg 0 9))))))))))))))
              (seqMini ((MiniExpr.var 7 : MiniExpr 16).compile 0) freeFrameProg))))
        cfg dataBits witBits
        (fun s => outPtr + n ≤ s.mem.length ∧
          MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 16 s0
            (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr 0 0 0 0 0 0 0 0)
            vs cs (n + 20) s ∧
          (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 16)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBAddVecCInPost cfg orig.mem argsL s'.mem res)
        (n * 1650 + 1680) := by
    intro outPtr Mut' hSM hOutS0
    let St := fun cIn idx p wx wy t1 t2 t3 Δ s =>
      MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 16 s0
        (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIn idx p wx wy t1 t2 t3)
        vs cs Δ s
    have hSC : MiniStateOk lib
        (seqMini ((MiniExpr.var 6 : MiniExpr 16).compile 0) (setLocalProg 0 8))
        cfg dataBits witBits
        (fun s => outPtr + n ≤ s.mem.length ∧ St 0 0 0 0 0 0 0 0 (n + 20) s ∧
          (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s => outPtr + n ≤ s.mem.length ∧ St cInInit 0 0 0 0 0 0 0 (n + 38) s ∧
          (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 9 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 8) (e := .var 6) (envOf := readEnv fp 16) (Δ := n + 20)
          (fun s ⟨_, hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
            have hmc : (MiniExpr.var 6 : MiniExpr 16).memCost = 8 := rfl
            exact ⟨hf, trivial, by omega⟩)
          (fun s s' ⟨hlS, hf, hm0, hbm, hxa, hya⟩ hf' hfr => by
            have hev : (MiniExpr.var 6 : MiniExpr 16).eval cfg witBits s.mem
                (readEnv fp 16 s) = cInInit := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            have hupd : Function.update (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                cInInit outPtr 0 0 0 0 0 0 0 0) 8 cInInit =
                qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                  cInInit outPtr cInInit 0 0 0 0 0 0 0 := by
                    funext ⟨j, hj⟩
                    match j with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
                    | _ + 16 => omega
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            exact ⟨le_trans hlS hfr.1, hf', hm0,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbm,
              arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa,
              arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya⟩))
    have hSIdx : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 16).compile 0) (setLocalProg 0 9))
        cfg dataBits witBits
        (fun s => outPtr + n ≤ s.mem.length ∧ St cInInit 0 0 0 0 0 0 0 (n + 38) s ∧
          (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s => outPtr + n ≤ s.mem.length ∧ St cInInit 0 0 0 0 0 0 0 (n + 50) s ∧
          (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 6 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 9) (e := (.const 0 : MiniExpr 16)) (envOf := readEnv fp 16)
          (Δ := n + 38)
          (fun s ⟨_, hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
            have hmc : (MiniExpr.const 0 : MiniExpr 16).memCost = 2 := rfl
            exact ⟨hf, Nat.two_pow_pos cfg.W, by omega⟩)
          (fun s s' ⟨hlS, hf, hm0, hbm, hxa, hya⟩ hf' hfr => by
            have hev : (MiniExpr.const 0 : MiniExpr 16).eval cfg witBits s.mem
                (readEnv fp 16 s) = 0 := rfl
            have hupd : Function.update (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                cInInit outPtr cInInit 0 0 0 0 0 0 0) 9 0 =
                qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                  cInInit outPtr cInInit 0 0 0 0 0 0 0 := by
                    funext ⟨j, hj⟩
                    match j with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
                    | _ + 16 => omega
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            exact ⟨le_trans hlS hfr.1, hf', hm0,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbm,
              arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa,
              arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya⟩))
    let LoopInv : MiniState → Prop := fun s =>
      ∃ idx p0 wx0 wy0 t10 t20 t30, ∃ (hleIdx : idx ≤ n), outPtr + n ≤ s.mem.length ∧
        let cur := ((xs.zip ys).reverse.take idx).foldl qbAddStep (qb, cInInit, [])
        St cur.2.1 idx p0 wx0 wy0 t10 t20 t30 (n + 50 + idx * 3028) s ∧
        (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        (∀ j (hj : j < idx),
          s.mem.getD (outPtr + (n - 1 - j)) 0 = cur.2.2[j]'(by
            rw [(qbAddFold_stats qb _ cInInit).2.2.2.1, List.length_take, List.length_reverse,
              List.length_zip, hxsL, hysL, min_self, Nat.min_eq_left hleIdx]
            exact hj))
    let BodyPre : MiniState → Prop := fun s =>
      ∃ idx p0 wx0 wy0 t10 t20 t30, ∃ (hltIdx : idx < n), outPtr + n ≤ s.mem.length ∧
        let cur := ((xs.zip ys).reverse.take idx).foldl qbAddStep (qb, cInInit, [])
        St cur.2.1 idx p0 wx0 wy0 t10 t20 t30 (n + 68 + idx * 3028) s ∧
        (∀ j, j < n → Mut' (outPtr + j) ∧ outPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        (∀ j (hj : j < idx),
          s.mem.getD (outPtr + (n - 1 - j)) 0 = cur.2.2[j]'(by
            rw [(qbAddFold_stats qb _ cInInit).2.2.2.1, List.length_take, List.length_reverse,
              List.length_zip, hxsL, hysL, min_self, Nat.min_eq_left (Nat.le_of_lt hltIdx)]
            exact hj))
    let LoopPost : MiniState → Prop := fun s =>
      ∃ p0 wx0 wy0 t10 t20 t30, outPtr + n ≤ s.mem.length ∧
        let cur := (xs.zip ys).reverse.foldl qbAddStep (qb, cInInit, [])
        St cur.2.1 n p0 wx0 wy0 t10 t20 t30 (n + 68 + n * 3028) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
        ArrOk cfg s.mem outPtr cur.2.2.reverse
    let Var : MiniState → ℕ := fun s => n - s.mem.getD (fp + 9) 0
    let stepProg := seqMini (seqMini (qbAddVecPE.compile 0) (setLocalProg 0 10))
      (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 10)) :
            MiniExpr 16).compile 0) (setLocalProg 0 11))
        (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 10)) :
              MiniExpr 16).compile 0) (setLocalProg 0 12))
          (seqMini (qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 6))
            (seqMini (qbAddVecCall qbGateOff 14 (.var 13) (.var 8) (.const 6))
              (seqMini (seqMini ((MiniExpr.bin .add (.var 7) (.var 10) :
                    MiniExpr 16).compile 0) (seqMini ((MiniExpr.var 14 :
                    MiniExpr 16).compile 1) [⟨.store, 0⟩]))
                (seqMini (qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 8))
                  (seqMini (qbAddVecCall qbGateOff 14 (.var 11) (.var 8) (.const 8))
                    (seqMini (qbAddVecCall qbGateOff 15 (.var 12) (.var 8) (.const 8))
                      (seqMini (qbAddVecCall qbGateOff 13 (.var 13) (.var 14) (.const 14))
                        (seqMini (qbAddVecCall qbGateOff 8 (.var 13) (.var 15) (.const 14))
                          (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) :
                                MiniExpr 16).compile 0) (setLocalProg 0 9))))))))))))
    have hBodyOk : MiniExecBlockOk lib stepProg cfg dataBits witBits
        BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => 1615) := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨idx, p0, wx0, wy0, t10, t20, t30, hidx, hlenS, hf, hm0, hbm, hxa, hya, hpref⟩ hcont'
      have hVarSc : Var ms' = n - idx := by
        have hg := hf.1.2.2.2 ⟨9, by decide⟩
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
      let pVal := n - 1 - idx
      let xi := xs[pVal]'(by rw [hxsL]; dsimp only [pVal]; omega)
      let yi := ys[pVal]'(by rw [hysL]; dsimp only [pVal]; omega)
      let cur := ((xs.zip ys).reverse.take idx).foldl qbAddStep (qb, cInInit, [])
      let nxt := ((xs.zip ys).reverse.take (idx + 1)).foldl qbAddStep (qb, cInInit, [])
      have hZipLen : (xs.zip ys).reverse.length = n := by simp [hxsL, hysL]
      have hTakeLen : ((xs.zip ys).reverse.take idx).length = idx := by
        rw [List.length_take, hZipLen]; omega
      have hCurStats := qbAddFold_stats qb ((xs.zip ys).reverse.take idx) cInInit
      have hTakeSucc : (xs.zip ys).reverse.take (idx + 1) =
          (xs.zip ys).reverse.take idx ++ [(xi, yi)] := by
        rw [List.take_succ_eq_append_getElem (by rw [hZipLen]; exact hidx)]
        have hgr : (xs.zip ys).reverse[idx]'(by rw [hZipLen]; exact hidx) = (xi, yi) := by
          rw [List.getElem_reverse]; simp only [List.length_zip, hxsL, hysL, min_self,
            List.getElem_zip]; rfl
        rw [hgr]
      have hNxtEq : nxt = qbAddStep cur (xi, yi) := by
        dsimp only [nxt, cur]; rw [hTakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let q1 := qBuildGateMask cur.1 xi yi 6
      let q2 := qBuildGateMask q1.1 q1.2 cur.2.1 6
      let q3 := qBuildGateMask q2.1 xi yi 8
      let q4 := qBuildGateMask q3.1 xi cur.2.1 8
      let q5 := qBuildGateMask q4.1 yi cur.2.1 8
      let q6 := qBuildGateMask q5.1 q3.2 q4.2 14
      let q7 := qBuildGateMask q6.1 q6.2 q5.2 14
      have hQ7 : q7.1 = nxt.1 ∧ q7.2 = nxt.2.1 ∧ nxt.2.2 = cur.2.2 ++ [q2.2] := by
        rw [hNxtEq]; simp [qbAddStep, q1, q2, q3, q4, q5, q6, q7]
      have hxiP := hxa.2.2 pVal (by rw [hxsL]; dsimp only [pVal]; omega)
      have hyiP := hya.2.2 pVal (by rw [hysL]; dsimp only [pVal]; omega)
      have hGlEq : cur.1.gates.length = qb.gates.length + 7 * idx := by
        have h := hCurStats.1; rw [hTakeLen] at h; exact h
      have hNwEq : cur.1.nextWire = qb.nextWire + 7 * idx := by
        have h := hCurStats.2.1; rw [hTakeLen] at h; exact h
      have hNW : cur.1.nextWire + 7 < 2 ^ cfg.W := by rw [hNwEq]; omega
      have hGL : cur.1.gates.length + 7 ≤ maxGates := by rw [hGlEq]; omega
      have hCurCInW : cur.2.1 < 2 ^ cfg.W := by
        have hc21 := hCurStats.2.2.1; rw [hTakeLen] at hc21
        have hle7 : 7 * idx ≤ 7 * n := Nat.mul_le_mul_left 7 (Nat.le_of_lt hidx)
        exact lt_of_lt_of_le hc21 (max_le (by omega) (by omega))
      have hQ1S : q1.2 < 2 ^ cfg.W ∧ q1.1.gates.length = cur.1.gates.length + 1 ∧
          q1.1.nextWire = cur.1.nextWire + 1 := by
        dsimp only [q1, qBuildGateMask, qBuildGate]
        exact ⟨lt_trans (Nat.lt_add_of_pos_right (by decide)) hNW, by simp, rfl⟩
      have hQ2S : q2.2 < 2 ^ cfg.W ∧ q2.1.gates.length = cur.1.gates.length + 2 ∧
          q2.1.nextWire = cur.1.nextWire + 2 := by
        dsimp only [q2, qBuildGateMask, qBuildGate]
        refine ⟨lt_of_lt_of_le (by rw [hQ1S.2.2]; omega) (Nat.le_of_lt hNW),
          by simp [hQ1S.2.1], by rw [hQ1S.2.2]⟩
      have hQ3S : q3.2 < 2 ^ cfg.W ∧ q3.1.gates.length = cur.1.gates.length + 3 ∧
          q3.1.nextWire = cur.1.nextWire + 3 := by
        dsimp only [q3, qBuildGateMask, qBuildGate]
        refine ⟨lt_of_lt_of_le (by rw [hQ2S.2.2]; omega) (Nat.le_of_lt hNW),
          by simp [hQ2S.2.1], by rw [hQ2S.2.2]⟩
      have hQ4S : q4.2 < 2 ^ cfg.W ∧ q4.1.gates.length = cur.1.gates.length + 4 ∧
          q4.1.nextWire = cur.1.nextWire + 4 := by
        dsimp only [q4, qBuildGateMask, qBuildGate]
        refine ⟨lt_of_lt_of_le (by rw [hQ3S.2.2]; omega) (Nat.le_of_lt hNW),
          by simp [hQ3S.2.1], by rw [hQ3S.2.2]⟩
      have hQ5S : q5.2 < 2 ^ cfg.W ∧ q5.1.gates.length = cur.1.gates.length + 5 ∧
          q5.1.nextWire = cur.1.nextWire + 5 := by
        dsimp only [q5, qBuildGateMask, qBuildGate]
        refine ⟨lt_of_lt_of_le (by rw [hQ4S.2.2]; omega) (Nat.le_of_lt hNW),
          by simp [hQ4S.2.1], by rw [hQ4S.2.2]⟩
      have hQ6S : q6.2 < 2 ^ cfg.W ∧ q6.1.gates.length = cur.1.gates.length + 6 ∧
          q6.1.nextWire = cur.1.nextWire + 6 := by
        dsimp only [q6, qBuildGateMask, qBuildGate]
        refine ⟨lt_of_lt_of_le (by rw [hQ5S.2.2]; omega) (Nat.le_of_lt hNW),
          by simp [hQ5S.2.1], by rw [hQ5S.2.2]⟩
      let Inv0 := fun cI0 pA wxA wyA t1A t2A t3A ΔA qbA (kPr : Bool) (s : MiniState) =>
        outPtr + n ≤ s.mem.length ∧ St cI0 idx pA wxA wyA t1A t2A t3A ΔA s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qbA ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        (∀ j, j < idx + (if kPr then 1 else 0) →
          s.mem.getD (outPtr + (n - 1 - j)) 0 =
            (if hj0 : j < idx then cur.2.2[j]'(by rw [hCurStats.2.2.2.1, hTakeLen]; exact hj0)
              else q2.2))
      have hMul3028 : idx * 3028 + 3028 ≤ n * 3028 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 3028 hidx
      have hMulN3049 : n * 3028 ≤ n * 3049 := Nat.mul_le_mul_left n (by decide)
      have hSP : MiniStateOk lib (seqMini (qbAddVecPE.compile 0) (setLocalProg 0 10))
          cfg dataBits witBits
          (Inv0 cur.2.1 p0 wx0 wy0 t10 t20 t30 (n + 68 + idx * 3028) cur.1 false)
          (Inv0 cur.2.1 pVal wx0 wy0 t10 t20 t30 (n + 100 + idx * 3028) cur.1 false) 16 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 10) (e := qbAddVecPE) (envOf := readEnv fp 16)
            (Δ := n + 68 + idx * 3028)
            (fun s ⟨_, hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have hml := hfL.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
              have hExp : n + 68 + idx * 3028 + 34 ≤ n * 3050 + 200 := by omega
              have hmc : qbAddVecPE.memCost = 22 := rfl
              exact ⟨hfL, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, h1W, trivial⟩,
                trivial, trivial⟩, by omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hf' hfr => by
              have hev : qbAddVecPE.eval cfg witBits s.mem (readEnv fp 16 s) = pVal := by
                rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hupd : Function.update (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                  cInInit outPtr cur.2.1 idx p0 wx0 wy0 t10 t20 t30) 10 pVal =
                  qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                    cInInit outPtr cur.2.1 idx pVal wx0 wy0 t10 t20 t30 := by
                funext ⟨j, hj⟩
                match j with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
                | _ + 16 => omega
              rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
              have hmc : qbAddVecPE.memCost = 22 := rfl
              refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL,
                arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL, fun j hj => by
                have hg := hfr.2 (outPtr + (n - 1 - j)) (by omega) (by omega)
                  (hm0 (n - 1 - j) (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj⟩))
      have hLdX : MiniStateOk lib
          (seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 10)) : MiniExpr 16).compile 0)
            (setLocalProg 0 11)) cfg dataBits witBits
          (Inv0 cur.2.1 pVal wx0 wy0 t10 t20 t30 (n + 100 + idx * 3028) cur.1 false)
          (Inv0 cur.2.1 pVal xi wy0 t10 t20 t30 (n + 130 + idx * 3028) cur.1 false) 15 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 11) (e := .load (.bin .add (.var 3) (.var 10)))
            (envOf := readEnv fp 16) (Δ := n + 100 + idx * 3028)
            (fun s ⟨_, hfL, _, hxaL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have hml := hfL.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
              have hExp : n + 100 + idx * 3028 + 34 ≤ n * 3050 + 200 := by omega
              have hmc : (MiniExpr.load (.bin .add (.var 3) (.var 10)) : MiniExpr 16).memCost =
                  20 := rfl
              have h3Eq : (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr
                  cur.2.1 idx pVal wx0 wy0 t10 t20 t30) 3 = xsPtr := rfl
              have h10Eq : (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr
                  cur.2.1 idx pVal wx0 wy0 t10 t20 t30) 10 = pVal := rfl
              dsimp only [MiniExpr.safe, MiniBinSafe, MiniExpr.eval, miniBinEval]
              rw [h3Eq, h10Eq]
              exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial, by
                have := hxaL.2.1; rw [← hxsL] at *; dsimp only [pVal]; omega⟩, by
                have := hxaL.1; rw [← hxsL] at *; dsimp only [pVal]; omega, hxiP.1⟩, by omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hf' hfr => by
              have hxp := hxaL.2.2 pVal (by rw [hxsL]; dsimp only [pVal]; omega)
              have hev : (MiniExpr.load (.bin .add (.var 3) (.var 10)) : MiniExpr 16).eval cfg
                  witBits s.mem (readEnv fp 16 s) = xi := by
                rw [miniFrameOk_readEnv_eq hfL.1]; exact hxp.2.1
              have hupd : Function.update (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                  cInInit outPtr cur.2.1 idx pVal wx0 wy0 t10 t20 t30) 11 xi =
                  qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                    cInInit outPtr cur.2.1 idx pVal xi wy0 t10 t20 t30 := by
                funext ⟨j, hj⟩
                match j with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
                | _ + 16 => omega
              rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
              have hmc : (MiniExpr.load (.bin .add (.var 3) (.var 10)) : MiniExpr 16).memCost =
                  20 := rfl
              refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL,
                arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL, fun j hj => by
                have hg := hfr.2 (outPtr + (n - 1 - j)) (by omega) (by omega)
                  (hm0 (n - 1 - j) (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj⟩))
      have hLdY : MiniStateOk lib
          (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 10)) : MiniExpr 16).compile 0)
            (setLocalProg 0 12)) cfg dataBits witBits
          (Inv0 cur.2.1 pVal xi wy0 t10 t20 t30 (n + 130 + idx * 3028) cur.1 false)
          (Inv0 cur.2.1 pVal xi yi t10 t20 t30 (n + 160 + idx * 3028) cur.1 false) 15 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 12) (e := .load (.bin .add (.var 4) (.var 10)))
            (envOf := readEnv fp 16) (Δ := n + 130 + idx * 3028)
            (fun s ⟨_, hfL, _, _, hyaL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have hml := hfL.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
              have hExp : n + 130 + idx * 3028 + 34 ≤ n * 3050 + 200 := by omega
              have hmc : (MiniExpr.load (.bin .add (.var 4) (.var 10)) : MiniExpr 16).memCost =
                20 := rfl
              have h4Eq : (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr
                  cur.2.1 idx pVal xi wy0 t10 t20 t30) 4 = ysPtr := rfl
              have h10Eq : (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr
                  cur.2.1 idx pVal xi wy0 t10 t20 t30) 10 = pVal := rfl
              dsimp only [MiniExpr.safe, MiniBinSafe, MiniExpr.eval, miniBinEval]
              rw [h4Eq, h10Eq]
              exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial, by
                have := hyaL.2.1; rw [← hysL] at *; dsimp only [pVal]; omega⟩, by
                have := hyaL.1; rw [← hysL] at *; dsimp only [pVal]; omega, hyiP.1⟩, by omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hf' hfr => by
              have hyp := hyaL.2.2 pVal (by rw [hysL]; dsimp only [pVal]; omega)
              have hev : (MiniExpr.load (.bin .add (.var 4) (.var 10)) : MiniExpr 16).eval cfg
                  witBits s.mem (readEnv fp 16 s) = yi := by
                rw [miniFrameOk_readEnv_eq hfL.1]; exact hyp.2.1
              have hupd : Function.update (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                  cInInit outPtr cur.2.1 idx pVal xi wy0 t10 t20 t30) 12 yi =
                  qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                    cInInit outPtr cur.2.1 idx pVal xi yi t10 t20 t30 := by
                funext ⟨j, hj⟩
                match j with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
                | _ + 16 => omega
              rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
              have hmc : (MiniExpr.load (.bin .add (.var 4) (.var 10)) : MiniExpr 16).memCost =
                  20 := rfl
              refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL,
                arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL, fun j hj => by
                have hg := hfr.2 (outPtr + (n - 1 - j)) (by omega) (by omega)
                  (hm0 (n - 1 - j) (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj⟩))
      have mkG : ∀ (iOut w1R w2R : Fin 16) (maskV : ℕ) (qbA qbB : QCircuitBuilder) (wOut : ℕ)
          (cIa t1a t2a t3a cIb t1b t2b t3b Δ0 Δ1 : ℕ) (kPr : Bool),
          (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa idx pVal xi yi
            t1a t2a t3a) w1R < 2 ^ cfg.W →
          (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa idx pVal xi yi
            t1a t2a t3a) w2R < 2 ^ cfg.W →
          maskV < 16 → qbA.gates.length + 1 ≤ maxGates → qbA.nextWire + 1 < 2 ^ cfg.W →
          Δ0 + 420 ≤ n * 3050 + 200 → Δ1 = Δ0 + 410 →
          qBuildGateMask qbA
            ((qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa idx pVal xi yi
              t1a t2a t3a) w1R)
            ((qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa idx pVal xi yi
              t1a t2a t3a) w2R) maskV = (qbB, wOut) →
          Function.update (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIa
              idx pVal xi yi t1a t2a t3a) iOut wOut =
            qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr cIb idx pVal xi yi
              t1b t2b t3b →
          MiniStateOk lib (qbAddVecCall qbGateOff iOut.1 (.var w1R) (.var w2R) (.const maskV))
            cfg dataBits witBits
            (Inv0 cIa pVal xi yi t1a t2a t3a Δ0 qbA kPr)
            (Inv0 cIb pVal xi yi t1b t2b t3b Δ1 qbB kPr) 220 := by
        intro iOut w1R w2R maskV qbA qbB wOut cIa t1a t2a t3a cIb t1b t2b t3b Δ0 Δ1 kPr
          hw1W hw2W hmsk hng hnw hBud hΔ hRes hUpd
        subst hΔ
        exact qb_callGate hGate (iOut := iOut) (bReg := 0) (gReg := 1) (mReg := 2)
          (w1E := .var w1R) (w2E := .var w2R) (maskE := .const maskV)
          (envOf := readEnv fp 16) (Δ := Δ0)
          (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
          (fun s ⟨_, hfL, hbmL, _⟩ => by
            rw [miniFrameOk_readEnv_eq hfL.1]
            have := hfL.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
            refine ⟨qbA, hfL, trivial, trivial, lt_of_lt_of_le hmsk (by omega), ?_, ?_, hmsk,
              hbmL, hng, hnw, hBM_mut' Mut' hSM, by omega⟩
            · exact hw1W
            · exact hw2W)
          (fun s s' qb1 ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hbm1 hf' hfr hbm' => by
            rw [miniFrameOk_readEnv_eq hfL.1] at hbm1 hf' hbm' hfr
            dsimp only [qbAddVecEnv] at hfr
            have hEq := builderMemOk_unique hbm1 hbmL; subst qb1
            have hNw : qbA.nextWire = wOut := by
              have h2 := congrArg Prod.snd hRes
              simp only [qBuildGateMask, qBuildGate] at h2; exact h2
            rw [hNw] at hf'
            change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
              (qBuildGateMask qbA ((qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr
                cIa idx pVal xi yi t1a t2a t3a) w1R) ((qbAddVecEnv bPtr gatesPtr maxGates xsPtr
                ysPtr n cInInit outPtr cIa idx pVal xi yi t1a t2a t3a) w2R) maskV).1 at hbm'
            rw [hRes] at hbm'; rw [hUpd] at hf'
            refine ⟨le_trans hlS hfr.1, hf', hbm',
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact hxsD j (by rw [← hxsL]; exact hj) hb
                · have := hxsOrig.1; omega) hxaL,
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hb | hf_)
                · exact hysD j (by rw [← hysL]; exact hj) hb
                · have := hysOrig.1; omega) hyaL,
              fun j hj => by
                have hnf : ¬ (BuilderMut bPtr gatesPtr maxGates (outPtr + (n - 1 - j)) ∨
                    (fp ≤ outPtr + (n - 1 - j) ∧ outPtr + (n - 1 - j) < fp + 16)) := by
                  rintro (hb | hf_)
                  · have := builderMemOk_mut_lt hqb0 hb; omega
                  · omega
                have hg :=
                  hfr.2 (outPtr + (n - 1 - j)) (by omega) hnf (hm0 (n - 1 - j) (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj⟩)
      have hC1 : MiniStateOk lib (qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 6))
          cfg dataBits witBits
          (Inv0 cur.2.1 pVal xi yi t10 t20 t30 (n + 160 + idx * 3028) cur.1 false)
          (Inv0 cur.2.1 pVal xi yi q1.2 t20 t30 (n + 570 + idx * 3028) q1.1 false) 220 :=
        mkG 13 11 12 6 cur.1 q1.1 q1.2 cur.2.1 t10 t20 t30 cur.2.1 q1.2 t20 t30
        (n + 160 + idx * 3028) (n + 570 + idx * 3028) false hxiP.2.2 hyiP.2.2 (by decide)
        (by exact le_trans (by omega : cur.1.gates.length + 1 ≤ cur.1.gates.length + 7) hGL)
        (by exact lt_of_le_of_lt (by omega : cur.1.nextWire + 1 ≤ cur.1.nextWire + 7) hNW)
        (by linarith only [hMul3028, hMulN3049]) (by ring) rfl (by
          funext ⟨j, hj⟩; revert hj
          match j with
          | 0 => intro _; rfl | 1 => intro _; rfl | 2 => intro _; rfl | 3 => intro _; rfl
          | 4 => intro _; rfl | 5 => intro _; rfl | 6 => intro _; rfl | 7 => intro _; rfl
          | 8 => intro _; rfl | 9 => intro _; rfl | 10 => intro _; rfl | 11 => intro _; rfl
          | 12 => intro _; rfl | 13 => intro _; rfl | 14 => intro _; rfl | 15 => intro _; rfl
          | _ + 16 => intro h; exact absurd h (by omega))
      have hC2 : MiniStateOk _ _ _ _ _ _ _ _ :=
        mkG 14 13 8 6 q1.1 q2.1 q2.2 cur.2.1 q1.2 t20 t30 cur.2.1 q1.2 q2.2 t30
        (n + 570 + idx * 3028) (n + 980 + idx * 3028) false hQ1S.1 hCurCInW (by decide)
        (by
          rw [hQ1S.2.1]
          exact le_trans (by omega : cur.1.gates.length + 1 + 1 ≤ cur.1.gates.length + 7) hGL)
        (by
          rw [hQ1S.2.2]
          exact lt_of_le_of_lt (by omega : cur.1.nextWire + 1 + 1 ≤ cur.1.nextWire + 7) hNW)
        (by linarith only [hMul3028, hMulN3049]) (by ring) rfl (by
          funext ⟨j, hj⟩; revert hj
          match j with
          | 0 => intro _; rfl | 1 => intro _; rfl | 2 => intro _; rfl | 3 => intro _; rfl
          | 4 => intro _; rfl | 5 => intro _; rfl | 6 => intro _; rfl | 7 => intro _; rfl
          | 8 => intro _; rfl | 9 => intro _; rfl | 10 => intro _; rfl | 11 => intro _; rfl
          | 12 => intro _; rfl | 13 => intro _; rfl | 14 => intro _; rfl | 15 => intro _; rfl
          | _ + 16 => intro h; exact absurd h (by omega))
      have hSt : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 7) (.var 10) : MiniExpr 16).compile 0)
            (seqMini ((MiniExpr.var 14 : MiniExpr 16).compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits
          (Inv0 cur.2.1 pVal xi yi q1.2 q2.2 t30 (n + 980 + idx * 3028) q2.1 false)
          (Inv0 cur.2.1 pVal xi yi q1.2 q2.2 t30 (n + 1006 + idx * 3028) q2.1 true) 14 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_store_le (addrE := .bin .add (.var 7) (.var 10)) (valE := .var 14)
            (envOf := readEnv fp 16) (Δ := n + 980 + idx * 3028)
            (fun s ⟨hlS, hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have hml := hfL.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
              have hMul3028 : idx * 3028 + 3028 ≤ n * 3028 := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 3028 hidx
              have hMulN : n * 3028 ≤ n * 3049 := Nat.mul_le_mul_left n (by decide)
              have hExp : n + 980 + idx * 3028 + 18 + 8 + 12 ≤ n * 3050 + 200 := by
                linarith only [hMul3028, hMulN]
              have hm1 : (MiniExpr.bin .add (.var 7) (.var 10) : MiniExpr 16).memCost = 18 := rfl
              have hm2 : (MiniExpr.var 14 : MiniExpr 16).memCost = 8 := rfl
              have hpLt : pVal < n := by
                dsimp only [pVal]
                exact Nat.lt_of_le_of_lt (Nat.sub_le _ _)
                  (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx) Nat.one_pos)
              have hMaxSL : s.mem.length ≤ s0.mem.length + (n + 980 + idx * 3028) := hml
              have hSlt : s.mem.length < 2 ^ cfg.W :=
                lt_of_le_of_lt (by linarith only [hMaxSL, hs0Max, hExp]) cfg.hMaxW
              have h7Eq : (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr
                  cur.2.1 idx pVal xi yi q1.2 q2.2 t30) 7 = outPtr := rfl
              have h10Eq : (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr
                  cur.2.1 idx pVal xi yi q1.2 q2.2 t30) 10 = pVal := rfl
              have hAddrEq : (MiniExpr.bin .add (.var 7) (.var 10) : MiniExpr 16).eval cfg witBits
                  s.mem (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit outPtr
                  cur.2.1 idx pVal xi yi q1.2 q2.2 t30) = outPtr + pVal := by
                dsimp only [MiniExpr.eval, miniBinEval]; rw [h7Eq, h10Eq]
              have hAddrLt : outPtr + pVal < s.mem.length := by linarith only [hlS, hpLt]
              have hAddrW : outPtr + pVal < 2 ^ cfg.W := by linarith only [hAddrLt, hSlt]
              have hMemB : s.mem.length + 18 + 8 + 12 ≤ cfg.maxMem := by
                linarith only [hMaxSL, hs0Max, hExp]
              have hNoFp : ¬ (fp ≤ outPtr + pVal ∧ outPtr + pVal < fp + 16) := by
                rintro ⟨h1, h2⟩; linarith only [h1, h2, hfpS0, hOutS0]
              have hGeS0 : s0.mem.length ≤ outPtr + pVal := by linarith only [hOutS0]
              exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, trivial, by
                dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [h7Eq, h10Eq]
                exact hAddrW⟩,
                trivial, by rw [hm1, hm2]; exact hMemB,
                by rw [hAddrEq]; exact (hm0 pVal hpLt).1,
                by rw [hAddrEq]; exact hNoFp,
                Or.inr (by rw [hAddrEq]; exact hGeS0),
                by rw [hAddrEq]; exact hAddrLt⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hf' hle _ hpres hval' => by
              have hevA : (MiniExpr.bin .add (.var 7) (.var 10) : MiniExpr 16).eval cfg witBits
                  s.mem (readEnv fp 16 s) = outPtr + pVal := by
                rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hevV : (MiniExpr.var 14 : MiniExpr 16).eval cfg witBits s.mem
                  (readEnv fp 16 s) = q2.2 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              rw [miniFrameOk_readEnv_eq hfL.1] at hf'
              rw [hevA] at hpres hval'
              rw [hevV] at hval'
              have hm1 : (MiniExpr.bin .add (.var 7) (.var 10) : MiniExpr 16).memCost = 18 := rfl
              have hm2 : (MiniExpr.var 14 : MiniExpr 16).memCost = 8 := rfl
              have hBM' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates q2.1 :=
                builderMemOk_frameDisj ⟨hle, fun a ha hne => hpres a ha (fun h => hne h)⟩
                  (fun a ha heq => by
                    rw [heq] at ha; have hlt := builderMemOk_mut_lt hqb0 ha
                    linarith only [hlt, hOutS0]) hbmL
              have hArrPres : ∀ {ptr arr}, ArrOk cfg s.mem ptr arr →
                  (∀ j, j < arr.length → ptr + j < s0.mem.length) → ArrOk cfg s'.mem ptr arr := by
                intro ptr arr ha hlt0
                refine ⟨le_trans ha.1 hle, ha.2.1, fun j hj => ?_⟩
                have h1 := ha.2.2 j hj
                have hne : ptr + j ≠ outPtr + pVal := by have := hlt0 j hj; omega
                have hg := hpres (ptr + j) (by have := ha.1; omega) hne h1.1
                exact ⟨h1.1, (by
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                  exact h1.2.1), h1.2.2⟩
              refine ⟨le_trans hlS hle, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hBM',
                hArrPres hxaL (fun j hj => by have := hxsOrig.1; omega),
                hArrPres hyaL (fun j hj => by have := hysOrig.1; omega), fun j hj => ?_⟩
              simp only [ite_true] at hj
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
              · rw [dif_pos hlt]
                have hne : outPtr + (n - 1 - j) ≠ outPtr + pVal := by dsimp [pVal]; omega
                have hg := hpres (outPtr + (n - 1 - j)) (by omega) hne
                  (hm0 (n - 1 - j) (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                have h1 := hpr j
                  (by simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hlt)
                rw [dif_pos hlt] at h1
                exact h1
              · rw [heq, dif_neg (lt_irrefl idx)]
                dsimp only [pVal] at hval'; exact getElem?_some_getD hval'))
      have hInc : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 16).compile 0)
            (setLocalProg 0 9))
          cfg dataBits witBits
          (Inv0 q7.2 pVal xi yi q6.2 q4.2 q5.2 (n + 3056 + idx * 3028) q7.1 true)
          (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (lib := lib) (i := 9) (e := .bin .add (.var 9) (.const 1))
            (P := Inv0 q7.2 pVal xi yi q6.2 q4.2 q5.2 (n + 3056 + idx * 3028) q7.1 true)
            (Q := fun s' => LoopInv s' ∧ Var s' < Var ms')
            (envOf := readEnv fp 16) (Δ := n + 3056 + idx * 3028)
            (fun s ⟨hlS, hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have hml := hfL.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
              have hExp : n + 3056 + idx * 3028 + 26 ≤ n * 3050 + 200 := by
                linarith only [hMul3028, hidx]
              have hmc : (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 16).memCost = 12 := rfl
              have hidx1W : idx + 1 < 2 ^ cfg.W := by
                have hx2 := hxs0.2.1; rw [hxsL] at hx2; linarith only [hidx, hx2]
              exact ⟨hfL, ⟨Or.inl rfl, trivial, h1W, hidx1W⟩,
                by rw [hmc]; linarith only [hml, hs0Max, hExp]⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr⟩ hf' hfr => by
              have hev : (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 16).eval cfg witBits
                  s.mem (readEnv fp 16 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hupd : Function.update (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                  cInInit outPtr q7.2 idx pVal xi yi q6.2 q4.2 q5.2) 9 (idx + 1) =
                  qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                    cInInit outPtr nxt.2.1 (idx + 1) pVal xi yi q6.2 q4.2 q5.2 := by
                rw [hQ7.2.1]; exact qbAddVecEnv_upd9 ..
              rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
              have hmc : (MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 16).memCost = 12 := rfl
              have hExp : n + 3056 + idx * 3028 + 12 + 10 = n + 50 + (idx + 1) * 3028 := by ring
              have hVarS' : Var s' = n - (idx + 1) := by
                have hg := hf'.1.2.2.2 ⟨9, by decide⟩
                simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
              have hml' := hf'.2.2; rw [hmc, hExp] at hml'
              have hbm' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates nxt.1 := by
                rw [← hQ7.1]
                exact builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL
              have hDisjX : ∀ j, j < xs.length → ¬ (fp ≤ xsPtr + j ∧ xsPtr + j < fp + 16) :=
                fun j hj => by have hx1 := hxsOrig.1; omega
              have hDisjY : ∀ j, j < ys.length → ¬ (fp ≤ ysPtr + j ∧ ysPtr + j < fp + 16) :=
                fun j hj => by have hy1 := hysOrig.1; omega
              have hOutFp : fp + 16 ≤ outPtr := by linarith only [hfpS0, hOutS0]
              have hCurL : cur.2.2.length = idx := by rw [hCurStats.2.2.2.1, hTakeLen]
              refine ⟨⟨idx + 1, pVal, xi, yi, q6.2, q4.2, q5.2, hidx, le_trans hlS hfr.1,
                ⟨hf'.1, hf'.2.1, hml'⟩, hm0, hbm',
                arrOk_frameDisj hfr hDisjX hxaL, arrOk_frameDisj hfr hDisjY hyaL,
                qbAddVec_arr_step hfr hlS hidx hOutFp (fun j hj => (hm0 j hj).2) hCurL hQ7.2.2
                  hpr⟩, by rw [hVarS', hVarSc]; omega⟩))
      have hC3to7 : MiniStateOk lib
          (seqMini (qbAddVecCall qbGateOff 13 (.var 11) (.var 12) (.const 8))
            (seqMini (qbAddVecCall qbGateOff 14 (.var 11) (.var 8) (.const 8))
              (seqMini (qbAddVecCall qbGateOff 15 (.var 12) (.var 8) (.const 8))
                (seqMini (qbAddVecCall qbGateOff 13 (.var 13) (.var 14) (.const 14))
                  (seqMini (qbAddVecCall qbGateOff 8 (.var 13) (.var 15) (.const 14))
                    (seqMini ((MiniExpr.bin .add (.var 9) (.const 1) : MiniExpr 16).compile 0)
                      (setLocalProg 0 9)))))))
          cfg dataBits witBits
          (Inv0 cur.2.1 pVal xi yi q1.2 q2.2 t30 (n + 1006 + idx * 3028) q2.1 true)
          (fun s' => LoopInv s' ∧ Var s' < Var ms')
          (220 + (220 + (220 + (220 + (220 + 11))))) :=
        qbAddVec_gates3to7 (q12 := q1.2) Inv0 (fun s' => LoopInv s' ∧ Var s' < Var ms')
        hxiP.2.2 hyiP.2.2 hCurCInW hGL hNW hQ2S hQ3S hQ4S hQ5S hQ6S rfl rfl rfl rfl rfl
        hMul3028 hMulN3049 mkG hInc
      exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_seq hSP (miniStateOk_seq hLdX (miniStateOk_seq hLdY (miniStateOk_seq hC1
          (miniStateOk_seq hC2 (miniStateOk_seq hSt hC3to7)))))))
        he' hc' hrel' hlen' hpc' ⟨hlenS, hf, hbm, hxa, hya, fun j hj => by
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj
          rw [dif_pos hj]; exact hpref j hj⟩ hcont'
    have hLoop : MiniStateOk lib (whileMini (qbAddVecCond.compile 0) stepProg)
        cfg dataBits witBits LoopInv LoopPost ((n + 1) * 1630) :=
      qbAddVec_while hxsL hysL hnwW hs0Max hBodyOk
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 7 : MiniExpr 16).compile 0) freeFrameProg)
        cfg dataBits witBits LoopPost
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 16)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBAddVecCInPost cfg orig.mem argsL s'.mem res) 6 := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨a, b0, c, d, e, f, hlp⟩ hcont'
      let cur := (xs.zip ys).reverse.foldl qbAddStep (qb, cInInit, [])
      have hR : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
        mutStateOk_returnExpr_shrink (lib := lib) hSM hMutB
        (P := fun s => outPtr + n ≤ s.mem.length ∧
          St cur.2.1 n a b0 c d e f (n + 68 + n * 3028) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates cur.1 ∧
          ArrOk cfg s.mem outPtr cur.2.2.reverse)
        (e := (.var 7 : MiniExpr 16)) (envOf := readEnv fp 16) (Δ := n + 68 + n * 3028)
        (PostMem := fun _ a m' r' => QBAddVecCInPost cfg orig.mem a m' r') (args := argsL)
        (fun s ⟨_, hf, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbAddVecBodyMem] at hs0Max
          have hmc : (MiniExpr.var 7 : MiniExpr 16).memCost = 8 := rfl
          have hMulN : n * 3028 ≤ n * 3049 := Nat.mul_le_mul_left n (by decide)
          have hExp : n + 68 + n * 3028 + 8 + 12 ≤ n * 3050 + 200 := by omega
          exact ⟨hf, trivial, by omega⟩)
        (fun s s' ⟨hlS, hf, hbm, hao⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 7 : MiniExpr 16).eval cfg witBits s.mem (readEnv fp 16 s) =
              outPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, cInInit, outPtr, rfl, rfl,
            le_trans hfrOrig.1 hOutS0, fun qb1 xs1 ys1 hxl hyl hxa hya hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          have hxsEq : xs1 = xs := List.ext_getElem (hxl.trans hxsL.symm) fun j hj1 hj2 =>
            (hxa.2.2 j hj1).2.1.symm.trans (hxsOrig.2.2 j hj2).2.1
          have hysEq : ys1 = ys := List.ext_getElem (hyl.trans hysL.symm) fun j hj1 hj2 =>
            (hya.2.2 j hj1).2.1.symm.trans (hysOrig.2.2 j hj2).2.1
          subst hqbEq hxsEq hysEq
          exact ⟨arrOk_frameFalse hfrSelf hao, builderMemOk_frameFalse hfrSelf hbm⟩)
      refine (miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
        (by decide) hR) he' hc' hrel' hlen' hpc' hlp hcont'
      have hmc : (MiniExpr.var 7 : MiniExpr 16).memCost = 8 := rfl
      have hMulN : n * 3028 ≤ n * 3049 := Nat.mul_le_mul_left n (by decide)
      have hExp : n + 68 + n * 3028 + 8 + 4 ≤ n * 3050 + 200 := by omega
      have hBM : bodyMem argsL = qbAddVecBodyMem n := rfl
      exact ⟨res, hok, hfr, by rw [hBM]; dsimp only [qbAddVecBodyMem]; omega, hpost⟩
    have hBudT : 9 + (6 + ((n + 1) * 1630 + 6)) ≤ n * 1650 + 1680 := by omega
    intro code_ hxt_
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hBudT
      (miniStateOk_seq hSC (miniStateOk_seq hSIdx (miniStateOk_seq
        (miniStateOk_mono (fun _ ⟨hl, hf, hm0, hbm, hxa, hya⟩ => ⟨0, 0, 0, 0, 0, 0, 0,
          Nat.zero_le _, hl, by simpa using hf, hm0, by simpa using hbm, hxa, hya,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩) (fun _ h => h) le_rfl hLoop) hRet))))
      hxt_
  have hBodyAll : MiniStateOk lib (qbAddVecCInBEBody qbGateOff) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 16 s0
          (qbAddVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n cInInit 0 0 0 0 0 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 16)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBAddVecCInPost cfg orig.mem argsL s'.mem res)
      (bodyTime argsL) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [bodyTime, qbAddVecBodyTime, argsL, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]; omega)
      (miniStateOk_seq hAl (fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨outPtr, Mut', hSM, hO, hL, hf', hm0, hbm, hxa, hya⟩ hcont' =>
        (hAfterAlloc outPtr Mut' hSM hO) he' hc' hrel' hlen' hpc'
          ⟨hL, hf', fun j hj => ⟨(hm0 j hj).1, (hm0 j hj).2.1⟩, hbm, hxa, hya⟩ hcont'))
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hxs0, hmsEq ▸ hys0⟩ hcont

theorem qb_callAddVecCIn {lib : List MiniInstr} {qbGateOff qbAddOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hAdd : MiniMutSubSpec (qbAddVecCInBECode qbGateOff) lib qbAddOff cfg dataBits witBits
      builderMutOf (QBAddVecCInPre cfg) (QBAddVecCInPost cfg)
      (fun a => qbAddVecMem (a.getD 5 0)) (fun a => qbAddVecTime (a.getD 5 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {xsE ysE nE cInE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxLen : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg, xsE, ysE, nE, cInE] ≤ 56)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg, xsE, ysE, nE, cInE] ≤ 28)
    (hP : ∀ s, P s → ∃ qb xs ys,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let ysPtr := ysE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      let cInInit := cInE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      xsE.safe cfg witBits s.mem env ∧ ysE.safe cfg witBits s.mem env ∧
      nE.safe cfg witBits s.mem env ∧ cInE.safe cfg witBits s.mem env ∧
      n ≤ maxLen ∧ cInInit < 2 ^ cfg.W ∧ xs.length = n ∧ ys.length = n ∧
      ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (ysPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 7 * n ≤ maxGates ∧ qb.nextWire + 7 * n < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxLen * 3050 + 400 ≤ cfg.maxMem)
    (hQ : ∀ s s' outPtr qb xs ys, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let ysPtr := ysE.eval cfg witBits s.mem env
      let cInInit := cInE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      xs.length = n → ys.length = n →
      ArrOk cfg s.mem xsPtr xs → ArrOk cfg s.mem ysPtr ys →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', outWs) := qAddVecCInBE qb xs ys cInInit
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut outPtr)
        vs cs (Δ + maxLen * 3050 + 390) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      s.mem.length ≤ outPtr →
      ArrOk cfg s'.mem outPtr outWs →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg, xsE, ysE, nE, cInE])
        (seqMini [⟨.call, qbAddOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxLen * 1650 + 1780) := by
  let argEs : List (MiniExpr K) := [.var bReg, .var gReg, .var mReg, xsE, ysE, nE, cInE]
  have hAM : argsMemCost argEs ≤ 56 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 28 := hArgsTime
  have hTm : argsTimeCost argEs + (maxLen * 1650 + 1745) + 7 ≤ maxLen * 1650 + 1780 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hAdd (fun _ _ _ hfr => qbAddVecCInPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbAddVecCInPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbAddVecCInPost_frame h01)
    (fun _ _ _ _ _ _ hfp0 hdisj hfr => qbAddVecCInPost_set hfp0 hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxLen * 3050 + 320) (maxTime := maxLen * 1650 + 1745)
    (fun s hs => by
      obtain ⟨qb, xs, ys, hf, hxs, hys, hns, hcs, hle, hcW, hxl, hyl, hxa, hya, hxd, hyd, hqb,
        hng, hnw, hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            ysE.eval cfg witBits s.mem (envOf s), nE.eval cfg witBits s.mem (envOf s),
            cInE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hxs, hys, hns, hcs]
      refine ⟨hf, hSafe, fun a ha => ?_,
        ⟨_, _, _, _, _, _, _, qb, xs, ys, hEv, hcW, hxl, hyl, hxa, hya, hxd, hyd, hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbAddVecMem, qbAddVecBodyMem]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbAddVecTime, qbAddVecBodyTime]; nlinarith,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbAddVecMem, qbAddVecBodyMem] at hmm ⊢; nlinarith⟩
      dsimp only [builderMutOf] at ha; rw [hEv] at ha; exact hmut a (by simpa using ha))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, xs, ys, _, _, _, _, _, _, _, hxl, hyl, hxa, hya, _, _, hqb, _, _, _, _⟩ :=
        hP s hs
      rcases hpost with ⟨bP, gP, mG, xP, yP, n', cI', oP, ha, hr, ho, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            ysE.eval cfg witBits s.mem (envOf s), nE.eval cfg witBits s.mem (envOf s),
            cInE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      subst e0 e1 e2 e3 e4 e5 e6
      rw [hr] at hf'
      have hres := hfn qb xs ys hxl hyl hxa hya hqb
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut oP) vs cs (Δ + maxLen * 3050 + 390) s' :=
        ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' oP qb xs ys hs hxl hyl hxa hya hqb hf'' hfr' ho hres.1 hres.2))) hxt_

theorem mutFrameInv_mono_delta {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} {Δ1 Δ2 : ℕ} {s : MiniState} (hle : Δ1 ≤ Δ2)
    (h : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ1 s) :
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ2 s :=
  ⟨h.1, h.2.1, le_trans h.2.2 (Nat.add_le_add_left hle _)⟩

theorem arrOk_replicate_zero {cfg : MiniCfg} {mem : List ℕ} {ptr n : ℕ}
    (hlen : ptr + n ≤ mem.length) (hW : ptr + n < 2 ^ cfg.W)
    (hM : ∀ j, j < n → ptr + j ≠ cfg.M ∧ mem.getD (ptr + j) 0 = 0) :
    ArrOk cfg mem ptr (List.replicate n 0) := by
  refine ⟨by simpa using hlen, by simpa using hW, fun j hj => ?_⟩
  simp only [List.length_replicate] at hj
  have h1 := hM j hj
  have h0W : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  rw [List.getElem_replicate]
  exact ⟨h1.1, h1.2, h0W⟩

def qSubNotStep (acc : QCircuitBuilder × List ℕ) (y : ℕ) : QCircuitBuilder × List ℕ :=
  let (bi, ny) := qBuildGateMask acc.1 y y 3
  (bi, acc.2 ++ [ny])

theorem qSubNotStep_stats (b : QCircuitBuilder) (ys : List ℕ) :
    (ys.foldl qSubNotStep (b, [])).1.gates.length = b.gates.length + ys.length ∧
    (ys.foldl qSubNotStep (b, [])).1.nextWire = b.nextWire + ys.length ∧
    (ys.foldl qSubNotStep (b, [])).2.length = ys.length ∧
    ∀ j (hj : j < (ys.foldl qSubNotStep (b, [])).2.length),
      (ys.foldl qSubNotStep (b, [])).2[j]'hj < b.nextWire + ys.length := by
  induction ys using List.reverseRecOn with
  | nil => exact ⟨by simp, by simp, by simp, fun j hj => by simp at hj⟩
  | append_singleton qs y ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize qs.foldl qSubNotStep (b, []) = cur at ih ⊢
    dsimp only [qSubNotStep, qBuildGateMask, qBuildGate]
    simp only [List.length_append, List.length_singleton] at ih ⊢
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    refine ⟨by rw [ih1]; ring, by rw [ih2]; ring, by rw [ih3], fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · rw [List.getElem_append_left hlt]
      have := ih4 j hlt; omega
    · rw [List.getElem_append_right heq.ge]
      have h2 : j - cur.2.length = 0 := by rw [heq, Nat.sub_self]
      simp only [h2, List.getElem_singleton]; rw [ih2]; omega

theorem qBuildSubVecBE_eq (b : QCircuitBuilder) (xs ys : List ℕ) :
    qBuildSubVecBE b xs ys =
      let (b1, negYs) := ys.foldl qSubNotStep (b, [])
      qAddVecCInBE b1 xs negYs 1 := by
  dsimp only [qBuildSubVecBE, qAddVecCInBE]
  have hf1 : (fun (acc : QCircuitBuilder × List ℕ) y =>
      let (bi, ny) := qBuildNot acc.1 y; (bi, acc.2 ++ [ny])) = qSubNotStep := by
    funext acc y; dsimp only [qSubNotStep]; rw [qBuildNot_eq_mask]
  have hf2 : (fun (acc : QCircuitBuilder × ℕ × List ℕ) p =>
      let (b0, cIn, rev) := acc
      let (b1, xXy) := qBuildXor b0 p.1 p.2
      let (b2, sumB) := qBuildXor b1 xXy cIn
      let (b3, ab) := qBuildAnd b2 p.1 p.2
      let (b4, ac) := qBuildAnd b3 p.1 cIn
      let (b5, bc) := qBuildAnd b4 p.2 cIn
      let (b6, abAc) := qBuildOr b5 ab ac
      let (b7, cOut) := qBuildOr b6 abAc bc
      (b7, cOut, rev ++ [sumB])) = qbAddStep := by
    funext acc p; exact (qbAddStep_eq acc p).symm
  rw [hf1, hf2]

/-- Big-endian vector subtraction `qBuildSubVecBE qb xs ys`.
Args: `[bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n]`.
Locals (`K = 10`): `0..5: args, 6: negPtr, 7: idx, 8: wy, 9: outPtr`. -/
def qbSubVecCond : MiniExpr 10 := .bin .lt (.var 7) (.var 5)

def qbSubVecNotCall (qbGateOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 0, .var 1, .var 2, .var 8, .var 8, .const 3] : List (MiniExpr 10)))
    (seqMini [⟨.call, qbGateOff⟩] (setLocalProg 0 9))

def qbSubVecBody (qbGateOff qbAddVecOff : ℕ) : List MiniInstr :=
  let al := seqMini ((MiniExpr.var 5 : MiniExpr 10).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 6))
  let sIdx := seqMini ((MiniExpr.const 0 : MiniExpr 10).compile 0) (setLocalProg 0 7)
  let ldY := seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 10).compile 0)
    (setLocalProg 0 8)
  let cNot := qbSubVecNotCall qbGateOff
  let st := seqMini ((MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 10).compile 0)
    (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 1) [⟨.store, 0⟩])
  let inc := seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).compile 0)
    (setLocalProg 0 7)
  let lp := whileMini (qbSubVecCond.compile 0)
    (seqMini ldY (seqMini cNot (seqMini st inc)))
  let cAdd := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 3, .var 6, .var 5, .const 1] : List (MiniExpr 10)))
    (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 9))
  let ret := seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg
  seqMini al (seqMini sIdx (seqMini lp (seqMini cAdd ret)))

def qbSubVecBECode (qbGateOff qbAddVecOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 10) (qbSubVecBody qbGateOff qbAddVecOff)

def qbSubVecBodyMem (n : ℕ) : ℕ := n * 3600 + 600
def qbSubVecBodyTime (n : ℕ) : ℕ := n * 2000 + 2150
def qbSubVecMem (n : ℕ) : ℕ := 10 + 4 + 14 * 6 + qbSubVecBodyMem n
def qbSubVecTime (n : ℕ) : ℕ := 2 + 6 * 6 + qbSubVecBodyTime n

def qbSubVecEnv (bPtr gatesPtr maxGates xsPtr ysPtr n negPtr idx wy outPtr : ℕ) : Fin 10 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => xsPtr
  | ⟨4, _⟩ => ysPtr
  | ⟨5, _⟩ => n
  | ⟨6, _⟩ => negPtr
  | ⟨7, _⟩ => idx
  | ⟨8, _⟩ => wy
  | ⟨9, _⟩ => outPtr

def QBSubVecBEPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr ysPtr n qb xs ys,
    args = [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n] ∧
    xs.length = n ∧ ys.length = n ∧
    ArrOk cfg mem xsPtr xs ∧ ArrOk cfg mem ysPtr ys ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (ysPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 8 * n ≤ maxGates ∧ qb.nextWire + 8 * n < 2 ^ cfg.W

def QBSubVecBEPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr ysPtr n outPtr,
    args = [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n] ∧ res = [outPtr] ∧
    m0.length ≤ outPtr ∧
    ∀ qb xs ys, xs.length = n → ys.length = n →
      ArrOk cfg m0 xsPtr xs → ArrOk cfg m0 ysPtr ys →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', outWs) := qBuildSubVecBE qb xs ys
      ArrOk cfg mem outPtr outWs ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbSubVecBEPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBSubVecBEPre cfg m0.mem args) :
    QBSubVecBEPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, qb, xs, ys, ha, hxl, hyl, hxa, hya, hxd, hyd,
    hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, xP, yP, n, qb, xs, ys, ha, hxl, hyl, arrOk_frameFalse hfr hxa,
    arrOk_frameFalse hfr hya, hxd, hyd, builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbSubVecBEPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBSubVecBEPre cfg m.mem args) :
    QBSubVecBEPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbSubVecBEPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbSubVecBEPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBSubVecBEPost cfg m1.mem args m2.mem res) :
    QBSubVecBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, oP, ha, hr, ho, hfn⟩
  exact ⟨bP, gP, mG, xP, yP, n, oP, ha, hr, le_trans h01.1 ho,
    fun qb xs ys hxl hyl hxa hya hqb =>
      hfn qb xs ys hxl hyl (arrOk_frameFalse h01 hxa) (arrOk_frameFalse h01 hya)
        (builderMemOk_frameFalse h01 hqb)⟩

theorem qbSubVecBEPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hfp0 : fp + K ≤ m0.mem.length)
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBSubVecBEPost cfg m0.mem args m1.mem res) :
    QBSubVecBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, yP, n, oP, ha, hr, ho, hfn⟩
  refine ⟨bP, gP, mG, xP, yP, n, oP, ha, hr, ho, fun qb xs ys hxl hyl hxa hya hqb => ?_⟩
  have h1 := hfn qb xs ys hxl hyl hxa hya hqb
  refine ⟨arrOk_frameDisj hfr (fun j hj => by omega) h1.1,
    builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbSubVecBE_execOk {lib : List MiniInstr} {qbGateOff qbAddVecOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hGate : MiniMutSubSpec qbGateCode lib qbGateOff cfg dataBits witBits builderMutOf
      (QBGatePre cfg) (QBGatePost cfg) (fun _ => qbGateMem) (fun _ => qbGateTime))
    (hAdd : MiniMutSubSpec (qbAddVecCInBECode qbGateOff) lib qbAddVecOff cfg dataBits witBits
      builderMutOf (QBAddVecCInPre cfg) (QBAddVecCInPost cfg)
      (fun a => qbAddVecMem (a.getD 5 0)) (fun a => qbAddVecTime (a.getD 5 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbSubVecBECode qbGateOff qbAddVecOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBSubVecBEPre cfg s.mem args ∧
          s.mem.length + qbSubVecMem (args.getD 5 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbSubVecMem (args.getD 5 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBSubVecBEPost cfg s.mem args s'.mem res)
        (fun _ => qbSubVecTime (args.getD 5 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbSubVecBodyMem (a.getD 5 0)
  let bodyTime : List ℕ → ℕ := fun a => qbSubVecBodyTime (a.getD 5 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 6) (K := 10) bodyMem
    bodyTime (MutOf := builderMutOf) (PreMem := QBSubVecBEPre cfg) (PostMem := QBSubVecBEPost cfg)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, qb, xs, ys, rfl,
    hxsL, hysL, hxsOrig, hysOrig, hxsD, hysD, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hxs0 := arrOk_frameFalse hfrOrig hxsOrig
  have hys0 := arrOk_frameFalse hfrOrig hysOrig
  have henv0 : (fun j : Fin 10 =>
      ([bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n] : List ℕ).getD j.1 0) =
      qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbSubVecBodyMem n ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h32W : 32 ≤ 2 ^ cfg.W := le_trans (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h3W : 3 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) h32W
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n]
  have hBM_mut' : ∀ (Mut' : ℕ → Prop), (∀ a, Mut a → Mut' a) → ∀ a,
      BuilderMut bPtr gatesPtr maxGates a →
      Mut' a ∧ ¬ (fp ≤ a ∧ a < fp + 10) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun Mut' hSM a ha => ⟨hSM a (hmut0 a ha), by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  have hAl : MiniStateOk lib
      (seqMini ((MiniExpr.var 5 : MiniExpr 10).compile 0) (seqMini [⟨.alloc,
        0⟩] (setLocalProg 0 6)))
      cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 10 s0
          (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
      (fun s => ∃ negPtr Mut', (∀ a, Mut a → Mut' a) ∧ s0.mem.length ≤ negPtr ∧
        negPtr + n ≤ s.mem.length ∧
        MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 10 s0
          (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr 0 0 0) vs cs (n + 20) s ∧
        (∀ j, j < n → Mut' (negPtr + j) ∧ negPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 10 :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
      (mutStateOk_allocSet_le (i := 6) (lenE := .var 5) (envOf := readEnv fp 10) (Δ := 0)
        (fun s ⟨hf, _, _, _⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have := hf.2.2; dsimp only [qbSubVecBodyMem] at hs0Max
          have hmc : (MiniExpr.var 5 : MiniExpr 10).memCost = 8 := rfl
          dsimp only [MiniExpr.eval, qbSubVecEnv]
          exact ⟨hf, trivial, by rw [hmc]; omega⟩)
        (fun s s' ptr ⟨hf, hbm, hxa, hya⟩ hp1 hpLen hf' hfr hz => by
          have hev5 : (MiniExpr.var 5 : MiniExpr 10).eval cfg witBits s.mem (readEnv fp 10 s) =
              n := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev5] at hpLen hz
          have hupd : Function.update
              (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0) 6 ptr =
              qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n ptr 0 0 0 := by
            funext j; fin_cases j <;> rfl
          have hmc : (MiniExpr.var 5 : MiniExpr 10).memCost = 8 := rfl
          have hev5' : (MiniExpr.var 5 : MiniExpr 10).eval cfg witBits s.mem
              (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0) = n := rfl
          rw [miniFrameOk_readEnv_eq hf.1, hev5', hupd] at hf'
          have hBM' := builderMemOk_frameDisj hfr (fun a ha => by
            have := hMutB a (hmut0 a ha); omega) hbm
          have hXS' := arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa
          have hYS' := arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya
          refine ⟨ptr, fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n), fun _ h => Or.inl h,
            le_trans hf.2.1.1 hp1, hpLen, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, fun j hj =>
            ⟨Or.inr (by omega), by
              have := hfpMin; have := cfg.minAddr_ge; have := hf.2.1.1; omega⟩,
            hBM', hXS', hYS'⟩))
  let hAfterAlloc : ∀ (negPtr : ℕ) (Mut' : ℕ → Prop),
      (∀ a, Mut a → Mut' a) → s0.mem.length ≤ negPtr →
      MiniStateOk lib
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 10).compile 0) (setLocalProg 0 7))
          (seqMini (whileMini (qbSubVecCond.compile 0)
              (seqMini (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 7)) :
                    MiniExpr 10).compile 0) (setLocalProg 0 8))
                (seqMini (qbSubVecNotCall qbGateOff)
                  (seqMini (seqMini ((MiniExpr.bin .add (.var 6) (.var 7) :
                        MiniExpr 10).compile 0) (seqMini ((MiniExpr.var 9 :
                        MiniExpr 10).compile 1) [⟨.store, 0⟩]))
                    (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) :
                        MiniExpr 10).compile 0) (setLocalProg 0 7))))))
            (seqMini (seqMini (compileArgs 0
                    ([.var 0, .var 1, .var 2, .var 3, .var 6,
                      .var 5, .const 1] : List (MiniExpr 10)))
                  (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 9)))
              (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg))))
        cfg dataBits witBits
        (fun s => negPtr + n ≤ s.mem.length ∧
          MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 10 s0
            (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr 0 0 0) vs cs (n + 20) s ∧
          (∀ j, j < n → Mut' (negPtr + j) ∧ negPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 10)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBSubVecBEPost cfg orig.mem argsL s'.mem res)
        (n * 1950 + 2100) := by
    intro negPtr Mut' hSM hNegS0
    let St := fun idx wy outV Δ s =>
      MutFrameInv cfg Mut' (builderMutOf argsL) dataBits witBits fp 10 s0
        (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr idx wy outV) vs cs Δ s
    have hSIdx : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 10).compile 0) (setLocalProg 0 7))
        cfg dataBits witBits
        (fun s => negPtr + n ≤ s.mem.length ∧ St 0 0 0 (n + 20) s ∧
          (∀ j, j < n → Mut' (negPtr + j) ∧ negPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
        (fun s => negPtr + n ≤ s.mem.length ∧ St 0 0 0 (n + 32) s ∧
          (∀ j, j < n → Mut' (negPtr + j) ∧ negPtr + j ≠ cfg.M) ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
          ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys) 8 :=
      miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
        (mutStateOk_setVar (i := 7) (e := .const 0) (envOf := readEnv fp 10) (Δ := n + 20)
          (fun s ⟨_, hf, _⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbSubVecBodyMem] at hs0Max
            have hmc : (MiniExpr.const 0 : MiniExpr 10).memCost = 2 := rfl
            exact ⟨hf, Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)), by omega⟩)
          (fun s s' ⟨hlS, hf, hm0, hbm, hxa, hya⟩ hf' hfr => by
            have hev : (MiniExpr.const 0 : MiniExpr 10).eval cfg witBits s.mem
                (readEnv fp 10 s) = 0 := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
            have hupd : Function.update
                (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr 0 0 0) 7 0 =
                qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr 0 0 0 := by
              funext j; fin_cases j <;> rfl
            rw [hev, miniFrameOk_readEnv_eq hf.1, hupd] at hf'
            have hmc : (MiniExpr.const 0 : MiniExpr 10).memCost = 2 := rfl
            refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hm0,
              builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbm,
              arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa,
              arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hya⟩))
    let LoopInv : MiniState → Prop := fun s =>
      ∃ (idx wy0 out0 : ℕ) (hleIdx : idx ≤ n), negPtr + n ≤ s.mem.length ∧
        St idx wy0 out0 (n + 32 + idx * 506) s ∧
        (∀ j, j < n → Mut' (negPtr + j) ∧ negPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (ys.take idx |>.foldl qSubNotStep (qb,
          [])).1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        ∀ j (hj : j < idx),
          s.mem.getD (negPtr + j) 0 =
            (ys.take idx |>.foldl qSubNotStep (qb, [])).2[j]'(by
              have hs := (qSubNotStep_stats qb (ys.take idx)).2.2.1
              rw [hs, List.length_take, hysL, Nat.min_eq_left hleIdx]; exact hj)
    let BodyPre : MiniState → Prop := fun s =>
      ∃ (idx wy0 out0 : ℕ) (hltIdx : idx < n), negPtr + n ≤ s.mem.length ∧
        St idx wy0 out0 (n + 50 + idx * 506) s ∧
        (∀ j, j < n → Mut' (negPtr + j) ∧ negPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (ys.take idx |>.foldl qSubNotStep (qb,
          [])).1 ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        ∀ j (hj : j < idx),
          s.mem.getD (negPtr + j) 0 =
            (ys.take idx |>.foldl qSubNotStep (qb, [])).2[j]'(by
              have hs := (qSubNotStep_stats qb (ys.take idx)).2.2.1
              rw [hs, List.length_take, hysL, Nat.min_eq_left (Nat.le_of_lt hltIdx)]
              exact hj)
    let LoopPost : MiniState → Prop := fun s =>
      ∃ wy0 out0, negPtr + n ≤ s.mem.length ∧
        St n wy0 out0 (n * 507 + 50) s ∧
        (∀ j, j < n → Mut' (negPtr + j) ∧ negPtr + j ≠ cfg.M) ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (ys.foldl qSubNotStep (qb, [])).1 ∧
        ArrOk cfg s.mem xsPtr xs ∧
        ArrOk cfg s.mem negPtr (ys.foldl qSubNotStep (qb, [])).2
    let Var : MiniState → ℕ := fun s => n - s.mem.getD (fp + 7) 0
    let stepProg := seqMini
      (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 10).compile 0)
        (setLocalProg 0 8))
      (seqMini (qbSubVecNotCall qbGateOff)
        (seqMini (seqMini ((MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 10).compile 0)
            (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
          (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).compile 0)
            (setLocalProg 0 7))))
    have hBodyOk : MiniExecBlockOk lib stepProg cfg dataBits witBits
        BodyPre (fun sc s' => LoopInv s' ∧ Var s' < Var sc) (fun _ => 260) := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
        ⟨idx, wy0, out0, hidx, hlenS, hf, hm0, hbm, hxa, hya, hpref⟩ hcont'
      have hVarSc : Var ms' = n - idx := by
        have hg := hf.1.2.2.2 ⟨7, by decide⟩
        simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
      let yi := ys[idx]'(by rw [hysL]; exact hidx)
      let cur := (ys.take idx).foldl qSubNotStep (qb, [])
      let nxt := (ys.take (idx + 1)).foldl qSubNotStep (qb, [])
      have hTakeLen : (ys.take idx).length = idx := by rw [List.length_take, hysL]; omega
      have hCurStats := qSubNotStep_stats qb (ys.take idx)
      have hTakeSucc : ys.take (idx + 1) = ys.take idx ++ [yi] :=
        List.take_succ_eq_append_getElem (by rw [hysL]; exact hidx)
      have hNxtEq : nxt = qSubNotStep cur yi := by
        dsimp only [nxt, cur]; rw [hTakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let q1 := qBuildGateMask cur.1 yi yi 3
      have hQ1 : q1.1 = nxt.1 ∧ nxt.2 = cur.2 ++ [q1.2] := by
        rw [hNxtEq]; simp [qSubNotStep, q1]
      have hyiP := hya.2.2 idx (by rw [hysL]; exact hidx)
      have hQ1W : q1.2 < 2 ^ cfg.W := by
        have : q1.2 = cur.1.nextWire := rfl
        have hcw : cur.1.nextWire = qb.nextWire + idx := by
          dsimp only [cur]; rw [hCurStats.2.1, hTakeLen]
        omega
      let Inv0 := fun idxA wyA outA ΔA qbA kPr (s : MiniState) =>
        negPtr + n ≤ s.mem.length ∧ St idxA wyA outA ΔA s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qbA ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
        (∀ j (hj : j < idx),
          s.mem.getD (negPtr + j) 0 = cur.2[j]'(by rw [hCurStats.2.2.1, hTakeLen]; exact hj)) ∧
        (kPr = true → s.mem.getD (negPtr + idx) 0 = q1.2)
      have hLdY : MiniStateOk lib
          (seqMini ((MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 10).compile 0)
            (setLocalProg 0 8)) cfg dataBits witBits
          (Inv0 idx wy0 out0 (n + 50 + idx * 506) cur.1 false)
          (Inv0 idx yi out0 (n + 80 + idx * 506) cur.1 false) 15 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 8) (e := .load (.bin .add (.var 4) (.var 7)))
            (envOf := readEnv fp 10) (Δ := n + 50 + idx * 506)
            (fun s ⟨_, hfL, _, _, hyaL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbSubVecBodyMem] at hs0Max
              have hMul506 : idx * 506 + 506 ≤ n * 506 := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 506 hidx
              have hMulN : n * 506 ≤ n * 3599 := Nat.mul_le_mul_left n (by decide)
              have hExp : n + 50 + idx * 506 + 34 ≤ n * 3600 + 600 := by omega
              have hmc : (MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 10).memCost =
                  20 := rfl
              have hAddW : ysPtr + idx < 2 ^ cfg.W := by
                have := hyaL.2.1; rw [← hysL] at hidx; omega
              have hAddL : ysPtr + idx < s.mem.length := by
                have := hyaL.1; rw [← hysL] at hidx; omega
              exact ⟨hfL, ⟨⟨by simp [isMiniBinOp], trivial, trivial, hAddW⟩, hAddL, hyiP.1⟩,
                by omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr, _⟩ hf' hfr => by
              have hyp := hyaL.2.2 idx (by rw [hysL]; exact hidx)
              have hev : (MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 10).eval cfg
                  witBits s.mem (readEnv fp 10 s) = yi := by
                rw [miniFrameOk_readEnv_eq hfL.1]; exact hyp.2.1
              have hupd : Function.update
                  (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr idx wy0 out0)
                  8 yi =
                  qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr idx yi out0 := by
                funext j; fin_cases j <;> rfl
              rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
              have hmc : (MiniExpr.load (.bin .add (.var 4) (.var 7)) : MiniExpr 10).memCost =
                  20 := rfl
              refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
                builderMemOk_frameDisj hfr (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL,
                arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL,
                fun j hj => by
                  have hg := hfr.2 (negPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                  exact hpr j hj,
                fun h => absurd h (by decide)⟩))
      have hCNot : MiniStateOk lib (qbSubVecNotCall qbGateOff) cfg dataBits witBits
          (Inv0 idx yi out0 (n + 80 + idx * 506) cur.1 false)
          (Inv0 idx yi q1.2 (n + 490 + idx * 506) q1.1 false) 220 :=
        qb_callGate hGate (iOut := 9) (bReg := 0) (gReg := 1) (mReg := 2)
          (w1E := .var 8) (w2E := .var 8) (maskE := .const 3)
          (envOf := readEnv fp 10) (Δ := n + 80 + idx * 506)
          (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
          (fun s ⟨_, hfL, hbmL, _, _, _⟩ => by
            refine ⟨cur.1, ?_⟩
            rw [miniFrameOk_readEnv_eq hfL.1]
            have := hfL.2.2; dsimp only [qbSubVecBodyMem] at hs0Max
            have hMul506 : idx * 506 + 506 ≤ n * 506 := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 506 hidx
            have hMulN : n * 506 ≤ n * 3599 := Nat.mul_le_mul_left n (by decide)
            have hExp : n + 80 + idx * 506 + 420 ≤ n * 3600 + 600 := by
              linarith only [hMul506, hMulN]
            have hcg : cur.1.gates.length = qb.gates.length + idx := by
              dsimp only [cur]; rw [hCurStats.1, hTakeLen]
            have hcw : cur.1.nextWire = qb.nextWire + idx := by
              dsimp only [cur]; rw [hCurStats.2.1, hTakeLen]
            have hgl : cur.1.gates.length + 1 ≤ maxGates := by omega
            have hnw : cur.1.nextWire + 1 < 2 ^ cfg.W := by omega
            have hEv3 : (MiniExpr.const 3 : MiniExpr 10).eval cfg witBits s.mem
                (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr idx yi out0) =
                3 := rfl
            exact ⟨hfL, trivial, trivial, h3W, hyiP.2.2, hyiP.2.2,
              by rw [hEv3]; decide, hbmL, hgl, hnw,
              hBM_mut' Mut' hSM, by linarith only [hfL.2.2, hs0Max, hExp]⟩)
          (fun s s' qbL ⟨hlS, hfL, hbmCur, hxaL, hyaL, hpr, _⟩ hbmL hf' hfr hbm' => by
            rw [miniFrameOk_readEnv_eq hfL.1] at hbmL hf' hbm' hfr
            have hqEq : qbL = cur.1 := builderMemOk_unique hbmL hbmCur
            subst hqEq
            dsimp only [qbSubVecEnv, MiniExpr.eval] at hf' hbm' hfr
            change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
              (qBuildGateMask cur.1 yi yi 3).1 at hbm'
            have hQ12 : cur.1.nextWire = q1.2 := rfl
            rw [hQ12] at hf'
            have hupd : Function.update (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n
                negPtr idx yi out0) 9 q1.2 =
                qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr idx yi q1.2 := by
              funext j; fin_cases j <;> rfl
            rw [hupd] at hf'
            refine ⟨le_trans hlS hfr.1, ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hbm',
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hbmA | hfpA)
                · exact hxsD j (by rw [← hxsL]; exact hj) hbmA
                · have := hxsOrig.1; omega) hxaL,
              arrOk_frameDisj hfr (fun j hj => by
                rintro (hbmA | hfpA)
                · exact hysD j (by rw [← hysL]; exact hj) hbmA
                · have := hysOrig.1; omega) hyaL,
              fun j hj => by
                have hnoB : ¬ BuilderMut bPtr gatesPtr maxGates (negPtr + j) := by
                  have hltS := builderMemOk_mut_lt hqb0 (a := negPtr + j)
                  intro hbmA; exact absurd (hltS hbmA) (by omega)
                have hnoF : ¬ (fp ≤ negPtr + j ∧ negPtr + j < fp + 10) := by omega
                have hdisjA : ¬ (BuilderMut bPtr gatesPtr maxGates (negPtr + j) ∨
                    (fp ≤ negPtr + j ∧ negPtr + j < fp + 10)) :=
                  fun h => h.elim hnoB hnoF
                have hg := hfr.2 (negPtr + j) (by omega) hdisjA (hm0 j (by omega)).2
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact hpr j hj,
              fun h => absurd h (by decide)⟩)
      have hSt : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 10).compile 0)
            (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits
          (Inv0 idx yi q1.2 (n + 490 + idx * 506) q1.1 false)
          (Inv0 idx yi q1.2 (n + 516 + idx * 506) q1.1 true) 14 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_store_le (addrE := .bin .add (.var 6) (.var 7)) (valE := .var 9)
            (envOf := readEnv fp 10) (Δ := n + 490 + idx * 506)
            (fun s ⟨hlS, hfL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbSubVecBodyMem] at hs0Max
              have hMul506 : idx * 506 + 506 ≤ n * 506 := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 506 hidx
              have hMulN : n * 506 ≤ n * 3599 := Nat.mul_le_mul_left n (by decide)
              have hExp : n + 490 + idx * 506 + 38 ≤ n * 3600 + 600 := by omega
              have ham : (MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 10).memCost = 18 := rfl
              have hvm : (MiniExpr.var 9 : MiniExpr 10).memCost = 8 := rfl
              have hSlt : s.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
              have hAddW : negPtr + idx < 2 ^ cfg.W := by omega
              have hAddL : negPtr + idx < s.mem.length := by omega
              have h6Eq : (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr idx yi q1.2)
                  6 = negPtr := rfl
              have h7Eq : (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr idx yi q1.2)
                  7 = idx := rfl
              dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
              rw [h6Eq, h7Eq]
              exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, trivial, hAddW⟩, trivial, by omega,
                (hm0 idx hidx).1, by omega, Or.inr (by omega), hAddL⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr, _⟩ hf' hlenGe hml' hpres hval' => by
              have hevA : (MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 10).eval cfg witBits
                  s.mem (readEnv fp 10 s) = negPtr + idx := by
                rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hevV : (MiniExpr.var 9 : MiniExpr 10).eval cfg witBits s.mem
                  (readEnv fp 10 s) = q1.2 := by
                rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              rw [miniFrameOk_readEnv_eq hfL.1] at hf'
              rw [hevA] at hpres hval'; rw [hevV] at hval'
              have ham : (MiniExpr.bin .add (.var 6) (.var 7) : MiniExpr 10).memCost = 18 := rfl
              have hvm : (MiniExpr.var 9 : MiniExpr 10).memCost = 8 := rfl
              have hlS' : negPtr + n ≤ s'.mem.length := le_trans hlS hlenGe
              have hBM' : BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates q1.1 := by
                refine builderMemOk_frameDisj
                  ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
                  (fun a ha hEq => by
                    rw [hEq] at ha
                    exact absurd (builderMemOk_mut_lt hqb0 ha) (by omega)) hbmL
              have hxs' : ArrOk cfg s'.mem xsPtr xs :=
                arrOk_frameDisj ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
                  (fun j hj hEq => by
                    have h1 := hxsOrig.1; have h2 := hfp; have h3 := hfpS0; have h4 := hNegS0
                    linarith only [hj, hEq, h1, h2, h3, h4]) hxaL
              have hys' : ArrOk cfg s'.mem ysPtr ys :=
                arrOk_frameDisj ⟨hlenGe, fun a ha hne => hpres a ha (fun h => hne h)⟩
                  (fun j hj hEq => by
                    have h1 := hysOrig.1; have h2 := hfp; have h3 := hfpS0; have h4 := hNegS0
                    linarith only [hj, hEq, h1, h2, h3, h4]) hyaL
              refine ⟨hlS', ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩, hBM', hxs', hys',
                fun j hj => ?_, fun _ => getElem?_some_getD hval'⟩
              have hg := hpres (negPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
              exact hpr j hj))
      have hInc : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).compile 0)
            (setLocalProg 0 7)) cfg dataBits witBits
          (Inv0 idx yi q1.2 (n + 516 + idx * 506) q1.1 true)
          (fun s' => LoopInv s' ∧ Var s' < Var ms') 11 :=
        miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
          (mutStateOk_setVar (i := 7) (e := .bin .add (.var 7) (.const 1))
            (envOf := readEnv fp 10) (Δ := n + 516 + idx * 506)
            (fun s ⟨hlS, hfL, hbmL, hxaL, _⟩ => by
              rw [miniFrameOk_readEnv_eq hfL.1]
              have := hfL.2.2; dsimp only [qbSubVecBodyMem] at hs0Max
              have hMul506 : idx * 506 + 506 ≤ n * 506 := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 506 hidx
              have hMulN : n * 506 ≤ n * 3599 := Nat.mul_le_mul_left n (by decide)
              have hExp : n + 516 + idx * 506 + 26 ≤ n * 3600 + 600 := by omega
              have hmc : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).memCost = 12 := rfl
              have hidxW : idx < 2 ^ cfg.W := by have := hxaL.2.1; omega
              exact ⟨hfL, ⟨by simp [isMiniBinOp], trivial, h1W, by
                dsimp only [MiniBinSafe, MiniExpr.eval, qbSubVecEnv]; omega⟩, by omega⟩)
            (fun s s' ⟨hlS, hfL, hbmL, hxaL, hyaL, hpr, hprIdx⟩ hf' hfr => by
              have hev : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).eval cfg witBits
                  s.mem (readEnv fp 10 s) = idx + 1 := by rw [miniFrameOk_readEnv_eq hfL.1]; rfl
              have hupd : Function.update
                  (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr idx yi q1.2)
                  7 (idx + 1) =
                  qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr (idx + 1) yi q1.2 := by
                funext j; fin_cases j <;> rfl
              rw [hev, miniFrameOk_readEnv_eq hfL.1, hupd] at hf'
              have hmc : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 10).memCost = 12 := rfl
              have hExp : n + 516 + idx * 506 + 12 + 10 = n + 32 + (idx + 1) * 506 := by ring
              have hVarS' : Var s' = n - (idx + 1) := by
                have hg := hf'.1.2.2.2 ⟨7, by decide⟩
                simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
              refine ⟨⟨idx + 1, yi, q1.2, hidx, le_trans hlS hfr.1,
                ⟨hf'.1, hf'.2.1, by have hml := hf'.2.2; rw [hmc, hExp] at hml; exact hml⟩,
                hm0,
                (by
                  rw [← hQ1.1]
                  exact builderMemOk_frameDisj hfr
                    (fun a ha => (hBM_mut' Mut' hSM a ha).2.1) hbmL),
                arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxaL,
                arrOk_frameDisj hfr (fun j hj => by have := hysOrig.1; omega) hyaL,
                fun j hj => by
                  have hg := hfr.2 (negPtr + j) (by omega) (by omega) (hm0 j (by omega)).2
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                  have hN2 : (List.foldl qSubNotStep (qb, []) (ys.take (idx + 1))).2 =
                      cur.2 ++ [q1.2] := hQ1.2
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
                  · rw [hpr j hlt]
                    simp only [hN2]
                    exact (List.getElem_append_left
                      (by rw [hCurStats.2.2.1, hTakeLen]; exact hlt)).symm
                  · subst heq
                    rw [hprIdx rfl]
                    have hLe : cur.2.length ≤ j := by rw [hCurStats.2.2.1, hTakeLen]
                    simp only [hN2, List.getElem_append_right hLe, List.getElem_singleton]⟩,
                by rw [hVarS', hVarSc]; omega⟩))
      exact (miniStateOk_seq hLdY (miniStateOk_seq hCNot (miniStateOk_seq hSt hInc)))
        he' hc' hrel' hlen' hpc' ⟨hlenS, hf, hbm, hxa, hya, hpref, fun h => absurd h (by decide)⟩
        hcont'
    have hLoop : MiniStateOk lib (whileMini (qbSubVecCond.compile 0) stepProg)
        cfg dataBits witBits LoopInv LoopPost ((n + 1) * 275) :=
      have hTs : 9 + 260 + 2 ≤ 275 := by decide
      miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
        (fun s _ => by
          have hcT : qbSubVecCond.timeCost = 9 := rfl
          have hSub : Var s ≤ n := Nat.sub_le _ _
          rw [hcT]; exact Nat.mul_le_mul (Nat.add_le_add_right hSub 1) hTs)
        (miniStateOk_whileExpr LoopInv BodyPre LoopPost Var (readEnv fp 10) qbSubVecCond 260
          vs cs
          (fun s hi => by
            rcases hi with ⟨idx, _, _, hle, _, hf, _, _, _, _, _⟩
            rw [miniFrameOk_readEnv_eq hf.1]
            have := hf.2.2; dsimp only [qbSubVecBodyMem] at hs0Max
            have hcM : qbSubVecCond.memCost = 18 := rfl
            have hMul : idx * 506 ≤ n * 506 := Nat.mul_le_mul_right 506 hle
            have hExp : n + 32 + idx * 506 + 18 + 12 ≤ n * 3600 + 600 := by omega
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
          hBodyOk
          (fun s s1 ⟨idx, w0, o0, hle, hlenS, hf, hm0, hbm, hxa, _, hpr⟩ hfr _ hfs hev0 => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hEq : idx = n := by
              change (if idx < n then 1 else 0) = 0 at hev0
              by_contra hne; rw [if_pos (by omega)] at hev0; omega
            subst idx
            have hTake : ys.take n = ys := by rw [← hysL, List.take_length]
            have hStats := qSubNotStep_stats qb ys
            have hcM : qbSubVecCond.memCost = 18 := rfl
            have hlenS1 : negPtr + n ≤ s1.mem.length := le_trans hlenS hfr.1
            have hS1W : s1.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by
              have := hf.2.2; dsimp only [qbSubVecBodyMem] at hs0Max
              have hExp : n + 32 + n * 506 + 18 ≤ n * 3600 + 600 := by omega
              omega) cfg.hMaxW
            refine ⟨w0, o0, hlenS1, ?_, hm0, ?_, arrOk_frameFalse hfr hxa, ?_⟩
            · exact ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩
            · rw [← hTake]; exact builderMemOk_frameFalse hfr hbm
            · refine ⟨by rw [hStats.2.2.1, hysL]; exact hlenS1,
                by rw [hStats.2.2.1, hysL]; exact by omega, fun q hq => ?_⟩
              rw [hStats.2.2.1, hysL] at hq
              have hm := memFrame_false_range_getD hfr
                (fun u hu => ⟨by omega, (hm0 u hu).2⟩) q hq
              have hinv := hpr q hq
              have hnwQ : (ys.foldl qSubNotStep (qb, [])).2[q]'(by
                  rw [hStats.2.2.1, hysL]; exact hq) < 2 ^ cfg.W := by
                have := hStats.2.2.2 q (by rw [hStats.2.2.1, hysL]; exact hq); omega
              exact ⟨(hm0 q hq).2, by rw [hm.2.2]; simpa only [hTake] using hinv, hnwQ⟩)
          (fun s s1 ⟨idx, w0, o0, hle, hlenS, hf, hm0, hbm, hxa, hya, hpr⟩ hfr _ hfs hevnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hLt : idx < n := by
              change (if idx < n then 1 else 0) ≠ 0 at hevnz
              by_contra hne; rw [if_neg hne] at hevnz; exact hevnz rfl
            have hcM : qbSubVecCond.memCost = 18 := rfl
            have hVs : Var s = n - idx := by
              have hg := hf.1.2.2.2 ⟨7, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            have hVs1 : Var s1 = n - idx := by
              have hg := hfs.2.2.2 ⟨7, by decide⟩
              simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]; rfl
            refine ⟨⟨idx, w0, o0, hLt, le_trans hlenS hfr.1,
              ⟨hfs, memFrame_false_to_mutFrame hf.2.1 hfr, by have := hf.2.2; omega⟩, hm0,
              builderMemOk_frameFalse hfr hbm, arrOk_frameFalse hfr hxa,
              arrOk_frameFalse hfr hya, fun j hj => ?_⟩, by omega⟩
            have hm := memFrame_false_range_getD hfr
              (fun u hu => ⟨by omega, (hm0 u hu).2⟩) j (by omega)
            rw [hm.2.2]; exact hpr j hj)
          (fun _ s' _ hi => by
            rcases hi with ⟨idx', _, _, hle', _, hf', _, _, _, _, _⟩
            have := hf'.2.2; dsimp only [qbSubVecBodyMem] at hs0Max
            have hMul : idx' * 506 ≤ n * 506 := Nat.mul_le_mul_right 506 hle'
            have hExp : n + 32 + idx' * 506 + 4 ≤ n * 3600 + 600 := by omega
            exact ⟨hf'.1.1.hLen, by omega⟩)
          (fun _ p ⟨idx, w0, o0, hlt, hl, hf, hm0, hbm, hxa, hya, hpr⟩ =>
            ⟨idx, w0, o0, hlt, hl, mutFrameInv_with_pc p hf, hm0, hbm, hxa, hya, hpr⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨idx, w0, o0, hle, hl, hf, hm0, hbm, hxa, hya, hpr⟩ =>
            ⟨idx, w0, o0, hle, hl, mutFrameInv_with_pc p hf, hm0, hbm, hxa, hya, hpr⟩)
          (fun _ p ⟨w0, o0, hl, hf, hm0, hbm, hxa, hna⟩ =>
            ⟨w0, o0, hl, mutFrameInv_with_pc p hf, hm0, hbm, hxa, hna⟩)
          (fun _ hbp => by
            rcases hbp with ⟨idx, _, _, hlt, _, hf, _, _, _, _, _⟩
            have hg := hf.1.2.2.2 ⟨7, by decide⟩
            simp only [Var, List.getD_eq_getElem?_getD, hg, Option.getD_some]
            exact Nat.sub_pos_of_lt hlt))
    set r1 := ys.foldl qSubNotStep (qb, [])
    have hR1Stats := qSubNotStep_stats qb ys
    have hCAdd : MiniStateOk lib
        (seqMini (compileArgs 0
            ([.var 0, .var 1, .var 2, .var 3, .var 6, .var 5, .const 1] : List (MiniExpr 10)))
          (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 9))) cfg dataBits witBits
        LoopPost
        (fun s => ∃ wy0 outPtr, negPtr + n ≤ s.mem.length ∧
          St n wy0 outPtr (n * 3557 + 440) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (qAddVecCInBE r1.1 xs r1.2 1).1 ∧
          s0.mem.length ≤ outPtr ∧
          ArrOk cfg s.mem outPtr (qAddVecCInBE r1.1 xs r1.2 1).2) (n * 1650 + 1780) :=
      qb_callAddVecCIn hAdd (iOut := 9) (bReg := 0) (gReg := 1) (mReg := 2)
        (xsE := .var 3) (ysE := .var 6) (nE := .var 5) (cInE := .const 1)
        (envOf := readEnv fp 10) (Δ := n * 507 + 50) (maxLen := n)
        (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
        (fun s ⟨w0, o0, hl, hf, hm0, hbm, hxa, hna⟩ => by
          refine ⟨r1.1, xs, r1.2, ?_⟩
          have hml := hf.2.2
          rw [miniFrameOk_readEnv_eq hf.1]
          dsimp only [qbSubVecBodyMem] at hs0Max
          have hMul36 : n * 3557 ≤ n * 3600 := Nat.mul_le_mul_left n (by decide)
          have hExp : n * 507 + 50 + n * 3050 + 400 ≤ n * 3600 + 600 := by
            linarith only [hMul36]
          have hgl : r1.1.gates.length + 7 * n ≤ maxGates := by
            have h1 := hR1Stats.1; rw [hysL] at h1; linarith only [h1, hngLt]
          have hnw : r1.1.nextWire + 7 * n < 2 ^ cfg.W := by
            have h2 := hR1Stats.2.1; rw [hysL] at h2; linarith only [h2, hnwW]
          have hnaD : ∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (negPtr + j) :=
            fun j hj hbmA => by
              have hlt := builderMemOk_mut_lt hqb0 hbmA
              linarith only [hlt, hNegS0]
          dsimp only [MiniExpr.eval, qbSubVecEnv]
          exact ⟨hf, trivial, trivial, trivial, h1W, le_rfl, h1W, hxsL,
            by rw [hR1Stats.2.2.1, hysL], hxa, hna, hxsD, hnaD, hbm, hgl, hnw,
            hBM_mut' Mut' hSM, by linarith only [hml, hs0Max, hExp]⟩)
        (fun s s' outPtr qbL xsL ysL ⟨w0, o0, hl, hf, hm0, hbm, hxa, hna⟩
            hxlL hylL hxaL hyaL hbmL hf' hfr ho harr' hbm' => by
          rw [miniFrameOk_readEnv_eq hf.1] at hxlL hylL hxaL hyaL hbmL hf' hfr hbm'
          dsimp only [MiniExpr.eval, qbSubVecEnv] at hxlL hylL hxaL hyaL harr' hbm' hf'
          have hqbEq : qbL = r1.1 := builderMemOk_unique hbmL hbm
          have hxsEq : xsL = xs := List.ext_getElem (hxlL.trans hxsL.symm) fun j hj1 hj2 =>
            (hxaL.2.2 j hj1).2.1.symm.trans (hxa.2.2 j hj2).2.1
          have hysEq : ysL = r1.2 := List.ext_getElem
            (hylL.trans (by rw [hR1Stats.2.2.1, hysL])) fun j hj1 hj2 =>
              (hyaL.2.2 j hj1).2.1.symm.trans (hna.2.2 j hj2).2.1
          subst hqbEq hxsEq hysEq
          have hupd : Function.update
              (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr n w0 o0) 9 outPtr =
              qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n negPtr n w0 outPtr := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hs0LeS : s0.mem.length ≤ s.mem.length := hf.2.1.1
          have hExp : n * 507 + 50 + n * 3050 + 390 = n * 3557 + 440 := by ring
          exact ⟨w0, outPtr, le_trans hl hfr.1,
            ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hExp] at this; exact this⟩,
            hbm', le_trans hs0LeS ho, harr'⟩)
    have hRet : MiniStateOk lib
        (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg)
        cfg dataBits witBits
        (fun s => ∃ wy0 outPtr, negPtr + n ≤ s.mem.length ∧
          St n wy0 outPtr (n * 3557 + 440) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (qAddVecCInBE r1.1 xs r1.2 1).1 ∧
          s0.mem.length ≤ outPtr ∧
          ArrOk cfg s.mem outPtr (qAddVecCInBE r1.1 xs r1.2 1).2)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 10)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
          QBSubVecBEPost cfg orig.mem argsL s'.mem res) 6 := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨w0, outPtr, hlp⟩ hcont'
      have hR : MiniStateOk lib
          (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg)
          cfg dataBits witBits
          (fun s => negPtr + n ≤ s.mem.length ∧ St n w0 outPtr (n * 3557 + 440) s ∧
            BuilderMemOk cfg s.mem bPtr gatesPtr maxGates
              (qAddVecCInBE r1.1 xs r1.2 1).1 ∧
            s0.mem.length ≤ outPtr ∧
            ArrOk cfg s.mem outPtr (qAddVecCInBE r1.1 xs r1.2 1).2)
          (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
            MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 10)) s0 s' ∧
            s'.mem.length ≤ s0.mem.length + (n * 3557 + 440) +
              (MiniExpr.var 9 : MiniExpr 10).memCost + 4 ∧
            QBSubVecBEPost cfg orig.mem argsL s'.mem res)
          ((MiniExpr.var 9 : MiniExpr 10).timeCost + 2) :=
        mutStateOk_returnExpr_shrink (lib := lib) hSM hMutB
        (P := fun s => negPtr + n ≤ s.mem.length ∧ St n w0 outPtr (n * 3557 + 440) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates
            (qAddVecCInBE r1.1 xs r1.2 1).1 ∧
          s0.mem.length ≤ outPtr ∧
          ArrOk cfg s.mem outPtr (qAddVecCInBE r1.1 xs r1.2 1).2)
        (e := (.var 9 : MiniExpr 10)) (envOf := readEnv fp 10) (Δ := n * 3557 + 440)
        (PostMem := fun _ a m' r' => QBSubVecBEPost cfg orig.mem a m' r') (args := argsL)
        (fun s ⟨_, hf, _⟩ => by
          have hml := hf.2.2
          rw [miniFrameOk_readEnv_eq hf.1]
          dsimp only [qbSubVecBodyMem] at hs0Max
          have hmc : (MiniExpr.var 9 : MiniExpr 10).memCost = 8 := rfl
          have hMul36 : n * 3557 ≤ n * 3600 := Nat.mul_le_mul_left n (by decide)
          have hExp : n * 3557 + 440 + 8 + 12 ≤ n * 3600 + 600 := by linarith only [hMul36]
          exact ⟨hf, trivial, by linarith only [hml, hs0Max, hmc, hExp]⟩)
        (fun s s' ⟨_, hf, hbm, ho, hao⟩ _ hfrSelf _ => by
          have hev : (MiniExpr.var 9 : MiniExpr 10).eval cfg witBits s.mem (readEnv fp 10 s) =
              outPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
          rw [hev]
          refine ⟨bPtr, gatesPtr, maxGates, xsPtr, ysPtr, n, outPtr, rfl, rfl,
            le_trans hfrOrig.1 ho, fun qb1 xs1 ys1 hxl hyl hxa hya hqb1 => ?_⟩
          have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
          have hxsEq : xs1 = xs := List.ext_getElem (hxl.trans hxsL.symm) fun j hj1 hj2 =>
            (hxa.2.2 j hj1).2.1.symm.trans (hxsOrig.2.2 j hj2).2.1
          have hysEq : ys1 = ys := List.ext_getElem (hyl.trans hysL.symm) fun j hj1 hj2 =>
            (hya.2.2 j hj1).2.1.symm.trans (hysOrig.2.2 j hj2).2.1
          rw [hqbEq, hxsEq, hysEq]
          have hSubEq : qBuildSubVecBE qb xs ys = qAddVecCInBE r1.1 xs r1.2 1 := by
            rw [qBuildSubVecBE_eq]
          rw [← hSubEq] at hao hbm
          exact ⟨arrOk_frameFalse hfrSelf hao, builderMemOk_frameFalse hfrSelf hbm⟩)
      exact miniStateOk_mono (fun _ h => h)
        (fun s' ⟨res, hok, hfr, hml, hpost⟩ => by
          have hmc : (MiniExpr.var 9 : MiniExpr 10).memCost = 8 := rfl
          have hMul36 : n * 3557 ≤ n * 3600 := Nat.mul_le_mul_left n (by decide)
          have hExp : n * 3557 + 440 + 8 + 4 ≤ n * 3600 + 600 := by linarith only [hMul36]
          exact ⟨res, hok, hfr, (by
            dsimp only [argsL, bodyMem, qbSubVecBodyMem, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            linarith only [hml, hmc, hExp]), hpost⟩)
        (by decide) hR he' hc' hrel' hlen' hpc' hlp hcont'
    intro code_ hxt_
    refine miniStateOk_mono (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_seq hSIdx (miniStateOk_seq
        (miniStateOk_mono (fun _ ⟨hl, hf, hm0, hbm, hxa, hya⟩ => ⟨0, 0, 0, Nat.zero_le _, hl,
          by simpa using hf, hm0, by simpa using hbm, hxa, hya,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩) (fun _ h => h) le_rfl hLoop)
        (miniStateOk_seq hCAdd hRet))) hxt_
    linarith only
  have hBodyAll : MiniStateOk lib (qbSubVecBody qbGateOff qbAddVecOff) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 10 s0
          (qbSubVecEnv bPtr gatesPtr maxGates xsPtr ysPtr n 0 0 0 0) vs cs 0 s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 10)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBSubVecBEPost cfg orig.mem argsL s'.mem res)
      (bodyTime argsL) := by
    have hBudT : 10 + (n * 1950 + 2100) ≤ bodyTime argsL := by
      dsimp only [bodyTime, qbSubVecBodyTime, argsL, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; omega
    intro code_ hxt_
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h) hBudT
      (miniStateOk_seq hAl (fun {c2} he2 o2 m2 b2 r2 hc2 hr2 hl2 hp2 ⟨nP, M', hS, hS0, hRest⟩
          hcont2 =>
        hAfterAlloc nP M' hS hS0 he2 hc2 hr2 hl2 hp2 hRest hcont2)) hxt_
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hxs0, hmsEq ▸ hys0⟩ hcont

theorem qb_callSubVec {lib : List MiniInstr} {qbGateOff qbAddVecOff qbSubOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hSub : MiniMutSubSpec (qbSubVecBECode qbGateOff qbAddVecOff) lib qbSubOff cfg dataBits witBits
      builderMutOf (QBSubVecBEPre cfg) (QBSubVecBEPost cfg)
      (fun a => qbSubVecMem (a.getD 5 0)) (fun a => qbSubVecTime (a.getD 5 0)))
    {Mut OrigMut : ℕ → Prop} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {iOut bReg gReg mReg : Fin K} {xsE ysE nE : MiniExpr K}
    {P Q : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ maxLen : ℕ}
    (hArgsMem : argsMemCost [.var bReg, .var gReg, .var mReg, xsE, ysE, nE] ≤ 48)
    (hArgsTime : argsTimeCost [.var bReg, .var gReg, .var mReg, xsE, ysE, nE] ≤ 24)
    (hP : ∀ s, P s → ∃ qb xs ys,
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let ysPtr := ysE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s ∧
      xsE.safe cfg witBits s.mem env ∧ ysE.safe cfg witBits s.mem env ∧
      nE.safe cfg witBits s.mem env ∧
      n ≤ maxLen ∧ xs.length = n ∧ ys.length = n ∧
      ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem ysPtr ys ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
      (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (ysPtr + j)) ∧
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
      qb.gates.length + 8 * n ≤ maxGates ∧ qb.nextWire + 8 * n < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxLen * 3600 + 770 ≤ cfg.maxMem)
    (hQ : ∀ s s' outPtr qb xs ys, P s →
      let env := envOf s
      let bPtr := env bReg
      let gatesPtr := env gReg
      let maxGates := env mReg
      let xsPtr := xsE.eval cfg witBits s.mem env
      let ysPtr := ysE.eval cfg witBits s.mem env
      let n := nE.eval cfg witBits s.mem env
      xs.length = n → ys.length = n →
      ArrOk cfg s.mem xsPtr xs → ArrOk cfg s.mem ysPtr ys →
      BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb →
      let (qb', outWs) := qBuildSubVecBE qb xs ys
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut outPtr)
        vs cs (Δ + maxLen * 3600 + 760) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      s.mem.length ≤ outPtr →
      ArrOk cfg s'.mem outPtr outWs →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg, xsE, ysE, nE])
        (seqMini [⟨.call, qbSubOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxLen * 2000 + 2230) := by
  let argEs : List (MiniExpr K) := [.var bReg, .var gReg, .var mReg, xsE, ysE, nE]
  have hAM : argsMemCost argEs ≤ 48 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 24 := hArgsTime
  have hTm : argsTimeCost argEs + (maxLen * 2000 + 2190) + 7 ≤ maxLen * 2000 + 2230 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hSub (fun _ _ _ hfr => qbSubVecBEPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbSubVecBEPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbSubVecBEPost_frame h01)
    (fun _ _ _ _ _ _ hfp0 hdisj hfr => qbSubVecBEPost_set hfp0 hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxLen * 3600 + 700) (maxTime := maxLen * 2000 + 2190)
    (fun s hs => by
      obtain ⟨qb, xs, ys, hf, hxs, hys, hns, hle, hxl, hyl, hxa, hya, hxd, hyd, hqb,
        hng, hnw, hmut, hmm⟩ := hP s hs
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            ysE.eval cfg witBits s.mem (envOf s), nE.eval cfg witBits s.mem (envOf s)] := rfl
      have hSafe : argsSafe cfg witBits s.mem (envOf s) argEs := by
        simp [argsSafe, argEs, MiniExpr.safe, hxs, hys, hns]
      refine ⟨hf, hSafe, fun a ha => ?_,
        ⟨_, _, _, _, _, _, qb, xs, ys, hEv, hxl, hyl, hxa, hya, hxd, hyd, hqb, hng, hnw⟩,
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbSubVecMem, qbSubVecBodyMem]; nlinarith only [hle],
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbSubVecTime, qbSubVecBodyTime]; nlinarith only [hle, hAT],
        by
          rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, qbSubVecMem, qbSubVecBodyMem] at hmm ⊢
          nlinarith only [hle, hmm, hAM]⟩
      dsimp only [builderMutOf] at ha; rw [hEv] at ha; exact hmut a (by simpa using ha))
    (fun s s' rv hs hf' hfr hpost => by
      obtain ⟨qb, xs, ys, _, _, _, _, _, hxl, hyl, hxa, hya, _, _, hqb, _, _, _, _⟩ :=
        hP s hs
      rcases hpost with ⟨bP, gP, mG, xP, yP, n', oP, ha, hr, ho, hfn⟩
      have hEv : evalArgs cfg witBits s.mem (envOf s) argEs =
          [envOf s bReg, envOf s gReg, envOf s mReg, xsE.eval cfg witBits s.mem (envOf s),
            ysE.eval cfg witBits s.mem (envOf s), nE.eval cfg witBits s.mem (envOf s)] := rfl
      rw [hEv] at ha
      simp only [List.cons.injEq, and_true] at ha hr
      rcases ha with ⟨e0, e1, e2, e3, e4, e5⟩
      subst e0 e1 e2 e3 e4 e5; rw [hr] at hf'
      have hres := hfn qb xs ys hxl hyl hxa hya hqb
      have hml := hf'.2.2
      have hf'' : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0
          (Function.update (envOf s) iOut oP) vs cs (Δ + maxLen * 3600 + 760) s' :=
        ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' oP qb xs ys hs hxl hyl hxa hya hqb hf'' hfr' ho hres.1 hres.2))) hxt_

/-- Big-endian addition with constant `qBuildAddConstBE qb xs c`.
Args: `[bPtr, gatesPtr, maxGates, xsPtr, n, c]`.
Locals (`K = 8`): `0..5: args, 6: csPtr, 7: outPtr`. -/
def qbAddConstBody (qbConstBEOff qbAddVecOff : ℕ) : List MiniInstr :=
  let cConst := seqMini (compileArgs 0 ([.var 4, .var 5] : List (MiniExpr 8)))
    (seqMini [⟨.call, qbConstBEOff⟩] (setLocalProg 0 6))
  let cAdd := seqMini (compileArgs 0
      ([.var 0, .var 1, .var 2, .var 3, .var 6, .var 4, .const 0] : List (MiniExpr 8)))
    (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 7))
  let ret := seqMini ((MiniExpr.var 7 : MiniExpr 8).compile 0) freeFrameProg
  seqMini cConst (seqMini cAdd ret)

def qbAddConstBECode (qbConstBEOff qbAddVecOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 8) (qbAddConstBody qbConstBEOff qbAddVecOff)

def qbAddConstBodyMem (n : ℕ) : ℕ := n * 3200 + 700
def qbAddConstBodyTime (n : ℕ) : ℕ := n * 1750 + 1950
def qbAddConstMem (n : ℕ) : ℕ := 8 + 4 + 14 * 6 + qbAddConstBodyMem n
def qbAddConstTime (n : ℕ) : ℕ := 2 + 6 * 6 + qbAddConstBodyTime n

def qbAddConstEnv (bPtr gatesPtr maxGates xsPtr n c csPtr outPtr : ℕ) : Fin 8 → ℕ
  | ⟨0, _⟩ => bPtr
  | ⟨1, _⟩ => gatesPtr
  | ⟨2, _⟩ => maxGates
  | ⟨3, _⟩ => xsPtr
  | ⟨4, _⟩ => n
  | ⟨5, _⟩ => c
  | ⟨6, _⟩ => csPtr
  | ⟨7, _⟩ => outPtr

def QBAddConstBEPre (cfg : MiniCfg) (mem : List ℕ) (args : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr n c qb xs,
    args = [bPtr, gatesPtr, maxGates, xsPtr, n, c] ∧
    c < 2 ^ cfg.W ∧ xs.length = n ∧
    ArrOk cfg mem xsPtr xs ∧
    (∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (xsPtr + j)) ∧
    BuilderMemOk cfg mem bPtr gatesPtr maxGates qb ∧
    qb.gates.length + 7 * n ≤ maxGates ∧ qb.nextWire + 7 * n < 2 ^ cfg.W

def QBAddConstBEPost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ bPtr gatesPtr maxGates xsPtr n c outPtr,
    args = [bPtr, gatesPtr, maxGates, xsPtr, n, c] ∧ res = [outPtr] ∧
    m0.length ≤ outPtr ∧
    ∀ qb xs, xs.length = n →
      ArrOk cfg m0 xsPtr xs →
      BuilderMemOk cfg m0 bPtr gatesPtr maxGates qb →
      let (qb', outWs) := qBuildAddConstBE qb xs c
      ArrOk cfg mem outPtr outWs ∧ BuilderMemOk cfg mem bPtr gatesPtr maxGates qb'

theorem qbAddConstBEPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : QBAddConstBEPre cfg m0.mem args) :
    QBAddConstBEPre cfg m1.mem args := by
  rcases hp with ⟨bP, gP, mG, xP, n, c, qb, xs, ha, hc, hxl, hxa, hxd, hqb, hng, hnw⟩
  exact ⟨bP, gP, mG, xP, n, c, qb, xs, ha, hc, hxl, arrOk_frameFalse hfr hxa, hxd,
    builderMemOk_frameFalse hfr hqb, hng, hnw⟩

theorem qbAddConstBEPre_callPush {cfg : MiniCfg} {m : MiniState} {args : List ℕ} {pc0 : ℕ}
    (hp : QBAddConstBEPre cfg m.mem args) :
    QBAddConstBEPre cfg (miniCallPush cfg.M (pc0 + 1) m).mem args :=
  qbAddConstBEPre_frameFalse (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp

theorem qbAddConstBEPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : QBAddConstBEPost cfg m1.mem args m2.mem res) :
    QBAddConstBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, n, c, oP, ha, hr, ho, hfn⟩
  exact ⟨bP, gP, mG, xP, n, c, oP, ha, hr, le_trans h01.1 ho,
    fun qb xs hxl hxa hqb =>
      hfn qb xs hxl (arrOk_frameFalse h01 hxa) (builderMemOk_frameFalse h01 hqb)⟩

theorem qbAddConstBEPost_set {cfg : MiniCfg} {fp K : ℕ} {m0 m1 m2 : MiniState} {args res : List ℕ}
    (hfp0 : fp + K ≤ m0.mem.length)
    (hdisj : ∀ x, builderMutOf args x → ¬ (fp ≤ x ∧ x < fp + K))
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2)
    (hp : QBAddConstBEPost cfg m0.mem args m1.mem res) :
    QBAddConstBEPost cfg m0.mem args m2.mem res := by
  rcases hp with ⟨bP, gP, mG, xP, n, c, oP, ha, hr, ho, hfn⟩
  refine ⟨bP, gP, mG, xP, n, c, oP, ha, hr, ho, fun qb xs hxl hxa hqb => ?_⟩
  have h1 := hfn qb xs hxl hxa hqb
  refine ⟨arrOk_frameDisj hfr (fun j hj => by omega) h1.1,
    builderMemOk_frameDisj hfr (fun a haBM => ?_) h1.2⟩
  exact hdisj a (by dsimp only [builderMutOf]; rw [ha]; exact haBM)

theorem qbAddConstBE_execOk {lib : List MiniInstr} {qbConstBEOff qbAddVecOff qbGateOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hConst : MiniSubSpec qbConstBECode lib qbConstBEOff cfg dataBits witBits
      (fun _ a => QBConstBEPre cfg a) (fun m0 a m' r' => QBConstBEPost cfg m0 m' a r')
      (fun a => qbConstBEMem (a.getD 0 0)) (fun a => qbConstBETime (a.getD 0 0)))
    (hAdd : MiniMutSubSpec (qbAddVecCInBECode qbGateOff) lib qbAddVecOff cfg dataBits witBits
      builderMutOf (QBAddVecCInPre cfg) (QBAddVecCInPost cfg)
      (fun a => qbAddVecMem (a.getD 5 0)) (fun a => qbAddVecTime (a.getD 5 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (qbAddConstBECode qbConstBEOff qbAddVecOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∀ a, builderMutOf args a → Mut a) ∧
          QBAddConstBEPre cfg s.mem args ∧
          s.mem.length + qbAddConstMem (args.getD 4 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (builderMutOf args) s s' ∧
          s'.mem.length ≤ s.mem.length + qbAddConstMem (args.getD 4 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBAddConstBEPost cfg s.mem args s'.mem res)
        (fun _ => qbAddConstTime (args.getD 4 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => qbAddConstBodyMem (a.getD 4 0)
  let bodyTime : List ℕ → ℕ := fun a => qbAddConstBodyTime (a.getD 4 0)
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 6) (K := 8) bodyMem
    bodyTime (MutOf := builderMutOf)
    (PreMem := QBAddConstBEPre cfg) (PostMem := QBAddConstBEPost cfg)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl)
    (fun Mut args vs cs fp orig s0 _ hfpMin hfp hfpS0 hMutB hmut0 hfrOrig hpre => ?_)
  intro code hext off ms b rem hc hrel hlen hpc ⟨hmsEq, hf0, hmm0⟩ hcont
  rcases hpre with ⟨bPtr, gatesPtr, maxGates, xsPtr, n, c, qb, xs, rfl,
    hcW, hxsL, hxsOrig, hxsD, hqbOrig, hngLt, hnwW⟩
  have hqb0 := builderMemOk_frameFalse hfrOrig hqbOrig
  have hxs0 := arrOk_frameFalse hfrOrig hxsOrig
  have henv0 : (fun j : Fin 8 =>
      ([bPtr, gatesPtr, maxGates, xsPtr, n, c] : List ℕ).getD j.1 0) =
      qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + qbAddConstBodyMem n ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have h0W : 0 < 2 ^ cfg.W := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hnW : n < 2 ^ cfg.W := by have := hxsOrig.2.1; omega
  let argsL : List ℕ := [bPtr, gatesPtr, maxGates, xsPtr, n, c]
  have hBM_mut : ∀ a, BuilderMut bPtr gatesPtr maxGates a →
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + 8) ∧ (a < s0.mem.length → builderMutOf argsL a) :=
    fun a ha => ⟨hmut0 a ha, by have := hMutB a (hmut0 a ha); omega, fun _ => ha⟩
  let St := fun csP outP Δ s =>
    MutFrameInv cfg Mut (builderMutOf argsL) dataBits witBits fp 8 s0
      (qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csP outP) vs cs Δ s
  have hCConst : MiniStateOk lib
      (seqMini (compileArgs 0 ([.var 4, .var 5] : List (MiniExpr 8)))
        (seqMini [⟨.call, qbConstBEOff⟩] (setLocalProg 0 6)))
      cfg dataBits witBits
      (fun s => St 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs)
      (fun s => ∃ csPtr, s0.mem.length ≤ csPtr ∧ St csPtr 0 (n * 100 + 265) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem csPtr (qBuildConstVecBE n c))
      (n * 60 + 135) :=
    qb_callConstBE hConst (iOut := 6) (lenE := .var 4) (valE := .var 5)
      (envOf := readEnv fp 8) (Δ := 0) (maxLen := n)
      (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
      (fun s ⟨hf, _, _⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hml := hf.2.2; dsimp only [qbAddConstBodyMem] at hs0Max
        exact ⟨hf, trivial, trivial, le_rfl, hnW, hcW, by linarith only [hml, hs0Max]⟩)
      (fun s s' csPtr ⟨hf, hbm, hxa⟩ hf' hfr ho harr => by
        have hevLen : (MiniExpr.var 4 : MiniExpr 8).eval cfg witBits s.mem (readEnv fp 8 s) =
            n := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        have hevVal : (MiniExpr.var 5 : MiniExpr 8).eval cfg witBits s.mem (readEnv fp 8 s) =
            c := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hevLen, hevVal] at harr
        have hupd : Function.update (readEnv fp 8 s) 6 csPtr =
            qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csPtr 0 := by
          rw [miniFrameOk_readEnv_eq hf.1]; funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hBM' := builderMemOk_frameDisj hfr (fun a ha => (hBM_mut a ha).2.1) hbm
        have hXS' := arrOk_frameDisj hfr (fun j hj => by have := hxsOrig.1; omega) hxa
        have hs0Le : s0.mem.length ≤ csPtr := le_trans hf.2.1.1 ho
        exact ⟨csPtr, hs0Le, ⟨hf'.1, hf'.2.1, by have hml := hf'.2.2; linarith only [hml]⟩,
          hBM', hXS', harr⟩)
  have hCAdd : MiniStateOk lib
      (seqMini (compileArgs 0
          ([.var 0, .var 1, .var 2, .var 3, .var 6, .var 4, .const 0] : List (MiniExpr 8)))
        (seqMini [⟨.call, qbAddVecOff⟩] (setLocalProg 0 7)))
      cfg dataBits witBits
      (fun s => ∃ csPtr, s0.mem.length ≤ csPtr ∧ St csPtr 0 (n * 100 + 265) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs ∧ ArrOk cfg s.mem csPtr (qBuildConstVecBE n c))
      (fun s => ∃ csPtr outPtr, s0.mem.length ≤ outPtr ∧ St csPtr outPtr (n * 3150 + 655) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (qBuildAddConstBE qb xs c).1 ∧
        ArrOk cfg s.mem outPtr (qBuildAddConstBE qb xs c).2)
      (n * 1650 + 1780) :=
    qb_callAddVecCIn hAdd (iOut := 7) (bReg := 0) (gReg := 1) (mReg := 2)
      (xsE := .var 3) (ysE := .var 6) (nE := .var 4) (cInE := .const 0)
      (envOf := readEnv fp 8) (Δ := n * 100 + 265) (maxLen := n)
      (by simp [argsMemCost, MiniExpr.memCost]) (by simp [argsTimeCost, MiniExpr.timeCost])
      (fun s ⟨csPtr, hcsS0, hf, hbm, hxa, hca⟩ => by
        refine ⟨qb, xs, qBuildConstVecBE n c, ?_⟩
        rw [miniFrameOk_readEnv_eq hf.1]
        have hml := hf.2.2; dsimp only [qbAddConstBodyMem] at hs0Max
        have hExp : n * 100 + 265 + n * 3050 + 400 ≤ n * 3200 + 700 := by
          have h1 : n * 3150 ≤ n * 3200 := Nat.mul_le_mul_left n (by decide)
          linarith only [h1]
        have hcsL : (qBuildConstVecBE n c).length = n := by simp [qBuildConstVecBE]
        have hE0 : (qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csPtr 0) 0 = bPtr := rfl
        have hE1 : (qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csPtr 0) 1 = gatesPtr := rfl
        have hE2 : (qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csPtr 0) 2 = maxGates := rfl
        have hE3 : (qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csPtr 0) 3 = xsPtr := rfl
        have hE4 : (qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csPtr 0) 4 = n := rfl
        have hE6 : (qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csPtr 0) 6 = csPtr := rfl
        dsimp only [MiniExpr.eval]
        rw [hE0, hE1, hE2, hE3, hE4, hE6]
        have hcsD : ∀ j, j < n → ¬ BuilderMut bPtr gatesPtr maxGates (csPtr + j) :=
          fun j hj hbmA => by have hlt := builderMemOk_mut_lt hqb0 hbmA; omega
        exact ⟨hf, trivial, trivial, trivial, h0W, le_rfl, h0W, hxsL, hcsL, hxa, hca,
          hxsD, hcsD, hbm, hngLt, hnwW, hBM_mut, by linarith only [hml, hs0Max, hExp]⟩)
      (fun s s' outPtr qbL xsL csL ⟨csPtr, hcsS0, hf, hbm, hxa, hca⟩
          hxlL hclL hxaL hcaL hbmL hf' hfr ho harr' hbm' => by
        rw [miniFrameOk_readEnv_eq hf.1] at hxlL hclL hxaL hcaL hbmL hf' hfr hbm'
        dsimp only [qbAddConstEnv, MiniExpr.eval] at hxlL hclL hxaL hcaL hbmL hf' hfr hbm'
        have hqbEq : qbL = qb := builderMemOk_unique hbmL hbm
        have hxsEq : xsL = xs := List.ext_getElem (hxlL.trans hxsL.symm) fun j hj1 hj2 =>
          (hxaL.2.2 j hj1).2.1.symm.trans (hxa.2.2 j hj2).2.1
        have hcsL : (qBuildConstVecBE n c).length = n := by simp [qBuildConstVecBE]
        have hcsEq : csL = qBuildConstVecBE n c := List.ext_getElem (hclL.trans hcsL.symm)
          fun j hj1 hj2 => (hcaL.2.2 j hj1).2.1.symm.trans (hca.2.2 j hj2).2.1
        rw [hqbEq, hxsEq, hcsEq] at harr' hbm'
        dsimp only [MiniExpr.eval] at harr'
        have hupd : Function.update (qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csPtr 0)
            7 outPtr = qbAddConstEnv bPtr gatesPtr maxGates xsPtr n c csPtr outPtr := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hf'
        have hEq : qAddVecCInBE qb xs (qBuildConstVecBE n c) 0 = qBuildAddConstBE qb xs c := by
          rw [qAddVecCInBE_zero]; dsimp only [qBuildAddConstBE]; rw [hxsL]
        change ArrOk cfg s'.mem outPtr (qAddVecCInBE qb xs (qBuildConstVecBE n c) 0).2 at harr'
        change BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates
          (qAddVecCInBE qb xs (qBuildConstVecBE n c) 0).1 at hbm'
        rw [hEq] at harr' hbm'
        have hs0Le : s0.mem.length ≤ outPtr := le_trans hf.2.1.1 ho
        have hExp : n * 100 + 265 + n * 3050 + 390 = n * 3150 + 655 := by ring
        exact ⟨csPtr, outPtr, hs0Le, ⟨hf'.1, hf'.2.1,
          (by have hml := hf'.2.2; rw [hExp] at hml; exact hml)⟩, hbm', harr'⟩)
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 7 : MiniExpr 8).compile 0) freeFrameProg)
      cfg dataBits witBits
      (fun s => ∃ csPtr outPtr, s0.mem.length ≤ outPtr ∧ St csPtr outPtr (n * 3150 + 655) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (qBuildAddConstBE qb xs c).1 ∧
        ArrOk cfg s.mem outPtr (qBuildAddConstBE qb xs c).2)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 8)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBAddConstBEPost cfg orig.mem argsL s'.mem res) 6 := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨csPtr, outPtr, hlp⟩ hcont'
    have hR : MiniStateOk lib
        (seqMini ((MiniExpr.var 7 : MiniExpr 8).compile 0) freeFrameProg)
        cfg dataBits witBits
        (fun s => s0.mem.length ≤ outPtr ∧ St csPtr outPtr (n * 3150 + 655) s ∧
          BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (qBuildAddConstBE qb xs c).1 ∧
          ArrOk cfg s.mem outPtr (qBuildAddConstBE qb xs c).2)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 8)) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + (n * 3150 + 655) +
            (MiniExpr.var 7 : MiniExpr 8).memCost + 4 ∧
          QBAddConstBEPost cfg orig.mem argsL s'.mem res)
        ((MiniExpr.var 7 : MiniExpr 8).timeCost + 2) :=
      mutStateOk_returnExpr_shrink (lib := lib) (fun _ h => h) hMutB
      (P := fun s => s0.mem.length ≤ outPtr ∧ St csPtr outPtr (n * 3150 + 655) s ∧
        BuilderMemOk cfg s.mem bPtr gatesPtr maxGates (qBuildAddConstBE qb xs c).1 ∧
        ArrOk cfg s.mem outPtr (qBuildAddConstBE qb xs c).2)
      (e := (.var 7 : MiniExpr 8)) (envOf := readEnv fp 8) (Δ := n * 3150 + 655)
      (PostMem := fun _ a m' r' => QBAddConstBEPost cfg orig.mem a m' r') (args := argsL)
      (fun s ⟨ho, hf, _⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hml := hf.2.2; dsimp only [qbAddConstBodyMem] at hs0Max
        have hmc : (MiniExpr.var 7 : MiniExpr 8).memCost = 8 := rfl
        have hMul32 : n * 3150 ≤ n * 3200 := Nat.mul_le_mul_left n (by decide)
        have hExp : n * 3150 + 655 + 8 + 12 ≤ n * 3200 + 700 := by linarith only [hMul32]
        exact ⟨hf, trivial, by linarith only [hml, hs0Max, hmc, hExp]⟩)
      (fun s s' ⟨ho, hf, hbm, hao⟩ _ hfrSelf _ => by
        have hev : (MiniExpr.var 7 : MiniExpr 8).eval cfg witBits s.mem (readEnv fp 8 s) =
            outPtr := by rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hev]
        refine ⟨bPtr, gatesPtr, maxGates, xsPtr, n, c, outPtr, rfl, rfl,
          le_trans hfrOrig.1 ho, fun qb1 xs1 hxl hxa hqb1 => ?_⟩
        have hqbEq : qb1 = qb := builderMemOk_unique hqb1 hqbOrig
        have hxsEq : xs1 = xs := List.ext_getElem (hxl.trans hxsL.symm) fun j hj1 hj2 =>
          (hxa.2.2 j hj1).2.1.symm.trans (hxsOrig.2.2 j hj2).2.1
        subst hqbEq hxsEq
        exact ⟨arrOk_frameFalse hfrSelf hao, builderMemOk_frameFalse hfrSelf hbm⟩)
    refine miniStateOk_mono (fun _ h => h) (fun s' ⟨res, hok, hfr, hml, hpost⟩ => ?_)
      (by decide) hR he' hc' hrel' hlen' hpc' hlp hcont'
    have hmc : (MiniExpr.var 7 : MiniExpr 8).memCost = 8 := rfl
    have hMul32 : n * 3150 ≤ n * 3200 := Nat.mul_le_mul_left n (by decide)
    have hExp : n * 3150 + 655 + 8 + 4 ≤ n * 3200 + 700 := by linarith only [hMul32]
    exact ⟨res, hok, hfr, by
      dsimp only [argsL, bodyMem, qbAddConstBodyMem, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      linarith only [hml, hmc, hExp], hpost⟩
  have hBodyAll : MiniStateOk lib (qbAddConstBody qbConstBEOff qbAddVecOff) cfg dataBits witBits
      (fun s => St 0 0 0 s ∧ BuilderMemOk cfg s.mem bPtr gatesPtr maxGates qb ∧
        ArrOk cfg s.mem xsPtr xs)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => builderMutOf argsL a ∨ (fp ≤ a ∧ a < fp + 8)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bodyMem argsL ∧
        QBAddConstBEPost cfg orig.mem argsL s'.mem res)
      (bodyTime argsL) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [bodyTime, qbAddConstBodyTime, argsL, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]; omega)
      (miniStateOk_seq hCConst (miniStateOk_seq hCAdd hRet))
  exact hBodyAll hext hc hrel hlen hpc ⟨hf0, hmsEq ▸ hqb0, hmsEq ▸ hxs0⟩ hcont

theorem qb_callAddConst {lib : List MiniInstr}
    {qbConstBEOff qbAddVecOff qbAddConstOff : ℕ} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hAddC : MiniMutSubSpec (qbAddConstBECode qbConstBEOff qbAddVecOff) lib qbAddConstOff
      cfg dataBits witBits builderMutOf (QBAddConstBEPre cfg) (QBAddConstBEPost cfg)
      (fun a => qbAddConstMem (a.getD 4 0)) (fun a => qbAddConstTime (a.getD 4 0)))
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
      qb.gates.length + 7 * n ≤ maxGates ∧ qb.nextWire + 7 * n < 2 ^ cfg.W ∧
      (∀ a, BuilderMut bPtr gatesPtr maxGates a →
        Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ (a < s0.mem.length → OrigMut a)) ∧
      s.mem.length + maxLen * 3200 + 870 ≤ cfg.maxMem)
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
      let (qb', outWs) := qBuildAddConstBE qb xs c
      MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 (Function.update env iOut outPtr)
        vs cs (Δ + maxLen * 3200 + 860) s' →
      MemFrame cfg.M (fun a => BuilderMut bPtr gatesPtr maxGates a ∨ (fp ≤ a ∧ a < fp + K)) s s' →
      s.mem.length ≤ outPtr →
      ArrOk cfg s'.mem outPtr outWs →
      BuilderMemOk cfg s'.mem bPtr gatesPtr maxGates qb' → Q s') :
    MiniStateOk lib
      (seqMini (compileArgs 0 [.var bReg, .var gReg, .var mReg, xsE, nE, cE])
        (seqMini [⟨.call, qbAddConstOff⟩] (setLocalProg 0 iOut.1)))
      cfg dataBits witBits P Q (maxLen * 1750 + 2030) := by
  let argEs : List (MiniExpr K) := [.var bReg, .var gReg, .var mReg, xsE, nE, cE]
  have hAM : argsMemCost argEs ≤ 48 := hArgsMem
  have hAT : argsTimeCost argEs ≤ 24 := hArgsTime
  have hTm : argsTimeCost argEs + (maxLen * 1750 + 1990) + 7 ≤ maxLen * 1750 + 2030 := by omega
  intro code_ hxt_
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) hTm
    (mutStateOk_callMutSet hAddC (fun _ _ _ hfr => qbAddConstBEPre_frameFalse hfr)
    (fun _ _ _ _ _ _ => qbAddConstBEPre_callPush)
    (fun _ _ _ _ _ h01 _ => qbAddConstBEPost_frame h01)
    (fun _ _ _ _ _ _ hfp0 hdisj hfr => qbAddConstBEPost_set hfp0 hdisj hfr)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
    (i := iOut) (argEs := argEs) (envOf := envOf) (Δ := Δ)
    (maxExtra := maxLen * 3200 + 800) (maxTime := maxLen * 1750 + 1990)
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
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbAddConstMem, qbAddConstBodyMem]; nlinarith only [hle],
        by rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, qbAddConstTime, qbAddConstBodyTime]; nlinarith only [hle, hAT],
        by
          rw [hEv]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, qbAddConstMem, qbAddConstBodyMem] at hmm ⊢
          nlinarith only [hle, hmm, hAM]⟩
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
          (Function.update (envOf s) iOut oP) vs cs (Δ + maxLen * 3200 + 860) s' :=
        ⟨hf'.1, hf'.2.1, by linarith only [hml, hAM]⟩
      have hfr' : MemFrame cfg.M (fun a =>
          BuilderMut (envOf s bReg) (envOf s gReg) (envOf s mReg) a ∨ (fp ≤ a ∧ a < fp + K))
          s s' := by
        refine ⟨hfr.1, fun a ha' hna hneM => hfr.2 a ha' (fun h => ?_) hneM⟩
        rcases h with hbm | hfp
        · dsimp only [builderMutOf] at hbm; rw [hEv] at hbm; exact hna (Or.inl hbm)
        · exact hna (Or.inr hfp)
      exact hQ s s' oP qb xs hs hxl hxa hqb hf'' hfr' ho hres.1 hres.2))) hxt_

def qMulStep (xs : List ℕ) (c : ℕ) (acc : QCircuitBuilder × List ℕ) (bit : ℕ) :
    QCircuitBuilder × List ℕ :=
  if c.testBit bit then
    let shifted := xs.drop bit ++ List.replicate (min bit xs.length) 0
    qBuildAddVecBE acc.1 acc.2 shifted
  else acc

theorem qBuildAddVecBE_nextWire (b : QCircuitBuilder) (xs ys : List ℕ) :
    (qBuildAddVecBE b xs ys).1.nextWire = b.nextWire + 7 * min xs.length ys.length := by
  have h := qbAddFold_stats b (xs.zip ys).reverse 0
  rw [← qAddVecCInBE_zero]
  dsimp only [qAddVecCInBE]
  rw [h.2.1, List.length_reverse, List.length_zip]

theorem qMulFold_stats (xs : List ℕ) (c : ℕ) (b : QCircuitBuilder) (bs : List ℕ)
    (acc0 : List ℕ) (hacc0 : acc0.length = xs.length) :
    (bs.foldl (qMulStep xs c) (b, acc0)).1.gates.length ≤
      b.gates.length + 7 * xs.length * bs.length ∧
    (bs.foldl (qMulStep xs c) (b, acc0)).1.nextWire ≤
      b.nextWire + 7 * xs.length * bs.length ∧
    (bs.foldl (qMulStep xs c) (b, acc0)).2.length = xs.length := by
  induction bs generalizing b acc0 with
  | nil => exact ⟨by simp, by simp, by simp [hacc0]⟩
  | cons bit bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : (qMulStep xs c (b, acc0) bit).1.gates.length ≤ b.gates.length + 7 * xs.length ∧
        (qMulStep xs c (b, acc0) bit).1.nextWire ≤ b.nextWire + 7 * xs.length ∧
        (qMulStep xs c (b, acc0) bit).2.length = xs.length := by
      dsimp only [qMulStep]
      split_ifs
      · have hsh : (xs.drop bit ++ List.replicate (min bit xs.length) 0).length = xs.length := by
          simp; omega
        have hadd := qBuildAddVecBE_gates_len b acc0
          (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        rw [hacc0, hsh, Nat.min_self] at hadd
        have hnw := qBuildAddVecBE_nextWire b acc0
          (xs.drop bit ++ List.replicate (min bit xs.length) 0)
        rw [hacc0, hsh, Nat.min_self] at hnw
        exact ⟨hadd.1, le_of_eq hnw, hadd.2⟩
      · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, hacc0⟩
    have hsub := ih (qMulStep xs c (b, acc0) bit).1 (qMulStep xs c (b, acc0) bit).2 hstep.2.2
    simp only [Prod.mk.eta] at hsub
    rw [Nat.mul_add, Nat.mul_one]
    exact ⟨by omega, by omega, hsub.2.2⟩

theorem qBuildMulConstBE_eq (b : QCircuitBuilder) (xs : List ℕ) (c : ℕ) :
    qBuildMulConstBE b xs c =
      (List.range xs.length).foldl (qMulStep xs c) (b, List.replicate xs.length 0) :=
  rfl


end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
