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

public import Superlinear.ComputationBridge.MiniEntry
public import Superlinear.ComputationBridge.MiniExpr

/-!
# Core Arithmetic, Finite-Field, Polynomial, and Flat-Circuit `MiniCEK` Subroutines

Provides verified `MiniSubSpec` implementations for foundational helpers used by `transferVerifies`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.CoreSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib

section FrameHelpers

/-- Frame invariant inside a subroutine body starting from post-alloc state `s0`. -/
def FrameInv (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp K : ℕ) (s0 : MiniState) (env : Fin K → ℕ) (vs cs : List ℕ)
    (memDelta : ℕ) (s : MiniState) : Prop :=
  MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
  MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s ∧
  s.mem.length ≤ s0.mem.length + memDelta

/-- Unary-postcondition block spec `MiniStateOk` for straight-line chaining. -/
def MiniStateOk (lib blk : List MiniInstr) (cfg : MiniCfg)
    (dataBits witBits : ℕ → Bool) (P Q : MiniState → Prop) (cost : ℕ) : Prop :=
  MiniExecBlockOk lib blk cfg dataBits witBits P (fun _ s' => Q s') (fun _ => cost)

/-- Read the current `K` local variables from `s.mem[fp .. fp + K)`. -/
def readEnv (fp K : ℕ) (s : MiniState) : Fin K → ℕ :=
  fun j => s.mem.getD (fp + j.1) 0

theorem miniFrameOk_readEnv_eq {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {s : MiniState} {fp K : ℕ} {env : Fin K → ℕ} {extraVs vs cs : List ℕ}
    (hf : MiniFrameOk cfg Mut dataBits witBits s fp K env extraVs vs cs) :
    readEnv fp K s = env := by
  funext j
  simp [readEnv, List.getD, hf.2.2.2 j]

theorem miniStateOk_nil {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P : MiniState → Prop} :
    MiniStateOk lib [] cfg dataBits witBits P P 0 := by
  intro code _ off ms b remFuel _ _ _ hpc hp hcont
  simpa using hcont ms hpc hp

theorem miniStateOk_seq {lib b1 b2 : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P R Q : MiniState → Prop} {c1 c2 : ℕ}
    (h1 : MiniStateOk lib b1 cfg dataBits witBits P R c1)
    (h2 : MiniStateOk lib b2 cfg dataBits witBits R Q c2) :
    MiniStateOk lib (seqMini b1 b2) cfg dataBits witBits P Q (c1 + c2) := by
  intro code hext
  exact miniExecBlockOk_seq
    (Pre1 := P) (Pre2 := R) (Post1 := fun _ s' => R s') (Post2 := fun _ s' => Q s')
    (PostSeq := fun _ s' => Q s') (B1 := fun _ => c1) (B2 := fun _ => c2)
    (BSeq := fun _ => c1 + c2)
    h1 h2 (fun _ _ _ hr => hr) (fun _ _ _ _ _ hq => hq)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega) hext

theorem miniStateOk_mono {lib blk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P P' Q Q' : MiniState → Prop} {c c' : ℕ}
    (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s) (hc : c ≤ c')
    (hOk : MiniStateOk lib blk cfg dataBits witBits P Q c) :
    MiniStateOk lib blk cfg dataBits witBits P' Q' c' :=
  miniExecBlockOk_mono hP (fun _ _ _ h => hQ _ h) (fun _ _ => hc) hOk

theorem memFrame_of_alloc_frame {M fp K : ℕ} {sEntry s0 s1 s2 : MiniState}
    (hf0 : MemFrame M (fun _ => False) sEntry s0)
    (hfp : fp = sEntry.mem.length + 2)
    (hf01 : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s1)
    (hf12 : MemFrame M (fun _ => False) s1 s2) :
    MemFrame M (fun _ => False) sEntry s2 := by
  refine ⟨le_trans hf0.1 (le_trans hf01.1 hf12.1), fun a ha _ hneM => ?_⟩
  have ha0 : a < s0.mem.length := lt_of_lt_of_le ha hf0.1
  have ha1 : a < s1.mem.length := lt_of_lt_of_le ha0 hf01.1
  have hnot : ¬ (fp ≤ a ∧ a < fp + K) := by rw [hfp]; omega
  exact (hf12.2 a ha1 (fun h => h) hneM).trans
    ((hf01.2 a ha0 hnot hneM).trans (hf0.2 a ha (fun h => h) hneM))

theorem memFrame_frameMut_trans {M fp K : ℕ} {s0 s1 s2 : MiniState}
    (hf01 : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s1)
    (hf12 : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s1 s2) :
    MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s2 :=
  memFrame_trans hf01 hf12 (fun _ _ h => h)

theorem memFrame_false_to_frameMut {M fp K : ℕ} {s0 s1 s2 : MiniState}
    (hf01 : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s1)
    (hf12 : MemFrame M (fun _ => False) s1 s2) :
    MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s2 :=
  ⟨le_trans hf01.1 hf12.1, fun a ha hna hneM =>
    (hf12.2 a (lt_of_lt_of_le ha hf01.1) (fun h => h) hneM).trans
      (hf01.2 a ha hna hneM)⟩

theorem miniMachineOk_with_pc {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {s : MiniState} {vs cs : List ℕ} (p : ℕ)
    (hok : MiniMachineOk cfg Mut dataBits witBits s vs cs) :
    MiniMachineOk cfg Mut dataBits witBits { s with pc := p } vs cs :=
  ⟨hok.hLen, hok.hMemLt, hok.hData, hok.hWit, hok.hStack, hok.hCStack, hok.hMutBound⟩

theorem miniFrameOk_with_pc {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {s : MiniState} {fp K : ℕ} {env : Fin K → ℕ} {extraVs vs cs : List ℕ} (p : ℕ)
    (hf : MiniFrameOk cfg Mut dataBits witBits s fp K env extraVs vs cs) :
    MiniFrameOk cfg Mut dataBits witBits { s with pc := p } fp K env extraVs vs cs :=
  ⟨miniMachineOk_with_pc p hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩

theorem frameInv_with_pc {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp K : ℕ} {s0 : MiniState} {env : Fin K → ℕ} {vs cs : List ℕ} {Δ : ℕ} {s : MiniState}
    (p : ℕ) (h : FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s) :
    FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ { s with pc := p } :=
  ⟨miniFrameOk_with_pc p h.1, ⟨h.2.1.1, fun a ha hna hneM => h.2.1.2 a ha hna hneM⟩, h.2.2⟩

theorem miniStateOk_storeExpr {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {addrE valE : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      addrE.safe cfg witBits s.mem (envOf s) ∧ valE.safe cfg witBits s.mem (envOf s) ∧
      Mut (addrE.eval cfg witBits s.mem (envOf s)) ∧
      ¬ (fp ≤ addrE.eval cfg witBits s.mem (envOf s) ∧
        addrE.eval cfg witBits s.mem (envOf s) < fp + K) ∧
      s.mem.length + addrE.memCost + valE.memCost + 12 ≤ cfg.maxMem)
    (hQ : ∀ s s' sm, P s →
      MiniFrameOk cfg Mut dataBits witBits s' fp K (envOf s) [] vs cs →
      MemFrame cfg.M (fun _ => False) s sm →
      s'.mem = sm.mem.set (addrE.eval cfg witBits s.mem (envOf s))
        (valE.eval cfg witBits s.mem (envOf s)) →
      MemFrame cfg.M Mut s s' → s'.mem.length ≤ s.mem.length + addrE.memCost + valE.memCost →
      Q s') :
    MiniStateOk lib (seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩]))
      cfg dataBits witBits P Q (addrE.timeCost + valE.timeCost + 1) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  have ⟨⟨hf, _, _⟩, hsa, hsv, hmut, hnout, hmm⟩ := hP ms hp
  exact (miniFrameOk_storeExpr (envOf ms) addrE valE vs cs)
    hext hc hrel hlen hpc ⟨hf, hsa, hsv, hmut, hnout, hmm⟩
    fun ms' hpc' ⟨hf', hfr', sm, hsm, hset, hml'⟩ =>
      hcont ms' hpc' (hQ ms ms' sm hp hf' hsm hset hfr' hml')

theorem miniStateOk_allocSet {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {i : Fin K} {lenE : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      lenE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + lenE.eval cfg witBits s.mem (envOf s) + lenE.memCost + 18 ≤ cfg.maxMem)
    (hQ : ∀ s s' ptr, P s →
      let n := lenE.eval cfg witBits s.mem (envOf s)
      let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
      s.mem.length ≤ ptr → ptr ≤ s.mem.length + lenE.memCost →
      FrameInv cfg Mut' dataBits witBits fp K s0 (Function.update (envOf s) i ptr) vs cs
        (Δ + n + lenE.memCost + 12) s' →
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
        ⟨hf', memFrame_frameMut_trans hf0 hfr', by omega⟩ hfr' hz)

theorem miniStateOk_setVar {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {i : Fin K} {e : MiniExpr K} {P Q : MiniState → Prop}
    {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      e.safe cfg witBits s.mem (envOf s) ∧ s.mem.length + e.memCost + 14 ≤ cfg.maxMem)
    (hQ : ∀ s s', P s →
      FrameInv cfg Mut dataBits witBits fp K s0
        (Function.update (envOf s) i (e.eval cfg witBits s.mem (envOf s))) vs cs
        (Δ + e.memCost + 10) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → Q s') :
    MiniStateOk lib (seqMini (e.compile 0) (setLocalProg 0 i.1)) cfg dataBits witBits P Q
      (e.timeCost + 5) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  have ⟨⟨hf, hf0, hml⟩, hs, hmm⟩ := hP ms hp
  exact (miniFrameOk_setVar (envOf ms) i e vs cs)
    hext hc hrel hlen hpc ⟨hf, hs, hmm⟩ fun ms' hpc' ⟨hf', hfr', hml'⟩ =>
    hcont ms' hpc' (hQ ms ms' hp ⟨hf', memFrame_frameMut_trans hf0 hfr', by omega⟩ hfr')

theorem miniStateOk_callSet {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState}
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
      FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      argsSafe cfg witBits s.mem (envOf s) argEs ∧
      PreMem s.mem args ∧ MemExtra args ≤ maxExtra ∧ TimeCost args ≤ maxTime ∧
      s.mem.length + argsMemCost argEs + MemExtra args + 20 ≤ cfg.maxMem)
    (hQ : ∀ s s' retVal, P s →
      let args := evalArgs cfg witBits s.mem (envOf s) argEs
      FrameInv cfg Mut dataBits witBits fp K s0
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
        ⟨hf', memFrame_frameMut_trans hf0 hfr', by omega⟩ hfr' hp'))

theorem miniStateOk_ifExpr {lib bThen bElse : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    {P Q : MiniState → Prop} {BThen BElse : ℕ}
    (envOf : MiniState → Fin K → ℕ) (condE : MiniExpr K) (vs cs : List ℕ)
    (hP : ∀ s, P s → MiniFrameOk cfg Mut dataBits witBits s fp K (envOf s) [] vs cs ∧
      condE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem)
    (hThenOk : MiniStateOk lib bThen cfg dataBits witBits
      (fun s => ∃ s0, P s0 ∧ condE.eval cfg witBits s0.mem (envOf s0) = 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp K (envOf s0) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s0 s ∧
        s.mem.length ≤ s0.mem.length + condE.memCost) Q BThen)
    (hElseOk : MiniStateOk lib bElse cfg dataBits witBits
      (fun s => ∃ s0, P s0 ∧ condE.eval cfg witBits s0.mem (envOf s0) ≠ 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp K (envOf s0) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s0 s ∧
        s.mem.length ≤ s0.mem.length + condE.memCost) Q BElse)
    (hQSafe : ∀ s, Q s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hQPc : ∀ s p, Q s → Q { s with pc := p }) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse)) cfg dataBits witBits
      P Q (condE.timeCost + max BThen BElse + 2) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  let env := envOf ms
  let P1 : MiniState → Prop := fun s =>
    P s ∧ envOf s = env ∧
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
    condE.safe cfg witBits s.mem env ∧
    s.mem.length + condE.memCost + 12 ≤ cfg.maxMem
  have hIf : MiniExecBlockOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse))
      cfg dataBits witBits P1
      (fun s0 s' => ∃ s1, MemFrame cfg.M (fun _ => False) s0 s1 ∧
        s1.mem.length ≤ s0.mem.length + condE.memCost ∧ Q s')
      (fun _ => condE.timeCost + max BThen BElse + 2) :=
    miniFrameOk_ifExpr (lib := lib) (bThen := bThen) (bElse := bElse)
      (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (K := K) (Pre := P1) (Post := fun _ s' => Q s')
      (BThen := BThen) (BElse := BElse) env condE vs cs
      (miniExecBlockOk_mono
        (fun s ⟨s0, hp0, hev, hfs, hfr, hml⟩ => ⟨s0, hp0.1, by simpa [hp0.2.1] using hev,
          by simpa [hp0.2.1] using hfs, hfr, hml⟩)
        (fun _ _ _ h => h) (fun _ _ => le_rfl) hThenOk)
      (miniExecBlockOk_mono
        (fun s ⟨s0, hp0, hev, hfs, hfr, hml⟩ => ⟨s0, hp0.1, by simpa [hp0.2.1] using hev,
          by simpa [hp0.2.1] using hfs, hfr, hml⟩)
        (fun _ _ _ h => h) (fun _ _ => le_rfl) hElseOk)
      (fun _ h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (fun _ _ p hq => hQPc _ p hq) (fun _ _ hq => hQSafe _ hq)
  have ⟨hf, hs, hmm⟩ := hP ms hp
  exact hIf hext hc hrel hlen hpc ⟨hp, rfl, hf, hs, hmm⟩
    fun ms' hpc' ⟨_, _, _, hq⟩ => hcont ms' hpc' hq

theorem miniStateOk_whileExpr {lib bodyBlk : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (Inv BodyPre Post : MiniState → Prop) (Var : MiniState → ℕ)
    (envOf : MiniState → Fin K → ℕ) (condE : MiniExpr K) (BBodyMax : ℕ) (vs cs : List ℕ)
    (hInvOk : ∀ s, Inv s →
      MiniFrameOk cfg Mut dataBits witBits s fp K (envOf s) [] vs cs ∧
      condE.safe cfg witBits s.mem (envOf s) ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem)
    (hBodyOk : MiniExecBlockOk lib bodyBlk cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => BBodyMax))
    (hCondZero : ∀ s s1, Inv s → MemFrame cfg.M (fun _ => False) s s1 →
      s1.mem.length ≤ s.mem.length + condE.memCost →
      MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf s) [] vs cs →
      condE.eval cfg witBits s.mem (envOf s) = 0 → Post s1)
    (hCondNz : ∀ s s1, Inv s → MemFrame cfg.M (fun _ => False) s s1 →
      s1.mem.length ≤ s.mem.length + condE.memCost →
      MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf s) [] vs cs →
      condE.eval cfg witBits s.mem (envOf s) ≠ 0 →
      BodyPre s1 ∧ Var s1 ≤ Var s)
    (hBodySafe : ∀ sc s', BodyPre sc → Inv s' →
      cfg.minAddr ≤ s'.mem.length ∧ s'.mem.length + 4 ≤ cfg.maxMem)
    (hBodyPc : ∀ s p, BodyPre s → BodyPre { s with pc := p })
    (hVarPc : ∀ s p, Var { s with pc := p } = Var s)
    (hInvPc : ∀ s p, Inv s → Inv { s with pc := p })
    (hPostPc : ∀ s p, Post s → Post { s with pc := p })
    (hBodyPos : ∀ s, BodyPre s → 0 < Var s) :
    MiniExecBlockOk lib (whileMini (condE.compile 0) bodyBlk) cfg dataBits witBits Inv
      (fun _ s' => Post s')
      (fun s => (Var s + 1) * (condE.timeCost + BBodyMax + 2)) :=
  miniFrameOk_whileExpr Inv BodyPre Post Var envOf condE BBodyMax vs cs
    hInvOk hBodyOk hCondZero hCondNz hBodySafe hBodyPc hVarPc hInvPc hPostPc hBodyPos

theorem miniStateOk_returnExpr {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {e : MiniExpr K} {P : MiniState → Prop} {envOf : MiniState → Fin K → ℕ} {Δ : ℕ}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop} {args : List ℕ}
    (hBound : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (hP : ∀ s, P s → FrameInv cfg Mut dataBits witBits fp K s0 (envOf s) vs cs Δ s ∧
      e.safe cfg witBits s.mem (envOf s) ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem)
    (hPost : ∀ s s', P s →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' →
      s'.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 →
      PostMem s0.mem args s'.mem [e.eval cfg witBits s.mem (envOf s)]) :
    MiniStateOk lib (seqMini (e.compile 0) freeFrameProg) cfg dataBits witBits P
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 ∧
        PostMem s0.mem args s'.mem res)
      (e.timeCost + 2) := by
  intro code hext off ms b remFuel hc hrel hlen hpc hp hcont
  have ⟨⟨hf, hf0, hml⟩, hs, hmm⟩ := hP ms hp
  exact (miniFrameOk_returnExpr (envOf ms) e vs cs (fun _ h => h) hBound)
    hext hc hrel hlen hpc ⟨hf, hs, hmm⟩ fun ms' hpc' ⟨hok', hf', hml'⟩ =>
    have hf0' := memFrame_false_to_frameMut hf0 hf'
    have hml0' : ms'.mem.length ≤ s0.mem.length + Δ + e.memCost + 4 := by omega
    hcont ms' hpc' ⟨[e.eval cfg witBits ms.mem (envOf ms)], by simpa using hok',
      hf0', hml0', hPost ms ms' hp hf0' hml0'⟩

theorem miniExecBlockOk_frameSubBody {lib : List MiniInstr} {nArgs K : ℕ}
    (bodyMem bodyTime : List ℕ → ℕ)
    {body : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    (hArgsK : nArgs ≤ K)
    (hPreArgs : ∀ mem args, PreMem mem args → args.length = nArgs)
    (hPreAlloc : ∀ (m0 m1 : MiniState) args,
      MemFrame cfg.M (fun _ => False) m0 m1 → PreMem m0.mem args → PreMem m1.mem args)
    (hPostAlloc : ∀ (m0 m1 m2 : MiniState) args res,
      MemFrame cfg.M (fun _ => False) m0 m1 →
      MemFrame cfg.M (fun _ => False) m0 m2 →
      PostMem m1.mem args m2.mem res → PostMem m0.mem args m2.mem res)
    (hBody : ∀ (Mut : ℕ → Prop) (args vs cs : List ℕ) (fp : ℕ) (s0 : MiniState),
      args.length = nArgs → cfg.minAddr ≤ fp → fp ≤ s0.mem.length →
      (∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp) →
      MiniStateOk lib body cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp K s0
            (fun j : Fin K => args.getD j.1 0) vs cs 0 s ∧
          PreMem s.mem args ∧ s.mem.length + bodyMem args ≤ cfg.maxMem)
        (fun s' => ∃ res,
          MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem args ∧
          PostMem s0.mem args s'.mem res)
        (bodyTime args)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (seqMini (allocFrameProg nArgs K) body) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          PreMem s.mem args ∧
          s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => 2 + 6 * nArgs + bodyTime args) := by
  intro Mut args vs r cs code hext off ms b remFuel hc hrel hlen hpc
    ⟨hok0, hpre0, hmm0⟩ hcont
  have hArgsLen : args.length = nArgs := hPreArgs ms.mem args hpre0
  let fp := ms.mem.length + 2
  let env0 : Fin K → ℕ := fun j : Fin K => args.getD j.1 0
  have hfpMin : cfg.minAddr ≤ fp := by have := hok0.hLen; dsimp only [fp]; omega
  have hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp := by
    intro a ha; have := hok0.hMutBound a ha; dsimp only [fp]; omega
  have hAllocLen : (allocFrameProg nArgs K).length =
      (allocFrameProg args.length K).length := by rw [hArgsLen]
  let PreA : MiniState → Prop := fun s =>
    MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
      s = ms ∧
      PreMem s.mem args ∧
      s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem
  let MidA : MiniState → MiniState → Prop := fun _ s1 =>
    FrameInv cfg Mut dataBits witBits fp K s1 env0 vs (r :: cs) 0 s1 ∧
    MemFrame cfg.M (fun _ => False) ms s1 ∧
    s1.mem.length = ms.mem.length + K + 4 + 14 * nArgs ∧
    PreMem s1.mem args ∧
    s1.mem.length + bodyMem args ≤ cfg.maxMem
  let PostOut : MiniState → MiniState → Prop := fun s s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
      MemFrame cfg.M (fun _ => False) s s' ∧
      s'.mem.length ≤ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) ∧
      s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res
  have hAllocExec : MiniExecBlockOk lib (allocFrameProg nArgs K) cfg dataBits witBits
      PreA MidA (fun _ => 2 + 6 * nArgs) := by
    intro c' _ off' ms' b' rem' hc' hrel' hlen' hpc' ⟨hok', hmEq, hpre', hmm'⟩ hcont'
    refine miniHaltsWith_mono (by dsimp only; rw [hArgsLen])
      (miniBlockOk_allocFrame (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) args K
        (by rw [hArgsLen]; exact hArgsK) vs (r :: cs)
        hc' (by simpa [hArgsLen] using hrel') (by simpa [hArgsLen] using hlen')
        hpc' ⟨hok', by rw [hArgsLen]; omega⟩ (fun s1 hpc1 ⟨hf1, hfr1, hm1, hfp1⟩ => ?_))
    have henvEq : (fun j : Fin K => if h : j.1 < args.length then args[j.1]'h else 0) =
        env0 := by
      funext j; simp only [env0, List.getD_eq_getElem?_getD]
      split_ifs with hj
      · rw [List.getElem?_eq_getElem hj]; rfl
      · rw [List.getElem?_eq_none (by omega)]; rfl
    rw [henvEq, hmEq] at hf1
    rw [hArgsLen, hmEq] at hm1
    have hfrMs : MemFrame cfg.M (fun _ => False) ms s1 := hmEq ▸ hfr1
    exact hcont' s1 (by simpa [hArgsLen] using hpc1)
      ⟨⟨hf1, memFrame_refl cfg.M _ s1, le_rfl⟩, hfrMs, hm1,
        hPreAlloc ms s1 args hfrMs (hmEq ▸ hpre'), by rw [hmEq] at hmm'; omega⟩
  exact (miniExecBlockOk_seq
    (Pre1 := PreA) (Pre2 := fun s1 => ∃ s0, MidA s0 s1)
    (Post1 := MidA) (Post2 := fun s1 s' => ∃ s0, MidA s0 s1 ∧ PostOut ms s')
    (PostSeq := PostOut) (B1 := fun _ => 2 + 6 * nArgs) (B2 := fun _ => bodyTime args)
    (BSeq := fun _ => 2 + 6 * nArgs + bodyTime args)
    hAllocExec
    (fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨s0, hmid⟩ hcont' =>
      (hBody Mut args vs (r :: cs) fp ms' hArgsLen hfpMin
        (by have := hok0.hLen; omega) hMutB)
        he' hc' hrel' hlen' hpc' ⟨hmid.1, hmid.2.2.2.1, hmid.2.2.2.2⟩
        fun s2 hpc2 ⟨res, hok2, hf12, hml2, hp2⟩ =>
          have hfMs2 : MemFrame cfg.M (fun _ => False) ms s2 :=
            memFrame_of_alloc_frame hmid.2.1 rfl hf12 (memFrame_refl cfg.M _ s2)
          hcont' s2 hpc2 ⟨s0, hmid, res, hok2, hfMs2, by omega, by omega,
            hPostAlloc ms ms' s2 args res hmid.2.1 hfMs2 hp2⟩)
    (fun s0 s1 _ hmid => ⟨s0, hmid⟩)
    (fun s s1 s2 ⟨_, hmEq, _, _⟩ ⟨_, _, hm1, _⟩ ⟨_, _, res, hok2, hfMs2, hml2, hmm2, hp2⟩ => by
      subst hmEq
      exact ⟨res, hok2, hfMs2, hml2, hmm2, hp2⟩)
    (fun _ _ => by omega)
    (fun _ _ _ _ => by omega))
    hext hc hrel hlen hpc ⟨hok0, rfl, hpre0, hmm0⟩ hcont

end FrameHelpers

section PureNatLemmas

theorem readBigEndian_step_add (idx : ℕ) (f : ℕ → Bool) (off : ℕ) :
    readBigEndian (idx + 1) f off =
      2 * readBigEndian idx f off + (if f (off + idx) then 1 else 0) := by
  induction idx generalizing off with
  | zero => simp [readBigEndian]
  | succ k ih =>
    unfold readBigEndian
    rw [ih (off + 1), show off + 1 + k = off + (k + 1) by omega]
    cases f off
    · simp only [Bool.false_eq_true, if_false, Nat.zero_add]
    · simp only [if_true, pow_succ']; omega

theorem readBigEndian_lt_two_pow (len : ℕ) (f : ℕ → Bool) (off : ℕ) :
    readBigEndian len f off < 2 ^ len := by
  induction len generalizing off with
  | zero => simp [readBigEndian]
  | succ k ih =>
    unfold readBigEndian
    have := ih (off + 1)
    cases f off
    · simp only [Bool.false_eq_true, if_false, Nat.zero_add, pow_succ']; omega
    · simp only [if_true, pow_succ']; omega

theorem readFieldElem_step (idx : ℕ) (f : ℕ → Bool) (off pow2 : ℕ) (hp : pow2 = 2 ^ idx) :
    (List.finRange (idx + 1)).foldl
        (fun acc bit => if f (off + bit.val) then acc + 2 ^ bit.val else acc) 0 =
      (List.finRange idx).foldl
        (fun acc bit => if f (off + bit.val) then acc + 2 ^ bit.val else acc) 0 +
        (if f (off + idx) then pow2 else 0) := by
  rw [List.finRange_succ_last, List.foldl_concat]
  simp only [Fin.val_last, List.foldl_map, Fin.val_castSucc, hp]
  cases f (off + idx) <;> simp

theorem readFieldElem_lt_two_pow (m : ℕ) (f : ℕ → Bool) (off : ℕ) :
    readFieldElem m f off < 2 ^ m := by
  unfold readFieldElem
  induction m with
  | zero => simp
  | succ k ih =>
    rw [readFieldElem_step k f off (2 ^ k) rfl]
    cases f (off + k) <;> simp [pow_succ'] <;> omega

theorem two_pow_clog_lt_two_mul {n : ℕ} (hn : 0 < n) : 2 ^ Nat.clog 2 n < 2 * n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn2
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ']
    omega

theorem natRoot200_le (M : ℕ) : natRoot200 M ≤ M := by
  unfold natRoot200
  cases h : (List.range (M + 1)).find? (fun k => decide (M < (k + 1) ^ 200)) with
  | none => simp
  | some k =>
    have hm : k ∈ List.range (M + 1) := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hm
    simp; omega

theorem natRoot200_spec_step {M k : ℕ} (hk : k ≤ M)
    (hprev : ∀ j < k, ¬ M < (j + 1) ^ 200) :
    (k = natRoot200 M ↔ M < (k + 1) ^ 200) := by
  unfold natRoot200
  have hsplit : List.range (M + 1) =
      List.range k ++ k :: (List.range (M - k)).map (k + 1 + ·) := by
    rw [show M + 1 = k + (1 + (M - k)) by omega, List.range_add]
    congr 1
    rw [show 1 + (M - k) = (M - k) + 1 by omega, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 2; funext a; omega
  have heq : (List.range (M + 1)).find? (fun j => decide (M < (j + 1) ^ 200)) =
      if M < (k + 1) ^ 200 then some k else
        ((List.range (M - k)).map (k + 1 + ·)).find?
          (fun j => decide (M < (j + 1) ^ 200)) := by
    rw [hsplit, List.find?_append]
    have hnone : (List.range k).find? (fun j => decide (M < (j + 1) ^ 200)) = none := by
      rw [List.find?_eq_none]
      intro j hj
      rw [List.mem_range] at hj
      simp [hprev j hj]
    rw [hnone, Option.none_or, List.find?_cons]
    by_cases hlt : M < (k + 1) ^ 200 <;> simp [hlt]
  rw [heq]
  by_cases hlt : M < (k + 1) ^ 200
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, iff_false]
    intro heq2
    cases hdrop : ((List.range (M - k)).map (k + 1 + ·)).find?
        (fun j => decide (M < (j + 1) ^ 200)) with
    | none =>
      rw [hdrop] at heq2
      have hkEq : k = M := by simpa using heq2
      have hnot : M < (M + 1) ^ 200 := by
        have h1 : M + 1 ≤ (M + 1) ^ 200 := Nat.le_self_pow (by decide) (M + 1)
        omega
      rw [hkEq] at hlt
      exact hlt hnot
    | some j =>
      rw [hdrop] at heq2
      have hmem : j ∈ (List.range (M - k)).map (k + 1 + ·) :=
        List.mem_of_find?_eq_some hdrop
      obtain ⟨idx, _, hjEq⟩ := List.mem_map.mp hmem
      have hjEq2 : j = k := by simpa using heq2.symm
      omega

theorem natRoot200_pow_bound {M k : ℕ} (hprev : ∀ j < k, ¬ M < (j + 1) ^ 200) :
    (k + 1) ^ 200 ≤ 2 ^ 200 * (M + 1) := by
  by_cases hk : k = 0
  · subst hk; simp; omega
  · have hkm1 : k - 1 < k := by omega
    have hle := hprev (k - 1) hkm1
    have hkpow : k ^ 200 ≤ M := by
      have : k - 1 + 1 = k := by omega
      rw [this] at hle; omega
    have h2 : k + 1 ≤ 2 * k := by omega
    calc (k + 1) ^ 200 ≤ (2 * k) ^ 200 := Nat.pow_le_pow_left h2 200
      _ = 2 ^ 200 * k ^ 200 := by rw [Nat.mul_pow]
      _ ≤ 2 ^ 200 * (M + 1) := Nat.mul_le_mul_left _ (by omega)

theorem f2PolyMul_foldl_step (a b k : ℕ) :
    (List.range (k + 1)).foldl
        (fun acc i => if a.testBit i then acc ^^^ (b <<< i) else acc) 0 =
      let prev := (List.range k).foldl
        (fun acc i => if a.testBit i then acc ^^^ (b <<< i) else acc) 0
      if a.testBit k then prev ^^^ (b <<< k) else prev := by
  rw [List.range_succ, List.foldl_concat]

theorem f2PolyMul_foldl_lt (a b k cb : ℕ) (hb : b < 2 ^ cb) :
    (List.range k).foldl (fun acc i => if a.testBit i then acc ^^^ (b <<< i) else acc) 0 <
      2 ^ (k + cb) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [f2PolyMul_foldl_step]
    have hlt1 : (List.range k).foldl
        (fun acc i => if a.testBit i then acc ^^^ (b <<< i) else acc) 0 < 2 ^ (k + 1 + cb) :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    split_ifs
    · have hsh : b <<< k < 2 ^ (k + 1 + cb) := by
        rw [Nat.shiftLeft_eq]
        calc b * 2 ^ k < 2 ^ cb * 2 ^ k := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
          _ = 2 ^ (k + cb) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (k + 1 + cb) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.xor_lt_two_pow hlt1 hsh
    · exact hlt1

theorem f2PolyMul_lt {a b ca cb : ℕ} (ha : a < 2 ^ ca) (hb : b < 2 ^ cb) :
    f2PolyMul a b < 2 ^ (ca + cb) := by
  unfold f2PolyMul
  have hlog : Nat.clog 2 (a + 1) ≤ ca := Nat.clog_le_iff_le_pow (by decide) |>.mpr (by omega)
  exact lt_of_lt_of_le (f2PolyMul_foldl_lt a b (Nat.clog 2 (a + 1)) cb hb)
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- Helper step function matching `f2PolyMod`'s inner fold step. -/
def f2ModStep (p m rem i : ℕ) : ℕ :=
  if m ≤ i ∧ rem.testBit i then rem ^^^ (p <<< (i - m)) else rem

theorem f2PolyMod_fold_step (p m rem j : ℕ) :
    (List.range (j + 1)).reverse.foldl (f2ModStep p m) rem =
      (List.range j).reverse.foldl (f2ModStep p m) (f2ModStep p m rem j) := by
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.foldl_cons]

theorem f2PolyMod_fold_le (p m rem i : ℕ) (him : i ≤ m) :
    (List.range i).reverse.foldl (f2ModStep p m) rem = rem := by
  induction i generalizing rem with
  | zero => simp
  | succ j ih =>
    rw [f2PolyMod_fold_step, ih (him := by omega)]
    unfold f2ModStep
    have hj : ¬ (m ≤ j) := by omega
    simp [hj]

theorem f2PolyMod_lt_step {p m rem j cap : ℕ} (hp : p < 2 ^ (m + 1)) (hrem : rem < 2 ^ cap)
    (hmj : m ≤ j) (hj : j < cap) :
    f2ModStep p m rem j < 2 ^ cap := by
  unfold f2ModStep
  split_ifs with hcond
  · have hsh : p <<< (j - m) < 2 ^ cap := by
      rw [Nat.shiftLeft_eq]
      calc p * 2 ^ (j - m) < 2 ^ (m + 1) * 2 ^ (j - m) :=
            Nat.mul_lt_mul_of_pos_right hp (Nat.two_pow_pos _)
        _ = 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.xor_lt_two_pow hrem hsh
  · exact hrem

theorem lt_two_pow_of_testBit {x n : ℕ} (hx : x < 2 ^ (n + 1)) (hbit : x.testBit n = false) :
    x < 2 ^ n := by
  have hlt2 : x / 2 ^ n < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr (by rw [← pow_succ']; exact hx)
  cases hq : x / 2 ^ n with
  | zero => exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hq
  | succ k =>
    cases k with
    | zero =>
      have htr : x.testBit n = true := by simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hq]
      rw [hbit] at htr; cases htr
    | succ m => rw [hq] at hlt2; omega

theorem testBit_top_of_bounds {p m : ℕ} (hpLo : 2 ^ m ≤ p) (hpHi : p < 2 ^ (m + 1)) :
    p.testBit m = true := by
  have h1 : 1 ≤ p / 2 ^ m := Nat.div_pos hpLo (Nat.two_pow_pos _)
  have h2 : p / 2 ^ m < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by rw [← pow_succ']; exact hpHi)
  have heq : p / 2 ^ m = 1 := by omega
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, heq]

theorem f2PolyMod_lt_out {p m rem i : ℕ} (hpLo : 2 ^ m ≤ p) (hpHi : p < 2 ^ (m + 1))
    (hrem : rem < 2 ^ max i m) :
    (List.range i).reverse.foldl (f2ModStep p m) rem < 2 ^ m := by
  induction i generalizing rem with
  | zero => simpa using hrem
  | succ j ih =>
    by_cases hjm : m ≤ j
    · rw [f2PolyMod_fold_step]
      have hmax : max (j + 1) m = j + 1 := by omega
      rw [hmax] at hrem
      apply ih
      rw [show max j m = j by omega]
      unfold f2ModStep
      by_cases hb : rem.testBit j
      · simp only [hjm, hb, and_self, ↓reduceIte]
        have hxorLt : rem ^^^ (p <<< (j - m)) < 2 ^ (j + 1) := by
          have hsh : p <<< (j - m) < 2 ^ (j + 1) := by
            rw [Nat.shiftLeft_eq]
            calc p * 2 ^ (j - m) < 2 ^ (m + 1) * 2 ^ (j - m) :=
                  Nat.mul_lt_mul_of_pos_right hpHi (Nat.two_pow_pos _)
              _ = 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
          exact Nat.xor_lt_two_pow hrem hsh
        apply lt_two_pow_of_testBit hxorLt
        rw [Nat.testBit_xor, hb, Nat.testBit_shiftLeft]
        simp only [show j ≥ j - m by omega, decide_true, Bool.true_and,
          show j - (j - m) = m by omega, testBit_top_of_bounds hpLo hpHi]
        decide
      · simp only [hjm, hb]
        exact lt_two_pow_of_testBit hrem (Bool.eq_false_iff.mpr hb)
    · have him : j + 1 ≤ m := by omega
      rw [f2PolyMod_fold_le p m rem (j + 1) him]
      have hmax : max (j + 1) m = m := by omega
      rwa [hmax] at hrem

theorem f2PolyMod_lt {a p m : ℕ} (hpLo : 2 ^ m ≤ p) (hpHi : p < 2 ^ (m + 1)) :
    f2PolyMod a p m < 2 ^ m := by
  unfold f2PolyMod
  have hlog : a < 2 ^ Nat.clog 2 (a + 1) := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (a + 1)
    omega
  exact f2PolyMod_lt_out hpLo hpHi
    (lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))

end PureNatLemmas

section CoreOps

/-! ### 1. `readBEDataSlice (len, off, base, limit)` -/

/-- Subroutine reading `len` big-endian bits from `dataBits (base + off ..)` clamped at `limit`.
Locals (`K = 6`): `0: len`, `1: off`, `2: base`, `3: limit`, `4: acc`, `5: idx`. -/
def readBEDataSliceCode : List MiniInstr :=
  seqMini (allocFrameProg 4 6)
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 4))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 5))
        (seqMini
          (whileMini ((MiniExpr.bin .lt (.var 5) (.var 0) : MiniExpr 6).compile 0)
            (seqMini
              (seqMini
                ((MiniExpr.bin .lt (.bin .add (.var 1) (.var 5)) (.var 3) : MiniExpr 6).compile 0)
                (ifJzMini
                  (seqMini ((MiniExpr.bin .add (.var 4) (.var 4) : MiniExpr 6).compile 0)
                    (setLocalProg 0 4))
                  (seqMini
                    ((MiniExpr.bin .add (.bin .add (.var 4) (.var 4))
                      (.load (.bin .add (.var 2)
                        (.bin .add (.var 1) (.var 5)))) : MiniExpr 6).compile 0)
                    (setLocalProg 0 4))))
              (seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 6).compile 0)
                (setLocalProg 0 5))))
          (seqMini ((MiniExpr.var 4 : MiniExpr 6).compile 0) freeFrameProg))))

theorem readBEDataSlice_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib readBEDataSliceCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ len off base limit, args = [len, off, base, limit] ∧
            2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
            off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W) ∧
          s.mem.length + (6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ len off base limit, args = [len, off, base, limit] ∧
            res = [readBigEndian len
              (fun i => if i < limit then dataBits (base + i) else false) off]))
        (fun _ => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ len off base limit, args = [len, off, base, limit] ∧
      2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
      off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ len off base limit, args = [len, off, base, limit] ∧
      res = [readBigEndian len
        (fun i => if i < limit then dataBits (base + i) else false) off]
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 4) (K := 6)
    (fun args => args.getD 0 0 * 140 + 160)
    (fun args => 20 + (args.getD 0 0 + 1) * 80)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide)
    (fun _ _ ⟨_, _, _, _, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨len, offA, base, limit, hargs, hlenW, hlimM, hoffW, hboffW⟩
  subst hargs
  let fSlice : ℕ → Bool := fun i => if i < limit then dataBits (base + i) else false
  let envFn : ℕ → ℕ → Fin 6 → ℕ := fun acc idx j =>
    match j.1 with
    | 0 => len | 1 => offA | 2 => base | 3 => limit | 4 => acc | _ => idx
  have henv0 : (fun j : Fin 6 => ([len, offA, base, limit] : List ℕ).getD j.1 0) =
      envFn 0 0 := by
    funext j; fin_cases j <;> rfl
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn 0 0) vs cs 0 s ∧
    s0.mem.length + (len * 140 + 160) ≤ cfg.maxMem
  let P1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn 0 0) vs cs 24 s ∧
    s0.mem.length + (len * 140 + 160) ≤ cfg.maxMem
  let Inv : MiniState → Prop := fun s =>
    ∃ acc idx, idx ≤ len ∧ acc = readBigEndian idx fSlice offA ∧ acc < 2 ^ idx ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn acc idx) vs cs (24 + idx * 140) s ∧
      s0.mem.length + (len * 140 + 160) ≤ cfg.maxMem
  let BodyPreAt : ℕ → MiniState → Prop := fun idx s =>
    ∃ acc, idx < len ∧ acc = readBigEndian idx fSlice offA ∧ acc < 2 ^ idx ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn acc idx) vs cs
        (24 + idx * 140 + 18) s ∧
      s0.mem.length + (len * 140 + 160) ≤ cfg.maxMem
  let BodyPre : MiniState → Prop := fun s => ∃ idx, BodyPreAt idx s
  let MidIfAt : ℕ → MiniState → Prop := fun idx s =>
    ∃ acc, idx < len ∧
      acc = readBigEndian (idx + 1) fSlice offA ∧ acc < 2 ^ (idx + 1) ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn acc idx) vs cs
        (24 + idx * 140 + 114) s ∧
      s0.mem.length + (len * 140 + 160) ≤ cfg.maxMem
  let LoopPost : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 6 s0
      (envFn (readBigEndian len fSlice offA) len) vs cs (24 + len * 140 + 18) s ∧
    s0.mem.length + (len * 140 + 160) ≤ cfg.maxMem
  let OutPost : MiniState → Prop := fun s' => ∃ res,
    MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
    MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 6) s0 s' ∧
    s'.mem.length ≤ s0.mem.length + (len * 140 + 160) ∧
    PostMem s0.mem [len, offA, base, limit] s'.mem res
  have hS1 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 4))
      cfg dataBits witBits P0 (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn 0 0) vs cs 12 s ∧ s0.mem.length + (len * 140 + 160) ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (4 : Fin 6)) (e := (.const 0 : MiniExpr 6)) (envOf := readEnv fp 6)
      (fun s ⟨hf, hm⟩ => ⟨by rw [miniFrameOk_readEnv_eq hf.1]; exact hf,
        by simp [MiniExpr.safe],
        by have := hf.2.2; have : (MiniExpr.const 0 : MiniExpr 6).memCost = 2 := rfl; omega⟩)
      (fun s s' ⟨hf, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf.1] at hfi
        simp only [MiniExpr.eval] at hfi
        have : Function.update (envFn 0 0) (4 : Fin 6) 0 = envFn 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [this] at hfi
        exact ⟨hfi, hm⟩)
  have hS2 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 6).compile 0) (setLocalProg 0 5))
      cfg dataBits witBits (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn 0 0) vs cs 12 s ∧ s0.mem.length + (len * 140 + 160) ≤ cfg.maxMem) P1 6 :=
    miniStateOk_setVar (i := (5 : Fin 6)) (e := (.const 0 : MiniExpr 6)) (envOf := readEnv fp 6)
      (fun s ⟨hf, hm⟩ => ⟨by rw [miniFrameOk_readEnv_eq hf.1]; exact hf,
        by simp [MiniExpr.safe],
        by have := hf.2.2; have : (MiniExpr.const 0 : MiniExpr 6).memCost = 2 := rfl; omega⟩)
      (fun s s' ⟨hf, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf.1] at hfi
        simp only [MiniExpr.eval] at hfi
        have : Function.update (envFn 0 0) (5 : Fin 6) 0 = envFn 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [this] at hfi
        exact ⟨hfi, hm⟩)
  let condLT : MiniExpr 6 := .bin .lt (.var 5) (.var 0)
  let ifCond : MiniExpr 6 := .bin .lt (.bin .add (.var 1) (.var 5)) (.var 3)
  let thenExpr : MiniExpr 6 := .bin .add (.var 4) (.var 4)
  let elseExpr : MiniExpr 6 := .bin .add (.bin .add (.var 4) (.var 4))
    (.load (.bin .add (.var 2) (.bin .add (.var 1) (.var 5))))
  let stepIdx : MiniExpr 6 := .bin .add (.var 5) (.const 1)
  have hThen : ∀ idx, MiniStateOk lib (seqMini (thenExpr.compile 0) (setLocalProg 0 4))
      cfg dataBits witBits
      (fun s => ∃ s1, BodyPreAt idx s1 ∧
        ifCond.eval cfg witBits s1.mem (readEnv fp 6 s1) = 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧
        s.mem.length ≤ s1.mem.length + ifCond.memCost) (MidIfAt idx) 14 := fun idx =>
    miniStateOk_setVar (i := (4 : Fin 6)) (e := thenExpr) (envOf := readEnv fp 6)
      (fun s ⟨s1, ⟨acc, hidx, hacc, hpow, hf1, hm⟩, hcond0, hfs, hfr, hml⟩ => by
        have henv : readEnv fp 6 s1 = envFn acc idx := miniFrameOk_readEnv_eq hf1.1
        have hfs' : MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s) [] vs cs := by
          rw [miniFrameOk_readEnv_eq hfs]; exact hfs
        have hfAll : FrameInv cfg Mut dataBits witBits fp 6 s0 (readEnv fp 6 s) vs cs
            (24 + idx * 140 + 46) s := by
          refine ⟨hfs', memFrame_false_to_frameMut hf1.2.1 hfr, ?_⟩
          have := hf1.2.2; have : ifCond.memCost = 28 := rfl; omega
        have h2a : acc + acc < 2 ^ cfg.W := by
          have : 2 ^ (idx + 1) ≤ 2 ^ len := Nat.pow_le_pow_right (by decide) hidx
          rw [pow_succ'] at this; omega
        have hsafe : thenExpr.safe cfg witBits s.mem (readEnv fp 6 s) := by
          rw [miniFrameOk_readEnv_eq hfs, henv]
          dsimp only [thenExpr, MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval]
          refine ⟨by decide, trivial, trivial, ?_⟩
          change acc + acc < 2 ^ cfg.W
          exact h2a
        exact ⟨hfAll, hsafe, by have := hfAll.2.2; have : thenExpr.memCost = 18 := rfl; omega⟩)
      (fun s s' ⟨s1, ⟨acc, hidx, hacc, hpow, hf1, hm⟩, hcond0, hfs, hfr, hml⟩ hfi _ => by
        have henv1 : readEnv fp 6 s1 = envFn acc idx := miniFrameOk_readEnv_eq hf1.1
        have henv : readEnv fp 6 s = envFn acc idx :=
          (miniFrameOk_readEnv_eq hfs).trans henv1
        have hnot : ¬ (offA + idx < limit) := by
          rw [henv1] at hcond0
          simpa [ifCond, MiniExpr.eval, miniBinEval, envFn] using hcond0
        have hev : thenExpr.eval cfg witBits s.mem (readEnv fp 6 s) = 2 * acc := by
          rw [henv]; simp [thenExpr, MiniExpr.eval, miniBinEval, envFn]; omega
        rw [hev] at hfi
        have hupd : Function.update (envFn acc idx) (4 : Fin 6) (2 * acc) =
            envFn (2 * acc) idx := by
          funext j; fin_cases j <;> rfl
        rw [henv, hupd] at hfi
        have hbe : 2 * acc = readBigEndian (idx + 1) fSlice offA := by
          rw [readBigEndian_step_add, ← hacc]; simp [fSlice, hnot]
        have hlt2 : 2 * acc < 2 ^ (idx + 1) := by rw [pow_succ']; omega
        have hml' : s'.mem.length ≤ s0.mem.length + (24 + idx * 140 + 114) := by
          have := hfi.2.2; have : thenExpr.memCost = 18 := rfl; omega
        exact ⟨2 * acc, hidx, hbe, hlt2, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hElse : ∀ idx, MiniStateOk lib (seqMini (elseExpr.compile 0) (setLocalProg 0 4))
      cfg dataBits witBits
      (fun s => ∃ s1, BodyPreAt idx s1 ∧
        ifCond.eval cfg witBits s1.mem (readEnv fp 6 s1) ≠ 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧
        s.mem.length ≤ s1.mem.length + ifCond.memCost) (MidIfAt idx) 30 := fun idx =>
    miniStateOk_setVar (i := (4 : Fin 6)) (e := elseExpr) (envOf := readEnv fp 6)
      (fun s ⟨s1, ⟨acc, hidx, hacc, hpow, hf1, hm⟩, hcondNz, hfs, hfr, hml⟩ => by
        have henv1 : readEnv fp 6 s1 = envFn acc idx := miniFrameOk_readEnv_eq hf1.1
        have henv : readEnv fp 6 s = envFn acc idx :=
          (miniFrameOk_readEnv_eq hfs).trans henv1
        have hltLim : offA + idx < limit := by
          rw [henv1] at hcondNz
          simp only [ifCond, MiniExpr.eval, miniBinEval, envFn, ne_eq, ite_eq_right_iff,
            one_ne_zero, imp_false, not_not] at hcondNz
          exact hcondNz
        have haddrLtM : base + (offA + idx) < cfg.M := by omega
        have hmemBit : s.mem[base + (offA + idx)]? =
            some (if dataBits (base + (offA + idx)) then 1 else 0) :=
          hfs.1.hData (base + (offA + idx)) haddrLtM
        have hgetD : s.mem.getD (base + (offA + idx)) 0 =
            (if dataBits (base + (offA + idx)) then 1 else 0) := by
          simp [List.getD, hmemBit]
        have haddrLtMem : base + (offA + idx) < s.mem.length := by
          have := hfs.1.hLen; dsimp only [MiniCfg.minAddr] at this; omega
        have hsafe : elseExpr.safe cfg witBits s.mem (readEnv fp 6 s) := by
          rw [henv]
          have h2a : acc + acc < 2 ^ cfg.W := by
            have : 2 ^ (idx + 1) ≤ 2 ^ len := Nat.pow_le_pow_right (by decide) hidx
            rw [pow_succ'] at this; omega
          have h2ab : acc + acc + s.mem.getD (base + (offA + idx)) 0 < 2 ^ cfg.W := by
            rw [hgetD]
            have : 2 ^ (idx + 1) ≤ 2 ^ len := Nat.pow_le_pow_right (by decide) hidx
            rw [pow_succ'] at this; split_ifs <;> omega
          have h2ab' :
              acc + acc + (if dataBits (base + (offA + idx)) then 1 else 0) < 2 ^ cfg.W := by
            rw [← hgetD]; exact h2ab
          dsimp only [elseExpr, MiniExpr.safe, MiniExpr.eval, miniBinEval,
            isMiniBinOp, MiniBinSafe]
          change isMiniBinOp .add ∧ (isMiniBinOp .add ∧ True ∧ True ∧ acc + acc < 2 ^ cfg.W) ∧
            ((isMiniBinOp .add ∧ True ∧ (isMiniBinOp .add ∧ True ∧ True ∧ offA + idx < 2 ^ cfg.W) ∧
              base + (offA + idx) < 2 ^ cfg.W) ∧ base + (offA + idx) < s.mem.length ∧
              base + (offA + idx) ≠ cfg.M) ∧
            acc + acc + s.mem.getD (base + (offA + idx)) 0 < 2 ^ cfg.W
          rw [hgetD]
          refine ⟨Or.inl rfl, ⟨Or.inl rfl, trivial, trivial, h2a⟩,
            ⟨⟨Or.inl rfl, trivial, ⟨Or.inl rfl, trivial, trivial, by omega⟩, by omega⟩,
              haddrLtMem, by omega⟩, h2ab'⟩
        have hfAll : FrameInv cfg Mut dataBits witBits fp 6 s0 (readEnv fp 6 s) vs cs
            (24 + idx * 140 + 46) s := by
          refine ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
            memFrame_false_to_frameMut hf1.2.1 hfr, ?_⟩
          have := hf1.2.2; have : ifCond.memCost = 28 := rfl; omega
        exact ⟨hfAll, hsafe, by have := hfAll.2.2; have : elseExpr.memCost = 50 := rfl; omega⟩)
      (fun s s' ⟨s1, ⟨acc, hidx, hacc, hpow, hf1, hm⟩, hcondNz, hfs, hfr, hml⟩ hfi _ => by
        have henv1 : readEnv fp 6 s1 = envFn acc idx := miniFrameOk_readEnv_eq hf1.1
        have henv : readEnv fp 6 s = envFn acc idx :=
          (miniFrameOk_readEnv_eq hfs).trans henv1
        have hltLim : offA + idx < limit := by
          rw [henv1] at hcondNz
          simp only [ifCond, MiniExpr.eval, miniBinEval, envFn, ne_eq, ite_eq_right_iff,
            one_ne_zero, imp_false, not_not] at hcondNz
          exact hcondNz
        have haddrLtM : base + (offA + idx) < cfg.M := by omega
        have hmemBit : s.mem[base + (offA + idx)]? =
            some (if dataBits (base + (offA + idx)) then 1 else 0) :=
          hfs.1.hData (base + (offA + idx)) haddrLtM
        have hgetD : s.mem.getD (base + (offA + idx)) 0 =
            (if dataBits (base + (offA + idx)) then 1 else 0) := by
          simp [List.getD, hmemBit]
        let bitVal := if dataBits (base + (offA + idx)) then 1 else 0
        have hev : elseExpr.eval cfg witBits s.mem (readEnv fp 6 s) = 2 * acc + bitVal := by
          rw [henv]
          change (acc + acc) + s.mem.getD (base + (offA + idx)) 0 = 2 * acc + bitVal
          rw [hgetD]; omega
        rw [hev] at hfi
        have hupd : Function.update (envFn acc idx) (4 : Fin 6) (2 * acc + bitVal) =
            envFn (2 * acc + bitVal) idx := by
          funext j; fin_cases j <;> rfl
        rw [henv, hupd] at hfi
        have hbe : 2 * acc + bitVal = readBigEndian (idx + 1) fSlice offA := by
          rw [readBigEndian_step_add, ← hacc]; simp [fSlice, hltLim, bitVal]
        have hlt2 : 2 * acc + bitVal < 2 ^ (idx + 1) := by
          rw [pow_succ']; dsimp only [bitVal]; split_ifs <;> omega
        have hml' : s'.mem.length ≤ s0.mem.length + (24 + idx * 140 + 114) := by
          have := hfi.2.2; have : elseExpr.memCost = 50 := rfl; omega
        exact ⟨2 * acc + bitVal, hidx, hbe, hlt2, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hIfBody : ∀ idx, MiniStateOk lib
      (seqMini (ifCond.compile 0)
        (ifJzMini (seqMini (thenExpr.compile 0) (setLocalProg 0 4))
          (seqMini (elseExpr.compile 0) (setLocalProg 0 4))))
      cfg dataBits witBits (BodyPreAt idx) (MidIfAt idx) 46 := fun idx =>
    miniStateOk_ifExpr (readEnv fp 6) ifCond vs cs
      (fun s ⟨acc, hidx, hacc, hpow, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : ifCond.safe cfg witBits s.mem (envFn acc idx) := by
          dsimp only [ifCond, MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval]
          refine ⟨by decide, ⟨by decide, trivial, trivial, ?_⟩, trivial, trivial⟩
          change offA + idx < 2 ^ cfg.W
          omega
        exact ⟨hf1.1, hsafe, by have := hf1.2.2; have : ifCond.memCost = 28 := rfl; omega⟩)
      (hThen idx) (hElse idx)
      (fun s hs => by
        rcases hs with ⟨_, hidx, _, _, hf1, hm⟩
        have hlen := hf1.2.2
        have hmul : idx * 140 ≤ len * 140 := Nat.mul_le_mul_right 140 (Nat.le_of_lt hidx)
        exact ⟨hf1.1.1.hLen, by omega⟩)
      (fun s p ⟨acc, hidx, hbe, hlt2, hf1, hm⟩ =>
        ⟨acc, hidx, hbe, hlt2, frameInv_with_pc p hf1, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  let Var : MiniState → ℕ := fun s => len - readEnv fp 6 s (5 : Fin 6)
  have hStepIdx : ∀ idx, MiniStateOk lib (seqMini (stepIdx.compile 0) (setLocalProg 0 5))
      cfg dataBits witBits (MidIfAt idx) (fun s => Inv s ∧ Var s < len - idx) 11 := fun idx =>
    miniStateOk_setVar (i := (5 : Fin 6)) (e := stepIdx) (envOf := readEnv fp 6)
      (fun s ⟨acc, hidx, hbe, hlt2, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : stepIdx.safe cfg witBits s.mem (envFn acc idx) := by
          dsimp only [stepIdx, MiniExpr.safe, isMiniBinOp, MiniBinSafe, MiniExpr.eval]
          refine ⟨by decide, trivial, ?_, ?_⟩
          · exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
              (Nat.pow_le_pow_right (by decide) cfg.hW5)
          · change idx + 1 < 2 ^ cfg.W; omega
        exact ⟨hf1, hsafe, by have := hf1.2.2; have : stepIdx.memCost = 12 := rfl; omega⟩)
      (fun s s' ⟨acc, hidx, hbe, hlt2, hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : stepIdx.eval cfg witBits s.mem (envFn acc idx) = idx + 1 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn acc idx) (5 : Fin 6) (idx + 1) =
            envFn acc (idx + 1) := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hml' : s'.mem.length ≤ s0.mem.length + (24 + (idx + 1) * 140) := by
          have := hfi.2.2; have : stepIdx.memCost = 12 := rfl; omega
        have hinv' : Inv s' := ⟨acc, idx + 1, hidx, hbe, hlt2, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩
        have hvar' : Var s' = len - (idx + 1) := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
        exact ⟨hinv', by omega⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hBody : MiniExecBlockOk lib
      (seqMini
        (seqMini (ifCond.compile 0)
          (ifJzMini (seqMini (thenExpr.compile 0) (setLocalProg 0 4))
            (seqMini (elseExpr.compile 0) (setLocalProg 0 4))))
        (seqMini (stepIdx.compile 0) (setLocalProg 0 5)))
      cfg dataBits witBits BodyPre (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 57) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx0, hp0⟩ hcont'
    have hvar0 : Var ms' = len - idx0 := by
      rcases hp0 with ⟨acc0, _, _, _, hf0, _⟩
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf0.1]; rfl
    exact (miniStateOk_seq (hIfBody idx0) (hStepIdx idx0))
      he' hc' hrel' hlen' hpc' hp0 fun s2 hpc2 ⟨hinv2, hlt2⟩ =>
        hcont' s2 hpc2 ⟨hinv2, by rw [hvar0]; exact hlt2⟩
  have hWhile : MiniExecBlockOk lib
      (whileMini (condLT.compile 0)
        (seqMini
          (seqMini (ifCond.compile 0)
            (ifJzMini (seqMini (thenExpr.compile 0) (setLocalProg 0 4))
              (seqMini (elseExpr.compile 0) (setLocalProg 0 4))))
          (seqMini (stepIdx.compile 0) (setLocalProg 0 5))))
      cfg dataBits witBits Inv (fun _ s' => LoopPost s')
      (fun s => (Var s + 1) * (condLT.timeCost + 57 + 2)) :=
    miniStateOk_whileExpr Inv BodyPre LoopPost Var (readEnv fp 6) condLT 57 vs cs
      (fun s ⟨acc, idx, hidx, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : condLT.safe cfg witBits s.mem (envFn acc idx) := by
          dsimp only [condLT, MiniExpr.safe, isMiniBinOp, MiniBinSafe]
          exact ⟨by decide, trivial, trivial, trivial⟩
        exact ⟨hf1.1, hsafe, by have := hf1.2.2; have : condLT.memCost = 18 := rfl; omega⟩)
      hBody
      (fun s s1 ⟨acc, idx, hidx, hacc, _, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hge : len ≤ idx := by
          simpa [condLT, MiniExpr.eval, miniBinEval, envFn] using hcz
        have hieq : idx = len := by omega
        have hml1 : s1.mem.length ≤ s0.mem.length + (24 + len * 140 + 18) := by
          have := hf1.2.2; have : condLT.memCost = 18 := rfl; rw [← hieq]; omega
        rw [miniFrameOk_readEnv_eq hf1.1, hacc, hieq] at hf1'
        exact ⟨⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨acc, idx, hidx, hacc, hpow, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hlt : idx < len := by
          simp only [condLT, MiniExpr.eval, miniBinEval, envFn, ne_eq, ite_eq_right_iff,
            one_ne_zero, imp_false, not_not] at hcnz
          exact hcnz
        have hml1 : s1.mem.length ≤ s0.mem.length + (24 + idx * 140 + 18) := by
          have := hf1.2.2; have : condLT.memCost = 18 := rfl; omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : Var s1 = len - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : Var s = len - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨idx, acc, hlt, hacc, hpow,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩, by omega⟩)
      (fun _ s' _ hs => by
        rcases hs with ⟨_, idx, hidx, _, _, hf1, hm⟩
        have hlen := hf1.2.2
        have hmul : idx * 140 ≤ len * 140 := Nat.mul_le_mul_right 140 hidx
        exact ⟨hf1.1.1.hLen, by omega⟩)
      (fun s p ⟨idx, acc, hidx, hacc, hpow, hf1, hm⟩ =>
        ⟨idx, acc, hidx, hacc, hpow, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨acc, idx, hidx, hacc, hpow, hf1, hm⟩ =>
        ⟨acc, idx, hidx, hacc, hpow, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨hf1, hm⟩ => ⟨frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨idx, acc, hidx, _, _, hf1, _⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; change 0 < len - idx; omega)
  have hWhileState : MiniStateOk lib
      (whileMini (condLT.compile 0)
        (seqMini
          (seqMini (ifCond.compile 0)
            (ifJzMini (seqMini (thenExpr.compile 0) (setLocalProg 0 4))
              (seqMini (elseExpr.compile 0) (setLocalProg 0 4))))
          (seqMini (stepIdx.compile 0) (setLocalProg 0 5))))
      cfg dataBits witBits P1 LoopPost ((len + 1) * 68) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => ⟨0, 0, Nat.zero_le _, rfl, Nat.two_pow_pos _, hf1, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : Var s = len := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have htc : condLT.timeCost = 9 := rfl
        rw [hvar, htc])
      hWhile
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 4 : MiniExpr 6).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost OutPost 6 :=
    miniStateOk_returnExpr (e := (.var 4 : MiniExpr 6)) (envOf := readEnv fp 6)
      (args := [len, offA, base, limit]) (PostMem := PostMem)
      hMutB
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmV : (MiniExpr.var 4 : MiniExpr 6).memCost = 8 := rfl
        exact ⟨⟨hf1.1, hf1.2.1, by have := hf1.2.2; omega⟩, trivial,
          by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfr hml => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        exact ⟨len, offA, base, limit, rfl, rfl⟩)
  have hSeq : MiniStateOk lib
      (seqMini (seqMini (MiniExpr.compile 0 (MiniExpr.const 0)) (setLocalProg 0 4))
        (seqMini (seqMini (MiniExpr.compile 0 (MiniExpr.const 0)) (setLocalProg 0 5))
          (seqMini
            (whileMini (condLT.compile 0)
              (seqMini
                (seqMini (ifCond.compile 0)
                  (ifJzMini (seqMini (thenExpr.compile 0) (setLocalProg 0 4))
                    (seqMini (elseExpr.compile 0) (setLocalProg 0 4))))
                (seqMini (stepIdx.compile 0) (setLocalProg 0 5))))
            (seqMini ((MiniExpr.var 4 : MiniExpr 6).compile 0) freeFrameProg))))
      cfg dataBits witBits P0 OutPost (6 + (6 + ((len + 1) * 68 + 6))) :=
    miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hWhileState hRet))
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 6 s0
      (fun j : Fin 6 => ([len, offA, base, limit] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [len, offA, base, limit] ∧
    s.mem.length + ([len, offA, base, limit].getD 0 0 * 140 + 160) ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 6) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + ([len, offA, base, limit].getD 0 0 * 140 + 160) ∧
      PostMem s0.mem [len, offA, base, limit] s'.mem res
  exact miniStateOk_mono (P' := PEntry) (Q' := QExit)
    (c' := 20 + ([len, offA, base, limit].getD 0 0 + 1) * 80)
    (fun s ⟨hf, _, hm⟩ => ⟨by rw [henv0] at hf; exact hf, by
      have hlen0 := hf.2.1.1
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hm
      omega⟩)
    (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr, by
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hml, hp⟩)
    (by simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega)
    hSeq hext hc hrel hlen hpc
    ⟨hfi, ⟨len, offA, base, limit, rfl, hlenW, hlimM, hoffW, hboffW⟩, hmm⟩ hcont

/-! ### Reusable `isMiniBinOp` and `PureNat` helpers -/

theorem isMiniBinOp_add : isMiniBinOp .add := by simp [isMiniBinOp]
theorem isMiniBinOp_sub : isMiniBinOp .sub := by simp [isMiniBinOp]
theorem isMiniBinOp_mul : isMiniBinOp .mul := by simp [isMiniBinOp]
theorem isMiniBinOp_div : isMiniBinOp .div := by simp [isMiniBinOp]
theorem isMiniBinOp_mod : isMiniBinOp .mod := by simp [isMiniBinOp]
theorem isMiniBinOp_band : isMiniBinOp .band := by simp [isMiniBinOp]
theorem isMiniBinOp_bxor : isMiniBinOp .bxor := by simp [isMiniBinOp]
theorem isMiniBinOp_bor : isMiniBinOp .bor := by simp [isMiniBinOp]
theorem isMiniBinOp_shl : isMiniBinOp .shl := by simp [isMiniBinOp]
theorem isMiniBinOp_shr : isMiniBinOp .shr := by simp [isMiniBinOp]
theorem isMiniBinOp_lt : isMiniBinOp .lt := by simp [isMiniBinOp]
theorem isMiniBinOp_eq : isMiniBinOp .eq := by simp [isMiniBinOp]

theorem nat_shr_band_one (a i : ℕ) :
    (a >>> i) &&& 1 = (if a.testBit i then 1 else 0) := by
  rw [Nat.and_one_is_mod]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem isPow2Bool_iff (n : ℕ) :
    isPow2Bool n = true ↔ 0 < n ∧ 2 ^ Nat.clog 2 n = n := by
  simp [isPow2Bool]

/-! ### 2. `readBEWitSlice (len, off)` -/

/-- Reads `len` big-endian bits from `witBits` starting at `off`.
Locals (`K = 4`): `0: len`, `1: off`, `2: acc`, `3: idx`. -/
def readBEWitSliceCode : List MiniInstr :=
  seqMini (allocFrameProg 2 4)
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 2))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 3))
        (seqMini
          (whileMini ((MiniExpr.bin .lt (.var 3) (.var 0) : MiniExpr 4).compile 0)
            (seqMini
              (seqMini
                ((MiniExpr.bin .add (.bin .add (.var 2) (.var 2))
                  (.witBit (.bin .add (.var 1) (.var 3))) : MiniExpr 4).compile 0)
                (setLocalProg 0 2))
              (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 4).compile 0)
                (setLocalProg 0 3))))
          (seqMini ((MiniExpr.var 2 : MiniExpr 4).compile 0) freeFrameProg))))

theorem readBEWitSlice_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib readBEWitSliceCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ len off, args = [len, off] ∧ 2 ^ len < 2 ^ cfg.W ∧ off + len < 2 ^ cfg.W) ∧
          s.mem.length + (6 + 2 + 14 * 2 + (args.getD 0 0 * 100 + 80)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (6 + 2 + 14 * 2 + (args.getD 0 0 * 100 + 80)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ len off, args = [len, off] ∧
            res = [readBigEndian len
              (fun i => if i < cfg.wLen then witBits i else false) off]))
        (fun _ => 2 + 6 * 2 + (20 + (args.getD 0 0 + 1) * 50)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ len off, args = [len, off] ∧ 2 ^ len < 2 ^ cfg.W ∧ off + len < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ len off, args = [len, off] ∧
      res = [readBigEndian len (fun i => if i < cfg.wLen then witBits i else false) off]
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 2) (K := 4)
    (fun args => args.getD 0 0 * 100 + 80)
    (fun args => 20 + (args.getD 0 0 + 1) * 50)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨len, offA, hargs, hlenW, hoffW⟩
  subst hargs
  let fWit : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let envFn : ℕ → ℕ → Fin 4 → ℕ := fun acc idx j =>
    match j.1 with | 0 => len | 1 => offA | 2 => acc | _ => idx
  have henv0 : (fun j : Fin 4 => ([len, offA] : List ℕ).getD j.1 0) = envFn 0 0 := by
    funext j; fin_cases j <;> rfl
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn 0 0) vs cs 0 s ∧
    s0.mem.length + (len * 100 + 80) ≤ cfg.maxMem
  let P1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn 0 0) vs cs 24 s ∧
    s0.mem.length + (len * 100 + 80) ≤ cfg.maxMem
  let Inv : MiniState → Prop := fun s =>
    ∃ acc idx, idx ≤ len ∧ acc = readBigEndian idx fWit offA ∧ acc < 2 ^ idx ∧
      FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn acc idx) vs cs (24 + idx * 90) s ∧
      s0.mem.length + (len * 100 + 80) ≤ cfg.maxMem
  let BodyPre : MiniState → Prop := fun s =>
    ∃ idx acc, idx < len ∧ acc = readBigEndian idx fWit offA ∧ acc < 2 ^ idx ∧
      FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn acc idx) vs cs (24 + idx * 90 + 18) s ∧
      s0.mem.length + (len * 100 + 80) ≤ cfg.maxMem
  let MidPre : ℕ → MiniState → Prop := fun idx s =>
    ∃ acc, idx < len ∧ acc = readBigEndian (idx + 1) fWit offA ∧ acc < 2 ^ (idx + 1) ∧
      FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn acc idx) vs cs (24 + idx * 90 + 68) s ∧
      s0.mem.length + (len * 100 + 80) ≤ cfg.maxMem
  let LoopPost : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 4 s0
      (envFn (readBigEndian len fWit offA) len) vs cs (24 + len * 90 + 18) s ∧
    s0.mem.length + (len * 100 + 80) ≤ cfg.maxMem
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 4) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + (len * 100 + 80) ∧
      PostMem s0.mem [len, offA] s'.mem res
  have hS1 : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0)
      (setLocalProg 0 2)) cfg dataBits witBits P0
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn 0 0) vs cs 12 s ∧
        s0.mem.length + (len * 100 + 80) ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (2 : Fin 4)) (e := (.const 0 : MiniExpr 4)) (envOf := readEnv fp 4)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 4).memCost = 2 := rfl
        exact ⟨hf1, Nat.two_pow_pos _, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        dsimp only [MiniExpr.eval] at hfi
        have hupd : Function.update (envFn 0 0) (2 : Fin 4) 0 = envFn 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; exact ⟨hfi, hm⟩)
  have hS2 : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0)
      (setLocalProg 0 3)) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn 0 0) vs cs 12 s ∧
        s0.mem.length + (len * 100 + 80) ≤ cfg.maxMem) P1 6 :=
    miniStateOk_setVar (i := (3 : Fin 4)) (e := (.const 0 : MiniExpr 4)) (envOf := readEnv fp 4)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 4).memCost = 2 := rfl
        exact ⟨hf1, Nat.two_pow_pos _, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        dsimp only [MiniExpr.eval] at hfi
        have hupd : Function.update (envFn 0 0) (3 : Fin 4) 0 = envFn 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; exact ⟨hfi, hm⟩)
  let condLT : MiniExpr 4 := .bin .lt (.var 3) (.var 0)
  let accExpr : MiniExpr 4 :=
    .bin .add (.bin .add (.var 2) (.var 2)) (.witBit (.bin .add (.var 1) (.var 3)))
  let stepIdx : MiniExpr 4 := .bin .add (.var 3) (.const 1)
  have hAcc : ∀ idx, MiniStateOk lib (seqMini (accExpr.compile 0) (setLocalProg 0 2))
      cfg dataBits witBits
      (fun s => ∃ acc, idx < len ∧ acc = readBigEndian idx fWit offA ∧ acc < 2 ^ idx ∧
        FrameInv cfg Mut dataBits witBits fp 4 s0 (envFn acc idx) vs cs (24 + idx * 90 + 18) s ∧
        s0.mem.length + (len * 100 + 80) ≤ cfg.maxMem)
      (MidPre idx) 25 := fun idx =>
    miniStateOk_setVar (i := (2 : Fin 4)) (e := accExpr) (envOf := readEnv fp 4)
      (fun s ⟨acc, hidx, _, hpow, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h2p : 2 ^ (idx + 1) ≤ 2 ^ len := Nat.pow_le_pow_right (by decide) hidx
        rw [pow_succ'] at h2p
        have hsafe : accExpr.safe cfg witBits s.mem (envFn acc idx) := by
          dsimp only [accExpr, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          refine ⟨isMiniBinOp_add, ⟨isMiniBinOp_add, trivial, trivial, by
            change acc + acc < 2 ^ cfg.W; omega⟩,
            ⟨isMiniBinOp_add, trivial, trivial, by change offA + idx < 2 ^ cfg.W; omega⟩, ?_⟩
          change acc + acc + (if offA + idx < cfg.wLen then
            if witBits (offA + idx) then 1 else 0 else 0) < 2 ^ cfg.W
          split_ifs <;> omega
        have hmc : accExpr.memCost = 40 := rfl
        have hmul : idx * 90 ≤ len * 90 := Nat.mul_le_mul_right 90 (Nat.le_of_lt hidx)
        exact ⟨hf1, hsafe, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨acc, hidx, hacc, _, hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        let bv := if fWit (offA + idx) then 1 else 0
        have hev : accExpr.eval cfg witBits s.mem (envFn acc idx) = 2 * acc + bv := by
          change (acc + acc) + (if offA + idx < cfg.wLen then
            if witBits (offA + idx) then 1 else 0 else 0) = 2 * acc + bv
          dsimp only [bv, fWit]
          by_cases hlt : offA + idx < cfg.wLen <;> by_cases hw : witBits (offA + idx) <;>
            simp [hlt, hw] <;> omega
        rw [hev] at hfi
        have hupd : Function.update (envFn acc idx) (2 : Fin 4) (2 * acc + bv) =
            envFn (2 * acc + bv) idx := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hbe : 2 * acc + bv = readBigEndian (idx + 1) fWit offA := by
          rw [readBigEndian_step_add, ← hacc]
        have hlt2 : 2 * acc + bv < 2 ^ (idx + 1) := by
          rw [pow_succ']; dsimp only [bv]; split_ifs <;> omega
        have hmc : accExpr.memCost = 40 := rfl
        exact ⟨2 * acc + bv, hidx, hbe, hlt2, ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  let Var : MiniState → ℕ := fun s => len - readEnv fp 4 s (3 : Fin 4)
  have hStep : ∀ idx, MiniStateOk lib (seqMini (stepIdx.compile 0) (setLocalProg 0 3))
      cfg dataBits witBits (MidPre idx) (fun s => Inv s ∧ Var s < len - idx) 11 := fun idx =>
    miniStateOk_setVar (i := (3 : Fin 4)) (e := stepIdx) (envOf := readEnv fp 4)
      (fun s ⟨acc, hidx, hbe, hlt2, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : stepIdx.safe cfg witBits s.mem (envFn acc idx) := by
          dsimp only [stepIdx, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          refine ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
            (Nat.pow_le_pow_right (by decide) cfg.hW5), ?_⟩
          change idx + 1 < 2 ^ cfg.W; omega
        have hmc : stepIdx.memCost = 12 := rfl
        have hmul : idx * 90 ≤ len * 90 := Nat.mul_le_mul_right 90 (Nat.le_of_lt hidx)
        exact ⟨hf1, hsafe, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨acc, hidx, hbe, hlt2, hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : stepIdx.eval cfg witBits s.mem (envFn acc idx) = idx + 1 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn acc idx) (3 : Fin 4) (idx + 1) =
            envFn acc (idx + 1) := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : stepIdx.memCost = 12 := rfl
        have hinv' : Inv s' := ⟨acc, idx + 1, hidx, hbe, hlt2,
          ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩
        have hvar' : Var s' = len - (idx + 1) := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
        exact ⟨hinv', by omega⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hBody : MiniExecBlockOk lib
      (seqMini (seqMini (accExpr.compile 0) (setLocalProg 0 2))
        (seqMini (stepIdx.compile 0) (setLocalProg 0 3)))
      cfg dataBits witBits BodyPre (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 36) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx0, acc0, h0, h1, h2, hf0, hm0⟩ hc0
    have hvar0 : Var ms' = len - idx0 := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf0.1]; rfl
    exact (miniStateOk_seq (hAcc idx0) (hStep idx0))
      he' hc' hrel' hlen' hpc' ⟨acc0, h0, h1, h2, hf0, hm0⟩ fun s2 hpc2 ⟨hi2, hv2⟩ =>
        hc0 s2 hpc2 ⟨hi2, by rw [hvar0]; exact hv2⟩
  have hWhile : MiniExecBlockOk lib
      (whileMini (condLT.compile 0)
        (seqMini (seqMini (accExpr.compile 0) (setLocalProg 0 2))
          (seqMini (stepIdx.compile 0) (setLocalProg 0 3))))
      cfg dataBits witBits Inv (fun _ s' => LoopPost s')
      (fun s => (Var s + 1) * (condLT.timeCost + 36 + 2)) :=
    miniStateOk_whileExpr Inv BodyPre LoopPost Var (readEnv fp 4) condLT 36 vs cs
      (fun s ⟨acc, idx, hidx, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : condLT.safe cfg witBits s.mem (envFn acc idx) := by
          dsimp only [condLT, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩
        have hmc : condLT.memCost = 18 := rfl
        have hmul : idx * 90 ≤ len * 90 := Nat.mul_le_mul_right 90 hidx
        exact ⟨hf1.1, hsafe, by have := hf1.2.2; omega⟩)
      hBody
      (fun s s1 ⟨acc, idx, hidx, hacc, _, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hge : len ≤ idx := by
          simpa [condLT, MiniExpr.eval, miniBinEval, envFn] using hcz
        have hieq : idx = len := by omega
        have hmc : condLT.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (24 + len * 90 + 18) := by
          have := hf1.2.2; rw [← hieq]; omega
        rw [miniFrameOk_readEnv_eq hf1.1, hacc, hieq] at hf1'
        exact ⟨⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨acc, idx, hidx, hacc, hpow, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hlt : idx < len := by
          simp only [condLT, MiniExpr.eval, miniBinEval, envFn, ne_eq, ite_eq_right_iff,
            one_ne_zero, imp_false, not_not] at hcnz
          exact hcnz
        have hmc : condLT.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (24 + idx * 90 + 18) := by
          have := hf1.2.2; omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : Var s1 = len - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : Var s = len - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨idx, acc, hlt, hacc, hpow,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩, by omega⟩)
      (fun _ s' _ hs => by
        rcases hs with ⟨_, idx, hidx, _, _, hf1, hm⟩
        have := hf1.2.2; have hmul : idx * 90 ≤ len * 90 := Nat.mul_le_mul_right 90 hidx
        exact ⟨hf1.1.1.hLen, by omega⟩)
      (fun s p ⟨idx, acc, hidx, hacc, hpow, hf1, hm⟩ =>
        ⟨idx, acc, hidx, hacc, hpow, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨acc, idx, hidx, hacc, hpow, hf1, hm⟩ =>
        ⟨acc, idx, hidx, hacc, hpow, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨hf1, hm⟩ => ⟨frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨idx, acc, hidx, _, _, hf1, _⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; change 0 < len - idx; omega)
  have hWhileState : MiniStateOk lib
      (whileMini (condLT.compile 0)
        (seqMini (seqMini (accExpr.compile 0) (setLocalProg 0 2))
          (seqMini (stepIdx.compile 0) (setLocalProg 0 3))))
      cfg dataBits witBits P1 LoopPost ((len + 1) * 47) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => ⟨0, 0, Nat.zero_le _, rfl, Nat.two_pow_pos _, hf1, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : Var s = len := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have htc : condLT.timeCost = 9 := rfl
        rw [hvar, htc])
      hWhile
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 2 : MiniExpr 4).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost OutPost 6 :=
    miniStateOk_returnExpr (e := (.var 2 : MiniExpr 4)) (envOf := readEnv fp 4)
      (args := [len, offA]) (PostMem := PostMem) hMutB
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmV : (MiniExpr.var 2 : MiniExpr 4).memCost = 8 := rfl
        exact ⟨⟨hf1.1, hf1.2.1, by have := hf1.2.2; omega⟩, trivial,
          by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfr hml => by
        rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨len, offA, rfl, rfl⟩)
  have hSeq : MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 2))
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 4).compile 0) (setLocalProg 0 3))
          (seqMini
            (whileMini (condLT.compile 0)
              (seqMini (seqMini (accExpr.compile 0) (setLocalProg 0 2))
                (seqMini (stepIdx.compile 0) (setLocalProg 0 3))))
            (seqMini ((MiniExpr.var 2 : MiniExpr 4).compile 0) freeFrameProg))))
      cfg dataBits witBits P0 OutPost (6 + (6 + ((len + 1) * 47 + 6))) :=
    miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hWhileState hRet))
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 4 s0
      (fun j : Fin 4 => ([len, offA] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [len, offA] ∧
    s.mem.length + ([len, offA].getD 0 0 * 100 + 80) ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 4) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + ([len, offA].getD 0 0 * 100 + 80) ∧
      PostMem s0.mem [len, offA] s'.mem res
  exact miniStateOk_mono (P' := PEntry) (Q' := QExit)
    (c' := 20 + ([len, offA].getD 0 0 + 1) * 50)
    (fun s ⟨hf, _, hm⟩ => ⟨by rw [henv0] at hf; exact hf, by
      have hlen0 := hf.2.1.1
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hm; omega⟩)
    (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr, by
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hml, hp⟩)
    (by simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega)
    hSeq hext hc hrel hlen hpc ⟨hfi, ⟨len, offA, rfl, hlenW, hoffW⟩, hmm⟩ hcont

/-! ### 3. `readFEWit (m, off)` -/

/-- Reads `m` little-endian bits into a field element from `witBits` starting at `off`.
Locals (`K = 5`): `0: m`, `1: off`, `2: acc`, `3: idx`, `4: pow2`. -/
def readFEWitCode : List MiniInstr :=
  seqMini (allocFrameProg 2 5)
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 2))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 3))
        (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 5).compile 0) (setLocalProg 0 4))
          (seqMini
            (whileMini ((MiniExpr.bin .lt (.var 3) (.var 0) : MiniExpr 5).compile 0)
              (seqMini
                (seqMini
                  ((MiniExpr.bin .add (.var 2)
                    (.bin .mul (.var 4) (.witBit (.bin .add (.var 1) (.var 3)))) :
                      MiniExpr 5).compile 0)
                  (setLocalProg 0 2))
                (seqMini
                  (seqMini ((MiniExpr.bin .add (.var 4) (.var 4) : MiniExpr 5).compile 0)
                    (setLocalProg 0 4))
                  (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 5).compile 0)
                    (setLocalProg 0 3)))))
            (seqMini ((MiniExpr.var 2 : MiniExpr 5).compile 0) freeFrameProg)))))

theorem readFEWit_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib readFEWitCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ cfg.W ∧ off + m < 2 ^ cfg.W) ∧
          s.mem.length + (5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100)) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ m off, args = [m, off] ∧
            res = [readFieldElem m
              (fun i => if i < cfg.wLen then witBits i else false) off]))
        (fun _ => 2 + 6 * 2 + (28 + (args.getD 0 0 + 1) * 65)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ cfg.W ∧ off + m < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ m off, args = [m, off] ∧
      res = [readFieldElem m (fun i => if i < cfg.wLen then witBits i else false) off]
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 2) (K := 5)
    (fun args => args.getD 0 0 * 120 + 100)
    (fun args => 28 + (args.getD 0 0 + 1) * 65)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨mA, offA, hargs, hmW, hoffW⟩
  subst hargs
  let fWit : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let fePref : ℕ → ℕ := fun idx =>
    (List.finRange idx).foldl
      (fun acc bit => if fWit (offA + bit.val) then acc + 2 ^ bit.val else acc) 0
  have hfeLt : ∀ idx, fePref idx < 2 ^ idx := by
    intro idx; induction idx with
    | zero => simp [fePref]
    | succ k ih =>
      dsimp only [fePref] at ih ⊢
      rw [readFieldElem_step k fWit offA (2 ^ k) rfl]
      cases fWit (offA + k) <;> simp [pow_succ'] <;> omega
  let envFn : ℕ → ℕ → ℕ → Fin 5 → ℕ := fun acc idx pw j =>
    match j.1 with | 0 => mA | 1 => offA | 2 => acc | 3 => idx | _ => pw
  have henv0 : (fun j : Fin 5 => ([mA, offA] : List ℕ).getD j.1 0) = envFn 0 0 0 := by
    funext j; fin_cases j <;> rfl
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0) vs cs 0 s ∧
    s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem
  let P1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 1) vs cs 36 s ∧
    s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem
  let Inv : MiniState → Prop := fun s =>
    ∃ acc idx, idx ≤ mA ∧ acc = fePref idx ∧ acc < 2 ^ idx ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn acc idx (2 ^ idx)) vs cs
        (36 + idx * 120) s ∧
      s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem
  let BodyPre : MiniState → Prop := fun s =>
    ∃ idx acc, idx < mA ∧ acc = fePref idx ∧ acc < 2 ^ idx ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn acc idx (2 ^ idx)) vs cs
        (36 + idx * 120 + 18) s ∧
      s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem
  let Mid1 : ℕ → MiniState → Prop := fun idx s =>
    ∃ acc, idx < mA ∧ acc = fePref (idx + 1) ∧ acc < 2 ^ (idx + 1) ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn acc idx (2 ^ idx)) vs cs
        (36 + idx * 120 + 68) s ∧
      s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem
  let Mid2 : ℕ → MiniState → Prop := fun idx s =>
    ∃ acc, idx < mA ∧ acc = fePref (idx + 1) ∧ acc < 2 ^ (idx + 1) ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn acc idx (2 ^ (idx + 1))) vs cs
        (36 + idx * 120 + 96) s ∧
      s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem
  let LoopPost : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn (fePref mA) mA (2 ^ mA)) vs cs
      (36 + mA * 120 + 18) s ∧
    s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + (mA * 120 + 100) ∧
      PostMem s0.mem [mA, offA] s'.mem res
  have hS1 : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0)
      (setLocalProg 0 2)) cfg dataBits witBits P0
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0) vs cs 12 s ∧
        s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (2 : Fin 5)) (e := (.const 0 : MiniExpr 5)) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
        exact ⟨hf1, Nat.two_pow_pos _, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        dsimp only [MiniExpr.eval] at hfi
        have hupd : Function.update (envFn 0 0 0) (2 : Fin 5) 0 = envFn 0 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; exact ⟨hfi, hm⟩)
  have hS2 : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0)
      (setLocalProg 0 3)) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0) vs cs 12 s ∧
        s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0) vs cs 24 s ∧
        s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (3 : Fin 5)) (e := (.const 0 : MiniExpr 5)) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
        exact ⟨hf1, Nat.two_pow_pos _, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        dsimp only [MiniExpr.eval] at hfi
        have hupd : Function.update (envFn 0 0 0) (3 : Fin 5) 0 = envFn 0 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; exact ⟨hfi, hm⟩)
  have hS3 : MiniStateOk lib (seqMini ((MiniExpr.const 1 : MiniExpr 5).compile 0)
      (setLocalProg 0 4)) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0) vs cs 24 s ∧
        s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem) P1 6 :=
    miniStateOk_setVar (i := (4 : Fin 5)) (e := (.const 1 : MiniExpr 5)) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 1 : MiniExpr 5).memCost = 2 := rfl
        exact ⟨hf1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
          (Nat.pow_le_pow_right (by decide) cfg.hW5), by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        dsimp only [MiniExpr.eval] at hfi
        have hupd : Function.update (envFn 0 0 0) (4 : Fin 5) 1 = envFn 0 0 1 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; exact ⟨hfi, hm⟩)
  let condLT : MiniExpr 5 := .bin .lt (.var 3) (.var 0)
  let accExpr : MiniExpr 5 :=
    .bin .add (.var 2) (.bin .mul (.var 4) (.witBit (.bin .add (.var 1) (.var 3))))
  let pwExpr : MiniExpr 5 := .bin .add (.var 4) (.var 4)
  let stepIdx : MiniExpr 5 := .bin .add (.var 3) (.const 1)
  have hAcc : ∀ idx, MiniStateOk lib (seqMini (accExpr.compile 0) (setLocalProg 0 2))
      cfg dataBits witBits
      (fun s => ∃ acc, idx < mA ∧ acc = fePref idx ∧ acc < 2 ^ idx ∧
        FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn acc idx (2 ^ idx)) vs cs
          (36 + idx * 120 + 18) s ∧
        s0.mem.length + (mA * 120 + 100) ≤ cfg.maxMem)
      (Mid1 idx) 25 := fun idx =>
    miniStateOk_setVar (i := (2 : Fin 5)) (e := accExpr) (envOf := readEnv fp 5)
      (fun s ⟨acc, hidx, _, hpow, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h2p : 2 ^ (idx + 1) ≤ 2 ^ mA := Nat.pow_le_pow_right (by decide) hidx
        rw [pow_succ'] at h2p
        have hsafe : accExpr.safe cfg witBits s.mem (envFn acc idx (2 ^ idx)) := by
          dsimp only [accExpr, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          refine ⟨isMiniBinOp_add, trivial, ⟨isMiniBinOp_mul, trivial,
            ⟨isMiniBinOp_add, trivial, trivial, by change offA + idx < 2 ^ cfg.W; omega⟩, ?_⟩, ?_⟩
          · change 2 ^ idx * (if offA + idx < cfg.wLen then
              if witBits (offA + idx) then 1 else 0 else 0) < 2 ^ cfg.W
            have hle1 : (if offA + idx < cfg.wLen then
                if witBits (offA + idx) then 1 else 0 else 0) ≤ 1 := by
              by_cases h1 : offA + idx < cfg.wLen <;> by_cases h2 : witBits (offA + idx) <;>
                simp [h1, h2]
            have hmul1 := Nat.mul_le_mul_left (2 ^ idx) hle1
            omega
          · change acc + 2 ^ idx * (if offA + idx < cfg.wLen then
              if witBits (offA + idx) then 1 else 0 else 0) < 2 ^ cfg.W
            have hle1 : (if offA + idx < cfg.wLen then
                if witBits (offA + idx) then 1 else 0 else 0) ≤ 1 := by
              by_cases h1 : offA + idx < cfg.wLen <;> by_cases h2 : witBits (offA + idx) <;>
                simp [h1, h2]
            have hmul1 := Nat.mul_le_mul_left (2 ^ idx) hle1
            omega
        have hmc : accExpr.memCost = 40 := rfl
        have hmul : idx * 120 ≤ mA * 120 := Nat.mul_le_mul_right 120 (Nat.le_of_lt hidx)
        exact ⟨hf1, hsafe, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨acc, hidx, hacc, _, hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        let term := if fWit (offA + idx) then 2 ^ idx else 0
        have hev : accExpr.eval cfg witBits s.mem (envFn acc idx (2 ^ idx)) = acc + term := by
          change acc + 2 ^ idx * (if offA + idx < cfg.wLen then
            if witBits (offA + idx) then 1 else 0 else 0) = acc + term
          dsimp only [term, fWit]
          by_cases hlt : offA + idx < cfg.wLen <;> by_cases hw : witBits (offA + idx) <;>
            simp [hlt, hw]
        rw [hev] at hfi
        have hupd : Function.update (envFn acc idx (2 ^ idx)) (2 : Fin 5) (acc + term) =
            envFn (acc + term) idx (2 ^ idx) := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hfe : acc + term = fePref (idx + 1) := by
          dsimp only [fePref]
          rw [readFieldElem_step idx fWit offA (2 ^ idx) rfl]
          change acc + term = fePref idx + term
          rw [hacc]
        have hlt2 : acc + term < 2 ^ (idx + 1) := by
          rw [hfe]; exact hfeLt (idx + 1)
        have hmc : accExpr.memCost = 40 := rfl
        exact ⟨acc + term, hidx, hfe, hlt2, ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hPw : ∀ idx, MiniStateOk lib (seqMini (pwExpr.compile 0) (setLocalProg 0 4))
      cfg dataBits witBits (Mid1 idx) (Mid2 idx) 14 := fun idx =>
    miniStateOk_setVar (i := (4 : Fin 5)) (e := pwExpr) (envOf := readEnv fp 5)
      (fun s ⟨acc, hidx, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have h2p : 2 ^ (idx + 1) ≤ 2 ^ mA := Nat.pow_le_pow_right (by decide) hidx
        rw [pow_succ'] at h2p
        have hsafe : pwExpr.safe cfg witBits s.mem (envFn acc idx (2 ^ idx)) := by
          dsimp only [pwExpr, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          refine ⟨isMiniBinOp_add, trivial, trivial, ?_⟩
          change 2 ^ idx + 2 ^ idx < 2 ^ cfg.W; omega
        have hmc : pwExpr.memCost = 18 := rfl
        have hmul : idx * 120 ≤ mA * 120 := Nat.mul_le_mul_right 120 (Nat.le_of_lt hidx)
        exact ⟨hf1, hsafe, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨acc, hidx, hfe, hlt2, hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : pwExpr.eval cfg witBits s.mem (envFn acc idx (2 ^ idx)) = 2 ^ (idx + 1) := by
          change 2 ^ idx + 2 ^ idx = 2 ^ (idx + 1); rw [pow_succ']; omega
        rw [hev] at hfi
        have hupd : Function.update (envFn acc idx (2 ^ idx)) (4 : Fin 5) (2 ^ (idx + 1)) =
            envFn acc idx (2 ^ (idx + 1)) := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : pwExpr.memCost = 18 := rfl
        exact ⟨acc, hidx, hfe, hlt2, ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  let Var : MiniState → ℕ := fun s => mA - readEnv fp 5 s (3 : Fin 5)
  have hStep : ∀ idx, MiniStateOk lib (seqMini (stepIdx.compile 0) (setLocalProg 0 3))
      cfg dataBits witBits (Mid2 idx) (fun s => Inv s ∧ Var s < mA - idx) 11 := fun idx =>
    miniStateOk_setVar (i := (3 : Fin 5)) (e := stepIdx) (envOf := readEnv fp 5)
      (fun s ⟨acc, hidx, hfe, hlt2, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : stepIdx.safe cfg witBits s.mem (envFn acc idx (2 ^ (idx + 1))) := by
          dsimp only [stepIdx, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          refine ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
            (Nat.pow_le_pow_right (by decide) cfg.hW5), ?_⟩
          change idx + 1 < 2 ^ cfg.W; omega
        have hmc : stepIdx.memCost = 12 := rfl
        have hmul : idx * 120 ≤ mA * 120 := Nat.mul_le_mul_right 120 (Nat.le_of_lt hidx)
        exact ⟨hf1, hsafe, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨acc, hidx, hfe, hlt2, hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : stepIdx.eval cfg witBits s.mem (envFn acc idx (2 ^ (idx + 1))) = idx + 1 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn acc idx (2 ^ (idx + 1))) (3 : Fin 5) (idx + 1) =
            envFn acc (idx + 1) (2 ^ (idx + 1)) := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : stepIdx.memCost = 12 := rfl
        have hinv' : Inv s' := ⟨acc, idx + 1, hidx, hfe, hlt2,
          ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩
        have hvar' : Var s' = mA - (idx + 1) := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
        exact ⟨hinv', by omega⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hBody : MiniExecBlockOk lib
      (seqMini (seqMini (accExpr.compile 0) (setLocalProg 0 2))
        (seqMini (seqMini (pwExpr.compile 0) (setLocalProg 0 4))
          (seqMini (stepIdx.compile 0) (setLocalProg 0 3))))
      cfg dataBits witBits BodyPre (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 50) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx0, acc0, h0, h1, h2, hf0, hm0⟩ hc0
    have hvar0 : Var ms' = mA - idx0 := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf0.1]; rfl
    exact (miniStateOk_seq (hAcc idx0) (miniStateOk_seq (hPw idx0) (hStep idx0)))
      he' hc' hrel' hlen' hpc' ⟨acc0, h0, h1, h2, hf0, hm0⟩ fun s2 hpc2 ⟨hi2, hv2⟩ =>
        hc0 s2 hpc2 ⟨hi2, by rw [hvar0]; exact hv2⟩
  have hWhile : MiniExecBlockOk lib
      (whileMini (condLT.compile 0)
        (seqMini (seqMini (accExpr.compile 0) (setLocalProg 0 2))
          (seqMini (seqMini (pwExpr.compile 0) (setLocalProg 0 4))
            (seqMini (stepIdx.compile 0) (setLocalProg 0 3)))))
      cfg dataBits witBits Inv (fun _ s' => LoopPost s')
      (fun s => (Var s + 1) * (condLT.timeCost + 50 + 2)) :=
    miniStateOk_whileExpr Inv BodyPre LoopPost Var (readEnv fp 5) condLT 50 vs cs
      (fun s ⟨acc, idx, hidx, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : condLT.safe cfg witBits s.mem (envFn acc idx (2 ^ idx)) := by
          dsimp only [condLT, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩
        have hmc : condLT.memCost = 18 := rfl
        have hmul : idx * 120 ≤ mA * 120 := Nat.mul_le_mul_right 120 hidx
        exact ⟨hf1.1, hsafe, by have := hf1.2.2; omega⟩)
      hBody
      (fun s s1 ⟨acc, idx, hidx, hacc, _, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hge : mA ≤ idx := by
          simpa [condLT, MiniExpr.eval, miniBinEval, envFn] using hcz
        have hieq : idx = mA := by omega
        have hmc : condLT.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (36 + mA * 120 + 18) := by
          have := hf1.2.2; rw [← hieq]; omega
        rw [miniFrameOk_readEnv_eq hf1.1, hacc, hieq] at hf1'
        exact ⟨⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨acc, idx, hidx, hacc, hpow, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hlt : idx < mA := by
          change ¬ (if idx < mA then 1 else 0) = 0 at hcnz
          by_contra h; exact hcnz (if_neg h)
        have hmc : condLT.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (36 + idx * 120 + 18) := by
          have := hf1.2.2; omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : Var s1 = mA - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : Var s = mA - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨idx, acc, hlt, hacc, hpow,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩, by omega⟩)
      (fun _ s' _ hs => by
        rcases hs with ⟨_, idx, hidx, _, _, hf1, hm⟩
        have := hf1.2.2; have hmul : idx * 120 ≤ mA * 120 := Nat.mul_le_mul_right 120 hidx
        exact ⟨hf1.1.1.hLen, by omega⟩)
      (fun s p ⟨idx, acc, hidx, hacc, hpow, hf1, hm⟩ =>
        ⟨idx, acc, hidx, hacc, hpow, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨acc, idx, hidx, hacc, hpow, hf1, hm⟩ =>
        ⟨acc, idx, hidx, hacc, hpow, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨hf1, hm⟩ => ⟨frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨idx, acc, hidx, _, _, hf1, _⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; change 0 < mA - idx; omega)
  have hWhileState : MiniStateOk lib
      (whileMini (condLT.compile 0)
        (seqMini (seqMini (accExpr.compile 0) (setLocalProg 0 2))
          (seqMini (seqMini (pwExpr.compile 0) (setLocalProg 0 4))
            (seqMini (stepIdx.compile 0) (setLocalProg 0 3)))))
      cfg dataBits witBits P1 LoopPost ((mA + 1) * 61) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => ⟨0, 0, Nat.zero_le _, rfl, Nat.two_pow_pos _, hf1, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : Var s = mA := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have htc : condLT.timeCost = 9 := rfl
        rw [hvar, htc])
      hWhile
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 2 : MiniExpr 5).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost OutPost 6 :=
    miniStateOk_returnExpr (e := (.var 2 : MiniExpr 5)) (envOf := readEnv fp 5)
      (args := [mA, offA]) (PostMem := PostMem) hMutB
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmV : (MiniExpr.var 2 : MiniExpr 5).memCost = 8 := rfl
        exact ⟨⟨hf1.1, hf1.2.1, by have := hf1.2.2; omega⟩, trivial,
          by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfr hml => by
        rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨mA, offA, rfl, rfl⟩)
  have hSeq : MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 2))
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 3))
          (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 5).compile 0) (setLocalProg 0 4))
            (seqMini
              (whileMini (condLT.compile 0)
                (seqMini (seqMini (accExpr.compile 0) (setLocalProg 0 2))
                  (seqMini (seqMini (pwExpr.compile 0) (setLocalProg 0 4))
                    (seqMini (stepIdx.compile 0) (setLocalProg 0 3)))))
              (seqMini ((MiniExpr.var 2 : MiniExpr 5).compile 0) freeFrameProg)))))
      cfg dataBits witBits P0 OutPost (6 + (6 + (6 + ((mA + 1) * 61 + 6)))) :=
    miniStateOk_seq hS1
      (miniStateOk_seq hS2 (miniStateOk_seq hS3 (miniStateOk_seq hWhileState hRet)))
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0
      (fun j : Fin 5 => ([mA, offA] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [mA, offA] ∧
    s.mem.length + ([mA, offA].getD 0 0 * 120 + 100) ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + ([mA, offA].getD 0 0 * 120 + 100) ∧
      PostMem s0.mem [mA, offA] s'.mem res
  exact miniStateOk_mono (P' := PEntry) (Q' := QExit)
    (c' := 28 + ([mA, offA].getD 0 0 + 1) * 65)
    (fun s ⟨hf, _, hm⟩ => ⟨by rw [henv0] at hf; exact hf, by
      have hlen0 := hf.2.1.1
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hm; omega⟩)
    (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr, by
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hml, hp⟩)
    (by simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega)
    hSeq hext hc hrel hlen hpc ⟨hfi, ⟨mA, offA, rfl, hmW, hoffW⟩, hmm⟩ hcont

/-! ### 4. `isPow2 (n)` -/

/-- Returns `1` iff `n` is a positive power of two (`isPow2Bool n`). Locals (`K = 1`): `0: n`. -/
def isPow2Code : List MiniInstr :=
  let e : MiniExpr 1 :=
    .bin .band (.bin .lt (.const 0) (.var 0))
      (.bin .eq (.bin .shl (.const 1) (.clog2 (.var 0))) (.var 0))
  seqMini (allocFrameProg 1 1) (seqMini (e.compile 0) freeFrameProg)

theorem isPow2_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib isPow2Code cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ n, args = [n] ∧ 2 * n < 2 ^ cfg.W) ∧
          s.mem.length + (1 + 4 + 14 * 1 + 64) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (1 + 4 + 14 * 1 + 64) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ n, args = [n] ∧ res = [if isPow2Bool n then 1 else 0]))
        (fun _ => 2 + 6 * 1 + 30) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ n, args = [n] ∧ 2 * n < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ n, args = [n] ∧ res = [if isPow2Bool n then 1 else 0]
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 1) (K := 1)
    (fun _ => 64) (fun _ => 30) (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨n, hargs, hnW⟩
  subst hargs
  let e : MiniExpr 1 :=
    .bin .band (.bin .lt (.const 0) (.var 0))
      (.bin .eq (.bin .shl (.const 1) (.clog2 (.var 0))) (.var 0))
  let envFn : Fin 1 → ℕ := fun _ => n
  have henv0 : (fun j : Fin 1 => ([n] : List ℕ).getD j.1 0) = envFn := by
    funext j; fin_cases j; rfl
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 1 s0
      (fun j : Fin 1 => ([n] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [n] ∧ s.mem.length + 64 ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 1) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + 64 ∧ PostMem s0.mem [n] s'.mem res
  have hRet : MiniStateOk lib (seqMini (e.compile 0) freeFrameProg)
      cfg dataBits witBits PEntry QExit 21 :=
    miniStateOk_returnExpr (e := e) (envOf := readEnv fp 1)
      (args := [n]) (PostMem := PostMem) hMutB
      (fun s ⟨hf, _, hm⟩ => by
        rw [henv0] at hf
        rw [miniFrameOk_readEnv_eq hf.1]
        have h1W : 1 < 2 ^ cfg.W := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
          (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hsh : 1 <<< Nat.clog 2 n < 2 ^ cfg.W := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with h0 | hn0
          · rw [← h0]; simpa using h1W
          · exact lt_trans (two_pow_clog_lt_two_mul hn0) hnW
        have hsafe : e.safe cfg witBits s.mem envFn := by
          dsimp only [e, MiniExpr.safe, MiniBinSafe, MiniExpr.eval, envFn]
          exact ⟨isMiniBinOp_band,
            ⟨isMiniBinOp_lt, Nat.two_pow_pos _, trivial, trivial⟩,
            ⟨isMiniBinOp_eq, ⟨isMiniBinOp_shl, h1W, trivial, Or.inr hsh⟩, trivial, trivial⟩,
            trivial⟩
        have hmc : e.memCost = 38 := rfl
        exact ⟨⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩, hsafe,
          by have := hf.2.2; omega⟩)
      (fun s s' ⟨hf, _, _⟩ _ _ => by
        rw [henv0] at hf
        rw [miniFrameOk_readEnv_eq hf.1]
        have hev : e.eval cfg witBits s.mem envFn = if isPow2Bool n then 1 else 0 := by
          simp only [e, MiniExpr.eval, miniBinEval, envFn, isPow2Bool,
            Nat.shiftLeft_eq, Nat.one_mul]
          by_cases hn0 : 0 < n <;> by_cases hp2 : 2 ^ Nat.clog 2 n = n <;>
            simp [hn0, hp2]
        exact ⟨n, rfl, by rw [hev]⟩)
  refine miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := 30)
    (fun _ h => h) (fun _ h => h) (by decide) hRet
    hext hc hrel hlen hpc ⟨hfi, ⟨n, rfl, hnW⟩, hmm⟩ hcont

/-! ### 5. `natRoot200 (M)` -/

/-- Computes `natRoot200 M` (`⌊M^(1/200)⌋`) via linear scan checking `(k+1)^200 ≤ M`.
Locals (`K = 5`): `0: M, 1: k, 2: p, 3: cnt, 4: go`. -/
def natRoot200Code : List MiniInstr :=
  let innerBody : List MiniInstr :=
    seqMini
      (seqMini ((MiniExpr.bin .mul (.var 2) (.bin .add (.var 1) (.const 1)) :
        MiniExpr 5).compile 0) (setLocalProg 0 2))
      (seqMini ((MiniExpr.bin .add (.var 3) (.const 1) : MiniExpr 5).compile 0)
        (setLocalProg 0 3))
  let outerBody : List MiniInstr :=
    seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 5).compile 0) (setLocalProg 0 2))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 3))
        (seqMini (whileMini ((MiniExpr.bin .lt (.var 3) (.const 200) : MiniExpr 5).compile 0)
            innerBody)
          (seqMini ((MiniExpr.bin .lt (.var 0) (.var 2) : MiniExpr 5).compile 0)
            (ifJzMini
              (seqMini ((MiniExpr.bin .add (.var 1) (.const 1) : MiniExpr 5).compile 0)
                (setLocalProg 0 1))
              (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 4))))))
  seqMini (allocFrameProg 1 5)
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 1))
      (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 5).compile 0) (setLocalProg 0 4))
        (seqMini
          (whileMini ((MiniExpr.bin .lt (.const 0) (.var 4) : MiniExpr 5).compile 0) outerBody)
          (seqMini ((MiniExpr.var 1 : MiniExpr 5).compile 0) freeFrameProg))))

theorem natRoot200_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib natRoot200Code cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ M, args = [M] ∧ 2 ^ 200 * (M + 1) < 2 ^ cfg.W) ∧
          s.mem.length + (5 + 4 + 14 * 1 + ((args.getD 0 0 + 1) * 14000 + 100)) + 4 ≤
            cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length +
            (5 + 4 + 14 * 1 + ((args.getD 0 0 + 1) * 14000 + 100)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ M, args = [M] ∧ res = [natRoot200 M]))
        (fun _ => 2 + 6 * 1 + (28 + (args.getD 0 0 + 2) * 7100)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ M, args = [M] ∧ 2 ^ 200 * (M + 1) < 2 ^ cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ M, args = [M] ∧ res = [natRoot200 M]
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 1) (K := 5)
    (fun args => (args.getD 0 0 + 1) * 14000 + 100)
    (fun args => 28 + (args.getD 0 0 + 2) * 7100)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨M, hargs, hMW⟩
  subst hargs
  have h200W : 200 < 2 ^ cfg.W :=
    lt_trans (by decide : 200 < 2 ^ 200)
      (lt_of_le_of_lt (Nat.le_mul_of_pos_right (2 ^ 200) (Nat.succ_pos M)) hMW)
  let envFn : ℕ → ℕ → ℕ → ℕ → Fin 5 → ℕ := fun k p cnt go j =>
    match j.1 with | 0 => M | 1 => k | 2 => p | 3 => cnt | _ => go
  have henv0 : (fun j : Fin 5 => ([M] : List ℕ).getD j.1 0) = envFn 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  let memBud := (M + 1) * 14000 + 100
  let stepCost (k go : ℕ) := 24 + (k + (if go = 0 then 1 else 0)) * 14000
  let Inv : MiniState → Prop := fun s =>
    ∃ k p cnt go, go ≤ 1 ∧ k ≤ M ∧ (∀ j < k, ¬ M < (j + 1) ^ 200) ∧
      (go = 0 → M < (k + 1) ^ 200) ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k p cnt go) vs cs (stepCost k go) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0 0) vs cs 0 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let P1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0 1) vs cs 24 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let BodyPre : MiniState → Prop := fun s =>
    ∃ k p cnt, k ≤ M ∧ (∀ j < k, ¬ M < (j + 1) ^ 200) ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k p cnt 1) vs cs (24 + k * 14000 + 12) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let LoopPost : MiniState → Prop := fun s =>
    ∃ p cnt, FrameInv cfg Mut dataBits witBits fp 5 s0
      (envFn (natRoot200 M) p cnt 0) vs cs (24 + (natRoot200 M + 1) * 14000 + 12) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [M] s'.mem res
  have hS1 : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0)
      (setLocalProg 0 1)) cfg dataBits witBits P0
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0 0) vs cs 12 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (1 : Fin 5)) (e := (.const 0 : MiniExpr 5)) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
        exact ⟨hf1, Nat.two_pow_pos _, by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        dsimp only [MiniExpr.eval] at hfi
        have hupd : Function.update (envFn 0 0 0 0) (1 : Fin 5) 0 = envFn 0 0 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; exact ⟨hfi, hm⟩)
  have hS2 : MiniStateOk lib (seqMini ((MiniExpr.const 1 : MiniExpr 5).compile 0)
      (setLocalProg 0 4)) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0 0) vs cs 12 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) P1 6 :=
    miniStateOk_setVar (i := (4 : Fin 5)) (e := (.const 1 : MiniExpr 5)) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 1 : MiniExpr 5).memCost = 2 := rfl
        exact ⟨hf1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
          (Nat.pow_le_pow_right (by decide) cfg.hW5), by have := hf1.2.2; omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        dsimp only [MiniExpr.eval] at hfi
        have hupd : Function.update (envFn 0 0 0 0) (4 : Fin 5) 1 = envFn 0 0 0 1 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; exact ⟨hfi, hm⟩)
  let outerCond : MiniExpr 5 := .bin .lt (.const 0) (.var 4)
  let innerCond : MiniExpr 5 := .bin .lt (.var 3) (.const 200)
  let pStep : MiniExpr 5 := .bin .mul (.var 2) (.bin .add (.var 1) (.const 1))
  let cntStep : MiniExpr 5 := .bin .add (.var 3) (.const 1)
  let ifCond : MiniExpr 5 := .bin .lt (.var 0) (.var 2)
  let innerBody : List MiniInstr :=
    seqMini (seqMini (pStep.compile 0) (setLocalProg 0 2))
      (seqMini (cntStep.compile 0) (setLocalProg 0 3))
  let outerBody : List MiniInstr :=
    seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 5).compile 0) (setLocalProg 0 2))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 3))
        (seqMini (whileMini (innerCond.compile 0) innerBody)
          (seqMini (ifCond.compile 0)
            (ifJzMini
              (seqMini ((MiniExpr.bin .add (.var 1) (.const 1) : MiniExpr 5).compile 0)
                (setLocalProg 0 1))
              (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 4))))))
  let Var : MiniState → ℕ := fun s => M - readEnv fp 5 s (1 : Fin 5) + readEnv fp 5 s (4 : Fin 5)
  have hOuterBody : MiniExecBlockOk lib outerBody cfg dataBits witBits
      BodyPre (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 7069) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨k, p0, cnt0, hkM, hprev, hf0, hm0⟩ hc0
    have hpowBd : (k + 1) ^ 200 ≤ 2 ^ 200 * (M + 1) := natRoot200_pow_bound hprev
    have hkPowW : (k + 1) ^ 200 < 2 ^ cfg.W := lt_of_le_of_lt hpowBd hMW
    have hk1W : k + 1 < 2 ^ cfg.W :=
      lt_of_le_of_lt (Nat.le_self_pow (by decide : 200 ≠ 0) (k + 1)) hkPowW
    have hvar0 : Var ms' = M - k + 1 := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf0.1]; rfl
    let baseMem := 24 + k * 14000 + 12
    have hm1 : MiniStateOk lib (seqMini ((MiniExpr.const 1 : MiniExpr 5).compile 0)
        (setLocalProg 0 2)) cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k p0 cnt0 1) vs cs baseMem s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k 1 cnt0 1) vs cs
          (baseMem + 12) s ∧ s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
      miniStateOk_setVar (i := (2 : Fin 5)) (e := (.const 1 : MiniExpr 5)) (envOf := readEnv fp 5)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.const 1 : MiniExpr 5).memCost = 2 := rfl
          have : k * 14000 ≤ M * 14000 := Nat.mul_le_mul_right 14000 hkM
          exact ⟨hf1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
            (Nat.pow_le_pow_right (by decide) cfg.hW5), by have := hf1.2.2; omega⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          dsimp only [MiniExpr.eval] at hfi
          have hupd : Function.update (envFn k p0 cnt0 1) (2 : Fin 5) 1 = envFn k 1 cnt0 1 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi; exact ⟨hfi, hm⟩)
    have hm2 : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0)
        (setLocalProg 0 3)) cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k 1 cnt0 1) vs cs
          (baseMem + 12) s ∧ s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k 1 0 1) vs cs
          (baseMem + 24) s ∧ s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
      miniStateOk_setVar (i := (3 : Fin 5)) (e := (.const 0 : MiniExpr 5)) (envOf := readEnv fp 5)
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
          have : k * 14000 ≤ M * 14000 := Nat.mul_le_mul_right 14000 hkM
          exact ⟨hf1, Nat.two_pow_pos _, by have := hf1.2.2; omega⟩)
        (fun s s' ⟨hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          dsimp only [MiniExpr.eval] at hfi
          have hupd : Function.update (envFn k 1 cnt0 1) (3 : Fin 5) 0 = envFn k 1 0 1 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi; exact ⟨hfi, hm⟩)
    let InInv : MiniState → Prop := fun s =>
      ∃ cnt, cnt ≤ 200 ∧
        FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k ((k + 1) ^ cnt) cnt 1) vs cs
          (baseMem + 24 + cnt * 66) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let InPre : MiniState → Prop := fun s =>
      ∃ cnt, cnt < 200 ∧
        FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k ((k + 1) ^ cnt) cnt 1) vs cs
          (baseMem + 24 + cnt * 66 + 12) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem
    let InMid : ℕ → MiniState → Prop := fun cnt s =>
      cnt < 200 ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k ((k + 1) ^ (cnt + 1)) cnt 1) vs cs
        (baseMem + 24 + cnt * 66 + 44) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    let InPost : MiniState → Prop := fun s =>
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k ((k + 1) ^ 200) 200 1) vs cs
        (baseMem + 24 + 200 * 66 + 12) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
    let InVar : MiniState → ℕ := fun s => 200 - readEnv fp 5 s (3 : Fin 5)
    have hInP : ∀ cnt, MiniStateOk lib (seqMini (pStep.compile 0) (setLocalProg 0 2))
        cfg dataBits witBits
        (fun s => cnt < 200 ∧
          FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k ((k + 1) ^ cnt) cnt 1) vs cs
            (baseMem + 24 + cnt * 66 + 12) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem) (InMid cnt) 16 := fun cnt =>
      miniStateOk_setVar (i := (2 : Fin 5)) (e := pStep) (envOf := readEnv fp 5)
        (fun s ⟨hcnt, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hpowC : (k + 1) ^ (cnt + 1) ≤ (k + 1) ^ 200 :=
            Nat.pow_le_pow_right (Nat.succ_pos k) hcnt
          have hsafe : pStep.safe cfg witBits s.mem (envFn k ((k + 1) ^ cnt) cnt 1) := by
            dsimp only [pStep, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
            refine ⟨isMiniBinOp_mul, trivial, ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le
              (by decide : 1 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) cfg.hW5), ?_⟩, ?_⟩
            · change k + 1 < 2 ^ cfg.W; exact hk1W
            · change (k + 1) ^ cnt * (k + 1) < 2 ^ cfg.W
              rw [← pow_succ]; exact lt_of_le_of_lt hpowC hkPowW
          have hmc : pStep.memCost = 22 := rfl
          have : k * 14000 ≤ M * 14000 := Nat.mul_le_mul_right 14000 hkM
          exact ⟨hf1, hsafe, by have := hf1.2.2; omega⟩)
        (fun s s' ⟨hcnt, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : pStep.eval cfg witBits s.mem (envFn k ((k + 1) ^ cnt) cnt 1) =
              (k + 1) ^ (cnt + 1) := by
            change (k + 1) ^ cnt * (k + 1) = (k + 1) ^ (cnt + 1); rw [pow_succ]
          rw [hev] at hfi
          have hupd : Function.update (envFn k ((k + 1) ^ cnt) cnt 1) (2 : Fin 5)
              ((k + 1) ^ (cnt + 1)) = envFn k ((k + 1) ^ (cnt + 1)) cnt 1 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : pStep.memCost = 22 := rfl
          exact ⟨hcnt, ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hInC : ∀ cnt, MiniStateOk lib (seqMini (cntStep.compile 0) (setLocalProg 0 3))
        cfg dataBits witBits (InMid cnt) (fun s => InInv s ∧ InVar s < 200 - cnt) 11 :=
      fun cnt =>
      miniStateOk_setVar (i := (3 : Fin 5)) (e := cntStep) (envOf := readEnv fp 5)
        (fun s ⟨hcnt, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : cntStep.safe cfg witBits s.mem (envFn k ((k + 1) ^ (cnt + 1)) cnt 1) := by
            dsimp only [cntStep, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
            refine ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
              (Nat.pow_le_pow_right (by decide) cfg.hW5), ?_⟩
            change cnt + 1 < 2 ^ cfg.W; omega
          have hmc : cntStep.memCost = 12 := rfl
          have : k * 14000 ≤ M * 14000 := Nat.mul_le_mul_right 14000 hkM
          exact ⟨hf1, hsafe, by have := hf1.2.2; omega⟩)
        (fun s s' ⟨hcnt, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : cntStep.eval cfg witBits s.mem (envFn k ((k + 1) ^ (cnt + 1)) cnt 1) =
              cnt + 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn k ((k + 1) ^ (cnt + 1)) cnt 1) (3 : Fin 5) (cnt + 1) =
              envFn k ((k + 1) ^ (cnt + 1)) (cnt + 1) 1 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : cntStep.memCost = 12 := rfl
          have hinv' : InInv s' := ⟨cnt + 1, hcnt,
            ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩
          have hvar' : InVar s' = 200 - (cnt + 1) := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          exact ⟨hinv', by omega⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hInBody : MiniExecBlockOk lib innerBody cfg dataBits witBits
        InPre (fun sc s' => InInv s' ∧ InVar s' < InVar sc) (fun _ => 27) := by
      intro c'' he'' off'' ms'' b'' rem'' hc'' hrel'' hlen'' hpc'' ⟨cnt0, hc0lt, hf0', hm0'⟩ hkCont
      have hvar0' : InVar ms'' = 200 - cnt0 := by
        dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf0'.1]; rfl
      exact (miniStateOk_seq (hInP cnt0) (hInC cnt0))
        he'' hc'' hrel'' hlen'' hpc'' ⟨hc0lt, hf0', hm0'⟩ fun s2 hpc2 ⟨hi2, hv2⟩ =>
          hkCont s2 hpc2 ⟨hi2, by rw [hvar0']; exact hv2⟩
    have hInWhile : MiniExecBlockOk lib (whileMini (innerCond.compile 0) innerBody)
        cfg dataBits witBits InInv (fun _ s' => InPost s')
        (fun s => (InVar s + 1) * (innerCond.timeCost + 27 + 2)) :=
      miniStateOk_whileExpr InInv InPre InPost InVar (readEnv fp 5) innerCond 27 vs cs
        (fun s ⟨cnt, hcnt, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : innerCond.safe cfg witBits s.mem (envFn k ((k + 1) ^ cnt) cnt 1) := by
            dsimp only [innerCond, MiniExpr.safe, MiniBinSafe]
            exact ⟨isMiniBinOp_lt, trivial, h200W, trivial⟩
          have hmc : innerCond.memCost = 12 := rfl
          have : k * 14000 ≤ M * 14000 := Nat.mul_le_mul_right 14000 hkM
          exact ⟨hf1.1, hsafe, by have := hf1.2.2; omega⟩)
        hInBody
        (fun s s1 ⟨cnt, hcnt, hf1, hm⟩ hfr hml hf1' hcz => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcz
          have hge : 200 ≤ cnt := by
            change (if cnt < 200 then 1 else 0) = 0 at hcz
            by_contra hlt; have : cnt < 200 := by omega
            simp [this] at hcz
          have hceq : cnt = 200 := by omega
          have hmc : innerCond.memCost = 12 := rfl
          have hml1 : s1.mem.length ≤ s0.mem.length + (baseMem + 24 + 200 * 66 + 12) := by
            have := hf1.2.2; rw [← hceq]; omega
          rw [miniFrameOk_readEnv_eq hf1.1, hceq] at hf1'
          exact ⟨⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
        (fun s s1 ⟨cnt, hcnt, hf1, hm⟩ hfr hml hf1' hcnz => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
          have hlt : cnt < 200 := by
            change ¬ (if cnt < 200 then 1 else 0) = 0 at hcnz
            by_contra h; exact hcnz (if_neg h)
          have hmc : innerCond.memCost = 12 := rfl
          have hml1 : s1.mem.length ≤ s0.mem.length + (baseMem + 24 + cnt * 66 + 12) := by
            have := hf1.2.2; omega
          rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
          have hvar1 : InVar s1 = 200 - cnt := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1']; rfl
          have hvars : InVar s = 200 - cnt := by
            dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
          exact ⟨⟨cnt, hlt, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩, by omega⟩)
        (fun _ s' _ ⟨cnt, hcnt, hf1, hm⟩ => by
          have := hf1.2.2; have : k * 14000 ≤ M * 14000 := Nat.mul_le_mul_right 14000 hkM
          exact ⟨hf1.1.1.hLen, by omega⟩)
        (fun s p ⟨cnt, hcnt, hf1, hm⟩ => ⟨cnt, hcnt, frameInv_with_pc p hf1, hm⟩)
        (fun _ _ => rfl)
        (fun s p ⟨cnt, hcnt, hf1, hm⟩ => ⟨cnt, hcnt, frameInv_with_pc p hf1, hm⟩)
        (fun s p ⟨hf1, hm⟩ => ⟨frameInv_with_pc p hf1, hm⟩)
        (fun s ⟨cnt, hcnt, hf1, _⟩ => by
          dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; change 0 < 200 - cnt; omega)
    have hInWhileState : MiniStateOk lib (whileMini (innerCond.compile 0) innerBody)
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k 1 0 1) vs cs
          (baseMem + 24) s ∧ s0.mem.length + memBud ≤ cfg.maxMem) InPost 7035 :=
      miniExecBlockOk_mono
        (fun _ ⟨hf1, hm⟩ => ⟨0, by decide, by simpa using hf1, hm⟩)
        (fun _ _ _ h => h)
        (fun s ⟨hf1, _⟩ => by
          have hvar : InVar s = 200 := by dsimp only [InVar]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
          have htc : innerCond.timeCost = 6 := rfl
          rw [hvar, htc])
        hInWhile
    let AfterIf : MiniState → Prop := fun s => Inv s ∧ Var s < M - k + 1
    let thenK : MiniExpr 5 := .bin .add (.var 1) (.const 1)
    have hThen : MiniStateOk lib (seqMini (thenK.compile 0) (setLocalProg 0 1))
        cfg dataBits witBits
        (fun s => ∃ s1, InPost s1 ∧ ifCond.eval cfg witBits s1.mem (readEnv fp 5 s1) = 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 5 (readEnv fp 5 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + ifCond.memCost)
        AfterIf 11 :=
      miniStateOk_setVar (i := (1 : Fin 5)) (e := thenK) (envOf := readEnv fp 5)
        (fun s ⟨s1, ⟨hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
          have henv1 : readEnv fp 5 s1 = envFn k ((k + 1) ^ 200) 200 1 :=
            miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 5 s = envFn k ((k + 1) ^ 200) 200 1 :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv]
          have hsafe : thenK.safe cfg witBits s.mem (envFn k ((k + 1) ^ 200) 200 1) := by
            dsimp only [thenK, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
            exact ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
              (Nat.pow_le_pow_right (by decide) cfg.hW5), by change k + 1 < 2 ^ cfg.W; exact hk1W⟩
          have hmc1 : ifCond.memCost = 18 := rfl
          have hmc2 : thenK.memCost = 12 := rfl
          have : k * 14000 ≤ M * 14000 := Nat.mul_le_mul_right 14000 hkM
          have hfAll : FrameInv cfg Mut dataBits witBits fp 5 s0 (readEnv fp 5 s) vs cs
              (baseMem + 24 + 200 * 66 + 12 + 18) s := by
            refine ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
              memFrame_false_to_frameMut hf1.2.1 hfr, by have := hf1.2.2; omega⟩
          rw [henv] at hfAll
          exact ⟨hfAll, hsafe, by have := hfAll.2.2; omega⟩)
        (fun s s' ⟨s1, ⟨hf1, hm⟩, hcz, hfs, hfr, hml⟩ hfi _ => by
          have henv1 : readEnv fp 5 s1 = envFn k ((k + 1) ^ 200) 200 1 :=
            miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 5 s = envFn k ((k + 1) ^ 200) 200 1 :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv] at hfi
          have hevIf : ∀ p', ifCond.eval cfg witBits s1.mem (envFn k p' 200 1) =
              if M < p' then 1 else 0 := fun _ => rfl
          have hnot : ¬ M < (k + 1) ^ 200 := by
            rw [henv1, hevIf] at hcz
            intro h; rw [if_pos h] at hcz; cases hcz
          have hk1leM : k + 1 ≤ M := by
            have := Nat.le_self_pow (by decide : 200 ≠ 0) (k + 1)
            omega
          have hev : ∀ p', thenK.eval cfg witBits s.mem (envFn k p' 200 1) = k + 1 := fun _ => rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn k ((k + 1) ^ 200) 200 1) (1 : Fin 5) (k + 1) =
              envFn (k + 1) ((k + 1) ^ 200) 200 1 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hprev' : ∀ j < k + 1, ¬ M < (j + 1) ^ 200 := fun j hj => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hprev j hlt
            · exact hnot
          have hmc1 : ifCond.memCost = 18 := rfl
          have hmc2 : thenK.memCost = 12 := rfl
          have hml' : s'.mem.length ≤ s0.mem.length + stepCost (k + 1) 1 := by
            have hlen := hfi.2.2; dsimp only [stepCost, baseMem]; simp; omega
          have hinv' : Inv s' := ⟨k + 1, (k + 1) ^ 200, 200, 1, by decide, hk1leM, hprev',
            fun h => by omega, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩
          have hvar' : Var s' = M - (k + 1) + 1 := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          exact ⟨hinv', by omega⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hElse : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0)
        (setLocalProg 0 4)) cfg dataBits witBits
        (fun s => ∃ s1, InPost s1 ∧ ifCond.eval cfg witBits s1.mem (readEnv fp 5 s1) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 5 (readEnv fp 5 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + ifCond.memCost)
        AfterIf 11 :=
      miniStateOk_setVar (i := (4 : Fin 5)) (e := (.const 0 : MiniExpr 5)) (envOf := readEnv fp 5)
        (fun s ⟨s1, ⟨hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
          have henv1 : readEnv fp 5 s1 = envFn k ((k + 1) ^ 200) 200 1 :=
            miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 5 s = envFn k ((k + 1) ^ 200) 200 1 :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv]
          have hmc1 : ifCond.memCost = 18 := rfl
          have hmc2 : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
          have : k * 14000 ≤ M * 14000 := Nat.mul_le_mul_right 14000 hkM
          have hfAll : FrameInv cfg Mut dataBits witBits fp 5 s0 (readEnv fp 5 s) vs cs
              (baseMem + 24 + 200 * 66 + 12 + 18) s := by
            refine ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
              memFrame_false_to_frameMut hf1.2.1 hfr, by have := hf1.2.2; omega⟩
          rw [henv] at hfAll
          exact ⟨hfAll, Nat.two_pow_pos _, by have := hfAll.2.2; omega⟩)
        (fun s s' ⟨s1, ⟨hf1, hm⟩, hcnz, hfs, hfr, hml⟩ hfi _ => by
          have henv1 : readEnv fp 5 s1 = envFn k ((k + 1) ^ 200) 200 1 :=
            miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 5 s = envFn k ((k + 1) ^ 200) 200 1 :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv] at hfi
          dsimp only [MiniExpr.eval] at hfi
          have hevIf : ∀ p', ifCond.eval cfg witBits s1.mem (envFn k p' 200 1) =
              if M < p' then 1 else 0 := fun _ => rfl
          have hltP : M < (k + 1) ^ 200 := by
            rw [henv1, hevIf] at hcnz
            by_contra h; exact hcnz (if_neg h)
          have hupd : Function.update (envFn k ((k + 1) ^ 200) 200 1) (4 : Fin 5) 0 =
              envFn k ((k + 1) ^ 200) 200 0 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc1 : ifCond.memCost = 18 := rfl
          have hmc2 : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
          have hml' : s'.mem.length ≤ s0.mem.length + stepCost k 0 := by
            have := hfi.2.2; dsimp only [stepCost, baseMem]; simp; omega
          have hinv' : Inv s' := ⟨k, (k + 1) ^ 200, 200, 0, by decide, hkM, hprev,
            fun _ => hltP, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩
          have hvar' : Var s' = M - k := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          exact ⟨hinv', by omega⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hIf : MiniStateOk lib
        (seqMini (ifCond.compile 0)
          (ifJzMini (seqMini (thenK.compile 0) (setLocalProg 0 1))
            (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 4))))
        cfg dataBits witBits InPost AfterIf 22 :=
      miniStateOk_ifExpr (readEnv fp 5) ifCond vs cs
        (fun s ⟨hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : ifCond.safe cfg witBits s.mem (envFn k ((k + 1) ^ 200) 200 1) := by
            dsimp only [ifCond, MiniExpr.safe, MiniBinSafe]
            exact ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩
          have hmc : ifCond.memCost = 18 := rfl
          have : k * 14000 ≤ M * 14000 := Nat.mul_le_mul_right 14000 hkM
          exact ⟨hf1.1, hsafe, by have := hf1.2.2; omega⟩)
        hThen hElse
        (fun s ⟨⟨k', _, _, go', _, hk'M, _, _, hf', hm'⟩, _⟩ => by
          have hlen := hf'.2.2
          have : (k' + (if go' = 0 then 1 else 0)) * 14000 ≤ (M + 1) * 14000 :=
            Nat.mul_le_mul_right 14000 (by split_ifs <;> omega)
          dsimp only [stepCost] at hlen; dsimp only [memBud] at hm'
          exact ⟨hf'.1.1.hLen, by omega⟩)
        (fun s p ⟨hi, hv⟩ => by
          rcases hi with ⟨k', p', cnt', go', hg, hk', hp', hl', hf', hm'⟩
          have hvp : Var { s with pc := p } = Var s := rfl
          exact ⟨⟨k', p', cnt', go', hg, hk', hp', hl', frameInv_with_pc p hf', hm'⟩,
            by rw [hvp]; exact hv⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hAll : MiniStateOk lib outerBody cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k p0 cnt0 1) vs cs baseMem s ∧
          s0.mem.length + memBud ≤ cfg.maxMem) AfterIf 7069 :=
      miniStateOk_seq hm1 (miniStateOk_seq hm2 (miniStateOk_seq hInWhileState hIf))
    exact miniStateOk_mono (P' := fun s =>
        FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn k p0 cnt0 1) vs cs baseMem s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (Q' := fun s' => Inv s' ∧ Var s' < Var ms') (c' := 7069)
      (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩) (by decide)
      hAll he' hc' hrel' hlen' hpc' ⟨hf0, hm0⟩ hc0
  have hWhile : MiniExecBlockOk lib (whileMini (outerCond.compile 0) outerBody)
      cfg dataBits witBits Inv (fun _ s' => LoopPost s')
      (fun s => (Var s + 1) * (outerCond.timeCost + 7069 + 2)) :=
    miniStateOk_whileExpr Inv BodyPre LoopPost Var (readEnv fp 5) outerCond 7069 vs cs
      (fun s ⟨k, p, cnt, go, hgo, hkM, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : outerCond.safe cfg witBits s.mem (envFn k p cnt go) := by
          dsimp only [outerCond, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_lt, Nat.two_pow_pos _, trivial, trivial⟩
        have hmc : outerCond.memCost = 12 := rfl
        have : (k + (if go = 0 then 1 else 0)) * 14000 ≤ (M + 1) * 14000 :=
          Nat.mul_le_mul_right 14000 (by split_ifs <;> omega)
        exact ⟨hf1.1, hsafe, by have := hf1.2.2; dsimp only [stepCost, memBud] at *; omega⟩)
      hOuterBody
      (fun s s1 ⟨k, p, cnt, go, hgo, hkM, hprev, hlt, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hgo0 : go = 0 := by
          change (if 0 < go then 1 else 0) = 0 at hcz
          by_contra h; have : 0 < go := by omega
          simp [this] at hcz
        subst hgo0
        have hkEq : k = natRoot200 M := (natRoot200_spec_step hkM hprev).mpr (hlt rfl)
        have hmc : outerCond.memCost = 12 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (24 + (natRoot200 M + 1) * 14000 + 12) := by
          have := hf1.2.2; dsimp only [stepCost] at this; simp at this; rw [← hkEq]; omega
        rw [miniFrameOk_readEnv_eq hf1.1, hkEq] at hf1'
        exact ⟨p, cnt, ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨k, p, cnt, go, hgo, hkM, hprev, _, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hgo1 : go = 1 := by
          change ¬ (if 0 < go then 1 else 0) = 0 at hcnz
          by_contra h; have : go = 0 := by omega
          subst this; simp at hcnz
        subst hgo1
        have hmc : outerCond.memCost = 12 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (24 + k * 14000 + 12) := by
          have := hf1.2.2; dsimp only [stepCost] at this; simp at this; omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : Var s1 = M - k + 1 := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : Var s = M - k + 1 := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨k, p, cnt, hkM, hprev,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩, by omega⟩)
      (fun _ s' _ ⟨k, _, _, go, _, hkM, _, _, hf1, hm⟩ => by
        have hlen := hf1.2.2
        have : (k + (if go = 0 then 1 else 0)) * 14000 ≤ (M + 1) * 14000 :=
          Nat.mul_le_mul_right 14000 (by split_ifs <;> omega)
        dsimp only [stepCost] at hlen; dsimp only [memBud] at hm
        exact ⟨hf1.1.1.hLen, by omega⟩)
      (fun s p ⟨k, p0, cnt, hkM, hprev, hf1, hm⟩ =>
        ⟨k, p0, cnt, hkM, hprev, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨k, p0, cnt, go, hgo, hkM, hprev, hlt, hf1, hm⟩ =>
        ⟨k, p0, cnt, go, hgo, hkM, hprev, hlt, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨p0, cnt, hf1, hm⟩ => ⟨p0, cnt, frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨k, _, _, hkM, _, hf1, _⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; change 0 < M - k + 1; omega)
  have hWhileState : MiniStateOk lib (whileMini (outerCond.compile 0) outerBody)
      cfg dataBits witBits P1 LoopPost ((M + 2) * 7077) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => ⟨0, 0, 0, 1, by decide, Nat.zero_le _, fun _ hj => by omega,
        fun h => by omega, by simpa [stepCost] using hf1, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : Var s = M + 1 := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have htc : outerCond.timeCost = 6 := rfl
        rw [hvar, htc])
      hWhile
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 1 : MiniExpr 5).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost OutPost 6 :=
    miniStateOk_returnExpr (e := (.var 1 : MiniExpr 5)) (envOf := readEnv fp 5)
      (args := [M]) (PostMem := PostMem) hMutB
      (fun s ⟨p0, cnt, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmV : (MiniExpr.var 1 : MiniExpr 5).memCost = 8 := rfl
        have hle : natRoot200 M ≤ M := natRoot200_le M
        have hmul : (natRoot200 M + 1) * 14000 ≤ (M + 1) * 14000 :=
          Nat.mul_le_mul_right 14000 (by omega)
        have hlen := hf1.2.2; dsimp only [memBud] at hm
        exact ⟨⟨hf1.1, hf1.2.1, by omega⟩, trivial, by omega⟩)
      (fun s s' ⟨p0, cnt, hf1, hm⟩ hfr hml => by
        rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨M, rfl, rfl⟩)
  have hSeq : MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 1))
        (seqMini (seqMini ((MiniExpr.const 1 : MiniExpr 5).compile 0) (setLocalProg 0 4))
          (seqMini (whileMini (outerCond.compile 0) outerBody)
            (seqMini ((MiniExpr.var 1 : MiniExpr 5).compile 0) freeFrameProg))))
      cfg dataBits witBits P0 OutPost (6 + (6 + ((M + 2) * 7077 + 6))) :=
    miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hWhileState hRet))
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0
      (fun j : Fin 5 => ([M] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [M] ∧ s.mem.length + ((M + 1) * 14000 + 100) ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + ((M + 1) * 14000 + 100) ∧ PostMem s0.mem [M] s'.mem res
  exact miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := 28 + (M + 2) * 7100)
    (fun s ⟨hf, _, hm⟩ => ⟨by rw [henv0] at hf; exact hf, by
      have hlen0 := hf.2.1.1; omega⟩)
    (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr, hml, hp⟩)
    (by omega)
    hSeq hext hc hrel hlen hpc ⟨hfi, ⟨M, rfl, hMW⟩, hmm⟩ hcont

/-! ### 6. `f2PolyMul (a, b)` -/

/-- Carryless polynomial multiplication `f2PolyMul a b` over `F_2`.
Locals (`K = 5`): `0: a`, `1: b`, `2: bound`, `3: acc`, `4: idx`. -/
def f2PolyMulCode : List MiniInstr :=
  seqMini (allocFrameProg 2 5)
    (seqMini
      (seqMini ((MiniExpr.clog2 (.bin .add (.var 0) (.const 1)) : MiniExpr 5).compile 0)
        (setLocalProg 0 2))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 3))
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 4))
          (seqMini
            (whileMini ((MiniExpr.bin .lt (.var 4) (.var 2) : MiniExpr 5).compile 0)
              (seqMini
                (seqMini
                  ((MiniExpr.bin .band (.bin .shr (.var 0) (.var 4)) (.const 1) :
                    MiniExpr 5).compile 0)
                  (ifJzMini []
                    (seqMini
                      ((MiniExpr.bin .bxor (.var 3) (.bin .shl (.var 1) (.var 4)) :
                        MiniExpr 5).compile 0)
                      (setLocalProg 0 3))))
                (seqMini ((MiniExpr.bin .add (.var 4) (.const 1) : MiniExpr 5).compile 0)
                  (setLocalProg 0 4))))
            (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg)))))

theorem f2PolyMul_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib f2PolyMulCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ a b ca cb, args = [a, b] ∧ a < 2 ^ ca ∧ b < 2 ^ cb ∧
            a + 1 < 2 ^ cfg.W ∧ ca + cb < cfg.W) ∧
          s.mem.length +
            (5 + 4 + 14 * 2 + (Nat.clog 2 (args.getD 0 0 + 1) * 110 + 100)) + 4 ≤
            cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length +
            (5 + 4 + 14 * 2 + (Nat.clog 2 (args.getD 0 0 + 1) * 110 + 100)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ a b, args = [a, b] ∧ res = [f2PolyMul a b]))
        (fun _ => 2 + 6 * 2 + (32 + (Nat.clog 2 (args.getD 0 0 + 1) + 1) * 58)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ a b ca cb, args = [a, b] ∧ a < 2 ^ ca ∧ b < 2 ^ cb ∧
      a + 1 < 2 ^ cfg.W ∧ ca + cb < cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ a b, args = [a, b] ∧ res = [f2PolyMul a b]
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 2) (K := 5)
    (fun args => Nat.clog 2 (args.getD 0 0 + 1) * 110 + 100)
    (fun args => 32 + (Nat.clog 2 (args.getD 0 0 + 1) + 1) * 58)
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, _, h, _, _, _, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨a, bA, ca, cb, hargs, ha, hb, ha1W, hccW⟩
  subst hargs
  let bound := Nat.clog 2 (a + 1)
  have hbdCa : bound ≤ ca := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  let mulPref : ℕ → ℕ := fun idx =>
    (List.range idx).foldl (fun acc i => if a.testBit i then acc ^^^ (bA <<< i) else acc) 0
  let envFn : ℕ → ℕ → ℕ → Fin 5 → ℕ := fun bd acc idx j =>
    match j.1 with | 0 => a | 1 => bA | 2 => bd | 3 => acc | _ => idx
  have henv0 : (fun j : Fin 5 => ([a, bA] : List ℕ).getD j.1 0) = envFn 0 0 0 := by
    funext j; fin_cases j <;> rfl
  let memBud := bound * 110 + 100
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0 0) vs cs 0 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let P1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn bound 0 0) vs cs 48 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let Inv : MiniState → Prop := fun s =>
    ∃ acc idx, idx ≤ bound ∧ acc = mulPref idx ∧ acc < 2 ^ (idx + cb) ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn bound acc idx) vs cs
        (48 + idx * 100) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let BodyPreAt : ℕ → MiniState → Prop := fun idx s =>
    ∃ acc, idx < bound ∧ acc = mulPref idx ∧ acc < 2 ^ (idx + cb) ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn bound acc idx) vs cs
        (48 + idx * 100 + 18) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let BodyPre : MiniState → Prop := fun s => ∃ idx, BodyPreAt idx s
  let MidIfAt : ℕ → MiniState → Prop := fun idx s =>
    ∃ acc, idx < bound ∧ acc = mulPref (idx + 1) ∧ acc < 2 ^ (idx + 1 + cb) ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn bound acc idx) vs cs
        (48 + idx * 100 + 78) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let LoopPost : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn bound (f2PolyMul a bA) bound) vs cs
      (48 + bound * 100 + 18) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [a, bA] s'.mem res
  let eBd : MiniExpr 5 := .clog2 (.bin .add (.var 0) (.const 1))
  have hS1 : MiniStateOk lib (seqMini (eBd.compile 0) (setLocalProg 0 2)) cfg dataBits witBits
      P0 (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn bound 0 0) vs cs 24 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 12 :=
    miniStateOk_setVar (i := (2 : Fin 5)) (e := eBd) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : eBd.safe cfg witBits s.mem (envFn 0 0 0) := by
          dsimp only [eBd, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          exact ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
            (Nat.pow_le_pow_right (by decide) cfg.hW5), by change a + 1 < 2 ^ cfg.W; exact ha1W⟩
        have hmc : eBd.memCost = 14 := rfl
        have := hf1.2.2; dsimp only [memBud] at hm ⊢; exact ⟨hf1, hsafe, by omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : eBd.eval cfg witBits s.mem (envFn 0 0 0) = bound := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn 0 0 0) (2 : Fin 5) bound = envFn bound 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : eBd.memCost = 14 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩)
  have hS2 : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0)
      (setLocalProg 0 3)) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn bound 0 0) vs cs 24 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem)
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn bound 0 0) vs cs 36 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 6 :=
    miniStateOk_setVar (i := (3 : Fin 5)) (e := (.const 0 : MiniExpr 5)) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
        have := hf1.2.2; dsimp only [memBud] at hm ⊢
        exact ⟨hf1, Nat.two_pow_pos _, by omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        dsimp only [MiniExpr.eval] at hfi
        have hupd : Function.update (envFn bound 0 0) (3 : Fin 5) 0 = envFn bound 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; exact ⟨hfi, hm⟩)
  have hS3 : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0)
      (setLocalProg 0 4)) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn bound 0 0) vs cs 36 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) P1 6 :=
    miniStateOk_setVar (i := (4 : Fin 5)) (e := (.const 0 : MiniExpr 5)) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.const 0 : MiniExpr 5).memCost = 2 := rfl
        have := hf1.2.2; dsimp only [memBud] at hm ⊢
        exact ⟨hf1, Nat.two_pow_pos _, by omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        dsimp only [MiniExpr.eval] at hfi
        have hupd : Function.update (envFn bound 0 0) (4 : Fin 5) 0 = envFn bound 0 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; exact ⟨hfi, hm⟩)
  let condLT : MiniExpr 5 := .bin .lt (.var 4) (.var 2)
  let ifCond : MiniExpr 5 := .bin .band (.bin .shr (.var 0) (.var 4)) (.const 1)
  let elseExpr : MiniExpr 5 := .bin .bxor (.var 3) (.bin .shl (.var 1) (.var 4))
  let stepIdx : MiniExpr 5 := .bin .add (.var 4) (.const 1)
  have hThen : ∀ idx, MiniStateOk lib [] cfg dataBits witBits
      (fun s => ∃ s1, BodyPreAt idx s1 ∧
        ifCond.eval cfg witBits s1.mem (readEnv fp 5 s1) = 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 5 (readEnv fp 5 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + ifCond.memCost)
      (MidIfAt idx) 0 := fun idx =>
    miniStateOk_mono
      (fun s ⟨s1, ⟨acc, hidx, hacc, hpow, hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
        have henv1 : readEnv fp 5 s1 = envFn bound acc idx := miniFrameOk_readEnv_eq hf1.1
        rw [henv1] at hcz hfs
        have hbit : a.testBit idx = false := by
          have hev : ifCond.eval cfg witBits s1.mem (envFn bound acc idx) =
              (a >>> idx) &&& 1 := rfl
          rw [hev, nat_shr_band_one] at hcz
          by_cases ht : a.testBit idx <;> simp [ht] at hcz ⊢
        have hpref : acc = mulPref (idx + 1) := by
          dsimp only [mulPref]
          rw [f2PolyMul_foldl_step, hbit]; simpa [mulPref] using hacc
        have hlt2 : acc < 2 ^ (idx + 1 + cb) :=
          lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide) (by omega))
        have hmc : ifCond.memCost = 22 := rfl
        exact ⟨acc, hidx, hpref, hlt2,
          ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, by have := hf1.2.2; omega⟩, hm⟩)
      (fun _ h => h) (by decide) miniStateOk_nil
  have hElse : ∀ idx, MiniStateOk lib (seqMini (elseExpr.compile 0) (setLocalProg 0 3))
      cfg dataBits witBits
      (fun s => ∃ s1, BodyPreAt idx s1 ∧
        ifCond.eval cfg witBits s1.mem (readEnv fp 5 s1) ≠ 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 5 (readEnv fp 5 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + ifCond.memCost)
      (MidIfAt idx) 19 := fun idx =>
    miniStateOk_setVar (i := (3 : Fin 5)) (e := elseExpr) (envOf := readEnv fp 5)
      (fun s ⟨s1, ⟨acc, hidx, hacc, hpow, hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
        have henv1 : readEnv fp 5 s1 = envFn bound acc idx := miniFrameOk_readEnv_eq hf1.1
        have henv : readEnv fp 5 s = envFn bound acc idx :=
          (miniFrameOk_readEnv_eq hfs).trans henv1
        rw [henv]
        have hshLt : bA <<< idx < 2 ^ (idx + 1 + cb) := by
          rw [Nat.shiftLeft_eq]
          calc bA * 2 ^ idx < 2 ^ cb * 2 ^ idx := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
            _ = 2 ^ (idx + cb) := by rw [← pow_add, Nat.add_comm]
            _ ≤ 2 ^ (idx + 1 + cb) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpowW : 2 ^ (idx + 1 + cb) ≤ 2 ^ cfg.W :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hsafe : elseExpr.safe cfg witBits s.mem (envFn bound acc idx) := by
          dsimp only [elseExpr, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          exact ⟨isMiniBinOp_bxor, trivial, ⟨isMiniBinOp_shl, trivial, trivial,
            Or.inr (by change bA <<< idx < 2 ^ cfg.W; exact lt_of_lt_of_le hshLt hpowW)⟩,
            trivial⟩
        have hmc1 : ifCond.memCost = 22 := rfl
        have hmc2 : elseExpr.memCost = 28 := rfl
        have hmul : idx * 110 ≤ bound * 110 := Nat.mul_le_mul_right 110 (Nat.le_of_lt hidx)
        have hfAll : FrameInv cfg Mut dataBits witBits fp 5 s0 (readEnv fp 5 s) vs cs
            (48 + idx * 100 + 40) s :=
          ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
            memFrame_false_to_frameMut hf1.2.1 hfr, by have := hf1.2.2; omega⟩
        rw [henv] at hfAll
        exact ⟨hfAll, hsafe, by have := hfAll.2.2; dsimp only [memBud] at hm; omega⟩)
      (fun s s' ⟨s1, ⟨acc, hidx, hacc, hpow, hf1, hm⟩, hcnz, hfs, hfr, hml⟩ hfi _ => by
        have henv1 : readEnv fp 5 s1 = envFn bound acc idx := miniFrameOk_readEnv_eq hf1.1
        have henv : readEnv fp 5 s = envFn bound acc idx :=
          (miniFrameOk_readEnv_eq hfs).trans henv1
        rw [henv] at hfi
        have hbit : a.testBit idx = true := by
          have hev : ifCond.eval cfg witBits s1.mem (envFn bound acc idx) =
              (a >>> idx) &&& 1 := rfl
          rw [henv1, hev, nat_shr_band_one] at hcnz
          by_cases ht : a.testBit idx <;> simp [ht] at hcnz
          exact ht
        let acc' := acc ^^^ (bA <<< idx)
        have hev : elseExpr.eval cfg witBits s.mem (envFn bound acc idx) = acc' := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn bound acc idx) (3 : Fin 5) acc' =
            envFn bound acc' idx := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hpref : acc' = mulPref (idx + 1) := by
          dsimp only [acc', mulPref]
          rw [f2PolyMul_foldl_step, hbit]
          change acc ^^^ bA <<< idx = mulPref idx ^^^ bA <<< idx
          rw [hacc]
        have hlt2 : acc' < 2 ^ (idx + 1 + cb) := by
          rw [hpref]; exact f2PolyMul_foldl_lt a bA (idx + 1) cb hb
        have hmc2 : elseExpr.memCost = 28 := rfl
        exact ⟨acc', hidx, hpref, hlt2, ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hIfBody : ∀ idx, MiniStateOk lib
      (seqMini (ifCond.compile 0) (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3))))
      cfg dataBits witBits (BodyPreAt idx) (MidIfAt idx) 32 := fun idx =>
    miniStateOk_ifExpr (readEnv fp 5) ifCond vs cs
      (fun s ⟨acc, hidx, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : ifCond.safe cfg witBits s.mem (envFn bound acc idx) := by
          dsimp only [ifCond, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_band, ⟨isMiniBinOp_shr, trivial, trivial, trivial⟩,
            Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
              (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩
        have hmc : ifCond.memCost = 22 := rfl
        have hmul : idx * 110 ≤ bound * 110 := Nat.mul_le_mul_right 110 (Nat.le_of_lt hidx)
        exact ⟨hf1.1, hsafe, by have := hf1.2.2; dsimp only [memBud] at hm; omega⟩)
      (hThen idx) (hElse idx)
      (fun s hs => by
        rcases hs with ⟨_, hidx, _, _, hf1, hm⟩
        have := hf1.2.2
        have hmul : idx * 110 ≤ bound * 110 := Nat.mul_le_mul_right 110 (Nat.le_of_lt hidx)
        exact ⟨hf1.1.1.hLen, by dsimp only [memBud] at hm; omega⟩)
      (fun s p ⟨acc, hidx, hp, hlt, hf1, hm⟩ =>
        ⟨acc, hidx, hp, hlt, frameInv_with_pc p hf1, hm⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  let Var : MiniState → ℕ := fun s => bound - readEnv fp 5 s (4 : Fin 5)
  have hStep : ∀ idx, MiniStateOk lib (seqMini (stepIdx.compile 0) (setLocalProg 0 4))
      cfg dataBits witBits (MidIfAt idx) (fun s => Inv s ∧ Var s < bound - idx) 11 := fun idx =>
    miniStateOk_setVar (i := (4 : Fin 5)) (e := stepIdx) (envOf := readEnv fp 5)
      (fun s ⟨acc, hidx, hp, hlt, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hbdW : bound < 2 ^ cfg.W :=
          lt_trans (by omega : bound < cfg.W) (Nat.lt_pow_self (by decide : 1 < 2))
        have hsafe : stepIdx.safe cfg witBits s.mem (envFn bound acc idx) := by
          dsimp only [stepIdx, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          exact ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
            (Nat.pow_le_pow_right (by decide) cfg.hW5), by change idx + 1 < 2 ^ cfg.W; omega⟩
        have hmc : stepIdx.memCost = 12 := rfl
        have hmul : idx * 110 ≤ bound * 110 := Nat.mul_le_mul_right 110 (Nat.le_of_lt hidx)
        exact ⟨hf1, hsafe, by have := hf1.2.2; dsimp only [memBud] at hm; omega⟩)
      (fun s s' ⟨acc, hidx, hp, hlt, hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : stepIdx.eval cfg witBits s.mem (envFn bound acc idx) = idx + 1 := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn bound acc idx) (4 : Fin 5) (idx + 1) =
            envFn bound acc (idx + 1) := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hmc : stepIdx.memCost = 12 := rfl
        have hinv' : Inv s' := ⟨acc, idx + 1, hidx, hp, hlt,
          ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩
        have hvar' : Var s' = bound - (idx + 1) := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
        exact ⟨hinv', by omega⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hBody : MiniExecBlockOk lib
      (seqMini
        (seqMini (ifCond.compile 0)
          (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3))))
        (seqMini (stepIdx.compile 0) (setLocalProg 0 4)))
      cfg dataBits witBits BodyPre (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 43) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨idx0, hp0⟩ hc0
    have hvar0 : Var ms' = bound - idx0 := by
      rcases hp0 with ⟨acc0, _, _, _, hf0, _⟩
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf0.1]; rfl
    exact (miniStateOk_seq (hIfBody idx0) (hStep idx0))
      he' hc' hrel' hlen' hpc' hp0 fun s2 hpc2 ⟨hi2, hv2⟩ =>
        hc0 s2 hpc2 ⟨hi2, by rw [hvar0]; exact hv2⟩
  have hWhile : MiniExecBlockOk lib
      (whileMini (condLT.compile 0)
        (seqMini
          (seqMini (ifCond.compile 0)
            (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3))))
          (seqMini (stepIdx.compile 0) (setLocalProg 0 4))))
      cfg dataBits witBits Inv (fun _ s' => LoopPost s')
      (fun s => (Var s + 1) * (condLT.timeCost + 43 + 2)) :=
    miniStateOk_whileExpr Inv BodyPre LoopPost Var (readEnv fp 5) condLT 43 vs cs
      (fun s ⟨acc, idx, hidx, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : condLT.safe cfg witBits s.mem (envFn bound acc idx) := by
          dsimp only [condLT, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_lt, trivial, trivial, trivial⟩
        have hmc : condLT.memCost = 18 := rfl
        have hmul : idx * 110 ≤ bound * 110 := Nat.mul_le_mul_right 110 hidx
        exact ⟨hf1.1, hsafe, by have := hf1.2.2; dsimp only [memBud] at hm; omega⟩)
      hBody
      (fun s s1 ⟨acc, idx, hidx, hacc, _, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hge : bound ≤ idx := by
          change (if idx < bound then 1 else 0) = 0 at hcz
          by_contra hlt; have : idx < bound := by omega
          simp [this] at hcz
        have hieq : idx = bound := by omega
        have hmc : condLT.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (48 + bound * 100 + 18) := by
          have := hf1.2.2; rw [← hieq]; omega
        have hmulEq : acc = f2PolyMul a bA := by rw [hacc, hieq]; rfl
        rw [miniFrameOk_readEnv_eq hf1.1, hmulEq, hieq] at hf1'
        exact ⟨⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨acc, idx, hidx, hacc, hpow, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hlt : idx < bound := by
          change ¬ (if idx < bound then 1 else 0) = 0 at hcnz
          by_contra h; exact hcnz (if_neg h)
        have hmc : condLT.memCost = 18 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (48 + idx * 100 + 18) := by
          have := hf1.2.2; omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : Var s1 = bound - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : Var s = bound - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨idx, acc, hlt, hacc, hpow,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩, by omega⟩)
      (fun _ s' _ hs => by
        rcases hs with ⟨_, idx, hidx, _, _, hf1, hm⟩
        have := hf1.2.2; have hmul : idx * 110 ≤ bound * 110 := Nat.mul_le_mul_right 110 hidx
        exact ⟨hf1.1.1.hLen, by dsimp only [memBud] at hm; omega⟩)
      (fun s p ⟨idx, acc, hidx, hp, hlt, hf1, hm⟩ =>
        ⟨idx, acc, hidx, hp, hlt, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨acc, idx, hidx, hacc, hpow, hf1, hm⟩ =>
        ⟨acc, idx, hidx, hacc, hpow, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨hf1, hm⟩ => ⟨frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨idx, acc, hidx, _, _, hf1, _⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; change 0 < bound - idx; omega)
  have hWhileState : MiniStateOk lib
      (whileMini (condLT.compile 0)
        (seqMini
          (seqMini (ifCond.compile 0)
            (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3))))
          (seqMini (stepIdx.compile 0) (setLocalProg 0 4))))
      cfg dataBits witBits P1 LoopPost ((bound + 1) * 54) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => ⟨0, 0, Nat.zero_le _, rfl, Nat.two_pow_pos _, hf1, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : Var s = bound := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have htc : condLT.timeCost = 9 := rfl
        rw [hvar, htc])
      hWhile
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost OutPost 6 :=
    miniStateOk_returnExpr (e := (.var 3 : MiniExpr 5)) (envOf := readEnv fp 5)
      (args := [a, bA]) (PostMem := PostMem) hMutB
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmV : (MiniExpr.var 3 : MiniExpr 5).memCost = 8 := rfl
        have := hf1.2.2; dsimp only [memBud] at hm
        exact ⟨⟨hf1.1, hf1.2.1, by omega⟩, trivial, by omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfr hml => by
        rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨a, bA, rfl, rfl⟩)
  have hSeq : MiniStateOk lib
      (seqMini (seqMini (eBd.compile 0) (setLocalProg 0 2))
        (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 3))
          (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 5).compile 0) (setLocalProg 0 4))
            (seqMini
              (whileMini (condLT.compile 0)
                (seqMini
                  (seqMini (ifCond.compile 0)
                    (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3))))
                  (seqMini (stepIdx.compile 0) (setLocalProg 0 4))))
              (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg)))))
      cfg dataBits witBits P0 OutPost (12 + (6 + (6 + ((bound + 1) * 54 + 6)))) :=
    miniStateOk_seq hS1
      (miniStateOk_seq hS2 (miniStateOk_seq hS3 (miniStateOk_seq hWhileState hRet)))
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0
      (fun j : Fin 5 => ([a, bA] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [a, bA] ∧ s.mem.length + memBud ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [a, bA] s'.mem res
  exact miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := 32 + (bound + 1) * 58)
    (fun s ⟨hf, _, hm⟩ => ⟨by rw [henv0] at hf; exact hf, by
      have hlen0 := hf.2.1.1; omega⟩)
    (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr, hml, hp⟩)
    (by omega)
    hSeq hext hc hrel hlen hpc ⟨hfi, ⟨a, bA, ca, cb, rfl, ha, hb, ha1W, hccW⟩, hmm⟩ hcont

/-! ### 7. `f2PolyMod (a, p, m)` -/

/-- Remainder of `a` modulo monic degree-`m` polynomial `p` over `F_2`.
Locals (`K = 5`): `0: a`, `1: p`, `2: m`, `3: rem`, `4: idx`. -/
def f2PolyModCode : List MiniInstr :=
  seqMini (allocFrameProg 3 5)
    (seqMini (seqMini ((MiniExpr.var 0 : MiniExpr 5).compile 0) (setLocalProg 0 3))
      (seqMini
        (seqMini ((MiniExpr.clog2 (.bin .add (.var 0) (.const 1)) : MiniExpr 5).compile 0)
          (setLocalProg 0 4))
        (seqMini
          (whileMini ((MiniExpr.bin .lt (.const 0) (.var 4) : MiniExpr 5).compile 0)
            (seqMini
              (seqMini ((MiniExpr.bin .sub (.var 4) (.const 1) : MiniExpr 5).compile 0)
                (setLocalProg 0 4))
              (seqMini
                ((MiniExpr.bin .band
                  (.bin .lt (.var 2) (.bin .add (.var 4) (.const 1)))
                  (.bin .band (.bin .shr (.var 3) (.var 4)) (.const 1)) :
                  MiniExpr 5).compile 0)
                (ifJzMini []
                  (seqMini
                    ((MiniExpr.bin .bxor (.var 3)
                      (.bin .shl (.var 1) (.bin .sub (.var 4) (.var 2))) :
                      MiniExpr 5).compile 0)
                    (setLocalProg 0 3))))))
          (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg))))

theorem f2PolyMod_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib f2PolyModCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ a p m ca, args = [a, p, m] ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧ a < 2 ^ ca ∧
            a + 1 < 2 ^ cfg.W ∧ ca < cfg.W ∧ m + 1 < cfg.W) ∧
          s.mem.length +
            (5 + 4 + 14 * 3 + (Nat.clog 2 (args.getD 0 0 + 1) * 130 + 80)) + 4 ≤
            cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length +
            (5 + 4 + 14 * 3 + (Nat.clog 2 (args.getD 0 0 + 1) * 130 + 80)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ a p m, args = [a, p, m] ∧ res = [f2PolyMod a p m]))
        (fun _ => 2 + 6 * 3 + (28 + (Nat.clog 2 (args.getD 0 0 + 1) + 1) * 70)) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ a p m ca, args = [a, p, m] ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧ a < 2 ^ ca ∧
      a + 1 < 2 ^ cfg.W ∧ ca < cfg.W ∧ m + 1 < cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ a p m, args = [a, p, m] ∧ res = [f2PolyMod a p m]
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 3) (K := 5)
    (fun args => Nat.clog 2 (args.getD 0 0 + 1) * 130 + 80)
    (fun args => 28 + (args.getD 0 0 |> fun a => (Nat.clog 2 (a + 1) + 1) * 70))
    (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, _, h, _, _, _, _, _, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨a, pA, mA, ca, hargs, hpLo, hpHi, haCa, ha1W, hcaW, hm1W⟩
  subst hargs
  let L := Nat.clog 2 (a + 1)
  have hLCa : L ≤ ca := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  let cap := max ca (mA + 1)
  have hcapW : cap < cfg.W := by omega
  have haCap : a < 2 ^ cap := lt_of_lt_of_le haCa (Nat.pow_le_pow_right (by decide) (by omega))
  have hpowCapW : 2 ^ cap < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hcapW
  let envFn : ℕ → ℕ → Fin 5 → ℕ := fun rem idx j =>
    match j.1 with | 0 => a | 1 => pA | 2 => mA | 3 => rem | _ => idx
  have henv0 : (fun j : Fin 5 => ([a, pA, mA] : List ℕ).getD j.1 0) = envFn 0 0 := by
    funext j; fin_cases j <;> rfl
  let memBud := L * 130 + 80
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn 0 0) vs cs 0 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let P1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn a L) vs cs 42 s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let Inv : MiniState → Prop := fun s =>
    ∃ rem idx, idx ≤ L ∧
      (List.range idx).reverse.foldl (f2ModStep pA mA) rem = f2PolyMod a pA mA ∧
      rem < 2 ^ cap ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn rem idx) vs cs
        (42 + (L - idx) * 130) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let BodyPre : MiniState → Prop := fun s =>
    ∃ rem idx, idx < L ∧
      (List.range (idx + 1)).reverse.foldl (f2ModStep pA mA) rem = f2PolyMod a pA mA ∧
      rem < 2 ^ cap ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn rem (idx + 1)) vs cs
        (42 + (L - (idx + 1)) * 130 + 12) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let MidDecAt : ℕ → MiniState → Prop := fun idx s =>
    ∃ rem, idx < L ∧
      (List.range (idx + 1)).reverse.foldl (f2ModStep pA mA) rem = f2PolyMod a pA mA ∧
      rem < 2 ^ cap ∧
      FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn rem idx) vs cs
        (42 + (L - (idx + 1)) * 130 + 34) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let LoopPost : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn (f2PolyMod a pA mA) 0) vs cs
      (42 + L * 130 + 12) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [a, pA, mA] s'.mem res
  let eIdx : MiniExpr 5 := .clog2 (.bin .add (.var 0) (.const 1))
  have hS1 : MiniStateOk lib (seqMini ((MiniExpr.var 0 : MiniExpr 5).compile 0)
      (setLocalProg 0 3)) cfg dataBits witBits P0
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn a 0) vs cs 18 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) 9 :=
    miniStateOk_setVar (i := (3 : Fin 5)) (e := (.var 0 : MiniExpr 5)) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmc : (MiniExpr.var 0 : MiniExpr 5).memCost = 8 := rfl
        have := hf1.2.2; dsimp only [memBud] at hm; exact ⟨hf1, trivial, by omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : (MiniExpr.var 0 : MiniExpr 5).eval cfg witBits s.mem (envFn 0 0) = a := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn 0 0) (3 : Fin 5) a = envFn a 0 := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; have hmc : (MiniExpr.var 0 : MiniExpr 5).memCost = 8 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩)
  have hS2 : MiniStateOk lib (seqMini (eIdx.compile 0) (setLocalProg 0 4)) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn a 0) vs cs 18 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) P1 12 :=
    miniStateOk_setVar (i := (4 : Fin 5)) (e := eIdx) (envOf := readEnv fp 5)
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : eIdx.safe cfg witBits s.mem (envFn a 0) := by
          dsimp only [eIdx, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          exact ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
            (Nat.pow_le_pow_right (by decide) cfg.hW5), by change a + 1 < 2 ^ cfg.W; exact ha1W⟩
        have hmc : eIdx.memCost = 14 := rfl
        have := hf1.2.2; dsimp only [memBud] at hm; exact ⟨hf1, hsafe, by omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : eIdx.eval cfg witBits s.mem (envFn a 0) = L := rfl
        rw [hev] at hfi
        have hupd : Function.update (envFn a 0) (4 : Fin 5) L = envFn a L := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; have hmc : eIdx.memCost = 14 := rfl
        exact ⟨⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩)
  let condGT : MiniExpr 5 := .bin .lt (.const 0) (.var 4)
  let decExpr : MiniExpr 5 := .bin .sub (.var 4) (.const 1)
  let ifCond : MiniExpr 5 :=
    .bin .band (.bin .lt (.var 2) (.bin .add (.var 4) (.const 1)))
      (.bin .band (.bin .shr (.var 3) (.var 4)) (.const 1))
  let elseExpr : MiniExpr 5 :=
    .bin .bxor (.var 3) (.bin .shl (.var 1) (.bin .sub (.var 4) (.var 2)))
  let Var : MiniState → ℕ := fun s => readEnv fp 5 s (4 : Fin 5)
  have hDec : ∀ idx, MiniStateOk lib (seqMini (decExpr.compile 0) (setLocalProg 0 4))
      cfg dataBits witBits
      (fun s => ∃ rem, idx < L ∧
        (List.range (idx + 1)).reverse.foldl (f2ModStep pA mA) rem = f2PolyMod a pA mA ∧
        rem < 2 ^ cap ∧
        FrameInv cfg Mut dataBits witBits fp 5 s0 (envFn rem (idx + 1)) vs cs
          (42 + (L - (idx + 1)) * 130 + 12) s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) (MidDecAt idx) 11 := fun idx =>
    miniStateOk_setVar (i := (4 : Fin 5)) (e := decExpr) (envOf := readEnv fp 5)
      (fun s ⟨rem, hidx, hfold, hrc, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : decExpr.safe cfg witBits s.mem (envFn rem (idx + 1)) := by
          dsimp only [decExpr, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_sub, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
            (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩
        have hmc : decExpr.memCost = 12 := rfl
        have hmul : (L - (idx + 1)) * 130 ≤ L * 130 :=
          Nat.mul_le_mul_right 130 (Nat.sub_le _ _)
        exact ⟨hf1, hsafe, by have := hf1.2.2; dsimp only [memBud] at hm; omega⟩)
      (fun s s' ⟨rem, hidx, hfold, hrc, hf1, hm⟩ hfi _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hfi
        have hev : decExpr.eval cfg witBits s.mem (envFn rem (idx + 1)) = idx := by
          change (idx + 1) - 1 = idx; omega
        rw [hev] at hfi
        have hupd : Function.update (envFn rem (idx + 1)) (4 : Fin 5) idx = envFn rem idx := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi; have hmc : decExpr.memCost = 12 := rfl
        exact ⟨rem, hidx, hfold, hrc, ⟨hfi.1, hfi.2.1, by have := hfi.2.2; omega⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hThen : ∀ idx, MiniStateOk lib [] cfg dataBits witBits
      (fun s => ∃ s1, MidDecAt idx s1 ∧
        ifCond.eval cfg witBits s1.mem (readEnv fp 5 s1) = 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 5 (readEnv fp 5 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + ifCond.memCost)
      (fun s => Inv s ∧ Var s < idx + 1) 0 := fun idx =>
    miniStateOk_mono
      (fun s ⟨s1, ⟨rem, hidx, hfold, hrc, hf1, hm⟩, hcz, hfs, hfr, hml⟩ => by
        have henv1 : readEnv fp 5 s1 = envFn rem idx := miniFrameOk_readEnv_eq hf1.1
        rw [henv1] at hcz hfs
        have hev : ifCond.eval cfg witBits s1.mem (envFn rem idx) =
            ((if mA < idx + 1 then 1 else 0) &&& ((rem >>> idx) &&& 1)) := rfl
        rw [hev, nat_shr_band_one] at hcz
        have hnot : ¬ (mA ≤ idx ∧ rem.testBit idx = true) := by
          intro ⟨hm1, hbt⟩
          have hlt : mA < idx + 1 := by omega
          simp [hlt, hbt] at hcz
        have hfold' : (List.range idx).reverse.foldl (f2ModStep pA mA) rem = f2PolyMod a pA mA := by
          rw [← hfold, f2PolyMod_fold_step]; simp [f2ModStep, hnot]
        have hmc : ifCond.memCost = 46 := rfl
        have hsub : L - (idx + 1) + 1 = L - idx := by omega
        have hml' : s.mem.length ≤ s0.mem.length + (42 + (L - idx) * 130) := by
          have := hf1.2.2; rw [← hsub, Nat.add_mul, Nat.one_mul]; omega
        have hvar : Var s = idx := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs]; rfl
        exact ⟨⟨rem, idx, Nat.le_of_lt hidx, hfold', hrc,
          ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr, hml'⟩, hm⟩, by omega⟩)
      (fun _ h => h) (by decide) miniStateOk_nil
  have hElse : ∀ idx, MiniStateOk lib (seqMini (elseExpr.compile 0) (setLocalProg 0 3))
      cfg dataBits witBits
      (fun s => ∃ s1, MidDecAt idx s1 ∧
        ifCond.eval cfg witBits s1.mem (readEnv fp 5 s1) ≠ 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp 5 (readEnv fp 5 s1) [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + ifCond.memCost)
      (fun s => Inv s ∧ Var s < idx + 1) 24 := fun idx =>
    miniStateOk_setVar (i := (3 : Fin 5)) (e := elseExpr) (envOf := readEnv fp 5)
      (fun s ⟨s1, ⟨rem, hidx, hfold, hrc, hf1, hm⟩, hcnz, hfs, hfr, hml⟩ => by
        have henv1 : readEnv fp 5 s1 = envFn rem idx := miniFrameOk_readEnv_eq hf1.1
        have henv : readEnv fp 5 s = envFn rem idx := (miniFrameOk_readEnv_eq hfs).trans henv1
        rw [henv]
        have hev : ifCond.eval cfg witBits s1.mem (envFn rem idx) =
            ((if mA < idx + 1 then 1 else 0) &&& ((rem >>> idx) &&& 1)) := rfl
        rw [henv1, hev, nat_shr_band_one] at hcnz
        have hmLe : mA ≤ idx := by
          by_contra hlt; have h1 : ¬ mA < idx + 1 := by omega
          simp [h1] at hcnz
        have hshLt : pA <<< (idx - mA) < 2 ^ cap := by
          rw [Nat.shiftLeft_eq]
          calc pA * 2 ^ (idx - mA) < 2 ^ (mA + 1) * 2 ^ (idx - mA) :=
                Nat.mul_lt_mul_of_pos_right hpHi (Nat.two_pow_pos _)
            _ = 2 ^ (idx + 1) := by rw [← pow_add]; congr 1; omega
            _ ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) (by omega)
        have hsafe : elseExpr.safe cfg witBits s.mem (envFn rem idx) := by
          dsimp only [elseExpr, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          exact ⟨isMiniBinOp_bxor, trivial,
            ⟨isMiniBinOp_shl, trivial, ⟨isMiniBinOp_sub, trivial, trivial, trivial⟩,
              Or.inr (by change pA <<< (idx - mA) < 2 ^ cfg.W; exact lt_trans hshLt hpowCapW)⟩,
            trivial⟩
        have hmc1 : ifCond.memCost = 46 := rfl
        have hmc2 : elseExpr.memCost = 38 := rfl
        have hmul : (L - (idx + 1)) * 130 + 130 ≤ L * 130 := by
          have : L - (idx + 1) + 1 ≤ L := by omega
          calc (L - (idx + 1)) * 130 + 130 = (L - (idx + 1) + 1) * 130 := by omega
            _ ≤ L * 130 := Nat.mul_le_mul_right 130 this
        have hfAll : FrameInv cfg Mut dataBits witBits fp 5 s0 (readEnv fp 5 s) vs cs
            (42 + (L - (idx + 1)) * 130 + 80) s :=
          ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
            memFrame_false_to_frameMut hf1.2.1 hfr, by have := hf1.2.2; omega⟩
        rw [henv] at hfAll
        exact ⟨hfAll, hsafe, by have := hfAll.2.2; dsimp only [memBud] at hm; omega⟩)
      (fun s s' ⟨s1, ⟨rem, hidx, hfold, hrc, hf1, hm⟩, hcnz, hfs, hfr, hml⟩ hfi _ => by
        have henv1 : readEnv fp 5 s1 = envFn rem idx := miniFrameOk_readEnv_eq hf1.1
        have henv : readEnv fp 5 s = envFn rem idx := (miniFrameOk_readEnv_eq hfs).trans henv1
        rw [henv] at hfi
        have hev : ifCond.eval cfg witBits s1.mem (envFn rem idx) =
            ((if mA < idx + 1 then 1 else 0) &&& ((rem >>> idx) &&& 1)) := rfl
        rw [henv1, hev, nat_shr_band_one] at hcnz
        have hcond : mA ≤ idx ∧ rem.testBit idx = true := by
          by_cases hm1 : mA < idx + 1 <;> by_cases hbt : rem.testBit idx <;>
            simp [hm1, hbt] at hcnz
          exact ⟨by omega, hbt⟩
        let rem' := rem ^^^ (pA <<< (idx - mA))
        have hevE : elseExpr.eval cfg witBits s.mem (envFn rem idx) = rem' := rfl
        rw [hevE] at hfi
        have hupd : Function.update (envFn rem idx) (3 : Fin 5) rem' = envFn rem' idx := by
          funext j; fin_cases j <;> rfl
        rw [hupd] at hfi
        have hfold' :
            (List.range idx).reverse.foldl (f2ModStep pA mA) rem' = f2PolyMod a pA mA := by
          rw [← hfold, f2PolyMod_fold_step]; simp [f2ModStep, hcond, rem']
        have hrc' : rem' < 2 ^ cap := by
          have := f2PolyMod_lt_step hpHi hrc hcond.1 (by omega : idx < cap)
          simpa [f2ModStep, hcond, rem'] using this
        have hmc2 : elseExpr.memCost = 38 := rfl
        have hsub : L - (idx + 1) + 1 = L - idx := by omega
        have hml' : s'.mem.length ≤ s0.mem.length + (42 + (L - idx) * 130) := by
          have := hfi.2.2; rw [← hsub, Nat.add_mul, Nat.one_mul]; omega
        have hvar : Var s' = idx := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
        exact ⟨⟨rem', idx, Nat.le_of_lt hidx, hfold', hrc',
          ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩, by omega⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hIfBody : ∀ idx, MiniStateOk lib
      (seqMini (ifCond.compile 0) (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3))))
      cfg dataBits witBits (MidDecAt idx) (fun s => Inv s ∧ Var s < idx + 1) 49 := fun idx =>
    miniStateOk_ifExpr (readEnv fp 5) ifCond vs cs
      (fun s ⟨rem, hidx, hfold, hrc, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hidx1W : idx + 1 < 2 ^ cfg.W :=
          lt_of_le_of_lt (by omega : idx + 1 ≤ L)
            (lt_of_le_of_lt hLCa (lt_trans hcaW (Nat.lt_pow_self (by decide : 1 < 2))))
        have hsafe : ifCond.safe cfg witBits s.mem (envFn rem idx) := by
          dsimp only [ifCond, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
          exact ⟨isMiniBinOp_band,
            ⟨isMiniBinOp_lt, trivial, ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le
              (by decide : 1 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) cfg.hW5),
              by change idx + 1 < 2 ^ cfg.W; exact hidx1W⟩, trivial⟩,
            ⟨isMiniBinOp_band, ⟨isMiniBinOp_shr, trivial, trivial, trivial⟩,
              Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
                (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩,
            trivial⟩
        have hmc : ifCond.memCost = 46 := rfl
        have hmul : (L - (idx + 1)) * 130 + 130 ≤ L * 130 := by
          have : L - (idx + 1) + 1 ≤ L := by omega
          calc (L - (idx + 1)) * 130 + 130 = (L - (idx + 1) + 1) * 130 := by omega
            _ ≤ L * 130 := Nat.mul_le_mul_right 130 this
        exact ⟨hf1.1, hsafe, by have := hf1.2.2; dsimp only [memBud] at hm; omega⟩)
      (hThen idx) (hElse idx)
      (fun s hs => by
        rcases hs with ⟨⟨_, idx', hidx', _, _, hf1, hm⟩, _⟩
        have := hf1.2.2
        have hmul : (L - idx') * 130 ≤ L * 130 := Nat.mul_le_mul_right 130 (by omega)
        exact ⟨hf1.1.1.hLen, by dsimp only [memBud] at hm; omega⟩)
      (fun s p ⟨⟨rem, idx', hle, hf, hrc, hf1, hm⟩, hv⟩ => by
        have hvp : Var { s with pc := p } = Var s := rfl
        exact ⟨⟨rem, idx', hle, hf, hrc, frameInv_with_pc p hf1, hm⟩, by rw [hvp]; exact hv⟩)
    |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
  have hBody : MiniExecBlockOk lib
      (seqMini (seqMini (decExpr.compile 0) (setLocalProg 0 4))
        (seqMini (ifCond.compile 0)
          (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3)))))
      cfg dataBits witBits BodyPre (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 60) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨rem0, idx0, h0, h1, h2, hf0, hm0⟩ hc0
    have hvar0 : Var ms' = idx0 + 1 := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf0.1]; rfl
    exact (miniStateOk_seq (hDec idx0) (hIfBody idx0))
      he' hc' hrel' hlen' hpc' ⟨rem0, h0, h1, h2, hf0, hm0⟩ fun s2 hpc2 ⟨hi2, hv2⟩ =>
        hc0 s2 hpc2 ⟨hi2, by rw [hvar0]; exact hv2⟩
  have hWhile : MiniExecBlockOk lib
      (whileMini (condGT.compile 0)
        (seqMini (seqMini (decExpr.compile 0) (setLocalProg 0 4))
          (seqMini (ifCond.compile 0)
            (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3))))))
      cfg dataBits witBits Inv (fun _ s' => LoopPost s')
      (fun s => (Var s + 1) * (condGT.timeCost + 60 + 2)) :=
    miniStateOk_whileExpr Inv BodyPre LoopPost Var (readEnv fp 5) condGT 60 vs cs
      (fun s ⟨rem, idx, hidx, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : condGT.safe cfg witBits s.mem (envFn rem idx) := by
          dsimp only [condGT, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_lt, Nat.two_pow_pos _, trivial, trivial⟩
        have hmc : condGT.memCost = 12 := rfl
        have hmul : (L - idx) * 130 ≤ L * 130 := Nat.mul_le_mul_right 130 (by omega)
        exact ⟨hf1.1, hsafe, by have := hf1.2.2; dsimp only [memBud] at hm; omega⟩)
      hBody
      (fun s s1 ⟨rem, idx, hidx, hfold, _, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hidx0 : idx = 0 := by
          change (if 0 < idx then 1 else 0) = 0 at hcz
          by_contra h; have : 0 < idx := by omega
          simp [this] at hcz
        subst hidx0
        have hremEq : rem = f2PolyMod a pA mA := by simpa using hfold
        have hmc : condGT.memCost = 12 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (42 + L * 130 + 12) := by
          have := hf1.2.2; simp at this; omega
        rw [miniFrameOk_readEnv_eq hf1.1, hremEq] at hf1'
        exact ⟨⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨rem, idx, hidx, hfold, hrc, hf1, hm⟩ hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hpos : 0 < idx := by
          change ¬ (if 0 < idx then 1 else 0) = 0 at hcnz
          by_contra h; have : idx = 0 := by omega
          subst this; simp at hcnz
        obtain ⟨idx', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : idx ≠ 0)
        have hmc : condGT.memCost = 12 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + (42 + (L - (idx' + 1)) * 130 + 12) := by
          have := hf1.2.2; omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : Var s1 = idx' + 1 := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : Var s = idx' + 1 := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨rem, idx', by omega, hfold, hrc,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩, by omega⟩)
      (fun _ s' _ hs => by
        rcases hs with ⟨_, idx, hidx, _, _, hf1, hm⟩
        have := hf1.2.2
        have hmul : (L - idx) * 130 ≤ L * 130 := Nat.mul_le_mul_right 130 (by omega)
        exact ⟨hf1.1.1.hLen, by dsimp only [memBud] at hm; omega⟩)
      (fun s p ⟨rem, idx, hidx, hf, hrc, hf1, hm⟩ =>
        ⟨rem, idx, hidx, hf, hrc, frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨rem, idx, hidx, hf, hrc, hf1, hm⟩ =>
        ⟨rem, idx, hidx, hf, hrc, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨hf1, hm⟩ => ⟨frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨_, idx, _, _, _, hf1, _⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; change 0 < idx + 1; omega)
  have hWhileState : MiniStateOk lib
      (whileMini (condGT.compile 0)
        (seqMini (seqMini (decExpr.compile 0) (setLocalProg 0 4))
          (seqMini (ifCond.compile 0)
            (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3))))))
      cfg dataBits witBits P1 LoopPost ((L + 1) * 68) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => ⟨a, L, le_rfl, rfl, haCap, by simpa using hf1, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : Var s = L := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have htc : condGT.timeCost = 6 := rfl
        rw [hvar, htc])
      hWhile
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost OutPost 6 :=
    miniStateOk_returnExpr (e := (.var 3 : MiniExpr 5)) (envOf := readEnv fp 5)
      (args := [a, pA, mA]) (PostMem := PostMem) hMutB
      (fun s ⟨hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hmV : (MiniExpr.var 3 : MiniExpr 5).memCost = 8 := rfl
        have := hf1.2.2; dsimp only [memBud] at hm
        exact ⟨⟨hf1.1, hf1.2.1, by omega⟩, trivial, by omega⟩)
      (fun s s' ⟨hf1, hm⟩ hfr hml => by
        rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨a, pA, mA, rfl, rfl⟩)
  have hSeq : MiniStateOk lib
      (seqMini (seqMini ((MiniExpr.var 0 : MiniExpr 5).compile 0) (setLocalProg 0 3))
        (seqMini (seqMini (eIdx.compile 0) (setLocalProg 0 4))
          (seqMini
            (whileMini (condGT.compile 0)
              (seqMini (seqMini (decExpr.compile 0) (setLocalProg 0 4))
                (seqMini (ifCond.compile 0)
                  (ifJzMini [] (seqMini (elseExpr.compile 0) (setLocalProg 0 3))))))
            (seqMini ((MiniExpr.var 3 : MiniExpr 5).compile 0) freeFrameProg))))
      cfg dataBits witBits P0 OutPost (9 + (12 + ((L + 1) * 68 + 6))) :=
    miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hWhileState hRet))
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 5 s0
      (fun j : Fin 5 => ([a, pA, mA] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [a, pA, mA] ∧ s.mem.length + memBud ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 5) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [a, pA, mA] s'.mem res
  exact miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := 28 + (L + 1) * 70)
    (fun s ⟨hf, _, hm⟩ => ⟨by rw [henv0] at hf; exact hf, by
      have hlen0 := hf.2.1.1; dsimp only [memBud] at hm ⊢; exact by omega⟩)
    (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr, hml, hp⟩)
    (by dsimp only [L]; omega)
    hSeq hext hc hrel hlen hpc
    ⟨hfi, ⟨a, pA, mA, ca, rfl, hpLo, hpHi, haCa, ha1W, hcaW, hm1W⟩, hmm⟩ hcont

/-! ### 8. `f2PolyGcd (a, b, fuel)` -/

private theorem list3_eq_inj {a b c a' b' c' : ℕ} (h : [a, b, c] = [a', b', c']) :
    a = a' ∧ b = b' ∧ c = c' := by
  injection h with ha hr; injection hr with hb hr2; injection hr2 with hc; exact ⟨ha, hb, hc⟩

private theorem shift_cap_le (sLen X Y cap a b c : ℕ) (hs : sLen ≤ X + (Y + cap * 130 + a))
    (h : a + b + c ≤ 360) :
    sLen + b + c ≤ X + (Y + (cap * 130 + 360)) := by omega

private theorem shift_cap_eq (sLen X Y cap a b c d : ℕ)
    (hs : sLen ≤ X + (Y + cap * 130 + a) + b + c) (h : a + b + c = d) :
    sLen ≤ X + (Y + cap * 130 + d) := by omega

private theorem shift_cap_succ (sLen s0Len f0 f stepMem cap a b c : ℕ)
    (hs : sLen ≤ s0Len + ((f0 - f) * stepMem + cap * 130 + a) + b + c)
    (hsub : f0 - f + 1 = f0 - (f - 1))
    (hstep : stepMem = cap * 130 + 360) (h : a + b + c ≤ 360) :
    sLen ≤ s0Len + (f0 - (f - 1)) * stepMem := by
  rw [← hsub, Nat.succ_mul]
  calc sLen ≤ s0Len + ((f0 - f) * stepMem + cap * 130 + a) + b + c := hs
    _ ≤ s0Len + ((f0 - f) * stepMem + stepMem) := by rw [hstep]; omega

private theorem bud_le (sLen s0Len Y d memBud : ℕ) (hs : sLen ≤ s0Len + Y)
    (hm : s0Len + memBud ≤ d) (hbm : memBud = Y + 80) (k : ℕ) (hk : k ≤ 80) :
    sLen + k ≤ d := by
  rw [hbm] at hm; omega

private theorem bud_le_26 (sLen s0Len Y d memBud : ℕ) (hs : sLen ≤ s0Len + (Y + 26))
    (hm : s0Len + memBud ≤ d) (hbm : memBud = Y + 80) (k : ℕ) (hk : 26 + k ≤ 80) :
    sLen + k ≤ d := by
  rw [hbm] at hm; omega

private theorem bud_le_ret (sLen s0Len Y memBud c : ℕ)
    (h : sLen ≤ s0Len + (Y + 26) + c + 4) (hc : c = 8) (hbm : memBud = Y + 80) :
    sLen ≤ s0Len + memBud := by
  subst hc; rw [hbm]; omega

/-- Euclidean `gcd` over `F_2[X]` with explicit `fuel`.
Locals (`K = 6`): `0: a`, `1: b`, `2: fuel`, `3: db`, `4: degB`, `5: rem`. -/
def f2PolyGcdCode (modOff : ℕ) : List MiniInstr :=
  let cond : MiniExpr 6 :=
    .bin .band (.bin .lt (.const 0) (.var 2)) (.bin .lt (.const 0) (.var 1))
  let dbExpr : MiniExpr 6 := .clog2 (.bin .add (.var 1) (.const 1))
  let ifCond : MiniExpr 6 := .bin .lt (.var 1) (.bin .shl (.const 1) (.var 3))
  let body : List MiniInstr :=
    seqMini (seqMini (dbExpr.compile 0) (setLocalProg 0 3))
      (seqMini
        (seqMini (ifCond.compile 0)
          (ifJzMini
            (seqMini ((MiniExpr.var 3 : MiniExpr 6).compile 0) (setLocalProg 0 4))
            (seqMini ((MiniExpr.bin .sub (.var 3) (.const 1) : MiniExpr 6).compile 0)
              (setLocalProg 0 4))))
        (seqMini
          (seqMini (compileArgs 0 [(.var 0 : MiniExpr 6), .var 1, .var 4])
            (seqMini [⟨.call, modOff⟩] (setLocalProg 0 5)))
          (seqMini (seqMini ((MiniExpr.var 1 : MiniExpr 6).compile 0) (setLocalProg 0 0))
            (seqMini (seqMini ((MiniExpr.var 5 : MiniExpr 6).compile 0) (setLocalProg 0 1))
              (seqMini
                ((MiniExpr.bin .sub (.var 2) (.const 1) : MiniExpr 6).compile 0)
                (setLocalProg 0 2))))))
  seqMini (allocFrameProg 3 6)
    (seqMini (whileMini (cond.compile 0) body)
      (seqMini ((MiniExpr.var 0 : MiniExpr 6).compile 0) freeFrameProg))

theorem f2PolyGcd_execOk {lib : List MiniInstr} {modOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hMod : MiniSubSpec f2PolyModCode lib modOff cfg dataBits witBits
      (fun _ args => ∃ a p m ca, args = [a, p, m] ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧ a < 2 ^ ca ∧
        a + 1 < 2 ^ cfg.W ∧ ca < cfg.W ∧ m + 1 < cfg.W)
      (fun _ args _ res => ∃ a p m, args = [a, p, m] ∧ res = [f2PolyMod a p m])
      (fun args => 5 + 4 + 14 * 3 + (Nat.clog 2 (args.getD 0 0 + 1) * 130 + 80))
      (fun args => 2 + 6 * 3 + (28 + (args.getD 0 0 |> fun a => (Nat.clog 2 (a + 1) + 1) * 70)))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (f2PolyGcdCode modOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          (∃ a b fuel, args = [a, b, fuel] ∧ Nat.clog 2 (max a b + 1) + 1 < cfg.W) ∧
          s.mem.length +
            (6 + 4 + 14 * 3 + (args.getD 2 0 *
              (Nat.clog 2 (max (args.getD 0 0) (args.getD 1 0) + 1) * 130 + 360) + 80)) + 4 ≤
            cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length +
            (6 + 4 + 14 * 3 + (args.getD 2 0 *
              (Nat.clog 2 (max (args.getD 0 0) (args.getD 1 0) + 1) * 130 + 360) + 80)) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          (∃ a b fuel, args = [a, b, fuel] ∧ res = [f2PolyGcd a b fuel]))
        (fun _ => 2 + 6 * 3 + (16 + (args.getD 2 0 + 1) *
          (165 + (Nat.clog 2 (max (args.getD 0 0) (args.getD 1 0) + 1) + 1) * 70))) := by
  let PreMem : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ a b fuel, args = [a, b, fuel] ∧ Nat.clog 2 (max a b + 1) + 1 < cfg.W
  let PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ a b fuel, args = [a, b, fuel] ∧ res = [f2PolyGcd a b fuel]
  let memFn : List ℕ → ℕ := fun args =>
    args.getD 2 0 * (Nat.clog 2 (max (args.getD 0 0) (args.getD 1 0) + 1) * 130 + 360) + 80
  let timeFn : List ℕ → ℕ := fun args =>
    16 + (args.getD 2 0 + 1) *
      (165 + (Nat.clog 2 (max (args.getD 0 0) (args.getD 1 0) + 1) + 1) * 70)
  refine miniExecBlockOk_frameSubBody (lib := lib) (nArgs := 3) (K := 6)
    memFn timeFn (PreMem := PreMem) (PostMem := PostMem)
    (by decide) (fun _ _ ⟨_, _, _, h, _⟩ => by rw [h]; rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hfi, hpre, hmm⟩ hcont
  rcases hpre with ⟨a0, b0, fuel0, hargs, hcapW⟩
  subst hargs
  let cap := Nat.clog 2 (max a0 b0 + 1)
  have hmaxPow : max a0 b0 + 1 ≤ 2 ^ cap := Nat.le_pow_clog (by decide) _
  have ha0Cap : a0 < 2 ^ cap := lt_of_le_of_lt (le_max_left _ _) hmaxPow
  have hb0Cap : b0 < 2 ^ cap := lt_of_le_of_lt (le_max_right _ _) hmaxPow
  have hpowCapW : 2 ^ cap < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpowCap1W : 2 ^ (cap + 1) < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) hcapW
  have hcapLtW : cap < cfg.W := by omega
  let stepMem := cap * 130 + 360
  let memBud := fuel0 * stepMem + 80
  have hmemBudEq : memFn [a0, b0, fuel0] = memBud := rfl
  let stepTime := 165 + (cap + 1) * 70
  have htimeEq : timeFn [a0, b0, fuel0] = 16 + (fuel0 + 1) * stepTime := rfl
  let envFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Fin 6 → ℕ := fun a b fuel db degB rem j =>
    match j.1 with | 0 => a | 1 => b | 2 => fuel | 3 => db | 4 => degB | _ => rem
  have henv0 : (fun j : Fin 6 => ([a0, b0, fuel0] : List ℕ).getD j.1 0) =
      envFn a0 b0 fuel0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  let Inv : MiniState → Prop := fun s =>
    ∃ a b fuel db degB rem, fuel ≤ fuel0 ∧ a < 2 ^ cap ∧ b < 2 ^ cap ∧
      f2PolyGcd a b fuel = f2PolyGcd a0 b0 fuel0 ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn a b fuel db degB rem) vs cs
        ((fuel0 - fuel) * stepMem) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let BodyPreAt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → MiniState → Prop :=
    fun a b fuel db degB rem s =>
      0 < fuel ∧ 0 < b ∧ fuel ≤ fuel0 ∧ a < 2 ^ cap ∧ b < 2 ^ cap ∧
      f2PolyGcd a b fuel = f2PolyGcd a0 b0 fuel0 ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn a b fuel db degB rem) vs cs
        ((fuel0 - fuel) * stepMem + 26) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let BodyPre : MiniState → Prop := fun s =>
    ∃ a b fuel db degB rem, BodyPreAt a b fuel db degB rem s
  let MidDbAt : ℕ → ℕ → ℕ → ℕ → ℕ → MiniState → Prop := fun a b fuel degB rem s =>
    0 < fuel ∧ 0 < b ∧ fuel ≤ fuel0 ∧ a < 2 ^ cap ∧ b < 2 ^ cap ∧
    f2PolyGcd a b fuel = f2PolyGcd a0 b0 fuel0 ∧
    FrameInv cfg Mut dataBits witBits fp 6 s0
      (envFn a b fuel (Nat.clog 2 (b + 1)) degB rem) vs cs
      ((fuel0 - fuel) * stepMem + 50) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let MidDegAt : ℕ → ℕ → ℕ → ℕ → MiniState → Prop := fun a b fuel rem s =>
    let db := Nat.clog 2 (b + 1)
    0 < fuel ∧ 0 < b ∧ fuel ≤ fuel0 ∧ a < 2 ^ cap ∧ b < 2 ^ cap ∧ 1 ≤ db ∧ db ≤ cap ∧
    f2PolyGcd a b fuel = f2PolyGcd a0 b0 fuel0 ∧
    FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn a b fuel db (db - 1) rem) vs cs
      ((fuel0 - fuel) * stepMem + 94) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let MidModAt : ℕ → ℕ → ℕ → MiniState → Prop := fun a b fuel s =>
    let db := Nat.clog 2 (b + 1)
    let rem := f2PolyMod a b (db - 1)
    0 < fuel ∧ 0 < b ∧ fuel ≤ fuel0 ∧ a < 2 ^ cap ∧ b < 2 ^ cap ∧ rem < 2 ^ cap ∧
    f2PolyGcd b rem (fuel - 1) = f2PolyGcd a0 b0 fuel0 ∧
    FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn a b fuel db (db - 1) rem) vs cs
      ((fuel0 - fuel) * stepMem + cap * 130 + 261) s ∧
    s0.mem.length + memBud ≤ cfg.maxMem
  let LoopPost : MiniState → Prop := fun s =>
    ∃ b fuel db degB rem, fuel ≤ fuel0 ∧
      FrameInv cfg Mut dataBits witBits fp 6 s0
        (envFn (f2PolyGcd a0 b0 fuel0) b fuel db degB rem) vs cs
        (fuel0 * stepMem + 26) s ∧
      s0.mem.length + memBud ≤ cfg.maxMem
  let OutPost : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 6) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [a0, b0, fuel0] s'.mem res
  let cond : MiniExpr 6 :=
    .bin .band (.bin .lt (.const 0) (.var 2)) (.bin .lt (.const 0) (.var 1))
  let dbExpr : MiniExpr 6 := .clog2 (.bin .add (.var 1) (.const 1))
  let ifCond : MiniExpr 6 := .bin .lt (.var 1) (.bin .shl (.const 1) (.var 3))
  let body : List MiniInstr :=
    seqMini (seqMini (dbExpr.compile 0) (setLocalProg 0 3))
      (seqMini
        (seqMini (ifCond.compile 0)
          (ifJzMini
            (seqMini ((MiniExpr.var 3 : MiniExpr 6).compile 0) (setLocalProg 0 4))
            (seqMini ((MiniExpr.bin .sub (.var 3) (.const 1) : MiniExpr 6).compile 0)
              (setLocalProg 0 4))))
        (seqMini
          (seqMini (compileArgs 0 [(.var 0 : MiniExpr 6), .var 1, .var 4])
            (seqMini [⟨.call, modOff⟩] (setLocalProg 0 5)))
          (seqMini (seqMini ((MiniExpr.var 1 : MiniExpr 6).compile 0) (setLocalProg 0 0))
            (seqMini (seqMini ((MiniExpr.var 5 : MiniExpr 6).compile 0) (setLocalProg 0 1))
              (seqMini
                ((MiniExpr.bin .sub (.var 2) (.const 1) : MiniExpr 6).compile 0)
                (setLocalProg 0 2))))))
  let Var : MiniState → ℕ := fun s => readEnv fp 6 s (2 : Fin 6)
  have hBody : MiniExecBlockOk lib body cfg dataBits witBits
      BodyPre (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => 147 + (cap + 1) * 70) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
      ⟨a, bV, fuel, db0, degB0, rem0, hfPos, hbPos, hfLe, haCap, hbCap, hgcd, hf0, hm0⟩ hc0
    have hvar0 : Var ms' = fuel := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf0.1]; rfl
    have hstepMul : (fuel0 - fuel) * stepMem + stepMem ≤ fuel0 * stepMem := by
      have : fuel0 - fuel + 1 ≤ fuel0 := by omega
      calc (fuel0 - fuel) * stepMem + stepMem
          = (fuel0 - fuel + 1) * stepMem := (Nat.succ_mul _ _).symm
        _ ≤ fuel0 * stepMem := Nat.mul_le_mul_right stepMem this
    have hBudget : ∀ (s : MiniState) (d1 d2 : ℕ),
        s.mem.length ≤ s0.mem.length + ((fuel0 - fuel) * stepMem + d1) →
        s0.mem.length + memBud ≤ cfg.maxMem →
        d1 + d2 ≤ 360 →
        s.mem.length + d2 ≤ cfg.maxMem := fun s d1 d2 hs hm hdd => by
      have h360 : d1 + d2 ≤ stepMem := le_trans hdd (Nat.le_add_left 360 _)
      calc s.mem.length + d2
          ≤ s0.mem.length + ((fuel0 - fuel) * stepMem + d1) + d2 := Nat.add_le_add_right hs d2
        _ = s0.mem.length + ((fuel0 - fuel) * stepMem + (d1 + d2)) := by
            rw [Nat.add_assoc, Nat.add_assoc]
        _ ≤ s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) :=
            Nat.add_le_add_left (Nat.add_le_add_left h360 _) _
        _ ≤ s0.mem.length + (fuel0 * stepMem) := Nat.add_le_add_left hstepMul _
        _ ≤ s0.mem.length + memBud :=
            Nat.add_le_add_left (Nat.le_add_right (fuel0 * stepMem) 80) _
        _ ≤ cfg.maxMem := hm
    have hDb : MiniStateOk lib (seqMini (dbExpr.compile 0) (setLocalProg 0 3)) cfg dataBits witBits
        (BodyPreAt a bV fuel db0 degB0 rem0) (MidDbAt a bV fuel degB0 rem0) 12 :=
      miniStateOk_setVar (i := (3 : Fin 6)) (e := dbExpr) (envOf := readEnv fp 6)
        (fun s ⟨hfP, hbP, hfL, haC, hbC, hgc, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hb1W : bV + 1 < 2 ^ cfg.W := lt_of_le_of_lt hbC hpowCapW
          have hsafe : dbExpr.safe cfg witBits s.mem (envFn a bV fuel db0 degB0 rem0) := by
            dsimp only [dbExpr, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
            exact ⟨isMiniBinOp_add, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
              (Nat.pow_le_pow_right (by decide) cfg.hW5), by change bV + 1 < 2 ^ cfg.W; exact hb1W⟩
          have hmc : dbExpr.memCost = 14 := rfl
          exact ⟨hf1, hsafe, hBudget s 26 (dbExpr.memCost + 14) hf1.2.2 hm (by omega)⟩)
        (fun s s' ⟨hfP, hbP, hfL, haC, hbC, hgc, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : dbExpr.eval cfg witBits s.mem (envFn a bV fuel db0 degB0 rem0) =
              Nat.clog 2 (bV + 1) := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn a bV fuel db0 degB0 rem0) (3 : Fin 6)
              (Nat.clog 2 (bV + 1)) = envFn a bV fuel (Nat.clog 2 (bV + 1)) degB0 rem0 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : dbExpr.memCost = 14 := rfl
          have hml' : s'.mem.length ≤ s0.mem.length + ((fuel0 - fuel) * stepMem + 50) := by
            have h1 := hfi.2.2; rw [hmc] at h1; exact h1
          exact ⟨hfP, hbP, hfL, haC, hbC, hgc, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    let db := Nat.clog 2 (bV + 1)
    have hdbPos : 1 ≤ db := Nat.clog_pos (by decide) (by omega)
    have hdbCap : db ≤ cap := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
    have hbLtDb : bV < 2 ^ db :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self bV) (Nat.le_pow_clog (by decide) _)
    have hThen : MiniStateOk lib
        (seqMini ((MiniExpr.var 3 : MiniExpr 6).compile 0) (setLocalProg 0 4)) cfg dataBits witBits
        (fun s => ∃ s1, MidDbAt a bV fuel degB0 rem0 s1 ∧
          ifCond.eval cfg witBits s1.mem (readEnv fp 6 s1) = 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + ifCond.memCost)
        (MidDegAt a bV fuel rem0) 11 :=
      fun {c2} _ _ _ _ _ _ _ _ _ ⟨s1, ⟨_, _, _, _, _, _, hf1, _⟩, hcz, _, _, _⟩ _ => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hev : ifCond.eval cfg witBits s1.mem (envFn a bV fuel db degB0 rem0) =
            if bV < 1 <<< db then 1 else 0 := rfl
        rw [hev, Nat.shiftLeft_eq, Nat.one_mul] at hcz
        simp [hbLtDb] at hcz
    have hElse : MiniStateOk lib
        (seqMini ((MiniExpr.bin .sub (.var 3) (.const 1) : MiniExpr 6).compile 0)
          (setLocalProg 0 4)) cfg dataBits witBits
        (fun s => ∃ s1, MidDbAt a bV fuel degB0 rem0 s1 ∧
          ifCond.eval cfg witBits s1.mem (readEnv fp 6 s1) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 6 (readEnv fp 6 s1) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) s1 s ∧ s.mem.length ≤ s1.mem.length + ifCond.memCost)
        (MidDegAt a bV fuel rem0) 11 :=
      miniStateOk_setVar (i := (4 : Fin 6)) (e := (.bin .sub (.var 3) (.const 1) : MiniExpr 6))
        (envOf := readEnv fp 6)
        (fun s ⟨s1, ⟨_, _, _, _, _, _, hf1, hm⟩, _, hfs, hfr, hml⟩ => by
          have henv1 : readEnv fp 6 s1 = envFn a bV fuel db degB0 rem0 :=
            miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 6 s = envFn a bV fuel db degB0 rem0 :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv]
          have hsafe : (MiniExpr.bin .sub (.var 3) (.const 1) : MiniExpr 6).safe cfg witBits s.mem
              (envFn a bV fuel db degB0 rem0) := by
            dsimp only [MiniExpr.safe, MiniBinSafe]
            exact ⟨isMiniBinOp_sub, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
              (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩
          have hmc1 : ifCond.memCost = 22 := rfl
          have hmc2 : (MiniExpr.bin .sub (.var 3) (.const 1) : MiniExpr 6).memCost = 12 := rfl
          have hfAll : FrameInv cfg Mut dataBits witBits fp 6 s0 (readEnv fp 6 s) vs cs
              ((fuel0 - fuel) * stepMem + 72) s := by
            refine ⟨by rw [miniFrameOk_readEnv_eq hfs]; exact hfs,
              memFrame_false_to_frameMut hf1.2.1 hfr, ?_⟩
            rw [hmc1] at hml
            have h2 := le_trans hml (Nat.add_le_add_right hf1.2.2 22)
            rw [Nat.add_assoc, Nat.add_assoc] at h2
            exact h2
          rw [henv] at hfAll
          exact ⟨hfAll, hsafe, hBudget s 72 (14 + 12) hfAll.2.2 hm (by omega)⟩)
        (fun s s' ⟨s1, ⟨_, _, _, _, _, _, hf1, hm⟩, _, hfs, hfr, hml⟩ hfi _ => by
          have henv1 : readEnv fp 6 s1 = envFn a bV fuel db degB0 rem0 :=
            miniFrameOk_readEnv_eq hf1.1
          have henv : readEnv fp 6 s = envFn a bV fuel db degB0 rem0 :=
            (miniFrameOk_readEnv_eq hfs).trans henv1
          rw [henv] at hfi
          have hev : (MiniExpr.bin .sub (.var 3) (.const 1) : MiniExpr 6).eval cfg witBits s.mem
              (envFn a bV fuel db degB0 rem0) = db - 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn a bV fuel db degB0 rem0) (4 : Fin 6) (db - 1) =
              envFn a bV fuel db (db - 1) rem0 := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc2 : (MiniExpr.bin .sub (.var 3) (.const 1) : MiniExpr 6).memCost = 12 := rfl
          have hml' : s'.mem.length ≤ s0.mem.length + ((fuel0 - fuel) * stepMem + 94) := by
            have h1 := hfi.2.2; rw [hmc2] at h1; exact h1
          exact ⟨hfPos, hbPos, hfLe, haCap, hbCap, hdbPos, hdbCap, hgcd,
            ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hIf : MiniStateOk lib
        (seqMini (ifCond.compile 0)
          (ifJzMini
            (seqMini ((MiniExpr.var 3 : MiniExpr 6).compile 0) (setLocalProg 0 4))
            (seqMini ((MiniExpr.bin .sub (.var 3) (.const 1) : MiniExpr 6).compile 0)
              (setLocalProg 0 4))))
        cfg dataBits witBits (MidDbAt a bV fuel degB0 rem0) (MidDegAt a bV fuel rem0) 24 :=
      miniStateOk_ifExpr (readEnv fp 6) ifCond vs cs
        (fun s ⟨_, _, _, _, _, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hshW : 1 <<< db < 2 ^ cfg.W := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
            exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hdbCap) hpowCapW
          have hsafe : ifCond.safe cfg witBits s.mem (envFn a bV fuel db degB0 rem0) := by
            dsimp only [ifCond, MiniExpr.safe, MiniBinSafe, MiniExpr.eval]
            exact ⟨isMiniBinOp_lt, trivial, ⟨isMiniBinOp_shl, Nat.lt_of_lt_of_le
              (by decide : 1 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial,
              Or.inr (by change 1 <<< db < 2 ^ cfg.W; exact hshW)⟩, trivial⟩
          have hmc : ifCond.memCost = 22 := rfl
          exact ⟨hf1.1, hsafe, hBudget s 50 (ifCond.memCost + 12) hf1.2.2 hm (by omega)⟩)
        hThen hElse
        (fun s ⟨_, _, _, _, _, _, _, _, hf1, hm⟩ =>
          ⟨hf1.1.1.hLen, hBudget s 94 4 hf1.2.2 hm (by omega)⟩)
        (fun s p ⟨h1, h2, h3, h4, h5, h6, h7, h8, hf1, hm⟩ =>
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, frameInv_with_pc p hf1, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hCall : MiniStateOk lib
        (seqMini (compileArgs 0 [(.var 0 : MiniExpr 6), .var 1, .var 4])
          (seqMini [⟨.call, modOff⟩] (setLocalProg 0 5)))
        cfg dataBits witBits (MidDegAt a bV fuel rem0) (MidModAt a bV fuel)
        (67 + (cap + 1) * 70) :=
      miniStateOk_callSet hMod
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, h⟩ => by rw [h]; rfl)
        (i := (5 : Fin 6)) (argEs := [(.var 0 : MiniExpr 6), .var 1, .var 4])
        (envOf := readEnv fp 6)
        (maxExtra := 51 + (cap * 130 + 80)) (maxTime := 20 + (28 + (cap + 1) * 70))
        (fun s ⟨_, _, _, _, _, hdb1, hdbC, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hargsEv : evalArgs cfg witBits s.mem (envFn a bV fuel db (db - 1) rem0)
              [(.var 0 : MiniExpr 6), .var 1, .var 4] = [a, bV, db - 1] := rfl
          have has : argsSafe cfg witBits s.mem (envFn a bV fuel db (db - 1) rem0)
              [(.var 0 : MiniExpr 6), .var 1, .var 4] :=
            ⟨trivial, trivial, trivial, trivial⟩
          have hbDegLo : 2 ^ (db - 1) ≤ bV := by
            have hlt : 2 ^ (db - 1) < bV + 1 :=
              (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : db - 1 < db)
            omega
          have hbDegHi : bV < 2 ^ (db - 1 + 1) := by
            rw [show db - 1 + 1 = db by omega]; exact hbLtDb
          have hlogA : Nat.clog 2 (a + 1) ≤ cap :=
            (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
          have hmulEx : Nat.clog 2 (a + 1) * 130 ≤ cap * 130 := Nat.mul_le_mul_right 130 hlogA
          have hmulTm : (Nat.clog 2 (a + 1) + 1) * 70 ≤ (cap + 1) * 70 :=
            Nat.mul_le_mul_right 70 (by omega)
          have hmcA : argsMemCost [(.var 0 : MiniExpr 6), .var 1, .var 4] = 24 := rfl
          have hmemLim : s.mem.length + 24 + (51 + (Nat.clog 2 (a + 1) * 130 + 80)) + 20 ≤
              s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) := by
            have hstepBd : 94 + 24 + (51 + (Nat.clog 2 (a + 1) * 130 + 80)) + 20 ≤ stepMem := by
              dsimp only [stepMem]; omega
            calc s.mem.length + 24 + (51 + (Nat.clog 2 (a + 1) * 130 + 80)) + 20
                ≤ s0.mem.length + ((fuel0 - fuel) * stepMem + 94) + 24 +
                    (51 + (Nat.clog 2 (a + 1) * 130 + 80)) + 20 := by
                  have h1 := Nat.add_le_add_right hf1.2.2 24
                  have h2 := Nat.add_le_add_right h1 (51 + (Nat.clog 2 (a + 1) * 130 + 80))
                  exact Nat.add_le_add_right h2 20
              _ = s0.mem.length + ((fuel0 - fuel) * stepMem +
                    (94 + 24 + (51 + (Nat.clog 2 (a + 1) * 130 + 80)) + 20)) := by
                  omega
              _ ≤ s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) :=
                  Nat.add_le_add_left (Nat.add_le_add_left hstepBd _) _
          have hstepLeMem : s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) ≤
              cfg.maxMem :=
            calc s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem)
                ≤ s0.mem.length + (fuel0 * stepMem) := Nat.add_le_add_left hstepMul _
              _ ≤ s0.mem.length + memBud :=
                  Nat.add_le_add_left (Nat.le_add_right _ _) _
              _ ≤ cfg.maxMem := hm
          refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
          · rw [hargsEv]
            exact ⟨a, bV, db - 1, cap, rfl, hbDegLo, hbDegHi, haCap,
              lt_of_le_of_lt haCap hpowCapW, hcapLtW, by omega⟩
          · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
            have : 5 + 4 + 14 * 3 = 51 := rfl; omega
          · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
            have : 2 + 6 * 3 = 20 := rfl; omega
          · rw [hargsEv]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
            have : 5 + 4 + 14 * 3 = 51 := rfl; rw [this]; exact le_trans hmemLim hstepLeMem)
        (fun s s' rv ⟨_, _, _, _, _, hdb1, hdbC, hgc, hf1, hm⟩ hf' _ hp' => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hf' hp'
          rcases hp' with ⟨a', p', m', hargsEq, hresEq⟩
          have hargsEq' : [a, bV, db - 1] = [a', p', m'] := hargsEq
          obtain ⟨haEq, hpEq, hmEq'⟩ := list3_eq_inj hargsEq'
          subst haEq; subst hpEq
          have hrv : rv = f2PolyMod a bV (db - 1) := by
            have hhd := congrArg List.head? hresEq
            rw [← hmEq'] at hhd
            simpa using hhd
          subst hrv
          have hupd : Function.update (envFn a bV fuel db (db - 1) rem0) (5 : Fin 6)
              (f2PolyMod a bV (db - 1)) =
              envFn a bV fuel db (db - 1) (f2PolyMod a bV (db - 1)) := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hf'
          have hbDegLo : 2 ^ (db - 1) ≤ bV := by
            have hlt : 2 ^ (db - 1) < bV + 1 :=
              (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : db - 1 < db)
            omega
          have hbDegHi : bV < 2 ^ (db - 1 + 1) := by
            rw [show db - 1 + 1 = db by omega]; exact hbLtDb
          have hremLt : f2PolyMod a bV (db - 1) < 2 ^ cap :=
            lt_of_lt_of_le (f2PolyMod_lt hbDegLo hbDegHi)
              (Nat.pow_le_pow_right (by decide) (by omega))
          have hgcdStep :
              f2PolyGcd bV (f2PolyMod a bV (db - 1)) (fuel - 1) = f2PolyGcd a0 b0 fuel0 := by
            rw [← hgcd]
            conv_rhs => rw [show fuel = (fuel - 1) + 1 by omega, f2PolyGcd]
            simp only [Nat.ne_of_gt hbPos, ↓reduceIte, db, hbLtDb]
          have hmcA : argsMemCost [(.var 0 : MiniExpr 6), .var 1, .var 4] = 24 := rfl
          have hml' : s'.mem.length ≤
              s0.mem.length + ((fuel0 - fuel) * stepMem + cap * 130 + 261) := by
            have h1 := hf'.2.2; rw [hmcA] at h1
            have h2 : (fuel0 - fuel) * stepMem + 94 + 24 + (51 + (cap * 130 + 80)) + 12 =
                (fuel0 - fuel) * stepMem + cap * 130 + 261 := by
              have ha1 : 94 + 24 + (51 + (cap * 130 + 80)) + 12 = cap * 130 + 261 := by omega
              calc (fuel0 - fuel) * stepMem + 94 + 24 + (51 + (cap * 130 + 80)) + 12
                  = (fuel0 - fuel) * stepMem +
                      (94 + 24 + (51 + (cap * 130 + 80)) + 12) := by
                    simp only [Nat.add_assoc]
                _ = (fuel0 - fuel) * stepMem + (cap * 130 + 261) := by rw [ha1]
                _ = (fuel0 - fuel) * stepMem + cap * 130 + 261 := by rw [Nat.add_assoc]
            rwa [h2] at h1
          refine ⟨hfPos, hbPos, hfLe, haCap, hbCap, hremLt, hgcdStep,
            ⟨hf'.1, hf'.2.1, hml'⟩, hm⟩)
      |> miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost [(.var 0 : MiniExpr 6), .var 1, .var 4] = 12 := rfl; omega)
    let remV := f2PolyMod a bV (db - 1)
    have hSetA : MiniStateOk lib
        (seqMini ((MiniExpr.var 1 : MiniExpr 6).compile 0) (setLocalProg 0 0)) cfg dataBits witBits
        (MidModAt a bV fuel)
        (fun s => 0 < fuel ∧ fuel ≤ fuel0 ∧ bV < 2 ^ cap ∧ remV < 2 ^ cap ∧
          f2PolyGcd bV remV (fuel - 1) = f2PolyGcd a0 b0 fuel0 ∧
          FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn bV bV fuel db (db - 1) remV) vs cs
            ((fuel0 - fuel) * stepMem + cap * 130 + 279) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem) 9 :=
      miniStateOk_setVar (i := (0 : Fin 6)) (e := (.var 1 : MiniExpr 6)) (envOf := readEnv fp 6)
        (fun s ⟨_, _, _, _, _, _, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.var 1 : MiniExpr 6).memCost = 8 := rfl
          have hmemLim : s.mem.length + 8 + 14 ≤
              s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) :=
            shift_cap_le s.mem.length s0.mem.length ((fuel0 - fuel) * stepMem) cap 261 8 14
              hf1.2.2 (by decide)
          have hstepLeMem : s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) ≤
              cfg.maxMem :=
            calc s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem)
                ≤ s0.mem.length + (fuel0 * stepMem) := Nat.add_le_add_left hstepMul _
              _ ≤ s0.mem.length + memBud :=
                  Nat.add_le_add_left (Nat.le_add_right _ _) _
              _ ≤ cfg.maxMem := hm
          exact ⟨hf1, trivial, by rw [hmc]; exact le_trans hmemLim hstepLeMem⟩)
        (fun s s' ⟨h1, _, h3, _, h5, h6, h7, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.var 1 : MiniExpr 6).eval cfg witBits s.mem
              (envFn a bV fuel db (db - 1) remV) = bV := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn a bV fuel db (db - 1) remV) (0 : Fin 6) bV =
              envFn bV bV fuel db (db - 1) remV := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.var 1 : MiniExpr 6).memCost = 8 := rfl
          have hml' : s'.mem.length ≤
              s0.mem.length + ((fuel0 - fuel) * stepMem + cap * 130 + 279) :=
            shift_cap_eq s'.mem.length s0.mem.length ((fuel0 - fuel) * stepMem) cap 261 8 10 279
              (by have h1 := hfi.2.2; rw [hmc] at h1; exact h1) rfl
          exact ⟨h1, h3, h5, h6, h7, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩)
    have hSetB : MiniStateOk lib
        (seqMini ((MiniExpr.var 5 : MiniExpr 6).compile 0) (setLocalProg 0 1)) cfg dataBits witBits
        (fun s => 0 < fuel ∧ fuel ≤ fuel0 ∧ bV < 2 ^ cap ∧ remV < 2 ^ cap ∧
          f2PolyGcd bV remV (fuel - 1) = f2PolyGcd a0 b0 fuel0 ∧
          FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn bV bV fuel db (db - 1) remV) vs cs
            ((fuel0 - fuel) * stepMem + cap * 130 + 279) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s => 0 < fuel ∧ fuel ≤ fuel0 ∧ bV < 2 ^ cap ∧ remV < 2 ^ cap ∧
          f2PolyGcd bV remV (fuel - 1) = f2PolyGcd a0 b0 fuel0 ∧
          FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn bV remV fuel db (db - 1) remV) vs cs
            ((fuel0 - fuel) * stepMem + cap * 130 + 297) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem) 9 :=
      miniStateOk_setVar (i := (1 : Fin 6)) (e := (.var 5 : MiniExpr 6)) (envOf := readEnv fp 6)
        (fun s ⟨_, _, _, _, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmc : (MiniExpr.var 5 : MiniExpr 6).memCost = 8 := rfl
          have hmemLim : s.mem.length + 8 + 14 ≤
              s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) :=
            shift_cap_le s.mem.length s0.mem.length ((fuel0 - fuel) * stepMem) cap 279 8 14
              hf1.2.2 (by decide)
          have hstepLeMem : s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) ≤
              cfg.maxMem :=
            calc s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem)
                ≤ s0.mem.length + (fuel0 * stepMem) := Nat.add_le_add_left hstepMul _
              _ ≤ s0.mem.length + memBud :=
                  Nat.add_le_add_left (Nat.le_add_right _ _) _
              _ ≤ cfg.maxMem := hm
          exact ⟨hf1, trivial, by rw [hmc]; exact le_trans hmemLim hstepLeMem⟩)
        (fun s s' ⟨h1, h2, h3, h4, h5, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.var 5 : MiniExpr 6).eval cfg witBits s.mem
              (envFn bV bV fuel db (db - 1) remV) = remV := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn bV bV fuel db (db - 1) remV) (1 : Fin 6) remV =
              envFn bV remV fuel db (db - 1) remV := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.var 5 : MiniExpr 6).memCost = 8 := rfl
          have hml' : s'.mem.length ≤
              s0.mem.length + ((fuel0 - fuel) * stepMem + cap * 130 + 297) :=
            shift_cap_eq s'.mem.length s0.mem.length ((fuel0 - fuel) * stepMem) cap 279 8 10 297
              (by have h1 := hfi.2.2; rw [hmc] at h1; exact h1) rfl
          exact ⟨h1, h2, h3, h4, h5, ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩)
    have hSetF : MiniStateOk lib
        (seqMini ((MiniExpr.bin .sub (.var 2) (.const 1) : MiniExpr 6).compile 0)
          (setLocalProg 0 2))
        cfg dataBits witBits
        (fun s => 0 < fuel ∧ fuel ≤ fuel0 ∧ bV < 2 ^ cap ∧ remV < 2 ^ cap ∧
          f2PolyGcd bV remV (fuel - 1) = f2PolyGcd a0 b0 fuel0 ∧
          FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn bV remV fuel db (db - 1) remV) vs cs
            ((fuel0 - fuel) * stepMem + cap * 130 + 297) s ∧
          s0.mem.length + memBud ≤ cfg.maxMem)
        (fun s => Inv s ∧ Var s < fuel) 11 :=
      miniStateOk_setVar (i := (2 : Fin 6)) (e := (.bin .sub (.var 2) (.const 1) : MiniExpr 6))
        (envOf := readEnv fp 6)
        (fun s ⟨_, _, _, _, _, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hsafe : (MiniExpr.bin .sub (.var 2) (.const 1) : MiniExpr 6).safe cfg witBits s.mem
              (envFn bV remV fuel db (db - 1) remV) := by
            dsimp only [MiniExpr.safe, MiniBinSafe]
            exact ⟨isMiniBinOp_sub, trivial, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 5)
              (Nat.pow_le_pow_right (by decide) cfg.hW5), trivial⟩
          have hmc : (MiniExpr.bin .sub (.var 2) (.const 1) : MiniExpr 6).memCost = 12 := rfl
          have hmemLim : s.mem.length + 12 + 14 ≤
              s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) :=
            shift_cap_le s.mem.length s0.mem.length ((fuel0 - fuel) * stepMem) cap 297 12 14
              hf1.2.2 (by decide)
          have hstepLeMem : s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem) ≤
              cfg.maxMem :=
            calc s0.mem.length + ((fuel0 - fuel) * stepMem + stepMem)
                ≤ s0.mem.length + (fuel0 * stepMem) := Nat.add_le_add_left hstepMul _
              _ ≤ s0.mem.length + memBud :=
                  Nat.add_le_add_left (Nat.le_add_right _ _) _
              _ ≤ cfg.maxMem := hm
          exact ⟨hf1, hsafe, by rw [hmc]; exact le_trans hmemLim hstepLeMem⟩)
        (fun s s' ⟨h1, h2, h3, h4, h5, hf1, hm⟩ hfi _ => by
          rw [miniFrameOk_readEnv_eq hf1.1] at hfi
          have hev : (MiniExpr.bin .sub (.var 2) (.const 1) : MiniExpr 6).eval cfg witBits s.mem
              (envFn bV remV fuel db (db - 1) remV) = fuel - 1 := rfl
          rw [hev] at hfi
          have hupd : Function.update (envFn bV remV fuel db (db - 1) remV) (2 : Fin 6) (fuel - 1) =
              envFn bV remV (fuel - 1) db (db - 1) remV := by
            funext j; fin_cases j <;> rfl
          rw [hupd] at hfi
          have hmc : (MiniExpr.bin .sub (.var 2) (.const 1) : MiniExpr 6).memCost = 12 := rfl
          have hsub : fuel0 - fuel + 1 = fuel0 - (fuel - 1) := by omega
          have hml' : s'.mem.length ≤ s0.mem.length + (fuel0 - (fuel - 1)) * stepMem :=
            shift_cap_succ s'.mem.length s0.mem.length fuel0 fuel stepMem cap 297 12 10
              (by have h1 := hfi.2.2; rw [hmc] at h1; exact h1) hsub rfl (by decide)
          have hinv' : Inv s' := ⟨bV, remV, fuel - 1, db, db - 1, remV, by omega, h3, h4, h5,
            ⟨hfi.1, hfi.2.1, hml'⟩, hm⟩
          have hvar' : Var s' = fuel - 1 := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfi.1]; rfl
          exact ⟨hinv', by rw [hvar']; omega⟩)
        |> miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    have hSeqB : MiniStateOk lib body cfg dataBits witBits
        (BodyPreAt a bV fuel db0 degB0 rem0) (fun s' => Inv s' ∧ Var s' < fuel)
        (12 + (24 + (67 + (cap + 1) * 70 + (9 + (9 + 11))))) :=
      miniStateOk_seq hDb (miniStateOk_seq hIf
        (miniStateOk_seq hCall (miniStateOk_seq hSetA (miniStateOk_seq hSetB hSetF))))
    exact miniStateOk_mono (P' := BodyPreAt a bV fuel db0 degB0 rem0)
      (Q' := fun s' => Inv s' ∧ Var s' < Var ms') (c' := 147 + (cap + 1) * 70)
      (fun _ h => h) (fun _ ⟨hi, hv⟩ => ⟨hi, by rw [hvar0]; exact hv⟩) (by omega)
      hSeqB he' hc' hrel' hlen' hpc'
      ⟨hfPos, hbPos, hfLe, haCap, hbCap, hgcd, hf0, hm0⟩ hc0
  have hWhile : MiniExecBlockOk lib (whileMini (cond.compile 0) body) cfg dataBits witBits
      Inv (fun _ s' => LoopPost s')
      (fun s => (Var s + 1) * (cond.timeCost + (147 + (cap + 1) * 70) + 2)) :=
    miniStateOk_whileExpr Inv BodyPre LoopPost Var (readEnv fp 6) cond (147 + (cap + 1) * 70) vs cs
      (fun s ⟨a, bV, fuel, db0, degB0, rem0, hfLe, _, _, _, hf1, hm⟩ => by
        rw [miniFrameOk_readEnv_eq hf1.1]
        have hsafe : cond.safe cfg witBits s.mem (envFn a bV fuel db0 degB0 rem0) := by
          dsimp only [cond, MiniExpr.safe, MiniBinSafe]
          exact ⟨isMiniBinOp_band,
            ⟨isMiniBinOp_lt, Nat.two_pow_pos _, trivial, trivial⟩,
            ⟨isMiniBinOp_lt, Nat.two_pow_pos _, trivial, trivial⟩, trivial⟩
        have hmc : cond.memCost = 26 := rfl
        have hmul : (fuel0 - fuel) * stepMem ≤ fuel0 * stepMem :=
          Nat.mul_le_mul_right stepMem (Nat.sub_le _ _)
        have hle1 : s.mem.length ≤ s0.mem.length + fuel0 * stepMem :=
          le_trans hf1.2.2 (Nat.add_le_add_left hmul _)
        exact ⟨hf1.1, hsafe, by rw [hmc]; exact bud_le _ _ _ _ memBud hle1 hm rfl 38 (by decide)⟩)
      hBody
      (fun s s1 ⟨a, bV, fuel, db0, degB0, rem0, hfLe, _, _, hgcd, hf1, hm⟩ hfr hml hf1' hcz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcz
        have hev : cond.eval cfg witBits s.mem (envFn a bV fuel db0 degB0 rem0) =
            ((if 0 < fuel then 1 else 0) &&& (if 0 < bV then 1 else 0)) := rfl
        rw [hev] at hcz
        have hstop : fuel = 0 ∨ bV = 0 := by
          by_contra hnot; push Not at hnot
          have h1 : 0 < fuel := Nat.pos_of_ne_zero hnot.1
          have h2 : 0 < bV := Nat.pos_of_ne_zero hnot.2
          rw [if_pos h1, if_pos h2] at hcz
          cases hcz
        have haEq : a = f2PolyGcd a0 b0 fuel0 := by
          rw [← hgcd]
          rcases hstop with rfl | rfl
          · rfl
          · cases fuel <;> simp [f2PolyGcd]
        have hmc : cond.memCost = 26 := rfl
        have hmul : (fuel0 - fuel) * stepMem ≤ fuel0 * stepMem :=
          Nat.mul_le_mul_right stepMem (Nat.sub_le _ _)
        have hml1 : s1.mem.length ≤ s0.mem.length + (fuel0 * stepMem + 26) := by
          calc s1.mem.length
              ≤ s.mem.length + 26 := by rw [← hmc]; exact hml
            _ ≤ s0.mem.length + (fuel0 - fuel) * stepMem + 26 := Nat.add_le_add_right hf1.2.2 26
            _ ≤ s0.mem.length + fuel0 * stepMem + 26 :=
                Nat.add_le_add_right (Nat.add_le_add_left hmul _) 26
            _ = s0.mem.length + (fuel0 * stepMem + 26) := by omega
        rw [miniFrameOk_readEnv_eq hf1.1, haEq] at hf1'
        exact ⟨bV, fuel, db0, degB0, rem0, hfLe,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩)
      (fun s s1 ⟨a, bV, fuel, db0, degB0, rem0, hfLe, haC, hbC, hgcd, hf1, hm⟩
          hfr hml hf1' hcnz => by
        rw [miniFrameOk_readEnv_eq hf1.1] at hcnz
        have hev : cond.eval cfg witBits s.mem (envFn a bV fuel db0 degB0 rem0) =
            ((if 0 < fuel then 1 else 0) &&& (if 0 < bV then 1 else 0)) := rfl
        rw [hev] at hcnz
        have hgo : 0 < fuel ∧ 0 < bV := by
          by_cases hf0' : 0 < fuel <;> by_cases hb0' : 0 < bV <;> simp [hf0', hb0'] at hcnz
          exact ⟨hf0', hb0'⟩
        have hmc : cond.memCost = 26 := rfl
        have hml1 : s1.mem.length ≤ s0.mem.length + ((fuel0 - fuel) * stepMem + 26) := by
          calc s1.mem.length
              ≤ s.mem.length + 26 := by rw [← hmc]; exact hml
            _ ≤ s0.mem.length + (fuel0 - fuel) * stepMem + 26 := Nat.add_le_add_right hf1.2.2 26
            _ = s0.mem.length + ((fuel0 - fuel) * stepMem + 26) := by omega
        rw [miniFrameOk_readEnv_eq hf1.1] at hf1'
        have hvar1 : Var s1 = fuel := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1']; rfl
        have hvars : Var s = fuel := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        exact ⟨⟨a, bV, fuel, db0, degB0, rem0, hgo.1, hgo.2, hfLe, haC, hbC, hgcd,
          ⟨hf1', memFrame_false_to_frameMut hf1.2.1 hfr, hml1⟩, hm⟩, by rw [hvar1, hvars]⟩)
      (fun _ s' _ hs => by
        rcases hs with ⟨_, _, fuel, _, _, _, hfLe, _, _, _, hf1, hm⟩
        have hmul : (fuel0 - fuel) * stepMem ≤ fuel0 * stepMem :=
          Nat.mul_le_mul_right stepMem (Nat.sub_le _ _)
        have hle1 : s'.mem.length ≤ s0.mem.length + fuel0 * stepMem :=
          le_trans hf1.2.2 (Nat.add_le_add_left hmul _)
        exact ⟨hf1.1.1.hLen, bud_le _ _ _ _ memBud hle1 hm rfl 4 (by decide)⟩)
      (fun s p ⟨a, bV, fuel, db0, degB0, rem0, hfP, hbP, hfLe, haC, hbC, hgcd, hf1, hm⟩ =>
        ⟨a, bV, fuel, db0, degB0, rem0, hfP, hbP, hfLe, haC, hbC, hgcd,
          frameInv_with_pc p hf1, hm⟩)
      (fun _ _ => rfl)
      (fun s p ⟨a, bV, fuel, db0, degB0, rem0, hfLe, haC, hbC, hgcd, hf1, hm⟩ =>
        ⟨a, bV, fuel, db0, degB0, rem0, hfLe, haC, hbC, hgcd, frameInv_with_pc p hf1, hm⟩)
      (fun s p ⟨bV, fuel, db0, degB0, rem0, hfLe, hf1, hm⟩ =>
        ⟨bV, fuel, db0, degB0, rem0, hfLe, frameInv_with_pc p hf1, hm⟩)
      (fun s ⟨_, _, fuel, _, _, _, hfP, _, _, _, _, _, hf1, _⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; exact hfP)
  have hWhileState : MiniStateOk lib (whileMini (cond.compile 0) body) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn a0 b0 fuel0 0 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) LoopPost ((fuel0 + 1) * stepTime) :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, hm⟩ => ⟨a0, b0, fuel0, 0, 0, 0, le_rfl, ha0Cap, hb0Cap, rfl,
        by simpa using hf1, hm⟩)
      (fun _ _ _ h => h)
      (fun s ⟨hf1, _⟩ => by
        have hvar : Var s = fuel0 := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
        have htc : cond.timeCost = 13 := rfl
        rw [hvar, htc]; dsimp only [stepTime]
        exact Nat.mul_le_mul_left (fuel0 + 1) (by omega))
      hWhile
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 0 : MiniExpr 6).compile 0) freeFrameProg)
      cfg dataBits witBits LoopPost OutPost 6 :=
    miniStateOk_mono (fun _ h => h)
      (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr,
        bud_le_ret _ _ (fuel0 * stepMem) memBud _ hml rfl rfl, hp⟩) le_rfl
      (miniStateOk_returnExpr (e := (.var 0 : MiniExpr 6)) (envOf := readEnv fp 6)
        (Δ := fuel0 * stepMem + 26) (args := [a0, b0, fuel0]) (PostMem := PostMem) hMutB
        (fun s ⟨bV, fuel, db0, degB0, rem0, hfLe, hf1, hm⟩ => by
          rw [miniFrameOk_readEnv_eq hf1.1]
          have hmV : (MiniExpr.var 0 : MiniExpr 6).memCost = 8 := rfl
          have hleMax : s.mem.length + (MiniExpr.var 0 : MiniExpr 6).memCost + 12 ≤ cfg.maxMem := by
            rw [hmV, Nat.add_assoc s.mem.length]
            exact bud_le_26 _ _ (fuel0 * stepMem) _ memBud hf1.2.2 hm rfl 20 (by decide)
          exact ⟨hf1, trivial, hleMax⟩)
        (fun s s' ⟨bV, fuel, db0, degB0, rem0, hfLe, hf1, hm⟩ hfr hml => by
          rw [miniFrameOk_readEnv_eq hf1.1]; exact ⟨a0, b0, fuel0, rfl, rfl⟩))
  have hSeq : MiniStateOk lib
      (seqMini (whileMini (cond.compile 0) body)
        (seqMini ((MiniExpr.var 0 : MiniExpr 6).compile 0) freeFrameProg))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 6 s0 (envFn a0 b0 fuel0 0 0 0) vs cs 0 s ∧
        s0.mem.length + memBud ≤ cfg.maxMem) OutPost ((fuel0 + 1) * stepTime + 6) :=
    miniStateOk_seq hWhileState hRet
  let PEntry : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 6 s0
      (fun j : Fin 6 => ([a0, b0, fuel0] : List ℕ).getD j.1 0) vs cs 0 s ∧
    PreMem s.mem [a0, b0, fuel0] ∧ s.mem.length + memBud ≤ cfg.maxMem
  let QExit : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 6) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + memBud ∧ PostMem s0.mem [a0, b0, fuel0] s'.mem res
  exact miniStateOk_mono (P' := PEntry) (Q' := QExit) (c' := timeFn [a0, b0, fuel0])
    (fun s ⟨hf, _, hm⟩ => ⟨by rw [henv0] at hf; exact hf, by
      have hlen0 := hf.2.1.1; exact by omega⟩)
    (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr, hml, hp⟩)
    (by rw [htimeEq]; omega)
    hSeq hext hc hrel hlen hpc ⟨hfi, ⟨a0, b0, fuel0, rfl, hcapW⟩, hmm⟩ hcont

/-! ### `CoreOffsets`, `CoreSpecs`, and `coreLib` -/

/-- Entry offsets of the 8 core arithmetic/bit/polynomial subroutines. -/
structure CoreOffsets where
  offReadBEData : ℕ
  offReadBEWit : ℕ
  offReadFEWit : ℕ
  offIsPow2 : ℕ
  offNatRoot200 : ℕ
  offF2PolyMul : ℕ
  offF2PolyMod : ℕ
  offF2PolyGcd : ℕ

/-- Bundled `MiniSubSpec` proofs for all 8 core subroutines in `lib`. -/
structure CoreSpecs (lib : List MiniInstr) (offs : CoreOffsets) (cfg : MiniCfg)
    (dataBits witBits : ℕ → Bool) : Prop where
  specReadBEData : MiniSubSpec readBEDataSliceCode lib offs.offReadBEData cfg dataBits witBits
    (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
      2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
      off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
    (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
      res = [readBigEndian len
        (fun i => if i < limit then dataBits (base + i) else false) off])
    (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
    (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80))
  specReadBEWit : MiniSubSpec readBEWitSliceCode lib offs.offReadBEWit cfg dataBits witBits
    (fun _ args => ∃ len off, args = [len, off] ∧ 2 ^ len < 2 ^ cfg.W ∧ off + len < 2 ^ cfg.W)
    (fun _ args _ res => ∃ len off, args = [len, off] ∧
      res = [readBigEndian len (fun i => if i < cfg.wLen then witBits i else false) off])
    (fun args => 4 + 4 + 14 * 2 + (args.getD 0 0 * 100 + 80))
    (fun args => 2 + 6 * 2 + (20 + (args.getD 0 0 + 1) * 50))
  specReadFEWit : MiniSubSpec readFEWitCode lib offs.offReadFEWit cfg dataBits witBits
    (fun _ args => ∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ cfg.W ∧ off + m < 2 ^ cfg.W)
    (fun _ args _ res => ∃ m off, args = [m, off] ∧
      res = [readFieldElem m (fun i => if i < cfg.wLen then witBits i else false) off])
    (fun args => 5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100))
    (fun args => 2 + 6 * 2 + (28 + (args.getD 0 0 + 1) * 65))
  specIsPow2 : MiniSubSpec isPow2Code lib offs.offIsPow2 cfg dataBits witBits
    (fun _ args => ∃ n, args = [n] ∧ 2 * n < 2 ^ cfg.W)
    (fun _ args _ res => ∃ n, args = [n] ∧ res = [if isPow2Bool n then 1 else 0])
    (fun _ => 1 + 4 + 14 * 1 + 64)
    (fun _ => 2 + 6 * 1 + 30)
  specNatRoot200 : MiniSubSpec natRoot200Code lib offs.offNatRoot200 cfg dataBits witBits
    (fun _ args => ∃ M, args = [M] ∧ 2 ^ 200 * (M + 1) < 2 ^ cfg.W)
    (fun _ args _ res => ∃ M, args = [M] ∧ res = [natRoot200 M])
    (fun args => 5 + 4 + 14 * 1 + ((args.getD 0 0 + 1) * 14000 + 100))
    (fun args => 2 + 6 * 1 + (28 + (args.getD 0 0 + 2) * 7100))
  specF2PolyMul : MiniSubSpec f2PolyMulCode lib offs.offF2PolyMul cfg dataBits witBits
    (fun _ args => ∃ a b ca cb, args = [a, b] ∧ a < 2 ^ ca ∧ b < 2 ^ cb ∧
      a + 1 < 2 ^ cfg.W ∧ ca + cb < cfg.W)
    (fun _ args _ res => ∃ a b, args = [a, b] ∧ res = [f2PolyMul a b])
    (fun args => 5 + 4 + 14 * 2 + (Nat.clog 2 (args.getD 0 0 + 1) * 110 + 100))
    (fun args => 2 + 6 * 2 + (32 + (Nat.clog 2 (args.getD 0 0 + 1) + 1) * 58))
  specF2PolyMod : MiniSubSpec f2PolyModCode lib offs.offF2PolyMod cfg dataBits witBits
    (fun _ args => ∃ a p m ca, args = [a, p, m] ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧ a < 2 ^ ca ∧
      a + 1 < 2 ^ cfg.W ∧ ca < cfg.W ∧ m + 1 < cfg.W)
    (fun _ args _ res => ∃ a p m, args = [a, p, m] ∧ res = [f2PolyMod a p m])
    (fun args => 5 + 4 + 14 * 3 + (Nat.clog 2 (args.getD 0 0 + 1) * 130 + 80))
    (fun args => 2 + 6 * 3 + (28 + (Nat.clog 2 (args.getD 0 0 + 1) + 1) * 70))
  specF2PolyGcd : MiniSubSpec (f2PolyGcdCode offs.offF2PolyMod) lib offs.offF2PolyGcd
      cfg dataBits witBits
    (fun _ args => ∃ a b fuel, args = [a, b, fuel] ∧ Nat.clog 2 (max a b + 1) + 1 < cfg.W)
    (fun _ args _ res => ∃ a b fuel, args = [a, b, fuel] ∧ res = [f2PolyGcd a b fuel])
    (fun args => 6 + 4 + 14 * 3 + (args.getD 2 0 *
      (Nat.clog 2 (max (args.getD 0 0) (args.getD 1 0) + 1) * 130 + 360) + 80))
    (fun args => 2 + 6 * 3 + (16 + (args.getD 2 0 + 1) *
      (165 + (Nat.clog 2 (max (args.getD 0 0) (args.getD 1 0) + 1) + 1) * 70)))

theorem coreSpecs_mono_lib {lib1 lib2 : List MiniInstr} {offs : CoreOffsets} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hext : CodeExtends lib1 lib2)
    (h : CoreSpecs lib1 offs cfg dataBits witBits) :
    CoreSpecs lib2 offs cfg dataBits witBits :=
  ⟨miniSubSpec_mono_lib hext h.specReadBEData,
   miniSubSpec_mono_lib hext h.specReadBEWit,
   miniSubSpec_mono_lib hext h.specReadFEWit,
   miniSubSpec_mono_lib hext h.specIsPow2,
   miniSubSpec_mono_lib hext h.specNatRoot200,
   miniSubSpec_mono_lib hext h.specF2PolyMul,
   miniSubSpec_mono_lib hext h.specF2PolyMod,
   miniSubSpec_mono_lib hext h.specF2PolyGcd⟩

def appendSubLib (lib sub : List MiniInstr) : List MiniInstr :=
  lib ++ shiftMiniBlock lib.length (sub ++ [⟨.ret, 0⟩])

theorem codeExtends_appendSubLib (lib sub : List MiniInstr) :
    CodeExtends lib (appendSubLib lib sub) :=
  codeExtends_append_left _ _

theorem appendSubLib_len_le (lib sub : List MiniInstr) :
    lib.length + sub.length + 1 ≤ (appendSubLib lib sub).length := by
  dsimp only [appendSubLib]
  rw [List.length_append, shiftMiniBlock_length, List.length_append, List.length_singleton,
    Nat.add_assoc]

def coreLib1 : List MiniInstr := appendSubLib MiniEntry.mainTrampoline readBEDataSliceCode
def coreLib2 : List MiniInstr := appendSubLib coreLib1 readBEWitSliceCode
def coreLib3 : List MiniInstr := appendSubLib coreLib2 readFEWitCode
def coreLib4 : List MiniInstr := appendSubLib coreLib3 isPow2Code
def coreLib5 : List MiniInstr := appendSubLib coreLib4 natRoot200Code
def coreLib6 : List MiniInstr := appendSubLib coreLib5 f2PolyMulCode
def coreLib7 : List MiniInstr := appendSubLib coreLib6 f2PolyModCode
def coreLib : List MiniInstr := appendSubLib coreLib7 (f2PolyGcdCode coreLib6.length)

def coreOffs : CoreOffsets where
  offReadBEData := MiniEntry.mainTrampoline.length
  offReadBEWit := coreLib1.length
  offReadFEWit := coreLib2.length
  offIsPow2 := coreLib3.length
  offNatRoot200 := coreLib4.length
  offF2PolyMul := coreLib5.length
  offF2PolyMod := coreLib6.length
  offF2PolyGcd := coreLib7.length

/-- The whole-program entry trampoline is the root block of `coreLib`. -/
theorem codeExtends_mainTrampoline_coreLib : CodeExtends MiniEntry.mainTrampoline coreLib := by
  have h01 : CodeExtends MiniEntry.mainTrampoline coreLib1 := codeExtends_appendSubLib _ _
  have h12 : CodeExtends coreLib1 coreLib2 := codeExtends_appendSubLib _ _
  have h23 : CodeExtends coreLib2 coreLib3 := codeExtends_appendSubLib _ _
  have h34 : CodeExtends coreLib3 coreLib4 := codeExtends_appendSubLib _ _
  have h45 : CodeExtends coreLib4 coreLib5 := codeExtends_appendSubLib _ _
  have h56 : CodeExtends coreLib5 coreLib6 := codeExtends_appendSubLib _ _
  have h67 : CodeExtends coreLib6 coreLib7 := codeExtends_appendSubLib _ _
  have h78 : CodeExtends coreLib7 coreLib := codeExtends_appendSubLib _ _
  exact codeExtends_trans h01 (codeExtends_trans h12 (codeExtends_trans h23
    (codeExtends_trans h34 (codeExtends_trans h45 (codeExtends_trans h56
    (codeExtends_trans h67 h78))))))

theorem miniSubSpec_appendSubLib {lib sub : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (PreMem : List ℕ → List ℕ → Prop)
    (PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop)
    (MemExtra TimeCost : List ℕ → ℕ)
    (hOk : ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk (appendSubLib lib sub) sub cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          PreMem s.mem args ∧ s.mem.length + MemExtra args + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + MemExtra args ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => TimeCost args)) :
    MiniSubSpec sub (appendSubLib lib sub) lib.length cfg dataBits witBits
      PreMem PostMem MemExtra TimeCost :=
  miniSubSpec_of_execBlockOk PreMem PostMem MemExtra TimeCost
    (appendSubLib_len_le lib sub) miniRelocatesTo_append_right hOk

theorem coreSpecs_coreLib (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) :
    CoreSpecs coreLib coreOffs cfg dataBits witBits := by
  have he12 : CodeExtends coreLib1 coreLib2 := codeExtends_appendSubLib _ _
  have he23 : CodeExtends coreLib2 coreLib3 := codeExtends_appendSubLib _ _
  have he34 : CodeExtends coreLib3 coreLib4 := codeExtends_appendSubLib _ _
  have he45 : CodeExtends coreLib4 coreLib5 := codeExtends_appendSubLib _ _
  have he56 : CodeExtends coreLib5 coreLib6 := codeExtends_appendSubLib _ _
  have he67 : CodeExtends coreLib6 coreLib7 := codeExtends_appendSubLib _ _
  have he78 : CodeExtends coreLib7 coreLib := codeExtends_appendSubLib _ _
  have he68 : CodeExtends coreLib6 coreLib := codeExtends_trans he67 he78
  have he58 : CodeExtends coreLib5 coreLib := codeExtends_trans he56 he68
  have he48 : CodeExtends coreLib4 coreLib := codeExtends_trans he45 he58
  have he38 : CodeExtends coreLib3 coreLib := codeExtends_trans he34 he48
  have he28 : CodeExtends coreLib2 coreLib := codeExtends_trans he23 he38
  have he18 : CodeExtends coreLib1 coreLib := codeExtends_trans he12 he28
  let modPre : List ℕ → List ℕ → Prop := fun _ args =>
    ∃ a p m ca, args = [a, p, m] ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧ a < 2 ^ ca ∧
      a + 1 < 2 ^ cfg.W ∧ ca < cfg.W ∧ m + 1 < cfg.W
  let modPost : List ℕ → List ℕ → List ℕ → List ℕ → Prop := fun _ args _ res =>
    ∃ a p m, args = [a, p, m] ∧ res = [f2PolyMod a p m]
  let modMem : List ℕ → ℕ :=
    fun args => 5 + 4 + 14 * 3 + (Nat.clog 2 (args.getD 0 0 + 1) * 130 + 80)
  let modTime : List ℕ → ℕ :=
    fun args => 2 + 6 * 3 + (28 + (Nat.clog 2 (args.getD 0 0 + 1) + 1) * 70)
  have s7Lib7 : MiniSubSpec f2PolyModCode coreLib7 coreLib6.length cfg dataBits witBits
      modPre modPost modMem modTime :=
    miniSubSpec_appendSubLib (lib := coreLib6) (sub := f2PolyModCode)
      modPre modPost modMem modTime (fun Mut args vs r cs => f2PolyMod_execOk Mut args vs r cs)
  have s7 := miniSubSpec_mono_lib he78 s7Lib7
  refine
    ⟨miniSubSpec_mono_lib he18
        (miniSubSpec_appendSubLib (lib := MiniEntry.mainTrampoline) (sub := readBEDataSliceCode)
          _ _ _ _ (fun Mut args vs r cs => readBEDataSlice_execOk Mut args vs r cs)),
     miniSubSpec_mono_lib he28
        (miniSubSpec_appendSubLib (lib := coreLib1) (sub := readBEWitSliceCode)
          _ _ _ _ (fun Mut args vs r cs => readBEWitSlice_execOk Mut args vs r cs)),
     miniSubSpec_mono_lib he38
        (miniSubSpec_appendSubLib (lib := coreLib2) (sub := readFEWitCode)
          _ _ _ _ (fun Mut args vs r cs => readFEWit_execOk Mut args vs r cs)),
     miniSubSpec_mono_lib he48
        (miniSubSpec_appendSubLib (lib := coreLib3) (sub := isPow2Code)
          _ _ _ _ (fun Mut args vs r cs => isPow2_execOk Mut args vs r cs)),
     miniSubSpec_mono_lib he58
        (miniSubSpec_appendSubLib (lib := coreLib4) (sub := natRoot200Code)
          _ _ _ _ (fun Mut args vs r cs => natRoot200_execOk Mut args vs r cs)),
     miniSubSpec_mono_lib he68
        (miniSubSpec_appendSubLib (lib := coreLib5) (sub := f2PolyMulCode)
          _ _ _ _ (fun Mut args vs r cs => f2PolyMul_execOk Mut args vs r cs)),
     s7,
     miniSubSpec_appendSubLib (lib := coreLib7) (sub := f2PolyGcdCode coreLib6.length)
        _ _ _ _ (fun Mut args vs r cs => f2PolyGcd_execOk s7 Mut args vs r cs)⟩

end CoreOps

end Superlinear.ComputationBridge.CoreSubroutines
