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

public import Superlinear.ComputationBridge.CheckT3Subroutines

/-!
# Diagonalization RAM (`diagH`) and Job-Stream Subroutines (`MiniVM`)

Provides verified `MiniSubSpec` implementations for the `diagH` diagonalization
verifier (`UniversalNPAndDiag.lean`) and Mode-1 job extraction:
- `diagMaskSlot`, `diagProbeKeyCmp`, `decodeProbeTuple`, `probeCompareExchange`,
  `sortedMemStepOk`, `decodeRAMStateVec`, `stepRAMMicro`
- `diagXorCommCheck`, `diagParseHeader`, `extractJobStream`, `extractDiagJobs`
- `checkJobStreamWith` and `diagHWithOracle` parameterized by an abstract `qOracle`
  subroutine (`MiniSubSpec`)
- `DiagOffsets`, `DiagSpecs`, `diagSpecs_mono_lib`, `diagLibOf`, `diagOffsOf`,
  `codeExtends_base_diagLibOf`, and `diagSpecs_diagLibOf`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.DiagRAMSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines WordRAM

section DiagT5Helpers

private theorem memFrame_false_to_mutFrame {M : ℕ} {P : ℕ → Prop} {s0 s1 s2 : MiniState}
    (hf01 : MemFrame M P s0 s1) (hf12 : MemFrame M (fun _ => False) s1 s2) :
    MemFrame M P s0 s2 :=
  ⟨le_trans hf01.1 hf12.1, fun a ha hna hneM =>
    (hf12.2 a (lt_of_lt_of_le ha hf01.1) (fun h => h) hneM).trans (hf01.2 a ha hna hneM)⟩

private theorem memFrame_mut_to_mutFrame {M fp K : ℕ} {OrigMut : ℕ → Prop} {s0 s1 s2 : MiniState}
    (hf01 : MemFrame M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s1)
    (hf12 : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s1 s2) :
    MemFrame M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s2 :=
  ⟨le_trans hf01.1 hf12.1, fun a ha hna hneM =>
    (hf12.2 a (lt_of_lt_of_le ha hf01.1) (fun h => hna (Or.inr h)) hneM).trans
      (hf01.2 a ha hna hneM)⟩

private theorem memFrame_set_mut {M fp K addr val : ℕ} {OrigMut : ℕ → Prop}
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

def MutFrameInv (cfg : MiniCfg) (Mut OrigMut : ℕ → Prop)
    (dataBits witBits : ℕ → Bool) (fp K : ℕ) (s0 : MiniState)
    (env : Fin K → ℕ) (vs cs : List ℕ) (memDelta : ℕ) (s : MiniState) : Prop :=
  MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
  MemFrame cfg.M (fun a => OrigMut a ∨ (fp ≤ a ∧ a < fp + K)) s0 s ∧
  s.mem.length ≤ s0.mem.length + memDelta

private theorem mutFrameInv_with_pc {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} {Δ : ℕ} {s : MiniState} (p : ℕ)
    (h : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s) :
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ { s with pc := p } :=
  ⟨miniFrameOk_with_pc p h.1, h.2.1, h.2.2⟩

private theorem mutStateOk_setVar {lib : List MiniInstr} {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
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

private theorem miniFrameOk_allocSet_le {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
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

private theorem mutStateOk_allocSet_le {lib : List MiniInstr} {cfg : MiniCfg}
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

private theorem mutStateOk_store_le {lib : List MiniInstr} {cfg : MiniCfg}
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

private theorem mutStateOk_callSet {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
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

private theorem mutStateOk_returnExpr_shrink {lib : List MiniInstr} {cfg : MiniCfg}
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

def ArrOk (cfg : MiniCfg) (mem : List ℕ) (ptr : ℕ) (xs : List ℕ) : Prop :=
  ptr + xs.length ≤ mem.length ∧ ptr + xs.length < 2 ^ cfg.W ∧
  ∀ j (hj : j < xs.length), ptr + j ≠ cfg.M ∧ mem.getD (ptr + j) 0 = xs[j] ∧ xs[j] < 2 ^ cfg.W

private theorem arrOk_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState} {ptr : ℕ} {xs : List ℕ}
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

private theorem arrOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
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

private theorem mutFrameInv_mono_delta {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} {Δ1 Δ2 : ℕ} {s : MiniState} (hle : Δ1 ≤ Δ2)
    (hf : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ1 s) :
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ2 s :=
  ⟨hf.1, hf.2.1, le_trans hf.2.2 (Nat.add_le_add_left hle _)⟩

end DiagT5Helpers

section DiagPure
private theorem oAd : isMiniBinOp .add := by simp [isMiniBinOp]
private theorem oSb : isMiniBinOp .sub := by simp [isMiniBinOp]
private theorem oMl : isMiniBinOp .mul := by simp [isMiniBinOp]
private theorem oDv : isMiniBinOp .div := by simp [isMiniBinOp]
private theorem oMd : isMiniBinOp .mod := by simp [isMiniBinOp]
private theorem oBa : isMiniBinOp .band := by simp [isMiniBinOp]
private theorem oBx : isMiniBinOp .bxor := by simp [isMiniBinOp]
private theorem oSl : isMiniBinOp .shl := by simp [isMiniBinOp]
private theorem oSr : isMiniBinOp .shr := by simp [isMiniBinOp]
private theorem oLt : isMiniBinOp .lt := by simp [isMiniBinOp]
private theorem oEq : isMiniBinOp .eq := by simp [isMiniBinOp]
private theorem cW {cfg : MiniCfg} {k : ℕ} (hk : k < 32) : k < 2 ^ cfg.W :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
private theorem cWp {cfg : MiniCfg} {e : ℕ} (he : e < cfg.W) : 2 ^ e < 2 ^ cfg.W :=
  Nat.pow_lt_pow_right (by decide) he
private theorem cWm {cfg : MiniCfg} {s : MiniState} {k : ℕ} (hl : s.mem.length ≤ cfg.maxMem)
    (hk : k < s.mem.length) : k < 2 ^ cfg.W := lt_trans hk (lt_of_le_of_lt hl cfg.hMaxW)
private theorem cWml {cfg : MiniCfg} {s : MiniState} {k : ℕ} (hl : s.mem.length ≤ cfg.maxMem)
    (hk : k ≤ s.mem.length) : k < 2 ^ cfg.W := lt_of_le_of_lt hk (lt_of_le_of_lt hl cfg.hMaxW)
private theorem cW0 {cfg : MiniCfg} : (0 : ℕ) < 2 ^ cfg.W := cW (k := 0) (by decide)
private theorem cW1 {cfg : MiniCfg} : (1 : ℕ) < 2 ^ cfg.W := cW (k := 1) (by decide)
private theorem cW2 {cfg : MiniCfg} : (2 : ℕ) < 2 ^ cfg.W := cW (by decide)
private theorem cW_le1 {cfg : MiniCfg} {x : ℕ} (hx : x ≤ 1) : x < 2 ^ cfg.W :=
  lt_trans (lt_of_le_of_lt hx (by decide : 1 < 2)) cW2
private theorem mul_le1 {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := Nat.mul_le_mul ha hb
private theorem ite01_le1 (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split_ifs <;> decide
private abbrev MF (cfg : MiniCfg) (d w : ℕ → Bool) (Mut : ℕ → Prop) (fp K : ℕ)
    (s0 : MiniState) (env : Fin K → ℕ) (vs cs : List ℕ) (Δ : ℕ) (s : MiniState) : Prop :=
  MutFrameInv cfg Mut (fun _ => False) d w fp K s0 env vs cs Δ s
private abbrev Mk (lib : List MiniInstr) (cfg : MiniCfg) (d w : ℕ → Bool)
    (prog : List MiniInstr) (P Q : MiniState → Prop) (T : ℕ) : Prop :=
  MiniStateOk lib prog cfg d w P Q T
private theorem mfEq {cfg : MiniCfg} {d w : ℕ → Bool} {Mut : ℕ → Prop} {fp K : ℕ}
    {s0 : MiniState} {e1 e2 : Fin K → ℕ} {vs cs : List ℕ} {Δ : ℕ} {s : MiniState}
    (h : ∀ x : Fin K, e1 x = e2 x) :
    MF cfg d w Mut fp K s0 e1 vs cs Δ s → MF cfg d w Mut fp K s0 e2 vs cs Δ s := by
  rw [funext h]; exact id
private theorem mfEqM {cfg : MiniCfg} {d w : ℕ → Bool} {Mut : ℕ → Prop} {fp K : ℕ}
    {s0 : MiniState} {e1 e2 : Fin K → ℕ} {vs cs : List ℕ} {Δ1 Δ2 : ℕ} {s : MiniState}
    (hΔ : Δ1 ≤ Δ2) (h : ∀ x : Fin K, e1 x = e2 x) :
    MF cfg d w Mut fp K s0 e1 vs cs Δ1 s → MF cfg d w Mut fp K s0 e2 vs cs Δ2 s := by
  rw [funext h]; exact mutFrameInv_mono_delta hΔ
private theorem mOkT {lib : List MiniInstr} {cfg : MiniCfg} {d w : ℕ → Bool}
    {p : List MiniInstr} {P Q : MiniState → Prop} {t1 t2 : ℕ}
    (ht : t1 ≤ t2) (h : Mk lib cfg d w p P Q t1) : Mk lib cfg d w p P Q t2 :=
  miniStateOk_mono (fun _ x => x) (fun _ x => x) ht h
private theorem mOkS {lib : List MiniInstr} {cfg : MiniCfg} {d w : ℕ → Bool}
    {p1 p2 : List MiniInstr} {P M Q : MiniState → Prop} {t1 t2 t : ℕ}
    (ht : t1 + t2 ≤ t) (h1 : Mk lib cfg d w p1 P M t1) (h2 : Mk lib cfg d w p2 M Q t2) :
    Mk lib cfg d w (seqMini p1 p2) P Q t :=
  miniStateOk_mono (fun _ x => x) (fun _ x => x) ht (miniStateOk_seq h1 h2)
private theorem memFrame_getD {cfg : MiniCfg} {Ex : ℕ → Prop} {s s' : MiniState} {a : ℕ}
    (hfr : MemFrame cfg.M Ex s s') (ha : a < s.mem.length) (hne : ¬ Ex a) (hM : a ≠ cfg.M) :
    s'.mem.getD a 0 = s.mem.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, hfr.2 a ha hne hM, ← List.getD_eq_getElem?_getD]
/-- Exact layer count `(bitonicSchedule L).length = Compression.bitonicLayerCount L`. -/
theorem bitonicSchedule_length (L : ℕ) :
    (bitonicSchedule L).length = Compression.bitonicLayerCount L := by
  dsimp only [bitonicSchedule, Compression.bitonicLayerCount]
  induction L with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_singleton, List.length_map, List.length_reverse, List.length_range]
    have hm : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hm, Nat.add_mul_div_left _ _ (by decide)]
/-- Encoded `diagMaskSlot` index (`2 * L - 1` represents `none`). -/
def diagMaskSlotCodeVal (L mask : ℕ) : ℕ :=
  match diagMaskSlot L mask with | some m => m.val | none => 2 * L - 1
theorem diagMaskSlotCodeVal_lt_iff {L mask : ℕ} :
    (diagMaskSlotCodeVal L mask < 2 * L - 1 ↔ (diagMaskSlot L mask).isSome) ∧
    (∀ h : diagMaskSlotCodeVal L mask < 2 * L - 1,
      diagMaskSlot L mask = some ⟨diagMaskSlotCodeVal L mask, h⟩) := by
  dsimp only [diagMaskSlotCodeVal]; cases hm : diagMaskSlot L mask with
  | none => simp | some m => simp [m.isLt]
private theorem diagMaskList_eq_append (L : ℕ) (hL : 1 ≤ L) :
    diagMaskList L = (List.range L).map (fun j => 2 ^ j) ++
      (List.range (L - 1)).map (fun j => 2 ^ (j + 2) - 1) := by
  dsimp only [diagMaskList]; congr 1; have hL' : L = 1 + (L - 1) := by omega
  conv_lhs => rw [hL', List.range_add, List.range_one, List.singleton_append, List.tail_cons]
  rw [List.map_map]; congr 1; funext j; exact congrArg (fun x => 2 ^ x - 1) (by dsimp only; omega)
private theorem list_idxOf_append_eq {xs ys : List ℕ} {x : ℕ} (hx : x ∉ xs) :
    (xs ++ ys).idxOf x = xs.length + ys.idxOf x := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.mem_cons, not_or] at hx
    have hne : (a == x) = false := beq_false_of_ne (Ne.symm hx.1)
    simp only [List.cons_append, List.idxOf_cons, hne, cond_false, List.length_cons]
    rw [ih hx.2]; omega
private theorem list_idxOf_map_strictMono {n : ℕ} (f : ℕ → ℕ)
    (hf : ∀ i j, i < j → f i < f j) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).idxOf (f k) = k := by
  have hinj : ∀ a b, f a = f b → a = b := fun a b hab => by
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · exact absurd hab (Nat.ne_of_lt (hf a b h))
    · rfl
    · exact absurd hab.symm (Nat.ne_of_lt (hf b a h))
  clear hf; induction n with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm
      have hnotin : f k ∉ (List.range k).map f := fun hm => by
        rcases List.mem_map.mp hm with ⟨j, hj, heq⟩; rw [List.mem_range] at hj
        exact absurd (hinj j k heq) (by omega)
      rw [List.range_succ, List.map_append, list_idxOf_append_eq hnotin,
        List.length_map, List.length_range]; simp [List.idxOf_cons_self]
    · have hk' : k < m := by omega
      rw [List.range_succ, List.map_append, List.idxOf_append,
        if_pos (List.mem_map.mpr ⟨k, List.mem_range.mpr hk', rfl⟩), ih hk']
theorem diagMaskSlot_eq_of_search {L mask : ℕ} (hL : 1 ≤ L) : diagMaskSlotCodeVal L mask =
      match ((List.range L).find? (fun j => decide (mask = 2 ^ j))) with
      | some j => j
      | none =>
        match ((List.range (L - 1)).find? (fun j => decide (mask = 2 ^ (j + 2) - 1))) with
        | some j => L + j | none => 2 * L - 1 := by
  have h1 : ∀ a b, a < b → (2 ^ a : ℕ) < 2 ^ b := fun _ _ h => Nat.pow_lt_pow_right (by decide) h
  have h2 : ∀ a b, a < b → 2 ^ (a + 2) - 1 < 2 ^ (b + 2) - 1 := fun a b h => by
    have hp : 2 ^ (a + 2) < 2 ^ (b + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    have h4 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow; omega
  dsimp only [diagMaskSlotCodeVal, diagMaskSlot]; rw [diagMaskList_eq_append L hL]
  cases hf1 : (List.range L).find? (fun j => decide (mask = 2 ^ j)) with
  | some j =>
    have hjM := List.mem_of_find?_eq_some hf1; have hjR := List.mem_range.mp hjM
    have hjEq : mask = 2 ^ j := (by have hp := List.find?_some hf1; simpa using hp); subst hjEq
    have hmem : 2 ^ j ∈ (List.range L).map (fun i => 2 ^ i) := List.mem_map.mpr ⟨j, hjM, rfl⟩
    have hidx : ((List.range L).map (fun i => 2 ^ i) ++
        (List.range (L - 1)).map (fun i => 2 ^ (i + 2) - 1)).idxOf (2 ^ j) = j := by
      rw [List.idxOf_append, if_pos hmem, list_idxOf_map_strictMono (fun i => 2 ^ i) h1 hjR]
    simp [hidx, show j < 2 * L - 1 by omega]
  | none =>
    have hnotin1 : mask ∉ (List.range L).map (fun i => 2 ^ i) := fun hm => by
      rcases List.mem_map.mp hm with ⟨j, hjR, rfl⟩
      have hn := (List.find?_eq_none.mp hf1) j hjR; simp at hn
    rw [list_idxOf_append_eq hnotin1, List.length_map, List.length_range]
    cases hf2 : (List.range (L - 1)).find? (fun j => decide (mask = 2 ^ (j + 2) - 1)) with
    | some j =>
      have hjM := List.mem_of_find?_eq_some hf2; have hjR := List.mem_range.mp hjM
      have hjEq : mask = 2 ^ (j + 2) - 1 := by have hp := List.find?_some hf2; simpa using hp
      subst hjEq; rw [list_idxOf_map_strictMono (fun i => 2 ^ (i + 2) - 1) h2 hjR]
      simp [show L + j < 2 * L - 1 by omega]
    | none =>
      have hnotin2 : mask ∉ (List.range (L - 1)).map (fun i => 2 ^ (i + 2) - 1) := fun hm => by
        rcases List.mem_map.mp hm with ⟨j, hjR, rfl⟩
        have hn := (List.find?_eq_none.mp hf2) j hjR; simp at hn
      have hidx2 : ((List.range (L - 1)).map (fun i => 2 ^ (i + 2) - 1)).idxOf mask = L - 1 := by
        have hnm : ∀ (l : List ℕ), mask ∉ l → l.idxOf mask = l.length := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a tl ih =>
            intro h; simp only [List.mem_cons, not_or] at h
            simp [List.idxOf_cons, beq_false_of_ne (Ne.symm h.1), ih h.2]
        rw [hnm _ hnotin2, List.length_map, List.length_range]
      rw [hidx2, show L + (L - 1) = 2 * L - 1 by omega]; simp
/-- Three-way key comparison (`0`: `<`, `1`: `=`, `2`: `>`) on `probeKey3 w`. -/
def probeKey3Cmp (w : ℕ) (p1 p2 : ProbeTuple) : ℕ :=
  let r1 := memRegionRank p1.reg; let r2 := memRegionRank p2.reg
  let a1 := ramWordMask w p1.addr; let a2 := ramWordMask w p2.addr
  let n1 := ramWordMask w p1.rowNum; let n2 := ramWordMask w p2.rowNum
  if r1 < r2 then 0 else if r2 < r1 then 2
  else if a1 < a2 then 0 else if a2 < a1 then 2
  else if n1 < n2 then 0 else if n2 < n1 then 2 else 1
private theorem cmp3_aux (B r1 r2 a1 a2 n1 n2 : ℕ)
    (ha1 : a1 < B) (ha2 : a2 < B) (hn1 : n1 < B) (hn2 : n2 < B) :
    let c := if r1 < r2 then 0 else if r2 < r1 then 2
      else if a1 < a2 then 0 else if a2 < a1 then 2
      else if n1 < n2 then 0 else if n2 < n1 then 2 else 1
    let k1 := (r1 * B + a1) * B + n1
    let k2 := (r2 * B + a2) * B + n2
    (c = 0 ↔ k1 < k2) ∧ (c = 1 ↔ k1 = k2) ∧ (c < 2 ↔ k1 ≤ k2) := by
  dsimp only
  have hlt_r : ∀ x y ax ay nx ny, x < y → ax < B → nx < B →
      (x * B + ax) * B + nx < (y * B + ay) * B + ny := fun x y ax ay nx ny hxy hax hnx => by
    have : x * B + ax + 1 ≤ y * B + ay := by nlinarith
    nlinarith
  have hlt_a : ∀ r ax ay nx ny, ax < ay → nx < B →
      (r * B + ax) * B + nx < (r * B + ay) * B + ny := fun r ax ay nx ny hax hnx => by nlinarith
  by_cases h1r : r1 < r2
  · have hk := hlt_r r1 r2 a1 a2 n1 n2 h1r ha1 hn1
    rw [if_pos h1r]; exact ⟨⟨fun _ => hk, fun _ => rfl⟩,
      ⟨(fun h => by cases h), fun h => absurd h (Nat.ne_of_lt hk)⟩,
      ⟨fun _ => le_of_lt hk, fun _ => by decide⟩⟩
  rw [if_neg h1r]
  by_cases h2r : r2 < r1
  · have hk := hlt_r r2 r1 a2 a1 n2 n1 h2r ha2 hn2
    rw [if_pos h2r]
    exact ⟨⟨(fun h => by cases h), fun h => absurd h (Nat.not_lt.mpr (le_of_lt hk))⟩,
      ⟨(fun h => by cases h), fun h => absurd h.symm (Nat.ne_of_lt hk)⟩,
      ⟨fun h => by omega, fun h => absurd h (Nat.not_le.mpr hk)⟩⟩
  rw [if_neg h2r]; have hre : r1 = r2 := by omega
  subst hre
  by_cases h1a : a1 < a2
  · have hk := hlt_a r1 a1 a2 n1 n2 h1a hn1
    rw [if_pos h1a]; exact ⟨⟨fun _ => hk, fun _ => rfl⟩,
      ⟨(fun h => by cases h), fun h => absurd h (Nat.ne_of_lt hk)⟩,
      ⟨fun _ => le_of_lt hk, fun _ => by decide⟩⟩
  rw [if_neg h1a]
  by_cases h2a : a2 < a1
  · have hk := hlt_a r1 a2 a1 n2 n1 h2a hn2
    rw [if_pos h2a]
    exact ⟨⟨(fun h => by cases h), fun h => absurd h (Nat.not_lt.mpr (le_of_lt hk))⟩,
      ⟨(fun h => by cases h), fun h => absurd h.symm (Nat.ne_of_lt hk)⟩,
      ⟨fun h => by omega, fun h => absurd h (Nat.not_le.mpr hk)⟩⟩
  rw [if_neg h2a]; have hae : a1 = a2 := by omega
  subst hae
  by_cases h1n : n1 < n2
  · rw [if_pos h1n]; exact ⟨⟨fun _ => Nat.add_lt_add_left h1n _, fun _ => rfl⟩,
      ⟨(fun h => by cases h), fun h => by omega⟩,
      ⟨fun _ => Nat.add_le_add_left (le_of_lt h1n) _, fun _ => by decide⟩⟩
  rw [if_neg h1n]
  by_cases h2n : n2 < n1
  · rw [if_pos h2n]; exact ⟨⟨(fun h => by cases h), fun h => by omega⟩,
      ⟨(fun h => by cases h), fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
  rw [if_neg h2n]; have hne : n1 = n2 := by omega
  subst hne
  exact ⟨⟨(fun h => by cases h), fun h => absurd h (Nat.lt_irrefl _)⟩,
    ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => le_rfl, fun _ => by decide⟩⟩
theorem probeKey3Cmp_spec (w : ℕ) (p1 p2 : ProbeTuple) :
    (probeKey3Cmp w p1 p2 = 0 ↔ probeKey3 w p1 < probeKey3 w p2) ∧
    (probeKey3Cmp w p1 p2 = 1 ↔ probeKey3 w p1 = probeKey3 w p2) ∧
    (probeKey3Cmp w p1 p2 < 2 ↔ probeKey3 w p1 ≤ probeKey3 w p2) :=
  cmp3_aux (2 ^ w) _ _ _ _ _ _ (Nat.mod_lt _ (pow_pos (by decide : 0 < 2) w))
    (Nat.mod_lt _ (pow_pos (by decide : 0 < 2) w))
    (Nat.mod_lt _ (pow_pos (by decide : 0 < 2) w))
    (Nat.mod_lt _ (pow_pos (by decide : 0 < 2) w))
private theorem pow_le_pow_1300 (b : ℕ) (hb : 0 < b) : b ^ 201 ≤ b ^ 1300 :=
  pow_le_pow_right₀ hb (by decide)
theorem targetW_diag_bounds (M : ℕ) : 2 ^ 200 * (M + 1) < 2 ^ targetW M ∧
    2 * (64 * Nat.clog 2 (M / 2 + 2)) + 5 < targetW M ∧
    2 ^ (64 * Nat.clog 2 (M / 2 + 2) + 2) < 2 ^ targetW M := by
  have h200 : 2 ^ 200 * (M + 1) < 2 ^ targetW M := by
    have h1 : 2 ^ 200 ≤ (M + 2) ^ 200 := Nat.pow_le_pow_left (Nat.le_add_left 2 M) 200
    have h2 : 2 ^ 200 * (M + 1) < (M + 2) ^ 200 * (M + 2) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ h1)
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos (M + 1)) 200))
    have h2' : 2 ^ 200 * (M + 1) < (M + 2) ^ 201 :=
      lt_of_lt_of_le h2 (le_of_eq (pow_succ (M + 2) 200).symm)
    have h3 : (M + 2) ^ 201 ≤ (M + 2) ^ 1300 := pow_le_pow_1300 (M + 2) (Nat.succ_pos (M + 1))
    exact lt_of_lt_of_le h2' (le_trans h3 (pow_targetW_ge M))
  have hclog : Nat.clog 2 (M / 2 + 2) ≤ Nat.clog 2 (M + 2) := Nat.clog_mono_right 2 (by omega)
  have hwLt : 2 * (64 * Nat.clog 2 (M / 2 + 2)) + 5 < targetW M := by
    dsimp only [targetW]; omega
  have hwLt2 : 64 * Nat.clog 2 (M / 2 + 2) + 2 < targetW M := by
    clear h200 hclog; omega
  exact ⟨h200, hwLt, Nat.pow_lt_pow_right (by decide) hwLt2⟩
/-- `ArrOk` for a bit-array in memory storing `0/1` words representing `f : ℕ → Bool`. -/
def BoolArrOk (cfg : MiniCfg) (mem : List ℕ) (ptr len : ℕ) (f : ℕ → Bool) : Prop :=
  ArrOk cfg mem ptr ((List.range len).map fun i => if f i then 1 else 0)
theorem boolArrOk_get {cfg : MiniCfg} {mem : List ℕ} {ptr len : ℕ} {f : ℕ → Bool}
    (hb : BoolArrOk cfg mem ptr len f) {i : ℕ} (hi : i < len) :
    ptr + i < mem.length ∧ ptr + i ≠ cfg.M ∧ mem.getD (ptr + i) 0 = if f i then 1 else 0 := by
  have hL : ((List.range len).map fun j => if f j then 1 else 0).length = len := by
    simp only [List.length_map, List.length_range]
  have h1 := hb.1; have h2 := hb.2.2 i (by rw [hL]; exact hi)
  rw [List.getD_eq_getElem?_getD, List.getElem_map, List.getElem_range] at h2
  exact ⟨by rw [hL] at h1; omega, h2.1, by simpa using h2.2.1⟩
theorem boolArrOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {ptr len : ℕ} {f : ℕ → Bool} (hfr : MemFrame cfg.M Mut s0 s1)
    (hdisj : ∀ j, j < len → ¬ Mut (ptr + j)) (hb : BoolArrOk cfg s0.mem ptr len f) :
    BoolArrOk cfg s1.mem ptr len f :=
  arrOk_frameDisj hfr (fun j hj => hdisj j (by simpa using hj)) hb
theorem boolArrOk_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState} {ptr len : ℕ} {f : ℕ → Bool}
    (hfr : MemFrame cfg.M (fun _ => False) s0 s1) (hb : BoolArrOk cfg s0.mem ptr len f) :
    BoolArrOk cfg s1.mem ptr len f := arrOk_frameFalse hfr hb
theorem decodeProbeTuple_iff_vec (vec : ℕ → ℕ) (off : ℕ) :
    ((decodeProbeTuple vec off).isSome ↔ vec off < 4 ∧ vec (off + 3) < 2) ∧
    (∀ p, decodeProbeTuple vec off = some p →
      memRegionRank p.reg = vec off ∧ p.addr = vec (off + 1) ∧ p.rowNum = vec (off + 2) ∧
      (if p.isWrite then 1 else 0) = vec (off + 3) ∧ p.val = vec (off + 4)) := by
  dsimp only [decodeProbeTuple]; cases hr : decodeMemRegion (vec off) with
  | none =>
    have hge : 4 ≤ vec off := by
      by_contra hlt
      rcases (by omega : vec off = 0 ∨ vec off = 1 ∨ vec off = 2 ∨ vec off = 3) with
        h | h | h | h <;> simp [h, decodeMemRegion] at hr
    exact ⟨⟨(fun h => by cases h), fun h => absurd h.1 (by omega)⟩,
      fun _ hp => by cases hp⟩
  | some reg =>
    have hreg : memRegionRank reg = vec off ∧ vec off < 4 := by
      match h : vec off with
      | 0 => rw [h] at hr; cases hr; exact ⟨rfl, by decide⟩
      | 1 => rw [h] at hr; cases hr; exact ⟨rfl, by decide⟩
      | 2 => rw [h] at hr; cases hr; exact ⟨rfl, by decide⟩
      | 3 => rw [h] at hr; cases hr; exact ⟨rfl, by decide⟩
      | _ + 4 => rw [h] at hr; simp [decodeMemRegion] at hr
    by_cases hiw : vec (off + 3) < 2
    · simp only [hiw, ↓reduceIte, Option.isSome_some, true_iff, Option.some.injEq]
      refine ⟨⟨hreg.2, trivial⟩, fun p hp => ?_⟩; subst hp; refine ⟨hreg.1, rfl, rfl, ?_, rfl⟩
      rcases (by omega : vec (off + 3) = 0 ∨ vec (off + 3) = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp [hiw]
/-- Predicate stating `5` words at `mem[pPtr .. pPtr + 4]` decode cleanly to `p`. -/
def ProbeMemOk (cfg : MiniCfg) (mem : List ℕ) (pPtr : ℕ) (p : ProbeTuple) : Prop :=
  pPtr + 5 ≤ mem.length ∧ (∀ t, t < 5 → pPtr + t ≠ cfg.M) ∧
    decodeProbeTuple (fun off => mem.getD (pPtr + off) 0) 0 = some p
theorem probeMemOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {pPtr : ℕ} {p : ProbeTuple} (hfr : MemFrame cfg.M Mut s0 s1)
    (hdisj : ∀ t, t < 5 → ¬ Mut (pPtr + t)) (hp : ProbeMemOk cfg s0.mem pPtr p) :
    ProbeMemOk cfg s1.mem pPtr p := by
  refine ⟨le_trans hp.1 hfr.1, hp.2.1, ?_⟩
  have h5 : ∀ off, off < 5 → s1.mem.getD (pPtr + off) 0 = s0.mem.getD (pPtr + off) 0 :=
    fun off hoff => memFrame_getD hfr (by have := hp.1; omega) (hdisj off hoff) (hp.2.1 off hoff)
  have hd : decodeProbeTuple (fun off => s1.mem.getD (pPtr + off) 0) 0 =
      decodeProbeTuple (fun off => s0.mem.getD (pPtr + off) 0) 0 := by
    dsimp only [decodeProbeTuple]
    rw [h5 0 (by decide), h5 1 (by decide), h5 2 (by decide), h5 3 (by decide), h5 4 (by decide)]
  rw [hd]; exact hp.2.2
theorem probeMemOk_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState} {pPtr : ℕ} {p : ProbeTuple}
    (hfr : MemFrame cfg.M (fun _ => False) s0 s1) (hp : ProbeMemOk cfg s0.mem pPtr p) :
    ProbeMemOk cfg s1.mem pPtr p := probeMemOk_frameDisj hfr (fun _ _ h => h) hp
theorem probeTuple_eq_iff_words {p1 p2 : ProbeTuple} :
    p1 = p2 ↔ memRegionRank p1.reg = memRegionRank p2.reg ∧ p1.addr = p2.addr ∧
      p1.rowNum = p2.rowNum ∧ p1.isWrite = p2.isWrite ∧ p1.val = p2.val := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨hr, ha, hn, hw, hv⟩
    cases r1 : p1.reg <;> cases r2 : p2.reg <;>
      simp only [r1, r2, memRegionRank] at hr <;> try omega
    all_goals cases p1; cases p2; simp only [ProbeTuple.mk.injEq]
    all_goals exact ⟨r1.trans r2.symm, ha, hn, hw, hv⟩
theorem decodeRAMStateVec_iff_vec (vec : ℕ → ℕ) : ((decodeRAMStateVec vec).isSome ↔
      vec 17 < 6 ∧ vec 23 < 2 ∧ vec 24 < 2 ∧ (if vec 23 = 1 then
        (∀ r, r < 16 → vec r = 0) ∧ (∀ b, b < 5 → vec (18 + b) = 0) ∧
        vec 16 = 0 ∧ vec 17 = 0 ∧ vec 24 = 0 else
        (∀ b, b < 5 → vec 17 ≤ b → vec (18 + b) = 0) ∧ (vec 24 = 1 → vec 17 = 5 ∧ vec 18 = 14))) ∧
    (∀ st, decodeRAMStateVec vec = some st →
      (∀ r : Fin 16, st.regs r = vec r.val) ∧ st.pc = vec 16 ∧ st.phase.val = vec 17 ∧
      (∀ b : Fin 5, st.buf b = vec (18 + b.val)) ∧
      (if st.padded then 1 else 0) = vec 23 ∧ (st.halted = some true ↔ st.padded = true)) := by
  dsimp only [decodeRAMStateVec]; by_cases hph : vec 17 < 6 ∧ vec 23 < 2 ∧ vec 24 < 2
  · rw [dif_pos hph]; by_cases hpad : vec 23 = 1
    · rw [if_pos (beq_iff_eq.mpr hpad)]
      have hzr : ((List.finRange 16).all fun r => decide (vec r.val = 0)) = true ↔
          ∀ r, r < 16 → vec r = 0 := by
        simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
        exact ⟨fun h r hr => h ⟨r, hr⟩, fun h r => h r.val r.isLt⟩
      have hzb : ((List.finRange 5).all fun b => decide (vec (18 + b.val) = 0)) = true ↔
          ∀ b, b < 5 → vec (18 + b) = 0 := by
        simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
        exact ⟨fun h b hb => h ⟨b, hb⟩, fun h b => h b.val b.isLt⟩
      split_ifs with hc
      · constructor
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.isSome_some, true_iff, hpad]
          exact ⟨hph.1, by decide, hph.2.2, hzr.mp hc.1.1, hzb.mp hc.1.2,
            hc.2.1, hc.2.2.1, hc.2.2.2⟩
        · intro st hst; cases hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          refine ⟨fun r => (hzr.mp hc.1.1 r.val r.isLt).symm, hc.2.1.symm, hc.2.2.1.symm,
            fun b => (hzb.mp hc.1.2 b.val b.isLt).symm, by simp [hpad], by simp⟩
      · constructor
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, hpad]
          rintro ⟨_, _, _, h1, h2, h3, h4, h5⟩; apply hc
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hzr.mpr h1, hzb.mpr h2⟩, h3, h4, h5⟩
        · intro _ hst; cases hst
    · rw [if_neg (by simp [beq_false_of_ne hpad]), if_neg hpad]
      set bz := (List.finRange 5).all fun b =>
        if vec 17 ≤ b.val then decide (vec (18 + b.val) = 0) else true
      set co := if (vec 24 == 1) = true then
        decide (vec 17 = 5) && decide (decodeRAMOpcode (vec 18) = some RAMOpcode.choice) else true
      have hbz : bz = true ↔ ∀ b, b < 5 → vec 17 ≤ b → vec (18 + b) = 0 := by
        simp only [bz, List.all_eq_true, List.mem_finRange, true_implies]; constructor
        · intro h b hb hle; exact of_decide_eq_true (by simpa [hle] using h ⟨b, hb⟩)
        · intro h b; split_ifs with hle
          · exact decide_eq_true (h b.val b.isLt hle)
          · rfl
      have hco : co = true ↔ (vec 24 = 1 → vec 17 = 5 ∧ vec 18 = 14) := by
        dsimp only [co]; by_cases hc24 : vec 24 = 1
        · rw [if_pos (beq_iff_eq.mpr hc24), Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          have hch : decodeRAMOpcode (vec 18) = some RAMOpcode.choice ↔ vec 18 = 14 := by
            cases h18 : vec 18 with
            | zero => simp [decodeRAMOpcode]
            | succ n =>
              rcases (by omega : n < 13 ∨ n = 13 ∨ n ≥ 14) with h | rfl | h
              · interval_cases n <;> simp [decodeRAMOpcode]
              · simp [decodeRAMOpcode]
              · rcases (by omega : n = 14 ∨ n = 15 ∨ n ≥ 16) with rfl | rfl | h'
                · simp [decodeRAMOpcode]
                · simp [decodeRAMOpcode]
                · obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
                  simp [decodeRAMOpcode]
          rw [hch]; simp [hc24]
        · simp [beq_false_of_ne hc24, hc24]
      change ((if (bz && co) = true then _ else none).isSome ↔ _) ∧ _
      by_cases hc : (bz && co) = true
      · rw [if_pos hc]; constructor
        · simp only [Bool.and_eq_true] at hc; simp only [Option.isSome_some, true_iff]
          exact ⟨hph.1, hph.2.1, hph.2.2, hbz.mp hc.1, hco.mp hc.2⟩
        · intro st hst; cases hst
          exact ⟨fun _ => rfl, rfl, rfl, fun _ => rfl,
            by simp [show vec 23 = 0 by omega], by simp⟩
      · rw [if_neg hc]; constructor
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨_, _, _, h1, h2⟩; apply hc
          simp only [Bool.and_eq_true]; exact ⟨hbz.mpr h1, hco.mpr h2⟩
        · intro _ hst; cases hst
  · rw [dif_neg hph]
    exact ⟨⟨fun h => by simp at h, fun h => False.elim (hph ⟨h.1, h.2.1, h.2.2.1⟩)⟩,
      fun _ h => by cases h⟩
theorem decodeRAMStateVec_inj {v1 v2 : ℕ → ℕ} {st1 st2 : RAMState}
    (h1 : decodeRAMStateVec v1 = some st1) (h2 : decodeRAMStateVec v2 = some st2) :
    st1 = st2 ↔ ∀ j, j < 24 → v1 j = v2 j := by
  have d1 := (decodeRAMStateVec_iff_vec v1).2 st1 h1
  have d2 := (decodeRAMStateVec_iff_vec v2).2 st2 h2; constructor
  · intro heq j hj
    rcases (by omega : j < 16 ∨ j = 16 ∨ j = 17 ∨ (18 ≤ j ∧ j < 23) ∨ j = 23) with
      h | rfl | rfl | h | rfl
    · rw [← d1.1 ⟨j, h⟩, ← d2.1 ⟨j, h⟩, heq]
    · rw [← d1.2.1, ← d2.2.1, heq]
    · rw [← d1.2.2.1, ← d2.2.2.1, heq]
    · have e1 := d1.2.2.2.1 ⟨j - 18, by omega⟩; have e2 := d2.2.2.2.1 ⟨j - 18, by omega⟩
      rw [show 18 + (j - 18) = j by omega] at e1 e2; rw [← e1, ← e2, heq]
    · rw [← d1.2.2.2.2.1, ← d2.2.2.2.2.1, heq]
  · intro hall
    have hph1 : st1.phase.val = st2.phase.val := by
      rw [d1.2.2.1, d2.2.2.1]; exact hall 17 (by decide)
    have hpad1 : st1.padded = st2.padded := by
      have hp := (d1.2.2.2.2.1.trans (hall 23 (by decide))).trans d2.2.2.2.2.1.symm
      cases b1 : st1.padded <;> cases b2 : st2.padded <;> simp [b1, b2] at hp ⊢
    have hh : ∀ v (s : RAMState), decodeRAMStateVec v = some s →
        s.halted = if s.padded then some true else none := fun v s hs => by
      dsimp only [decodeRAMStateVec] at hs; split_ifs at hs <;> cases hs <;> rfl
    have hhal1 : st1.halted = st2.halted := by rw [hh v1 st1 h1, hh v2 st2 h2, hpad1]
    cases st1; cases st2; simp only [RAMState.mk.injEq]
    refine ⟨funext fun r => (d1.1 r).trans ((hall r.val (by omega)).trans (d2.1 r).symm),
      (d1.2.1.trans (hall 16 (by decide))).trans d2.2.1.symm, Fin.ext hph1, funext fun b =>
        (d1.2.2.2.1 b).trans ((hall (18 + b.val) (by omega)).trans (d2.2.2.2.1 b).symm),
      hpad1, hhal1⟩
theorem readBigEndian_mod_two (w : ℕ) (hw : 1 ≤ w) (f : ℕ → Bool) (off : ℕ) :
    readBigEndian w f off % 2 = if f (off + (w - 1)) then 1 else 0 := by
  cases w with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel, readBigEndian_step_add]
    cases hb : f (off + k) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
theorem readFinBE_eq_readBE_slice {n : ℕ} (dataBits : ℕ → Bool) (dataBase len off : ℕ) :
    readFinBE (fun j : Fin n => dataBits (dataBase + j.val)) len off =
      readBigEndian len (fun i => if i < n then dataBits (dataBase + i) else false) off := by
  dsimp only [readFinBE]; congr 1
theorem diagXorCommCheck_flat_iff {L u rowWords : ℕ} (hL : 1 ≤ L)
    (slotWord : ℕ → ℕ → ℕ → ℕ) : diagXorCommCheck
        (fun (j : Fin u) (d : Fin rowWords) => slotWord j.val 0 d.val)
        (fun (j : Fin u) (d : Fin rowWords) => slotWord j.val 1 d.val)
        (fun (j : Fin u) (m : Fin (2 * L - 1)) (d : Fin rowWords) =>
          slotWord j.val (2 + 2 * m.val) d.val) = true ↔
      ∀ j, j < u → ∀ k, k < 2 * L → ∀ d, d < rowWords →
        slotWord j (if k = 0 then 1 else 2 * k) d = slotWord j 0 d := by
  dsimp only [diagXorCommCheck]; simp only [List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_finRange, true_implies]
  constructor
  · intro h j hj k hk d hd; have h1 := h ⟨j, hj⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact (h1.1 ⟨d, hd⟩).symm
    · simp only [Nat.ne_of_gt hkpos, ↓reduceIte]; have hm := h1.2 ⟨k - 1, by omega⟩ ⟨d, hd⟩
      rwa [show 2 + 2 * (k - 1) = 2 * k by omega] at hm
  · intro h j
    refine ⟨fun d => (h j.val j.isLt 0 (by omega) d.val d.isLt).symm, fun m d => ?_⟩
    have hm := h j.val j.isLt (m.val + 1) (by omega) d.val d.isLt
    simpa [show m.val + 1 ≠ 0 by omega, show 2 * (m.val + 1) = 2 + 2 * m.val by omega] using hm
theorem bitonicSchedule_tri_idx {L lIdx : ℕ} (hl : lIdx < Compression.bitonicLayerCount L) :
    ∃ span step, span < L ∧ step ≤ span ∧ lIdx = span * (span + 1) / 2 + step := by
  have h1 : ∀ M, ∀ l < M * (M + 1) / 2,
      ∃ sp st, sp < M ∧ st ≤ sp ∧ l = sp * (sp + 1) / 2 + st := by
    intro M; induction M with
    | zero => intro _ h; simp at h
    | succ k ih =>
      intro l hl'
      have hdiv : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have hm : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
        rw [hm, Nat.add_mul_div_left _ _ (by decide)]
      rw [hdiv] at hl'; by_cases hlt : l < k * (k + 1) / 2
      · obtain ⟨sp, st, hsp, hst, rfl⟩ := ih l hlt
        exact ⟨sp, st, Nat.lt_succ_of_lt hsp, hst, rfl⟩
      · refine ⟨k, l - k * (k + 1) / 2, Nat.lt_succ_self k, by omega, by omega⟩
  exact h1 L lIdx (by simpa [Compression.bitonicLayerCount] using hl)
theorem checkJobStreamWith_fuel_ge (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k : ℕ) (outBits : ℕ → Bool) (totBits : ℕ) :
    ∀ f1 f2 pos, totBits - pos + 1 ≤ f1 → totBits - pos + 1 ≤ f2 →
      checkJobStreamWith qOracle w k outBits totBits pos f1 =
        checkJobStreamWith qOracle w k outBits totBits pos f2 := by
  intro f1; induction f1 with
  | zero => intro _ _ hf1; omega
  | succ f1' ih =>
    intro f2 pos hf1 hf2; rcases Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0) with ⟨f2', rfl⟩
    dsimp only [checkJobStreamWith]; by_cases hEq : pos = totBits
    · simp [hEq]
    · by_cases hLt : pos < totBits
      · by_cases hOut : outBits pos = false
        · simp [hEq, hLt, hOut]
        · by_cases hW : pos + 1 + w ≤ totBits
          · by_cases hLen : readBigEndian w outBits (pos + 1) ≤ k ∧
                pos + 1 + w + readBigEndian w outBits (pos + 1) ≤ totBits
            · simp only [if_neg hEq, if_pos hLt, if_neg hOut, if_pos hW, if_pos hLen]
              congr 1; apply ih <;> omega
            · simp [hEq, hLt, hOut, hW, hLen]
          · simp [hEq, hLt, hOut, hW]
      · simp [hEq, hLt]
theorem checkJobStreamWith_fuel_mono (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k : ℕ) (outBits : ℕ → Bool) (totBits pos f1 f2 : ℕ)
    (hf : totBits - pos + 1 ≤ f1) (hle : f1 ≤ f2) :
    checkJobStreamWith qOracle w k outBits totBits pos f1 =
      checkJobStreamWith qOracle w k outBits totBits pos f2 :=
  checkJobStreamWith_fuel_ge qOracle w k outBits totBits f1 f2 pos hf (le_trans hf hle)
theorem checkJobStreamWith_fuel_iff (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k : ℕ) (outBits : ℕ → Bool) (totBits pos f : ℕ)
    (hf : totBits - pos + 1 ≤ f) : checkJobStreamWith qOracle w k outBits totBits pos f =
      checkJobStreamWith qOracle w k outBits totBits pos (totBits + 1) :=
  checkJobStreamWith_fuel_ge qOracle w k outBits totBits f (totBits + 1) pos hf (by omega)
theorem decodeRAMStateVec_eq_ramInit_iff {vec : ℕ → ℕ} {st : RAMState}
    (hd : decodeRAMStateVec vec = some st) : st = ramInitState ↔ ∀ t, t < 24 → vec t = 0 := by
  have hinfo := (decodeRAMStateVec_iff_vec vec).2 st hd; constructor
  · rintro rfl t ht
    rcases (by omega : t < 16 ∨ t = 16 ∨ t = 17 ∨ (18 ≤ t ∧ t < 23) ∨ t = 23) with
      ht16 | rfl | rfl | ⟨ht18, ht23⟩ | rfl
    · rw [← hinfo.1 ⟨t, ht16⟩]; rfl
    · rw [← hinfo.2.1]; rfl
    · rw [← hinfo.2.2.1]; rfl
    · have hb := hinfo.2.2.2.1 ⟨t - 18, by omega⟩
      rw [show 18 + (t - 18) = t by omega] at hb; rw [← hb]; rfl
    · exact hinfo.2.2.2.2.1.symm
  · intro hz
    have hnp : st.padded = false := by
      have hp := hinfo.2.2.2.2.1; rw [hz 23 (by decide)] at hp
      cases hb : st.padded <;> simp [hb] at hp ⊢
    have hdnone : st.halted = none := by
      have hh : st.halted = if st.padded then some true else none := by
        dsimp only [decodeRAMStateVec] at hd; split_ifs at hd <;> cases hd <;> rfl
      rw [hh, hnp]; rfl
    cases st; dsimp only [ramInitState] at hinfo hnp hdnone ⊢
    congr 1
    · funext r; exact (hinfo.1 r).trans (hz r.val (by omega))
    · exact hinfo.2.1.trans (hz 16 (by decide))
    · exact Fin.ext (hinfo.2.2.1.trans (hz 17 (by decide)))
    · funext b; exact (hinfo.2.2.2.1 b).trans (hz (18 + b.val) (by omega))
theorem probeEq_of_memOk {cfg : MiniCfg} {m : List ℕ} {p1Ptr p2Ptr : ℕ} {p1 p2 : ProbeTuple}
    (hp1 : ProbeMemOk cfg m p1Ptr p1) (hp2 : ProbeMemOk cfg m p2Ptr p2) :
    p1 = p2 ↔ ∀ t, t < 5 → m.getD (p1Ptr + t) 0 = m.getD (p2Ptr + t) 0 := by
  have d1 := (decodeProbeTuple_iff_vec _ 0).2 p1 hp1.2.2
  have d2 := (decodeProbeTuple_iff_vec _ 0).2 p2 hp2.2.2; rw [probeTuple_eq_iff_words]; constructor
  · rintro ⟨hr, ha, hn, hw, hv⟩ t ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [← d1.1, ← d2.1, hr]
    · rw [← d1.2.1, ← d2.2.1, ha]
    · rw [← d1.2.2.1, ← d2.2.2.1, hn]
    · rw [← d1.2.2.2.1, ← d2.2.2.2.1, hw]
    · rw [← d1.2.2.2.2, ← d2.2.2.2.2, hv]
  · intro heq
    refine ⟨by rw [d1.1, heq 0 (by decide), d2.1], by rw [d1.2.1, heq 1 (by decide), d2.2.1],
      by rw [d1.2.2.1, heq 2 (by decide), d2.2.2.1], ?_,
      by rw [d1.2.2.2.2, heq 4 (by decide), d2.2.2.2.2]⟩
    have hw : (if p1.isWrite then 1 else 0) = if p2.isWrite then 1 else 0 := by
      rw [d1.2.2.2.1, heq 3 (by decide), d2.2.2.2.1]
    cases b1 : p1.isWrite <;> cases b2 : p2.isWrite <;> simp [b1, b2] at hw ⊢

end DiagPure

section DiagCombinators
/-- Sequence a list of `MiniInstr` blocks cleanly. -/
def dgSeqs : List (List MiniInstr) → List MiniInstr
  | [] => [] | [b] => b | b :: bs => seqMini b (dgSeqs bs)
theorem dgSeqMini_assoc (b1 b2 b3 : List MiniInstr) :
    seqMini (seqMini b1 b2) b3 = seqMini b1 (seqMini b2 b3) := by
  simp only [seqMini, shiftMiniBlock, List.map_append, List.map_map, List.append_assoc,
    List.length_append, List.length_map]
  congr 1; congr 1; apply List.map_congr_left; rintro ⟨op, imm⟩ _
  simp only [Function.comp_apply]
  cases op <;> simp only [shiftMiniLocal] <;> first | rfl | (congr 1; omega)
theorem dgSeqs_append (xs ys : List (List MiniInstr)) (hx : xs ≠ []) (hy : ys ≠ []) :
    dgSeqs (xs ++ ys) = seqMini (dgSeqs xs) (dgSeqs ys) := by
  induction xs with
  | nil => exact absurd rfl hx
  | cons a tl ih => cases tl with
    | nil => cases ys with | nil => exact absurd rfl hy | cons b ys' => rfl
    | cons b tl' =>
      change seqMini a (dgSeqs ((b :: tl') ++ ys)) =
        seqMini (seqMini a (dgSeqs (b :: tl'))) (dgSeqs ys)
      rw [ih (List.cons_ne_nil _ _), dgSeqMini_assoc]
/-- Set local `i` to expression `e`. -/
def dgSet {K : ℕ} (i : Fin K) (e : MiniExpr K) : List MiniInstr :=
  seqMini (e.compile 0) (setLocalProg 0 i.1)
/-- Allocate `lenE` words and store pointer into local `i`. -/
def dgAlloc {K : ℕ} (i : Fin K) (lenE : MiniExpr K) : List MiniInstr :=
  seqMini (lenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1))
/-- Store `valE` into address `addrE`. -/
def dgStore {K : ℕ} (addrE valE : MiniExpr K) : List MiniInstr :=
  seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩])
/-- Call subroutine `off` with `argEs` and store return word into `iOut`. -/
def dgCall {K : ℕ} (off : ℕ) (iOut : Fin K) (argEs : List (MiniExpr K)) : List MiniInstr :=
  seqMini (compileArgs 0 argEs) (seqMini [⟨.call, off⟩] (setLocalProg 0 iOut.1))
/-- Generic `setLocal` step inside `MutFrameInv cfg Mut (fun _ => False)`. -/
theorem dgSet_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {i : Fin K} {e : MiniExpr K} {P Q : MiniState → Prop} {Δ Δ' maxT : ℕ}
    (hmE : e.memCost + 10 ≤ Δ') (htE : e.timeCost + 5 ≤ maxT) (hP : ∀ s, P s → ∃ env,
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 14 ≤ cfg.maxMem ∧
      (∀ s', MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env i (e.eval cfg witBits s.mem env)) vs cs (Δ + Δ') s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → Q s')) :
    MiniStateOk lib (dgSet i e) cfg dataBits witBits P Q maxT :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h) htE
    (mutStateOk_setVar (i := i) (e := e) (envOf := readEnv fp K) (Δ := Δ)
      (fun s hp => by
        obtain ⟨env, hmf, hsf, hmx, _⟩ := hP s hp
        rw [miniFrameOk_readEnv_eq hmf.1]; exact ⟨hmf, hsf, hmx⟩)
      (fun s s' hp hf' hfr => by
        obtain ⟨env, hmf, _, _, hq⟩ := hP s hp; rw [miniFrameOk_readEnv_eq hmf.1] at hf'
        exact hq s' (mutFrameInv_mono_delta (by omega) hf') hfr))
/-- Generic `alloc` step inside `MutFrameInv cfg Mut (fun _ => False)`. -/
theorem dgAlloc_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {i : Fin K} {lenE : MiniExpr K} {P Q : MiniState → Prop} {Δ len maxM maxT : ℕ}
    (hmB : lenE.memCost + 22 ≤ maxM) (htE : lenE.timeCost + 10 ≤ maxT) (hP : ∀ s, P s → ∃ env,
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      lenE.safe cfg witBits s.mem env ∧ lenE.eval cfg witBits s.mem env = len ∧
      s.mem.length + len + maxM ≤ cfg.maxMem ∧
      (∀ s' ptr, MutFrameInv cfg (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + len)) (fun _ => False)
          dataBits witBits fp K s0 (Function.update env i ptr) vs cs (Δ + len + maxM) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        s.mem.length ≤ ptr → ptr + len ≤ s'.mem.length → Q s')) :
    MiniStateOk lib (dgAlloc i lenE) cfg dataBits witBits P Q maxT :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    (mutStateOk_allocSet_le (i := i) (lenE := lenE) (envOf := readEnv fp K) (Δ := Δ)
      (fun s hp => by
        obtain ⟨env, hmf, hsf, hev, hmx, _⟩ := hP s hp
        rw [miniFrameOk_readEnv_eq hmf.1, hev]; exact ⟨hmf, hsf, by omega⟩)
      (fun s s' ptr hp hp1 hpLen hf' hfr _ => by
        obtain ⟨env, hmf, _, hev, _, hq⟩ := hP s hp
        rw [miniFrameOk_readEnv_eq hmf.1, hev] at hf' hpLen
        exact hq s' ptr (mutFrameInv_mono_delta (by omega) hf') hfr hp1 hpLen))
/-- Generic `store` step inside `MutFrameInv cfg Mut (fun _ => False)` on newly allocated slots. -/
theorem dgStore_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {addrE valE : MiniExpr K} {P Q : MiniState → Prop} {Δ Δ' maxM maxT : ℕ}
    (hmM : addrE.memCost + valE.memCost + 12 ≤ maxM) (hmD : addrE.memCost + valE.memCost + 10 ≤ Δ')
    (htE : addrE.timeCost + valE.timeCost + 5 ≤ maxT) (hP : ∀ s, P s → ∃ env,
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      addrE.safe cfg witBits s.mem env ∧ valE.safe cfg witBits s.mem env ∧
      s.mem.length + maxM ≤ cfg.maxMem ∧ let addr := addrE.eval cfg witBits s.mem env
      let val := valE.eval cfg witBits s.mem env
      Mut addr ∧ ¬ (fp ≤ addr ∧ addr < fp + K) ∧ s0.mem.length ≤ addr ∧
      addr < s.mem.length ∧
      (∀ s', MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs (Δ + Δ') s' →
        s.mem.length ≤ s'.mem.length →
        (∀ a, a < s.mem.length → a ≠ addr → a ≠ cfg.M → s'.mem[a]? = s.mem[a]?) →
        s'.mem[addr]? = some val → Q s')) :
    MiniStateOk lib (dgStore addrE valE) cfg dataBits witBits P Q maxT :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
    (mutStateOk_store_le (addrE := addrE) (valE := valE) (envOf := readEnv fp K) (Δ := Δ)
      (fun s hp => by
        obtain ⟨env, hmf, ha, hv, hmx, hmut, hnout, hs0a, hal, _⟩ := hP s hp
        rw [miniFrameOk_readEnv_eq hmf.1]
        exact ⟨hmf, ha, hv, by omega, hmut, hnout, Or.inr hs0a, hal⟩)
      (fun s s' hp hf' hsl' _ hpres hval' => by
        obtain ⟨env, hmf, _, _, _, _, _, _, _, hq⟩ := hP s hp
        rw [miniFrameOk_readEnv_eq hmf.1] at hf' hpres hval'
        exact hq s' (mutFrameInv_mono_delta (by omega) hf') hsl' hpres hval'))
/-- Generic `MiniSubSpec` call inside `MutFrameInv cfg Mut (fun _ => False)`. -/
theorem dgCall_ok {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {PreMem : List ℕ → List ℕ → Prop} {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hPreFrame : ∀ (m0 m1 : MiniState) a, MemFrame cfg.M (fun _ => False) m0 m1 →
      PreMem m0.mem a → PreMem m1.mem a) (hPrePush : ∀ (m : MiniState) a vs0 cs0 pc0,
      MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits { m with pc := pc0 } (a ++ vs0) cs0 →
      PreMem m.mem a → PreMem (miniCallPush cfg.M (pc0 + 1) m).mem a)
    (hPostFrame : ∀ (m0 m1 m2 : MiniState) a res,
      MemFrame cfg.M (fun _ => False) m0 m1 → MemFrame cfg.M (fun _ => False) m1 m2 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (hPostSet : ∀ (m0 m1 m2 : MiniState) a res, cfg.minAddr ≤ fp → fp + K ≤ m0.mem.length →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2 →
      PostMem m0.mem a m1.mem res → PostMem m0.mem a m2.mem res)
    (hResOne : ∀ m0 args m1 res, PostMem m0 args m1 res → res.length = 1)
    {iOut : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop}
    {Δ maxExtra maxTime maxΔ maxT : ℕ} (hAM : argsMemCost argEs + maxExtra + 20 ≤ maxΔ)
    (hAT : argsTimeCost argEs + maxTime + 7 ≤ maxT)
    (hP : ∀ s, P s → ∃ env, let args := evalArgs cfg witBits s.mem env argEs
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧
      PreMem s.mem args ∧ MemExtra args ≤ maxExtra ∧ TimeCost args ≤ maxTime ∧
      s.mem.length + argsMemCost argEs + MemExtra args + 20 ≤ cfg.maxMem ∧ (∀ s' retVal,
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env iOut retVal) vs cs (Δ + maxΔ) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        PostMem s.mem args s'.mem [retVal] → Q s')) :
    MiniStateOk lib (dgCall entryOff iOut argEs) cfg dataBits witBits P Q maxT :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h) hAT
    (mutStateOk_callSet hSub hPreFrame hPrePush hPostFrame hPostSet hResOne
      (i := iOut) (argEs := argEs) (envOf := readEnv fp K) (Δ := Δ)
      (maxExtra := maxExtra) (maxTime := maxTime)
      (fun s hp => by
        obtain ⟨env, hmf, has, hpre, hex, htm, hmm, _⟩ := hP s hp
        rw [miniFrameOk_readEnv_eq hmf.1]; exact ⟨hmf, has, hpre, hex, htm, hmm⟩)
      (fun s s' rv hp hf' hfr hpost => by
        obtain ⟨env, hmf, _, _, _, _, _, hq⟩ := hP s hp
        rw [miniFrameOk_readEnv_eq hmf.1] at hf' hpost
        exact hq s' rv (mutFrameInv_mono_delta (by omega) hf') hfr hpost))
/-- Return expression step shrinking `Mut` back to `OuterMut` with `OrigMut = False`. -/
theorem dgReturn_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut OuterMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {e : MiniExpr K} {P : MiniState → Prop} {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {args : List ℕ} {Δ maxMemRet maxT : ℕ} (hSubMut : ∀ a, OuterMut a → Mut a)
    (hBound : ∀ a, OuterMut a → cfg.minAddr ≤ a ∧ a < fp)
    (hmE : e.memCost + 4 ≤ maxMemRet) (htE : e.timeCost + 2 ≤ maxT) (hP : ∀ s, P s → ∃ env,
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem ∧
      (∀ s', MemFrame cfg.M (fun _ => False) s s' →
        PostMem s0.mem args s'.mem [e.eval cfg witBits s.mem env])) :
    MiniStateOk lib (seqMini (e.compile 0) freeFrameProg) cfg dataBits witBits P
      (fun s' => ∃ res, MiniMachineOk cfg OuterMut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + maxMemRet ∧ PostMem s0.mem args s'.mem res) maxT :=
  miniStateOk_mono (fun _ h => h)
    (fun s' ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok,
      ⟨hfr.1, fun a ha hna hne => hfr.2 a ha (fun h => h.elim False.elim hna) hne⟩,
      by omega, hp⟩) htE
    (mutStateOk_returnExpr_shrink hSubMut hBound (e := e) (envOf := readEnv fp K)
      (Δ := Δ) (PostMem := PostMem) (args := args)
      (fun s hp => by
        obtain ⟨env, hmf, hsf, hmx, _⟩ := hP s hp
        rw [miniFrameOk_readEnv_eq hmf.1]; exact ⟨hmf, hsf, hmx⟩)
      (fun s s' hp _ hfrSelf _ => by
        obtain ⟨env, hmf, _, _, hq⟩ := hP s hp
        rw [miniFrameOk_readEnv_eq hmf.1]; exact hq s' hfrSelf))
/-- Generic `while` wrapper over `MiniStateOk` frames. -/
theorem dgWhile_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {vs cs : List ℕ}
    {condE : MiniExpr K} {body : List MiniInstr}
    (Inv BodyPre Post : MiniState → Prop) (Var : MiniState → ℕ) {stepTime maxIter maxTotalTime : ℕ}
    (hTime : (maxIter + 1) * (condE.timeCost + stepTime + 2) ≤ maxTotalTime)
    (hVarBd : ∀ s, Inv s → Var s ≤ maxIter) (hCondSafe : ∀ s, Inv s →
      MiniFrameOk cfg Mut dataBits witBits s fp K (readEnv fp K s) [] vs cs ∧
      condE.safe cfg witBits s.mem (readEnv fp K s) ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem)
    (hBody : MiniExecBlockOk lib body cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => stepTime))
    (hExit : ∀ s s', Inv s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      s'.mem.length ≤ s.mem.length + condE.memCost →
      MiniFrameOk cfg Mut dataBits witBits s' fp K (readEnv fp K s) [] vs cs →
      condE.eval cfg witBits s.mem (readEnv fp K s) = 0 → Post s')
    (hCont : ∀ s s', Inv s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      s'.mem.length ≤ s.mem.length + condE.memCost →
      MiniFrameOk cfg Mut dataBits witBits s' fp K (readEnv fp K s) [] vs cs →
      condE.eval cfg witBits s.mem (readEnv fp K s) ≠ 0 → BodyPre s' ∧ Var s' = Var s)
    (hLenInv : ∀ s, Inv s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hInvPc : ∀ p s, Inv s → Inv { s with pc := p })
    (hVarPc : ∀ p s, Var { s with pc := p } = Var s)
    (hBodyPc : ∀ p s, BodyPre s → BodyPre { s with pc := p })
    (hPostPc : ∀ p s, Post s → Post { s with pc := p }) (hBodyPos : ∀ s, BodyPre s → 0 < Var s) :
    MiniStateOk lib (whileMini (condE.compile 0) body) cfg dataBits witBits
      Inv Post maxTotalTime := by
  refine miniExecBlockOk_mono (fun _ h => h) (fun _ _ _ h => h)
    (fun s hi => le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hVarBd s hi))) hTime)
    (miniStateOk_whileExpr Inv BodyPre Post Var (readEnv fp K) condE stepTime vs cs hCondSafe
      (fun {_} heW {_ msW _ _} hcW hrW hlW hpW hbp hct => hBody heW hcW hrW hlW hpW hbp hct)
      (fun s s' hi hfr hml hfk hez => hExit s s' hi
        ⟨hfr.1, fun a ha _ hne => hfr.2 a ha False.elim hne⟩ hml hfk hez)
      (fun s s' hi hfr hml hfk hnz =>
        let r := hCont s s' hi ⟨hfr.1, fun a ha _ hne => hfr.2 a ha False.elim hne⟩ hml hfk hnz
        ⟨r.1, le_of_eq r.2⟩)
      (fun _ s' _ hi => hLenInv s' hi) (fun _ p hb => hBodyPc p _ hb)
      (fun _ p => hVarPc p _) (fun _ p hi => hInvPc p _ hi)
      (fun _ p hp => hPostPc p _ hp)
      (fun s hb => hBodyPos s hb))
/-- Frame wrapper turning a `MutFrameInv` subroutine body into a `MiniExecBlockOk` spec. -/
theorem dgSub_execOk {lib : List MiniInstr} {nArgs K : ℕ} {body : List MiniInstr}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {PreMem : List ℕ → List ℕ → Prop} {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    (hPreArgs : ∀ m0 args, PreMem m0 args → args.length = nArgs) (hArgsK : nArgs ≤ K)
    (hPreAlloc : ∀ (m0 m1 : MiniState) args, MemFrame cfg.M (fun _ => False) m0 m1 →
      PreMem m0.mem args → PreMem m1.mem args) (hPostAlloc : ∀ (orig m0 m2 : MiniState) args res,
      MemFrame cfg.M (fun _ => False) orig m0 → MemFrame cfg.M (fun _ => False) orig m2 →
      PreMem orig.mem args → PostMem m0.mem args m2.mem res → PostMem orig.mem args m2.mem res)
    (bodyMem bodyTime : List ℕ → ℕ)
    (hBody : ∀ (Mut : ℕ → Prop) (args vs cs : List ℕ) (fp : ℕ) (s0 : MiniState),
      args.length = nArgs → cfg.minAddr ≤ fp → fp + K ≤ s0.mem.length →
      (∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp) → MiniStateOk lib body cfg dataBits witBits
        (fun s => s = s0 ∧ MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
            (fun j : Fin K => args.getD j.1 0) vs cs 0 s ∧
          (∃ orig : MiniState, orig.mem.length + 2 = fp ∧
            MemFrame cfg.M (fun _ => False) orig s0 ∧ PreMem orig.mem args) ∧
          PreMem s.mem args ∧ s.mem.length + bodyMem args ≤ cfg.maxMem)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bodyMem args ∧ PostMem s0.mem args s'.mem res)
        (bodyTime args)) : ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (seqMini (allocFrameProg nArgs K) body) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          PreMem s.mem args ∧ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => 2 + 6 * nArgs + bodyTime args) := by
  intro Mut args vs r cs code hext off ms b remFuel hc hrel hlen hpc ⟨hok0, hpre0, hmm0⟩ hcont
  have hArgsLen : args.length = nArgs := hPreArgs ms.mem args hpre0; let fp := ms.mem.length + 2
  let env0 : Fin K → ℕ := fun j : Fin K => args.getD j.1 0
  have hfpMin : cfg.minAddr ≤ fp := by have := hok0.hLen; dsimp only [fp]; omega
  have hMutB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp := fun a ha => by
    have := hok0.hMutBound a ha; dsimp only [fp]; omega
  let PreA : MiniState → Prop := fun s =>
    MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧ s = ms ∧ PreMem s.mem args ∧
      s.mem.length + (K + 4 + 14 * nArgs + bodyMem args) + 4 ≤ cfg.maxMem
  let MidA : MiniState → MiniState → Prop := fun _ s1 =>
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s1 env0 vs (r :: cs) 0 s1 ∧
    MemFrame cfg.M (fun _ => False) ms s1 ∧ s1.mem.length = ms.mem.length + K + 4 + 14 * nArgs ∧
    PreMem s1.mem args ∧ s1.mem.length + bodyMem args ≤ cfg.maxMem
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
        hpc' ⟨hok', by rw [hArgsLen]; omega⟩ (fun s1 hpc1 ⟨hf1, hfr1, hm1, _⟩ => ?_))
    have henvEq : (fun j : Fin K => if h : j.1 < args.length then args[j.1]'h else 0) = env0 := by
      funext j; simp only [env0, List.getD_eq_getElem?_getD]; split_ifs with hj
      · rw [List.getElem?_eq_getElem hj]; rfl
      · rw [List.getElem?_eq_none (by omega)]; rfl
    rw [henvEq, hmEq] at hf1; rw [hArgsLen, hmEq] at hm1
    have hfrMs : MemFrame cfg.M (fun _ => False) ms s1 := hmEq ▸ hfr1
    have hmf1 : MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s1 env0 vs
        (r :: cs) 0 s1 := ⟨hf1, memFrame_refl cfg.M _ s1, le_rfl⟩
    exact hcont' s1 (by simpa [hArgsLen] using hpc1)
      ⟨hmf1, hfrMs, hm1, hPreAlloc ms s1 args hfrMs (hmEq ▸ hpre'), by rw [hmEq] at hmm'; omega⟩
  exact (miniExecBlockOk_seq (Pre1 := PreA) (Pre2 := fun s1 => ∃ s0, MidA s0 s1)
    (Post1 := MidA) (Post2 := fun s1 s' => ∃ s0, MidA s0 s1 ∧ PostOut ms s')
    (PostSeq := PostOut) (B1 := fun _ => 2 + 6 * nArgs) (B2 := fun _ => bodyTime args)
    (BSeq := fun _ => 2 + 6 * nArgs + bodyTime args) hAllocExec
    (fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨s0, hmid⟩ hcont' =>
      (hBody Mut args vs (r :: cs) fp ms' hArgsLen hfpMin (by have := hok0.hLen; omega) hMutB)
        he' hc' hrel' hlen' hpc' ⟨rfl, hmid.1, ⟨ms, rfl, hmid.2.1, hpre0⟩, hmid.2.2.2.1,
          hmid.2.2.2.2⟩
        fun s2 hpc2 ⟨res, hok2, hf12, hml2, hp2⟩ =>
          have hfMs2 : MemFrame cfg.M (fun _ => False) ms s2 :=
            memFrame_of_alloc_frame hmid.2.1 rfl hf12 (memFrame_refl cfg.M _ s2)
          hcont' s2 hpc2 ⟨s0, hmid, res, hok2, hfMs2, by omega, by omega,
            hPostAlloc ms ms' s2 args res hmid.2.1 hfMs2 hpre0 hp2⟩)
    (fun s0 s1 _ hmid => ⟨s0, hmid⟩)
    (fun s s1 s2 ⟨_, hmEq, _, _⟩ _ ⟨_, _, res, hok2, hfMs2, hml2, hmm2, hp2⟩ => by
      subst hmEq; exact ⟨res, hok2, hfMs2, hml2, hmm2, hp2⟩)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega))
    hext hc hrel hlen hpc ⟨hok0, rfl, hpre0, hmm0⟩ hcont
/-- Frame-independence condition for evaluating `MiniExpr` across frames avoiding `Excl`. -/
def _root_.Superlinear.ComputationBridge.MiniExpr.indep {K : ℕ} (cfg : MiniCfg)
    (witBits : ℕ → Bool) (Excl : ℕ → Prop)
    (m0 : List ℕ) (env : Fin K → ℕ) : MiniExpr K → Prop
  | .const c => c < 2 ^ cfg.W | .var _ | .dataLen | .witLen => True
  | .witBit e | .clog2 e => e.indep cfg witBits Excl m0 env
  | .load e =>
    let a := e.eval cfg witBits m0 env
    e.indep cfg witBits Excl m0 env ∧ a < m0.length ∧ ¬ Excl a ∧ a ≠ cfg.M
  | .bin op e1 e2 =>
    isMiniBinOp op ∧ e1.indep cfg witBits Excl m0 env ∧ e2.indep cfg witBits Excl m0 env ∧
      MiniBinSafe op cfg.W (e1.eval cfg witBits m0 env) (e2.eval cfg witBits m0 env)
theorem miniExpr_indep_eval_safe {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool}
    {Excl : ℕ → Prop} {m0 mem : List ℕ} {env : Fin K → ℕ} {e : MiniExpr K}
    (hind : e.indep cfg witBits Excl m0 env) (hlen : m0.length ≤ mem.length)
    (hpres : ∀ a, a < m0.length → ¬ Excl a → a ≠ cfg.M → mem.getD a 0 = m0.getD a 0) :
    e.safe cfg witBits mem env ∧ e.eval cfg witBits mem env = e.eval cfg witBits m0 env := by
  induction e with
  | const c => exact ⟨hind, rfl⟩ | var _ | dataLen | witLen => exact ⟨trivial, rfl⟩
  | witBit e ih => obtain ⟨hs, he⟩ := ih hind; exact ⟨hs, by dsimp only [MiniExpr.eval]; rw [he]⟩
  | clog2 e ih => obtain ⟨hs, he⟩ := ih hind; exact ⟨hs, by dsimp only [MiniExpr.eval]; rw [he]⟩
  | load e ih =>
    rcases hind with ⟨hindE, haLen, haExcl, haM⟩; obtain ⟨hs, he⟩ := ih hindE
    refine ⟨⟨hs, by rw [he]; exact lt_of_lt_of_le haLen hlen, by rw [he]; exact haM⟩, ?_⟩
    dsimp only [MiniExpr.eval]; rw [he]; exact hpres _ haLen haExcl haM
  | bin op e1 e2 ih1 ih2 =>
    rcases hind with ⟨hop, h1, h2, hbin⟩
    obtain ⟨hs1, he1⟩ := ih1 h1; obtain ⟨hs2, he2⟩ := ih2 h2
    exact ⟨⟨hop, hs1, hs2, by rw [he1, he2]; exact hbin⟩,
      by dsimp only [MiniExpr.eval]; rw [he1, he2]⟩
/-- Sequence of local-variable assignments. -/
def dgSets {K : ℕ} (steps : List (Fin K × MiniExpr K)) : List MiniInstr :=
  dgSeqs (steps.map fun p => dgSet p.1 p.2)
def dgSetsEval {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (m0 : List ℕ)
    (env : Fin K → ℕ) : List (Fin K × MiniExpr K) → Fin K → ℕ
  | [] => env
  | (i, e) :: rest =>
    dgSetsEval cfg witBits m0 (Function.update env i (e.eval cfg witBits m0 env)) rest
def dgSetsMem {K : ℕ} : List (Fin K × MiniExpr K) → ℕ
  | [] => 0 | (_, e) :: rest => (e.memCost + 10) + dgSetsMem rest
def dgSetsTime {K : ℕ} : List (Fin K × MiniExpr K) → ℕ
  | [] => 0 | (_, e) :: rest => (e.timeCost + 5) + dgSetsTime rest
def dgSetsSafe {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (fp : ℕ)
    (m0 : List ℕ) (env : Fin K → ℕ) : List (Fin K × MiniExpr K) → Prop
  | [] => True | (i, e) :: rest => e.indep cfg witBits (fun a => fp ≤ a ∧ a < fp + K) m0 env ∧
    dgSetsSafe cfg witBits fp m0 (Function.update env i (e.eval cfg witBits m0 env)) rest
theorem dgSets_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {m0 : List ℕ} {env : Fin K → ℕ} {Δ : ℕ} (steps : List (Fin K × MiniExpr K))
    {Extra : MiniState → Prop}
    (hExtra : ∀ s s', Extra s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → Extra s')
    (hsafe : dgSetsSafe cfg witBits fp m0 env steps)
    (hmax : ms0.mem.length + Δ + dgSetsMem steps + 14 ≤ cfg.maxMem) :
    MiniStateOk lib (dgSets steps) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧
        Extra s ∧ m0.length ≤ s.mem.length ∧
        (∀ a, a < m0.length → ¬ (fp ≤ a ∧ a < fp + K) → a ≠ cfg.M → s.mem.getD a 0 = m0.getD a 0))
      (fun s' => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0
          (dgSetsEval cfg witBits m0 env steps) vs cs (Δ + dgSetsMem steps) s' ∧
        Extra s' ∧ m0.length ≤ s'.mem.length ∧
        (∀ a, a < m0.length → ¬ (fp ≤ a ∧ a < fp + K) → a ≠ cfg.M → s'.mem.getD a 0 = m0.getD a 0))
      (dgSetsTime steps) := by
  induction steps generalizing env Δ with
  | nil =>
    intro c he off ms b rem hc hrel hlen hpc ⟨hf, hex, hml, hpr⟩ hcont
    exact miniHaltsWith_mono (by simp [dgSetsTime])
      (hcont ms hpc ⟨mutFrameInv_mono_delta (by omega) hf, hex, hml, hpr⟩)
  | cons p rest ih =>
    rcases p with ⟨i, e⟩; rcases hsafe with ⟨hind, hrest⟩
    have hstep : MiniStateOk lib (dgSet i e) cfg dataBits witBits
        (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧
          Extra s ∧ m0.length ≤ s.mem.length ∧
          (∀ a, a < m0.length → ¬ (fp ≤ a ∧ a < fp + K) → a ≠ cfg.M →
            s.mem.getD a 0 = m0.getD a 0))
        (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0
            (Function.update env i (e.eval cfg witBits m0 env)) vs cs
            (Δ + (e.memCost + 10)) s ∧ Extra s ∧ m0.length ≤ s.mem.length ∧
          (∀ a, a < m0.length → ¬ (fp ≤ a ∧ a < fp + K) → a ≠ cfg.M →
            s.mem.getD a 0 = m0.getD a 0)) (e.timeCost + 5) :=
      dgSet_ok (Δ := Δ) (Δ' := e.memCost + 10) (maxT := e.timeCost + 5) (by omega) (by omega)
        (fun s ⟨hf, hex, hml, hpr⟩ => by
          obtain ⟨hsf, hev⟩ := miniExpr_indep_eval_safe hind hml hpr
          have := hf.2.2; dsimp only [dgSetsMem] at hmax
          refine ⟨_, hf, hsf, by omega, fun s' hf' hfr => ?_⟩
          rw [hev] at hf'
          refine ⟨hf', hExtra s s' hex hfr, le_trans hml hfr.1, fun a ha hnex hne => ?_⟩
          rw [memFrame_getD hfr (lt_of_lt_of_le ha hml) hnex hne]; exact hpr a ha hnex hne)
    cases rest with
    | nil =>
      intro code
      refine miniStateOk_mono (fun _ h => h) ?_ ?_ hstep
      · rintro s' ⟨hf, hr⟩
        exact ⟨mutFrameInv_mono_delta (by dsimp only [dgSetsMem]; omega) hf, hr⟩
      · dsimp only [dgSetsTime]; omega
    | cons q qs =>
      rcases q with ⟨j, e'⟩
      dsimp only [dgSetsMem] at hmax
      intro code
      refine miniStateOk_mono (fun _ h => h) ?_ ?_ (miniStateOk_seq hstep
        (ih (env := Function.update env i (e.eval cfg witBits m0 env))
          (Δ := Δ + (e.memCost + 10)) hrest (by dsimp only [dgSetsMem]; omega)))
      · rintro s' ⟨hf, hr⟩
        exact ⟨mutFrameInv_mono_delta (by dsimp only [dgSetsMem]; omega) hf, hr⟩
      · dsimp only [dgSetsTime]; omega
/-- Sequence of stores at offsets relative to `var base`. -/
def dgStores {K : ℕ} (base : Fin K) (stores : List (MiniExpr K × MiniExpr K)) : List MiniInstr :=
  dgSeqs (stores.map fun p => dgStore (.bin .add (.var base) p.1) p.2)
def dgStoresEval {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (m0 : List ℕ)
    (env : Fin K → ℕ) (arr : ℕ → ℕ) : List (MiniExpr K × MiniExpr K) → ℕ → ℕ
  | [] => arr
  | (kE, vE) :: rest =>
    dgStoresEval cfg witBits m0 env
      (Function.update arr (kE.eval cfg witBits m0 env) (vE.eval cfg witBits m0 env)) rest
def dgStoresMem {K : ℕ} : List (MiniExpr K × MiniExpr K) → ℕ
  | [] => 0 | (kE, vE) :: rest => (kE.memCost + vE.memCost + 22) + dgStoresMem rest
def dgStoresTime {K : ℕ} : List (MiniExpr K × MiniExpr K) → ℕ
  | [] => 0 | (kE, vE) :: rest => (kE.timeCost + vE.timeCost + 10) + dgStoresTime rest
def dgStoresSafe {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (fp baseVal len : ℕ)
    (m0 : List ℕ) (env : Fin K → ℕ) : List (MiniExpr K × MiniExpr K) → Prop
  | [] => True
  | (kE, vE) :: rest =>
    let Excl := fun a => (fp ≤ a ∧ a < fp + K) ∨ (baseVal ≤ a ∧ a < baseVal + len)
    kE.indep cfg witBits Excl m0 env ∧ vE.indep cfg witBits Excl m0 env ∧
    kE.eval cfg witBits m0 env < len ∧ dgStoresSafe cfg witBits fp baseVal len m0 env rest
theorem dgStores_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {base : Fin K} {m0 : List ℕ} {env : Fin K → ℕ} {Δ len : ℕ}
    (stores : List (MiniExpr K × MiniExpr K))
    (hbase : env base + len ≤ m0.length) (hms0 : ms0.mem.length ≤ env base)
    (hfpBase : fp + K ≤ env base) (hM : ∀ t, t < len → env base + t ≠ cfg.M)
    (hsafe : dgStoresSafe cfg witBits fp (env base) len m0 env stores)
    (hmax : ms0.mem.length + Δ + dgStoresMem stores + 14 ≤ cfg.maxMem) :
    MiniStateOk lib (dgStores base stores) cfg dataBits witBits
      (fun s => MutFrameInv cfg (fun a => Mut a ∨ (env base ≤ a ∧ a < env base + len))
          (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧ m0.length ≤ s.mem.length ∧
        (∀ a, a < m0.length → ¬ (fp ≤ a ∧ a < fp + K) →
          ¬ (env base ≤ a ∧ a < env base + len) → a ≠ cfg.M → s.mem.getD a 0 = m0.getD a 0) ∧
        (∀ t, t < len → s.mem.getD (env base + t) 0 = m0.getD (env base + t) 0))
      (fun s' => MutFrameInv cfg (fun a => Mut a ∨ (env base ≤ a ∧ a < env base + len))
          (fun _ => False) dataBits witBits fp K ms0 env vs cs (Δ + dgStoresMem stores) s' ∧
        m0.length ≤ s'.mem.length ∧ (∀ a, a < m0.length → ¬ (fp ≤ a ∧ a < fp + K) →
          ¬ (env base ≤ a ∧ a < env base + len) → a ≠ cfg.M → s'.mem.getD a 0 = m0.getD a 0) ∧
        (∀ t, t < len → s'.mem.getD (env base + t) 0 =
          dgStoresEval cfg witBits m0 env (fun o => m0.getD (env base + o) 0) stores t))
      (dgStoresTime stores) := by
  let Excl := fun a => (fp ≤ a ∧ a < fp + K) ∨ (env base ≤ a ∧ a < env base + len)
  have aux : ∀ (sts : List (MiniExpr K × MiniExpr K)) (Δ' : ℕ) (arr : ℕ → ℕ),
      dgStoresSafe cfg witBits fp (env base) len m0 env sts →
      ms0.mem.length + Δ' + dgStoresMem sts + 14 ≤ cfg.maxMem →
      MiniStateOk lib (dgStores base sts) cfg dataBits witBits
        (fun s => MutFrameInv cfg (fun a => Mut a ∨ (env base ≤ a ∧ a < env base + len))
            (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ' s ∧ m0.length ≤ s.mem.length ∧
          (∀ a, a < m0.length → ¬ Excl a → a ≠ cfg.M → s.mem.getD a 0 = m0.getD a 0) ∧
          (∀ t, t < len → s.mem.getD (env base + t) 0 = arr t))
        (fun s' => MutFrameInv cfg (fun a => Mut a ∨ (env base ≤ a ∧ a < env base + len))
            (fun _ => False) dataBits witBits fp K ms0 env vs cs (Δ' + dgStoresMem sts) s' ∧
          m0.length ≤ s'.mem.length ∧
          (∀ a, a < m0.length → ¬ Excl a → a ≠ cfg.M → s'.mem.getD a 0 = m0.getD a 0) ∧
          (∀ t, t < len → s'.mem.getD (env base + t) 0 =
            dgStoresEval cfg witBits m0 env arr sts t))
        (dgStoresTime sts) := by
    intro sts; induction sts with
    | nil =>
      intro Δ' arr _ _ c he off ms b rem hc hrel hlen hpc hpre hcont
      exact miniHaltsWith_mono (by simp [dgStoresTime])
        (hcont ms hpc ⟨mutFrameInv_mono_delta (by omega) hpre.1, hpre.2⟩)
    | cons p rest ih =>
      rcases p with ⟨kE, vE⟩; intro Δ' arr ⟨hkInd, hvInd, hkLen, hrest⟩ hmx
      have hstep : MiniStateOk lib (dgStore (.bin .add (.var base) kE) vE) cfg dataBits witBits
          (fun s => MutFrameInv cfg (fun a => Mut a ∨ (env base ≤ a ∧ a < env base + len))
              (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ' s ∧
            m0.length ≤ s.mem.length ∧
            (∀ a, a < m0.length → ¬ Excl a → a ≠ cfg.M → s.mem.getD a 0 = m0.getD a 0) ∧
            (∀ t, t < len → s.mem.getD (env base + t) 0 = arr t))
          (fun s => MutFrameInv cfg (fun a => Mut a ∨ (env base ≤ a ∧ a < env base + len))
              (fun _ => False) dataBits witBits fp K ms0 env vs cs
              (Δ' + (kE.memCost + vE.memCost + 22)) s ∧ m0.length ≤ s.mem.length ∧
            (∀ a, a < m0.length → ¬ Excl a → a ≠ cfg.M → s.mem.getD a 0 = m0.getD a 0) ∧
            (∀ t, t < len → s.mem.getD (env base + t) 0 =
              Function.update arr (kE.eval cfg witBits m0 env) (vE.eval cfg witBits m0 env) t))
          (kE.timeCost + vE.timeCost + 10) := by
        refine dgStore_ok (Mut := fun a => Mut a ∨ (env base ≤ a ∧ a < env base + len))
          (fp := fp) (s0 := ms0) (vs := vs) (cs := cs)
          (Δ := Δ') (Δ' := kE.memCost + vE.memCost + 22)
          (maxM := kE.memCost + vE.memCost + 22) (maxT := kE.timeCost + vE.timeCost + 10)
          (by dsimp only [MiniExpr.memCost]; omega) (by dsimp only [MiniExpr.memCost]; omega)
          (by dsimp only [MiniExpr.timeCost]; omega) (fun s ⟨hf, hml, hpr, harr⟩ => ?_)
        obtain ⟨hkS, hkEv⟩ := miniExpr_indep_eval_safe hkInd hml hpr
        obtain ⟨hvS, hvEv⟩ := miniExpr_indep_eval_safe hvInd hml hpr
        have := hf.2.2; dsimp only [dgStoresMem] at hmx
        have hsMax : s.mem.length ≤ cfg.maxMem := by omega
        have hkEvalW : env base + kE.eval cfg witBits s.mem env < 2 ^ cfg.W := by
          rw [hkEv]; exact cWml hsMax (by omega)
        refine ⟨_, hf, ⟨oAd, trivial, hkS, hkEvalW⟩, hvS, by omega,
          Or.inr ⟨by dsimp only [MiniExpr.eval, miniBinEval]; omega,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [hkEv]; omega⟩,
          by dsimp only [MiniExpr.eval, miniBinEval]; omega,
          by dsimp only [MiniExpr.eval, miniBinEval]; omega,
          by dsimp only [MiniExpr.eval, miniBinEval]; rw [hkEv]; omega,
          fun s' hf' hsl' hpres hval => ?_⟩
        refine ⟨hf', le_trans hml hsl', fun a ha hnex hne => ?_, fun t ht => ?_⟩
        · have hneK : a ≠ (MiniExpr.bin .add (.var base) kE).eval cfg witBits s.mem env :=
            fun heq => by
              dsimp only [MiniExpr.eval, miniBinEval] at heq; rw [hkEv] at heq
              exact hnex (Or.inr ⟨by omega, by omega⟩)
          have hg := hpres a (lt_of_lt_of_le ha hml) hneK hne
          rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
          exact hpr a ha hnex hne
        · rcases eq_or_ne t (kE.eval cfg witBits m0 env) with rfl | hne
          · dsimp only [MiniExpr.eval, miniBinEval] at hval
            rw [Function.update_self, ← hkEv, List.getD_eq_getElem?_getD, hval,
              Option.getD_some, hvEv]
          · rw [Function.update_of_ne hne]
            have hneK : env base + t ≠ env base + kE.eval cfg witBits s.mem env := fun h =>
              hne (by rw [hkEv] at h; omega)
            have hg := hpres (env base + t) (by omega) hneK (hM t ht)
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]; exact harr t ht
      cases rest with
      | nil =>
        intro code
        refine miniStateOk_mono (fun _ h => h) ?_ ?_ hstep
        · rintro s' ⟨hf, hr⟩
          exact ⟨mutFrameInv_mono_delta (by dsimp only [dgStoresMem]; omega) hf, hr⟩
        · dsimp only [dgStoresTime]; omega
      | cons q qs =>
        rcases q with ⟨kE', vE'⟩
        dsimp only [dgStoresMem] at hmx
        intro code
        refine miniStateOk_mono (fun _ h => h) ?_ ?_ (miniStateOk_seq hstep
          (ih (Δ' + (kE.memCost + vE.memCost + 22))
            (Function.update arr (kE.eval cfg witBits m0 env) (vE.eval cfg witBits m0 env))
            hrest (by dsimp only [dgStoresMem]; omega)))
        · rintro s' ⟨hf, hr⟩
          exact ⟨mutFrameInv_mono_delta (by dsimp only [dgStoresMem]; omega) hf, hr⟩
        · dsimp only [dgStoresTime]; omega
  intro code
  refine miniStateOk_mono ?_ ?_ le_rfl (aux stores Δ (fun o => m0.getD (env base + o) 0) hsafe hmax)
  · rintro s ⟨hf, hml, hpr, ha0⟩
    exact ⟨hf, hml, fun a ha hne hM' =>
      hpr a ha (fun h => hne (Or.inl h)) (fun h => hne (Or.inr h)) hM', ha0⟩
  · rintro s' ⟨hf, hml, hpr, harr⟩
    exact ⟨hf, hml, fun a ha he1 he2 hne => hpr a ha (Or.elim · he1 he2) hne, harr⟩
theorem dgSetsSafe_step {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {fp : ℕ}
    {m0 : List ℕ} {env env' : Fin K → ℕ} {i : Fin K} {e : MiniExpr K}
    {rest : List (Fin K × MiniExpr K)}
    (hind : e.indep cfg witBits (fun a => fp ≤ a ∧ a < fp + K) m0 env)
    (heq : Function.update env i (e.eval cfg witBits m0 env) = env')
    (hrest : dgSetsSafe cfg witBits fp m0 env' rest) :
    dgSetsSafe cfg witBits fp m0 env ((i, e) :: rest) := ⟨hind, heq ▸ hrest⟩
theorem dgSetsEval_step {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {m0 : List ℕ}
    {env env' : Fin K → ℕ} {i : Fin K} {e : MiniExpr K} {rest : List (Fin K × MiniExpr K)}
    (heq : Function.update env i (e.eval cfg witBits m0 env) = env') :
    dgSetsEval cfg witBits m0 env ((i, e) :: rest) = dgSetsEval cfg witBits m0 env' rest := by
  simp only [dgSetsEval, heq]
theorem dgSets_cons_eq {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {fp : ℕ}
    {m0 : List ℕ} {env env' envF : Fin K → ℕ} {i : Fin K} {e : MiniExpr K}
    {rest : List (Fin K × MiniExpr K)}
    (hind : e.indep cfg witBits (fun a => fp ≤ a ∧ a < fp + K) m0 env)
    (heq : Function.update env i (e.eval cfg witBits m0 env) = env')
    (hrest : dgSetsSafe cfg witBits fp m0 env' rest ∧ dgSetsEval cfg witBits m0 env' rest = envF) :
    dgSetsSafe cfg witBits fp m0 env ((i, e) :: rest) ∧
      dgSetsEval cfg witBits m0 env ((i, e) :: rest) = envF :=
  ⟨⟨hind, heq ▸ hrest.1⟩, by simp only [dgSetsEval, heq, hrest.2]⟩
private theorem dgS_nil {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {fp : ℕ}
    {m0 : List ℕ} {env : Fin K → ℕ} :
    dgSetsSafe cfg witBits fp m0 env [] ∧ dgSetsEval cfg witBits m0 env [] = env := ⟨trivial, rfl⟩
theorem dgS0 {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {fp : ℕ}
    {m0 : List ℕ} {env env' envF : Fin K → ℕ} {i : Fin K} {rest : List (Fin K × MiniExpr K)}
    (heq : Function.update env i 0 = env')
    (hr : dgSetsSafe cfg witBits fp m0 env' rest ∧ dgSetsEval cfg witBits m0 env' rest = envF) :
    dgSetsSafe cfg witBits fp m0 env ((i, .const 0) :: rest) ∧
      dgSetsEval cfg witBits m0 env ((i, .const 0) :: rest) = envF := dgSets_cons_eq cW0 heq hr
private theorem dgS1 {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {fp : ℕ}
    {m0 : List ℕ} {env env' envF : Fin K → ℕ} {i : Fin K} {rest : List (Fin K × MiniExpr K)}
    (heq : Function.update env i 1 = env')
    (hr : dgSetsSafe cfg witBits fp m0 env' rest ∧ dgSetsEval cfg witBits m0 env' rest = envF) :
    dgSetsSafe cfg witBits fp m0 env ((i, .const 1) :: rest) ∧
      dgSetsEval cfg witBits m0 env ((i, .const 1) :: rest) = envF := dgSets_cons_eq cW1 heq hr
private theorem dgSv {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {fp : ℕ}
    {m0 : List ℕ} {env env' envF : Fin K → ℕ} {i v : Fin K} {rest : List (Fin K × MiniExpr K)}
    (heq : Function.update env i (env v) = env')
    (hr : dgSetsSafe cfg witBits fp m0 env' rest ∧ dgSetsEval cfg witBits m0 env' rest = envF) :
    dgSetsSafe cfg witBits fp m0 env ((i, .var v) :: rest) ∧
      dgSetsEval cfg witBits m0 env ((i, .var v) :: rest) = envF := dgSets_cons_eq trivial heq hr
theorem dgSc {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {fp : ℕ}
    {m0 : List ℕ} {env env' envF : Fin K → ℕ} {i : Fin K} {e : MiniExpr K}
    {rest : List (Fin K × MiniExpr K)}
    (h1 : e.indep cfg witBits (fun a => fp ≤ a ∧ a < fp + K) m0 env)
    (h2 : Function.update env i (e.eval cfg witBits m0 env) = env')
    (h3 : dgSetsSafe cfg witBits fp m0 env' rest ∧ dgSetsEval cfg witBits m0 env' rest = envF) :
    dgSetsSafe cfg witBits fp m0 env ((i, e) :: rest) ∧
      dgSetsEval cfg witBits m0 env ((i, e) :: rest) = envF := dgSets_cons_eq h1 h2 h3
theorem dgStores_mem_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {base : Fin K} {env : Fin K → ℕ} {Δ len Δ' maxT : ℕ}
    (stores : List (MiniExpr K × MiniExpr K)) (P Q : List ℕ → Prop)
    (hms0 : ms0.mem.length ≤ env base) (hfpBase : fp + K ≤ env base)
    (hM : ∀ t, t < len → env base + t ≠ cfg.M) (hsafe : ∀ m0, env base + len ≤ m0.length → P m0 →
      dgStoresSafe cfg witBits fp (env base) len m0 env stores)
    (hpost : ∀ m0 m1, env base + len ≤ m0.length → P m0 → env base + len ≤ m1.length →
      (∀ a, a < m0.length → ¬ (fp ≤ a ∧ a < fp + K) →
        ¬ (env base ≤ a ∧ a < env base + len) → a ≠ cfg.M → m1.getD a 0 = m0.getD a 0) →
      (∀ t, t < len → m1.getD (env base + t) 0 =
        dgStoresEval cfg witBits m0 env (fun o => m0.getD (env base + o) 0) stores t) → Q m1)
    (hΔ : dgStoresMem stores ≤ Δ') (ht : dgStoresTime stores ≤ maxT)
    (hmax : ms0.mem.length + Δ + dgStoresMem stores + 14 ≤ cfg.maxMem) :
    MiniStateOk lib (dgStores base stores) cfg dataBits witBits
      (fun s => MutFrameInv cfg (fun a => Mut a ∨ (env base ≤ a ∧ a < env base + len))
          (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧
        env base + len ≤ s.mem.length ∧ P s.mem)
      (fun s' => MutFrameInv cfg (fun a => Mut a ∨ (env base ≤ a ∧ a < env base + len))
          (fun _ => False) dataBits witBits fp K ms0 env vs cs (Δ + Δ') s' ∧
        env base + len ≤ s'.mem.length ∧ Q s'.mem) maxT := by
  intro c he off ms b rem hc hrel hlen hpc ⟨hf, hlenBase, hP⟩ hcont
  exact miniStateOk_mono (fun _ h => h)
    (fun s' ⟨hf', hml', hpr', hvals⟩ =>
      ⟨mutFrameInv_mono_delta (by omega) hf', le_trans hlenBase hml',
        hpost ms.mem s'.mem hlenBase hP (le_trans hlenBase hml') hpr' hvals⟩)
    ht (dgStores_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := K) (ms0 := ms0) (vs := vs) (cs := cs)
      (base := base) (m0 := ms.mem) (env := env) (Δ := Δ) (len := len) stores
      hlenBase hms0 hfpBase hM (hsafe ms.mem hlenBase hP) hmax)
    he hc hrel hlen hpc ⟨hf, le_rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩ hcont
theorem mutFrameInv_cond_step {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp K : ℕ} {s0 s s' : MiniState} {env : Fin K → ℕ} {vs cs : List ℕ} {Δ extra : ℕ}
    (hmf : MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s)
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s')
    (hml : s'.mem.length ≤ s.mem.length + extra)
    (hfk : MiniFrameOk cfg Mut dataBits witBits s' fp K env [] vs cs) :
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs (Δ + extra) s' :=
  ⟨hfk, memFrame_trans hmf.2.1 hfr (fun _ _ h => Or.inr h), by have := hmf.2.2; omega⟩
theorem arrOk_frame_above {cfg : MiniCfg} {fp K : ℕ} {s0 s s' : MiniState} {ptr : ℕ}
    {xs : List ℕ} (hfp : fp + K ≤ s0.mem.length) (hptr : s0.mem.length ≤ ptr)
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s')
    (ha : ArrOk cfg s.mem ptr xs) : ArrOk cfg s'.mem ptr xs :=
  arrOk_frameDisj hfr (fun _ _ h => by omega) ha
theorem boolArrOk_frame_above {cfg : MiniCfg} {fp K : ℕ} {s0 s s' : MiniState} {ptr len : ℕ}
    {f : ℕ → Bool} (hfp : fp + K ≤ s0.mem.length) (hptr : s0.mem.length ≤ ptr)
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s')
    (hb : BoolArrOk cfg s.mem ptr len f) : BoolArrOk cfg s'.mem ptr len f :=
  boolArrOk_frameDisj hfr (fun _ _ h => by omega) hb
theorem arrOk_below_fp {cfg : MiniCfg} {fp K : ℕ} {s s' : MiniState} {ptr : ℕ}
    {xs : List ℕ} (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s')
    (hfp : ptr + xs.length ≤ fp) (ha : ArrOk cfg s.mem ptr xs) : ArrOk cfg s'.mem ptr xs :=
  arrOk_frameDisj hfr (fun _ _ h => by omega) ha
theorem boolArrOk_below_fp {cfg : MiniCfg} {fp K : ℕ} {s s' : MiniState} {ptr len : ℕ}
    {f : ℕ → Bool} (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s')
    (hfp : ptr + len ≤ fp) (hb : BoolArrOk cfg s.mem ptr len f) : BoolArrOk cfg s'.mem ptr len f :=
  boolArrOk_frameDisj hfr (fun _ _ h => by omega) hb
theorem dgWhileLt_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {idx lim : Fin K} {body : List MiniInstr}
    (Inv BodyPre Post : MiniState → Prop) (limVal : ℕ) {stepTime maxIter maxTotalTime : ℕ}
    (hLim : limVal ≤ maxIter) (hTime : (maxIter + 1) * (9 + stepTime + 2) ≤ maxTotalTime)
    (hInvEnv : ∀ s, Inv s → ∃ env Δ,
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      env lim = limVal ∧ env idx ≤ limVal ∧ s.mem.length + 30 ≤ cfg.maxMem)
    (hBody : MiniExecBlockOk lib body cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ limVal - readEnv fp K s' idx < limVal - readEnv fp K sc idx)
      (fun _ => stepTime)) (hExit : ∀ s s' env Δ, Inv s →
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s →
      env lim = limVal → env idx = limVal → s'.mem.length ≤ s.mem.length + 18 →
      MiniFrameOk cfg Mut dataBits witBits s' fp K env [] vs cs →
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs (Δ + 18) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → Post s') (hCont : ∀ s s' env Δ, Inv s →
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s →
      env lim = limVal → env idx < limVal → s'.mem.length ≤ s.mem.length + 18 →
      MiniFrameOk cfg Mut dataBits witBits s' fp K env [] vs cs →
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs (Δ + 18) s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → BodyPre s')
    (hInvPc : ∀ p s, Inv s → Inv { s with pc := p })
    (hBodyPc : ∀ p s, BodyPre s → BodyPre { s with pc := p })
    (hPostPc : ∀ p s, Post s → Post { s with pc := p })
    (hBodyPos : ∀ s, BodyPre s → 0 < limVal - readEnv fp K s idx) :
    MiniStateOk lib (whileMini ((MiniExpr.bin .lt (.var idx) (.var lim)).compile 0) body)
      cfg dataBits witBits Inv Post maxTotalTime := by
  refine dgWhile_ok Inv BodyPre Post (fun s => limVal - readEnv fp K s idx) hTime
    (fun s hs => by obtain ⟨_, _, _, _, _, _⟩ := hInvEnv s hs; omega)
    (fun s hs => by
      obtain ⟨env, _, hmf, _, _, hmm⟩ := hInvEnv s hs
      rw [miniFrameOk_readEnv_eq hmf.1]; exact ⟨hmf.1, ⟨oLt, trivial, trivial, trivial⟩, hmm⟩)
    hBody
    (fun s s' hs hfr hml hfk hez => by
      obtain ⟨env, Δ, hmf, hlim, hle, _⟩ := hInvEnv s hs
      rw [miniFrameOk_readEnv_eq hmf.1] at hfk hez
      have hge : limVal ≤ env idx := by
        simp only [MiniExpr.eval, miniBinEval, hlim] at hez
        split_ifs at hez; omega
      exact hExit s s' env Δ hs hmf hlim (by omega) hml hfk
        (mutFrameInv_cond_step hmf hfr hml hfk) hfr)
    (fun s s' hs hfr hml hfk hnz => by
      obtain ⟨env, Δ, hmf, hlim, hle, _⟩ := hInvEnv s hs
      rw [miniFrameOk_readEnv_eq hmf.1] at hfk hnz
      have hlt : env idx < limVal := by
        simp only [MiniExpr.eval, miniBinEval, hlim] at hnz
        split_ifs at hnz <;> omega
      have hmf' := mutFrameInv_cond_step hmf hfr hml hfk
      refine ⟨hCont s s' env Δ hs hmf hlim hlt hml hfk hmf' hfr, ?_⟩
      rw [miniFrameOk_readEnv_eq hmf.1, miniFrameOk_readEnv_eq hfk])
    (fun s hs => by obtain ⟨_, _, hmf, _, _, hmm⟩ := hInvEnv s hs; exact ⟨hmf.1.1.hLen, by omega⟩)
    hInvPc (fun _ _ => rfl) hBodyPc hPostPc hBodyPos
theorem memFrame_orig_of_mutFrame {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {orig s0 s : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} {Δ : ℕ}
    (hfp : orig.mem.length + 2 = fp) (h0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hmf : MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s) :
    MemFrame cfg.M (fun _ => False) orig s :=
  ⟨le_trans h0.1 hmf.2.1.1, fun a ha _ hne => by
    have hlt0 : a < s0.mem.length := lt_of_lt_of_le ha h0.1
    have hnefp : ¬ (False ∨ (fp ≤ a ∧ a < fp + K)) := by rintro (h | ⟨h1, _⟩) <;> [exact h; omega]
    rw [hmf.2.1.2 a hlt0 hnefp hne, h0.2 a ha (fun h => h) hne]⟩
private theorem dgCountedLoopGen_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {idx : Fin K} {condE : MiniExpr K} {body : List MiniInstr}
    (P : ℕ → (Fin K → ℕ) → List ℕ → Prop) (EnvOk : (Fin K → ℕ) → Prop)
    {startVal limVal baseΔ iterΔ stepTime maxIter maxTotalTime : ℕ}
    (hStart : startVal ≤ limVal) (hLim : limVal - startVal ≤ maxIter)
    (hMem : s0.mem.length + baseΔ + (limVal - startVal) * iterΔ + (condE.memCost + 12) ≤
      cfg.maxMem) (hTime : (maxIter + 1) * (condE.timeCost + stepTime + 2) ≤ maxTotalTime)
    (hCond : ∀ env (s : MiniState), EnvOk env →
      condE.safe cfg witBits s.mem env ∧
      condE.eval cfg witBits s.mem env = if env idx < limVal then 1 else 0)
    (hPFrame : ∀ k env s s', P k env s.mem →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → P k env s'.mem)
    (hStep : ∀ k env, k < limVal - startVal → EnvOk env → env idx = startVal + k →
      MiniStateOk lib body cfg dataBits witBits (fun s => P k env s.mem ∧
          MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
            (baseΔ + k * iterΔ + condE.memCost) s)
        (fun s => ∃ env', P (k + 1) env' s.mem ∧ EnvOk env' ∧ env' idx = startVal + (k + 1) ∧
          MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env' vs cs
            (baseΔ + (k + 1) * iterΔ) s)
        stepTime) : MiniStateOk lib (whileMini (condE.compile 0) body) cfg dataBits witBits
      (fun s => ∃ env, P 0 env s.mem ∧ EnvOk env ∧ env idx = startVal ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs baseΔ s)
      (fun s => ∃ env, P (limVal - startVal) env s.mem ∧ EnvOk env ∧ env idx = limVal ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
          (baseΔ + (limVal - startVal) * iterΔ + condE.memCost) s)
      maxTotalTime := by
  let Inv : MiniState → Prop := fun s => ∃ k env, k ≤ limVal - startVal ∧ P k env s.mem ∧
    EnvOk env ∧ env idx = startVal + k ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs (baseΔ + k * iterΔ) s
  let BPre : MiniState → Prop := fun s => ∃ k env, k < limVal - startVal ∧ P k env s.mem ∧
    EnvOk env ∧ env idx = startVal + k ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
      (baseΔ + k * iterΔ + condE.memCost) s
  let Post : MiniState → Prop := fun s => ∃ env, P (limVal - startVal) env s.mem ∧
    EnvOk env ∧ env idx = limVal ∧
    MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
      (baseΔ + (limVal - startVal) * iterΔ + condE.memCost) s
  intro code
  exact miniStateOk_mono (P := Inv) (Q := Post)
    (fun s ⟨env, hp, he, hi, hmf⟩ =>
      ⟨0, env, Nat.zero_le _, hp, he, by omega, by simpa using hmf⟩)
    (fun _ h => h) le_rfl
    (dgWhile_ok Inv BPre Post (fun s => limVal - readEnv fp K s idx) hTime
      (fun s ⟨k, env, hk, _, _, hidx, hmf⟩ => by rw [miniFrameOk_readEnv_eq hmf.1, hidx]; omega)
      (fun s ⟨k, env, hk, _, he, _, hmf⟩ => by
        have hkm : k * iterΔ ≤ (limVal - startVal) * iterΔ := Nat.mul_le_mul_right _ hk
        have := hmf.2.2; rw [miniFrameOk_readEnv_eq hmf.1]
        exact ⟨hmf.1, (hCond env s he).1, by omega⟩)
      (fun {_} hext {_ ms _ _} hc hrel hlen hpc ⟨k, env, hk, hp, he, hidx, hmf⟩ hcont =>
        hStep k env hk he hidx hext hc hrel hlen hpc ⟨hp, hmf⟩
          fun s' hpc' ⟨env', hp', he', hi', hmf'⟩ =>
            have h1 : readEnv fp K ms idx = startVal + k := by
              rw [miniFrameOk_readEnv_eq hmf.1, hidx]
            have h2 : readEnv fp K s' idx = startVal + (k + 1) := by
              rw [miniFrameOk_readEnv_eq hmf'.1, hi']
            hcont s' hpc' ⟨⟨k + 1, env', by omega, hp', he', hi', hmf'⟩, by rw [h1, h2]; omega⟩)
      (fun s s' ⟨k, env, hk, hp, he, hidx, hmf⟩ hfr hml hfk hez => by
        rw [miniFrameOk_readEnv_eq hmf.1] at hfk hez; rw [(hCond env s he).2] at hez
        have hge : limVal ≤ env idx := by split_ifs at hez; omega
        have hkEq : k = limVal - startVal := (by omega); subst hkEq
        exact ⟨env, hPFrame _ env s s' hp hfr, he, by omega,
          mutFrameInv_cond_step hmf hfr hml hfk⟩)
      (fun s s' ⟨k, env, hk, hp, he, hidx, hmf⟩ hfr hml hfk hnz => by
        rw [miniFrameOk_readEnv_eq hmf.1] at hfk hnz; rw [(hCond env s he).2] at hnz
        have hlt : env idx < limVal := by
          split_ifs at hnz with h <;> [exact h; exact absurd rfl hnz]
        have hmf' := mutFrameInv_cond_step hmf hfr hml hfk
        refine ⟨⟨k, env, by omega, hPFrame k env s s' hp hfr, he, hidx, hmf'⟩, ?_⟩
        rw [miniFrameOk_readEnv_eq hmf.1, miniFrameOk_readEnv_eq hfk])
      (fun s ⟨k, _, hk, _, _, _, hmf⟩ => by
        have hkm : k * iterΔ ≤ (limVal - startVal) * iterΔ := Nat.mul_le_mul_right _ hk
        have := hmf.2.2; exact ⟨hmf.1.1.hLen, by omega⟩) (fun p s ⟨k, env, hk, hp, he, hidx, hmf⟩ =>
        ⟨k, env, hk, hp, he, hidx, mutFrameInv_with_pc p hmf⟩) (fun _ _ => rfl)
      (fun p s ⟨k, env, hk, hp, he, hidx, hmf⟩ =>
        ⟨k, env, hk, hp, he, hidx, mutFrameInv_with_pc p hmf⟩)
      (fun p s ⟨env, hp, he, hidx, hmf⟩ => ⟨env, hp, he, hidx, mutFrameInv_with_pc p hmf⟩)
      (fun s ⟨k, env, hk, _, _, hidx, hmf⟩ => by rw [miniFrameOk_readEnv_eq hmf.1, hidx]; omega))
theorem dgCountedLoop_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {idx lim : Fin K} {body : List MiniInstr} (P : ℕ → (Fin K → ℕ) → List ℕ → Prop)
    {startVal limVal baseΔ iterΔ stepTime maxIter maxTotalTime : ℕ}
    (hStart : startVal ≤ limVal) (hLim : limVal - startVal ≤ maxIter)
    (hMem : s0.mem.length + baseΔ + (limVal - startVal) * iterΔ + 30 ≤ cfg.maxMem)
    (hTime : (maxIter + 1) * (9 + stepTime + 2) ≤ maxTotalTime)
    (hPFrame : ∀ k env s s', P k env s.mem → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      P k env s'.mem)
    (hStep : ∀ k env, k < limVal - startVal → env lim = limVal → env idx = startVal + k →
      MiniStateOk lib body cfg dataBits witBits (fun s => P k env s.mem ∧
          MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
            (baseΔ + k * iterΔ + 18) s)
        (fun s => ∃ env', P (k + 1) env' s.mem ∧ env' lim = limVal ∧
          env' idx = startVal + (k + 1) ∧
          MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env' vs cs
            (baseΔ + (k + 1) * iterΔ) s) stepTime) :
    MiniStateOk lib (whileMini ((MiniExpr.bin .lt (.var idx) (.var lim)).compile 0) body)
      cfg dataBits witBits (fun s => ∃ env, P 0 env s.mem ∧ env lim = limVal ∧ env idx = startVal ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs baseΔ s)
      (fun s => ∃ env, P (limVal - startVal) env s.mem ∧ env lim = limVal ∧ env idx = limVal ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
          (baseΔ + (limVal - startVal) * iterΔ + 18) s) maxTotalTime :=
  dgCountedLoopGen_ok (condE := .bin .lt (.var idx) (.var lim))
    P (fun env => env lim = limVal) hStart hLim hMem hTime
    (fun env _ hl => ⟨⟨oLt, trivial, trivial, trivial⟩,
      by simp only [MiniExpr.eval, miniBinEval, hl]⟩)
    hPFrame hStep
/-- Constant-bound counted `while` loop over `MutFrameInv`. -/
theorem dgCountedLoopConst_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {idx : Fin K} {body : List MiniInstr} (P : ℕ → (Fin K → ℕ) → List ℕ → Prop)
    {startVal limVal baseΔ iterΔ stepTime maxIter maxTotalTime : ℕ}
    (hStart : startVal ≤ limVal) (hLim : limVal - startVal ≤ maxIter) (hLimW : limVal < 2 ^ cfg.W)
    (hMem : s0.mem.length + baseΔ + (limVal - startVal) * iterΔ + 24 ≤ cfg.maxMem)
    (hTime : (maxIter + 1) * (6 + stepTime + 2) ≤ maxTotalTime)
    (hPFrame : ∀ k env s s', P k env s.mem → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
      P k env s'.mem) (hStep : ∀ k env, k < limVal - startVal → env idx = startVal + k →
      MiniStateOk lib body cfg dataBits witBits (fun s => P k env s.mem ∧
          MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
            (baseΔ + k * iterΔ + 12) s)
        (fun s => ∃ env', P (k + 1) env' s.mem ∧ env' idx = startVal + (k + 1) ∧
          MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env' vs cs
            (baseΔ + (k + 1) * iterΔ) s) stepTime) :
    MiniStateOk lib (whileMini ((MiniExpr.bin .lt (.var idx) (.const limVal)).compile 0) body)
      cfg dataBits witBits (fun s => ∃ env, P 0 env s.mem ∧ env idx = startVal ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs baseΔ s)
      (fun s => ∃ env, P (limVal - startVal) env s.mem ∧ env idx = limVal ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
          (baseΔ + (limVal - startVal) * iterΔ + 12) s) maxTotalTime :=
  miniStateOk_mono (fun _ ⟨env, hp, hi, hmf⟩ => ⟨env, hp, trivial, hi, hmf⟩)
    (fun _ ⟨env, hp, _, hi, hmf⟩ => ⟨env, hp, hi, hmf⟩) le_rfl
    (dgCountedLoopGen_ok (condE := .bin .lt (.var idx) (.const limVal))
      P (fun _ => True) hStart hLim hMem hTime
      (fun _ _ _ => ⟨⟨oLt, trivial, hLimW, trivial⟩, rfl⟩)
      hPFrame (fun k env hk _ hi => miniStateOk_mono (fun _ h => h)
        (fun _ ⟨env', hp', hi', hmf'⟩ => ⟨env', hp', trivial, hi', hmf'⟩) le_rfl
        (hStep k env hk hi)))
theorem dgCallMem_ok {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {PreMem : List ℕ → List ℕ → Prop} {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hPreFrame : ∀ (m0 m1 : MiniState) a, MemFrame cfg.M (fun _ => False) m0 m1 →
      PreMem m0.mem a → PreMem m1.mem a) (hPostFrame : ∀ (m0 m1 m2 : MiniState) a res,
      MemFrame cfg.M (fun _ => False) m0 m1 → MemFrame cfg.M (fun _ => False) m1 m2 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (hPostSet : ∀ (m0 m1 m2 : MiniState) a res, cfg.minAddr ≤ fp → fp + K ≤ m0.mem.length →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) m1 m2 →
      PostMem m0.mem a m1.mem res → PostMem m0.mem a m2.mem res)
    (hResOne : ∀ m0 args m1 res, PostMem m0 args m1 res → res.length = 1)
    {iOut : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop}
    {Δ maxExtra maxTime maxΔ maxT : ℕ} (hAM : argsMemCost argEs + maxExtra + 20 ≤ maxΔ)
    (hAT : argsTimeCost argEs + maxTime + 7 ≤ maxT)
    (hP : ∀ s, P s → ∃ env, let args := evalArgs cfg witBits s.mem env argEs
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧
      PreMem s.mem args ∧ MemExtra args ≤ maxExtra ∧ TimeCost args ≤ maxTime ∧
      s.mem.length + argsMemCost argEs + MemExtra args + 20 ≤ cfg.maxMem ∧ (∀ s' retVal,
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env iOut retVal) vs cs (Δ + maxΔ) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        PostMem s.mem args s'.mem [retVal] → Q s')) :
    MiniStateOk lib (dgCall entryOff iOut argEs) cfg dataBits witBits P Q maxT :=
  dgCall_ok hSub hPreFrame
    (fun m a _ _ pc0 _ hp => hPreFrame m { miniCallPush cfg.M (pc0 + 1) m with pc := m.pc } a
      (memFrame_callPush cfg.M (pc0 + 1) m.pc m) hp)
    hPostFrame hPostSet hResOne hAM hAT hP
theorem dgCallPure_ok {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {PreArgs : List ℕ → Prop} {PostArgs : List ℕ → List ℕ → Prop} {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits
      (fun _ a => PreArgs a) (fun _ a _ res => PostArgs a res) MemExtra TimeCost)
    (hResOne : ∀ args res, PostArgs args res → res.length = 1)
    {iOut : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop}
    {Δ maxExtra maxTime maxΔ maxT : ℕ} (hAM : argsMemCost argEs + maxExtra + 20 ≤ maxΔ)
    (hAT : argsTimeCost argEs + maxTime + 7 ≤ maxT)
    (hP : ∀ s, P s → ∃ env, let args := evalArgs cfg witBits s.mem env argEs
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧
      PreArgs args ∧ MemExtra args ≤ maxExtra ∧ TimeCost args ≤ maxTime ∧
      s.mem.length + argsMemCost argEs + MemExtra args + 20 ≤ cfg.maxMem ∧ (∀ s' retVal,
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env iOut retVal) vs cs (Δ + maxΔ) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → PostArgs args [retVal] → Q s')) :
    MiniStateOk lib (dgCall entryOff iOut argEs) cfg dataBits witBits P Q maxT :=
  dgCall_ok hSub (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ args _ res h => hResOne args res h) hAM hAT hP
def dgGuardNz {K : ℕ} (condE : MiniExpr K) (body : List MiniInstr) : List MiniInstr :=
  seqMini (condE.compile 0) (ifJzMini [] body)
/-- Generic `if` wrapper over `MiniStateOk` frames (`condE = 0` -> `bThen`, `≠ 0` -> `bElse`). -/
theorem dgIf_ok {lib bThen bElse : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {vs cs : List ℕ}
    {condE : MiniExpr K} {Pre ThenPre ElsePre Post : MiniState → Prop} {BThen BElse maxT : ℕ}
    (hTime : condE.timeCost + max BThen BElse + 2 ≤ maxT) (hCond : ∀ s, Pre s →
      MiniFrameOk cfg Mut dataBits witBits s fp K (readEnv fp K s) [] vs cs ∧
      condE.safe cfg witBits s.mem (readEnv fp K s) ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem ∧
      (∀ s', MemFrame cfg.M (fun _ => False) s s' → s'.mem.length ≤ s.mem.length + condE.memCost →
        MiniFrameOk cfg Mut dataBits witBits s' fp K (readEnv fp K s) [] vs cs →
        (condE.eval cfg witBits s.mem (readEnv fp K s) = 0 → ThenPre s') ∧
        (condE.eval cfg witBits s.mem (readEnv fp K s) ≠ 0 → ElsePre s')))
    (hThen : MiniStateOk lib bThen cfg dataBits witBits ThenPre Post BThen)
    (hElse : MiniStateOk lib bElse cfg dataBits witBits ElsePre Post BElse)
    (hPostSafe : ∀ s, Post s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hPostPc : ∀ p s, Post s → Post { s with pc := p }) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse)) cfg dataBits witBits
      Pre Post maxT :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h) hTime
    (miniStateOk_ifExpr (readEnv fp K) condE vs cs
      (fun s hp => let c := hCond s hp; ⟨c.1, c.2.1, c.2.2.1⟩)
      (fun {_} he' {_ _ _ _} hc' hr' hl' hp' ⟨s0, hp0, hez, hfr0, hm0, hml0⟩ hct' =>
        hThen he' hc' hr' hl' hp' (((hCond s0 hp0).2.2.2 _ hm0 hml0 hfr0).1 hez) hct')
      (fun {_} he' {_ _ _ _} hc' hr' hl' hp' ⟨s0, hp0, hez, hfr0, hm0, hml0⟩ hct' =>
        hElse he' hc' hr' hl' hp' (((hCond s0 hp0).2.2.2 _ hm0 hml0 hfr0).2 hez) hct')
      hPostSafe (fun s p hs => hPostPc p s hs))
theorem dgGuardNz_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {condE : MiniExpr K} {body : List MiniInstr}
    {Pre BodyPre Post : MiniState → Prop} {BBody maxT : ℕ}
    (hTime : condE.timeCost + BBody + 2 ≤ maxT) (hPre : ∀ s, Pre s → ∃ env Δ,
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      condE.safe cfg witBits s.mem env ∧ s.mem.length + condE.memCost + 12 ≤ cfg.maxMem ∧
      (∀ s', MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
          (Δ + condE.memCost) s' → MemFrame cfg.M (fun _ => False) s s' →
        (condE.eval cfg witBits s.mem env = 0 → Post s') ∧
        (condE.eval cfg witBits s.mem env ≠ 0 → BodyPre s')))
    (hBody : MiniStateOk lib body cfg dataBits witBits BodyPre Post BBody)
    (hPostSafe : ∀ s, Post s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hPostPc : ∀ p s, Post s → Post { s with pc := p }) :
    MiniStateOk lib (dgGuardNz condE body) cfg dataBits witBits Pre Post maxT := by
  refine dgIf_ok (Mut := Mut) (fp := fp) (vs := vs) (cs := cs) (ThenPre := Post)
    (BThen := 0) (BElse := BBody) (by omega) ?_ ?_ hBody hPostSafe hPostPc
  · intro s hp
    obtain ⟨env, Δ, hmf, hcs, hmm, hfn⟩ := hPre s hp; rw [miniFrameOk_readEnv_eq hmf.1]
    refine ⟨hmf.1, hcs, hmm, fun s' hfr hml hfk => ?_⟩
    exact hfn s' (mutFrameInv_cond_step hmf ⟨hfr.1, fun a ha _ hne => hfr.2 a ha (fun h => h) hne⟩
      hml hfk) hfr
  · intro c he off ms b rem hc hrel hlen hpc hp hcont
    exact miniHaltsWith_mono (by omega) (hcont ms hpc hp)
def dgProdLoopCode {K : ℕ} (okIdx idx limIdx : Fin K) (predE : MiniExpr K) : List MiniInstr :=
  whileMini ((MiniExpr.bin .lt (.var idx) (.var limIdx)).compile 0) (dgSeqs [
    dgSet okIdx (.bin .mul (.var okIdx) predE), dgSet idx (.bin .add (.var idx) (.const 1))])
open Classical in
private theorem dgProdLoopGen_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {okIdx idx : Fin K} {condE predE : MiniExpr K} (h1 : okIdx ≠ idx)
    {P : List ℕ → (Fin K → ℕ) → Prop} (EnvOk : (Fin K → ℕ) → Prop)
    {test : List ℕ → (Fin K → ℕ) → ℕ → Prop}
    {startVal limVal baseΔ iterΔ stepTime maxIter maxTotalTime : ℕ}
    (hStart : startVal ≤ limVal) (hLim : limVal - startVal ≤ maxIter)
    (hmP : condE.memCost + predE.memCost + 46 ≤ iterΔ) (htP : predE.timeCost + 25 ≤ stepTime)
    (hTime : (maxIter + 1) * (condE.timeCost + stepTime + 2) ≤ maxTotalTime)
    (hMem : s0.mem.length + baseΔ + (limVal - startVal) * iterΔ + (condE.memCost + 12) ≤
      cfg.maxMem)
    (hLimW : ∀ s env, MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs → EnvOk env →
      limVal < 2 ^ cfg.W)
    (hCond : ∀ env (s : MiniState), EnvOk env →
      condE.safe cfg witBits s.mem env ∧
      condE.eval cfg witBits s.mem env = if env idx < limVal then 1 else 0)
    (hEnvUpd : ∀ env v1 v2, EnvOk env →
      EnvOk (Function.update (Function.update env okIdx v1) idx v2))
    (hFrameP : ∀ (s s' : MiniState) env0, P s.mem env0 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → P s'.mem env0)
    (hTestFrame : ∀ (s s' : MiniState) env0 t, startVal ≤ t → t < limVal → P s.mem env0 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        (test s'.mem env0 t ↔ test s.mem env0 t))
    (hPred : ∀ (s : MiniState) env env0 k, k < limVal - startVal → P s.mem env0 →
      EnvOk env → env idx = startVal + k → env okIdx < 2 →
      (∀ r, r ≠ okIdx → r ≠ idx → env r = env0 r) → predE.safe cfg witBits s.mem env ∧
      predE.eval cfg witBits s.mem env = if test s.mem env0 (startVal + k) then 1 else 0) :
    MiniStateOk lib (whileMini (condE.compile 0) (dgSeqs [
        dgSet okIdx (.bin .mul (.var okIdx) predE),
        dgSet idx (.bin .add (.var idx) (.const 1))])) cfg dataBits witBits
      (fun s => ∃ env0, P s.mem env0 ∧ EnvOk env0 ∧ env0 idx = startVal ∧ env0 okIdx < 2 ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env0 vs cs baseΔ s)
      (fun s => ∃ env0 env1, P s.mem env0 ∧ (∀ r, r ≠ okIdx → r ≠ idx → env1 r = env0 r) ∧
        EnvOk env1 ∧ env1 idx = limVal ∧
        env1 okIdx = (if env0 okIdx = 1 ∧ ∀ t, startVal ≤ t → t < limVal → test s.mem env0 t
          then 1 else 0) ∧ MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env1 vs cs
          (baseΔ + (limVal - startVal) * iterΔ + condE.memCost) s) maxTotalTime := by
  let InvP : ℕ → (Fin K → ℕ) → List ℕ → Prop := fun k env m =>
    k ≤ limVal - startVal ∧ ∃ env0, P m env0 ∧ EnvOk env0 ∧ env0 idx = startVal ∧
      env0 okIdx < 2 ∧ (∀ r, r ≠ okIdx → r ≠ idx → env r = env0 r) ∧
      env okIdx = (if env0 okIdx = 1 ∧ ∀ t, startVal ≤ t → t < startVal + k → test m env0 t
        then 1 else 0)
  have hLoop : MiniStateOk lib (whileMini (condE.compile 0) (dgSeqs [
      dgSet okIdx (.bin .mul (.var okIdx) predE),
      dgSet idx (.bin .add (.var idx) (.const 1))])) cfg dataBits witBits
    (fun s => ∃ env, InvP 0 env s.mem ∧ EnvOk env ∧ env idx = startVal ∧
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs baseΔ s)
    (fun s => ∃ env, InvP (limVal - startVal) env s.mem ∧ EnvOk env ∧ env idx = limVal ∧
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs
        (baseΔ + (limVal - startVal) * iterΔ + condE.memCost) s) maxTotalTime :=
    dgCountedLoopGen_ok (lib := lib) InvP EnvOk (idx := idx) (condE := condE)
    (startVal := startVal) (limVal := limVal) (baseΔ := baseΔ) (iterΔ := iterΔ)
    (stepTime := stepTime) (maxIter := maxIter) (maxTotalTime := maxTotalTime)
    hStart hLim hMem hTime hCond
    (fun k env s s' ⟨hkLe, env0, hp, he0, hi, ho, hro, hok⟩ hfr =>
      ⟨hkLe, env0, hFrameP s s' env0 hp hfr, he0, hi, ho, hro, by
        rw [hok]; congr 1; apply propext
        exact ⟨fun ⟨a, b⟩ => ⟨a, fun t h1 h2 =>
            (hTestFrame s s' env0 t h1 (by omega) hp hfr).2 (b t h1 h2)⟩,
          fun ⟨a, b⟩ => ⟨a, fun t h1 h2 =>
            (hTestFrame s s' env0 t h1 (by omega) hp hfr).1 (b t h1 h2)⟩⟩⟩)
    (fun k env hk hev hidx => by
      let Mid : MiniState → Prop := fun s' => ∃ env0, P s'.mem env0 ∧ EnvOk env0 ∧
        env0 idx = startVal ∧ env0 okIdx < 2 ∧ (∀ r, r ≠ okIdx → r ≠ idx → env r = env0 r) ∧
        env okIdx = (if env0 okIdx = 1 ∧ ∀ t, startVal ≤ t → t < startVal + k → test s'.mem env0 t
          then 1 else 0) ∧
        limVal < 2 ^ cfg.W ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env okIdx
            (if env okIdx = 1 ∧ test s'.mem env0 (startVal + k) then 1 else 0))
          vs cs (baseΔ + k * iterΔ + condE.memCost + (predE.memCost + 20)) s'
      intro code
      refine miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (show predE.timeCost + 10 + 11 ≤ stepTime by omega)
        (miniStateOk_seq (R := Mid) (c1 := predE.timeCost + 10) (c2 := 11)
          (dgSet_ok (Mut := Mut) (dataBits := dataBits) (fp := fp) (s0 := s0)
            (vs := vs) (cs := cs) (i := okIdx) (e := .bin .mul (.var okIdx) predE)
            (P := fun s => InvP k env s.mem ∧ MutFrameInv cfg Mut (fun _ => False)
              dataBits witBits fp K s0 env vs cs (baseΔ + k * iterΔ + condE.memCost) s)
            (Q := Mid) (Δ := baseΔ + k * iterΔ + condE.memCost) (Δ' := predE.memCost + 20)
            (maxT := predE.timeCost + 10) (by dsimp only [MiniExpr.memCost]; omega)
            (by dsimp only [MiniExpr.timeCost]; omega)
            (fun s ⟨⟨_, env0, hp, he0, hi, ho, hro, hok⟩, hmf⟩ => by
              have hok2 : env okIdx < 2 := by rw [hok]; split_ifs <;> decide
              have ⟨hsfP, hevP⟩ := hPred s env env0 k hk hp hev hidx hok2 hro
              have hsf : (MiniExpr.bin .mul (.var okIdx) predE).safe cfg witBits s.mem env := by
                refine ⟨oMl, trivial, hsfP, ?_⟩
                change env okIdx * predE.eval cfg witBits s.mem env < 2 ^ cfg.W
                rw [hevP]; split_ifs
                · exact lt_of_le_of_lt (by omega : env okIdx * 1 ≤ 1) (cW (by decide))
                · exact lt_of_le_of_lt (by omega : env okIdx * 0 ≤ 1) (cW (by decide))
              have hLW : limVal < 2 ^ cfg.W := hLimW s env hmf.1 hev; have := hmf.2.2
              have hkm : k * iterΔ + iterΔ ≤ (limVal - startVal) * iterΔ := by
                have : (k + 1) * iterΔ ≤ (limVal - startVal) * iterΔ :=
                  Nat.mul_le_mul_right _ (by omega)
                nlinarith
              refine ⟨env, hmf, hsf, by dsimp only [MiniExpr.memCost]; omega, fun s' hf' hfr => ?_⟩
              have hok' : env okIdx = (if env0 okIdx = 1 ∧
                  ∀ t, startVal ≤ t → t < startVal + k → test s'.mem env0 t then 1 else 0) := by
                rw [hok]; congr 1; apply propext
                exact ⟨fun ⟨a, b⟩ => ⟨a, fun t h1 h2 =>
                    (hTestFrame s s' env0 t h1 (by omega) hp hfr).2 (b t h1 h2)⟩,
                  fun ⟨a, b⟩ => ⟨a, fun t h1 h2 =>
                    (hTestFrame s s' env0 t h1 (by omega) hp hfr).1 (b t h1 h2)⟩⟩
              have hev1 : Function.update env okIdx
                  ((MiniExpr.bin .mul (.var okIdx) predE).eval cfg witBits s.mem env) =
                  Function.update env okIdx (if env okIdx = 1 ∧ test s'.mem env0 (startVal + k)
                    then 1 else 0) := by
                dsimp only [MiniExpr.eval, miniBinEval]; rw [hevP]
                rw [show (test s.mem env0 (startVal + k) ↔ test s'.mem env0 (startVal + k)) from
                  (hTestFrame s s' env0 (startVal + k) (by omega) (by omega) hp hfr).symm]
                rcases (by omega : env okIdx = 0 ∨ env okIdx = 1) with h0 | h1'
                · by_cases ht : test s'.mem env0 (startVal + k) <;> simp [h0, ht]
                · by_cases ht : test s'.mem env0 (startVal + k) <;> simp [h1', ht]
              rw [hev1] at hf'
              exact ⟨env0, hFrameP s s' env0 hp hfr, he0, hi, ho, hro, hok', hLW, hf'⟩))
          (dgSet_ok (Mut := Mut) (dataBits := dataBits) (fp := fp) (s0 := s0)
            (vs := vs) (cs := cs) (i := idx) (e := .bin .add (.var idx) (.const 1)) (P := Mid)
            (Δ := baseΔ + k * iterΔ + condE.memCost + (predE.memCost + 20))
            (Δ' := iterΔ - condE.memCost - (predE.memCost + 20)) (maxT := 11)
            (by dsimp only [MiniExpr.memCost]; omega) (by dsimp only [MiniExpr.timeCost]; omega)
            (fun s ⟨env0, hp, he0, hi, ho, hro, hok, hLW, hf'⟩ => by
              let e1 := Function.update env okIdx
                (if env okIdx = 1 ∧ test s.mem env0 (startVal + k) then 1 else 0)
              have hk1 : e1 idx + 1 < 2 ^ cfg.W := by
                dsimp only [e1]; rw [Function.update_of_ne h1.symm, hidx]; omega
              have hsf : (MiniExpr.bin .add (.var idx) (.const 1)).safe cfg witBits s.mem e1 :=
                ⟨oAd, trivial, cW1, hk1⟩
              have := hf'.2.2
              have hkm : k * iterΔ + iterΔ ≤ (limVal - startVal) * iterΔ := by
                have : (k + 1) * iterΔ ≤ (limVal - startVal) * iterΔ :=
                  Nat.mul_le_mul_right _ (by omega)
                nlinarith
              refine ⟨e1, hf', hsf, by dsimp only [MiniExpr.memCost]; omega,
                fun s' hf'' hfr' => ?_⟩
              let e2 := Function.update e1 idx (startVal + (k + 1))
              have hev2 : Function.update e1 idx
                  ((MiniExpr.bin .add (.var idx) (.const 1)).eval cfg witBits s.mem e1) = e2 := by
                dsimp only [MiniExpr.eval, miniBinEval, e2]
                have he1 : e1 idx = startVal + k := by
                  dsimp only [e1]; rw [Function.update_of_ne h1.symm, hidx]
                rw [he1, show startVal + k + 1 = startVal + (k + 1) by omega]
              rw [hev2] at hf''
              have hmfOut : MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 e2
                  vs cs (baseΔ + (k + 1) * iterΔ) s' := by
                have hmul : (k + 1) * iterΔ = k * iterΔ + iterΔ := by nlinarith
                exact mutFrameInv_mono_delta (by omega) hf''
              refine ⟨e2, ⟨by omega, env0, hFrameP s s' env0 hp hfr', he0, hi, ho,
                fun r hr1 hr2 => by
                  dsimp only [e2, e1]
                  rw [Function.update_of_ne hr2, Function.update_of_ne hr1]; exact hro r hr1 hr2,
                ?_⟩, hEnvUpd env _ _ hev, Function.update_self _ _ _, hmfOut⟩
              · dsimp only [e2, e1]; rw [Function.update_of_ne h1, Function.update_self]
                by_cases hA : env0 okIdx = 1 ∧ ∀ t, startVal ≤ t → t < startVal + (k + 1) →
                    test s'.mem env0 t
                · have hPrev : env0 okIdx = 1 ∧ ∀ t, startVal ≤ t → t < startVal + k →
                      test s.mem env0 t := ⟨hA.1, fun t ht1 ht2 =>
                    (hTestFrame s s' env0 t ht1 (by omega) hp hfr').1 (hA.2 t ht1 (by omega))⟩
                  have hNow : test s.mem env0 (startVal + k) :=
                    (hTestFrame s s' env0 (startVal + k) (by omega) (by omega) hp hfr').1
                      (hA.2 (startVal + k) (by omega) (by omega))
                  rw [if_pos hA, hok, if_pos hPrev, if_pos ⟨rfl, hNow⟩]
                · rw [if_neg hA]
                  by_cases hPrev : env0 okIdx = 1 ∧ ∀ t, startVal ≤ t → t < startVal + k →
                      test s.mem env0 t
                  · have hNotNow : ¬ test s.mem env0 (startVal + k) := fun ht => hA
                      ⟨hPrev.1, fun t ht1 ht2 => by
                        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : t < startVal + k + 1) with
                          hlt | rfl
                        · exact (hTestFrame s s' env0 t ht1 (by omega) hp hfr').2
                            (hPrev.2 t ht1 hlt)
                        · exact (hTestFrame s s' env0 (startVal + k) (by omega) (by omega) hp
                            hfr').2 ht⟩
                    rw [hok, if_pos hPrev, if_neg (by simp [hNotNow])]
                  · rw [hok, if_neg hPrev, if_neg (by simp)]))))
  intro code
  exact miniStateOk_mono
    (fun s ⟨env0, hp, he0, hi, ho, hmf⟩ =>
      ⟨env0, ⟨Nat.zero_le _, env0, hp, he0, hi, ho, fun _ _ _ => rfl, by
      simp only [Nat.add_zero]; by_cases heq : env0 okIdx = 1
      · rw [if_pos ⟨heq, fun t h1 h2 => by omega⟩, heq]
      · have : env0 okIdx = 0 := by omega
        simp [this]⟩, he0, hi, hmf⟩)
    (fun s ⟨env1, ⟨_, env0, hp, _, _, _, hro, hok⟩, he1, hidxEq, hmf⟩ => ⟨env0, env1, hp, hro, he1,
      hidxEq, by simpa [show startVal + (limVal - startVal) = limVal by omega] using hok, hmf⟩)
    le_rfl hLoop
open Classical in
theorem dgProdLoop_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {okIdx idx limIdx : Fin K} {predE : MiniExpr K}
    (h1 : okIdx ≠ idx) (h2 : okIdx ≠ limIdx) (h3 : idx ≠ limIdx)
    {P : List ℕ → (Fin K → ℕ) → Prop} {test : List ℕ → (Fin K → ℕ) → ℕ → Prop}
    {startVal limVal baseΔ iterΔ stepTime maxIter maxTotalTime : ℕ}
    (hStart : startVal ≤ limVal) (hLim : limVal - startVal ≤ maxIter)
    (hmP : predE.memCost + 64 ≤ iterΔ) (htP : predE.timeCost + 25 ≤ stepTime)
    (hTime : (maxIter + 1) * (9 + stepTime + 2) ≤ maxTotalTime)
    (hMem : s0.mem.length + baseΔ + (limVal - startVal) * iterΔ + 30 ≤ cfg.maxMem)
    (hFrameP : ∀ (s s' : MiniState) env0, P s.mem env0 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → P s'.mem env0)
    (hTestFrame : ∀ (s s' : MiniState) env0 t, startVal ≤ t → t < limVal → P s.mem env0 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        (test s'.mem env0 t ↔ test s.mem env0 t))
    (hPred : ∀ (s : MiniState) env env0 k, k < limVal - startVal → P s.mem env0 →
      env limIdx = limVal → env idx = startVal + k → env okIdx < 2 →
      (∀ r, r ≠ okIdx → r ≠ idx → env r = env0 r) → predE.safe cfg witBits s.mem env ∧
      predE.eval cfg witBits s.mem env = if test s.mem env0 (startVal + k) then 1 else 0) :
    MiniStateOk lib (dgProdLoopCode okIdx idx limIdx predE) cfg dataBits witBits
      (fun s => ∃ env0, P s.mem env0 ∧ env0 limIdx = limVal ∧ env0 idx = startVal ∧
        env0 okIdx < 2 ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env0 vs cs baseΔ s)
      (fun s => ∃ env0 env1, P s.mem env0 ∧ (∀ r, r ≠ okIdx → r ≠ idx → env1 r = env0 r) ∧
        env1 limIdx = limVal ∧ env1 idx = limVal ∧
        env1 okIdx = (if env0 okIdx = 1 ∧ ∀ t, startVal ≤ t → t < limVal → test s.mem env0 t
          then 1 else 0) ∧ MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env1 vs cs
          (baseΔ + (limVal - startVal) * iterΔ + 18) s) maxTotalTime :=
  dgProdLoopGen_ok (condE := .bin .lt (.var idx) (.var limIdx))
    h1 (fun env => env limIdx = limVal) hStart hLim
    (by dsimp only [MiniExpr.memCost]; omega) htP hTime hMem
    (fun _ env hf hl => by
      rw [← hl]; exact hf.1.hMemLt (env limIdx) (List.mem_of_getElem? (hf.2.2.2 limIdx)))
    (fun env _ hl => ⟨⟨oLt, trivial, trivial, trivial⟩,
      by simp only [MiniExpr.eval, miniBinEval, hl]⟩)
    (fun env v1 v2 hl => by rw [Function.update_of_ne h3.symm, Function.update_of_ne h2.symm, hl])
    hFrameP hTestFrame hPred
open Classical in
/-- Constant-bound product `while` loop over `MutFrameInv`. -/
theorem dgProdLoopConst_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {okIdx idx : Fin K} {limVal : ℕ} {predE : MiniExpr K} (h1 : okIdx ≠ idx)
    {P : List ℕ → (Fin K → ℕ) → Prop} {test : List ℕ → (Fin K → ℕ) → ℕ → Prop}
    {startVal baseΔ iterΔ stepTime maxIter maxTotalTime : ℕ}
    (hStart : startVal ≤ limVal) (hLim : limVal - startVal ≤ maxIter) (hLimW : limVal < 2 ^ cfg.W)
    (hmP : predE.memCost + 58 ≤ iterΔ) (htP : predE.timeCost + 25 ≤ stepTime)
    (hTime : (maxIter + 1) * (6 + stepTime + 2) ≤ maxTotalTime)
    (hMem : s0.mem.length + baseΔ + (limVal - startVal) * iterΔ + 24 ≤ cfg.maxMem)
    (hFrameP : ∀ (s s' : MiniState) env0, P s.mem env0 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → P s'.mem env0)
    (hTestFrame : ∀ (s s' : MiniState) env0 t, startVal ≤ t → t < limVal → P s.mem env0 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        (test s'.mem env0 t ↔ test s.mem env0 t))
    (hPred : ∀ (s : MiniState) env env0 k, k < limVal - startVal → P s.mem env0 →
      env idx = startVal + k → env okIdx < 2 → (∀ r, r ≠ okIdx → r ≠ idx → env r = env0 r) →
      predE.safe cfg witBits s.mem env ∧
      predE.eval cfg witBits s.mem env = if test s.mem env0 (startVal + k) then 1 else 0) :
    MiniStateOk lib (whileMini ((MiniExpr.bin .lt (.var idx) (.const limVal)).compile 0)
        (dgSeqs [dgSet okIdx (.bin .mul (.var okIdx) predE),
          dgSet idx (.bin .add (.var idx) (.const 1))])) cfg dataBits witBits
      (fun s => ∃ env0, P s.mem env0 ∧ env0 idx = startVal ∧ env0 okIdx < 2 ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env0 vs cs baseΔ s)
      (fun s => ∃ env0 env1, P s.mem env0 ∧ (∀ r, r ≠ okIdx → r ≠ idx → env1 r = env0 r) ∧
        env1 idx = limVal ∧
        env1 okIdx = (if env0 okIdx = 1 ∧ ∀ t, startVal ≤ t → t < limVal → test s.mem env0 t
          then 1 else 0) ∧ MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env1 vs cs
          (baseΔ + (limVal - startVal) * iterΔ + 12) s) maxTotalTime :=
  miniStateOk_mono (fun _ ⟨env0, hp, hi, ho, hmf⟩ => ⟨env0, hp, trivial, hi, ho, hmf⟩)
    (fun _ ⟨env0, env1, hp, hro, _, hi, hok, hmf⟩ => ⟨env0, env1, hp, hro, hi, hok, hmf⟩) le_rfl
    (dgProdLoopGen_ok (condE := .bin .lt (.var idx) (.const limVal))
      h1 (fun _ => True) hStart hLim
      (by dsimp only [MiniExpr.memCost]; omega) htP hTime hMem (fun _ _ _ _ => hLimW)
      (fun _ _ _ => ⟨⟨oLt, trivial, hLimW, trivial⟩, rfl⟩) (fun _ _ _ _ => trivial)
      hFrameP hTestFrame (fun s env env0 k hk hp _ hi ho hro =>
        hPred s env env0 k hk hp hi ho hro))
/-- `dgSet` step updating `MutFrameInv` environment cleanly with an auxiliary state predicate. -/
theorem dgSet_mut_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {i : Fin K} {e : MiniExpr K} {env env' : Fin K → ℕ} {Δ Δ' maxT : ℕ} {P Q : MiniState → Prop}
    (hmE : e.memCost + 10 ≤ Δ') (htE : e.timeCost + 5 ≤ maxT)
    (hmax : ms0.mem.length + Δ + e.memCost + 14 ≤ cfg.maxMem)
    (hOk : ∀ s, MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s →
      P s → e.safe cfg witBits s.mem env ∧
        Function.update env i (e.eval cfg witBits s.mem env) = env' ∧
        (∀ s', MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → Q s')) :
    MiniStateOk lib (dgSet i e) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧ P s)
      (fun s' => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env' vs cs
        (Δ + Δ') s' ∧ Q s') maxT :=
  dgSet_ok hmE htE (fun s ⟨hf, hp⟩ => by
    have := hf.2.2; obtain ⟨hsf, hupd, hq⟩ := hOk s hf hp
    exact ⟨env, hf, hsf, by omega, fun s' hf' hfr => ⟨hupd ▸ hf', hq s' hfr⟩⟩)
/-- Multiply two local variables into a third inside `MutFrameInv`. -/
theorem dgSet_mul_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {i a b : Fin K} {env env' : Fin K → ℕ} {Δ Δ1 : ℕ}
    (hΔ : Δ + 28 ≤ Δ1) (hmax : ms0.mem.length + Δ + 32 ≤ cfg.maxMem)
    (hMul : env a * env b < 2 ^ cfg.W) (hUpd : Function.update env i (env a * env b) = env') :
    MiniStateOk lib (dgSet i (.bin .mul (.var a) (.var b))) cfg dataBits witBits
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ)
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env' vs cs Δ1) 14 :=
  miniStateOk_mono (fun _ h => ⟨h, trivial⟩) (fun _ ⟨hf, _⟩ => mutFrameInv_mono_delta hΔ hf)
    le_rfl (dgSet_mut_ok (i := i) (e := .bin .mul (.var a) (.var b)) (Δ := Δ) (Δ' := 28)
      (maxT := 14) (P := fun _ => True) (Q := fun _ => True)
      (by dsimp only [MiniExpr.memCost]; decide) (by dsimp only [MiniExpr.timeCost]; decide)
      (by dsimp only [MiniExpr.memCost]; omega)
      (fun _ _ _ => ⟨⟨oMl, trivial, trivial, hMul⟩, hUpd, fun _ _ => trivial⟩))
/-- Sequential `dgSets` over `MutFrameInv` with an extra invariant preserved across frame edits. -/
theorem dgSets_mut_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {env env' : Fin K → ℕ} {Δ Δ' maxT : ℕ} (steps : List (Fin K × MiniExpr K))
    {Extra : MiniState → Prop}
    (hExtra : ∀ s s', Extra s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → Extra s')
    (hDm : dgSetsMem steps ≤ Δ') (hDt : dgSetsTime steps ≤ maxT)
    (hmax : ms0.mem.length + Δ + Δ' + 14 ≤ cfg.maxMem)
    (hsafe : ∀ s, MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s →
      Extra s → dgSetsSafe cfg witBits fp s.mem env steps ∧
        dgSetsEval cfg witBits s.mem env steps = env') :
    MiniStateOk lib (dgSets steps) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧
        Extra s)
      (fun s' => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env' vs cs
        (Δ + Δ') s' ∧ Extra s') maxT := by
  intro c he off ms b rem hc hrel hlen hpc ⟨hf, hex⟩ hcont; obtain ⟨hsf, hev⟩ := hsafe ms hf hex
  exact miniStateOk_mono (fun _ h => h)
    (fun s' ⟨hf', hex', _⟩ => by
      rw [hev] at hf'; exact ⟨mutFrameInv_mono_delta (by omega) hf', hex'⟩)
    hDt (dgSets_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := K) (ms0 := ms0) (vs := vs) (cs := cs)
      (m0 := ms.mem) (env := env) (Δ := Δ) steps hExtra hsf (by omega))
    he hc hrel hlen hpc ⟨hf, hex, le_rfl, fun _ _ _ _ => rfl⟩ hcont
/-- Pure `dgSets` over `MutFrameInv` with `Extra = True`. -/
theorem dgSetsPure_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {env env' : Fin K → ℕ} {Δ Δ1 maxT : ℕ} (steps : List (Fin K × MiniExpr K))
    (hΔ : Δ + dgSetsMem steps ≤ Δ1) (hDt : dgSetsTime steps ≤ maxT)
    (hmax : ms0.mem.length + Δ + dgSetsMem steps + 14 ≤ cfg.maxMem)
    (hsafe : ∀ s, MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s →
      dgSetsSafe cfg witBits fp s.mem env steps ∧ dgSetsEval cfg witBits s.mem env steps = env') :
    MiniStateOk lib (dgSets steps) cfg dataBits witBits
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ)
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env' vs cs Δ1) maxT :=
  miniStateOk_mono (fun _ h => ⟨h, trivial⟩) (fun _ ⟨hf, _⟩ => mutFrameInv_mono_delta hΔ hf)
    le_rfl (dgSets_mut_ok steps (Extra := fun _ => True) (fun _ _ h _ => h) le_rfl hDt hmax
      (fun s hf _ => hsafe s hf))
/-- False-guard branch of `dgGuardNz` over `MutFrameInv`. -/
theorem dgGuardNz_false_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {e : MiniExpr K} {b : List MiniInstr} {env : Fin K → ℕ} {Δ maxT : ℕ}
    {P Post : MiniState → Prop} (hT : e.timeCost + 12 ≤ maxT)
    (hPostSafe : ∀ s, Post s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hPostPc : ∀ p s, Post s → Post { s with pc := p }) (hPre : ∀ s, P s →
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem ∧
      e.eval cfg witBits s.mem env = 0) (hPost : ∀ s',
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs (Δ + e.memCost) s' →
      Post s') : MiniStateOk lib (dgGuardNz e b) cfg dataBits witBits P Post maxT :=
  dgGuardNz_ok (BBody := 10) (by omega)
    (fun s hp => by
      obtain ⟨hmf, hsf, hmem, hez⟩ := hPre s hp
      exact ⟨env, Δ, hmf, hsf, hmem, fun s' hmf' _ =>
        ⟨fun _ => hPost s' hmf', fun hnz => absurd hez hnz⟩⟩)
    (fun _ _ _ _ _ _ _ _ _ h => False.elim h) hPostSafe hPostPc
/-- True-guard branch of `dgGuardNz` over `MutFrameInv`. -/
theorem dgGuardNz_true_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {e : MiniExpr K} {b : List MiniInstr} {env : Fin K → ℕ} {Δ BBody maxT : ℕ}
    {Pre BodyPre Post : MiniState → Prop} (hT : e.timeCost + BBody + 2 ≤ maxT) (hPre : ∀ s, Pre s →
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem ∧
      e.eval cfg witBits s.mem env ≠ 0 ∧
      (∀ s', MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs
          (Δ + e.memCost) s' → MemFrame cfg.M (fun _ => False) s s' → BodyPre s'))
    (hBody : MiniStateOk lib b cfg dataBits witBits BodyPre Post BBody)
    (hPostSafe : ∀ s, Post s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hPostPc : ∀ p s, Post s → Post { s with pc := p }) :
    MiniStateOk lib (dgGuardNz e b) cfg dataBits witBits Pre Post maxT :=
  dgGuardNz_ok hT
    (fun s hp => by
      obtain ⟨hmf, hsf, hmem, hnz, hmk⟩ := hPre s hp
      exact ⟨env, Δ, hmf, hsf, hmem, fun s' hmf' hfr =>
        ⟨fun hez => absurd hez hnz, fun _ => hmk s' hmf' hfr⟩⟩)
    hBody hPostSafe hPostPc
/-- Wrapper around `dgIf_ok` exposing `MutFrameInv` directly at the branch join. -/
theorem dgIf_cond_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {condE : MiniExpr K} {bThen bElse : List MiniInstr}
    {P ThenPre ElsePre Post : MiniState → Prop} {BThen BElse maxT : ℕ}
    (hTime : condE.timeCost + max BThen BElse + 2 ≤ maxT) (hPre : ∀ s, P s → ∃ env Δ,
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧
      condE.safe cfg witBits s.mem env ∧ s.mem.length + condE.memCost + 12 ≤ cfg.maxMem ∧
      (∀ s', MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs
          (Δ + condE.memCost) s' → MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) s s' →
        (condE.eval cfg witBits s.mem env = 0 → ThenPre s') ∧
        (condE.eval cfg witBits s.mem env ≠ 0 → ElsePre s')))
    (hThen : MiniStateOk lib bThen cfg dataBits witBits ThenPre Post BThen)
    (hElse : MiniStateOk lib bElse cfg dataBits witBits ElsePre Post BElse)
    (hPostSafe : ∀ s, Post s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hPostPc : ∀ p s, Post s → Post { s with pc := p }) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse))
      cfg dataBits witBits P Post maxT :=
  dgIf_ok hTime (fun s hp => by
    obtain ⟨env, Δ, hmf, hsf, hmx, hbr⟩ := hPre s hp; rw [miniFrameOk_readEnv_eq hmf.1]
    exact ⟨hmf.1, hsf, hmx, fun s' hfr hml hfk =>
      let hfr' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) s s' :=
        ⟨hfr.1, fun a ha _ hne => hfr.2 a ha False.elim hne⟩
      hbr s' (mutFrameInv_cond_step hmf hfr' hml hfk) hfr'⟩)
    hThen hElse hPostSafe hPostPc
/-- Call `readBEDataSlice` inside `MutFrameInv` while preserving `P`. -/
theorem dgCallReadBE_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ} {offReadBE : ℕ}
    (hSub : MiniSubSpec readBEDataSliceCode lib offReadBE cfg dataBits witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len (fun i => if i < limit then dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    {dst : Fin K} {argEs : List (MiniExpr K)} {env env' : Fin K → ℕ}
    {len offVal base limit Δ Δ1 maxT : ℕ} {P : MiniState → Prop}
    (hPFrame : ∀ s s', P s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → P s')
    (hΔ : Δ + argsMemCost argEs + (len * 140 + 246) ≤ Δ1)
    (hAT : argsTimeCost argEs + (len * 80 + 133) ≤ maxT)
    (hmax : ms0.mem.length + Δ + argsMemCost argEs + (len * 140 + 246) ≤ cfg.maxMem)
    (hPow : 2 ^ len < 2 ^ cfg.W) (hBase : base + limit ≤ cfg.M)
    (hOffW : offVal + len < 2 ^ cfg.W) (hSumW : base + offVal + len < 2 ^ cfg.W)
    (hUpd : Function.update env dst (readBigEndian len
        (fun i => if i < limit then dataBits (base + i) else false) offVal) = env')
    (hPre : ∀ s, MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s →
      P s → evalArgs cfg witBits s.mem env argEs = [len, offVal, base, limit] ∧
        argsSafe cfg witBits s.mem env argEs) :
    MiniStateOk lib (dgCall offReadBE dst argEs) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ s ∧ P s)
      (fun s' => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env' vs cs Δ1 s' ∧
        P s') maxT :=
  dgCallPure_ok hSub (fun _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
    (Δ := Δ) (maxExtra := len * 140 + 226) (maxTime := len * 80 + 126)
    (maxΔ := argsMemCost argEs + (len * 140 + 246)) (maxT := maxT)
    (Nat.add_assoc _ _ _ |>.le) (le_trans (Nat.add_assoc _ _ _ |>.le) hAT)
    (fun s ⟨hmf, hp⟩ => by
      obtain ⟨hEq, hSf⟩ := hPre s hmf hp; have := hmf.2.2
      refine ⟨env, hmf, hSf, ⟨len, offVal, base, limit, hEq, hPow, hBase, hOffW, hSumW⟩,
        by rw [hEq]; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega,
        by rw [hEq]; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega,
        by rw [hEq]; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega,
        fun s' rv hf' hfr ⟨_, _, _, _, ha, hres⟩ => ?_⟩
      rw [hEq] at ha; cases ha; injection hres with erv _; subst erv; rw [hUpd] at hf'
      have hle : Δ + (argsMemCost argEs + (len * 140 + 246)) ≤ Δ1 := by
        rw [← Nat.add_assoc]; exact hΔ
      exact ⟨mutFrameInv_mono_delta hle hf', hPFrame s s' hp hfr⟩)
/-- Call `isPow2Code` on a local variable inside `MutFrameInv`. -/
theorem dgCallIsPow2_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {ms0 : MiniState} {vs cs : List ℕ} {offIsPow2 : ℕ}
    (hSub : MiniSubSpec isPow2Code lib offIsPow2 cfg dataBits witBits
      (fun _ args => ∃ n, args = [n] ∧ 2 * n < 2 ^ cfg.W)
      (fun _ args _ res => ∃ n, args = [n] ∧ res = [if isPow2Bool n then 1 else 0])
      (fun _ => 1 + 4 + 14 * 1 + 64) (fun _ => 2 + 6 * 1 + 30))
    {iOut v : Fin K} {val Δ Δ1 : ℕ} {env env' : Fin K → ℕ}
    (hΔ : Δ + 115 ≤ Δ1) (hmax : ms0.mem.length + Δ + 115 ≤ cfg.maxMem)
    (hVal : 2 * val < 2 ^ cfg.W) (hv : env v = val)
    (hUpd : Function.update env iOut (if isPow2Bool val then 1 else 0) = env') :
    MiniStateOk lib (dgCall offIsPow2 iOut [.var v]) cfg dataBits witBits
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ)
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env' vs cs Δ1) 50 :=
  dgCallPure_ok hSub (fun _ _ ⟨_, _, hr⟩ => by rw [hr]; rfl)
    (Δ := Δ) (maxExtra := 83) (maxTime := 38) (maxΔ := 115) (maxT := 50)
    (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
    (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
    (fun s hmf => by
      have := hmf.2.2
      have hEq : evalArgs cfg witBits s.mem env [.var v] = [val] := by
        simp [evalArgs, MiniExpr.eval, hv]
      refine ⟨env, hmf, ⟨trivial, trivial⟩, ⟨val, hEq, hVal⟩, le_rfl, le_rfl,
        by dsimp only [argsMemCost, MiniExpr.memCost]; omega, fun s' rv hf' _ ⟨_, ha, hres⟩ => ?_⟩
      rw [hEq] at ha; cases ha; injection hres with erv _; subst erv
      rw [hUpd] at hf'; exact mutFrameInv_mono_delta hΔ hf')

end DiagCombinators

section DiagMaskAndProbe
/-! ### 1. `diagMaskSlot` (`2 * L - 1` mask index or sentinel `2 * L - 1`) -/
/-- Subroutine `diagMaskSlotCode`: args `[L, mask]`.
Locals (`K = 7`): `0: L, 1: mask, 2: j, 3: pow, 4: found, 5: done, 6: tmp`. -/
def diagMaskSlotBody : List MiniInstr :=
  let sInit := dgSeqs [dgSet (6 : Fin 7) (.const 0),
    dgSet (4 : Fin 7) (.bin .sub (.bin .mul (.const 2) (.var 0)) (.const 1)),
    dgSet (5 : Fin 7) (.const 0), dgSet (2 : Fin 7) (.const 0), dgSet (3 : Fin 7) (.const 1)]
  let cond1 : MiniExpr 7 := .bin .mul (.bin .sub (.const 1) (.var 5)) (.bin .lt (.var 2) (.var 0))
  let body1 := dgSeqs [dgSet (6 : Fin 7) (.bin .eq (.var 1) (.var 3)),
    dgSet (4 : Fin 7) (.bin .add (.bin .mul (.var 6) (.var 2))
      (.bin .mul (.bin .sub (.const 1) (.var 6)) (.var 4))),
    dgSet (5 : Fin 7) (.var 6), dgSet (3 : Fin 7) (.bin .mul (.var 3) (.const 2)),
    dgSet (2 : Fin 7) (.bin .add (.var 2) (.const 1))]
  let sInit2 := dgSeqs [dgSet (2 : Fin 7) (.const 1), dgSet (3 : Fin 7) (.const 4)]
  let cond2 : MiniExpr 7 := .bin .mul (.bin .sub (.const 1) (.var 5)) (.bin .lt (.var 2) (.var 0))
  let body2 := dgSeqs [dgSet (6 : Fin 7) (.bin .eq (.var 1) (.bin .sub (.var 3) (.const 1))),
    dgSet (4 : Fin 7) (.bin .add (.bin .mul (.var 6) (.bin .sub
      (.bin .add (.var 0) (.var 2)) (.const 1)))
      (.bin .mul (.bin .sub (.const 1) (.var 6)) (.var 4))),
    dgSet (5 : Fin 7) (.var 6), dgSet (3 : Fin 7) (.bin .mul (.var 3) (.const 2)),
    dgSet (2 : Fin 7) (.bin .add (.var 2) (.const 1))]
  dgSeqs [sInit, whileMini (cond1.compile 0) body1, sInit2, whileMini (cond2.compile 0) body2,
    seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) freeFrameProg]
/-- Compiled `diagMaskSlot` subroutine (`allocFrameProg 2 7 ++ body`). -/
def diagMaskSlotCode : List MiniInstr := seqMini (allocFrameProg 2 7) diagMaskSlotBody
def diagMaskBodyMem (L : ℕ) : ℕ := L * 420 + 280
def diagMaskBodyTime (L : ℕ) : ℕ := L * 280 + 240
def diagMaskMem (L : ℕ) : ℕ := 7 + 4 + 14 * 2 + diagMaskBodyMem L
def diagMaskTime (L : ℕ) : ℕ := 2 + 6 * 2 + diagMaskBodyTime L
def diagMaskEnv (L mask j pow found done tmp : ℕ) : Fin 7 → ℕ
  | ⟨0, _⟩ => L | ⟨1, _⟩ => mask | ⟨2, _⟩ => j | ⟨3, _⟩ => pow
  | ⟨4, _⟩ => found | ⟨5, _⟩ => done | ⟨6, _⟩ => tmp
def DiagMaskPre (cfg : MiniCfg) (args : List ℕ) : Prop :=
  ∃ L mask, args = [L, mask] ∧ 1 ≤ L ∧ L + 2 < cfg.W
def DiagMaskSlotPost (args res : List ℕ) : Prop :=
  ∃ L mask, args = [L, mask] ∧ res = [diagMaskSlotCodeVal L mask]
private theorem list_range_find_split (p : ℕ → Bool) {j N : ℕ} (hj : j ≤ N) :
    (List.range N).find? p = let r := (List.range j).find? p
      if r.isSome then r else ((List.range (N - j)).map (j + ·)).find? p := by
  have hsp : List.range N = List.range j ++ (List.range (N - j)).map (j + ·) := by
    conv_lhs => rw [show N = j + (N - j) by omega, List.range_add]
  rw [hsp, List.find?_append]; cases (List.range j).find? p <;> simp
private theorem diagMaskSlot_lp1 {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp L mask : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (h2L : 2 * L < 2 ^ cfg.W) (hPowL : 2 ^ L < 2 ^ cfg.W)
    (hs0Max : s0.mem.length + diagMaskBodyMem L ≤ cfg.maxMem) :
    let Mf := MF cfg dataBits witBits Mut fp 7 s0
    let St := fun j pow found done tmp Δ s => Mf (diagMaskEnv L mask j pow found done tmp) vs cs Δ s
    let res1 := (List.range L).find? (fun j => decide (mask = 2 ^ j))
    let cond1 : MiniExpr 7 := .bin .mul (.bin .sub (.const 1) (.var 5)) (.bin .lt (.var 2) (.var 0))
    let steps1 : List (Fin 7 × MiniExpr 7) := [(6, .bin .eq (.var 1) (.var 3)),
      (4, .bin .add (.bin .mul (.var 6) (.var 2))
        (.bin .mul (.bin .sub (.const 1) (.var 6)) (.var 4))),
      (5, .var 6), (3, .bin .mul (.var 3) (.const 2)), (2, .bin .add (.var 2) (.const 1))]
    Mk lib cfg dataBits witBits (whileMini (cond1.compile 0) (dgSets steps1))
      (St 0 1 (2 * L - 1) 0 0 100)
      (fun s => ∃ j pow tmp, St j pow (res1.getD (2 * L - 1)) (if res1.isSome then 1 else 0) tmp
        (100 + L * 180 + 32) s) (L * 95 + 95) := by
  intro Mf St res1 cond1 steps1
  let Mk := Mk lib cfg dataBits witBits
  let found1 := res1.getD (2 * L - 1); let done1 := if res1.isSome then 1 else 0
  let Inv1 : MiniState → Prop := fun s => ∃ j pow tmp, j ≤ L ∧
    (((List.range j).find? (fun i => decide (mask = 2 ^ i))) = none → pow = 2 ^ j) ∧
    St j pow (((List.range j).find? (fun i => decide (mask = 2 ^ i))).getD (2 * L - 1))
      (if ((List.range j).find? (fun i => decide (mask = 2 ^ i))).isSome then 1 else 0)
      tmp (100 + j * 180) s
  let BodyPre1 : MiniState → Prop := fun s =>
    ∃ j tmp, j < L ∧ (List.range j).find? (fun i => decide (mask = 2 ^ i)) = none ∧
      St j (2 ^ j) (2 * L - 1) 0 tmp (100 + j * 180 + 32) s
  let Post1 : MiniState → Prop := fun s =>
    ∃ j pow tmp, St j pow found1 done1 tmp (100 + L * 180 + 32) s
  let Var1 : MiniState → ℕ := fun s => (1 - readEnv fp 7 s 5) * (L - readEnv fp 7 s 2)
  have hBody1 : MiniExecBlockOk lib (dgSets steps1) cfg dataBits witBits BodyPre1
      (fun sc s' => Inv1 s' ∧ Var1 s' < Var1 sc) (fun _ => 71) := by
    intro c1 he1 o1 m1 b1 r1 hc1 hr1 hl1 hp1 hpre1 hct1
    rcases hpre1 with ⟨j, tmp, hj, hnone, hst⟩
    have hpow2 : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hj
    let eqb := if mask = 2 ^ j then 1 else 0; let f' := if eqb = 1 then j else 2 * L - 1
    have hVarSc : Var1 m1 = L - j := by
      dsimp only [Var1]; rw [miniFrameOk_readEnv_eq hst.1]; change (1 - 0) * (L - j) = L - j; simp
    have hm1B : s0.mem.length + (100 + j * 180 + 32) + dgSetsMem steps1 + 14 ≤ cfg.maxMem := by
      have hjm : j * 180 + 180 ≤ L * 180 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      dsimp only [diagMaskBodyMem] at hs0Max
      dsimp only [steps1, dgSetsMem, MiniExpr.memCost]; omega
    have hSt1 : Mk (dgSets steps1) (St j (2 ^ j) (2 * L - 1) 0 tmp (100 + j * 180 + 32))
        (St (j + 1) (2 ^ (j + 1)) f' eqb eqb (100 + (j + 1) * 180)) 71 :=
      dgSetsPure_ok steps1 (Δ := 100 + j * 180 + 32) (Δ1 := 100 + (j + 1) * 180)
      (maxT := 71) (by dsimp only [steps1, dgSetsMem, MiniExpr.memCost]; omega)
      (by dsimp only [steps1, dgSetsTime, MiniExpr.timeCost]; decide) hm1B (fun _ _ => by
        dsimp only [steps1]
        refine dgSc (env' := diagMaskEnv L mask j (2 ^ j) (2 * L - 1) 0 eqb)
          (by exact ⟨oEq, trivial, trivial, trivial⟩) (by funext x; fin_cases x <;> rfl) ?_
        refine dgSc (env' := diagMaskEnv L mask j (2 ^ j) f' 0 eqb)
          (by exact ⟨oAd, ⟨oMl, trivial, trivial,
            lt_of_le_of_lt (by change eqb * j ≤ 2 * L; dsimp only [eqb]; split_ifs <;> omega) h2L⟩,
          ⟨oMl, ⟨oSb, cW (by decide), trivial, trivial⟩, trivial,
            lt_of_le_of_lt (by
              change (1 - eqb) * (2 * L - 1) ≤ 2 * L; dsimp only [eqb]; split_ifs <;> omega) h2L⟩,
          lt_of_le_of_lt (by
            change eqb * j + (1 - eqb) * (2 * L - 1) ≤ 2 * L
            dsimp only [eqb]; split_ifs <;> omega) h2L⟩)
          (by rw [show (MiniExpr.bin .add (.bin .mul (.var 6) (.var 2))
                (.bin .mul (.bin .sub (.const 1) (.var 6)) (.var 4)) : MiniExpr 7).eval cfg
                witBits _ _ = f' from by
                dsimp only [MiniExpr.eval, miniBinEval, diagMaskEnv, f', eqb]
                by_cases hm : mask = 2 ^ j <;> simp [hm]]
              funext x; fin_cases x <;> rfl) ?_
        refine dgSc (env' := diagMaskEnv L mask j (2 ^ j) f' eqb eqb) trivial
          (by funext x; fin_cases x <;> rfl) ?_
        refine dgSc (env' := diagMaskEnv L mask j (2 ^ (j + 1)) f' eqb eqb)
          (by exact ⟨oMl, trivial, cW (by decide),
            by change 2 ^ j * 2 < 2 ^ cfg.W; rw [← pow_succ]; exact lt_of_le_of_lt hpow2 hPowL⟩)
          (by rw [show (MiniExpr.bin .mul (.var 3) (.const 2) : MiniExpr 7).eval cfg witBits _ _ =
                2 ^ (j + 1) from by change 2 ^ j * 2 = 2 ^ (j + 1); rw [pow_succ]]
              funext x; fin_cases x <;> rfl) ?_
        exact dgSc (env' := diagMaskEnv L mask (j + 1) (2 ^ (j + 1)) f' eqb eqb)
          (by exact ⟨oAd, trivial, cW1, lt_trans (by omega : j + 1 < 2 * L) h2L⟩)
          (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩)
    refine hSt1 he1 hc1 hr1 hl1 hp1 hst fun s' hpc' hf' => ?_
    have hrSucc : (List.range (j + 1)).find? (fun i => decide (mask = 2 ^ i)) =
        if mask = 2 ^ j then some j else none := by
      rw [List.range_succ, List.find?_append, hnone, Option.none_or, List.find?_singleton]
      by_cases hm : mask = 2 ^ j <;> simp [hm]
    have hfEq : (if mask = 2 ^ j then some j else none).getD (2 * L - 1) = f' := by
      dsimp only [f', eqb]; by_cases hm : mask = 2 ^ j <;> simp [hm]
    have hdEq : (if (if mask = 2 ^ j then some j else none).isSome then 1 else 0) = eqb := by
      dsimp only [eqb]; by_cases hm : mask = 2 ^ j <;> simp [hm]
    have hInv : Inv1 s' := ⟨j + 1, 2 ^ (j + 1), eqb, hj, fun _ => rfl, by
      rw [hrSucc, hfEq, hdEq]; exact hf'⟩
    have hVarLt : Var1 s' < Var1 m1 := by
      dsimp only [Var1] at hVarSc ⊢; rw [miniFrameOk_readEnv_eq hf'.1, hVarSc]
      change (1 - eqb) * (L - (j + 1)) < L - j
      have : (1 - eqb) * (L - (j + 1)) ≤ L - (j + 1) :=
        mul_le_of_le_one_left (by omega) (by omega)
      omega
    exact hct1 s' hpc' ⟨hInv, hVarLt⟩
  have hLp1 : Mk (whileMini (cond1.compile 0) (dgSets steps1))
      (St 0 1 (2 * L - 1) 0 0 100) Post1 (L * 95 + 95) :=
    miniStateOk_mono (fun s hs => ⟨0, 1, 0, Nat.zero_le L, fun _ => rfl, by simpa using hs⟩)
      (fun _ h => h) le_rfl
      (dgWhile_ok Inv1 BodyPre1 Post1 Var1 (vs := vs) (cs := cs) (stepTime := 71) (maxIter := L)
        (by have htc : cond1.timeCost = 16 := rfl; rw [htc]; nlinarith)
        (fun s h => by
          rcases h with ⟨j, _, _, hj, _, hmf⟩
          dsimp only [Var1]; rw [miniFrameOk_readEnv_eq hmf.1]
          exact Nat.le_trans (mul_le_of_le_one_left (by omega) (by omega)) (by omega))
        (fun s h => by
          rcases h with ⟨j, pow, tmp, hj, _, hmf⟩
          rw [miniFrameOk_readEnv_eq hmf.1]; have := hmf.2.2
          dsimp only [diagMaskBodyMem] at hs0Max; have hcm : cond1.memCost = 32 := rfl
          have hStep : 100 + j * 180 + 32 + 12 ≤ L * 420 + 280 := by nlinarith
          set r := (List.range j).find? (fun i => decide (mask = 2 ^ i))
          exact ⟨hmf.1, ⟨oMl, ⟨oSb, cW (by decide), trivial, trivial⟩,
            ⟨oLt, trivial, trivial, trivial⟩,
            lt_of_le_of_lt (mul_le1
              (by change (1 - if r.isSome then 1 else 0) ≤ 1; split_ifs <;> omega)
              (by change (if j < L then 1 else 0) ≤ 1; split_ifs <;> omega)) cW1⟩, by omega⟩)
        hBody1
        (fun s s' h hfr hml hfs hcz => by
          rcases h with ⟨j, pow, tmp, hj, _, hmf⟩
          rw [miniFrameOk_readEnv_eq hmf.1] at hfs hcz
          set r := (List.range j).find? (fun i => decide (mask = 2 ^ i))
          have hev : cond1.eval cfg witBits s.mem (diagMaskEnv L mask j pow (r.getD (2 * L - 1))
              (if r.isSome then 1 else 0) tmp) =
              (1 - if r.isSome then 1 else 0) * (if j < L then 1 else 0) := rfl
          rw [hev, Nat.mul_eq_zero] at hcz
          have hResSplit : res1 = if r.isSome then r else
              ((List.range (L - j)).map (j + ·)).find? (fun i => decide (mask = 2 ^ i)) :=
            list_range_find_split _ hj
          have hcm : cond1.memCost = 32 := rfl
          have hmDelta : St j pow (r.getD (2 * L - 1)) (if r.isSome then 1 else 0) tmp
              (100 + L * 180 + 32) s' :=
            ⟨hfs, memFrame_trans hmf.2.1 hfr (fun _ _ h => Or.inr h), by
              have := hmf.2.2; rw [hcm] at hml
              have : j * 180 ≤ L * 180 := Nat.mul_le_mul_right _ hj; omega⟩
          rcases hcz with hdn | hjL
          · have hrs : r.isSome = true := by cases hrc : r <;> [simp [hrc] at hdn; rfl]
            have hjSome : res1 = r := by rw [hResSplit, hrs]; simp
            exact ⟨j, pow, tmp, by simpa [found1, done1, hjSome] using hmDelta⟩
          · have hjEq : j = L := by split_ifs at hjL with h; cases hjL; omega
            subst j; exact ⟨L, pow, tmp, by simpa [found1, done1] using hmDelta⟩)
        (fun s s' h hfr hml hfs hcnz => by
          rcases h with ⟨j, pow, tmp, hj, hpow, hmf⟩
          rw [miniFrameOk_readEnv_eq hmf.1] at hfs hcnz
          set r := (List.range j).find? (fun i => decide (mask = 2 ^ i))
          have hev : cond1.eval cfg witBits s.mem (diagMaskEnv L mask j pow (r.getD (2 * L - 1))
              (if r.isSome then 1 else 0) tmp) =
              (1 - if r.isSome then 1 else 0) * (if j < L then 1 else 0) := rfl
          rw [hev] at hcnz
          have hrNone : r = none := by cases hrc : r <;> [rfl; simp [hrc] at hcnz]
          have hjLt : j < L := by
            rw [hrNone] at hcnz; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              Nat.sub_zero, Nat.one_mul] at hcnz
            by_contra h; rw [if_neg h] at hcnz; exact hcnz rfl
          have hpEq : pow = 2 ^ j := hpow hrNone; subst hpEq; have hcm : cond1.memCost = 32 := rfl
          have hfs' : MiniFrameOk cfg Mut dataBits witBits s' fp 7
              (diagMaskEnv L mask j (2 ^ j) (2 * L - 1) 0 tmp) [] vs cs := by
            simpa [hrNone] using hfs
          have hmInv : St j (2 ^ j) (2 * L - 1) 0 tmp (100 + j * 180 + 32) s' :=
            ⟨hfs', memFrame_trans hmf.2.1 hfr (fun _ _ h => Or.inr h), by
              have := hmf.2.2; rw [hcm] at hml; omega⟩
          have hVarEq : Var1 s' = Var1 s := by
            dsimp only [Var1]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hmf.1]
          exact ⟨⟨j, tmp, hjLt, hrNone, by simpa [hrNone] using hmInv⟩, hVarEq⟩)
        (fun s h => by
          rcases h with ⟨j, _, _, hj, _, hmf⟩
          have := hmf.2.2; dsimp only [diagMaskBodyMem] at hs0Max
          have hStep : 100 + j * 180 + 4 ≤ L * 420 + 280 := by nlinarith
          exact ⟨hmf.1.1.hLen, by omega⟩)
        (fun p s h => h.elim fun j h => h.elim fun pow h => h.elim fun tmp ⟨hj, hpow, hmf⟩ =>
          ⟨j, pow, tmp, hj, hpow, mutFrameInv_with_pc p hmf⟩) (fun _ _ => rfl)
        (fun p s h => h.elim fun j h => h.elim fun tmp ⟨hj, hn, hmf⟩ =>
          ⟨j, tmp, hj, hn, mutFrameInv_with_pc p hmf⟩)
        (fun p s h => h.elim fun j h => h.elim fun pow h => h.elim fun tmp hmf =>
          ⟨j, pow, tmp, mutFrameInv_with_pc p hmf⟩)
        (fun s h => by
          rcases h with ⟨j, tmp, hj, _, hmf⟩
          dsimp only [Var1]; rw [miniFrameOk_readEnv_eq hmf.1]
          change 0 < (1 - 0) * (L - j); omega))
  intro code; exact hLp1
private theorem diagMaskSlot_lp2 {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp L mask : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hL1 : 1 ≤ L) (h2L : 2 * L < 2 ^ cfg.W) (hPowL1 : 2 ^ (L + 1) < 2 ^ cfg.W)
    (hs0Max : s0.mem.length + diagMaskBodyMem L ≤ cfg.maxMem) :
    let Mf := MF cfg dataBits witBits Mut fp 7 s0
    let St := fun j pow found done tmp Δ s => Mf (diagMaskEnv L mask j pow found done tmp) vs cs Δ s
    let res1 := (List.range L).find? (fun j => decide (mask = 2 ^ j))
    let res2 := (List.range (L - 1)).find? (fun j => decide (mask = 2 ^ (j + 2) - 1))
    let foundFinal := if res1.isSome then res1.getD (2 * L - 1)
      else match res2 with | some k => L + k | none => 2 * L - 1
    let cond2 : MiniExpr 7 := .bin .mul (.bin .sub (.const 1) (.var 5)) (.bin .lt (.var 2) (.var 0))
    let steps2 : List (Fin 7 × MiniExpr 7) := [
      (6, .bin .eq (.var 1) (.bin .sub (.var 3) (.const 1))),
      (4, .bin .add (.bin .mul (.var 6) (.bin .sub (.bin .add (.var 0) (.var 2)) (.const 1)))
        (.bin .mul (.bin .sub (.const 1) (.var 6)) (.var 4))),
      (5, .var 6), (3, .bin .mul (.var 3) (.const 2)), (2, .bin .add (.var 2) (.const 1))]
    Mk lib cfg dataBits witBits (whileMini (cond2.compile 0) (dgSets steps2))
      (fun s => ∃ tmp, St 1 4 (res1.getD (2 * L - 1)) (if res1.isSome then 1 else 0) tmp
        (100 + L * 180 + 72) s)
      (fun s => ∃ j pow dn tmp, St j pow foundFinal dn tmp
        (100 + L * 180 + 72 + (L - 1) * 200 + 32) s) (L * 105 + 105) := by
  intro Mf St res1 res2 foundFinal cond2 steps2
  let Mk := Mk lib cfg dataBits witBits
  let found1 := res1.getD (2 * L - 1); let done1 := if res1.isSome then 1 else 0
  let Inv2 : MiniState → Prop := fun s => ∃ j pow tmp, 1 ≤ j ∧ j ≤ L ∧
    (if res1.isSome then St j pow found1 1 tmp (100 + L * 180 + 72 + (j - 1) * 200) s
    else
      (((List.range (j - 1)).find? (fun i => decide (mask = 2 ^ (i + 2) - 1))) = none →
        pow = 2 ^ (j + 1)) ∧
      St j pow (match (List.range (j - 1)).find? (fun i => decide (mask = 2 ^ (i + 2) - 1))
          with | some k => L + k | none => 2 * L - 1)
        (if ((List.range (j - 1)).find? (fun i => decide (mask = 2 ^ (i + 2) - 1))).isSome
          then 1 else 0) tmp (100 + L * 180 + 72 + (j - 1) * 200) s)
  let BodyPre2 : MiniState → Prop := fun s =>
    ∃ j tmp, 1 ≤ j ∧ j < L ∧ res1 = none ∧
      (List.range (j - 1)).find? (fun i => decide (mask = 2 ^ (i + 2) - 1)) = none ∧
      St j (2 ^ (j + 1)) (2 * L - 1) 0 tmp (100 + L * 180 + 72 + (j - 1) * 200 + 32) s
  let Post2 : MiniState → Prop := fun s =>
    ∃ j pow dn tmp, St j pow foundFinal dn tmp (100 + L * 180 + 72 + (L - 1) * 200 + 32) s
  let Var2 : MiniState → ℕ := fun s => (1 - readEnv fp 7 s 5) * (L - readEnv fp 7 s 2)
  have hBody2 : MiniExecBlockOk lib (dgSets steps2) cfg dataBits witBits BodyPre2
      (fun sc s' => Inv2 s' ∧ Var2 s' < Var2 sc) (fun _ => 80) := by
    intro c2 he2 o2 m2 b2 r2 hc2 hrel2 hl2 hp2 hpre2 hct2
    rcases hpre2 with ⟨j, tmp, hj1, hjL, hr1, hr2, hst⟩
    have hpow2 : 2 ^ (j + 2) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    let eqb := if mask = 2 ^ (j + 1) - 1 then 1 else 0
    let f' := if eqb = 1 then L + j - 1 else 2 * L - 1
    have hVarSc : Var2 m2 = L - j := by
      dsimp only [Var2]; rw [miniFrameOk_readEnv_eq hst.1]; change (1 - 0) * (L - j) = L - j; simp
    have hjm2 : (j - 1) * 200 + 200 ≤ L * 200 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hm2B : s0.mem.length + (100 + L * 180 + 72 + (j - 1) * 200 + 32) +
        dgSetsMem steps2 + 14 ≤ cfg.maxMem := by
      dsimp only [diagMaskBodyMem] at hs0Max
      dsimp only [steps2, dgSetsMem, MiniExpr.memCost]; nlinarith
    have hSt2 : Mk (dgSets steps2)
        (St j (2 ^ (j + 1)) (2 * L - 1) 0 tmp (100 + L * 180 + 72 + (j - 1) * 200 + 32))
        (St (j + 1) (2 ^ (j + 2)) f' eqb eqb (100 + L * 180 + 72 + j * 200)) 80 :=
      dgSetsPure_ok steps2 (Δ := 100 + L * 180 + 72 + (j - 1) * 200 + 32)
      (Δ1 := 100 + L * 180 + 72 + j * 200) (maxT := 80)
      (by have : (j - 1) * 200 + 200 = j * 200 := by rw [← Nat.succ_mul]; congr 1; omega
          dsimp only [steps2, dgSetsMem, MiniExpr.memCost]; omega)
      (by dsimp only [steps2, dgSetsTime, MiniExpr.timeCost]; decide) hm2B (fun _ _ => by
        dsimp only [steps2]
        refine dgSc (env' := diagMaskEnv L mask j (2 ^ (j + 1)) (2 * L - 1) 0 eqb)
          (by exact ⟨oEq, trivial, ⟨oSb, trivial, cW1, trivial⟩, trivial⟩)
          (by funext x; fin_cases x <;> rfl) ?_
        refine dgSc (env' := diagMaskEnv L mask j (2 ^ (j + 1)) f' 0 eqb)
          (by exact ⟨oAd, ⟨oMl, trivial, ⟨oSb, ⟨oAd, trivial, trivial,
              lt_of_lt_of_le (by omega : L + j < 2 * L) (le_of_lt h2L)⟩, cW1, trivial⟩,
            lt_of_le_of_lt (by
              change eqb * (L + j - 1) ≤ 2 * L; dsimp only [eqb]; split_ifs <;> omega) h2L⟩,
          ⟨oMl, ⟨oSb, cW1, trivial, trivial⟩, trivial,
            lt_of_le_of_lt (by
              change (1 - eqb) * (2 * L - 1) ≤ 2 * L; dsimp only [eqb]; split_ifs <;> omega) h2L⟩,
          lt_of_le_of_lt (by
            change eqb * (L + j - 1) + (1 - eqb) * (2 * L - 1) ≤ 2 * L
            dsimp only [eqb]; split_ifs <;> omega) h2L⟩)
          (by rw [show (MiniExpr.bin .add (.bin .mul (.var 6)
                (.bin .sub (.bin .add (.var 0) (.var 2)) (.const 1)))
                (.bin .mul (.bin .sub (.const 1) (.var 6)) (.var 4)) : MiniExpr 7).eval cfg
                witBits _ _ = f' from by
                dsimp only [MiniExpr.eval, miniBinEval, diagMaskEnv, f', eqb]
                by_cases hm : mask = 2 ^ (j + 1) - 1 <;> simp [hm]]
              funext x; fin_cases x <;> rfl) ?_
        refine dgSc (env' := diagMaskEnv L mask j (2 ^ (j + 1)) f' eqb eqb) trivial
          (by funext x; fin_cases x <;> rfl) ?_
        refine dgSc (env' := diagMaskEnv L mask j (2 ^ (j + 2)) f' eqb eqb)
          (by exact ⟨oMl, trivial, cW (by decide),
            by change 2 ^ (j + 1) * 2 < 2 ^ cfg.W; rw [← pow_succ]
               exact lt_of_le_of_lt hpow2 hPowL1⟩)
          (by rw [show (MiniExpr.bin .mul (.var 3) (.const 2) : MiniExpr 7).eval cfg witBits _ _ =
                2 ^ (j + 2) from by change 2 ^ (j + 1) * 2 = 2 ^ (j + 2); rw [← pow_succ]]
              funext x; fin_cases x <;> rfl) ?_
        exact dgSc (env' := diagMaskEnv L mask (j + 1) (2 ^ (j + 2)) f' eqb eqb)
          (by exact ⟨oAd, trivial, cW1, lt_trans (by omega : j + 1 < 2 * L) h2L⟩)
          (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩)
    refine hSt2 he2 hc2 hrel2 hl2 hp2 hst fun s' hpc' hf' => ?_
    have hrSucc : (List.range j).find? (fun i => decide (mask = 2 ^ (i + 2) - 1)) =
        if mask = 2 ^ (j + 1) - 1 then some (j - 1) else none := by
      have hjS : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hjS, List.range_succ, List.find?_append, hr2, Option.none_or,
        List.find?_singleton]
      rw [show (j - 1) + 2 = j + 1 by omega]; by_cases hm : mask = 2 ^ (j + 1) - 1 <;> simp [hm]
    have hfEq : (match (if mask = 2 ^ (j + 1) - 1 then some (j - 1) else none) with
        | some k => L + k | none => 2 * L - 1) = f' := by
      dsimp only [f', eqb]; by_cases hm : mask = 2 ^ (j + 1) - 1
      · simp only [hm, ↓reduceIte]; exact (Nat.add_sub_assoc hj1 L).symm
      · simp only [hm, ↓reduceIte, Nat.zero_ne_one]
    have hdEq : (if (if mask = 2 ^ (j + 1) - 1 then some (j - 1) else none).isSome
        then 1 else 0) = eqb := by
      dsimp only [eqb]; by_cases hm : mask = 2 ^ (j + 1) - 1 <;> simp [hm]
    have hInv : Inv2 s' := ⟨j + 1, 2 ^ (j + 2), eqb, by omega, hjL, by
      simp only [hr1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        show j + 1 - 1 = j by omega]
      rw [hrSucc, hfEq, hdEq]; exact ⟨fun _ => by simp, hf'⟩⟩
    have hVarLt : Var2 s' < Var2 m2 := by
      dsimp only [Var2] at hVarSc ⊢; rw [miniFrameOk_readEnv_eq hf'.1, hVarSc]
      change (1 - eqb) * (L - (j + 1)) < L - j
      have : (1 - eqb) * (L - (j + 1)) ≤ L - (j + 1) :=
        mul_le_of_le_one_left (by omega) (by omega)
      omega
    exact hct2 s' hpc' ⟨hInv, hVarLt⟩
  have hLp2 : Mk (whileMini (cond2.compile 0) (dgSets steps2))
      (fun s => ∃ tmp, St 1 4 found1 done1 tmp (100 + L * 180 + 72) s) Post2 (L * 105 + 105) := by
    have hInitInv : ∀ s, (∃ tmp, St 1 4 found1 done1 tmp (100 + L * 180 + 72) s) → Inv2 s := by
      rintro s ⟨tmp, hmf⟩; refine ⟨1, 4, tmp, le_rfl, hL1, ?_⟩
      cases h1 : res1 with
      | some k =>
        simp only [Option.isSome_some, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
        simpa [done1, h1] using hmf
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.sub_self,
          List.range_zero, List.find?_nil, Nat.zero_mul, Nat.add_zero]
        exact ⟨fun _ => rfl, by simpa [found1, done1, h1] using hmf⟩
    intro code2; refine miniStateOk_mono hInitInv (fun _ h => h) le_rfl
      (dgWhile_ok Inv2 BodyPre2 Post2 Var2 (vs := vs) (cs := cs) (stepTime := 80) (maxIter := L)
        (by have htc : cond2.timeCost = 16 := rfl; rw [htc]; nlinarith)
        (fun s h => by
          rcases h with ⟨j, _, _, hj1, _, hinv⟩
          cases h1 : res1 <;> simp only [h1, Option.isSome_some, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at hinv
          · dsimp only [Var2]; rw [miniFrameOk_readEnv_eq hinv.2.1]
            exact Nat.le_trans (mul_le_of_le_one_left (by omega) (by omega)) (by omega)
          · dsimp only [Var2]; rw [miniFrameOk_readEnv_eq hinv.1]
            change (1 - 1) * (L - j) ≤ L; simp)
        (fun s h => by
          rcases h with ⟨j, pow, tmp, hj1, hjL, hinv⟩
          have hcm : cond2.memCost = 32 := rfl
          have hjm : (j - 1) * 200 ≤ (L - 1) * 200 := Nat.mul_le_mul_right _ (by omega)
          have hL200 : (L - 1) * 200 + 200 = L * 200 := by rw [← Nat.succ_mul]; congr 1; omega
          have hStep : 100 + L * 180 + 72 + (j - 1) * 200 + 32 + 12 ≤ L * 420 + 280 := by nlinarith
          cases h1 : res1 with
          | some k =>
            simp only [h1, Option.isSome_some, ↓reduceIte] at hinv
            rw [miniFrameOk_readEnv_eq hinv.1]
            have := hinv.2.2; dsimp only [diagMaskBodyMem] at hs0Max
            exact ⟨hinv.1, ⟨oMl, ⟨oSb, cW (by decide), trivial, trivial⟩,
              ⟨oLt, trivial, trivial, trivial⟩,
              by change (1 - 1) * (if j < L then 1 else 0) < 2 ^ cfg.W; simp⟩, by omega⟩
          | none =>
            simp only [h1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hinv
            rw [miniFrameOk_readEnv_eq hinv.2.1]
            have := hinv.2.2.2; dsimp only [diagMaskBodyMem] at hs0Max
            set r := (List.range (j - 1)).find? (fun i => decide (mask = 2 ^ (i + 2) - 1))
            exact ⟨hinv.2.1, ⟨oMl, ⟨oSb, cW (by decide), trivial, trivial⟩,
              ⟨oLt, trivial, trivial, trivial⟩,
              lt_of_le_of_lt (mul_le1
                (by change (1 - if r.isSome then 1 else 0) ≤ 1; split_ifs <;> omega)
                (by change (if j < L then 1 else 0) ≤ 1; split_ifs <;> omega)) cW1⟩, by omega⟩)
        hBody2
        (fun s s' h hfr hml hfs hcz => by
          rcases h with ⟨j, pow, tmp, hj1, hjL, hinv⟩
          have hcm : cond2.memCost = 32 := rfl
          have hjm : (j - 1) * 200 ≤ (L - 1) * 200 := Nat.mul_le_mul_right _ (by omega)
          cases h1 : res1 with
          | some k =>
            simp only [h1, Option.isSome_some, ↓reduceIte] at hinv
            rw [miniFrameOk_readEnv_eq hinv.1] at hfs
            have hF1 : foundFinal = found1 := by dsimp only [foundFinal, found1]; simp [h1]
            dsimp only [Post2]; rw [hF1]
            exact ⟨j, pow, 1, tmp, ⟨hfs, memFrame_trans hinv.2.1 hfr (fun _ _ h => Or.inr h), by
              have := hinv.2.2; rw [hcm] at hml; omega⟩⟩
          | none =>
            simp only [h1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hinv
            rcases hinv with ⟨_, hmf⟩
            rw [miniFrameOk_readEnv_eq hmf.1] at hfs hcz
            let r := (List.range (j - 1)).find? (fun i => decide (mask = 2 ^ (i + 2) - 1))
            change (1 - if r.isSome then 1 else 0) * (if j < L then 1 else 0) = 0 at hcz
            rw [Nat.mul_eq_zero] at hcz
            have hResSplit : res2 = if r.isSome then r else
                ((List.range (L - 1 - (j - 1))).map ((j - 1) + ·)).find?
                  (fun i => decide (mask = 2 ^ (i + 2) - 1)) :=
              list_range_find_split _ (by omega : j - 1 ≤ L - 1)
            have hmDelta : St j pow
                (match (generalizing := false) r with | some k => L + k | none => 2 * L - 1)
                (if r.isSome then 1 else 0) tmp (100 + L * 180 + 72 + (L - 1) * 200 + 32) s' :=
              ⟨hfs, memFrame_trans hmf.2.1 hfr (fun _ _ h => Or.inr h),
                by have := hmf.2.2; rw [hcm] at hml; omega⟩
            rcases hcz with hdn | hjLt
            · have hrs : r.isSome = true := by cases hrc : r <;> [simp [hrc] at hdn; rfl]
              have hjSome : res2 = r := by rw [hResSplit, hrs]; simp
              have hF2 : foundFinal = (match (generalizing := false) r with
                  | some k => L + k | none => 2 * L - 1) := by
                dsimp only [foundFinal]; rw [h1, Option.isSome_none, if_neg (by decide), hjSome]
              dsimp only [Post2]; rw [hF2]
              exact ⟨j, pow, if r.isSome then 1 else 0, tmp, hmDelta⟩
            · have hjEq : j = L := by by_contra hne; simp [show j < L by omega] at hjLt
              subst j
              have hF2 : foundFinal = (match (generalizing := false) r with
                  | some k => L + k | none => 2 * L - 1) := by
                dsimp only [foundFinal]; rw [h1, Option.isSome_none, if_neg (by decide)]
              dsimp only [Post2]; rw [hF2]
              exact ⟨L, pow, if r.isSome then 1 else 0, tmp, hmDelta⟩)
        (fun s s' h hfr hml hfs hcnz => by
          rcases h with ⟨j, pow, tmp, hj1, hjL, hinv⟩
          cases h1 : res1 with
          | some k =>
            simp only [h1, Option.isSome_some, ↓reduceIte] at hinv
            rw [miniFrameOk_readEnv_eq hinv.1] at hcnz
            exact False.elim (hcnz (by simp [cond2, MiniExpr.eval, miniBinEval, diagMaskEnv]))
          | none =>
            simp only [h1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hinv
            rcases hinv with ⟨hpFn, hmf⟩
            rw [miniFrameOk_readEnv_eq hmf.1] at hfs hcnz
            let r := (List.range (j - 1)).find? (fun i => decide (mask = 2 ^ (i + 2) - 1))
            change (1 - if r.isSome then 1 else 0) * (if j < L then 1 else 0) ≠ 0 at hcnz
            have hrNone : r = none := by cases hrc : r <;> [rfl; simp [hrc] at hcnz]
            have hjLt : j < L := by
              rw [hrNone] at hcnz; by_contra h; simp [h] at hcnz
            have hpEq : pow = 2 ^ (j + 1) := hpFn hrNone; subst hpEq
            have hcm : cond2.memCost = 32 := rfl
            have hmInv : St j (2 ^ (j + 1)) (2 * L - 1) 0 tmp
                (100 + L * 180 + 72 + (j - 1) * 200 + 32) s' :=
              ⟨by have hr0 : (List.range (j - 1)).find?
                    (fun i => decide (mask = 2 ^ (i + 2) - 1)) = none := hrNone
                  simp only [hr0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfs
                  exact hfs,
                memFrame_trans hmf.2.1 hfr (fun _ _ h => Or.inr h),
                by have := hmf.2.2; rw [hcm] at hml; omega⟩
            have hVarEq : Var2 s' = Var2 s := by
              dsimp only [Var2]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hmf.1]
            exact ⟨⟨j, tmp, hj1, hjLt, h1, hrNone, hmInv⟩, hVarEq⟩)
        (fun s h => by
          rcases h with ⟨j, _, _, hj1, hjL, hinv⟩
          have hjm : (j - 1) * 200 ≤ (L - 1) * 200 := Nat.mul_le_mul_right _ (by omega)
          have hL200 : (L - 1) * 200 + 200 = L * 200 := by rw [← Nat.succ_mul]; congr 1; omega
          cases h1 : res1 <;> simp only [h1, Option.isSome_some, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at hinv
          · have := hinv.2.2.2; dsimp only [diagMaskBodyMem] at hs0Max
            have : 100 + L * 180 + 72 + (j - 1) * 200 + 4 ≤ L * 420 + 280 := by nlinarith
            exact ⟨hinv.2.1.1.hLen, by omega⟩
          · have := hinv.2.2; dsimp only [diagMaskBodyMem] at hs0Max
            have : 100 + L * 180 + 72 + (j - 1) * 200 + 4 ≤ L * 420 + 280 := by nlinarith
            exact ⟨hinv.1.1.hLen, by omega⟩)
        (fun p s h => by
          rcases h with ⟨j, pow, tmp, hj1, hjL, hinv⟩
          refine ⟨j, pow, tmp, hj1, hjL, ?_⟩
          cases h1 : res1 <;> simp only [h1, Option.isSome_some, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at hinv ⊢
          · exact ⟨hinv.1, mutFrameInv_with_pc p hinv.2⟩
          · exact mutFrameInv_with_pc p hinv) (fun _ _ => rfl)
        (fun p s h => h.elim fun j h => h.elim fun tmp ⟨hj1, hjL, h1, h2, hmf⟩ =>
          ⟨j, tmp, hj1, hjL, h1, h2, mutFrameInv_with_pc p hmf⟩)
        (fun p s h => h.elim fun j h => h.elim fun pow h => h.elim fun dn h =>
          h.elim fun tmp hmf => ⟨j, pow, dn, tmp, mutFrameInv_with_pc p hmf⟩)
        (fun s h => by
          rcases h with ⟨j, tmp, _, hjL, _, _, hmf⟩
          dsimp only [Var2]; rw [miniFrameOk_readEnv_eq hmf.1]
          change 0 < (1 - 0) * (L - j); omega))
  intro code; exact hLp2
theorem diagMaskSlot_execOk {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool} :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib diagMaskSlotCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagMaskPre cfg args ∧ s.mem.length + diagMaskMem (args.getD 0 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagMaskMem (args.getD 0 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagMaskSlotPost args res)
        (fun _ => diagMaskTime (args.getD 0 0)) := by
  refine dgSub_execOk (PreMem := fun _ a => DiagMaskPre cfg a)
    (PostMem := fun _ a _ res => DiagMaskSlotPost a res)
    (fun _ a ⟨L, mask, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
    (fun a => diagMaskBodyMem (a.getD 0 0)) (fun a => diagMaskBodyTime (a.getD 0 0)) ?_
  intro Mut args vs cs fp s0 _ _ _ hMutB code hext off ms0 b rem hc hrel hlen hpc
    ⟨hsEq, hf0, _, ⟨L, mask, hArgs, hL1, hLW⟩, hsMax⟩ hcont
  subst ms0; subst hArgs
  have h2L : 2 * L < 2 ^ cfg.W := by
    have h1 : ∀ n, 1 ≤ n → 2 * n ≤ 2 ^ n := by
      intro n hn; induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => decide
        | succ k' => have := ih (by omega); rw [pow_succ]; omega
    exact lt_of_le_of_lt (h1 L hL1) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hPowL : 2 ^ L < 2 ^ cfg.W := cWp (by omega)
  have hPowL1 : 2 ^ (L + 1) < 2 ^ cfg.W := cWp (by omega)
  have henv0 : (fun j : Fin 7 => ([L, mask] : List ℕ).getD j.1 0) =
      diagMaskEnv L mask 0 0 0 0 0 := by funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hs0Max : s0.mem.length + diagMaskBodyMem L ≤ cfg.maxMem := by
    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hsMax; exact hsMax
  let Mf := MF cfg dataBits witBits Mut fp 7 s0; let Mk := Mk lib cfg dataBits witBits
  let St := fun j pow found done tmp Δ s => Mf (diagMaskEnv L mask j pow found done tmp) vs cs Δ s
  let steps0 : List (Fin 7 × MiniExpr 7) := [(6, .const 0),
    (4, .bin .sub (.bin .mul (.const 2) (.var 0)) (.const 1)),
    (5, .const 0), (2, .const 0), (3, .const 1)]
  have hS0 : Mk (dgSets steps0)
      (St 0 0 0 0 0 0) (St 0 1 (2 * L - 1) 0 0 100) 45 := by
    refine dgSetsPure_ok steps0 (by dsimp only [steps0, dgSetsMem, MiniExpr.memCost]; decide)
      (by dsimp only [steps0, dgSetsTime, MiniExpr.timeCost]; decide)
      (by dsimp only [diagMaskBodyMem] at hs0Max
          dsimp only [steps0, dgSetsMem, MiniExpr.memCost]; omega) (fun _ _ => ?_)
    dsimp only [steps0]
    refine dgS0 (env' := diagMaskEnv L mask 0 0 0 0 0) (by funext x; fin_cases x <;> rfl) ?_
    refine dgSc (env' := diagMaskEnv L mask 0 0 (2 * L - 1) 0 0)
      (by exact ⟨oSb, ⟨oMl, cW (by decide), trivial, by change 2 * L < _; exact h2L⟩,
        cW1, trivial⟩) (by funext x; fin_cases x <;> rfl) ?_
    refine dgS0 (env' := diagMaskEnv L mask 0 0 (2 * L - 1) 0 0)
      (by funext x; fin_cases x <;> rfl) ?_
    refine dgS0 (env' := diagMaskEnv L mask 0 0 (2 * L - 1) 0 0)
      (by funext x; fin_cases x <;> rfl) ?_
    exact dgS1 (env' := diagMaskEnv L mask 0 1 (2 * L - 1) 0 0)
      (by funext x; fin_cases x <;> rfl) dgS_nil
  let res1 := (List.range L).find? (fun j => decide (mask = 2 ^ j))
  let found1 := res1.getD (2 * L - 1); let done1 := if res1.isSome then 1 else 0
  let cond1 : MiniExpr 7 := .bin .mul (.bin .sub (.const 1) (.var 5)) (.bin .lt (.var 2) (.var 0))
  let steps1 : List (Fin 7 × MiniExpr 7) := [(6, .bin .eq (.var 1) (.var 3)),
    (4, .bin .add (.bin .mul (.var 6) (.var 2))
      (.bin .mul (.bin .sub (.const 1) (.var 6)) (.var 4))),
    (5, .var 6), (3, .bin .mul (.var 3) (.const 2)), (2, .bin .add (.var 2) (.const 1))]
  let Post1 : MiniState → Prop := fun s =>
    ∃ j pow tmp, St j pow found1 done1 tmp (100 + L * 180 + 32) s
  have hLp1 : Mk (whileMini (cond1.compile 0) (dgSets steps1))
      (St 0 1 (2 * L - 1) 0 0 100) Post1 (L * 95 + 95) :=
    diagMaskSlot_lp1 h2L hPowL hs0Max
  have hSInit2 : Mk (dgSets (K := 7) [(2, .const 1), (3, .const 4)])
      Post1 (fun s => ∃ tmp, St 1 4 found1 done1 tmp (100 + L * 180 + 72) s) 20 := by
    intro c' he' o' ms' b' rm' hc' hr' hl' hp' ⟨j, pow, tmp, hmf⟩ hct'
    have hm2B : s0.mem.length + (100 + L * 180 + 32) +
        dgSetsMem (K := 7) [(2, .const 1), (3, .const 4)] + 14 ≤ cfg.maxMem := by
      have := hmf.2.2; dsimp only [diagMaskBodyMem] at hs0Max
      dsimp only [dgSetsMem, MiniExpr.memCost]; omega
    exact (dgSetsPure_ok (K := 7) [(2, .const 1), (3, .const 4)]
      (by dsimp only [dgSetsMem, MiniExpr.memCost]; omega)
      (by dsimp only [dgSetsTime, MiniExpr.timeCost]; decide) hm2B (fun _ _ =>
        dgSc (env' := diagMaskEnv L mask 1 pow found1 done1 tmp) cW1
          (by funext x; fin_cases x <;> rfl)
          (dgSc (env' := diagMaskEnv L mask 1 4 found1 done1 tmp) (cW (by decide))
            (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩)))
      he' hc' hr' hl' hp' hmf (fun s' hpc' hf' => hct' s' hpc' ⟨tmp, hf'⟩)
  let res2 := (List.range (L - 1)).find? (fun j => decide (mask = 2 ^ (j + 2) - 1))
  let foundFinal := if res1.isSome then found1
    else match res2 with | some k => L + k | none => 2 * L - 1
  have hFinalEq : foundFinal = diagMaskSlotCodeVal L mask := by
    rw [diagMaskSlot_eq_of_search hL1]; dsimp only [foundFinal, found1, res1, res2]
    have aux : ∀ r1 r2 : Option ℕ,
        (if r1.isSome then r1.getD (2 * L - 1)
          else match r2 with | some k => L + k | none => 2 * L - 1) =
        (match r1 with
          | some j => j
          | none => match r2 with | some j => L + j | none => 2 * L - 1) :=
      fun r1 _ => by cases r1 <;> rfl
    exact aux _ _
  let cond2 : MiniExpr 7 := .bin .mul (.bin .sub (.const 1) (.var 5)) (.bin .lt (.var 2) (.var 0))
  let steps2 : List (Fin 7 × MiniExpr 7) := [
    (6, .bin .eq (.var 1) (.bin .sub (.var 3) (.const 1))),
    (4, .bin .add (.bin .mul (.var 6) (.bin .sub (.bin .add (.var 0) (.var 2)) (.const 1)))
      (.bin .mul (.bin .sub (.const 1) (.var 6)) (.var 4))),
    (5, .var 6), (3, .bin .mul (.var 3) (.const 2)), (2, .bin .add (.var 2) (.const 1))]
  let Post2 : MiniState → Prop := fun s =>
    ∃ j pow dn tmp, St j pow foundFinal dn tmp (100 + L * 180 + 72 + (L - 1) * 200 + 32) s
  have hLp2 : Mk (whileMini (cond2.compile 0) (dgSets steps2))
      (fun s => ∃ tmp, St 1 4 found1 done1 tmp (100 + L * 180 + 72) s) Post2 (L * 105 + 105) :=
    diagMaskSlot_lp2 hL1 h2L hPowL1 hs0Max
  have hRet : Mk (seqMini ((MiniExpr.var 4 : MiniExpr 7).compile 0) freeFrameProg) Post2
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 7) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagMaskBodyMem L ∧ DiagMaskSlotPost [L, mask] res) 12 :=
    miniStateOk_mono (fun _ h => h)
      (fun s' ⟨res, hok, hfr, hml, hp⟩ => by
        have hL200 : (L - 1) * 200 ≤ L * 200 := Nat.mul_le_mul_right _ (by omega)
        exact ⟨res, hok, hfr, by dsimp only [diagMaskBodyMem]; omega, hp⟩) le_rfl
      (dgReturn_ok (lib := lib) (cfg := cfg) (Mut := Mut) (OuterMut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 7) (s0 := s0)
        (vs := vs) (cs := cs) (e := (.var 4 : MiniExpr 7)) (args := [L, mask])
        (PostMem := fun _ _ _ res => DiagMaskSlotPost [L, mask] res)
        (Δ := 100 + L * 180 + 72 + (L - 1) * 200 + 32) (maxMemRet := 16) (maxT := 12)
        (fun _ h => h) hMutB (by decide) (by decide)
        (fun s ⟨j, pow, dn, tmp, hmf⟩ => by
          have := hmf.2.2; dsimp only [diagMaskBodyMem] at hs0Max
          have hL200 : (L - 1) * 200 ≤ L * 200 := Nat.mul_le_mul_right _ (by omega)
          exact ⟨_, hmf, trivial, by dsimp only [MiniExpr.memCost]; omega,
            fun _ _ => ⟨L, mask, rfl, by
              dsimp only [MiniExpr.eval, diagMaskEnv]; rw [hFinalEq]⟩⟩))
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by change _ ≤ diagMaskBodyTime L; dsimp only [diagMaskBodyTime]; omega)
    (miniStateOk_seq hS0 (miniStateOk_seq hLp1 (miniStateOk_seq hSInit2
      (miniStateOk_seq hLp2 hRet)))) hext hc hrel hlen hpc hf0 hcont
/-! ### 2. `diagProbeKeyCmp` (3-way lexicographic key comparison) -/
/-- `diagProbeKeyCmpCode`: args `[w, p1, p2]`.
Locals (`K = 14`): `0: w, 1: p1, 2: p2, 3: powW, 4: cmpR, 5: cmpA, 6: cmpN,
7: eqR, 8: eqA, 9: cmpNA, 10: a1, 11: a2, 12: n1, 13: n2`. -/
def diagProbeKeyCmpBody : List MiniInstr :=
  let cmpExpr (e1 e2 : MiniExpr 14) : MiniExpr 14 :=
    .bin .sub (.bin .add (.const 1) (.bin .lt e2 e1)) (.bin .lt e1 e2)
  dgSeqs [dgSet (3 : Fin 14) (.bin .shl (.const 1) (.var 0)),
    dgSet (4 : Fin 14) (cmpExpr (.load (.var 1)) (.load (.var 2))),
    dgSet (10 : Fin 14) (.bin .mod (.load (.bin .add (.var 1) (.const 1))) (.var 3)),
    dgSet (11 : Fin 14) (.bin .mod (.load (.bin .add (.var 2) (.const 1))) (.var 3)),
    dgSet (5 : Fin 14) (cmpExpr (.var 10) (.var 11)),
    dgSet (12 : Fin 14) (.bin .mod (.load (.bin .add (.var 1) (.const 2))) (.var 3)),
    dgSet (13 : Fin 14) (.bin .mod (.load (.bin .add (.var 2) (.const 2))) (.var 3)),
    dgSet (6 : Fin 14) (cmpExpr (.var 12) (.var 13)),
    dgSet (7 : Fin 14) (.bin .eq (.var 4) (.const 1)),
      dgSet (8 : Fin 14) (.bin .eq (.var 5) (.const 1)),
    dgSet (9 : Fin 14) (.bin .add (.bin .mul (.var 8) (.var 6))
      (.bin .mul (.bin .sub (.const 1) (.var 8)) (.var 5))),
    dgSet (10 : Fin 14) (.bin .add (.bin .mul (.var 7) (.var 9))
      (.bin .mul (.bin .sub (.const 1) (.var 7)) (.var 4))),
    seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 0) freeFrameProg]
/-- Compiled `diagProbeKeyCmp` subroutine (`allocFrameProg 3 14 ++ body`). -/
def diagProbeKeyCmpCode : List MiniInstr := seqMini (allocFrameProg 3 14) diagProbeKeyCmpBody
def diagProbeKeyCmpBodyMem : ℕ := 900
def diagProbeKeyCmpBodyTime : ℕ := 400
def diagProbeKeyCmpMem : ℕ := 14 + 4 + 14 * 3 + diagProbeKeyCmpBodyMem
def diagProbeKeyCmpTime : ℕ := 2 + 6 * 3 + diagProbeKeyCmpBodyTime
def diagProbeKeyCmpEnv (w p1 p2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : ℕ) : Fin 14 → ℕ
  | ⟨0, _⟩ => w | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2 | ⟨3, _⟩ => x3 | ⟨4, _⟩ => x4
  | ⟨5, _⟩ => x5 | ⟨6, _⟩ => x6 | ⟨7, _⟩ => x7 | ⟨8, _⟩ => x8 | ⟨9, _⟩ => x9
  | ⟨10, _⟩ => x10 | ⟨11, _⟩ => x11 | ⟨12, _⟩ => x12 | ⟨13, _⟩ => x13
def DiagProbeKeyCmpPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ w p1 p2 pr1 pr2, args = [w, p1, p2] ∧ 1 ≤ w ∧ w < cfg.W ∧
    ProbeMemOk cfg m0 p1 pr1 ∧ ProbeMemOk cfg m0 p2 pr2
def DiagProbeKeyCmpPostCfg (cfg : MiniCfg) (m0 args res : List ℕ) : Prop :=
  ∃ w p1 p2, args = [w, p1, p2] ∧ res.length = 1 ∧
    (∀ pr1 pr2, ProbeMemOk cfg m0 p1 pr1 → ProbeMemOk cfg m0 p2 pr2 →
      res = [probeKey3Cmp w pr1 pr2])
private theorem fin14_ext {f g : Fin 14 → ℕ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3)
    (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) (h7 : f 7 = g 7)
    (h8 : f 8 = g 8) (h9 : f 9 = g 9) (h10 : f 10 = g 10) (h11 : f 11 = g 11)
    (h12 : f 12 = g 12) (h13 : f 13 = g 13) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13
theorem diagProbeKeyCmp_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} : ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib diagProbeKeyCmpCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagProbeKeyCmpPre cfg s.mem args ∧ s.mem.length + diagProbeKeyCmpMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagProbeKeyCmpMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagProbeKeyCmpPostCfg cfg s.mem args res)
        (fun _ => diagProbeKeyCmpTime) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagProbeKeyCmpPre cfg m0 a)
    (PostMem := fun m0 a _ res => DiagProbeKeyCmpPostCfg cfg m0 a res)
    (fun _ a ⟨_, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ hfr ⟨w, p1, p2, pr1, pr2, ha, hw1, hwW, hp1, hp2⟩ =>
      ⟨w, p1, p2, pr1, pr2, ha, hw1, hwW, probeMemOk_frameFalse hfr hp1,
        probeMemOk_frameFalse hfr hp2⟩)
    (fun _ m0 _ a res h0 _ _ ⟨w, p1, p2, ha, hrl, hfn⟩ =>
      ⟨w, p1, p2, ha, hrl, fun pr1 pr2 hp1 hp2 =>
        hfn pr1 pr2 (probeMemOk_frameFalse h0 hp1) (probeMemOk_frameFalse h0 hp2)⟩)
    (fun _ => diagProbeKeyCmpBodyMem) (fun _ => diagProbeKeyCmpBodyTime) ?_
  intro Mut args vs cs fp s0 _ _ _ hMutB code hext off ms0 b rem hc hrel hlen hpc
    ⟨hsEq, hf0, ⟨orig, hOrigLen, _, ⟨w', p1', p2', pr1', pr2', hArgsO, _, _, hp1O, hp2O⟩⟩,
      ⟨w, p1, p2, pr1, pr2, hArgs, hw1, hwW, hp1Orig, hp2Orig⟩, hsMax⟩ hcont
  subst ms0; subst hArgs; injection hArgsO with hwo hp1o'; subst w'
  injection hp1o' with hp1e hp2o'; subst p1'; injection hp2o' with hp2e _; subst p2'
  have hp1Fp : p1 + 5 ≤ fp := by have := hp1O.1; omega
  have hp2Fp : p2 + 5 ≤ fp := (by have := hp2O.1; omega); have hPowW : 2 ^ w < 2 ^ cfg.W := cWp hwW
  have henv0 : (fun j : Fin 14 => ([w, p1, p2] : List ℕ).getD j.1 0) =
      diagProbeKeyCmpEnv w p1 p2 0 0 0 0 0 0 0 0 0 0 0 :=
    fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [henv0] at hf0; have hs0Max : s0.mem.length + diagProbeKeyCmpBodyMem ≤ cfg.maxMem := hsMax
  let r1 := memRegionRank pr1.reg; let r2 := memRegionRank pr2.reg
  let a1 := pr1.addr % 2 ^ w; let a2 := pr2.addr % 2 ^ w
  let n1 := pr1.rowNum % 2 ^ w; let n2 := pr2.rowNum % 2 ^ w
  let cR := if r1 < r2 then 0 else if r2 < r1 then 2 else 1
  let cA := if a1 < a2 then 0 else if a2 < a1 then 2 else 1
  let cN := if n1 < n2 then 0 else if n2 < n1 then 2 else 1
  let eqR := if cR = 1 then 1 else 0; let eqA := if cA = 1 then 1 else 0
  let cNA := eqA * cN + (1 - eqA) * cA; let resV := eqR * cNA + (1 - eqR) * cR
  have hResEq : resV = probeKey3Cmp w pr1 pr2 := by
    dsimp only [probeKey3Cmp, ramWordMask, resV, cNA, eqR, eqA, cR, cA, cN, r1, r2, a1, a2, n1, n2]
    by_cases h1 : memRegionRank pr1.reg < memRegionRank pr2.reg
    · simp [h1]
    · by_cases h2 : memRegionRank pr2.reg < memRegionRank pr1.reg
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
        by_cases h3 : pr1.addr % 2 ^ w < pr2.addr % 2 ^ w
        · simp [h3]
        · by_cases h4 : pr2.addr % 2 ^ w < pr1.addr % 2 ^ w
          · simp [h3, h4]
          · simp only [h3, h4, ↓reduceIte, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
            by_cases h5 : pr1.rowNum % 2 ^ w < pr2.rowNum % 2 ^ w
            · simp [h5]
            · by_cases h6 : pr2.rowNum % 2 ^ w < pr1.rowNum % 2 ^ w <;> simp [h5, h6]
  let eCmp (e1 e2 : MiniExpr 14) : MiniExpr 14 :=
    .bin .sub (.bin .add (.const 1) (.bin .lt e2 e1)) (.bin .lt e1 e2)
  let steps : List (Fin 14 × MiniExpr 14) := [(3, .bin .shl (.const 1) (.var 0)),
    (4, eCmp (.load (.var 1)) (.load (.var 2))),
    (10, .bin .mod (.load (.bin .add (.var 1) (.const 1))) (.var 3)),
    (11, .bin .mod (.load (.bin .add (.var 2) (.const 1))) (.var 3)),
    (5, eCmp (.var 10) (.var 11)),
    (12, .bin .mod (.load (.bin .add (.var 1) (.const 2))) (.var 3)),
    (13, .bin .mod (.load (.bin .add (.var 2) (.const 2))) (.var 3)),
    (6, eCmp (.var 12) (.var 13)),
    (7, .bin .eq (.var 4) (.const 1)), (8, .bin .eq (.var 5) (.const 1)),
    (9, .bin .add (.bin .mul (.var 8) (.var 6))
      (.bin .mul (.bin .sub (.const 1) (.var 8)) (.var 5))),
    (10, .bin .add (.bin .mul (.var 7) (.var 9))
      (.bin .mul (.bin .sub (.const 1) (.var 7)) (.var 4)))]
  have hBodyEq : diagProbeKeyCmpBody = seqMini (dgSets steps)
      (seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 0) freeFrameProg) := by
    change dgSeqs ((steps.map fun p : Fin 14 × MiniExpr 14 => dgSet p.1 p.2) ++
      [seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 0) freeFrameProg]) = _
    exact dgSeqs_append _ _ (by dsimp only [steps]; exact List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _)
  have hSets : MiniStateOk lib (dgSets steps) cfg dataBits witBits
      (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 14 s0
          (diagProbeKeyCmpEnv w p1 p2 0 0 0 0 0 0 0 0 0 0 0) vs cs 0 s ∧
        ProbeMemOk cfg s.mem p1 pr1 ∧ ProbeMemOk cfg s.mem p2 pr2)
      (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 14 s0
          (diagProbeKeyCmpEnv w p1 p2 (2 ^ w) cR cA cN eqR eqA cNA resV a2 n1 n2) vs cs 535 s ∧
        ProbeMemOk cfg s.mem p1 pr1 ∧ ProbeMemOk cfg s.mem p2 pr2) 380 := by
    refine dgSets_mut_ok steps (Δ := 0) (Δ' := 535) (maxT := 380)
      (Extra := fun s => ProbeMemOk cfg s.mem p1 pr1 ∧ ProbeMemOk cfg s.mem p2 pr2)
      (fun _ _ ⟨hp1, hp2⟩ hfr =>
        ⟨probeMemOk_frameDisj hfr (fun _ _ h => by omega) hp1,
          probeMemOk_frameDisj hfr (fun _ _ h => by omega) hp2⟩)
      (by dsimp only [steps, dgSetsMem, eCmp, MiniExpr.memCost]; decide)
      (by dsimp only [steps, dgSetsTime, eCmp, MiniExpr.timeCost]; decide)
      (by dsimp only [diagProbeKeyCmpBodyMem] at hs0Max; omega)
      (fun s hf ⟨hp1, hp2⟩ => by
        have hlenS : s.mem.length ≤ cfg.maxMem := by
          have := hf.2.2; dsimp only [diagProbeKeyCmpBodyMem] at hs0Max; omega
        have d1 := (decodeProbeTuple_iff_vec (fun o => s.mem.getD (p1 + o) 0) 0).2 pr1 hp1.2.2
        have d2 := (decodeProbeTuple_iff_vec (fun o => s.mem.getD (p2 + o) 0) 0).2 pr2 hp2.2.2
        have hcEq : ∀ a b : ℕ, 1 + (if b < a then 1 else 0) - (if a < b then 1 else 0) =
            if a < b then 0 else if b < a then 2 else 1 := fun _ _ => by split_ifs <;> omega
        have hCmpI : ∀ {x y : Fin 14} {env : Fin 14 → ℕ},
            (eCmp (.var x) (.var y)).indep cfg witBits
              (fun a => fp ≤ a ∧ a < fp + 14) s.mem env := fun {x y env} =>
          ⟨oSb, ⟨oAd, cW (by decide), ⟨oLt, trivial, trivial, trivial⟩,
            by change 1 + (if env y < env x then 1 else 0) < 2 ^ cfg.W
               have : (if env y < env x then 1 else 0) ≤ 1 := by split_ifs <;> omega
               exact lt_of_le_of_lt (by omega : 1 + _ ≤ 2) (cW (k := 2) (by decide))⟩,
            ⟨oLt, trivial, trivial, trivial⟩, trivial⟩
        have hLoadI : ∀ {ptr pr k r} {env : Fin 14 → ℕ}, env r = ptr → env 3 = 2 ^ w →
            k < 3 → k < 2 ^ cfg.W → ptr + 5 ≤ fp → ProbeMemOk cfg s.mem ptr pr →
            (MiniExpr.bin .mod (.load (.bin .add (.var r) (.const k))) (.var 3)).indep cfg witBits
              (fun a => fp ≤ a ∧ a < fp + 14) s.mem env :=
          fun {ptr pr k r env} hrx hr3 hk hkW hfp hp =>
          ⟨oMd, ⟨⟨oAd, trivial, hkW, by
              dsimp only [MiniExpr.eval, miniBinEval]; rw [hrx]
              exact cWm hlenS (by have := hp.1; omega)⟩,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [hrx]; have := hp.1; omega,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [hrx]; omega,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [hrx]
               exact hp.2.1 k (by omega)⟩, trivial, trivial⟩
        have hBlendI : ∀ {rC rA rB : Fin 14} {env : Fin 14 → ℕ},
            env rC ≤ 1 → env rA ≤ 2 → env rB ≤ 2 →
            (MiniExpr.bin .add (.bin .mul (.var rC) (.var rA))
              (.bin .mul (.bin .sub (.const 1) (.var rC)) (.var rB))).indep cfg witBits
              (fun a => fp ≤ a ∧ a < fp + 14) s.mem env := fun {rc ra rb env} hc ha hb =>
          ⟨oAd, ⟨oMl, trivial, trivial,
              lt_of_le_of_lt (by
                change env rc * env ra ≤ 2
                rcases (by omega : env rc = 0 ∨ env rc = 1) with h | h <;> simp [h, ha])
                (cW (k := 2) (by decide))⟩,
            ⟨oMl, ⟨oSb, cW1, trivial, trivial⟩, trivial,
              lt_of_le_of_lt (by
                change (1 - env rc) * env rb ≤ 2
                rcases (by omega : env rc = 0 ∨ env rc = 1) with h | h <;> simp [h, hb])
                (cW (k := 2) (by decide))⟩,
            lt_of_le_of_lt (by
                change env rc * env ra + (1 - env rc) * env rb ≤ 2
                rcases (by omega : env rc = 0 ∨ env rc = 1) with h | h <;> simp [h, ha, hb])
              (cW (k := 2) (by decide))⟩
        dsimp only [steps]; let EK := diagProbeKeyCmpEnv w p1 p2
        refine dgSets_cons_eq (env' := EK (2 ^ w) 0 0 0 0 0 0 0 0 0 0)
          (by exact ⟨oSl, cW (by decide), trivial, Or.inr (by
            change 1 <<< w < 2 ^ cfg.W; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hPowW)⟩)
          (by rw [show (MiniExpr.bin .shl (.const 1) (.var 0) : MiniExpr 14).eval cfg witBits
                s.mem _ = 2 ^ w from by change 1 <<< w = 2 ^ w; rw [Nat.shiftLeft_eq, Nat.one_mul]]
              exact fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR 0 0 0 0 0 0 0 0 0) (by
          have hl1 : (MiniExpr.load (.var 1) : MiniExpr 14).indep cfg witBits
              (fun a => fp ≤ a ∧ a < fp + 14) s.mem (EK (2 ^ w) 0 0 0 0 0 0 0 0 0 0) :=
            ⟨trivial, by change p1 < s.mem.length; have := hp1.1; omega,
              by change ¬ (fp ≤ p1 ∧ p1 < fp + 14); omega,
              by change p1 ≠ cfg.M; simpa only [Nat.add_zero] using hp1.2.1 0 (by decide)⟩
          have hl2 : (MiniExpr.load (.var 2) : MiniExpr 14).indep cfg witBits
              (fun a => fp ≤ a ∧ a < fp + 14) s.mem (EK (2 ^ w) 0 0 0 0 0 0 0 0 0 0) :=
            ⟨trivial, by change p2 < s.mem.length; have := hp2.1; omega,
              by change ¬ (fp ≤ p2 ∧ p2 < fp + 14); omega,
              by change p2 ≠ cfg.M; simpa only [Nat.add_zero] using hp2.2.1 0 (by decide)⟩
          exact ⟨oSb, ⟨oAd, cW1, ⟨oLt, hl2, hl1, trivial⟩, by
              change 1 + (if s.mem.getD p2 0 < s.mem.getD p1 0 then 1 else 0) < 2 ^ cfg.W
              have := ite01_le1 (s.mem.getD p2 0 < s.mem.getD p1 0)
              exact lt_of_le_of_lt (by omega : 1 + _ ≤ 2) cW2⟩,
            ⟨oLt, hl1, hl2, trivial⟩, trivial⟩)
          (by rw [show (eCmp (.load (.var 1)) (.load (.var 2))).eval cfg witBits
                s.mem _ = cR from by
                change 1 + (if s.mem.getD p2 0 < s.mem.getD p1 0 then 1 else 0) -
                  (if s.mem.getD p1 0 < s.mem.getD p2 0 then 1 else 0) = cR
                rw [show s.mem.getD p1 0 = r1 from by simpa [r1] using d1.1.symm,
                  show s.mem.getD p2 0 = r2 from by simpa [r2] using d2.1.symm, hcEq]]
              exact fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR 0 0 0 0 0 a1 0 0 0)
          (hLoadI rfl rfl (by decide) (cW (by decide)) hp1Fp hp1)
          (by rw [show (MiniExpr.bin .mod (.load (.bin .add (.var 1) (.const 1))) (.var 3) :
                MiniExpr 14).eval cfg witBits s.mem _ = a1 from by
                dsimp only [MiniExpr.eval, EK, diagProbeKeyCmpEnv, miniBinEval]
                simp only [Nat.ne_of_gt (Nat.two_pow_pos w), ↓reduceIte]
                rw [show s.mem.getD (p1 + 1) 0 = pr1.addr from by simpa using d1.2.1.symm]]
              exact fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR 0 0 0 0 0 a1 a2 0 0)
          (hLoadI rfl rfl (by decide) (cW (by decide)) hp2Fp hp2)
          (by rw [show (MiniExpr.bin .mod (.load (.bin .add (.var 2) (.const 1))) (.var 3) :
                MiniExpr 14).eval cfg witBits s.mem _ = a2 from by
                dsimp only [MiniExpr.eval, EK, diagProbeKeyCmpEnv, miniBinEval]
                simp only [Nat.ne_of_gt (Nat.two_pow_pos w), ↓reduceIte]
                rw [show s.mem.getD (p2 + 1) 0 = pr2.addr from by simpa using d2.2.1.symm]]
              exact fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR cA 0 0 0 0 a1 a2 0 0) hCmpI
          (by rw [show (eCmp (.var 10) (.var 11)).eval cfg witBits s.mem _ = cA from by
                change 1 + (if a2 < a1 then 1 else 0) - (if a1 < a2 then 1 else 0) = cA
                exact hcEq a1 a2]
              exact fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR cA 0 0 0 0 a1 a2 n1 0)
          (hLoadI rfl rfl (by decide) (cW (by decide)) hp1Fp hp1)
          (by rw [show (MiniExpr.bin .mod (.load (.bin .add (.var 1) (.const 2))) (.var 3) :
                MiniExpr 14).eval cfg witBits s.mem _ = n1 from by
                dsimp only [MiniExpr.eval, EK, diagProbeKeyCmpEnv, miniBinEval]
                simp only [Nat.ne_of_gt (Nat.two_pow_pos w), ↓reduceIte]
                rw [show s.mem.getD (p1 + 2) 0 = pr1.rowNum from by simpa using d1.2.2.1.symm]]
              exact fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR cA 0 0 0 0 a1 a2 n1 n2)
          (hLoadI rfl rfl (by decide) (cW (by decide)) hp2Fp hp2)
          (by rw [show (MiniExpr.bin .mod (.load (.bin .add (.var 2) (.const 2))) (.var 3) :
                MiniExpr 14).eval cfg witBits s.mem _ = n2 from by
                dsimp only [MiniExpr.eval, EK, diagProbeKeyCmpEnv, miniBinEval]
                simp only [Nat.ne_of_gt (Nat.two_pow_pos w), ↓reduceIte]
                rw [show s.mem.getD (p2 + 2) 0 = pr2.rowNum from by simpa using d2.2.2.1.symm]]
              exact fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR cA cN 0 0 0 a1 a2 n1 n2) hCmpI
          (by rw [show (eCmp (.var 12) (.var 13)).eval cfg witBits s.mem _ = cN from by
                change 1 + (if n2 < n1 then 1 else 0) - (if n1 < n2 then 1 else 0) = cN
                exact hcEq n1 n2]
              exact fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR cA cN eqR 0 0 a1 a2 n1 n2)
          (by exact ⟨oEq, trivial, cW (by decide), trivial⟩)
          (fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR cA cN eqR eqA 0 a1 a2 n1 n2)
          (by exact ⟨oEq, trivial, cW (by decide), trivial⟩)
          (fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSets_cons_eq (env' := EK (2 ^ w) cR cA cN eqR eqA cNA a1 a2 n1 n2)
          (hBlendI (by change eqA ≤ 1; dsimp only [eqA]; split_ifs <;> omega)
            (by change cN ≤ 2; dsimp only [cN]; split_ifs <;> omega)
            (by change cA ≤ 2; dsimp only [cA]; split_ifs <;> omega))
         
          (fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        exact dgSets_cons_eq (env' := EK (2 ^ w) cR cA cN eqR eqA cNA resV a2 n1 n2)
          (hBlendI (by change eqR ≤ 1; dsimp only [eqR]; split_ifs <;> omega)
            (by change cNA ≤ 2; dsimp only [cNA, eqA, cA, cN]; split_ifs <;> omega)
            (by change cR ≤ 2; dsimp only [cR]; split_ifs <;> omega))
          (fin14_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
            ⟨trivial, rfl⟩)
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 0) freeFrameProg)
      cfg dataBits witBits (fun s => MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 14 s0
          (diagProbeKeyCmpEnv w p1 p2 (2 ^ w) cR cA cN eqR eqA cNA resV a2 n1 n2) vs cs 535 s ∧
        ProbeMemOk cfg s.mem p1 pr1 ∧ ProbeMemOk cfg s.mem p2 pr2)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagProbeKeyCmpBodyMem ∧
        DiagProbeKeyCmpPostCfg cfg s0.mem [w, p1, p2] res) 12 :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨res, h1, h2, h3, h4⟩ => ⟨res, h1, h2,
        by dsimp only [diagProbeKeyCmpBodyMem]; omega, h4⟩) le_rfl
      (dgReturn_ok (K := 14) (e := (.var 10 : MiniExpr 14)) (args := [w, p1, p2])
        (PostMem := fun m0 a _ res => DiagProbeKeyCmpPostCfg cfg m0 a res)
        (Δ := 535) (maxMemRet := 16) (maxT := 12) (fun _ h => h) hMutB (by decide) (by decide)
        (fun _ ⟨hf, _, _⟩ => by
          have := hf.2.2; dsimp only [diagProbeKeyCmpBodyMem] at hs0Max
          refine ⟨_, hf, trivial, by dsimp only [MiniExpr.memCost]; omega, fun _ _ =>
            ⟨w, p1, p2, rfl, rfl, fun pr1' pr2' h1 h2 => by
              have hd1 : pr1' = pr1 := Option.some.inj (h1.2.2.symm.trans hp1Orig.2.2)
              have hd2 : pr2' = pr2 := Option.some.inj (h2.2.2.symm.trans hp2Orig.2.2)
              subst hd1 hd2; simp [MiniExpr.eval, diagProbeKeyCmpEnv, hResEq]⟩⟩))
  rw [hBodyEq] at hrel hlen hcont
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hSets hRet)) hext hc hrel hlen hpc
    ⟨hf0, probeMemOk_frameFalse (memFrame_refl cfg.M _ s0) hp1Orig,
      probeMemOk_frameFalse (memFrame_refl cfg.M _ s0) hp2Orig⟩ hcont
/-! ### 3. `diagDecodeProbe` (`decodeProbeTuple vec off`) -/
/-- `diagDecodeProbeCode`: args `[pPtr]`. Locals (`K = 4`): `0: pPtr, 1: rg, 2: iw, 3: res`. -/
def diagDecodeProbeBody : List MiniInstr :=
  dgSeqs [dgSet (1 : Fin 4) (.load (.var 0)),
    dgSet (2 : Fin 4) (.load (.bin .add (.var 0) (.const 3))),
    dgSet (3 : Fin 4) (.bin .mul (.bin .lt (.var 1) (.const 4)) (.bin .lt (.var 2) (.const 2))),
    seqMini ((MiniExpr.var 3 : MiniExpr 4).compile 0) freeFrameProg]
def diagDecodeProbeCode : List MiniInstr := seqMini (allocFrameProg 1 4) diagDecodeProbeBody
def diagDecodeProbeBodyMem : ℕ := 160
def diagDecodeProbeBodyTime : ℕ := 60
def diagDecodeProbeMem : ℕ := 4 + 4 + 14 * 1 + diagDecodeProbeBodyMem
def diagDecodeProbeTime : ℕ := 2 + 6 * 1 + diagDecodeProbeBodyTime
def diagDecodeProbeEnv (pPtr rg iw res : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => pPtr | ⟨1, _⟩ => rg | ⟨2, _⟩ => iw | ⟨3, _⟩ => res
def DiagDecodeProbePre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ pPtr, args = [pPtr] ∧ pPtr + 5 ≤ m0.length ∧ (∀ t, t < 5 → pPtr + t ≠ cfg.M)
def DiagDecodeProbePost (m0 args res : List ℕ) : Prop :=
  ∃ pPtr, args = [pPtr] ∧
    res = [if (decodeProbeTuple (fun o => m0.getD (pPtr + o) 0) 0).isSome then 1 else 0]
theorem diagDecodeProbe_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} : ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib diagDecodeProbeCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagDecodeProbePre cfg s.mem args ∧ s.mem.length + diagDecodeProbeMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagDecodeProbeMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagDecodeProbePost s.mem args res)
        (fun _ => diagDecodeProbeTime) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagDecodeProbePre cfg m0 a)
    (PostMem := fun m0 a _ res => DiagDecodeProbePost m0 a res)
    (fun _ a ⟨pPtr, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ hfr ⟨pPtr, ha, hl, hne⟩ => ⟨pPtr, ha, le_trans hl hfr.1, hne⟩)
    (fun orig m0 _ a res h0 _ ⟨pPtr', ha', hl', hne'⟩ ⟨pPtr, ha, hr⟩ => by
      subst ha; injection ha' with ep; subst ep
      have h5 : ∀ o, o < 5 → m0.mem.getD (pPtr + o) 0 = orig.mem.getD (pPtr + o) 0 := fun o ho =>
        memFrame_getD h0 (by omega) (fun h => h) (hne' o ho)
      have hd : decodeProbeTuple (fun o => m0.mem.getD (pPtr + o) 0) 0 =
          decodeProbeTuple (fun o => orig.mem.getD (pPtr + o) 0) 0 := by
        dsimp only [decodeProbeTuple]
        rw [h5 0 (by decide), h5 1 (by decide), h5 2 (by decide), h5 3 (by decide),
          h5 4 (by decide)]
      rw [hd] at hr; exact ⟨pPtr, rfl, hr⟩)
    (fun _ => diagDecodeProbeBodyMem) (fun _ => diagDecodeProbeBodyTime) ?_
  intro Mut args vs cs fp s0 _ _ _ hMutB code hext off ms0 b rem hc hrel hlen hpc
    ⟨hsEq, hf0, ⟨orig, hOrigLen, _, ⟨pPtrO, hArgsO, hpLenO, _⟩⟩,
      ⟨pPtr, hArgs, hpLen, hpNe⟩, hsMax⟩ hcont
  subst ms0; subst hArgs; injection hArgsO with hpEq _; subst pPtrO
  have hpLenFp : pPtr + 5 ≤ fp := by omega
  have henv0 : (fun j : Fin 4 => ([pPtr] : List ℕ).getD j.1 0) =
      diagDecodeProbeEnv pPtr 0 0 0 := by funext j; fin_cases j <;> rfl
  rw [henv0] at hf0; have hs0Max : s0.mem.length + diagDecodeProbeBodyMem ≤ cfg.maxMem := hsMax
  let rg := s0.mem.getD pPtr 0; let iw := s0.mem.getD (pPtr + 3) 0
  let resV := (if rg < 4 then 1 else 0) * (if iw < 2 then 1 else 0)
  have hResEq : resV = if (decodeProbeTuple (fun o => s0.mem.getD (pPtr + o) 0) 0).isSome
      then 1 else 0 := by
    have hiff := (decodeProbeTuple_iff_vec (fun o => s0.mem.getD (pPtr + o) 0) 0).1
    by_cases h1 : rg < 4 <;> by_cases h2 : iw < 2
    · have hs : (decodeProbeTuple (fun o => s0.mem.getD (pPtr + o) 0) 0).isSome = true :=
        hiff.mpr ⟨h1, h2⟩
      dsimp only [resV]; rw [if_pos h1, if_pos h2, hs]; rfl
    all_goals
      have hs : (decodeProbeTuple (fun o => s0.mem.getD (pPtr + o) 0) 0).isSome = false := by
        cases h' : (decodeProbeTuple (fun o => s0.mem.getD (pPtr + o) 0) 0).isSome
        · rfl
        · exact absurd (hiff.mp h') (fun ⟨ha, hb⟩ => by first | exact h1 ha | exact h2 hb)
      dsimp only [resV]; simp only [h1, h2, hs, ↓reduceIte, Bool.false_eq_true, Nat.mul_zero,
        Nat.zero_mul]
  let steps : List (Fin 4 × MiniExpr 4) := [(1, .load (.var 0)),
    (2, .load (.bin .add (.var 0) (.const 3))),
    (3, .bin .mul (.bin .lt (.var 1) (.const 4)) (.bin .lt (.var 2) (.const 2)))]
  have hBodyEq : diagDecodeProbeBody = seqMini (dgSets steps)
      (seqMini ((MiniExpr.var 3 : MiniExpr 4).compile 0) freeFrameProg) :=
    (dgSeqs_append (steps.map fun p : Fin 4 × MiniExpr 4 => dgSet p.1 p.2)
      [seqMini ((MiniExpr.var 3 : MiniExpr 4).compile 0) freeFrameProg]
      (by dsimp only [steps]; exact List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).symm
  have hSets : MiniStateOk lib (dgSets steps) cfg dataBits witBits
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 4 s0
        (diagDecodeProbeEnv pPtr 0 0 0) vs cs 0)
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 4 s0
        (diagDecodeProbeEnv pPtr rg iw resV) vs cs 110) 48 := by
    refine dgSetsPure_ok steps (by dsimp only [steps, dgSetsMem, MiniExpr.memCost]; decide)
      (by dsimp only [steps, dgSetsTime, MiniExpr.timeCost]; decide)
      (by dsimp only [diagDecodeProbeBodyMem] at hs0Max
          dsimp only [steps, dgSetsMem, MiniExpr.memCost]; omega)
      (fun s hf => by
        have hlenS : s.mem.length ≤ cfg.maxMem := by
          have := hf.2.2; dsimp only [diagDecodeProbeBodyMem] at hs0Max; omega
        have hl0 : pPtr < s.mem.length := le_trans (by omega) hf.2.1.1
        have hl3 : pPtr + 3 < s.mem.length := le_trans (by omega) hf.2.1.1
        have hw3 : pPtr + 3 < 2 ^ cfg.W := cWm hlenS hl3
        have hget : ∀ o, o < 5 → s.mem.getD (pPtr + o) 0 = s0.mem.getD (pPtr + o) 0 :=
          fun o ho => memFrame_getD hf.2.1 (by omega) (by rintro (h | h) <;> [exact h; omega])
            (hpNe o ho)
        dsimp only [steps]
        refine dgSets_cons_eq (env' := diagDecodeProbeEnv pPtr rg 0 0)
          (by exact ⟨trivial, hl0, by change ¬ (fp ≤ pPtr ∧ pPtr < fp + 4); omega,
            hpNe 0 (by decide)⟩)
          (by rw [show (MiniExpr.load (.var 0) : MiniExpr 4).eval cfg witBits s.mem _ = rg from by
                simpa [MiniExpr.eval, diagDecodeProbeEnv, rg] using hget 0 (by decide)]
              funext x; fin_cases x <;> rfl) ?_
        refine dgSets_cons_eq (env' := diagDecodeProbeEnv pPtr rg iw 0)
          (by exact ⟨⟨oAd, trivial, cW (by decide), hw3⟩, hl3,
            by change ¬ (fp ≤ pPtr + 3 ∧ pPtr + 3 < fp + 4); omega, hpNe 3 (by decide)⟩)
          (by rw [show (MiniExpr.load (.bin .add (.var 0) (.const 3)) : MiniExpr 4).eval cfg
                witBits s.mem _ = iw from by
                  dsimp only [MiniExpr.eval, miniBinEval, diagDecodeProbeEnv, iw]
                  exact hget 3 (by decide)]
              funext x; fin_cases x <;> rfl) ?_
        exact dgSets_cons_eq (env' := diagDecodeProbeEnv pPtr rg iw resV)
          (by exact ⟨oMl, ⟨oLt, trivial, cW (by decide), trivial⟩,
            ⟨oLt, trivial, cW (by decide), trivial⟩, by
              change (if rg < 4 then 1 else 0) * (if iw < 2 then 1 else 0) < 2 ^ cfg.W
              split_ifs <;> exact cW (by decide)⟩)
          (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩)
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 3 : MiniExpr 4).compile 0) freeFrameProg)
      cfg dataBits witBits (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 4 s0
        (diagDecodeProbeEnv pPtr rg iw resV) vs cs 110)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 4) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagDecodeProbeBodyMem ∧
        DiagDecodeProbePost s0.mem [pPtr] res) 12 :=
    dgReturn_ok (lib := lib) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (K := 4) (s0 := s0) (vs := vs) (cs := cs) (e := (.var 3 : MiniExpr 4))
      (args := [pPtr]) (PostMem := fun m0 a _ res => DiagDecodeProbePost m0 a res)
      (Δ := 110) (maxMemRet := 50) (maxT := 12) (fun _ h => h) hMutB (by decide) (by decide)
      (fun s hf => by
        have := hf.2.2; dsimp only [diagDecodeProbeBodyMem] at hs0Max
        dsimp only [MiniExpr.memCost]
        exact ⟨_, hf, trivial, by omega, fun s' _ => ⟨pPtr, rfl, by
          dsimp only [MiniExpr.eval, diagDecodeProbeEnv]; rw [hResEq]⟩⟩)
  rw [hBodyEq] at hrel hlen hcont
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hSets hRet)) hext hc hrel hlen hpc hf0 hcont
/-! ### 4. `diagProbeCompareExchange` (`probeCompareExchange w spanBit strideBit r vr vm`) -/
private theorem memFrame_miniCallPush (M v : ℕ) (m : MiniState) :
    MemFrame M (fun _ => False) m (miniCallPush M v m) := by
  refine ⟨by simp [miniCallPush, List.length_set, List.length_append], fun a ha _ hne => ?_⟩
  dsimp only [miniCallPush]; rw [List.getElem?_set_ne (Ne.symm hne)]
  exact List.getElem?_append_left ha
private theorem memFrame_below_fp_getD {M fp K : ℕ} {ms s : MiniState}
    (hfr : MemFrame M (frameMut (fun _ => False) fp K) ms s)
    {a : ℕ} (ha : a < ms.mem.length) (hafp : a < fp) (hne : a ≠ M) :
    s.mem.getD a 0 = ms.mem.getD a 0 := by
  have hg := hfr.2 a ha (fun h => by rcases h with h | h <;> [exact h; omega]) hne
  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
private theorem probeMemOk_below_fp {cfg : MiniCfg} {fp K : ℕ} {s s' : MiniState}
    {pPtr : ℕ} {p : ProbeTuple} (hfr : MemFrame cfg.M (frameMut (fun _ => False) fp K) s s')
    (hfp : pPtr + 5 ≤ fp) (hp : ProbeMemOk cfg s.mem pPtr p) : ProbeMemOk cfg s'.mem pPtr p :=
  probeMemOk_frameDisj hfr (fun _ _ h => h.elim False.elim (by omega)) hp
private theorem dgCallKeyCmp_ok {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {offKeyCmp fp K Δ Δ' : ℕ} {ms0 : MiniState}
    {Mut : ℕ → Prop} {vs cs : List ℕ} {env env' : Fin K → ℕ} {i0 i1 i2 iOut : Fin K}
    {w vr vm : ℕ} {pr1 pr2 : ProbeTuple}
    (hKC : MiniSubSpec diagProbeKeyCmpCode lib offKeyCmp cfg dataBits witBits
      (fun m0 a => DiagProbeKeyCmpPre cfg m0 a)
      (fun m0 a _ res => DiagProbeKeyCmpPostCfg cfg m0 a res)
      (fun _ => diagProbeKeyCmpMem) (fun _ => diagProbeKeyCmpTime))
    (h0 : env i0 = w) (h1 : env i1 = vr) (h2 : env i2 = vm) (hw : 1 ≤ w) (hwW : w < cfg.W)
    (hvr : vr + 5 ≤ fp) (hvm : vm + 5 ≤ fp)
    (hp1 : ProbeMemOk cfg ms0.mem vr pr1) (hp2 : ProbeMemOk cfg ms0.mem vm pr2)
    (hΔ : Δ + 1004 ≤ Δ') (hMax : ms0.mem.length + Δ + 1004 ≤ cfg.maxMem)
    (hUpd : Function.update env iOut (probeKey3Cmp w pr1 pr2) = env') :
    MiniStateOk lib (dgCall offKeyCmp iOut [.var i0, .var i1, .var i2]) cfg dataBits witBits
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env vs cs Δ)
      (MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K ms0 env' vs cs Δ') 445 :=
  dgCall_ok hKC
    (fun _ _ _ hfr ⟨wa, p1, p2, a1, a2, ha, hw1, hwW1, hpa, hpb⟩ =>
      ⟨wa, p1, p2, a1, a2, ha, hw1, hwW1, probeMemOk_frameFalse hfr hpa,
        probeMemOk_frameFalse hfr hpb⟩)
    (fun m a _ _ pc0 _ ⟨wa, p1, p2, a1, a2, ha, hw1, hwW1, hpa, hpb⟩ =>
      let hfr := memFrame_miniCallPush cfg.M (pc0 + 1) m
      ⟨wa, p1, p2, a1, a2, ha, hw1, hwW1, probeMemOk_frameFalse hfr hpa,
        probeMemOk_frameFalse hfr hpb⟩)
    (fun _ m1 _ _ _ hf1 _ ⟨wa, p1, p2, ha, hl, hfn⟩ =>
      ⟨wa, p1, p2, ha, hl, fun a1 a2 h1' h2' =>
        hfn a1 a2 (probeMemOk_frameFalse hf1 h1') (probeMemOk_frameFalse hf1 h2')⟩)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ ⟨_, _, _, _, hl, _⟩ => hl)
    (maxExtra := diagProbeKeyCmpMem) (maxTime := diagProbeKeyCmpTime) (maxΔ := Δ' - Δ)
    (by dsimp only [argsMemCost, MiniExpr.memCost, diagProbeKeyCmpMem,
        diagProbeKeyCmpBodyMem]; omega)
    (by dsimp only [argsTimeCost, MiniExpr.timeCost, diagProbeKeyCmpTime, diagProbeKeyCmpBodyTime]
        decide)
    (fun s hf => by
      have := hf.2.2; have hsp1 := probeMemOk_below_fp hf.2.1 hvr hp1
      have hsp2 := probeMemOk_below_fp hf.2.1 hvm hp2
      have hev : evalArgs cfg witBits s.mem env [.var i0, .var i1, .var i2] = [w, vr, vm] := by
        simp [evalArgs, MiniExpr.eval, h0, h1, h2]
      refine ⟨env, hf, ⟨trivial, trivial, trivial, trivial⟩,
        by rw [hev]; exact ⟨w, vr, vm, pr1, pr2, rfl, hw, hwW, hsp1, hsp2⟩, le_rfl, le_rfl,
        by dsimp only [argsMemCost, MiniExpr.memCost, diagProbeKeyCmpMem,
             diagProbeKeyCmpBodyMem]; omega, fun s' rv hf' _ hpost => ?_⟩
      rw [hev] at hpost; rcases hpost with ⟨w', vr', vm', ha, _, hfn⟩
      cases ha
      have hrv : rv = probeKey3Cmp w pr1 pr2 := by simpa using hfn pr1 pr2 hsp1 hsp2
      rw [hrv, hUpd] at hf'; exact mutFrameInv_mono_delta (by omega) hf')
/-- `diagProbeCompareExchangeCode`: args `[w, spanBit, strideBit, r, vrPtr, vmPtr, vOutPtr]`.
Locals (`K = 14`): `0..6: args, 7: cmp/acc, 8: asc, 9: isLow, 10: takeMin, 11: cmpLe,
12: chooseVr, 13: selPtr`. -/
def diagProbeCompareExchangeBody (offKeyCmp : ℕ) : List MiniInstr :=
  let chkWord (t : ℕ) : List MiniInstr :=
    dgSet (7 : Fin 14) (.bin .mul (.var 7) (.bin .eq (.load (.bin .add (.var 6) (.const t)))
        (.load (.bin .add (.var 13) (.const t)))))
  dgSeqs [ dgCall offKeyCmp (7 : Fin 14) [.var 0, .var 4, .var 5],
    dgSet (8 : Fin 14) (.bin .sub (.const 1)
      (.bin .band (.bin .shr (.var 3) (.bin .add (.var 1) (.const 1))) (.const 1))),
    dgSet (9 : Fin 14) (.bin .sub (.const 1) (.bin .band (.bin .shr (.var 3) (.var 2)) (.const 1))),
    dgSet (10 : Fin 14) (.bin .eq (.var 9) (.var 8)),
      dgSet (11 : Fin 14) (.bin .lt (.var 7) (.const 2)),
    dgSet (12 : Fin 14) (.bin .eq (.var 10) (.var 11)),
      dgSet (13 : Fin 14) (.bin .add (.bin .mul (.var 12) (.var 4))
      (.bin .mul (.bin .sub (.const 1) (.var 12)) (.var 5))), dgSet (7 : Fin 14) (.const 1),
    chkWord 0, chkWord 1, chkWord 2, chkWord 3, chkWord 4,
    seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg]
/-- Compiled `probeCompareExchange` check subroutine. -/
def diagProbeCompareExchangeCode (offKeyCmp : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 14) (diagProbeCompareExchangeBody offKeyCmp)
def diagProbeCompareExchangeBodyMem : ℕ := 1600
def diagProbeCompareExchangeBodyTime : ℕ := 800
def diagProbeCompareExchangeMem : ℕ := 14 + 4 + 14 * 7 + diagProbeCompareExchangeBodyMem
def diagProbeCompareExchangeTime : ℕ := 2 + 6 * 7 + diagProbeCompareExchangeBodyTime
def diagProbeCEEnv (w sb st r vr vm vo x7 x8 x9 x10 x11 x12 x13 : ℕ) : Fin 14 → ℕ
  | ⟨0, _⟩ => w | ⟨1, _⟩ => sb | ⟨2, _⟩ => st | ⟨3, _⟩ => r
  | ⟨4, _⟩ => vr | ⟨5, _⟩ => vm | ⟨6, _⟩ => vo | ⟨7, _⟩ => x7
  | ⟨8, _⟩ => x8 | ⟨9, _⟩ => x9 | ⟨10, _⟩ => x10 | ⟨11, _⟩ => x11 | ⟨12, _⟩ => x12 | ⟨13, _⟩ => x13
def DiagProbeCompareExchangePre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ w spanBit strideBit r vrPtr vmPtr vOutPtr prr prm pro,
    args = [w, spanBit, strideBit, r, vrPtr, vmPtr, vOutPtr] ∧
    1 ≤ w ∧ w < cfg.W ∧ spanBit + 1 < cfg.W ∧ strideBit < cfg.W ∧ r < 2 ^ cfg.W ∧
    ProbeMemOk cfg m0 vrPtr prr ∧ ProbeMemOk cfg m0 vmPtr prm ∧ ProbeMemOk cfg m0 vOutPtr pro
def DiagProbeCompareExchangePost (cfg : MiniCfg) (m0 args res : List ℕ) : Prop :=
  ∃ w spanBit strideBit r vrPtr vmPtr vOutPtr,
    args = [w, spanBit, strideBit, r, vrPtr, vmPtr, vOutPtr] ∧ res.length = 1 ∧ (∀ prr prm pro,
      ProbeMemOk cfg m0 vrPtr prr → ProbeMemOk cfg m0 vmPtr prm → ProbeMemOk cfg m0 vOutPtr pro →
      res = [if pro = probeCompareExchange w spanBit strideBit r prr prm then 1 else 0])
private def diagEqUpto (m : List ℕ) (vo sp : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => diagEqUpto m vo sp k * (if m.getD (vo + k) 0 = m.getD (sp + k) 0 then 1 else 0)
theorem diagProbeCompareExchange_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {offKeyCmp : ℕ}
    (hKeyCmp : MiniSubSpec diagProbeKeyCmpCode lib offKeyCmp cfg dataBits witBits
      (fun m0 a => DiagProbeKeyCmpPre cfg m0 a)
      (fun m0 a _ res => DiagProbeKeyCmpPostCfg cfg m0 a res)
      (fun _ => diagProbeKeyCmpMem) (fun _ => diagProbeKeyCmpTime)) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (diagProbeCompareExchangeCode offKeyCmp) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagProbeCompareExchangePre cfg s.mem args ∧
          s.mem.length + diagProbeCompareExchangeMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagProbeCompareExchangeMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagProbeCompareExchangePost cfg s.mem args res)
        (fun _ => diagProbeCompareExchangeTime) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagProbeCompareExchangePre cfg m0 a)
    (PostMem := fun m0 a _ res => DiagProbeCompareExchangePost cfg m0 a res)
    (fun _ a ⟨_, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ hfr ⟨w, sb, st, rr, vr, vm, vo, prr, prm, pro, ha, hw, hwW, hsb, hst, hrW,
        hpr, hpm, hpo⟩ =>
      ⟨w, sb, st, rr, vr, vm, vo, prr, prm, pro, ha, hw, hwW, hsb, hst, hrW,
        probeMemOk_frameFalse hfr hpr, probeMemOk_frameFalse hfr hpm,
        probeMemOk_frameFalse hfr hpo⟩)
    (fun _ m0 _ a res hf0 _ _ ⟨w, sb, st, rr, vr, vm, vo, ha, hlen, hp⟩ =>
      ⟨w, sb, st, rr, vr, vm, vo, ha, hlen, fun prr prm pro hpr hpm hpo =>
        hp prr prm pro (probeMemOk_frameFalse hf0 hpr) (probeMemOk_frameFalse hf0 hpm)
          (probeMemOk_frameFalse hf0 hpo)⟩)
    (fun _ => diagProbeCompareExchangeBodyMem) (fun _ => diagProbeCompareExchangeBodyTime)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms0 b rem hc hrel hlen hpc
    ⟨hmEq, hf0, ⟨orig, _, _, ⟨_, _, _, _, _, _, _, _, _, _, hArgsO, _, _, _, _, _, hpRO, hpMO,
      hpOO⟩⟩, hpre, hs0Max⟩ hcont
  subst hmEq
  rcases hpre with
    ⟨w, sb, st, rr, vr, vm, vo, prr, prm, pro, hargs, hw, hwW, hsb, hst, hrW, hpr0, hpm0, hpo0⟩
  subst hargs; simp only [List.cons.injEq, and_true] at hArgsO
  rcases hArgsO with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpRFp : vr + 5 ≤ fp := by have := hpRO.1; omega
  have hpMFp : vm + 5 ≤ fp := by have := hpMO.1; omega
  have hpOFp : vo + 5 ≤ fp := by have := hpOO.1; omega
  have hsbW : sb + 1 < 2 ^ cfg.W := lt_of_lt_of_le hsb (Nat.le_of_lt Nat.lt_two_pow_self)
  let E := diagProbeCEEnv w sb st rr vr vm vo
  let MF := MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 14 ms0
  rw [show (fun j : Fin 14 => ([w, sb, st, rr, vr, vm, vo] : List ℕ).getD j.1 0) =
      E 0 0 0 0 0 0 0 from by funext x; fin_cases x <;> rfl] at hf0
  let cmp := probeKey3Cmp w prr prm; let asc := if rr.testBit (sb + 1) then 0 else 1
  let isLow := if rr.testBit st then 0 else 1; let takeMin := if isLow = asc then 1 else 0
  let cmpLe := if cmp < 2 then 1 else 0; let chooseVr := if takeMin = cmpLe then 1 else 0
  let selPtr := chooseVr * vr + (1 - chooseVr) * vm
  have h01 : MiniStateOk lib (dgCall offKeyCmp 7 [.var 0, .var 4, .var 5]) cfg dataBits witBits
      (MF (E 0 0 0 0 0 0 0) vs cs 0) (MF (E cmp 0 0 0 0 0 0) vs cs 1004) 445 :=
    dgCallKeyCmp_ok hKeyCmp rfl rfl rfl hw hwW hpRFp hpMFp hpr0 hpm0 le_rfl
      (by dsimp only [diagProbeCompareExchangeBodyMem] at hs0Max; omega)
      (by funext x; fin_cases x <;> rfl)
  let eqUpto : ℕ → ℕ := diagEqUpto ms0.mem vo selPtr
  let chkExpr (t : ℕ) : MiniExpr 14 :=
    .bin .mul (.var 7) (.bin .eq (.load (.bin .add (.var 6) (.const t)))
      (.load (.bin .add (.var 13) (.const t))))
  let steps : List (Fin 14 × MiniExpr 14) := [ (8, .bin .sub (.const 1)
      (.bin .band (.bin .shr (.var 3) (.bin .add (.var 1) (.const 1))) (.const 1))),
    (9, .bin .sub (.const 1) (.bin .band (.bin .shr (.var 3) (.var 2)) (.const 1))),
    (10, .bin .eq (.var 9) (.var 8)), (11, .bin .lt (.var 7) (.const 2)),
    (12, .bin .eq (.var 10) (.var 11)), (13, .bin .add (.bin .mul (.var 12) (.var 4))
      (.bin .mul (.bin .sub (.const 1) (.var 12)) (.var 5))),
    (7, .const 1), (7, chkExpr 0), (7, chkExpr 1), (7, chkExpr 2), (7, chkExpr 3), (7, chkExpr 4)]
  have hBodyEq : diagProbeCompareExchangeBody offKeyCmp =
      seqMini (dgCall offKeyCmp (7 : Fin 14) [.var 0, .var 4, .var 5]) (seqMini (dgSets steps)
        (seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg)) := by
    change seqMini (dgCall offKeyCmp (7 : Fin 14) [.var 0, .var 4, .var 5])
      (dgSeqs ((steps.map fun p : Fin 14 × MiniExpr 14 =>
      dgSet p.1 p.2) ++ [seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg])) = _
    rw [dgSeqs_append _ _ (by dsimp only [steps]; exact List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _)]; rfl
  have hSets : MiniStateOk lib (dgSets steps) cfg dataBits witBits
      (MF (E cmp 0 0 0 0 0 0) vs cs 1004)
      (MF (E (eqUpto 5) asc isLow takeMin cmpLe chooseVr selPtr) vs cs 1472) 300 := by
    refine dgSetsPure_ok steps
      (by dsimp only [steps, chkExpr, dgSetsMem, MiniExpr.memCost]; decide)
      (by dsimp only [steps, chkExpr, dgSetsTime, MiniExpr.timeCost]; decide)
      (by dsimp only [diagProbeCompareExchangeBodyMem] at hs0Max
          dsimp only [steps, chkExpr, dgSetsMem, MiniExpr.memCost]; omega) (fun s hf => by
        have hlenS : s.mem.length ≤ cfg.maxMem := by
          have := hf.2.2; dsimp only [diagProbeCompareExchangeBodyMem] at hs0Max; omega
        have hpr := probeMemOk_below_fp hf.2.1 hpRFp hpr0
        have hpm := probeMemOk_below_fp hf.2.1 hpMFp hpm0
        have hpo := probeMemOk_below_fp hf.2.1 hpOFp hpo0
        have hvrW := cWm hlenS (by have := hpr.1; omega : vr < s.mem.length)
        have hvmW := cWm hlenS (by have := hpm.1; omega : vm < s.mem.length)
        have hc01 : chooseVr ≤ 1 := by dsimp only [chooseVr]; split_ifs <;> omega
        have hmul1 : chooseVr * vr < 2 ^ cfg.W := by
          rcases (by omega : chooseVr = 0 ∨ chooseVr = 1) with hc | hc <;> rw [hc]
          · simp
          · simpa using hvrW
        have hmul2 : (1 - chooseVr) * vm < 2 ^ cfg.W := by
          rcases (by omega : chooseVr = 0 ∨ chooseVr = 1) with hc | hc <;> rw [hc]
          · simpa using hvmW
          · simp
        have hsum : chooseVr * vr + (1 - chooseVr) * vm < 2 ^ cfg.W := by
          rcases (by omega : chooseVr = 0 ∨ chooseVr = 1) with hc | hc <;> rw [hc]
          · simpa using hvmW
          · simpa using hvrW
        have hselOk : ProbeMemOk cfg s.mem selPtr (if chooseVr = 1 then prr else prm) := by
          rcases (by omega : chooseVr = 0 ∨ chooseVr = 1) with hc | hc <;>
            simp [selPtr, hc, hpr, hpm]
        have hChk : ∀ t < 5, ∀ {rest envF}, (dgSetsSafe cfg witBits fp s.mem
              (E (eqUpto (t + 1)) asc isLow takeMin cmpLe chooseVr selPtr) rest ∧
             dgSetsEval cfg witBits s.mem
              (E (eqUpto (t + 1)) asc isLow takeMin cmpLe chooseVr selPtr) rest = envF) →
            dgSetsSafe cfg witBits fp s.mem
              (E (eqUpto t) asc isLow takeMin cmpLe chooseVr selPtr) ((7, chkExpr t) :: rest) ∧
            dgSetsEval cfg witBits s.mem
              (E (eqUpto t) asc isLow takeMin cmpLe chooseVr selPtr) ((7, chkExpr t) :: rest) =
              envF := by
          intro t ht rest envF hrest
          have hvoB : vo + t < s.mem.length := by have := hpo.1; omega
          have hselB : selPtr + t < s.mem.length := by have := hselOk.1; omega
          have hgvo := memFrame_below_fp_getD hf.2.1 (by have := hpo0.1; omega) (by omega)
            (hpo0.2.1 t ht)
          have hgsel : s.mem.getD (selPtr + t) 0 = ms0.mem.getD (selPtr + t) 0 := by
            rcases (by omega : chooseVr = 0 ∨ chooseVr = 1) with hc | hc
            · simpa [selPtr, hc] using memFrame_below_fp_getD hf.2.1 (by have := hpm0.1; omega)
                (by omega) (hpm0.2.1 t ht)
            · simpa [selPtr, hc] using memFrame_below_fp_getD hf.2.1 (by have := hpr0.1; omega)
                (by omega) (hpr0.2.1 t ht)
          have he1 : eqUpto t ≤ 1 := by
            have aux : ∀ n, diagEqUpto ms0.mem vo selPtr n ≤ 1 := fun n => by
              induction n with
              | zero => exact le_rfl
              | succ k ih => exact mul_le1 ih (by split_ifs <;> omega)
            exact aux t
          have he2 : (if s.mem.getD (vo + t) 0 = s.mem.getD (selPtr + t) 0 then 1 else 0) ≤ 1 :=
            by split_ifs <;> omega
          refine dgSets_cons_eq ⟨oMl, trivial, ⟨oEq,
              ⟨⟨oAd, trivial, cW (by omega), cWm hlenS hvoB⟩, hvoB,
                by change ¬ (fp ≤ vo + t ∧ vo + t < fp + 14); omega, hpo.2.1 t ht⟩,
              ⟨⟨oAd, trivial, cW (by omega), cWm hlenS hselB⟩, hselB,
                by
                  change ¬ (fp ≤ selPtr + t ∧ selPtr + t < fp + 14)
                  rcases (by omega : chooseVr = 0 ∨ chooseVr = 1) with hc | hc <;>
                    dsimp only [selPtr] <;> rw [hc] <;> omega, hselOk.2.1 t ht⟩, trivial⟩,
              lt_of_le_of_lt (by change eqUpto t * _ ≤ 1; exact Nat.mul_le_mul he1 he2)
                (cW (by decide))⟩
            (by funext x; fin_cases x <;> try rfl
                dsimp only [MiniExpr.eval, miniBinEval, E, diagProbeCEEnv, chkExpr,
                  eqUpto, diagEqUpto]
                simp only [hgvo, hgsel]; rfl) hrest
        dsimp only [steps]
        refine dgSets_cons_eq (env' := E cmp asc 0 0 0 0 0)
          (by exact ⟨oSb, cW (by decide), ⟨oBa,
            ⟨oSr, trivial, ⟨oAd, trivial, cW (by decide), hsbW⟩, trivial⟩,
            cW (by decide), trivial⟩, trivial⟩)
          (by funext x; fin_cases x <;> try rfl
              dsimp only [MiniExpr.eval, miniBinEval, E, diagProbeCEEnv, asc]
              rw [nat_shr_band_one]; split_ifs <;> rfl) ?_
        refine dgSets_cons_eq (env' := E cmp asc isLow 0 0 0 0)
          (by exact ⟨oSb, cW (by decide),
            ⟨oBa, ⟨oSr, trivial, trivial, trivial⟩, cW (by decide), trivial⟩, trivial⟩)
          (by funext x; fin_cases x <;> try rfl
              dsimp only [MiniExpr.eval, miniBinEval, E, diagProbeCEEnv, isLow]
              rw [nat_shr_band_one]; split_ifs <;> rfl) ?_
        refine dgSets_cons_eq (env' := E cmp asc isLow takeMin 0 0 0)
          (by exact ⟨oEq, trivial, trivial, trivial⟩) (by funext x; fin_cases x <;> rfl) ?_
        refine dgSets_cons_eq (env' := E cmp asc isLow takeMin cmpLe 0 0)
          (by exact ⟨oLt, trivial, cW (by decide), trivial⟩)
          (by funext x; fin_cases x <;> rfl) ?_
        refine dgSets_cons_eq (env' := E cmp asc isLow takeMin cmpLe chooseVr 0)
          (by exact ⟨oEq, trivial, trivial, trivial⟩) (by funext x; fin_cases x <;> rfl) ?_
        refine dgSets_cons_eq (env' := E cmp asc isLow takeMin cmpLe chooseVr selPtr)
          (by exact ⟨oAd, ⟨oMl, trivial, trivial, hmul1⟩,
            ⟨oMl, ⟨oSb, cW (by decide), trivial, trivial⟩, trivial, hmul2⟩, hsum⟩)
          (by funext x; fin_cases x <;> rfl) ?_
        apply dgSets_cons_eq (env' := E (eqUpto 0) asc isLow takeMin cmpLe chooseVr selPtr)
          (cW (by decide)) (by funext x; fin_cases x <;> rfl)
        apply hChk 0 (by decide); apply hChk 1 (by decide); apply hChk 2 (by decide)
        apply hChk 3 (by decide); apply hChk 4 (by decide); exact ⟨trivial, rfl⟩)
  have hEq5 : eqUpto 5 = if pro = probeCompareExchange w sb st rr prr prm then 1 else 0 := by
    have hCE : (if chooseVr = 1 then prr else prm) = probeCompareExchange w sb st rr prr prm := by
      dsimp only [probeCompareExchange, chooseVr, takeMin, cmpLe, isLow, asc, cmp]
      have hc2 := (probeKey3Cmp_spec w prr prm).2.2
      rcases Bool.eq_false_or_eq_true (rr.testBit (sb + 1)) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (rr.testBit st) with h2 | h2 <;>
        by_cases hK : probeKey3Cmp w prr prm < 2 <;> simp [h1, h2, hK, hc2.symm]
    have hEqSel : eqUpto 5 = 1 ↔ ∀ t, t < 5 →
        ms0.mem.getD (vo + t) 0 = ms0.mem.getD (selPtr + t) 0 := by
      change ((((1 * (if ms0.mem.getD (vo + 0) 0 = ms0.mem.getD (selPtr + 0) 0 then 1 else 0)) *
          (if ms0.mem.getD (vo + 1) 0 = ms0.mem.getD (selPtr + 1) 0 then 1 else 0)) *
          (if ms0.mem.getD (vo + 2) 0 = ms0.mem.getD (selPtr + 2) 0 then 1 else 0)) *
          (if ms0.mem.getD (vo + 3) 0 = ms0.mem.getD (selPtr + 3) 0 then 1 else 0)) *
          (if ms0.mem.getD (vo + 4) 0 = ms0.mem.getD (selPtr + 4) 0 then 1 else 0) = 1 ↔ _
      constructor
      · intro h; split_ifs at h with h0 h1 h2 h3 h4
        · intro t ht; rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with
            rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro h; rw [if_pos (h 0 (by decide)), if_pos (h 1 (by decide)), if_pos (h 2 (by decide)),
          if_pos (h 3 (by decide)), if_pos (h 4 (by decide))]
    have hBool : eqUpto 5 ≤ 1 := by
      have hm : ∀ k, diagEqUpto ms0.mem vo selPtr k ≤ 1 := fun k => by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact mul_le1 ih (by split_ifs <;> omega)
      exact hm 5
    have hSelEquiv : (∀ t, t < 5 → ms0.mem.getD (vo + t) 0 = ms0.mem.getD (selPtr + t) 0) ↔
        pro = probeCompareExchange w sb st rr prr prm := by
      rw [← hCE]
      rcases (by dsimp only [chooseVr]; split_ifs <;> omega : chooseVr = 0 ∨ chooseVr = 1) with
        hc | hc
      · simpa [selPtr, hc] using (probeEq_of_memOk hpo0 hpm0).symm
      · simpa [selPtr, hc] using (probeEq_of_memOk hpo0 hpr0).symm
    by_cases hres : pro = probeCompareExchange w sb st rr prr prm
    · rw [if_pos hres]; exact hEqSel.mpr (hSelEquiv.mpr hres)
    · rw [if_neg hres]; have hne : eqUpto 5 ≠ 1 := fun h1 => hres (hSelEquiv.mp (hEqSel.mp h1))
      omega
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 7 : MiniExpr 14).compile 0) freeFrameProg)
      cfg dataBits witBits (MF (E (eqUpto 5) asc isLow takeMin cmpLe chooseVr selPtr) vs cs 1472)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) ms0 s' ∧
        s'.mem.length ≤ ms0.mem.length + diagProbeCompareExchangeBodyMem ∧
        DiagProbeCompareExchangePost cfg ms0.mem [w, sb, st, rr, vr, vm, vo] res) 12 :=
    dgReturn_ok (lib := lib) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (K := 14) (s0 := ms0) (vs := vs) (cs := cs) (e := (.var 7 : MiniExpr 14))
      (args := [w, sb, st, rr, vr, vm, vo])
      (PostMem := fun m0 a _ res => DiagProbeCompareExchangePost cfg m0 a res)
      (Δ := 1472) (maxMemRet := 128) (maxT := 12) (fun _ h => h) hMutB (by decide) (by decide)
      (fun _ hf => by
        have := hf.2.2; dsimp only [diagProbeCompareExchangeBodyMem] at hs0Max
        dsimp only [MiniExpr.memCost]
        refine ⟨_, hf, trivial, by omega, fun s' _ =>
          ⟨w, sb, st, rr, vr, vm, vo, rfl, rfl, fun prr' prm' pro' h1 h2 h3 => ?_⟩⟩
        have e1 : prr' = prr := Option.some.inj (h1.2.2.symm.trans hpr0.2.2)
        have e2 : prm' = prm := Option.some.inj (h2.2.2.symm.trans hpm0.2.2)
        have e3 : pro' = pro := Option.some.inj (h3.2.2.symm.trans hpo0.2.2)
        subst e1; subst e2; subst e3; dsimp only [MiniExpr.eval, E, diagProbeCEEnv]; rw [hEq5])
  rw [hBodyEq] at hrel hlen hcont
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq h01 (miniStateOk_seq hSets hRet))) hext hc hrel hlen hpc hf0 hcont
/-! ### 5. `diagSortedMemStepOk` (`sortedMemStepOk`) -/
/-- `diagSortedMemStepOkCode`: args `[w, hasPrev, pPrevPtr, prevCur, pPtr, curVal]`.
Locals (`K = 14`): `0..5: args, 6: cmp, 7: eqRA, 8: prevVal, 9: keyStrict,
10: iw, 11: pv, 12: memOk, 13: res`. -/
def diagSortedMemStepOkBody (offKeyCmp : ℕ) : List MiniInstr :=
  dgSeqs [ dgCall offKeyCmp (6 : Fin 14) [.var 0, .var 2, .var 4],
    dgSet (7 : Fin 14) (.bin .mul (.bin .eq (.load (.var 2)) (.load (.var 4)))
      (.bin .eq (.load (.bin .add (.var 2) (.const 1))) (.load (.bin .add (.var 4) (.const 1))))),
    dgSet (8 : Fin 14) (.bin .mul (.bin .mul (.var 1) (.var 7)) (.var 3)),
    dgSet (9 : Fin 14) (.bin .add (.bin .sub (.const 1) (.var 1))
      (.bin .mul (.var 1) (.bin .eq (.var 6) (.const 0)))),
    dgSet (10 : Fin 14) (.load (.bin .add (.var 4) (.const 3))),
    dgSet (11 : Fin 14) (.load (.bin .add (.var 4) (.const 4))),
    dgSet (12 : Fin 14) (.bin .add (.bin .mul (.var 10) (.bin .eq (.var 5) (.var 11)))
      (.bin .mul (.bin .sub (.const 1) (.var 10))
        (.bin .mul (.bin .eq (.var 11) (.var 8)) (.bin .eq (.var 5) (.var 8))))),
    dgSet (13 : Fin 14) (.bin .mul (.var 9) (.var 12)),
    seqMini ((MiniExpr.var 13 : MiniExpr 14).compile 0) freeFrameProg]
def diagSortedMemStepOkCode (offKeyCmp : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 14) (diagSortedMemStepOkBody offKeyCmp)
def diagSortedMemStepBodyMem : ℕ := 1500
def diagSortedMemStepBodyTime : ℕ := 700
def diagSortedMemStepMem : ℕ := 14 + 4 + 14 * 6 + diagSortedMemStepBodyMem
def diagSortedMemStepTime : ℕ := 2 + 6 * 6 + diagSortedMemStepBodyTime
def diagSortedMemStepEnv (w hp pp pc p cv x6 x7 x8 x9 x10 x11 x12 x13 : ℕ) : Fin 14 → ℕ
  | ⟨0, _⟩ => w | ⟨1, _⟩ => hp | ⟨2, _⟩ => pp | ⟨3, _⟩ => pc
  | ⟨4, _⟩ => p | ⟨5, _⟩ => cv | ⟨6, _⟩ => x6 | ⟨7, _⟩ => x7
  | ⟨8, _⟩ => x8 | ⟨9, _⟩ => x9 | ⟨10, _⟩ => x10 | ⟨11, _⟩ => x11 | ⟨12, _⟩ => x12 | ⟨13, _⟩ => x13
def DiagSortedMemStepPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ w hasPrev pPrevPtr prevCur pPtr curVal prPrev pr,
    args = [w, hasPrev, pPrevPtr, prevCur, pPtr, curVal] ∧
    1 ≤ w ∧ w < cfg.W ∧ hasPrev < 2 ∧ prevCur < 2 ^ cfg.W ∧ curVal < 2 ^ cfg.W ∧
    ProbeMemOk cfg m0 pPrevPtr prPrev ∧ ProbeMemOk cfg m0 pPtr pr
def DiagSortedMemStepPost (cfg : MiniCfg) (m0 args res : List ℕ) : Prop :=
  ∃ w hasPrev pPrevPtr prevCur pPtr curVal,
    args = [w, hasPrev, pPrevPtr, prevCur, pPtr, curVal] ∧ res.length = 1 ∧
    (∀ prPrev pr, ProbeMemOk cfg m0 pPrevPtr prPrev → ProbeMemOk cfg m0 pPtr pr →
      res = [if sortedMemStepOk w (hasPrev == 1) prPrev prevCur pr curVal then 1 else 0])
theorem diagSortedMemStepOk_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {offKeyCmp : ℕ}
    (hKeyCmp : MiniSubSpec diagProbeKeyCmpCode lib offKeyCmp cfg dataBits witBits
      (fun m0 a => DiagProbeKeyCmpPre cfg m0 a)
      (fun m0 a _ res => DiagProbeKeyCmpPostCfg cfg m0 a res)
      (fun _ => diagProbeKeyCmpMem) (fun _ => diagProbeKeyCmpTime)) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (diagSortedMemStepOkCode offKeyCmp) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagSortedMemStepPre cfg s.mem args ∧
          s.mem.length + diagSortedMemStepMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagSortedMemStepMem ∧ s'.mem.length + 4 ≤ cfg.maxMem ∧
          DiagSortedMemStepPost cfg s.mem args res)
        (fun _ => diagSortedMemStepTime) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagSortedMemStepPre cfg m0 a)
    (PostMem := fun m0 a _ res => DiagSortedMemStepPost cfg m0 a res)
    (fun _ a ⟨_, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ hfr ⟨w, hp, pp, pc, p, cv, pr1, pr2, ha, hw, hwW, hhp, hpc, hcv, hp1, hp2⟩ =>
      ⟨w, hp, pp, pc, p, cv, pr1, pr2, ha, hw, hwW, hhp, hpc, hcv,
        probeMemOk_frameFalse hfr hp1, probeMemOk_frameFalse hfr hp2⟩)
    (fun _ m0 _ a res hf0 _ _ ⟨w, hp, pp, pc, p, cv, ha, hl, hfn⟩ =>
      ⟨w, hp, pp, pc, p, cv, ha, hl, fun pr1 pr2 hp1 hp2 =>
        hfn pr1 pr2 (probeMemOk_frameFalse hf0 hp1) (probeMemOk_frameFalse hf0 hp2)⟩)
    (fun _ => diagSortedMemStepBodyMem) (fun _ => diagSortedMemStepBodyTime)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms0 b rem hc hrel hlen hpc
    ⟨hmEq, hf0, ⟨orig, _, _, ⟨_, _, ppO, _, pO, _, _, _, hArgsO, _, _, _, _, _, hp1O, hp2O⟩⟩,
      hpre, hs0Max⟩ hcont
  subst hmEq
  rcases hpre with ⟨w, hp, pp, pc, p, cv, pr1, pr2, hargs, hw, hwW, hhp, hpcW, hcvW, hp10, hp20⟩
  subst hargs; simp only [List.cons.injEq, and_true] at hArgsO
  rcases hArgsO with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hp1Fp : pp + 5 ≤ fp := by have := hp1O.1; omega
  have hp2Fp : p + 5 ≤ fp := by have := hp2O.1; omega
  let E := diagSortedMemStepEnv w hp pp pc p cv
  let MF := MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 14 ms0
  rw [show (fun j : Fin 14 => ([w, hp, pp, pc, p, cv] : List ℕ).getD j.1 0) =
      E 0 0 0 0 0 0 0 0 from by funext x; fin_cases x <;> rfl] at hf0
  have hw1 := (decodeProbeTuple_iff_vec (fun o => ms0.mem.getD (pp + o) 0) 0).2 pr1 hp10.2.2
  have hw2 := (decodeProbeTuple_iff_vec (fun o => ms0.mem.getD (p + o) 0) 0).2 pr2 hp20.2.2
  let cmp := probeKey3Cmp w pr1 pr2
  let eqRA := if pr1.reg = pr2.reg ∧ pr1.addr = pr2.addr then 1 else 0
  let prevVal := (hp * eqRA) * pc; let keyStrict := (1 - hp) + hp * (if cmp = 0 then 1 else 0)
  let iw := if pr2.isWrite then 1 else 0; let pv := pr2.val
  let memOk := iw * (if cv = pv then 1 else 0) +
    (1 - iw) * ((if pv = prevVal then 1 else 0) * (if cv = prevVal then 1 else 0))
  let resV := keyStrict * memOk
  have h01 : MiniStateOk lib (dgCall offKeyCmp 6 [.var 0, .var 2, .var 4]) cfg dataBits witBits
      (MF (E 0 0 0 0 0 0 0 0) vs cs 0) (MF (E cmp 0 0 0 0 0 0 0) vs cs 1004) 445 :=
    dgCallKeyCmp_ok hKeyCmp rfl rfl rfl hw hwW hp1Fp hp2Fp hp10 hp20 le_rfl
      (by dsimp only [diagSortedMemStepBodyMem] at hs0Max; omega)
      (by funext x; fin_cases x <;> rfl)
  let steps : List (Fin 14 × MiniExpr 14) := [
    (7, .bin .mul (.bin .eq (.load (.var 2)) (.load (.var 4)))
      (.bin .eq (.load (.bin .add (.var 2) (.const 1))) (.load (.bin .add (.var 4) (.const 1))))),
    (8, .bin .mul (.bin .mul (.var 1) (.var 7)) (.var 3)),
    (9, .bin .add (.bin .sub (.const 1) (.var 1))
      (.bin .mul (.var 1) (.bin .eq (.var 6) (.const 0)))),
    (10, .load (.bin .add (.var 4) (.const 3))), (11, .load (.bin .add (.var 4) (.const 4))),
    (12, .bin .add (.bin .mul (.var 10) (.bin .eq (.var 5) (.var 11)))
      (.bin .mul (.bin .sub (.const 1) (.var 10))
        (.bin .mul (.bin .eq (.var 11) (.var 8)) (.bin .eq (.var 5) (.var 8))))),
    (13, .bin .mul (.var 9) (.var 12))]
  have hSets : MiniStateOk lib (dgSets steps) cfg dataBits witBits
      (MF (E cmp 0 0 0 0 0 0 0) vs cs 1004)
      (MF (E cmp eqRA prevVal keyStrict iw pv memOk resV) vs cs 1320) 160 :=
    dgSetsPure_ok steps (by dsimp only [steps, dgSetsMem, MiniExpr.memCost]; decide)
      (by dsimp only [steps, dgSetsTime, MiniExpr.timeCost]; decide)
      (by dsimp only [diagSortedMemStepBodyMem] at hs0Max
          dsimp only [steps, dgSetsMem, MiniExpr.memCost]; omega) (fun s hf => by
        have hlenS : s.mem.length ≤ cfg.maxMem := by
          have := hf.2.2; dsimp only [diagSortedMemStepBodyMem] at hs0Max; omega
        have hp1 := probeMemOk_below_fp hf.2.1 hp1Fp hp10
        have hp2 := probeMemOk_below_fp hf.2.1 hp2Fp hp20
        have hp1B0 : pp < s.mem.length := by have := hp1.1; omega
        have hp2B0 : p < s.mem.length := by have := hp2.1; omega
        have hp1B1 : pp + 1 < s.mem.length := by have := hp1.1; omega
        have hp2B1 : p + 1 < s.mem.length := by have := hp2.1; omega
        have hp2B3 : p + 3 < s.mem.length := by have := hp2.1; omega
        have hp2B4 : p + 4 < s.mem.length := by have := hp2.1; omega
        have heq01 : eqRA ≤ 1 := by dsimp only [eqRA]; split_ifs <;> omega
        have hiw01 : iw ≤ 1 := by dsimp only [iw]; split_ifs <;> omega
        have hks01 : keyStrict ≤ 1 := by
          dsimp only [keyStrict]; have : hp ≤ 1 := by omega
          split_ifs <;> omega
        have hmo01 : memOk ≤ 1 := by
          dsimp only [memOk]
          rcases (by omega : iw = 0 ∨ iw = 1) with hiw | hiw <;> rw [hiw] <;> split_ifs <;> omega
        have hmul1 : hp * eqRA ≤ 1 := mul_le1 (by omega) heq01
        have hmul2 : hp * (if cmp = 0 then 1 else 0) ≤ 1 :=
          mul_le1 (by omega) (by split_ifs <;> omega)
        have hA : iw * (if cv = pv then 1 else 0) ≤ 1 :=
          mul_le1 hiw01 (by split_ifs <;> omega)
        have hB0 : (if pv = prevVal then 1 else 0) * (if cv = prevVal then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        have hB : (1 - iw) *
            ((if pv = prevVal then 1 else 0) * (if cv = prevVal then 1 else 0)) ≤ 1 :=
          mul_le1 (by omega) hB0
        dsimp only [steps]
        refine dgSets_cons_eq (env' := E cmp eqRA 0 0 0 0 0 0)
          (by exact ⟨oMl, ⟨oEq, ⟨trivial, hp1B0,
                by change ¬ (fp ≤ pp ∧ pp < fp + 14); omega, hp1.2.1 0 (by decide)⟩,
              ⟨trivial, hp2B0,
                by change ¬ (fp ≤ p ∧ p < fp + 14); omega, hp2.2.1 0 (by decide)⟩, trivial⟩,
            ⟨oEq, ⟨⟨oAd, trivial, cW (by decide), cWm hlenS hp1B1⟩, hp1B1,
                by change ¬ (fp ≤ pp + 1 ∧ pp + 1 < fp + 14); omega, hp1.2.1 1 (by decide)⟩,
              ⟨⟨oAd, trivial, cW (by decide), cWm hlenS hp2B1⟩, hp2B1,
                by change ¬ (fp ≤ p + 1 ∧ p + 1 < fp + 14); omega, hp2.2.1 1 (by decide)⟩, trivial⟩,
            by change (if _ then 1 else 0) * (if _ then 1 else 0) < 2 ^ cfg.W
               split_ifs <;> first | exact cW1 | exact cW0⟩)
          (by funext x; fin_cases x <;> try rfl
              change (if s.mem.getD pp 0 = s.mem.getD p 0 then 1 else 0) *
                (if s.mem.getD (pp + 1) 0 = s.mem.getD (p + 1) 0 then 1 else 0) = eqRA
              dsimp only [eqRA]
              have g10 : s.mem.getD pp 0 = ms0.mem.getD pp 0 := by
                simpa only [Nat.add_zero] using memFrame_below_fp_getD hf.2.1
                  (by have := hp10.1; omega) (by omega) (hp10.2.1 0 (by decide))
              have g20 : s.mem.getD p 0 = ms0.mem.getD p 0 := by
                simpa only [Nat.add_zero] using memFrame_below_fp_getD hf.2.1
                  (by have := hp20.1; omega) (by omega) (hp20.2.1 0 (by decide))
              rw [g10, g20,
                memFrame_below_fp_getD hf.2.1 (by have := hp10.1; omega) (by omega)
                  (hp10.2.1 1 (by decide)),
                memFrame_below_fp_getD hf.2.1 (by have := hp20.1; omega) (by omega)
                  (hp20.2.1 1 (by decide))]
              have hrEq : ms0.mem.getD pp 0 = ms0.mem.getD p 0 ↔ pr1.reg = pr2.reg := by
                have h1 := hw1.1; have h2 := hw2.1; rw [Nat.add_zero] at h1 h2
                rw [← h1, ← h2]; cases pr1.reg <;> cases pr2.reg <;> simp [memRegionRank]
              have haEq : ms0.mem.getD (pp + 1) 0 = ms0.mem.getD (p + 1) 0 ↔
                  pr1.addr = pr2.addr := by rw [← hw1.2.1, ← hw2.2.1]
              simp only [hrEq, haEq]
              by_cases h1 : pr1.reg = pr2.reg <;> by_cases h2 : pr1.addr = pr2.addr <;>
                simp [h1, h2]) ?_
        refine dgSets_cons_eq (env' := E cmp eqRA prevVal 0 0 0 0 0)
          (by exact ⟨oMl, ⟨oMl, trivial, trivial, lt_of_le_of_lt hmul1 cW1⟩,
            trivial, lt_of_le_of_lt (mul_le_of_le_one_left (Nat.zero_le _) hmul1) hpcW⟩)
          (by funext x; fin_cases x <;> rfl) ?_
        refine dgSets_cons_eq (env' := E cmp eqRA prevVal keyStrict 0 0 0 0)
          (by exact ⟨oAd, ⟨oSb, cW1, trivial, trivial⟩,
            ⟨oMl, trivial, ⟨oEq, trivial, cW0, trivial⟩, lt_of_le_of_lt hmul2 cW1⟩,
            lt_of_le_of_lt (by omega : (1 - hp) + hp * (if cmp = 0 then 1 else 0) ≤ 2)
              (cW (k := 2) (by decide))⟩) (by funext x; fin_cases x <;> rfl) ?_
        refine dgSets_cons_eq (env' := E cmp eqRA prevVal keyStrict iw 0 0 0)
          (by exact ⟨⟨oAd, trivial, cW (by decide), cWm hlenS hp2B3⟩,
            hp2B3, by change ¬ (fp ≤ p + 3 ∧ p + 3 < fp + 14); omega, hp2.2.1 3 (by decide)⟩)
          (by funext x; fin_cases x <;> try rfl
              dsimp only [MiniExpr.eval, miniBinEval, E, diagSortedMemStepEnv, iw]
              change s.mem.getD (p + 3) 0 = _
              rw [memFrame_below_fp_getD hf.2.1 (by have := hp20.1; omega)
                (by omega) (hp20.2.1 3 (by decide))]
              exact hw2.2.2.2.1.symm) ?_
        refine dgSets_cons_eq (env' := E cmp eqRA prevVal keyStrict iw pv 0 0)
          (by exact ⟨⟨oAd, trivial, cW (by decide), cWm hlenS hp2B4⟩,
            hp2B4, by change ¬ (fp ≤ p + 4 ∧ p + 4 < fp + 14); omega, hp2.2.1 4 (by decide)⟩)
          (by funext x; fin_cases x <;> try rfl
              dsimp only [MiniExpr.eval, miniBinEval, E, diagSortedMemStepEnv, pv]
              change s.mem.getD (p + 4) 0 = _
              rw [memFrame_below_fp_getD hf.2.1 (by have := hp20.1; omega)
                (by omega) (hp20.2.1 4 (by decide))]
              exact hw2.2.2.2.2.symm) ?_
        refine dgSets_cons_eq (env' := E cmp eqRA prevVal keyStrict iw pv memOk 0)
          (by exact ⟨oAd, ⟨oMl, trivial, ⟨oEq, trivial, trivial, trivial⟩,
              lt_of_le_of_lt hA cW1⟩, ⟨oMl, ⟨oSb, cW1, trivial, trivial⟩,
              ⟨oMl, ⟨oEq, trivial, trivial, trivial⟩, ⟨oEq, trivial, trivial, trivial⟩,
                lt_of_le_of_lt hB0 cW1⟩, lt_of_le_of_lt hB cW1⟩,
            lt_of_le_of_lt (by omega : iw * (if cv = pv then 1 else 0) + (1 - iw) *
              ((if pv = prevVal then 1 else 0) * (if cv = prevVal then 1 else 0)) ≤ 2)
              (cW (k := 2) (by decide))⟩) (by funext x; fin_cases x <;> rfl) ?_
        exact dgSets_cons_eq (env' := E cmp eqRA prevVal keyStrict iw pv memOk resV)
          (by exact ⟨oMl, trivial, trivial, lt_of_le_of_lt (mul_le1 hks01 hmo01) cW1⟩)
          (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩)
  have hResEq : resV = if sortedMemStepOk w (hp == 1) pr1 pc pr2 cv then 1 else 0 := by
    dsimp only [sortedMemStepOk, resV, keyStrict, memOk, iw, pv, prevVal, eqRA, cmp]
    have hlt := (probeKey3Cmp_spec w pr1 pr2).1
    rcases (by omega : hp = 0 ∨ hp = 1) with rfl | rfl
    · by_cases hiw : pr2.isWrite = true
      · by_cases h1 : cv = pr2.val <;> simp [hiw, h1]
      · by_cases h1 : pr2.val = 0 <;> by_cases h2 : cv = 0 <;> simp [hiw, h1, h2]
    · by_cases hcmp : probeKey3Cmp w pr1 pr2 = 0
      · by_cases hiw : pr2.isWrite = true
        · by_cases h1 : cv = pr2.val <;> simp [hcmp, hlt.mp hcmp, hiw, h1]
        · by_cases hreg : pr1.reg = pr2.reg ∧ pr1.addr = pr2.addr
          · by_cases h1 : pr2.val = pc <;> by_cases h2 : cv = pc <;>
              simp [hcmp, hlt.mp hcmp, hiw, hreg, h1, h2]
          · by_cases h1 : pr2.val = 0 <;> by_cases h2 : cv = 0 <;>
              simp [hcmp, hlt.mp hcmp, hiw, hreg, h1, h2]
      · simp [hcmp, mt hlt.mpr hcmp]
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 13 : MiniExpr 14).compile 0) freeFrameProg)
      cfg dataBits witBits (MF (E cmp eqRA prevVal keyStrict iw pv memOk resV) vs cs 1320)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) ms0 s' ∧
        s'.mem.length ≤ ms0.mem.length + diagSortedMemStepBodyMem ∧
        DiagSortedMemStepPost cfg ms0.mem [w, hp, pp, pc, p, cv] res) 12 :=
    dgReturn_ok (lib := lib) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (K := 14) (s0 := ms0) (vs := vs) (cs := cs) (e := (.var 13 : MiniExpr 14))
      (args := [w, hp, pp, pc, p, cv])
      (PostMem := fun m0 a _ res => DiagSortedMemStepPost cfg m0 a res)
      (Δ := 1320) (maxMemRet := 180) (maxT := 12) (fun _ h => h) hMutB (by decide) (by decide)
      (fun _ hf => by
        have := hf.2.2; dsimp only [diagSortedMemStepBodyMem] at hs0Max
        dsimp only [MiniExpr.memCost]
        refine ⟨_, hf, trivial, by omega, fun s' _ =>
          ⟨w, hp, pp, pc, p, cv, rfl, rfl, fun pr1' pr2' h1 h2 => ?_⟩⟩
        have e1 : pr1' = pr1 := Option.some.inj (h1.2.2.symm.trans hp10.2.2)
        have e2 : pr2' = pr2 := Option.some.inj (h2.2.2.symm.trans hp20.2.2)
        subst e1; subst e2; dsimp only [MiniExpr.eval, E, diagSortedMemStepEnv]; rw [hResEq])
  have hBodyEq : diagSortedMemStepOkBody offKeyCmp = dgSeqs [
      dgCall offKeyCmp (6 : Fin 14) [.var 0, .var 2, .var 4], dgSets steps,
      seqMini ((MiniExpr.var 13 : MiniExpr 14).compile 0) freeFrameProg] := by
    dsimp only [diagSortedMemStepOkBody]
    change seqMini (dgCall offKeyCmp (6 : Fin 14) [.var 0, .var 2, .var 4])
      (dgSeqs ((steps.map fun p => dgSet p.1 p.2) ++
        [seqMini ((MiniExpr.var 13 : MiniExpr 14).compile 0) freeFrameProg])) = _
    rw [dgSeqs_append _ _ (by dsimp only [steps]; exact List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _)]; rfl
  rw [hBodyEq] at hrel hlen hcont
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq h01 (miniStateOk_seq hSets hRet))) hext hc hrel hlen hpc hf0 hcont
/-! ### 6. `diagDecodeRAMStateVec` (`(decodeRAMStateVec vec).isSome`) -/
theorem decRAM_congr {f g : ℕ → ℕ} (hfg : ∀ o, o < 25 → f o = g o) :
    decodeRAMStateVec f = decodeRAMStateVec g := by
  dsimp only [decodeRAMStateVec]
  simp only [hfg 17 (by decide), hfg 23 (by decide), hfg 24 (by decide),
    hfg 16 (by decide), hfg 18 (by decide),
    show (fun r : Fin 16 => f r.val) = (fun r => g r.val) from funext fun r =>
      hfg r.val (by omega),
    show (fun b : Fin 5 => f (18 + b.val)) = (fun b => g (18 + b.val)) from funext fun b =>
      hfg (18 + b.val) (by omega),
    show ((List.finRange 16).all fun r => decide (f r.val = 0)) =
      ((List.finRange 16).all fun r => decide (g r.val = 0)) from by
        congr 1; funext r; simp [hfg r.val (by omega)],
    show ((List.finRange 5).all fun b => decide (f (18 + b.val) = 0)) =
      ((List.finRange 5).all fun b => decide (g (18 + b.val) = 0)) from by
        congr 1; funext b; simp [hfg (18 + b.val) (by omega)], show ((List.finRange 5).all fun b =>
        if g 17 ≤ b.val then decide (f (18 + b.val) = 0) else true) =
      ((List.finRange 5).all fun b =>
        if g 17 ≤ b.val then decide (g (18 + b.val) = 0) else true) from by
        congr 1; funext b; split_ifs
        · simp [hfg (18 + b.val) (by omega)]
        · rfl
  ]
/-- `diagDecodeRAMStateVecCode`: args `[vPtr]`.
Locals (`K = 10`): `0: vPtr, 1: idx, 2: zeroRegs, 3: ph, 4: pad, 5: ch,
6: bufZero, 7: zeroBuf, 8: tmp, 9: res`. -/
def diagDecodeRAMStateVecBody : List MiniInstr :=
  let init1 := dgSeqs [dgSet (1 : Fin 10) (.const 0), dgSet (2 : Fin 10) (.const 1)]
  let cond1 : MiniExpr 10 := .bin .lt (.var 1) (.const 16)
  let body1 := dgSeqs [
    dgSet (2 : Fin 10) (.bin .mul (.var 2) (.bin .eq (.load
      (.bin .add (.var 0) (.var 1))) (.const 0))),
    dgSet (1 : Fin 10) (.bin .add (.var 1) (.const 1))]
  let lp1 := whileMini (cond1.compile 0) body1
  let mid := dgSeqs [ dgSet (3 : Fin 10) (.load (.bin .add (.var 0) (.const 17))),
    dgSet (4 : Fin 10) (.load (.bin .add (.var 0) (.const 23))),
    dgSet (5 : Fin 10) (.load (.bin .add (.var 0) (.const 24))),
    dgSet (1 : Fin 10) (.const 0), dgSet (6 : Fin 10) (.const 1), dgSet (7 : Fin 10) (.const 1)]
  let cond2 : MiniExpr 10 := .bin .lt (.var 1) (.const 5)
  let body2 := dgSeqs [ dgSet (7 : Fin 10) (.bin .mul (.var 7)
      (.bin .eq (.load (.bin .add (.bin .add (.var 0) (.const 18)) (.var 1))) (.const 0))),
    dgSet (8 : Fin 10) (.bin .sub (.const 1) (.bin .lt (.var 1) (.var 3))),
      dgSet (6 : Fin 10) (.bin .mul (.var 6)
      (.bin .add (.bin .sub (.const 1) (.var 8)) (.bin .mul (.var 8)
          (.bin .eq (.load (.bin .add (.bin .add (.var 0) (.const 18)) (.var 1))) (.const 0))))),
    dgSet (1 : Fin 10) (.bin .add (.var 1) (.const 1))]
  let lp2 := whileMini (cond2.compile 0) body2
  let tail := dgSeqs [ dgSet (8 : Fin 10) (.bin .mul (.bin .lt (.var 3) (.const 6))
      (.bin .mul (.bin .lt (.var 4) (.const 2)) (.bin .lt (.var 5) (.const 2)))),
    dgSet (9 : Fin 10) (.bin .mul (.var 2) (.bin .mul (.var 7)
      (.bin .mul (.bin .eq (.load (.bin .add (.var 0) (.const 16))) (.const 0))
        (.bin .mul (.bin .eq (.var 3) (.const 0)) (.bin .eq (.var 5) (.const 0)))))),
    dgSet (1 : Fin 10) (.load (.bin .add (.var 0) (.const 18))),
    dgSet (7 : Fin 10) (.bin .add (.bin .sub (.const 1) (.bin .eq (.var 5) (.const 1)))
      (.bin .mul (.bin .eq (.var 5) (.const 1))
        (.bin .mul (.bin .eq (.var 3) (.const 5)) (.bin .eq (.var 1) (.const 14))))),
    dgSet (6 : Fin 10) (.bin .mul (.var 6) (.var 7)), dgSet (9 : Fin 10) (.bin .mul (.var 8)
      (.bin .add (.bin .mul (.bin .eq (.var 4) (.const 1)) (.var 9))
        (.bin .mul (.bin .sub (.const 1) (.bin .eq (.var 4) (.const 1))) (.var 6)))),
    seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg]
  dgSeqs [init1, lp1, mid, lp2, tail]
def diagDecodeRAMStateVecCode : List MiniInstr :=
  seqMini (allocFrameProg 1 10) diagDecodeRAMStateVecBody
def diagDecodeRAMStateBodyMem : ℕ := 3200
def diagDecodeRAMStateBodyTime : ℕ := 1900
def diagDecodeRAMStateMem : ℕ := 10 + 4 + 14 * 1 + diagDecodeRAMStateBodyMem
def diagDecodeRAMStateTime : ℕ := 2 + 6 * 1 + diagDecodeRAMStateBodyTime
def diagDecodeRAMStateEnv (vp idx zr ph pad ch bz zb tmp res : ℕ) : Fin 10 → ℕ
  | ⟨0, _⟩ => vp | ⟨1, _⟩ => idx | ⟨2, _⟩ => zr | ⟨3, _⟩ => ph | ⟨4, _⟩ => pad
  | ⟨5, _⟩ => ch | ⟨6, _⟩ => bz | ⟨7, _⟩ => zb | ⟨8, _⟩ => tmp | ⟨9, _⟩ => res
def DiagDecodeRAMStatePre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ vPtr, args = [vPtr] ∧ vPtr + 25 ≤ m0.length ∧ (∀ t, t < 25 → vPtr + t ≠ cfg.M)
def DiagDecodeRAMStatePost (m0 args res : List ℕ) : Prop :=
  ∃ vPtr, args = [vPtr] ∧
    res = [if (decodeRAMStateVec (fun o => m0.getD (vPtr + o) 0)).isSome then 1 else 0]
private def diagZbFn (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1 | k + 1 => diagZbFn v k * (if v (18 + k) = 0 then 1 else 0)
private def diagBzFn (v : ℕ → ℕ) (ph : ℕ) : ℕ → ℕ
  | 0 => 1 | k + 1 => diagBzFn v ph k * (if ph ≤ k then (if v (18 + k) = 0 then 1 else 0) else 1)
private theorem fin10_ext {f g : Fin 10 → ℕ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4)
    (h5 : f 5 = g 5) (h6 : f 6 = g 6) (h7 : f 7 = g 7) (h8 : f 8 = g 8) (h9 : f 9 = g 9) :
    f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
  | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7 | 8, _ => exact h8 | 9, _ => exact h9
open Classical in
theorem diagDecodeRAMStateVec_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} : ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib diagDecodeRAMStateVecCode cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagDecodeRAMStatePre cfg s.mem args ∧
          s.mem.length + diagDecodeRAMStateMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagDecodeRAMStateMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagDecodeRAMStatePost s.mem args res)
        (fun _ => diagDecodeRAMStateTime) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagDecodeRAMStatePre cfg m0 a)
    (PostMem := fun m0 a _ res => DiagDecodeRAMStatePost m0 a res)
    (fun _ a ⟨vp, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ hfr ⟨vp, ha, hl, hne⟩ => ⟨vp, ha, le_trans hl hfr.1, hne⟩)
    (fun orig m0 _ a res h0 _ ⟨vp', ha', hl', hne'⟩ ⟨vp, ha, hr⟩ => by
      subst ha; injection ha' with e; subst e
      have h25 : ∀ o, o < 25 → m0.mem.getD (vp + o) 0 = orig.mem.getD (vp + o) 0 := fun o ho =>
        memFrame_getD h0 (by omega) (fun h => h) (hne' o ho)
      have hd : decodeRAMStateVec (fun o => m0.mem.getD (vp + o) 0) =
          decodeRAMStateVec (fun o => orig.mem.getD (vp + o) 0) := decRAM_congr h25
      rw [hd] at hr; exact ⟨vp, rfl, hr⟩)
    (fun _ => diagDecodeRAMStateBodyMem) (fun _ => diagDecodeRAMStateBodyTime)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms0 b rem hc hrel hlen hpc
    ⟨hmEq, hf0, ⟨orig, hOrigLen, _, ⟨vpO, hArgsO, hpLenO, _⟩⟩, ⟨vp, hargs, hpLen, hpNe⟩, hs0Max⟩
    hcont
  subst hmEq; subst hargs; injection hArgsO with hvpEq _; subst vpO
  have hpFp : vp + 25 ≤ fp := (by omega); let E := diagDecodeRAMStateEnv vp
  let Mf := MF cfg dataBits witBits Mut fp 10 ms0; let Mk := Mk lib cfg dataBits witBits
  rw [show (fun j : Fin 10 => ([vp] : List ℕ).getD j.1 0) = E 0 0 0 0 0 0 0 0 0 from by
    funext x; fin_cases x <;> rfl] at hf0
  let v := fun o => ms0.mem.getD (vp + o) 0; let ph := v 17; let pad := v 23; let ch := v 24
  let zrVal := if ∀ t, t < 16 → v t = 0 then 1 else 0
  have hzr01 : zrVal ≤ 1 := by dsimp only [zrVal]; split_ifs <;> omega
  let zbFn : ℕ → ℕ := diagZbFn v
  have hzb01 : ∀ k, zbFn k ≤ 1 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ _ ih => exact mul_le1 ih (by split_ifs <;> omega)
  let bzFn : ℕ → ℕ := diagBzFn v ph
  have hbz01 : ∀ k, bzFn k ≤ 1 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ _ ih => exact mul_le1 ih (by split_ifs <;> omega)
  have hInit1 : Mk (dgSeqs [dgSet (1 : Fin 10) (.const 0), dgSet (2 : Fin 10) (.const 1)])
      (Mf (E 0 0 0 0 0 0 0 0 0) vs cs 0) (Mf (E 0 1 0 0 0 0 0 0 0) vs cs 28) 16 :=
    dgSetsPure_ok [(1, .const 0), (2, .const 1)]
      (by dsimp only [dgSetsMem, MiniExpr.memCost]; decide)
      (by dsimp only [dgSetsTime, MiniExpr.timeCost]; decide)
      (by dsimp only [diagDecodeRAMStateBodyMem] at hs0Max
          dsimp only [dgSetsMem, MiniExpr.memCost]; omega)
      (fun _ _ => dgS0 (by funext x; fin_cases x <;> rfl)
        (dgS1 (by funext x; fin_cases x <;> rfl) dgS_nil))
  let lp1Prog := whileMini ((MiniExpr.bin .lt (.var (1 : Fin 10)) (.const 16)).compile 0) (dgSeqs [
    dgSet (2 : Fin 10) (.bin .mul (.var 2) (.bin .eq (.load (.bin .add (.var 0) (.var 1)))
      (.const 0))), dgSet (1 : Fin 10) (.bin .add (.var 1) (.const 1))])
  have hLp1 : Mk lp1Prog (Mf (E 0 1 0 0 0 0 0 0 0) vs cs 28)
      (Mf (E 16 zrVal 0 0 0 0 0 0 0) vs cs 1352) 850 := by
    let P1 : List ℕ → (Fin 10 → ℕ) → Prop := fun m env0 =>
      env0 = E 0 1 0 0 0 0 0 0 0 ∧ ms0.mem.length ≤ m.length ∧
      (∀ o < 25, m.getD (vp + o) 0 = ms0.mem.getD (vp + o) 0)
    intro code
    refine miniStateOk_mono
      (fun _ hf => ⟨E 0 1 0 0 0 0 0 0 0, ⟨rfl, hf.2.1.1, fun o ho =>
        memFrame_below_fp_getD hf.2.1 (by omega) (by omega) (hpNe o ho)⟩, rfl,
        by change 1 < 2; decide, hf⟩)
      (fun _ ⟨_, env1, ⟨henv0, _, _⟩, hro, hi, hok, hmf⟩ => by
        rw [show env1 = E 16 zrVal 0 0 0 0 0 0 0 from by
          funext x; fin_cases x
          · exact (hro 0 (by decide) (by decide)).trans (by rw [henv0]; rfl)
          · exact hi
          · change env1 2 = E 16 zrVal 0 0 0 0 0 0 0 2
            rw [hok, henv0]; dsimp only [E, diagDecodeRAMStateEnv, zrVal]; simp
          all_goals exact (hro _ (by decide) (by decide)).trans (by rw [henv0]; rfl)] at hmf
        exact hmf) le_rfl
      (dgProdLoopConst_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 10) (s0 := ms0) (vs := vs) (cs := cs)
        (predE := .bin .eq (.load (.bin .add (.var 0) (.var 1))) (.const 0))
        (by decide : (2 : Fin 10) ≠ 1) (P := P1) (test := fun _ _ t => v t = 0)
        (startVal := 0) (limVal := 16) (baseΔ := 28) (iterΔ := 82) (stepTime := 38)
        (maxIter := 16) (maxTotalTime := 850) (Nat.zero_le _) le_rfl (cW (by decide))
        (by dsimp only [MiniExpr.memCost]; decide) (by dsimp only [MiniExpr.timeCost]; decide)
        (by decide) (by dsimp only [diagDecodeRAMStateBodyMem] at hs0Max; omega)
        (fun _ _ _ ⟨he0, hml, hpr⟩ hfr => ⟨he0, le_trans hml hfr.1, fun o ho => by
          rw [memFrame_getD hfr (by omega) (by omega) (hpNe o ho), hpr o ho]⟩)
        (fun _ _ _ _ _ _ _ _ => Iff.rfl)
        (fun s env _ k hk ⟨he0, hml, hpr⟩ hidx _ hro => by
          have hvB : vp + k < s.mem.length := by omega
          have hvW := cWm (cfg := cfg) (s := ms0)
            (by dsimp only [diagDecodeRAMStateBodyMem] at hs0Max; omega)
            (by omega : vp + k < ms0.mem.length)
          have h0 : env 0 = vp := (hro 0 (by decide) (by decide)).trans (by rw [he0]; rfl)
          refine ⟨⟨oEq, ⟨⟨oAd, trivial, trivial, by
                dsimp only [MiniExpr.eval, miniBinEval]; rw [h0, hidx, Nat.zero_add]; exact hvW⟩,
              by dsimp only [MiniExpr.eval, miniBinEval]; rw [h0, hidx, Nat.zero_add]; exact hvB,
              by dsimp only [MiniExpr.eval, miniBinEval]; rw [h0, hidx, Nat.zero_add]
                 exact hpNe k (by omega)⟩,
            cW0, trivial⟩, ?_⟩
          simp only [MiniExpr.eval, miniBinEval, h0, hidx, Nat.zero_add, hpr k (by omega)]
          rfl))
  let stepsMid : List (Fin 10 × MiniExpr 10) := [
    (3, .load (.bin .add (.var 0) (.const 17))), (4, .load (.bin .add (.var 0) (.const 23))),
    (5, .load (.bin .add (.var 0) (.const 24))), (1, .const 0), (6, .const 1), (7, .const 1)]
  have hMid : Mk (dgSets stepsMid)
      (Mf (E 16 zrVal 0 0 0 0 0 0 0) vs cs 1352) (Mf (E 0 zrVal ph pad ch 1 1 0 0) vs cs 1500)
      80 := by
    refine dgSetsPure_ok stepsMid
      (by dsimp only [stepsMid, dgSetsMem, MiniExpr.memCost]; decide)
      (by dsimp only [stepsMid, dgSetsTime, MiniExpr.timeCost]; decide)
      (by dsimp only [diagDecodeRAMStateBodyMem] at hs0Max
          dsimp only [stepsMid, dgSetsMem, MiniExpr.memCost]; omega) (fun s hf => by
      have hLd : ∀ {r : Fin 10} {o env}, o < 25 → o < 2 ^ cfg.W → env 0 = vp →
          (MiniExpr.load (.bin .add (.var 0) (.const o)) : MiniExpr 10).indep cfg witBits
            (fun a => fp ≤ a ∧ a < fp + 10) s.mem env ∧
          Function.update env r ((MiniExpr.load (.bin .add (.var 0) (.const o)) :
            MiniExpr 10).eval cfg witBits s.mem env) = Function.update env r (v o) := by
        intro r o env ho hoW h0; have hvB : vp + o < s.mem.length := (by have := hf.2.1.1; omega)
        refine ⟨⟨⟨oAd, trivial, hoW, by
            dsimp only [MiniExpr.eval, miniBinEval]; rw [h0]; exact cWm (by
              have := hf.2.2; dsimp only [diagDecodeRAMStateBodyMem] at hs0Max; omega) hvB⟩,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [h0]; exact hvB,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [h0]; omega,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [h0]; exact hpNe o ho⟩, ?_⟩
        dsimp only [MiniExpr.eval, miniBinEval]; rw [h0]
        rw [memFrame_below_fp_getD hf.2.1 (by omega) (by omega) (hpNe o ho)]
      dsimp only [stepsMid]
      have hL1 := hLd (r := 3) (o := 17) (env := E 16 zrVal 0 0 0 0 0 0 0)
        (by decide) (cW (by decide)) rfl
      refine dgSc (env' := E 16 zrVal ph 0 0 0 0 0 0) hL1.1
        (hL1.2.trans (by funext x; fin_cases x <;> rfl)) ?_
      have hL2 := hLd (r := 4) (o := 23) (env := E 16 zrVal ph 0 0 0 0 0 0)
        (by decide) (cW (by decide)) rfl
      refine dgSc (env' := E 16 zrVal ph pad 0 0 0 0 0) hL2.1
        (hL2.2.trans (by funext x; fin_cases x <;> rfl)) ?_
      have hL3 := hLd (r := 5) (o := 24) (env := E 16 zrVal ph pad 0 0 0 0 0)
        (by decide) (cW (by decide)) rfl
      refine dgSc (env' := E 16 zrVal ph pad ch 0 0 0 0) hL3.1
        (hL3.2.trans (by funext x; fin_cases x <;> rfl)) ?_
      refine dgS0 (env' := E 0 zrVal ph pad ch 0 0 0 0) (by funext x; fin_cases x <;> rfl) ?_
      refine dgS1 (env' := E 0 zrVal ph pad ch 1 0 0 0) (by funext x; fin_cases x <;> rfl) ?_
      exact dgS1 (env' := E 0 zrVal ph pad ch 1 1 0 0)
        (by funext x; fin_cases x <;> rfl) dgS_nil)
  let steps2 : List (Fin 10 × MiniExpr 10) := [
    (7, .bin .mul (.var 7) (.bin .eq (.load (.bin .add (.bin .add (.var 0) (.const 18)) (.var 1)))
      (.const 0))), (8, .bin .sub (.const 1) (.bin .lt (.var 1) (.var 3))),
    (6, .bin .mul (.var 6) (.bin .add (.bin .sub (.const 1) (.var 8)) (.bin .mul (.var 8)
      (.bin .eq (.load (.bin .add (.bin .add (.var 0) (.const 18)) (.var 1))) (.const 0))))),
    (1, .bin .add (.var 1) (.const 1))]
  let P2 : ℕ → (Fin 10 → ℕ) → List ℕ → Prop := fun k env m =>
    ∃ tmp, env = E k zrVal ph pad ch (bzFn k) (zbFn k) tmp 0 ∧
      ms0.mem.length ≤ m.length ∧ (∀ o < 25, m.getD (vp + o) 0 = ms0.mem.getD (vp + o) 0)
  have hLp2 : Mk (whileMini ((MiniExpr.bin .lt (.var 1) (.const 5)).compile 0)
      (dgSets steps2)) (Mf (E 0 zrVal ph pad ch 1 1 0 0) vs cs 1500)
      (fun s => ∃ tmp, Mf (E 5 zrVal ph pad ch (bzFn 5) (zbFn 5) tmp 0) vs cs 2442 s) 650 :=
    miniStateOk_mono
      (fun _ hf => ⟨_, ⟨0, rfl, hf.2.1.1, fun o ho =>
        memFrame_below_fp_getD hf.2.1 (by omega) (by omega) (hpNe o ho)⟩, rfl, hf⟩)
      (fun _ ⟨_, ⟨tmp, henv, _, _⟩, _, hmf⟩ => ⟨tmp, by rw [henv] at hmf; exact hmf⟩) le_rfl
      (dgCountedLoopConst_ok (lib := lib) P2 (idx := (1 : Fin 10)) (startVal := 0)
        (limVal := 5) (baseΔ := 1500)
        (iterΔ := 186) (stepTime := 95) (maxIter := 5) (maxTotalTime := 650)
        (Nat.zero_le _) le_rfl (cW (by decide))
        (by dsimp only [diagDecodeRAMStateBodyMem, MiniExpr.memCost] at hs0Max ⊢; omega)
        (by decide)
        (fun _ _ _ _ ⟨tmp, henv, hml, hpr⟩ hfr => ⟨tmp, henv, le_trans hml hfr.1, fun o ho => by
          rw [memFrame_getD hfr (by omega) (by omega) (hpNe o ho), hpr o ho]⟩)
        (fun k env hk _ => by
          intro c' he' o' ms' b' rm' hc' hr' hl' hp' ⟨⟨tmp, henv, hml, hpr⟩, hmf⟩ hct'
          subst henv; let t' := if ph ≤ k then 1 else 0
          exact (miniStateOk_mono (fun _ h => h) (fun s hf => ⟨_, ⟨t', rfl, hf.2.1.1,
              fun o ho => memFrame_below_fp_getD hf.2.1 (by omega) (by omega) (hpNe o ho)⟩,
              by change k + 1 = 0 + (k + 1); omega, hf⟩) le_rfl
            (dgSetsPure_ok steps2
              (by have hsk : (k + 1) * 186 = k * 186 + 186 := by ring
                  dsimp only [steps2, dgSetsMem, MiniExpr.memCost]; omega)
              (by dsimp only [steps2, dgSetsTime, MiniExpr.timeCost]; decide)
              (by have hkm : k * 186 ≤ 4 * 186 := Nat.mul_le_mul_right _ (by omega)
                  dsimp only [diagDecodeRAMStateBodyMem] at hs0Max
                  dsimp only [steps2, dgSetsMem, MiniExpr.memCost]
                  have : (MiniExpr.bin .lt (.var (1 : Fin 10)) (.const 5)).memCost = 12 := rfl
                  omega)
              (fun s hf => by
                have hvB : vp + 18 + k < s.mem.length := by have := hf.2.1.1; omega
                have hvW := cWm (cfg := cfg) (by
                  have := hf.2.2; dsimp only [diagDecodeRAMStateBodyMem] at hs0Max; omega) hvB
                have hgv : s.mem.getD (vp + 18 + k) 0 = v (18 + k) := by
                  rw [Nat.add_assoc]
                  exact memFrame_below_fp_getD hf.2.1 (by omega) (by omega)
                    (hpNe (18 + k) (by omega))
                have hLdI : ∀ {env}, env 0 = vp → env 1 = k →
                    (MiniExpr.bin .eq (.load (.bin .add (.bin .add (.var 0) (.const 18))
                      (.var 1))) (.const 0) : MiniExpr 10).indep cfg witBits
                      (fun a => fp ≤ a ∧ a < fp + 10) s.mem env := fun h0 h1 =>
                  ⟨oEq, ⟨⟨oAd, ⟨oAd, trivial, cW (by decide), by
                        dsimp only [MiniExpr.eval, miniBinEval]; rw [h0]
                        exact lt_of_le_of_lt (Nat.le_add_right _ k) hvW⟩, trivial,
                      by dsimp only [MiniExpr.eval, miniBinEval]; rw [h0, h1]; exact hvW⟩,
                    by dsimp only [MiniExpr.eval, miniBinEval]; rw [h0, h1]; exact hvB,
                    by dsimp only [MiniExpr.eval, miniBinEval]; rw [h0, h1]; omega,
                    by dsimp only [MiniExpr.eval, miniBinEval]; rw [h0, h1, Nat.add_assoc]
                       exact hpNe (18 + k) (by omega)⟩,
                    cW0, trivial⟩
                have ht01 : t' ≤ 1 := by dsimp only [t']; split_ifs <;> omega
                have hz01 : (if v (18 + k) = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
                have hsum : (1 - t') + t' * (if v (18 + k) = 0 then 1 else 0) ≤ 1 := by
                  dsimp only [t']; split_ifs <;> omega
                dsimp only [steps2]
                refine dgSc (env' := E k zrVal ph pad ch (bzFn k) (zbFn (k + 1)) tmp 0)
                  (by exact ⟨oMl, trivial, hLdI rfl rfl,
                    lt_of_le_of_lt (mul_le1 (hzb01 k) (by
                      change (if s.mem.getD (vp + 18 + k) 0 = 0 then 1 else 0) ≤ 1
                      rw [hgv]; exact hz01)) cW1⟩)
                  (by funext x; fin_cases x <;> try rfl
                      change zbFn k * (if s.mem.getD (vp + 18 + k) 0 = 0 then 1 else 0) =
                        zbFn (k + 1)
                      simp only [hgv, zbFn, diagZbFn]) ?_
                refine dgSc (env' := E k zrVal ph pad ch (bzFn k) (zbFn (k + 1)) t' 0)
                  (by exact ⟨oSb, cW1, ⟨oLt, trivial, trivial, trivial⟩, trivial⟩)
                  (by funext x; fin_cases x <;> try rfl
                      change 1 - (if k < ph then 1 else 0) = t'
                      dsimp only [t']; split_ifs <;> omega) ?_
                refine dgSc (env' := E k zrVal ph pad ch (bzFn (k + 1)) (zbFn (k + 1)) t' 0)
                  (by exact ⟨oMl, trivial, ⟨oAd, ⟨oSb, cW1, trivial, trivial⟩,
                      ⟨oMl, trivial, hLdI rfl rfl, lt_of_le_of_lt
                        (mul_le1 ht01 (by
                          change (if s.mem.getD (vp + 18 + k) 0 = 0 then 1 else 0) ≤ 1
                          rw [hgv]; exact hz01)) cW1⟩,
                      lt_of_le_of_lt (by
                        dsimp only [MiniExpr.eval, miniBinEval, E, diagDecodeRAMStateEnv]
                        simp only [hgv]; exact hsum) cW1⟩,
                    lt_of_le_of_lt (mul_le1 (hbz01 k) (by
                      dsimp only [MiniExpr.eval, miniBinEval, E, diagDecodeRAMStateEnv]
                      simp only [hgv]; exact hsum)) cW1⟩)
                  (by funext x; fin_cases x <;> try rfl
                      change bzFn k * ((1 - t') + t' *
                        (if s.mem.getD (vp + 18 + k) 0 = 0 then 1 else 0)) = bzFn (k + 1)
                      simp only [hgv, bzFn, diagBzFn, t']
                      by_cases hpi : ph ≤ k <;> simp [hpi]) ?_
                exact dgSc (env' := E (k + 1) zrVal ph pad ch (bzFn (k + 1)) (zbFn (k + 1)) t' 0)
                  (by exact ⟨oAd, trivial, cW1,
                    by dsimp only [MiniExpr.eval, miniBinEval, E, diagDecodeRAMStateEnv]
                       exact lt_trans (by omega : k + 1 < 6) (cW (k := 6) (by decide))⟩)
                  (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩)))
            he' hc' hr' hl' hp' hmf hct'))
  let baseOk := (if ph < 6 then 1 else 0) * ((if pad < 2 then 1 else 0) *
    (if ch < 2 then 1 else 0))
  let padOk := zrVal * (zbFn 5 * ((if v 16 = 0 then 1 else 0) *
    ((if ph = 0 then 1 else 0) * (if ch = 0 then 1 else 0))))
  let choiceOk := (1 - if ch = 1 then 1 else 0) + (if ch = 1 then 1 else 0) *
    ((if ph = 5 then 1 else 0) * (if v 18 = 14 then 1 else 0))
  let nonPadOk := bzFn 5 * choiceOk
  let resV := baseOk * ((if pad = 1 then 1 else 0) * padOk +
    (1 - if pad = 1 then 1 else 0) * nonPadOk)
  have hResEq : resV = if (decodeRAMStateVec v).isSome then 1 else 0 := by
    have hiff := (decodeRAMStateVec_iff_vec v).1
    have hzr5 : zrVal = 1 ↔ ∀ r, r < 16 → v r = 0 := by
      dsimp only [zrVal]; by_cases h : ∀ r, r < 16 → v r = 0 <;> simp [h]
    have hzb5 : zbFn 5 = 1 ↔ ∀ b, b < 5 → v (18 + b) = 0 := by
      have hk : ∀ k, zbFn k = 1 ↔ ∀ b, b < k → v (18 + b) = 0 := fun k => by
        induction k with
        | zero => simp [zbFn, diagZbFn]
        | succ k ih =>
          dsimp only [zbFn, diagZbFn]; constructor
          · intro h b hb; rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
            · exact (ih.mp (mul_eq_one.mp h).1) b hlt
            · have h2 := (mul_eq_one.mp h).2
              by_cases hz : v (18 + b) = 0
              · exact hz
              · simp [hz] at h2
          · intro h; dsimp only [zbFn] at ih
            rw [if_pos (h k (Nat.lt_succ_self k)), Nat.mul_one]
            exact ih.mpr (fun b hb => h b (by omega))
      exact hk 5
    have hbz5 : bzFn 5 = 1 ↔ ∀ b, b < 5 → ph ≤ b → v (18 + b) = 0 := by
      have hk : ∀ k, bzFn k = 1 ↔ ∀ b, b < k → ph ≤ b → v (18 + b) = 0 := fun k => by
        induction k with
        | zero => simp [bzFn, diagBzFn]
        | succ k ih =>
          dsimp only [bzFn, diagBzFn]; constructor
          · intro h b hb hpb; rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
            · exact (ih.mp (mul_eq_one.mp h).1) b hlt hpb
            · have h2 := (mul_eq_one.mp h).2; simp only [hpb, ↓reduceIte] at h2
              by_cases hz : v (18 + b) = 0
              · exact hz
              · simp [hz] at h2
          · intro h; have h1 : (if ph ≤ k then (if v (18 + k) = 0 then 1 else 0) else 1) = 1 := by
              split_ifs with hp hz
              · rfl
              · exact absurd (h k (Nat.lt_succ_self k) hp) hz
              · rfl
            dsimp only [bzFn] at ih
            rw [h1, Nat.mul_one]; exact ih.mpr (fun b hb => h b (by omega))
      exact hk 5
    have hR1 : resV = 1 ↔ (decodeRAMStateVec v).isSome = true := by
      rw [hiff]; dsimp only [resV, baseOk, padOk, nonPadOk, choiceOk]; constructor
      · intro hr
        have hba : ph < 6 ∧ pad < 2 ∧ ch < 2 := by
          by_contra h; have : (if ph < 6 then 1 else 0) * ((if pad < 2 then 1 else 0) *
              (if ch < 2 then 1 else 0)) = 0 := by
            by_cases a : ph < 6 <;> by_cases b : pad < 2 <;> by_cases c : ch < 2 <;>
              simp only [a, b, c, ↓reduceIte, Nat.mul_zero, Nat.zero_mul];
              exact absurd ⟨a, b, c⟩ h
          rw [this, Nat.zero_mul] at hr; exact absurd hr (by decide)
        refine ⟨hba.1, hba.2.1, hba.2.2, ?_⟩
        rw [show (if ph < 6 then 1 else 0) * ((if pad < 2 then 1 else 0) *
            (if ch < 2 then 1 else 0)) = 1 from by simp [hba], Nat.one_mul] at hr
        by_cases hpd : pad = 1
        · simp only [pad] at hpd; rw [if_pos hpd]; dsimp only [pad] at hr
          simp only [hpd, ↓reduceIte, Nat.sub_self, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hr
          have hz1 : zrVal = 1 := by
            by_contra h; have := hzr01; have h0 : zrVal = 0 := by omega
            rw [h0] at hr; simp at hr
          have hz2 : zbFn 5 = 1 := by
            by_contra h; have := hzb01 5; have h0 : zbFn 5 = 0 := by omega
            rw [h0] at hr; simp at hr
          refine ⟨hzr5.mp hz1, hzb5.mp hz2, ?_⟩
          rw [hz1, hz2, Nat.one_mul, Nat.one_mul] at hr
          by_cases a : v 16 = 0 <;> by_cases b : ph = 0 <;> by_cases c : ch = 0 <;>
            simp only [a, b, c, ↓reduceIte, Nat.mul_zero, Nat.zero_mul, Nat.one_mul] at hr <;>
            first | exact ⟨a, b, c⟩ | cases hr
        · simp only [pad] at hpd; rw [if_neg hpd]; dsimp only [pad] at hr
          simp only [hpd, ↓reduceIte, Nat.zero_mul, Nat.sub_zero, Nat.one_mul, Nat.zero_add] at hr
          have hbz1 : bzFn 5 = 1 := by
            by_contra h; have := hbz01 5; have h0 : bzFn 5 = 0 := by omega
            rw [h0] at hr; simp at hr
          refine ⟨hbz5.mp hbz1, fun hc => ?_⟩
          rw [show ch = 1 from hc] at hr
          simp only [↓reduceIte, Nat.sub_self, Nat.one_mul, Nat.zero_add] at hr
          rw [hbz1, Nat.one_mul] at hr
          by_cases a : ph = 5 <;> by_cases b : v 18 = 14 <;>
            simp only [a, b, ↓reduceIte, Nat.mul_zero, Nat.zero_mul, Nat.one_mul] at hr <;>
            first | exact ⟨a, b⟩ | cases hr
      · rintro ⟨h1, h2, h3, h4⟩
        rw [if_pos h1, if_pos h2, if_pos h3]; simp only [Nat.one_mul]
        by_cases hpd : pad = 1
        · rw [if_pos hpd]; simp only [pad] at hpd; rw [if_pos hpd] at h4
          rw [hzr5.mpr h4.1, hzb5.mpr h4.2.1, if_pos h4.2.2.1, if_pos h4.2.2.2.1,
            if_pos h4.2.2.2.2]; simp
        · rw [if_neg hpd]; simp only [pad] at hpd; rw [if_neg hpd] at h4
          rw [hbz5.mpr h4.1]; simp only [Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
          by_cases hc : ch = 1
          · rw [if_pos hc, if_pos (h4.2 hc).1, if_pos (h4.2 hc).2]
          · rw [if_neg hc]; simp
    cases hds : (decodeRAMStateVec v).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hnz
      have hBase01 : baseOk ≤ 1 := by dsimp only [baseOk]; split_ifs <;> omega
      have hPad01 : padOk ≤ 1 := by
        dsimp only [padOk]; exact mul_le1 hzr01 (mul_le1 (hzb01 5) (by split_ifs <;> omega))
      have hCh01 : choiceOk ≤ 1 := by dsimp only [choiceOk]; split_ifs <;> omega
      have hNp01 : nonPadOk ≤ 1 := Nat.mul_le_mul (hbz01 5) hCh01
      have hR01 : resV ≤ 1 := by
        dsimp only [resV]; split_ifs <;>
          simp only [Nat.one_mul, Nat.zero_mul, Nat.sub_self, Nat.sub_zero, Nat.add_zero,
            Nat.zero_add] <;> nlinarith
      have : resV = 1 := (by omega); exact Bool.false_ne_true (hds ▸ hR1.mp this)
    · rw [if_pos rfl]; exact hR1.mpr hds
  let stepsTail : List (Fin 10 × MiniExpr 10) := [ (8, .bin .mul (.bin .lt (.var 3) (.const 6))
      (.bin .mul (.bin .lt (.var 4) (.const 2)) (.bin .lt (.var 5) (.const 2)))),
    (9, .bin .mul (.var 2) (.bin .mul (.var 7)
      (.bin .mul (.bin .eq (.load (.bin .add (.var 0) (.const 16))) (.const 0))
        (.bin .mul (.bin .eq (.var 3) (.const 0)) (.bin .eq (.var 5) (.const 0)))))),
    (1, .load (.bin .add (.var 0) (.const 18))),
    (7, .bin .add (.bin .sub (.const 1) (.bin .eq (.var 5) (.const 1)))
      (.bin .mul (.bin .eq (.var 5) (.const 1))
        (.bin .mul (.bin .eq (.var 3) (.const 5)) (.bin .eq (.var 1) (.const 14))))),
    (6, .bin .mul (.var 6) (.var 7)),
    (9, .bin .mul (.var 8) (.bin .add (.bin .mul (.bin .eq (.var 4) (.const 1)) (.var 9))
      (.bin .mul (.bin .sub (.const 1) (.bin .eq (.var 4) (.const 1))) (.var 6))))]
  have hTailSets : Mk (dgSets stepsTail)
      (fun s => ∃ tmp, Mf (E 5 zrVal ph pad ch (bzFn 5) (zbFn 5) tmp 0) vs cs 2442 s)
      (Mf (E (v 18) zrVal ph pad ch nonPadOk choiceOk baseOk resV) vs cs 2758) 170 := by
    intro c' he' o' ms' b' rm' hc' hr' hl' hp' ⟨tmp, hms'⟩ hct'
    refine (dgSetsPure_ok stepsTail
      (by dsimp only [stepsTail, dgSetsMem, MiniExpr.memCost]; decide)
      (by dsimp only [stepsTail, dgSetsTime, MiniExpr.timeCost]; decide)
      (by dsimp only [diagDecodeRAMStateBodyMem] at hs0Max
          dsimp only [stepsTail, dgSetsMem, MiniExpr.memCost]; omega)
      (fun s hf => by
        have hlenS : s.mem.length ≤ cfg.maxMem := by
          have := hf.2.2; dsimp only [diagDecodeRAMStateBodyMem] at hs0Max; omega
        have hv16B : vp + 16 < s.mem.length := by have := hf.2.1.1; omega
        have hv18B : vp + 18 < s.mem.length := by have := hf.2.1.1; omega
        have gv16 := memFrame_below_fp_getD hf.2.1 (by omega) (by omega) (hpNe 16 (by decide))
        have gv18 := memFrame_below_fp_getD hf.2.1 (by omega) (by omega) (hpNe 18 (by decide))
        have hb01 : baseOk ≤ 1 := by dsimp only [baseOk]; split_ifs <;> omega
        have hp01 : padOk ≤ 1 := by
          dsimp only [padOk]; exact mul_le1 hzr01 (mul_le1 (hzb01 5) (by split_ifs <;> omega))
        have hc01 : choiceOk ≤ 1 := by dsimp only [choiceOk]; split_ifs <;> omega
        have hn01 : nonPadOk ≤ 1 := Nat.mul_le_mul (hbz01 5) hc01
        have hR01 : resV ≤ 1 := mul_le1 hb01 (by
          split_ifs <;> simp only [Nat.one_mul, Nat.zero_mul, Nat.sub_self, Nat.sub_zero,
            Nat.add_zero, Nat.zero_add] <;> omega)
        dsimp only [stepsTail]
        have h11 : ∀ p q [Decidable p] [Decidable q],
            (if p then 1 else 0) * (if q then 1 else 0) < 2 ^ cfg.W :=
          fun p q _ _ => lt_of_le_of_lt (mul_le1 (ite01_le1 p) (ite01_le1 q)) cW1
        have h111 : ∀ p q r [Decidable p] [Decidable q] [Decidable r],
            (if p then 1 else 0) * ((if q then 1 else 0) * (if r then 1 else 0)) < 2 ^ cfg.W :=
          fun p q r _ _ _ => lt_of_le_of_lt
            (mul_le1 (ite01_le1 p) (mul_le1 (ite01_le1 q) (ite01_le1 r))) cW1
        refine dgSc (env' := E 5 zrVal ph pad ch (bzFn 5) (zbFn 5) baseOk 0)
          (by exact ⟨oMl, ⟨oLt, trivial, cW (by decide), trivial⟩,
            ⟨oMl, ⟨oLt, trivial, cW (by decide), trivial⟩,
              ⟨oLt, trivial, cW (by decide), trivial⟩, h11 _ _⟩,
            lt_of_le_of_lt hb01 cW1⟩)
          (fin10_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSc (env' := E 5 zrVal ph pad ch (bzFn 5) (zbFn 5) baseOk padOk)
          (by exact ⟨oMl, trivial, ⟨oMl, trivial, ⟨oMl,
              ⟨oEq, ⟨⟨oAd, trivial, cW (by decide), cWm hlenS hv16B⟩, hv16B,
                by change ¬ (fp ≤ vp + 16 ∧ vp + 16 < fp + 10); omega, hpNe 16 (by decide)⟩,
              cW0, trivial⟩, ⟨oMl, ⟨oEq, trivial, cW0, trivial⟩, ⟨oEq, trivial, cW0, trivial⟩,
              h11 _ _⟩, h111 _ _ _⟩,
            lt_of_le_of_lt (mul_le1 (hzb01 5)
              (mul_le1 (ite01_le1 _) (mul_le1 (ite01_le1 _) (ite01_le1 _)))) cW1⟩,
            lt_of_le_of_lt (by
              change zrVal * (zbFn 5 * ((if s.mem.getD (vp + 16) 0 = 0 then 1 else 0) * _)) ≤ 1
              rw [gv16]; exact hp01) cW1⟩)
          (fin10_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl (by
            change zrVal * (zbFn 5 * ((if s.mem.getD (vp + 16) 0 = 0 then 1 else 0) *
              ((if ph = 0 then 1 else 0) * (if ch = 0 then 1 else 0)))) = padOk
            rw [gv16])) ?_
        refine dgSc (env' := E (v 18) zrVal ph pad ch (bzFn 5) (zbFn 5) baseOk padOk)
          (by exact ⟨⟨oAd, trivial, cW (by decide), cWm hlenS hv18B⟩, hv18B,
            by change ¬ (fp ≤ vp + 18 ∧ vp + 18 < fp + 10); omega, hpNe 18 (by decide)⟩)
          (fin10_ext rfl gv18 rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSc (env' := E (v 18) zrVal ph pad ch (bzFn 5) choiceOk baseOk padOk)
          (by exact ⟨oAd, ⟨oSb, cW1, ⟨oEq, trivial, cW1, trivial⟩,
              trivial⟩, ⟨oMl, ⟨oEq, trivial, cW1, trivial⟩,
              ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
                ⟨oEq, trivial, cW (by decide), trivial⟩, h11 _ _⟩, h111 _ _ _⟩,
            lt_of_le_of_lt hc01 cW1⟩)
          (fin10_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        refine dgSc (env' := E (v 18) zrVal ph pad ch nonPadOk choiceOk baseOk padOk)
          (by exact ⟨oMl, trivial, trivial, lt_of_le_of_lt hn01 cW1⟩)
          (fin10_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        exact dgSc (env' := E (v 18) zrVal ph pad ch nonPadOk choiceOk baseOk resV)
          (by exact ⟨oMl, trivial, ⟨oAd, ⟨oMl, ⟨oEq, trivial, cW1, trivial⟩, trivial,
                lt_of_le_of_lt (mul_le1 (ite01_le1 _) hp01) cW1⟩,
              ⟨oMl, ⟨oSb, cW1, ⟨oEq, trivial, cW1, trivial⟩, trivial⟩,
                trivial, lt_of_le_of_lt (mul_le1 (by
                  change 1 - (if pad = 1 then 1 else 0) ≤ 1; omega) hn01) cW1⟩,
              lt_of_le_of_lt (by
                change (if pad = 1 then 1 else 0) * padOk +
                  (1 - if pad = 1 then 1 else 0) * nonPadOk ≤ 1
                by_cases hpd : pad = 1 <;> simp [hpd] <;> omega) cW1⟩,
            lt_of_le_of_lt hR01 cW1⟩)
          (fin10_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ⟨trivial, rfl⟩))
      he' hc' hr' hl' hp' hms' hct'
  have hRet : Mk (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg)
      (Mf (E (v 18) zrVal ph pad ch nonPadOk choiceOk baseOk resV) vs cs 2758)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 10) ms0 s' ∧
        s'.mem.length ≤ ms0.mem.length + diagDecodeRAMStateBodyMem ∧
        DiagDecodeRAMStatePost ms0.mem [vp] res) 12 :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨res, h1, h2, h3, h4⟩ => ⟨res, h1, h2,
        by dsimp only [diagDecodeRAMStateBodyMem]; omega, h4⟩) le_rfl
      (dgReturn_ok (K := 10) (e := (.var 9 : MiniExpr 10)) (args := [vp])
        (PostMem := fun m0 a _ res => DiagDecodeRAMStatePost m0 a res)
        (Δ := 2758) (maxMemRet := 16) (maxT := 12) (fun _ h => h) hMutB (by decide) (by decide)
        (fun _ hf => by
          have := hf.2.2; dsimp only [diagDecodeRAMStateBodyMem] at hs0Max
          exact ⟨_, hf, trivial, by dsimp only [MiniExpr.memCost]; omega,
            fun _ _ => ⟨vp, rfl, congrArg (fun x => [x]) hResEq⟩⟩))
  have hBodyEq : diagDecodeRAMStateVecBody = dgSeqs [
      dgSets (K := 10) [(1, .const 0), (2, .const 1)], lp1Prog, dgSets stepsMid,
      whileMini ((MiniExpr.bin .lt (.var 1) (.const 5) : MiniExpr 10).compile 0) (dgSets steps2),
      seqMini (dgSets stepsTail)
        (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg)] := by
    have hT : dgSeqs ((stepsTail.map fun p => dgSet p.1 p.2) ++
        [seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg]) =
        seqMini (dgSets stepsTail)
          (seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg) :=
      dgSeqs_append _ _ (by dsimp only [stepsTail]; exact List.cons_ne_nil _ _)
        (List.cons_ne_nil _ _)
    change dgSeqs [dgSets (K := 10) [(1, .const 0), (2, .const 1)], lp1Prog, dgSets stepsMid,
        whileMini ((MiniExpr.bin .lt (.var 1) (.const 5) : MiniExpr 10).compile 0) (dgSets steps2),
        dgSeqs ((stepsTail.map fun p => dgSet p.1 p.2) ++
          [seqMini ((MiniExpr.var 9 : MiniExpr 10).compile 0) freeFrameProg])] = _
    rw [hT]
  rw [hBodyEq] at hrel hlen hcont
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hInit1 (miniStateOk_seq hLp1 (miniStateOk_seq hMid (miniStateOk_seq hLp2
      (miniStateOk_seq hTailSets hRet))))))
    hext hc hrel hlen hpc hf0 hcont

end DiagMaskAndProbe

section DiagStepRAM
/-! ### 7. Pure `stepRAMMicro` & `bitonicSchedule` helper lemmas -/
theorem bitonicLayerCount_eq (L : ℕ) : Compression.bitonicLayerCount L = L * (L + 1) / 2 := by
  rfl
theorem bitonicSchedule_getD_eq (L span step : ℕ) (hsp : span < L) (hst : step ≤ span) :
    (bitonicSchedule L).getD (span * (span + 1) / 2 + step) (0, 0) = (span, span - step) := by
  have h1 : ∀ M, ∀ sp < M, ∀ st ≤ sp,
      (bitonicSchedule M)[sp * (sp + 1) / 2 + st]? = some (sp, sp - st) := fun M => by
    induction M with
    | zero => intro _ h; omega
    | succ k ih =>
      intro sp hsp st hst; dsimp only [bitonicSchedule]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hpreLen : ((List.range k).flatMap fun sb =>
          ((List.range (sb + 1)).reverse).map fun st => (sb, st)).length = k * (k + 1) / 2 := by
        simpa [bitonicSchedule, Compression.bitonicLayerCount] using bitonicSchedule_length k
      rcases Nat.lt_succ_iff_lt_or_eq.mp hsp with hlt | rfl
      · have hle2 : sp * (sp + 1) + (sp + 1) * 2 ≤ k * (k + 1) := by nlinarith [hlt]
        have hdiv : (sp * (sp + 1) + (sp + 1) * 2) / 2 ≤ k * (k + 1) / 2 :=
          Nat.div_le_div_right hle2
        rw [List.getElem?_append_left (by rw [hpreLen]; omega)]; exact ih sp hlt st hst
      · rw [List.getElem?_append_right (by rw [hpreLen]; exact Nat.le_add_right _ _), hpreLen,
          Nat.add_sub_cancel_left, List.getElem?_map,
          List.getElem?_reverse (by rw [List.length_range]; omega)]
        simp only [List.length_range, List.getElem?_range (by omega : sp + 1 - 1 - st < sp + 1),
          Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  rw [List.getD_eq_getElem?_getD, h1 L span hsp step hst]; rfl
theorem readBigEndian_one (f : ℕ → Bool) (off : ℕ) :
    readBigEndian 1 f off = if f off then 1 else 0 := by simp [readBigEndian]
theorem readBigEndian_lt (len : ℕ) (f : ℕ → Bool) (off : ℕ) :
    readBigEndian len f off < 2 ^ len := by
  induction len generalizing off with
  | zero => simp [readBigEndian]
  | succ k ih =>
    dsimp only [readBigEndian]; have := ih (off + 1); rw [pow_succ']; split_ifs <;> omega
theorem ramWordMask_add_mod (w a b : ℕ) :
    ramWordMask w (a + b) = (ramWordMask w a + ramWordMask w b) % 2 ^ w := by
  dsimp only [ramWordMask]; rw [Nat.add_mod]
theorem ramWordMask_sub_mod (w a b : ℕ) : ramWordMask w (a + (2 ^ w - ramWordMask w b)) =
      (ramWordMask w a + (2 ^ w - ramWordMask w b)) % 2 ^ w := by
  dsimp only [ramWordMask]; rw [Nat.add_mod a (2 ^ w - b % 2 ^ w) (2 ^ w),
    Nat.add_mod (a % 2 ^ w) (2 ^ w - b % 2 ^ w) (2 ^ w), Nat.mod_mod]
theorem ramWordMask_shl_mod (w a s : ℕ) :
    ramWordMask w (a <<< s) = ((ramWordMask w a) <<< s) % 2 ^ w := by
  dsimp only [ramWordMask]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_mod a (2 ^ s) (2 ^ w),
    Nat.mul_mod (a % 2 ^ w) (2 ^ s) (2 ^ w), Nat.mod_mod]
/-- Predicate stating `25` words at `mem[vPtr .. vPtr + 24]` decode cleanly to `st`. -/
def RAMVecOk (cfg : MiniCfg) (mem : List ℕ) (vPtr : ℕ) (st : RAMState) : Prop :=
  vPtr + 25 ≤ mem.length ∧ (∀ t, t < 25 → vPtr + t ≠ cfg.M) ∧
    decodeRAMStateVec (fun off => mem.getD (vPtr + off) 0) = some st
theorem ramVecOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {vPtr : ℕ} {st : RAMState} (hfr : MemFrame cfg.M Mut s0 s1)
    (hdisj : ∀ t, t < 25 → ¬ Mut (vPtr + t)) (hv : RAMVecOk cfg s0.mem vPtr st) :
    RAMVecOk cfg s1.mem vPtr st := by
  refine ⟨le_trans hv.1 hfr.1, hv.2.1, ?_⟩
  rw [decRAM_congr fun o ho =>
    memFrame_getD hfr (by have := hv.1; omega) (hdisj o ho) (hv.2.1 o ho)]
  exact hv.2.2
theorem ramVecOk_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState} {vPtr : ℕ} {st : RAMState}
    (hfr : MemFrame cfg.M (fun _ => False) s0 s1) (hv : RAMVecOk cfg s0.mem vPtr st) :
    RAMVecOk cfg s1.mem vPtr st := ramVecOk_frameDisj hfr (fun _ _ h => h) hv
theorem ramVecOk_below_fp {cfg : MiniCfg} {fp K : ℕ} {s s' : MiniState} {vPtr : ℕ}
    {st : RAMState} (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s')
    (hfp : vPtr + 25 ≤ fp) (hv : RAMVecOk cfg s.mem vPtr st) : RAMVecOk cfg s'.mem vPtr st :=
  ramVecOk_frameDisj hfr (fun _ _ h => by omega) hv
theorem ramState_eq_iff_words24 {st1 st2 : RAMState}
    (hh1 : st1.halted = some true ↔ st1.padded = true)
    (hh2 : st2.halted = some true ↔ st2.padded = true)
    (hnone1 : st1.padded = false → st1.halted = none)
    (hnone2 : st2.padded = false → st2.halted = none)
    (hr : ∀ r : Fin 16, st1.regs r = st2.regs r) (hpc : st1.pc = st2.pc)
    (hph : st1.phase.val = st2.phase.val) (hb : ∀ b : Fin 5, st1.buf b = st2.buf b)
    (hpad : st1.padded = st2.padded) : st1 = st2 := by
  cases st1 with
  | mk r1 pc1 ph1 b1 p1 h1 =>
    cases st2 with
    | mk r2 pc2 ph2 b2 p2 h2 =>
      dsimp only at hh1 hh2 hnone1 hnone2 hr hpc hph hb hpad
      subst hpc hpad; congr 1
      · exact funext hr
      · exact Fin.ext hph
      · exact funext hb
      · cases p1
        · rw [hnone1 rfl, hnone2 rfl]
        · rw [hh1.mpr rfl, hh2.mpr rfl]
/-! ### 8. `diagStepRAMALU08` (opcodes `0 .. 8`) -/
/-- Pure specification of ALU value for opcodes `0 .. 8` in `stepRAMMicro`. -/
def diagALU08Val (w op regY regZ imm : ℕ) : ℕ :=
  match op with
  | 0 => ramWordMask w imm | 1 => regY
  | 2 => ramWordMask w (regY + regZ) | 3 => ramWordMask w (regY + (2 ^ w - ramWordMask w regZ))
  | 4 => regY &&& regZ | 5 => regY ^^^ regZ
  | 6 => if regZ < w then ramWordMask w (regY <<< regZ) else 0
  | 7 => if regZ < w then ramWordMask w (regY >>> regZ) else 0 | 8 => if regY < regZ then 1 else 0
  | _ => 0
/-- `diagStepRAMALU08Code`: args `[w, op, regY, regZ, imm]`.
Locals (`K = 12`): `0: w, 1: op, 2: regY, 3: regZ, 4: imm, 5: powW, 6: yM, 7: zM, 8: b,
9: acc, 10: shlSafe, 11: tmp`. -/
def diagStepRAMALU08Body : List MiniInstr :=
  dgSeqs [ dgSet (5 : Fin 12) (.bin .shl (.const 1) (.var 0)),
    dgSet (6 : Fin 12) (.bin .mod (.var 2) (.var 5)),
      dgSet (7 : Fin 12) (.bin .mod (.var 3) (.var 5)),
    dgSet (8 : Fin 12) (.bin .mod (.var 4) (.var 5)),
    dgSet (10 : Fin 12) (.bin .mul (.bin .lt (.var 3) (.var 0)) (.var 3)),
    dgSet (9 : Fin 12) (.bin .mul (.bin .eq (.var 1) (.const 0)) (.var 8)),
    dgSet (9 : Fin 12) (.bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 1)) (.var 2))),
    dgSet (9 : Fin 12) (.bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 2))
      (.bin .mod (.bin .add (.var 6) (.var 7)) (.var 5)))),
    dgSet (9 : Fin 12) (.bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 3))
      (.bin .mod (.bin .add (.var 6) (.bin .sub (.var 5) (.var 7))) (.var 5)))),
    dgSet (9 : Fin 12) (.bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 4))
      (.bin .band (.var 2) (.var 3)))),
    dgSet (9 : Fin 12) (.bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 5))
      (.bin .bxor (.var 2) (.var 3)))),
    dgSet (9 : Fin 12) (.bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 6))
      (.bin .mul (.bin .lt (.var 3) (.var 0))
        (.bin .mod (.bin .shl (.var 6) (.var 10)) (.var 5))))),
    dgSet (9 : Fin 12) (.bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 7))
      (.bin .mul (.bin .lt (.var 3) (.var 0))
        (.bin .mod (.bin .shr (.var 2) (.var 3)) (.var 5))))),
    dgSet (9 : Fin 12) (.bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 8))
      (.bin .lt (.var 2) (.var 3)))),
    seqMini ((MiniExpr.var 9 : MiniExpr 12).compile 0) freeFrameProg]
def diagStepRAMALU08Code : List MiniInstr := seqMini (allocFrameProg 5 12) diagStepRAMALU08Body
def diagStepRAMALU08BodyMem : ℕ := 900
def diagStepRAMALU08BodyTime : ℕ := 380
def diagStepRAMALU08Mem : ℕ := 12 + 4 + 14 * 5 + diagStepRAMALU08BodyMem
def diagStepRAMALU08Time : ℕ := 2 + 6 * 5 + diagStepRAMALU08BodyTime
def diagALU08Env (w op ry rz imm x5 x6 x7 x8 x9 x10 x11 : ℕ) : Fin 12 → ℕ
  | ⟨0, _⟩ => w | ⟨1, _⟩ => op | ⟨2, _⟩ => ry | ⟨3, _⟩ => rz | ⟨4, _⟩ => imm
  | ⟨5, _⟩ => x5 | ⟨6, _⟩ => x6 | ⟨7, _⟩ => x7 | ⟨8, _⟩ => x8
  | ⟨9, _⟩ => x9 | ⟨10, _⟩ => x10 | ⟨11, _⟩ => x11
def DiagALU08Pre (cfg : MiniCfg) (args : List ℕ) : Prop :=
  ∃ w op regY regZ imm, args = [w, op, regY, regZ, imm] ∧
    1 ≤ w ∧ 2 * w + 5 < cfg.W ∧ regY < 2 ^ cfg.W ∧ regZ < 2 ^ cfg.W ∧ imm < 2 ^ cfg.W
def DiagALU08Post (args res : List ℕ) : Prop :=
  ∃ w op regY regZ imm, args = [w, op, regY, regZ, imm] ∧ res = [diagALU08Val w op regY regZ imm]
private theorem fin12_ext {f g : Fin 12 → ℕ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3)
    (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) (h7 : f 7 = g 7)
    (h8 : f 8 = g 8) (h9 : f 9 = g 9) (h10 : f 10 = g 10) (h11 : f 11 = g 11) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
theorem diagStepRAMALU08_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} : ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib diagStepRAMALU08Code cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagALU08Pre cfg args ∧ s.mem.length + diagStepRAMALU08Mem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagStepRAMALU08Mem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagALU08Post args res)
        (fun _ => diagStepRAMALU08Time) := by
  refine dgSub_execOk (PreMem := fun _ a => DiagALU08Pre cfg a)
    (PostMem := fun _ a _ res => DiagALU08Post a res)
    (fun _ a ⟨_, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ => diagStepRAMALU08BodyMem) (fun _ => diagStepRAMALU08BodyTime)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms0 b rem hc hrel hlen hpc
    ⟨hmEq, hf0, _, ⟨w, op, ry, rz, imm, hargs, hw1, hwW, hryW, hrzW, himmW⟩, hs0Max⟩ hcont
  subst hmEq; subst hargs; have hwPos : 0 < 2 ^ w := pow_pos (by decide : 0 < 2) w
  have hPowW : 2 ^ w < 2 ^ cfg.W := cWp (by omega)
  have hPowW1 : 2 ^ (w + 1) < 2 ^ cfg.W := cWp (by omega)
  have hPow2W : 2 ^ (2 * w) < 2 ^ cfg.W := cWp (by omega); let E := diagALU08Env w op ry rz imm
  let MF := MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 12 ms0
  rw [show (fun j : Fin 12 => ([w, op, ry, rz, imm] : List ℕ).getD j.1 0) = E 0 0 0 0 0 0 0 from
    by funext x; fin_cases x <;> rfl] at hf0
  let powW := 2 ^ w; let yM := ry % powW; let zM := rz % powW; let bV := imm % powW
  let shlSafe := (if rz < w then 1 else 0) * rz
  let v0 := (if op = 0 then 1 else 0) * bV; let v1 := (if op = 1 then 1 else 0) * ry
  let v2 := (if op = 2 then 1 else 0) * ((yM + zM) % powW)
  let v3 := (if op = 3 then 1 else 0) * ((yM + (powW - zM)) % powW)
  let v4 := (if op = 4 then 1 else 0) * (ry &&& rz)
  let v5 := (if op = 5 then 1 else 0) * (ry ^^^ rz)
  let v6 := (if op = 6 then 1 else 0) * ((if rz < w then 1 else 0) * ((yM <<< shlSafe) % powW))
  let v7 := (if op = 7 then 1 else 0) * ((if rz < w then 1 else 0) * ((ry >>> rz) % powW))
  let v8 := (if op = 8 then 1 else 0) * (if ry < rz then 1 else 0)
  let a0 := v0; let a1 := a0 + v1; let a2 := a1 + v2; let a3 := a2 + v3; let a4 := a3 + v4
  let a5 := a4 + v5; let a6 := a5 + v6; let a7 := a6 + v7; let a8 := a7 + v8
  have hyMLt : yM < powW := Nat.mod_lt _ hwPos; have hbVLt : bV < powW := Nat.mod_lt _ hwPos
  have hshlW : yM <<< shlSafe < 2 ^ cfg.W := by
    have hlt : shlSafe < w := by dsimp only [shlSafe]; split_ifs <;> omega
    rw [Nat.shiftLeft_eq]
    have hm : yM * 2 ^ shlSafe < powW * powW :=
      mul_lt_mul' (le_of_lt hyMLt) (Nat.pow_lt_pow_right (by decide) hlt) (Nat.zero_le _) hwPos
    rw [show powW * powW = 2 ^ (2 * w) from by
      dsimp only [powW]; rw [← pow_add, Nat.two_mul]] at hm
    exact lt_trans hm hPow2W
  have ha8W : a8 < 2 ^ cfg.W := by
    dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, a0, v0, v1, v2, v3, v4, v5, v6, v7, v8]
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨
        op = 7 ∨ op = 8 ∨ 9 ≤ op) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h9
    all_goals try simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.one_mul, Nat.zero_mul,
      Nat.add_zero, Nat.zero_add]
    · exact lt_trans hbVLt hPowW
    · exact hryW
    · exact lt_trans (Nat.mod_lt _ hwPos) hPowW
    · exact lt_trans (Nat.mod_lt _ hwPos) hPowW
    · exact lt_of_le_of_lt Nat.and_le_left hryW
    · exact Nat.xor_lt_two_pow hryW hrzW
    · split_ifs
      · simp only [Nat.one_mul]; exact lt_trans (Nat.mod_lt _ hwPos) hPowW
      · simp only [Nat.zero_mul]; exact cW0
    · split_ifs
      · simp only [Nat.one_mul]; exact lt_trans (Nat.mod_lt _ hwPos) hPowW
      · simp only [Nat.zero_mul]; exact cW0
    · split_ifs <;> first | exact cW1 | exact cW0
    · have hne : op ≠ 0 ∧ op ≠ 1 ∧ op ≠ 2 ∧ op ≠ 3 ∧ op ≠ 4 ∧ op ≠ 5 ∧
        op ≠ 6 ∧ op ≠ 7 ∧ op ≠ 8 := by omega
      simp [hne]
  have hValEq : a8 = diagALU08Val w op ry rz imm := by
    have hdv9 : 9 ≤ op → diagALU08Val w op ry rz imm = 0 := fun h => by
      rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | rfl
    dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, a0, v0, v1, v2, v3, v4, v5, v6, v7, v8]
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨
        op = 7 ∨ op = 8 ∨ 9 ≤ op) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h9
    all_goals try simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.one_mul, Nat.zero_mul,
      Nat.add_zero, Nat.zero_add]
    · rfl
    · rfl
    · dsimp only [diagALU08Val, yM, zM, powW]; rw [ramWordMask_add_mod]; rfl
    · dsimp only [diagALU08Val, yM, zM, powW]; rw [ramWordMask_sub_mod]; rfl
    · rfl
    · rfl
    · dsimp only [diagALU08Val, yM, powW, shlSafe]
      by_cases hlt : rz < w
      · simp only [hlt, ↓reduceIte, Nat.one_mul]; rw [ramWordMask_shl_mod]; rfl
      · simp only [hlt, ↓reduceIte, Nat.zero_mul]
    · dsimp only [diagALU08Val, powW]; by_cases hlt : rz < w <;> simp [hlt, ramWordMask]
    · rfl
    · rw [hdv9 h9]
      have hne : op ≠ 0 ∧ op ≠ 1 ∧ op ≠ 2 ∧ op ≠ 3 ∧ op ≠ 4 ∧ op ≠ 5 ∧
        op ≠ 6 ∧ op ≠ 7 ∧ op ≠ 8 := by omega
      simp [hne]
  let steps : List (Fin 12 × MiniExpr 12) := [
    (5, .bin .shl (.const 1) (.var 0)), (6, .bin .mod (.var 2) (.var 5)),
    (7, .bin .mod (.var 3) (.var 5)), (8, .bin .mod (.var 4) (.var 5)),
    (10, .bin .mul (.bin .lt (.var 3) (.var 0)) (.var 3)),
    (9, .bin .mul (.bin .eq (.var 1) (.const 0)) (.var 8)),
    (9, .bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 1)) (.var 2))),
    (9, .bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 2))
      (.bin .mod (.bin .add (.var 6) (.var 7)) (.var 5)))),
    (9, .bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 3))
      (.bin .mod (.bin .add (.var 6) (.bin .sub (.var 5) (.var 7))) (.var 5)))),
    (9, .bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 4))
      (.bin .band (.var 2) (.var 3)))),
    (9, .bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 5))
      (.bin .bxor (.var 2) (.var 3)))),
    (9, .bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 6))
      (.bin .mul (.bin .lt (.var 3) (.var 0))
        (.bin .mod (.bin .shl (.var 6) (.var 10)) (.var 5))))),
    (9, .bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 7))
      (.bin .mul (.bin .lt (.var 3) (.var 0))
        (.bin .mod (.bin .shr (.var 2) (.var 3)) (.var 5))))),
    (9, .bin .add (.var 9) (.bin .mul (.bin .eq (.var 1) (.const 8))
      (.bin .lt (.var 2) (.var 3))))]
  have hBodyEq : diagStepRAMALU08Body = seqMini (dgSets steps)
      (seqMini ((MiniExpr.var 9 : MiniExpr 12).compile 0) freeFrameProg) := by
    change dgSeqs ((steps.map fun p : Fin 12 × MiniExpr 12 => dgSet p.1 p.2) ++
      [seqMini ((MiniExpr.var 9 : MiniExpr 12).compile 0) freeFrameProg]) = _
    exact dgSeqs_append _ _ (by dsimp only [steps]; exact List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _)
  have hSets : MiniStateOk lib (dgSets steps) cfg dataBits witBits (MF (E 0 0 0 0 0 0 0) vs cs 0)
      (MF (E powW yM zM bV a8 shlSafe 0) vs cs 710) 340 := by
    refine dgSetsPure_ok steps (by dsimp only [steps, dgSetsMem, MiniExpr.memCost]; decide)
      (by dsimp only [steps, dgSetsTime, MiniExpr.timeCost]; decide)
      (by dsimp only [diagStepRAMALU08BodyMem] at hs0Max
          dsimp only [steps, dgSetsMem, MiniExpr.memCost]; omega) (fun _ _ => ?_)
    dsimp only [steps]
    have hsh : 1 <<< w = powW := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hmw : ∀ a, miniBinEval .mod a powW = a % powW :=
      fun _ => if_neg (Nat.ne_of_gt hwPos)
    have hbA : v0 < 2 ^ cfg.W ∧ a1 < 2 ^ cfg.W ∧ a2 < 2 ^ cfg.W ∧ a3 < 2 ^ cfg.W ∧
        a4 < 2 ^ cfg.W ∧ a5 < 2 ^ cfg.W ∧ a6 < 2 ^ cfg.W ∧ a7 < 2 ^ cfg.W ∧
        v1 < 2 ^ cfg.W ∧ v2 < 2 ^ cfg.W ∧ v3 < 2 ^ cfg.W ∧ v4 < 2 ^ cfg.W ∧
        v5 < 2 ^ cfg.W ∧ v6 < 2 ^ cfg.W ∧ v7 < 2 ^ cfg.W ∧ v8 < 2 ^ cfg.W := by
      dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, a0] at ha8W ⊢; omega
    have hshlMod : (if rz < w then 1 else 0) * ((yM <<< shlSafe) % powW) < 2 ^ cfg.W :=
      lt_of_le_of_lt (mul_le_of_le_one_left (Nat.zero_le _) (by split_ifs <;> omega))
        (lt_trans (Nat.mod_lt _ hwPos) hPowW)
    have hshrMod : (if rz < w then 1 else 0) * ((ry >>> rz) % powW) < 2 ^ cfg.W :=
      lt_of_le_of_lt (mul_le_of_le_one_left (Nat.zero_le _) (by split_ifs <;> omega))
        (lt_trans (Nat.mod_lt _ hwPos) hPowW)
    refine dgSets_cons_eq (env' := E powW 0 0 0 0 0 0)
      (by exact ⟨oSl, cW1, trivial, Or.inr (by change 1 <<< w < 2 ^ cfg.W; rw [hsh]; exact hPowW)⟩)
      (by exact fin12_ext rfl rfl rfl rfl rfl hsh rfl rfl rfl rfl rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM 0 0 0 0 0)
      (by exact ⟨oMd, trivial, trivial, trivial⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl (hmw ry) rfl rfl rfl rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM 0 0 0 0)
      (by exact ⟨oMd, trivial, trivial, trivial⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl (hmw rz) rfl rfl rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV 0 0 0)
      (by exact ⟨oMd, trivial, trivial, trivial⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl (hmw imm) rfl rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV 0 shlSafe 0)
      (by exact ⟨oMl, ⟨oLt, trivial, trivial, trivial⟩, trivial,
        lt_of_le_of_lt (mul_le_of_le_one_left (Nat.zero_le _) (by
          change (if rz < w then 1 else 0) ≤ 1; split_ifs <;> omega)) hrzW⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV a0 shlSafe 0)
      (by exact ⟨oMl, ⟨oEq, trivial, cW0, trivial⟩, trivial, hbA.1⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV a1 shlSafe 0)
      (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW1, trivial⟩, trivial, hbA.2.2.2.2.2.2.2.2.1⟩,
        hbA.2.1⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV a2 shlSafe 0)
      (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
        ⟨oMd, ⟨oAd, trivial, trivial, lt_trans (by
          change yM + zM < 2 ^ (w + 1); rw [pow_succ]; dsimp only [yM, zM, powW]
          have := Nat.mod_lt rz hwPos; omega) hPowW1⟩, trivial, trivial⟩,
        by change (if op = 2 then 1 else 0) * miniBinEval .mod (yM + zM) powW < 2 ^ cfg.W
           rw [hmw]; exact hbA.2.2.2.2.2.2.2.2.2.1⟩,
        by change a1 + (if op = 2 then 1 else 0) * miniBinEval .mod (yM + zM) powW < 2 ^ cfg.W
           rw [hmw]; exact hbA.2.2.1⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by change a1 + _ * miniBinEval .mod _ powW = a2; rw [hmw]; rfl) rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV a3 shlSafe 0)
      (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
        ⟨oMd, ⟨oAd, trivial, ⟨oSb, trivial, trivial, trivial⟩, lt_trans (by
          change yM + (powW - zM) < 2 ^ (w + 1); rw [pow_succ']; dsimp only [powW]; omega) hPowW1⟩,
          trivial, trivial⟩,
        by change (if op = 3 then 1 else 0) * miniBinEval .mod _ powW < 2 ^ cfg.W
           rw [hmw]; exact hbA.2.2.2.2.2.2.2.2.2.2.1⟩,
        by change a2 + _ * miniBinEval .mod _ powW < 2 ^ cfg.W; rw [hmw]; exact hbA.2.2.2.1⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by change a2 + _ * miniBinEval .mod _ powW = a3; rw [hmw]; rfl) rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV a4 shlSafe 0)
      (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
        ⟨oBa, trivial, trivial, trivial⟩, hbA.2.2.2.2.2.2.2.2.2.2.2.1⟩, hbA.2.2.2.2.1⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV a5 shlSafe 0)
      (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
        ⟨oBx, trivial, trivial, trivial⟩, hbA.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, hbA.2.2.2.2.2.1⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV a6 shlSafe 0)
      (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
        ⟨oMl, ⟨oLt, trivial, trivial, trivial⟩, ⟨oMd, ⟨oSl, trivial, trivial, Or.inr hshlW⟩,
          trivial, trivial⟩,
        by change (if rz < w then 1 else 0) * miniBinEval .mod _ powW < 2 ^ cfg.W
           rw [hmw]; exact hshlMod⟩,
        by change _ * (_ * miniBinEval .mod _ powW) < 2 ^ cfg.W
           rw [hmw]; exact hbA.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        by change a5 + _ * (_ * miniBinEval .mod _ powW) < 2 ^ cfg.W
           rw [hmw]; exact hbA.2.2.2.2.2.2.1⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by change a5 + _ * (_ * miniBinEval .mod _ powW) = a6; rw [hmw]; rfl) rfl rfl) ?_
    refine dgSets_cons_eq (env' := E powW yM zM bV a7 shlSafe 0)
      (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
        ⟨oMl, ⟨oLt, trivial, trivial, trivial⟩, ⟨oMd, ⟨oSr, trivial, trivial, trivial⟩,
          trivial, trivial⟩,
        by change (if rz < w then 1 else 0) * miniBinEval .mod _ powW < 2 ^ cfg.W
           rw [hmw]; exact hshrMod⟩,
        by change _ * (_ * miniBinEval .mod _ powW) < 2 ^ cfg.W
           rw [hmw]; exact hbA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        by change a6 + _ * (_ * miniBinEval .mod _ powW) < 2 ^ cfg.W
           rw [hmw]; exact hbA.2.2.2.2.2.2.2.1⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by change a6 + _ * (_ * miniBinEval .mod _ powW) = a7; rw [hmw]; rfl) rfl rfl) ?_
    exact dgSets_cons_eq (env' := E powW yM zM bV a8 shlSafe 0)
      (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
        ⟨oLt, trivial, trivial, trivial⟩, hbA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ha8W⟩)
      (fin12_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ⟨trivial, rfl⟩
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 9 : MiniExpr 12).compile 0) freeFrameProg)
      cfg dataBits witBits (MF (E powW yM zM bV a8 shlSafe 0) vs cs 710)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 12) ms0 s' ∧
        s'.mem.length ≤ ms0.mem.length + diagStepRAMALU08BodyMem ∧
        DiagALU08Post [w, op, ry, rz, imm] res) 12 :=
    miniStateOk_mono (fun _ h => h) (fun _ ⟨res, hok, hfr, hml, hp⟩ =>
        ⟨res, hok, hfr, by dsimp only [diagStepRAMALU08BodyMem]; omega, hp⟩) le_rfl
      (dgReturn_ok (lib := lib) (cfg := cfg) (Mut := Mut) (OuterMut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 12) (s0 := ms0)
        (vs := vs) (cs := cs) (e := (.var 9 : MiniExpr 12)) (args := [w, op, ry, rz, imm])
        (PostMem := fun _ a _ res => DiagALU08Post a res) (Δ := 710) (maxMemRet := 16)
        (maxT := 12) (fun _ h => h) hMutB (by decide) (by decide) (fun _ hf => by
          have := hf.2.2; dsimp only [diagStepRAMALU08BodyMem] at hs0Max
          dsimp only [MiniExpr.memCost]
          exact ⟨_, hf, trivial, by omega, fun _ _ => ⟨w, op, ry, rz, imm, rfl, by
            dsimp only [MiniExpr.eval, E, diagALU08Env]; rw [hValEq]⟩⟩))
  rw [hBodyEq] at hrel hlen hcont; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hSets hRet)) hext hc hrel hlen hpc hf0 hcont
/-! ### 9. `diagStepRAMPhase5` (`stepRAMMicro` execute phase, `ph = 5`) -/
/-- Pure 9-word result tuple `[ok, doWrite, newVal, pcOut, padOut, pReg, pAddr, pWrite, pVal]`
for `stepRAMMicro` execute phase (`ph = 5`, `¬padded`, `rx,ry,rz < 16`). -/
def diagPhase5Out (w R A u ch pc op regX regY regZ imm rv : ℕ) (idx : ℕ) : ℕ :=
  let powW := 2 ^ w; let pcNext := pc + 5; let pcOk := if pcNext < powW then 1 else 0
  let ch0 := if ch = 0 then 1 else 0; let yM := regY % powW; let xM := regX % powW
  let b := imm % powW; let tgt13 := if regX = 0 then b else pcNext
  let ok := if op < 9 then ch0 * pcOk
    else if op = 9 then ch0 * (if regY < R * A then 1 else 0) * pcOk
    else if op = 10 then ch0 * pcOk else if op = 11 then ch0 * pcOk
    else if op = 12 then ch0 * (if regY < R * u / 16 then 1 else 0) *
      (if regX < 2 then 1 else 0) * pcOk
    else if op = 13 then ch0 * (if tgt13 < powW then 1 else 0)
    else if op = 14 then pcOk else if op = 15 then ch0 else 0
  let doWrite := if op < 9 ∨ op = 9 ∨ op = 10 ∨ op = 14 then 1 else 0
  let newVal := if op < 9 then diagALU08Val w op regY regZ imm
    else if op = 9 ∨ op = 10 then rv % powW else if op = 14 then ch else 0
  let pcOut := if op < 9 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 14 then pcNext
    else if op = 13 then tgt13 else 0
  let padOut := if op = 15 then 1 else 0
  let pReg := if op = 9 then 0 else if op = 10 ∨ op = 11 then 1 else if op = 12 then 2
    else if op < 9 ∨ op = 13 ∨ op = 14 ∨ op = 15 then 3 else 0
  let pAddr := if op = 9 ∨ op = 12 then regY else if op = 10 ∨ op = 11 then yM else 0
  let pWrite := if op = 11 ∨ op = 12 then 1 else 0
  let pVal := if op = 9 ∨ op = 10 then rv else if op = 11 then xM else if op = 12 then regX else 0
  match idx with
  | 0 => ok | 1 => doWrite | 2 => newVal | 3 => pcOut | 4 => padOut
  | 5 => pReg | 6 => pAddr | 7 => pWrite | 8 => pVal | _ => 0
private theorem diagPhase5Out_0_le1 (w R A u ch pc op regX regY regZ imm rv : ℕ) :
    diagPhase5Out w R A u ch pc op regX regY regZ imm rv 0 ≤ 1 := by
  dsimp only [diagPhase5Out]
  by_cases h0 : op < 9
  · rw [if_pos h0]; exact mul_le1 (ite01_le1 _) (ite01_le1 _)
  rw [if_neg h0]; by_cases h9 : op = 9
  · rw [if_pos h9]; exact mul_le1 (mul_le1 (ite01_le1 _) (ite01_le1 _)) (ite01_le1 _)
  rw [if_neg h9]; by_cases h10 : op = 10
  · rw [if_pos h10]; exact mul_le1 (ite01_le1 _) (ite01_le1 _)
  rw [if_neg h10]; by_cases h11 : op = 11
  · rw [if_pos h11]; exact mul_le1 (ite01_le1 _) (ite01_le1 _)
  rw [if_neg h11]; by_cases h12 : op = 12
  · rw [if_pos h12]
    exact mul_le1 (mul_le1 (mul_le1 (ite01_le1 _) (ite01_le1 _)) (ite01_le1 _)) (ite01_le1 _)
  rw [if_neg h12]; by_cases h13 : op = 13
  · rw [if_pos h13]; exact mul_le1 (ite01_le1 _) (ite01_le1 _)
  rw [if_neg h13]; by_cases h14 : op = 14
  · rw [if_pos h14]; exact ite01_le1 _
  rw [if_neg h14]; by_cases h15 : op = 15
  · rw [if_pos h15]; exact ite01_le1 _
  rw [if_neg h15]; exact Nat.zero_le _
theorem stepRAMMicro_phase5_iff {w R A u rowNum ch rv : ℕ} {st : RAMState}
    (hnp : st.padded = false) (hnh : st.halted = none) (hph : st.phase.val = 5)
    (hch : ch < 2) (hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16) : let op := st.buf 0
    let rx : Fin 16 := ⟨st.buf 1, hxyz.1⟩; let ry : Fin 16 := ⟨st.buf 2, hxyz.2.1⟩
    let rz : Fin 16 := ⟨st.buf 3, hxyz.2.2⟩
    let out := diagPhase5Out w R A u ch st.pc op (st.regs rx) (st.regs ry) (st.regs rz)
      (st.buf 4) rv
    (out 0 = 1 ↔ (stepRAMMicro w R A u rowNum (ch == 1) rv st).isSome) ∧
    (∀ st' p', stepRAMMicro w R A u rowNum (ch == 1) rv st = some (st', p') →
      (∀ r : Fin 16, st'.regs r =
        if out 4 = 1 then 0 else if out 1 = 1 ∧ r = rx then out 2 else st.regs r) ∧
      st'.pc = out 3 ∧ st'.phase.val = 0 ∧ (∀ b : Fin 5, st'.buf b = 0) ∧
      st'.padded = (out 4 = 1) ∧ (st'.halted = some true ↔ st'.padded = true) ∧
      memRegionRank p'.reg = out 5 ∧ p'.addr = out 6 ∧ p'.rowNum = rowNum ∧
      (if p'.isWrite then 1 else 0) = out 7 ∧ p'.val = out 8) := by
  intro op rx ry rz out; dsimp only [stepRAMMicro]
  rw [if_neg (by simp [hnp]), if_neg (by simp [hnh]), dif_neg (by omega)]
  rw [show out = diagPhase5Out w R A u ch st.pc (st.buf 0)
    (st.regs rx) (st.regs ry) (st.regs rz) (st.buf 4) rv from rfl]
  clear out op; dsimp only [diagPhase5Out]; generalize st.buf 0 = b0
  by_cases h08 : b0 < 9
  · have h08' : b0 = 0 ∨ b0 = 1 ∨ b0 = 2 ∨ b0 = 3 ∨ b0 = 4 ∨ b0 = 5 ∨ b0 = 6 ∨ b0 = 7 ∨
        b0 = 8 := by omega
    rcases (by omega : ch = 0 ∨ ch = 1) with rfl | rfl
    · by_cases hpc : st.pc + 5 < 2 ^ w
      · rcases h08' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [decodeRAMOpcode, diagALU08Val, ramWordMask, memRegionRank];
           simp [hxyz, hpc, rx, ry, rz, Function.update])
      · rcases h08' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [decodeRAMOpcode]; simp [hxyz, hpc])
    · rcases h08' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [decodeRAMOpcode]; simp [hxyz])
  · by_cases h16 : b0 < 16
    · have h915 : b0 = 9 ∨ b0 = 10 ∨ b0 = 11 ∨ b0 = 12 ∨
          b0 = 13 ∨ b0 = 14 ∨ b0 = 15 := by omega
      dsimp only [rx, ry, rz]
      have hm4 := Nat.mod_lt (st.buf 4) (Nat.two_pow_pos w)
      rcases h915 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (by omega : ch = 0 ∨ ch = 1) with rfl | rfl <;>
          by_cases h1 : st.regs ⟨st.buf 2, hxyz.2.1⟩ < R * A <;>
          by_cases h2 : st.pc + 5 < 2 ^ w <;>
          simp [decodeRAMOpcode, ramWordMask, memRegionRank, hxyz, h1, h2, Function.update]
      · rcases (by omega : ch = 0 ∨ ch = 1) with rfl | rfl <;>
          by_cases h2 : st.pc + 5 < 2 ^ w <;>
          simp [decodeRAMOpcode, ramWordMask, memRegionRank, hxyz, h2, Function.update]
      · rcases (by omega : ch = 0 ∨ ch = 1) with rfl | rfl <;>
          by_cases h2 : st.pc + 5 < 2 ^ w <;>
          simp [decodeRAMOpcode, ramWordMask, memRegionRank, hxyz, h2]
      · rcases (by omega : ch = 0 ∨ ch = 1) with rfl | rfl <;>
          by_cases h1 : st.regs ⟨st.buf 2, hxyz.2.1⟩ < R * u / 16 <;>
          by_cases h2 : st.regs ⟨st.buf 1, hxyz.1⟩ < 2 <;>
          by_cases h3 : st.pc + 5 < 2 ^ w <;>
          simp [decodeRAMOpcode, memRegionRank, hxyz, h1, h2, h3]
      · rcases (by omega : ch = 0 ∨ ch = 1) with rfl | rfl <;>
          by_cases h1 : st.regs ⟨st.buf 1, hxyz.1⟩ = 0 <;>
          by_cases h2 : st.pc + 5 < 2 ^ w <;>
          simp [decodeRAMOpcode, ramWordMask, memRegionRank, hxyz, h1, h2, hm4]
      · rcases (by omega : ch = 0 ∨ ch = 1) with rfl | rfl <;>
          by_cases h2 : st.pc + 5 < 2 ^ w <;>
          simp [decodeRAMOpcode, memRegionRank, hxyz, h2, Function.update]
      · rcases (by omega : ch = 0 ∨ ch = 1) with rfl | rfl <;>
          simp [decodeRAMOpcode, memRegionRank, hxyz]
    · by_cases h16' : b0 = 16
      · subst h16'; simp [decodeRAMOpcode, hxyz]
      · have hn : b0 = (b0 - 17) + 17 := by omega
        have hnone : decodeRAMOpcode b0 = none := by
          rw [hn]; rcases b0 - 17 with _ | _ <;> rfl
        have h0 : ¬ b0 < 9 ∧ b0 ≠ 9 ∧ b0 ≠ 10 ∧ b0 ≠ 11 ∧
            b0 ≠ 12 ∧ b0 ≠ 13 ∧ b0 ≠ 14 ∧ b0 ≠ 15 := by omega
        simp [hnone, h0]
def diagStepRAMPhase5PreSteps : List (Fin 29 × MiniExpr 29) := [
  (13, .bin .shl (.const 1) (.var 0)), (14, .bin .add (.var 5) (.const 5)),
  (15, .bin .lt (.var 14) (.var 13))]
def diagStepRAMPhase5PostSteps : List (Fin 29 × MiniExpr 29) :=
  let isOp (k : ℕ) : MiniExpr 29 := .bin .eq (.var 6) (.const k)
  let is08 : MiniExpr 29 := .bin .lt (.var 6) (.const 9)
  [ (17, .bin .eq (.var 4) (.const 0)),
    (18, .bin .add (.bin .mul (.bin .eq (.var 7) (.const 0)) (.bin .mod (.var 10) (.var 13)))
      (.bin .mul (.bin .sub (.const 1) (.bin .eq (.var 7) (.const 0))) (.var 14))),
    (28, .bin .mul (.var 1) (.var 2)), (19, .bin .mul is08 (.bin .mul (.var 17) (.var 15))),
    (19, .bin .add (.var 19) (.bin .mul (isOp 9)
      (.bin .mul (.var 17) (.bin .mul (.bin .lt (.var 8) (.var 28)) (.var 15))))),
    (19, .bin .add (.var 19) (.bin .mul (.bin .add (isOp 10) (isOp 11))
      (.bin .mul (.var 17) (.var 15)))), (28, .bin .div (.bin .mul (.var 1) (.var 3)) (.const 16)),
    (19, .bin .add (.var 19) (.bin .mul (isOp 12)
      (.bin .mul (.var 17) (.bin .mul (.bin .lt (.var 8) (.var 28))
        (.bin .mul (.bin .lt (.var 7) (.const 2)) (.var 15)))))),
    (19, .bin .add (.var 19) (.bin .mul (isOp 13)
      (.bin .mul (.var 17) (.bin .lt (.var 18) (.var 13))))),
    (19, .bin .add (.var 19) (.bin .mul (isOp 14) (.var 15))),
    (19, .bin .add (.var 19) (.bin .mul (isOp 15) (.var 17))),
    (20, .bin .add is08 (.bin .add (isOp 9) (.bin .add (isOp 10) (isOp 14)))),
    (21, .bin .add (.bin .mul is08 (.var 16))
      (.bin .add (.bin .mul (.bin .add (isOp 9) (isOp 10)) (.bin .mod (.var 11) (.var 13)))
        (.bin .mul (isOp 14) (.var 4)))),
    (22, .bin .add (.bin .mul (.bin .add is08 (.bin .add (isOp 9) (.bin .add (isOp 10)
        (.bin .add (isOp 11) (.bin .add (isOp 12) (isOp 14)))))) (.var 14))
      (.bin .mul (isOp 13) (.var 18))), (23, isOp 15), (24, .bin .add (.bin .mul (.bin .add is08
        (.bin .add (isOp 13) (.bin .add (isOp 14) (isOp 15)))) (.const 3))
      (.bin .add (.bin .add (isOp 10) (isOp 11)) (.bin .mul (isOp 12) (.const 2)))),
    (25, .bin .add (.bin .mul (.bin .add (isOp 9) (isOp 12)) (.var 8))
      (.bin .mul (.bin .add (isOp 10) (isOp 11)) (.bin .mod (.var 8) (.var 13)))),
    (26, .bin .add (isOp 11) (isOp 12)),
    (27, .bin .add (.bin .mul (.bin .add (isOp 9) (isOp 10)) (.var 11))
      (.bin .add (.bin .mul (isOp 11) (.bin .mod (.var 7) (.var 13)))
        (.bin .mul (isOp 12) (.var 7))))]
def diagStepRAMPhase5Stores : List (MiniExpr 29 × MiniExpr 29) :=
  (List.finRange 9).map fun k => (.const k.1, .var ⟨19 + k.1, by omega⟩)
/-- Helper subroutine computing the 9-word execute-phase output tuple `[ok, ...]`
into a freshly allocated 9-word buffer. -/
def diagStepRAMPhase5Body (offALU08 : ℕ) : List MiniInstr := dgSeqs [
  dgAlloc (12 : Fin 29) (.const 9), dgSets diagStepRAMPhase5PreSteps,
  dgCall offALU08 (16 : Fin 29) [.var 0, .var 6, .var 8, .var 9, .var 10],
  dgSets diagStepRAMPhase5PostSteps, dgStores 12 diagStepRAMPhase5Stores,
  seqMini ((MiniExpr.var 12 : MiniExpr 29).compile 0) freeFrameProg]
def diagStepRAMPhase5Code (offALU08 : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 12 29) (diagStepRAMPhase5Body offALU08)
def diagStepRAMPhase5BodyMem : ℕ := 3800
def diagStepRAMPhase5BodyTime : ℕ := 1600
def diagStepRAMPhase5Mem : ℕ := 29 + 4 + 14 * 12 + diagStepRAMPhase5BodyMem
def diagStepRAMPhase5Time : ℕ := 2 + 6 * 12 + diagStepRAMPhase5BodyTime
def DiagPhase5Pre (cfg : MiniCfg) (args : List ℕ) : Prop :=
  ∃ w R A u ch pc op rx ry rz imm rv, args = [w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv] ∧
    1 ≤ w ∧ 2 * w + 5 < cfg.W ∧ R * A < 2 ^ cfg.W ∧ R * u < 2 ^ cfg.W ∧
    ch < 2 ∧ pc < 2 ^ w ∧ op < 2 ^ cfg.W ∧ rx < 2 ^ cfg.W ∧ ry < 2 ^ cfg.W ∧
    rz < 2 ^ cfg.W ∧ imm < 2 ^ cfg.W ∧ rv < 2 ^ cfg.W
def DiagPhase5Post (cfg : MiniCfg) (m0 : List ℕ) (args : List ℕ) (m1 : List ℕ)
    (res : List ℕ) : Prop :=
  ∃ w R A u ch pc op rx ry rz imm rv p5Ptr,
    args = [w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv] ∧ res = [p5Ptr] ∧
    m0.length ≤ p5Ptr ∧ p5Ptr + 9 ≤ m1.length ∧ (∀ t, t < 9 → p5Ptr + t ≠ cfg.M) ∧
    (∀ t, t < 9 → m1.getD (p5Ptr + t) 0 = diagPhase5Out w R A u ch pc op rx ry rz imm rv t)
private def mk29 (E : Fin 29 → ℕ) (a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : ℕ)
    (j : Fin 29) : ℕ :=
  if j.1 = 17 then a17 else if j.1 = 18 then a18 else if j.1 = 19 then a19
  else if j.1 = 20 then a20 else if j.1 = 21 then a21 else if j.1 = 22 then a22
  else if j.1 = 23 then a23 else if j.1 = 24 then a24 else if j.1 = 25 then a25
  else if j.1 = 26 then a26 else if j.1 = 27 then a27 else if j.1 = 28 then a28 else E j
private theorem mk29_ext (f g : Fin 29 → ℕ)
    (h17 : f 17 = g 17) (h18 : f 18 = g 18) (h19 : f 19 = g 19) (h20 : f 20 = g 20)
    (h21 : f 21 = g 21) (h22 : f 22 = g 22) (h23 : f 23 = g 23) (h24 : f 24 = g 24)
    (h25 : f 25 = g 25) (h26 : f 26 = g 26) (h27 : f 27 = g 27) (h28 : f 28 = g 28)
    (hlo : ∀ k, (hk : k < 17) → f ⟨k, by omega⟩ = g ⟨k, by omega⟩) : f = g := by
  funext ⟨k, hk⟩
  by_cases h : k < 17; · exact hlo k h
  have : 17 ≤ k := by omega
  interval_cases k
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
private def diagPhase5F19 (w R A u ch pc op rx ry rz imm rv p5 : ℕ) : Fin 29 → ℕ :=
  let powW := 2 ^ w; let pcNext := pc + 5; let pcOk := if pcNext < powW then 1 else 0
  let ch0 := if ch = 0 then 1 else 0
  let tgt13 := (if rx = 0 then 1 else 0) * (imm % powW) +
    (1 - if rx = 0 then 1 else 0) * pcNext
  let val08 := diagALU08Val w op ry rz imm
  let E3 : Fin 29 → ℕ := fun j => ([w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv,
    p5, powW, pcNext, pcOk, val08] : List ℕ).getD j.1 0
  let is08 := if op < 9 then 1 else 0; let isOp : ℕ → ℕ := fun k => if op = k then 1 else 0
  let yM := ry % powW; let xM := rx % powW; let ru16 := R * u / 16
  let ok0 := is08 * (ch0 * pcOk)
  let ok1 := ok0 + isOp 9 * (ch0 * ((if ry < R * A then 1 else 0) * pcOk))
  let ok2 := ok1 + (isOp 10 + isOp 11) * (ch0 * pcOk)
  let ok3 := ok2 + isOp 12 * (ch0 * ((if ry < ru16 then 1 else 0) *
    ((if rx < 2 then 1 else 0) * pcOk)))
  let ok4 := ok3 + isOp 13 * (ch0 * (if tgt13 < powW then 1 else 0))
  let ok5 := ok4 + isOp 14 * pcOk; let ok6 := ok5 + isOp 15 * ch0
  let dwV := is08 + (isOp 9 + (isOp 10 + isOp 14))
  let nvV := is08 * val08 + ((isOp 9 + isOp 10) * (rv % powW) + isOp 14 * ch)
  let poV := (is08 + (isOp 9 + (isOp 10 + (isOp 11 + (isOp 12 + isOp 14))))) * pcNext +
    isOp 13 * tgt13
  let prV := (is08 + (isOp 13 + (isOp 14 + isOp 15))) * 3 + ((isOp 10 + isOp 11) + isOp 12 * 2)
  let paV := (isOp 9 + isOp 12) * ry + (isOp 10 + isOp 11) * yM
  let pvV := (isOp 9 + isOp 10) * rv + (isOp 11 * xM + isOp 12 * rx)
  mk29 E3 ch0 tgt13 ok6 dwV nvV poV (isOp 15) prV paV (isOp 11 + isOp 12) pvV ru16
private theorem diagPhase5_f19_vals (w R A u ch pc op rx ry rz imm rv p5 k : ℕ) (hk : k < 9) :
    diagPhase5F19 w R A u ch pc op rx ry rz imm rv p5 ⟨19 + k, by omega⟩ =
    diagPhase5Out w R A u ch pc op rx ry rz imm rv k := by
  rcases (by omega : op < 9 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨
      op = 15 ∨ 15 < op) with h08 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h16
  · have hne : op ≠ 9 ∧ op ≠ 10 ∧ op ≠ 11 ∧ op ≠ 12 ∧ op ≠ 13 ∧ op ≠ 14 ∧ op ≠ 15 := by omega
    interval_cases k <;> simp [diagPhase5F19, mk29, diagPhase5Out, h08, hne]
  · interval_cases k <;> simp [diagPhase5F19, mk29, diagPhase5Out]
  · interval_cases k <;> simp [diagPhase5F19, mk29, diagPhase5Out]
  · interval_cases k <;> simp [diagPhase5F19, mk29, diagPhase5Out]
  · interval_cases k <;> simp [diagPhase5F19, mk29, diagPhase5Out]
  · by_cases h : rx = 0 <;> interval_cases k <;> simp [diagPhase5F19, mk29, diagPhase5Out, h]
  · interval_cases k <;> simp [diagPhase5F19, mk29, diagPhase5Out]
  · interval_cases k <;> simp [diagPhase5F19, mk29, diagPhase5Out]
  · have hne : ¬ op < 9 ∧ op ≠ 9 ∧ op ≠ 10 ∧ op ≠ 11 ∧ op ≠ 12 ∧ op ≠ 13 ∧ op ≠ 14 ∧
        op ≠ 15 := by omega
    interval_cases k <;> simp [diagPhase5F19, mk29, diagPhase5Out, hne]
private theorem diagPhase5_post_safe {cfg : MiniCfg} {witBits : ℕ → Bool} {fp : ℕ}
    {w R A u ch pc op rx ry rz imm rv p5 : ℕ} {m : List ℕ}
    (hRA : R * A < 2 ^ cfg.W) (hRu : R * u < 2 ^ cfg.W) (hch : ch < 2)
    (hrxW : rx < 2 ^ cfg.W) (hryW : ry < 2 ^ cfg.W) (hrvW : rv < 2 ^ cfg.W)
    (hPowW : 2 ^ w < 2 ^ cfg.W) (hpcNW : pc + 5 < 2 ^ cfg.W)
    (hval08W : diagALU08Val w op ry rz imm < 2 ^ cfg.W)
    (htgtW : (if rx = 0 then 1 else 0) * (imm % 2 ^ w) +
      (1 - if rx = 0 then 1 else 0) * (pc + 5) < 2 ^ cfg.W) :
    let powW := 2 ^ w; let pcNext := pc + 5; let pcOk := if pcNext < powW then 1 else 0
    let val08 := diagALU08Val w op ry rz imm
    let E3 : Fin 29 → ℕ := fun j => ([w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv,
      p5, powW, pcNext, pcOk, val08] : List ℕ).getD j.1 0
    dgSetsSafe cfg witBits fp m E3 diagStepRAMPhase5PostSteps ∧
    dgSetsEval cfg witBits m E3 diagStepRAMPhase5PostSteps =
      diagPhase5F19 w R A u ch pc op rx ry rz imm rv p5 := by
  intro powW pcNext pcOk val08 E3
  have hwPos : 0 < powW := Nat.two_pow_pos w
  let ch0 := if ch = 0 then 1 else 0
  let tgt13 := (if rx = 0 then 1 else 0) * (imm % powW) + (1 - if rx = 0 then 1 else 0) * pcNext
  let is08 := if op < 9 then 1 else 0; let isOp : ℕ → ℕ := fun k => if op = k then 1 else 0
  let yM := ry % powW; let xM := rx % powW; let ru16 := R * u / 16
  let ok0 := is08 * (ch0 * pcOk)
  let ok1 := ok0 + isOp 9 * (ch0 * ((if ry < R * A then 1 else 0) * pcOk))
  let ok2 := ok1 + (isOp 10 + isOp 11) * (ch0 * pcOk)
  let ok3 := ok2 + isOp 12 * (ch0 * ((if ry < ru16 then 1 else 0) *
    ((if rx < 2 then 1 else 0) * pcOk)))
  let ok4 := ok3 + isOp 13 * (ch0 * (if tgt13 < powW then 1 else 0))
  let ok5 := ok4 + isOp 14 * pcOk; let ok6 := ok5 + isOp 15 * ch0
  let dwV := is08 + (isOp 9 + (isOp 10 + isOp 14))
  let nvV := is08 * val08 + ((isOp 9 + isOp 10) * (rv % powW) + isOp 14 * ch)
  let poV := (is08 + (isOp 9 + (isOp 10 + (isOp 11 + (isOp 12 + isOp 14))))) * pcNext +
    isOp 13 * tgt13
  let prV := (is08 + (isOp 13 + (isOp 14 + isOp 15))) * 3 + ((isOp 10 + isOp 11) + isOp 12 * 2)
  let paV := (isOp 9 + isOp 12) * ry + (isOp 10 + isOp 11) * yM
  let pvV := (isOp 9 + isOp 10) * rv + (isOp 11 * xM + isOp 12 * rx)
  let mk := mk29 E3
  have his08 : is08 ≤ 1 := ite01_le1 _; have hisOp : ∀ k, isOp k ≤ 1 := fun _ => ite01_le1 _
  have hch0 : ch0 ≤ 1 := ite01_le1 _; have hpcOk : pcOk ≤ 1 := ite01_le1 _
  have hSum : is08 + (isOp 9 + isOp 10 + isOp 11 + isOp 12 + isOp 13 + isOp 14 + isOp 15) ≤ 1 := by
    dsimp only [is08, isOp]; split_ifs <;> omega
  have bW : ∀ {a}, a ≤ 1 → a < 2 ^ cfg.W := fun ha => lt_of_le_of_lt ha cW1
  have hMulL : ∀ {a b}, a ≤ 1 → b < 2 ^ cfg.W → a * b < 2 ^ cfg.W := fun ha hb =>
    lt_of_le_of_lt ((Nat.mul_le_mul_right _ ha).trans (Nat.one_mul _).le) hb
  have hAddL : ∀ {a b x y}, a + b ≤ 1 → x < 2 ^ cfg.W → y < 2 ^ cfg.W →
      a * x + b * y < 2 ^ cfg.W := fun {a b _ _} hab hx hy => by
    rcases (by omega : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · simpa using hx
    · simpa using hy
  have m01 : ∀ {a b}, a ≤ 1 → b ≤ 1 → a * b ≤ 1 := Nat.mul_le_mul
  have hmodE : ∀ x, miniBinEval .mod x powW = x % powW := fun x => by
    dsimp only [miniBinEval]; simp only [Nat.ne_of_gt hwPos, ↓reduceIte]
  have hmodW : ∀ x, miniBinEval .mod x powW < 2 ^ cfg.W := fun x => by
    rw [hmodE]; exact lt_trans (Nat.mod_lt _ hwPos) hPowW
  have hML : ∀ {a b}, b ≤ 1 → a * b ≤ a := fun hb =>
    (Nat.mul_le_mul_left _ hb).trans (Nat.mul_one _).le
  have h0le : ok0 ≤ is08 := hML (m01 hch0 hpcOk)
  have h9le : ok1 ≤ ok0 + isOp 9 := Nat.add_le_add_left (hML (m01 hch0 (m01 (ite01_le1 _) hpcOk))) _
  have h10le : ok2 ≤ ok1 + (isOp 10 + isOp 11) := Nat.add_le_add_left (hML (m01 hch0 hpcOk)) _
  have h12le : ok3 ≤ ok2 + isOp 12 := Nat.add_le_add_left
    (hML (m01 hch0 (m01 (ite01_le1 _) (m01 (ite01_le1 _) hpcOk)))) _
  have h13le : ok4 ≤ ok3 + isOp 13 := Nat.add_le_add_left (hML (m01 hch0 (ite01_le1 _))) _
  have h14le : ok5 ≤ ok4 + isOp 14 := Nat.add_le_add_left (hML hpcOk) _
  have h15le : ok6 ≤ ok5 + isOp 15 := Nat.add_le_add_left (hML hch0) _
  have hloU : ∀ (f : Fin 29 → ℕ) (i : Fin 29) (v : ℕ), 17 ≤ i.1 →
      ∀ k (hk : k < 17), Function.update f i v ⟨k, by omega⟩ = f ⟨k, by omega⟩ :=
    fun _ _ _ hi _ hk => Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
  have hloM : ∀ {a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28} k (hk : k < 17),
      mk a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 ⟨k, by omega⟩ = E3 ⟨k, by omega⟩ :=
    fun k hk => by dsimp only [mk, mk29]; repeat rw [if_neg (by omega)]
  have hRx0 : (if rx = 0 then 1 else 0) + (1 - if rx = 0 then 1 else 0) ≤ 1 := by
    have := ite01_le1 (rx = 0); omega
  have hRx0c : 1 - (if rx = 0 then 1 else 0) ≤ 1 := by omega
  have hOk1 : ok1 ≤ 1 := by omega
  have hOk2 : ok2 ≤ 1 := by omega
  have hOk3 : ok3 ≤ 1 := by omega
  have hOk4 : ok4 ≤ 1 := by omega
  have hOk5 : ok5 ≤ 1 := by omega
  have hOk6 : ok6 ≤ 1 := by omega
  have h9_10 : isOp 9 + isOp 10 ≤ 1 := by omega
  have h9_12 : isOp 9 + isOp 12 ≤ 1 := by omega
  have h10_11 : isOp 10 + isOp 11 ≤ 1 := by omega
  have h10_14 : isOp 10 + isOp 14 ≤ 1 := by omega
  have h11_12 : isOp 11 + isOp 12 ≤ 1 := by omega
  have h12_14 : isOp 12 + isOp 14 ≤ 1 := by omega
  have h14_15 : isOp 14 + isOp 15 ≤ 1 := by omega
  have h9_10_14 : isOp 9 + (isOp 10 + isOp 14) ≤ 1 := by omega
  have h08_9_10_14 : is08 + (isOp 9 + (isOp 10 + isOp 14)) ≤ 1 := by omega
  have h910_14 : (isOp 9 + isOp 10) + isOp 14 ≤ 1 := by omega
  have h11_12_14 : isOp 11 + (isOp 12 + isOp 14) ≤ 1 := by omega
  have h10_11_12_14 : isOp 10 + (isOp 11 + (isOp 12 + isOp 14)) ≤ 1 := by omega
  have h9_14 : isOp 9 + (isOp 10 + (isOp 11 + (isOp 12 + isOp 14))) ≤ 1 := by omega
  have hPo : is08 + (isOp 9 + (isOp 10 + (isOp 11 + (isOp 12 + isOp 14)))) ≤ 1 := by omega
  have hPo13 : (is08 + (isOp 9 + (isOp 10 + (isOp 11 + (isOp 12 + isOp 14))))) + isOp 13 ≤ 1 :=
    by omega
  have h13_14_15 : isOp 13 + (isOp 14 + isOp 15) ≤ 1 := by omega
  have hPr0 : is08 + (isOp 13 + (isOp 14 + isOp 15)) ≤ 1 := by omega
  have hPr0m : (is08 + (isOp 13 + (isOp 14 + isOp 15))) * 3 ≤ 13 := by omega
  have hPr12m : isOp 12 * 2 ≤ 3 := by omega
  have hPrR : (isOp 10 + isOp 11) + isOp 12 * 2 ≤ 5 := by omega
  have hPrA : (is08 + (isOp 13 + (isOp 14 + isOp 15))) * 3 +
      ((isOp 10 + isOp 11) + isOp 12 * 2) ≤ 16 := by omega
  have hPa : (isOp 9 + isOp 12) + (isOp 10 + isOp 11) ≤ 1 := by omega
  dsimp only [diagStepRAMPhase5PostSteps]
  refine dgSets_cons_eq (env' := mk ch0 0 0 0 0 0 0 0 0 0 0 0)
    (by exact ⟨oEq, trivial, cW0, trivial⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 0 0 0 0 0 0 0 0 0 0) (by exact ⟨oAd,
      ⟨oMl, ⟨oEq, trivial, cW0, trivial⟩, ⟨oMd, trivial, trivial, trivial⟩,
        hMulL (ite01_le1 _) (hmodW _)⟩,
      ⟨oMl, ⟨oSb, cW1, ⟨oEq, trivial, cW0, trivial⟩, trivial⟩,
        trivial, hMulL hRx0c hpcNW⟩, hAddL hRx0 (hmodW _) hpcNW⟩)
    (by apply mk29_ext <;> first | rfl |
        (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk]) |
        (change (if rx = 0 then 1 else 0) * miniBinEval .mod imm powW +
          (1 - if rx = 0 then 1 else 0) * pcNext = tgt13; rw [hmodE])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 0 0 0 0 0 0 0 0 0 (R * A))
    (by exact ⟨oMl, trivial, trivial, hRA⟩) (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok0 0 0 0 0 0 0 0 0 (R * A))
    (by exact ⟨oMl, ⟨oLt, trivial, cW (by decide), trivial⟩,
      ⟨oMl, trivial, trivial, bW (m01 hch0 hpcOk)⟩, bW (m01 his08 (m01 hch0 hpcOk))⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok1 0 0 0 0 0 0 0 0 (R * A))
    (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
      ⟨oMl, trivial, ⟨oMl, ⟨oLt, trivial, trivial, trivial⟩, trivial,
          bW (m01 (ite01_le1 _) hpcOk)⟩,
        bW (m01 hch0 (m01 (ite01_le1 _) hpcOk))⟩,
      bW (m01 (hisOp 9) (m01 hch0 (m01 (ite01_le1 _) hpcOk)))⟩, bW hOk1⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok2 0 0 0 0 0 0 0 0 (R * A))
    (by exact ⟨oAd, trivial, ⟨oMl, ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
        ⟨oEq, trivial, cW (by decide), trivial⟩, bW h10_11⟩,
      ⟨oMl, trivial, trivial, bW (m01 hch0 hpcOk)⟩,
      bW (m01 h10_11 (m01 hch0 hpcOk))⟩, bW hOk2⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok2 0 0 0 0 0 0 0 0 ru16)
    (by exact ⟨oDv, ⟨oMl, trivial, trivial, hRu⟩, cW (by decide), trivial⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok3 0 0 0 0 0 0 0 0 ru16)
    (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
      ⟨oMl, trivial, ⟨oMl, ⟨oLt, trivial, trivial, trivial⟩,
          ⟨oMl, ⟨oLt, trivial, cW (by decide), trivial⟩, trivial, bW (m01 (ite01_le1 _) hpcOk)⟩,
          bW (m01 (ite01_le1 _) (m01 (ite01_le1 _) hpcOk))⟩,
        bW (m01 hch0 (m01 (ite01_le1 _) (m01 (ite01_le1 _) hpcOk)))⟩,
      bW (m01 (hisOp 12) (m01 hch0 (m01 (ite01_le1 _) (m01 (ite01_le1 _) hpcOk))))⟩,
      bW hOk3⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok4 0 0 0 0 0 0 0 0 ru16)
    (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩,
      ⟨oMl, trivial, ⟨oLt, trivial, trivial, trivial⟩, bW (m01 hch0 (ite01_le1 _))⟩,
      bW (m01 (hisOp 13) (m01 hch0 (ite01_le1 _)))⟩, bW hOk4⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok5 0 0 0 0 0 0 0 0 ru16)
    (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩, trivial,
      bW (m01 (hisOp 14) hpcOk)⟩, bW hOk5⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok6 0 0 0 0 0 0 0 0 ru16)
    (by exact ⟨oAd, trivial, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩, trivial,
      bW (m01 (hisOp 15) hch0)⟩, bW hOk6⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok6 dwV 0 0 0 0 0 0 0 ru16)
    (by exact ⟨oAd, ⟨oLt, trivial, cW (by decide), trivial⟩,
      ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
        ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩, ⟨oEq, trivial, cW (by decide), trivial⟩,
          bW h10_14⟩, bW h9_10_14⟩, bW h08_9_10_14⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok6 dwV nvV 0 0 0 0 0 0 ru16)
    (by exact ⟨oAd, ⟨oMl, ⟨oLt, trivial, cW (by decide), trivial⟩, trivial, hMulL his08 hval08W⟩,
      ⟨oAd, ⟨oMl, ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
          ⟨oEq, trivial, cW (by decide), trivial⟩, bW h9_10⟩,
        ⟨oMd, trivial, trivial, trivial⟩, hMulL h9_10 (hmodW _)⟩,
        ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩, trivial,
          hMulL (hisOp 14) (lt_trans hch cW2)⟩,
        hAddL h910_14 (hmodW _) (lt_trans hch cW2)⟩,
      by change is08 * val08 + ((isOp 9 + isOp 10) * miniBinEval .mod rv powW +
           isOp 14 * ch) < 2 ^ cfg.W
         rw [hmodE]
         rcases (by omega : is08 = 1 ∨ is08 = 0) with h | h
         · have hz : isOp 9 = 0 ∧ isOp 10 = 0 ∧ isOp 14 = 0 := by omega
           simpa [h, hz] using hval08W
         · rw [h, Nat.zero_mul, Nat.zero_add]
           exact hAddL h910_14 (lt_trans (Nat.mod_lt _ hwPos) hPowW) (lt_trans hch cW2)⟩)
    (by apply mk29_ext <;> first | rfl |
        (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk]) |
        (change is08 * val08 + ((isOp 9 + isOp 10) * miniBinEval .mod rv powW +
          isOp 14 * ch) = nvV; rw [hmodE])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok6 dwV nvV poV 0 0 0 0 0 ru16)
    (by exact ⟨oAd, ⟨oMl, ⟨oAd, ⟨oLt, trivial, cW (by decide), trivial⟩,
        ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
          ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
            ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
              ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
                ⟨oEq, trivial, cW (by decide), trivial⟩, bW h12_14⟩, bW h11_12_14⟩,
            bW h10_11_12_14⟩, bW h9_14⟩, bW hPo⟩, trivial, hMulL hPo hpcNW⟩,
      ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩, trivial, hMulL (hisOp 13) htgtW⟩,
      hAddL hPo13 hpcNW htgtW⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok6 dwV nvV poV (isOp 15) 0 0 0 0 ru16)
    (by exact ⟨oEq, trivial, cW (by decide), trivial⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok6 dwV nvV poV (isOp 15) prV 0 0 0 ru16)
    (by exact ⟨oAd, ⟨oMl, ⟨oAd, ⟨oLt, trivial, cW (by decide), trivial⟩,
        ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
          ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩, ⟨oEq, trivial, cW (by decide), trivial⟩,
            bW h14_15⟩, bW h13_14_15⟩, bW hPr0⟩, cW (by decide),
        lt_of_le_of_lt hPr0m (cW (k := 13) (by decide))⟩,
      ⟨oAd, ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩, ⟨oEq, trivial, cW (by decide), trivial⟩,
          bW h10_11⟩,
        ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩, cW (by decide),
          lt_of_le_of_lt hPr12m (cW (k := 3) (by decide))⟩,
        lt_of_le_of_lt hPrR (cW (k := 5) (by decide))⟩,
      lt_of_le_of_lt hPrA (cW (k := 16) (by decide))⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  refine dgSets_cons_eq (env' := mk ch0 tgt13 ok6 dwV nvV poV (isOp 15) prV paV 0 0 ru16)
    (by exact ⟨oAd, ⟨oMl, ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
          ⟨oEq, trivial, cW (by decide), trivial⟩, bW h9_12⟩,
        trivial, hMulL h9_12 hryW⟩,
      ⟨oMl, ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩, ⟨oEq, trivial, cW (by decide), trivial⟩,
          bW h10_11⟩,
        ⟨oMd, trivial, trivial, trivial⟩, hMulL h10_11 (hmodW _)⟩,
      hAddL hPa hryW (hmodW _)⟩)
    (by apply mk29_ext <;> first | rfl |
        (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk]) |
        (change (isOp 9 + isOp 12) * ry + (isOp 10 + isOp 11) * miniBinEval .mod ry powW = paV;
          rw [hmodE])) ?_
  refine dgSets_cons_eq
    (env' := mk ch0 tgt13 ok6 dwV nvV poV (isOp 15) prV paV (isOp 11 + isOp 12) 0 ru16)
    (by exact ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
      ⟨oEq, trivial, cW (by decide), trivial⟩, bW h11_12⟩)
    (by apply mk29_ext <;> first | rfl |
      (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk])) ?_
  exact dgSets_cons_eq (env' := diagPhase5F19 w R A u ch pc op rx ry rz imm rv p5)
    (by exact ⟨oAd, ⟨oMl, ⟨oAd, ⟨oEq, trivial, cW (by decide), trivial⟩,
          ⟨oEq, trivial, cW (by decide), trivial⟩, bW h9_10⟩,
        trivial, hMulL h9_10 hrvW⟩,
      ⟨oAd, ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩, ⟨oMd, trivial, trivial, trivial⟩,
          hMulL (hisOp 11) (hmodW _)⟩,
        ⟨oMl, ⟨oEq, trivial, cW (by decide), trivial⟩, trivial, hMulL (hisOp 12) hrxW⟩,
        hAddL h11_12 (hmodW _) hrxW⟩,
      by change (isOp 9 + isOp 10) * rv + (isOp 11 * miniBinEval .mod rx powW +
           isOp 12 * rx) < 2 ^ cfg.W
         rw [hmodE]
         rcases (by omega : isOp 9 + isOp 10 = 1 ∨ isOp 9 + isOp 10 = 0) with h | h
         · have hz : isOp 11 = 0 ∧ isOp 12 = 0 := by omega
           simpa [h, hz] using hrvW
         · rw [h, Nat.zero_mul, Nat.zero_add]
           exact hAddL h11_12 (lt_trans (Nat.mod_lt _ hwPos) hPowW) hrxW⟩)
    (by change Function.update _ 27 _ =
          mk ch0 tgt13 ok6 dwV nvV poV (isOp 15) prV paV (isOp 11 + isOp 12) pvV ru16
        apply mk29_ext <;> first | rfl |
        (intro k hk; rw [hloU _ _ _ (by decide) k hk, hloM k hk, hloM k hk]) |
        (change (isOp 9 + isOp 10) * rv + (isOp 11 * miniBinEval .mod rx powW +
          isOp 12 * rx) = pvV; rw [hmodE])) ⟨trivial, rfl⟩
theorem diagStepRAMPhase5_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {offALU08 : ℕ}
    (hALU08 : MiniSubSpec diagStepRAMALU08Code lib offALU08 cfg dataBits witBits
      (fun _ a => DiagALU08Pre cfg a) (fun _ a _ res => DiagALU08Post a res)
      (fun _ => diagStepRAMALU08Mem) (fun _ => diagStepRAMALU08Time)) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (diagStepRAMPhase5Code offALU08) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagPhase5Pre cfg args ∧ s.mem.length + diagStepRAMPhase5Mem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagStepRAMPhase5Mem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagPhase5Post cfg s.mem args s'.mem res)
        (fun _ => diagStepRAMPhase5Time) := by
  refine dgSub_execOk (PreMem := fun _ a => DiagPhase5Pre cfg a)
    (PostMem := fun m0 a m1 res => DiagPhase5Post cfg m0 a m1 res)
    (fun _ a ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h0 _ _ ⟨w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv, p5, ha, hr, hl0, hl2,
        hne, h9⟩ => ⟨w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv, p5, ha, hr, le_trans h0.1 hl0,
      hl2, hne, h9⟩) (fun _ => diagStepRAMPhase5BodyMem) (fun _ => diagStepRAMPhase5BodyTime)
    (fun Mut args vs cs fp s0 _ _ _ hMutB => ?_)
  intro code hext off ms0 b rem hc hrel hlen hpc
    ⟨hmEq, hf0, _, ⟨w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv, hargs, hw1, hwW, hRA, hRu,
      hch, hpcW, hopW, hrxW, hryW, hrzW, himmW, hrvW⟩, hs0Max⟩ hcont
  subst hmEq; subst hargs; have hwPos : 0 < 2 ^ w := pow_pos (by decide : 0 < 2) w
  have hPowW : 2 ^ w < 2 ^ cfg.W := cWp (by omega)
  have hPowW1 : 2 ^ (w + 1) < 2 ^ cfg.W := cWp (by omega)
  let p5Word := diagPhase5Out w R A u ch pc op rx ry rz imm rv
  let env0 : Fin 29 → ℕ := fun j =>
    ([w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv] : List ℕ).getD j.1 0
  let MF := MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 29 ms0
  have hAlloc : MiniStateOk lib (dgAlloc (12 : Fin 29) (.const 9)) cfg dataBits witBits
      (MF env0 vs cs 0) (fun s => ∃ p5, ms0.mem.length ≤ p5 ∧ (∀ t, t < 9 → p5 + t ≠ cfg.M) ∧
        MutFrameInv cfg (fun a => Mut a ∨ (p5 ≤ a ∧ a < p5 + 9)) (fun _ => False)
          dataBits witBits fp 29 ms0 (Function.update env0 12 p5) vs cs 33 s ∧
        p5 + 9 ≤ s.mem.length) 14 :=
    dgAlloc_ok (Δ := 0) (len := 9) (maxM := 24) (maxT := 14) (by decide) (by decide)
      (fun _ hf => by
        have := hf.2.2; dsimp only [diagStepRAMPhase5BodyMem] at hs0Max
        refine ⟨_, hf, cW (by decide), rfl, by omega, fun _ p5 hf' _ hsLen hp9 =>
          ⟨p5, le_trans hf.2.1.1 hsLen, fun t _ => by
            have := hf.1.1.hLen; dsimp only [MiniCfg.minAddr] at this; omega, hf', hp9⟩⟩)
  let powW := 2 ^ w; let pcNext := pc + 5; let pcOk := if pcNext < powW then 1 else 0
  let val08 := diagALU08Val w op ry rz imm; let ch0 := if ch = 0 then 1 else 0
  let tgt13 := (if rx = 0 then 1 else 0) * (imm % powW) + (1 - if rx = 0 then 1 else 0) * pcNext
  have hpcNW : pcNext < 2 ^ cfg.W := by
    have h1 : 5 ≤ 2 ^ (w + 2) :=
      le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2 ^ w ≤ 2 ^ (w + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (w + 3) < 2 ^ cfg.W := cWp (by omega)
    rw [pow_succ'] at h3; dsimp only [pcNext]; omega
  have htgtW : tgt13 < 2 ^ cfg.W := by
    dsimp only [tgt13]; split_ifs
    · simp only [Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      exact lt_trans (Nat.mod_lt _ hwPos) hPowW
    · simp only [Nat.zero_mul, Nat.sub_zero, Nat.one_mul, Nat.zero_add]; exact hpcNW
  have hval08W : val08 < 2 ^ cfg.W := by
    dsimp only [val08]
    match op with
    | 0 => exact lt_trans (Nat.mod_lt _ hwPos) hPowW
    | 1 => exact hryW
    | 2 => exact lt_trans (Nat.mod_lt _ hwPos) hPowW
    | 3 => exact lt_trans (Nat.mod_lt _ hwPos) hPowW
    | 4 => exact lt_of_le_of_lt Nat.and_le_left hryW
    | 5 => exact Nat.xor_lt_two_pow hryW hrzW
    | 6 =>
      change (if rz < w then (ry <<< rz) % 2 ^ w else 0) < 2 ^ cfg.W; split_ifs
      · exact lt_trans (Nat.mod_lt _ hwPos) hPowW
      · exact cW0
    | 7 =>
      change (if rz < w then (ry >>> rz) % 2 ^ w else 0) < 2 ^ cfg.W; split_ifs
      · exact lt_trans (Nat.mod_lt _ hwPos) hPowW
      · exact cW0
    | 8 => dsimp only [diagALU08Val]; split_ifs <;> first | exact cW1 | exact cW0
    | _ + 9 => exact cW0
  have hBody : ∀ p5, ms0.mem.length ≤ p5 → (∀ t, t < 9 → p5 + t ≠ cfg.M) →
      MiniStateOk lib (dgSeqs [dgSets diagStepRAMPhase5PreSteps,
        dgCall offALU08 (16 : Fin 29) [.var 0, .var 6, .var 8, .var 9, .var 10],
        dgSets diagStepRAMPhase5PostSteps, dgStores 12 diagStepRAMPhase5Stores,
        seqMini ((MiniExpr.var 12 : MiniExpr 29).compile 0) freeFrameProg]) cfg dataBits witBits
        (fun s => MutFrameInv cfg (fun a => Mut a ∨ (p5 ≤ a ∧ a < p5 + 9)) (fun _ => False)
            dataBits witBits fp 29 ms0 (Function.update env0 12 p5) vs cs 33 s ∧
          p5 + 9 ≤ s.mem.length)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 29) ms0 s' ∧
          s'.mem.length ≤ ms0.mem.length + diagStepRAMPhase5BodyMem ∧
          DiagPhase5Post cfg ms0.mem [w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv] s'.mem res)
        1550 := by
    intro p5 hmp hM; let env1 := Function.update env0 12 p5
    let env2 := dgSetsEval cfg witBits [] env1 diagStepRAMPhase5PreSteps
    let E3 : Fin 29 → ℕ := fun j => ([w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv,
      p5, powW, pcNext, pcOk, val08] : List ℕ).getD j.1 0
    have hE3 : Function.update env2 16 val08 = E3 := by
      funext ⟨i, hi⟩
      match i, hi with
      | 13, _ =>
        change 1 <<< w = 2 ^ w; rw [Nat.shiftLeft_eq, Nat.one_mul]
      | 15, _ =>
        change (if pc + 5 < 1 <<< w then 1 else 0) = if pc + 5 < 2 ^ w then 1 else 0
        rw [Nat.shiftLeft_eq, Nat.one_mul]
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
      | 12, _ | 14, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
      | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ => rfl
      | _ + 29, _ => omega
    have hPreSafe : dgSetsSafe cfg witBits fp [] env1 diagStepRAMPhase5PreSteps := by
      dsimp only [diagStepRAMPhase5PreSteps, dgSetsSafe, MiniExpr.indep, MiniBinSafe,
        MiniExpr.eval, miniBinEval, env1, env0]
      refine ⟨⟨oSl, cW1, trivial, Or.inr ?_⟩,
        ⟨oAd, trivial, cW (by decide), hpcNW⟩, ⟨oLt, trivial, trivial, trivial⟩, trivial⟩
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hPowW
    have hDeltaBd : 33 + dgSetsMem diagStepRAMPhase5PreSteps + (diagStepRAMALU08Mem + 60) +
        dgSetsMem diagStepRAMPhase5PostSteps + dgStoresMem diagStepRAMPhase5Stores + 24 ≤
        diagStepRAMPhase5BodyMem := by
      dsimp only [diagStepRAMPhase5PreSteps, diagStepRAMPhase5PostSteps, diagStepRAMPhase5Stores,
        dgSetsMem, dgStoresMem, MiniExpr.memCost, diagStepRAMALU08Mem, diagStepRAMALU08BodyMem,
        diagStepRAMPhase5BodyMem]; decide
    have hTimeBd : dgSetsTime diagStepRAMPhase5PreSteps + (diagStepRAMALU08Time + 30) +
        dgSetsTime diagStepRAMPhase5PostSteps + dgStoresTime diagStepRAMPhase5Stores + 12 ≤
        1550 := by
      dsimp only [diagStepRAMPhase5PreSteps, diagStepRAMPhase5PostSteps, diagStepRAMPhase5Stores,
        dgSetsTime, dgStoresTime, MiniExpr.timeCost, diagStepRAMALU08Time,
        diagStepRAMALU08BodyTime]; decide
    let Mut' : ℕ → Prop := fun a => Mut a ∨ (p5 ≤ a ∧ a < p5 + 9)
    let MF' := MutFrameInv cfg Mut' (fun _ => False) dataBits witBits fp 29 ms0
    let Extra : MiniState → Prop := fun s => p5 + 9 ≤ s.mem.length
    have hExtraFr : ∀ s s', Extra s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 29) s s' →
        Extra s' := fun _ _ hp9 hfr => le_trans hp9 hfr.1
    let Δ1 := 33 + dgSetsMem diagStepRAMPhase5PreSteps; let Δ2 := Δ1 + (diagStepRAMALU08Mem + 60)
    let Δ3 := Δ2 + dgSetsMem diagStepRAMPhase5PostSteps
    let Δ4 := Δ3 + dgStoresMem diagStepRAMPhase5Stores
    have hPre : MiniStateOk lib (dgSets diagStepRAMPhase5PreSteps) cfg dataBits witBits
        (fun s => MF' env1 vs cs 33 s ∧ Extra s)
        (fun s => MF' env2 vs cs Δ1 s ∧ Extra s) (dgSetsTime diagStepRAMPhase5PreSteps) :=
      miniStateOk_mono (fun _ ⟨hf, hex⟩ => ⟨hf, hex, Nat.zero_le _, fun _ h => by cases h⟩)
        (fun _ ⟨hf, hex, _⟩ => ⟨hf, hex⟩) le_rfl (dgSets_ok (lib := lib) (cfg := cfg)
          (Mut := Mut') (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 29)
          (ms0 := ms0) (vs := vs) (cs := cs) (m0 := ([] : List ℕ)) (env := env1) (Δ := 33)
          diagStepRAMPhase5PreSteps hExtraFr hPreSafe (by have := hs0Max; omega))
    have hCall : MiniStateOk lib (dgCall offALU08 (16 : Fin 29)
          [.var 0, .var 6, .var 8, .var 9, .var 10])
        cfg dataBits witBits (fun s => MF' env2 vs cs Δ1 s ∧ Extra s)
        (fun s => MF' E3 vs cs Δ2 s ∧ Extra s) (diagStepRAMALU08Time + 30) :=
      dgCall_ok hALU08 (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, hr⟩ => by rw [hr]; rfl)
        (Δ := Δ1) (maxExtra := diagStepRAMALU08Mem) (maxTime := diagStepRAMALU08Time)
        (maxΔ := diagStepRAMALU08Mem + 60) (maxT := diagStepRAMALU08Time + 30)
        (by dsimp only [argsMemCost, MiniExpr.memCost, diagStepRAMALU08Mem,
              diagStepRAMALU08BodyMem]; decide)
        (by dsimp only [argsTimeCost, MiniExpr.timeCost, diagStepRAMALU08Time,
              diagStepRAMALU08BodyTime]; decide)
        (fun s ⟨hf, hex⟩ => by
          have := hf.2.2
          have he2 : env2 0 = w ∧ env2 6 = op ∧ env2 8 = ry ∧ env2 9 = rz ∧ env2 10 = imm :=
            ⟨rfl, rfl, rfl, rfl, rfl⟩
          have hev : evalArgs cfg witBits s.mem env2 [.var 0, .var 6, .var 8, .var 9, .var 10] =
              [w, op, ry, rz, imm] := by
            simp only [evalArgs, List.map, MiniExpr.eval, he2.1, he2.2.1, he2.2.2.1, he2.2.2.2.1,
              he2.2.2.2.2]
          refine ⟨_, hf, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
            by rw [hev]; exact ⟨w, op, ry, rz, imm, rfl, hw1, hwW, hryW, hrzW, himmW⟩, le_rfl,
            le_rfl, by have := hDeltaBd
                       dsimp only [argsMemCost, MiniExpr.memCost, Δ1] at *; omega,
            fun _ retVal hf' hfr ⟨_, _, _, _, _, ha, hr⟩ => ?_⟩
          rw [hev] at ha; injection ha with hwEq ha2; subst hwEq
          simp only [List.cons.injEq, and_true] at ha2
          have hret : retVal = val08 := by
            injection hr with hr1; rw [hr1]; rcases ha2 with ⟨rfl, rfl, rfl, rfl⟩; rfl
          rw [hret, hE3] at hf'; exact ⟨hf', le_trans hex hfr.1⟩)
    let f19 := diagPhase5F19 w R A u ch pc op rx ry rz imm rv p5
    have hPostSafe : ∀ m, dgSetsSafe cfg witBits fp m E3 diagStepRAMPhase5PostSteps ∧
        dgSetsEval cfg witBits m E3 diagStepRAMPhase5PostSteps = f19 := fun _ =>
      diagPhase5_post_safe hRA hRu hch hrxW hryW hrvW hPowW hpcNW hval08W htgtW
    have hf19Vals : ∀ k (hk : k < 9), f19 ⟨19 + k, by omega⟩ = p5Word k := fun k hk =>
      diagPhase5_f19_vals w R A u ch pc op rx ry rz imm rv p5 k hk
    have hPost : MiniStateOk lib (dgSets diagStepRAMPhase5PostSteps) cfg dataBits witBits
        (fun s => MF' E3 vs cs Δ2 s ∧ Extra s) (fun s => MF' f19 vs cs Δ3 s ∧ Extra s)
        (dgSetsTime diagStepRAMPhase5PostSteps) :=
      dgSets_mut_ok diagStepRAMPhase5PostSteps hExtraFr le_rfl le_rfl (by have := hs0Max; omega)
        (fun s _ _ => hPostSafe s.mem)
    have hStores : MiniStateOk lib (dgStores 12 diagStepRAMPhase5Stores) cfg dataBits witBits
        (fun s => MF' f19 vs cs Δ3 s ∧ Extra s) (fun s' => MF' f19 vs cs Δ4 s' ∧ Extra s' ∧
          ∀ t, t < 9 → s'.mem.getD (p5 + t) 0 = p5Word t)
        (dgStoresTime diagStepRAMPhase5Stores) := by
      have hf19_12 : f19 12 = p5 := rfl
      have hfp29 : fp + 29 ≤ p5 := by have := hf0.1.1.hLen; omega
      have hds : MiniStateOk lib (dgStores 12 diagStepRAMPhase5Stores) cfg dataBits witBits
          (fun s => MutFrameInv cfg (fun a => Mut a ∨ (f19 12 ≤ a ∧ a < f19 12 + 9))
              (fun _ => False) dataBits witBits fp 29 ms0 f19 vs cs Δ3 s ∧
            f19 12 + 9 ≤ s.mem.length ∧ True)
          (fun s' => MutFrameInv cfg (fun a => Mut a ∨ (f19 12 ≤ a ∧ a < f19 12 + 9))
              (fun _ => False) dataBits witBits fp 29 ms0 f19 vs cs
              (Δ3 + dgStoresMem diagStepRAMPhase5Stores) s' ∧
            f19 12 + 9 ≤ s'.mem.length ∧ ∀ t, t < 9 → s'.mem.getD (p5 + t) 0 = p5Word t)
          (dgStoresTime diagStepRAMPhase5Stores) :=
        dgStores_mem_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 29) (ms0 := ms0) (vs := vs) (cs := cs)
        (base := 12) (env := f19) (Δ := Δ3) (len := 9) diagStepRAMPhase5Stores
        (fun _ => True) (fun m1 => ∀ t, t < 9 → m1.getD (p5 + t) 0 = p5Word t)
        (by rw [hf19_12]; exact hmp) (by rw [hf19_12]; exact hfp29) (by rw [hf19_12]; exact hM)
        (fun _ _ _ => by
          change 0 < 2 ^ cfg.W ∧ True ∧ 0 < 9 ∧ 1 < 2 ^ cfg.W ∧ True ∧ 1 < 9 ∧
            2 < 2 ^ cfg.W ∧ True ∧ 2 < 9 ∧ 3 < 2 ^ cfg.W ∧ True ∧ 3 < 9 ∧
            4 < 2 ^ cfg.W ∧ True ∧ 4 < 9 ∧ 5 < 2 ^ cfg.W ∧ True ∧ 5 < 9 ∧
            6 < 2 ^ cfg.W ∧ True ∧ 6 < 9 ∧ 7 < 2 ^ cfg.W ∧ True ∧ 7 < 9 ∧
            8 < 2 ^ cfg.W ∧ True ∧ 8 < 9 ∧ True
          repeat refine ⟨cW (by decide), trivial, by decide, ?_⟩
          exact trivial)
        (fun m0 _ _ _ _ _ hvals t ht => by
          rw [hf19_12] at hvals
          have hSt : dgStoresEval cfg witBits m0 f19 (fun o => m0.getD (p5 + o) 0)
              diagStepRAMPhase5Stores t = f19 ⟨19 + t, by omega⟩ := by
            interval_cases t <;> rfl
          exact ((hvals t ht).trans hSt).trans (hf19Vals t ht))
        le_rfl le_rfl (by have := hs0Max; omega)
      rw [hf19_12] at hds
      intro code
      exact miniStateOk_mono (fun _ ⟨hf, hex⟩ => ⟨hf, hex, trivial⟩) (fun _ h => h) le_rfl hds
    have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 12 : MiniExpr 29).compile 0) freeFrameProg)
        cfg dataBits witBits (fun s => MF' f19 vs cs Δ4 s ∧ Extra s ∧
          ∀ t, t < 9 → s.mem.getD (p5 + t) 0 = p5Word t)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 29) ms0 s' ∧
          s'.mem.length ≤ ms0.mem.length + diagStepRAMPhase5BodyMem ∧
          DiagPhase5Post cfg ms0.mem [w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv] s'.mem res)
        12 :=
      miniStateOk_mono (fun _ h => h)
        (fun _ ⟨res, h1, h2, h3, h4⟩ => ⟨res, h1, h2,
          by have := hDeltaBd; dsimp only [Δ4, Δ3, Δ2, Δ1] at *; omega, h4⟩) le_rfl
        (dgReturn_ok (K := 29) (e := (.var 12 : MiniExpr 29))
          (args := [w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv])
          (PostMem := fun m0 a m1 res => DiagPhase5Post cfg m0 a m1 res)
          (Δ := Δ4) (maxMemRet := 16) (maxT := 12) (fun _ h => Or.inl h) hMutB
          (by decide) (by decide) (fun _ ⟨hf, hp9, h9⟩ => by
            have := hf.2.2
            refine ⟨_, hf, trivial, by
              have := hDeltaBd; dsimp only [MiniExpr.memCost, Δ4, Δ3, Δ2, Δ1] at *; omega,
              fun _ hfrSelf =>
              ⟨w, R, A, u, ch, pc, op, rx, ry, rz, imm, rv, p5, rfl, rfl, hmp,
                le_trans hp9 hfrSelf.1, hM, fun t ht => ?_⟩⟩
            rw [memFrame_getD hfrSelf (by omega) (fun h => h) (hM t ht)]; exact h9 t ht))
    intro code; exact miniStateOk_mono (fun _ h => h) (fun _ h => h) hTimeBd
      (miniStateOk_seq hPre (miniStateOk_seq hCall (miniStateOk_seq hPost
        (miniStateOk_seq hStores hRet))))
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hAlloc (fun {c' he' o' ms1 b' rm' hc' hr' hl' hp'} ⟨p5, hmp, hM, hf1, hp9⟩
        hct' => hBody p5 hmp hM he' hc' hr' hl' hp' ⟨hf1, hp9⟩ hct')))
    hext hc hrel hlen hpc hf0 hcont
/-! ### 10. `diagStepRAMMicro` (full `stepRAMMicro` verifier subroutine) -/
theorem decodeRAMStateVec_halted_none {vec : ℕ → ℕ} {st : RAMState}
    (hd : decodeRAMStateVec vec = some st) (hnp : st.padded = false) : st.halted = none := by
  dsimp only [decodeRAMStateVec] at hd
  split_ifs at hd with hph hpad hc1 hc2 <;> cases hd <;> first | rfl | simp at hnp
/-- Predicate stating `30` words at `mem[resPtr .. resPtr + 29]` hold `(ok, stOut, pOut)`. -/
def StepRAMResOk (cfg : MiniCfg) (mem : List ℕ) (resPtr : ℕ) (ok : Bool)
    (stOut : RAMState) (pOut : ProbeTuple) : Prop :=
  resPtr + 30 ≤ mem.length ∧ (∀ t, t < 30 → resPtr + t ≠ cfg.M) ∧
  mem.getD resPtr 0 = (if ok then 1 else 0) ∧
  (ok → (∀ r : Fin 16, mem.getD (resPtr + 1 + r.val) 0 = stOut.regs r) ∧
    mem.getD (resPtr + 17) 0 = stOut.pc ∧ mem.getD (resPtr + 18) 0 = stOut.phase.val ∧
    (∀ b : Fin 5, mem.getD (resPtr + 19 + b.val) 0 = stOut.buf b) ∧
    mem.getD (resPtr + 24) 0 = (if stOut.padded then 1 else 0) ∧
    (stOut.halted = some true ↔ stOut.padded = true) ∧
    (stOut.padded = false → stOut.halted = none) ∧ ProbeMemOk cfg mem (resPtr + 25) pOut)
theorem stepRAMResOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {resPtr : ℕ} {ok : Bool} {stOut : RAMState} {pOut : ProbeTuple}
    (hfr : MemFrame cfg.M Mut s0 s1) (hdisj : ∀ t, t < 30 → ¬ Mut (resPtr + t))
    (hs : StepRAMResOk cfg s0.mem resPtr ok stOut pOut) :
    StepRAMResOk cfg s1.mem resPtr ok stOut pOut := by
  have h30 : ∀ t, t < 30 → s1.mem.getD (resPtr + t) 0 = s0.mem.getD (resPtr + t) 0 := fun t ht =>
    by rw [List.getD_eq_getElem?_getD, hfr.2 (resPtr + t) (by have := hs.1; omega)
      (hdisj t ht) (hs.2.1 t ht), ← List.getD_eq_getElem?_getD]
  refine ⟨le_trans hs.1 hfr.1, hs.2.1,
    by rw [← Nat.add_zero resPtr, h30 0 (by decide), Nat.add_zero]; exact hs.2.2.1,
    fun hok => ?_⟩
  have hok0 := hs.2.2.2 hok
  refine ⟨fun r => by
      rw [show resPtr + 1 + r.val = resPtr + (1 + r.val) by omega, h30 (1 + r.val) (by omega)]
      rw [show resPtr + (1 + r.val) = resPtr + 1 + r.val by omega]; exact hok0.1 r,
    by rw [h30 17 (by decide)]; exact hok0.2.1, by rw [h30 18 (by decide)]; exact hok0.2.2.1,
    fun b => by
      rw [show resPtr + 19 + b.val = resPtr + (19 + b.val) by omega,
        h30 (19 + b.val) (by omega), ← Nat.add_assoc]; exact hok0.2.2.2.1 b,
    by rw [h30 24 (by decide)]; exact hok0.2.2.2.2.1, hok0.2.2.2.2.2.1,
    hok0.2.2.2.2.2.2.1, probeMemOk_frameDisj hfr (fun t ht => by
      simpa [Nat.add_assoc] using hdisj (25 + t) (by omega)) hok0.2.2.2.2.2.2.2⟩
theorem stepRAMResOk_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState} {resPtr : ℕ}
    {ok : Bool} {stOut : RAMState} {pOut : ProbeTuple}
    (hfr : MemFrame cfg.M (fun _ => False) s0 s1)
    (hs : StepRAMResOk cfg s0.mem resPtr ok stOut pOut) :
    StepRAMResOk cfg s1.mem resPtr ok stOut pOut := stepRAMResOk_frameDisj hfr (fun _ _ h => h) hs
def diagMicroCopyCode : List MiniInstr := dgSeqs [dgSet (13 : Fin 22) (.const 0),
  whileMini ((MiniExpr.bin .lt (.var 13) (.const 24) : MiniExpr 22).compile 0) (dgSeqs [
    dgStore (K := 22) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13))
      (.load (.bin .add (.var 5) (.var 13))),
    dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1))])]
def diagMicroPadStores : List (MiniExpr 22 × MiniExpr 22) :=
  [ (.const 0, .bin .eq (.var 10) (.const 0)), (.const 25, .const 3), (.const 26, .const 0),
    (.const 27, .var 4), (.const 28, .const 0), (.const 29, .const 0) ]
def diagMicroPadCode : List MiniInstr := dgStores 7 diagMicroPadStores
def diagMicroFetchStores : List (MiniExpr 22 × MiniExpr 22) :=
  [ (.const 0, .bin .mul (.bin .lt (.var 21) (.var 12)) (.bin .eq (.var 10) (.const 0))),
    (.const 18, .bin .add (.var 8) (.const 1)), (.bin .add (.const 19) (.var 8), .var 6),
    (.const 24, .const 0), (.const 25, .const 0), (.const 26, .var 21),
    (.const 27, .var 4), (.const 28, .const 0), (.const 29, .var 6) ]
def diagMicroFetchCode : List MiniInstr :=
  dgSeqs [dgSet (21 : Fin 22) (.bin .add (.var 11) (.var 8)), dgStores 7 diagMicroFetchStores]
def diagMicroExecPreSteps : List (Fin 22 × MiniExpr 22) :=
  [ (15, .load (.bin .add (.var 5) (.const 18))), (20, .bin .lt (.var 15) (.const 17)),
    (21, .load (.bin .add (.var 5) (.const 19))),
    (20, .bin .mul (.var 20) (.bin .lt (.var 21) (.const 16))),
    (14, .bin .mul (.bin .lt (.var 21) (.const 16)) (.var 21)),
    (16, .load (.bin .add (.var 5) (.var 14))), (21, .load (.bin .add (.var 5) (.const 20))),
    (20, .bin .mul (.var 20) (.bin .lt (.var 21) (.const 16))),
    (21, .bin .mul (.bin .lt (.var 21) (.const 16)) (.var 21)),
    (17, .load (.bin .add (.var 5) (.var 21))), (21, .load (.bin .add (.var 5) (.const 21))),
    (20, .bin .mul (.var 20) (.bin .lt (.var 21) (.const 16))),
    (21, .bin .mul (.bin .lt (.var 21) (.const 16)) (.var 21)),
    (18, .load (.bin .add (.var 5) (.var 21))), (21, .load (.bin .add (.var 5) (.const 22))) ]
def diagMicroExecMidStores : List (MiniExpr 22 × MiniExpr 22) :=
  [ (.const 18, .const 0), (.const 19, .const 0), (.const 20, .const 0), (.const 21, .const 0),
    (.const 22, .const 0), (.const 23, .const 0),
    (.const 17, .load (.bin .add (.var 19) (.const 3))),
    (.const 24, .load (.bin .add (.var 19) (.const 4))) ]
def diagMicroExecPostStores : List (MiniExpr 22 × MiniExpr 22) :=
  [ (.const 0, .bin .mul (.load (.var 19)) (.var 20)),
    (.const 25, .load (.bin .add (.var 19) (.const 5))),
    (.const 26, .load (.bin .add (.var 19) (.const 6))), (.const 27, .var 4),
    (.const 28, .load (.bin .add (.var 19) (.const 7))),
    (.const 29, .load (.bin .add (.var 19) (.const 8))) ]
def diagMicroExecCode (offPhase5 : ℕ) : List MiniInstr :=
  let bClrRegs := dgSeqs [dgSet (13 : Fin 22) (.const 0),
    whileMini ((MiniExpr.bin .lt (.var 13) (.const 16) : MiniExpr 22).compile 0) (dgSeqs [
      dgStore (K := 22) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13)) (.const 0),
      dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1))])]
  let bWriteReg := seqMini ((MiniExpr.bin .eq
      (.load (.bin .add (.var 19) (.const 1))) (.const 0) : MiniExpr 22).compile 0)
    (ifJzMini (dgStore (K := 22) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 14))
        (.load (.bin .add (.var 19) (.const 2)))) (dgSet (21 : Fin 22) (.const 0)))
  let bRegUpdate := seqMini ((MiniExpr.bin .eq
      (.load (.bin .add (.var 19) (.const 4))) (.const 0) : MiniExpr 22).compile 0)
    (ifJzMini bClrRegs bWriteReg)
  dgSeqs [dgSets diagMicroExecPreSteps,
    dgCall offPhase5 (19 : Fin 22) [.var 0, .var 1, .var 2, .var 3, .var 10, .var 11,
      .var 15, .var 16, .var 17, .var 18, .var 21, .var 6],
    dgStores 7 diagMicroExecMidStores, bRegUpdate, dgStores 7 diagMicroExecPostStores]
def diagMicroHdrSteps : List (Fin 22 × MiniExpr 22) :=
  [ (8, .load (.bin .add (.var 5) (.const 17))), (9, .load (.bin .add (.var 5) (.const 23))),
    (10, .load (.bin .add (.var 5) (.const 24))), (11, .load (.bin .add (.var 5) (.const 16))),
    (12, .bin .mul (.var 1) (.var 2)) ]
/-- `diagStepRAMMicroCode`: args `[w, R, A, u, rowNum, vPtr, readVal]`.
Locals (`K = 22`): `0..6: args, 7: resPtr, 8: ph, 9: pad, 10: ch, 11: pc, 12: ra, 13: idx,
14: rxSafe, 15: op, 16: regX, 17: regY, 18: regZ, 19: p5Ptr, 20: okFields, 21: tmp`. -/
def diagStepRAMMicroBody (offPhase5 : ℕ) : List MiniInstr :=
  let bNonPad := seqMini ((MiniExpr.bin .lt (.var 8) (.const 5) : MiniExpr 22).compile 0)
    (ifJzMini (diagMicroExecCode offPhase5) diagMicroFetchCode)
  let bDispatch := seqMini ((MiniExpr.bin .eq (.var 9) (.const 0) : MiniExpr 22).compile 0)
    (ifJzMini diagMicroPadCode bNonPad)
  dgSeqs [dgAlloc (7 : Fin 22) (.const 30), diagMicroCopyCode, dgSets diagMicroHdrSteps, bDispatch,
    seqMini ((MiniExpr.var 7 : MiniExpr 22).compile 0) freeFrameProg]
def diagStepRAMMicroCode (offPhase5 : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 22) (diagStepRAMMicroBody offPhase5)
def diagStepRAMMicroBodyMem : ℕ := 9600
def diagStepRAMMicroBodyTime : ℕ := 5000
def diagStepRAMMicroMem : ℕ := 22 + 4 + 14 * 7 + diagStepRAMMicroBodyMem
def diagStepRAMMicroTime : ℕ := 2 + 6 * 7 + diagStepRAMMicroBodyTime
def diagMicroEnv (w R A u rn vp rv rP ph pad ch pc ra idx
    rxS op rX rY rZ p5 okF tmp : ℕ) (j : Fin 22) : ℕ :=
  match j.1 with
  | 0 => w | 1 => R | 2 => A | 3 => u | 4 => rn | 5 => vp | 6 => rv
  | 7 => rP | 8 => ph | 9 => pad | 10 => ch | 11 => pc | 12 => ra | 13 => idx
  | 14 => rxS | 15 => op | 16 => rX | 17 => rY | 18 => rZ | 19 => p5 | 20 => okF
  | _ => tmp
def DiagStepRAMPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ w R A u rowNum vPtr readVal st, args = [w, R, A, u, rowNum, vPtr, readVal] ∧
    1 ≤ w ∧ 2 * w + 5 < cfg.W ∧ R * A < 2 ^ cfg.W ∧ R * u < 2 ^ cfg.W ∧
    rowNum < 2 ^ cfg.W ∧ readVal < 2 ^ cfg.W ∧ st.pc < 2 ^ w ∧
    (∀ t, t < 25 → m0.getD (vPtr + t) 0 < 2 ^ cfg.W) ∧ RAMVecOk cfg m0 vPtr st
def DiagStepRAMPost (cfg : MiniCfg) (m0 args m1 res : List ℕ) : Prop :=
  ∃ w R A u rowNum vPtr readVal resPtr, args = [w, R, A, u, rowNum, vPtr, readVal] ∧
    res = [resPtr] ∧ m0.length ≤ resPtr ∧
    ∀ st, RAMVecOk cfg m0 vPtr st → let ch := m0.getD (vPtr + 24) 0 == 1
      match stepRAMMicro w R A u rowNum ch readVal st with
      | none => StepRAMResOk cfg m1 resPtr false ramInitState ⟨.dummy, 0, 0, false, 0⟩
      | some (st', p') => StepRAMResOk cfg m1 resPtr true st' p'
private theorem dgStMicro {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp rP : ℕ} {ms0 : MiniState} {vs cs : List ℕ}
    {e : Fin 22 → ℕ} {Δ : ℕ} (sts : List (MiniExpr 22 × MiniExpr 22)) (P Q : List ℕ → Prop)
    (he7 : e 7 = rP) (hmrP : ms0.mem.length ≤ rP) (hfp22 : fp + 22 ≤ rP)
    (hM30 : ∀ t, t < 30 → rP + t ≠ cfg.M)
    (hsafe : ∀ m0, rP + 30 ≤ m0.length → P m0 → dgStoresSafe cfg witBits fp rP 30 m0 e sts)
    (hpost : ∀ m0 m1, rP + 30 ≤ m0.length → P m0 → m0.length ≤ m1.length →
      (∀ a, a < m0.length → ¬ (fp ≤ a ∧ a < fp + 22) → ¬ (rP ≤ a ∧ a < rP + 30) → a ≠ cfg.M →
        m1.getD a 0 = m0.getD a 0) → (∀ t, t < 30 → m1.getD (rP + t) 0 =
        dgStoresEval cfg witBits m0 e (fun o => m0.getD (rP + o) 0) sts t) → Q m1)
    (hmax : ms0.mem.length + Δ + dgStoresMem sts + 14 ≤ cfg.maxMem) :
    Mk lib cfg dataBits witBits (dgStores 7 sts)
      (fun s => MF cfg dataBits witBits (fun a => Mut a ∨ (rP ≤ a ∧ a < rP + 30)) fp 22 ms0 e
        vs cs Δ s ∧ rP + 30 ≤ s.mem.length ∧ P s.mem)
      (fun s' => MF cfg dataBits witBits (fun a => Mut a ∨ (rP ≤ a ∧ a < rP + 30)) fp 22 ms0 e
        vs cs (Δ + dgStoresMem sts) s' ∧ rP + 30 ≤ s'.mem.length ∧ Q s'.mem)
      (dgStoresTime sts) := by
  subst he7
  intro c he off ms b rem hc hrel hlen hpc ⟨hf, hlenBase, hP⟩ hcont
  exact miniStateOk_mono (fun _ h => h)
    (fun s' ⟨hf', hml', hpr', hvals⟩ =>
      ⟨hf', le_trans hlenBase hml', hpost ms.mem s'.mem hlenBase hP hml' hpr' hvals⟩)
    le_rfl (dgStores_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 22) (ms0 := ms0) (vs := vs) (cs := cs)
      (base := 7) (m0 := ms.mem) (env := e) (Δ := Δ) (len := 30) sts
      hlenBase hmrP hfp22 hM30 (hsafe ms.mem hlenBase hP) hmax)
    he hc hrel hlen hpc ⟨hf, le_rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩ hcont
private theorem fin22_ext {f g : Fin 22 → ℕ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4)
    (h5 : f 5 = g 5) (h6 : f 6 = g 6) (h7 : f 7 = g 7) (h8 : f 8 = g 8) (h9 : f 9 = g 9)
    (h10 : f 10 = g 10) (h11 : f 11 = g 11) (h12 : f 12 = g 12) (h13 : f 13 = g 13)
    (h14 : f 14 = g 14) (h15 : f 15 = g 15) (h16 : f 16 = g 16) (h17 : f 17 = g 17)
    (h18 : f 18 = g 18) (h19 : f 19 = g 19) (h20 : f 20 = g 20) (h21 : f 21 = g 21) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
  | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7 | 8, _ => exact h8 | 9, _ => exact h9
  | 10, _ => exact h10 | 11, _ => exact h11 | 12, _ => exact h12 | 13, _ => exact h13
  | 14, _ => exact h14 | 15, _ => exact h15 | 16, _ => exact h16 | 17, _ => exact h17
  | 18, _ => exact h18 | 19, _ => exact h19 | 20, _ => exact h20 | 21, _ => exact h21
  | _ + 22, hi => omega
private theorem diagMicro_copy_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp w R A u rn vp rv rP : ℕ} {ms0 : MiniState}
    {vs cs : List ℕ} (hvpLen : vp + 25 ≤ ms0.mem.length) (hvpFp : vp + 25 ≤ fp)
    (hfp22 : fp + 22 ≤ rP) (hmrP : ms0.mem.length ≤ rP)
    (hs0Max : ms0.mem.length + 9600 ≤ cfg.maxMem) (hM30 : ∀ t, t < 30 → rP + t ≠ cfg.M)
    (hvpM : ∀ t, t < 25 → vp + t ≠ cfg.M) :
    let E := diagMicroEnv w R A u rn vp rv rP
    let MutR : ℕ → Prop := fun a => Mut a ∨ (rP ≤ a ∧ a < rP + 30)
    let Mf := MF cfg dataBits witBits MutR fp 22 ms0
    let v := fun t => ms0.mem.getD (vp + t) 0
    Mk lib cfg dataBits witBits diagMicroCopyCode
      (fun s => Mf (E 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs cs 54 s ∧ rP + 30 ≤ s.mem.length ∧
        ∀ t, t < 0 → s.mem.getD (rP + 1 + t) 0 = v t)
      (fun s => Mf (E 0 0 0 0 0 24 0 0 0 0 0 0 0 0) vs cs 2200 s ∧ rP + 30 ≤ s.mem.length ∧
        ∀ t, t < 24 → s.mem.getD (rP + 1 + t) 0 = v t) 1300 := by
  intro E MutR Mf v; let Mk := Mk lib cfg dataBits witBits
  let P : ℕ → (Fin 22 → ℕ) → List ℕ → Prop := fun idx env m =>
    idx ≤ 24 ∧ env = E 0 0 0 0 0 idx 0 0 0 0 0 0 0 0 ∧
    rP + 30 ≤ m.length ∧ ∀ t, t < idx → m.getD (rP + 1 + t) 0 = v t
  have hC0 : Mk (dgSet (13 : Fin 22) (.const 0))
      (fun s => Mf (E 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs cs 54 s ∧ rP + 30 ≤ s.mem.length ∧
        ∀ t, t < 0 → s.mem.getD (rP + 1 + t) 0 = v t)
      (fun s => ∃ env, P 0 env s.mem ∧ env 13 = 0 ∧ Mf env vs cs 68 s) 8 :=
    dgSet_ok (K := 22) (Δ := 54) (Δ' := 14) (maxT := 8) (by decide) (by decide)
      (fun _ ⟨hf, hr30, _⟩ => by
        have := hf.2.2; dsimp only [MiniExpr.memCost]
        refine ⟨_, hf, cW0, by omega, fun _ hf' hfr => ?_⟩
        have hu : Function.update (E 0 0 0 0 0 0 0 0 0 0 0 0 0 0) 13 0 =
            E 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by apply fin22_ext <;> rfl
        rw [show MiniExpr.eval cfg witBits _ _ (.const 0) = 0 from rfl, hu] at hf'
        exact ⟨_, ⟨by decide, rfl, le_trans hr30 hfr.1, fun t ht =>
          absurd ht (Nat.not_lt_zero _)⟩, rfl, hf'⟩)
  let cBody : List MiniInstr := dgSeqs [
    dgStore (K := 22) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13))
      (.load (.bin .add (.var 5) (.var 13))),
    dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1))]
  have hW : Mk (whileMini ((MiniExpr.bin .lt (.var 13) (.const 24) : MiniExpr 22).compile 0) cBody)
      (fun s => ∃ env, P 0 env s.mem ∧ env 13 = 0 ∧ Mf env vs cs 68 s)
      (fun s => ∃ env, P 24 env s.mem ∧ env 13 = 24 ∧ Mf env vs cs (68 + 24 * 88 + 12) s) 1280 :=
    dgCountedLoopConst_ok (lib := lib) (cfg := cfg) (Mut := MutR)
      (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 22) (s0 := ms0)
      (vs := vs) (cs := cs) P (idx := 13) (startVal := 0) (limVal := 24) (baseΔ := 68)
      (iterΔ := 88) (stepTime := 42) (maxIter := 24) (maxTotalTime := 1280)
      (by decide) le_rfl (cW (by decide)) (by omega) (by decide)
      (fun _ _ _ _ ⟨hi24, hEq, hr30, hk⟩ hfr => ⟨hi24, hEq, le_trans hr30 hfr.1, fun t ht => by
        rw [show rP + 1 + t = rP + (1 + t) by omega,
          memFrame_getD hfr (by omega) (by omega) (hM30 (1 + t) (by omega)), ← Nat.add_assoc]
        exact hk t ht⟩)
      (fun k env hk _ => by
        have hsA : Mk (dgStore (K := 22) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13))
              (.load (.bin .add (.var 5) (.var 13))))
            (fun s => P k env s.mem ∧ Mf env vs cs (68 + k * 88 + 12) s)
            (fun s => env = E 0 0 0 0 0 k 0 0 0 0 0 0 0 0 ∧ rP + 30 ≤ s.mem.length ∧
              (∀ t, t < k + 1 → s.mem.getD (rP + 1 + t) 0 = v t) ∧
              Mf env vs cs (68 + k * 88 + 64) s) 30 :=
          dgStore_ok (K := 22) (Δ := 68 + k * 88 + 12) (Δ' := 52) (maxM := 54) (maxT := 30)
            (by decide) (by decide) (by decide) (fun s ⟨⟨_, hEq, hr30, hk1⟩, hf1⟩ => by
              subst hEq; have := hf1.2.2
              have hlenS : s.mem.length ≤ cfg.maxMem := by omega
              have hvpB : vp + k < s.mem.length := by have := hf1.2.1.1; omega
              have hgv := memFrame_below_fp_getD hf1.2.1 (by omega) (by omega) (hvpM k (by omega))
              refine ⟨E 0 0 0 0 0 k 0 0 0 0 0 0 0 0, hf1,
                ⟨oAd, ⟨oAd, trivial, cW1, cWm hlenS (by change rP + 1 < s.mem.length; omega)⟩,
                  trivial, cWm hlenS (by change rP + 1 + k < s.mem.length; omega)⟩,
                ⟨⟨oAd, trivial, trivial, cWm hlenS hvpB⟩, hvpB, hvpM k (by omega)⟩, by omega,
                Or.inr ⟨by change rP ≤ rP + 1 + k; omega,
                  by change rP + 1 + k < rP + 30; omega⟩,
                by change ¬ (fp ≤ rP + 1 + k ∧ rP + 1 + k < fp + 22); omega,
                by change ms0.mem.length ≤ rP + 1 + k; omega,
                by change rP + 1 + k < s.mem.length; omega,
                fun s' hf' hsl' hpres hval => ⟨rfl, le_trans hr30 hsl', fun t ht => ?_, hf'⟩⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
              · rw [List.getD_eq_getElem?_getD, hpres (rP + 1 + t) (by omega)
                  (by change rP + 1 + t ≠ rP + 1 + k; omega)
                  (by rw [Nat.add_assoc]; exact hM30 (1 + t) (by omega)),
                  ← List.getD_eq_getElem?_getD]; exact hk1 t hlt
              · change s'.mem[rP + 1 + t]?.getD 0 = v t
                change s'.mem[rP + 1 + t]? = some (s.mem.getD (vp + t) 0) at hval
                rw [hval, Option.getD_some, hgv])
        have hsB : Mk (dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1)))
            (fun s => env = E 0 0 0 0 0 k 0 0 0 0 0 0 0 0 ∧ rP + 30 ≤ s.mem.length ∧
              (∀ t, t < k + 1 → s.mem.getD (rP + 1 + t) 0 = v t) ∧
              Mf env vs cs (68 + k * 88 + 64) s)
            (fun s => ∃ env', P (k + 1) env' s.mem ∧ env' 13 = 0 + (k + 1) ∧
              Mf env' vs cs (68 + (k + 1) * 88) s) 12 :=
          dgSet_ok (K := 22) (Δ := 68 + k * 88 + 64) (Δ' := 24) (maxT := 12)
            (by decide) (by decide) (fun _ ⟨hEq, hr30s, hks, hf1⟩ => by
              subst hEq; have := hf1.2.2
              refine ⟨E 0 0 0 0 0 k 0 0 0 0 0 0 0 0, hf1,
                ⟨oAd, trivial, cW1, cW (by change k + 1 < 32; omega)⟩,
                by dsimp only [MiniExpr.memCost]; omega, fun s' hf' hfr => ?_⟩
              change MutFrameInv cfg MutR (fun _ => False) dataBits witBits fp 22 ms0
                (Function.update (E 0 0 0 0 0 k 0 0 0 0 0 0 0 0) 13 (k + 1)) vs cs
                (68 + k * 88 + 64 + 24) s' at hf'
              have hupd : Function.update (E 0 0 0 0 0 k 0 0 0 0 0 0 0 0) 13 (k + 1) =
                  E 0 0 0 0 0 (k + 1) 0 0 0 0 0 0 0 0 := by apply fin22_ext <;> rfl
              rw [hupd] at hf'
              exact ⟨_, ⟨by omega, rfl, le_trans hr30s hfr.1, fun t ht => by
                rw [show rP + 1 + t = rP + (1 + t) by omega,
                  memFrame_getD hfr (by omega) (by omega) (hM30 (1 + t) (by omega)),
                  ← Nat.add_assoc]; exact hks t ht⟩,
                (Nat.zero_add _).symm, mutFrameInv_mono_delta (by omega) hf'⟩)
        intro code; exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
          (miniStateOk_seq hsA hsB))
  intro code; exact miniStateOk_mono (fun _ h => h)
    (fun _ ⟨_, ⟨_, hEq, hr30, hk⟩, _, hmf⟩ => by
      rw [hEq] at hmf; exact ⟨mutFrameInv_mono_delta (by omega) hmf, hr30, hk⟩)
    (by decide) (miniStateOk_seq hC0 hW)
private theorem diagMicro_clr_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp w R A u rn vp rv rP ph pad ch pc ra rxS op rX rY rZ p5 okF
      imm : ℕ} {ms0 : MiniState} {vs cs : List ℕ} {p5Word e8 : ℕ → ℕ}
    (hfp22 : fp + 22 ≤ rP) (hmrP : ms0.mem.length ≤ rP)
    (hs0Max : ms0.mem.length + 9600 ≤ cfg.maxMem) (hM30 : ∀ t, t < 30 → rP + t ≠ cfg.M) :
    let E := diagMicroEnv w R A u rn vp rv rP
    let Mf := MF cfg dataBits witBits (fun a => Mut a ∨ (rP ≤ a ∧ a < rP + 30)) fp 22 ms0
    let eReg : ℕ → ℕ := fun t => if 1 ≤ t ∧ t ≤ 16 then 0 else e8 t
    let Inv := fun idx1 (f : ℕ → ℕ) Δ (s : MiniState) =>
      Mf (E ph pad ch pc ra idx1 rxS op rX rY rZ p5 okF imm) vs cs Δ s ∧
      rP + 30 ≤ p5 ∧ p5 + 9 ≤ s.mem.length ∧ (∀ t, t < 9 → p5 + t ≠ cfg.M) ∧
      (∀ t, t < 9 → s.mem.getD (p5 + t) 0 = p5Word t) ∧
      (∀ t, t < 30 → 1 ≤ t ∧ t < 25 → s.mem.getD (rP + t) 0 = f t)
    Mk lib cfg dataBits witBits (dgSeqs [dgSet (13 : Fin 22) (.const 0),
        whileMini ((MiniExpr.bin .lt (.var 13) (.const 16) : MiniExpr 22).compile 0) (dgSeqs [
          dgStore (K := 22) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13)) (.const 0),
          dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1))])])
      (Inv 24 e8 7234) (Inv 16 eReg 8650) 780 := by
  intro E Mf eReg Inv; let Mk := Mk lib cfg dataBits witBits
  let envM := E ph pad ch pc ra 24 rxS op rX rY rZ p5 okF imm
  let ef := fun idx t => if 1 ≤ t ∧ t ≤ idx then 0 else e8 t
  let PClM : ℕ → ℕ → (Fin 22 → ℕ) → List ℕ → Prop := fun idxEnv idxMem env m =>
    env = E ph pad ch pc ra idxEnv rxS op rX rY rZ p5 okF imm ∧ rP + 30 ≤ p5 ∧ p5 + 9 ≤ m.length ∧
    (∀ t, t < 9 → p5 + t ≠ cfg.M) ∧ (∀ t, t < 9 → m.getD (p5 + t) 0 = p5Word t) ∧
    (∀ t, t < 30 → 1 ≤ t ∧ t < 25 → m.getD (rP + t) 0 = ef idxMem t)
  have hFr : ∀ {idx1 idx2 env} {s s' : MiniState}, PClM idx1 idx2 env s.mem →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 22) s s' → PClM idx1 idx2 env s'.mem :=
    fun ⟨he, hdp, hl, hM, h9, hs⟩ hfr => ⟨he, hdp, le_trans hl hfr.1, hM, fun t ht => by
      rw [memFrame_getD hfr (by omega) (by omega) (hM t ht)]; exact h9 t ht, fun t ht hm => by
      rw [memFrame_getD hfr (by omega) (by omega) (hM30 t ht)]; exact hs t ht hm⟩
  have hC0 : Mk (dgSet (13 : Fin 22) (.const 0)) (Inv 24 e8 7234)
      (fun s => ∃ env, PClM 0 0 env s.mem ∧ env 13 = 0 ∧ Mf env vs cs 7248 s) 8 :=
    dgSet_ok (K := 22) (Δ := 7234) (Δ' := 14) (maxT := 8) (by decide) (by decide)
      (fun _ ⟨hf, hdp, hl, hM, h9, hs⟩ => by
        have := hf.2.2
        refine ⟨_, hf, cW0, by dsimp only [MiniExpr.memCost]; omega, fun s' hf' hfr => ?_⟩
        have hupd : Function.update envM 13 0 = E ph pad ch pc ra 0 rxS op rX rY rZ p5 okF imm := by
          apply fin22_ext <;> rfl
        rw [show MiniExpr.eval cfg witBits _ _ (.const 0) = 0 from rfl, hupd] at hf'
        exact ⟨_, hFr ⟨rfl, hdp, hl, hM, h9, fun t ht hm => by
          rw [hs t ht hm]; dsimp only [ef]; rw [if_neg (by omega)]⟩ hfr, rfl, hf'⟩)
  let clrBody : List MiniInstr := dgSeqs [
    dgStore (K := 22) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13)) (.const 0),
    dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1))]
  have hW : Mk (whileMini
      ((MiniExpr.bin .lt (.var 13) (.const 16) : MiniExpr 22).compile 0) clrBody)
      (fun s => ∃ env, PClM 0 0 env s.mem ∧ env 13 = 0 ∧ Mf env vs cs 7248 s)
      (fun s => ∃ env, PClM 16 16 env s.mem ∧ env 13 = 16 ∧ Mf env vs cs (7248 + 16 * 72 + 12) s)
      650 := dgCountedLoopConst_ok (lib := lib) (cfg := cfg)
    (Mut := fun a => Mut a ∨ (rP ≤ a ∧ a < rP + 30)) (dataBits := dataBits) (witBits := witBits)
    (fp := fp) (K := 22) (s0 := ms0) (vs := vs) (cs := cs) (fun i => PClM i i)
    (idx := 13) (startVal := 0) (limVal := 16) (baseΔ := 7248) (iterΔ := 72) (stepTime := 28)
    (maxIter := 16) (maxTotalTime := 650) (by decide) le_rfl (cW (by decide)) (by omega) (by decide)
    (fun _ _ _ _ hp hfr => hFr hp hfr) (fun k env hk _ => by
      have hsA : Mk (dgStore (K := 22) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13))
            (.const 0))
          (fun s => PClM k k env s.mem ∧ Mf env vs cs (7248 + k * 72 + 12) s)
          (fun s => PClM k (k + 1) env s.mem ∧ Mf env vs cs (7248 + k * 72 + 48) s) 17 :=
        dgStore_ok (K := 22) (Δ := 7248 + k * 72 + 12) (Δ' := 36) (maxM := 36) (maxT := 17)
          (by decide) (by decide) (by decide) (fun s ⟨⟨hEq, hdp, hl, hM, h9, hs1⟩, hf1⟩ => by
            subst hEq; have := hf1.2.2; have hlenS : s.mem.length ≤ cfg.maxMem := by omega
            refine ⟨E ph pad ch pc ra k rxS op rX rY rZ p5 okF imm, hf1,
              ⟨oAd, ⟨oAd, trivial, cW1, cWm hlenS (by change rP + 1 < s.mem.length; omega)⟩,
                trivial, cWm hlenS (by change rP + 1 + k < s.mem.length; omega)⟩, cW0, by omega,
              Or.inr ⟨by change rP ≤ rP + 1 + k; omega, by change rP + 1 + k < rP + 30; omega⟩,
              by change ¬ (fp ≤ rP + 1 + k ∧ rP + 1 + k < fp + 22); omega,
              by change ms0.mem.length ≤ rP + 1 + k; omega,
              by change rP + 1 + k < s.mem.length; omega,
              fun s' hf' hsl' hpres hval => ⟨⟨rfl, hdp, le_trans hl hsl', hM, fun t ht => by
                rw [List.getD_eq_getElem?_getD, hpres (p5 + t) (by omega)
                  (by change p5 + t ≠ rP + 1 + k; omega) (hM t ht),
                  ← List.getD_eq_getElem?_getD]; exact h9 t ht, fun t ht hm => ?_⟩, hf'⟩⟩
            dsimp only [ef]; rcases eq_or_ne t (1 + k) with rfl | hne
            · rw [if_pos ⟨by omega, by omega⟩, List.getD_eq_getElem?_getD]
              change s'.mem[rP + 1 + k]? = some 0 at hval; rw [← Nat.add_assoc, hval]; rfl
            · rw [List.getD_eq_getElem?_getD, hpres (rP + t) (by omega)
                (by change rP + t ≠ rP + 1 + k; omega) (hM30 t ht), ← List.getD_eq_getElem?_getD]
              have hpr := hs1 t ht hm; dsimp only [ef] at hpr
              split_ifs at hpr ⊢ <;> first | exact hpr | rfl | omega)
      have hsB : Mk (dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1)))
          (fun s => PClM k (k + 1) env s.mem ∧ Mf env vs cs (7248 + k * 72 + 48) s)
          (fun s => ∃ env', PClM (k + 1) (k + 1) env' s.mem ∧ env' 13 = 0 + (k + 1) ∧
            Mf env' vs cs (7248 + (k + 1) * 72) s) 11 :=
        dgSet_ok (K := 22) (Δ := 7248 + k * 72 + 48) (Δ' := 24) (maxT := 11) (by decide) (by decide)
          (fun _ ⟨⟨hEq, hdp, hl, hM, h9, hs1⟩, hf1⟩ => by
            subst hEq; have := hf1.2.2
            refine ⟨E ph pad ch pc ra k rxS op rX rY rZ p5 okF imm, hf1,
              ⟨oAd, trivial, cW1, cW (by change k + 1 < 32; omega)⟩,
              by dsimp only [MiniExpr.memCost]; omega, fun s' hf' hfr => ?_⟩
            change MutFrameInv cfg (fun a => Mut a ∨ (rP ≤ a ∧ a < rP + 30)) (fun _ => False)
              dataBits witBits fp 22 ms0 (Function.update
                (E ph pad ch pc ra k rxS op rX rY rZ p5 okF imm) 13 (k + 1)) vs cs
              (7248 + k * 72 + 48 + 24) s' at hf'
            have hupd : Function.update (E ph pad ch pc ra k rxS op rX rY rZ p5 okF imm) 13
                (k + 1) = E ph pad ch pc ra (k + 1) rxS op rX rY rZ p5 okF imm := by
              apply fin22_ext <;> rfl
            rw [hupd] at hf'
            exact ⟨_, hFr ⟨rfl, hdp, hl, hM, h9, hs1⟩ hfr, (Nat.zero_add _).symm,
              mutFrameInv_mono_delta (by omega) hf'⟩)
      intro code; exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
        (miniStateOk_seq hsA hsB))
  intro code; exact miniStateOk_mono (fun _ h => h)
    (fun _ ⟨_, ⟨hEq, hdp, hl, hM, h9, hs⟩, _, hmf⟩ => by
      rw [hEq] at hmf; exact ⟨mutFrameInv_mono_delta (by omega) hmf, hdp, hl, hM, h9, hs⟩)
    (by decide) (miniStateOk_seq hC0 hW)
private theorem stepRAMMicro_padded_false_halted_none {w R A u rowNum : ℕ} {cb : Bool} {rv : ℕ}
    {st st' : RAMState} {p' : ProbeTuple} (hnp : st.padded = false) (hnh : st.halted = none)
    (hs : stepRAMMicro w R A u rowNum cb rv st = some (st', p')) (hnp' : st'.padded = false) :
    st'.halted = none := by
  dsimp only [stepRAMMicro] at hs
  rw [if_neg (by simp [hnp]), if_neg (by simp [hnh])] at hs
  by_cases hph : st.phase.val < 5
  · rw [dif_pos hph] at hs
    by_cases hf : st.pc + st.phase.val < R * A ∧ cb = false
    · rw [if_pos hf] at hs; cases hs; exact hnh
    · rw [if_neg hf] at hs; cases hs
  rw [dif_neg hph] at hs
  rcases hd : decodeRAMOpcode (st.buf 0) with _ | opC
  · rw [hd] at hs; cases hs
  rw [hd] at hs; dsimp only at hs
  by_cases hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16
  · rw [dif_pos hxyz] at hs
    cases opC <;> (dsimp only at hs; (try split_ifs at hs) <;> cases hs <;>
      first | rfl | exact absurd hnp' (by decide))
  · rw [dif_neg hxyz] at hs; cases hs
theorem diagStepRAMMicro_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {offALU08 offPhase5 : ℕ}
    (hPhase5 : MiniSubSpec (diagStepRAMPhase5Code offALU08) lib offPhase5 cfg dataBits witBits
      (fun _ a => DiagPhase5Pre cfg a) (fun m0 a m1 res => DiagPhase5Post cfg m0 a m1 res)
      (fun _ => diagStepRAMPhase5Mem) (fun _ => diagStepRAMPhase5Time)) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (diagStepRAMMicroCode offPhase5) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagStepRAMPre cfg s.mem args ∧ s.mem.length + diagStepRAMMicroMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagStepRAMMicroMem ∧ s'.mem.length + 4 ≤ cfg.maxMem ∧
          DiagStepRAMPost cfg s.mem args s'.mem res)
        (fun _ => diagStepRAMMicroTime) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagStepRAMPre cfg m0 a)
    (PostMem := fun m0 a m1 res => DiagStepRAMPost cfg m0 a m1 res)
    (fun _ a ⟨_, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun m0 m1 _ hfr ⟨w, R, A, u, rn, vp, rv, st, ha, hw, hwW, hRA, hRu, hrn, hrv, hpc,
        hvW, hrvk⟩ =>
      ⟨w, R, A, u, rn, vp, rv, st, ha, hw, hwW, hRA, hRu, hrn, hrv, hpc, fun t ht => by
        rw [memFrame_getD hfr (by have := hrvk.1; omega) (fun h => h) (hrvk.2.1 t ht)]
        exact hvW t ht, ramVecOk_frameFalse hfr hrvk⟩)
    (fun orig m0 _ _ _ h0 _ ⟨_, _, _, _, _, vpO, _, _, haO, _, _, _, _, _, _, _, _, hrO⟩
        ⟨w, R, A, u, rn, vp, rv, rp, ha, hr, hl0, hfn⟩ => by
      subst ha; injection haO with _ haO'; simp only [List.cons.injEq, and_true] at haO'
      rcases haO' with ⟨_, _, _, _, hvpE, _⟩; subst hvpE
      have h25 : ∀ t, t < 25 → m0.mem.getD (vp + t) 0 = orig.mem.getD (vp + t) 0 := fun t ht =>
        memFrame_getD h0 (by have := hrO.1; omega) (fun h => h) (hrO.2.1 t ht)
      refine ⟨w, R, A, u, rn, vp, rv, rp, rfl, hr, le_trans h0.1 hl0, fun st hstOrig => ?_⟩
      have h := hfn st (ramVecOk_frameFalse h0 hstOrig)
      dsimp only at h ⊢; rw [h25 24 (by decide)] at h; exact h)
    (fun _ => diagStepRAMMicroBodyMem) (fun _ => diagStepRAMMicroBodyTime)
    (fun Mut args vs cs fp s0 _ _ hfpLen hMutB => ?_)
  intro code hext off ms0 b rem hc hrel hlen hpc
    ⟨hmEq, hf0, ⟨orig, _, _, ⟨_, _, _, _, _, vpO, _, _, haO, _, _, _, _, _, _, _, _, hrO⟩⟩,
      ⟨w, R, A, u, rn, vp, rv, st, hargs, hw1, hwW, hRA, hRu, hrnW, hrvW, hpcW, hvW, hst0⟩,
      hs0Max⟩ hcont
  subst hmEq; subst hargs; injection haO with _ haO'; simp only [List.cons.injEq, and_true] at haO'
  have hvpEq : vpO = vp := by rcases haO' with ⟨_, _, _, _, hvpE, _⟩; exact hvpE.symm
  subst vpO; have hvpFp : vp + 25 ≤ fp := by have := hrO.1; omega
  dsimp only [diagStepRAMMicroBodyMem] at hs0Max; let E0 := diagMicroEnv w R A u rn vp rv 0
  have henv0 : (fun j : Fin 22 => ([w, R, A, u, rn, vp, rv] : List ℕ).getD j.1 0) =
      E0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by apply fin22_ext <;> rfl
  rw [henv0] at hf0; let v := fun t => ms0.mem.getD (vp + t) 0
  have hvEqSt := (decodeRAMStateVec_iff_vec v).2 st hst0.2.2
  have hvIff := (decodeRAMStateVec_iff_vec v).1.mp (by rw [hst0.2.2]; rfl)
  let ph := v 17; let pad := v 23; let ch := v 24; let pc := v 16; let ra := R * A
  have hph6 : ph < 6 := hvIff.1; have hpad2 : pad < 2 := hvIff.2.1
  have hch2 : ch < 2 := hvIff.2.2.1; have hstPcEq : pc = st.pc := hvEqSt.2.1.symm
  have hpcW' : pc < 2 ^ w := hstPcEq ▸ hpcW
  have hPowW1 : 2 ^ (w + 1) < 2 ^ cfg.W := cWp (by omega)
  have hpcPhW : pc + ph < 2 ^ cfg.W := by
    have h1 : 6 ≤ 2 ^ (w + 2) :=
      le_trans (by decide : 6 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2 ^ w ≤ 2 ^ (w + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (w + 3) < 2 ^ cfg.W := cWp (by omega)
    rw [pow_succ'] at h3; omega
  let Mf0 := MF cfg dataBits witBits Mut fp 22 ms0; let Mk := Mk lib cfg dataBits witBits
  let MutR (rP : ℕ) : ℕ → Prop := fun a => Mut a ∨ (rP ≤ a ∧ a < rP + 30)
  let InvCopy (rP idx Δ : ℕ) (s : MiniState) : Prop :=
    MF cfg dataBits witBits (MutR rP) fp 22 ms0
      (diagMicroEnv w R A u rn vp rv rP 0 0 0 0 0 idx 0 0 0 0 0 0 0 0) vs cs Δ s ∧
    ms0.mem.length ≤ rP ∧ rP + 30 ≤ s.mem.length ∧ (∀ t, t < 30 → rP + t ≠ cfg.M) ∧
    (∀ t, t < idx → s.mem.getD (rP + 1 + t) 0 = v t)
  have hAlloc : Mk (dgAlloc (7 : Fin 22) (.const 30))
      (Mf0 (E0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs cs 0) (fun s => ∃ rP, InvCopy rP 0 54 s) 14 :=
    dgAlloc_ok (K := 22) (Δ := 0) (len := 30) (maxM := 24) (maxT := 14) (by decide) (by decide)
      (fun _ hf => by
        have := hf.2.2; refine ⟨_, hf, cW (by decide), rfl, by omega,
          fun _ rP hf' _ hsLen hp30 => ?_⟩
        have hM : ∀ t, t < 30 → rP + t ≠ cfg.M := fun t _ => by
          have := hf.1.1.hLen; dsimp only [MiniCfg.minAddr] at this; omega
        have hupd : Function.update (E0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) 7 rP =
            diagMicroEnv w R A u rn vp rv rP 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by
          apply fin22_ext <;> rfl
        rw [hupd] at hf'
        exact ⟨rP, hf', le_trans hf.2.1.1 hsLen, hp30, hM,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  have hRest : ∀ rP, ms0.mem.length ≤ rP → Mk (dgSeqs [diagMicroCopyCode, dgSets diagMicroHdrSteps,
        seqMini ((MiniExpr.bin .eq (.var 9) (.const 0) : MiniExpr 22).compile 0)
          (ifJzMini diagMicroPadCode
            (seqMini ((MiniExpr.bin .lt (.var 8) (.const 5) : MiniExpr 22).compile 0)
              (ifJzMini (diagMicroExecCode offPhase5) diagMicroFetchCode))),
        seqMini ((MiniExpr.var 7 : MiniExpr 22).compile 0) freeFrameProg]) (InvCopy rP 0 54)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 22) ms0 s' ∧
          s'.mem.length ≤ ms0.mem.length + diagStepRAMMicroBodyMem ∧
          DiagStepRAMPost cfg ms0.mem [w, R, A, u, rn, vp, rv] s'.mem res) 4980 := by
    intro rP hmrP; let E := diagMicroEnv w R A u rn vp rv rP
    let Mf := MF cfg dataBits witBits (MutR rP) fp 22 ms0
    have hM30 : ∀ t, t < 30 → rP + t ≠ cfg.M := fun t _ => by
      have := hf0.1.1.hLen; dsimp only [MiniCfg.minAddr] at this; omega
    have hfp22 : fp + 22 ≤ rP := by have := hf0.1.1.hLen; omega
    let St := fun ph' pad' ch' pc' ra' idx' rxS op' rX rY rZ p5 okF tmp Δ s =>
      Mf (E ph' pad' ch' pc' ra' idx' rxS op' rX rY rZ p5 okF tmp) vs cs Δ s ∧
      rP + 30 ≤ s.mem.length ∧ (∀ t, t < 30 → rP + t ≠ cfg.M)
    let CopyOk : MiniState → Prop := fun s => ∀ t, t < 24 → s.mem.getD (rP + 1 + t) 0 = v t
    have hCopyPres : ∀ (s s' : MiniState), MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 22) s s' →
        rP + 30 ≤ s.mem.length → CopyOk s → CopyOk s' := fun _ _ hfr _ hc t ht => by
      rw [show rP + 1 + t = rP + (1 + t) by omega,
        memFrame_getD hfr (by omega) (by omega) (hM30 (1 + t) (by omega)), ← Nat.add_assoc]
      exact hc t ht
    have hCopy : Mk diagMicroCopyCode (InvCopy rP 0 54) (InvCopy rP 24 2200) 1300 := by
      intro code; exact miniStateOk_mono (fun _ ⟨hf, _, hr30, _, hk⟩ => ⟨hf, hr30, hk⟩)
        (fun _ ⟨hf, hr30, hk⟩ => ⟨hf, hmrP, hr30, hM30, hk⟩) le_rfl
        (diagMicro_copy_ok (Mut := Mut) hst0.1 hvpFp hfp22 hmrP hs0Max hM30 hst0.2.1)
    have hLdMem : ∀ {s : MiniState} {Δ : ℕ} {e0 e : Fin 22 → ℕ}, Mf e0 vs cs Δ s →
        s.mem.length ≤ cfg.maxMem →
        ∀ (o : ℕ) (ho : o < 25) (eOff : MiniExpr 22), e 5 = vp →
        eOff.indep cfg witBits (fun a => fp ≤ a ∧ a < fp + 22) s.mem e →
        eOff.eval cfg witBits s.mem e = o →
        (MiniExpr.load (.bin .add (.var 5) eOff)).indep cfg witBits
          (fun a => fp ≤ a ∧ a < fp + 22) s.mem e ∧ s.mem.getD (vp + o) 0 = v o := by
      intro s Δ e0 e hf hlenS o ho eOff he5 hind hev
      have hvpB : vp + o < s.mem.length := by have := hf.2.1.1; have := hst0.1; omega
      refine ⟨⟨⟨oAd, trivial, hind, ?_⟩, ?_, ?_, ?_⟩,
        memFrame_below_fp_getD hf.2.1 (by have := hst0.1; omega) (by omega) (hst0.2.1 o ho)⟩
      all_goals dsimp only [MiniExpr.eval, miniBinEval]; rw [he5, hev]
      · exact cWm hlenS hvpB
      · exact hvpB
      · omega
      · exact hst0.2.1 o ho
    have hlSeq : Mk (dgSets diagMicroHdrSteps) (InvCopy rP 24 2200)
        (fun s => St ph pad ch pc ra 24 0 0 0 0 0 0 0 0 2350 s ∧ CopyOk s) 90 :=
      miniStateOk_mono (fun _ ⟨hf, _, hr30, _, hc⟩ => ⟨hf, hr30, hc⟩)
        (fun _ ⟨hf, hr30, hc⟩ => ⟨⟨hf, hr30, hM30⟩, hc⟩) le_rfl
        (dgSets_mut_ok diagMicroHdrSteps
          (Extra := fun s => rP + 30 ≤ s.mem.length ∧ CopyOk s) (Δ' := 150) (maxT := 90)
          (fun s s' ⟨hr30, hc⟩ hfr => ⟨le_trans hr30 hfr.1, hCopyPres s s' hfr hr30 hc⟩)
          (by dsimp only [diagMicroHdrSteps, dgSetsMem, MiniExpr.memCost]; decide)
          (by dsimp only [diagMicroHdrSteps, dgSetsTime, MiniExpr.timeCost]; decide) (by omega)
          (fun s hf _ => by
            have hlenS : s.mem.length ≤ cfg.maxMem := by have := hf.2.2; omega
            dsimp only [diagMicroHdrSteps]
            let lI := fun {e} o (ho : o < 25) (he : e 5 = vp) =>
              (hLdMem (e := e) hf hlenS o ho (.const o) he (cW (by omega)) rfl).1
            have lV : ∀ o (_ : o < 25), s.mem.getD (vp + o) 0 = v o := fun o ho =>
              (hLdMem (e := fun _ => vp) hf hlenS o ho (.const o) rfl (cW (by omega)) rfl).2
            refine dgSc (env' := E ph 0 0 0 0 24 0 0 0 0 0 0 0 0) (lI 17 (by decide) rfl)
              (by apply fin22_ext <;> first | rfl | exact lV 17 (by decide)) ?_
            refine dgSc (env' := E ph pad 0 0 0 24 0 0 0 0 0 0 0 0) (lI 23 (by decide) rfl)
              (by apply fin22_ext <;> first | rfl | exact lV 23 (by decide)) ?_
            refine dgSc (env' := E ph pad ch 0 0 24 0 0 0 0 0 0 0 0) (lI 24 (by decide) rfl)
              (by apply fin22_ext <;> first | rfl | exact lV 24 (by decide)) ?_
            refine dgSc (env' := E ph pad ch pc 0 24 0 0 0 0 0 0 0 0) (lI 16 (by decide) rfl)
              (by apply fin22_ext <;> first | rfl | exact lV 16 (by decide)) ?_
            exact dgSc (env' := E ph pad ch pc ra 24 0 0 0 0 0 0 0 0)
              (by exact ⟨oMl, trivial, trivial, hRA⟩)
              (by apply fin22_ext <;> rfl) ⟨trivial, rfl⟩))
    let resMatch : MiniState → Prop := fun s =>
      match stepRAMMicro w R A u rn (ch == 1) rv st with
      | none => StepRAMResOk cfg s.mem rP false ramInitState ⟨.dummy, 0, 0, false, 0⟩
      | some (st', p') => StepRAMResOk cfg s.mem rP true st' p'
    let PostMicro : MiniState → Prop := fun s =>
      (∃ idx1 rxS op rX rY rZ p5 okF tmp,
        St ph pad ch pc ra idx1 rxS op rX rY rZ p5 okF tmp 9200 s) ∧ resMatch s
    have hPM_safe : ∀ s, PostMicro s → cfg.minAddr ≤ s.mem.length ∧
        s.mem.length + 4 ≤ cfg.maxMem := fun _ ⟨⟨_, _, _, _, _, _, _, _, _, hf, _⟩, _⟩ => by
      have := hf.2.2; exact ⟨hf.1.1.hLen, by omega⟩
    have hPM_pc : ∀ p s, PostMicro s → PostMicro { s with pc := p } :=
      fun p _ ⟨⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, hf, hr30, hM⟩, rm⟩ =>
        ⟨⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, mutFrameInv_with_pc p hf, hr30, hM⟩, rm⟩
    have hPadBranch : Mk diagMicroPadCode
        (fun s => pad = 1 ∧ St ph pad ch pc ra 24 0 0 0 0 0 0 0 0 2362 s ∧ CopyOk s)
        PostMicro 160 := by
      let envP := E ph pad ch pc ra 24 0 0 0 0 0 0 0 0
      let P := fun (m : List ℕ) => pad = 1 ∧ ∀ t, t < 24 → m.getD (rP + 1 + t) 0 = v t
      let Q := fun (m : List ℕ) => pad = 1 ∧ (∀ t, t < 24 → m.getD (rP + 1 + t) 0 = v t) ∧
        m.getD rP 0 = (if ch = 0 then 1 else 0) ∧ m.getD (rP + 25) 0 = 3 ∧
        m.getD (rP + 26) 0 = 0 ∧ m.getD (rP + 27) 0 = rn ∧ m.getD (rP + 28) 0 = 0 ∧
        m.getD (rP + 29) 0 = 0
      have hds : Mk (dgStores 7 diagMicroPadStores)
          (fun s => Mf envP vs cs 2362 s ∧ rP + 30 ≤ s.mem.length ∧ P s.mem)
          (fun s' => Mf envP vs cs (2362 + dgStoresMem diagMicroPadStores) s' ∧
            rP + 30 ≤ s'.mem.length ∧ Q s'.mem)
          (dgStoresTime diagMicroPadStores) :=
        dgStMicro (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (rP := rP) (ms0 := ms0) (vs := vs) (cs := cs)
          (e := envP) (Δ := 2362) diagMicroPadStores P Q rfl
        hmrP hfp22 hM30 (fun _ _ _ => by
          dsimp only [diagMicroPadStores, dgStoresSafe, MiniExpr.eval, envP, E, diagMicroEnv]
          exact ⟨cW0, ⟨oEq, trivial, cW0, trivial⟩, by decide,
            cW (by decide), cW (by decide), by decide, cW (by decide), cW0, by decide,
            cW (by decide), trivial, by decide, cW (by decide), cW0, by decide,
            cW (by decide), cW0, by decide, trivial⟩)
        (fun _ _ _ ⟨hpad, hc⟩ _ _ hvals => ⟨hpad, fun t ht => by
            rw [show rP + 1 + t = rP + (1 + t) by omega, hvals (1 + t) (by omega)]
            dsimp only [diagMicroPadStores, dgStoresEval, MiniExpr.eval, Function.update]
            simp only [show 1 + t ≠ 29 by omega, show 1 + t ≠ 28 by omega,
              show 1 + t ≠ 27 by omega, show 1 + t ≠ 26 by omega, show 1 + t ≠ 25 by omega,
              show 1 + t ≠ 0 by omega, ↓reduceDIte]
            rw [← Nat.add_assoc]; exact hc t ht,
          by rw [show rP = rP + 0 by omega, hvals 0 (by decide)]; simp [diagMicroPadStores,
              dgStoresEval, MiniExpr.eval, miniBinEval, envP, E, diagMicroEnv, Function.update],
          by rw [hvals _ (by decide)]; simp [diagMicroPadStores, dgStoresEval, MiniExpr.eval,
              envP, E, Function.update],
          by rw [hvals _ (by decide)]; simp [diagMicroPadStores, dgStoresEval, MiniExpr.eval,
              envP, E, Function.update],
          by rw [hvals _ (by decide)]; simp [diagMicroPadStores, dgStoresEval, MiniExpr.eval,
              envP, E, diagMicroEnv, Function.update],
          by rw [hvals _ (by decide)]; simp [diagMicroPadStores, dgStoresEval, MiniExpr.eval,
              envP, E, Function.update],
          by rw [hvals _ (by decide)]; simp [diagMicroPadStores, dgStoresEval, MiniExpr.eval,
              envP, E, Function.update]⟩)
        (by dsimp only [diagMicroPadStores, dgStoresMem, MiniExpr.memCost]; omega)
      intro code; refine miniStateOk_mono (fun _ ⟨hpad, ⟨hf, hr30, _⟩, hc⟩ => ⟨hf, hr30, hpad, hc⟩)
        (fun s ⟨hf, hr30, hpad, hc, h0, h25, h26, h27, h28, h29⟩ => ?_)
        (by dsimp only [diagMicroPadStores, dgStoresTime, MiniExpr.timeCost]; decide) hds
      refine ⟨⟨24, 0, 0, 0, 0, 0, 0, 0, 0, mutFrameInv_mono_delta (by
        dsimp only [diagMicroPadStores, dgStoresMem, MiniExpr.memCost]; omega) hf, hr30, hM30⟩, ?_⟩
      have hstPad : st.padded = true := by simpa [pad, hpad] using hvEqSt.2.2.2.2.1
      have hstHal : st.halted = some true := hvEqSt.2.2.2.2.2.mpr hstPad
      have hprDec : ProbeMemOk cfg s.mem (rP + 25) ⟨.dummy, 0, rn, false, 0⟩ :=
        ⟨hr30, fun t ht => by rw [Nat.add_assoc]; exact hM30 (25 + t) (by omega), by
          dsimp only [decodeProbeTuple, decodeMemRegion]
          rw [Nat.add_zero, h25, h26, h27, h28, h29]; rfl⟩
      dsimp only [resMatch, stepRAMMicro]; rw [if_pos hstPad]; by_cases hch0 : ch = 0
      · have hchf : (v 24 == 1) = false := beq_false_of_ne (by dsimp only [ch] at hch0; omega)
        rw [if_pos ⟨hstHal, hchf⟩]
        exact ⟨hr30, hM30, by simpa [hch0] using h0, fun _ => ⟨fun r => by
            rw [hc r.val (by omega)]; exact (hvEqSt.1 r).symm,
          by rw [show rP + 17 = rP + 1 + 16 by omega, hc 16 (by decide)]; exact hvEqSt.2.1.symm,
          by rw [show rP + 18 = rP + 1 + 17 by omega, hc 17 (by decide)]; exact hvEqSt.2.2.1.symm,
          fun b => by rw [show rP + 19 + b.val = rP + 1 + (18 + b.val) by omega,
            hc (18 + b.val) (by omega)]; exact (hvEqSt.2.2.2.1 b).symm,
          by rw [show rP + 24 = rP + 1 + 23 by omega, hc 23 (by decide)]
             exact hvEqSt.2.2.2.2.1.symm,
          hvEqSt.2.2.2.2.2, fun hnp => by simp [hstPad] at hnp, hprDec⟩⟩
      · rw [if_neg (by
          simp only [beq_eq_false_iff_ne, ne_eq, not_and, Decidable.not_not]
          intro _; omega)]
        exact ⟨hr30, hM30, by simpa [hch0] using h0, fun h => False.elim (Bool.false_ne_true h)⟩
    let SlotM (M : ℕ → Prop) (f : ℕ → ℕ) (m : List ℕ) : Prop :=
      ∀ t, t < 30 → M t → m.getD (rP + t) 0 = f t
    have hSlotM_frame : ∀ {M f s s'}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 22) s s' →
        rP + 30 ≤ s.mem.length → SlotM M f s.mem → SlotM M f s'.mem :=
      fun hfr _ hs t ht hm => by
        rw [memFrame_getD hfr (by omega) (by omega) (hM30 t ht)]; exact hs t ht hm
    have hFetchBranch : Mk diagMicroFetchCode
        (fun s => pad = 0 ∧ ph < 5 ∧ St ph pad ch pc ra 24 0 0 0 0 0 0 0 0 2374 s ∧ CopyOk s)
        PostMicro 260 := by
      let fA := pc + ph; let envF := E ph pad ch pc ra 24 0 0 0 0 0 0 0 fA
      let ExF : MiniState → Prop := fun s => rP + 30 ≤ s.mem.length ∧ pad = 0 ∧ ph < 5 ∧ CopyOk s
      have hf0' : Mk (dgSet (21 : Fin 22) (.bin .add (.var 11) (.var 8)))
          (fun s => Mf (E ph pad ch pc ra 24 0 0 0 0 0 0 0 0) vs cs 2374 s ∧ ExF s)
          (fun s => Mf envF vs cs 2402 s ∧ ExF s) 14 :=
        dgSet_mut_ok (lib := lib) (cfg := cfg) (Mut := MutR rP) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 22) (ms0 := ms0) (vs := vs) (cs := cs)
          (i := 21) (e := .bin .add (.var 11) (.var 8))
          (env := E ph pad ch pc ra 24 0 0 0 0 0 0 0 0) (env' := envF) (Δ := 2374) (Δ' := 28)
          (maxT := 14) (P := ExF) (Q := ExF)
        (by decide) (by decide) (by dsimp only [MiniExpr.memCost]; omega)
        (fun s _ ⟨hr30, hp, hlt, hc⟩ =>
          ⟨⟨oAd, trivial, trivial, hpcPhW⟩, by apply fin22_ext <;> rfl,
            fun _ hfr => ⟨le_trans hr30 hfr.1, hp, hlt, hCopyPres s _ hfr hr30 hc⟩⟩)
      let P := fun (m : List ℕ) => pad = 0 ∧ ph < 5 ∧ ∀ t, t < 24 → m.getD (rP + 1 + t) 0 = v t
      let f0 : ℕ → ℕ := fun t => v (t - 1)
      let fF : ℕ → ℕ := fun t => if t = 29 then rv else if t = 28 then 0 else if t = 27 then rn
        else if t = 26 then fA else if t = 25 then 0 else if t = 24 then 0
        else if t = 19 + ph then rv else if t = 18 then ph + 1
        else if t = 0 then (if fA < ra then 1 else 0) * (if ch = 0 then 1 else 0) else f0 t
      let Q := fun (m : List ℕ) => pad = 0 ∧ ph < 5 ∧ ∀ t, t < 30 → m.getD (rP + t) 0 = fF t
      have hfStores : Mk (dgStores 7 diagMicroFetchStores)
          (fun s => Mf envF vs cs 2402 s ∧ rP + 30 ≤ s.mem.length ∧ P s.mem)
          (fun s' => Mf envF vs cs (2402 + dgStoresMem diagMicroFetchStores) s' ∧
            rP + 30 ≤ s'.mem.length ∧ Q s'.mem)
          (dgStoresTime diagMicroFetchStores) :=
        dgStMicro (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (rP := rP) (ms0 := ms0) (vs := vs) (cs := cs)
          (e := envF) (Δ := 2402) diagMicroFetchStores P Q
        rfl hmrP hfp22 hM30 (fun _ _ ⟨_, hlt5, _⟩ => by
          dsimp only [diagMicroFetchStores, dgStoresSafe, MiniExpr.eval, miniBinEval, envF, E,
            diagMicroEnv]
          exact ⟨cW0, ⟨oMl, ⟨oLt, trivial, trivial, trivial⟩, ⟨oEq, trivial, cW0, trivial⟩,
              lt_of_le_of_lt (mul_le1 (ite01_le1 _) (ite01_le1 _)) cW1⟩, by decide,
            cW (by decide), ⟨oAd, trivial, cW1, cW (by change ph + 1 < 32; omega)⟩, by decide,
            ⟨oAd, cW (by decide), trivial, cW (by change 19 + ph < 32; omega)⟩,
              trivial, by change 19 + ph < 30; omega,
            cW (by decide), cW0, by decide, cW (by decide), cW0, by decide,
            cW (by decide), trivial, by decide, cW (by decide), trivial, by decide,
            cW (by decide), cW0, by decide, cW (by decide), trivial, by decide, trivial⟩)
        (fun m0 _ _ ⟨hp0, hlt5, hc⟩ _ _ hvals => ⟨hp0, hlt5, fun t ht => by
          rw [hvals t ht]
          have hbase : ∀ k, 1 ≤ k → k < 25 → m0.getD (rP + k) 0 = f0 k := fun k _ _ => by
            rw [show rP + k = rP + 1 + (k - 1) by omega]; exact hc (k - 1) (by omega)
          dsimp only [diagMicroFetchStores, dgStoresEval, MiniExpr.eval, miniBinEval,
            fF, Function.update]
          simp only [show envF 6 = rv from rfl, show envF 4 = rn from rfl,
            show envF 21 = fA from rfl, show envF 8 = ph from rfl, show envF 12 = ra from rfl,
            show envF 10 = ch from rfl]
          by_cases h1 : t = 0 ∨ t = 18 ∨ t = 19 + ph ∨ (24 ≤ t ∧ t ≤ 29)
          · rcases h1 with rfl | rfl | rfl | hhi
            · simp [show 0 ≠ 19 + ph by omega]
            · simp [show 18 ≠ 19 + ph by omega]
            · simp [show 19 + ph ≠ 29 by omega, show 19 + ph ≠ 28 by omega,
                show 19 + ph ≠ 27 by omega, show 19 + ph ≠ 26 by omega,
                show 19 + ph ≠ 25 by omega, show 19 + ph ≠ 24 by omega]
            · have := hhi.1; have := hhi.2; interval_cases t <;> simp
          · simp only [show t ≠ 29 by omega, show t ≠ 28 by omega, show t ≠ 27 by omega,
              show t ≠ 26 by omega, show t ≠ 25 by omega, show t ≠ 24 by omega,
              show t ≠ 19 + ph by omega, show t ≠ 18 by omega, show t ≠ 0 by omega,
              ↓reduceDIte, ↓reduceIte]
            exact hbase t (by omega) (by omega)⟩)
        (by dsimp only [diagMicroFetchStores, dgStoresMem, MiniExpr.memCost]; omega)
      intro code
      refine miniStateOk_mono (fun _ ⟨hp0, hlt5, ⟨hf, hr30, _⟩, hc⟩ => ⟨hf, hr30, hp0, hlt5, hc⟩)
        (fun s ⟨hf, hr30, hp0, hlt5, hS⟩ => ?_)
        (by dsimp only [diagMicroFetchStores, dgStoresTime, MiniExpr.timeCost]; decide)
        (miniStateOk_seq hf0' hfStores)
      refine ⟨⟨24, 0, 0, 0, 0, 0, 0, 0, fA, mutFrameInv_mono_delta (by
        dsimp only [diagMicroFetchStores, dgStoresMem, MiniExpr.memCost]; omega) hf, hr30, hM30⟩,
        ?_⟩
      have hnp : st.padded = false := Bool.eq_false_iff.mpr fun ht => by
        have := hvEqSt.2.2.2.2.1; simp [pad, hp0, ht] at this
      have hnh : st.halted = none := decodeRAMStateVec_halted_none hst0.2.2 hnp
      have hstPh : st.phase.val < 5 := by rw [hvEqSt.2.2.1]; exact hlt5
      have hfEq : st.pc + st.phase.val = fA := by rw [hvEqSt.2.1, hvEqSt.2.2.1]
      have hprDec : ProbeMemOk cfg s.mem (rP + 25) ⟨.descr, fA, rn, false, rv⟩ :=
        ⟨hr30, fun t ht => by rw [Nat.add_assoc]; exact hM30 (25 + t) (by omega), by
          dsimp only [decodeProbeTuple, decodeMemRegion]
          rw [Nat.add_zero, hS 25 (by decide), show rP + 25 + 1 = rP + 26 by omega,
            hS 26 (by decide), show rP + 25 + 2 = rP + 27 by omega, hS 27 (by decide),
            show rP + 25 + 3 = rP + 28 by omega, hS 28 (by decide),
            show rP + 25 + 4 = rP + 29 by omega, hS 29 (by decide)]; simp [fF]⟩
      dsimp only [resMatch, stepRAMMicro]
      rw [if_neg (by simp [hnp]), if_neg (by simp [hnh]), dif_pos hstPh, hfEq]
      by_cases hcond : fA < ra ∧ ch = 0
      · have hchf : (v 24 == 1) = false := beq_false_of_ne (by dsimp only [ch] at hcond; omega)
        rw [if_pos ⟨hcond.1, hchf⟩]
        refine ⟨hr30, hM30, by
            rw [show rP = rP + 0 by omega, hS 0 (by decide)]
            simp [fF, if_neg (show 0 ≠ 19 + ph by omega), hcond.1, hcond.2],
          fun _ => ⟨fun r => ?_, ?_, ?_, fun b => ?_, ?_, by simp [hnp, hnh], fun _ => hnh, hprDec⟩⟩
        · rw [Nat.add_assoc, hS (1 + r.val) (by omega)]; dsimp only [fF, f0]
          simp only [show 1 + r.val ≠ 29 by omega, show 1 + r.val ≠ 28 by omega,
            show 1 + r.val ≠ 27 by omega, show 1 + r.val ≠ 26 by omega,
            show 1 + r.val ≠ 25 by omega, show 1 + r.val ≠ 24 by omega,
            show 1 + r.val ≠ 19 + ph by omega, show 1 + r.val ≠ 18 by omega,
            show 1 + r.val ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
          exact (hvEqSt.1 r).symm
        · rw [hS 17 (by decide)]; simp [fF, f0, show 17 ≠ 19 + ph by omega, hvEqSt.2.1]
        · rw [hS 18 (by decide), show fF 18 = ph + 1 by simp [fF, show 18 ≠ 19 + ph by omega]]
          exact congrArg (· + 1) hvEqSt.2.2.1.symm
        · rw [Nat.add_assoc, hS (19 + b.val) (by omega)]; dsimp only [fF, f0]
          by_cases hbp : b.val = ph
          · have hfb : b = ⟨st.phase.val, hstPh⟩ := Fin.ext (by rw [hvEqSt.2.2.1]; exact hbp)
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_pos (by omega), hfb, Function.update_self]
          · have hfb : b ≠ ⟨st.phase.val, hstPh⟩ := fun he =>
              hbp (by simpa [hvEqSt.2.2.1, ph] using congrArg Fin.val he)
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), Function.update_of_ne hfb,
              show 19 + b.val - 1 = 18 + b.val by omega]
            exact (hvEqSt.2.2.2.1 b).symm
        · rw [hS 24 (by decide)]; simp [fF, hnp]
      · have hnot : ¬ (fA < ra ∧ (v 24 == 1) = false) := fun ⟨ha, hb⟩ => hcond ⟨ha, by
          rcases (by omega : ch = 0 ∨ ch = 1) with h | h
          · exact h
          · dsimp only [ch] at h; simp [h] at hb⟩
        rw [if_neg hnot]; refine ⟨hr30, hM30, ?_, fun h => False.elim (Bool.false_ne_true h)⟩
        rw [show rP = rP + 0 by omega, hS 0 (by decide)]
        dsimp only [fF]; rw [if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by omega), if_neg (by decide), if_pos rfl]
        by_cases ha : fA < ra <;> by_cases hc0 : ch = 0
        · exact absurd ⟨ha, hc0⟩ hcond
        · simp [hc0]
        · simp [ha]
        · simp [ha]
    have hExecBranch : Mk (diagMicroExecCode offPhase5)
        (fun s => pad = 0 ∧ ph = 5 ∧ St ph pad ch pc ra 24 0 0 0 0 0 0 0 0 2374 s ∧ CopyOk s)
        PostMicro 3520 := by
      let op := v 18; let rx := v 19; let ry := v 20; let rz := v 21; let imm := v 22
      let ok0 := if op < 17 then 1 else 0; let ok1 := ok0 * (if rx < 16 then 1 else 0)
      let rxS := (if rx < 16 then 1 else 0) * rx; let rX := v rxS
      let ok2 := ok1 * (if ry < 16 then 1 else 0)
      let ryS := (if ry < 16 then 1 else 0) * ry; let rY := v ryS
      let okF := ok2 * (if rz < 16 then 1 else 0)
      let rzS := (if rz < 16 then 1 else 0) * rz; let rZ := v rzS
      have hrxS16 : rxS < 16 := by dsimp only [rxS]; split_ifs <;> omega
      have hryS16 : ryS < 16 := by dsimp only [ryS]; split_ifs <;> omega
      have hrzS16 : rzS < 16 := by dsimp only [rzS]; split_ifs <;> omega
      have hok1_1 : ok1 ≤ 1 := mul_le1 (ite01_le1 _) (ite01_le1 _)
      have hok2_1 : ok2 ≤ 1 := mul_le1 hok1_1 (ite01_le1 _)
      have hokF1 : okF ≤ 1 := mul_le1 hok2_1 (ite01_le1 _)
      let p5Word := diagPhase5Out w R A u ch pc op rX rY rZ imm rv
      let eExF := E ph pad ch pc ra 24 rxS op rX rY rZ 0 okF imm
      have hExPre : Mk (dgSets diagMicroExecPreSteps)
          (fun s => St ph pad ch pc ra 24 0 0 0 0 0 0 0 0 2374 s ∧ pad = 0 ∧ ph = 5 ∧ CopyOk s)
          (fun s => St ph pad ch pc ra 24 rxS op rX rY rZ 0 okF imm 2864 s ∧
            pad = 0 ∧ ph = 5 ∧ CopyOk s) 280 :=
        miniStateOk_mono (fun _ ⟨⟨hf, hr30, _⟩, hp0, hph5, hc⟩ => ⟨hf, hp0, hph5, hr30, hc⟩)
          (fun _ ⟨hf, hp0, hph5, hr30, hc⟩ => ⟨⟨hf, hr30, hM30⟩, hp0, hph5, hc⟩) le_rfl
          (dgSets_mut_ok diagMicroExecPreSteps
            (Extra := fun s => pad = 0 ∧ ph = 5 ∧ rP + 30 ≤ s.mem.length ∧ CopyOk s)
            (Δ' := 490) (maxT := 280) (fun s s' ⟨hp0, hph5, hr30, hc⟩ hfr =>
              ⟨hp0, hph5, le_trans hr30 hfr.1, hCopyPres s s' hfr hr30 hc⟩)
            (by dsimp only [diagMicroExecPreSteps, dgSetsMem, MiniExpr.memCost]; decide)
            (by dsimp only [diagMicroExecPreSteps, dgSetsTime, MiniExpr.timeCost]; decide)
            (by omega) (fun s hf _ => by
              have hlenS : s.mem.length ≤ cfg.maxMem := by have := hf.2.2; omega
              let lI := fun {e : Fin 22 → ℕ} (o : ℕ) (ho : o < 25) (he : e 5 = vp) =>
                (hLdMem (e := e) hf hlenS o ho (.const o) he (cW (by omega)) rfl).1
              have lV : ∀ (o : ℕ), o < 25 → s.mem.getD (vp + o) 0 = v o := fun o ho =>
                (hLdMem (e := fun _ => vp) hf hlenS o ho (.const o) rfl (cW (by omega)) rfl).2
              let hS16 := fun {e : Fin 22 → ℕ} {o : ℕ} (vIdx : Fin 22) (ho : o < 16)
                  (he5 : e 5 = vp) (hoE : e vIdx = o) =>
                (hLdMem (e := e) hf hlenS o (by omega) (.var vIdx) he5 trivial hoE).1
              let EE := E ph pad ch pc ra 24
              dsimp only [diagMicroExecPreSteps]
              refine dgSc (env' := EE 0 op 0 0 0 0 0 0) (lI 18 (by decide) rfl)
                (by apply fin22_ext <;> first | rfl | exact lV 18 (by decide)) ?_
              refine dgSc (env' := EE 0 op 0 0 0 0 ok0 0)
                (by exact ⟨oLt, trivial, cW (by decide), trivial⟩)
                (by apply fin22_ext <;> rfl) ?_
              refine dgSc (env' := EE 0 op 0 0 0 0 ok0 rx) (lI 19 (by decide) rfl)
                (by apply fin22_ext <;> first | rfl | exact lV 19 (by decide)) ?_
              refine dgSc (env' := EE 0 op 0 0 0 0 ok1 rx)
                (by exact ⟨oMl, trivial, ⟨oLt, trivial, cW (by decide), trivial⟩,
                  lt_of_le_of_lt hok1_1 cW1⟩) (by apply fin22_ext <;> rfl) ?_
              refine dgSc (env' := EE rxS op 0 0 0 0 ok1 rx)
                (by exact ⟨oMl, ⟨oLt, trivial, cW (by decide), trivial⟩, trivial,
                  lt_trans hrxS16 (cW (k := 16) (by decide))⟩) (by apply fin22_ext <;> rfl) ?_
              refine dgSc (env' := EE rxS op rX 0 0 0 ok1 rx) (hS16 14 hrxS16 rfl rfl)
                (by apply fin22_ext <;> first | rfl | exact lV rxS (by omega)) ?_
              refine dgSc (env' := EE rxS op rX 0 0 0 ok1 ry) (lI 20 (by decide) rfl)
                (by apply fin22_ext <;> first | rfl | exact lV 20 (by decide)) ?_
              refine dgSc (env' := EE rxS op rX 0 0 0 ok2 ry)
                (by exact ⟨oMl, trivial, ⟨oLt, trivial, cW (by decide), trivial⟩,
                  lt_of_le_of_lt hok2_1 cW1⟩) (by apply fin22_ext <;> rfl) ?_
              refine dgSc (env' := EE rxS op rX 0 0 0 ok2 ryS)
                (by exact ⟨oMl, ⟨oLt, trivial, cW (by decide), trivial⟩, trivial,
                  lt_trans hryS16 (cW (k := 16) (by decide))⟩) (by apply fin22_ext <;> rfl) ?_
              refine dgSc (env' := EE rxS op rX rY 0 0 ok2 ryS) (hS16 21 hryS16 rfl rfl)
                (by apply fin22_ext <;> first | rfl | exact lV ryS (by omega)) ?_
              refine dgSc (env' := EE rxS op rX rY 0 0 ok2 rz) (lI 21 (by decide) rfl)
                (by apply fin22_ext <;> first | rfl | exact lV 21 (by decide)) ?_
              refine dgSc (env' := EE rxS op rX rY 0 0 okF rz)
                (by exact ⟨oMl, trivial, ⟨oLt, trivial, cW (by decide), trivial⟩,
                  lt_of_le_of_lt hokF1 cW1⟩) (by apply fin22_ext <;> rfl) ?_
              refine dgSc (env' := EE rxS op rX rY 0 0 okF rzS)
                (by exact ⟨oMl, ⟨oLt, trivial, cW (by decide), trivial⟩, trivial,
                  lt_trans hrzS16 (cW (k := 16) (by decide))⟩) (by apply fin22_ext <;> rfl) ?_
              refine dgSc (env' := EE rxS op rX rY rZ 0 okF rzS) (hS16 21 hrzS16 rfl rfl)
                (by apply fin22_ext <;> first | rfl | exact lV rzS (by omega)) ?_
              exact dgSc (env' := eExF) (lI 22 (by decide) rfl)
                (by apply fin22_ext <;> first | rfl | exact lV 22 (by decide))
                ⟨trivial, rfl⟩))
      let P5Ok : ℕ → MiniState → Prop := fun p5 s => pad = 0 ∧ ph = 5 ∧ CopyOk s ∧ rP + 30 ≤ p5 ∧
        p5 + 9 ≤ s.mem.length ∧ (∀ t, t < 9 → p5 + t ≠ cfg.M) ∧
        (∀ t, t < 9 → s.mem.getD (p5 + t) 0 = p5Word t)
      have hCallP5 : Mk (dgCall offPhase5 (19 : Fin 22) [.var 0, .var 1, .var 2, .var 3, .var 10,
          .var 11, .var 15, .var 16, .var 17, .var 18, .var 21, .var 6])
          (fun s => St ph pad ch pc ra 24 rxS op rX rY rZ 0 okF imm 2864 s ∧
            pad = 0 ∧ ph = 5 ∧ CopyOk s)
          (fun s => ∃ p5, St ph pad ch pc ra 24 rxS op rX rY rZ p5 okF imm 6984 s ∧ P5Ok p5 s)
          1740 :=
        dgCall_ok hPhase5 (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
          (fun _ _ _ _ _ h0 _ ⟨w', R', A', u', ch', pc', op', rx', ry', rz', im', rv', p5', ha',
              hr', hl0', hl2', hne', h9'⟩ => ⟨w', R', A', u', ch', pc', op', rx', ry', rz', im',
            rv', p5', ha', hr', le_trans h0.1 hl0', hl2', hne', h9'⟩)
          (fun _ _ _ _ _ _ hfp0 hfr ⟨w', R', A', u', ch', pc', op', rx', ry', rz', im', rv', p5',
              ha', hr', hl0', hl2', hne', h9'⟩ => ⟨w', R', A', u', ch', pc', op', rx', ry', rz',
            im', rv', p5', ha', hr', hl0', le_trans hl2' hfr.1, hne', fun t ht => by
              rw [memFrame_getD hfr (by omega) (by omega) (hne' t ht)]; exact h9' t ht⟩)
          (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
          (Δ := 2864) (maxΔ := 4120) (maxT := 1740)
          (maxExtra := diagStepRAMPhase5Mem) (maxTime := diagStepRAMPhase5Time)
          (by dsimp only [argsMemCost, MiniExpr.memCost, diagStepRAMPhase5Mem,
            diagStepRAMPhase5BodyMem]; decide)
          (by dsimp only [argsTimeCost, MiniExpr.timeCost, diagStepRAMPhase5Time,
            diagStepRAMPhase5BodyTime]; decide)
          (fun s ⟨⟨hf, hr30, _⟩, ⟨hp0, hph5, hc⟩⟩ => by
            have := hf.2.2
            have hev : evalArgs cfg witBits s.mem eExF [.var 0, .var 1, .var 2, .var 3, .var 10,
                .var 11, .var 15, .var 16, .var 17, .var 18, .var 21, .var 6] =
                [w, R, A, u, ch, pc, op, rX, rY, rZ, imm, rv] := rfl
            refine ⟨_, hf, by simp [argsSafe, MiniExpr.safe], by
              rw [hev]
              exact ⟨w, R, A, u, ch, pc, op, rX, rY, rZ, imm, rv, rfl, hw1, hwW, hRA, hRu, hch2,
                hpcW', hvW 18 (by decide), hvW rxS (by omega), hvW ryS (by omega),
                hvW rzS (by omega), hvW 22 (by decide), hrvW⟩,
              le_rfl, le_rfl, by
                dsimp only [argsMemCost, MiniExpr.memCost, diagStepRAMPhase5Mem,
                  diagStepRAMPhase5BodyMem] at *; omega,
              fun s' p5 hf' hfr ⟨_, _, _, _, _, _, _, _, _, _, _, _, p5', ha', hr', hsLen, hp9,
                hpM, h9⟩ => ?_⟩
            rw [hev] at ha'; simp only [List.cons.injEq, and_true] at ha'
            rcases ha' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; cases hr'
            have hupd : Function.update eExF 19 p5 =
                E ph pad ch pc ra 24 rxS op rX rY rZ p5 okF imm := by apply fin22_ext <;> rfl
            rw [hupd] at hf'
            exact ⟨p5, ⟨hf', le_trans hr30 hfr.1, hM30⟩, hp0, hph5, hCopyPres s s' hfr hr30 hc,
              by omega, hp9, hpM, h9⟩)
      have hAfterP5 : ∀ p5, Mk (dgSeqs [dgStores 7 diagMicroExecMidStores,
          seqMini ((MiniExpr.bin .eq
              (.load (.bin .add (.var 19) (.const 4))) (.const 0) : MiniExpr 22).compile 0)
            (ifJzMini (dgSeqs [dgSet (13 : Fin 22) (.const 0),
                whileMini ((MiniExpr.bin .lt (.var 13) (.const 16) : MiniExpr 22).compile 0)
                  (dgSeqs [dgStore (K := 22)
                    (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13)) (.const 0),
                    dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1))])])
              (seqMini ((MiniExpr.bin .eq
                  (.load (.bin .add (.var 19) (.const 1))) (.const 0) : MiniExpr 22).compile 0)
                (ifJzMini (dgStore (K := 22)
                    (.bin .add (.bin .add (.var 7) (.const 1)) (.var 14))
                    (.load (.bin .add (.var 19) (.const 2)))) (dgSet (21 : Fin 22) (.const 0))))),
          dgStores 7 diagMicroExecPostStores])
          (fun s => St ph pad ch pc ra 24 rxS op rX rY rZ p5 okF imm 6984 s ∧ P5Ok p5 s)
          PostMicro 1500 := by
        intro p5
        let ExecInv (idx1 idx2 : ℕ) (M : ℕ → Prop) (f : ℕ → ℕ) (Δ : ℕ) (s : MiniState) : Prop :=
          St ph pad ch pc ra idx1 rxS op rX rY rZ p5 okF idx2 Δ s ∧ pad = 0 ∧ ph = 5 ∧
          rP + 30 ≤ p5 ∧ p5 + 9 ≤ s.mem.length ∧ (∀ t, t < 9 → p5 + t ≠ cfg.M) ∧
          (∀ t, t < 9 → s.mem.getD (p5 + t) 0 = p5Word t) ∧ SlotM M f s.mem
        have hp5Ld : ∀ (m : List ℕ) (e : Fin 22 → ℕ) (k : ℕ), e 19 = p5 → rP + 30 ≤ p5 →
            p5 + 9 ≤ m.length → m.length ≤ cfg.maxMem → (∀ t, t < 9 → p5 + t ≠ cfg.M) → k < 9 →
            (MiniExpr.load (.bin .add (.var 19) (.const k))).indep cfg witBits
              (fun a => fp ≤ a ∧ a < fp + 22) m e := fun _ _ k he hrp5 h9 hl hM hk => by
          dsimp only [MiniExpr.indep, MiniExpr.eval, miniBinEval]; rw [he]
          exact ⟨⟨oAd, trivial, cW (by omega),
            lt_trans (by omega) (lt_of_le_of_lt hl cfg.hMaxW)⟩,
            by omega, by omega, hM k hk⟩
        let e0 : ℕ → ℕ := fun t => v (t - 1)
        let e8 : ℕ → ℕ := fun t => if t = 24 then p5Word 4 else if t = 17 then p5Word 3
          else if 18 ≤ t ∧ t ≤ 23 then 0 else e0 t
        let EM : ℕ → Prop := fun t => 1 ≤ t ∧ t < 25
        let envM := E ph pad ch pc ra 24 rxS op rX rY rZ p5 okF imm
        have hMidStores : Mk (dgStores 7 diagMicroExecMidStores)
            (ExecInv 24 imm EM e0 6984) (ExecInv 24 imm EM e8 7216) 260 := by
          let PM := fun (m : List ℕ) => pad = 0 ∧ ph = 5 ∧ rP + 30 ≤ p5 ∧ p5 + 9 ≤ m.length ∧
            m.length ≤ ms0.mem.length + 6984 ∧ (∀ t, t < 9 → p5 + t ≠ cfg.M) ∧
            (∀ t, t < 9 → m.getD (p5 + t) 0 = p5Word t) ∧ SlotM EM e0 m
          let QM := fun (m : List ℕ) => pad = 0 ∧ ph = 5 ∧ rP + 30 ≤ p5 ∧ p5 + 9 ≤ m.length ∧
            (∀ t, t < 9 → p5 + t ≠ cfg.M) ∧ (∀ t, t < 9 → m.getD (p5 + t) 0 = p5Word t) ∧
            SlotM EM e8 m
          have hds : Mk (dgStores 7 diagMicroExecMidStores)
              (fun s => Mf envM vs cs 6984 s ∧ rP + 30 ≤ s.mem.length ∧ PM s.mem)
              (fun s' => Mf envM vs cs (6984 + dgStoresMem diagMicroExecMidStores) s' ∧
                rP + 30 ≤ s'.mem.length ∧ QM s'.mem)
              (dgStoresTime diagMicroExecMidStores) :=
            dgStMicro (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (rP := rP) (ms0 := ms0) (vs := vs) (cs := cs)
              (e := envM) (Δ := 6984) diagMicroExecMidStores PM QM
            rfl hmrP hfp22 hM30 (fun m0 _ ⟨_, _, hrp5, hp9, hmLen, hpM, _, _⟩ => by
              have hlM : m0.length ≤ cfg.maxMem := le_trans hmLen (by omega)
              have l3 := hp5Ld m0 envM 3 rfl hrp5 hp9 hlM hpM (by decide)
              have l4 := hp5Ld m0 envM 4 rfl hrp5 hp9 hlM hpM (by decide)
              dsimp only [diagMicroExecMidStores, dgStoresSafe, MiniExpr.eval, envM, E,
                diagMicroEnv]
              exact ⟨cW (by decide), cW0, by decide, cW (by decide), cW0, by decide,
                cW (by decide), cW0, by decide, cW (by decide), cW0, by decide,
                cW (by decide), cW0, by decide, cW (by decide), cW0, by decide,
                cW (by decide), ⟨l3.1, l3.2.1, by
                  change ¬ ((fp ≤ p5 + 3 ∧ p5 + 3 < fp + 22) ∨
                    (rP ≤ p5 + 3 ∧ p5 + 3 < rP + 30)); omega, l3.2.2.2⟩, by decide,
                cW (by decide), ⟨l4.1, l4.2.1, by
                  change ¬ ((fp ≤ p5 + 4 ∧ p5 + 4 < fp + 22) ∨
                    (rP ≤ p5 + 4 ∧ p5 + 4 < rP + 30)); omega, l4.2.2.2⟩, by decide, trivial⟩)
            (fun _ _ _ ⟨hp0, hph5, hrp5, hp9, _, hpM, h9, hs0⟩ hm1 hpr hvals =>
              ⟨hp0, hph5, hrp5, le_trans hp9 hm1, hpM, fun t ht => by
                  rw [hpr (p5 + t) (by omega) (by omega) (by omega) (hpM t ht)]
                  exact h9 t ht,
                fun t ht hem => by
                  rw [hvals t ht]; dsimp only [diagMicroExecMidStores, dgStoresEval, MiniExpr.eval,
                    miniBinEval, e8, Function.update]
                  rw [show envM 19 = p5 from rfl, h9 3 (by decide), h9 4 (by decide)]
                  by_cases h24 : t = 24
                  · subst h24; simp
                  by_cases h17 : t = 17
                  · subst h17; simp
                  by_cases hmid : 18 ≤ t ∧ t ≤ 23
                  · have := hmid.1; have := hmid.2; interval_cases t <;> simp
                  · simp only [h24, h17, hmid, show t ≠ 23 by omega, show t ≠ 22 by omega,
                      show t ≠ 21 by omega, show t ≠ 20 by omega, show t ≠ 19 by omega,
                      show t ≠ 18 by omega, ↓reduceDIte, ↓reduceIte]
                    exact hs0 t ht hem⟩)
            (by dsimp only [diagMicroExecMidStores, dgStoresMem, MiniExpr.memCost]; omega)
          intro code; exact miniStateOk_mono
            (fun _ ⟨⟨hf, hr30, _⟩, hp0, hph5, hrp5, hp9, hpM, h9, hs⟩ =>
              ⟨hf, hr30, hp0, hph5, hrp5, hp9, hf.2.2, hpM, h9, hs⟩)
            (fun _ ⟨hf, hr30, hp0, hph5, hrp5, hp9, hpM, h9, hs⟩ =>
              ⟨⟨mutFrameInv_mono_delta (by
                dsimp only [diagMicroExecMidStores, dgStoresMem, MiniExpr.memCost]; omega) hf,
                hr30, hM30⟩, hp0, hph5, hrp5, hp9, hpM, h9, hs⟩)
            (by dsimp only [diagMicroExecMidStores, dgStoresTime, MiniExpr.timeCost]; decide) hds
        let eReg : ℕ → ℕ := fun t =>
          if 1 ≤ t ∧ t ≤ 16 then
            if p5Word 4 = 1 then 0 else if p5Word 1 = 1 ∧ t - 1 = rxS then p5Word 2 else v (t - 1)
          else e8 t
        let PostReg : MiniState → Prop := fun s => ∃ idx1 tmp1, ExecInv idx1 tmp1 EM eReg 8650 s
        have hPR_safe : ∀ s, PostReg s → cfg.minAddr ≤ s.mem.length ∧
            s.mem.length + 4 ≤ cfg.maxMem := fun _ ⟨_, _, ⟨hf, _⟩, _⟩ => by
          have := hf.2.2; exact ⟨hf.1.1.hLen, by omega⟩
        have hPR_pc : ∀ p s, PostReg s → PostReg { s with pc := p } :=
          fun p _ ⟨i1, i2, ⟨hf, hr30, hM⟩, r⟩ => ⟨i1, i2, ⟨mutFrameInv_with_pc p hf, hr30, hM⟩, r⟩
        have hp5Pres : ∀ {s s' : MiniState}, MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 22) s s' →
            rP + 30 ≤ p5 → p5 + 9 ≤ s.mem.length → (∀ t, t < 9 → p5 + t ≠ cfg.M) →
            (∀ t, t < 9 → s.mem.getD (p5 + t) 0 = p5Word t) →
            ∀ t, t < 9 → s'.mem.getD (p5 + t) 0 = p5Word t := fun hfr _ _ hM h9 t ht => by
          rw [memFrame_getD hfr (by omega) (by omega) (hM t ht)]; exact h9 t ht
        let cP5 : ℕ → MiniExpr 22 := fun k =>
          .bin .eq (.load (.bin .add (.var 19) (.const k))) (.const 0)
        have hP5Eq : ∀ (k : ℕ) (hk : k < 9) (hpw : p5Word k = 0 ∨ p5Word k = 1)
            (Δ : ℕ) (hΔ : Δ ≤ 8000) (s : MiniState),
            ExecInv 24 imm EM e8 Δ s → (cP5 k).safe cfg witBits s.mem envM ∧ ∀ {s'},
              Mf envM vs cs (Δ + 18) s' → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 22) s s' →
              ExecInv 24 imm EM e8 (Δ + 18) s' ∧
              ((cP5 k).eval cfg witBits s.mem envM = 0 → p5Word k = 1) ∧
              ((cP5 k).eval cfg witBits s.mem envM ≠ 0 → p5Word k ≠ 1) := by
          intro k hk hpw Δ hΔ s ⟨⟨hf, hr30, _⟩, hp0, hph5, hdp, hlen, hpM, h9, hs⟩
          have hl := hp5Ld s.mem envM k rfl hdp hlen (by have := hf.2.2; omega) hpM hk
          refine ⟨⟨oEq, ⟨hl.1, hl.2.1, hl.2.2.2⟩, cW0, trivial⟩, fun {_} hf' hfr => ?_⟩
          refine ⟨⟨⟨hf', le_trans hr30 hfr.1, hM30⟩, hp0, hph5, hdp, le_trans hlen hfr.1, hpM,
              hp5Pres hfr hdp hlen hpM h9, hSlotM_frame hfr hr30 hs⟩,
            fun hcz => ?_, fun hcnz h1 => ?_⟩
          · change (if s.mem.getD (p5 + k) 0 = 0 then 1 else 0) = 0 at hcz
            rw [h9 k hk] at hcz
            rcases hpw with h | h
            · rw [h] at hcz; simp at hcz
            · exact h
          · change (if s.mem.getD (p5 + k) 0 = 0 then 1 else 0) ≠ 0 at hcnz
            rw [h9 k hk, h1] at hcnz; exact hcnz rfl
        have hRegUpd : Mk (seqMini ((MiniExpr.bin .eq
              (.load (.bin .add (.var 19) (.const 4))) (.const 0) : MiniExpr 22).compile 0)
            (ifJzMini (dgSeqs [dgSet (13 : Fin 22) (.const 0),
                whileMini ((MiniExpr.bin .lt (.var 13) (.const 16) : MiniExpr 22).compile 0)
                  (dgSeqs [dgStore (K := 22)
                    (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13)) (.const 0),
                    dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1))])])
              (seqMini ((MiniExpr.bin .eq
                  (.load (.bin .add (.var 19) (.const 1))) (.const 0) : MiniExpr 22).compile 0)
                (ifJzMini (dgStore (K := 22)
                    (.bin .add (.bin .add (.var 7) (.const 1)) (.var 14))
                    (.load (.bin .add (.var 19) (.const 2)))) (dgSet (21 : Fin 22) (.const 0))))))
            (ExecInv 24 imm EM e8 7216) PostReg 820 := by
          have hClr : Mk (dgSeqs [dgSet (13 : Fin 22) (.const 0),
              whileMini ((MiniExpr.bin .lt (.var 13) (.const 16) : MiniExpr 22).compile 0)
                (dgSeqs [dgStore (K := 22)
                    (.bin .add (.bin .add (.var 7) (.const 1)) (.var 13)) (.const 0),
                  dgSet (13 : Fin 22) (.bin .add (.var 13) (.const 1))])])
              (fun s => ExecInv 24 imm EM e8 7234 s ∧ p5Word 4 = 1) PostReg 780 := by
            intro code; by_cases hpc' : pad = 0 ∧ ph = 5 ∧ p5Word 4 = 1
            · exact miniStateOk_mono
                (fun _ ⟨⟨⟨hf, _⟩, _, _, hdp, hl, hpM, h9, hs⟩, _⟩ => ⟨hf, hdp, hl, hpM, h9, hs⟩)
                (fun _ ⟨hf, hdp, hl, hpM, h9, hs⟩ => ⟨16, imm, ⟨hf, by omega, hM30⟩, hpc'.1,
                  hpc'.2.1, hdp, hl, hpM, h9, fun t ht hm => by
                    rw [hs t ht hm]; dsimp only [eReg]
                    by_cases h16 : 1 ≤ t ∧ t ≤ 16 <;> simp [h16, hpc'.2.2]⟩) le_rfl
                (diagMicro_clr_ok (Mut := Mut) (p5Word := p5Word) (e8 := e8) hfp22 hmrP hs0Max hM30)
            · intro _ _ _ _ _ _ _ _ _ ⟨h1, h2⟩ _; exact absurd ⟨h1.2.1, h1.2.2.1, h2⟩ hpc'
          have hWr : Mk (seqMini ((MiniExpr.bin .eq
                  (.load (.bin .add (.var 19) (.const 1))) (.const 0) : MiniExpr 22).compile 0)
                (ifJzMini (dgStore (K := 22)
                    (.bin .add (.bin .add (.var 7) (.const 1)) (.var 14))
                    (.load (.bin .add (.var 19) (.const 2)))) (dgSet (21 : Fin 22) (.const 0))))
              (fun s => ExecInv 24 imm EM e8 7234 s ∧ p5Word 4 ≠ 1) PostReg 55 := by
            let c1 : MiniExpr 22 := .bin .eq (.load (.bin .add (.var 19) (.const 1))) (.const 0)
            have hW1 : MiniStateOk lib
                (dgStore (K := 22) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 14))
                  (.load (.bin .add (.var 19) (.const 2)))) cfg dataBits witBits
                (fun s => ExecInv 24 imm EM e8 7252 s ∧ p5Word 4 ≠ 1 ∧ p5Word 1 = 1) PostReg 30 :=
              dgStore_ok (K := 22) (Δ := 7252) (Δ' := 48) (maxM := 48) (maxT := 30)
                (by decide) (by decide) (by decide)
                (fun s ⟨⟨⟨hf, hr30, _⟩, hp0, hph5, hdp, hlen, hpM, h9, hs⟩, hp4, hp1⟩ => by
                  have := hf.2.2; have hlenS : s.mem.length ≤ cfg.maxMem := by omega
                  have hl2 := hp5Ld s.mem envM 2 rfl hdp hlen hlenS hpM (by decide)
                  refine ⟨envM, hf, ⟨oAd, ⟨oAd, trivial, cW1,
                        cWm hlenS (by change rP + 1 < s.mem.length; omega)⟩,
                      trivial, cWm hlenS (by change rP + 1 + rxS < s.mem.length; omega)⟩,
                    ⟨hl2.1, hl2.2.1, hl2.2.2.2⟩,
                    by omega, Or.inr ⟨by change rP ≤ rP + 1 + rxS; omega,
                      by change rP + 1 + rxS < rP + 30; omega⟩,
                    by change ¬ (fp ≤ rP + 1 + rxS ∧ rP + 1 + rxS < fp + 22); omega,
                    by change ms0.mem.length ≤ rP + 1 + rxS; omega,
                    by change rP + 1 + rxS < s.mem.length; omega,
                    fun s' hf' hsl' hpres hval => ?_⟩
                  have h2eq : s'.mem.getD (rP + 1 + rxS) 0 = p5Word 2 := by
                    change s'.mem[rP + 1 + rxS]? = some (s.mem.getD (p5 + 2) 0) at hval
                    rw [List.getD_eq_getElem?_getD, hval, Option.getD_some]
                    exact h9 2 (by decide)
                  refine ⟨24, imm, ⟨mutFrameInv_mono_delta (by omega) hf', le_trans hr30 hsl',
                      hM30⟩, hp0, hph5, hdp, le_trans hlen hsl', hpM, fun t ht => by
                      rw [List.getD_eq_getElem?_getD, hpres (p5 + t) (by omega)
                        (by change p5 + t ≠ rP + 1 + rxS; omega) (hpM t ht),
                        ← List.getD_eq_getElem?_getD]; exact h9 t ht,
                    fun t ht hm => ?_⟩
                  dsimp only [eReg]; by_cases h16 : 1 ≤ t ∧ t ≤ 16
                  · rw [if_pos h16, if_neg hp4]
                    by_cases hteq : t - 1 = rxS
                    · rw [if_pos ⟨hp1, hteq⟩, show rP + t = rP + 1 + rxS by omega]; exact h2eq
                    · rw [if_neg (fun h => hteq h.2), List.getD_eq_getElem?_getD,
                        hpres (rP + t) (by omega) (by change rP + t ≠ rP + 1 + rxS; omega)
                          (hM30 t ht), ← List.getD_eq_getElem?_getD]
                      have h0 := hs t ht hm; dsimp only [e8, e0] at h0
                      rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h0
                  · rw [if_neg h16, List.getD_eq_getElem?_getD, hpres (rP + t) (by omega)
                      (by change rP + t ≠ rP + 1 + rxS; omega) (hM30 t ht),
                      ← List.getD_eq_getElem?_getD]; exact hs t ht hm)
            have hW0 : Mk (dgSet (21 : Fin 22) (.const 0))
                (fun s => ExecInv 24 imm EM e8 7252 s ∧ p5Word 4 ≠ 1 ∧ p5Word 1 ≠ 1) PostReg 10 :=
              dgSet_ok (K := 22) (Δ := 7252) (Δ' := 14) (maxT := 10) (by decide) (by decide)
                (fun _ ⟨⟨⟨hf, hr30, _⟩, hp0, hph5, hdp, hlen, hpM, h9, hs⟩, hp4, hp1⟩ => by
                  have := hf.2.2
                  refine ⟨_, hf, cW0, by dsimp only [MiniExpr.memCost]; omega, fun _ hf' hfr => ?_⟩
                  have hupd : Function.update envM 21 0 =
                      E ph pad ch pc ra 24 rxS op rX rY rZ p5 okF 0 := by
                    apply fin22_ext <;> rfl
                  rw [show MiniExpr.eval cfg witBits _ _ (.const 0) = 0 from rfl, hupd] at hf'
                  refine ⟨24, 0, ⟨mutFrameInv_mono_delta (by omega) hf', le_trans hr30 hfr.1,
                      hM30⟩, hp0, hph5, hdp, le_trans hlen hfr.1, hpM, hp5Pres hfr hdp hlen hpM h9,
                    fun t ht hm => ?_⟩
                  have h0 := hSlotM_frame hfr hr30 hs t ht hm
                  dsimp only [eReg]; by_cases h16 : 1 ≤ t ∧ t ≤ 16
                  · rw [if_pos h16, if_neg hp4, if_neg (fun h => hp1 h.1)]
                    dsimp only [e8, e0] at h0
                    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h0
                  · rwa [if_neg h16])
            intro code
            exact dgIf_cond_ok (K := 22) (condE := c1) (BThen := 30) (BElse := 10) (maxT := 55)
              (by decide) (fun s ⟨hEx, hp4⟩ => by
                have h01 : p5Word 1 = 0 ∨ p5Word 1 = 1 := by
                  change (if op < 9 ∨ op = 9 ∨ op = 10 ∨ op = 14 then 1 else 0) = 0 ∨
                    (if op < 9 ∨ op = 9 ∨ op = 10 ∨ op = 14 then 1 else 0) = 1
                  by_cases hc : op < 9 ∨ op = 9 ∨ op = 10 ∨ op = 14 <;> simp [hc]
                have h := hP5Eq 1 (by decide) h01 7234 (by decide) s hEx; have := hEx.1.1.2.2
                exact ⟨envM, 7234, hEx.1.1, h.1, by dsimp only [c1, MiniExpr.memCost]; omega,
                  fun _ hf' hfr =>
                    let ⟨hx, hT, hF⟩ := h.2 hf' hfr
                    ⟨fun z => ⟨hx, hp4, hT z⟩, fun nz => ⟨hx, hp4, hF nz⟩⟩⟩)
              hW1 hW0 hPR_safe hPR_pc
          intro code
          exact dgIf_cond_ok (K := 22) (condE := cP5 4) (BThen := 780) (BElse := 55)
            (maxT := 820) (by decide) (fun s hEx => by
              have h01 : p5Word 4 = 0 ∨ p5Word 4 = 1 := by
                change (if op = 15 then 1 else 0) = 0 ∨ (if op = 15 then 1 else 0) = 1
                by_cases hc : op = 15 <;> simp [hc]
              have h := hP5Eq 4 (by decide) h01 7216 (by decide) s hEx; have := hEx.1.1.2.2
              exact ⟨envM, 7216, hEx.1.1, h.1, by dsimp only [cP5, MiniExpr.memCost]; omega,
                fun _ hf' hfr =>
                  let ⟨hx, hT, hF⟩ := h.2 hf' hfr
                  ⟨fun z => ⟨hx, hT z⟩, fun nz => ⟨hx, hF nz⟩⟩⟩) hClr hWr hPR_safe hPR_pc
        let ef9 : ℕ → ℕ := fun t => if t = 29 then p5Word 8 else if t = 28 then p5Word 7
          else if t = 27 then rn else if t = 26 then p5Word 6 else if t = 25 then p5Word 5
          else if t = 0 then p5Word 0 * okF else eReg t
        let Mf9 : ℕ → Prop := fun t => t ≤ 29
        have hp5_01 : p5Word 0 ≤ 1 := diagPhase5Out_0_le1 _ _ _ _ _ _ _ _ _ _ _ _
        have hFinal : ∀ idx1 tmp1, Mk (dgStores 7 diagMicroExecPostStores)
            (ExecInv idx1 tmp1 EM eReg 8650) PostMicro 150 := by
          intro idx1 tmp1; let envF := E ph pad ch pc ra idx1 rxS op rX rY rZ p5 okF tmp1
          let PF := fun (m : List ℕ) => pad = 0 ∧ ph = 5 ∧ rP + 30 ≤ p5 ∧ p5 + 9 ≤ m.length ∧
            m.length ≤ ms0.mem.length + 8650 ∧ (∀ t, t < 9 → p5 + t ≠ cfg.M) ∧
            (∀ t, t < 9 → m.getD (p5 + t) 0 = p5Word t) ∧ SlotM EM eReg m
          let QF := fun (m : List ℕ) => pad = 0 ∧ ph = 5 ∧ SlotM Mf9 ef9 m
          have hds : Mk (dgStores 7 diagMicroExecPostStores)
              (fun s => Mf envF vs cs 8650 s ∧ rP + 30 ≤ s.mem.length ∧ PF s.mem)
              (fun s' => Mf envF vs cs (8650 + dgStoresMem diagMicroExecPostStores) s' ∧
                rP + 30 ≤ s'.mem.length ∧ QF s'.mem)
              (dgStoresTime diagMicroExecPostStores) :=
            dgStMicro (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (rP := rP) (ms0 := ms0) (vs := vs) (cs := cs)
              (e := envF) (Δ := 8650) diagMicroExecPostStores PF QF
            rfl hmrP hfp22 hM30 (fun m0 _ ⟨_, _, hrp5, hp9, hmLen, hpM, h9, _⟩ => by
              have hlM : m0.length ≤ cfg.maxMem := le_trans hmLen (by omega)
              have l5 := hp5Ld m0 envF 5 rfl hrp5 hp9 hlM hpM (by decide)
              have l6 := hp5Ld m0 envF 6 rfl hrp5 hp9 hlM hpM (by decide)
              have l7 := hp5Ld m0 envF 7 rfl hrp5 hp9 hlM hpM (by decide)
              have l8 := hp5Ld m0 envF 8 rfl hrp5 hp9 hlM hpM (by decide)
              have hMul : m0.getD p5 0 * okF < 2 ^ cfg.W := by
                have h0' := h9 0 (by decide); rw [Nat.add_zero] at h0'; rw [h0']
                exact lt_of_le_of_lt (mul_le1 hp5_01 hokF1) cW1
              have lift : ∀ k, (MiniExpr.load (.bin .add (.var 19) (.const k))).indep cfg witBits
                  (fun a => fp ≤ a ∧ a < fp + 22) m0 envF →
                  (MiniExpr.load (.bin .add (.var 19) (.const k))).indep cfg witBits
                    (fun a => (fp ≤ a ∧ a < fp + 22) ∨ (rP ≤ a ∧ a < rP + 30)) m0 envF :=
                fun k h => ⟨h.1, h.2.1, by
                  change ¬ ((fp ≤ p5 + k ∧ p5 + k < fp + 22) ∨
                    (rP ≤ p5 + k ∧ p5 + k < rP + 30)); omega, h.2.2.2⟩
              dsimp only [diagMicroExecPostStores, dgStoresSafe, MiniExpr.eval, envF, E,
                diagMicroEnv]
              exact ⟨cW0, ⟨oMl, ⟨trivial, by change p5 < m0.length; omega,
                  by change ¬ ((fp ≤ p5 ∧ p5 < fp + 22) ∨ (rP ≤ p5 ∧ p5 < rP + 30)); omega,
                  by change p5 ≠ cfg.M; simpa only [Nat.add_zero] using hpM 0 (by decide)⟩,
                trivial,
                  hMul⟩, by decide,
                cW (by decide), lift 5 l5, by decide, cW (by decide), lift 6 l6, by decide,
                cW (by decide), trivial, by decide, cW (by decide), lift 7 l7, by decide,
                cW (by decide), lift 8 l8, by decide, trivial⟩)
            (fun _ _ _ ⟨hp0, hph5, _, _, _, _, h9, hs0⟩ _ _ hvals => ⟨hp0, hph5, fun t ht _ => by
              rw [hvals t ht]; dsimp only [diagMicroExecPostStores, dgStoresEval, MiniExpr.eval,
                miniBinEval, ef9, Function.update]
              have he19 : envF 19 = p5 := rfl; have he20 : envF 20 = okF := rfl
              have he4 : envF 4 = rn := rfl; rw [he19, he20, he4]
              have h90 := h9 0 (by decide); rw [Nat.add_zero] at h90
              rw [h90, h9 5 (by decide), h9 6 (by decide), h9 7 (by decide), h9 8 (by decide)]
              rcases (by omega : t = 0 ∨ (1 ≤ t ∧ t < 25) ∨ (25 ≤ t ∧ t ≤ 29)) with
                rfl | hm | hhi
              · simp
              · simp only [show t ≠ 29 by omega, show t ≠ 28 by omega, show t ≠ 27 by omega,
                  show t ≠ 26 by omega, show t ≠ 25 by omega, show t ≠ 0 by omega,
                  ↓reduceDIte, ↓reduceIte]
                exact hs0 t ht hm
              · have := hhi.1; have := hhi.2; interval_cases t <;> simp⟩)
            (by dsimp only [diagMicroExecPostStores, dgStoresMem, MiniExpr.memCost]; omega)
          intro code; refine miniStateOk_mono
            (fun _ ⟨⟨hf, hr30, _⟩, hp0, hph5, hrp5, hp9, hpM, h9, hs⟩ =>
              ⟨hf, hr30, hp0, hph5, hrp5, hp9, hf.2.2, hpM, h9, hs⟩)
            (fun s ⟨hf, hr30, hp0, hph5, hS⟩ => ?_)
            (by dsimp only [diagMicroExecPostStores, dgStoresTime, MiniExpr.timeCost]; decide) hds
          refine ⟨⟨idx1, rxS, op, rX, rY, rZ, p5, okF, tmp1, mutFrameInv_mono_delta (by
            dsimp only [diagMicroExecPostStores, dgStoresMem, MiniExpr.memCost]; omega) hf,
            hr30, hM30⟩, ?_⟩
          have hnp : st.padded = false := Bool.eq_false_iff.mpr fun ht => by
            have := hvEqSt.2.2.2.2.1; simp [pad, hp0, ht] at this
          have hnh : st.halted = none := decodeRAMStateVec_halted_none hst0.2.2 hnp
          have hstPh : st.phase.val = 5 := by rw [hvEqSt.2.2.1]; exact hph5
          have h0eq : s.mem.getD rP 0 = p5Word 0 * okF := by
            have h := hS 0 (by decide) (by decide); rw [Nat.add_zero] at h; exact h
          by_cases hok1 : okF = 1
          · have hlt17 : op < 17 := by
              dsimp only [okF, ok2, ok1, ok0] at hok1; split_ifs at hok1; omega
            have hrx16 : rx < 16 := by
              dsimp only [okF, ok2, ok1] at hok1; split_ifs at hok1; omega
            have hry16 : ry < 16 := by dsimp only [okF, ok2] at hok1; split_ifs at hok1; omega
            have hrz16 : rz < 16 := by dsimp only [okF] at hok1; split_ifs at hok1; omega
            have hxyzB : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16 := by
              rw [hvEqSt.2.2.2.1 1, hvEqSt.2.2.2.1 2, hvEqSt.2.2.2.1 3]
              exact ⟨hrx16, hry16, hrz16⟩
            have hrxE : rxS = rx := by dsimp only [rxS]; rw [if_pos hrx16, Nat.one_mul]
            have hryE : ryS = ry := by dsimp only [ryS]; rw [if_pos hry16, Nat.one_mul]
            have hrzE : rzS = rz := by dsimp only [rzS]; rw [if_pos hrz16, Nat.one_mul]
            have hrXE : rX = st.regs ⟨st.buf 1, hxyzB.1⟩ := by
              rw [hvEqSt.1]; dsimp only [rX]; rw [hrxE, hvEqSt.2.2.2.1 1]; rfl
            have hrYE : rY = st.regs ⟨st.buf 2, hxyzB.2.1⟩ := by
              rw [hvEqSt.1]; dsimp only [rY]; rw [hryE, hvEqSt.2.2.2.1 2]; rfl
            have hrZE : rZ = st.regs ⟨st.buf 3, hxyzB.2.2⟩ := by
              rw [hvEqSt.1]; dsimp only [rZ]; rw [hrzE, hvEqSt.2.2.2.1 3]; rfl
            have hp5Match : ∀ k, p5Word k = diagPhase5Out w R A u ch st.pc (st.buf 0)
                (st.regs ⟨st.buf 1, hxyzB.1⟩) (st.regs ⟨st.buf 2, hxyzB.2.1⟩)
                (st.regs ⟨st.buf 3, hxyzB.2.2⟩) (st.buf 4) rv k := fun k => by
              dsimp only [p5Word]
              rw [hstPcEq, hvEqSt.2.2.2.1 0, hrXE, hrYE, hrZE, hvEqSt.2.2.2.1 4]; rfl
            have hiff := stepRAMMicro_phase5_iff (w := w) (R := R) (A := A) (u := u) (rowNum := rn)
              (rv := rv) hnp hnh hstPh hch2 hxyzB
            dsimp only [resMatch]
            cases hstRes : stepRAMMicro w R A u rn (ch == 1) rv st with
            | none =>
              have h0z : p5Word 0 = 0 := by
                have hno : p5Word 0 ≠ 1 := fun h1 => by
                  rw [hp5Match 0, hiff.1, hstRes] at h1; exact Bool.false_ne_true h1
                omega
              dsimp only
              exact ⟨hr30, hM30, by rw [h0eq, h0z, Nat.zero_mul]; rfl,
                fun h => False.elim (Bool.false_ne_true h)⟩
            | some sp =>
              rcases sp with ⟨st', p'⟩
              have h0o : p5Word 0 = 1 := by rw [hp5Match 0]; exact hiff.1.mpr (by rw [hstRes]; rfl)
              have hsp := hiff.2 st' p' hstRes
              have hr25 : ProbeMemOk cfg s.mem (rP + 25) p' := by
                refine ⟨hr30, fun t ht => by
                  rw [Nat.add_assoc]; exact hM30 (25 + t) (by omega), ?_⟩
                have d25 := hS 25 (by decide) (by decide)
                have d26 := hS 26 (by decide) (by decide)
                have d27 := hS 27 (by decide) (by decide)
                have d28 := hS 28 (by decide) (by decide)
                have d29 := hS 29 (by decide) (by decide)
                change s.mem.getD (rP + 25) 0 = p5Word 5 at d25
                change s.mem.getD (rP + 26) 0 = p5Word 6 at d26
                change s.mem.getD (rP + 27) 0 = rn at d27
                change s.mem.getD (rP + 28) 0 = p5Word 7 at d28
                change s.mem.getD (rP + 29) 0 = p5Word 8 at d29; dsimp only [decodeProbeTuple]
                have hreg : decodeMemRegion (s.mem.getD (rP + 25) 0) = some p'.reg := by
                  rw [d25, hp5Match 5, ← hsp.2.2.2.2.2.2.1]; cases p'.reg <;> rfl
                have hiw : s.mem.getD (rP + 28) 0 < 2 := by
                  rw [d28, hp5Match 7, ← hsp.2.2.2.2.2.2.2.2.2.1]; split_ifs <;> omega
                have hbe : (s.mem.getD (rP + 28) 0 == 1) = p'.isWrite := by
                  rw [d28, hp5Match 7, ← hsp.2.2.2.2.2.2.2.2.2.1]; cases p'.isWrite <;> rfl
                rw [show rP + 25 + 1 = rP + 26 by omega, show rP + 25 + 2 = rP + 27 by omega,
                  show rP + 25 + 3 = rP + 28 by omega, show rP + 25 + 4 = rP + 29 by omega]
                simp only [Nat.add_zero, hreg, hiw, ↓reduceIte, hbe]
                rw [d26, hp5Match 6, ← hsp.2.2.2.2.2.2.2.1, d27, ← hsp.2.2.2.2.2.2.2.2.1,
                  d29, hp5Match 8, ← hsp.2.2.2.2.2.2.2.2.2.2]
              refine ⟨hr30, hM30, by rw [h0eq, h0o, hok1]; rfl, fun _ => ?_⟩
              refine ⟨fun r => ?_, ?_, ?_, fun b => ?_, ?_, hsp.2.2.2.2.2.1, fun hnp' =>
                stepRAMMicro_padded_false_halted_none hnp hnh hstRes hnp', hr25⟩
              · rw [Nat.add_assoc, hS (1 + r.val) (by omega) (by omega)]; dsimp only [ef9, eReg]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
                simp only [hsp.1 r, hp5Match 4, hp5Match 1, hp5Match 2, hvEqSt.1,
                  Nat.add_sub_cancel_left]
                have hfrx : (r = ⟨st.buf 1, hxyzB.1⟩) ↔ r.val = rx := by
                  rw [Fin.ext_iff]; dsimp only; rw [hvEqSt.2.2.2.1 1]; rfl
                simp [hrxE, hfrx]
              · rw [hS 17 (by decide) (by decide), show ef9 17 = p5Word 3 from rfl, hp5Match 3,
                  hsp.2.1]
              · rw [hS 18 (by decide) (by decide), show ef9 18 = 0 from rfl, hsp.2.2.1]
              · rw [Nat.add_assoc, hS (19 + b.val) (by omega) (by omega)]
                dsimp only [ef9, eReg, e8]
                simp only [show 19 + b.val ≠ 29 by omega, show 19 + b.val ≠ 28 by omega,
                  show 19 + b.val ≠ 27 by omega, show 19 + b.val ≠ 26 by omega,
                  show 19 + b.val ≠ 25 by omega, show 19 + b.val ≠ 0 by omega,
                  show ¬ (1 ≤ 19 + b.val ∧ 19 + b.val ≤ 16) by omega,
                  show 19 + b.val ≠ 24 by omega, show 19 + b.val ≠ 17 by omega,
                  show 18 ≤ 19 + b.val ∧ 19 + b.val ≤ 23 by omega, ↓reduceIte]
                exact (hsp.2.2.2.1 b).symm
              · rw [hS 24 (by decide) (by decide), show ef9 24 = p5Word 4 from rfl]
                have h4e : p5Word 4 = if op = 15 then 1 else 0 := rfl
                simp only [hsp.2.2.2.2.1, ← hp5Match 4, h4e]
                by_cases h15 : op = 15 <;> simp [h15]
          · have hokZ : okF = 0 := by omega
            have hnone : stepRAMMicro w R A u rn (ch == 1) rv st = none := by
              dsimp only [stepRAMMicro]
              rw [if_neg (by simp [hnp]), if_neg (by simp [hnh]), dif_neg (by omega)]
              have hnotAll : ¬ (op < 17 ∧ rx < 16 ∧ ry < 16 ∧ rz < 16) := fun ⟨a, b, c, d⟩ => by
                dsimp only [okF, ok2, ok1, ok0] at hokZ; simp [a, b, c, d] at hokZ
              rcases hdec : decodeRAMOpcode (st.buf 0) with _ | opC
              · rfl
              · have hopLt : op < 17 := by
                  rw [show op = st.buf 0 from (hvEqSt.2.2.2.1 0).symm]
                  match st.buf 0, hdec with
                  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
                  | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => decide
                  | _ + 17, hh => simp [decodeRAMOpcode] at hh
                have hnot3 : ¬ (st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16) := by
                  rw [hvEqSt.2.2.2.1 1, hvEqSt.2.2.2.1 2, hvEqSt.2.2.2.1 3]
                  intro ⟨b, c, d⟩; exact hnotAll ⟨hopLt, b, c, d⟩
                simp only [hnot3, ↓reduceDIte]
            dsimp only [resMatch]; rw [hnone]; dsimp only
            exact ⟨hr30, hM30, by rw [h0eq, hokZ, Nat.mul_zero]; rfl,
              fun h => False.elim (Bool.false_ne_true h)⟩
        intro code; exact miniStateOk_mono (fun _ ⟨hst, hp0, hph5, hc, hrp5, hp9, hpM, h9⟩ =>
            ⟨hst, hp0, hph5, hrp5, hp9, hpM, h9, fun t _ ⟨_, _⟩ => by
              rw [show rP + t = rP + 1 + (t - 1) by omega]; exact hc (t - 1) (by omega)⟩)
          (fun _ h => h) (by decide) (miniStateOk_seq hMidStores (miniStateOk_seq hRegUpd
            (fun {c' he' o' ms' b' rm' hc' hr' hl' hp'} ⟨i1, i2, hEx⟩ hct' =>
              hFinal i1 i2 he' hc' hr' hl' hp' hEx hct')))
      intro code; exact miniStateOk_mono (fun _ ⟨hp0, hph5, hst, hc⟩ => ⟨hst, hp0, hph5, hc⟩)
        (fun _ h => h) (by decide) (miniStateOk_seq hExPre (miniStateOk_seq hCallP5
          (fun {c' he' o' ms' b' rm' hc' hr' hl' hp'} ⟨p5, hst, hp5⟩ hct' =>
            hAfterP5 p5 he' hc' hr' hl' hp' ⟨hst, hp5⟩ hct')))
    have hDisp : Mk (seqMini ((MiniExpr.bin .eq (.var 9) (.const 0) :
          MiniExpr 22).compile 0) (ifJzMini diagMicroPadCode (seqMini ((MiniExpr.bin .lt
            (.var 8) (.const 5) : MiniExpr 22).compile 0) (ifJzMini (diagMicroExecCode offPhase5)
              diagMicroFetchCode))))
        (fun s => St ph pad ch pc ra 24 0 0 0 0 0 0 0 0 2350 s ∧ CopyOk s) PostMicro 3560 := by
      let cPad : MiniExpr 22 := .bin .eq (.var 9) (.const 0)
      let cPh : MiniExpr 22 := .bin .lt (.var 8) (.const 5)
      let eD0 := E ph pad ch pc ra 24 0 0 0 0 0 0 0 0
      have hNonPad : Mk (seqMini (cPh.compile 0)
          (ifJzMini (diagMicroExecCode offPhase5) diagMicroFetchCode))
          (fun s => pad = 0 ∧ St ph pad ch pc ra 24 0 0 0 0 0 0 0 0 2362 s ∧ CopyOk s)
          PostMicro 3540 := by
        intro code
        exact dgIf_cond_ok (condE := cPh) (BThen := 3520) (BElse := 260) (maxT := 3540)
          (by decide) (fun s ⟨hp0, ⟨hf, hr30, _⟩, hc⟩ => by
          have := hf.2.2
          refine ⟨eD0, 2362, hf, ⟨oLt, trivial, cW (by decide), trivial⟩,
            by dsimp only [cPh, MiniExpr.memCost]; omega,
            fun s' hf' hfr => ?_⟩
          have hst' : St ph pad ch pc ra 24 0 0 0 0 0 0 0 0 2374 s' :=
            ⟨hf', le_trans hr30 hfr.1, hM30⟩
          have hc' := hCopyPres s s' hfr hr30 hc
          exact ⟨fun hcz => ⟨hp0, by
              dsimp only [cPh, MiniExpr.eval, miniBinEval, eD0, E, diagMicroEnv] at hcz
              by_contra hne; simp [show ph < 5 by omega] at hcz, hst', hc'⟩,
            fun hcnz => ⟨hp0, by
              dsimp only [cPh, MiniExpr.eval, miniBinEval, eD0, E, diagMicroEnv] at hcnz
              by_contra hge; simp [hge] at hcnz, hst', hc'⟩⟩)
          hExecBranch hFetchBranch hPM_safe hPM_pc
      intro code
      exact dgIf_cond_ok (condE := cPad) (BThen := 160) (BElse := 3540) (maxT := 3560)
        (by decide) (fun s ⟨⟨hf, hr30, _⟩, hc⟩ => by
          have := hf.2.2
          refine ⟨eD0, 2350, hf, ⟨oEq, trivial, cW0, trivial⟩,
            by dsimp only [cPad, MiniExpr.memCost]; omega, fun s' hf' hfr => ?_⟩
          have hst' : St ph pad ch pc ra 24 0 0 0 0 0 0 0 0 2362 s' :=
            ⟨hf', le_trans hr30 hfr.1, hM30⟩
          have hc' := hCopyPres s s' hfr hr30 hc
          exact ⟨fun hcz => ⟨by
              dsimp only [cPad, MiniExpr.eval, miniBinEval, eD0, E, diagMicroEnv] at hcz
              by_contra hne; have : pad = 0 := by omega
              simp [this] at hcz, hst', hc'⟩,
            fun hcnz => ⟨by
              dsimp only [cPad, MiniExpr.eval, miniBinEval, eD0, E, diagMicroEnv] at hcnz
              by_contra hne; have : pad = 1 := by omega
              simp [this] at hcnz, hst', hc'⟩⟩)
        hPadBranch hNonPad hPM_safe hPM_pc
    have hRet : Mk (seqMini ((MiniExpr.var 7 : MiniExpr 22).compile 0) freeFrameProg) PostMicro
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 22) ms0 s' ∧
          s'.mem.length ≤ ms0.mem.length + diagStepRAMMicroBodyMem ∧
          DiagStepRAMPost cfg ms0.mem [w, R, A, u, rn, vp, rv] s'.mem res) 12 := by
      intro code; refine miniStateOk_mono (fun _ h => h)
        (fun _ ⟨res, h1, h2, h3, h4⟩ => ⟨res, h1, h2,
          by dsimp only [diagStepRAMMicroBodyMem]; omega, h4⟩) le_rfl
        (dgReturn_ok (Mut := MutR rP) (OuterMut := Mut) (K := 22)
          (e := (.var 7 : MiniExpr 22)) (args := [w, R, A, u, rn, vp, rv])
          (PostMem := fun m0 a m1 res => DiagStepRAMPost cfg m0 a m1 res)
          (Δ := 9200) (maxMemRet := 16) (maxT := 12)
          (fun _ h => Or.inl h) hMutB (by decide) (by decide) ?_)
      intro _ ⟨⟨_, _, _, _, _, _, _, _, _, hf, _, _⟩, hrm⟩
      have := hf.2.2
      refine ⟨_, hf, trivial, by dsimp only [MiniExpr.memCost]; omega, fun _ hfrSelf =>
        ⟨w, R, A, u, rn, vp, rv, rP, rfl, rfl, hmrP, fun st' hst' => ?_⟩⟩
      have e : st' = st := Option.some.inj (hst'.2.2.symm.trans hst0.2.2); subst st'
      dsimp only [resMatch] at hrm; dsimp only
      cases hstep : stepRAMMicro w R A u rn (ms0.mem.getD (vp + 24) 0 == 1) rv st with
      | none =>
        rw [show ch = ms0.mem.getD (vp + 24) 0 from rfl, hstep] at hrm
        exact stepRAMResOk_frameFalse hfrSelf hrm
      | some sp =>
        rw [show ch = ms0.mem.getD (vp + 24) 0 from rfl, hstep] at hrm
        exact stepRAMResOk_frameFalse hfrSelf hrm
    intro code; exact miniStateOk_mono (fun _ h => h)
      (fun _ h => h) (by decide)
      (miniStateOk_seq hCopy (miniStateOk_seq hlSeq (miniStateOk_seq hDisp hRet)))
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by decide)
    (miniStateOk_seq hAlloc (fun {c' he' o' ms1 b' rm' hc' hr' hl' hp'} ⟨rP, hrP⟩ hct' =>
      hRest rP hrP.2.1 he' hc' hr' hl' hp' hrP hct')))
    hext hc hrel hlen hpc hf0 hcont

end DiagStepRAM

end Superlinear.ComputationBridge.DiagRAMSubroutines
