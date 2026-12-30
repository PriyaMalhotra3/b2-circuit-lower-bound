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

public import Superlinear.ComputationBridge.MiniLib

/-!
# Structured Expression & Imperative Statement Helpers over `MiniLib`

Provides verified compilation for:
* Pure side-effect-free expressions `MiniExpr K` (`const`, `var`, `dataLen`, `witLen`,
  `witBit`, `load`, `clog2`, and all 12 binary `MiniOp`s) inside any `MiniFrameOk` frame.
-/

@[expose] public section

namespace Superlinear.ComputationBridge

open Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib

/-- Predicate identifying the 12 binary `MiniOp`s supported by `miniBinEval`. -/
def isMiniBinOp (op : MiniOp) : Prop :=
  op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod ∨ op = .band ∨
    op = .bxor ∨ op = .bor ∨ op = .shl ∨ op = .shr ∨ op = .lt ∨ op = .eq

/-- Pure side-effect-free expression language over `K` local variables. -/
inductive MiniExpr (K : ℕ) : Type
  | const (c : ℕ)
  | var (i : Fin K)
  | dataLen
  | witLen
  | witBit (e : MiniExpr K)
  | load (e : MiniExpr K)
  | clog2 (e : MiniExpr K)
  | bin (op : MiniOp) (e1 e2 : MiniExpr K)

/-- Compile a `MiniExpr K` at stack depth `d` above the frame pointer `[fp]`. -/
def MiniExpr.compile {K : ℕ} (d : ℕ) : MiniExpr K → List MiniInstr
  | .const c => [⟨.pushConst, c⟩]
  | .var i => getLocalProg d i.1
  | .dataLen => [⟨.dataLen, 0⟩]
  | .witLen => [⟨.witLen, 0⟩]
  | .witBit e => seqMini (e.compile d) [⟨.witBit, 0⟩]
  | .load e => seqMini (e.compile d) [⟨.load, 0⟩]
  | .clog2 e => seqMini (e.compile d) [⟨.clog2, 0⟩]
  | .bin op e1 e2 => seqMini (e1.compile d) (seqMini (e2.compile (d + 1)) [⟨op, 0⟩])

/-- Semantic value of `MiniExpr K` against `(cfg, witBits, mem, env)`. -/
def MiniExpr.eval {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (mem : List ℕ)
    (env : Fin K → ℕ) : MiniExpr K → ℕ
  | .const c => c
  | .var i => env i
  | .dataLen => cfg.M
  | .witLen => cfg.wLen
  | .witBit e =>
    let idx := e.eval cfg witBits mem env
    if idx < cfg.wLen then (if witBits idx then 1 else 0) else 0
  | .load e => mem.getD (e.eval cfg witBits mem env) 0
  | .clog2 e => Nat.clog 2 (e.eval cfg witBits mem env)
  | .bin op e1 e2 =>
    miniBinEval op (e1.eval cfg witBits mem env) (e2.eval cfg witBits mem env)

/-- Static safety precondition ensuring `MiniExpr.compile` succeeds without traps. -/
def MiniExpr.safe {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (mem : List ℕ)
    (env : Fin K → ℕ) : MiniExpr K → Prop
  | .const c => c < 2 ^ cfg.W
  | .var _ => True
  | .dataLen => True
  | .witLen => True
  | .witBit e => e.safe cfg witBits mem env
  | .load e =>
    e.safe cfg witBits mem env ∧
      e.eval cfg witBits mem env < mem.length ∧
      e.eval cfg witBits mem env ≠ cfg.M
  | .clog2 e => e.safe cfg witBits mem env
  | .bin op e1 e2 =>
    isMiniBinOp op ∧
      e1.safe cfg witBits mem env ∧
      e2.safe cfg witBits mem env ∧
      MiniBinSafe op cfg.W (e1.eval cfg witBits mem env) (e2.eval cfg witBits mem env)

/-- Upper bound on `MiniStep` count for evaluating `MiniExpr`. -/
def MiniExpr.timeCost {K : ℕ} : MiniExpr K → ℕ
  | .const _ => 1
  | .var _ => 4
  | .dataLen => 1
  | .witLen => 1
  | .witBit e => e.timeCost + 1
  | .load e => e.timeCost + 1
  | .clog2 e => e.timeCost + 1
  | .bin _ e1 e2 => e1.timeCost + e2.timeCost + 1

/-- Upper bound on memory growth (stack entries) during `MiniExpr`. -/
def MiniExpr.memCost {K : ℕ} : MiniExpr K → ℕ
  | .const _ => 2
  | .var _ => 8
  | .dataLen => 2
  | .witLen => 2
  | .witBit e => e.memCost + 2
  | .load e => e.memCost + 2
  | .clog2 e => e.memCost + 2
  | .bin _ e1 e2 => e1.memCost + e2.memCost + 2

private theorem miniExpr_eval_mono {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool}
    {s1 s2 : MiniState} {env : Fin K → ℕ} (hf : MemFrame cfg.M (fun _ => False) s1 s2)
    (e : MiniExpr K) (hsafe : e.safe cfg witBits s1.mem env) :
    e.eval cfg witBits s2.mem env = e.eval cfg witBits s1.mem env ∧
      e.safe cfg witBits s2.mem env := by
  induction e with
  | const c => exact ⟨rfl, hsafe⟩
  | var i => exact ⟨rfl, trivial⟩
  | dataLen => exact ⟨rfl, trivial⟩
  | witLen => exact ⟨rfl, trivial⟩
  | witBit e ih =>
    obtain ⟨hev, hsf⟩ := ih hsafe
    exact ⟨by simp [MiniExpr.eval, hev], by simp [MiniExpr.safe, hsf]⟩
  | load e ih =>
    obtain ⟨hev, hsf⟩ := ih hsafe.1
    have hlt1 : e.eval cfg witBits s1.mem env < s1.mem.length := hsafe.2.1
    have hneM : e.eval cfg witBits s1.mem env ≠ cfg.M := hsafe.2.2
    have hget : s2.mem[e.eval cfg witBits s1.mem env]? =
        s1.mem[e.eval cfg witBits s1.mem env]? :=
      hf.2 _ hlt1 (fun h => h) hneM
    have hlt2 : e.eval cfg witBits s2.mem env < s2.mem.length := by
      rw [hev]; exact lt_of_lt_of_le hlt1 hf.1
    refine ⟨?_, hsf, hlt2, by rw [hev]; exact hneM⟩
    simp only [MiniExpr.eval, List.getD_eq_getElem?_getD, hev, hget]
  | clog2 e ih =>
    obtain ⟨hev, hsf⟩ := ih hsafe
    exact ⟨by simp [MiniExpr.eval, hev], by simp [MiniExpr.safe, hsf]⟩
  | bin op e1 e2 ih1 ih2 =>
    obtain ⟨hop, hs1, hs2, hbin⟩ := hsafe
    obtain ⟨hev1, hsf1⟩ := ih1 hs1
    obtain ⟨hev2, hsf2⟩ := ih2 hs2
    refine ⟨by simp [MiniExpr.eval, hev1, hev2], ?_⟩
    simp only [MiniExpr.safe, hev1, hev2]
    exact ⟨hop, hsf1, hsf2, hbin⟩

theorem miniFrameOk_expr {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} (env : Fin K → ℕ)
    (e : MiniExpr K) (stk vs cs : List ℕ) :
    MiniExecBlockOk lib (e.compile stk.length) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env
        (e.eval cfg witBits s.mem env :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧
        s'.mem.length ≤ s.mem.length + e.memCost)
      (fun _ => e.timeCost) := by
  induction e generalizing stk with
  | const c =>
    intro code hext off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hsafe, hmm⟩ hcont
    exact miniFrameOk_pushConst env c stk vs cs hsafe hext hc hrel hlen hpc
      ⟨hfok, by simp [MiniExpr.memCost] at hmm; omega⟩
      fun ms' hpc' ⟨hf', hfr', hm'⟩ =>
        hcont ms' hpc' ⟨hf', hfr', by simp [MiniExpr.memCost]; omega⟩
  | var i =>
    exact miniExecBlockOk_mono
      (fun s ⟨hfok, _, hmm⟩ => ⟨hfok, by simp [MiniExpr.memCost] at hmm; omega⟩)
      (fun _ _ _ ⟨hfok', hf', hm'⟩ => ⟨hfok', hf', by simp [MiniExpr.memCost]; omega⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_getLocal env i stk vs cs)
  | dataLen =>
    exact miniExecBlockOk_mono
      (fun s ⟨hfok, _, hmm⟩ => ⟨hfok, by simp [MiniExpr.memCost] at hmm; omega⟩)
      (fun _ _ _ ⟨hfok', hf', hm'⟩ => ⟨hfok', hf', by simp [MiniExpr.memCost]; omega⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_dataLen env stk vs cs)
  | witLen =>
    exact miniExecBlockOk_mono
      (fun s ⟨hfok, _, hmm⟩ => ⟨hfok, by simp [MiniExpr.memCost] at hmm; omega⟩)
      (fun _ _ _ ⟨hfok', hf', hm'⟩ => ⟨hfok', hf', by simp [MiniExpr.memCost]; omega⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_witLen env stk vs cs)
  | witBit e ih =>
    intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
    dsimp only [MiniExpr.compile] at hrel hlen hcont ⊢
    let PreW : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        (MiniExpr.witBit e).safe cfg witBits s.mem env ∧
        s.mem.length + (MiniExpr.witBit e).memCost + 12 ≤ cfg.maxMem
    let Pre1 : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem
    let PostW : MiniState → MiniState → Prop := fun s s' =>
      MiniFrameOk cfg Mut dataBits witBits s' fp K env
        ((MiniExpr.witBit e).eval cfg witBits s.mem env :: stk) vs cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧
      s'.mem.length ≤ s.mem.length + (MiniExpr.witBit e).memCost
    exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
      Pre1 PostW (fun _ => (MiniExpr.witBit e).timeCost) (Pre := PreW)
      (B1 := fun _ => e.timeCost) (B2 := fun _ => 1)
      (ih stk)
      (fun s0 ⟨_, _, hmm0⟩ => miniExecBlockOk_mono
        (fun s1 ⟨hf1, _, hm1⟩ => ⟨hf1, by simp [MiniExpr.memCost] at hmm0; omega⟩)
        (fun _ _ _ h => h)
        (fun _ _ => le_rfl)
        (miniFrameOk_witBit (Mut := Mut) (fp := fp) env stk vs cs))
      (fun _ ⟨hfok, hsafe, hmm⟩ => ⟨hfok, hsafe, by simp [MiniExpr.memCost] at hmm; omega⟩)
      (fun _ _ _ hm => hm)
      (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hf2, hf12, hm2⟩ =>
        ⟨hf2, memFrame_trans hf1 hf12 (fun _ _ h => h), by simp [MiniExpr.memCost]; omega⟩)
      (fun _ _ => by simp [MiniExpr.timeCost])
      (fun _ _ _ _ => by simp [MiniExpr.timeCost]))
      hext hc hrel hlen hpc hp hcont
  | load e ih =>
    intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
    dsimp only [MiniExpr.compile] at hrel hlen hcont ⊢
    let PreL : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        (MiniExpr.load e).safe cfg witBits s.mem env ∧
        s.mem.length + (MiniExpr.load e).memCost + 12 ≤ cfg.maxMem
    let Pre1 : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem
    let PostL : MiniState → MiniState → Prop := fun s s' =>
      MiniFrameOk cfg Mut dataBits witBits s' fp K env
        ((MiniExpr.load e).eval cfg witBits s.mem env :: stk) vs cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧
      s'.mem.length ≤ s.mem.length + (MiniExpr.load e).memCost
    exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
      Pre1 PostL (fun _ => (MiniExpr.load e).timeCost) (Pre := PreL)
      (B1 := fun _ => e.timeCost) (B2 := fun _ => 1)
      (ih stk)
      (fun s0 ⟨_, hsafe0, hmm0⟩ =>
        let addr := e.eval cfg witBits s0.mem env
        let val := s0.mem.getD addr 0
        miniExecBlockOk_mono
          (fun s1 ⟨hf1, hf01, hm1⟩ => by
            have hlt0 : addr < s0.mem.length := hsafe0.2.1
            have hneM : addr ≠ cfg.M := hsafe0.2.2
            have hget : s1.mem[addr]? = s0.mem[addr]? := hf01.2 addr hlt0 (fun h => h) hneM
            have hsome : s0.mem[addr]? = some (s0.mem[addr]'hlt0) := List.getElem?_eq_getElem hlt0
            have hval : val = s0.mem[addr]'hlt0 := by
              dsimp only [val]; simp [List.getD_eq_getElem?_getD, hsome]
            exact ⟨hf1, by simp [MiniExpr.memCost] at hmm0; omega, by rw [hget, hsome, hval]⟩)
          (fun _ _ _ h => h)
          (fun _ _ => le_rfl)
          (miniFrameOk_load (Mut := Mut) (fp := fp) env (addr := addr) (val := val) stk vs cs))
      (fun _ ⟨hfok, hsafe, hmm⟩ => ⟨hfok, hsafe.1, by simp [MiniExpr.memCost] at hmm; omega⟩)
      (fun _ _ _ hm => hm)
      (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hf2, hf12, hm2⟩ =>
        ⟨hf2, memFrame_trans hf1 hf12 (fun _ _ h => h), by simp [MiniExpr.memCost]; omega⟩)
      (fun _ _ => by simp [MiniExpr.timeCost])
      (fun _ _ _ _ => by simp [MiniExpr.timeCost]))
      hext hc hrel hlen hpc hp hcont
  | clog2 e ih =>
    intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
    dsimp only [MiniExpr.compile] at hrel hlen hcont ⊢
    let PreC : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        (MiniExpr.clog2 e).safe cfg witBits s.mem env ∧
        s.mem.length + (MiniExpr.clog2 e).memCost + 12 ≤ cfg.maxMem
    let Pre1 : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem
    let PostC : MiniState → MiniState → Prop := fun s s' =>
      MiniFrameOk cfg Mut dataBits witBits s' fp K env
        ((MiniExpr.clog2 e).eval cfg witBits s.mem env :: stk) vs cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧
      s'.mem.length ≤ s.mem.length + (MiniExpr.clog2 e).memCost
    exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
      Pre1 PostC (fun _ => (MiniExpr.clog2 e).timeCost) (Pre := PreC)
      (B1 := fun _ => e.timeCost) (B2 := fun _ => 1)
      (ih stk)
      (fun s0 ⟨_, _, hmm0⟩ => miniExecBlockOk_mono
        (fun s1 ⟨hf1, _, hm1⟩ => ⟨hf1, by simp [MiniExpr.memCost] at hmm0; omega⟩)
        (fun _ _ _ h => h)
        (fun _ _ => le_rfl)
        (miniFrameOk_clog2 (Mut := Mut) (fp := fp) env stk vs cs))
      (fun _ ⟨hfok, hsafe, hmm⟩ => ⟨hfok, hsafe, by simp [MiniExpr.memCost] at hmm; omega⟩)
      (fun _ _ _ hm => hm)
      (fun _ _ _ _ ⟨_, hf1, hm1⟩ ⟨hf2, hf12, hm2⟩ =>
        ⟨hf2, memFrame_trans hf1 hf12 (fun _ _ h => h), by simp [MiniExpr.memCost]; omega⟩)
      (fun _ _ => by simp [MiniExpr.timeCost])
      (fun _ _ _ _ => by simp [MiniExpr.timeCost]))
      hext hc hrel hlen hpc hp hcont
  | bin op e1 e2 ih1 ih2 =>
    intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
    dsimp only [MiniExpr.compile] at hrel hlen hcont ⊢
    let v1 (s : MiniState) := e1.eval cfg witBits s.mem env
    let v2 (s : MiniState) := e2.eval cfg witBits s.mem env
    let PreB : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        (MiniExpr.bin op e1 e2).safe cfg witBits s.mem env ∧
        s.mem.length + (MiniExpr.bin op e1 e2).memCost + 12 ≤ cfg.maxMem
    let Pre1 : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        e1.safe cfg witBits s.mem env ∧ s.mem.length + e1.memCost + 12 ≤ cfg.maxMem
    let MidB : MiniState → MiniState → Prop := fun s0 s1 =>
      MiniFrameOk cfg Mut dataBits witBits s1 fp K env (v1 s0 :: stk) vs cs ∧
      MemFrame cfg.M (fun _ => False) s0 s1 ∧
      s1.mem.length ≤ s0.mem.length + e1.memCost
    let Post23 : MiniState → MiniState → MiniState → Prop := fun s0 _ s2 =>
      MiniFrameOk cfg Mut dataBits witBits s2 fp K env
        (miniBinEval op (v1 s0) (v2 s0) :: stk) vs cs ∧
      MemFrame cfg.M (fun _ => False) s0 s2 ∧
      s2.mem.length ≤ s0.mem.length + e1.memCost + e2.memCost + 2
    let PostAll : MiniState → MiniState → Prop := fun s s2 =>
      MiniFrameOk cfg Mut dataBits witBits s2 fp K env
        ((MiniExpr.bin op e1 e2).eval cfg witBits s.mem env :: stk) vs cs ∧
      MemFrame cfg.M (fun _ => False) s s2 ∧
      s2.mem.length ≤ s.mem.length + (MiniExpr.bin op e1 e2).memCost
    have h23 : ∀ s0, PreB s0 →
        MiniExecBlockOk lib (seqMini (e2.compile (stk.length + 1)) [⟨op, 0⟩]) cfg
          dataBits witBits (MidB s0) (Post23 s0) (fun _ => e2.timeCost + 1) := by
      intro s0 ⟨_, ⟨hop, hs1, hs2, hbin⟩, hmm0⟩ code' hext' off' ms' b' rem'
        hc' hrel' hlen' hpc' hp' hcont'
      let Pre2 : MiniState → Prop := fun s1 =>
        MiniFrameOk cfg Mut dataBits witBits s1 fp K env (v1 s0 :: stk) vs cs ∧
          e2.safe cfg witBits s1.mem env ∧ s1.mem.length + e2.memCost + 12 ≤ cfg.maxMem
      have hih2 := @ih2 (v1 s0 :: stk)
      rw [List.length_cons] at hih2
      exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
        Pre2 (Post23 s0) (fun _ => e2.timeCost + 1) (Pre := MidB s0)
        (B1 := fun _ => e2.timeCost) (B2 := fun _ => 1)
        hih2
        (fun s1 hmid1 => miniExecBlockOk_mono
          (fun s2 ⟨hf2, _, hm2⟩ => ⟨hf2, by simp [MiniExpr.memCost] at hmm0; omega, by
            have hev2' := (miniExpr_eval_mono hmid1.2.1 e2 hs2).1
            simpa [hev2', v2] using hbin⟩)
          (fun _ _ _ h => h)
          (fun _ _ => le_rfl)
          (miniFrameOk_binOp hop (Mut := Mut) (fp := fp) env
            (a := v1 s0) (b := e2.eval cfg witBits s1.mem env) stk vs cs))
        (fun s1 ⟨hf1, hf01, hm1⟩ => by
          have ⟨_, hs2'⟩ := miniExpr_eval_mono hf01 e2 hs2
          exact ⟨hf1, hs2', by simp [MiniExpr.memCost] at hmm0; omega⟩)
        (fun _ _ _ hm => hm)
        (fun s1 s2 s3 ⟨hf1, hf01, hm1⟩ ⟨hf2, hf12, hm2⟩ ⟨hf3, hf23, hm3⟩ => by
          have ⟨hev2, _⟩ := miniExpr_eval_mono hf01 e2 hs2
          rw [hev2] at hf3
          have hf03 := memFrame_trans hf01 (memFrame_trans hf12 hf23 (fun _ _ h => h))
            (fun _ _ h => h)
          refine ⟨hf3, hf03, ?_⟩
          omega)
        (fun _ _ => by omega)
        (fun _ _ _ _ => by omega)) hext' hc' hrel' hlen' hpc' hp' hcont'
    exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
      Pre1 PostAll (fun _ => (MiniExpr.bin op e1 e2).timeCost) (Pre := PreB)
      (B1 := fun _ => e1.timeCost) (B2 := fun _ => e2.timeCost + 1)
      (ih1 stk) h23
      (fun _ ⟨hf0, ⟨_, hs1, _⟩, hmm0⟩ => ⟨hf0, hs1, by simp [MiniExpr.memCost] at hmm0; omega⟩)
      (fun _ _ _ hm => hm)
      (fun _ _ _ _ _ ⟨hf2, hf02, hm2⟩ =>
        ⟨hf2, hf02, by simp [MiniExpr.memCost]; omega⟩)
      (fun _ _ => by simp [MiniExpr.timeCost]; omega)
      (fun _ _ _ _ => by simp [MiniExpr.timeCost]; omega))
      hext hc hrel hlen hpc hp hcont

/-- Compile a list of argument expressions `es` so `es[0]` ends up on top of `stk`. -/
def compileArgs {K : ℕ} (d : ℕ) : List (MiniExpr K) → List MiniInstr
  | [] => []
  | e :: es => seqMini (compileArgs d es) (e.compile (d + es.length))

def evalArgs {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (mem : List ℕ)
    (env : Fin K → ℕ) (es : List (MiniExpr K)) : List ℕ :=
  es.map (MiniExpr.eval cfg witBits mem env)

def argsSafe {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (mem : List ℕ)
    (env : Fin K → ℕ) : List (MiniExpr K) → Prop
  | [] => True
  | e :: es => e.safe cfg witBits mem env ∧ argsSafe cfg witBits mem env es

def argsTimeCost {K : ℕ} : List (MiniExpr K) → ℕ
  | [] => 0
  | e :: es => argsTimeCost es + e.timeCost

def argsMemCost {K : ℕ} : List (MiniExpr K) → ℕ
  | [] => 0
  | e :: es => argsMemCost es + e.memCost

private theorem argsSafe_mono {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool}
    {s1 s2 : MiniState} {env : Fin K → ℕ} (hf : MemFrame cfg.M (fun _ => False) s1 s2)
    (es : List (MiniExpr K)) (hs : argsSafe cfg witBits s1.mem env es) :
    evalArgs cfg witBits s2.mem env es = evalArgs cfg witBits s1.mem env es ∧
      argsSafe cfg witBits s2.mem env es := by
  induction es with
  | nil => exact ⟨rfl, trivial⟩
  | cons e es ih =>
    obtain ⟨hev1, hs1⟩ := miniExpr_eval_mono hf e hs.1
    obtain ⟨hev2, hs2⟩ := ih hs.2
    refine ⟨?_, hs1, hs2⟩
    simp only [evalArgs, List.map_cons, hev1]
    congr 1

theorem miniFrameOk_compileArgs {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} (env : Fin K → ℕ)
    (es : List (MiniExpr K)) (stk vs cs : List ℕ) :
    MiniExecBlockOk lib (compileArgs stk.length es) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        argsSafe cfg witBits s.mem env es ∧ s.mem.length + argsMemCost es + 12 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env
        (evalArgs cfg witBits s.mem env es ++ stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧
        s'.mem.length ≤ s.mem.length + argsMemCost es)
      (fun _ => argsTimeCost es) := by
  induction es with
  | nil =>
    intro code _ off ms b0 remFuel hc hrel hlen hpc ⟨hfok, _, _⟩ hcont
    simpa [compileArgs, evalArgs, argsTimeCost] using
      hcont ms hpc ⟨hfok, memFrame_refl cfg.M (fun _ => False) ms, le_rfl⟩
  | cons e es ih =>
    intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
    dsimp only [compileArgs] at hrel hlen hcont ⊢
    let stk1 (s : MiniState) := evalArgs cfg witBits s.mem env es ++ stk
    let PreA : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        argsSafe cfg witBits s.mem env (e :: es) ∧
        s.mem.length + argsMemCost (e :: es) + 12 ≤ cfg.maxMem
    let Pre1 : MiniState → Prop := fun s =>
      MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        argsSafe cfg witBits s.mem env es ∧
        s.mem.length + argsMemCost es + 12 ≤ cfg.maxMem
    let MidA : MiniState → MiniState → Prop := fun s0 s1 =>
      MiniFrameOk cfg Mut dataBits witBits s1 fp K env (stk1 s0) vs cs ∧
      MemFrame cfg.M (fun _ => False) s0 s1 ∧
      s1.mem.length ≤ s0.mem.length + argsMemCost es
    let PostA' : MiniState → MiniState → Prop := fun s s2 =>
      MiniFrameOk cfg Mut dataBits witBits s2 fp K env
        (evalArgs cfg witBits s.mem env (e :: es) ++ stk) vs cs ∧
      MemFrame cfg.M (fun _ => False) s s2 ∧
      s2.mem.length ≤ s.mem.length + argsMemCost (e :: es)
    have h2 : ∀ s0, PreA s0 →
        MiniExecBlockOk lib (e.compile (stk.length + es.length)) cfg dataBits witBits
          (MidA s0)
          (fun s1 s2 => MiniFrameOk cfg Mut dataBits witBits s2 fp K env
            (e.eval cfg witBits s0.mem env :: stk1 s0) vs cs ∧
            MemFrame cfg.M (fun _ => False) s0 s2 ∧
            s2.mem.length ≤ s0.mem.length + argsMemCost (e :: es))
          (fun _ => e.timeCost) := by
      intro s0 ⟨_, ⟨hse, _⟩, hmm0⟩ code' hext' off' ms' b' rem'
        hc' hrel' hlen' hpc' ⟨hf1, hf01, hm1⟩ hcont'
      have he := @miniFrameOk_expr lib cfg Mut dataBits witBits fp K env e (stk1 s0) vs cs
      rw [show (stk1 s0).length = stk.length + es.length by
        simp [stk1, evalArgs, Nat.add_comm]] at he
      have ⟨hev, hse'⟩ := miniExpr_eval_mono hf01 e hse
      exact he hext' hc' hrel' hlen' hpc' ⟨hf1, hse', by simp [argsMemCost] at hmm0; omega⟩
        fun ms2 hpc2 ⟨hf2, hf12, hm2⟩ => by
          rw [hev] at hf2
          exact hcont' ms2 hpc2
            ⟨hf2, memFrame_trans hf01 hf12 (fun _ _ h => h), by simp [argsMemCost]; omega⟩
    exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
      Pre1 PostA' (fun _ => argsTimeCost (e :: es)) (Pre := PreA)
      (B1 := fun _ => argsTimeCost es) (B2 := fun _ => e.timeCost)
      ih h2
      (fun _ ⟨hf0, ⟨_, hses⟩, hmm0⟩ => ⟨hf0, hses, by simp [argsMemCost] at hmm0; omega⟩)
      (fun _ _ _ hm => hm)
      (fun _ _ _ _ _ ⟨hf2, hf02, hm2⟩ => ⟨by simpa [evalArgs, stk1] using hf2, hf02, hm2⟩)
      (fun _ _ => by simp [argsTimeCost])
      (fun _ _ _ _ => by simp [argsTimeCost]))
      hext hc hrel hlen hpc hp hcont

theorem miniFrameOk_setVar {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} (env : Fin K → ℕ)
    (i : Fin K) (e : MiniExpr K) (vs cs : List ℕ) :
    MiniExecBlockOk lib (seqMini (e.compile 0) (setLocalProg 0 i.1)) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 14 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K
        (Function.update env i (e.eval cfg witBits s.mem env)) [] vs cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
        s'.mem.length ≤ s.mem.length + e.memCost + 10)
      (fun _ => e.timeCost + 5) := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
  let PreS : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 14 ≤ cfg.maxMem
  let Pre1 : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem
  let PostS : MiniState → MiniState → Prop := fun s s' =>
    MiniFrameOk cfg Mut dataBits witBits s' fp K
      (Function.update env i (e.eval cfg witBits s.mem env)) [] vs cs ∧
    MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
    s'.mem.length ≤ s.mem.length + e.memCost + 10
  exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
    Pre1 PostS (fun _ => e.timeCost + 5) (Pre := PreS)
    (B1 := fun _ => e.timeCost) (B2 := fun _ => 5)
    (miniFrameOk_expr env e [] vs cs)
    (fun s0 ⟨_, _, hmm0⟩ => miniExecBlockOk_mono
      (fun s1 ⟨hf1, _, hm1⟩ => ⟨hf1, by omega⟩)
      (fun _ _ _ h => h)
      (fun _ _ => le_rfl)
      (miniFrameOk_setLocal (Mut := Mut) (fp := fp) env i (v := e.eval cfg witBits s0.mem env)
        [] vs cs))
    (fun _ ⟨hf0, hs0, hmm0⟩ => ⟨hf0, hs0, by omega⟩)
    (fun _ _ _ hm => hm)
    (fun _ _ _ _ ⟨_, hf01, hm1⟩ ⟨hf2, hf12, hm2⟩ => by
      have hfAll : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) _ _ :=
        ⟨le_trans hf01.1 hf12.1, fun a ha hna hneM =>
          (hf12.2 a (lt_of_lt_of_le ha hf01.1) hna hneM).trans (hf01.2 a ha (fun h => h) hneM)⟩
      exact ⟨hf2, hfAll, by omega⟩)
    (fun _ _ => by omega)
    (fun _ _ _ _ => by omega))
    hext hc hrel hlen hpc hp hcont

theorem miniFrameOk_storeExpr {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} (env : Fin K → ℕ)
    (addrE valE : MiniExpr K) (vs cs : List ℕ) :
    MiniExecBlockOk lib
      (seqMini (addrE.compile 0) (seqMini (valE.compile 1) [⟨.store, 0⟩])) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        addrE.safe cfg witBits s.mem env ∧ valE.safe cfg witBits s.mem env ∧
        Mut (addrE.eval cfg witBits s.mem env) ∧
        ¬ (fp ≤ addrE.eval cfg witBits s.mem env ∧ addrE.eval cfg witBits s.mem env < fp + K) ∧
        s.mem.length + addrE.memCost + valE.memCost + 12 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env [] vs cs ∧
        MemFrame cfg.M Mut s s' ∧
        ∃ sm, MemFrame cfg.M (fun _ => False) s sm ∧
          s'.mem = sm.mem.set (addrE.eval cfg witBits s.mem env) (valE.eval cfg witBits s.mem env) ∧
          s'.mem.length ≤ s.mem.length + addrE.memCost + valE.memCost)
      (fun _ => addrE.timeCost + valE.timeCost + 1) := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
  let addr (s : MiniState) := addrE.eval cfg witBits s.mem env
  let val (s : MiniState) := valE.eval cfg witBits s.mem env
  let PreA : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      addrE.safe cfg witBits s.mem env ∧ valE.safe cfg witBits s.mem env ∧
      Mut (addr s) ∧ ¬ (fp ≤ addr s ∧ addr s < fp + K) ∧
      s.mem.length + addrE.memCost + valE.memCost + 12 ≤ cfg.maxMem
  let Pre1 : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      addrE.safe cfg witBits s.mem env ∧ s.mem.length + addrE.memCost + 12 ≤ cfg.maxMem
  let Mid1 : MiniState → MiniState → Prop := fun s0 s1 =>
    MiniFrameOk cfg Mut dataBits witBits s1 fp K env [addr s0] vs cs ∧
    MemFrame cfg.M (fun _ => False) s0 s1 ∧
    s1.mem.length ≤ s0.mem.length + addrE.memCost
  let Post23 : MiniState → MiniState → MiniState → Prop := fun s0 _ s2 =>
    MiniFrameOk cfg Mut dataBits witBits s2 fp K env [] vs cs ∧
    MemFrame cfg.M Mut s0 s2 ∧
    ∃ sm, MemFrame cfg.M (fun _ => False) s0 sm ∧
      s2.mem = sm.mem.set (addr s0) (val s0) ∧
      s2.mem.length ≤ s0.mem.length + addrE.memCost + valE.memCost
  let PostAll : MiniState → MiniState → Prop := fun s0 s2 =>
    MiniFrameOk cfg Mut dataBits witBits s2 fp K env [] vs cs ∧
    MemFrame cfg.M Mut s0 s2 ∧
    ∃ sm, MemFrame cfg.M (fun _ => False) s0 sm ∧
      s2.mem = sm.mem.set (addr s0) (val s0) ∧
      s2.mem.length ≤ s0.mem.length + addrE.memCost + valE.memCost
  have h23 : ∀ s0, PreA s0 →
      MiniExecBlockOk lib (seqMini (valE.compile 1) [⟨.store, 0⟩]) cfg dataBits witBits
        (Mid1 s0) (Post23 s0) (fun _ => valE.timeCost + 1) := by
    intro s0 ⟨_, _, hsV, hmut, hnout, hmm0⟩ code' hext' off' ms' b' rem'
      hc' hrel' hlen' hpc' hp' hcont'
    let Pre2 : MiniState → Prop := fun s1 =>
      MiniFrameOk cfg Mut dataBits witBits s1 fp K env [addr s0] vs cs ∧
        valE.safe cfg witBits s1.mem env ∧ s1.mem.length + valE.memCost + 12 ≤ cfg.maxMem
    have hval := @miniFrameOk_expr lib cfg Mut dataBits witBits fp K env valE [addr s0] vs cs
    rw [List.length_singleton] at hval
    exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
      Pre2 (Post23 s0) (fun _ => valE.timeCost + 1) (Pre := Mid1 s0)
      (B1 := fun _ => valE.timeCost) (B2 := fun _ => 1)
      hval
      (fun s1 ⟨_, hf01, _⟩ => miniExecBlockOk_mono
        (fun s2 ⟨hf2, _, hm2⟩ => ⟨hf2, by omega, hmut, hnout⟩)
        (fun _ _ _ h => h)
        (fun _ _ => le_rfl)
        (miniFrameOk_store (Mut := Mut) (fp := fp) env
          (addr := addr s0) (val := valE.eval cfg witBits s1.mem env) [] vs cs))
      (fun s1 ⟨hf1, hf01, hm1⟩ => by
        have ⟨_, hsV'⟩ := miniExpr_eval_mono hf01 valE hsV
        exact ⟨hf1, hsV', by omega⟩)
      (fun _ _ _ hm => hm)
      (fun s1 s2 s3 ⟨_, hf01, hm1⟩ ⟨_, hf12, hm2⟩ ⟨hf3, hf23, hlen3, hset3⟩ => by
        have ⟨hevV, _⟩ := miniExpr_eval_mono hf01 valE hsV
        rw [hevV] at hset3
        have hf02 : MemFrame cfg.M (fun _ => False) s0 s2 :=
          memFrame_trans hf01 hf12 (fun _ _ h => h)
        have hf03 : MemFrame cfg.M Mut s0 s3 :=
          ⟨le_trans hf02.1 hf23.1, fun a ha hnm hneM =>
            (hf23.2 a (lt_of_lt_of_le ha hf02.1) hnm hneM).trans (hf02.2 a ha (fun h => h) hneM)⟩
        exact ⟨hf3, hf03, s2, hf02, hset3, by omega⟩)
      (fun _ _ => by omega)
      (fun _ _ _ _ => by omega)) hext' hc' hrel' hlen' hpc' hp' hcont'
  exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
    Pre1 PostAll (fun _ => addrE.timeCost + valE.timeCost + 1) (Pre := PreA)
    (B1 := fun _ => addrE.timeCost) (B2 := fun _ => valE.timeCost + 1)
    (miniFrameOk_expr env addrE [] vs cs) h23
    (fun _ ⟨hf0, hsA, _, _, _, hmm0⟩ => ⟨hf0, hsA, by omega⟩)
    (fun _ _ _ hm => hm)
    (fun _ _ _ _ _ ⟨hf2, hf02, hm2⟩ => ⟨hf2, hf02, hm2⟩)
    (fun _ _ => by omega)
    (fun _ _ _ _ => by omega))
    hext hc hrel hlen hpc hp hcont

theorem miniFrameOk_returnExpr {lib : List MiniInstr} {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} (env : Fin K → ℕ)
    (e : MiniExpr K) (vs cs : List ℕ)
    (hSubMut : ∀ a, OrigMut a → Mut a)
    (hBound : ∀ a, OrigMut a → cfg.minAddr ≤ a ∧ a < fp) :
    MiniExecBlockOk lib (seqMini (e.compile 0) freeFrameProg) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg OrigMut dataBits witBits s'
        (e.eval cfg witBits s.mem env :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧
        s'.mem.length ≤ s.mem.length + e.memCost + 4)
      (fun _ => e.timeCost + 2) := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
  let PreR : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem
  let Pre1 : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      e.safe cfg witBits s.mem env ∧ s.mem.length + e.memCost + 12 ≤ cfg.maxMem
  let PostR : MiniState → MiniState → Prop := fun s s' =>
    MiniMachineOk cfg OrigMut dataBits witBits s' (e.eval cfg witBits s.mem env :: vs) cs ∧
    MemFrame cfg.M (fun _ => False) s s' ∧
    s'.mem.length ≤ s.mem.length + e.memCost + 4
  exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
    Pre1 PostR (fun _ => e.timeCost + 2) (Pre := PreR)
    (B1 := fun _ => e.timeCost) (B2 := fun _ => 2)
    (miniFrameOk_expr env e [] vs cs)
    (fun s0 ⟨_, _, hmm0⟩ => miniExecBlockOk_mono
      (fun s1 ⟨hf1, _, hm1⟩ => ⟨hf1, by omega⟩)
      (fun _ _ _ h => h)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk
        (miniFrameOk_freeFrame_shrink env (e.eval cfg witBits s0.mem env) vs cs hSubMut hBound)))
    (fun _ h => h)
    (fun _ _ _ hm => hm)
    (fun _ _ _ _ ⟨_, hf01, hm1⟩ ⟨hok2, hf12, hm2⟩ =>
      ⟨hok2, memFrame_trans hf01 hf12 (fun _ _ h => h), by omega⟩)
    (fun _ _ => by omega)
    (fun _ _ _ _ => by omega))
    hext hc hrel hlen hpc hp hcont

theorem miniFrameOk_allocSet {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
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
        ∃ ptr, s.mem.length ≤ ptr ∧ ptr ≤ s.mem.length + lenE.memCost ∧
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
    ∃ ptr, s0.mem.length ≤ ptr ∧ ptr ≤ s0.mem.length + lenE.memCost ∧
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
    let Mid2 : MiniState → MiniState → Prop := fun s1 s2 =>
      let ptr := s1.mem.length
      let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n s0)
      MiniFrameOk cfg Mut' dataBits witBits s2 fp K env [ptr] vs cs ∧
      MemFrame cfg.M (fun _ => False) s1 s2 ∧
      s2.mem.length = s1.mem.length + n s0 + 2 ∧
      ∀ j, j < n s0 → s2.mem[ptr + j]? = some 0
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
        exact ⟨ptr, hf01.1, hm1, hf3, hf03, by omega, hz3⟩)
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

theorem miniFrameOk_callSet {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    {PreMem : List ℕ → List ℕ → Prop}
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
    (env : Fin K → ℕ) (i : Fin K) (argEs : List (MiniExpr K)) (vs cs : List ℕ) :
    MiniExecBlockOk lib
      (seqMini (compileArgs 0 argEs) (seqMini [⟨.call, entryOff⟩] (setLocalProg 0 i.1)))
      cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        argsSafe cfg witBits s.mem env argEs ∧
        PreMem s.mem (evalArgs cfg witBits s.mem env argEs) ∧
        s.mem.length + argsMemCost argEs +
          MemExtra (evalArgs cfg witBits s.mem env argEs) + 20 ≤ cfg.maxMem)
      (fun s s' => ∃ retVal,
        MiniFrameOk cfg Mut dataBits witBits s' fp K (Function.update env i retVal) [] vs cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
        s'.mem.length ≤ s.mem.length + argsMemCost argEs +
          MemExtra (evalArgs cfg witBits s.mem env argEs) + 12 ∧
        PostMem s.mem (evalArgs cfg witBits s.mem env argEs) s'.mem [retVal])
      (fun s => argsTimeCost argEs + TimeCost (evalArgs cfg witBits s.mem env argEs) + 7) := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hp hcont
  let args (s : MiniState) := evalArgs cfg witBits s.mem env argEs
  let PreC : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      argsSafe cfg witBits s.mem env argEs ∧
      PreMem s.mem (args s) ∧
      s.mem.length + argsMemCost argEs + MemExtra (args s) + 20 ≤ cfg.maxMem
  let Pre1 : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      argsSafe cfg witBits s.mem env argEs ∧
      s.mem.length + argsMemCost argEs + 12 ≤ cfg.maxMem
  let Mid1 : MiniState → MiniState → Prop := fun s0 s1 =>
    MiniFrameOk cfg Mut dataBits witBits s1 fp K env (args s0 ++ []) vs cs ∧
    MemFrame cfg.M (fun _ => False) s0 s1 ∧
    s1.mem.length ≤ s0.mem.length + argsMemCost argEs
  let Post23 : MiniState → MiniState → MiniState → Prop := fun s0 _ s3 =>
    ∃ retVal,
      MiniFrameOk cfg Mut dataBits witBits s3 fp K (Function.update env i retVal) [] vs cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s3 ∧
      s3.mem.length ≤ s0.mem.length + argsMemCost argEs + MemExtra (args s0) + 12 ∧
      PostMem s0.mem (args s0) s3.mem [retVal]
  have h23 : ∀ s0, PreC s0 →
      MiniExecBlockOk lib (seqMini [⟨.call, entryOff⟩] (setLocalProg 0 i.1)) cfg dataBits witBits
        (Mid1 s0) (Post23 s0) (fun _ => TimeCost (args s0) + 7) := by
    intro s0 ⟨hf0, _, hpre0, hmm0⟩ code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' hp' hcont'
    let Pre2 : MiniState → Prop := fun s1 =>
      MiniFrameOk cfg Mut dataBits witBits s1 fp K env (args s0 ++ []) vs cs ∧
        PreMem s1.mem (args s0) ∧ s1.mem.length + MemExtra (args s0) + 6 ≤ cfg.maxMem
    let Mid2 : MiniState → MiniState → Prop := fun s1 s2 =>
      ∃ res, MiniFrameOk cfg Mut dataBits witBits s2 fp K env (res ++ []) vs cs ∧
        MemFrame cfg.M (fun _ => False) s1 s2 ∧
        s2.mem.length ≤ s1.mem.length + MemExtra (args s0) + 2 ∧
        PostMem s1.mem (args s0) s2.mem res
    let PreSet : MiniState → Prop := fun s2 =>
      ∃ retVal, MiniFrameOk cfg Mut dataBits witBits s2 fp K env [retVal] vs cs ∧
        s2.mem.length + 14 ≤ cfg.maxMem ∧
        MemFrame cfg.M (fun _ => False) s0 s2 ∧
        s2.mem.length ≤ s0.mem.length + argsMemCost argEs + MemExtra (args s0) + 2 ∧
        PostMem s0.mem (args s0) s2.mem [retVal]
    let PostSet : MiniState → MiniState → Prop := fun s2 s3 =>
      ∃ retVal,
        MiniFrameOk cfg Mut dataBits witBits s3 fp K (Function.update env i retVal) [] vs cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s2 s3 ∧
        s3.mem.length = s2.mem.length + 10 ∧
        MemFrame cfg.M (fun _ => False) s0 s2 ∧
        s2.mem.length ≤ s0.mem.length + argsMemCost argEs + MemExtra (args s0) + 2 ∧
        PostMem s0.mem (args s0) s2.mem [retVal]
    have hSet : MiniExecBlockOk lib (setLocalProg 0 i.1) cfg dataBits witBits
        PreSet PostSet (fun _ => 5) := by
      intro c'' he'' off'' ms'' b'' rem'' hc'' hrel'' hlen'' hpc''
        ⟨retVal, hf2, hmm2, hf02, hm2, hp2⟩ hcont''
      exact (miniFrameOk_setLocal (lib := lib) (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := K)
        env i (v := retVal) [] vs cs) he'' hc'' hrel'' hlen'' hpc'' ⟨hf2, hmm2⟩
        (fun s3 hpc3 ⟨hf3, hfr23, hm3⟩ =>
          hcont'' s3 hpc3 ⟨retVal, hf3, hfr23, hm3, hf02, hm2, hp2⟩)
    let Mid2' : MiniState → MiniState → Prop := fun s1 s2 =>
      ∃ res, MiniFrameOk cfg Mut dataBits witBits s2 fp K env (res ++ []) vs cs ∧
        MemFrame cfg.M (fun _ => False) s0 s2 ∧
        s2.mem.length ≤ s1.mem.length + MemExtra (args s0) + 2 ∧
        PostMem s0.mem (args s0) s2.mem res
    exact (miniExecBlockOk_seq
      (Pre1 := Mid1 s0) (Pre2 := PreSet) (Post1 := Mid2') (Post2 := PostSet)
      (PostSeq := Post23 s0)
      (B1 := fun _ => TimeCost (args s0) + 2) (B2 := fun _ => 5)
      (BSeq := fun _ => TimeCost (args s0) + 7)
      (miniExecBlockOk_mono
        (Pre' := Mid1 s0) (Post' := Mid2') (Cost' := fun _ => TimeCost (args s0) + 2)
        (fun s1 ⟨hf1, hf01, _⟩ =>
          ⟨hf1, hPreFrame s0 s1 (args s0) hf01 hpre0, by omega⟩)
        (fun s1 s2 ⟨_, hf01, hm1⟩ ⟨res, hf2, hf12, hm2, hp12⟩ =>
          ⟨res, hf2, memFrame_trans hf01 hf12 (fun _ _ h => h), hm2,
            hPostFrame s0 s1 s2 (args s0) res hf01 hf12 hp12⟩)
        (fun _ _ => le_refl _)
        (miniFrameOk_call (lib := lib) (cfg := cfg) (Mut := Mut)
          (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := K)
          hSub hPrePush hPostFrame env (args s0) [] vs cs))
      hSet
      (fun s1 s2 ⟨_, _, hm1⟩ ⟨res, hf2, hf02, hm2, hp02⟩ => by
        obtain ⟨rv, hrv⟩ := List.length_eq_one_iff.mp (hResOne _ _ _ _ hp02)
        subst hrv
        exact ⟨rv, hf2, by omega, hf02, by omega, hp02⟩)
      (fun s1 s2 s3 _ _ ⟨rv, hf3, hf23, hm3, hf02, hm2, hp02⟩ => by
        have hf03 : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s3 :=
          ⟨le_trans hf02.1 hf23.1, fun a ha hna hneM =>
            (hf23.2 a (lt_of_lt_of_le ha hf02.1) hna hneM).trans
              (hf02.2 a ha (fun h => h) hneM)⟩
        exact ⟨rv, hf3, hf03, by omega,
          hPostSet s0 _ s3 (args s0) [rv] hf0.2.1 hf0.2.2.1 hf23 hp02⟩)
      (fun _ _ => by omega)
      (fun _ _ _ _ => by omega)) hext' hc' hrel' hlen' hpc' hp' hcont'
  exact (miniExecBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
    Pre1 (fun s0 s3 => Post23 s0 s0 s3)
    (fun s => argsTimeCost argEs + TimeCost (args s) + 7)
    (Pre := PreC) (Mid := Mid1)
    (B1 := fun _ => argsTimeCost argEs) (B2 := fun s => TimeCost (args s) + 7)
    (miniFrameOk_compileArgs env argEs [] vs cs)
    (fun s0 hp0 {code'} hext' off' ms' b' rem' hc' hrel' hlen' hpc' hmid1 hcont' => by
      have heq : args ms' = args s0 := (argsSafe_mono hmid1.2.1 argEs hp0.2.1).1
      dsimp only at heq ⊢
      rw [heq]
      exact h23 s0 hp0 hext' hc' hrel' hlen' hpc' hmid1 hcont')
    (fun _ ⟨hf0, ha0, _, hmm0⟩ => ⟨hf0, ha0, by omega⟩)
    (fun _ _ _ hm => hm)
    (fun _ _ _ _ _ h => h)
    (fun _ _ => by omega)
    (fun s0 s1 ⟨_, ha0, _, _⟩ ⟨_, hf01, _⟩ => by
      have heq := (argsSafe_mono hf01 argEs ha0).1
      dsimp only [args]
      rw [heq]; omega))
    hext hc hrel hlen hpc hp hcont

theorem miniFrameOk_ifExpr {lib bThen bElse : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    {Pre : MiniState → Prop} {Post : MiniState → MiniState → Prop}
    {BThen BElse : ℕ}
    (env : Fin K → ℕ) (condE : MiniExpr K) (vs cs : List ℕ)
    (hThenOk : MiniExecBlockOk lib bThen cfg dataBits witBits
      (fun s => ∃ s0, Pre s0 ∧ condE.eval cfg witBits s0.mem env = 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s0 s ∧
        s.mem.length ≤ s0.mem.length + condE.memCost)
      Post (fun _ => BThen))
    (hElseOk : MiniExecBlockOk lib bElse cfg dataBits witBits
      (fun s => ∃ s0, Pre s0 ∧ condE.eval cfg witBits s0.mem env ≠ 0 ∧
        MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s0 s ∧
        s.mem.length ≤ s0.mem.length + condE.memCost)
      Post (fun _ => BElse))
    (hPreSafe : ∀ s, Pre s → MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs ∧
      condE.safe cfg witBits s.mem env ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem)
    (hPostPc : ∀ s0 s1 p2, Post s0 s1 → Post s0 { s1 with pc := p2 })
    (hPostSafe : ∀ s0 s1, Post s0 s1 →
      cfg.minAddr ≤ s1.mem.length ∧ s1.mem.length + 4 ≤ cfg.maxMem) :
    MiniExecBlockOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse)) cfg dataBits witBits
      Pre (fun s0 s' => ∃ s1, MemFrame cfg.M (fun _ => False) s0 s1 ∧
        s1.mem.length ≤ s0.mem.length + condE.memCost ∧ Post s1 s')
      (fun _ => condE.timeCost + max BThen BElse + 2) := by
  let MidC : MiniState → MiniState → Prop := fun s0 sc =>
    MiniFrameOk cfg Mut dataBits witBits sc fp K env
      [condE.eval cfg witBits s0.mem env] vs cs ∧
    MemFrame cfg.M (fun _ => False) s0 sc ∧
    sc.mem.length ≤ s0.mem.length + condE.memCost
  let PreIf : MiniState → Prop := fun sc =>
    ∃ s0, Pre s0 ∧ MidC s0 sc
  let PostIf : MiniState → MiniState → Prop := fun sc s' =>
    ∃ s1, s1 = { (miniPop sc).2 with pc := s1.pc } ∧ Post s1 s'
  have hIf : MiniExecBlockOk lib (ifJzMini bThen bElse) cfg dataBits witBits
      PreIf PostIf (fun _ => max BThen BElse + 2) := by
    refine miniExecBlockOk_ifJz (Mut := frameMut Mut fp K)
      (Pre := PreIf) (Post := Post) (BThen := fun _ => BThen) (BElse := fun _ => BElse)
      (BIf := fun _ => max BThen BElse + 2) ?_ ?_ ?_ hPostPc hPostSafe
      (fun _ _ _ => by omega) (fun _ _ _ => by omega)
    · refine miniExecBlockOk_mono
        (fun s ⟨v, vs0, cs0, sc, ⟨s0, hp0, hfc, hf0c, hmc⟩, hokc, hv0, hs⟩ => ?_)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hThenOk
      have hpopC := miniMachineOk_pop hokc sc.pc
      have hpopF := miniMachineOk_pop hfc.1 s.pc
      have hvEq : v = condE.eval cfg witBits s0.mem env := hpopC.1.symm.trans hpopF.1
      have hsMem : s.mem = sc.mem := by rw [hs]; rfl
      have hsMemLen : s.mem.length = sc.mem.length := congrArg List.length hsMem
      have hf1 : MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs := by
        have hokS : MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s
            ([] ++ [fp] ++ vs) cs := by
          rw [hs]; exact hpopF.2.1
        refine ⟨hokS, hfc.2.1, ?_, ?_⟩
        · rw [hsMemLen]; exact hfc.2.2.1
        · intro j; rw [hsMem]; exact hfc.2.2.2 j
      have hf01 : MemFrame cfg.M (fun _ => False) s0 s := by
        have hPopF : MemFrame cfg.M (fun _ => False) sc s := by
          rw [hs]; exact hpopF.2.2.1
        exact memFrame_trans hf0c hPopF (fun _ _ h => h)
      exact ⟨s0, hp0, hvEq ▸ hv0, hf1, hf01, by rw [hsMemLen]; exact hmc⟩
    · refine miniExecBlockOk_mono
        (fun s ⟨v, vs0, cs0, sc, ⟨s0, hp0, hfc, hf0c, hmc⟩, hokc, hv0, hs⟩ => ?_)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hElseOk
      have hpopC := miniMachineOk_pop hokc sc.pc
      have hpopF := miniMachineOk_pop hfc.1 s.pc
      have hvEq : v = condE.eval cfg witBits s0.mem env := hpopC.1.symm.trans hpopF.1
      have hsMem : s.mem = sc.mem := by rw [hs]; rfl
      have hsMemLen : s.mem.length = sc.mem.length := congrArg List.length hsMem
      have hf1 : MiniFrameOk cfg Mut dataBits witBits s fp K env [] vs cs := by
        have hokS : MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s
            ([] ++ [fp] ++ vs) cs := by
          rw [hs]; exact hpopF.2.1
        refine ⟨hokS, hfc.2.1, ?_, ?_⟩
        · rw [hsMemLen]; exact hfc.2.2.1
        · intro j; rw [hsMem]; exact hfc.2.2.2 j
      have hf01 : MemFrame cfg.M (fun _ => False) s0 s := by
        have hPopF : MemFrame cfg.M (fun _ => False) sc s := by
          rw [hs]; exact hpopF.2.2.1
        exact memFrame_trans hf0c hPopF (fun _ _ h => h)
      exact ⟨s0, hp0, hvEq ▸ hv0, hf1, hf01, by rw [hsMemLen]; exact hmc⟩
    · intro sc ⟨s0, hp0, hfc, _, hmc⟩
      have hmm0 := (hPreSafe s0 hp0).2.2
      exact ⟨condE.eval cfg witBits s0.mem env, [fp] ++ vs, cs, hfc.1,
        by omega, lt_of_le_of_lt (by omega) cfg.hMaxW⟩
  intro code hext
  exact miniExecBlockOk_seq
    (Post1 := MidC) (Post2 := PostIf)
    (PostSeq := fun s0 s' => ∃ s1, MemFrame cfg.M (fun _ => False) s0 s1 ∧
      s1.mem.length ≤ s0.mem.length + condE.memCost ∧ Post s1 s')
    (B1 := fun _ => condE.timeCost) (B2 := fun _ => max BThen BElse + 2)
    (BSeq := fun _ => condE.timeCost + max BThen BElse + 2)
    (miniExecBlockOk_mono
      (Cost' := fun _ => condE.timeCost)
      (fun s hs => ⟨(hPreSafe s hs).1, (hPreSafe s hs).2.1, (hPreSafe s hs).2.2⟩)
      (fun _ _ _ h => h) (fun _ _ => le_refl _) (miniFrameOk_expr env condE [] vs cs))
    hIf
    (fun s0 sc hp0 hmid => ⟨s0, hp0, hmid⟩)
    (fun s0 sc s' hp0 hmid ⟨s1, hs1, hpost⟩ => by
      have hfSc1 : MemFrame cfg.M (fun _ => False) sc s1 := by
        rw [hs1]; exact memFrame_refl cfg.M (fun _ => False) sc
      exact ⟨s1, memFrame_trans hmid.2.1 hfSc1 (fun _ _ h => h),
        by rw [show s1.mem = sc.mem by rw [hs1]; rfl]; exact hmid.2.2, hpost⟩)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega) hext

theorem miniFrameOk_whileExpr {lib bodyBlk : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (Inv BodyPre Post : MiniState → Prop) (Var : MiniState → ℕ)
    (envOf : MiniState → Fin K → ℕ) (condE : MiniExpr K)
    (BBodyMax : ℕ) (vs cs : List ℕ)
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
      (fun s => (Var s + 1) * (condE.timeCost + BBodyMax + 2)) := by
  let CondPost : MiniState → MiniState → Prop := fun s sc =>
    Inv s ∧
    MiniFrameOk cfg Mut dataBits witBits sc fp K (envOf s)
      [condE.eval cfg witBits s.mem (envOf s)] vs cs ∧
    MemFrame cfg.M (fun _ => False) s sc ∧
    sc.mem.length ≤ s.mem.length + condE.memCost
  have hCondOk : MiniExecBlockOk lib (condE.compile 0) cfg dataBits witBits
      Inv CondPost (fun _ => condE.timeCost) := by
    intro code hext off ms b remFuel hc hrel hlen hpc hinv hcont
    have ⟨hf0, hs0, hmm0⟩ := hInvOk ms hinv
    exact (miniFrameOk_expr (envOf ms) condE [] vs cs)
      hext hc hrel hlen hpc ⟨hf0, hs0, hmm0⟩
      (fun sc hpc' hmid => hcont sc hpc' ⟨hinv, hmid⟩)
  have hCondOut : ∀ s sc, Inv s → CondPost s sc →
      ∃ v vs0 cs0, MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits sc (v :: vs0) cs0 ∧
        sc.mem.length + 4 ≤ cfg.maxMem ∧ sc.mem.length < 2 ^ cfg.W ∧
        (v = 0 → Post { (miniPop sc).2 with pc := sc.pc }) ∧
        (v ≠ 0 → BodyPre { (miniPop sc).2 with pc := sc.pc } ∧
          Var { (miniPop sc).2 with pc := sc.pc } ≤ Var s) := by
    intro s sc hinv ⟨_, hfc, hf0c, hmc⟩
    have ⟨_, _, hmm0⟩ := hInvOk s hinv
    let s1 := { (miniPop sc).2 with pc := sc.pc }
    have hpop := miniMachineOk_pop hfc.1 sc.pc
    have hf1 : MiniFrameOk cfg Mut dataBits witBits s1 fp K (envOf s) [] vs cs := by
      refine ⟨by simpa [s1, List.nil_append] using hpop.2.1, hfc.2.1, ?_, ?_⟩
      · simpa [s1, miniPop] using hfc.2.2.1
      · intro j; simpa [s1, miniPop] using hfc.2.2.2 j
    have hf01 : MemFrame cfg.M (fun _ => False) s s1 :=
      memFrame_trans hf0c (by simpa [s1] using hpop.2.2.1) (fun _ _ h => h)
    have hml1 : s1.mem.length ≤ s.mem.length + condE.memCost := by
      simpa [s1, miniPop] using hmc
    exact ⟨condE.eval cfg witBits s.mem (envOf s), [fp] ++ vs, cs, hfc.1,
      by omega, lt_of_le_of_lt (by omega) cfg.hMaxW,
      fun hz => hCondZero s s1 hinv hf01 hml1 hf1 hz,
      fun hnz => hCondNz s s1 hinv hf01 hml1 hf1 hnz⟩
  intro code hext
  exact miniExecBlockOk_while (Mut := frameMut Mut fp K)
    Inv BodyPre Post CondPost Var condE.timeCost BBodyMax
    hCondOk hBodyOk hCondOut hBodySafe hBodyPc hVarPc hInvPc hPostPc hBodyPos hext

theorem miniSubSpec_of_append {sub lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (PreMem : List ℕ → List ℕ → Prop)
    (PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop)
    (MemExtra TimeCost : List ℕ → ℕ)
    (hOk : ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk (lib ++ shiftMiniBlock lib.length (sub ++ [⟨.ret, 0⟩]))
        sub cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          PreMem s.mem args ∧ s.mem.length + MemExtra args + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + MemExtra args ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => TimeCost args)) :
    MiniSubSpec sub (lib ++ shiftMiniBlock lib.length (sub ++ [⟨.ret, 0⟩])) lib.length
      cfg dataBits witBits PreMem PostMem MemExtra TimeCost :=
  miniSubSpec_of_execBlockOk PreMem PostMem MemExtra TimeCost
    (by simp) miniRelocatesTo_append_right hOk

end Superlinear.ComputationBridge
