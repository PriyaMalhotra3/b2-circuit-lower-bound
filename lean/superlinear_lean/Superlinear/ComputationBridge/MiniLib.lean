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

public import Superlinear.ComputationBridge.MiniCEK
public import Superlinear.ComputationBridge.UniversalNPAndDiag

/-!
# Structured `MiniCEK` Bytecode Combinators and Arithmetic/Field/Circuit Subroutines

Provides relocatable local control-flow (`seqMini`, `ifJzMini`, `ifNzMini`, `whileMini`),
call-stack-safe subroutine linking (`CodeExtends`, `MiniSubOk`), stack/heap invariant
(`MiniStack`, `MiniMachineOk`), primitive specs for all 30 `MiniOp` instructions, and verified
subroutines for arithmetic, `F_{2^m}` / `F_Q` polynomial algebra, and flat `B_2` evaluation.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.MiniLib

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK

section Relocation

/-- Shift local `.jmp` and `.jz` targets by `off`; `.call` targets are absolute. -/
def shiftMiniLocal (off : ℕ) (ins : MiniInstr) : MiniInstr :=
  match ins.op with
  | .jmp => ⟨.jmp, off + ins.imm⟩
  | .jz => ⟨.jz, off + ins.imm⟩
  | _ => ins

@[simp]
theorem shiftMiniLocal_zero (ins : MiniInstr) : shiftMiniLocal 0 ins = ins := by
  rcases ins with ⟨op, imm⟩
  cases op <;> simp [shiftMiniLocal]

theorem shiftMiniLocal_add (a b : ℕ) (ins : MiniInstr) :
    shiftMiniLocal a (shiftMiniLocal b ins) = shiftMiniLocal (a + b) ins := by
  rcases ins with ⟨op, imm⟩
  cases op <;> simp [shiftMiniLocal, Nat.add_assoc]

/-- Shift every instruction in a `MiniInstr` block by `off`. -/
def shiftMiniBlock (off : ℕ) (blk : List MiniInstr) : List MiniInstr :=
  blk.map (shiftMiniLocal off)

@[simp]
theorem shiftMiniBlock_length (off : ℕ) (blk : List MiniInstr) :
    (shiftMiniBlock off blk).length = blk.length := by
  simp [shiftMiniBlock]

@[simp]
theorem shiftMiniBlock_zero (blk : List MiniInstr) : shiftMiniBlock 0 blk = blk := by
  induction blk with
  | nil => rfl
  | cons x xs ih =>
    simp only [shiftMiniBlock, List.map_cons, shiftMiniLocal_zero] at ih ⊢
    exact congrArg (x :: ·) ih

/-- Sequential composition of two 0-based `MiniInstr` blocks. -/
def seqMini (b1 b2 : List MiniInstr) : List MiniInstr :=
  b1 ++ shiftMiniBlock b1.length b2

@[simp]
theorem seqMini_length (b1 b2 : List MiniInstr) :
    (seqMini b1 b2).length = b1.length + b2.length := by
  simp [seqMini, shiftMiniBlock]

/-- Conditional block: pops `v`; if `v = 0` run `bThen`, else run `bElse`. -/
def ifJzMini (bThen bElse : List MiniInstr) : List MiniInstr :=
  let thenOff := 2 + bElse.length
  let exitOff := thenOff + bThen.length
  [⟨.jz, thenOff⟩] ++ shiftMiniBlock 1 bElse ++ [⟨.jmp, exitOff⟩] ++
    shiftMiniBlock thenOff bThen

@[simp]
theorem ifJzMini_length (bThen bElse : List MiniInstr) :
    (ifJzMini bThen bElse).length = 2 + bElse.length + bThen.length := by
  simp [ifJzMini, shiftMiniBlock]; omega

/-- Conditional block: pops `v`; if `v ≠ 0` run `bThen`, else run `bElse`. -/
def ifNzMini (bThen bElse : List MiniInstr) : List MiniInstr :=
  ifJzMini bElse bThen

@[simp]
theorem ifNzMini_length (bThen bElse : List MiniInstr) :
    (ifNzMini bThen bElse).length = 2 + bThen.length + bElse.length := by
  simp [ifNzMini]

/-- Loop block: run `condBlk` (pushes flag); while `flag ≠ 0`, run `bodyBlk` and repeat. -/
def whileMini (condBlk bodyBlk : List MiniInstr) : List MiniInstr :=
  let bodyOff := condBlk.length + 1
  let exitOff := bodyOff + bodyBlk.length + 1
  condBlk ++ [⟨.jz, exitOff⟩] ++ shiftMiniBlock bodyOff bodyBlk ++ [⟨.jmp, 0⟩]

@[simp]
theorem whileMini_length (condBlk bodyBlk : List MiniInstr) :
    (whileMini condBlk bodyBlk).length = condBlk.length + bodyBlk.length + 2 := by
  simp [whileMini, shiftMiniBlock]; omega

/-- Relocation predicate for a `MiniInstr` block inside `code` at `off`. -/
def MiniRelocatesTo (blk code : List MiniInstr) (off : ℕ) : Prop :=
  off + blk.length ≤ code.length ∧
  ∀ i (hi : i < blk.length), code[off + i]? = some (shiftMiniLocal off (blk[i]'hi))

/-- Prefix extension of a linked bytecode program `lib` inside a larger `code`. -/
def CodeExtends (lib code : List MiniInstr) : Prop :=
  lib.length ≤ code.length ∧ ∀ i (hi : i < lib.length), code[i]? = some (lib[i]'hi)

theorem codeExtends_refl (code : List MiniInstr) : CodeExtends code code :=
  ⟨le_refl _, fun _ hi => List.getElem?_eq_getElem hi⟩

theorem codeExtends_trans {a b c : List MiniInstr} (hab : CodeExtends a b)
    (hbc : CodeExtends b c) : CodeExtends a c :=
  ⟨le_trans hab.1 hbc.1, fun i hi => by
    have hlt := lt_of_lt_of_le hi hab.1
    rw [hbc.2 i hlt, ← List.getElem?_eq_getElem hlt, hab.2 i hi]⟩

theorem codeExtends_append_left (a b : List MiniInstr) : CodeExtends a (a ++ b) :=
  ⟨by simp, fun i hi => by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]⟩

theorem miniRelocatesTo_of_codeExtends {blk lib code : List MiniInstr} {off : ℕ}
    (hrel : MiniRelocatesTo blk lib off) (hext : CodeExtends lib code) :
    MiniRelocatesTo blk code off :=
  ⟨le_trans hrel.1 hext.1, fun i hi => by
    have hlt : off + i < lib.length := by have := hrel.1; omega
    rw [hext.2 (off + i) hlt, ← List.getElem?_eq_getElem hlt, hrel.2 i hi]⟩

theorem miniRelocatesTo_append_right {lib blk : List MiniInstr} :
    MiniRelocatesTo blk (lib ++ shiftMiniBlock lib.length blk) lib.length := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.getElem?_append_right (by omega), show lib.length + i - lib.length = i by omega,
    List.getElem?_eq_getElem (by simp; omega)]
  simp [shiftMiniBlock]

theorem miniRelocatesTo_get {blk code : List MiniInstr} {off i : ℕ}
    (hrel : MiniRelocatesTo blk code off) (hi : i < blk.length) :
    code[off + i]? = some (shiftMiniLocal off (blk[i]'hi)) :=
  hrel.2 i hi

theorem miniRelocatesTo_seq_left {b1 b2 code : List MiniInstr} {off : ℕ}
    (h : MiniRelocatesTo (seqMini b1 b2) code off) : MiniRelocatesTo b1 code off := by
  refine ⟨by have := h.1; simp only [seqMini_length] at this; omega, fun i hi => ?_⟩
  have hi' : i < (seqMini b1 b2).length := by simp only [seqMini_length]; omega
  have hget := h.2 i hi'
  simpa only [seqMini, List.getElem_append_left hi] using hget

theorem miniRelocatesTo_seq_right {b1 b2 code : List MiniInstr} {off : ℕ}
    (h : MiniRelocatesTo (seqMini b1 b2) code off) :
    MiniRelocatesTo b2 code (off + b1.length) := by
  refine ⟨by have := h.1; simp only [seqMini_length] at this; omega, fun i hi => ?_⟩
  have hi' : b1.length + i < (seqMini b1 b2).length := by simp only [seqMini_length]; omega
  have hget := h.2 (b1.length + i) hi'
  have heq : (seqMini b1 b2)[b1.length + i]'hi' = shiftMiniLocal b1.length (b2[i]'hi) := by
    simp [seqMini, shiftMiniBlock]
  rw [heq, shiftMiniLocal_add] at hget
  simpa only [Nat.add_assoc] using hget

theorem miniRelocatesTo_ifJz_else {bThen bElse code : List MiniInstr} {off : ℕ}
    (h : MiniRelocatesTo (ifJzMini bThen bElse) code off) :
    MiniRelocatesTo bElse code (off + 1) := by
  refine ⟨by have := h.1; simp only [ifJzMini_length] at this; omega, fun i hi => ?_⟩
  have hi' : 1 + i < (ifJzMini bThen bElse).length := by simp only [ifJzMini_length]; omega
  have hget := h.2 (1 + i) hi'
  have hgetOpt : (ifJzMini bThen bElse)[1 + i]? = some (shiftMiniLocal 1 (bElse[i]'hi)) := by
    simp only [ifJzMini, List.append_assoc, List.cons_append, List.nil_append,
      show 1 + i = i + 1 by omega, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp [shiftMiniBlock]; omega)]
    simp [shiftMiniBlock, hi]
  have heq : (ifJzMini bThen bElse)[1 + i]'hi' = shiftMiniLocal 1 (bElse[i]'hi) :=
    Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hgetOpt)
  rw [heq, shiftMiniLocal_add] at hget
  simpa only [Nat.add_assoc] using hget

theorem miniRelocatesTo_ifJz_then {bThen bElse code : List MiniInstr} {off : ℕ}
    (h : MiniRelocatesTo (ifJzMini bThen bElse) code off) :
    MiniRelocatesTo bThen code (off + (2 + bElse.length)) := by
  refine ⟨by have := h.1; simp only [ifJzMini_length] at this; omega, fun i hi => ?_⟩
  have hi' : 2 + bElse.length + i < (ifJzMini bThen bElse).length := by
    simp only [ifJzMini_length]; omega
  have hget := h.2 (2 + bElse.length + i) hi'
  have hgetOpt : (ifJzMini bThen bElse)[2 + bElse.length + i]? =
      some (shiftMiniLocal (2 + bElse.length) (bThen[i]'hi)) := by
    simp only [ifJzMini, List.append_assoc, List.cons_append, List.nil_append]
    rw [show 2 + bElse.length + i = (1 + bElse.length + i) + 1 by omega,
      List.getElem?_cons_succ]
    have hp1 : (shiftMiniBlock 1 bElse).length = bElse.length := by simp
    rw [List.getElem?_append_right (by omega), hp1,
      show 1 + bElse.length + i - bElse.length = i + 1 by omega, List.getElem?_cons_succ]
    simp [shiftMiniBlock, hi]
  have heq : (ifJzMini bThen bElse)[2 + bElse.length + i]'hi' =
      shiftMiniLocal (2 + bElse.length) (bThen[i]'hi) :=
    Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hgetOpt)
  rw [heq, shiftMiniLocal_add] at hget
  simpa only [Nat.add_assoc] using hget

theorem miniRelocatesTo_while_cond {condBlk bodyBlk code : List MiniInstr} {off : ℕ}
    (h : MiniRelocatesTo (whileMini condBlk bodyBlk) code off) :
    MiniRelocatesTo condBlk code off := by
  refine ⟨by have := h.1; simp only [whileMini_length] at this; omega, fun i hi => ?_⟩
  have hi' : i < (whileMini condBlk bodyBlk).length := by simp only [whileMini_length]; omega
  have hget := h.2 i hi'
  have heq : (whileMini condBlk bodyBlk)[i]'hi' = condBlk[i]'hi := by
    simp only [whileMini, List.append_assoc]
    exact List.getElem_append_left hi
  rwa [heq] at hget

theorem miniRelocatesTo_while_body {condBlk bodyBlk code : List MiniInstr} {off : ℕ}
    (h : MiniRelocatesTo (whileMini condBlk bodyBlk) code off) :
    MiniRelocatesTo bodyBlk code (off + (condBlk.length + 1)) := by
  refine ⟨by have := h.1; simp only [whileMini_length] at this; omega, fun i hi => ?_⟩
  have hi' : condBlk.length + 1 + i < (whileMini condBlk bodyBlk).length := by
    simp only [whileMini_length]; omega
  have hget := h.2 (condBlk.length + 1 + i) hi'
  have hgetOpt : (whileMini condBlk bodyBlk)[condBlk.length + 1 + i]? =
      some (shiftMiniLocal (condBlk.length + 1) (bodyBlk[i]'hi)) := by
    simp only [whileMini, List.append_assoc]
    rw [List.getElem?_append_right (by omega),
      show condBlk.length + 1 + i - condBlk.length = i + 1 by omega,
      List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [shiftMiniBlock]; omega)]
    simp [shiftMiniBlock, hi]
  have heq : (whileMini condBlk bodyBlk)[condBlk.length + 1 + i]'hi' =
      shiftMiniLocal (condBlk.length + 1) (bodyBlk[i]'hi) :=
    Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hgetOpt)
  rw [heq, shiftMiniLocal_add] at hget
  simpa only [Nat.add_assoc] using hget

end Relocation

section ExecutionFramework

/-- Exact safe termination predicate on `MiniState`. -/
def MiniHaltsWith (W maxMem M wLen : ℕ) (code : List MiniInstr) (ms : MiniState)
    (b : Bool) (fuel : ℕ) : Prop :=
  MiniExecSafe W maxMem M wLen code fuel ms ∧ execMiniExact M wLen code fuel ms = some b

theorem miniHaltsWith_mono {W maxMem M wLen : ℕ} {code : List MiniInstr} {ms : MiniState}
    {b : Bool} {f1 f2 : ℕ} (hle : f1 ≤ f2)
    (h : MiniHaltsWith W maxMem M wLen code ms b f1) :
    MiniHaltsWith W maxMem M wLen code ms b f2 := by
  induction f1 generalizing f2 ms with
  | zero =>
    rcases h with ⟨_, hex⟩
    simp [execMiniExact] at hex
  | succ f' ih =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0) with ⟨f2', rfl⟩
    rcases h with ⟨⟨hsafe, hnext⟩, hex⟩
    unfold execMiniExact at hex
    cases hstep : stepMini M wLen code ms with
    | inl b' =>
      rw [hstep] at hex
      simp only [Option.some.injEq] at hex
      subst hex
      refine ⟨⟨hsafe, ?_⟩, ?_⟩
      · rw [hstep]; trivial
      · unfold execMiniExact; rw [hstep]
    | inr ms' =>
      rw [hstep] at hnext hex
      dsimp only at hnext hex
      refine ⟨⟨hsafe, ?_⟩, ?_⟩
      · rw [hstep]; exact (ih (by omega) ⟨hnext, hex⟩).1
      · unfold execMiniExact; rw [hstep]; exact (ih (by omega) ⟨hnext, hex⟩).2

theorem miniHaltsWith_step {W maxMem M wLen : ℕ} {code : List MiniInstr} {ms ms' : MiniState}
    {b : Bool} {fuel : ℕ} (hsafe : MiniStepSafe W maxMem M wLen code ms)
    (hstep : stepMini M wLen code ms = Sum.inr ms')
    (hrest : MiniHaltsWith W maxMem M wLen code ms' b fuel) :
    MiniHaltsWith W maxMem M wLen code ms b (fuel + 1) := by
  refine ⟨⟨hsafe, ?_⟩, ?_⟩
  · rw [hstep]; exact hrest.1
  · unfold execMiniExact; rw [hstep]; exact hrest.2

/-- Cons-list stack predicate with mutable-address disjointness. -/
inductive MiniStack (mem : List ℕ) (minAddr : ℕ) (Mut : ℕ → Prop) : ℕ → List ℕ → Prop
  | nil : MiniStack mem minAddr Mut 0 []
  | cons {p v spNext : ℕ} {vs : List ℕ} (hMin : minAddr ≤ p) (hLt : p + 1 < mem.length)
      (hNM0 : ¬ Mut p) (hNM1 : ¬ Mut (p + 1))
      (hv : mem[p]'(by omega) = v) (hNext : mem[p + 1]'hLt = spNext)
      (hTail : MiniStack mem minAddr Mut spNext vs) :
      MiniStack mem minAddr Mut p (v :: vs)

theorem miniStack_head_props {mem : List ℕ} {minAddr : ℕ} {Mut : ℕ → Prop} {p v : ℕ}
    {vs : List ℕ} (hMinPos : 1 ≤ minAddr) (hs : MiniStack mem minAddr Mut p (v :: vs)) :
    p ≠ 0 ∧ p + 1 < mem.length ∧ mem.getD p 0 = v := by
  cases hs with
  | cons hMin hLt _ _ hv _ _ =>
    refine ⟨by omega, hLt, ?_⟩
    simp only [List.getD, List.getElem?_eq_getElem (by omega : p < mem.length),
      Option.getD_some, hv]

theorem miniStack_pop {mem : List ℕ} {minAddr : ℕ} {Mut : ℕ → Prop} {p v : ℕ} {vs : List ℕ}
    (hMinPos : 1 ≤ minAddr) (hs : MiniStack mem minAddr Mut p (v :: vs)) :
    ∃ spNext, mem.getD p 0 = v ∧ mem.getD (p + 1) 0 = spNext ∧ p ≠ 0 ∧ p + 1 < mem.length ∧
      MiniStack mem minAddr Mut spNext vs := by
  cases hs with
  | cons hMin hLt _ _ hv hNext hTail =>
    refine ⟨_, ?_, ?_, by omega, hLt, hTail⟩
    · simp only [List.getD, List.getElem?_eq_getElem (by omega : p < mem.length),
        Option.getD_some, hv]
    · simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some, hNext]

theorem miniStack_walk {mem : List ℕ} {minAddr : ℕ} {Mut : ℕ → Prop} {p : ℕ} {vs : List ℕ}
    (hMinPos : 1 ≤ minAddr) (hs : MiniStack mem minAddr Mut p vs) (k : ℕ) :
    (∀ j ≤ k, walkStackPtr mem p j = 0 ∨ walkStackPtr mem p j + 1 < mem.length) ∧
    (walkStackPtr mem p k = 0 ∨ walkStackPtr mem p k < mem.length) ∧
    (let cur := walkStackPtr mem p k
     (if cur = 0 then 0 else mem.getD cur 0) = vs.getD k 0) := by
  induction k generalizing p vs with
  | zero =>
    cases hs with
    | nil =>
      refine ⟨fun j hj => ?_, Or.inl rfl, by simp [walkStackPtr]⟩
      obtain rfl : j = 0 := by omega
      exact Or.inl rfl
    | cons hMin hLt _ _ hv _ _ =>
      have hp0 : p ≠ 0 := by omega
      refine ⟨fun j hj => ?_, Or.inr (by simp [walkStackPtr]; omega), ?_⟩
      · obtain rfl : j = 0 := by omega
        exact Or.inr (by simpa [walkStackPtr] using hLt)
      · simp [walkStackPtr, hp0, List.getD, List.getElem?_eq_getElem (by omega : p < mem.length),
          hv]
  | succ k ih =>
    cases hs with
    | nil =>
      refine ⟨fun j _ => by cases j <;> simp [walkStackPtr], Or.inl rfl,
        by simp [walkStackPtr]⟩
    | cons hMin hLt _ _ _ hNext hTail =>
      have hp0 : p ≠ 0 := by omega
      have ih' := ih hTail
      have hNextD : mem.getD (p + 1) 0 = mem[p + 1]'hLt := by simp [List.getD, hLt]
      rw [hNext] at hNextD
      refine ⟨fun j hj => ?_, ?_, ?_⟩
      · cases j with
        | zero => exact Or.inr hLt
        | succ j' =>
          simp only [walkStackPtr, hp0, ↓reduceIte, hNextD]
          exact ih'.1 j' (by omega)
      · simp only [walkStackPtr, hp0, ↓reduceIte, hNextD]
        exact ih'.2.1
      · simp only [walkStackPtr, hp0, ↓reduceIte, hNextD]
        simpa [List.getD] using ih'.2.2

theorem miniStack_mono_mem {mem1 mem2 : List ℕ} {minAddr : ℕ} {Mut1 Mut2 : ℕ → Prop}
    {p : ℕ} {vs : List ℕ} (hLen : mem1.length ≤ mem2.length)
    (hPres : ∀ a (ha : a < mem1.length), minAddr ≤ a → ¬ Mut1 a →
      ¬ Mut2 a ∧ mem2[a]'(lt_of_lt_of_le ha hLen) = mem1[a]'ha)
    (hs : MiniStack mem1 minAddr Mut1 p vs) : MiniStack mem2 minAddr Mut2 p vs := by
  induction hs with
  | nil => exact .nil
  | cons hMin hLt hNM0 hNM1 hv hNext _ ih =>
    have h0 := hPres _ (by omega) hMin hNM0
    have h1 := hPres _ hLt (by omega) hNM1
    exact .cons hMin (lt_of_lt_of_le hLt hLen) h0.1 h1.1 (h0.2.trans hv) (h1.2.trans hNext) ih

theorem miniStack_set_mut {mem : List ℕ} {minAddr : ℕ} {Mut : ℕ → Prop} {p : ℕ} {vs : List ℕ}
    {addr val : ℕ} (hMut : addr < minAddr ∨ Mut addr)
    (hs : MiniStack mem minAddr Mut p vs) : MiniStack (mem.set addr val) minAddr Mut p vs := by
  refine miniStack_mono_mem (by simp) (fun a ha2 ha1 hnm => ⟨hnm, ?_⟩) hs
  have hne : a ≠ addr := by
    rcases hMut with h | h
    · omega
    · intro heq; subst heq; exact hnm h
  rw [List.getElem_set_ne hne.symm]

theorem miniStack_append_setM {mem extra : List ℕ} {minAddr M v : ℕ} {Mut : ℕ → Prop}
    {p : ℕ} {vs : List ℕ} (hM : M < minAddr) (hs : MiniStack mem minAddr Mut p vs) :
    MiniStack ((mem ++ extra).set M v) minAddr Mut p vs := by
  refine miniStack_mono_mem (by simp) (fun a ha2 _ hnm => ⟨hnm, ?_⟩) hs
  rw [List.getElem_set_ne (by omega), List.getElem_append_left ha2]

/-- Static execution configuration for `MiniMachineOk`. -/
structure MiniCfg where
  W : ℕ
  maxMem : ℕ
  M : ℕ
  wLen : ℕ
  codeLen : ℕ
  hW5 : 5 ≤ W
  hM4 : 4 ≤ M
  hMW : M < 2 ^ W
  hWLW : wLen < 2 ^ W
  hMaxW : maxMem < 2 ^ W
  hCLW : codeLen + 1 < 2 ^ W

def MiniCfg.minAddr (cfg : MiniCfg) : ℕ :=
  cfg.M + 2 + 2 * cfg.codeLen + cfg.wLen

theorem MiniCfg.minAddr_ge (cfg : MiniCfg) : cfg.M + 2 ≤ cfg.minAddr := by
  dsimp only [MiniCfg.minAddr]; omega

theorem MiniCfg.one_le_minAddr (cfg : MiniCfg) : 1 ≤ cfg.minAddr := by
  have := cfg.minAddr_ge; omega

/-- Full invariant for safe compositional execution in `MiniLib`. -/
structure MiniMachineOk (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (s : MiniState) (vs cs : List ℕ) : Prop where
  hLen : cfg.minAddr ≤ s.mem.length
  hMemLt : ∀ x ∈ s.mem, x < 2 ^ cfg.W
  hData : ∀ j, j < cfg.M → s.mem[j]? = some (if dataBits j then 1 else 0)
  hWit : ∀ idx, idx < cfg.wLen →
    s.mem[cfg.M + 2 + 2 * cfg.codeLen + idx]? = some (if witBits idx then 1 else 0)
  hStack : MiniStack s.mem cfg.minAddr Mut s.sp vs
  hCStack : MiniStack s.mem cfg.minAddr Mut s.csp cs
  hMutBound : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < s.mem.length

theorem miniStack_vals_lt {mem : List ℕ} {minAddr W : ℕ} {Mut : ℕ → Prop} {p : ℕ}
    {vs : List ℕ} (hMemLt : ∀ x ∈ mem, x < 2 ^ W)
    (hs : MiniStack mem minAddr Mut p vs) : ∀ v ∈ vs, v < 2 ^ W := by
  induction hs with
  | nil => simp
  | cons _ hLt _ _ hv _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hv ▸ hMemLt _ (List.getElem_mem (by omega))
    · exact ih _ hx'

/-- Preservation of read-only memory (`a < s0.mem.length`, `¬ Mut a`, `a ≠ M`). -/
def MemFrame (M : ℕ) (Mut : ℕ → Prop) (s0 s1 : MiniState) : Prop :=
  s0.mem.length ≤ s1.mem.length ∧
  ∀ a, a < s0.mem.length → ¬ Mut a → a ≠ M → s1.mem[a]? = s0.mem[a]?

theorem memFrame_refl (M : ℕ) (Mut : ℕ → Prop) (s : MiniState) : MemFrame M Mut s s :=
  ⟨le_refl _, fun _ _ _ _ => rfl⟩

theorem memFrame_trans {M : ℕ} {Mut1 Mut2 : ℕ → Prop} {s0 s1 s2 : MiniState}
    (h12 : MemFrame M Mut1 s0 s1) (h23 : MemFrame M Mut2 s1 s2)
    (hSub : ∀ a, a < s0.mem.length → Mut2 a → Mut1 a) :
    MemFrame M Mut1 s0 s2 :=
  ⟨le_trans h12.1 h23.1, fun a ha hnm hne => by
    have hlt1 : a < s1.mem.length := lt_of_lt_of_le ha h12.1
    have hnm2 : ¬ Mut2 a := fun hm2 => hnm (hSub a ha hm2)
    rw [h23.2 a hlt1 hnm2 hne, h12.2 a ha hnm hne]⟩

/-- Fixed-code execution spec for a relocatable `MiniInstr` block. -/
def MiniBlockOkFor (code blk : List MiniInstr) (cfg : MiniCfg)
    (_dataBits _witBits : ℕ → Bool)
    (Pre : MiniState → Prop) (Post : MiniState → MiniState → Prop) (Cost : MiniState → ℕ) : Prop :=
  ∀ {off : ℕ} {ms : MiniState} {b : Bool} {remFuel : ℕ},
    code.length = cfg.codeLen →
    MiniRelocatesTo blk code off →
    off + blk.length + 1 ≤ cfg.codeLen →
    ms.pc = off →
    Pre ms →
    (∀ ms', ms'.pc = off + blk.length → Post ms ms' →
      MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms' b remFuel) →
    MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms b (Cost ms + remFuel)

/-- Execution spec for a relocatable `MiniInstr` block. -/
def MiniBlockOk (blk : List MiniInstr) (cfg : MiniCfg) (_dataBits _witBits : ℕ → Bool)
    (Pre : MiniState → Prop) (Post : MiniState → MiniState → Prop) (Cost : MiniState → ℕ) : Prop :=
  ∀ {code : List MiniInstr}, MiniBlockOkFor code blk cfg _dataBits _witBits Pre Post Cost

theorem miniBlockOkFor_mono {code blk : List MiniInstr} {cfg : MiniCfg}
    {_dataBits _witBits : ℕ → Bool}
    {Pre Pre' : MiniState → Prop} {Post Post' : MiniState → MiniState → Prop}
    {Cost Cost' : MiniState → ℕ}
    (hPre : ∀ s, Pre' s → Pre s)
    (hPost : ∀ s s', Pre' s → Post s s' → Post' s s')
    (hCost : ∀ s, Pre' s → Cost s ≤ Cost' s)
    (hOk : MiniBlockOkFor code blk cfg _dataBits _witBits Pre Post Cost) :
    MiniBlockOkFor code blk cfg _dataBits _witBits Pre' Post' Cost' := by
  intro off ms b remFuel hc hrel hlen hpc hpre' hcont
  have hw := hOk hc hrel hlen hpc (hPre ms hpre')
    (fun ms' hpc' hp => hcont ms' hpc' (hPost ms ms' hpre' hp))
  exact miniHaltsWith_mono (Nat.add_le_add_right (hCost ms hpre') remFuel) hw

theorem miniBlockOk_mono {blk : List MiniInstr} {cfg : MiniCfg} {_dataBits _witBits : ℕ → Bool}
    {Pre Pre' : MiniState → Prop} {Post Post' : MiniState → MiniState → Prop}
    {Cost Cost' : MiniState → ℕ}
    (hPre : ∀ s, Pre' s → Pre s)
    (hPost : ∀ s s', Pre' s → Post s s' → Post' s s')
    (hCost : ∀ s, Pre' s → Cost s ≤ Cost' s)
    (hOk : MiniBlockOk blk cfg _dataBits _witBits Pre Post Cost) :
    MiniBlockOk blk cfg _dataBits _witBits Pre' Post' Cost' :=
  fun {_code} => miniBlockOkFor_mono (_dataBits := _dataBits) (_witBits := _witBits)
    hPre hPost hCost hOk

theorem miniBlockOkFor_nop {code : List MiniInstr} {cfg : MiniCfg}
    {_dataBits _witBits : ℕ → Bool} :
    MiniBlockOkFor code [] cfg _dataBits _witBits (fun _ => True)
      (fun s s' => s' = s) (fun _ => 0) := by
  intro off ms b remFuel _ _ _ hpc _ hcont
  simpa using hcont ms (by simpa using hpc) rfl

theorem miniBlockOk_nop {cfg : MiniCfg} {_dataBits _witBits : ℕ → Bool} :
    MiniBlockOk [] cfg _dataBits _witBits (fun _ => True)
      (fun s s' => s' = s) (fun _ => 0) :=
  fun {_code} => miniBlockOkFor_nop (_dataBits := _dataBits) (_witBits := _witBits)

theorem miniBlockOkFor_seq {code b1 b2 : List MiniInstr} {cfg : MiniCfg}
    {_dataBits _witBits : ℕ → Bool}
    {Pre1 Pre2 : MiniState → Prop} {Post1 Post2 PostSeq : MiniState → MiniState → Prop}
    {B1 B2 BSeq : MiniState → ℕ}
    (h1 : MiniBlockOkFor code b1 cfg _dataBits _witBits Pre1 Post1 B1)
    (h2 : MiniBlockOkFor code b2 cfg _dataBits _witBits Pre2 Post2 B2)
    (hMid : ∀ s s1, Pre1 s → Post1 s s1 → Pre2 s1)
    (hPost : ∀ s s1 s2, Pre1 s → Post1 s s1 → Post2 s1 s2 → PostSeq s s2)
    (hB1 : ∀ s, Pre1 s → B1 s ≤ BSeq s)
    (hBound : ∀ s s1, Pre1 s → Post1 s s1 → B1 s + B2 s1 ≤ BSeq s) :
    MiniBlockOkFor code (seqMini b1 b2) cfg _dataBits _witBits Pre1 PostSeq BSeq := by
  intro off ms b remFuel hc hrel hlen hpc hpre1 hcont
  have hrel1 := miniRelocatesTo_seq_left hrel
  have hrel2 := miniRelocatesTo_seq_right hrel
  have hlen1 : off + b1.length + 1 ≤ cfg.codeLen := by
    simp only [seqMini_length] at hlen; omega
  have hlen2 : off + b1.length + b2.length + 1 ≤ cfg.codeLen := by
    simp only [seqMini_length] at hlen; omega
  have hle1 := hB1 ms hpre1
  have hw1 := h1 hc hrel1 hlen1 hpc hpre1 (fun s1 hpc1 hp1 => by
    have hpre2 := hMid ms s1 hpre1 hp1
    have hw2 := h2 hc hrel2 hlen2 hpc1 hpre2 (fun s2 hpc2 hp2 =>
      hcont s2 (by simpa only [seqMini_length, Nat.add_assoc] using hpc2)
        (hPost ms s1 s2 hpre1 hp1 hp2))
    have hle := hBound ms s1 hpre1 hp1
    exact miniHaltsWith_mono (by omega : B2 s1 + remFuel ≤ BSeq ms - B1 ms + remFuel) hw2)
  exact miniHaltsWith_mono (by omega) hw1

theorem miniBlockOk_seq {b1 b2 : List MiniInstr} {cfg : MiniCfg} {_dataBits _witBits : ℕ → Bool}
    {Pre1 Pre2 : MiniState → Prop} {Post1 Post2 PostSeq : MiniState → MiniState → Prop}
    {B1 B2 BSeq : MiniState → ℕ}
    (h1 : MiniBlockOk b1 cfg _dataBits _witBits Pre1 Post1 B1)
    (h2 : MiniBlockOk b2 cfg _dataBits _witBits Pre2 Post2 B2)
    (hMid : ∀ s s1, Pre1 s → Post1 s s1 → Pre2 s1)
    (hPost : ∀ s s1 s2, Pre1 s → Post1 s s1 → Post2 s1 s2 → PostSeq s s2)
    (hB1 : ∀ s, Pre1 s → B1 s ≤ BSeq s)
    (hBound : ∀ s s1, Pre1 s → Post1 s s1 → B1 s + B2 s1 ≤ BSeq s) :
    MiniBlockOk (seqMini b1 b2) cfg _dataBits _witBits Pre1 PostSeq BSeq :=
  fun {_code} => miniBlockOkFor_seq (_dataBits := _dataBits) (_witBits := _witBits)
    h1 h2 hMid hPost hB1 hBound

theorem miniBlockOk_seqWith {b1 b2 : List MiniInstr} {cfg : MiniCfg}
    {_dataBits _witBits : ℕ → Bool}
    (Pre1 : MiniState → Prop) (PostSeq : MiniState → MiniState → Prop) (BSeq : MiniState → ℕ)
    {Pre1' Pre2 : MiniState → Prop} {Post1 Post2 : MiniState → MiniState → Prop}
    {B1 B2 : MiniState → ℕ}
    (h1 : MiniBlockOk b1 cfg _dataBits _witBits Pre1' Post1 B1)
    (h2 : MiniBlockOk b2 cfg _dataBits _witBits Pre2 Post2 B2)
    (hPre : ∀ s, Pre1 s → Pre1' s)
    (hMid : ∀ s s1, Pre1 s → Post1 s s1 → Pre2 s1)
    (hPost : ∀ s s1 s2, Pre1 s → Post1 s s1 → Post2 s1 s2 → PostSeq s s2)
    (hB1 : ∀ s, Pre1 s → B1 s ≤ BSeq s)
    (hBound : ∀ s s1, Pre1 s → Post1 s s1 → B1 s + B2 s1 ≤ BSeq s) :
    MiniBlockOk (seqMini b1 b2) cfg _dataBits _witBits Pre1 PostSeq BSeq :=
  miniBlockOk_seq (_dataBits := _dataBits) (_witBits := _witBits)
    (miniBlockOk_mono (_dataBits := _dataBits) (_witBits := _witBits)
      hPre (fun _ _ _ h => h) (fun _ _ => le_refl _) h1)
    h2 hMid hPost hB1 hBound

theorem miniBlockOkFor_ifJz {code bThen bElse : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop}
    {Pre : MiniState → Prop} {Post : MiniState → MiniState → Prop}
    {BThen BElse BIf : MiniState → ℕ}
    (hThenOk : MiniBlockOkFor code bThen cfg dataBits witBits
      (fun s => ∃ v vs cs s0, Pre s0 ∧ MiniMachineOk cfg Mut dataBits witBits s0 (v :: vs) cs ∧
        v = 0 ∧ s = { (miniPop s0).2 with pc := s.pc }) Post BThen)
    (hElseOk : MiniBlockOkFor code bElse cfg dataBits witBits
      (fun s => ∃ v vs cs s0, Pre s0 ∧ MiniMachineOk cfg Mut dataBits witBits s0 (v :: vs) cs ∧
        v ≠ 0 ∧ s = { (miniPop s0).2 with pc := s.pc }) Post BElse)
    (hPrePop : ∀ s, Pre s → ∃ v vs cs, MiniMachineOk cfg Mut dataBits witBits s (v :: vs) cs ∧
      s.mem.length + 4 ≤ cfg.maxMem ∧ s.mem.length < 2 ^ cfg.W)
    (hPostPc : ∀ s0 s1 p2, Post s0 s1 → Post s0 { s1 with pc := p2 })
    (hPostSafe : ∀ s0 s1, Post s0 s1 → cfg.minAddr ≤ s1.mem.length ∧ s1.mem.length + 4 ≤ cfg.maxMem)
    (hBThen : ∀ s s', Pre s → BThen s' + 1 ≤ BIf s)
    (hBElse : ∀ s s', Pre s → BElse s' + 2 ≤ BIf s) :
    MiniBlockOkFor code (ifJzMini bThen bElse) cfg dataBits witBits Pre
      (fun s0 s' => ∃ s1, s1 = { (miniPop s0).2 with pc := s1.pc } ∧ Post s1 s') BIf := by
  intro off ms b remFuel hc hrel hlen hpc hpre hcont
  obtain ⟨v, vs, cs, hok, hmm4, hlenW⟩ := hPrePop ms hpre
  have hmemGe : cfg.minAddr ≤ ms.mem.length := hok.hLen
  have hMinGe : cfg.M + 2 + 2 * cfg.codeLen + cfg.wLen ≤ ms.mem.length := hmemGe
  obtain ⟨spNext, hvD, hnextD, hsp0, hsp1, hTail⟩ :=
    miniStack_pop cfg.one_le_minAddr hok.hStack
  have hi0 : code[off]? = some ⟨.jz, off + (2 + bElse.length)⟩ := by
    have := miniRelocatesTo_get hrel (i := 0) (by simp [ifJzMini])
    simpa [ifJzMini, shiftMiniLocal] using this
  have hpcLt : ms.pc < code.length := by
    have := hrel.1; simp only [ifJzMini_length] at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := by
    have := cfg.hCLW; omega
  have himmW : off + (2 + bElse.length) < 2 ^ cfg.W := by
    have := cfg.hCLW; simp only [ifJzMini_length] at hlen; omega
  have hsafe0 : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm4, hlenW, ?_⟩
    have hbang : code[ms.pc]! = ⟨.jz, off + (2 + bElse.length)⟩ := by
      have : code[ms.pc]? = some ⟨.jz, off + (2 + bElse.length)⟩ := by rwa [hpc]
      rw [List.getElem!_eq_getElem?_getD, this]; rfl
    rw [hbang]
    exact ⟨hsp0, hsp1, himmW⟩
  have hrelElse := miniRelocatesTo_ifJz_else hrel
  have hrelThen := miniRelocatesTo_ifJz_then hrel
  have hlenThen : off + (2 + bElse.length) + bThen.length + 1 ≤ cfg.codeLen := by
    simp only [ifJzMini_length] at hlen; omega
  have hlenElse : off + 1 + bElse.length + 1 ≤ cfg.codeLen := by
    simp only [ifJzMini_length] at hlen; omega
  by_cases hv : v = 0
  · let ms1 : MiniState := { (miniPop ms).2 with pc := off + (2 + bElse.length) }
    have hstep0 : stepMini cfg.M cfg.wLen code ms = Sum.inr ms1 := by
      have hcodePc : code[ms.pc]? = some ⟨.jz, off + (2 + bElse.length)⟩ := by rwa [hpc]
      dsimp only [stepMini, ms1, miniPop]
      rw [hcodePc]
      dsimp only [miniPop]
      rw [hvD, if_pos hv]
    have hThenPre : ∃ v' vs' cs' s0, Pre s0 ∧
        MiniMachineOk cfg Mut dataBits witBits s0 (v' :: vs') cs' ∧
        v' = 0 ∧ ms1 = { (miniPop s0).2 with pc := ms1.pc } :=
      ⟨v, vs, cs, ms, hpre, hok, hv, rfl⟩
    have hw := hThenOk hc hrelThen hlenThen rfl hThenPre (fun s' hpc' hp' =>
      hcont s' (by simpa only [ifJzMini_length, Nat.add_assoc] using hpc')
        ⟨ms1, rfl, hp'⟩)
    exact miniHaltsWith_mono (by have := hBThen ms ms1 hpre; omega)
      (miniHaltsWith_step hsafe0 hstep0 hw)
  · let ms1 : MiniState := { (miniPop ms).2 with pc := off + 1 }
    have hstep0 : stepMini cfg.M cfg.wLen code ms = Sum.inr ms1 := by
      have hcodePc : code[ms.pc]? = some ⟨.jz, off + (2 + bElse.length)⟩ := by rwa [hpc]
      dsimp only [stepMini, ms1, miniPop]
      rw [hcodePc]
      dsimp only [miniPop]
      rw [hvD, if_neg hv, hpc]
    have hiJmp : code[off + 1 + bElse.length]? =
        some ⟨.jmp, off + (2 + bElse.length + bThen.length)⟩ := by
      have hidx : 1 + bElse.length < (ifJzMini bThen bElse).length := by
        simp [ifJzMini_length]; omega
      have hget := miniRelocatesTo_get hrel hidx
      have hgetOpt : (ifJzMini bThen bElse)[1 + bElse.length]? =
          some ⟨.jmp, 2 + bElse.length + bThen.length⟩ := by
        simp only [ifJzMini, List.append_assoc, List.cons_append, List.nil_append,
          show 1 + bElse.length = bElse.length + 1 by omega, List.getElem?_cons_succ]
        have hp1 : (shiftMiniBlock 1 bElse).length = bElse.length := by simp
        rw [List.getElem?_append_right (by omega), hp1, Nat.sub_self]
        rfl
      have hel : (ifJzMini bThen bElse)[1 + bElse.length]'hidx =
          ⟨.jmp, 2 + bElse.length + bThen.length⟩ :=
        Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hgetOpt)
      rw [hel] at hget
      simpa [shiftMiniLocal, Nat.add_assoc] using hget
    have hElsePre : ∃ v' vs' cs' s0, Pre s0 ∧
        MiniMachineOk cfg Mut dataBits witBits s0 (v' :: vs') cs' ∧
        v' ≠ 0 ∧ ms1 = { (miniPop s0).2 with pc := ms1.pc } :=
      ⟨v, vs, cs, ms, hpre, hok, hv, rfl⟩
    have hw := hElseOk hc hrelElse hlenElse rfl hElsePre (fun s' hpc' hp' => by
      obtain ⟨hMinS', hMemS'⟩ := hPostSafe ms1 s' hp'
      have hJmpPc : s'.pc = off + 1 + bElse.length := by omega
      have hJmpLt : s'.pc < code.length := by
        simp only [ifJzMini_length] at hlen; omega
      have hJmpPcW : s'.pc + 1 < 2 ^ cfg.W := by
        have := cfg.hCLW; simp only [ifJzMini_length] at hlen; omega
      have hJmpImmW : off + (2 + bElse.length + bThen.length) < 2 ^ cfg.W := by
        have := cfg.hCLW; simp only [ifJzMini_length] at hlen; omega
      have hsafeJ : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code s' := by
        refine ⟨by rw [hc]; exact hMinS', hJmpLt, hJmpPcW, hMemS',
          lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
        have hbang : code[s'.pc]! = ⟨.jmp, off + (2 + bElse.length + bThen.length)⟩ := by
          have : code[s'.pc]? = some ⟨.jmp, off + (2 + bElse.length + bThen.length)⟩ := by
            rwa [hJmpPc]
          rw [List.getElem!_eq_getElem?_getD, this]; rfl
        rw [hbang]; exact hJmpImmW
      let msEnd : MiniState := { s' with pc := off + (2 + bElse.length + bThen.length) }
      have hstepJ : stepMini cfg.M cfg.wLen code s' = Sum.inr msEnd := by
        have hcodeJ : code[s'.pc]? = some ⟨.jmp, off + (2 + bElse.length + bThen.length)⟩ := by
          rwa [hJmpPc]
        simp [stepMini, hcodeJ, msEnd]
      have hEnd : MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code msEnd b remFuel :=
        hcont msEnd (by simp [msEnd, ifJzMini_length, Nat.add_assoc])
          ⟨ms1, rfl, hPostPc ms1 s' _ hp'⟩
      exact miniHaltsWith_step hsafeJ hstepJ hEnd)
    exact miniHaltsWith_mono (by have := hBElse ms ms1 hpre; omega)
      (miniHaltsWith_step hsafe0 hstep0 hw)

theorem miniBlockOk_ifJz {bThen bElse : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop}
    {Pre : MiniState → Prop} {Post : MiniState → MiniState → Prop}
    {BThen BElse BIf : MiniState → ℕ}
    (hThenOk : MiniBlockOk bThen cfg dataBits witBits
      (fun s => ∃ v vs cs s0, Pre s0 ∧ MiniMachineOk cfg Mut dataBits witBits s0 (v :: vs) cs ∧
        v = 0 ∧ s = { (miniPop s0).2 with pc := s.pc }) Post BThen)
    (hElseOk : MiniBlockOk bElse cfg dataBits witBits
      (fun s => ∃ v vs cs s0, Pre s0 ∧ MiniMachineOk cfg Mut dataBits witBits s0 (v :: vs) cs ∧
        v ≠ 0 ∧ s = { (miniPop s0).2 with pc := s.pc }) Post BElse)
    (hPrePop : ∀ s, Pre s → ∃ v vs cs, MiniMachineOk cfg Mut dataBits witBits s (v :: vs) cs ∧
      s.mem.length + 4 ≤ cfg.maxMem ∧ s.mem.length < 2 ^ cfg.W)
    (hPostPc : ∀ s0 s1 p2, Post s0 s1 → Post s0 { s1 with pc := p2 })
    (hPostSafe : ∀ s0 s1, Post s0 s1 → cfg.minAddr ≤ s1.mem.length ∧ s1.mem.length + 4 ≤ cfg.maxMem)
    (hBThen : ∀ s s', Pre s → BThen s' + 1 ≤ BIf s)
    (hBElse : ∀ s s', Pre s → BElse s' + 2 ≤ BIf s) :
    MiniBlockOk (ifJzMini bThen bElse) cfg dataBits witBits Pre
      (fun s0 s' => ∃ s1, s1 = { (miniPop s0).2 with pc := s1.pc } ∧ Post s1 s') BIf :=
  fun {_code} => miniBlockOkFor_ifJz hThenOk hElseOk hPrePop hPostPc hPostSafe hBThen hBElse

theorem miniBlockOkFor_while {code condBlk bodyBlk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop}
    (Inv BodyPre Post : MiniState → Prop) (CondPost : MiniState → MiniState → Prop)
    (Var : MiniState → ℕ) (BCondMax BBodyMax : ℕ)
    (hCondOk : MiniBlockOkFor code condBlk cfg dataBits witBits Inv CondPost (fun _ => BCondMax))
    (hBodyOk : MiniBlockOkFor code bodyBlk cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => BBodyMax))
    (hCondOut : ∀ s s', Inv s → CondPost s s' →
      ∃ v vs cs, MiniMachineOk cfg Mut dataBits witBits s' (v :: vs) cs ∧
        s'.mem.length + 4 ≤ cfg.maxMem ∧ s'.mem.length < 2 ^ cfg.W ∧
        (v = 0 → Post { (miniPop s').2 with pc := s'.pc }) ∧
        (v ≠ 0 → BodyPre { (miniPop s').2 with pc := s'.pc } ∧
          Var { (miniPop s').2 with pc := s'.pc } ≤ Var s))
    (hBodySafe : ∀ sc s', BodyPre sc → Inv s' →
      cfg.minAddr ≤ s'.mem.length ∧ s'.mem.length + 4 ≤ cfg.maxMem)
    (hBodyPc : ∀ s p, BodyPre s → BodyPre { s with pc := p })
    (hVarPc : ∀ s p, Var { s with pc := p } = Var s)
    (hInvPc : ∀ s p, Inv s → Inv { s with pc := p })
    (hPostPc : ∀ s p, Post s → Post { s with pc := p })
    (hBodyPos : ∀ s, BodyPre s → 0 < Var s) :
    MiniBlockOkFor code (whileMini condBlk bodyBlk) cfg dataBits witBits Inv
      (fun _ s' => Post s') (fun s => (Var s + 1) * (BCondMax + BBodyMax + 2)) := by
  intro off ms b remFuel hc hrel hlen hpc hinv hcont
  suffices hMain : ∀ (n : ℕ) (ms0 : MiniState), Var ms0 ≤ n → ms0.pc = off → Inv ms0 →
      (∀ ms', ms'.pc = off + (whileMini condBlk bodyBlk).length → Post ms' →
        MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms' b remFuel) →
      MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms0 b
        ((Var ms0 + 1) * (BCondMax + BBodyMax + 2) + remFuel) from
    hMain (Var ms) ms (le_refl _) hpc hinv hcont
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ms hle hpc hinv hcont
    have hrelCond := miniRelocatesTo_while_cond hrel
    have hrelBody := miniRelocatesTo_while_body hrel
    have hlenCond : off + condBlk.length + 1 ≤ cfg.codeLen := by
      simp only [whileMini_length] at hlen; omega
    have hlenBody : off + (condBlk.length + 1) + bodyBlk.length + 1 ≤ cfg.codeLen := by
      simp only [whileMini_length] at hlen; omega
    let remW := (Var ms + 1) * (BCondMax + BBodyMax + 2) - BCondMax + remFuel
    have hW : MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms b (BCondMax + remW) :=
      hCondOk (remFuel := remW) hc hrelCond hlenCond hpc hinv (fun s1 hpc1 hc1 => by
      obtain ⟨v, vs, cs, hok1, hmm4, hlenW, hz, hnz⟩ := hCondOut ms s1 hinv hc1
      obtain ⟨_, hvD, _, hsp0, hsp1, _⟩ := miniStack_pop cfg.one_le_minAddr hok1.hStack
      have hiJz : code[off + condBlk.length]? =
          some ⟨.jz, off + (condBlk.length + 1 + bodyBlk.length + 1)⟩ := by
        have hidx : condBlk.length < (whileMini condBlk bodyBlk).length := by
          simp [whileMini_length]; omega
        have hget := miniRelocatesTo_get hrel hidx
        have hgetOpt : (whileMini condBlk bodyBlk)[condBlk.length]? =
            some ⟨.jz, condBlk.length + 1 + bodyBlk.length + 1⟩ := by
          simp only [whileMini, List.append_assoc]
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
          rfl
        have hel : (whileMini condBlk bodyBlk)[condBlk.length]'hidx =
            ⟨.jz, condBlk.length + 1 + bodyBlk.length + 1⟩ :=
          Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hgetOpt)
        rw [hel] at hget
        simpa [shiftMiniLocal, Nat.add_assoc] using hget
      have hpc1Lt : s1.pc < code.length := by
        simp only [whileMini_length] at hlen; omega
      have hpc1W : s1.pc + 1 < 2 ^ cfg.W := by
        have := cfg.hCLW; simp only [whileMini_length] at hlen; omega
      have hMin1 : cfg.M + 2 + 2 * code.length + cfg.wLen ≤ s1.mem.length := by
        rw [hc]; exact hok1.hLen
      have hexitW : off + (condBlk.length + 1 + bodyBlk.length + 1) < 2 ^ cfg.W := by
        have := cfg.hCLW; simp only [whileMini_length] at hlen; omega
      have hsafeJz : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code s1 := by
        refine ⟨hMin1, hpc1Lt, hpc1W, hmm4, hlenW, ?_⟩
        have hbang : code[s1.pc]! =
            ⟨.jz, off + (condBlk.length + 1 + bodyBlk.length + 1)⟩ := by
          have : code[s1.pc]? =
              some ⟨.jz, off + (condBlk.length + 1 + bodyBlk.length + 1)⟩ := by rwa [hpc1]
          rw [List.getElem!_eq_getElem?_getD, this]; rfl
        rw [hbang]; exact ⟨hsp0, hsp1, hexitW⟩
      by_cases hv0 : v = 0
      · let sExit : MiniState :=
          { (miniPop s1).2 with pc := off + (condBlk.length + 1 + bodyBlk.length + 1) }
        have hstepJz : stepMini cfg.M cfg.wLen code s1 = Sum.inr sExit := by
          have hcodeJz : code[s1.pc]? =
              some ⟨.jz, off + (condBlk.length + 1 + bodyBlk.length + 1)⟩ := by rwa [hpc1]
          dsimp only [stepMini, sExit, miniPop]
          rw [hcodeJz]
          dsimp only [miniPop]
          rw [hvD, if_pos hv0]
        have hPostExit : Post sExit := by
          have hp0 := hz hv0
          exact hPostPc _ _ hp0
        have hDone := hcont sExit (by simp [sExit, whileMini_length]; omega) hPostExit
        have h1W : BCondMax + BBodyMax + 2 ≤ (Var ms + 1) * (BCondMax + BBodyMax + 2) := by
          have := Nat.mul_le_mul_right (BCondMax + BBodyMax + 2)
            (Nat.succ_le_succ (Nat.zero_le (Var ms)))
          simpa only [Nat.one_mul] using this
        exact miniHaltsWith_mono (by simp only [remW]; omega)
          (miniHaltsWith_step hsafeJz hstepJz hDone)
      · obtain ⟨hBodyPre, hVarLe⟩ := hnz hv0
        let sB : MiniState := { (miniPop s1).2 with pc := off + (condBlk.length + 1) }
        have hstepJz : stepMini cfg.M cfg.wLen code s1 = Sum.inr sB := by
          have hcodeJz : code[s1.pc]? =
              some ⟨.jz, off + (condBlk.length + 1 + bodyBlk.length + 1)⟩ := by rwa [hpc1]
          dsimp only [stepMini, sB, miniPop]
          rw [hcodeJz]
          dsimp only [miniPop]
          rw [hvD, if_neg hv0, hpc1]
          simp [Nat.add_assoc]
        have hBodyPreB : BodyPre sB := hBodyPc _ _ hBodyPre
        have hVarPos : 0 < Var sB := hBodyPos sB hBodyPreB
        have hVarSBLt : Var sB ≤ Var ms := by
          have : Var sB = Var { (miniPop s1).2 with pc := s1.pc } := hVarPc _ _
          omega
        let remB := 1 + Var ms * (BCondMax + BBodyMax + 2) + remFuel
        have hB : MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code sB b (BBodyMax + remB) :=
          hBodyOk (ms := sB) (remFuel := remB) hc hrelBody hlenBody rfl hBodyPreB
            (fun s2 hpc2 ⟨hinv2, hlt2⟩ => by
          obtain ⟨hMin2, hMem2⟩ := hBodySafe sB s2 hBodyPreB hinv2
          have hiJmp : code[off + (condBlk.length + 1) + bodyBlk.length]? = some ⟨.jmp, off⟩ := by
            have hidx : condBlk.length + 1 + bodyBlk.length <
                (whileMini condBlk bodyBlk).length := by
              simp [whileMini_length]; omega
            have hget := miniRelocatesTo_get hrel hidx
            have hel : (whileMini condBlk bodyBlk)[condBlk.length + 1 + bodyBlk.length]'hidx =
                ⟨.jmp, 0⟩ := by
              simp only [whileMini, List.append_assoc]
              rw [List.getElem_append_right (by omega)]
              simp only [show condBlk.length + 1 + bodyBlk.length - condBlk.length =
                bodyBlk.length + 1 by omega, List.singleton_append, List.getElem_cons_succ]
              rw [List.getElem_append_right (by simp)]
              simp
            rw [hel] at hget
            simpa [shiftMiniLocal, Nat.add_assoc] using hget
          have hpc2Eq : s2.pc = off + (condBlk.length + 1) + bodyBlk.length := by omega
          have hpc2Lt : s2.pc < code.length := by
            simp only [whileMini_length] at hlen; omega
          have hpc2W : s2.pc + 1 < 2 ^ cfg.W := by
            have := cfg.hCLW; simp only [whileMini_length] at hlen; omega
          have hoffW : off < 2 ^ cfg.W := by
            have := cfg.hCLW; simp only [whileMini_length] at hlen; omega
          have hsafeJmp : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code s2 := by
            refine ⟨by rw [hc]; exact hMin2, hpc2Lt, hpc2W, hMem2,
              lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
            have hbang : code[s2.pc]! = ⟨.jmp, off⟩ := by
              have : code[s2.pc]? = some ⟨.jmp, off⟩ := by rwa [hpc2Eq]
              rw [List.getElem!_eq_getElem?_getD, this]; rfl
            rw [hbang]; exact hoffW
          let sBack : MiniState := { s2 with pc := off }
          have hstepJmp : stepMini cfg.M cfg.wLen code s2 = Sum.inr sBack := by
            have hcodeJ : code[s2.pc]? = some ⟨.jmp, off⟩ := by rwa [hpc2Eq]
            simp [stepMini, hcodeJ, sBack]
          have hVarBack : Var sBack < n := by
            have : Var sBack = Var s2 := hVarPc _ _
            omega
          have hRec := ih (Var sBack) hVarBack sBack (le_refl _) rfl (hInvPc s2 off hinv2) hcont
          have hMulLe : (Var sBack + 1) * (BCondMax + BBodyMax + 2) ≤
              Var ms * (BCondMax + BBodyMax + 2) := by
            have hvb : Var sBack + 1 ≤ Var ms := by
              have : Var sBack = Var s2 := hVarPc _ _
              omega
            exact Nat.mul_le_mul_right _ hvb
          exact miniHaltsWith_mono (by simp only [remB]; omega)
            (miniHaltsWith_step hsafeJmp hstepJmp hRec))
        have hMulSplit : (Var ms + 1) * (BCondMax + BBodyMax + 2) =
            Var ms * (BCondMax + BBodyMax + 2) + (BCondMax + BBodyMax + 2) :=
          Nat.succ_mul (Var ms) (BCondMax + BBodyMax + 2)
        exact miniHaltsWith_mono (by simp only [remW, remB, hMulSplit]; omega)
          (miniHaltsWith_step hsafeJz hstepJz hB))
    have hPos : BCondMax ≤ (Var ms + 1) * (BCondMax + BBodyMax + 2) := by
      have hMulSplit : (Var ms + 1) * (BCondMax + BBodyMax + 2) =
          Var ms * (BCondMax + BBodyMax + 2) + (BCondMax + BBodyMax + 2) :=
        Nat.succ_mul (Var ms) (BCondMax + BBodyMax + 2)
      omega
    exact miniHaltsWith_mono (by simp only [remW]; omega) hW

theorem miniBlockOk_while {condBlk bodyBlk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop}
    (Inv BodyPre Post : MiniState → Prop) (CondPost : MiniState → MiniState → Prop)
    (Var : MiniState → ℕ) (BCondMax BBodyMax : ℕ)
    (hCondOk : MiniBlockOk condBlk cfg dataBits witBits Inv CondPost (fun _ => BCondMax))
    (hBodyOk : MiniBlockOk bodyBlk cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => BBodyMax))
    (hCondOut : ∀ s s', Inv s → CondPost s s' →
      ∃ v vs cs, MiniMachineOk cfg Mut dataBits witBits s' (v :: vs) cs ∧
        s'.mem.length + 4 ≤ cfg.maxMem ∧ s'.mem.length < 2 ^ cfg.W ∧
        (v = 0 → Post { (miniPop s').2 with pc := s'.pc }) ∧
        (v ≠ 0 → BodyPre { (miniPop s').2 with pc := s'.pc } ∧
          Var { (miniPop s').2 with pc := s'.pc } ≤ Var s))
    (hBodySafe : ∀ sc s', BodyPre sc → Inv s' →
      cfg.minAddr ≤ s'.mem.length ∧ s'.mem.length + 4 ≤ cfg.maxMem)
    (hBodyPc : ∀ s p, BodyPre s → BodyPre { s with pc := p })
    (hVarPc : ∀ s p, Var { s with pc := p } = Var s)
    (hInvPc : ∀ s p, Inv s → Inv { s with pc := p })
    (hPostPc : ∀ s p, Post s → Post { s with pc := p })
    (hBodyPos : ∀ s, BodyPre s → 0 < Var s) :
    MiniBlockOk (whileMini condBlk bodyBlk) cfg dataBits witBits Inv
      (fun _ s' => Post s') (fun s => (Var s + 1) * (BCondMax + BBodyMax + 2)) :=
  fun {_code} => miniBlockOkFor_while Inv BodyPre Post CondPost Var BCondMax BBodyMax
    hCondOk hBodyOk hCondOut hBodySafe hBodyPc hVarPc hInvPc hPostPc hBodyPos

end ExecutionFramework

section Primitives

theorem miniMachineOk_push {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {s : MiniState} {vs cs : List ℕ} {v : ℕ}
    (hok : MiniMachineOk cfg Mut dataBits witBits s vs cs)
    (hvW : v < 2 ^ cfg.W) (hmm : s.mem.length + 2 ≤ cfg.maxMem) (pc' : ℕ) :
    let s' := { miniPush cfg.M v s with pc := pc' }
    MiniMachineOk cfg Mut dataBits witBits s' (v :: vs) cs ∧
    MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2 := by
  have hMinGe := cfg.minAddr_ge
  have hMlt : cfg.M < s.mem.length := lt_of_lt_of_le (by omega) hok.hLen
  have hLen2W : s.mem.length + 2 < 2 ^ cfg.W := lt_of_le_of_lt hmm cfg.hMaxW
  let m1 := (s.mem ++ [v, s.sp]).set cfg.M (s.mem.length + 2)
  have hm1Eq : (miniPush cfg.M v s).mem = m1 := by
    simp [miniPush, m1, List.length_append]
  have hm1Len : m1.length = s.mem.length + 2 := by simp [m1]
  have hspW : s.sp < 2 ^ cfg.W := by
    have : ∀ sp vs, MiniStack s.mem cfg.minAddr Mut sp vs → sp < 2 ^ cfg.W := fun sp vs h => by
      cases h with
      | nil => exact Nat.two_pow_pos _
      | cons _ hLt _ _ _ _ _ => exact lt_trans (by omega) hLen2W
    exact this s.sp vs hok.hStack
  have hMltLen : cfg.M < (s.mem ++ [v, s.sp]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hm1Lt : ∀ x ∈ m1, x < 2 ^ cfg.W := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi0 : i < (s.mem ++ [v, s.sp]).length := by simpa [m1] using hi
    by_cases him : i = cfg.M
    · subst him
      dsimp only [m1] at hi ⊢
      rw [List.getElem_set_self hi]
      exact hLen2W
    · rw [List.getElem_set_ne (Ne.symm him)]
      by_cases hia : i < s.mem.length
      · rw [List.getElem_append_left hia]; exact hok.hMemLt _ (List.getElem_mem hia)
      · have hget : (s.mem ++ [v, s.sp])[i]'hi0 = [v, s.sp][i - s.mem.length]'(by
            simp only [List.length_append, List.length_cons, List.length_nil] at hi0 ⊢; omega) :=
          List.getElem_append_right (by omega)
        rw [hget]
        have hlen2 : i - s.mem.length = 0 ∨ i - s.mem.length = 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hi0; omega
        rcases hlen2 with h0 | h1
        · simp [h0, hvW]
        · simp [h1, hspW]
  have hNewLt : s.mem.length + 1 < m1.length := by rw [hm1Len]; omega
  have hNM0 : ¬ Mut s.mem.length := fun hm => (hok.hMutBound _ hm).2.false
  have hNM1 : ¬ Mut (s.mem.length + 1) := fun hm => by
    have := (hok.hMutBound _ hm).2; omega
  have hvAt : m1[s.mem.length]'(by omega) = v := by
    dsimp only [m1]
    rw [List.getElem_set_ne (by omega)]
    simp
  have hspAt : m1[s.mem.length + 1]'hNewLt = s.sp := by
    dsimp only [m1]
    rw [List.getElem_set_ne (by omega)]
    simp
  have hMinGe2 := cfg.minAddr_ge
  dsimp only [MiniCfg.minAddr] at hMinGe2
  have hTailSt := miniStack_append_setM (minAddr := cfg.minAddr) (M := cfg.M)
    (extra := [v, s.sp]) (v := s.mem.length + 2) (by omega) hok.hStack
  have hTailCSt := miniStack_append_setM (minAddr := cfg.minAddr) (M := cfg.M)
    (extra := [v, s.sp]) (v := s.mem.length + 2) (by omega) hok.hCStack
  refine ⟨⟨?_, fun x hx => hm1Lt x (hm1Eq ▸ hx), fun j hj => ?_, fun idx hidx => ?_,
    ?_, ?_, fun a ha => ?_⟩, ?_, ?_⟩
  · rw [hm1Eq, hm1Len]; have := hok.hLen; omega
  · simp only [hm1Eq, m1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega)]
    exact hok.hData j hj
  · simp only [hm1Eq, m1]
    have hMne : cfg.M + 2 + 2 * cfg.codeLen + idx ≠ cfg.M := by omega
    rw [List.getElem?_set_ne hMne.symm, List.getElem?_append_left (by
      have := hok.hLen; dsimp only [MiniCfg.minAddr] at this; omega)]
    exact hok.hWit idx hidx
  · exact .cons hok.hLen (by rw [hm1Eq]; exact hNewLt) hNM0 hNM1
      (by simpa [hm1Eq, miniPush] using hvAt) (by simpa [hm1Eq, miniPush] using hspAt)
      (by simpa [hm1Eq, m1] using hTailSt)
  · simpa [hm1Eq, m1, miniPush] using hTailCSt
  · have hb := hok.hMutBound a ha
    refine ⟨hb.1, ?_⟩
    rw [hm1Eq, hm1Len]; omega
  · refine ⟨by rw [hm1Eq, hm1Len]; omega, fun a ha _ hne => ?_⟩
    simp only [hm1Eq, m1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left ha]
  · rw [hm1Eq, hm1Len]

theorem miniMachineOk_pop {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {s : MiniState} {v : ℕ} {vs cs : List ℕ}
    (hok : MiniMachineOk cfg Mut dataBits witBits s (v :: vs) cs) (pc' : ℕ) :
    (miniPop s).1 = v ∧
    let s' := { (miniPop s).2 with pc := pc' }
    MiniMachineOk cfg Mut dataBits witBits s' vs cs ∧
    MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem = s.mem := by
  obtain ⟨spNext, hvD, hnextD, _, _, hTail⟩ := miniStack_pop cfg.one_le_minAddr hok.hStack
  have hnextOpt : s.mem[s.sp + 1]?.getD 0 = spNext := by simpa [List.getD] using hnextD
  refine ⟨hvD, ⟨hok.hLen, hok.hMemLt, hok.hData, hok.hWit, ?_, hok.hCStack, hok.hMutBound⟩,
    memFrame_refl cfg.M (fun _ => False) s, rfl⟩
  simpa [miniPop, hnextOpt] using hTail

theorem miniMachineOk_callPush {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {s : MiniState} {vs cs : List ℕ} {retPC : ℕ}
    (hok : MiniMachineOk cfg Mut dataBits witBits s vs cs)
    (hrW : retPC < 2 ^ cfg.W) (hmm : s.mem.length + 2 ≤ cfg.maxMem) (pc' : ℕ) :
    let s' := { miniCallPush cfg.M retPC s with pc := pc' }
    MiniMachineOk cfg Mut dataBits witBits s' vs (retPC :: cs) ∧
    MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2 := by
  have hMinGe := cfg.minAddr_ge
  have hMlt : cfg.M < s.mem.length := lt_of_lt_of_le (by omega) hok.hLen
  have hLen2W : s.mem.length + 2 < 2 ^ cfg.W := lt_of_le_of_lt hmm cfg.hMaxW
  let m1 := (s.mem ++ [retPC, s.csp]).set cfg.M (s.mem.length + 2)
  have hm1Eq : (miniCallPush cfg.M retPC s).mem = m1 := by
    simp [miniCallPush, m1, List.length_append]
  have hm1Len : m1.length = s.mem.length + 2 := by simp [m1]
  have hcspW : s.csp < 2 ^ cfg.W := by
    have : ∀ csp cs, MiniStack s.mem cfg.minAddr Mut csp cs → csp < 2 ^ cfg.W := fun csp cs h => by
      cases h with
      | nil => exact Nat.two_pow_pos _
      | cons _ hLt _ _ _ _ _ => exact lt_trans (by omega) hLen2W
    exact this s.csp cs hok.hCStack
  have hMltLen : cfg.M < (s.mem ++ [retPC, s.csp]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hm1Lt : ∀ x ∈ m1, x < 2 ^ cfg.W := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi0 : i < (s.mem ++ [retPC, s.csp]).length := by simpa [m1] using hi
    by_cases him : i = cfg.M
    · subst him
      dsimp only [m1] at hi ⊢
      rw [List.getElem_set_self hi]
      exact hLen2W
    · rw [List.getElem_set_ne (Ne.symm him)]
      by_cases hia : i < s.mem.length
      · rw [List.getElem_append_left hia]; exact hok.hMemLt _ (List.getElem_mem hia)
      · have hget : (s.mem ++ [retPC, s.csp])[i]'hi0 =
            [retPC, s.csp][i - s.mem.length]'(by
              simp only [List.length_append, List.length_cons, List.length_nil] at hi0 ⊢; omega) :=
          List.getElem_append_right (by omega)
        rw [hget]
        have hlen2 : i - s.mem.length = 0 ∨ i - s.mem.length = 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hi0; omega
        rcases hlen2 with h0 | h1
        · simp [h0, hrW]
        · simp [h1, hcspW]
  have hNewLt : s.mem.length + 1 < m1.length := by rw [hm1Len]; omega
  have hNM0 : ¬ Mut s.mem.length := fun hm => (hok.hMutBound _ hm).2.false
  have hNM1 : ¬ Mut (s.mem.length + 1) := fun hm => by
    have := (hok.hMutBound _ hm).2; omega
  have hvAt : m1[s.mem.length]'(by omega) = retPC := by
    dsimp only [m1]
    rw [List.getElem_set_ne (by omega)]
    simp
  have hcspAt : m1[s.mem.length + 1]'hNewLt = s.csp := by
    dsimp only [m1]
    rw [List.getElem_set_ne (by omega)]
    simp
  have hMinGe2 := cfg.minAddr_ge
  dsimp only [MiniCfg.minAddr] at hMinGe2
  have hTailSt := miniStack_append_setM (minAddr := cfg.minAddr) (M := cfg.M)
    (extra := [retPC, s.csp]) (v := s.mem.length + 2) (by omega) hok.hStack
  have hTailCSt := miniStack_append_setM (minAddr := cfg.minAddr) (M := cfg.M)
    (extra := [retPC, s.csp]) (v := s.mem.length + 2) (by omega) hok.hCStack
  refine ⟨⟨?_, fun x hx => hm1Lt x (hm1Eq ▸ hx), fun j hj => ?_, fun idx hidx => ?_,
    ?_, ?_, fun a ha => ?_⟩, ?_, ?_⟩
  · rw [hm1Eq, hm1Len]; have := hok.hLen; omega
  · simp only [hm1Eq, m1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega)]
    exact hok.hData j hj
  · simp only [hm1Eq, m1]
    have hMne : cfg.M + 2 + 2 * cfg.codeLen + idx ≠ cfg.M := by omega
    rw [List.getElem?_set_ne hMne.symm, List.getElem?_append_left (by
      have := hok.hLen; dsimp only [MiniCfg.minAddr] at this; omega)]
    exact hok.hWit idx hidx
  · simpa [hm1Eq, m1, miniCallPush] using hTailSt
  · exact .cons hok.hLen (by rw [hm1Eq]; exact hNewLt) hNM0 hNM1
      (by simpa [hm1Eq, miniCallPush] using hvAt)
      (by simpa [hm1Eq, miniCallPush] using hcspAt)
      (by simpa [hm1Eq, m1] using hTailCSt)
  · have hb := hok.hMutBound a ha
    refine ⟨hb.1, ?_⟩
    rw [hm1Eq, hm1Len]; omega
  · refine ⟨by rw [hm1Eq, hm1Len]; omega, fun a ha _ hne => ?_⟩
    simp only [hm1Eq, m1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left ha]
  · rw [hm1Eq, hm1Len]

theorem miniMachineOk_callPop {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {s : MiniState} {vs : List ℕ} {r : ℕ} {cs : List ℕ}
    (hok : MiniMachineOk cfg Mut dataBits witBits s vs (r :: cs)) :
    (miniCallPop s).1 = r ∧
    let s' := { (miniCallPop s).2 with pc := r }
    MiniMachineOk cfg Mut dataBits witBits s' vs cs ∧
    MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem = s.mem := by
  obtain ⟨cspNext, hvD, hnextD, _, _, hTail⟩ := miniStack_pop cfg.one_le_minAddr hok.hCStack
  have hnextOpt : s.mem[s.csp + 1]?.getD 0 = cspNext := by simpa [List.getD] using hnextD
  refine ⟨hvD, ⟨hok.hLen, hok.hMemLt, hok.hData, hok.hWit, hok.hStack, ?_, hok.hMutBound⟩,
    memFrame_refl cfg.M (fun _ => False) s, rfl⟩
  simpa [miniCallPop, hnextOpt] using hTail

theorem miniBlockOk_pushConst {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    (c : ℕ) (hcW : c < 2 ^ cfg.W) (vs cs : List ℕ) :
    MiniBlockOk [⟨.pushConst, c⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s vs cs ∧ s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (c :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  intro code off ms b remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.pushConst, c⟩ := by
    simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.pushConst, c⟩ := by
    rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨hcW, by omega⟩
  have hp := miniMachineOk_push hok hcW (by omega) (off + 1)
  let ms' := { miniPush cfg.M c ms with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    rw [hcodePc]
    dsimp only
    rw [hpc]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl hp)

theorem miniBlockOk_pop {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {v : ℕ} (vs cs : List ℕ) :
    MiniBlockOk [⟨.pop, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (v :: vs) cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length)
      (fun _ => 1) := by
  intro code off ms b remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.pop, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.pop, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  obtain ⟨hsp0, hsp1, _⟩ := miniStack_head_props cfg.one_le_minAddr hok.hStack
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨hsp0, hsp1⟩
  have hp := miniMachineOk_pop hok (off + 1)
  let ms' := { (miniPop ms).2 with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    rw [hcodePc]
    dsimp only
    rw [hpc]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep
    (hcont ms' rfl ⟨hp.2.1, hp.2.2.1, by rw [hp.2.2.2]⟩)

theorem miniBlockOk_pick {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    (j : ℕ) (vs cs : List ℕ) :
    MiniBlockOk [⟨.pick, j⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s vs cs ∧ s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (vs.getD j 0 :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  intro code off ms b remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.pick, j⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.pick, j⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  obtain ⟨hw1, hw2, hval⟩ := miniStack_walk cfg.one_le_minAddr hok.hStack j
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨hw1, hw2, by omega⟩
  have hgetW : vs.getD j 0 < 2 ^ cfg.W := by
    by_cases hj : j < vs.length
    · have hmem : vs[j] ∈ vs := List.getElem_mem hj
      simpa only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some] using
        miniStack_vals_lt hok.hMemLt hok.hStack _ hmem
    · have hzero : vs.getD j 0 = 0 := by
        have hlenj : vs.length ≤ j := by omega
        simp [List.getD, hlenj]
      rw [hzero]; exact Nat.two_pow_pos _
  have hp := miniMachineOk_push hok hgetW (by omega) (off + 1)
  let ms' := { miniPush cfg.M (vs.getD j 0) ms with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    rw [hcodePc]
    dsimp only
    rw [hpc, hval]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl hp)

theorem miniBlockOk_swap {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {a b : ℕ} (vs cs : List ℕ) :
    MiniBlockOk [⟨.swap, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (b :: a :: vs) cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (a :: b :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 4)
      (fun _ => 1) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.swap, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.swap, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  obtain ⟨sp1, hbD, hsp1D, hsp0, hsp1Lt, hTail1⟩ :=
    miniStack_pop cfg.one_le_minAddr hok.hStack
  obtain ⟨sp2, haD, _, hsp10, hsp11Lt, _⟩ :=
    miniStack_pop cfg.one_le_minAddr hTail1
  have hbOpt : ms.mem[ms.sp]?.getD 0 = b := by simpa [List.getD] using hbD
  have hsp1Opt : ms.mem[ms.sp + 1]?.getD 0 = sp1 := by simpa [List.getD] using hsp1D
  have haOpt : ms.mem[sp1]?.getD 0 = a := by simpa [List.getD] using haD
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨hsp0, hsp1Lt, by simpa [hsp1Opt] using hsp10,
      by simpa [hsp1Opt] using hsp11Lt, hmm⟩
  have haW : a < 2 ^ cfg.W := miniStack_vals_lt hok.hMemLt hok.hStack a (by simp)
  have hbW : b < 2 ^ cfg.W := miniStack_vals_lt hok.hMemLt hok.hStack b (by simp)
  obtain ⟨_, hok1, hf1, _⟩ := miniMachineOk_pop hok 0
  obtain ⟨_, hok2, hf2, hm2⟩ := miniMachineOk_pop hok1 0
  have hm2Mem : (miniPop (miniPop ms).2).2.mem = ms.mem := hm2
  have hmm2 : (miniPop (miniPop ms).2).2.mem.length + 2 ≤ cfg.maxMem := by
    rw [hm2Mem]; omega
  obtain ⟨hok3, hf3, hm3⟩ := miniMachineOk_push hok2 hbW hmm2 0
  have hmm3 : (miniPush cfg.M b (miniPop (miniPop ms).2).2).mem.length + 2 ≤ cfg.maxMem := by
    dsimp only [miniPush]
    rw [List.length_set, List.length_append, hm2Mem]
    simp; omega
  obtain ⟨hok4, hf4, hm4⟩ := miniMachineOk_push hok3 haW hmm3 (off + 1)
  let ms' := { miniPush cfg.M a (miniPush cfg.M b (miniPop (miniPop ms).2).2) with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    rw [hcodePc]
    dsimp only [miniPop]
    rw [hbD, hsp1D, haD, hpc]
  have hfAll : MemFrame cfg.M (fun _ => False) ms ms' :=
    memFrame_trans (memFrame_trans hf1 hf2 (fun _ _ h => h))
      (memFrame_trans hf3 hf4 (fun _ _ h => h)) (fun _ _ h => h)
  have hlenEq : ms'.mem.length = ms.mem.length + 4 := by
    simp [ms', miniPush, miniPop]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok4, hfAll, hlenEq⟩)

theorem miniHaltsWith_seq {blk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Pre : MiniState → Prop} {Post : MiniState → MiniState → Prop}
    {Cost : MiniState → ℕ} {code : List MiniInstr} {off : ℕ} {ms : MiniState} {b : Bool}
    {remFuel : ℕ}
    (hOk : MiniBlockOk blk cfg dataBits witBits Pre Post Cost)
    (hc : code.length = cfg.codeLen) (hrel : MiniRelocatesTo blk code off)
    (hlen : off + blk.length + 1 ≤ cfg.codeLen) (hpc : ms.pc = off) (hpre : Pre ms)
    (hcont : ∀ ms', ms'.pc = off + blk.length → Post ms ms' →
      MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms' b remFuel) :
    MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms b (Cost ms + remFuel) :=
  hOk hc hrel hlen hpc hpre hcont

theorem miniHaltsWith_haltAccept {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {code : List MiniInstr} {off : ℕ} {ms : MiniState}
    {vs cs : List ℕ} {remFuel : ℕ}
    (hc : code.length = cfg.codeLen)
    (hrel : MiniRelocatesTo [⟨.haltAccept, 0⟩] code off)
    (_hlen : off + 2 ≤ cfg.codeLen) (hpc : ms.pc = off)
    (hok : MiniMachineOk cfg Mut dataBits witBits ms vs cs)
    (hmm : ms.mem.length + 4 ≤ cfg.maxMem) :
    MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms true (1 + remFuel) := by
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.haltAccept, 0⟩ := by
    simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.haltAccept, 0⟩ := by
    rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; trivial
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inl true := by
    simp [stepMini, hcodePc]
  refine miniHaltsWith_mono (by omega : 1 ≤ 1 + remFuel) ⟨⟨hsafe, ?_⟩, ?_⟩
  · rw [hstep]; trivial
  · simp [execMiniExact, hstep]

theorem miniHaltsWith_haltReject {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {code : List MiniInstr} {off : ℕ} {ms : MiniState}
    {vs cs : List ℕ} {remFuel : ℕ}
    (hc : code.length = cfg.codeLen)
    (hrel : MiniRelocatesTo [⟨.haltReject, 0⟩] code off)
    (_hlen : off + 2 ≤ cfg.codeLen) (hpc : ms.pc = off)
    (hok : MiniMachineOk cfg Mut dataBits witBits ms vs cs)
    (hmm : ms.mem.length + 4 ≤ cfg.maxMem) :
    MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms false (1 + remFuel) := by
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.haltReject, 0⟩ := by
    simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.haltReject, 0⟩ := by
    rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; trivial
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inl false := by
    simp [stepMini, hcodePc]
  refine miniHaltsWith_mono (by omega : 1 ≤ 1 + remFuel) ⟨⟨hsafe, ?_⟩, ?_⟩
  · rw [hstep]; trivial
  · simp [execMiniExact, hstep]

/-- Semantic binary operation for the 12 binary `MiniOp` arithmetic/bitwise/cmp opcodes. -/
def miniBinEval : MiniOp → ℕ → ℕ → ℕ
  | .add => fun a b => a + b
  | .sub => fun a b => a - b
  | .mul => fun a b => a * b
  | .div => fun a b => if b = 0 then 0 else a / b
  | .mod => fun a b => if b = 0 then 0 else a % b
  | .band => fun a b => a &&& b
  | .bxor => fun a b => a ^^^ b
  | .bor => fun a b => a ||| b
  | .shl => fun a b => a <<< b
  | .shr => fun a b => a >>> b
  | .lt => fun a b => if a < b then 1 else 0
  | .eq => fun a b => if a = b then 1 else 0
  | _ => fun _ _ => 0

/-- Extra overflow side-condition required by `MiniStepSafe` for binary ops. -/
def MiniBinSafe : MiniOp → ℕ → ℕ → ℕ → Prop
  | .add => fun W a b => a + b < 2 ^ W
  | .mul => fun W a b => a * b < 2 ^ W
  | .shl => fun W a b => a = 0 ∨ a <<< b < 2 ^ W
  | _ => fun _ _ _ => True

private theorem miniBinEval_lt {op : MiniOp} {W a b : ℕ} (h5W : 5 ≤ W)
    (haW : a < 2 ^ W) (hbW : b < 2 ^ W) (hsafe : MiniBinSafe op W a b) :
    miniBinEval op a b < 2 ^ W := by
  have h1 : 1 < 2 ^ W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h5W)
  cases op with
  | add => exact hsafe
  | sub => exact lt_of_le_of_lt (Nat.sub_le a b) haW
  | mul => exact hsafe
  | div =>
    dsimp only [miniBinEval]; split_ifs
    · exact Nat.two_pow_pos _
    · exact lt_of_le_of_lt (Nat.div_le_self a b) haW
  | mod =>
    dsimp only [miniBinEval]; split_ifs
    · exact Nat.two_pow_pos _
    · exact lt_of_le_of_lt (Nat.mod_le a b) haW
  | band => exact lt_of_le_of_lt Nat.and_le_left haW
  | bxor => exact Nat.xor_lt_two_pow haW hbW
  | bor => exact Nat.or_lt_two_pow haW hbW
  | shl =>
    rcases hsafe with rfl | h
    · simp [miniBinEval]
    · exact h
  | shr => exact lt_of_le_of_lt (Nat.shiftRight_le a b) haW
  | lt => dsimp only [miniBinEval]; split_ifs <;> [exact h1; exact Nat.two_pow_pos _]
  | eq => dsimp only [miniBinEval]; split_ifs <;> [exact h1; exact Nat.two_pow_pos _]
  | _ => exact Nat.two_pow_pos _

private theorem nat_add_eq_or_of_and_zero : ∀ x y : ℕ, x &&& y = 0 → x + y = x ||| y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y h
    by_cases hx0 : x = 0
    · subst hx0; simp
    have hlow : (x &&& y).testBit 0 = false := by simp [h]
    rw [Nat.testBit_and] at hlow
    have hdisj : x % 2 = 0 ∨ y % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
        simp_all [Nat.testBit_zero]
    have hhi : (x / 2) &&& (y / 2) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      have hk := congrArg (fun n => n.testBit (k + 1)) h
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hk
      rw [Nat.testBit_and, Nat.zero_testBit, hk]
    have hrec := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)) (y / 2) hhi
    have hlt2 : (x % 2 ||| y % 2) < 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy]
    have haddMod : x % 2 + y % 2 = x % 2 ||| y % 2 := by
      rcases hdisj with hx | hy
      · rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy]
      · rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx, hy]
    have hor : x ||| y = 2 * ((x / 2) ||| (y / 2)) + (x % 2 ||| y % 2) := by
      apply Nat.eq_of_testBit_eq
      intro k
      cases k with
      | zero =>
        rw [Nat.testBit_or]
        simp only [Nat.testBit_zero, Nat.mul_add_mod]
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy]
      | succ k =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hlt2, Nat.add_zero,
          Nat.testBit_or]
    calc
      x + y = (2 * (x / 2) + x % 2) + (2 * (y / 2) + y % 2) := by
        rw [Nat.div_add_mod x 2, Nat.div_add_mod y 2]
      _ = 2 * (x / 2 + y / 2) + (x % 2 + y % 2) := by omega
      _ = 2 * ((x / 2) ||| (y / 2)) + (x % 2 ||| y % 2) := by rw [hrec, haddMod]
      _ = x ||| y := hor.symm

private theorem nat_xor_add_and (a b : ℕ) : (a ^^^ b) + (a &&& b) = a ||| b := by
  have hdisj : (a ^^^ b) &&& (a &&& b) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit k <;> cases b.testBit k <;> rfl
  have hor : (a ^^^ b) ||| (a &&& b) = a ||| b := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit k <;> cases b.testBit k <;> rfl
  rw [nat_add_eq_or_of_and_zero _ _ hdisj, hor]

theorem miniBlockOk_binOp {op : MiniOp}
    (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod ∨ op = .band ∨
      op = .bxor ∨ op = .bor ∨ op = .shl ∨ op = .shr ∨ op = .lt ∨ op = .eq)
    {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {a b : ℕ} (vs cs : List ℕ) :
    MiniBlockOk [⟨op, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (b :: a :: vs) cs ∧
        s.mem.length + 4 ≤ cfg.maxMem ∧ MiniBinSafe op cfg.W a b)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (miniBinEval op a b :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  intro code off ms bout remFuel hc hrel hlen hpc ⟨hok, hmm, hbin⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hshift : shiftMiniLocal off ⟨op, 0⟩ = ⟨op, 0⟩ := by
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl
  have hcodePc : code[ms.pc]? = some ⟨op, 0⟩ := by
    simpa [hshift, hpc] using hget
  have hbang : code[ms.pc]! = ⟨op, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  obtain ⟨sp1, hbD, hsp1D, hsp0, hsp1Lt, hTail1⟩ :=
    miniStack_pop cfg.one_le_minAddr hok.hStack
  obtain ⟨sp2, haD, _, hsp10, hsp11Lt, _⟩ :=
    miniStack_pop cfg.one_le_minAddr hTail1
  have hbOpt : ms.mem[ms.sp]?.getD 0 = b := by simpa [List.getD] using hbD
  have hsp1Opt : ms.mem[ms.sp + 1]?.getD 0 = sp1 := by simpa [List.getD] using hsp1D
  have haOpt : ms.mem[sp1]?.getD 0 = a := by simpa [List.getD] using haD
  have haW : a < 2 ^ cfg.W := miniStack_vals_lt hok.hMemLt hok.hStack a (by simp)
  have hbW : b < 2 ^ cfg.W := miniStack_vals_lt hok.hMemLt hok.hStack b (by simp)
  have hrW : miniBinEval op a b < 2 ^ cfg.W := miniBinEval_lt cfg.hW5 haW hbW hbin
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨hsp0, hsp1Lt, ?_, ?_, ?_, by omega⟩
      · simpa [hsp1Opt] using hsp10
      · simpa [hsp1Opt] using hsp11Lt
      · dsimp only [MiniBinSafe] at hbin; rw [hsp1D, haD, hbD]; exact hbin
    · refine ⟨hsp0, hsp1Lt, ?_, ?_, by omega⟩
      · simpa [hsp1Opt] using hsp10
      · simpa [hsp1Opt] using hsp11Lt
    · refine ⟨hsp0, hsp1Lt, ?_, ?_, ?_, by omega⟩
      · simpa [hsp1Opt] using hsp10
      · simpa [hsp1Opt] using hsp11Lt
      · dsimp only [MiniBinSafe] at hbin; rw [hsp1D, haD, hbD]; exact hbin
    all_goals
      try exact ⟨hsp0, hsp1Lt, by simpa [hsp1Opt] using hsp10,
        by simpa [hsp1Opt] using hsp11Lt, by omega⟩
    refine ⟨hsp0, hsp1Lt, ?_, ?_, ?_, by omega⟩
    · simpa [hsp1Opt] using hsp10
    · simpa [hsp1Opt] using hsp11Lt
    · dsimp only [MiniBinSafe] at hbin; rw [hsp1D, haD, hbD]; exact hbin
  obtain ⟨_, hok1, hf1, _⟩ := miniMachineOk_pop hok 0
  obtain ⟨_, hok2, hf2, hm2⟩ := miniMachineOk_pop hok1 0
  have hm2Mem : (miniPop (miniPop ms).2).2.mem = ms.mem := hm2
  have hmm2 : (miniPop (miniPop ms).2).2.mem.length + 2 ≤ cfg.maxMem := by
    rw [hm2Mem]; omega
  obtain ⟨hok3, hf3, hm3⟩ := miniMachineOk_push hok2 hrW hmm2 (off + 1)
  let ms' := { miniPush cfg.M (miniBinEval op a b) (miniPop (miniPop ms).2).2 with pc := off + 1 }
  have hcodeOff : code[off]? = some ⟨op, 0⟩ := hpc ▸ hcodePc
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [stepMini, hcodeOff, ms', hpc, miniPop, hbOpt, haOpt, hsp1Opt, miniBinEval,
        nat_xor_add_and]
  have hfAll : MemFrame cfg.M (fun _ => False) ms ms' :=
    memFrame_trans (memFrame_trans hf1 hf2 (fun _ _ h => h)) hf3 (fun _ _ h => h)
  have hlenEq : ms'.mem.length = ms.mem.length + 2 := by
    simp [ms', miniPush, miniPop]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok3, hfAll, hlenEq⟩)

theorem miniBlockOk_clog2 {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {a : ℕ} (vs cs : List ℕ) :
    MiniBlockOk [⟨.clog2, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (a :: vs) cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (Nat.clog 2 a :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.clog2, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.clog2, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  obtain ⟨_, haD, _, hsp0, hsp1Lt, _⟩ := miniStack_pop cfg.one_le_minAddr hok.hStack
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨hsp0, hsp1Lt, by omega⟩
  have haW : a < 2 ^ cfg.W := miniStack_vals_lt hok.hMemLt hok.hStack a (by simp)
  have hcW : Nat.clog 2 a < 2 ^ cfg.W := by
    have hclog : Nat.clog 2 a ≤ cfg.W := Nat.clog_le_of_le_pow (le_of_lt haW)
    have hW2W : cfg.W < 2 ^ cfg.W := Nat.lt_two_pow_self
    omega
  obtain ⟨_, hok1, hf1, hm1⟩ := miniMachineOk_pop hok 0
  have hmm1 : (miniPop ms).2.mem.length + 2 ≤ cfg.maxMem := by rw [hm1]; omega
  obtain ⟨hok2, hf2, hm2⟩ := miniMachineOk_push hok1 hcW hmm1 (off + 1)
  let ms' := { miniPush cfg.M (Nat.clog 2 a) (miniPop ms).2 with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    rw [hcodePc]
    dsimp only [miniPop]
    rw [haD, hpc]
  have hfAll : MemFrame cfg.M (fun _ => False) ms ms' := memFrame_trans hf1 hf2 (fun _ _ h => h)
  have hlenEq : ms'.mem.length = ms.mem.length + 2 := by
    simp [ms', miniPush, miniPop]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok2, hfAll, hlenEq⟩)

theorem miniBlockOk_memLen {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    (vs cs : List ℕ) :
    MiniBlockOk [⟨.memLen, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s vs cs ∧ s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (s.mem.length :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.memLen, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.memLen, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  have hlenW : ms.mem.length < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, hlenW, ?_⟩
    rw [hbang]; omega
  obtain ⟨hok1, hf1, hm1⟩ := miniMachineOk_push hok hlenW (by omega) (off + 1)
  let ms' := { miniPush cfg.M ms.mem.length ms with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    rw [hcodePc]
    dsimp only
    rw [hpc]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok1, hf1, hm1⟩)

theorem miniBlockOk_witLen {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    (vs cs : List ℕ) :
    MiniBlockOk [⟨.witLen, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s vs cs ∧ s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (cfg.wLen :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.witLen, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.witLen, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨cfg.hWLW, by omega⟩
  obtain ⟨hok1, hf1, hm1⟩ := miniMachineOk_push hok cfg.hWLW (by omega) (off + 1)
  let ms' := { miniPush cfg.M cfg.wLen ms with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    rw [hcodePc]
    dsimp only
    rw [hpc]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok1, hf1, hm1⟩)

theorem miniBlockOk_dataLen {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    (vs cs : List ℕ) :
    MiniBlockOk [⟨.dataLen, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s vs cs ∧ s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (cfg.M :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.dataLen, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.dataLen, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨cfg.hMW, by omega⟩
  obtain ⟨hok1, hf1, hm1⟩ := miniMachineOk_push hok cfg.hMW (by omega) (off + 1)
  let ms' := { miniPush cfg.M cfg.M ms with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    rw [hcodePc]
    dsimp only
    rw [hpc]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok1, hf1, hm1⟩)

theorem miniBlockOk_witBit {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {idx : ℕ} (vs cs : List ℕ) :
    MiniBlockOk [⟨.witBit, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (idx :: vs) cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' =>
        let b := if idx < cfg.wLen then (if witBits idx then 1 else 0) else 0
        MiniMachineOk cfg Mut dataBits witBits s' (b :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.witBit, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.witBit, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  obtain ⟨_, hiD, _, hsp0, hsp1Lt, _⟩ := miniStack_pop cfg.one_le_minAddr hok.hStack
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨hsp0, hsp1Lt, by omega⟩
  have hbitVal :
      (if idx < cfg.wLen then ms.mem.getD (cfg.M + 2 + 2 * code.length + idx) 0 else 0) =
      (if idx < cfg.wLen then (if witBits idx then 1 else 0) else 0) := by
    by_cases hi : idx < cfg.wLen
    · have hwit := hok.hWit idx hi
      simp [hi, hc, List.getD, hwit]
    · simp [hi]
  have hbW : (if idx < cfg.wLen then (if witBits idx then 1 else 0) else 0) < 2 ^ cfg.W := by
    have h1 : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
    split_ifs <;> omega
  obtain ⟨_, hok1, hf1, hm1⟩ := miniMachineOk_pop hok 0
  have hmm1 : (miniPop ms).2.mem.length + 2 ≤ cfg.maxMem := by rw [hm1]; omega
  obtain ⟨hok2, hf2, hm2⟩ := miniMachineOk_push hok1 hbW hmm1 (off + 1)
  let b := if idx < cfg.wLen then (if witBits idx then 1 else 0) else 0
  let ms' := { miniPush cfg.M b (miniPop ms).2 with pc := off + 1 }
  have hcodeOff : code[off]? = some ⟨.witBit, 0⟩ := hpc ▸ hcodePc
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    simp only [stepMini, ms', b, hcodeOff, miniPop, hiD, hbitVal, hpc]
  have hfAll : MemFrame cfg.M (fun _ => False) ms ms' := memFrame_trans hf1 hf2 (fun _ _ h => h)
  have hlenEq : ms'.mem.length = ms.mem.length + 2 := by
    simp [ms', miniPush, miniPop]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok2, hfAll, hlenEq⟩)

theorem miniBlockOk_load {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {addr val : ℕ} (vs cs : List ℕ) :
    MiniBlockOk [⟨.load, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (addr :: vs) cs ∧
        s.mem.length + 4 ≤ cfg.maxMem ∧ s.mem[addr]? = some val)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (val :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm, haddr⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.load, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.load, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  obtain ⟨_, haD, _, hsp0, hsp1Lt, _⟩ := miniStack_pop cfg.one_le_minAddr hok.hStack
  have haddrLt : addr < ms.mem.length :=
    lt_of_not_ge (fun hge => by simp [List.getElem?_eq_none hge] at haddr)
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]; exact ⟨hsp0, hsp1Lt, by rw [haD]; exact haddrLt, by omega⟩
  have hvW : val < 2 ^ cfg.W := hok.hMemLt _ (List.mem_of_getElem? haddr)
  have hvD : ms.mem.getD addr 0 = val := by simp [List.getD, haddr]
  obtain ⟨_, hok1, hf1, hm1⟩ := miniMachineOk_pop hok 0
  have hmm1 : (miniPop ms).2.mem.length + 2 ≤ cfg.maxMem := by rw [hm1]; omega
  obtain ⟨hok2, hf2, hm2⟩ := miniMachineOk_push hok1 hvW hmm1 (off + 1)
  let ms' := { miniPush cfg.M val (miniPop ms).2 with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms']
    rw [hcodePc]
    dsimp only [miniPop]
    rw [haD, hvD, hpc]
  have hfAll : MemFrame cfg.M (fun _ => False) ms ms' := memFrame_trans hf1 hf2 (fun _ _ h => h)
  have hlenEq : ms'.mem.length = ms.mem.length + 2 := by
    simp [ms', miniPush, miniPop]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok2, hfAll, hlenEq⟩)

theorem miniBlockOk_store {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {addr val : ℕ} (vs cs : List ℕ) :
    MiniBlockOk [⟨.store, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (val :: addr :: vs) cs ∧
        s.mem.length + 4 ≤ cfg.maxMem ∧ Mut addr)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' vs cs ∧
        MemFrame cfg.M Mut s s' ∧ s'.mem.length = s.mem.length ∧
        s'.mem = s.mem.set addr val)
      (fun _ => 1) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm, hmut⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.store, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.store, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  obtain ⟨sp1, hvD, hsp1D, hsp0, hsp1Lt, hTail1⟩ :=
    miniStack_pop cfg.one_le_minAddr hok.hStack
  obtain ⟨sp2, haD, _, hsp10, hsp11Lt, _⟩ :=
    miniStack_pop cfg.one_le_minAddr hTail1
  obtain ⟨hAddrMin, hAddrLt⟩ := hok.hMutBound addr hmut
  have hMinGe := cfg.minAddr_ge
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, hmm, lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]
    dsimp only
    rw [hsp1D, haD]
    exact ⟨hsp0, hsp1Lt, hsp10, hsp11Lt, hAddrLt, by simpa [MiniCfg.minAddr, ← hc] using hAddrMin⟩
  have hvW : val < 2 ^ cfg.W := miniStack_vals_lt hok.hMemLt hok.hStack val (by simp)
  obtain ⟨_, hok1, _, _⟩ := miniMachineOk_pop hok 0
  obtain ⟨_, hok2, _, _⟩ := miniMachineOk_pop hok1 0
  let s2 := (miniPop (miniPop ms).2).2
  have hs2Mem : s2.mem = ms.mem := rfl
  let ms' : MiniState := { s2 with pc := off + 1, mem := ms.mem.set addr val }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms', s2]
    rw [hcodePc]
    dsimp only [miniPop]
    rw [hvD, hsp1D, haD, hpc]
  have hmLt : ∀ x ∈ ms'.mem, x < 2 ^ cfg.W := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    by_cases hia : i = addr
    · subst hia; rw [List.getElem_set_self (by simpa using hAddrLt)]; exact hvW
    · rw [List.getElem_set_ne (Ne.symm hia)]
      exact hok.hMemLt _ (List.getElem_mem (by simpa [ms'] using hi))
  have hok' : MiniMachineOk cfg Mut dataBits witBits ms' vs cs := by
    refine ⟨by simp [ms', hok.hLen], hmLt, fun j hj => ?_, fun idx hidx => ?_,
      ?_, ?_, fun a ha => ?_⟩
    · have hne : j ≠ addr := by have := cfg.minAddr_ge; omega
      simp only [ms', List.getElem?_set_ne hne.symm]
      exact hok.hData j hj
    · have hne : cfg.M + 2 + 2 * cfg.codeLen + idx ≠ addr := by
        dsimp only [MiniCfg.minAddr] at hAddrMin; omega
      simp only [ms', List.getElem?_set_ne hne.symm]
      exact hok.hWit idx hidx
    · simpa [ms', s2, miniPop] using miniStack_set_mut (Or.inr hmut) hok2.hStack
    · simpa [ms', s2, miniPop] using miniStack_set_mut (Or.inr hmut) hok2.hCStack
    · have hb := hok.hMutBound a ha
      simpa [ms'] using hb
  have hframe : MemFrame cfg.M Mut ms ms' := by
    refine ⟨by simp [ms'], fun a ha hnm _ => ?_⟩
    have hne : a ≠ addr := fun heq => hnm (heq ▸ hmut)
    simp [ms', List.getElem?_set_ne hne.symm]
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok', hframe, by simp [ms'], rfl⟩)

theorem miniBlockOk_alloc {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {n : ℕ} (vs cs : List ℕ) :
    MiniBlockOk [⟨.alloc, 0⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (n :: vs) cs ∧
        s.mem.length + n + 4 ≤ cfg.maxMem)
      (fun s s' =>
        let ptr := s.mem.length
        let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
        MiniMachineOk cfg Mut' dataBits witBits s' (ptr :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧
        s'.mem.length = s.mem.length + n + 2 ∧
        ∀ i, i < n → s'.mem[ptr + i]? = some 0)
      (fun _ => 1) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hget := miniRelocatesTo_get hrel (i := 0) (by simp)
  have hpcLt : ms.pc < code.length := by have := hrel.1; simp at this; omega
  have hpcW : ms.pc + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hCLW
  have hcodePc : code[ms.pc]? = some ⟨.alloc, 0⟩ := by simpa [shiftMiniLocal, hpc] using hget
  have hbang : code[ms.pc]! = ⟨.alloc, 0⟩ := by rw [List.getElem!_eq_getElem?_getD, hcodePc]; rfl
  obtain ⟨_, hnD, _, hsp0, hsp1Lt, _⟩ := miniStack_pop cfg.one_le_minAddr hok.hStack
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen code ms := by
    refine ⟨by rw [hc]; exact hok.hLen, hpcLt, hpcW, by omega,
      lt_of_le_of_lt (by omega) cfg.hMaxW, ?_⟩
    rw [hbang]
    dsimp only
    rw [hnD]
    exact ⟨hsp0, hsp1Lt, by omega⟩
  obtain ⟨_, hok1, _, hm1⟩ := miniMachineOk_pop hok 0
  let s1 := (miniPop ms).2
  let ptr := ms.mem.length
  let Mut' : ℕ → Prop := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
  let s2 : MiniState := { s1 with mem := s1.mem ++ List.replicate n 0 }
  have hs1Mem : s1.mem = ms.mem := rfl
  have hs2Len : s2.mem.length = ptr + n := by simp [s2, hs1Mem, ptr]
  have hs2Lt : ∀ x ∈ s2.mem, x < 2 ^ cfg.W := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hok.hMemLt x hx1
    · rw [List.mem_replicate.mp hx2 |>.2]; exact Nat.two_pow_pos _
  have hMinGe := cfg.minAddr_ge
  have hmsLen := hok.hLen
  dsimp only [MiniCfg.minAddr] at hmsLen
  have hok2 : MiniMachineOk cfg Mut' dataBits witBits s2 vs cs := by
    refine ⟨by have := hok.hLen; rw [hs2Len]; dsimp only [ptr]; omega, hs2Lt, fun j hj => ?_,
      fun idx hidx => ?_, ?_, ?_, fun a ha => ?_⟩
    · have hjLt : j < ms.mem.length := by omega
      simp only [s2, hs1Mem, List.getElem?_append_left hjLt]
      exact hok.hData j hj
    · have hidxLt : cfg.M + 2 + 2 * cfg.codeLen + idx < ms.mem.length := by omega
      simp only [s2, hs1Mem, List.getElem?_append_left hidxLt]
      exact hok.hWit idx hidx
    · refine miniStack_mono_mem (by simp [s2, s1]) (fun a ha1 _ hnm => ?_) hok1.hStack
      have haLt : a < ms.mem.length := by rw [← hm1]; exact ha1
      have hnm' : ¬ Mut' a := by
        rintro (hm | hrange)
        · exact hnm hm
        · dsimp only [ptr] at hrange; exact absurd haLt (by omega)
      have haLtS1 : a < s1.mem.length := by rw [hs1Mem]; exact haLt
      exact ⟨hnm', by simp [s2, s1, List.getElem_append_left haLtS1]⟩
    · refine miniStack_mono_mem (by simp [s2, s1]) (fun a ha1 _ hnm => ?_) hok1.hCStack
      have haLt : a < ms.mem.length := by rw [← hm1]; exact ha1
      have hnm' : ¬ Mut' a := by
        rintro (hm | hrange)
        · exact hnm hm
        · dsimp only [ptr] at hrange; exact absurd haLt (by omega)
      have haLtS1 : a < s1.mem.length := by rw [hs1Mem]; exact haLt
      exact ⟨hnm', by simp [s2, s1, List.getElem_append_left haLtS1]⟩
    · rcases ha with hm | hrange
      · have hb := hok.hMutBound a hm
        exact ⟨hb.1, by rw [hs2Len]; omega⟩
      · have := hok.hLen; rw [hs2Len]; exact ⟨by omega, by omega⟩
  have hptrW : ptr < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMaxW
  have hmm2 : s2.mem.length + 2 ≤ cfg.maxMem := by rw [hs2Len]; omega
  obtain ⟨hok3, hf3, hm3⟩ := miniMachineOk_push hok2 hptrW hmm2 (off + 1)
  let ms' := { miniPush cfg.M ptr s2 with pc := off + 1 }
  have hstep : stepMini cfg.M cfg.wLen code ms = Sum.inr ms' := by
    dsimp only [stepMini, ms', s2, s1, ptr]
    rw [hcodePc]
    dsimp only [miniPop]
    rw [hnD, hpc]
  have hfAll : MemFrame cfg.M (fun _ => False) ms ms' := by
    refine ⟨by dsimp only [ms'] at hm3 ⊢; rw [hm3, hs2Len]; omega, fun a ha _ hne => ?_⟩
    have hlt2 : a < s2.mem.length := by rw [hs2Len]; omega
    have h3 := hf3.2 a hlt2 (fun h => h) hne
    have h2 : s2.mem[a]? = ms.mem[a]? := by simp [s2, hs1Mem, List.getElem?_append_left ha]
    exact h3.trans h2
  have hzeros : ∀ i, i < n → ms'.mem[ptr + i]? = some 0 := by
    intro i hi
    have hlt2 : ptr + i < s2.mem.length := by rw [hs2Len]; omega
    have hneM : ptr + i ≠ cfg.M := by dsimp only [ptr]; omega
    dsimp only [ms', miniPush]
    rw [List.getElem?_set_ne hneM.symm, List.getElem?_append_left hlt2]
    dsimp only [s2]
    rw [hs1Mem]
    simp [ptr, hi]
  have hlenEq : ms'.mem.length = ms.mem.length + n + 2 := by
    simp [ms', miniPush, s2, hs1Mem]; omega
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep (hcont ms' rfl ⟨hok3, hfAll, hlenEq, hzeros⟩)

end Primitives

section SubroutineLinking

theorem miniMachineOk_shrinkMut {cfg : MiniCfg} {Mut1 Mut2 : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {s : MiniState} {vs cs : List ℕ}
    (hSub : ∀ a, Mut1 a → Mut2 a)
    (hBound1 : ∀ a, Mut1 a → cfg.minAddr ≤ a ∧ a < s.mem.length)
    (hok : MiniMachineOk cfg Mut2 dataBits witBits s vs cs) :
    MiniMachineOk cfg Mut1 dataBits witBits s vs cs :=
  ⟨hok.hLen, hok.hMemLt, hok.hData, hok.hWit,
    miniStack_mono_mem (le_refl _) (fun a _ _ hnm => ⟨fun hm => hnm (hSub a hm), rfl⟩)
      hok.hStack,
    miniStack_mono_mem (le_refl _) (fun a _ _ hnm => ⟨fun hm => hnm (hSub a hm), rfl⟩)
      hok.hCStack,
    hBound1⟩

theorem memFrame_shrinkMut {M : ℕ} {Mut1 Mut2 : ℕ → Prop} {s0 s1 : MiniState}
    (hSub : ∀ a, a < s0.mem.length → Mut2 a → Mut1 a)
    (hf : MemFrame M Mut2 s0 s1) : MemFrame M Mut1 s0 s1 :=
  ⟨hf.1, fun a ha hnm => hf.2 a ha (fun hm2 => hnm (hSub a ha hm2))⟩

/-- Execution spec for a block inside any `code` extending library `lib`. -/
def MiniExecBlockOk (lib blk : List MiniInstr) (cfg : MiniCfg)
    (_dataBits _witBits : ℕ → Bool) (Pre : MiniState → Prop)
    (Post : MiniState → MiniState → Prop) (Cost : MiniState → ℕ) : Prop :=
  ∀ {code : List MiniInstr}, CodeExtends lib code →
    MiniBlockOkFor code blk cfg _dataBits _witBits Pre Post Cost

theorem miniExecBlockOk_of_blockOk {lib blk : List MiniInstr} {cfg : MiniCfg}
    {_dataBits _witBits : ℕ → Bool} {Pre : MiniState → Prop}
    {Post : MiniState → MiniState → Prop} {Cost : MiniState → ℕ}
    (h : MiniBlockOk blk cfg _dataBits _witBits Pre Post Cost) :
    MiniExecBlockOk lib blk cfg _dataBits _witBits Pre Post Cost :=
  fun _ => h

theorem miniExecBlockOk_mono_lib {lib1 lib2 blk : List MiniInstr} {cfg : MiniCfg}
    {_dataBits _witBits : ℕ → Bool} {Pre : MiniState → Prop}
    {Post : MiniState → MiniState → Prop} {Cost : MiniState → ℕ}
    (hext : CodeExtends lib1 lib2)
    (h : MiniExecBlockOk lib1 blk cfg _dataBits _witBits Pre Post Cost) :
    MiniExecBlockOk lib2 blk cfg _dataBits _witBits Pre Post Cost :=
  fun h2 => h (codeExtends_trans hext h2)

theorem miniExecBlockOk_mono {lib blk : List MiniInstr} {cfg : MiniCfg}
    {_dataBits _witBits : ℕ → Bool} {Pre Pre' : MiniState → Prop}
    {Post Post' : MiniState → MiniState → Prop} {Cost Cost' : MiniState → ℕ}
    (hPre : ∀ s, Pre' s → Pre s)
    (hPost : ∀ s s', Pre' s → Post s s' → Post' s s')
    (hCost : ∀ s, Pre' s → Cost s ≤ Cost' s)
    (hOk : MiniExecBlockOk lib blk cfg _dataBits _witBits Pre Post Cost) :
    MiniExecBlockOk lib blk cfg _dataBits _witBits Pre' Post' Cost' :=
  fun hext => miniBlockOkFor_mono (_dataBits := _dataBits) (_witBits := _witBits)
    hPre hPost hCost (hOk hext)

theorem miniExecBlockOk_seq {lib b1 b2 : List MiniInstr} {cfg : MiniCfg}
    {_dataBits _witBits : ℕ → Bool} {Pre1 Pre2 : MiniState → Prop}
    {Post1 Post2 PostSeq : MiniState → MiniState → Prop} {B1 B2 BSeq : MiniState → ℕ}
    (h1 : MiniExecBlockOk lib b1 cfg _dataBits _witBits Pre1 Post1 B1)
    (h2 : MiniExecBlockOk lib b2 cfg _dataBits _witBits Pre2 Post2 B2)
    (hMid : ∀ s s1, Pre1 s → Post1 s s1 → Pre2 s1)
    (hPost : ∀ s s1 s2, Pre1 s → Post1 s s1 → Post2 s1 s2 → PostSeq s s2)
    (hB1 : ∀ s, Pre1 s → B1 s ≤ BSeq s)
    (hBound : ∀ s s1, Pre1 s → Post1 s s1 → B1 s + B2 s1 ≤ BSeq s) :
    MiniExecBlockOk lib (seqMini b1 b2) cfg _dataBits _witBits Pre1 PostSeq BSeq :=
  fun hext => miniBlockOkFor_seq (_dataBits := _dataBits) (_witBits := _witBits)
    (h1 hext) (h2 hext) hMid hPost hB1 hBound

theorem miniExecBlockOk_ifJz {lib bThen bElse : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop} {Pre : MiniState → Prop}
    {Post : MiniState → MiniState → Prop} {BThen BElse BIf : MiniState → ℕ}
    (hThenOk : MiniExecBlockOk lib bThen cfg dataBits witBits
      (fun s => ∃ v vs cs s0, Pre s0 ∧ MiniMachineOk cfg Mut dataBits witBits s0 (v :: vs) cs ∧
        v = 0 ∧ s = { (miniPop s0).2 with pc := s.pc }) Post BThen)
    (hElseOk : MiniExecBlockOk lib bElse cfg dataBits witBits
      (fun s => ∃ v vs cs s0, Pre s0 ∧ MiniMachineOk cfg Mut dataBits witBits s0 (v :: vs) cs ∧
        v ≠ 0 ∧ s = { (miniPop s0).2 with pc := s.pc }) Post BElse)
    (hPrePop : ∀ s, Pre s → ∃ v vs cs, MiniMachineOk cfg Mut dataBits witBits s (v :: vs) cs ∧
      s.mem.length + 4 ≤ cfg.maxMem ∧ s.mem.length < 2 ^ cfg.W)
    (hPostPc : ∀ s0 s1 p2, Post s0 s1 → Post s0 { s1 with pc := p2 })
    (hPostSafe : ∀ s0 s1, Post s0 s1 → cfg.minAddr ≤ s1.mem.length ∧ s1.mem.length + 4 ≤ cfg.maxMem)
    (hBThen : ∀ s s', Pre s → BThen s' + 1 ≤ BIf s)
    (hBElse : ∀ s s', Pre s → BElse s' + 2 ≤ BIf s) :
    MiniExecBlockOk lib (ifJzMini bThen bElse) cfg dataBits witBits Pre
      (fun s0 s' => ∃ s1, s1 = { (miniPop s0).2 with pc := s1.pc } ∧ Post s1 s') BIf :=
  fun hext => miniBlockOkFor_ifJz (hThenOk hext) (hElseOk hext)
    hPrePop hPostPc hPostSafe hBThen hBElse

theorem miniExecBlockOk_while {lib condBlk bodyBlk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop}
    (Inv BodyPre Post : MiniState → Prop) (CondPost : MiniState → MiniState → Prop)
    (Var : MiniState → ℕ) (BCondMax BBodyMax : ℕ)
    (hCondOk : MiniExecBlockOk lib condBlk cfg dataBits witBits Inv CondPost (fun _ => BCondMax))
    (hBodyOk : MiniExecBlockOk lib bodyBlk cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => BBodyMax))
    (hCondOut : ∀ s s', Inv s → CondPost s s' →
      ∃ v vs cs, MiniMachineOk cfg Mut dataBits witBits s' (v :: vs) cs ∧
        s'.mem.length + 4 ≤ cfg.maxMem ∧ s'.mem.length < 2 ^ cfg.W ∧
        (v = 0 → Post { (miniPop s').2 with pc := s'.pc }) ∧
        (v ≠ 0 → BodyPre { (miniPop s').2 with pc := s'.pc } ∧
          Var { (miniPop s').2 with pc := s'.pc } ≤ Var s))
    (hBodySafe : ∀ sc s', BodyPre sc → Inv s' →
      cfg.minAddr ≤ s'.mem.length ∧ s'.mem.length + 4 ≤ cfg.maxMem)
    (hBodyPc : ∀ s p, BodyPre s → BodyPre { s with pc := p })
    (hVarPc : ∀ s p, Var { s with pc := p } = Var s)
    (hInvPc : ∀ s p, Inv s → Inv { s with pc := p })
    (hPostPc : ∀ s p, Post s → Post { s with pc := p })
    (hBodyPos : ∀ s, BodyPre s → 0 < Var s) :
    MiniExecBlockOk lib (whileMini condBlk bodyBlk) cfg dataBits witBits Inv
      (fun _ s' => Post s') (fun s => (Var s + 1) * (BCondMax + BBodyMax + 2)) :=
  fun hext => miniBlockOkFor_while Inv BodyPre Post CondPost Var BCondMax BBodyMax
    (hCondOk hext) (hBodyOk hext)
    hCondOut hBodySafe hBodyPc hVarPc hInvPc hPostPc hBodyPos

/-- Subroutine contract inside `lib` at `entryOff`, consuming `args` and pushing `res`. -/
def MiniSubSpec (sub lib : List MiniInstr) (entryOff : ℕ) (cfg : MiniCfg)
    (dataBits witBits : ℕ → Bool)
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
    PreMem ms.mem args →
    ms.mem.length + MemExtra args + 4 ≤ cfg.maxMem →
    (∀ ms' res, ms'.pc = r →
      MiniMachineOk cfg Mut dataBits witBits ms' (res ++ vs) cs →
      MemFrame cfg.M (fun _ => False) ms ms' →
      ms'.mem.length ≤ ms.mem.length + MemExtra args →
      PostMem ms.mem args ms'.mem res →
      MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms' b remFuel) →
    MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms b (TimeCost args + 1 + remFuel)

theorem miniSubSpec_mono_lib {sub lib1 lib2 : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hext : CodeExtends lib1 lib2)
    (h : MiniSubSpec sub lib1 entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost) :
    MiniSubSpec sub lib2 entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost :=
  ⟨le_trans h.1 hext.1, miniRelocatesTo_of_codeExtends h.2.1 hext,
    fun hc h2 => h.2.2 hc (codeExtends_trans hext h2)⟩

theorem miniSubSpec_of_execBlockOk {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (PreMem : List ℕ → List ℕ → Prop)
    (PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop)
    (MemExtra TimeCost : List ℕ → ℕ)
    (hLen : entryOff + sub.length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (sub ++ [⟨.ret, 0⟩]) lib entryOff)
    (hOk : ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib sub cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          PreMem s.mem args ∧ s.mem.length + MemExtra args + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + MemExtra args ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ PostMem s.mem args s'.mem res)
        (fun _ => TimeCost args)) :
    MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost := by
  refine ⟨hLen, hRel, fun {code ms b remFuel r args vs cs Mut} hc hext hpc hok hpre hmm hcont => ?_⟩
  have hrelCode := miniRelocatesTo_of_codeExtends hRel hext
  have hlenSub : entryOff + sub.length + 1 ≤ cfg.codeLen := by
    have := hext.1; omega
  have hrelSub : MiniRelocatesTo sub code entryOff := by
    refine ⟨by have := hrelCode.1; simp at this; omega, fun i hi => ?_⟩
    have hi' : i < (sub ++ ([⟨.ret, 0⟩] : List MiniInstr)).length := by simp; omega
    have hget := hrelCode.2 i hi'
    simpa [List.getElem_append_left hi] using hget
  have hiRet : code[entryOff + sub.length]? = some ⟨.ret, 0⟩ := by
    have hidx : sub.length < (sub ++ ([⟨.ret, 0⟩] : List MiniInstr)).length := by simp
    have hget := hrelCode.2 sub.length hidx
    simpa [shiftMiniLocal] using hget
  have hPreOk : MiniMachineOk cfg Mut dataBits witBits ms (args ++ vs) (r :: cs) ∧
      PreMem ms.mem args ∧ ms.mem.length + MemExtra args + 4 ≤ cfg.maxMem :=
    ⟨hok, hpre, hmm⟩
  rw [show TimeCost args + 1 + remFuel = TimeCost args + (1 + remFuel) by omega]
  refine (hOk Mut args vs r cs hext) hc hrelSub hlenSub hpc hPreOk ?_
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
  obtain ⟨_, hok2, hf2, hm2⟩ := miniMachineOk_callPop hok1
  let ms' := { (miniCallPop s1).2 with pc := r }
  have hstep : stepMini cfg.M cfg.wLen code s1 = Sum.inr ms' := by
    have hcodeRet : code[s1.pc]? = some ⟨.ret, 0⟩ := by rwa [hpc1]
    dsimp only [stepMini, ms']
    rw [hcodeRet]
    dsimp only [miniCallPop]
    rw [hrD]
  have hf2 : MemFrame cfg.M (fun _ => False) s1 ms' :=
    ⟨le_of_eq (by simp [ms', miniCallPop]), fun a _ _ _ => by simp [ms', miniCallPop]⟩
  have hfAll : MemFrame cfg.M (fun _ => False) ms ms' :=
    memFrame_trans hf1 hf2 (fun _ _ h => h)
  have hml2 : ms'.mem.length ≤ ms.mem.length + MemExtra args := by
    have : ms'.mem.length = s1.mem.length := by simp [ms', miniCallPop]
    omega
  rw [show (1 : ℕ) + remFuel = remFuel + 1 by omega]
  exact miniHaltsWith_step hsafe hstep
    (hcont ms' res rfl hok2 hfAll hml2 (by simpa [ms', miniCallPop] using hpost1))

theorem memFrame_callPush (M retPC pc' : ℕ) (s : MiniState) :
    MemFrame M (fun _ => False) s { miniCallPush M retPC s with pc := pc' } :=
  ⟨by simp [miniCallPush], fun a ha _ hne => by
    simp only [miniCallPush]
    rw [List.getElem?_set_ne hne.symm, List.getElem?_append_left ha]⟩

theorem miniBlockOk_call {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Mut : ℕ → Prop}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hPrePush : ∀ m a vs cs pc0, MiniMachineOk cfg Mut dataBits witBits
      { m with pc := pc0 } (a ++ vs) cs → PreMem m.mem a →
      PreMem (miniCallPush cfg.M (pc0 + 1) m).mem a)
    (hPostFrame : ∀ m0 m1 m2 a res,
      MemFrame cfg.M (fun _ => False) m0 m1 → MemFrame cfg.M (fun _ => False) m1 m2 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (args vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.call, entryOff⟩] cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) cs ∧
        PreMem s.mem args ∧ s.mem.length + MemExtra args + 6 ≤ cfg.maxMem)
      (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧
        s'.mem.length ≤ s.mem.length + MemExtra args + 2 ∧
        PostMem s.mem args s'.mem res)
      (fun _ => TimeCost args + 2) := by
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hok, hpre, hmm⟩ hcont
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
    dsimp only [stepMini, ms1]
    rw [hcodePc]
  have hpre1 : PreMem ms1.mem args := by
    have hmsEq : { ms with pc := ms.pc } = ms := by cases ms; rfl
    exact hPrePush ms args vs cs ms.pc (hmsEq ▸ hok) hpre
  have hmm1 : ms1.mem.length + MemExtra args + 4 ≤ cfg.maxMem := by
    have : ms1.mem.length = ms.mem.length + 2 := hm1
    omega
  have hcall := hSub.2.2 hc hext rfl hok1 hpre1 hmm1 (fun ms' res hpc' hok' hf2 hml2 hpost2 =>
    have hfAll : MemFrame cfg.M (fun _ => False) ms ms' :=
      memFrame_trans hf1 hf2 (fun _ _ h => h)
    have hpostOut : PostMem ms.mem args ms'.mem res := hPostFrame ms ms1 ms' args res hf1 hf2 hpost2
    have hmlOut : ms'.mem.length ≤ ms.mem.length + MemExtra args + 2 := by
      have : ms1.mem.length = ms.mem.length + 2 := hm1
      omega
    hcont ms' (by simpa [hpc] using hpc') ⟨res, hok', hfAll, hmlOut, hpostOut⟩)
  exact miniHaltsWith_mono (by dsimp only; omega) (miniHaltsWith_step hsafe hstep hcall)

end SubroutineLinking

section LocalFrames

/-- Mutable set extended with local frame `[fp .. fp + K)`. -/
def frameMut (Mut : ℕ → Prop) (fp K : ℕ) : ℕ → Prop :=
  fun a => Mut a ∨ (fp ≤ a ∧ a < fp + K)

/-- Local-frame invariant keeping `fp` at `[fp] ++ vs` below `extraVs`. -/
def MiniFrameOk (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (s : MiniState) (fp K : ℕ) (env : Fin K → ℕ) (extraVs vs cs : List ℕ) : Prop :=
  MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s (extraVs ++ [fp] ++ vs) cs ∧
  cfg.minAddr ≤ fp ∧ fp + K ≤ s.mem.length ∧
  ∀ i : Fin K, s.mem[fp + i.1]? = some (env i)

/-- Sequential list of `MiniInstr` blocks chained with `seqMini`. -/
def seqListMini : List (List MiniInstr) → List MiniInstr
  | [] => []
  | b :: bs => seqMini b (seqListMini bs)

/-- Single instruction wrapped for `seqListMini`. -/
def opMini (op : MiniOp) (imm : ℕ := 0) : List MiniInstr :=
  [⟨op, imm⟩]

@[simp]
theorem seqMini_nil_right (b : List MiniInstr) : seqMini b [] = b := by
  simp [seqMini, shiftMiniBlock]

@[simp]
theorem seqListMini_nil : seqListMini [] = [] := rfl

@[simp]
theorem seqListMini_cons (b : List MiniInstr) (bs : List (List MiniInstr)) :
    seqListMini (b :: bs) = seqMini b (seqListMini bs) := rfl

/-- Program popping top arg into local `i`, preserving `[fp]` below. -/
def storeArgProg (i : ℕ) : List MiniInstr :=
  seqListMini [opMini .swap, opMini .pick 1, opMini .pushConst i, opMini .add,
    opMini .swap, opMini .store]

/-- Program reading local `i` when `d` temporaries sit above `fp`. -/
def getLocalProg (d i : ℕ) : List MiniInstr :=
  seqListMini [opMini .pick d, opMini .pushConst i, opMini .add, opMini .load]

/-- Program popping top temporary (`d` remaining above `fp`) into local `i`. -/
def setLocalProg (d i : ℕ) : List MiniInstr :=
  seqListMini [opMini .pick (d + 1), opMini .pushConst i, opMini .add,
    opMini .swap, opMini .store]

/-- Sequence `k` arg-store steps `i = base .. base + k - 1`. -/
def storeArgsProg (base : ℕ) : ℕ → List MiniInstr
  | 0 => []
  | k + 1 => seqMini (storeArgProg base) (storeArgsProg (base + 1) k)

/-- Allocate `K`-word frame and store `nArgs` stack arguments into locals `0 .. nArgs - 1`. -/
def allocFrameProg (nArgs K : ℕ) : List MiniInstr :=
  seqMini (seqMini (opMini .pushConst K) (opMini .alloc)) (storeArgsProg 0 nArgs)

/-- Free `fp` beneath top return value `[res]`, leaving `[res] ++ vs`. -/
def freeFrameProg : List MiniInstr :=
  seqMini (opMini .swap) (opMini .pop)

theorem memFrame_preserve_lt {M : ℕ} {s0 s1 : MiniState}
    (hf : MemFrame M (fun _ => False) s0 s1) {a : ℕ} (ha : a < s0.mem.length) (hM : M < a) :
    s1.mem[a]? = s0.mem[a]? :=
  hf.2 a ha (fun h => h) (by omega)

theorem memFrame_frameMut_lt {M fp K : ℕ} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    (hf : MemFrame M (frameMut Mut fp K) s0 s1) {a : ℕ} (ha : a < s0.mem.length)
    (hnm : ¬ Mut a) (hlo : a < fp) (hM : M < a) :
    s1.mem[a]? = s0.mem[a]? := by
  refine hf.2 a ha ?_ (by omega)
  rintro (hm | hrange)
  · exact hnm hm
  · omega

theorem miniBlockOk_getLocal {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp K : ℕ} (env : Fin K → ℕ) (i : Fin K) (d : ℕ) (extraVs vs cs : List ℕ) :
    MiniBlockOk (getLocalProg d i.1) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env extraVs vs cs ∧
        extraVs.length = d ∧ s.mem.length + 12 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env (env i :: extraVs) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 8)
      (fun _ => 4) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hd, hmm⟩ hcont
  have hiW : i.1 < 2 ^ cfg.W := by
    have h1 := hfok.2.2.1; have h2 := cfg.hMaxW; omega
  have hMinGe := cfg.minAddr_ge
  dsimp only [MiniCfg.minAddr] at hMinGe
  have hfpMin : cfg.minAddr ≤ fp := hfok.2.1
  dsimp only [MiniCfg.minAddr] at hfpMin
  let P34 : MiniState → Prop := fun s =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s
        (i.1 :: fp :: extraVs ++ [fp] ++ vs) cs ∧
      s.mem.length + 8 ≤ cfg.maxMem ∧ fp + i.1 < 2 ^ cfg.W ∧
      s.mem[fp + i.1]? = some (env i)
  let Q34 : MiniState → MiniState → Prop := fun s s' =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s'
        (env i :: extraVs ++ [fp] ++ vs) cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 4
  have hSeq34 : MiniBlockOk (seqMini (opMini .add) (opMini .load)) cfg dataBits witBits P34 Q34
      (fun _ => 2) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) P34 Q34 (fun _ => 2)
      (miniBlockOk_binOp (op := .add) (Or.inl rfl) (cfg := cfg)
        (Mut := frameMut Mut fp K) (dataBits := dataBits) (witBits := witBits)
        (a := fp) (b := i.1) (extraVs ++ [fp] ++ vs) cs)
      (miniBlockOk_load (cfg := cfg) (Mut := frameMut Mut fp K)
        (dataBits := dataBits) (witBits := witBits) (addr := fp + i.1) (val := env i)
        (extraVs ++ [fp] ++ vs) cs)
      (fun _ ⟨hok, hmm0, hfpW, _⟩ => ⟨hok, by omega, hfpW⟩)
      (fun s s1 ⟨_, _, _, hmem⟩ ⟨hok1, hf1, hm1⟩ => by
        have hltI : fp + i.1 < s.mem.length :=
          lt_of_not_ge (fun hge => by simp [List.getElem?_eq_none hge] at hmem)
        exact ⟨hok1, by rw [hm1]; omega,
          (hf1.2 (fp + i.1) hltI (fun h => h) (by omega)).trans hmem⟩)
      (fun _ _ s2 _ ⟨_, hf1, hm1⟩ ⟨hok2, hf2, hm2⟩ =>
        ⟨hok2, memFrame_trans hf1 hf2 (fun _ _ h => h), by rw [hm2, hm1]⟩)
      (fun _ => by omega) (fun _ _ _ => by omega)
  let P234 : MiniState → Prop := fun s =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s
        (fp :: extraVs ++ [fp] ++ vs) cs ∧
      s.mem.length + 10 ≤ cfg.maxMem ∧ fp + i.1 < 2 ^ cfg.W ∧
      s.mem[fp + i.1]? = some (env i)
  let Q234 : MiniState → MiniState → Prop := fun s s' =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s'
        (env i :: extraVs ++ [fp] ++ vs) cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 6
  have hSeq234 : MiniBlockOk
      (seqMini (opMini .pushConst i.1) (seqMini (opMini .add) (opMini .load)))
      cfg dataBits witBits P234 Q234 (fun _ => 3) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) P234 Q234 (fun _ => 3)
      (miniBlockOk_pushConst (cfg := cfg) (Mut := frameMut Mut fp K)
        (dataBits := dataBits) (witBits := witBits) i.1 hiW (fp :: extraVs ++ [fp] ++ vs) cs)
      hSeq34
      (fun _ ⟨hok, hmm0, _, _⟩ => ⟨hok, by omega⟩)
      (fun s s1 ⟨_, _, hfpW, hmem⟩ ⟨hok1, hf1, hm1⟩ => by
        have hltI : fp + i.1 < s.mem.length :=
          lt_of_not_ge (fun hge => by simp [List.getElem?_eq_none hge] at hmem)
        exact ⟨hok1, by rw [hm1]; omega, hfpW,
          (hf1.2 (fp + i.1) hltI (fun h => h) (by omega)).trans hmem⟩)
      (fun _ _ s2 _ ⟨_, hf1, hm1⟩ ⟨hok2, hf2, hm2⟩ =>
        ⟨hok2, memFrame_trans hf1 hf2 (fun _ _ h => h), by rw [hm2, hm1]⟩)
      (fun _ => by omega) (fun _ _ _ => by omega)
  let PAll : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env extraVs vs cs ∧
      extraVs.length = d ∧ s.mem.length + 12 ≤ cfg.maxMem
  let QAll : MiniState → MiniState → Prop := fun s s' =>
    MiniFrameOk cfg Mut dataBits witBits s' fp K env (env i :: extraVs) vs cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 8
  have hSeqAll : MiniBlockOk (getLocalProg d i.1) cfg dataBits witBits PAll QAll (fun _ => 4) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) PAll QAll (fun _ => 4)
      (miniBlockOk_pick (cfg := cfg) (Mut := frameMut Mut fp K)
        (dataBits := dataBits) (witBits := witBits) d (extraVs ++ [fp] ++ vs) cs)
      hSeq234
      (fun _ ⟨hf0, _, _⟩ => ⟨hf0.1, by omega⟩)
      (fun s s1 ⟨hf0, _, _⟩ ⟨hok1, hf1, hm1⟩ => by
        have hdGet : (extraVs ++ [fp] ++ vs).getD d 0 = fp := by
          dsimp only [List.getD]
          simp only [List.append_assoc]
          rw [List.getElem?_append_right (by omega : extraVs.length ≤ d), hd, Nat.sub_self]
          rfl
        rw [hdGet] at hok1
        have hfpW : fp + i.1 < 2 ^ cfg.W := by have := hf0.2.2.1; have := cfg.hMaxW; omega
        have hltI : fp + i.1 < s.mem.length := by have := hf0.2.2.1; omega
        exact ⟨hok1, by rw [hm1]; omega, hfpW,
          (hf1.2 (fp + i.1) hltI (fun h => h) (by omega)).trans (hf0.2.2.2 i)⟩)
      (fun s _ s2 ⟨hf0, _, _⟩ ⟨_, hf1, hm1⟩ ⟨hok2, hf2, hm2⟩ => by
        have hfAll : MemFrame cfg.M (fun _ => False) s s2 :=
          memFrame_trans hf1 hf2 (fun _ _ h => h)
        refine ⟨⟨by simpa [List.cons_append] using hok2, hf0.2.1,
          le_trans hf0.2.2.1 hfAll.1, fun j => ?_⟩, hfAll, by rw [hm2, hm1]⟩
        have hltJ : fp + j.1 < s.mem.length := by have := hf0.2.2.1; omega
        exact (hfAll.2 (fp + j.1) hltJ (fun h => h) (by omega)).trans
          (hf0.2.2.2 j))
      (fun _ => by omega) (fun _ _ _ => by omega)
  exact hSeqAll hc hrel hlen hpc ⟨hfok, hd, hmm⟩ hcont

theorem miniBlockOk_setLocal {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp K : ℕ} (env : Fin K → ℕ) (i : Fin K) (v : ℕ) (d : ℕ) (extraVs vs cs : List ℕ) :
    MiniBlockOk (setLocalProg d i.1) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (v :: extraVs) vs cs ∧
        extraVs.length = d ∧ s.mem.length + 14 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (Function.update env i v)
        extraVs vs cs ∧ MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
        s'.mem.length = s.mem.length + 10)
      (fun _ => 5) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hd, hmm⟩ hcont
  have hiW : i.1 < 2 ^ cfg.W := by
    have h1 := hfok.2.2.1; have h2 := cfg.hMaxW; omega
  have hMinGe := cfg.minAddr_ge
  let P45 : MiniState → Prop := fun s =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s
        ((fp + i.1) :: v :: extraVs ++ [fp] ++ vs) cs ∧
      s.mem.length + 8 ≤ cfg.maxMem ∧ frameMut Mut fp K (fp + i.1)
  let Q45 : MiniState → MiniState → Prop := fun s s' =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s'
        (extraVs ++ [fp] ++ vs) cs ∧
      ∃ sm, MemFrame cfg.M (fun _ => False) s sm ∧ s'.mem = sm.mem.set (fp + i.1) v ∧
        s'.mem.length = s.mem.length + 4
  have hSeq45 : MiniBlockOk (seqMini (opMini .swap) (opMini .store)) cfg dataBits witBits P45 Q45
      (fun _ => 2) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) P45 Q45 (fun _ => 2)
      (miniBlockOk_swap (cfg := cfg) (Mut := frameMut Mut fp K)
        (dataBits := dataBits) (witBits := witBits) (a := v) (b := fp + i.1)
        (extraVs ++ [fp] ++ vs) cs)
      (miniBlockOk_store (cfg := cfg) (Mut := frameMut Mut fp K)
        (dataBits := dataBits) (witBits := witBits) (addr := fp + i.1) (val := v)
        (extraVs ++ [fp] ++ vs) cs)
      (fun _ ⟨hok, _⟩ => ⟨hok, by omega⟩)
      (fun _ s1 ⟨_, _, hmut⟩ ⟨hok1, _, hm1⟩ => ⟨hok1, by rw [hm1]; omega, hmut⟩)
      (fun _ _ s2 _ ⟨_, hf1, hm1⟩ ⟨hok2, _, hm2, hset⟩ =>
        ⟨hok2, _, hf1, hset, by rw [hm2, hm1]⟩)
      (fun _ => by omega) (fun _ _ _ => by omega)
  let P345 : MiniState → Prop := fun s =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s
        (i.1 :: fp :: v :: extraVs ++ [fp] ++ vs) cs ∧
      s.mem.length + 10 ≤ cfg.maxMem ∧ fp + i.1 < 2 ^ cfg.W ∧
      frameMut Mut fp K (fp + i.1)
  let Q345 : MiniState → MiniState → Prop := fun s s' =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s'
        (extraVs ++ [fp] ++ vs) cs ∧
      ∃ sm, MemFrame cfg.M (fun _ => False) s sm ∧ s'.mem = sm.mem.set (fp + i.1) v ∧
        s'.mem.length = s.mem.length + 6
  have hSeq345 : MiniBlockOk
      (seqMini (opMini .add) (seqMini (opMini .swap) (opMini .store)))
      cfg dataBits witBits P345 Q345 (fun _ => 3) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) P345 Q345 (fun _ => 3)
      (miniBlockOk_binOp (op := .add) (Or.inl rfl) (cfg := cfg)
        (Mut := frameMut Mut fp K) (dataBits := dataBits) (witBits := witBits)
        (a := fp) (b := i.1) (v :: extraVs ++ [fp] ++ vs) cs)
      hSeq45
      (fun _ ⟨hok, _, hfpW, _⟩ => ⟨hok, by omega, hfpW⟩)
      (fun _ s1 ⟨_, _, _, hmut⟩ ⟨hok1, _, hm1⟩ => ⟨hok1, by rw [hm1]; omega, hmut⟩)
      (fun _ _ s2 _ ⟨_, hf1, hm1⟩ ⟨hok2, sm, hfm, hset, hm2⟩ =>
        ⟨hok2, sm, memFrame_trans hf1 hfm (fun _ _ h => h), hset, by rw [hm2, hm1]⟩)
      (fun _ => by omega) (fun _ _ _ => by omega)
  let P2345 : MiniState → Prop := fun s =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s
        (fp :: v :: extraVs ++ [fp] ++ vs) cs ∧
      s.mem.length + 12 ≤ cfg.maxMem ∧ fp + i.1 < 2 ^ cfg.W ∧
      frameMut Mut fp K (fp + i.1)
  let Q2345 : MiniState → MiniState → Prop := fun s s' =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s'
        (extraVs ++ [fp] ++ vs) cs ∧
      ∃ sm, MemFrame cfg.M (fun _ => False) s sm ∧ s'.mem = sm.mem.set (fp + i.1) v ∧
        s'.mem.length = s.mem.length + 8
  have hSeq2345 : MiniBlockOk
      (seqMini (opMini .pushConst i.1)
        (seqMini (opMini .add) (seqMini (opMini .swap) (opMini .store))))
      cfg dataBits witBits P2345 Q2345 (fun _ => 4) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) P2345 Q2345 (fun _ => 4)
      (miniBlockOk_pushConst (cfg := cfg) (Mut := frameMut Mut fp K)
        (dataBits := dataBits) (witBits := witBits) i.1 hiW
        (fp :: v :: extraVs ++ [fp] ++ vs) cs)
      hSeq345
      (fun _ ⟨hok, _⟩ => ⟨hok, by omega⟩)
      (fun _ s1 ⟨_, _, hfpW, hmut⟩ ⟨hok1, _, hm1⟩ => ⟨hok1, by rw [hm1]; omega, hfpW, hmut⟩)
      (fun _ _ s2 _ ⟨_, hf1, hm1⟩ ⟨hok2, sm, hfm, hset, hm2⟩ =>
        ⟨hok2, sm, memFrame_trans hf1 hfm (fun _ _ h => h), hset, by rw [hm2, hm1]⟩)
      (fun _ => by omega) (fun _ _ _ => by omega)
  let PAll : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env (v :: extraVs) vs cs ∧
      extraVs.length = d ∧ s.mem.length + 14 ≤ cfg.maxMem
  let QAll : MiniState → MiniState → Prop := fun s s' =>
    MiniFrameOk cfg Mut dataBits witBits s' fp K (Function.update env i v)
      extraVs vs cs ∧ MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
      s'.mem.length = s.mem.length + 10
  have hSeqAll : MiniBlockOk (setLocalProg d i.1) cfg dataBits witBits PAll QAll (fun _ => 5) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) PAll QAll (fun _ => 5)
      (miniBlockOk_pick (cfg := cfg) (Mut := frameMut Mut fp K)
        (dataBits := dataBits) (witBits := witBits) (d + 1)
        (v :: extraVs ++ [fp] ++ vs) cs)
      hSeq2345
      (fun _ ⟨hf0, _⟩ => ⟨hf0.1, by omega⟩)
      (fun _ s1 ⟨hf0, _, _⟩ ⟨hok1, _, hm1⟩ => by
        have hdGet : (v :: extraVs ++ [fp] ++ vs).getD (d + 1) 0 = fp := by
          dsimp only [List.getD]
          simp only [List.cons_append, List.append_assoc, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega : extraVs.length ≤ d), hd, Nat.sub_self]
          rfl
        rw [hdGet] at hok1
        have hfpW : fp + i.1 < 2 ^ cfg.W := by have := hf0.2.2.1; have := cfg.hMaxW; omega
        exact ⟨hok1, by rw [hm1]; omega, hfpW, Or.inr ⟨by omega, by omega⟩⟩)
      (fun s _ s2 ⟨hf0, _, _⟩ ⟨_, hf1, hm1⟩ ⟨hok2, sm, hfm, hset, hm2⟩ => by
        have hfMid : MemFrame cfg.M (fun _ => False) s sm :=
          memFrame_trans hf1 hfm (fun _ _ h => h)
        have hFrameOut : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s2 := by
          refine ⟨by rw [hm2, hm1]; omega, fun a ha hna hneM => ?_⟩
          have hneAddr : a ≠ fp + i.1 := fun heq => hna ⟨by omega, by omega⟩
          have hmSet : s2.mem[a]? = sm.mem[a]? := by
            rw [hset, List.getElem?_set_ne hneAddr.symm]
          exact hmSet.trans (hfMid.2 a ha (fun h => h) hneM)
        refine ⟨⟨by simpa using hok2, hf0.2.1, by rw [hm2, hm1]; have := hf0.2.2.1; omega,
          fun j => ?_⟩, hFrameOut, by rw [hm2, hm1]⟩
        have hltSm : fp + i.1 < sm.mem.length := by
          have := hf0.2.2.1; have := hfMid.1; omega
        by_cases hji : j = i
        · subst hji; rw [hset, List.getElem?_set_self hltSm, Function.update_self]
        · have hne : fp + j.1 ≠ fp + i.1 := fun h => hji (Fin.ext (by omega))
          rw [hset, List.getElem?_set_ne hne.symm, Function.update_of_ne hji]
          have hltS : fp + j.1 < s.mem.length := by have := hf0.2.2.1; omega
          have hMinGe2 := cfg.minAddr_ge
          dsimp only [MiniCfg.minAddr] at hMinGe2
          have hfpMin := hf0.2.1
          exact (hfMid.2 (fp + j.1) hltS (fun h => h) (by omega)).trans
            (hf0.2.2.2 j))
      (fun _ => by omega) (fun _ _ _ => by omega)
  exact hSeqAll hc hrel hlen hpc ⟨hfok, hd, hmm⟩ hcont

theorem miniBlockOk_storeArg {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp K : ℕ} (env : Fin K → ℕ) (i : Fin K) (v : ℕ) (vs cs : List ℕ) :
    MiniBlockOk (storeArgProg i.1) cfg dataBits witBits
      (fun s => MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s (fp :: v :: vs) cs ∧
        cfg.minAddr ≤ fp ∧ fp + K ≤ s.mem.length ∧
        (∀ j : Fin K, s.mem[fp + j.1]? = some (env j)) ∧
        s.mem.length + 18 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K (Function.update env i v)
        [] vs cs ∧ MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
        s'.mem.length = s.mem.length + 14)
      (fun _ => 6) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hfpMin, hfpLen, hEnv, hmm⟩ hcont
  have hMinGe := cfg.minAddr_ge
  dsimp only [MiniCfg.minAddr] at hMinGe
  let PArg : MiniState → Prop := fun s =>
    MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s (fp :: v :: vs) cs ∧
      cfg.minAddr ≤ fp ∧ fp + K ≤ s.mem.length ∧
      (∀ j : Fin K, s.mem[fp + j.1]? = some (env j)) ∧
      s.mem.length + 18 ≤ cfg.maxMem
  let QArg : MiniState → MiniState → Prop := fun s s' =>
    MiniFrameOk cfg Mut dataBits witBits s' fp K (Function.update env i v)
      [] vs cs ∧ MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
      s'.mem.length = s.mem.length + 14
  have hSeq : MiniBlockOk (storeArgProg i.1) cfg dataBits witBits PArg QArg (fun _ => 6) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) PArg QArg (fun _ => 6)
      (miniBlockOk_swap (cfg := cfg) (Mut := frameMut Mut fp K)
        (dataBits := dataBits) (witBits := witBits) (a := v) (b := fp) vs cs)
      (miniBlockOk_setLocal (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) env i v 0 [] vs cs)
      (fun _ ⟨hok0, _⟩ => ⟨hok0, by omega⟩)
      (fun s s1 ⟨_, hfpMin0, hfpLen0, hEnv0, hmm0⟩ ⟨hok1, hf1, hm1⟩ => by
        dsimp only [MiniCfg.minAddr] at hfpMin0
        refine ⟨⟨by simpa using hok1, hfpMin0, by rw [hm1]; omega, fun j => ?_⟩, rfl,
          by rw [hm1]; omega⟩
        have hjK := j.2
        have hlt : fp + j.1 < s.mem.length := by omega
        exact (hf1.2 (fp + j.1) hlt (fun h => h) (by omega)).trans (hEnv0 j))
      (fun s _ s2 ⟨_, _, _, _, _⟩ ⟨_, hf1, hm1⟩ ⟨hfok2, hf2, hm2⟩ => by
        have hfAll : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s2 :=
          memFrame_trans (memFrame_shrinkMut (fun _ _ => False.elim) hf1) hf2 (fun _ _ h => h)
        exact ⟨hfok2, hfAll, by rw [hm2, hm1]⟩)
      (fun _ => by omega) (fun _ _ _ => by omega)
  exact hSeq hc (by simpa [storeArgProg, seqListMini] using hrel)
    (by simpa [storeArgProg, seqListMini] using hlen) hpc
    ⟨hok, hfpMin, hfpLen, hEnv, hmm⟩
    (fun ms' hpc' hp' => hcont ms' (by simpa [storeArgProg, seqListMini] using hpc') hp')

theorem miniBlockOk_storeArgs {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp K base : ℕ} (env : Fin K → ℕ) (args : List ℕ) (vs cs : List ℕ)
    (hbase : base + args.length ≤ K) :
    MiniBlockOk (storeArgsProg base args.length) cfg dataBits witBits
      (fun s => MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s (fp :: args ++ vs) cs ∧
        cfg.minAddr ≤ fp ∧ fp + K ≤ s.mem.length ∧
        (∀ j : Fin K, s.mem[fp + j.1]? = some (env j)) ∧
        s.mem.length + 14 * args.length + 4 ≤ cfg.maxMem)
      (fun s s' =>
        let env' : Fin K → ℕ := fun j =>
          if h : base ≤ j.1 ∧ j.1 < base + args.length then
            args[j.1 - base]'(by omega)
          else env j
        MiniFrameOk cfg Mut dataBits witBits s' fp K env' [] vs cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
        s'.mem.length = s.mem.length + 14 * args.length)
      (fun _ => 6 * args.length) := by
  induction args generalizing base env with
  | nil =>
    simp only [List.length_nil, storeArgsProg, Nat.mul_zero, Nat.add_zero]
    let PNil : MiniState → Prop := fun s =>
      MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s (fp :: [] ++ vs) cs ∧
        cfg.minAddr ≤ fp ∧ fp + K ≤ s.mem.length ∧
        (∀ j : Fin K, s.mem[fp + j.1]? = some (env j)) ∧
        s.mem.length + 4 ≤ cfg.maxMem
    let QNil : MiniState → MiniState → Prop := fun s s' =>
      let env' : Fin K → ℕ := fun j =>
        if h : base ≤ j.1 ∧ j.1 < base then ([] : List ℕ)[j.1 - base]'(by omega) else env j
      MiniFrameOk cfg Mut dataBits witBits s' fp K env' [] vs cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
      s'.mem.length = s.mem.length
    intro code off ms b0 remFuel hc hrel hlen hpc hp hcont
    exact miniBlockOk_mono (_dataBits := dataBits) (_witBits := witBits)
      (Pre' := PNil) (Post' := QNil) (Cost' := fun _ => 0)
      (fun _ _ => trivial)
      (fun _ s' ⟨hok, hfpMin, hfpLen, hEnv, _⟩ hs' => by
        rcases hs' with rfl
        refine ⟨⟨by simpa using hok, hfpMin, hfpLen, fun j => ?_⟩,
          memFrame_refl cfg.M _ _, rfl⟩
        dsimp only
        split_ifs with h
        · omega
        · exact hEnv j)
      (fun _ _ => le_refl _) (miniBlockOk_nop (_dataBits := dataBits) (_witBits := witBits)) hc
      (by simpa only [List.length_nil, storeArgsProg] using hrel)
      (by simpa only [List.length_nil, storeArgsProg] using hlen) hpc
      (by simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using hp)
      (fun ms' hpc' hp' => hcont ms'
        (by simpa only [List.length_nil, storeArgsProg] using hpc')
        (by simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using hp'))
  | cons a rest ih =>
    simp only [List.length_cons, storeArgsProg]
    let PCons : MiniState → Prop := fun s =>
      MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s (fp :: (a :: rest) ++ vs) cs ∧
        cfg.minAddr ≤ fp ∧ fp + K ≤ s.mem.length ∧
        (∀ j : Fin K, s.mem[fp + j.1]? = some (env j)) ∧
        s.mem.length + 14 * (rest.length + 1) + 4 ≤ cfg.maxMem
    let QCons : MiniState → MiniState → Prop := fun s s' =>
      let env' : Fin K → ℕ := fun j =>
        if h : base ≤ j.1 ∧ j.1 < base + (rest.length + 1) then
          (a :: rest)[j.1 - base]'(by simp only [List.length_cons]; omega)
        else env j
      MiniFrameOk cfg Mut dataBits witBits s' fp K env' [] vs cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
      s'.mem.length = s.mem.length + 14 * (rest.length + 1)
    intro code off ms b0 remFuel hc hrel hlen hpc hp hcont
    exact miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
      PCons QCons (fun _ => 6 * (rest.length + 1))
      (miniBlockOk_storeArg (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) env ⟨base, by simp at hbase; omega⟩
        a (rest ++ vs) cs)
      (ih (base := base + 1) (Function.update env ⟨base, by simp at hbase; omega⟩ a)
        (by simp at hbase; omega))
      (fun _ h0 => by
        rcases h0 with ⟨hok, hmin, hlen, henv, hmm⟩
        exact ⟨by simpa [List.cons_append] using hok, hmin, hlen, henv, by omega⟩)
      (fun _ s1 h0 h1 => by
        rcases h0 with ⟨_, _, _, _, hmm0⟩
        rcases h1 with ⟨hfok1, _, hm1⟩
        exact ⟨by simpa [MiniFrameOk, List.cons_append] using hfok1.1, hfok1.2.1, hfok1.2.2.1,
          hfok1.2.2.2, by rw [hm1]; omega⟩)
      (fun _ _ s2 _ hp1 hp2 => by
        rcases hp1 with ⟨_, hf1, hm1⟩
        rcases hp2 with ⟨hfok2, hf2, hm2⟩
        have hfAll : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) _ s2 :=
          memFrame_trans hf1 hf2 (fun _ _ h => h)
        refine ⟨⟨hfok2.1, hfok2.2.1, hfok2.2.2.1, fun j => ?_⟩, hfAll, by
          rw [hm2, hm1]; omega⟩
        rw [hfok2.2.2.2 j]
        dsimp only
        split_ifs with h1 h2 h2
        · have hj : j.1 - base = (j.1 - (base + 1)) + 1 := by omega
          simp [hj]
        · omega
        · have : j.1 = base := by omega
          have hjFin : j = ⟨base, by simp at hbase; omega⟩ := Fin.ext this
          simp [hjFin, Function.update_self]
        · have hne : j ≠ ⟨base, by simp at hbase; omega⟩ := fun heq => by
            have hval : j.1 = base := congrArg Fin.val heq
            omega
          simp [Function.update_of_ne hne])
      (fun _ => by omega) (fun _ _ _ => by omega) hc
      (by simpa only [List.length_cons, storeArgsProg] using hrel)
      (by simpa only [List.length_cons, storeArgsProg] using hlen) hpc hp
      (fun ms' hpc' hp' => hcont ms'
        (by simpa only [List.length_cons, storeArgsProg] using hpc') hp')

theorem miniBlockOk_allocFrame {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    (args : List ℕ) (K : ℕ) (hLe : args.length ≤ K) (vs cs : List ℕ) :
    MiniBlockOk (allocFrameProg args.length K) cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) cs ∧
        s.mem.length + K + 14 * args.length + 8 ≤ cfg.maxMem)
      (fun s s' =>
        let fp := s.mem.length + 2
        let env0 : Fin K → ℕ := fun j =>
          if h : j.1 < args.length then args[j.1]'h else 0
        MiniFrameOk cfg Mut dataBits witBits s' fp K env0 [] vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧
        s'.mem.length = s.mem.length + K + 4 + 14 * args.length ∧
        fp = s.mem.length + 2)
      (fun _ => 2 + 6 * args.length) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hok, hmm⟩ hcont
  have hKW : K < 2 ^ cfg.W := by have := cfg.hMaxW; omega
  let PPA : MiniState → Prop := fun s =>
    MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) cs ∧
      s.mem.length + K + 6 ≤ cfg.maxMem
  let QPA : MiniState → MiniState → Prop := fun s s' =>
    MiniMachineOk cfg (frameMut Mut (s.mem.length + 2) K) dataBits witBits s'
        ((s.mem.length + 2) :: args ++ vs) cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧
      s'.mem.length = s.mem.length + K + 4 ∧
      ∀ i, i < K → s'.mem[s.mem.length + 2 + i]? = some 0
  have hPA : MiniBlockOk (seqMini (opMini .pushConst K) (opMini .alloc)) cfg dataBits witBits
      PPA QPA (fun _ => 2) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) PPA QPA (fun _ => 2)
      (miniBlockOk_pushConst (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) K hKW (args ++ vs) cs)
      (miniBlockOk_alloc (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (n := K) (args ++ vs) cs)
      (fun _ ⟨hok0, _⟩ => ⟨hok0, by omega⟩)
      (fun _ s1 ⟨_, hmm0⟩ ⟨hok1, _, hm1⟩ => ⟨hok1, by rw [hm1]; omega⟩)
      (fun s _ s2 _ ⟨_, hf1, hm1⟩ ⟨hok2, hf2, hm2, hz2⟩ => by
        have hfAll : MemFrame cfg.M (fun _ => False) s s2 :=
          memFrame_trans hf1 hf2 (fun _ _ h => h)
        have hok2' : MiniMachineOk cfg (frameMut Mut (s.mem.length + 2) K) dataBits witBits s2
            ((s.mem.length + 2) :: args ++ vs) cs := by
          rw [hm1] at hok2; exact hok2
        refine ⟨hok2', hfAll, by rw [hm2, hm1]; omega, by simpa [hm1] using hz2⟩)
      (fun _ => by omega) (fun _ _ _ => by omega)
  let PAll : MiniState → Prop := fun s =>
    MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) cs ∧
      s.mem.length + K + 14 * args.length + 8 ≤ cfg.maxMem ∧ s.mem.length = ms.mem.length
  let QAll : MiniState → MiniState → Prop := fun s s' =>
    let fp := s.mem.length + 2
    let env0 : Fin K → ℕ := fun j =>
      if h : j.1 < args.length then args[j.1]'h else 0
    MiniFrameOk cfg Mut dataBits witBits s' fp K env0 [] vs cs ∧
    MemFrame cfg.M (fun _ => False) s s' ∧
    s'.mem.length = s.mem.length + K + 4 + 14 * args.length ∧
    fp = s.mem.length + 2
  have hAll : MiniBlockOk (allocFrameProg args.length K) cfg dataBits witBits PAll QAll
      (fun _ => 2 + 6 * args.length) :=
    miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits)
      PAll QAll (fun _ => 2 + 6 * args.length) hPA
      (miniBlockOk_storeArgs (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := ms.mem.length + 2) (K := K) (base := 0)
        (fun _ => 0) args vs cs (by simpa using hLe))
      (fun _ ⟨hok0, hmm0, _⟩ => ⟨hok0, by omega⟩)
      (fun _ s1 ⟨hok0, hmm0, hmEq⟩ ⟨hok1, _, hm1, hz1⟩ => by
        rw [hmEq] at hok1 hm1 hz1
        refine ⟨hok1, by have := hok0.hLen; omega, by rw [hm1]; omega,
          fun j => hz1 j.1 j.2, by rw [hm1]; omega⟩)
      (fun s s1 s2 ⟨_, _, hmEq⟩ ⟨_, hf1, hm1, _⟩ ⟨hfok2, hf2, hm2⟩ => by
        have hfOut : MemFrame cfg.M (fun _ => False) s s2 := by
          refine ⟨by rw [hm2, hm1]; omega, fun a ha _ hneM => ?_⟩
          have hlt1 : a < s1.mem.length := by rw [hm1]; omega
          have hnot : ¬ (ms.mem.length + 2 ≤ a ∧ a < ms.mem.length + 2 + K) := by omega
          exact (hf2.2 a hlt1 hnot hneM).trans (hf1.2 a ha (fun h => h) hneM)
        rw [← hmEq] at hfok2
        refine ⟨⟨hfok2.1, hfok2.2.1, hfok2.2.2.1, fun j => ?_⟩, hfOut,
          by rw [hm2, hm1], rfl⟩
        rw [hfok2.2.2.2 j]
        simp)
      (fun _ => by omega) (fun _ _ _ => by omega)
  exact hAll hc hrel hlen hpc ⟨hok, hmm, rfl⟩ hcont

theorem miniBlockOk_freeFrame {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp K : ℕ} (env : Fin K → ℕ) (res : ℕ) (vs cs : List ℕ)
    (hBound : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp) :
    MiniBlockOk freeFrameProg cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [res] vs cs ∧
        s.mem.length + 8 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' (res :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 4)
      (fun _ => 2) := by
  let PFree : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [res] vs cs ∧
      s.mem.length + 8 ≤ cfg.maxMem
  let QFree : MiniState → MiniState → Prop := fun s s' =>
    MiniMachineOk cfg Mut dataBits witBits s' (res :: vs) cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 4
  intro code off ms b0 remFuel hc hrel hlen hpc hp hcont
  exact miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) PFree QFree (fun _ => 2)
    (miniBlockOk_swap (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (a := fp) (b := res) vs cs)
    (miniBlockOk_pop (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (v := fp) (res :: vs) cs)
    (fun _ ⟨hf0, _⟩ => ⟨by simpa using hf0.1, by omega⟩)
    (fun _ s1 ⟨_, hmm⟩ ⟨hok1, _, hm1⟩ => ⟨hok1, by rw [hm1]; omega⟩)
    (fun s _ s2 ⟨hf0, _⟩ ⟨_, hf1, hm1⟩ ⟨hok2, hf2, hm2⟩ => by
      have hfAll : MemFrame cfg.M (fun _ => False) s s2 :=
        memFrame_trans hf1 hf2 (fun _ _ h => h)
      have hB : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < s2.mem.length := by
        intro a ha
        have hb := hBound a ha
        have := hfAll.1; have := hf0.2.2.1; omega
      exact ⟨miniMachineOk_shrinkMut (fun _ ha => Or.inl ha) hB hok2, hfAll, by rw [hm2, hm1]⟩)
    (fun _ => by omega) (fun _ _ _ => by omega) hc
    (by simpa only [freeFrameProg, opMini] using hrel)
    (by simpa only [freeFrameProg, opMini, seqMini_length, List.length_singleton] using hlen)
    hpc hp
    (fun ms' hpc' hp' => hcont ms'
      (by simpa only [freeFrameProg, opMini, seqMini_length, List.length_singleton] using hpc') hp')

end LocalFrames

section FrameCombinators

theorem miniExecBlockOk_seqWith {lib b1 b2 : List MiniInstr} {cfg : MiniCfg}
    {_dataBits _witBits : ℕ → Bool}
    (Pre1 : MiniState → Prop) (PostSeq : MiniState → MiniState → Prop) (BSeq : MiniState → ℕ)
    {Pre : MiniState → Prop} {Mid : MiniState → MiniState → Prop}
    {Post : MiniState → MiniState → MiniState → Prop} {B1 B2 : MiniState → ℕ}
    (h1 : MiniExecBlockOk lib b1 cfg _dataBits _witBits Pre1 Mid B1)
    (h2 : ∀ s0, Pre s0 →
      MiniExecBlockOk lib b2 cfg _dataBits _witBits (Mid s0) (Post s0) B2)
    (hPre : ∀ s, Pre s → Pre1 s)
    (_hMid : ∀ s s1, Pre s → Mid s s1 → Mid s s1)
    (hPost : ∀ s s1 s2, Pre s → Mid s s1 → Post s s1 s2 → PostSeq s s2)
    (hB1 : ∀ s, Pre s → B1 s ≤ BSeq s)
    (hBound : ∀ s s1, Pre s → Mid s s1 → B1 s + B2 s1 ≤ BSeq s) :
    MiniExecBlockOk lib (seqMini b1 b2) cfg _dataBits _witBits Pre PostSeq BSeq := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc hPre0 hcont
  let P0 : MiniState → Prop := fun s => s = ms ∧ Pre s
  let M0 : MiniState → MiniState → Prop := fun s s1 => s = ms ∧ Pre s ∧ Mid s s1
  let h1' : MiniExecBlockOk lib b1 cfg _dataBits _witBits P0 M0 B1 :=
    miniExecBlockOk_mono
      (fun s ⟨heq, hs⟩ => hPre s hs)
      (fun s s1 ⟨heq, hs⟩ hm => ⟨heq, hs, hm⟩)
      (fun _ _ => le_rfl) h1
  let h2' : MiniExecBlockOk lib b2 cfg _dataBits _witBits
      (fun s1 => ∃ s0, M0 s0 s1) (fun s1 s2 => ∃ s0, M0 s0 s1 ∧ Post s0 s1 s2) B2 := by
    intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨s0, heq0, hs0, hm0⟩ hcont'
    exact h2 s0 hs0 hext' hc' hrel' hlen' hpc' hm0
      (fun ms2 hpc2 hp2 => hcont' ms2 hpc2 ⟨s0, ⟨heq0, hs0, hm0⟩, hp2⟩)
  exact miniExecBlockOk_seq (PostSeq := PostSeq) (BSeq := BSeq) h1' h2'
    (fun s _ _ hm0 => ⟨s, hm0⟩)
    (fun s s1 s2 hs hm0 hp => by
      rcases hs with ⟨heqS, hs⟩
      rcases hp with ⟨s0, ⟨heq0, _, _⟩, hp2⟩
      subst heqS
      subst heq0
      exact hPost s0 s1 s2 hs hm0.2.2 hp2)
    (fun s hs => hB1 s hs.2)
    (fun s s1 hs hm0 => hBound s s1 hs.2 hm0.2.2)
    hext hc hrel hlen hpc ⟨rfl, hPre0⟩ hcont

theorem miniFrameOk_of_execBlockOk {lib blk : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    {env : Fin K → ℕ} {stk1 stk2 vs cs : List ℕ}
    {P : MiniState → Prop} {Q : MiniState → MiniState → Prop} {Cost : MiniState → ℕ}
    (hOk : MiniExecBlockOk lib blk cfg dataBits witBits
      (fun s => MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits
        s (stk1 ++ [fp] ++ vs) cs ∧ P s)
      (fun s s' => MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits
        s' (stk2 ++ [fp] ++ vs) cs ∧ MemFrame cfg.M (fun _ => False) s s' ∧ Q s s')
      Cost) :
    MiniExecBlockOk lib blk cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env stk1 vs cs ∧ P s)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env stk2 vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ Q s s')
      Cost := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hP⟩ hcont
  refine hOk hext hc hrel hlen hpc ⟨hfok.1, hP⟩ (fun ms' hpc' ⟨hok', hf', hQ⟩ => ?_)
  have hMinGe := cfg.minAddr_ge
  have hfpMin := hfok.2.1
  have hfpLen : fp + K ≤ ms'.mem.length := le_trans hfok.2.2.1 hf'.1
  have henv' : ∀ j : Fin K, ms'.mem[fp + j.1]? = some (env j) := by
    intro j
    have hjLt : fp + j.1 < ms.mem.length := by have := hfok.2.2.1; omega
    exact (hf'.2 (fp + j.1) hjLt (fun h => h) (by omega)).trans (hfok.2.2.2 j)
  exact hcont ms' hpc' ⟨⟨hok', hfpMin, hfpLen, henv'⟩, hf', hQ⟩

theorem miniFrameOk_pushConst {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) (c : ℕ) (stk vs cs : List ℕ) (hcW : c < 2 ^ cfg.W) :
    MiniExecBlockOk lib [⟨.pushConst, c⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env (c :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_pushConst (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (c := c) hcW (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨h0, h1⟩ fun ms' hpc' ⟨h2, h3, h4⟩ =>
        hcont ms' hpc' ⟨by simpa [List.cons_append] using h2, h3, h4⟩)

theorem miniFrameOk_pop {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) {v : ℕ} (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.pop, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (v :: stk) vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env stk vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_pop (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (v := v) (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨by simpa [List.cons_append] using h0, h1⟩ hcont)

theorem miniFrameOk_pick {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) (d : ℕ) (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.pick, d⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env
        ((stk ++ [fp] ++ vs).getD d 0 :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_pick (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) d (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨h0, h1⟩ fun ms' hpc' ⟨h2, h3, h4⟩ =>
        hcont ms' hpc' ⟨by simpa [List.cons_append] using h2, h3, h4⟩)

theorem miniFrameOk_swap {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) {a b : ℕ} (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.swap, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (b :: a :: stk) vs cs ∧
        s.mem.length + 6 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env (a :: b :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 4)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_swap (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (a := a) (b := b) (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨by simpa [List.cons_append] using h0, by omega⟩
      fun ms' hpc' ⟨h2, h3, h4⟩ =>
        hcont ms' hpc' ⟨by simpa [List.cons_append] using h2, h3, h4⟩)

theorem miniFrameOk_binOp {lib : List MiniInstr} {op : MiniOp}
    (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod ∨ op = .band ∨
      op = .bxor ∨ op = .bor ∨ op = .shl ∨ op = .shr ∨ op = .lt ∨ op = .eq)
    {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) {a b : ℕ} (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨op, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (b :: a :: stk) vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem ∧ MiniBinSafe op cfg.W a b)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env
        (miniBinEval op a b :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_binOp hop (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (a := a) (b := b) (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨by simpa [List.cons_append] using h0, h1⟩ fun ms' hpc' ⟨h2, h3, h4⟩ =>
        hcont ms' hpc' ⟨by simpa [List.cons_append] using h2, h3, h4⟩)

theorem miniFrameOk_clog2 {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) {a : ℕ} (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.clog2, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (a :: stk) vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env
        (Nat.clog 2 a :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_clog2 (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (a := a) (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨by simpa [List.cons_append] using h0, h1⟩ fun ms' hpc' ⟨h2, h3, h4⟩ =>
        hcont ms' hpc' ⟨by simpa [List.cons_append] using h2, h3, h4⟩)

theorem miniFrameOk_dataLen {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.dataLen, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env (cfg.M :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_dataLen (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨h0, h1⟩ fun ms' hpc' ⟨h2, h3, h4⟩ =>
        hcont ms' hpc' ⟨by simpa [List.cons_append] using h2, h3, h4⟩)

theorem miniFrameOk_witLen {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.witLen, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env (cfg.wLen :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_witLen (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨h0, h1⟩ fun ms' hpc' ⟨h2, h3, h4⟩ =>
        hcont ms' hpc' ⟨by simpa [List.cons_append] using h2, h3, h4⟩)

theorem miniFrameOk_witBit {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) {idx : ℕ} (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.witBit, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (idx :: stk) vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env
        ((if idx < cfg.wLen then (if witBits idx then 1 else 0) else 0) :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_witBit (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (idx := idx) (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨by simpa [List.cons_append] using h0, h1⟩ fun ms' hpc' ⟨h2, h3, h4⟩ =>
        hcont ms' hpc' ⟨by simpa [List.cons_append] using h2, h3, h4⟩)

theorem miniFrameOk_load {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) {addr val : ℕ} (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.load, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (addr :: stk) vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem ∧ s.mem[addr]? = some val)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env (val :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 2)
      (fun _ => 1) := by
  refine miniFrameOk_of_execBlockOk (fun {code} _ off ms b0 remFuel hc hrel hlen hpc
      ⟨h0, h1⟩ hcont =>
    miniBlockOk_load (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (addr := addr) (val := val)
      (stk ++ [fp] ++ vs) cs
      hc hrel hlen hpc ⟨by simpa [List.cons_append] using h0, h1⟩ fun ms' hpc' ⟨h2, h3, h4⟩ =>
        hcont ms' hpc' ⟨by simpa [List.cons_append] using h2, h3, h4⟩)

theorem miniFrameOk_store {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) {addr val : ℕ} (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.store, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (val :: addr :: stk) vs cs ∧
        s.mem.length + 4 ≤ cfg.maxMem ∧ Mut addr ∧ ¬ (fp ≤ addr ∧ addr < fp + K))
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env stk vs cs ∧
        MemFrame cfg.M Mut s s' ∧ s'.mem.length = s.mem.length ∧
        s'.mem = s.mem.set addr val)
      (fun _ => 1) := by
  intro code _ off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hmm, hmut, hnout⟩ hcont
  refine miniBlockOk_store (cfg := cfg) (Mut := frameMut Mut fp K)
    (dataBits := dataBits) (witBits := witBits) (addr := addr) (val := val) (stk ++ [fp] ++ vs) cs
    hc hrel hlen hpc ⟨by simpa [List.cons_append] using hfok.1, hmm, Or.inl hmut⟩
    (fun ms' hpc' ⟨hok', hf', hlen', hset'⟩ => ?_)
  have henv' : ∀ j : Fin K, ms'.mem[fp + j.1]? = some (env j) := by
    intro j
    have hjLt : fp + j.1 < ms.mem.length := by have := hfok.2.2.1; omega
    have hne : fp + j.1 ≠ addr := fun heq => hnout ⟨by omega, by omega⟩
    rw [hset', List.getElem?_set_ne hne.symm]
    exact hfok.2.2.2 j
  have hfMut : MemFrame cfg.M Mut ms ms' := by
    refine ⟨hf'.1, fun a _ hnm _ => ?_⟩
    have hne : a ≠ addr := fun heq => hnm (heq ▸ hmut)
    rw [hset', List.getElem?_set_ne hne.symm]
  exact hcont ms' hpc' ⟨⟨hok', hfok.2.1, le_trans hfok.2.2.1 hf'.1, henv'⟩,
    hfMut, hlen', hset'⟩

theorem miniFrameOk_alloc {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) {n : ℕ} (stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.alloc, 0⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (n :: stk) vs cs ∧
        s.mem.length + n + 4 ≤ cfg.maxMem)
      (fun s s' =>
        let ptr := s.mem.length
        let Mut' := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
        MiniFrameOk cfg Mut' dataBits witBits s' fp K env (ptr :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧
        s'.mem.length = s.mem.length + n + 2 ∧
        ∀ i, i < n → s'.mem[ptr + i]? = some 0)
      (fun _ => 1) := by
  intro code _ off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hmm⟩ hcont
  refine miniBlockOk_alloc (cfg := cfg) (Mut := frameMut Mut fp K)
    (dataBits := dataBits) (witBits := witBits) (n := n) (stk ++ [fp] ++ vs) cs
    hc hrel hlen hpc ⟨by simpa [List.cons_append] using hfok.1, hmm⟩
    (fun ms' hpc' ⟨hok', hf', hlen', hz'⟩ => ?_)
  have hMinGe := cfg.minAddr_ge
  have henv' : ∀ j : Fin K, ms'.mem[fp + j.1]? = some (env j) := by
    intro j
    have hjLt : fp + j.1 < ms.mem.length := by have := hfok.2.2.1; omega
    exact (hf'.2 (fp + j.1) hjLt (fun h => h) (by have := hfok.2.1; omega)).trans
      (hfok.2.2.2 j)
  let ptr := ms.mem.length
  let Mut' : ℕ → Prop := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + n)
  have hSub : ∀ a, frameMut Mut' fp K a →
      (frameMut Mut fp K a ∨ (ptr ≤ a ∧ a < ptr + n)) := by
    rintro a ((hm | hr) | hfp)
    · exact Or.inl (Or.inl hm)
    · exact Or.inr hr
    · exact Or.inl (Or.inr hfp)
  have hB : ∀ a, frameMut Mut' fp K a → cfg.minAddr ≤ a ∧ a < ms'.mem.length := by
    intro a ha
    have := hok'.hMutBound a (hSub a ha)
    exact this
  have hok'' := miniMachineOk_shrinkMut hSub hB hok'
  exact hcont ms' hpc'
    ⟨⟨by simpa [List.cons_append] using hok'', hfok.2.1, le_trans hfok.2.2.1 hf'.1, henv'⟩,
      hf', hlen', hz'⟩

theorem miniFrameOk_getLocal {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) (i : Fin K) (stk vs cs : List ℕ) :
    MiniExecBlockOk lib (getLocalProg stk.length i.1) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
        s.mem.length + 12 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K env (env i :: stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 8)
      (fun _ => 4) := by
  intro code _ off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hmm⟩ hcont
  exact miniBlockOk_getLocal env i stk.length stk vs cs hc hrel hlen hpc ⟨hfok, rfl, hmm⟩ hcont

theorem miniFrameOk_setLocal {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    (env : Fin K → ℕ) (i : Fin K) {v : ℕ} (stk vs cs : List ℕ) :
    MiniExecBlockOk lib (setLocalProg stk.length i.1) cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (v :: stk) vs cs ∧
        s.mem.length + 14 ≤ cfg.maxMem)
      (fun s s' => MiniFrameOk cfg Mut dataBits witBits s' fp K
        (Function.update env i v) stk vs cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' ∧
        s'.mem.length = s.mem.length + 10)
      (fun _ => 5) := by
  intro code _ off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hmm⟩ hcont
  exact miniBlockOk_setLocal env i v stk.length stk vs cs hc hrel hlen hpc
    ⟨hfok, rfl, hmm⟩ hcont

theorem miniFrameOk_call {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp K : ℕ}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hPrePush : ∀ m a vs0 cs0 pc0, MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits
      { m with pc := pc0 } (a ++ vs0) cs0 → PreMem m.mem a →
      PreMem (miniCallPush cfg.M (pc0 + 1) m).mem a)
    (hPostFrame : ∀ m0 m1 m2 a res,
      MemFrame cfg.M (fun _ => False) m0 m1 → MemFrame cfg.M (fun _ => False) m1 m2 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (env : Fin K → ℕ) (args stk vs cs : List ℕ) :
    MiniExecBlockOk lib [⟨.call, entryOff⟩] cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env (args ++ stk) vs cs ∧
        PreMem s.mem args ∧ s.mem.length + MemExtra args + 6 ≤ cfg.maxMem)
      (fun s s' => ∃ res, MiniFrameOk cfg Mut dataBits witBits s' fp K env (res ++ stk) vs cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧
        s'.mem.length ≤ s.mem.length + MemExtra args + 2 ∧
        PostMem s.mem args s'.mem res)
      (fun _ => TimeCost args + 2) := by
  intro code hext off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hpre, hmm⟩ hcont
  refine miniBlockOk_call (Mut := frameMut Mut fp K) hSub hPrePush hPostFrame
    args (stk ++ [fp] ++ vs) cs hext hc hrel hlen hpc
    ⟨by simpa [List.append_assoc] using hfok.1, hpre, hmm⟩
    (fun ms' hpc' ⟨res, hok', hf', hml', hpost'⟩ => ?_)
  have hMinGe := cfg.minAddr_ge
  have hfpMin := hfok.2.1
  have hfpLen : fp + K ≤ ms'.mem.length := le_trans hfok.2.2.1 hf'.1
  have henv' : ∀ j : Fin K, ms'.mem[fp + j.1]? = some (env j) := by
    intro j
    have hjLt : fp + j.1 < ms.mem.length := by have := hfok.2.2.1; omega
    exact (hf'.2 (fp + j.1) hjLt (fun h => h) (by omega)).trans (hfok.2.2.2 j)
  exact hcont ms' hpc'
    ⟨res, ⟨by simpa [List.append_assoc] using hok', hfpMin, hfpLen, henv'⟩, hf', hml', hpost'⟩

theorem miniFrameOk_freeFrame_shrink {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} (env : Fin K → ℕ) (res : ℕ) (vs cs : List ℕ)
    (hSubMut : ∀ a, OrigMut a → Mut a)
    (hBound : ∀ a, OrigMut a → cfg.minAddr ≤ a ∧ a < fp) :
    MiniBlockOk freeFrameProg cfg dataBits witBits
      (fun s => MiniFrameOk cfg Mut dataBits witBits s fp K env [res] vs cs ∧
        s.mem.length + 8 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg OrigMut dataBits witBits s' (res :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 4)
      (fun _ => 2) := by
  intro code off ms b0 remFuel hc hrel hlen hpc ⟨hfok, hmm⟩ hcont
  let PFree : MiniState → Prop := fun s =>
    MiniFrameOk cfg Mut dataBits witBits s fp K env [res] vs cs ∧
      s.mem.length + 8 ≤ cfg.maxMem
  let QFree : MiniState → MiniState → Prop := fun s s' =>
    MiniMachineOk cfg OrigMut dataBits witBits s' (res :: vs) cs ∧
      MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + 4
  exact miniBlockOk_seqWith (_dataBits := dataBits) (_witBits := witBits) PFree QFree (fun _ => 2)
    (miniBlockOk_swap (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (a := fp) (b := res) vs cs)
    (miniBlockOk_pop (cfg := cfg) (Mut := frameMut Mut fp K)
      (dataBits := dataBits) (witBits := witBits) (v := fp) (res :: vs) cs)
    (fun _ ⟨hf0, _⟩ => ⟨by simpa using hf0.1, by omega⟩)
    (fun _ s1 ⟨_, hmm0⟩ ⟨hok1, _, hm1⟩ => ⟨hok1, by rw [hm1]; omega⟩)
    (fun s _ s2 ⟨hf0, _⟩ ⟨_, hf1, hm1⟩ ⟨hok2, hf2, hm2⟩ => by
      have hfAll : MemFrame cfg.M (fun _ => False) s s2 :=
        memFrame_trans hf1 hf2 (fun _ _ h => h)
      have hB : ∀ a, OrigMut a → cfg.minAddr ≤ a ∧ a < s2.mem.length := by
        intro a ha
        have hb := hBound a ha
        have := hfAll.1; have := hf0.2.2.1; omega
      exact ⟨miniMachineOk_shrinkMut (fun _ ha => Or.inl (hSubMut _ ha)) hB hok2,
        hfAll, by rw [hm2, hm1]⟩)
    (fun _ => by omega) (fun _ _ _ => by omega) hc
    (by simpa only [freeFrameProg, opMini] using hrel)
    (by simpa only [freeFrameProg, opMini, seqMini_length, List.length_singleton] using hlen)
    hpc ⟨hfok, hmm⟩
    (fun ms' hpc' hp' => hcont ms'
      (by simpa only [freeFrameProg, opMini, seqMini_length, List.length_singleton] using hpc') hp')

end FrameCombinators

end Superlinear.ComputationBridge.MiniLib
