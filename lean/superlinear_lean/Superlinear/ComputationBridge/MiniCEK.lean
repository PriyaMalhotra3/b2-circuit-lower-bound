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

public import Superlinear.ComputationBridge.WordRAMLib

/-!
# Mini Stack/Heap Bytecode VM (`MiniCEK`) Compiled to `WordRAM`

Defines a 30-opcode stack + call-stack + bump-heap bytecode VM (`MiniOp`, `MiniInstr`,
`MiniState`, `stepMini`, `execMiniExact`), its `WordRAM` loader and interpreter (`loadWordsProg`,
`copyWitMemProg`, `miniVMInterpProg`), and the end-to-end simulation bridge `miniVM_to_runVM`
connecting `execMiniExact` directly to `runVM`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.MiniCEK

open Superlinear Superlinear.ComputationBridge.WordRAM

section BytecodeVM

/-- Opcodes of the stack/call-stack/heap bytecode VM (`0 .. 29`). -/
inductive MiniOp : Type
  | haltAccept
  | haltReject
  | pushConst
  | pop
  | pick
  | swap
  | jmp
  | jz
  | call
  | ret
  | add
  | sub
  | mul
  | div
  | mod
  | band
  | bxor
  | bor
  | shl
  | shr
  | clog2
  | lt
  | eq
  | memLen
  | alloc
  | load
  | store
  | witLen
  | witBit
  | dataLen
  deriving DecidableEq, Repr, Inhabited

/-- Integer tag `0 .. 29` stored in ROM for each `MiniOp`. -/
def MiniOp.toNat : MiniOp → ℕ
  | .haltAccept => 0
  | .haltReject => 1
  | .pushConst => 2
  | .pop => 3
  | .pick => 4
  | .swap => 5
  | .jmp => 6
  | .jz => 7
  | .call => 8
  | .ret => 9
  | .add => 10
  | .sub => 11
  | .mul => 12
  | .div => 13
  | .mod => 14
  | .band => 15
  | .bxor => 16
  | .bor => 17
  | .shl => 18
  | .shr => 19
  | .clog2 => 20
  | .lt => 21
  | .eq => 22
  | .memLen => 23
  | .alloc => 24
  | .load => 25
  | .store => 26
  | .witLen => 27
  | .witBit => 28
  | .dataLen => 29

/-- One bytecode instruction `(op, imm)`. -/
structure MiniInstr where
  op : MiniOp
  imm : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Flatten a bytecode program into `[op_0, imm_0, op_1, imm_1, ...]`. -/
def codeWords : List MiniInstr → List ℕ
  | [] => []
  | ins :: rest => ins.op.toNat :: ins.imm :: codeWords rest

@[simp]
theorem codeWords_length (code : List MiniInstr) :
    (codeWords code).length = 2 * code.length := by
  induction code with
  | nil => rfl
  | cons _ _ ih => simp [codeWords, ih]; omega

theorem codeWords_getElem_even (code : List MiniInstr) (i : ℕ) (hi : i < code.length) :
    (codeWords code)[2 * i]'(by rw [codeWords_length]; omega) = code[i].op.toNat := by
  induction code generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hi' : i' < xs.length := by simpa using hi
      simpa [codeWords, Nat.mul_succ, Nat.add_assoc] using ih i' hi'

theorem codeWords_getElem_odd (code : List MiniInstr) (i : ℕ) (hi : i < code.length) :
    (codeWords code)[2 * i + 1]'(by rw [codeWords_length]; omega) = code[i].imm := by
  induction code generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hi' : i' < xs.length := by simpa using hi
      simpa [codeWords, Nat.mul_succ, Nat.add_assoc] using ih i' hi'

/-- Exact VM state matching `WordRAM` memory (`mem[M]` tracks `mem.length`). -/
structure MiniState where
  pc : ℕ
  sp : ℕ
  csp : ℕ
  mem : List ℕ
  deriving DecidableEq

/-- Pop one element from the cons-list stack rooted at `s.sp`. -/
def miniPop (s : MiniState) : ℕ × MiniState :=
  (s.mem.getD s.sp 0, { s with sp := s.mem.getD (s.sp + 1) 0 })

/-- Push `v` onto the cons-list stack and update `mem[M] := mem'.length`. -/
def miniPush (M v : ℕ) (s : MiniState) : MiniState :=
  let m1 := s.mem ++ [v, s.sp]
  { s with sp := s.mem.length, mem := m1.set M m1.length }

/-- Pop one return address from the cons-list call stack rooted at `s.csp`. -/
def miniCallPop (s : MiniState) : ℕ × MiniState :=
  (s.mem.getD s.csp 0, { s with csp := s.mem.getD (s.csp + 1) 0 })

/-- Push `v` onto the cons-list call stack and update `mem[M] := mem'.length`. -/
def miniCallPush (M v : ℕ) (s : MiniState) : MiniState :=
  let m1 := s.mem ++ [v, s.csp]
  { s with csp := s.mem.length, mem := m1.set M m1.length }

/-- Walk `k` cons links starting at pointer `p` in `mem`. -/
def walkStackPtr (mem : List ℕ) : ℕ → ℕ → ℕ
  | p, 0 => p
  | p, k + 1 => if p = 0 then 0 else walkStackPtr mem (mem.getD (p + 1) 0) k

/-- Check safety of one `MiniInstr` step under `(W, maxMem, M, wLen, code)`. -/
def MiniStepSafe (W maxMem M wLen : ℕ) (code : List MiniInstr) (s : MiniState) : Prop :=
  M + 2 + 2 * code.length + wLen ≤ s.mem.length ∧
  s.pc < code.length ∧
  s.pc + 1 < 2 ^ W ∧
  s.mem.length + 4 ≤ maxMem ∧
  s.mem.length < 2 ^ W ∧
  let ins := code[s.pc]!
  let sp1 := s.mem.getD (s.sp + 1) 0
  let v0 := s.mem.getD s.sp 0
  let v1 := s.mem.getD sp1 0
  match ins.op with
  | .haltAccept => True
  | .haltReject => True
  | .pushConst => ins.imm < 2 ^ W ∧ s.mem.length + 2 ≤ maxMem
  | .pop => s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length
  | .pick =>
    let cur := walkStackPtr s.mem s.sp ins.imm
    (∀ j ≤ ins.imm, walkStackPtr s.mem s.sp j = 0 ∨
      walkStackPtr s.mem s.sp j + 1 < s.mem.length) ∧
    (cur = 0 ∨ cur < s.mem.length) ∧
    s.mem.length + 2 ≤ maxMem
  | .swap =>
    s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ sp1 ≠ 0 ∧ sp1 + 1 < s.mem.length ∧
    s.mem.length + 4 ≤ maxMem
  | .jmp => ins.imm < 2 ^ W
  | .jz => s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ ins.imm < 2 ^ W
  | .call => ins.imm < 2 ^ W ∧ s.mem.length + 2 ≤ maxMem
  | .ret => s.csp ≠ 0 ∧ s.csp + 1 < s.mem.length
  | .add =>
    s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ sp1 ≠ 0 ∧ sp1 + 1 < s.mem.length ∧
    v1 + v0 < 2 ^ W ∧ s.mem.length + 2 ≤ maxMem
  | .sub | .div | .mod | .band | .bxor | .bor | .shr | .lt | .eq =>
    s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ sp1 ≠ 0 ∧ sp1 + 1 < s.mem.length ∧
    s.mem.length + 2 ≤ maxMem
  | .mul =>
    s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ sp1 ≠ 0 ∧ sp1 + 1 < s.mem.length ∧
    v1 * v0 < 2 ^ W ∧ s.mem.length + 2 ≤ maxMem
  | .shl =>
    s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ sp1 ≠ 0 ∧ sp1 + 1 < s.mem.length ∧
    (v1 = 0 ∨ v1 <<< v0 < 2 ^ W) ∧ s.mem.length + 2 ≤ maxMem
  | .clog2 => s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ s.mem.length + 2 ≤ maxMem
  | .memLen => s.mem.length + 2 ≤ maxMem
  | .alloc =>
    s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ s.mem.length + v0 + 2 ≤ maxMem
  | .load =>
    s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ v0 < s.mem.length ∧ s.mem.length + 2 ≤ maxMem
  | .store =>
    s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ sp1 ≠ 0 ∧ sp1 + 1 < s.mem.length ∧
    v1 < s.mem.length ∧ M + 2 + 2 * code.length + wLen ≤ v1
  | .witLen => wLen < 2 ^ W ∧ s.mem.length + 2 ≤ maxMem
  | .witBit =>
    s.sp ≠ 0 ∧ s.sp + 1 < s.mem.length ∧ s.mem.length + 2 ≤ maxMem
  | .dataLen => M < 2 ^ W ∧ s.mem.length + 2 ≤ maxMem

/-- Single deterministic step of `MiniVM` (`Sum.inl b` = halted with `b`, `Sum.inr s'` = step). -/
def stepMini (M wLen : ℕ) (code : List MiniInstr) (s : MiniState) : Sum Bool MiniState :=
  match code[s.pc]? with
  | none => Sum.inl false
  | some ins =>
    let witBase := M + 2 + 2 * code.length
    match ins.op with
    | .haltAccept => Sum.inl true
    | .haltReject => Sum.inl false
    | .pushConst =>
      let s1 := miniPush M ins.imm s
      Sum.inr { s1 with pc := s.pc + 1 }
    | .pop =>
      let (_, s1) := miniPop s
      Sum.inr { s1 with pc := s.pc + 1 }
    | .pick =>
      let p := walkStackPtr s.mem s.sp ins.imm
      let v := if p = 0 then 0 else s.mem.getD p 0
      let s1 := miniPush M v s
      Sum.inr { s1 with pc := s.pc + 1 }
    | .swap =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      let s3 := miniPush M a (miniPush M b s2)
      Sum.inr { s3 with pc := s.pc + 1 }
    | .jmp => Sum.inr { s with pc := ins.imm }
    | .jz =>
      let (v, s1) := miniPop s
      Sum.inr { s1 with pc := if v = 0 then ins.imm else s.pc + 1 }
    | .call =>
      let s1 := miniCallPush M (s.pc + 1) s
      Sum.inr { s1 with pc := ins.imm }
    | .ret =>
      let (rp, s1) := miniCallPop s
      Sum.inr { s1 with pc := rp }
    | .add =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M (a + b) s2 with pc := s.pc + 1 }
    | .sub =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M (a - b) s2 with pc := s.pc + 1 }
    | .mul =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M (a * b) s2 with pc := s.pc + 1 }
    | .div =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      let r := if b = 0 then 0 else a / b
      Sum.inr { miniPush M r s2 with pc := s.pc + 1 }
    | .mod =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      let r := if b = 0 then 0 else a % b
      Sum.inr { miniPush M r s2 with pc := s.pc + 1 }
    | .band =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M (a &&& b) s2 with pc := s.pc + 1 }
    | .bxor =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M (a ^^^ b) s2 with pc := s.pc + 1 }
    | .bor =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M ((a ^^^ b) + (a &&& b)) s2 with pc := s.pc + 1 }
    | .shl =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M (a <<< b) s2 with pc := s.pc + 1 }
    | .shr =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M (a >>> b) s2 with pc := s.pc + 1 }
    | .clog2 =>
      let (a, s1) := miniPop s
      Sum.inr { miniPush M (Nat.clog 2 a) s1 with pc := s.pc + 1 }
    | .lt =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M (if a < b then 1 else 0) s2 with pc := s.pc + 1 }
    | .eq =>
      let (b, s1) := miniPop s
      let (a, s2) := miniPop s1
      Sum.inr { miniPush M (if a = b then 1 else 0) s2 with pc := s.pc + 1 }
    | .memLen =>
      Sum.inr { miniPush M s.mem.length s with pc := s.pc + 1 }
    | .alloc =>
      let (n, s1) := miniPop s
      let ptr := s1.mem.length
      let s2 := { s1 with mem := s1.mem ++ List.replicate n 0 }
      Sum.inr { miniPush M ptr s2 with pc := s.pc + 1 }
    | .load =>
      let (addr, s1) := miniPop s
      Sum.inr { miniPush M (s1.mem.getD addr 0) s1 with pc := s.pc + 1 }
    | .store =>
      let (val, s1) := miniPop s
      let (addr, s2) := miniPop s1
      Sum.inr { s2 with pc := s.pc + 1, mem := s2.mem.set addr val }
    | .witLen =>
      Sum.inr { miniPush M wLen s with pc := s.pc + 1 }
    | .witBit =>
      let (idx, s1) := miniPop s
      let b := if idx < wLen then s1.mem.getD (witBase + idx) 0 else 0
      Sum.inr { miniPush M b s1 with pc := s.pc + 1 }
    | .dataLen =>
      Sum.inr { miniPush M M s with pc := s.pc + 1 }

/-- Exact `fuel`-step execution of `MiniVM` returning `some b` on halt. -/
def execMiniExact (M wLen : ℕ) (code : List MiniInstr) : ℕ → MiniState → Option Bool
  | 0, _ => none
  | fuel + 1, s =>
    match stepMini M wLen code s with
    | Sum.inl b => some b
    | Sum.inr s' => execMiniExact M wLen code fuel s'

/-- Safety along `fuel` steps of `MiniVM`. -/
def MiniExecSafe (W maxMem M wLen : ℕ) (code : List MiniInstr) : ℕ → MiniState → Prop
  | 0, _ => True
  | fuel + 1, s =>
    MiniStepSafe W maxMem M wLen code s ∧
    match stepMini M wLen code s with
    | Sum.inl _ => True
    | Sum.inr s' => MiniExecSafe W maxMem M wLen code fuel s'

/-- Initial `MiniState` immediately after loading `x`, `[memLen, 0]`, `code`, and `witBits`. -/
def miniInitState (dataBits witBits : ℕ → Bool) (M wLen : ℕ) (code : List MiniInstr) :
    MiniState :=
  let m0 := List.ofFn (fun j : Fin M => if dataBits j.1 then 1 else 0) ++
    [M + 2 + 2 * code.length + wLen, 0] ++
    codeWords code ++
    List.ofFn (fun j : Fin wLen => if witBits j.1 then 1 else 0)
  ⟨0, 0, 0, m0⟩

@[simp]
theorem miniInitState_mem_length (dataBits witBits : ℕ → Bool) (M wLen : ℕ)
    (code : List MiniInstr) :
    (miniInitState dataBits witBits M wLen code).mem.length = M + 2 + 2 * code.length + wLen := by
  simp [miniInitState, List.length_append, List.length_ofFn, codeWords_length]; omega

end BytecodeVM

section WordRAMBridge

/-- Persistent WordRAM registers (`0..6`) and scratch registers (`7..15`) for `MiniVM`. -/
def mRegM : Fin 16 := 0
def mRegWLen : Fin 16 := 1
def mRegRun : Fin 16 := 2
def mRegPC : Fin 16 := 3
def mRegSP : Fin 16 := 4
def mRegCSP : Fin 16 := 5
def mRegWitBase : Fin 16 := 6
def mRegOp : Fin 16 := 7
def mRegImm : Fin 16 := 8
def mRegT1 : Fin 16 := 9
def mRegT2 : Fin 16 := 10
def mRegT3 : Fin 16 := 11
def mRegT4 : Fin 16 := 12
def mRegT5 : Fin 16 := 13
def mRegT6 : Fin 16 := 14
def mRegT7 : Fin 16 := 15

private theorem list_set_append_last (l : List ℕ) (a v : ℕ) :
    (l ++ [a]).set l.length v = l ++ [v] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Append one constant word `w` to `mem` assuming `rPtr` holds `mem.length`, incrementing
`rPtr` by 1. Uses `mRegT6` (`rVal`) and `mRegT7` (`rAddr`). -/
def appendConstWordProg (rPtr : Fin 16) (w : ℕ) : List (WordInstr 16) :=
  seqProg [.allocWord 1]
    (seqProg (WordRAM.loadConstProg mRegT6 w)
      (seqProg [.copy mRegT7 rPtr 1]
        (seqProg [.memStore mRegT7 mRegT6 1] [.inc rPtr 1 1])))

theorem appendConstWordProg_length_le (rPtr : Fin 16) (w : ℕ) :
    (appendConstWordProg rPtr w).length ≤ 3 * Nat.clog 2 (w + 1) + 5 := by
  have h := loadConstProg_length_le mRegT6 w
  simp only [appendConstWordProg, seqProg_length, List.length_singleton]
  omega

theorem blockOk_appendConstWord (rPtr : Fin 16) (hne6 : rPtr ≠ mRegT6) (hne7 : rPtr ≠ mRegT7)
    (w : ℕ) {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (appendConstWordProg rPtr w) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ w < 2 ^ st.width ∧ st.regs rPtr = st.mem.length ∧
        st.mem.length + 1 ≤ maxMem ∧ st.mem.length + 1 < 2 ^ st.width)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ++ [w] ∧
        st'.regs rPtr = st.mem.length + 1 ∧
        ∀ r, r ≠ rPtr → r ≠ mRegT6 → r ≠ mRegT7 → st'.regs r = st.regs r)
      (fun _ => 3 * Nat.clog 2 (w + 1) + 8) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hw1, hwLt, hptr, hmm, hmLt⟩ hcont
  have h67 : mRegT6 ≠ mRegT7 := by decide
  have hStep4 : BlockOk (seqProg [.memStore mRegT7 mRegT6 1] [.inc rPtr 1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT7 < s.mem.length ∧ s.regs rPtr + 1 < 2 ^ s.width)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem.set (s.regs mRegT7) (s.regs mRegT6) ∧
        s'.regs rPtr = s.regs rPtr + 1 ∧
        ∀ r, r ≠ rPtr → r ≠ mRegT7 → s'.regs r = s.regs r)
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' hs ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_memStore mRegT7 mRegT6 h67))
        (blockOk_inc rPtr)
        (fun s s1 ⟨hw, _, hlt⟩ hs1 => by
          rw [hs1]; dsimp only
          exact ⟨hw, by rw [Function.update_of_ne hne7]; exact hlt⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl,
      by simp only [Function.update_self, Function.update_of_ne hne7],
      fun r hr1 hr2 => by rw [Function.update_of_ne hr1, Function.update_of_ne hr2]⟩
  have hStep34 : BlockOk (seqProg [.copy mRegT7 rPtr 1]
      (seqProg [.memStore mRegT7 mRegT6 1] [.inc rPtr 1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs rPtr < s.mem.length ∧ s.regs rPtr + 1 < 2 ^ s.width)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem.set (s.regs rPtr) (s.regs mRegT6) ∧
        s'.regs rPtr = s.regs rPtr + 1 ∧
        ∀ r, r ≠ rPtr → r ≠ mRegT7 → s'.regs r = s.regs r)
      (fun _ => 3) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy mRegT7 rPtr))
        hStep4
        (fun s s1 ⟨hw, hlt, hp1⟩ hs1 => by
          rw [hs1]; dsimp only
          refine ⟨hw, by rw [Function.update_self]; exact hlt,
            by rw [Function.update_of_ne hne7]; exact hp1⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs' with ⟨w', dh', wh', m', ptr', pres'⟩
    rw [hs1] at w' dh' wh' m' ptr' pres'
    dsimp only at w' dh' wh' m' ptr' pres'
    refine ⟨w', dh', wh', ?_, ?_, fun r hr1 hr2 => ?_⟩
    · rw [m', Function.update_self, Function.update_of_ne h67]
    · rw [ptr', Function.update_of_ne hne7]
    · rw [pres' r hr1 hr2, Function.update_of_ne hr2]
  have hStep234 : BlockOk (seqProg (WordRAM.loadConstProg mRegT6 w)
      (seqProg [.copy mRegT7 rPtr 1] (seqProg [.memStore mRegT7 mRegT6 1] [.inc rPtr 1 1])))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ w < 2 ^ s.width ∧ s.regs rPtr < s.mem.length ∧
        s.regs rPtr + 1 < 2 ^ s.width)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem.set (s.regs rPtr) w ∧
        s'.regs rPtr = s.regs rPtr + 1 ∧
        ∀ r, r ≠ rPtr → r ≠ mRegT6 → r ≠ mRegT7 → s'.regs r = s.regs r)
      (fun _ => 3 * Nat.clog 2 (w + 1) + 5) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 (w + 1) + 1) (B2 := fun _ => 3)
        (Bseq := fun _ => 3 * Nat.clog 2 (w + 1) + 5)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_loadConst mRegT6 w))
        hStep34
        (fun s s1 ⟨hw, _, hlt, hp1⟩ hs1 => by
          rw [hs1]; dsimp only
          exact ⟨hw, by rw [Function.update_of_ne hne6]; exact hlt,
            by rw [Function.update_of_ne hne6]; exact hp1⟩)
        (fun _ _ => by omega) (fun _ _ _ _ => by omega))
    rcases hs' with ⟨w', dh', wh', m', ptr', pres'⟩
    rw [hs1] at w' dh' wh' m' ptr' pres'
    dsimp only at w' dh' wh' m' ptr' pres'
    refine ⟨w', dh', wh', ?_, ?_, fun r hr1 hr6 hr7 => ?_⟩
    · rw [m', Function.update_self, Function.update_of_ne hne6]
    · rw [ptr', Function.update_of_ne hne6]
    · rw [pres' r hr1 hr7, Function.update_of_ne hr6]
  have hfull := blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 3 * Nat.clog 2 (w + 1) + 5)
    (Bseq := fun _ => 3 * Nat.clog 2 (w + 1) + 8)
    (blockOk_mono
      (Pre' := fun s => 1 ≤ s.width ∧ w < 2 ^ s.width ∧ s.regs rPtr = s.mem.length ∧
        s.mem.length + 1 ≤ maxMem ∧ s.mem.length + 1 < 2 ^ s.width)
      (fun _ h => ⟨h.1, h.2.2.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      blockOk_allocWord)
    hStep234
    (fun s s1 ⟨hw, hwLt, hptr, _, hmLt⟩ hs1 => by
      rw [hs1]; dsimp only
      refine ⟨hw, hwLt, ?_, ?_⟩
      · simp [hptr]
      · rw [hptr]; exact hmLt)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega)
  refine hfull prog off st b remFuel hrel hlen hpc hinv ⟨hw1, hwLt, hptr, hmm, hmLt⟩
    (fun st' hpc' hinv' ⟨s1, hs1, w', dh', wh', m', ptr', pres'⟩ => ?_)
  have hmem : st'.mem = st.mem ++ [w] := by
    rw [m', hs1]; dsimp only
    rw [hptr, list_set_append_last]
  exact hcont st' hpc' hinv' ⟨by rw [w', hs1], by rw [dh', hs1], by rw [wh', hs1], hmem,
    by rw [ptr', hs1]; exact hptr ▸ rfl, fun r h1 h2 h3 => by rw [pres' r h1 h2 h3, hs1]⟩

/-- Load a constant list `ws : List ℕ` into `mem` at `[rPtr .. rPtr + ws.length - 1]`. -/
def loadWordsProg (rPtr : Fin 16) : List ℕ → List (WordInstr 16)
  | [] => []
  | w :: ws => seqProg (appendConstWordProg rPtr w) (loadWordsProg rPtr ws)

theorem loadWordsProg_length_le (rPtr : Fin 16) (ws : List ℕ) (W : ℕ)
    (hw : ∀ w ∈ ws, w < 2 ^ W) :
    (loadWordsProg rPtr ws).length ≤ ws.length * (3 * W + 5) := by
  induction ws with
  | nil => simp [loadWordsProg]
  | cons w ws ih =>
    have hw0 : w < 2 ^ W := hw w (by simp)
    have hclog : Nat.clog 2 (w + 1) ≤ W := Nat.clog_le_of_le_pow (by omega)
    have ih' := ih (fun x hx => hw x (by simp [hx]))
    have h := appendConstWordProg_length_le rPtr w
    simp only [loadWordsProg, seqProg_length, List.length_cons]
    have hmul : (ws.length + 1) * (3 * W + 5) = ws.length * (3 * W + 5) + (3 * W + 5) :=
      Nat.succ_mul _ _
    omega

theorem blockOk_loadWords (rPtr : Fin 16) (hne6 : rPtr ≠ mRegT6) (hne7 : rPtr ≠ mRegT7)
    (ws : List ℕ) {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    (W : ℕ) (hw : ∀ w ∈ ws, w < 2 ^ W) :
    BlockOk (loadWordsProg rPtr ws) dataBits M witBits wLen maxW maxMem
      (fun st => st.width = W ∧ 1 ≤ W ∧ st.regs rPtr = st.mem.length ∧
        st.mem.length + ws.length ≤ maxMem ∧ st.mem.length + ws.length < 2 ^ W)
      (fun st st' => st'.width = W ∧ st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.mem = st.mem ++ ws ∧ st'.regs rPtr = st.mem.length + ws.length ∧
        ∀ r, r ≠ rPtr → r ≠ mRegT6 → r ≠ mRegT7 → st'.regs r = st.regs r)
      (fun _ => ws.length * (3 * W + 8)) := by
  induction ws with
  | nil =>
    intro prog off st b remFuel hrel hlen hpc hinv ⟨hwEq, _, hptr, _, _⟩ hcont
    exact haltsWith_mono (by simp) (hcont st (by simp [loadWordsProg, hpc]) hinv
      ⟨hwEq, rfl, rfl, by simp, by simp [hptr], fun _ _ _ _ => rfl⟩)
  | cons w ws ih =>
    have hw0 : w < 2 ^ W := hw w (by simp)
    have hws : ∀ x ∈ ws, x < 2 ^ W := fun x hx => hw x (by simp [hx])
    have hclog : Nat.clog 2 (w + 1) ≤ W := Nat.clog_le_of_le_pow (by omega)
    have h1 := blockOk_appendConstWord rPtr hne6 hne7 w
      (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
      (maxW := maxW) (maxMem := maxMem)
    have h2 := ih hws
    have hseq := blockOk_seq
      (B1 := fun _ => 3 * Nat.clog 2 (w + 1) + 8)
      (B2 := fun _ => ws.length * (3 * W + 8))
      (Bseq := fun _ => (w :: ws).length * (3 * W + 8))
      (blockOk_mono
        (Pre' := fun st => st.width = W ∧ 1 ≤ W ∧ st.regs rPtr = st.mem.length ∧
          st.mem.length + (w :: ws).length ≤ maxMem ∧ st.mem.length + (w :: ws).length < 2 ^ W)
        (fun _ h => ⟨by rw [h.1]; exact h.2.1, by rw [h.1]; exact hw0, h.2.2.1,
          by simp only [List.length_cons] at h; omega,
          by rw [h.1]; simp only [List.length_cons] at h; omega⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) h1)
      h2
      (fun s s1 ⟨hwEq, h1W, hptr, hmm, hmLt⟩ ⟨w1, _, _, m1, ptr1, _⟩ => by
        simp only [List.length_cons] at hmm hmLt
        refine ⟨w1.trans hwEq, h1W, by rw [ptr1, m1]; simp,
          by rw [m1]; simp; omega, by rw [m1]; simp; omega⟩)
      (fun _ _ => by simp only [List.length_cons, Nat.succ_mul]; omega)
      (fun _ _ _ _ => by simp only [List.length_cons, Nat.succ_mul]; omega)
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _) hseq
    rcases hs1 with ⟨_, dh1, wh1, m1, ptr1, p1⟩
    rcases hs' with ⟨w2, dh2, wh2, m2, ptr2, p2⟩
    refine ⟨w2, dh2.trans dh1, wh2.trans wh1, ?_, ?_, fun r h1 h2 h3 => ?_⟩
    · rw [m2, m1, List.append_assoc]; rfl
    · rw [ptr2, m1]; simp; omega
    · rw [p2 r h1 h2 h3, p1 r h1 h2 h3]

/-! ### Copying Witness Bits, Cons-List Stack Ops, and Binary-Tree Dispatcher -/

/-- One loop step of `copyWitMemProg`: reads next witness bit via `.witStep`, appends it to
`mem` while incrementing `mRegT1`, or clears `mRegT2` when `witHead > wLen`. -/
def copyWitStepProg : List (WordInstr 16) :=
  [ .witStep 1 3 7
  , .allocWord 2
  , .inc mRegT1 8 8
  , .allocWord 4
  , .copy mRegT7 mRegT1 5
  , .memStore mRegT7 mRegT3 6
  , .inc mRegT1 8 8
  , .zero mRegT2 8
  ]

@[simp]
theorem copyWitStepProg_length : copyWitStepProg.length = 8 := rfl

structure CopyWitInv (M wLen W0 : ℕ) (base : List ℕ) (witBits : ℕ → Bool)
    (r0 : Fin 16 → ℕ) (s : WordState 16) : Prop where
  wEq : s.width = W0
  dhEq : s.dataHead = 1
  wh1 : 1 ≤ s.witHead
  whLe : s.witHead ≤ wLen + 1
  mEq : s.regs mRegM = M
  wlEq : s.regs mRegWLen = wLen
  t3Eq : s.regs mRegT3 = 1
  t1Eq : s.regs mRegT1 = base.length + (s.witHead - 1)
  memEq : s.mem = base ++ List.ofFn (fun j : Fin (s.witHead - 1) => if witBits j.1 then 1 else 0)
  flagZero : s.regs mRegT2 = 0 → s.witHead = wLen + 1
  pres : ∀ r, r ≠ mRegT1 → r ≠ mRegT2 → r ≠ mRegT3 → r ≠ mRegT7 → s.regs r = r0 r

private theorem list_ofFn_bool_snoc (k : ℕ) (f : ℕ → Bool) :
    List.ofFn (fun j : Fin (k + 1) => if f j.1 then 1 else 0) =
      List.ofFn (fun j : Fin k => if f j.1 then 1 else 0) ++ [if f k then 1 else 0] := by
  apply List.ext_getElem
  · simp [List.length_ofFn]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    rw [List.getElem_ofFn]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn]
    · have heq : i = k := by omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp

private theorem list_ofFn_wit_step {k : ℕ} (hk : 1 ≤ k) (f : ℕ → Bool) :
    List.ofFn (fun j : Fin (k + 1 - 1) => if f j.1 then 1 else 0) =
      List.ofFn (fun j : Fin (k - 1) => if f j.1 then 1 else 0) ++
        [if f (k - 1) then 1 else 0] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact list_ofFn_bool_snoc m f

private theorem list_mem_set {l : List ℕ} {i v x : ℕ} (hx : x ∈ l.set i v) :
    x ∈ l ∨ x = v := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_set] at hj
  by_cases hij : j = i
  · subst hij; right; simp
  · left; rw [List.getElem_set_ne (Ne.symm hij)]; exact List.getElem_mem _

private theorem copyWitStep_true_tail {prog : List (WordInstr 16)} {dataBits : ℕ → Bool}
    {M wLen W0 : ℕ} {base : List ℕ} {witBits : ℕ → Bool} {r0 : Fin 16 → ℕ}
    {maxW maxMem off remFuel : ℕ} {b : Bool} {st st3 : WordState 16}
    (hLtW : base.length + wLen + 1 < 2 ^ W0)
    (h1W : 1 ≤ W0) (hlen : off + 8 < prog.length)
    (hi5 : prog[off + 5]? = some (.memStore mRegT7 mRegT3 (off + 6)))
    (hi6 : prog[off + 6]? = some (.inc mRegT1 (off + 8) (off + 8)))
    (hst : CopyWitInv M wLen W0 base witBits r0 st) (hfnz : st.regs mRegT2 ≠ 0)
    (hwhLe : st.witHead ≤ wLen) (hbit : witBits (st.witHead - 1) = true)
    (hst3pc : st3.pc = off + 5) (hst3w : st3.width = st.width)
    (hst3dh : st3.dataHead = st.dataHead) (hst3wh : st3.witHead = st.witHead + 1)
    (hst3mem : st3.mem = st.mem ++ [0])
    (hst3r7 : st3.regs mRegT7 = st.regs mRegT1)
    (hst3r : ∀ r, r ≠ mRegT7 → st3.regs r = st.regs r)
    (hptrLt : st3.regs mRegT7 < st3.mem.length)
    (hinv3 : WordStateInv M wLen maxW maxMem st3)
    (hcont : ∀ st', st'.pc = off + 8 → WordStateInv M wLen maxW maxMem st' →
      (CopyWitInv M wLen W0 base witBits r0 st' ∧
        wLen + 1 - st'.witHead + (if st'.regs mRegT2 = 0 then 0 else 1) <
        wLen + 1 - st.witHead + (if st.regs mRegT2 = 0 then 0 else 1)) →
      HaltsWith prog dataBits M witBits wLen maxW maxMem st' b remFuel) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem st3 b (remFuel + 2) := by
  have hW1 : 1 ≤ st3.width := by rw [hst3w, hst.wEq]; exact h1W
  have hWne : st3.width ≠ 0 := Nat.ne_of_gt hW1
  have hm1 : mRegM ≠ mRegT1 := by decide
  have hm7 : mRegM ≠ mRegT7 := by decide
  have hwl1 : mRegWLen ≠ mRegT1 := by decide
  have hwl7 : mRegWLen ≠ mRegT7 := by decide
  have h31 : mRegT3 ≠ mRegT1 := by decide
  have h37 : mRegT3 ≠ mRegT7 := by decide
  have h17 : mRegT1 ≠ mRegT7 := by decide
  have h21 : mRegT2 ≠ mRegT1 := by decide
  have h27 : mRegT2 ≠ mRegT7 := by decide
  have hstep5 : stepWordInstr prog dataBits M witBits wLen st3 =
      Sum.inr
        { st3 with
          pc := off + 6
          regs := Function.update st3.regs mRegT7 0
          mem := st3.mem.set (st3.regs mRegT7) (st3.regs mRegT3) } := by
    simp [stepWordInstr, hst3pc, hi5, hW1, hptrLt]
  let st4 : WordState 16 :=
    { st3 with
      pc := off + 6
      regs := Function.update st3.regs mRegT7 0
      mem := st3.mem.set (st3.regs mRegT7) (st3.regs mRegT3) }
  have hinv4 : WordStateInv M wLen maxW maxMem st4 := by
    refine ⟨hinv3.1, by dsimp [st4]; rw [List.length_set]; exact hinv3.2.1,
      fun j => ?_, fun x hx => ?_,
      hinv3.2.2.2.2.1, hinv3.2.2.2.2.2.1, fun h => absurd h hWne⟩
    · by_cases hj : j = mRegT7
      · subst hj; simp [st4]
      · simp [st4, Function.update_of_ne hj, hinv3.2.2.1 j]
    · exact (list_mem_set hx).elim (hinv3.2.2.2.1 x) (fun h => h ▸ hinv3.2.2.1 mRegT3)
  have ht1Eq4 : st4.regs mRegT1 = st.regs mRegT1 := by
    dsimp only [st4]; rw [Function.update_of_ne h17, hst3r mRegT1 h17]
  have ht1Lt4 : st4.regs mRegT1 + 1 < 2 ^ st4.width := by
    have := hst.wh1
    rw [ht1Eq4, show st4.width = st3.width from rfl, hst3w, hst.t1Eq, hst.wEq]; omega
  have hmod4 : wordMask st4.width (st4.regs mRegT1 + 1) = st4.regs mRegT1 + 1 :=
    Nat.mod_eq_of_lt ht1Lt4
  have hstep6 : stepWordInstr prog dataBits M witBits wLen st4 =
      Sum.inr
        { st4 with
          pc := off + 8
          regs := Function.update st4.regs mRegT1 (st4.regs mRegT1 + 1) } := by
    have hne : st4.regs mRegT1 + 1 ≠ 2 ^ st4.width := Nat.ne_of_lt ht1Lt4
    have hw4' : 1 ≤ st4.width := hW1
    simp [stepWordInstr, st4, hi6, hne, hw4', hmod4]
  let st5 : WordState 16 :=
    { st4 with pc := off + 8, regs := Function.update st4.regs mRegT1 (st4.regs mRegT1 + 1) }
  have hinv5 : WordStateInv M wLen maxW maxMem st5 := by
    refine ⟨hinv4.1, hinv4.2.1, fun j => ?_, hinv4.2.2.2.1, hinv4.2.2.2.2.1,
      hinv4.2.2.2.2.2.1, fun h => absurd h hWne⟩
    by_cases hj : j = mRegT1
    · subst hj; simpa [st5] using ht1Lt4
    · simp [st5, Function.update_of_ne hj, hinv4.2.2.1 j]
  have hwh5 : st5.witHead = st.witHead + 1 := by simp [st5, st4, hst3wh]
  have hregs5 : ∀ r, r ≠ mRegT1 → r ≠ mRegT7 → st5.regs r = st.regs r := fun r hr1 hr7 => by
    dsimp only [st5, st4]
    rw [Function.update_of_ne hr1, Function.update_of_ne hr7, hst3r r hr7]
  have hmEq5 : st5.regs mRegM = M := (hregs5 mRegM hm1 hm7).trans hst.mEq
  have hwlEq5 : st5.regs mRegWLen = wLen := (hregs5 mRegWLen hwl1 hwl7).trans hst.wlEq
  have ht3Eq5 : st5.regs mRegT3 = 1 := (hregs5 mRegT3 h31 h37).trans hst.t3Eq
  have ht1Eq5 : st5.regs mRegT1 = base.length + (st5.witHead - 1) := by
    have h : st5.regs mRegT1 = st4.regs mRegT1 + 1 := by simp [st5]
    rw [h, ht1Eq4, hst.t1Eq, hwh5]; have := hst.wh1; omega
  have ht2Eq5 : st5.regs mRegT2 = st.regs mRegT2 := hregs5 mRegT2 h21 h27
  have hmemEq5 : st5.mem =
      base ++ List.ofFn (fun j : Fin (st5.witHead - 1) => if witBits j.1 then 1 else 0) := by
    dsimp only [st5, st4]
    have hlen' : base.length + (st.witHead - 1) =
        (base ++ List.ofFn (fun j : Fin (st.witHead - 1) => if witBits j.1 then 1 else 0)).length :=
      by simp [List.length_append, List.length_ofFn]
    rw [hst3mem, hst3r7, hst3r mRegT3 h37, hst.t3Eq, hst.t1Eq, hst.memEq, hlen',
      list_set_append_last, hwh5, list_ofFn_wit_step hst.wh1 witBits, hbit, if_pos rfl,
      List.append_assoc]
  have hpost5 : CopyWitInv M wLen W0 base witBits r0 st5 ∧
      (wLen + 1 - st5.witHead + (if st5.regs mRegT2 = 0 then 0 else 1) <
       wLen + 1 - st.witHead + (if st.regs mRegT2 = 0 then 0 else 1)) := by
    refine ⟨⟨by simpa [st5, st4, hst3w] using hst.wEq, by simpa [st5, st4, hst3dh] using hst.dhEq,
        by rw [hwh5]; have := hst.wh1; omega, by rw [hwh5]; omega,
        hmEq5, hwlEq5, ht3Eq5, ht1Eq5, hmemEq5,
        fun h => absurd (ht2Eq5 ▸ h) hfnz,
        fun r hr1 hr2 hr3 hr7 => (hregs5 r hr1 hr7).trans (hst.pres r hr1 hr2 hr3 hr7)⟩, ?_⟩
    rw [hwh5, ht2Eq5]; simp only [hfnz, ↓reduceIte]; omega
  have hct := hcont st5 rfl hinv5 hpost5
  have c4 := haltsWith_step (st := st4) (ins := .inc mRegT1 (off + 8) (off + 8)) hi6
    ⟨hW1, by omega, by omega⟩ hstep6 ⟨hinv5.1, hinv5.2.1⟩ hct
  exact haltsWith_step (st := st3) (ins := .memStore mRegT7 mRegT3 (off + 6))
    (hst3pc ▸ hi5) ⟨hW1, h37, hptrLt, by omega⟩ hstep5 ⟨hinv4.1, hinv4.2.1⟩ c4

private theorem copyWitStep_true {prog : List (WordInstr 16)} {dataBits : ℕ → Bool}
    {M wLen W0 : ℕ} {base : List ℕ} {witBits : ℕ → Bool} {r0 : Fin 16 → ℕ}
    {maxW maxMem off remFuel : ℕ} {b : Bool} {st : WordState 16}
    (hMem : base.length + wLen ≤ maxMem) (hLtW : base.length + wLen + 1 < 2 ^ W0)
    (h1W : 1 ≤ W0) (hlen : off + 8 < prog.length)
    (hi3 : prog[off + 3]? = some (.allocWord (off + 4)))
    (hi4 : prog[off + 4]? = some (.copy mRegT7 mRegT1 (off + 5)))
    (hi5 : prog[off + 5]? = some (.memStore mRegT7 mRegT3 (off + 6)))
    (hi6 : prog[off + 6]? = some (.inc mRegT1 (off + 8) (off + 8)))
    (hst : CopyWitInv M wLen W0 base witBits r0 st) (hfnz : st.regs mRegT2 ≠ 0)
    (hwhLe : st.witHead ≤ wLen) (hbit : witBits (st.witHead - 1) = true)
    (hinv1 : WordStateInv M wLen maxW maxMem
      { st with pc := off + 3, witHead := st.witHead + 1 })
    (hcont : ∀ st', st'.pc = off + 8 → WordStateInv M wLen maxW maxMem st' →
      (CopyWitInv M wLen W0 base witBits r0 st' ∧
        wLen + 1 - st'.witHead + (if st'.regs mRegT2 = 0 then 0 else 1) <
        wLen + 1 - st.witHead + (if st.regs mRegT2 = 0 then 0 else 1)) →
      HaltsWith prog dataBits M witBits wLen maxW maxMem st' b remFuel) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem
      { st with pc := off + 3, witHead := st.witHead + 1 } b (remFuel + 4) := by
  have hW1 : 1 ≤ st.width := by rw [hst.wEq]; exact h1W
  have hWne : st.width ≠ 0 := Nat.ne_of_gt hW1
  have hmLen : st.mem.length = base.length + (st.witHead - 1) := by
    rw [hst.memEq, List.length_append, List.length_ofFn]
  have hmPlus : st.mem.length + 1 ≤ maxMem := by
    have := hst.wh1; rw [hmLen]; omega
  let st1 : WordState 16 := { st with pc := off + 3, witHead := st.witHead + 1 }
  have hstep3 : stepWordInstr prog dataBits M witBits wLen st1 =
      Sum.inr { st1 with pc := off + 4, mem := st1.mem ++ [0] } := by
    simp [stepWordInstr, st1, hi3, hWne]
  let st2 : WordState 16 := { st1 with pc := off + 4, mem := st1.mem ++ [0] }
  have hinv2 : WordStateInv M wLen maxW maxMem st2 :=
    ⟨hinv1.1, by simp [st2, st1, hmPlus], hinv1.2.2.1,
      fun x hx => by
        dsimp [st2] at hx
        rcases List.mem_append.mp hx with h | h
        · exact hinv1.2.2.2.1 x h
        · simp only [List.mem_singleton] at h; rw [h]; exact Nat.two_pow_pos _
      , hinv1.2.2.2.2.1, hinv1.2.2.2.2.2.1, fun h => absurd h hWne⟩
  have hstep4 : stepWordInstr prog dataBits M witBits wLen st2 =
      Sum.inr
        { st2 with
          pc := off + 5
          regs := Function.update st2.regs mRegT7 (st2.regs mRegT1) } := by
    simp [stepWordInstr, st2, st1, hi4, hWne]
  let st3 : WordState 16 :=
    { st2 with pc := off + 5, regs := Function.update st2.regs mRegT7 (st2.regs mRegT1) }
  have hinv3 : WordStateInv M wLen maxW maxMem st3 := by
    refine ⟨hinv2.1, hinv2.2.1, fun j => ?_, hinv2.2.2.2.1, hinv2.2.2.2.2.1,
      hinv2.2.2.2.2.2.1, fun h => absurd h hWne⟩
    by_cases hj : j = mRegT7
    · subst hj; simp [st3, hinv2.2.2.1 mRegT1]
    · simp [st3, Function.update_of_ne hj, hinv2.2.2.1 j]
  have hptrLt : st3.regs mRegT7 < st3.mem.length := by
    dsimp [st3, st2, st1]; rw [Function.update_self]; simp [hst.t1Eq, hmLen]
  have c2 := copyWitStep_true_tail (st := st) (st3 := st3) hLtW h1W hlen hi5 hi6 hst hfnz hwhLe
    hbit rfl rfl rfl rfl rfl (by simp [st3, st2, st1])
    (fun r hr => by simp [st3, st2, st1, Function.update_of_ne hr]) hptrLt hinv3 hcont
  have c1 := haltsWith_step (st := st2) (ins := .copy mRegT7 mRegT1 (off + 5)) hi4
    ⟨hW1, by omega⟩ hstep4 ⟨hinv3.1, hinv3.2.1⟩ c2
  exact haltsWith_step (st := st1) (ins := .allocWord (off + 4)) hi3
    ⟨hW1, hmPlus, by omega⟩ hstep3 ⟨hinv2.1, hinv2.2.1⟩ c1

private theorem copyWitStep_false {prog : List (WordInstr 16)} {dataBits : ℕ → Bool}
    {M wLen W0 : ℕ} {base : List ℕ} {witBits : ℕ → Bool} {r0 : Fin 16 → ℕ}
    {maxW maxMem off remFuel : ℕ} {b : Bool} {st : WordState 16}
    (hMem : base.length + wLen ≤ maxMem) (hLtW : base.length + wLen + 1 < 2 ^ W0)
    (h1W : 1 ≤ W0) (hlen : off + 8 < prog.length)
    (hi1 : prog[off + 1]? = some (.allocWord (off + 2)))
    (hi2 : prog[off + 2]? = some (.inc mRegT1 (off + 8) (off + 8)))
    (hst : CopyWitInv M wLen W0 base witBits r0 st) (hfnz : st.regs mRegT2 ≠ 0)
    (hwhLe : st.witHead ≤ wLen) (hbit : witBits (st.witHead - 1) = false)
    (hinv1 : WordStateInv M wLen maxW maxMem
      { st with pc := off + 1, witHead := st.witHead + 1 })
    (hcont : ∀ st', st'.pc = off + 8 → WordStateInv M wLen maxW maxMem st' →
      (CopyWitInv M wLen W0 base witBits r0 st' ∧
        wLen + 1 - st'.witHead + (if st'.regs mRegT2 = 0 then 0 else 1) <
        wLen + 1 - st.witHead + (if st.regs mRegT2 = 0 then 0 else 1)) →
      HaltsWith prog dataBits M witBits wLen maxW maxMem st' b remFuel) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem
      { st with pc := off + 1, witHead := st.witHead + 1 } b (remFuel + 2) := by
  have hW1 : 1 ≤ st.width := by rw [hst.wEq]; exact h1W
  have hWne : st.width ≠ 0 := Nat.ne_of_gt hW1
  have hmLen : st.mem.length = base.length + (st.witHead - 1) := by
    rw [hst.memEq, List.length_append, List.length_ofFn]
  have hmPlus : st.mem.length + 1 ≤ maxMem := by
    have := hst.wh1; rw [hmLen]; omega
  have ht1Lt : st.regs mRegT1 + 1 < 2 ^ st.width := by
    have := hst.wh1; rw [hst.t1Eq, hst.wEq]; omega
  have hm1 : mRegM ≠ mRegT1 := by decide
  have hm2 : mRegM ≠ mRegT2 := by decide
  have hm3 : mRegM ≠ mRegT3 := by decide
  have hwl1 : mRegWLen ≠ mRegT1 := by decide
  have h31 : mRegT3 ≠ mRegT1 := by decide
  have h21 : mRegT2 ≠ mRegT1 := by decide
  let st1 : WordState 16 := { st with pc := off + 1, witHead := st.witHead + 1 }
  have hstep1 : stepWordInstr prog dataBits M witBits wLen st1 =
      Sum.inr { st1 with pc := off + 2, mem := st1.mem ++ [0] } := by
    simp [stepWordInstr, st1, hi1, hWne]
  let st2 : WordState 16 := { st1 with pc := off + 2, mem := st1.mem ++ [0] }
  have hinv2 : WordStateInv M wLen maxW maxMem st2 :=
    ⟨hinv1.1, by simp [st2, st1, hmPlus], hinv1.2.2.1,
      fun x hx => by
        dsimp [st2] at hx
        rcases List.mem_append.mp hx with h | h
        · exact hinv1.2.2.2.1 x h
        · simp only [List.mem_singleton] at h; rw [h]; exact Nat.two_pow_pos _
      , hinv1.2.2.2.2.1, hinv1.2.2.2.2.2.1, fun h => absurd h hWne⟩
  have hmod2 : wordMask st2.width (st2.regs mRegT1 + 1) = st2.regs mRegT1 + 1 :=
    Nat.mod_eq_of_lt ht1Lt
  have hstep2 : stepWordInstr prog dataBits M witBits wLen st2 =
      Sum.inr
        { st2 with
          pc := off + 8
          regs := Function.update st2.regs mRegT1 (st2.regs mRegT1 + 1) } := by
    have hne : st2.regs mRegT1 + 1 ≠ 2 ^ st2.width := Nat.ne_of_lt ht1Lt
    have hw2' : 1 ≤ st2.width := hW1
    simp [stepWordInstr, st2, hi2, hne, hw2', hmod2]
  let st3 : WordState 16 :=
    { st2 with pc := off + 8, regs := Function.update st2.regs mRegT1 (st2.regs mRegT1 + 1) }
  have hinv3 : WordStateInv M wLen maxW maxMem st3 := by
    refine ⟨hinv2.1, hinv2.2.1, fun j => ?_, hinv2.2.2.2.1, hinv2.2.2.2.2.1,
      hinv2.2.2.2.2.2.1, fun h => absurd h hWne⟩
    by_cases hj : j = mRegT1
    · subst hj; simpa [st3] using ht1Lt
    · simp [st3, Function.update_of_ne hj, hinv2.2.2.1 j]
  have hwh3 : st3.witHead = st.witHead + 1 := rfl
  have hmemEq3 : st3.mem =
      base ++ List.ofFn (fun j : Fin (st3.witHead - 1) => if witBits j.1 then 1 else 0) := by
    dsimp only [st3, st2, st1]
    rw [hst.memEq, List.append_assoc, list_ofFn_wit_step hst.wh1 witBits, hbit]
    simp
  have hpost3 : CopyWitInv M wLen W0 base witBits r0 st3 ∧
      (wLen + 1 - st3.witHead + (if st3.regs mRegT2 = 0 then 0 else 1) <
       wLen + 1 - st.witHead + (if st.regs mRegT2 = 0 then 0 else 1)) := by
    refine ⟨⟨hst.wEq, hst.dhEq, by rw [hwh3]; have := hst.wh1; omega,
        by rw [hwh3]; omega,
        by simp [st3, st2, st1, Function.update_of_ne hm1, hst.mEq],
        by simp [st3, st2, st1, Function.update_of_ne hwl1, hst.wlEq],
        by simp [st3, st2, st1, Function.update_of_ne h31, hst.t3Eq],
        by simp [st3, st2, st1, Function.update_self, hst.t1Eq]; have := hst.wh1; omega,
        hmemEq3,
        fun h => by simp only [st3, st2, st1, Function.update_of_ne h21] at h; exact absurd h hfnz,
        fun r hr1 hr2 hr3 hr7 => by
          simp [st3, st2, st1, Function.update_of_ne hr1, hst.pres r hr1 hr2 hr3 hr7]⟩, ?_⟩
    simp only [st3, st2, st1, Function.update_of_ne h21, ↓reduceIte, hfnz]
    omega
  have hct := hcont st3 rfl hinv3 hpost3
  have c2 := haltsWith_step (st := st2) (ins := .inc mRegT1 (off + 8) (off + 8)) hi2
    ⟨hW1, by omega, by omega⟩ hstep2 ⟨hinv3.1, hinv3.2.1⟩ hct
  exact haltsWith_step (st := st1) (ins := .allocWord (off + 2)) hi1
    ⟨hW1, hmPlus, by omega⟩ hstep1 ⟨hinv2.1, hinv2.2.1⟩ c2

theorem blockOk_copyWitStep {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {base : List ℕ}
    {witBits : ℕ → Bool} {r0 : Fin 16 → ℕ} {maxW maxMem : ℕ} (hMem : base.length + wLen ≤ maxMem)
    (hLtW : base.length + wLen + 1 < 2 ^ W0) (h1W : 1 ≤ W0) :
    BlockOk copyWitStepProg dataBits M witBits wLen maxW maxMem
      (fun s => CopyWitInv M wLen W0 base witBits r0 s ∧ s.regs mRegT2 ≠ 0)
      (fun sc s' => CopyWitInv M wLen W0 base witBits r0 s' ∧
        (wLen + 1 - s'.witHead + (if s'.regs mRegT2 = 0 then 0 else 1) <
         wLen + 1 - sc.witHead + (if sc.regs mRegT2 = 0 then 0 else 1)))
      (fun _ => 6) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hst, hfnz⟩ hcont
  simp only [copyWitStepProg_length] at hlen hcont
  have hi0 : prog[off]? = some (.witStep (off + 1) (off + 3) (off + 7)) := by
    simpa [shiftWordInstr] using
      relocatesTo_at (ins := .witStep 1 3 7) hrel (i := 0) (by simp [copyWitStepProg]) rfl
  have hi1 : prog[off + 1]? = some (.allocWord (off + 2)) := by
    simpa [shiftWordInstr] using
      relocatesTo_at (ins := .allocWord 2) hrel (i := 1) (by simp [copyWitStepProg]) rfl
  have hi2 : prog[off + 2]? = some (.inc mRegT1 (off + 8) (off + 8)) := by
    simpa [shiftWordInstr] using
      relocatesTo_at (ins := .inc mRegT1 8 8) hrel (i := 2) (by simp [copyWitStepProg]) rfl
  have hi3 : prog[off + 3]? = some (.allocWord (off + 4)) := by
    simpa [shiftWordInstr] using
      relocatesTo_at (ins := .allocWord 4) hrel (i := 3) (by simp [copyWitStepProg]) rfl
  have hi4 : prog[off + 4]? = some (.copy mRegT7 mRegT1 (off + 5)) := by
    simpa [shiftWordInstr] using
      relocatesTo_at (ins := .copy mRegT7 mRegT1 5) hrel (i := 4) (by simp [copyWitStepProg]) rfl
  have hi5 : prog[off + 5]? = some (.memStore mRegT7 mRegT3 (off + 6)) := by
    simpa [shiftWordInstr] using
      relocatesTo_at (ins := .memStore mRegT7 mRegT3 6) hrel (i := 5)
        (by simp [copyWitStepProg]) rfl
  have hi6 : prog[off + 6]? = some (.inc mRegT1 (off + 8) (off + 8)) := by
    simpa [shiftWordInstr] using
      relocatesTo_at (ins := .inc mRegT1 8 8) hrel (i := 6) (by simp [copyWitStepProg]) rfl
  have hi7 : prog[off + 7]? = some (.zero mRegT2 (off + 8)) := by
    simpa [shiftWordInstr] using
      relocatesTo_at (ins := .zero mRegT2 8) hrel (i := 7) (by simp [copyWitStepProg]) rfl
  have hi0' : prog[st.pc]? = some (.witStep (off + 1) (off + 3) (off + 7)) := by
    rw [hpc]; exact hi0
  have hW1 : 1 ≤ st.width := by rw [hst.wEq]; exact h1W
  have hWne : st.width ≠ 0 := Nat.ne_of_gt hW1
  have hsafe0 : WordStepSafe prog.length maxW maxMem st (.witStep (off + 1) (off + 3) (off + 7)) :=
    ⟨hW1, hst.wh1, by omega, by omega, by omega⟩
  have hm2 : mRegM ≠ mRegT2 := by decide
  have hwl2 : mRegWLen ≠ mRegT2 := by decide
  have h32 : mRegT3 ≠ mRegT2 := by decide
  have h21 : mRegT2 ≠ mRegT1 := by decide
  by_cases hwhLe : st.witHead ≤ wLen
  · have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with
          pc := if witBits (st.witHead - 1) then off + 3 else off + 1
          witHead := st.witHead + 1 } := by
      have hwhNz : st.witHead ≠ 0 := by have := hst.wh1; omega
      simp [stepWordInstr, hi0', hW1, hwhNz, hwhLe]
    let st1 : WordState 16 :=
      { st with
        pc := if witBits (st.witHead - 1) then off + 3 else off + 1
        witHead := st.witHead + 1 }
    have hinv1 : WordStateInv M wLen maxW maxMem st1 :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
        by dsimp only [st1]; have := hst.wh1; omega, fun h => absurd h hWne⟩
    cases hbit : witBits (st.witHead - 1)
    · have hinv1' : WordStateInv M wLen maxW maxMem
          { st with pc := off + 1, witHead := st.witHead + 1 } := by
        simpa [st1, hbit] using hinv1
      have hstep0' : stepWordInstr prog dataBits M witBits wLen st =
          Sum.inr { st with pc := off + 1, witHead := st.witHead + 1 } := by
        simpa [hbit] using hstep0
      have c1 := copyWitStep_false (off := off) hMem hLtW h1W hlen hi1 hi2 hst hfnz hwhLe hbit
        hinv1' hcont
      have c0 := haltsWith_step hi0' hsafe0 hstep0' ⟨hinv1'.1, hinv1'.2.1⟩ c1
      exact haltsWith_mono (by dsimp only; omega) c0
    · have hinv1' : WordStateInv M wLen maxW maxMem
          { st with pc := off + 3, witHead := st.witHead + 1 } := by
        simpa [st1, hbit] using hinv1
      have hstep0' : stepWordInstr prog dataBits M witBits wLen st =
          Sum.inr { st with pc := off + 3, witHead := st.witHead + 1 } := by
        simpa [hbit] using hstep0
      have c1 := copyWitStep_true (off := off) hMem hLtW h1W hlen hi3 hi4 hi5 hi6 hst hfnz hwhLe
        hbit hinv1' hcont
      have c0 := haltsWith_step hi0' hsafe0 hstep0' ⟨hinv1'.1, hinv1'.2.1⟩ c1
      exact haltsWith_mono (by dsimp only; omega) c0
  · have hwhEq : st.witHead = wLen + 1 := by have := hst.whLe; omega
    have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 7 } := by
      have hwhNz : st.witHead ≠ 0 := by have := hst.wh1; omega
      simp [stepWordInstr, hi0', hW1, hwhNz, hwhLe]
    let st1 : WordState 16 := { st with pc := off + 7 }
    have hinv1 : WordStateInv M wLen maxW maxMem st1 :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
        fun h => absurd h hWne⟩
    have hstep7 : stepWordInstr prog dataBits M witBits wLen st1 =
        Sum.inr { st1 with pc := off + 8, regs := Function.update st1.regs mRegT2 0 } := by
      simp [stepWordInstr, st1, hi7, hWne]
    let st2 : WordState 16 :=
      { st1 with pc := off + 8, regs := Function.update st1.regs mRegT2 0 }
    have hinv2 : WordStateInv M wLen maxW maxMem st2 := by
      refine ⟨hinv1.1, hinv1.2.1, fun j => ?_, hinv1.2.2.2.1, hinv1.2.2.2.2.1,
        hinv1.2.2.2.2.2.1, fun h => absurd h hWne⟩
      by_cases hj : j = mRegT2
      · subst hj; simp [st2]
      · simp [st2, Function.update_of_ne hj, hinv1.2.2.1 j]
    have hpost2 : CopyWitInv M wLen W0 base witBits r0 st2 ∧
        (wLen + 1 - st2.witHead + (if st2.regs mRegT2 = 0 then 0 else 1) <
         wLen + 1 - st.witHead + (if st.regs mRegT2 = 0 then 0 else 1)) := by
      refine ⟨⟨hst.wEq, hst.dhEq, hst.wh1, hst.whLe,
          by simp [st2, st1, Function.update_of_ne hm2, hst.mEq],
          by simp [st2, st1, Function.update_of_ne hwl2, hst.wlEq],
          by simp [st2, st1, Function.update_of_ne h32, hst.t3Eq],
          by simp [st2, st1, Function.update_of_ne h21.symm, hst.t1Eq],
          hst.memEq, fun _ => hwhEq,
          fun r hr1 hr2 hr3 hr7 => by
            simp [st2, st1, Function.update_of_ne hr2, hst.pres r hr1 hr2 hr3 hr7]⟩, ?_⟩
      simp only [st2, st1, Function.update_self, ↓reduceIte, hfnz]
      omega
    have hct := hcont st2 rfl hinv2 hpost2
    have c1 := haltsWith_step (st := st1) (ins := .zero mRegT2 (off + 8)) hi7
      ⟨hW1, by omega⟩ hstep7 ⟨hinv2.1, hinv2.2.1⟩ hct
    have c0 := haltsWith_step hi0' hsafe0 hstep0 ⟨hinv1.1, hinv1.2.1⟩ c1
    exact haltsWith_mono (by dsimp only; omega) c0

/-- Copy all `wLen` witness bits into `mem` at `[base.length .. base.length + wLen - 1]`. -/
def copyWitMemProg : List (WordInstr 16) :=
  seqProg
    (seqProg [.witReset 1]
      (seqProg (WordRAM.loadConstProg mRegT2 1) (WordRAM.loadConstProg mRegT3 1)))
    (whileRegNzProg [] mRegT2 copyWitStepProg)

theorem blockOk_copyWitMem {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {base : List ℕ}
    {witBits : ℕ → Bool} {maxW maxMem : ℕ} (hMem : base.length + wLen ≤ maxMem)
    (hLtW : base.length + wLen + 1 < 2 ^ W0) (h1W : 1 ≤ W0) :
    BlockOk copyWitMemProg dataBits M witBits wLen maxW maxMem
      (fun st => st.width = W0 ∧ st.dataHead = 1 ∧ st.mem = base ∧
        st.regs mRegM = M ∧ st.regs mRegWLen = wLen ∧ st.regs mRegT1 = base.length)
      (fun st st' => st'.width = W0 ∧ st'.dataHead = 1 ∧ st'.witHead = wLen + 1 ∧
        st'.mem = base ++ List.ofFn (fun j : Fin wLen => if witBits j.1 then 1 else 0) ∧
        st'.regs mRegM = M ∧ st'.regs mRegWLen = wLen ∧
        st'.regs mRegT1 = base.length + wLen ∧
        ∀ r, r ≠ mRegT1 → r ≠ mRegT2 → r ≠ mRegT3 → r ≠ mRegT7 → st'.regs r = st.regs r)
      (fun _ => 25 + (wLen + 2) * 8) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  have h1lt : 1 < 2 ^ W0 := lt_of_le_of_lt h1W (Nat.lt_pow_self (by decide))
  have h23 : BlockOk (seqProg (WordRAM.loadConstProg mRegT2 1) (WordRAM.loadConstProg mRegT3 1))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ 1 < 2 ^ s.width)
      (fun s s' => ∃ s1 : WordState 16,
        s1 = { s with pc := s1.pc, regs := Function.update s.regs mRegT2 1 } ∧
        s' = { s1 with pc := s'.pc, regs := Function.update s1.regs mRegT3 1 })
      (fun _ => 10) :=
    blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 2 + 1) (B2 := fun _ => 3 * Nat.clog 2 2 + 1)
      (Bseq := fun _ => 10)
      (blockOk_mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_loadConst mRegT2 1))
      (blockOk_loadConst mRegT3 1)
      (fun _ s1 hp hs1 => by rw [hs1]; exact hp)
      (fun _ _ => by have h : Nat.clog 2 2 = 1 := rfl; rw [h]; omega)
      (fun _ _ _ _ => by have h : Nat.clog 2 2 = 1 := rfl; rw [h]; omega)
  have hinit : BlockOk (seqProg [.witReset 1]
      (seqProg (WordRAM.loadConstProg mRegT2 1) (WordRAM.loadConstProg mRegT3 1)))
      dataBits M witBits wLen maxW maxMem
      (fun s => s = st)
      (fun _ s' => CopyWitInv M wLen W0 base witBits st.regs s' ∧ s'.regs mRegT2 = 1)
      (fun _ => 15) := by
    refine blockOk_mono (fun _ h => h) (fun s s' hs ⟨s1, hs1, s2, hs2, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 10) (Bseq := fun _ => 15)
        (blockOk_mono (fun s hs => by subst hs; rw [hpre.1]; exact h1W)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_witReset)
        h23
        (fun s s1 hs hs1 => by subst hs; rw [hs1, hpre.1]; exact ⟨h1W, h1lt⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    subst hs; rw [hs', hs2, hs1]; dsimp only
    have hm2 : mRegM ≠ mRegT2 := by decide
    have hm3 : mRegM ≠ mRegT3 := by decide
    have hwl2 : mRegWLen ≠ mRegT2 := by decide
    have hwl3 : mRegWLen ≠ mRegT3 := by decide
    have h12 : mRegT1 ≠ mRegT2 := by decide
    have h13 : mRegT1 ≠ mRegT3 := by decide
    have h23ne : mRegT2 ≠ mRegT3 := by decide
    refine ⟨⟨hpre.1, hpre.2.1, by simp, by simp,
        by simp [Function.update_of_ne hm2, Function.update_of_ne hm3, hpre.2.2.2.1],
        by simp [Function.update_of_ne hwl2, Function.update_of_ne hwl3, hpre.2.2.2.2.1],
        by simp [Function.update_self],
        by simp [Function.update_of_ne h12, Function.update_of_ne h13, hpre.2.2.2.2.2],
        by simp [hpre.2.2.1],
        fun h => by simp [Function.update_of_ne h23ne] at h,
        fun r _ hr2 hr3 _ => by simp [Function.update_of_ne hr2, Function.update_of_ne hr3]⟩,
      by simp [Function.update_of_ne h23ne]⟩
  have hwhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := copyWitStepProg)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
    (rCond := mRegT2) (Inv := CopyWitInv M wLen W0 base witBits st.regs)
    (BodyPre := fun s => CopyWitInv M wLen W0 base witBits st.regs s ∧ s.regs mRegT2 ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => CopyWitInv M wLen W0 base witBits st.regs s ∧ s.regs mRegT2 = 0)
    (Var := fun s => wLen + 1 - s.witHead + (if s.regs mRegT2 = 0 then 0 else 1))
    0 6
    (fun _ h => by rw [h.wEq]; exact h1W)
    (fun _ _ h hc => by rw [hc, h.wEq]; exact h1W)
    (fun _ _ h => ⟨h.wEq, h.dhEq, h.wh1, h.whLe, h.mEq, h.wlEq, h.t3Eq, h.t1Eq, h.memEq,
      h.flagZero, h.pres⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.wEq, h.dhEq, h.wh1, h.whLe, h.mEq, h.wlEq, h.t3Eq, h.t1Eq, h.memEq,
      h.flagZero, h.pres⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.wEq, h.dhEq, h.wh1, h.whLe, h.mEq, h.wlEq, h.t3Eq, h.t1Eq, h.memEq,
      h.flagZero, h.pres⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_nop (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
        (maxW := maxW) (maxMem := maxMem)))
    (blockOk_copyWitStep hMem hLtW h1W)
    (fun _ _ hi hc hz => by
      rw [hc] at hz ⊢
      exact ⟨⟨hi.wEq, hi.dhEq, hi.wh1, hi.whLe, hi.mEq, hi.wlEq, hi.t3Eq, hi.t1Eq, hi.memEq,
        hi.flagZero, hi.pres⟩, hz⟩)
    (fun _ _ hi hc hnz => by
      rw [hc] at hnz ⊢
      exact ⟨⟨⟨hi.wEq, hi.dhEq, hi.wh1, hi.whLe, hi.mEq, hi.wlEq, hi.t3Eq, hi.t1Eq, hi.memEq,
        hi.flagZero, hi.pres⟩, hnz⟩, le_refl _⟩)
    (fun s ⟨_, hnz⟩ => by simp only [hnz, ↓reduceIte]; omega)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hseq := blockOk_seq (B1 := fun _ => 15)
    (B2 := fun s => (wLen + 1 - s.witHead + (if s.regs mRegT2 = 0 then 0 else 1) + 1) * 8)
    (Bseq := fun _ => 25 + (wLen + 2) * 8)
    hinit hwhile (fun _ _ _ h => h.1) (fun _ _ => by omega)
    (fun _ s1 _ ⟨hi1, _⟩ => by
      have h1 : wLen + 1 - s1.witHead + (if s1.regs mRegT2 = 0 then 0 else 1) + 1 ≤ wLen + 2 := by
        have := hi1.wh1; split_ifs <;> omega
      have h2 := Nat.mul_le_mul_right 8 h1
      omega)
  refine hseq prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, hiEnd, hf0⟩ => ?_)
  have hwh : st'.witHead = wLen + 1 := hiEnd.flagZero hf0
  refine hcont st' hpc' hinv' ⟨hiEnd.wEq, hiEnd.dhEq, hwh, ?_, hiEnd.mEq, hiEnd.wlEq, ?_,
    hiEnd.pres⟩
  · have := hiEnd.memEq; rw [hwh] at this; simpa using this
  · have := hiEnd.t1Eq; rw [hwh] at this; simpa using this

/-- Memory invariant maintained throughout `MiniVM` execution:
`mem[M] = mem.length`, `codeWords code` at `[M+2 .. M+1+2*code.length]`,
and `witBits` at `[M+2+2*code.length .. M+1+2*code.length+wLen]`. -/
structure MiniMemInv (M wLen : ℕ) (witBits : ℕ → Bool) (code : List MiniInstr)
    (mem : List ℕ) : Prop where
  lenGe : M + 2 + 2 * code.length + wLen ≤ mem.length
  memLenSlot : mem[M]'(by omega) = mem.length
  codeOk : ∀ i (hi : i < code.length),
    mem[M + 2 + 2 * i]'(by omega) = code[i].op.toNat ∧
    mem[M + 2 + 2 * i + 1]'(by omega) = code[i].imm
  witOk : ∀ idx (hidx : idx < wLen),
    mem[M + 2 + 2 * code.length + idx]'(by omega) = if witBits idx then 1 else 0

theorem miniMemInv_init (dataBits witBits : ℕ → Bool) (M wLen : ℕ) (code : List MiniInstr) :
    MiniMemInv M wLen witBits code (miniInitState dataBits witBits M wLen code).mem := by
  have hlen := miniInitState_mem_length dataBits witBits M wLen code
  refine ⟨by omega, ?_, fun i hi => ?_, fun idx hidx => ?_⟩
  · simp only [miniInitState, List.getElem_append, List.length_append, List.length_ofFn,
      codeWords_length, List.length_cons, List.length_nil]
    split_ifs <;> simp_all <;> omega
  · constructor
    · simp only [miniInitState]
      rw [List.getElem_append_left (by
        simp [List.length_append, List.length_ofFn, codeWords_length, List.length_cons]
        omega)]
      rw [List.getElem_append_right (by
        simp [List.length_append, List.length_ofFn, List.length_cons])]
      simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      have hidx : M + 2 + 2 * i - (M + (0 + 1 + 1)) = 2 * i := by omega
      simp [hidx, codeWords_getElem_even code i hi]
    · simp only [miniInitState]
      rw [List.getElem_append_left (by
        simp [List.length_append, List.length_ofFn, codeWords_length, List.length_cons]
        omega)]
      rw [List.getElem_append_right (by
        simp [List.length_append, List.length_ofFn, List.length_cons]
        omega)]
      simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      have hidx : M + 2 + 2 * i + 1 - (M + (0 + 1 + 1)) = 2 * i + 1 := by omega
      simp [hidx, codeWords_getElem_odd code i hi]
  · simp only [miniInitState]
    rw [List.getElem_append_right (by
      simp [List.length_append, List.length_ofFn, codeWords_length, List.length_cons]
      omega)]
    simp only [List.length_append, List.length_ofFn, codeWords_length, List.length_cons,
      List.length_nil]
    have hsub : M + 2 + 2 * code.length + idx - (M + (0 + 1 + 1) + 2 * code.length) = idx := by
      omega
    simp [hsub]

theorem miniMemInv_append_setLen {M wLen : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {mem extra : List ℕ} (h : MiniMemInv M wLen witBits code mem) :
    MiniMemInv M wLen witBits code ((mem ++ extra).set M (mem.length + extra.length)) := by
  have hltM : M < mem.length := by have := h.lenGe; omega
  have hltLen : M < (mem ++ extra).length := by simp; omega
  refine ⟨by simp only [List.length_set, List.length_append]; have := h.lenGe; omega, ?_,
      fun i hi => ?_, fun idx hidx => ?_⟩
  · simp [List.length_append]
  · constructor
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by have := h.lenGe; omega)]
      exact (h.codeOk i hi).1
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by have := h.lenGe; omega)]
      exact (h.codeOk i hi).2
  · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by have := h.lenGe; omega)]
    exact h.witOk idx hidx

theorem miniMemInv_set_slot1 {M wLen v : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {mem : List ℕ} (h : MiniMemInv M wLen witBits code mem) :
    MiniMemInv M wLen witBits code (mem.set (M + 1) v) := by
  refine ⟨by simp only [List.length_set]; exact h.lenGe, ?_, fun i hi => ?_, fun idx hidx => ?_⟩
  · simp only [List.length_set]
    rw [List.getElem_set_ne (by omega)]
    exact h.memLenSlot
  · constructor
    · rw [List.getElem_set_ne (by omega)]; exact (h.codeOk i hi).1
    · rw [List.getElem_set_ne (by omega)]; exact (h.codeOk i hi).2
  · rw [List.getElem_set_ne (by omega)]; exact h.witOk idx hidx

theorem miniMemInv_set_heap {M wLen addr v : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {mem : List ℕ} (h : MiniMemInv M wLen witBits code mem)
    (hHeap : M + 2 + 2 * code.length + wLen ≤ addr) :
    MiniMemInv M wLen witBits code (mem.set addr v) := by
  refine ⟨by simp only [List.length_set]; exact h.lenGe, ?_, fun i hi => ?_, fun idx hidx => ?_⟩
  · simp only [List.length_set]
    rw [List.getElem_set_ne (by omega)]
    exact h.memLenSlot
  · constructor
    · rw [List.getElem_set_ne (by omega)]; exact (h.codeOk i hi).1
    · rw [List.getElem_set_ne (by omega)]; exact (h.codeOk i hi).2
  · rw [List.getElem_set_ne (by omega)]; exact h.witOk idx hidx

/-- Interpreter state invariant relating `MiniState` and `WordState 16`. -/
structure MiniVMInv (M wLen W0 : ℕ) (witBits : ℕ → Bool) (code : List MiniInstr)
    (ms : MiniState) (st : WordState 16) : Prop where
  wEq : st.width = W0
  wPos : 1 ≤ W0
  dhEq : st.dataHead = 1
  whEq : st.witHead = wLen + 1
  mEq : st.regs mRegM = M
  wlEq : st.regs mRegWLen = wLen
  pcEq : st.regs mRegPC = ms.pc
  spEq : st.regs mRegSP = ms.sp
  cspEq : st.regs mRegCSP = ms.csp
  wbEq : st.regs mRegWitBase = M + 2 + 2 * code.length
  memEq : st.mem = ms.mem
  memInv : MiniMemInv M wLen witBits code ms.mem

private theorem list_set_append2_at {l : List ℕ} {a b : ℕ} :
    ((l ++ [0, 0]).set l.length a).set (l.length + 1) b = l ++ [a, b] := by
  induction l with
  | nil => rfl
  | cons x xs _ => simp

/-- Push `rVal` onto cons-list stack rooted at `rHead`, updating `mem[M] := mem'.length`. -/
def pushConsProg (rHead rVal : Fin 16) : List (WordInstr 16) :=
  seqProg
    (seqProg
      (seqProg [.copy mRegT1 mRegM 1] [.memLoad mRegT2 mRegT1 1])
      (seqProg [.allocWord 1] [.allocWord 1]))
    (seqProg
      (seqProg
        (seqProg [.copy mRegT1 mRegT2 1] [.memStore mRegT1 rVal 1])
        (seqProg [.copy mRegT1 mRegT2 1] [.inc mRegT1 1 1]))
      (seqProg
        (seqProg
          (seqProg [.copy mRegT3 rHead 1] [.memStore mRegT1 mRegT3 1])
          [.copy rHead mRegT2 1])
        (seqProg
          (seqProg [.inc mRegT2 1 1] [.inc mRegT2 1 1])
          (seqProg [.copy mRegT1 mRegM 1] [.memStore mRegT1 mRegT2 1]))))

theorem pushConsProg_length (rHead rVal : Fin 16) : (pushConsProg rHead rVal).length = 15 := rfl

theorem blockOk_pushCons (rHead rVal : Fin 16)
    (hhM : rHead ≠ mRegM) (hh1 : rHead ≠ mRegT1) (hh2 : rHead ≠ mRegT2)
    (hv1 : rVal ≠ mRegT1) (hv2 : rVal ≠ mRegT2)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (pushConsProg rHead rVal) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs mRegM < st.mem.length ∧
        st.mem[st.regs mRegM]? = some st.mem.length ∧
        st.mem.length + 2 ≤ maxMem ∧ st.mem.length + 2 < 2 ^ st.width)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧
        st'.mem = (st.mem ++ [st.regs rVal, st.regs rHead]).set (st.regs mRegM)
          (st.mem.length + 2) ∧
        st'.regs rHead = st.mem.length ∧
        ∀ r, r ≠ rHead → r ≠ mRegT1 → r ≠ mRegT2 → r ≠ mRegT3 → st'.regs r = st.regs r)
      (fun _ => 15) := by
  have hm1 : mRegM ≠ mRegT1 := by decide
  have hm2 : mRegM ≠ mRegT2 := by decide
  have hm3 : mRegM ≠ mRegT3 := by decide
  have h12 : mRegT1 ≠ mRegT2 := by decide
  have h23 : mRegT2 ≠ mRegT3 := by decide
  have h13 : mRegT1 ≠ mRegT3 := by decide
  have p1 : BlockOk (seqProg
      (seqProg [.copy mRegT1 mRegM 1] [.memLoad mRegT2 mRegT1 1])
      (seqProg [.allocWord 1] [.allocWord 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegM < s.mem.length ∧
        s.mem[s.regs mRegM]? = some s.mem.length ∧
        s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ s.width)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem ++ [0, 0] ∧ s'.regs mRegT2 = s.mem.length ∧
        ∀ r, r ≠ mRegT1 → r ≠ mRegT2 → s'.regs r = s.regs r)
      (fun _ => 4) := by
    have p1a : BlockOk (seqProg [.copy mRegT1 mRegM 1] [.memLoad mRegT2 mRegT1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegM < s.mem.length ∧
          s.mem[s.regs mRegM]? = some s.mem.length)
        (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
          s'.mem = s.mem ∧ s'.regs mRegT2 = s.mem.length ∧
          ∀ r, r ≠ mRegT1 → r ≠ mRegT2 → s'.regs r = s.regs r)
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' ⟨hw, hlt, hget⟩ ⟨s1, hs1, h, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_copy mRegT1 mRegM))
          (blockOk_memLoad mRegT2 mRegT1)
          (fun s s1 ⟨hw, hlt, _⟩ hs1 => by rw [hs1]; exact ⟨hw, by simp [hlt]⟩)
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      have hs1_w : s1.width = s.width := by rw [hs1]
      have hs1_dh : s1.dataHead = s.dataHead := by rw [hs1]
      have hs1_wh : s1.witHead = s.witHead := by rw [hs1]
      have hs1_mem : s1.mem = s.mem := by rw [hs1]
      have hs1_r : s1.regs = Function.update s.regs mRegT1 (s.regs mRegM) := by rw [hs1]
      have hidx1 : s1.regs mRegT1 = s.regs mRegM := by rw [hs1_r, Function.update_self]
      have hval : s1.mem[s1.regs mRegT1]'h = s.mem[s.regs mRegM]'hlt := by
        simp only [hs1_mem, hidx1]
      rw [hs']
      refine ⟨hs1_w, hs1_dh, hs1_wh, hs1_mem, ?_, fun r hr1 hr2 => ?_⟩
      · simp only [Function.update_self]; rw [hval]
        rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
      · simp [hs1_r, Function.update_of_ne hr2, Function.update_of_ne hr1]
    have p1b : BlockOk (seqProg ([.allocWord 1] : List (WordInstr 16)) [.allocWord 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.mem.length + 2 ≤ maxMem)
        (fun s s' => s' = { s with pc := s'.pc, mem := s.mem ++ [0, 0] }) (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => ⟨h.1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            blockOk_allocWord)
          blockOk_allocWord
          (fun _ s1 ⟨hw, hmm⟩ hs1 => by rw [hs1]; simp; omega)
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]; simp [List.append_assoc]
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 2) (Bseq := fun _ => 4)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun _ _ _ h => h)
          (fun _ _ => le_refl _) p1a)
        p1b
        (fun s s1 ⟨hw, hlt, hget, hmm, _⟩ hs1 => by
          rcases hs1 with ⟨w1, _, _, m1, _, _⟩; rw [w1, m1]; exact ⟨hw, hmm⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs1 with ⟨w1, dh1, wh1, m1, t2_1, pres1⟩
    rw [hs']; exact ⟨w1, dh1, wh1, by rw [m1], t2_1, pres1⟩
  have p2 : BlockOk (seqProg
      (seqProg [.copy mRegT1 mRegT2 1] [.memStore mRegT1 rVal 1])
      (seqProg [.copy mRegT1 mRegT2 1] [.inc mRegT1 1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT2 + 1 < s.mem.length ∧
        s.regs mRegT2 + 1 < 2 ^ s.width)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem.set (s.regs mRegT2) (s.regs rVal) ∧
        s'.regs mRegT1 = s.regs mRegT2 + 1 ∧
        ∀ r, r ≠ mRegT1 → s'.regs r = s.regs r)
      (fun _ => 4) := by
    have p2a : BlockOk (seqProg [.copy mRegT1 mRegT2 1] [.memStore mRegT1 rVal 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegT2 < s.mem.length)
        (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
          s'.mem = s.mem.set (s.regs mRegT2) (s.regs rVal) ∧
          ∀ r, r ≠ mRegT1 → s'.regs r = s.regs r)
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_copy mRegT1 mRegT2))
          (blockOk_memStore mRegT1 rVal hv1)
          (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, hlt])
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]
      refine ⟨rfl, rfl, rfl, ?_, fun r hr => ?_⟩
      · simp [Function.update_self, Function.update_of_ne hv1]
      · simp [Function.update_of_ne hr]
    have p2b : BlockOk (seqProg [.copy mRegT1 mRegT2 1] [.inc mRegT1 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegT2 + 1 < 2 ^ s.width)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs mRegT1 (s.regs mRegT2 + 1) })
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_copy mRegT1 mRegT2))
          (blockOk_inc mRegT1)
          (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, hlt])
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]; simp
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 2) (Bseq := fun _ => 4)
        (blockOk_mono (fun _ h => ⟨h.1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) p2a)
        p2b
        (fun s s1 ⟨hw, hlt, hp1⟩ hs1 => by
          rcases hs1 with ⟨w1, _, _, _, pres1⟩
          rw [w1, pres1 _ h12.symm]; exact ⟨hw, hp1⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs1 with ⟨w1, dh1, wh1, m1, pres1⟩
    rw [hs']; dsimp only
    refine ⟨w1, dh1, wh1, m1, by simp [pres1 _ h12.symm], fun r hr => ?_⟩
    simp [Function.update_of_ne hr, pres1 r hr]
  have p3 : BlockOk (seqProg
      (seqProg [.copy mRegT3 rHead 1] [.memStore mRegT1 mRegT3 1])
      [.copy rHead mRegT2 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT1 < s.mem.length)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem.set (s.regs mRegT1) (s.regs rHead) ∧
        s'.regs rHead = s.regs mRegT2 ∧
        ∀ r, r ≠ rHead → r ≠ mRegT1 → r ≠ mRegT3 → s'.regs r = s.regs r)
      (fun _ => 3) := by
    have p3a : BlockOk (seqProg [.copy mRegT3 rHead 1] [.memStore mRegT1 mRegT3 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegT1 < s.mem.length)
        (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
          s'.mem = s.mem.set (s.regs mRegT1) (s.regs rHead) ∧
          ∀ r, r ≠ mRegT1 → r ≠ mRegT3 → s'.regs r = s.regs r)
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_copy mRegT3 rHead))
          (blockOk_memStore mRegT1 mRegT3 h13.symm)
          (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, Function.update_of_ne h13, hlt])
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]; dsimp only
      refine ⟨rfl, rfl, rfl, by simp [Function.update_of_ne h13], fun r hr1 hr3 => ?_⟩
      simp [Function.update_of_ne hr1, Function.update_of_ne hr3]
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 1) (Bseq := fun _ => 3)
        p3a (blockOk_copy rHead mRegT2)
        (fun _ s1 ⟨hw, _⟩ hs1 => by rcases hs1 with ⟨w1, _, _, _, _⟩; rw [w1]; exact hw)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs1 with ⟨w1, dh1, wh1, m1, pres1⟩
    rw [hs']; dsimp only
    refine ⟨w1, dh1, wh1, m1, by simp [pres1 _ h12.symm h23], fun r hrh hr1 hr3 => ?_⟩
    simp [Function.update_of_ne hrh, pres1 r hr1 hr3]
  have p4 : BlockOk (seqProg
      (seqProg [.inc mRegT2 1 1] [.inc mRegT2 1 1])
      (seqProg [.copy mRegT1 mRegM 1] [.memStore mRegT1 mRegT2 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT2 + 2 < 2 ^ s.width ∧ s.regs mRegM < s.mem.length)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem.set (s.regs mRegM) (s.regs mRegT2 + 2) ∧
        ∀ r, r ≠ mRegT1 → r ≠ mRegT2 → s'.regs r = s.regs r)
      (fun _ => 4) := by
    have p4a : BlockOk (seqProg [.inc mRegT2 1 1] [.inc mRegT2 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegT2 + 2 < 2 ^ s.width)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs mRegT2 (s.regs mRegT2 + 2) })
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => ⟨h.1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_inc mRegT2))
          (blockOk_inc mRegT2)
          (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp; omega)
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]; simp
    have p4b : BlockOk (seqProg [.copy mRegT1 mRegM 1] [.memStore mRegT1 mRegT2 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegM < s.mem.length)
        (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
          s'.mem = s.mem.set (s.regs mRegM) (s.regs mRegT2) ∧
          ∀ r, r ≠ mRegT1 → s'.regs r = s.regs r)
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_copy mRegT1 mRegM))
          (blockOk_memStore mRegT1 mRegT2 h12.symm)
          (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, hlt])
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]
      refine ⟨rfl, rfl, rfl, ?_, fun r hr => ?_⟩
      · simp [Function.update_self, Function.update_of_ne h12.symm]
      · simp [Function.update_of_ne hr]
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 2) (Bseq := fun _ => 4)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) p4a)
        p4b
        (fun s s1 ⟨hw, _, hm⟩ hs1 => by
          rw [hs1]; simp [hw, Function.update_of_ne hm2, hm])
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs' with ⟨w', dh', wh', m', pres'⟩
    rw [hs1] at w' dh' wh' m' pres'
    dsimp only at w' dh' wh' m' pres'
    refine ⟨w', dh', wh', ?_, fun r hr1 hr2 => ?_⟩
    · rw [m', Function.update_of_ne hm2, Function.update_self]
    · rw [pres' r hr1, Function.update_of_ne hr2]
  have p34 : BlockOk (seqProg
      (seqProg
        (seqProg [.copy mRegT3 rHead 1] [.memStore mRegT1 mRegT3 1])
        [.copy rHead mRegT2 1])
      (seqProg
        (seqProg [.inc mRegT2 1 1] [.inc mRegT2 1 1])
        (seqProg [.copy mRegT1 mRegM 1] [.memStore mRegT1 mRegT2 1])))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT1 < s.mem.length ∧
        s.regs mRegT2 + 2 < 2 ^ s.width ∧ s.regs mRegM < s.mem.length)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = (s.mem.set (s.regs mRegT1) (s.regs rHead)).set (s.regs mRegM) (s.regs mRegT2 + 2) ∧
        s'.regs rHead = s.regs mRegT2 ∧
        ∀ r, r ≠ rHead → r ≠ mRegT1 → r ≠ mRegT2 → r ≠ mRegT3 → s'.regs r = s.regs r)
      (fun _ => 7) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3) (B2 := fun _ => 4) (Bseq := fun _ => 7)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) p3)
        p4
        (fun s s1 ⟨hw, _, ht2, hm⟩ hs1 => by
          rcases hs1 with ⟨w1, _, _, m1, _, pres1⟩
          refine ⟨w1 ▸ hw, ?_, ?_⟩
          · rw [w1, pres1 mRegT2 hh2.symm h12.symm h23]; exact ht2
          · rw [m1, List.length_set, pres1 mRegM hhM.symm hm1 hm3]; exact hm)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs1 with ⟨w1, dh1, wh1, m1, rh1, pres1⟩
    rcases hs' with ⟨w2, dh2, wh2, m2, pres2⟩
    refine ⟨w2.trans w1, dh2.trans dh1, wh2.trans wh1, ?_, ?_, fun r hrh hr1 hr2 hr3 => ?_⟩
    · rw [m2, m1, pres1 mRegM hhM.symm hm1 hm3, pres1 mRegT2 hh2.symm h12.symm h23]
    · rw [pres2 rHead hh1 hh2, rh1]
    · rw [pres2 r hr1 hr2, pres1 r hrh hr1 hr3]
  have p234 : BlockOk (seqProg
      (seqProg
        (seqProg [.copy mRegT1 mRegT2 1] [.memStore mRegT1 rVal 1])
        (seqProg [.copy mRegT1 mRegT2 1] [.inc mRegT1 1 1]))
      (seqProg
        (seqProg
          (seqProg [.copy mRegT3 rHead 1] [.memStore mRegT1 mRegT3 1])
          [.copy rHead mRegT2 1])
        (seqProg
          (seqProg [.inc mRegT2 1 1] [.inc mRegT2 1 1])
          (seqProg [.copy mRegT1 mRegM 1] [.memStore mRegT1 mRegT2 1]))))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT2 + 1 < s.mem.length ∧
        s.regs mRegT2 + 2 < 2 ^ s.width ∧ s.regs mRegM < s.mem.length)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = ((s.mem.set (s.regs mRegT2) (s.regs rVal)).set (s.regs mRegT2 + 1)
          (s.regs rHead)).set (s.regs mRegM) (s.regs mRegT2 + 2) ∧
        s'.regs rHead = s.regs mRegT2 ∧
        ∀ r, r ≠ rHead → r ≠ mRegT1 → r ≠ mRegT2 → r ≠ mRegT3 → s'.regs r = s.regs r)
      (fun _ => 11) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 4) (B2 := fun _ => 7) (Bseq := fun _ => 11)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1, by omega⟩) (fun _ _ _ h => h)
          (fun _ _ => le_refl _) p2)
        p34
        (fun s s1 ⟨hw, hlt, ht2, hm⟩ hs1 => by
          rcases hs1 with ⟨w1, _, _, m1, t1_1, pres1⟩
          refine ⟨w1 ▸ hw, ?_, ?_, ?_⟩
          · rw [m1, List.length_set, t1_1]; exact hlt
          · rw [w1, pres1 mRegT2 h12.symm]; exact ht2
          · rw [m1, List.length_set, pres1 mRegM hm1]; exact hm)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs1 with ⟨w1, dh1, wh1, m1, t1_1, pres1⟩
    rcases hs' with ⟨w2, dh2, wh2, m2, rh2, pres2⟩
    refine ⟨w2.trans w1, dh2.trans dh1, wh2.trans wh1, ?_, ?_, fun r hrh hr1 hr2 hr3 => ?_⟩
    · rw [m2, m1, t1_1, pres1 rHead hh1, pres1 mRegM hm1, pres1 mRegT2 h12.symm]
    · rw [rh2, pres1 mRegT2 h12.symm]
    · rw [pres2 r hrh hr1 hr2 hr3, pres1 r hr1]
  have pfull := blockOk_seq (B1 := fun _ => 4) (B2 := fun _ => 11) (Bseq := fun _ => 15)
    p1 p234
    (fun s s1 ⟨hw, hm, _, hmm, hmLt⟩ hs1 => by
      rcases hs1 with ⟨w1, _, _, m1, t2_1, pres1⟩
      refine ⟨w1 ▸ hw, ?_, ?_, ?_⟩
      · rw [m1, t2_1, List.length_append]; simp
      · rw [w1, t2_1]; exact hmLt
      · rw [m1, List.length_append, pres1 mRegM hm1 hm2]; simp; omega)
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
    (fun _ _ => le_refl _) pfull
  rcases hs1 with ⟨w1, dh1, wh1, m1, t2_1, pres1⟩
  rcases hs' with ⟨w2, dh2, wh2, m2, rh2, pres2⟩
  refine ⟨w2.trans w1, dh2.trans dh1, wh2.trans wh1, ?_, ?_, fun r hrh hr1 hr2 hr3 => ?_⟩
  · rw [m2, m1, t2_1, pres1 rVal hv1 hv2, pres1 rHead hh1 hh2, pres1 mRegM hm1 hm2,
      list_set_append2_at]
  · rw [rh2, t2_1]
  · rw [pres2 r hrh hr1 hr2 hr3]
    by_cases h12' : r = mRegT1 ∨ r = mRegT2
    · rcases h12' with rfl | rfl <;> contradiction
    · push Not at h12'; exact pres1 r h12'.1 h12'.2

/-- Pop one element from cons-list stack rooted at `rHead` into `rDst`. -/
def popConsProg (rHead rDst : Fin 16) : List (WordInstr 16) :=
  seqProg
    (seqProg [.copy mRegT1 rHead 1] [.memLoad rDst mRegT1 1])
    (seqProg (seqProg [.copy mRegT1 rHead 1] [.inc mRegT1 1 1]) [.memLoad rHead mRegT1 1])

theorem popConsProg_length (rHead rDst : Fin 16) : (popConsProg rHead rDst).length = 5 := rfl

theorem blockOk_popCons (rHead rDst : Fin 16)
    (hhd : rHead ≠ rDst) (hh1 : rHead ≠ mRegT1) (hd1 : rDst ≠ mRegT1)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (popConsProg rHead rDst) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs rHead + 1 < st.mem.length ∧
        st.regs rHead + 1 < 2 ^ st.width)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
        st'.regs rDst = st.mem.getD (st.regs rHead) 0 ∧
        st'.regs rHead = st.mem.getD (st.regs rHead + 1) 0 ∧
        ∀ r, r ≠ rHead → r ≠ rDst → r ≠ mRegT1 → st'.regs r = st.regs r)
      (fun _ => 5) := by
  have q1 : BlockOk (seqProg [.copy mRegT1 rHead 1] [.memLoad rDst mRegT1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs rHead < s.mem.length)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem ∧ s'.regs rDst = s.mem.getD (s.regs rHead) 0 ∧
        ∀ r, r ≠ rDst → r ≠ mRegT1 → s'.regs r = s.regs r)
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hw, hlt⟩ ⟨s1, hs1, hlt1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy mRegT1 rHead))
        (blockOk_memLoad rDst mRegT1)
        (fun s s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, hlt])
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    have hs1_w : s1.width = s.width := by rw [hs1]
    have hs1_dh : s1.dataHead = s.dataHead := by rw [hs1]
    have hs1_wh : s1.witHead = s.witHead := by rw [hs1]
    have hs1_mem : s1.mem = s.mem := by rw [hs1]
    have hs1_r : s1.regs = Function.update s.regs mRegT1 (s.regs rHead) := by rw [hs1]
    have hidx1 : s1.regs mRegT1 = s.regs rHead := by rw [hs1_r, Function.update_self]
    have hval : s1.mem[s1.regs mRegT1]'hlt1 = s.mem[s.regs rHead]'hlt := by
      simp only [hs1_mem, hidx1]
    rw [hs']
    refine ⟨hs1_w, hs1_dh, hs1_wh, hs1_mem, ?_, fun r hrd hr1 => ?_⟩
    · simp only [Function.update_self, hval, List.getD, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp [hs1_r, Function.update_of_ne hrd, Function.update_of_ne hr1]
  have q2 : BlockOk (seqProg
      (seqProg [.copy mRegT1 rHead 1] [.inc mRegT1 1 1]) [.memLoad rHead mRegT1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs rHead + 1 < s.mem.length ∧ s.regs rHead + 1 < 2 ^ s.width)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem ∧ s'.regs rHead = s.mem.getD (s.regs rHead + 1) 0 ∧
        ∀ r, r ≠ rHead → r ≠ mRegT1 → s'.regs r = s.regs r)
      (fun _ => 3) := by
    have q2a : BlockOk (seqProg [.copy mRegT1 rHead 1] [.inc mRegT1 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs rHead + 1 < 2 ^ s.width)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs mRegT1 (s.regs rHead + 1) })
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_copy mRegT1 rHead))
          (blockOk_inc mRegT1)
          (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, hlt])
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]; dsimp only
      have hupd : Function.update (Function.update s.regs mRegT1 (s.regs rHead)) mRegT1
          (Function.update s.regs mRegT1 (s.regs rHead) mRegT1 + 1) =
          Function.update s.regs mRegT1 (s.regs rHead + 1) := by
        funext r; by_cases hr : r = mRegT1 <;> simp [hr]
      simp
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hw, hlt, _⟩ ⟨s1, hs1, hlt1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 1) (Bseq := fun _ => 3)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.2⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) q2a)
        (blockOk_memLoad rHead mRegT1)
        (fun _ s1 ⟨hw, hlt, _⟩ hs1 => by rw [hs1]; simp [hw, hlt])
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    have hs1_w : s1.width = s.width := by rw [hs1]
    have hs1_dh : s1.dataHead = s.dataHead := by rw [hs1]
    have hs1_wh : s1.witHead = s.witHead := by rw [hs1]
    have hs1_mem : s1.mem = s.mem := by rw [hs1]
    have hs1_r : s1.regs = Function.update s.regs mRegT1 (s.regs rHead + 1) := by rw [hs1]
    have hidx1 : s1.regs mRegT1 = s.regs rHead + 1 := by rw [hs1_r, Function.update_self]
    have hval : s1.mem[s1.regs mRegT1]'hlt1 = s.mem[s.regs rHead + 1]'hlt := by
      simp only [hs1_mem, hidx1]
    rw [hs']
    refine ⟨hs1_w, hs1_dh, hs1_wh, hs1_mem, ?_, fun r hrh hr1 => ?_⟩
    · simp only [Function.update_self, hval, List.getD, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp [hs1_r, Function.update_of_ne hrh, Function.update_of_ne hr1]
  refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
    (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 3) (Bseq := fun _ => 5)
      (blockOk_mono (fun _ h => ⟨h.1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) q1)
      q2
      (fun s s1 ⟨hw, hlt1, hp1⟩ hs1 => by
        rcases hs1 with ⟨w1, _, _, m1, _, pres1⟩
        rw [w1, m1, pres1 rHead hhd hh1]; exact ⟨hw, hlt1, hp1⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide))
  rcases hs1 with ⟨w1, dh1, wh1, m1, rd1, pres1⟩
  rcases hs' with ⟨w2, dh2, wh2, m2, rh2, pres2⟩
  refine ⟨w2.trans w1, dh2.trans dh1, wh2.trans wh1, m2.trans m1, ?_, ?_, fun r hrh hrd hr1 => ?_⟩
  · rw [pres2 rDst hhd.symm hd1, rd1]
  · rw [rh2, m1, pres1 rHead hhd hh1]
  · rw [pres2 r hrh hr1, pres1 r hrd hr1]

/-- Binary-tree opcode dispatcher over `lo .. lo + len - 1`, branching on `rKey < mid`. -/
def dispatchRangeProg (rKey rTmp rCmp : Fin 16) (handlers : ℕ → List (WordInstr 16))
    (lo : ℕ) : ℕ → List (WordInstr 16)
  | 0 => []
  | 1 => handlers lo
  | n + 2 =>
    let mid := lo + (n + 2) / 2
    seqProg (WordRAM.loadConstProg rTmp mid)
      (ifLtRegProg rCmp rKey rTmp
        (dispatchRangeProg rKey rTmp rCmp handlers lo ((n + 2) / 2))
        (dispatchRangeProg rKey rTmp rCmp handlers mid (n + 2 - (n + 2) / 2)))

theorem blockOk_dispatchRange (rKey rTmp rCmp : Fin 16)
    (hKT : rKey ≠ rTmp) (hKC : rKey ≠ rCmp) (hTC : rTmp ≠ rCmp)
    (handlers : ℕ → List (WordInstr 16)) (lo len : ℕ)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    {Pre : WordState 16 → Prop} {Post : WordState 16 → WordState 16 → Prop}
    {BHand : WordState 16 → ℕ}
    (hLenPos : 0 < len) (hBound : ∀ s, Pre s → lo + len < 2 ^ s.width)
    (hKeyRange : ∀ s, Pre s → lo ≤ s.regs rKey ∧ s.regs rKey < lo + len)
    (hW1 : ∀ s, Pre s → 1 ≤ s.width)
    (hW1Post : ∀ s s', Pre s → Post s s' → 1 ≤ s'.width)
    (hPcPre : ∀ s p, Pre s → Pre { s with pc := p })
    (hPcPost : ∀ s p1 p2 s', Post { s with pc := p1 } s' → Post s { s' with pc := p2 })
    (hPcB : ∀ s p, BHand { s with pc := p } ≤ BHand s)
    (hRegPre : ∀ s r v, r = rTmp ∨ r = rCmp → Pre s →
      Pre { s with regs := Function.update s.regs r v })
    (hRegPost : ∀ s s' r v, r = rTmp ∨ r = rCmp → Pre s →
      Post { s with regs := Function.update s.regs r v } s' → Post s s')
    (hRegB : ∀ s r v, r = rTmp ∨ r = rCmp → Pre s →
      BHand { s with regs := Function.update s.regs r v } ≤ BHand s)
    (hHandlers : ∀ k, lo ≤ k → k < lo + len →
      BlockOk (handlers k) dataBits M witBits wLen maxW maxMem
        (fun s => Pre s ∧ s.regs rKey = k) Post BHand) :
    BlockOk (dispatchRangeProg rKey rTmp rCmp handlers lo len)
      dataBits M witBits wLen maxW maxMem Pre Post
      (fun s => len * (3 * s.width + 12) + BHand s) := by
  induction len using Nat.strong_induction_on generalizing lo Pre with
  | h len ih =>
    rcases len with _ | _ | n
    · omega
    · rw [dispatchRangeProg]
      refine blockOk_mono (fun s hs => ⟨hs, by have := hKeyRange s hs; omega⟩)
        (fun _ _ _ hp => hp) (fun s _ => by omega) (hHandlers lo (le_refl _) (by omega))
    · set m := n + 2
      set half := m / 2
      set mid := lo + half
      have hHalfPos : 0 < half := by omega
      have hHalfLt : half < m := by omega
      have hRemPos : 0 < m - half := by omega
      have hRemLt : m - half < m := by omega
      have hLoMid : ∀ s, Pre s → mid < 2 ^ s.width := fun s hs =>
        lt_of_le_of_lt (by omega) (hBound s hs)
      have hLeft0 := ih half hHalfLt lo
        (Pre := fun s => Pre s ∧ lo ≤ s.regs rKey ∧ s.regs rKey < lo + half)
        hHalfPos (fun s ⟨hp, _⟩ => lt_of_le_of_lt (by omega) (hBound s hp))
        (fun _ ⟨_, h1, h2⟩ => ⟨h1, h2⟩)
        (fun _ ⟨hp, _⟩ => hW1 _ hp) (fun _ _ ⟨hp, _⟩ hp' => hW1Post _ _ hp hp')
        (fun s p ⟨hp, h1, h2⟩ => ⟨hPcPre s p hp, h1, h2⟩)
        (fun s r v hr ⟨hp, h1, h2⟩ => by
          refine ⟨hRegPre s r v hr hp, ?_⟩
          rcases hr with rfl | rfl
          · simp [Function.update_of_ne hKT, h1, h2]
          · simp [Function.update_of_ne hKC, h1, h2])
        (fun s s' r v hr ⟨hp, _⟩ hp' => hRegPost s s' r v hr hp hp')
        (fun s r v hr ⟨hp, _⟩ => hRegB s r v hr hp)
        (fun k hk1 hk2 => blockOk_mono (fun s ⟨⟨hp, _⟩, hk⟩ => ⟨hp, hk⟩)
          (fun _ _ _ hp => hp) (fun _ _ => le_refl _) (hHandlers k hk1 (by omega)))
      have hLeft : BlockOk (dispatchRangeProg rKey rTmp rCmp handlers lo half)
          dataBits M witBits wLen maxW maxMem
          (fun s => Pre s ∧ s.regs rKey < s.regs rTmp ∧ s.regs rTmp = mid) Post
          (fun s => half * (3 * s.width + 12) + BHand s) :=
        blockOk_mono (fun s ⟨hp, hlt, hmid⟩ => ⟨hp, (hKeyRange s hp).1, by omega⟩)
          (fun _ _ _ hp => hp) (fun _ _ => le_refl _) hLeft0
      have hRight0 := ih (m - half) hRemLt mid
        (Pre := fun s => Pre s ∧ mid ≤ s.regs rKey ∧ s.regs rKey < mid + (m - half))
        hRemPos (fun s ⟨hp, _⟩ => by have := hBound s hp; dsimp only [mid, half] at *; omega)
        (fun _ ⟨_, h1, h2⟩ => ⟨h1, h2⟩)
        (fun _ ⟨hp, _⟩ => hW1 _ hp) (fun _ _ ⟨hp, _⟩ hp' => hW1Post _ _ hp hp')
        (fun s p ⟨hp, h1, h2⟩ => ⟨hPcPre s p hp, h1, h2⟩)
        (fun s r v hr ⟨hp, h1, h2⟩ => by
          refine ⟨hRegPre s r v hr hp, ?_⟩
          rcases hr with rfl | rfl
          · simp [Function.update_of_ne hKT, h1, h2]
          · simp [Function.update_of_ne hKC, h1, h2])
        (fun s s' r v hr ⟨hp, _⟩ hp' => hRegPost s s' r v hr hp hp')
        (fun s r v hr ⟨hp, _⟩ => hRegB s r v hr hp)
        (fun k hk1 hk2 => blockOk_mono (fun s ⟨⟨hp, _⟩, hk⟩ => ⟨hp, hk⟩)
          (fun _ _ _ hp => hp) (fun _ _ => le_refl _) (hHandlers k (by omega) (by omega)))
      have hRight : BlockOk (dispatchRangeProg rKey rTmp rCmp handlers mid (m - half))
          dataBits M witBits wLen maxW maxMem
          (fun s => Pre s ∧ ¬ s.regs rKey < s.regs rTmp ∧ s.regs rTmp = mid) Post
          (fun s => (m - half) * (3 * s.width + 12) + BHand s) :=
        blockOk_mono (fun s ⟨hp, hge, hmid⟩ => ⟨hp, by omega, by have := hKeyRange s hp; omega⟩)
          (fun _ _ _ hp => hp) (fun _ _ => le_refl _) hRight0
      have hIf := blockOk_ifLtRegExact (rCmp := rCmp) (r1 := rKey) (r2 := rTmp)
        (Pre := fun s => Pre s ∧ s.regs rTmp = mid) (Post := Post)
        (BThen := fun s => half * (3 * s.width + 12) + BHand s)
        (BElse := fun s => (m - half) * (3 * s.width + 12) + BHand s)
        (BIf := fun s => (m - 1) * (3 * s.width + 12) + 6 + BHand s)
        hKC.symm hTC.symm
        (fun s h => hW1 s h.1) (fun s s' h hp => hW1Post s s' h.1 hp)
        (fun s p ⟨hp, hm⟩ => ⟨hPcPre s p hp, hm⟩)
        (fun s p1 p2 s' hp => hPcPost s p1 p2 s' hp)
        (fun s p => by have := hPcB s p; dsimp only; omega)
        (fun s p => by have := hPcB s p; dsimp only; omega)
        (fun s v ⟨hp, hm⟩ => ⟨hRegPre s rCmp v (Or.inr rfl) hp, by
          dsimp only; rw [Function.update_of_ne hTC]; exact hm⟩)
        (fun s v s' ⟨hp, _⟩ hs' => hRegPost s s' rCmp v (Or.inr rfl) hp hs')
        (blockOk_mono (fun s ⟨⟨hp, hm⟩, hlt, _⟩ => ⟨hp, hlt, hm⟩) (fun _ _ _ hp => hp)
          (fun _ _ => le_refl _) hLeft)
        (blockOk_mono (fun s ⟨⟨hp, hm⟩, hge, _⟩ => ⟨hp, hge, hm⟩) (fun _ _ _ hp => hp)
          (fun _ _ => le_refl _) hRight)
        (fun s ⟨hp, _⟩ _ => by
          have hb := hRegB s rCmp 1 (Or.inr rfl) hp
          have h1 : half ≤ m - 1 := by omega
          have h2 := Nat.mul_le_mul_right (3 * s.width + 12) h1
          dsimp only at hb ⊢; omega)
        (fun s ⟨hp, _⟩ _ => by
          have hb := hRegB s rCmp 0 (Or.inr rfl) hp
          have h1 : m - half ≤ m - 1 := by omega
          have h2 := Nat.mul_le_mul_right (3 * s.width + 12) h1
          dsimp only at hb ⊢; omega)
      have hSeq := blockOk_seq (B1 := fun s => 3 * s.width + 1)
        (B2 := fun s => (m - 1) * (3 * s.width + 12) + 6 + BHand s)
        (Bseq := fun s => m * (3 * s.width + 12) + BHand s)
        (blockOk_mono (fun s hs => ⟨hW1 s hs, hLoMid s hs⟩) (fun _ _ _ h => h)
          (fun s hs => by
            have hc : Nat.clog 2 (mid + 1) ≤ s.width := Nat.clog_le_of_le_pow (hLoMid s hs)
            omega)
          (blockOk_loadConst rTmp mid))
        hIf
        (fun s s1 hp hs1 => by
          rw [hs1]; exact ⟨hPcPre _ s1.pc (hRegPre s rTmp mid (Or.inl rfl) hp), by simp⟩)
        (fun s _ => by
          have hmSucc : m * (3 * s.width + 12) = (m - 1) * (3 * s.width + 12) +
              (3 * s.width + 12) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.succ_mul]
          omega)
        (fun s s1 hp hs1 => by
          rw [hs1]
          have hb1 := hPcB { s with regs := Function.update s.regs rTmp mid } s1.pc
          have hb2 := hRegB s rTmp mid (Or.inl rfl) hp
          dsimp only at hb1 hb2 ⊢
          have hmSucc : m * (3 * s.width + 12) = (m - 1) * (3 * s.width + 12) +
              (3 * s.width + 12) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.succ_mul]
          omega)
      change BlockOk (dispatchRangeProg rKey rTmp rCmp handlers lo (n + 2))
        dataBits M witBits wLen maxW maxMem Pre Post
        (fun s => (n + 2) * (3 * s.width + 12) + BHand s)
      rw [dispatchRangeProg]
      refine blockOk_mono (fun _ h => h) (fun s s' hp ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _) hSeq
      rw [hs1] at hs'
      exact hRegPost s s' rTmp mid (Or.inl rfl) hp (hPcPost _ s1.pc s'.pc s' hs')

/-! ### Bytecode Fetch, Fast Right-Shift, and Parameterized Opcode Handlers -/

private theorem nat_bit_xor (a b : Bool) (x y : ℕ) :
    Nat.bit a x ^^^ Nat.bit b y = Nat.bit (xor a b) (x ^^^ y) := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero =>
    rw [Nat.testBit_xor]
    cases a <;> cases b <;> simp [Nat.bit_val, Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    cases a <;> cases b <;>
      simp [Nat.bit_val, Nat.testBit_xor, show (2 * x + 1) / 2 = x by omega,
        show (2 * y + 1) / 2 = y by omega, show (2 * (x ^^^ y) + 1) / 2 = x ^^^ y by omega]

private theorem nat_bit_and (a b : Bool) (x y : ℕ) :
    Nat.bit a x &&& Nat.bit b y = Nat.bit (a && b) (x &&& y) := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero =>
    rw [Nat.testBit_and]
    cases a <;> cases b <;> simp [Nat.bit_val, Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    cases a <;> cases b <;>
      simp [Nat.bit_val, Nat.testBit_and, show (2 * x + 1) / 2 = x by omega,
        show (2 * y + 1) / 2 = y by omega, show (2 * (x &&& y) + 1) / 2 = x &&& y by omega]

private theorem nat_bit_or (a b : Bool) (x y : ℕ) :
    Nat.bit a x ||| Nat.bit b y = Nat.bit (a || b) (x ||| y) := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero =>
    rw [Nat.testBit_or]
    cases a <;> cases b <;> simp [Nat.bit_val, Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    cases a <;> cases b <;>
      simp [Nat.bit_val, Nat.testBit_or, show (2 * x + 1) / 2 = x by omega,
        show (2 * y + 1) / 2 = y by omega, show (2 * (x ||| y) + 1) / 2 = x ||| y by omega]

private theorem nat_xor_add_and (a b : ℕ) : (a ^^^ b) + (a &&& b) = a ||| b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit bitA a' ih =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit bitB b' _ =>
      have h0 := ih b'
      rw [nat_bit_xor, nat_bit_and, nat_bit_or]
      cases bitA <;> cases bitB <;> simp [Nat.bit_val] <;> omega

private theorem nat_testBit_ge_false {x W k : ℕ} (hx : x < 2 ^ W) (hk : W ≤ k) :
    x.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hpow)]; rfl

private theorem nat_lt_two_pow_of_bits {x W : ℕ} (h : ∀ k, W ≤ k → x.testBit k = false) :
    x < 2 ^ W := by
  induction W generalizing x with
  | zero =>
    have hz : x = 0 := Nat.eq_of_testBit_eq fun k => by simp [h k (Nat.zero_le k)]
    subst hz; exact Nat.two_pow_pos 0
  | succ W ih =>
    have hdiv : x / 2 < 2 ^ W := ih fun k hk => by
      have := h (k + 1) (by omega)
      rwa [Nat.testBit_succ] at this
    rw [pow_succ']; omega

private theorem nat_and_lt_two_pow {a b W : ℕ} (ha : a < 2 ^ W) : a &&& b < 2 ^ W :=
  nat_lt_two_pow_of_bits (fun k hk => by simp [Nat.testBit_and, nat_testBit_ge_false ha hk])

private theorem nat_xor_lt_two_pow {a b W : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    a ^^^ b < 2 ^ W :=
  nat_lt_two_pow_of_bits (fun k hk => by
    simp [Nat.testBit_xor, nat_testBit_ge_false ha hk, nat_testBit_ge_false hb hk])

private theorem nat_or_lt_two_pow {a b W : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    a ||| b < 2 ^ W :=
  nat_lt_two_pow_of_bits (fun k hk => by
    simp [Nat.testBit_or, nat_testBit_ge_false ha hk, nat_testBit_ge_false hb hk])

private theorem nat_shift_lt_width {a b W : ℕ} (ha : a ≠ 0) (hlt : a <<< b < 2 ^ W) : b < W := by
  by_contra hge
  push Not at hge
  have h1 : 1 ≤ a := Nat.pos_of_ne_zero ha
  have hpow : 2 ^ W ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hge
  have hmul : 2 ^ b ≤ a * 2 ^ b := Nat.le_mul_of_pos_left (2 ^ b) h1
  rw [Nat.shiftLeft_eq] at hlt
  omega

/-- Fetch `(op, imm)` at `mem[M + 2 + 2 * pc]` into `(mRegOp, mRegImm)`. -/
def fetchCodeWordProg : List (WordInstr 16) :=
  seqProg
    (seqProg
      (seqProg [.copy mRegT1 mRegPC 1] [.shl1 mRegT1 mRegT1 1])
      (seqProg [.add mRegT1 mRegT1 mRegM 1] (seqProg [.inc mRegT1 1 1] [.inc mRegT1 1 1])))
    (seqProg
      (seqProg [.copy mRegT2 mRegT1 1] [.inc mRegT2 1 1])
      (seqProg [.memLoad mRegOp mRegT1 1] [.memLoad mRegImm mRegT2 1]))

theorem blockOk_fetchCodeWord {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} :
    BlockOk fetchCodeWordProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ ms.pc < code.length ∧
        st.mem.length < 2 ^ W0)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
        st'.regs mRegOp = code[ms.pc]!.op.toNat ∧ st'.regs mRegImm = code[ms.pc]!.imm ∧
        ∀ r, r ≠ mRegOp → r ≠ mRegImm → r ≠ mRegT1 → r ≠ mRegT2 → st'.regs r = st.regs r)
      (fun _ => 9) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hpcLt, hlenW⟩ hcont
  have h1W : 1 ≤ st.width := by rw [hvm.wEq]; exact hvm.wPos
  have hlenGe := hvm.memInv.lenGe
  have hAddr : M + 2 + 2 * ms.pc + 1 < st.mem.length := by rw [hvm.memEq]; omega
  have hAddrW : M + 2 + 2 * ms.pc + 1 < 2 ^ st.width := by rw [hvm.wEq]; omega
  have f1 : BlockOk (seqProg [.copy mRegT1 mRegPC 1] [.shl1 mRegT1 mRegT1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ 2 * s.regs mRegPC < 2 ^ s.width)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs mRegT1 (2 * s.regs mRegPC) })
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy mRegT1 mRegPC))
        (blockOk_shl1 mRegT1 mRegT1)
        (fun _ s1 ⟨hw, h2⟩ hs1 => by rw [hs1]; dsimp only; exact ⟨hw, by simp; omega⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]; simp only [Function.update_self]; congr 1; funext r
    by_cases hr : r = mRegT1 <;> simp [hr]
  have f2 : BlockOk (seqProg [.add mRegT1 mRegT1 mRegM 1]
      (seqProg [.inc mRegT1 1 1] [.inc mRegT1 1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT1 + s.regs mRegM + 2 < 2 ^ s.width)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs mRegT1 (s.regs mRegT1 + s.regs mRegM + 2) })
      (fun _ => 3) := by
    have f2b : BlockOk (seqProg [.inc mRegT1 1 1] [.inc mRegT1 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegT1 + 2 < 2 ^ s.width)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs mRegT1 (s.regs mRegT1 + 2) })
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => ⟨h.1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_inc mRegT1))
          (blockOk_inc mRegT1)
          (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp; omega)
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]; simp
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
        (blockOk_mono (fun _ h => ⟨h.1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_add mRegT1 mRegT1 mRegM))
        f2b
        (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp; omega)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]; simp [Nat.add_assoc]
  have f12 : BlockOk (seqProg (seqProg [.copy mRegT1 mRegPC 1] [.shl1 mRegT1 mRegT1 1])
      (seqProg [.add mRegT1 mRegT1 mRegM 1] (seqProg [.inc mRegT1 1 1] [.inc mRegT1 1 1])))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ 2 * s.regs mRegPC + s.regs mRegM + 2 < 2 ^ s.width)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs mRegT1 (2 * s.regs mRegPC + s.regs mRegM + 2) })
      (fun _ => 5) := by
    have hpc1 : mRegPC ≠ mRegT1 := by decide
    have hm1 : mRegM ≠ mRegT1 := by decide
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 3) (Bseq := fun _ => 5)
        (blockOk_mono (fun _ h => ⟨h.1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) f1)
        f2
        (fun _ s1 ⟨hw, hlt⟩ hs1 => by
          rw [hs1]; dsimp only
          simp [hw, Function.update_of_ne hm1, hlt])
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]; dsimp only
    simp [Function.update_of_ne hm1]
  have f34 : BlockOk (seqProg (seqProg [.copy mRegT2 mRegT1 1] [.inc mRegT2 1 1])
      (seqProg [.memLoad mRegOp mRegT1 1] [.memLoad mRegImm mRegT2 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT1 + 1 < s.mem.length ∧
        s.regs mRegT1 + 1 < 2 ^ s.width)
      (fun s s' => ∃ (h0 : s.regs mRegT1 < s.mem.length)
        (h1 : s.regs mRegT1 + 1 < s.mem.length),
        s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem ∧ s'.regs mRegOp = s.mem[s.regs mRegT1]'h0 ∧
        s'.regs mRegImm = s.mem[s.regs mRegT1 + 1]'h1 ∧
        ∀ r, r ≠ mRegOp → r ≠ mRegImm → r ≠ mRegT1 → r ≠ mRegT2 → s'.regs r = s.regs r)
      (fun _ => 4) := by
    have hop1 : mRegOp ≠ mRegT1 := by decide
    have hop2 : mRegOp ≠ mRegT2 := by decide
    have him1 : mRegImm ≠ mRegT1 := by decide
    have him2 : mRegImm ≠ mRegT2 := by decide
    have hopim : mRegOp ≠ mRegImm := by decide
    have h12 : mRegT1 ≠ mRegT2 := by decide
    have f3 : BlockOk (seqProg [.copy mRegT2 mRegT1 1] [.inc mRegT2 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegT1 + 1 < 2 ^ s.width)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs mRegT2 (s.regs mRegT1 + 1) })
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_copy mRegT2 mRegT1))
          (blockOk_inc mRegT2)
          (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, hlt])
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]; simp
    have f4 : BlockOk (seqProg [.memLoad mRegOp mRegT1 1] [.memLoad mRegImm mRegT2 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegT1 < s.mem.length ∧ s.regs mRegT2 < s.mem.length)
        (fun s s' => ∃ (h0 : s.regs mRegT1 < s.mem.length)
          (h1 : s.regs mRegT2 < s.mem.length),
          s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
          s'.mem = s.mem ∧ s'.regs mRegOp = s.mem[s.regs mRegT1]'h0 ∧
          s'.regs mRegImm = s.mem[s.regs mRegT2]'h1 ∧
          ∀ r, r ≠ mRegOp → r ≠ mRegImm → r ≠ mRegT1 → r ≠ mRegT2 → s'.regs r = s.regs r)
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' ⟨_, hlt0, hlt1⟩ ⟨s1, hs1, hlt1', hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_memLoad mRegOp mRegT1))
          (blockOk_memLoad mRegImm mRegT2)
          (fun _ s1 ⟨hw, _, hlt1⟩ ⟨_, hs1⟩ => by
            rw [hs1]; simp [hw, Function.update_of_ne hop2.symm, Function.update_of_ne h12.symm,
              hlt1])
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rcases hs1 with ⟨hlt0', hs1⟩
      have hs1_w : s1.width = s.width := by rw [hs1]
      have hs1_dh : s1.dataHead = s.dataHead := by rw [hs1]
      have hs1_wh : s1.witHead = s.witHead := by rw [hs1]
      have hs1_mem : s1.mem = s.mem := by rw [hs1]
      have hs1_r : s1.regs = Function.update (Function.update s.regs mRegT1 0) mRegOp
          (s.mem[s.regs mRegT1]'hlt0') := by rw [hs1]
      have hidx1 : s1.regs mRegT2 = s.regs mRegT2 := by
        rw [hs1_r, Function.update_of_ne hop2.symm, Function.update_of_ne h12.symm]
      have hval1 : s1.mem[s1.regs mRegT2]'hlt1' = s.mem[s.regs mRegT2]'hlt1 := by
        simp only [hs1_mem, hidx1]
      rw [hs']
      refine ⟨hlt0', hlt1, hs1_w, hs1_dh, hs1_wh, hs1_mem, ?_, ?_, fun r hr1 hr2 hr3 hr4 => ?_⟩
      · simp only [Function.update_of_ne hopim, Function.update_of_ne hop2, hs1_r,
          Function.update_self]
      · simp only [Function.update_self, hval1]
      · simp [Function.update_of_ne hr2, Function.update_of_ne hr4, hs1_r,
          Function.update_of_ne hr1, Function.update_of_ne hr3]
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, h0, h1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 2) (Bseq := fun _ => 4)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.2⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) f3)
        f4
        (fun _ s1 ⟨hw, hlt, _⟩ hs1 => by
          rw [hs1]; simp [hw, Function.update_of_ne h12, hlt]; omega)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    have hs1_w : s1.width = s.width := by rw [hs1]
    have hs1_dh : s1.dataHead = s.dataHead := by rw [hs1]
    have hs1_wh : s1.witHead = s.witHead := by rw [hs1]
    have hs1_mem : s1.mem = s.mem := by rw [hs1]
    have hs1_r : s1.regs = Function.update s.regs mRegT2 (s.regs mRegT1 + 1) := by rw [hs1]
    have hidx0 : s1.regs mRegT1 = s.regs mRegT1 := by rw [hs1_r, Function.update_of_ne h12]
    have hidx1 : s1.regs mRegT2 = s.regs mRegT1 + 1 := by rw [hs1_r, Function.update_self]
    have h0' : s.regs mRegT1 < s.mem.length := by simpa [hs1_mem, hidx0] using h0
    have h1' : s.regs mRegT1 + 1 < s.mem.length := by simpa [hs1_mem, hidx1] using h1
    refine ⟨h0', h1', hs'.1.trans hs1_w, hs'.2.1.trans hs1_dh, hs'.2.2.1.trans hs1_wh,
      hs'.2.2.2.1.trans hs1_mem, ?_, ?_, fun r hr1 hr2 hr3 hr4 => ?_⟩
    · have := hs'.2.2.2.2.1; simp only [hs1_mem, hidx0] at this; exact this
    · have := hs'.2.2.2.2.2.1; simp only [hs1_mem, hidx1] at this; exact this
    · rw [hs'.2.2.2.2.2.2 r hr1 hr2 hr3 hr4, hs1_r, Function.update_of_ne hr4]
  have hfull := blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => 4) (Bseq := fun _ => 9)
    (blockOk_mono
      (Pre' := fun s => 1 ≤ s.width ∧
        2 * s.regs mRegPC + s.regs mRegM + 3 < s.mem.length ∧
        2 * s.regs mRegPC + s.regs mRegM + 3 < 2 ^ s.width)
      (fun _ h => ⟨h.1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) f12)
    f34
    (fun _ s1 ⟨hw, hlt, hltW⟩ hs1 => by
      rw [hs1]; simp [hw, Function.update_self, hlt, hltW])
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  have hpre0 : 1 ≤ st.width ∧ 2 * st.regs mRegPC + st.regs mRegM + 3 < st.mem.length ∧
      2 * st.regs mRegPC + st.regs mRegM + 3 < 2 ^ st.width := by
    rw [hvm.pcEq, hvm.mEq]; exact ⟨h1W, by omega, by omega⟩
  refine hfull prog off st b remFuel hrel hlen hpc hinv hpre0
    (fun st' hpc' hinv' ⟨s1, hs1, h0, h1, w', dh', wh', m', op', imm', pres'⟩ => ?_)
  have hs1_r : s1.regs = Function.update st.regs mRegT1 (2 * st.regs mRegPC + st.regs mRegM + 2) :=
    by rw [hs1]
  have hs1_mem : s1.mem = st.mem := by rw [hs1]
  have hidx1 : s1.regs mRegT1 = M + 2 + 2 * ms.pc := by
    rw [hs1_r, Function.update_self, hvm.pcEq, hvm.mEq]; omega
  have hOp : st'.regs mRegOp = code[ms.pc]!.op.toNat := by
    rw [op']; simp only [hs1_mem, hidx1, hvm.memEq, getElem!_pos code ms.pc hpcLt]
    exact (hvm.memInv.codeOk ms.pc hpcLt).1
  have hImm : st'.regs mRegImm = code[ms.pc]!.imm := by
    rw [imm']; simp only [hs1_mem, hidx1, hvm.memEq, getElem!_pos code ms.pc hpcLt]
    exact (hvm.memInv.codeOk ms.pc hpcLt).2
  refine hcont st' hpc' hinv' ⟨w'.trans (by rw [hs1]), dh'.trans (by rw [hs1]),
    wh'.trans (by rw [hs1]), m'.trans hs1_mem, hOp, hImm, fun r hr1 hr2 hr3 hr4 => ?_⟩
  rw [pres' r hr1 hr2 hr3 hr4, hs1_r, Function.update_of_ne hr3]

/-- Condition block for `shrFastProg`: sets `tFlag := 1` iff `dst ≠ 0 ∧ tCnt ≠ 0`. -/
def shrFastCondProg (dst tCnt tFlag : Fin 16) : List (WordInstr 16) :=
  seqProg [.zero tFlag 1] (ifRegNzProg dst (ifRegNzProg tCnt [.inc tFlag 1 1] []) [])

/-- Fast right shift `dst := rA >>> rS` in `O(width)` steps using `tCnt` and `tFlag`. -/
def shrFastProg (dst rA rS tCnt tFlag : Fin 16) : List (WordInstr 16) :=
  seqProg (seqProg [.copy dst rA 1] [.copy tCnt rS 1])
    (whileRegNzProg (shrFastCondProg dst tCnt tFlag) tFlag
      (seqProg [.shr1 dst dst 1] [.dec tCnt 1 1]))

private theorem clog2_div2_add1_lt {x : ℕ} (hx : 0 < x) :
    Nat.clog 2 (x / 2 + 1) < Nat.clog 2 (x + 1) := by
  have hpos : 0 < Nat.clog 2 (x + 1) := by
    by_contra h0
    have h0' : Nat.clog 2 (x + 1) = 0 := by omega
    have hle : x + 1 ≤ 2 ^ Nat.clog 2 (x + 1) := Nat.le_pow_clog (by decide) _
    rw [h0'] at hle; omega
  have hpow : x + 1 ≤ 2 ^ Nat.clog 2 (x + 1) := Nat.le_pow_clog (by decide) _
  have hpow2 : 2 ^ Nat.clog 2 (x + 1) = 2 * 2 ^ (Nat.clog 2 (x + 1) - 1) := by
    conv_lhs => rw [show Nat.clog 2 (x + 1) = (Nat.clog 2 (x + 1) - 1) + 1 by omega, pow_succ']
  have hposP : 1 ≤ 2 ^ (Nat.clog 2 (x + 1) - 1) := Nat.one_le_pow _ 2 (by decide)
  have hdiv : x / 2 + 1 ≤ 2 ^ (Nat.clog 2 (x + 1) - 1) := by omega
  have hclog : Nat.clog 2 (x / 2 + 1) ≤ Nat.clog 2 (x + 1) - 1 := Nat.clog_le_of_le_pow hdiv
  omega

theorem blockOk_shrFast (dst rA rS tCnt tFlag : Fin 16)
    (h1 : dst ≠ tCnt) (h2 : dst ≠ tFlag) (h3 : tCnt ≠ tFlag) (h4 : rS ≠ dst) :
    ∀ {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ},
    BlockOk (shrFastProg dst rA rS tCnt tFlag) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs dst = st.regs rA >>> st.regs rS ∧
        ∀ r, r ≠ dst → r ≠ tCnt → r ≠ tFlag → st'.regs r = st.regs r)
      (fun st => 6 + (st.width + 1) * 14) := by
  intro dataBits M witBits wLen maxW maxMem prog off st b remFuel hrel hlen hpc hinv h1W hcont
  let A0 := st.regs rA
  let B0 := st.regs rS
  have hA0Lt : A0 < 2 ^ st.width := hinv.2.2.1 rA
  have hClog : Nat.clog 2 (A0 + 1) ≤ st.width := Nat.clog_le_of_le_pow hA0Lt
  let Inv : WordState 16 → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧
    s.dataHead = st.dataHead ∧ s.witHead = st.witHead ∧
    s.regs dst < 2 ^ st.width ∧
    s.regs dst >>> s.regs tCnt = A0 >>> B0 ∧
    ∀ r, r ≠ dst → r ≠ tCnt → r ≠ tFlag → s.regs r = st.regs r
  have hinit : BlockOk (seqProg [.copy dst rA 1] [.copy tCnt rS 1])
      dataBits M witBits wLen maxW maxMem (fun s => s = st)
      (fun _ s' => Inv s' ∧ s'.regs dst = A0) (fun _ => 2) := by
    refine blockOk_mono (fun s hs => by subst hs; exact h1W) (fun s s' hs ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_copy dst rA) (blockOk_copy tCnt rS)
        (fun _ s1 hp hs1 => by rw [hs1]; exact hp)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    subst hs; rw [hs', hs1]; dsimp only
    refine ⟨⟨h1W, rfl, rfl, rfl, rfl, ?_, ?_, fun r hr1 hr2 hr3 => ?_⟩,
      by simp [Function.update_of_ne h1, A0]⟩
    · simp only [Function.update_of_ne h1, Function.update_self]; exact hA0Lt
    · simp [Function.update_of_ne h1, Function.update_self, Function.update_of_ne h4, A0, B0]
    · simp [Function.update_of_ne hr1, Function.update_of_ne hr2]
  have hCond : BlockOk (shrFastCondProg dst tCnt tFlag)
      dataBits M witBits wLen maxW maxMem Inv
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs tFlag
          (if s.regs dst ≠ 0 ∧ s.regs tCnt ≠ 0 then 1 else 0) })
      (fun _ => 8) := by
    have hThen : BlockOk (ifRegNzProg tCnt [.inc tFlag 1 1] [])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs tFlag = 0 ∧ s.regs dst ≠ 0)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs tFlag (if s.regs tCnt ≠ 0 then 1 else 0) })
        (fun _ => 4) := by
      refine blockOk_ifRegNz
        (Pre := fun s => 1 ≤ s.width ∧ s.regs tFlag = 0 ∧ s.regs dst ≠ 0)
        (Post := fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs tFlag (if s.regs tCnt ≠ 0 then 1 else 0) })
        (BThen := fun _ => 1) (BElse := fun _ => 0) (BIf := fun _ => 4)
        (fun _ h => h.1) (fun _ _ h hs' => by rw [hs']; exact h.1)
        (fun _ _ h => h) (fun _ _ _ _ h => by rw [h])
        (fun _ _ => le_refl _) (fun _ _ => le_refl _)
        (blockOk_mono
          (Pre' := fun s => (1 ≤ s.width ∧ s.regs tFlag = 0 ∧ s.regs dst ≠ 0) ∧ s.regs tCnt ≠ 0)
          (fun _ ⟨⟨hw, h0, _⟩, _⟩ =>
            ⟨hw, by rw [h0]; exact lt_of_le_of_lt hw (Nat.lt_pow_self (by decide))⟩)
          (fun s s' ⟨⟨_, h0, _⟩, hnz⟩ hs' => by
            rw [hs']; simp only [hnz, ne_eq, not_false_eq_true, ↓reduceIte, h0, Nat.zero_add])
          (fun _ _ => le_refl _) (blockOk_inc tFlag))
        (blockOk_mono
          (Pre' := fun s => (1 ≤ s.width ∧ s.regs tFlag = 0 ∧ s.regs dst ≠ 0) ∧ s.regs tCnt = 0)
          (fun _ _ => trivial) (fun s s' ⟨⟨_, h0, _⟩, hz⟩ hs' => by
            rw [hs']; simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
            congr 1; funext r; by_cases hr : r = tFlag <;> simp [hr, h0])
          (fun _ _ => le_refl _) blockOk_nop)
        (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    have hIfOuter : BlockOk (ifRegNzProg dst (ifRegNzProg tCnt [.inc tFlag 1 1] []) [])
        dataBits M witBits wLen maxW maxMem (fun s => 1 ≤ s.width ∧ s.regs tFlag = 0)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs tFlag
            (if s.regs dst ≠ 0 ∧ s.regs tCnt ≠ 0 then 1 else 0) })
        (fun _ => 6) :=
      blockOk_ifRegNz
        (Pre := fun s => 1 ≤ s.width ∧ s.regs tFlag = 0)
        (Post := fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs tFlag
            (if s.regs dst ≠ 0 ∧ s.regs tCnt ≠ 0 then 1 else 0) })
        (BThen := fun _ => 4) (BElse := fun _ => 0) (BIf := fun _ => 6)
        (fun _ h => h.1) (fun _ _ h hs' => by rw [hs']; exact h.1)
        (fun _ _ h => h) (fun _ _ _ _ h => by rw [h])
        (fun _ _ => le_refl _) (fun _ _ => le_refl _)
        (blockOk_mono (fun _ ⟨⟨hw, h0⟩, hnz⟩ => ⟨hw, h0, hnz⟩)
          (fun s s' ⟨_, hnz⟩ hs' => by rw [hs']; simp [hnz])
          (fun _ _ => le_refl _) hThen)
        (blockOk_mono
          (Pre' := fun s => (1 ≤ s.width ∧ s.regs tFlag = 0) ∧ s.regs dst = 0)
          (fun _ _ => trivial) (fun s s' ⟨⟨_, h0⟩, hz⟩ hs' => by
            rw [hs']; simp only [hz, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            congr 1; funext r; by_cases hr : r = tFlag <;> simp [hr, h0])
          (fun _ _ => le_refl _) blockOk_nop)
        (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 6) (Bseq := fun _ => 8)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_zero tFlag))
        hIfOuter
        (fun _ s1 ⟨hw, _⟩ hs1 => by rw [hs1]; exact ⟨hw, by simp⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]; simp [Function.update_of_ne h2, Function.update_of_ne h3]
  have hBody : BlockOk (seqProg [.shr1 dst dst 1] [.dec tCnt 1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs tFlag ≠ 0 ∧ s.regs dst ≠ 0 ∧ s.regs tCnt ≠ 0)
      (fun sc s' => Inv s' ∧ Nat.clog 2 (s'.regs dst + 1) < Nat.clog 2 (sc.regs dst + 1))
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hiS, _, hdnz, hcnz⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_shr1 dst dst))
        (blockOk_dec tCnt)
        (fun _ s1 ⟨hiS, _, _, hcnz⟩ hs1 => by
          rw [hs1]; refine ⟨hiS.1, ?_⟩
          simp only [Function.update_of_ne h1.symm]; exact Nat.pos_of_ne_zero hcnz)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hiS with ⟨hw, hweq, hmem, hdh, hwh, hlt, hsr, hpres⟩
    rw [hs', hs1]; dsimp only
    refine ⟨⟨hw, hweq, hmem, hdh, hwh, ?_, ?_, fun r hr1 hr2 hr3 => ?_⟩, ?_⟩
    · simp only [Function.update_of_ne h1, Function.update_self]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    · simp only [Function.update_of_ne h1, Function.update_self, Function.update_of_ne h1.symm]
      rw [← hsr]
      have hsub : s.regs tCnt = (s.regs tCnt - 1) + 1 := by omega
      conv_rhs => rw [hsub, Nat.add_comm]
      rw [Nat.shiftRight_add, Nat.shiftRight_one]
    · simp [Function.update_of_ne hr2, Function.update_of_ne hr1, hpres r hr1 hr2 hr3]
    · simp only [Function.update_of_ne h1, Function.update_self]
      exact clog2_div2_add1_lt (Nat.pos_of_ne_zero hdnz)
  have hWhile := blockOk_whileRegNz (condBlk := shrFastCondProg dst tCnt tFlag)
    (bodyBlk := seqProg [.shr1 dst dst 1] [.dec tCnt 1 1]) (rCond := tFlag)
    (Inv := Inv)
    (BodyPre := fun s => Inv s ∧ s.regs tFlag ≠ 0 ∧ s.regs dst ≠ 0 ∧ s.regs tCnt ≠ 0)
    (CondPost := fun s s' => s' = { s with
      pc := s'.pc
      regs := Function.update s.regs tFlag
        (if s.regs dst ≠ 0 ∧ s.regs tCnt ≠ 0 then 1 else 0) })
    (Post := fun s => Inv s ∧ (s.regs dst = 0 ∨ s.regs tCnt = 0))
    (Var := fun s => Nat.clog 2 (s.regs dst + 1)) 8 2
    (fun _ h => h.1)
    (fun _ _ h hc => by rw [hc]; exact h.1)
    (fun _ _ h => h)
    (fun _ _ h => h)
    (fun _ _ h => h)
    (fun _ _ => rfl)
    (fun _ _ => le_refl _)
    hCond hBody
    (fun s s1 hi hc hz => by
      rw [hc] at hz ⊢
      have hite : (if s.regs dst ≠ 0 ∧ s.regs tCnt ≠ 0 then 1 else 0) = 0 := by
        simpa [Function.update_self] using hz
      have hdone : s.regs dst = 0 ∨ s.regs tCnt = 0 := by
        by_contra hcon; push Not at hcon; simp [hcon] at hite
      refine ⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, ?_, ?_, fun r hr1 hr2 hr3 => ?_⟩,
        by simp only [Function.update_of_ne h2, Function.update_of_ne h3]; exact hdone⟩
      · simp only [Function.update_of_ne h2]; exact hi.2.2.2.2.2.1
      · simp only [Function.update_of_ne h2, Function.update_of_ne h3]; exact hi.2.2.2.2.2.2.1
      · simp [Function.update_of_ne hr3, hi.2.2.2.2.2.2.2 r hr1 hr2 hr3])
    (fun s s1 hi hc hnz => by
      rw [hc] at hnz ⊢
      have hite : (if s.regs dst ≠ 0 ∧ s.regs tCnt ≠ 0 then 1 else 0) ≠ 0 := by
        simpa [Function.update_self] using hnz
      have hboth : s.regs dst ≠ 0 ∧ s.regs tCnt ≠ 0 := by
        by_contra hcon; simp [hcon] at hite
      refine ⟨⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, ?_, ?_, fun r hr1 hr2 hr3 => ?_⟩,
          hnz, by simp [Function.update_of_ne h2, hboth.1],
          by simp [Function.update_of_ne h3, hboth.2]⟩, ?_⟩
      · simp only [Function.update_of_ne h2]; exact hi.2.2.2.2.2.1
      · simp only [Function.update_of_ne h2, Function.update_of_ne h3]; exact hi.2.2.2.2.2.2.1
      · simp [Function.update_of_ne hr3, hi.2.2.2.2.2.2.2 r hr1 hr2 hr3]
      · simp [Function.update_of_ne h2])
    (fun s ⟨_, _, hdnz, _⟩ => by
      exact Nat.clog_pos (by decide) (by omega))
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hfull := blockOk_seq (B1 := fun _ => 2)
    (B2 := fun s => (Nat.clog 2 (s.regs dst + 1) + 1) * (8 + 2 + 2))
    (Bseq := fun s => 6 + (s.width + 1) * 14)
    hinit hWhile (fun _ _ _ h => h.1) (fun _ _ => by omega)
    (fun s0 s1 hs ⟨hi, hd⟩ => by
      subst hs
      have hm1 : (Nat.clog 2 (s1.regs dst + 1) + 1) * 12 ≤ (s0.width + 1) * 14 := by
        rw [hd]
        calc (Nat.clog 2 (A0 + 1) + 1) * 12
            ≤ (s0.width + 1) * 12 := Nat.mul_le_mul_right _ (Nat.add_le_add_right hClog 1)
          _ ≤ (s0.width + 1) * 14 := Nat.mul_le_mul_left _ (by decide)
      omega)
  refine hfull prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, ⟨_, hweq, hmem, hdh, hwh, _, hsr, hpres⟩, hdone⟩ => ?_)
  have hdst : st'.regs dst = A0 >>> B0 := by
    rw [← hsr]
    rcases hdone with hz | hz <;> simp [hz]
  exact hcont st' hpc' hinv' ⟨hweq, hmem, hdh, hwh, hdst, hpres⟩

/-- Shared `MiniVM` halt handler (`v = 1` accept, `v = 0` reject). -/
def haltHandlerProg (v : ℕ) : List (WordInstr 16) :=
  seqProg [.zero mRegRun 1]
    (seqProg (seqProg [.copy mRegT1 mRegM 1] [.inc mRegT1 1 1])
      (seqProg (WordRAM.loadConstProg mRegT2 v) [.memStore mRegT1 mRegT2 1]))

theorem blockOk_haltHandler (v : ℕ) (hv : v ≤ 1) {dataBits : ℕ → Bool}
    {M wLen W0 : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {ms : MiniState} {maxW maxMem : ℕ} :
    BlockOk (haltHandlerProg v) dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        st.mem.length < 2 ^ W0)
      (fun _ st' => st'.regs mRegRun = 0 ∧ st'.width = W0 ∧ st'.dataHead = 1 ∧
        st'.witHead = wLen + 1 ∧ st'.regs mRegM = M ∧ st'.mem.length ≤ maxMem ∧
        M + 1 < st'.mem.length ∧ st'.mem[M + 1]? = some v)
      (fun _ => 12) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, _, hlenW⟩ hcont
  have h1W : 1 ≤ st.width := by rw [hvm.wEq]; exact hvm.wPos
  have hmLen : M + 1 < st.mem.length := by
    rw [hvm.memEq]; have := hvm.memInv.lenGe; omega
  have hvW : v < 2 ^ st.width := by
    have : 1 < 2 ^ st.width := lt_of_le_of_lt h1W (Nat.lt_pow_self (by decide))
    omega
  have hm1 : mRegM ≠ mRegT1 := by decide
  have hm2 : mRegM ≠ mRegT2 := by decide
  have h12 : mRegT1 ≠ mRegT2 := by decide
  have hr1 : mRegRun ≠ mRegT1 := by decide
  have hr2 : mRegRun ≠ mRegT2 := by decide
  have hStore : BlockOk (seqProg (WordRAM.loadConstProg mRegT2 v) [.memStore mRegT1 mRegT2 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ v < 2 ^ s.width ∧ s.regs mRegT1 < s.mem.length)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update (Function.update s.regs mRegT2 v) mRegT1 0
        mem := s.mem.set (s.regs mRegT1) v })
      (fun _ => 5) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 (v + 1) + 1) (B2 := fun _ => 1)
        (Bseq := fun _ => 5)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h)
          (fun _ _ => le_refl _) (blockOk_loadConst mRegT2 v))
        (blockOk_memStore mRegT1 mRegT2 h12.symm)
        (fun _ s1 ⟨hw, _, hlt⟩ hs1 => by
          rw [hs1]; simp [hw, Function.update_of_ne h12, hlt])
        (fun _ _ => by
          have : Nat.clog 2 (v + 1) ≤ 1 := Nat.clog_le_of_le_pow (by omega)
          omega)
        (fun _ _ _ _ => by
          have : Nat.clog 2 (v + 1) ≤ 1 := Nat.clog_le_of_le_pow (by omega)
          omega))
    rw [hs', hs1]; simp [Function.update_of_ne h12]
  have hAddr : BlockOk (seqProg [.copy mRegT1 mRegM 1] [.inc mRegT1 1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegM + 1 < 2 ^ s.width)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs mRegT1 (s.regs mRegM + 1) })
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy mRegT1 mRegM))
        (blockOk_inc mRegT1)
        (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, hlt])
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]; simp
  have hSeq1 := blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 7) (Bseq := fun _ => 12)
    (blockOk_mono
      (Pre' := fun s => 1 ≤ s.width ∧ v < 2 ^ s.width ∧ s.regs mRegM + 1 < 2 ^ s.width ∧
        s.regs mRegM + 1 < s.mem.length)
      (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_zero mRegRun))
    (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 5) (Bseq := fun _ => 7)
      (blockOk_mono
        (Pre' := fun s => 1 ≤ s.width ∧ v < 2 ^ s.width ∧ s.regs mRegM + 1 < 2 ^ s.width ∧
          s.regs mRegM + 1 < s.mem.length)
        (fun _ h => ⟨h.1, h.2.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) hAddr)
      hStore
      (fun _ s1 ⟨hw, hv, _, hmLt⟩ hs1 => by
        rw [hs1]; simp [hw, hv, Function.update_self, hmLt])
      (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    (fun _ s1 ⟨hw, hv, hmW, hmLt⟩ hs1 => by
      rw [hs1]; have hrm : mRegRun ≠ mRegM := by decide
      simp [hw, hv, Function.update_of_ne hrm.symm, hmW, hmLt])
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  have hpre0 : 1 ≤ st.width ∧ v < 2 ^ st.width ∧ st.regs mRegM + 1 < 2 ^ st.width ∧
      st.regs mRegM + 1 < st.mem.length := by
    rw [hvm.wEq, hvm.mEq]; exact ⟨hvm.wPos, hvm.wEq ▸ hvW, by omega, by omega⟩
  refine hSeq1 prog off st b remFuel hrel hlen hpc hinv hpre0
    (fun st' hpc' hinv' ⟨s1, hs1, s2, hs2, hs'⟩ => ?_)
  have hmRun : mRegM ≠ mRegRun := by decide
  have hw' : st'.width = W0 := by rw [hs', hs2, hs1]; exact hvm.wEq
  have hdh' : st'.dataHead = 1 := by rw [hs', hs2, hs1]; exact hvm.dhEq
  have hwh' : st'.witHead = wLen + 1 := by rw [hs', hs2, hs1]; exact hvm.whEq
  have hrun' : st'.regs mRegRun = 0 := by
    rw [hs', hs2, hs1]; simp [Function.update_of_ne hr1, Function.update_of_ne hr2]
  have hm' : st'.regs mRegM = M := by
    rw [hs', hs2, hs1]
    simp [Function.update_of_ne hm1, Function.update_of_ne hm2, Function.update_of_ne hmRun,
      hvm.mEq]
  have hlen' : M + 1 < st'.mem.length := by
    rw [hs', hs2, hs1]; simp only [List.length_set]; exact hmLen
  have hslot' : st'.mem[M + 1]? = some v := by
    rw [hs', hs2, hs1]
    simp only [Function.update_of_ne hmRun, Function.update_self, hvm.mEq]
    rw [List.getElem?_set_self (by omega)]
  exact hcont st' hpc' hinv' ⟨hrun', hw', hdh', hwh', hm', hinv'.2.1, hlen', hslot'⟩

/-- Shared `MiniVM` push-value handler: runs `loadVal` producing `rVal`, pushes `rVal` onto
`mRegSP`, and increments `mRegPC`. -/
def pushRegHandlerProg (rVal : Fin 16) (loadVal : List (WordInstr 16)) : List (WordInstr 16) :=
  seqProg loadVal (seqProg (pushConsProg mRegSP rVal) [.inc mRegPC 1 1])

theorem blockOk_pushRegHandler (rVal : Fin 16)
    (hrv1 : rVal ≠ mRegT1) (hrv2 : rVal ≠ mRegT2)
    (loadVal : List (WordInstr 16)) (BLoad : ℕ)
    {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {ms : MiniState} {maxW maxMem : ℕ} (P : WordState 16 → Prop) (val : ℕ)
    (hLoad : BlockOk loadVal dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        st.mem.length + 2 ≤ maxMem ∧ st.mem.length + 2 < 2 ^ W0 ∧ P st)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧ st'.regs rVal = val ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
      (fun _ => BLoad)) :
    BlockOk (pushRegHandlerProg rVal loadVal) dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ ms.mem.length + 2 ≤ maxMem ∧ ms.mem.length + 2 < 2 ^ W0 ∧ P st)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        { miniPush M val ms with pc := ms.pc + 1 } st' ∧ st'.regs mRegRun = 1)
      (fun _ => BLoad + 16) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, hpcW, hmm, hmW, hP⟩ hcont
  have h1W : 1 ≤ st.width := by rw [hvm.wEq]; exact hvm.wPos
  have hPush := blockOk_pushCons mRegSP rVal
    (by decide) (by decide) (by decide) hrv1 hrv2
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  have hPostPush := blockOk_seq (B1 := fun _ => 15) (B2 := fun _ => 1) (Bseq := fun _ => 16)
    (blockOk_mono
      (Pre' := fun s => 1 ≤ s.width ∧ s.regs mRegM < s.mem.length ∧
        s.mem[s.regs mRegM]? = some s.mem.length ∧ s.mem.length + 2 ≤ maxMem ∧
        s.mem.length + 2 < 2 ^ s.width ∧ s.regs mRegPC + 1 < 2 ^ s.width)
      (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) (fun _ _ _ h => h)
      (fun _ _ => le_refl _) hPush)
    (blockOk_inc mRegPC)
    (fun s s1 ⟨hw, _, _, _, _, hpcS⟩ hs1 => by
      rcases hs1 with ⟨w1, _, _, _, _, pres1⟩
      have hpcNe : mRegPC ≠ mRegSP ∧ mRegPC ≠ mRegT1 ∧ mRegPC ≠ mRegT2 ∧ mRegPC ≠ mRegT3 := by
        decide
      refine ⟨w1 ▸ hw, ?_⟩
      rw [pres1 mRegPC hpcNe.1 hpcNe.2.1 hpcNe.2.2.1 hpcNe.2.2.2]
      exact w1 ▸ hpcS)
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  have hFull := blockOk_seq (B1 := fun _ => BLoad) (B2 := fun _ => 16) (Bseq := fun _ => BLoad + 16)
    (blockOk_mono
      (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ ms.mem.length + 2 ≤ maxMem ∧ ms.mem.length + 2 < 2 ^ W0 ∧ P s)
      (fun _ ⟨hvm', hrun', _, hmm', hmW', hP'⟩ =>
        ⟨hvm', hrun', by rw [hvm'.memEq]; exact hmm', by rw [hvm'.memEq]; exact hmW', hP'⟩)
      (fun _ _ _ h => h) (fun _ _ => le_refl _) hLoad)
    hPostPush
    (fun s s1 ⟨hvm', _, hpcW', _, _, _⟩ ⟨w1, _, _, m1, _, pres1⟩ => by
      have hltM : s.regs mRegM < s.mem.length := by
        rw [hvm'.mEq, hvm'.memEq]; have := hvm'.memInv.lenGe; omega
      have hslot : s.mem[s.regs mRegM]? = some s.mem.length := by
        rw [hvm'.mEq, hvm'.memEq, List.getElem?_eq_getElem (by have := hvm'.memInv.lenGe; omega),
          hvm'.memInv.memLenSlot]
      refine ⟨w1 ▸ hvm'.wEq ▸ hvm'.wPos, ?_, ?_, ?_, ?_, ?_⟩
      · rw [m1, pres1 mRegM (Or.inl rfl)]; exact hltM
      · rw [m1, pres1 mRegM (Or.inl rfl)]; exact hslot
      · rw [m1, hvm'.memEq]; exact hmm
      · rw [w1, m1, hvm'.wEq, hvm'.memEq]; exact hmW
      · rw [w1, pres1 mRegPC (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hvm'.pcEq, hvm'.wEq]
        exact hpcW')
    (fun _ _ => by omega) (fun _ _ _ _ => by omega)
  refine hFull prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, hpcW, hmm, hmW, hP⟩
    (fun st' hpc' hinv' hpost => ?_)
  rcases hpost with ⟨s1, ⟨w1, dh1, wh1, m1, tv1, pres1⟩, s2, hs2, hs'⟩
  rcases hs2 with ⟨w2, dh2, wh2, m2, sp2, pres2⟩
  have hpc1 : s1.regs mRegPC = ms.pc := (pres1 mRegPC (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans
    hvm.pcEq
  have hpc2 : s2.regs mRegPC = ms.pc := by
    have : mRegPC ≠ mRegSP ∧ mRegPC ≠ mRegT1 ∧ mRegPC ≠ mRegT2 ∧ mRegPC ≠ mRegT3 := by decide
    rw [pres2 mRegPC this.1 this.2.1 this.2.2.1 this.2.2.2, hpc1]
  have hpcs' : st'.regs mRegPC = ms.pc + 1 := by
    rw [hs']; simp [Function.update_self, hpc2]
  have hpers : ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegSP ∨ r = mRegCSP ∨
      r = mRegWitBase → s2.regs r = s1.regs r → st'.regs r = s1.regs r := by
    intro r hr h2; rw [hs']; dsimp only
    have hne : r ≠ mRegPC := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Function.update_of_ne hne, h2]
  have hm' : st'.regs mRegM = M :=
    (hpers mRegM (Or.inl rfl) (pres2 mRegM (by decide) (by decide) (by decide) (by decide))).trans
      ((pres1 mRegM (Or.inl rfl)).trans hvm.mEq)
  have hwl' : st'.regs mRegWLen = wLen :=
    (hpers mRegWLen (Or.inr (Or.inl rfl))
      (pres2 mRegWLen (by decide) (by decide) (by decide) (by decide))).trans
      ((pres1 mRegWLen (Or.inr (Or.inl rfl))).trans hvm.wlEq)
  have hrun' : st'.regs mRegRun = 1 :=
    (hpers mRegRun (Or.inr (Or.inr (Or.inl rfl)))
      (pres2 mRegRun (by decide) (by decide) (by decide) (by decide))).trans
      ((pres1 mRegRun (Or.inr (Or.inr (Or.inl rfl)))).trans hrun)
  have hsp' : st'.regs mRegSP = ms.mem.length := by
    rw [hs']; dsimp only; rw [Function.update_of_ne (by decide), sp2, m1, hvm.memEq]
  have hcsp' : st'.regs mRegCSP = ms.csp :=
    (hpers mRegCSP (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (pres2 mRegCSP (by decide) (by decide) (by decide) (by decide))).trans
      ((pres1 mRegCSP (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hvm.cspEq)
  have hwb' : st'.regs mRegWitBase = M + 2 + 2 * code.length :=
    (hpers mRegWitBase (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (pres2 mRegWitBase (by decide) (by decide) (by decide) (by decide))).trans
      ((pres1 mRegWitBase (by decide)).trans hvm.wbEq)
  have hmem' : st'.mem = (ms.mem ++ [val, ms.sp]).set M (ms.mem.length + 2) := by
    rw [hs']; dsimp only
    rw [m2, m1, tv1, pres1 mRegSP (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      pres1 mRegM (Or.inl rfl), hvm.memEq, hvm.spEq, hvm.mEq]
  have hminv' : MiniMemInv M wLen witBits code { miniPush M val ms with pc := ms.pc + 1 }.mem := by
    simpa [miniPush] using miniMemInv_append_setLen (extra := [val, ms.sp]) hvm.memInv
  exact hcont st' hpc' hinv' ⟨⟨by rw [hs']; exact w2.trans (w1.trans hvm.wEq), hvm.wPos,
    by rw [hs']; exact dh2.trans (dh1.trans hvm.dhEq),
    by rw [hs']; exact wh2.trans (wh1.trans hvm.whEq),
    hm', hwl', hpcs', hsp', hcsp', hwb', by simpa [miniPush] using hmem', hminv'⟩, hrun'⟩

/-- Shared `MiniVM` unary-op handler: pops `a` into `mRegT4`, runs `op` producing `mRegT5`,
pushes `mRegT5` onto `mRegSP`, and increments `mRegPC`. -/
def unOpHandlerProg (op : List (WordInstr 16)) : List (WordInstr 16) :=
  seqProg (popConsProg mRegSP mRegT4) (pushRegHandlerProg mRegT5 op)

theorem blockOk_unOpHandler (op : List (WordInstr 16)) (BOp : ℕ)
    {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {ms : MiniState} {maxW maxMem : ℕ} (val : ℕ)
    (hOp : BlockOk op dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code (miniPop ms).2 st ∧ st.regs mRegRun = 1 ∧
        st.mem.length + 2 ≤ maxMem ∧ st.mem.length + 2 < 2 ^ W0 ∧
        st.regs mRegT4 = (miniPop ms).1)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧ st'.regs mRegT5 = val ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
      (fun _ => BOp)) :
    BlockOk (unOpHandlerProg op) dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧
        ms.mem.length + 2 ≤ maxMem ∧ ms.mem.length + 2 < 2 ^ W0)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        { miniPush M val (miniPop ms).2 with pc := ms.pc + 1 } st' ∧ st'.regs mRegRun = 1)
      (fun _ => 5 + (BOp + 16)) := by
  let ms1 := (miniPop ms).2
  have hPop := blockOk_popCons mRegSP mRegT4 (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  have hPush := blockOk_pushRegHandler mRegT5 (by decide) (by decide) op BOp
    (ms := ms1) (maxW := maxW) (maxMem := maxMem)
    (fun s => s.regs mRegT4 = (miniPop ms).1) val hOp
  refine blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => BOp + 16)
      (Bseq := fun _ => 5 + (BOp + 16))
      (blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
          ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧
          ms.mem.length + 2 ≤ maxMem ∧ ms.mem.length + 2 < 2 ^ W0)
        (fun _ ⟨hvm', _, _, hsp', _, hmW'⟩ => ⟨hvm'.wEq ▸ hvm'.wPos,
          by rw [hvm'.spEq, hvm'.memEq]; exact hsp',
          by rw [hvm'.spEq, hvm'.wEq]; omega⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop)
      hPush
      (fun s s1 ⟨hvm', hrun', hpc', _, hmm', hmW'⟩ ⟨w1, dh1, wh1, m1, t4_1, sp1, pres1⟩ => by
        refine ⟨⟨w1.trans hvm'.wEq, hvm'.wPos, dh1.trans hvm'.dhEq, wh1.trans hvm'.whEq,
          (pres1 mRegM (by decide) (by decide) (by decide)).trans hvm'.mEq,
          (pres1 mRegWLen (by decide) (by decide) (by decide)).trans hvm'.wlEq,
          (pres1 mRegPC (by decide) (by decide) (by decide)).trans hvm'.pcEq,
          by rw [sp1, hvm'.spEq, hvm'.memEq]; rfl,
          (pres1 mRegCSP (by decide) (by decide) (by decide)).trans hvm'.cspEq,
          (pres1 mRegWitBase (by decide) (by decide) (by decide)).trans hvm'.wbEq,
          m1.trans hvm'.memEq, hvm'.memInv⟩,
          (pres1 mRegRun (by decide) (by decide) (by decide)).trans hrun',
          hpc', hmm', hmW', by rw [t4_1, hvm'.spEq, hvm'.memEq]; rfl⟩)
      (fun _ _ => by omega) (fun _ _ _ _ => by omega))

/-- Shared `MiniVM` binary-op handler: pops `b` into `mRegT5`, pops `a` into `mRegT4`, runs `op`
producing `mRegT6`, pushes `mRegT6` onto `mRegSP`, and increments `mRegPC`. -/
def binOpHandlerProg (op : List (WordInstr 16)) : List (WordInstr 16) :=
  seqProg (popConsProg mRegSP mRegT5)
    (seqProg (popConsProg mRegSP mRegT4) (pushRegHandlerProg mRegT6 op))

theorem blockOk_binOpHandler (op : List (WordInstr 16)) (BOp : ℕ)
    {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {ms : MiniState} {maxW maxMem : ℕ} (val : ℕ)
    (hOp : BlockOk op dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 st ∧
        st.regs mRegRun = 1 ∧ st.mem.length + 2 ≤ maxMem ∧ st.mem.length + 2 < 2 ^ W0 ∧
        (st.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ st.regs mRegT5 = (miniPop ms).1))
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧ st'.regs mRegT6 = val ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
      (fun _ => BOp)) :
    BlockOk (binOpHandlerProg op) dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧
        (miniPop ms).2.sp + 1 < ms.mem.length ∧
        ms.mem.length + 2 ≤ maxMem ∧ ms.mem.length + 2 < 2 ^ W0)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        { miniPush M val (miniPop (miniPop ms).2).2 with pc := ms.pc + 1 } st' ∧
        st'.regs mRegRun = 1)
      (fun _ => 5 + (5 + (BOp + 16))) := by
  let ms1 := (miniPop ms).2
  let ms2 := (miniPop ms1).2
  have hPop1 := blockOk_popCons mRegSP mRegT5 (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  have hPop2 := blockOk_popCons mRegSP mRegT4 (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  have hPush := blockOk_pushRegHandler mRegT6 (by decide) (by decide) op BOp
    (ms := ms2) (maxW := maxW) (maxMem := maxMem)
    (fun s => s.regs mRegT4 = (miniPop ms1).1 ∧ s.regs mRegT5 = (miniPop ms).1) val hOp
  have hTail : BlockOk (seqProg (popConsProg mRegSP mRegT4) (pushRegHandlerProg mRegT6 op))
      dataBits M witBits wLen maxW maxMem
      (fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
        ms1.pc + 1 < 2 ^ W0 ∧ ms1.sp + 1 < ms1.mem.length ∧
        ms1.mem.length + 2 ≤ maxMem ∧ ms1.mem.length + 2 < 2 ^ W0 ∧
        s.regs mRegT5 = (miniPop ms).1)
      (fun _ s' => MiniVMInv M wLen W0 witBits code
        { miniPush M val ms2 with pc := ms.pc + 1 } s' ∧ s'.regs mRegRun = 1)
      (fun _ => 5 + (BOp + 16)) := by
    refine blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => BOp + 16)
        (Bseq := fun _ => 5 + (BOp + 16))
        (blockOk_mono
          (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
            ms1.pc + 1 < 2 ^ W0 ∧ ms1.sp + 1 < ms1.mem.length ∧
            ms1.mem.length + 2 ≤ maxMem ∧ ms1.mem.length + 2 < 2 ^ W0 ∧
            s.regs mRegT5 = (miniPop ms).1)
          (fun _ ⟨hvm', _, _, hsp', _, hmW', _⟩ => ⟨hvm'.wEq ▸ hvm'.wPos,
            by rw [hvm'.spEq, hvm'.memEq]; exact hsp',
            by rw [hvm'.spEq, hvm'.wEq]; omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop2)
        hPush
        (fun s s1 ⟨hvm', hrun', hpc', _, hmm', hmW', ht5'⟩
            ⟨w1, dh1, wh1, m1, t4_1, sp1, pres1⟩ => by
          refine ⟨⟨w1.trans hvm'.wEq, hvm'.wPos, dh1.trans hvm'.dhEq, wh1.trans hvm'.whEq,
            (pres1 mRegM (by decide) (by decide) (by decide)).trans hvm'.mEq,
            (pres1 mRegWLen (by decide) (by decide) (by decide)).trans hvm'.wlEq,
            (pres1 mRegPC (by decide) (by decide) (by decide)).trans hvm'.pcEq,
            by rw [sp1, hvm'.spEq, hvm'.memEq]; rfl,
            (pres1 mRegCSP (by decide) (by decide) (by decide)).trans hvm'.cspEq,
            (pres1 mRegWitBase (by decide) (by decide) (by decide)).trans hvm'.wbEq,
            m1.trans hvm'.memEq, hvm'.memInv⟩,
            (pres1 mRegRun (by decide) (by decide) (by decide)).trans hrun',
            hpc', hmm', hmW',
            ⟨by rw [t4_1, hvm'.spEq, hvm'.memEq]; rfl,
             (pres1 mRegT5 (by decide) (by decide) (by decide)).trans ht5'⟩⟩)
        (fun _ _ => by omega) (fun _ _ _ _ => by omega))
  refine blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => 5 + (BOp + 16))
      (Bseq := fun _ => 5 + (5 + (BOp + 16)))
      (blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
          ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧
          ms1.sp + 1 < ms.mem.length ∧
          ms.mem.length + 2 ≤ maxMem ∧ ms.mem.length + 2 < 2 ^ W0)
        (fun _ ⟨hvm', _, _, hsp', _, _, hmW'⟩ => ⟨hvm'.wEq ▸ hvm'.wPos,
          by rw [hvm'.spEq, hvm'.memEq]; exact hsp',
          by rw [hvm'.spEq, hvm'.wEq]; omega⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop1)
      hTail
      (fun s s1 ⟨hvm', hrun', hpc', _, hsp1', hmm', hmW'⟩
          ⟨w1, dh1, wh1, m1, t5_1, sp1, pres1⟩ => by
        refine ⟨⟨w1.trans hvm'.wEq, hvm'.wPos, dh1.trans hvm'.dhEq, wh1.trans hvm'.whEq,
          (pres1 mRegM (by decide) (by decide) (by decide)).trans hvm'.mEq,
          (pres1 mRegWLen (by decide) (by decide) (by decide)).trans hvm'.wlEq,
          (pres1 mRegPC (by decide) (by decide) (by decide)).trans hvm'.pcEq,
          by rw [sp1, hvm'.spEq, hvm'.memEq]; rfl,
          (pres1 mRegCSP (by decide) (by decide) (by decide)).trans hvm'.cspEq,
          (pres1 mRegWitBase (by decide) (by decide) (by decide)).trans hvm'.wbEq,
          m1.trans hvm'.memEq, hvm'.memInv⟩,
          (pres1 mRegRun (by decide) (by decide) (by decide)).trans hrun',
          hpc', hsp1', hmm', hmW', by rw [t5_1, hvm'.spEq, hvm'.memEq]; rfl⟩)
      (fun _ _ => by omega) (fun _ _ _ _ => by omega))

/-- `MiniVM` pop handler. -/
def popHandlerProg : List (WordInstr 16) :=
  seqProg (popConsProg mRegSP mRegT4) [.inc mRegPC 1 1]

theorem blockOk_popHandler {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} :
    BlockOk popHandlerProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧ ms.mem.length < 2 ^ W0)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        { (miniPop ms).2 with pc := ms.pc + 1 } st' ∧ st'.regs mRegRun = 1)
      (fun _ => 6) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, hpcW, hspLt, hmW⟩ hcont
  have hPop := blockOk_popCons mRegSP mRegT4 (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  have hFull := blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => 1) (Bseq := fun _ => 6)
    (blockOk_mono
      (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧ ms.mem.length < 2 ^ W0)
      (fun _ ⟨hvm', _, _, hsp', hmW'⟩ => ⟨hvm'.wEq ▸ hvm'.wPos,
        by rw [hvm'.spEq, hvm'.memEq]; exact hsp',
        by rw [hvm'.spEq, hvm'.wEq]; omega⟩)
      (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop)
    (blockOk_inc mRegPC)
    (fun s s1 ⟨hvm', _, hpcW', _, _⟩ ⟨w1, _, _, _, _, _, pres1⟩ =>
      ⟨w1 ▸ hvm'.wEq ▸ hvm'.wPos, by
        rw [w1, pres1 mRegPC (by decide) (by decide) (by decide), hvm'.pcEq, hvm'.wEq]
        exact hpcW'⟩)
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  refine hFull prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, hpcW, hspLt, hmW⟩
    (fun st' hpc' hinv' ⟨s1, ⟨w1, dh1, wh1, m1, _, sp1, pres1⟩, hs'⟩ => ?_)
  have hpc1 : s1.regs mRegPC = ms.pc :=
    (pres1 mRegPC (by decide) (by decide) (by decide)).trans hvm.pcEq
  have hpers : ∀ r, r ≠ mRegPC → r ≠ mRegSP → r ≠ mRegT4 → r ≠ mRegT1 →
      st'.regs r = st.regs r := by
    intro r hr0 hr1 hr2 hr3; rw [hs']; dsimp only
    rw [Function.update_of_ne hr0, pres1 r hr1 hr2 hr3]
  refine hcont st' hpc' hinv' ⟨⟨by rw [hs']; exact w1.trans hvm.wEq, hvm.wPos,
    by rw [hs']; exact dh1.trans hvm.dhEq, by rw [hs']; exact wh1.trans hvm.whEq,
    (hpers mRegM (by decide) (by decide) (by decide) (by decide)).trans hvm.mEq,
    (hpers mRegWLen (by decide) (by decide) (by decide) (by decide)).trans hvm.wlEq,
    by rw [hs']; simp [Function.update_self, hpc1],
    by rw [hs']; dsimp only; rw [Function.update_of_ne (by decide), sp1, hvm.spEq, hvm.memEq]; rfl,
    (hpers mRegCSP (by decide) (by decide) (by decide) (by decide)).trans hvm.cspEq,
    (hpers mRegWitBase (by decide) (by decide) (by decide) (by decide)).trans hvm.wbEq,
    by rw [hs']; exact m1.trans hvm.memEq, hvm.memInv⟩,
    (hpers mRegRun (by decide) (by decide) (by decide) (by decide)).trans hrun⟩

/-- `MiniVM` jump handler (`pc := mRegImm`). -/
def jmpHandlerProg : List (WordInstr 16) := [.copy mRegPC mRegImm 1]

theorem blockOk_jmpHandler {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} (target : ℕ) :
    BlockOk jmpHandlerProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        st.regs mRegImm = target)
      (fun _ st' => MiniVMInv M wLen W0 witBits code { ms with pc := target } st' ∧
        st'.regs mRegRun = 1)
      (fun _ => 1) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, himm⟩ hcont
  refine blockOk_copy mRegPC mRegImm prog off st b remFuel hrel hlen hpc hinv
    (by dsimp only; rw [hvm.wEq]; exact hvm.wPos) (fun st' hpc' hinv' hs' => ?_)
  have hpers : ∀ r, r ≠ mRegPC → st'.regs r = st.regs r := by
    intro r hr; rw [hs']; simp [Function.update_of_ne hr]
  refine hcont st' hpc' hinv' ⟨⟨by rw [hs']; exact hvm.wEq, hvm.wPos,
    by rw [hs']; exact hvm.dhEq, by rw [hs']; exact hvm.whEq,
    (hpers mRegM (by decide)).trans hvm.mEq,
    (hpers mRegWLen (by decide)).trans hvm.wlEq,
    by rw [hs']; simp [Function.update_self, himm],
    (hpers mRegSP (by decide)).trans hvm.spEq,
    (hpers mRegCSP (by decide)).trans hvm.cspEq,
    (hpers mRegWitBase (by decide)).trans hvm.wbEq,
    by rw [hs']; exact hvm.memEq, hvm.memInv⟩,
    (hpers mRegRun (by decide)).trans hrun⟩

/-- `MiniVM` conditional jump (`jz`) handler. -/
def jzHandlerProg : List (WordInstr 16) :=
  seqProg (popConsProg mRegSP mRegT4)
    (ifRegNzProg mRegT4 [.inc mRegPC 1 1] [.copy mRegPC mRegImm 1])

theorem blockOk_jzHandler {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} (target : ℕ) :
    BlockOk jzHandlerProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        st.regs mRegImm = target ∧ ms.pc + 1 < 2 ^ W0 ∧
        ms.sp + 1 < ms.mem.length ∧ ms.mem.length < 2 ^ W0)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        { (miniPop ms).2 with pc := if (miniPop ms).1 = 0 then target else ms.pc + 1 } st' ∧
        st'.regs mRegRun = 1)
      (fun _ => 9) := by
  let ms1 := (miniPop ms).2
  let v := (miniPop ms).1
  have hPop := blockOk_popCons mRegSP mRegT4 (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  have hIf : BlockOk (ifRegNzProg mRegT4 [.inc mRegPC 1 1] [.copy mRegPC mRegImm 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
        s.regs mRegImm = target ∧ ms.pc + 1 < 2 ^ W0 ∧ s.regs mRegT4 = v)
      (fun _ s' => MiniVMInv M wLen W0 witBits code
        { ms1 with pc := if v = 0 then target else ms.pc + 1 } s' ∧ s'.regs mRegRun = 1)
      (fun _ => 4) := by
    refine blockOk_ifRegNz
      (Pre := fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
        s.regs mRegImm = target ∧ ms.pc + 1 < 2 ^ W0 ∧ s.regs mRegT4 = v)
      (Post := fun _ s' => MiniVMInv M wLen W0 witBits code
        { ms1 with pc := if v = 0 then target else ms.pc + 1 } s' ∧ s'.regs mRegRun = 1)
      (BThen := fun _ => 1) (BElse := fun _ => 1) (BIf := fun _ => 4)
      (fun _ h => h.1.wEq ▸ h.1.wPos) (fun _ _ _ h => h.1.wEq ▸ h.1.wPos)
      (fun _ _ ⟨hvm', hrun', himm', hpcW', ht4'⟩ =>
        ⟨⟨hvm'.wEq, hvm'.wPos, hvm'.dhEq, hvm'.whEq, hvm'.mEq, hvm'.wlEq, hvm'.pcEq, hvm'.spEq,
          hvm'.cspEq, hvm'.wbEq, hvm'.memEq, hvm'.memInv⟩, hrun', himm', hpcW', ht4'⟩)
      (fun _ _ _ _ h => ⟨⟨h.1.wEq, h.1.wPos, h.1.dhEq, h.1.whEq, h.1.mEq, h.1.wlEq, h.1.pcEq,
        h.1.spEq, h.1.cspEq, h.1.wbEq, h.1.memEq, h.1.memInv⟩, h.2⟩)
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (blockOk_mono
        (Pre' := fun s => (MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
          s.regs mRegImm = target ∧ ms.pc + 1 < 2 ^ W0 ∧ s.regs mRegT4 = v) ∧
          s.regs mRegT4 ≠ 0)
        (fun _ ⟨⟨hvm', _, _, hpcW', _⟩, _⟩ =>
          ⟨hvm'.wEq ▸ hvm'.wPos, by rw [hvm'.pcEq, hvm'.wEq]; exact hpcW'⟩)
        (fun s s' ⟨⟨hvm', hrun', _, _, ht4'⟩, hnz⟩ hs' => by
          have hv0 : v ≠ 0 := by rw [← ht4']; exact hnz
          have hpers : ∀ r, r ≠ mRegPC → s'.regs r = s.regs r := by
            intro r hr; rw [hs']; simp [Function.update_of_ne hr]
          refine ⟨⟨by rw [hs']; exact hvm'.wEq, hvm'.wPos,
            by rw [hs']; exact hvm'.dhEq, by rw [hs']; exact hvm'.whEq,
            (hpers mRegM (by decide)).trans hvm'.mEq,
            (hpers mRegWLen (by decide)).trans hvm'.wlEq,
            by rw [hs']; simp [Function.update_self, hv0, hvm'.pcEq, ms1, miniPop],
            (hpers mRegSP (by decide)).trans hvm'.spEq,
            (hpers mRegCSP (by decide)).trans hvm'.cspEq,
            (hpers mRegWitBase (by decide)).trans hvm'.wbEq,
            by rw [hs']; exact hvm'.memEq, hvm'.memInv⟩,
            (hpers mRegRun (by decide)).trans hrun'⟩)
        (fun _ _ => le_refl _) (blockOk_inc mRegPC))
      (blockOk_mono
        (Pre' := fun s => (MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
          s.regs mRegImm = target ∧ ms.pc + 1 < 2 ^ W0 ∧ s.regs mRegT4 = v) ∧
          s.regs mRegT4 = 0)
        (fun _ ⟨⟨hvm', _⟩, _⟩ => hvm'.wEq ▸ hvm'.wPos)
        (fun s s' ⟨⟨hvm', hrun', himm', _, ht4'⟩, hz⟩ hs' => by
          have hv0 : v = 0 := by rw [← ht4']; exact hz
          have hpers : ∀ r, r ≠ mRegPC → s'.regs r = s.regs r := by
            intro r hr; rw [hs']; simp [Function.update_of_ne hr]
          refine ⟨⟨by rw [hs']; exact hvm'.wEq, hvm'.wPos,
            by rw [hs']; exact hvm'.dhEq, by rw [hs']; exact hvm'.whEq,
            (hpers mRegM (by decide)).trans hvm'.mEq,
            (hpers mRegWLen (by decide)).trans hvm'.wlEq,
            by rw [hs']; simp [Function.update_self, hv0, himm'],
            (hpers mRegSP (by decide)).trans hvm'.spEq,
            (hpers mRegCSP (by decide)).trans hvm'.cspEq,
            (hpers mRegWitBase (by decide)).trans hvm'.wbEq,
            by rw [hs']; exact hvm'.memEq, hvm'.memInv⟩,
            (hpers mRegRun (by decide)).trans hrun'⟩)
        (fun _ _ => le_refl _) (blockOk_copy mRegPC mRegImm))
      (fun _ _ _ => by decide) (fun _ _ _ => by decide)
  refine blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => 4) (Bseq := fun _ => 9)
      (blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
          s.regs mRegImm = target ∧ ms.pc + 1 < 2 ^ W0 ∧
          ms.sp + 1 < ms.mem.length ∧ ms.mem.length < 2 ^ W0)
        (fun _ ⟨hvm', _, _, _, hsp', hmW'⟩ => ⟨hvm'.wEq ▸ hvm'.wPos,
          by rw [hvm'.spEq, hvm'.memEq]; exact hsp',
          by rw [hvm'.spEq, hvm'.wEq]; omega⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop)
      hIf
      (fun s s1 ⟨hvm', hrun', himm', hpcW', _, _⟩ ⟨w1, dh1, wh1, m1, t4_1, sp1, pres1⟩ =>
        ⟨⟨w1.trans hvm'.wEq, hvm'.wPos, dh1.trans hvm'.dhEq, wh1.trans hvm'.whEq,
          (pres1 mRegM (by decide) (by decide) (by decide)).trans hvm'.mEq,
          (pres1 mRegWLen (by decide) (by decide) (by decide)).trans hvm'.wlEq,
          (pres1 mRegPC (by decide) (by decide) (by decide)).trans hvm'.pcEq,
          by rw [sp1, hvm'.spEq, hvm'.memEq]; rfl,
          (pres1 mRegCSP (by decide) (by decide) (by decide)).trans hvm'.cspEq,
          (pres1 mRegWitBase (by decide) (by decide) (by decide)).trans hvm'.wbEq,
          m1.trans hvm'.memEq, hvm'.memInv⟩,
          (pres1 mRegRun (by decide) (by decide) (by decide)).trans hrun',
          (pres1 mRegImm (by decide) (by decide) (by decide)).trans himm',
          hpcW', by rw [t4_1, hvm'.spEq, hvm'.memEq]; rfl⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide))

/-- `MiniVM` call handler: pushes `pc + 1` onto `mRegCSP` and jumps to `mRegImm`. -/
def callHandlerProg : List (WordInstr 16) :=
  seqProg [.inc mRegPC 1 1] (seqProg (pushConsProg mRegCSP mRegPC) [.copy mRegPC mRegImm 1])

theorem blockOk_callHandler {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} (target : ℕ) :
    BlockOk callHandlerProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        st.regs mRegImm = target ∧ ms.pc + 1 < 2 ^ W0 ∧
        ms.mem.length + 2 ≤ maxMem ∧ ms.mem.length + 2 < 2 ^ W0)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        { miniCallPush M (ms.pc + 1) ms with pc := target } st' ∧ st'.regs mRegRun = 1)
      (fun _ => 17) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, himm, hpcW, hmm, hmW⟩ hcont
  have hPush := blockOk_pushCons mRegCSP mRegPC
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  have hTail := blockOk_seq (B1 := fun _ => 15) (B2 := fun _ => 1) (Bseq := fun _ => 16)
    (blockOk_mono
      (Pre' := fun s => 1 ≤ s.width ∧ s.regs mRegM < s.mem.length ∧
        s.mem[s.regs mRegM]? = some s.mem.length ∧ s.mem.length + 2 ≤ maxMem ∧
        s.mem.length + 2 < 2 ^ s.width)
      (fun _ h => h) (fun _ _ _ h => h) (fun _ _ => le_refl _) hPush)
    (blockOk_copy mRegPC mRegImm)
    (fun _ _ ⟨hw, _⟩ ⟨w1, _⟩ => w1 ▸ hw)
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  have hFull := blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 16) (Bseq := fun _ => 17)
    (blockOk_mono
      (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
        s.regs mRegImm = target ∧ ms.pc + 1 < 2 ^ W0 ∧
        ms.mem.length + 2 ≤ maxMem ∧ ms.mem.length + 2 < 2 ^ W0)
      (fun _ ⟨hvm', _, _, hpcW', _⟩ =>
        ⟨hvm'.wEq ▸ hvm'.wPos, by rw [hvm'.pcEq, hvm'.wEq]; exact hpcW'⟩)
      (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_inc mRegPC))
    hTail
    (fun s s1 ⟨hvm', _, _, _, hmm', hmW'⟩ hs1 => by
      have hltM : s1.regs mRegM < s1.mem.length := by
        rw [hs1]; dsimp only; rw [Function.update_of_ne (by decide), hvm'.mEq, hvm'.memEq]
        have := hvm'.memInv.lenGe; omega
      have hslot : s1.mem[s1.regs mRegM]? = some s1.mem.length := by
        rw [hs1]; dsimp only; rw [Function.update_of_ne (by decide), hvm'.mEq, hvm'.memEq,
          List.getElem?_eq_getElem (by have := hvm'.memInv.lenGe; omega), hvm'.memInv.memLenSlot]
      refine ⟨by rw [hs1]; exact hvm'.wEq ▸ hvm'.wPos, hltM, hslot, ?_, ?_⟩
      · rw [hs1]; dsimp only; rw [hvm'.memEq]; exact hmm'
      · rw [hs1]; dsimp only; rw [hvm'.wEq, hvm'.memEq]; exact hmW')
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  refine hFull prog off st b remFuel hrel hlen hpc hinv
    ⟨hvm, hrun, himm, hpcW, hmm, hmW⟩ (fun st' hpc' hinv' hpost => ?_)
  rcases hpost with ⟨s1, hs1, s2, ⟨w2, dh2, wh2, m2, csp2, pres2⟩, hs'⟩
  have hmImm : mRegImm ≠ mRegPC := by decide
  have hmRun : mRegRun ≠ mRegPC := by decide
  have hmM : mRegM ≠ mRegPC := by decide
  have hmWL : mRegWLen ≠ mRegPC := by decide
  have hmSP : mRegSP ≠ mRegPC := by decide
  have hmWB : mRegWitBase ≠ mRegPC := by decide
  have h1imm : s1.regs mRegImm = target := by
    rw [hs1]; dsimp only; rw [Function.update_of_ne hmImm, himm]
  have h2imm : s2.regs mRegImm = target :=
    (pres2 mRegImm (by decide) (by decide) (by decide) (by decide)).trans h1imm
  have h1pc : s1.regs mRegPC = ms.pc + 1 := by
    rw [hs1]; dsimp only; rw [Function.update_self, hvm.pcEq]
  have h1m : s1.regs mRegM = M := by
    rw [hs1]; dsimp only; rw [Function.update_of_ne hmM, hvm.mEq]
  have h1csp : s1.regs mRegCSP = ms.csp := by
    rw [hs1]; dsimp only; rw [Function.update_of_ne (by decide : mRegCSP ≠ mRegPC), hvm.cspEq]
  have hpers : ∀ r, r ≠ mRegPC → r ≠ mRegCSP → r ≠ mRegT1 → r ≠ mRegT2 → r ≠ mRegT3 →
      st'.regs r = s1.regs r := by
    intro r hr0 hr1 hr2 hr3 hr4; rw [hs']; dsimp only
    rw [Function.update_of_ne hr0, pres2 r hr1 hr2 hr3 hr4]
  have hmem' : st'.mem = (ms.mem ++ [ms.pc + 1, ms.csp]).set M (ms.mem.length + 2) := by
    rw [hs']; dsimp only; rw [m2, hs1]; dsimp only
    rw [Function.update_self, hvm.pcEq, hvm.memEq,
      Function.update_of_ne (by decide : mRegCSP ≠ mRegPC), hvm.cspEq,
      Function.update_of_ne hmM, hvm.mEq]
  have hminv' : MiniMemInv M wLen witBits code
      { miniCallPush M (ms.pc + 1) ms with pc := target }.mem := by
    simpa [miniCallPush] using miniMemInv_append_setLen (extra := [ms.pc + 1, ms.csp]) hvm.memInv
  refine hcont st' hpc' hinv' ⟨⟨by rw [hs']; exact w2.trans (by rw [hs1]; exact hvm.wEq),
    hvm.wPos, by rw [hs']; exact dh2.trans (by rw [hs1]; exact hvm.dhEq),
    by rw [hs']; exact wh2.trans (by rw [hs1]; exact hvm.whEq),
    (hpers mRegM (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1m,
    (hpers mRegWLen (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [hs1]; simp [Function.update_of_ne hmWL, hvm.wlEq]),
    by rw [hs']; simp [Function.update_self, h2imm],
    (hpers mRegSP (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [hs1]; simp [Function.update_of_ne hmSP, hvm.spEq, miniCallPush]),
    (by
      rw [hs']; dsimp only
      rw [Function.update_of_ne (by decide : mRegCSP ≠ mRegPC), csp2, hs1]
      dsimp only [miniCallPush]
      exact congrArg List.length hvm.memEq),
    (hpers mRegWitBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [hs1]; simp [Function.update_of_ne hmWB, hvm.wbEq]),
    by simpa [miniCallPush] using hmem', hminv'⟩,
    (hpers mRegRun (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [hs1]; simp [Function.update_of_ne hmRun, hrun])⟩

/-- `MiniVM` return handler: pops return address from `mRegCSP` into `mRegPC`. -/
def retHandlerProg : List (WordInstr 16) := popConsProg mRegCSP mRegPC

theorem blockOk_retHandler {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} :
    BlockOk retHandlerProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        ms.csp + 1 < ms.mem.length ∧ ms.mem.length < 2 ^ W0)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        { (miniCallPop ms).2 with pc := (miniCallPop ms).1 } st' ∧ st'.regs mRegRun = 1)
      (fun _ => 5) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, hcspLt, hmW⟩ hcont
  have hPop := blockOk_popCons mRegCSP mRegPC (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  refine hPop prog off st b remFuel hrel hlen hpc hinv
    ⟨hvm.wEq ▸ hvm.wPos, by rw [hvm.cspEq, hvm.memEq]; exact hcspLt,
      by rw [hvm.cspEq, hvm.wEq]; omega⟩
    (fun st' hpc' hinv' ⟨w', dh', wh', m', pc', csp', pres'⟩ => ?_)
  refine hcont st' hpc' hinv' ⟨⟨w'.trans hvm.wEq, hvm.wPos, dh'.trans hvm.dhEq,
    wh'.trans hvm.whEq,
    (pres' mRegM (by decide) (by decide) (by decide)).trans hvm.mEq,
    (pres' mRegWLen (by decide) (by decide) (by decide)).trans hvm.wlEq,
    by rw [pc', hvm.cspEq, hvm.memEq]; rfl,
    (pres' mRegSP (by decide) (by decide) (by decide)).trans hvm.spEq,
    by rw [csp', hvm.cspEq, hvm.memEq]; rfl,
    (pres' mRegWitBase (by decide) (by decide) (by decide)).trans hvm.wbEq,
    m'.trans hvm.memEq, hvm.memInv⟩,
    (pres' mRegRun (by decide) (by decide) (by decide)).trans hrun⟩

theorem blockOk_popCons_miniVM (rDst : Fin 16)
    (hdSP : mRegSP ≠ rDst) (hdT1 : rDst ≠ mRegT1)
    (hdM : mRegM ≠ rDst) (hdWL : mRegWLen ≠ rDst) (hdPC : mRegPC ≠ rDst)
    (hdCSP : mRegCSP ≠ rDst) (hdWB : mRegWitBase ≠ rDst)
    {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {ms : MiniState} {maxW maxMem : ℕ} :
    BlockOk (popConsProg mRegSP rDst) dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧
        ms.sp + 1 < ms.mem.length ∧ ms.mem.length < 2 ^ W0)
      (fun st st' => MiniVMInv M wLen W0 witBits code (miniPop ms).2 st' ∧
        st'.regs rDst = (miniPop ms).1 ∧
        ∀ r, r ≠ mRegSP → r ≠ rDst → r ≠ mRegT1 → st'.regs r = st.regs r)
      (fun _ => 5) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hsp, hmW⟩ hcont
  refine blockOk_popCons mRegSP rDst hdSP (by decide) hdT1 prog off st b remFuel hrel hlen hpc
    hinv ⟨hvm.wEq ▸ hvm.wPos, by rw [hvm.spEq, hvm.memEq]; exact hsp,
      by rw [hvm.spEq, hvm.wEq]; omega⟩
    (fun st' hpc' hinv' ⟨w', dh', wh', m', rd', sp', pres'⟩ => ?_)
  refine hcont st' hpc' hinv' ⟨⟨w'.trans hvm.wEq, hvm.wPos, dh'.trans hvm.dhEq,
    wh'.trans hvm.whEq,
    (pres' mRegM (by decide) hdM (by decide)).trans hvm.mEq,
    (pres' mRegWLen (by decide) hdWL (by decide)).trans hvm.wlEq,
    (pres' mRegPC (by decide) hdPC (by decide)).trans hvm.pcEq,
    by rw [sp', hvm.spEq, hvm.memEq]; rfl,
    (pres' mRegCSP (by decide) hdCSP (by decide)).trans hvm.cspEq,
    (pres' mRegWitBase (by decide) hdWB (by decide)).trans hvm.wbEq,
    m'.trans hvm.memEq, hvm.memInv⟩,
    by rw [rd', hvm.spEq, hvm.memEq]; rfl, pres'⟩

theorem blockOk_pushCons_miniVM (rVal : Fin 16)
    (hr1 : rVal ≠ mRegT1) (hr2 : rVal ≠ mRegT2)
    {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {ms : MiniState} {maxW maxMem : ℕ} (val : ℕ) :
    BlockOk (pushConsProg mRegSP rVal) dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs rVal = val ∧
        ms.mem.length + 2 ≤ maxMem ∧ ms.mem.length + 2 < 2 ^ W0)
      (fun st st' => MiniVMInv M wLen W0 witBits code (miniPush M val ms) st' ∧
        ∀ r, r ≠ mRegSP → r ≠ mRegT1 → r ≠ mRegT2 → r ≠ mRegT3 → st'.regs r = st.regs r)
      (fun _ => 15) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hval, hmm, hmW⟩ hcont
  have hltM : st.regs mRegM < st.mem.length := by
    rw [hvm.mEq, hvm.memEq]; have := hvm.memInv.lenGe; omega
  have hslot : st.mem[st.regs mRegM]? = some st.mem.length := by
    rw [hvm.mEq, hvm.memEq, List.getElem?_eq_getElem (by have := hvm.memInv.lenGe; omega),
      hvm.memInv.memLenSlot]
  refine blockOk_pushCons mRegSP rVal (by decide) (by decide) (by decide) hr1 hr2
    prog off st b remFuel hrel hlen hpc hinv
    ⟨hvm.wEq ▸ hvm.wPos, hltM, hslot, by rw [hvm.memEq]; exact hmm,
      by rw [hvm.wEq, hvm.memEq]; exact hmW⟩
    (fun st' hpc' hinv' ⟨w', dh', wh', m', sp', pres'⟩ => ?_)
  have hmem' : st'.mem = (miniPush M val ms).mem := by
    rw [m', hval, hvm.memEq, hvm.spEq, hvm.mEq]; simp [miniPush]
  refine hcont st' hpc' hinv' ⟨⟨w'.trans hvm.wEq, hvm.wPos, dh'.trans hvm.dhEq,
    wh'.trans hvm.whEq,
    (pres' mRegM (by decide) (by decide) (by decide) (by decide)).trans hvm.mEq,
    (pres' mRegWLen (by decide) (by decide) (by decide) (by decide)).trans hvm.wlEq,
    (pres' mRegPC (by decide) (by decide) (by decide) (by decide)).trans hvm.pcEq,
    by rw [sp', hvm.memEq]; rfl,
    (pres' mRegCSP (by decide) (by decide) (by decide) (by decide)).trans hvm.cspEq,
    (pres' mRegWitBase (by decide) (by decide) (by decide) (by decide)).trans hvm.wbEq,
    hmem', by simpa [miniPush] using miniMemInv_append_setLen (extra := [val, ms.sp]) hvm.memInv⟩,
    pres'⟩

/-- `MiniVM` stack `swap` handler. -/
def swapHandlerProg : List (WordInstr 16) :=
  seqProg (popConsProg mRegSP mRegT5)
    (seqProg (popConsProg mRegSP mRegT4)
      (seqProg (pushConsProg mRegSP mRegT5)
        (seqProg (pushConsProg mRegSP mRegT4) [.inc mRegPC 1 1])))

theorem blockOk_swapHandler {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} :
    BlockOk swapHandlerProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧
        (miniPop ms).2.sp + 1 < ms.mem.length ∧
        ms.mem.length + 4 ≤ maxMem ∧ ms.mem.length + 4 < 2 ^ W0)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        (let (b, s1) := miniPop ms
         let (a, s2) := miniPop s1
         { miniPush M a (miniPush M b s2) with pc := ms.pc + 1 }) st' ∧
        st'.regs mRegRun = 1)
      (fun _ => 41) := by
  let ms1 := (miniPop ms).2
  let bVal := (miniPop ms).1
  let ms2 := (miniPop ms1).2
  let aVal := (miniPop ms1).1
  let ms3 := miniPush M bVal ms2
  let ms4 := miniPush M aVal ms3
  have hPush2 := blockOk_pushCons_miniVM mRegT4 (by decide) (by decide)
    (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0) (witBits := witBits)
    (code := code) (ms := ms3) (maxW := maxW) (maxMem := maxMem) aVal
  have h4 : BlockOk (seqProg (pushConsProg mRegSP mRegT4) [.inc mRegPC 1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => MiniVMInv M wLen W0 witBits code ms3 s ∧ s.regs mRegRun = 1 ∧
        s.regs mRegT4 = aVal ∧ ms3.pc + 1 < 2 ^ W0 ∧
        ms3.mem.length + 2 ≤ maxMem ∧ ms3.mem.length + 2 < 2 ^ W0)
      (fun _ s' => MiniVMInv M wLen W0 witBits code { ms4 with pc := ms.pc + 1 } s' ∧
        s'.regs mRegRun = 1)
      (fun _ => 16) := by
    intro p4 o4 s4 b4 rf4 hr4 hl4 hp4 hi4 ⟨hvm4, hrun4, ht4, hpc4, hmm4, hmW4⟩ hc4
    have hSeq := blockOk_seq (B1 := fun _ => 15) (B2 := fun _ => 1) (Bseq := fun _ => 16)
      (blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms3 s ∧ s.regs mRegRun = 1 ∧
          s.regs mRegT4 = aVal ∧ ms3.pc + 1 < 2 ^ W0 ∧
          ms3.mem.length + 2 ≤ maxMem ∧ ms3.mem.length + 2 < 2 ^ W0)
        (fun _ ⟨hvm', _, ht4', _, hmm', hmW'⟩ => ⟨hvm', ht4', hmm', hmW'⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hPush2)
      (blockOk_inc mRegPC)
      (fun _ s1 ⟨hvm', _, _, hpc', _, _⟩ ⟨hvm1, _⟩ =>
        ⟨hvm1.wEq ▸ hvm1.wPos, by rw [hvm1.pcEq, hvm1.wEq]; exact hpc'⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide)
    refine hSeq p4 o4 s4 b4 rf4 hr4 hl4 hp4 hi4 ⟨hvm4, hrun4, ht4, hpc4, hmm4, hmW4⟩
      (fun st' hpc' hinv' ⟨s1, ⟨hvm1, pres1⟩, hs'⟩ => ?_)
    have hpers : ∀ r, r ≠ mRegPC → st'.regs r = s1.regs r := by
      intro r hr; rw [hs']; simp [Function.update_of_ne hr]
    refine hc4 st' hpc' hinv' ⟨⟨by rw [hs']; exact hvm1.wEq, hvm1.wPos,
      by rw [hs']; exact hvm1.dhEq, by rw [hs']; exact hvm1.whEq,
      (hpers mRegM (by decide)).trans hvm1.mEq,
      (hpers mRegWLen (by decide)).trans hvm1.wlEq,
      by rw [hs']; simp [Function.update_self, hvm1.pcEq]; rfl,
      (hpers mRegSP (by decide)).trans hvm1.spEq,
      (hpers mRegCSP (by decide)).trans hvm1.cspEq,
      (hpers mRegWitBase (by decide)).trans hvm1.wbEq,
      by rw [hs']; exact hvm1.memEq, hvm1.memInv⟩,
      (hpers mRegRun (by decide)).trans
        ((pres1 mRegRun (by decide) (by decide) (by decide) (by decide)).trans hrun4)⟩
  have hPush1 := blockOk_pushCons_miniVM mRegT5 (by decide) (by decide)
    (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0) (witBits := witBits)
    (code := code) (ms := ms2) (maxW := maxW) (maxMem := maxMem) bVal
  have h34 : BlockOk (seqProg (pushConsProg mRegSP mRegT5)
      (seqProg (pushConsProg mRegSP mRegT4) [.inc mRegPC 1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => MiniVMInv M wLen W0 witBits code ms2 s ∧ s.regs mRegRun = 1 ∧
        s.regs mRegT4 = aVal ∧ s.regs mRegT5 = bVal ∧ ms.pc + 1 < 2 ^ W0 ∧
        ms2.mem.length + 4 ≤ maxMem ∧ ms2.mem.length + 4 < 2 ^ W0)
      (fun _ s' => MiniVMInv M wLen W0 witBits code { ms4 with pc := ms.pc + 1 } s' ∧
        s'.regs mRegRun = 1)
      (fun _ => 31) := by
    refine blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 15) (B2 := fun _ => 16) (Bseq := fun _ => 31)
        (blockOk_mono
          (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms2 s ∧ s.regs mRegRun = 1 ∧
            s.regs mRegT4 = aVal ∧ s.regs mRegT5 = bVal ∧ ms.pc + 1 < 2 ^ W0 ∧
            ms2.mem.length + 4 ≤ maxMem ∧ ms2.mem.length + 4 < 2 ^ W0)
          (fun _ ⟨hvm', _, _, ht5', _, hmm', hmW'⟩ => ⟨hvm', ht5', by omega, by omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) hPush1)
        h4
        (fun _ s1 ⟨_, hrun', ht4', _, hpc', hmm', hmW'⟩ ⟨hvm1, pres1⟩ =>
          ⟨hvm1, (pres1 mRegRun (by decide) (by decide) (by decide) (by decide)).trans hrun',
           (pres1 mRegT4 (by decide) (by decide) (by decide) (by decide)).trans ht4',
           hpc', by simpa [ms3, miniPush] using hmm', by simpa [ms3, miniPush] using hmW'⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
  have hPop2 := blockOk_popCons_miniVM mRegT4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0) (witBits := witBits)
    (code := code) (ms := ms1) (maxW := maxW) (maxMem := maxMem)
  have h234 : BlockOk (seqProg (popConsProg mRegSP mRegT4)
      (seqProg (pushConsProg mRegSP mRegT5)
        (seqProg (pushConsProg mRegSP mRegT4) [.inc mRegPC 1 1])))
      dataBits M witBits wLen maxW maxMem
      (fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
        s.regs mRegT5 = bVal ∧ ms.pc + 1 < 2 ^ W0 ∧ ms1.sp + 1 < ms1.mem.length ∧
        ms1.mem.length + 4 ≤ maxMem ∧ ms1.mem.length + 4 < 2 ^ W0)
      (fun _ s' => MiniVMInv M wLen W0 witBits code { ms4 with pc := ms.pc + 1 } s' ∧
        s'.regs mRegRun = 1)
      (fun _ => 36) := by
    refine blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => 31) (Bseq := fun _ => 36)
        (blockOk_mono
          (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
            s.regs mRegT5 = bVal ∧ ms.pc + 1 < 2 ^ W0 ∧ ms1.sp + 1 < ms1.mem.length ∧
            ms1.mem.length + 4 ≤ maxMem ∧ ms1.mem.length + 4 < 2 ^ W0)
          (fun _ ⟨hvm', _, _, _, hsp', _, hmW'⟩ => ⟨hvm', hsp', by omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop2)
        h34
        (fun _ s1 ⟨_, hrun', ht5', hpc', _, hmm', hmW'⟩ ⟨hvm1, ht4', pres1⟩ =>
          ⟨hvm1, (pres1 mRegRun (by decide) (by decide) (by decide)).trans hrun',
           ht4', (pres1 mRegT5 (by decide) (by decide) (by decide)).trans ht5',
           hpc', hmm', hmW'⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
  have hPop1 := blockOk_popCons_miniVM mRegT5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0) (witBits := witBits)
    (code := code) (ms := ms) (maxW := maxW) (maxMem := maxMem)
  refine blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => 36) (Bseq := fun _ => 41)
      (blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
          ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧
          ms1.sp + 1 < ms.mem.length ∧ ms.mem.length + 4 ≤ maxMem ∧ ms.mem.length + 4 < 2 ^ W0)
        (fun _ ⟨hvm', _, _, hsp', _, _, hmW'⟩ => ⟨hvm', hsp', by omega⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop1)
      h234
      (fun _ s1 ⟨_, hrun', hpc', _, hsp1', hmm', hmW'⟩ ⟨hvm1, ht5', pres1⟩ =>
        ⟨hvm1, (pres1 mRegRun (by decide) (by decide) (by decide)).trans hrun',
         ht5', hpc', hsp1', hmm', hmW'⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide))

/-- `MiniVM` heap store handler (`pop val`, `pop addr`, `mem[addr] := val`). -/
def storeHandlerProg : List (WordInstr 16) :=
  seqProg (popConsProg mRegSP mRegT5)
    (seqProg (popConsProg mRegSP mRegT4)
      (seqProg [.memStore mRegT4 mRegT5 1] [.inc mRegPC 1 1]))

theorem blockOk_storeHandler {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} :
    BlockOk storeHandlerProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧
        (miniPop ms).2.sp + 1 < ms.mem.length ∧ ms.mem.length < 2 ^ W0 ∧
        (miniPop (miniPop ms).2).1 < ms.mem.length ∧
        M + 2 + 2 * code.length + wLen ≤ (miniPop (miniPop ms).2).1)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        (let (val, s1) := miniPop ms
         let (addr, s2) := miniPop s1
         { s2 with pc := ms.pc + 1, mem := s2.mem.set addr val }) st' ∧
        st'.regs mRegRun = 1)
      (fun _ => 12) := by
  let ms1 := (miniPop ms).2
  let val := (miniPop ms).1
  let ms2 := (miniPop ms1).2
  let addr := (miniPop ms1).1
  have hPop1 := blockOk_popCons_miniVM mRegT5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0) (witBits := witBits)
    (code := code) (ms := ms) (maxW := maxW) (maxMem := maxMem)
  have hPop2 := blockOk_popCons_miniVM mRegT4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0) (witBits := witBits)
    (code := code) (ms := ms1) (maxW := maxW) (maxMem := maxMem)
  have hTail : BlockOk (seqProg [.memStore mRegT4 mRegT5 1] [.inc mRegPC 1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => MiniVMInv M wLen W0 witBits code ms2 s ∧ s.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ s.regs mRegT4 = addr ∧ s.regs mRegT5 = val ∧
        addr < ms2.mem.length ∧ M + 2 + 2 * code.length + wLen ≤ addr)
      (fun _ s' => MiniVMInv M wLen W0 witBits code
        { ms2 with pc := ms.pc + 1, mem := ms2.mem.set addr val } s' ∧ s'.regs mRegRun = 1)
      (fun _ => 2) := by
    intro p o s b rf hr hl hp hi ⟨hvm, hrun, hpcW, ht4, ht5, hlt, hheap⟩ hc
    have hSeq := blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
      (blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms2 s ∧ s.regs mRegRun = 1 ∧
          ms.pc + 1 < 2 ^ W0 ∧ s.regs mRegT4 = addr ∧ s.regs mRegT5 = val ∧
          addr < ms2.mem.length ∧ M + 2 + 2 * code.length + wLen ≤ addr)
        (fun _ ⟨hvm', _, _, ht4', _, hlt', _⟩ =>
          ⟨hvm'.wEq ▸ hvm'.wPos, by rw [ht4', hvm'.memEq]; exact hlt'⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_memStore mRegT4 mRegT5 (by decide) (dataBits := dataBits) (M := M)
          (witBits := witBits) (wLen := wLen) (maxW := maxW) (maxMem := maxMem)))
      (blockOk_inc mRegPC (dataBits := dataBits) (M := M) (witBits := witBits)
        (wLen := wLen) (maxW := maxW) (maxMem := maxMem))
      (fun s s1 ⟨hvm', _, hpcW', _⟩ hs1 => by
        rw [hs1]; dsimp only
        refine ⟨hvm'.wEq ▸ hvm'.wPos, ?_⟩
        rw [Function.update_of_ne (by decide), hvm'.pcEq, hvm'.wEq]; exact hpcW')
      (fun _ _ => by decide) (fun _ _ _ _ => by decide)
    refine hSeq p o s b rf hr hl hp hi ⟨hvm, hrun, hpcW, ht4, ht5, hlt, hheap⟩
      (fun st' hpc' hinv' ⟨s1, hs1, hs'⟩ => ?_)
    have hpers : ∀ r, r ≠ mRegPC → r ≠ mRegT4 → st'.regs r = s.regs r := by
      intro r hr1 hr2; rw [hs', hs1]; simp [Function.update_of_ne hr1, Function.update_of_ne hr2]
    have hminv' : MiniMemInv M wLen witBits code
        { ms2 with pc := ms.pc + 1, mem := ms2.mem.set addr val }.mem := by
      simpa using miniMemInv_set_heap (addr := addr) (v := val) hvm.memInv hheap
    refine hc st' hpc' hinv' ⟨⟨by rw [hs', hs1]; exact hvm.wEq, hvm.wPos,
      by rw [hs', hs1]; exact hvm.dhEq, by rw [hs', hs1]; exact hvm.whEq,
      (hpers mRegM (by decide) (by decide)).trans hvm.mEq,
      (hpers mRegWLen (by decide) (by decide)).trans hvm.wlEq,
      by rw [hs', hs1]; simp [Function.update_self,
        Function.update_of_ne (by decide : mRegPC ≠ mRegT4), hvm.pcEq, ms2, ms1, miniPop],
      (hpers mRegSP (by decide) (by decide)).trans hvm.spEq,
      (hpers mRegCSP (by decide) (by decide)).trans hvm.cspEq,
      (hpers mRegWitBase (by decide) (by decide)).trans hvm.wbEq,
      by rw [hs', hs1]; dsimp only; rw [ht4, ht5, hvm.memEq], hminv'⟩,
      (hpers mRegRun (by decide) (by decide)).trans hrun⟩
  have h23 : BlockOk (seqProg (popConsProg mRegSP mRegT4)
      (seqProg [.memStore mRegT4 mRegT5 1] [.inc mRegPC 1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
        s.regs mRegT5 = val ∧ ms.pc + 1 < 2 ^ W0 ∧ ms1.sp + 1 < ms1.mem.length ∧
        ms1.mem.length < 2 ^ W0 ∧ addr < ms2.mem.length ∧ M + 2 + 2 * code.length + wLen ≤ addr)
      (fun _ s' => MiniVMInv M wLen W0 witBits code
        { ms2 with pc := ms.pc + 1, mem := ms2.mem.set addr val } s' ∧ s'.regs mRegRun = 1)
      (fun _ => 7) := by
    refine blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => 2) (Bseq := fun _ => 7)
        (blockOk_mono
          (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
            s.regs mRegT5 = val ∧ ms.pc + 1 < 2 ^ W0 ∧ ms1.sp + 1 < ms1.mem.length ∧
            ms1.mem.length < 2 ^ W0 ∧ addr < ms2.mem.length ∧
            M + 2 + 2 * code.length + wLen ≤ addr)
          (fun _ ⟨hvm', _, _, _, hsp', hmW', _⟩ => ⟨hvm', hsp', hmW'⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop2)
        hTail
        (fun _ s1 ⟨_, hrun', ht5', hpc', _, _, hlt', hheap'⟩ ⟨hvm1, ht4', pres1⟩ =>
          ⟨hvm1, (pres1 mRegRun (by decide) (by decide) (by decide)).trans hrun',
           hpc', ht4', (pres1 mRegT5 (by decide) (by decide) (by decide)).trans ht5', hlt', hheap'⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
  refine blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => 7) (Bseq := fun _ => 12)
      (blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
          ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧ ms1.sp + 1 < ms.mem.length ∧
          ms.mem.length < 2 ^ W0 ∧ addr < ms2.mem.length ∧ M + 2 + 2 * code.length + wLen ≤ addr)
        (fun _ ⟨hvm', _, _, hsp', _, hmW', _⟩ => ⟨hvm', hsp', hmW'⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop1)
      h23
      (fun _ s1 ⟨_, hrun', hpc', _, hsp1', hmW', hlt', hheap'⟩ ⟨hvm1, ht5', pres1⟩ =>
        ⟨hvm1, (pres1 mRegRun (by decide) (by decide) (by decide)).trans hrun',
         ht5', hpc', hsp1', hmW', hlt', hheap'⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide))

private theorem list_set_append_set_same (l extra : List ℕ) (i a b : ℕ) (hi : i < l.length) :
    ((l.set i a) ++ extra).set i b = (l ++ extra).set i b := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    by_cases hki : k = i
    · subst hki; simp
    · simp only [List.getElem_set_ne (Ne.symm hki), List.getElem_append, List.length_set]

private theorem miniMemInv_alloc_push {M wLen n : ℕ} {witBits : ℕ → Bool} {code : List MiniInstr}
    {mem extra : List ℕ} (h : MiniMemInv M wLen witBits code mem) :
    MiniMemInv M wLen witBits code
      (((mem ++ List.replicate n 0) ++ extra).set M (mem.length + n + extra.length)) := by
  have hltM : M < mem.length := by have := h.lenGe; omega
  have hlen : ((mem ++ List.replicate n 0) ++ extra).length = mem.length + n + extra.length := by
    simp [List.length_append, List.length_replicate, Nat.add_assoc]
  refine ⟨by simp only [List.length_set, hlen]; have := h.lenGe; omega, ?_,
      fun i hi => ?_, fun idx hidx => ?_⟩
  · simp [List.length_append, List.length_replicate, Nat.add_assoc]
  · constructor
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp; have := h.lenGe; omega),
        List.getElem_append_left (by have := h.lenGe; omega)]
      exact (h.codeOk i hi).1
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp; have := h.lenGe; omega),
        List.getElem_append_left (by have := h.lenGe; omega)]
      exact (h.codeOk i hi).2
  · rw [List.getElem_set_ne (by omega),
      List.getElem_append_left (by simp; have := h.lenGe; omega),
      List.getElem_append_left (by have := h.lenGe; omega)]
    exact h.witOk idx hidx

/-- `MiniVM` bump-allocator handler (`pop n`, extend memory by `n` zeros, push `ptr`). -/
def allocHandlerProg : List (WordInstr 16) :=
  seqProg (popConsProg mRegSP mRegT4)
    (seqProg (seqProg [.copy mRegT1 mRegM 1] [.memLoad mRegT5 mRegT1 1])
      (seqProg
        (seqProg [.copy mRegT6 mRegT4 1]
          (whileRegNzProg [] mRegT6 (seqProg [.allocWord 1] [.dec mRegT6 1 1])))
        (seqProg
          (seqProg [.add mRegT6 mRegT5 mRegT4 1]
            (seqProg [.copy mRegT1 mRegM 1] [.memStore mRegT1 mRegT6 1]))
          (seqProg (pushConsProg mRegSP mRegT5) [.inc mRegPC 1 1]))))

theorem blockOk_allocHandler {dataBits : ℕ → Bool} {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} :
    BlockOk allocHandlerProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧
        ms.mem.length + (miniPop ms).1 + 2 ≤ maxMem ∧ maxMem < 2 ^ W0)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        (let (n, s1) := miniPop ms
         let ptr := s1.mem.length
         let s2 := { s1 with mem := s1.mem ++ List.replicate n 0 }
         { miniPush M ptr s2 with pc := ms.pc + 1 }) st' ∧ st'.regs mRegRun = 1)
      (fun _ => 27 + (maxMem + 1) * 4) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, hpcW, hsp, hmm, hmW⟩ hcont
  let ms1 := (miniPop ms).2
  let n := (miniPop ms).1
  let ptr := ms1.mem.length
  let ms2 := { ms1 with mem := ms1.mem ++ List.replicate n 0 }
  let ms3 := { miniPush M ptr ms2 with pc := ms.pc + 1 }
  have hmW0 : ms.mem.length < 2 ^ W0 := by omega
  have hPop := blockOk_popCons_miniVM mRegT4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0) (witBits := witBits)
    (code := code) (ms := ms) (maxW := maxW) (maxMem := maxMem)
  have hReadPtr : BlockOk (seqProg [.copy mRegT1 mRegM 1] [.memLoad mRegT5 mRegT1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegM < s.mem.length ∧
        s.mem[s.regs mRegM]? = some s.mem.length)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem ∧ s'.regs mRegT5 = s.mem.length ∧
        ∀ r, r ≠ mRegT1 → r ≠ mRegT5 → s'.regs r = s.regs r)
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hw, hlt, hslot⟩ ⟨s1, hs1, hlt1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy mRegT1 mRegM))
        (blockOk_memLoad mRegT5 mRegT1)
        (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, hlt])
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    have h1w : s1.width = s.width := by rw [hs1]
    have h1dh : s1.dataHead = s.dataHead := by rw [hs1]
    have h1wh : s1.witHead = s.witHead := by rw [hs1]
    have h1mem : s1.mem = s.mem := by rw [hs1]
    have h1r : s1.regs = Function.update s.regs mRegT1 (s.regs mRegM) := by rw [hs1]
    have hidx : s1.regs mRegT1 = s.regs mRegM := by rw [h1r, Function.update_self]
    have hval : s1.mem[s1.regs mRegT1]'hlt1 = s.mem[s.regs mRegM]'hlt := by simp only [h1mem, hidx]
    rw [hs']; dsimp only; refine ⟨h1w, h1dh, h1wh, h1mem, ?_, fun r hr1 hr5 => ?_⟩
    · rw [Function.update_self, hval]
      rw [List.getElem?_eq_getElem hlt] at hslot; exact Option.some.inj hslot
    · rw [Function.update_of_ne hr5, Function.update_of_ne hr1, h1r, Function.update_of_ne hr1]
  have hLoop : BlockOk (seqProg [.copy mRegT6 mRegT4 1]
        (whileRegNzProg [] mRegT6 (seqProg [.allocWord 1] [.dec mRegT6 1 1])))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT4 = n ∧ s.mem = ms1.mem ∧
        s.mem.length + n + 2 ≤ maxMem)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = ms1.mem ++ List.replicate n 0 ∧
        ∀ r, r ≠ mRegT6 → s'.regs r = s.regs r)
      (fun _ => 1 + (maxMem + 1) * 4) := by
    intro p0 o0 s0 b0 rf0 hr0 hl0 hp0 hi0 ⟨hw0, ht4_0, hmem0, hmm0⟩ hc0
    let Inv : WordState 16 → Prop := fun s =>
      s.width = s0.width ∧ 1 ≤ s.width ∧ s.dataHead = s0.dataHead ∧
      s.witHead = s0.witHead ∧ s.regs mRegT6 ≤ n ∧
      s.mem = ms1.mem ++ List.replicate (n - s.regs mRegT6) 0 ∧
      s.mem.length + s.regs mRegT6 + 2 ≤ maxMem ∧
      ∀ r, r ≠ mRegT6 → s.regs r = s0.regs r
    have hWhile := blockOk_whileRegNz (condBlk := ([] : List (WordInstr 16)))
      (bodyBlk := seqProg [.allocWord 1] [.dec mRegT6 1 1]) (rCond := mRegT6)
      (Inv := Inv) (BodyPre := fun s => Inv s ∧ s.regs mRegT6 ≠ 0)
      (CondPost := fun s s' => s' = { s with pc := s'.pc })
      (Post := fun s => Inv s ∧ s.regs mRegT6 = 0)
      (Var := fun s => s.regs mRegT6) 0 2
      (fun _ h => h.2.1) (fun _ _ h hc => by rw [hc]; exact h.2.1)
      (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2⟩, hnz⟩)
      (fun _ _ ⟨h, hz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2⟩, hz⟩)
      (fun _ _ => rfl) (fun _ _ => le_refl _)
      (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_nop)
      (blockOk_mono (fun _ h => h) (fun s s' ⟨hiS, hnz⟩ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ ⟨hiS, _⟩ => ⟨hiS.2.1, by have := hiS.2.2.2.2.2.2.1; omega⟩)
            (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_allocWord (dataBits := dataBits) (M := M) (witBits := witBits)
              (wLen := wLen) (maxW := maxW) (maxMem := maxMem)))
          (blockOk_dec mRegT6 (dataBits := dataBits) (M := M) (witBits := witBits)
            (wLen := wLen) (maxW := maxW) (maxMem := maxMem))
          (fun _ s1 ⟨hiS, hnz⟩ hs1 => by rw [hs1]; exact ⟨hiS.2.1, Nat.pos_of_ne_zero hnz⟩)
          (fun _ _ => by decide) (fun _ _ _ _ => by decide)))
      (fun _ _ h hc hz => by
        rw [hc] at hz ⊢
        exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩, hz⟩)
      (fun _ _ h hc hnz => by
        rw [hc] at hnz ⊢
        exact ⟨⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
          hnz⟩, le_refl _⟩)
      (fun _ ⟨_, hnz⟩ => Nat.pos_of_ne_zero hnz)
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
    · let PreCopy : WordState 16 → Prop := fun s =>
        s.width = s0.width ∧ 1 ≤ s.width ∧ s.dataHead = s0.dataHead ∧
        s.witHead = s0.witHead ∧ s.regs mRegT4 = n ∧ s.mem = ms1.mem ∧
        s.mem.length + n + 2 ≤ maxMem ∧ ∀ r, r ≠ mRegT6 → s.regs r = s0.regs r
      have hSeq := blockOk_seq (B1 := fun _ => 1) (B2 := fun s => (s.regs mRegT6 + 1) * 4)
        (Bseq := fun _ => 1 + (maxMem + 1) * 4)
        (blockOk_mono (Pre' := PreCopy) (fun _ h => h.2.1) (fun _ _ _ h => h)
          (fun _ _ => le_refl _) (blockOk_copy mRegT6 mRegT4))
        hWhile
        (fun s s1 hiS hs1 => by
          rw [hs1]
          have ht6 : (Function.update s.regs mRegT6 (s.regs mRegT4)) mRegT6 = n := by
            simp [hiS.2.2.2.2.1]
          refine ⟨hiS.1, hiS.2.1, hiS.2.2.1, hiS.2.2.2.1, by dsimp only; rw [ht6],
            by dsimp only; rw [ht6, Nat.sub_self, List.replicate_zero, List.append_nil]
               exact hiS.2.2.2.2.2.1,
            by dsimp only; rw [ht6]; exact hiS.2.2.2.2.2.2.1, fun r hr => ?_⟩
          dsimp only; rw [Function.update_of_ne hr]; exact hiS.2.2.2.2.2.2.2 r hr)
        (fun _ _ => by omega)
        (fun s s1 hiS hs1 => by
          have h1 : s1.regs mRegT6 ≤ maxMem := by
            rw [hs1]; simp only [Function.update_self]; rw [hiS.2.2.2.2.1]; omega
          have h2 := Nat.mul_le_mul_right 4 (Nat.add_le_add_right h1 1)
          omega)
      refine hSeq p0 o0 s0 b0 rf0 hr0 hl0 hp0 hi0
        ⟨rfl, hw0, rfl, rfl, ht4_0, hmem0, hmm0, fun _ _ => rfl⟩
        (fun st' hpc' hinv' ⟨_, _, ⟨w', _, dh', wh', _, mem', _, pres'⟩, hz'⟩ => ?_)
      rw [hz', Nat.sub_zero] at mem'
      exact hc0 st' hpc' hinv' ⟨w', dh', wh', mem', pres'⟩
    · rcases hiS with ⟨hw, hw1, hdh, hwh, hle, hmem, hmmS, hpres⟩
      rw [hs', hs1]; dsimp only
      have hk : n - (s.regs mRegT6 - 1) = (n - s.regs mRegT6) + 1 := by omega
      refine ⟨⟨hw, hw1, hdh, hwh, Nat.le_trans (Nat.sub_le _ _) hle, ?_, ?_, fun r hr => ?_⟩,
        by simp [Function.update_self]; omega⟩
      · dsimp only
        rw [Function.update_self, hk, List.replicate_succ', ← List.append_assoc, ← hmem]
      · simp only [Function.update_self, List.length_append, List.length_singleton]
        omega
      · dsimp only; rw [Function.update_of_ne hr]; exact hpres r hr
  have hUpdateLen : BlockOk
      (seqProg [.add mRegT6 mRegT5 mRegT4 1]
        (seqProg [.copy mRegT1 mRegM 1] [.memStore mRegT1 mRegT6 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT5 + s.regs mRegT4 < 2 ^ s.width ∧
        s.regs mRegM < s.mem.length)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem.set (s.regs mRegM) (s.regs mRegT5 + s.regs mRegT4) ∧
        ∀ r, r ≠ mRegT1 → r ≠ mRegT6 → s'.regs r = s.regs r)
      (fun _ => 3) := by
    have h2 : BlockOk (seqProg [.copy mRegT1 mRegM 1] [.memStore mRegT1 mRegT6 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegM < s.mem.length)
        (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
          s'.mem = s.mem.set (s.regs mRegM) (s.regs mRegT6) ∧
          ∀ r, r ≠ mRegT1 → s'.regs r = s.regs r)
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_copy mRegT1 mRegM))
          (blockOk_memStore mRegT1 mRegT6 (by decide))
          (fun _ s1 ⟨hw, hlt⟩ hs1 => by rw [hs1]; simp [hw, hlt])
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs', hs1]; dsimp only
      refine ⟨rfl, rfl, rfl, ?_, fun r hr => ?_⟩
      · rw [Function.update_self, Function.update_of_ne (by decide : mRegT6 ≠ mRegT1)]
      · rw [Function.update_of_ne hr, Function.update_of_ne hr]
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_add mRegT6 mRegT5 mRegT4))
        h2
        (fun _ s1 ⟨hw, _, hlt⟩ hs1 => by
          rw [hs1]; dsimp only
          exact ⟨hw, by
            rw [Function.update_of_ne (by decide : mRegM ≠ mRegT6)]; exact hlt⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs' with ⟨w2, dh2, wh2, m2, pres2⟩
    rw [hs1] at w2 dh2 wh2 m2 pres2
    refine ⟨w2, dh2, wh2, ?_, fun r hr1 hr6 => ?_⟩
    · rw [m2]; dsimp only
      rw [Function.update_of_ne (by decide : mRegM ≠ mRegT6), Function.update_self]
    · rw [pres2 r hr1]; dsimp only; rw [Function.update_of_ne hr6]
  have hPush := blockOk_pushCons mRegSP mRegT5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  have hPushInc : BlockOk (seqProg (pushConsProg mRegSP mRegT5) [.inc mRegPC 1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = W0 ∧ 1 ≤ s.width ∧ s.regs mRegM = M ∧ M < s.mem.length ∧
        s.mem[M]? = some s.mem.length ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ s.width ∧
        s.regs mRegPC + 1 < 2 ^ s.width ∧ s.regs mRegT5 = ptr ∧
        s.regs mRegSP = ms1.sp ∧ s.regs mRegWLen = wLen ∧ s.regs mRegRun = 1 ∧
        s.regs mRegPC = ms.pc ∧ s.regs mRegCSP = ms1.csp ∧
        s.regs mRegWitBase = M + 2 + 2 * code.length ∧ s.dataHead = 1 ∧ s.witHead = wLen + 1 ∧
        s.mem = (ms1.mem ++ List.replicate n 0).set M (ms1.mem.length + n))
      (fun _ s' => MiniVMInv M wLen W0 witBits code ms3 s' ∧ s'.regs mRegRun = 1)
      (fun _ => 16) := by
    intro p5 o5 s5 b5 rf5 hr5 hl5 hp5 hi5
      ⟨hwEq5, hw5, hm5, hltM5, hslot5, hmm5, hmW5, hpcW5, ht5, hsp5, hwl5, hrun5, hpc5, hcsp5,
        hwb5, hdh5, hwh5, hmem5⟩ hc5
    have hSeq := blockOk_seq (B1 := fun _ => 15) (B2 := fun _ => 1) (Bseq := fun _ => 16)
      (blockOk_mono
        (Pre' := fun s => 1 ≤ s.width ∧ s.regs mRegM < s.mem.length ∧
          s.mem[s.regs mRegM]? = some s.mem.length ∧ s.mem.length + 2 ≤ maxMem ∧
          s.mem.length + 2 < 2 ^ s.width ∧ s.regs mRegPC + 1 < 2 ^ s.width)
        (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hPush)
      (blockOk_inc mRegPC)
      (fun _ s1 ⟨hw, _, _, _, _, hpcS⟩ ⟨w1, _, _, _, _, pres1⟩ =>
        ⟨w1 ▸ hw, by
          rw [w1, pres1 mRegPC (by decide) (by decide) (by decide) (by decide)]
          exact hpcS⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide)
    refine hSeq p5 o5 s5 b5 rf5 hr5 hl5 hp5 hi5
      ⟨hw5, hm5 ▸ hltM5, hm5 ▸ hslot5, hmm5, hmW5, hpcW5⟩
      (fun st' hpc' hinv' ⟨s1, ⟨w1, dh1, wh1, m1, sp1, pres1⟩, hs'⟩ => ?_)
    have hpers : ∀ r, r ≠ mRegPC → r ≠ mRegSP → r ≠ mRegT1 → r ≠ mRegT2 → r ≠ mRegT3 →
        st'.regs r = s5.regs r := by
      intro r hr0 hr1 hr2 hr3 hr4; rw [hs']; dsimp only
      rw [Function.update_of_ne hr0, pres1 r hr1 hr2 hr3 hr4]
    have hmLen5 : s5.mem.length = ms1.mem.length + n := by
      rw [hmem5, List.length_set, List.length_append, List.length_replicate]
    have hlt1 : M < (ms1.mem ++ List.replicate n 0).length := by
      simp only [List.length_append, List.length_replicate]
      have := hvm.memInv.lenGe; omega
    have hmem' : st'.mem = ms3.mem := by
      rw [hs']; dsimp only
      rw [m1, ht5, hsp5, hm5, hmLen5, hmem5]
      simpa [ms3, ms2, miniPush, ptr, List.length_append, List.length_replicate,
        Nat.add_assoc, List.append_assoc] using
        list_set_append_set_same (ms1.mem ++ List.replicate n 0) [ptr, ms1.sp] M
          (ms1.mem.length + n) (ms1.mem.length + n + 2) hlt1
    have hminv' : MiniMemInv M wLen witBits code ms3.mem := by
      have h0 := miniMemInv_alloc_push (n := n) (extra := [ptr, ms1.sp]) hvm.memInv
      have heq : ((ms1.mem ++ List.replicate n 0) ++ [ptr, ms1.sp]).set M
          (ms1.mem.length + n + 2) = ms3.mem := by
        simp [ms3, ms2, miniPush, ptr, List.length_append, List.length_replicate,
          List.append_assoc, Nat.add_assoc]
      exact heq ▸ h0
    refine hc5 st' hpc' hinv' ⟨⟨by rw [hs']; exact w1.trans hwEq5, hvm.wPos,
      by rw [hs']; exact dh1.trans hdh5, by rw [hs']; exact wh1.trans hwh5,
      (hpers mRegM (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm5,
      (hpers mRegWLen (by decide) (by decide) (by decide) (by decide) (by decide)).trans hwl5,
      by rw [hs']; simp [Function.update_self,
        pres1 mRegPC (by decide) (by decide) (by decide) (by decide), hpc5]; rfl,
      by rw [hs']; dsimp only; rw [Function.update_of_ne (by decide), sp1, hmLen5]
         simp [ms3, ms2, miniPush],
      (hpers mRegCSP (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcsp5,
      (hpers mRegWitBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans hwb5,
      hmem', hminv'⟩,
      (hpers mRegRun (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrun5⟩
  have hStep45 := blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 3) (B2 := fun _ => 16) (Bseq := fun _ => 19)
    (blockOk_mono
      (Pre' := fun s => s.width = W0 ∧ 1 ≤ s.width ∧ s.regs mRegM = M ∧ M < s.mem.length ∧
        s.mem.length = ms1.mem.length + n ∧ s.mem.length + 2 ≤ maxMem ∧
        s.mem.length + 2 < 2 ^ s.width ∧ s.regs mRegPC + 1 < 2 ^ s.width ∧
        s.regs mRegT4 = n ∧ s.regs mRegT5 = ptr ∧
        s.regs mRegSP = ms1.sp ∧ s.regs mRegWLen = wLen ∧ s.regs mRegRun = 1 ∧
        s.regs mRegPC = ms.pc ∧ s.regs mRegCSP = ms1.csp ∧
        s.regs mRegWitBase = M + 2 + 2 * code.length ∧ s.dataHead = 1 ∧ s.witHead = wLen + 1 ∧
        s.mem = ms1.mem ++ List.replicate n 0)
      (fun s ⟨_, hw, hm, hltM, _, _, hmW, _, ht4, ht5, _⟩ =>
        ⟨hw, by rw [ht5, ht4]; exact lt_of_le_of_lt (by omega) hmW, hm ▸ hltM⟩)
      (fun _ _ _ h => h) (fun _ _ => le_refl _) hUpdateLen)
    hPushInc
    (fun s s1 ⟨hwEq, hw, hm, hltM, hlen, hmm1, hmW1, hpcW1, ht4, ht5, hsp, hwl, hrun1, hpc1,
        hcsp, hwb, hdh, hwh, hmem⟩ ⟨w1, dh1, wh1, m1, pres1⟩ => by
      have hmLen1 : s1.mem.length = ms1.mem.length + n := by
        rw [m1, List.length_set, hlen]
      have hmS : s1.regs mRegM = M := (pres1 mRegM (by decide) (by decide)).trans hm
      refine ⟨w1.trans hwEq, w1 ▸ hw, hmS, by rw [m1, List.length_set]; exact hltM, ?_,
        by rw [m1, List.length_set]; exact hmm1,
        by rw [w1, m1, List.length_set]; exact hmW1,
        w1 ▸ (pres1 mRegPC (by decide) (by decide)).symm ▸ hpcW1,
        (pres1 mRegT5 (by decide) (by decide)).trans ht5,
        (pres1 mRegSP (by decide) (by decide)).trans hsp,
        (pres1 mRegWLen (by decide) (by decide)).trans hwl,
        (pres1 mRegRun (by decide) (by decide)).trans hrun1,
        (pres1 mRegPC (by decide) (by decide)).trans hpc1,
        (pres1 mRegCSP (by decide) (by decide)).trans hcsp,
        (pres1 mRegWitBase (by decide) (by decide)).trans hwb,
        dh1.trans hdh, wh1.trans hwh, ?_⟩
      · rw [m1, hm, ht5, ht4, List.length_set, hlen, List.getElem?_set_self hltM]
      · rw [m1, hm, ht5, ht4, hmem])
    (fun _ _ => by decide) (fun _ _ _ _ => by decide))
  have hStep345 := blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 1 + (maxMem + 1) * 4) (B2 := fun _ => 19)
    (Bseq := fun _ => 20 + (maxMem + 1) * 4)
    (blockOk_mono
      (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ s.regs mRegT4 = n ∧ s.regs mRegT5 = ptr ∧
        s.mem.length + n + 2 ≤ maxMem ∧ maxMem < 2 ^ W0)
      (fun s ⟨hvm', _, _, ht4, _, hmm', _⟩ =>
        ⟨hvm'.wEq ▸ hvm'.wPos, ht4, hvm'.memEq, hvm'.memEq ▸ hmm'⟩)
      (fun _ _ _ h => h) (fun _ _ => le_refl _) hLoop)
    hStep45
    (fun s s1 ⟨hvm', hrun', hpc', ht4, ht5, hmm', hmW'⟩ ⟨w1, dh1, wh1, m1, pres1⟩ => by
      have hmLen1 : s1.mem.length = ms1.mem.length + n := by
        rw [m1, List.length_append, List.length_replicate]
      have hmeq : s.mem.length = ms1.mem.length := by rw [hvm'.memEq]
      refine ⟨w1.trans hvm'.wEq, w1 ▸ hvm'.wEq ▸ hvm'.wPos,
        (pres1 mRegM (by decide)).trans hvm'.mEq,
        by rw [hmLen1]; have := hvm'.memInv.lenGe; omega, hmLen1, by omega,
        by rw [w1, hvm'.wEq, hmLen1]; omega,
        by rw [w1, pres1 mRegPC (by decide), hvm'.pcEq, hvm'.wEq]; exact hpc',
        (pres1 mRegT4 (by decide)).trans ht4, (pres1 mRegT5 (by decide)).trans ht5,
        (pres1 mRegSP (by decide)).trans hvm'.spEq,
        (pres1 mRegWLen (by decide)).trans hvm'.wlEq,
        (pres1 mRegRun (by decide)).trans hrun',
        (pres1 mRegPC (by decide)).trans hvm'.pcEq,
        (pres1 mRegCSP (by decide)).trans hvm'.cspEq,
        (pres1 mRegWitBase (by decide)).trans hvm'.wbEq,
        dh1.trans hvm'.dhEq, wh1.trans hvm'.whEq, m1⟩)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega))
  have hStep2345 := blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 20 + (maxMem + 1) * 4)
    (Bseq := fun _ => 22 + (maxMem + 1) * 4)
    (blockOk_mono
      (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms1 s ∧ s.regs mRegRun = 1 ∧
        ms.pc + 1 < 2 ^ W0 ∧ s.regs mRegT4 = n ∧
        s.mem.length + n + 2 ≤ maxMem ∧ maxMem < 2 ^ W0)
      (fun s ⟨hvm', _⟩ => by
        have hltM : s.regs mRegM < s.mem.length := by
          rw [hvm'.mEq, hvm'.memEq]; have := hvm'.memInv.lenGe; omega
        have hslot : s.mem[s.regs mRegM]? = some s.mem.length := by
          rw [hvm'.mEq, hvm'.memEq, List.getElem?_eq_getElem (by have := hvm'.memInv.lenGe; omega),
            hvm'.memInv.memLenSlot]
        exact ⟨hvm'.wEq ▸ hvm'.wPos, hltM, hslot⟩)
      (fun _ _ _ h => h) (fun _ _ => le_refl _) hReadPtr)
    hStep345
    (fun s s1 ⟨hvm', hrun', hpc', ht4, hmm', hmW'⟩ ⟨w1, dh1, wh1, m1, t5_1, pres1⟩ =>
      ⟨⟨w1.trans hvm'.wEq, hvm'.wPos, dh1.trans hvm'.dhEq, wh1.trans hvm'.whEq,
        (pres1 mRegM (by decide) (by decide)).trans hvm'.mEq,
        (pres1 mRegWLen (by decide) (by decide)).trans hvm'.wlEq,
        (pres1 mRegPC (by decide) (by decide)).trans hvm'.pcEq,
        (pres1 mRegSP (by decide) (by decide)).trans hvm'.spEq,
        (pres1 mRegCSP (by decide) (by decide)).trans hvm'.cspEq,
        (pres1 mRegWitBase (by decide) (by decide)).trans hvm'.wbEq,
        m1.trans hvm'.memEq, hvm'.memInv⟩,
        (pres1 mRegRun (by decide) (by decide)).trans hrun', hpc',
        (pres1 mRegT4 (by decide) (by decide)).trans ht4,
        by rw [t5_1, hvm'.memEq], m1 ▸ hmm', hmW'⟩)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega))
  have hAll := blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 5) (B2 := fun _ => 22 + (maxMem + 1) * 4)
      (Bseq := fun _ => 27 + (maxMem + 1) * 4)
      (blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
          ms.pc + 1 < 2 ^ W0 ∧ ms.sp + 1 < ms.mem.length ∧
          ms.mem.length + n + 2 ≤ maxMem ∧ maxMem < 2 ^ W0)
        (fun _ ⟨hvm', _, _, hsp', _, _⟩ => ⟨hvm', hsp', hmW0⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hPop)
      hStep2345
      (fun _ s1 ⟨_, hrun', hpc', _, hmm', hmW'⟩ ⟨hvm1, ht4, pres1⟩ =>
        ⟨hvm1, (pres1 mRegRun (by decide) (by decide) (by decide)).trans hrun',
         hpc', ht4, by rw [hvm1.memEq]; simpa [ms1, miniPop] using hmm', hmW'⟩)
      (fun _ _ => by omega) (fun _ _ _ _ => by omega))
  exact hAll prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, hpcW, hsp, hmm, hmW⟩ hcont

private theorem walkStackPtr_zero (mem : List ℕ) (k : ℕ) :
    walkStackPtr mem 0 k = 0 := by
  cases k <;> simp [walkStackPtr]

private theorem walkStackPtr_add (mem : List ℕ) (p a b : ℕ) :
    walkStackPtr mem (walkStackPtr mem p a) b = walkStackPtr mem p (a + b) := by
  induction a generalizing p with
  | zero => simp [walkStackPtr]
  | succ a ih =>
    by_cases hp : p = 0
    · subst hp; simp [walkStackPtr_zero]
    · simp only [walkStackPtr, hp, ↓reduceIte, Nat.succ_add]
      exact ih (mem.getD (p + 1) 0)

private theorem blockOk_pairNzCond (r1 r2 tFlag : Fin 16)
    (h1F : r1 ≠ tFlag) (h2F : r2 ≠ tFlag)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (shrFastCondProg r1 r2 tFlag) dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs tFlag
          (if s.regs r1 ≠ 0 ∧ s.regs r2 ≠ 0 then 1 else 0) })
      (fun _ => 8) := by
  have hThen : BlockOk (ifRegNzProg r2 [.inc tFlag 1 1] [])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs tFlag = 0 ∧ s.regs r1 ≠ 0)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs tFlag (if s.regs r2 ≠ 0 then 1 else 0) })
      (fun _ => 4) := by
    refine blockOk_ifRegNz
      (Pre := fun s => 1 ≤ s.width ∧ s.regs tFlag = 0 ∧ s.regs r1 ≠ 0)
      (Post := fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs tFlag (if s.regs r2 ≠ 0 then 1 else 0) })
      (BThen := fun _ => 1) (BElse := fun _ => 0) (BIf := fun _ => 4)
      (fun _ h => h.1) (fun _ _ h hs' => by rw [hs']; exact h.1)
      (fun _ _ h => h) (fun _ _ _ _ h => by rw [h])
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (blockOk_mono
        (Pre' := fun s => (1 ≤ s.width ∧ s.regs tFlag = 0 ∧ s.regs r1 ≠ 0) ∧ s.regs r2 ≠ 0)
        (fun _ ⟨⟨hw, h0, _⟩, _⟩ =>
          ⟨hw, by rw [h0]; exact lt_of_le_of_lt hw (Nat.lt_pow_self (by decide))⟩)
        (fun s s' ⟨⟨_, h0, _⟩, hnz⟩ hs' => by
          rw [hs']; simp only [hnz, ne_eq, not_false_eq_true, ↓reduceIte, h0, Nat.zero_add])
        (fun _ _ => le_refl _) (blockOk_inc tFlag))
      (blockOk_mono
        (Pre' := fun s => (1 ≤ s.width ∧ s.regs tFlag = 0 ∧ s.regs r1 ≠ 0) ∧ s.regs r2 = 0)
        (fun _ _ => trivial) (fun s s' ⟨⟨_, h0, _⟩, hz⟩ hs' => by
          rw [hs']; simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
          congr 1; funext r; by_cases hr : r = tFlag <;> simp [hr, h0])
        (fun _ _ => le_refl _) blockOk_nop)
      (fun _ _ _ => by decide) (fun _ _ _ => by decide)
  have hIfOuter : BlockOk (ifRegNzProg r1 (ifRegNzProg r2 [.inc tFlag 1 1] []) [])
      dataBits M witBits wLen maxW maxMem (fun s => 1 ≤ s.width ∧ s.regs tFlag = 0)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs tFlag
          (if s.regs r1 ≠ 0 ∧ s.regs r2 ≠ 0 then 1 else 0) })
      (fun _ => 6) :=
    blockOk_ifRegNz
      (Pre := fun s => 1 ≤ s.width ∧ s.regs tFlag = 0)
      (Post := fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs tFlag
          (if s.regs r1 ≠ 0 ∧ s.regs r2 ≠ 0 then 1 else 0) })
      (BThen := fun _ => 4) (BElse := fun _ => 0) (BIf := fun _ => 6)
      (fun _ h => h.1) (fun _ _ h hs' => by rw [hs']; exact h.1)
      (fun _ _ h => h) (fun _ _ _ _ h => by rw [h])
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (blockOk_mono (fun _ ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩)
        (fun _ _ ⟨_, hr1⟩ hpost => by rw [hpost]; simp [hr1])
        (fun _ _ => le_refl _) hThen)
      (blockOk_mono
        (Pre' := fun s => (1 ≤ s.width ∧ s.regs tFlag = 0) ∧ s.regs r1 = 0)
        (fun _ _ => trivial) (fun s s' ⟨⟨_, h0⟩, hz⟩ hs' => by
          rw [hs']; simp only [hz, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          congr 1; funext r; by_cases hr : r = tFlag <;> simp [hr, h0])
        (fun _ _ => le_refl _) blockOk_nop)
      (fun _ _ _ => by decide) (fun _ _ _ => by decide)
  refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
    (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 6) (Bseq := fun _ => 8)
      (blockOk_mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_zero tFlag))
      hIfOuter
      (fun _ s1 hw hs1 => by rw [hs1]; exact ⟨hw, by simp⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide))
  rw [hs', hs1]; simp [Function.update_of_ne h1F, Function.update_of_ne h2F]

/-- Value-loader for `MiniOp.pick`. -/
def pickLoadProg : List (WordInstr 16) :=
  seqProg (seqProg [.copy mRegT1 mRegSP 1] [.copy mRegT2 mRegImm 1])
    (seqProg
      (whileRegNzProg (shrFastCondProg mRegT1 mRegT2 mRegT3) mRegT3
        (seqProg [.inc mRegT1 1 1] (seqProg [.memLoad mRegT1 mRegT1 1] [.dec mRegT2 1 1])))
      (ifRegNzProg mRegT1 [.memLoad mRegT5 mRegT1 1] [.zero mRegT5 1]))

theorem blockOk_pickLoad (maxImm immVal : ℕ) {dataBits : ℕ → Bool} {M wLen W0 : ℕ}
    {witBits : ℕ → Bool} {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ}
    (hImm : immVal ≤ maxImm)
    (hSafe : (∀ j ≤ immVal, walkStackPtr ms.mem ms.sp j = 0 ∨
        walkStackPtr ms.mem ms.sp j + 1 < ms.mem.length) ∧
      (walkStackPtr ms.mem ms.sp immVal = 0 ∨ walkStackPtr ms.mem ms.sp immVal < ms.mem.length)) :
    BlockOk pickLoadProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        st.mem.length + 2 ≤ maxMem ∧ st.mem.length + 2 < 2 ^ W0 ∧ st.regs mRegImm = immVal)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
        st'.regs mRegT5 =
          (let p := walkStackPtr ms.mem ms.sp immVal; if p = 0 then 0 else ms.mem.getD p 0) ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
      (fun _ => 6 + (maxImm + 1) * 15) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hvm, hrun, hmm, hmW, himm⟩ hcont
  let cur := walkStackPtr ms.mem ms.sp immVal
  let Inv : WordState 16 → Prop := fun s =>
    1 ≤ s.width ∧ s.width = W0 ∧ s.dataHead = 1 ∧ s.witHead = wLen + 1 ∧ s.mem = ms.mem ∧
    s.regs mRegT2 ≤ immVal ∧
    s.regs mRegT1 = walkStackPtr ms.mem ms.sp (immVal - s.regs mRegT2) ∧
    (∀ r, r ≠ mRegT1 → r ≠ mRegT2 → r ≠ mRegT3 → s.regs r = st.regs r)
  have h12 : mRegT1 ≠ mRegT2 := by decide
  have h13 : mRegT1 ≠ mRegT3 := by decide
  have h23 : mRegT2 ≠ mRegT3 := by decide
  have hInit : BlockOk (seqProg [.copy mRegT1 mRegSP 1] [.copy mRegT2 mRegImm 1])
      dataBits M witBits wLen maxW maxMem (fun s => s = st)
      (fun _ s' => Inv s') (fun _ => 2) := by
    refine blockOk_mono (fun s hs => by subst hs; exact hvm.wEq ▸ hvm.wPos)
      (fun s s' hs ⟨s1, hs1, hs'⟩ => ?_) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_copy mRegT1 mRegSP) (blockOk_copy mRegT2 mRegImm)
        (fun _ s1 hw hs1 => by rw [hs1]; exact hw) (fun _ _ => by decide)
        (fun _ _ _ _ => by decide))
    subst hs; rw [hs', hs1]; dsimp only
    refine ⟨hvm.wEq ▸ hvm.wPos, hvm.wEq, hvm.dhEq, hvm.whEq, hvm.memEq, ?_, ?_,
      fun r hr1 hr2 _ => ?_⟩
    · simp only [Function.update_self, Function.update_of_ne (by decide : mRegImm ≠ mRegT1)]
      rw [himm]
    · simp only [Function.update_self, Function.update_of_ne h12,
        Function.update_of_ne (by decide : mRegImm ≠ mRegT1), himm, Nat.sub_self,
        walkStackPtr, hvm.spEq]
    · dsimp only; rw [Function.update_of_ne hr2, Function.update_of_ne hr1]
  have hBody : BlockOk (seqProg [.inc mRegT1 1 1]
        (seqProg [.memLoad mRegT1 mRegT1 1] [.dec mRegT2 1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs mRegT3 ≠ 0 ∧ s.regs mRegT1 ≠ 0 ∧ s.regs mRegT2 ≠ 0)
      (fun sc s' => Inv s' ∧ s'.regs mRegT2 < sc.regs mRegT2)
      (fun _ => 3) := by
    have hTail : BlockOk (seqProg [.memLoad mRegT1 mRegT1 1] [.dec mRegT2 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegT1 < s.mem.length ∧ 0 < s.regs mRegT2)
        (fun s s' => ∃ hlt : s.regs mRegT1 < s.mem.length, s' = { s with
          pc := s'.pc
          regs := Function.update (Function.update s.regs mRegT1 (s.mem[s.regs mRegT1]'hlt))
            mRegT2 (s.regs mRegT2 - 1) })
        (fun _ => 2) := by
      refine blockOk_mono (fun _ h => h) (fun s s' ⟨_, _, hpos⟩ ⟨s1, ⟨hlt, hs1⟩, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_memLoad mRegT1 mRegT1))
          (blockOk_dec mRegT2)
          (fun s s1 ⟨hw, _, hpos⟩ ⟨_, hs1⟩ => by
            rw [hs1]; dsimp only
            rw [Function.update_of_ne h12.symm, Function.update_of_ne h12.symm]
            exact ⟨hw, hpos⟩)
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      refine ⟨hlt, ?_⟩
      rw [hs', hs1]; dsimp only
      congr 1; funext r
      by_cases hr2 : r = mRegT2 <;> by_cases hr1 : r = mRegT1 <;> simp [hr2, hr1, h12.symm]
    intro p0 o0 s0 b0 rf0 hr0 hl0 hp0 hi0 ⟨hiS, _, ht1nz, ht2nz⟩ hc0
    have hLtMem : ∀ s, Inv s → s.regs mRegT1 ≠ 0 → s.regs mRegT1 + 1 < ms.mem.length := by
      intro s hs hnz
      rcases hSafe.1 (immVal - s.regs mRegT2) (Nat.sub_le _ _) with hz | hlt
      · exact absurd (hs.2.2.2.2.2.2.1.trans hz) hnz
      · rw [hs.2.2.2.2.2.2.1]; exact hlt
    have hlt1 : s0.regs mRegT1 + 1 < ms.mem.length := hLtMem s0 hiS ht1nz
    have hstMem : st.mem.length = ms.mem.length := by rw [hvm.memEq]
    have hmW0 : ms.mem.length < 2 ^ W0 := by omega
    have hSeq := blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
      (blockOk_mono
        (Pre' := fun s => Inv s ∧ s.regs mRegT3 ≠ 0 ∧ s.regs mRegT1 ≠ 0 ∧ s.regs mRegT2 ≠ 0)
        (fun s ⟨hiS', _, ht1nz', _⟩ => ⟨hiS'.1, by
          have := hLtMem s hiS' ht1nz'; rw [hiS'.2.1]; omega⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_inc mRegT1))
      hTail
      (fun s s1 ⟨hiS', _, ht1nz', ht2nz'⟩ hs1 => by
        rw [hs1]; dsimp only
        rw [Function.update_self, Function.update_of_ne h12.symm, hiS'.2.2.2.2.1]
        exact ⟨hiS'.1, hiS'.2.2.2.2.1 ▸ hLtMem s hiS' ht1nz', Nat.pos_of_ne_zero ht2nz'⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide)
    refine hSeq p0 o0 s0 b0 rf0 hr0 hl0 hp0 hi0 ⟨hiS, ‹_›, ht1nz, ht2nz⟩
      (fun st' hpc' hinv' ⟨s1, hs1, ⟨hlt', hs'⟩⟩ => ?_)
    have hs1_t1 : s1.regs mRegT1 = s0.regs mRegT1 + 1 := by
      rw [hs1]; simp [Function.update_self]
    have hval : s1.mem[s1.regs mRegT1]'hlt' = ms.mem[s0.regs mRegT1 + 1]'hlt1 := by
      have h1m : s1.mem = ms.mem := by rw [hs1]; exact hiS.2.2.2.2.1
      simp only [h1m, hs1_t1]
    have hstep : ms.mem[s0.regs mRegT1 + 1]'hlt1 =
        walkStackPtr ms.mem ms.sp (immVal - (s0.regs mRegT2 - 1)) := by
      have hk : immVal - (s0.regs mRegT2 - 1) = (immVal - s0.regs mRegT2) + 1 := by
        have := hiS.2.2.2.2.2.1; omega
      rw [hk, ← walkStackPtr_add _ _ _ 1, ← hiS.2.2.2.2.2.2.1]
      simp only [walkStackPtr, ht1nz, ↓reduceIte, List.getD, List.getElem?_eq_getElem hlt1,
        Option.getD_some]
    have hw' : st'.width = s0.width := by rw [hs']; dsimp only; rw [hs1]
    have hdh' : st'.dataHead = s0.dataHead := by rw [hs']; dsimp only; rw [hs1]
    have hwh' : st'.witHead = s0.witHead := by rw [hs']; dsimp only; rw [hs1]
    have hmem' : st'.mem = s0.mem := by rw [hs']; dsimp only; rw [hs1]
    refine hc0 st' hpc' hinv' ⟨⟨hw' ▸ hiS.1, hw'.trans hiS.2.1, hdh'.trans hiS.2.2.1,
        hwh'.trans hiS.2.2.2.1, hmem'.trans hiS.2.2.2.2.1, ?_, ?_, fun r hr1 hr2 hr3 => ?_⟩, ?_⟩
    · rw [hs']; dsimp only; rw [Function.update_self, hs1]; dsimp only
      rw [Function.update_of_ne h12.symm]
      exact Nat.le_trans (Nat.sub_le _ _) hiS.2.2.2.2.2.1
    · rw [hs']; dsimp only
      rw [Function.update_of_ne h12, Function.update_self, hval, Function.update_self, hs1]
      dsimp only; rw [Function.update_of_ne h12.symm, hstep]
    · rw [hs']; dsimp only
      rw [Function.update_of_ne hr2, Function.update_of_ne hr1, hs1]; dsimp only
      rw [Function.update_of_ne hr1]
      exact hiS.2.2.2.2.2.2.2 r hr1 hr2 hr3
    · rw [hs']; dsimp only; rw [Function.update_self, hs1]; dsimp only
      rw [Function.update_of_ne h12.symm]
      exact Nat.sub_lt (Nat.pos_of_ne_zero ht2nz) Nat.one_pos
  have hWhile := blockOk_whileRegNz (condBlk := shrFastCondProg mRegT1 mRegT2 mRegT3)
    (bodyBlk := seqProg [.inc mRegT1 1 1]
      (seqProg [.memLoad mRegT1 mRegT1 1] [.dec mRegT2 1 1]))
    (rCond := mRegT3) (Inv := Inv)
    (BodyPre := fun s => Inv s ∧ s.regs mRegT3 ≠ 0 ∧ s.regs mRegT1 ≠ 0 ∧ s.regs mRegT2 ≠ 0)
    (CondPost := fun s s' => s' = { s with
      pc := s'.pc
      regs := Function.update s.regs mRegT3
        (if s.regs mRegT1 ≠ 0 ∧ s.regs mRegT2 ≠ 0 then 1 else 0) })
    (Post := fun s => Inv s ∧ (s.regs mRegT1 = 0 ∨ s.regs mRegT2 = 0))
    (Var := fun s => s.regs mRegT2) 8 3
    (fun _ h => h.1) (fun _ _ h hc => by rw [hc]; exact h.1)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    (fun _ _ ⟨h, h1, h2, h3⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, h1, h2, h3⟩)
    (fun _ _ ⟨h, hd⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, hd⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_pairNzCond mRegT1 mRegT2 mRegT3 h13 h23))
    hBody
    (fun s s1 hi hc hz => by
      rw [hc] at hz ⊢
      have hite : (if s.regs mRegT1 ≠ 0 ∧ s.regs mRegT2 ≠ 0 then 1 else 0) = 0 := by
        simpa [Function.update_self] using hz
      have hdone : s.regs mRegT1 = 0 ∨ s.regs mRegT2 = 0 := by
        by_contra hcon; push Not at hcon; simp [hcon] at hite
      refine ⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, ?_, ?_, fun r hr1 hr2 hr3 => ?_⟩,
        by simp only [Function.update_of_ne h13, Function.update_of_ne h23]; exact hdone⟩
      · simp only [Function.update_of_ne h23]; exact hi.2.2.2.2.2.1
      · simp only [Function.update_of_ne h13, Function.update_of_ne h23]; exact hi.2.2.2.2.2.2.1
      · simp [Function.update_of_ne hr3, hi.2.2.2.2.2.2.2 r hr1 hr2 hr3])
    (fun s s1 hi hc hnz => by
      rw [hc] at hnz ⊢
      have hite : (if s.regs mRegT1 ≠ 0 ∧ s.regs mRegT2 ≠ 0 then 1 else 0) ≠ 0 := by
        simpa [Function.update_self] using hnz
      have hboth : s.regs mRegT1 ≠ 0 ∧ s.regs mRegT2 ≠ 0 := by
        by_contra hcon; simp [hcon] at hite
      refine ⟨⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, ?_, ?_, fun r hr1 hr2 hr3 => ?_⟩,
          hnz, by simp [Function.update_of_ne h13, hboth.1],
          by simp [Function.update_of_ne h23, hboth.2]⟩, ?_⟩
      · simp only [Function.update_of_ne h23]; exact hi.2.2.2.2.2.1
      · simp only [Function.update_of_ne h13, Function.update_of_ne h23]; exact hi.2.2.2.2.2.2.1
      · simp [Function.update_of_ne hr3, hi.2.2.2.2.2.2.2 r hr1 hr2 hr3]
      · simp [Function.update_of_ne h23])
    (fun _ ⟨_, _, _, h2nz⟩ => Nat.pos_of_ne_zero h2nz)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hPostIf : BlockOk (ifRegNzProg mRegT1 [.memLoad mRegT5 mRegT1 1] [.zero mRegT5 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ (s.regs mRegT1 = 0 ∨ s.regs mRegT2 = 0))
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem ∧ s'.regs mRegT5 = (if cur = 0 then 0 else ms.mem.getD cur 0) ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → s'.regs r = st.regs r)
      (fun _ => 4) := by
    have ht1Eq : ∀ s, Inv s ∧ (s.regs mRegT1 = 0 ∨ s.regs mRegT2 = 0) →
        s.regs mRegT1 = cur := by
      intro s ⟨hi, hdone⟩
      rcases hdone with hz | hz
      · have h0 : cur = 0 := by
          have hk : immVal = (immVal - s.regs mRegT2) + s.regs mRegT2 := by
            have := hi.2.2.2.2.2.1; omega
          dsimp only [cur]
          rw [hk, ← walkStackPtr_add, ← hi.2.2.2.2.2.2.1, hz, walkStackPtr_zero]
        rw [hz, h0]
      · have := hi.2.2.2.2.2.2.1; rw [hz, Nat.sub_zero] at this; exact this
    refine blockOk_ifRegNz
      (Pre := fun s => Inv s ∧ (s.regs mRegT1 = 0 ∨ s.regs mRegT2 = 0))
      (Post := fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
        s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
        s'.regs mRegT5 = (if cur = 0 then 0 else ms.mem.getD cur 0) ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → s'.regs r = st.regs r)
      (BThen := fun _ => 1) (BElse := fun _ => 1) (BIf := fun _ => 4)
      (fun _ h => h.1.1) (fun _ _ h hpost => by rw [hpost.1]; exact h.1.1)
      (fun s p ⟨hi, hdone⟩ =>
        ⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1,
          hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2⟩, hdone⟩)
      (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (blockOk_mono
        (Pre' := fun s => (Inv s ∧ (s.regs mRegT1 = 0 ∨ s.regs mRegT2 = 0)) ∧
          s.regs mRegT1 ≠ 0)
        (fun s ⟨h, hnz⟩ => by
          have hcEq := ht1Eq s h
          rcases hSafe.2 with hc0 | hcLt
          · exact absurd (hcEq.trans hc0) hnz
          · exact ⟨h.1.1, by rw [hcEq, h.1.2.2.2.2.1]; exact hcLt⟩)
        (fun s s' ⟨h, hnz⟩ ⟨hlt, hs'⟩ => by
          have hcEq := ht1Eq s h
          have hcnz : cur ≠ 0 := by rw [← hcEq]; exact hnz
          have hmemEq : s.mem = ms.mem := h.1.2.2.2.2.1
          have hval : s.mem[s.regs mRegT1]'hlt = ms.mem.getD cur 0 := by
            have hlt' : cur < ms.mem.length := by rw [← hmemEq, ← hcEq]; exact hlt
            simp only [hmemEq, hcEq, List.getD, List.getElem?_eq_getElem hlt', Option.getD_some]
          rw [hs']; dsimp only
          refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hr => ?_⟩
          · simp only [Function.update_self, hval, hcnz, ↓reduceIte]
          · have hne1 : r ≠ mRegT1 ∧ r ≠ mRegT2 ∧ r ≠ mRegT3 ∧ r ≠ mRegT5 := by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [Function.update_of_ne hne1.2.2.2, Function.update_of_ne hne1.1]
            exact h.1.2.2.2.2.2.2.2 r hne1.1 hne1.2.1 hne1.2.2.1)
        (fun _ _ => le_refl _) (blockOk_memLoad mRegT5 mRegT1))
      (blockOk_mono
        (Pre' := fun s => (Inv s ∧ (s.regs mRegT1 = 0 ∨ s.regs mRegT2 = 0)) ∧
          s.regs mRegT1 = 0)
        (fun _ ⟨h, _⟩ => h.1.1)
        (fun s s' ⟨h, hz⟩ hs' => by
          have hcEq := ht1Eq s h
          have hcz : cur = 0 := by rw [← hcEq]; exact hz
          rw [hs']; dsimp only
          refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hr => ?_⟩
          · simp only [Function.update_self, hcz, ↓reduceIte]
          · have hne1 : r ≠ mRegT1 ∧ r ≠ mRegT2 ∧ r ≠ mRegT3 ∧ r ≠ mRegT5 := by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [Function.update_of_ne hne1.2.2.2]
            exact h.1.2.2.2.2.2.2.2 r hne1.1 hne1.2.1 hne1.2.2.1)
        (fun _ _ => le_refl _) (blockOk_zero mRegT5))
      (fun _ _ _ => by decide) (fun _ _ _ => by decide)
  have hTail := blockOk_seq
    (B1 := fun s => (s.regs mRegT2 + 1) * (8 + 3 + 2))
    (B2 := fun _ => 4)
    (Bseq := fun _ => 4 + (maxImm + 1) * 15)
    hWhile hPostIf (fun _ _ _ h => h) (fun _ _ => by omega)
    (fun s0 s1 hiS _ => by
      have h1 : s0.regs mRegT2 ≤ maxImm := le_trans hiS.2.2.2.2.2.1 hImm
      have h2 := Nat.mul_le_mul_right 13 (Nat.add_le_add_right h1 1)
      have h3 : (maxImm + 1) * 13 ≤ (maxImm + 1) * 15 := Nat.mul_le_mul_left _ (by decide)
      omega)
  have hFull := blockOk_seq (B1 := fun _ => 2)
    (B2 := fun _ => 4 + (maxImm + 1) * 15)
    (Bseq := fun _ => 6 + (maxImm + 1) * 15)
    hInit hTail (fun _ _ _ h => h) (fun _ _ => by omega) (fun _ _ _ _ => by omega)
  refine hFull prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨s1, _, s2, hs2, hw', hdh', hwh', hmem', ht5', hpres'⟩ => ?_)
  exact hcont st' hpc' hinv' ⟨hw'.trans (hs2.1.2.1.trans hvm.wEq.symm),
    hdh'.trans (hs2.1.2.2.1.trans hvm.dhEq.symm),
    hwh'.trans (hs2.1.2.2.2.1.trans hvm.whEq.symm),
    hmem'.trans (hs2.1.2.2.2.2.1.trans hvm.memEq.symm), ht5', hpres'⟩

/-- Inner word program for saturating subtraction `mRegT6 := mRegT4 - mRegT5`. -/
def subInnerProg : List (WordInstr 16) :=
  ifLtRegProg mRegT7 mRegT4 mRegT5 [.zero mRegT6 1] [.sub mRegT6 mRegT4 mRegT5 1 1]

theorem blockOk_subInner {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (a b : ℕ) :
    BlockOk subInnerProg dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs mRegT4 = a ∧ st.regs mRegT5 = b)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧ st'.regs mRegT6 = a - b ∧
        ∀ r, r ≠ mRegT6 → r ≠ mRegT7 → st'.regs r = st.regs r)
      (fun _ => 7) := by
  refine blockOk_ifLtRegExact (rCmp := mRegT7) (r1 := mRegT4) (r2 := mRegT5)
    (Pre := fun s => 1 ≤ s.width ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b)
    (Post := fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
      s'.witHead = s.witHead ∧ s'.mem = s.mem ∧ s'.regs mRegT6 = a - b ∧
      ∀ r, r ≠ mRegT6 → r ≠ mRegT7 → s'.regs r = s.regs r)
    (BThen := fun _ => 1) (BElse := fun _ => 1) (BIf := fun _ => 7)
    (by decide) (by decide)
    (fun _ h => h.1) (fun _ _ h hpost => by rw [hpost.1]; exact h.1)
    (fun _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
    (fun s _ ⟨hw, ha, hb⟩ =>
      ⟨hw, by simp [Function.update_of_ne (by decide : mRegT4 ≠ mRegT7), ha],
       by simp [Function.update_of_ne (by decide : mRegT5 ≠ mRegT7), hb]⟩)
    (fun _ _ _ _ ⟨w', dh', wh', m', t6', pres'⟩ =>
      ⟨w', dh', wh', m', t6', fun r hr6 hr7 => by
        simpa [Function.update_of_ne hr7] using pres' r hr6 hr7⟩)
    (blockOk_mono
      (Pre' := fun s => (1 ≤ s.width ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b) ∧
        s.regs mRegT4 < s.regs mRegT5 ∧ s.regs mRegT7 ≠ 0)
      (fun _ ⟨h, _⟩ => h.1)
      (fun s s' ⟨⟨_, ha, hb⟩, hlt, _⟩ hs' => by
        have hsub : a - b = 0 := by rw [← ha, ← hb]; omega
        rw [hs']; dsimp only
        refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hr6 _ => ?_⟩
        · simp [Function.update_self, hsub]
        · rw [Function.update_of_ne hr6])
      (fun _ _ => le_refl _)
      (blockOk_zero mRegT6 (dataBits := dataBits) (M := M) (witBits := witBits)
        (wLen := wLen) (maxW := maxW) (maxMem := maxMem)))
    (blockOk_mono
      (Pre' := fun s => (1 ≤ s.width ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b) ∧
        ¬ s.regs mRegT4 < s.regs mRegT5 ∧ s.regs mRegT7 = 0)
      (fun _ ⟨⟨hw, _⟩, hge, _⟩ => ⟨hw, by omega⟩)
      (fun s s' ⟨⟨_, ha, hb⟩, _⟩ hs' => by
        rw [hs']; dsimp only
        refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hr6 _ => ?_⟩
        · simp [Function.update_self, ha, hb]
        · rw [Function.update_of_ne hr6])
      (fun _ _ => le_refl _)
      (blockOk_sub mRegT6 mRegT4 mRegT5 (dataBits := dataBits) (M := M) (witBits := witBits)
        (wLen := wLen) (maxW := maxW) (maxMem := maxMem)))
    (fun _ _ _ => by decide) (fun _ _ _ => by decide)

/-- Inner word program for bitwise OR `(a ^^^ b) + (a &&& b)`. -/
def borInnerProg : List (WordInstr 16) :=
  seqProg [.bxor mRegT6 mRegT4 mRegT5 1]
    (seqProg [.band mRegT7 mRegT4 mRegT5 1] [.add mRegT6 mRegT6 mRegT7 1])

theorem blockOk_borInner {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (a b : ℕ) :
    BlockOk borInnerProg dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs mRegT4 = a ∧ st.regs mRegT5 = b ∧
        a < 2 ^ st.width ∧ b < 2 ^ st.width)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
        st'.regs mRegT6 = (a ^^^ b) + (a &&& b) ∧
        ∀ r, r ≠ mRegT6 → r ≠ mRegT7 → st'.regs r = st.regs r)
      (fun _ => 3) := by
  intro prog off st b0 remFuel hrel hlen hpc hinv ⟨hw, ha, hb, haW, hbW⟩ hcont
  have hTail : BlockOk (seqProg [.band mRegT7 mRegT4 mRegT5 1] [.add mRegT6 mRegT6 mRegT7 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b ∧
        s.regs mRegT6 = a ^^^ b ∧ a < 2 ^ s.width ∧ b < 2 ^ s.width)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem ∧ s'.regs mRegT6 = (a ^^^ b) + (a &&& b) ∧
        ∀ r, r ≠ mRegT6 → r ≠ mRegT7 → s'.regs r = s.regs r)
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h)
      (fun s s' ⟨_, ha', hb', ht6', haW', _⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_band mRegT7 mRegT4 mRegT5))
        (blockOk_add mRegT6 mRegT6 mRegT7)
        (fun s s1 ⟨hw', ha', hb', ht6', haW', hbW'⟩ hs1 => by
          rw [hs1]; dsimp only
          have hband : wordMask s.width (s.regs mRegT4 &&& s.regs mRegT5) = a &&& b := by
            rw [ha', hb']; exact Nat.mod_eq_of_lt (nat_and_lt_two_pow haW')
          rw [Function.update_self, Function.update_of_ne (by decide : mRegT6 ≠ mRegT7),
            ht6', hband]
          refine ⟨hw', ?_⟩
          rw [nat_xor_add_and]
          exact nat_or_lt_two_pow haW' hbW')
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]; dsimp only
    have hband : wordMask s.width (s.regs mRegT4 &&& s.regs mRegT5) = a &&& b := by
      rw [ha', hb']; exact Nat.mod_eq_of_lt (nat_and_lt_two_pow haW')
    refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hr6 hr7 => ?_⟩
    · simp only [Function.update_self, Function.update_of_ne (by decide : mRegT6 ≠ mRegT7),
        ht6', hband]
    · simp [Function.update_of_ne hr6, Function.update_of_ne hr7]
  have hFull := blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
    (blockOk_mono
      (Pre' := fun s => 1 ≤ s.width ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b ∧
        a < 2 ^ s.width ∧ b < 2 ^ s.width)
      (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_bxor mRegT6 mRegT4 mRegT5))
    hTail
    (fun s s1 ⟨hw', ha', hb', haW', hbW'⟩ hs1 => by
      rw [hs1]; dsimp only
      have hxor : wordMask s.width (s.regs mRegT4 ^^^ s.regs mRegT5) = a ^^^ b := by
        rw [ha', hb']; exact Nat.mod_eq_of_lt (nat_xor_lt_two_pow haW' hbW')
      refine ⟨hw', ?_, ?_, ?_, haW', hbW'⟩
      · rw [Function.update_of_ne (by decide : mRegT4 ≠ mRegT6)]; exact ha'
      · rw [Function.update_of_ne (by decide : mRegT5 ≠ mRegT6)]; exact hb'
      · rw [Function.update_self, hxor])
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  refine hFull prog off st b0 remFuel hrel hlen hpc hinv ⟨hw, ha, hb, haW, hbW⟩
    (fun st' hpc' hinv' ⟨s1, hs1, w', dh', wh', m', t6', pres'⟩ => ?_)
  refine hcont st' hpc' hinv' ⟨w'.trans (by rw [hs1]), dh'.trans (by rw [hs1]),
    wh'.trans (by rw [hs1]), m'.trans (by rw [hs1]), t6', fun r hr6 hr7 => ?_⟩
  rw [pres' r hr6 hr7, hs1]; dsimp only; rw [Function.update_of_ne hr6]

/-- Inner word program for equality test `mRegT6 := if a = b then 1 else 0`. -/
def eqInnerProg : List (WordInstr 16) :=
  seqProg (cmpLtToRegProg mRegT6 mRegT4 mRegT5)
    (seqProg (cmpLtToRegProg mRegT7 mRegT5 mRegT4)
      (seqProg [.add mRegT6 mRegT6 mRegT7 1]
        (ifRegNzProg mRegT6 [.zero mRegT6 1] [.inc mRegT6 1 1])))

theorem blockOk_eqInner {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (a b : ℕ) :
    BlockOk eqInnerProg dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs mRegT4 = a ∧ st.regs mRegT5 = b)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
        st'.regs mRegT6 = (if a = b then 1 else 0) ∧
        ∀ r, r ≠ mRegT6 → r ≠ mRegT7 → st'.regs r = st.regs r)
      (fun _ => 11) := by
  intro prog off st b0 remFuel hrel hlen hpc hinv ⟨hw, ha, hb⟩ hcont
  have hCmp12 : BlockOk
      (seqProg (cmpLtToRegProg mRegT6 mRegT4 mRegT5) (cmpLtToRegProg mRegT7 mRegT5 mRegT4))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update
          (Function.update s.regs mRegT6 (if a < b then 1 else 0))
          mRegT7 (if b < a then 1 else 0) })
      (fun _ => 6) := by
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨_, ha', hb'⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3) (B2 := fun _ => 3) (Bseq := fun _ => 6)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_cmpLtToReg mRegT6 mRegT4 mRegT5))
        (blockOk_cmpLtToReg mRegT7 mRegT5 mRegT4)
        (fun _ s1 ⟨hw', _⟩ hs1 => by rw [hs1]; exact hw')
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]
    simp only [Function.update_of_ne (by decide : mRegT5 ≠ mRegT6),
      Function.update_of_ne (by decide : mRegT4 ≠ mRegT6), ha', hb']
  have hTail : BlockOk
      (seqProg [.add mRegT6 mRegT6 mRegT7 1]
        (ifRegNzProg mRegT6 [.zero mRegT6 1] [.inc mRegT6 1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegT6 = (if a < b then 1 else 0) ∧
        s.regs mRegT7 = (if b < a then 1 else 0))
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs mRegT6 (if a = b then 1 else 0) })
      (fun _ => 5) := by
    have hIf : BlockOk (ifRegNzProg mRegT6 [.zero mRegT6 1] [.inc mRegT6 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs mRegT6 = (if a < b then 1 else 0) + (if b < a then 1 else 0))
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs mRegT6 (if a = b then 1 else 0) })
        (fun _ => 4) := by
      refine blockOk_ifRegNz
        (Pre := fun s => 1 ≤ s.width ∧
          s.regs mRegT6 = (if a < b then 1 else 0) + (if b < a then 1 else 0))
        (Post := fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs mRegT6 (if a = b then 1 else 0) })
        (BThen := fun _ => 1) (BElse := fun _ => 1) (BIf := fun _ => 4)
        (fun _ h => h.1) (fun _ _ h hs' => by rw [hs']; exact h.1)
        (fun _ _ h => h) (fun _ _ _ _ h => by rw [h]) (fun _ _ => le_refl _)
        (fun _ _ => le_refl _)
        (blockOk_mono
          (Pre' := fun s => (1 ≤ s.width ∧
            s.regs mRegT6 = (if a < b then 1 else 0) + (if b < a then 1 else 0)) ∧
            s.regs mRegT6 ≠ 0)
          (fun _ ⟨⟨hw', _⟩, _⟩ => hw')
          (fun s s' ⟨⟨_, h6⟩, hnz⟩ hs' => by
            have hne : a ≠ b := by
              intro h; subst h
              simp only [lt_self_iff_false, ↓reduceIte, Nat.add_zero] at h6
              exact hnz h6
            rw [hs']; simp [hne])
          (fun _ _ => le_refl _) (blockOk_zero mRegT6))
        (blockOk_mono
          (Pre' := fun s => (1 ≤ s.width ∧
            s.regs mRegT6 = (if a < b then 1 else 0) + (if b < a then 1 else 0)) ∧
            s.regs mRegT6 = 0)
          (fun _ ⟨⟨hw', _⟩, hz⟩ =>
            ⟨hw', by rw [hz]; exact lt_of_le_of_lt hw' (Nat.lt_pow_self (by decide))⟩)
          (fun s s' ⟨⟨_, h6⟩, hz⟩ hs' => by
            have heq : a = b := by
              rw [hz] at h6
              by_contra hne
              rcases Nat.lt_trichotomy a b with h1 | h1 | h1
              · simp [h1] at h6
                split_ifs at h6
                omega
              · exact hne h1
              · simp [h1] at h6
            rw [hs']; simp [heq, hz])
          (fun _ _ => le_refl _) (blockOk_inc mRegT6))
        (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 4) (Bseq := fun _ => 5)
        (blockOk_mono
          (Pre' := fun s => 1 ≤ s.width ∧ s.regs mRegT6 = (if a < b then 1 else 0) ∧
            s.regs mRegT7 = (if b < a then 1 else 0))
          (fun s ⟨hw', h6, h7⟩ => by
            have h1w : 1 < 2 ^ s.width := lt_of_le_of_lt hw' (Nat.lt_pow_self (by decide))
            exact ⟨hw', by rw [h6, h7]; split_ifs <;> omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_add mRegT6 mRegT6 mRegT7))
        hIf
        (fun _ s1 ⟨hw', h6, h7⟩ hs1 => by rw [hs1]; simp [hw', h6, h7])
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]; dsimp only
    congr 1; funext r
    by_cases hr : r = mRegT6
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  have hFull := blockOk_seq (B1 := fun _ => 6) (B2 := fun _ => 5) (Bseq := fun _ => 11)
    hCmp12 hTail
    (fun _ s1 ⟨hw', _, _⟩ hs1 => by
      rw [hs1]
      simp [hw', Function.update_of_ne (by decide : mRegT6 ≠ mRegT7)])
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  refine hFull prog off st b0 remFuel hrel hlen hpc hinv ⟨hw, ha, hb⟩
    (fun st' hpc' hinv' ⟨s1, hs1, hs'⟩ => ?_)
  refine hcont st' hpc' hinv' ?_
  rw [hs', hs1]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, by simp, fun r hr6 hr7 => ?_⟩
  simp [Function.update_of_ne hr6, Function.update_of_ne hr7]

/-- Inner word program for `witBit`: `mRegT5 := if mRegT4 < mRegWLen then mem[witBase + mRegT4]
else 0`. -/
def witBitInnerProg : List (WordInstr 16) :=
  ifLtRegProg mRegT1 mRegT4 mRegWLen
    (seqProg [.add mRegT2 mRegWitBase mRegT4 1] [.memLoad mRegT5 mRegT2 1])
    [.zero mRegT5 1]

theorem blockOk_witBitInner {dataBits : ℕ → Bool} {M wLen W0 : ℕ}
    {witBits : ℕ → Bool} {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ}
    (idx : ℕ) :
    BlockOk witBitInnerProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        st.mem.length + 2 ≤ maxMem ∧ st.mem.length + 2 < 2 ^ W0 ∧ st.regs mRegT4 = idx)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
        st'.regs mRegT5 =
          (if idx < wLen then ms.mem.getD (M + 2 + 2 * code.length + idx) 0 else 0) ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
      (fun _ => 9) := by
  have hThen : BlockOk
      (seqProg [.add mRegT2 mRegWitBase mRegT4 1] [.memLoad mRegT5 mRegT2 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => (MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
        s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧ s.regs mRegT4 = idx) ∧
        s.regs mRegT4 < s.regs mRegWLen ∧ s.regs mRegT1 ≠ 0)
      (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.mem = s.mem ∧
        s'.regs mRegT5 =
          (if idx < wLen then ms.mem.getD (M + 2 + 2 * code.length + idx) 0 else 0) ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
      (fun _ => 2) := by
    intro p0 o0 s0 b0 rf0 hr0 hl0 hp0 hi0 ⟨⟨hvm, hrun, hmm, hmW, ht4⟩, hlt, _⟩ hc0
    have hidxLt : M + 2 + 2 * code.length + idx < ms.mem.length := by
      have h1 : idx < wLen := by rw [← ht4, ← hvm.wlEq]; exact hlt
      have := hvm.memInv.lenGe; omega
    have hSeq := blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
      (blockOk_mono
        (Pre' := fun s => (MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
          s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧ s.regs mRegT4 = idx) ∧
          s.regs mRegT4 < s.regs mRegWLen ∧ s.regs mRegT1 ≠ 0)
        (fun s ⟨⟨hvm', _, _, hmW', ht4'⟩, hlt', _⟩ => ⟨hvm'.wEq ▸ hvm'.wPos, by
          have h1 : idx < wLen := by rw [← ht4', ← hvm'.wlEq]; exact hlt'
          have hlen := hvm'.memInv.lenGe
          have hmeq : s.mem.length = ms.mem.length := by rw [hvm'.memEq]
          rw [hvm'.wbEq, ht4', hvm'.wEq]; omega⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_add mRegT2 mRegWitBase mRegT4 (dataBits := dataBits) (M := M)
          (witBits := witBits) (wLen := wLen) (maxW := maxW) (maxMem := maxMem)))
      (blockOk_memLoad mRegT5 mRegT2 (dataBits := dataBits) (M := M) (witBits := witBits)
        (wLen := wLen) (maxW := maxW) (maxMem := maxMem))
      (fun s s1 ⟨⟨hvm', _, _, _, ht4'⟩, _⟩ hs1 => by
        rw [hs1]; dsimp only
        rw [Function.update_self, hvm'.wbEq, ht4', hvm'.memEq]
        exact ⟨hvm'.wEq ▸ hvm'.wPos, hidxLt⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide)
    refine hSeq p0 o0 s0 b0 rf0 hr0 hl0 hp0 hi0 ⟨⟨hvm, hrun, hmm, hmW, ht4⟩, hlt, ‹_›⟩
      (fun st' hpc' hinv' ⟨s1, hs1, ⟨hlt1, hs'⟩⟩ => ?_)
    have h1lt : idx < wLen := by rw [← ht4, ← hvm.wlEq]; exact hlt
    have hs1_r : s1.regs = Function.update s0.regs mRegT2 (M + 2 + 2 * code.length + idx) := by
      rw [hs1]; dsimp only; rw [hvm.wbEq, ht4]
    have hs1_m : s1.mem = ms.mem := by rw [hs1]; exact hvm.memEq
    have hval : s1.mem[s1.regs mRegT2]'hlt1 = ms.mem[M + 2 + 2 * code.length + idx]'hidxLt := by
      have hidx : s1.regs mRegT2 = M + 2 + 2 * code.length + idx := by
        rw [hs1_r, Function.update_self]
      simp only [hs1_m, hidx]
    refine hc0 st' hpc' hinv' ?_
    rw [hs']; dsimp only
    refine ⟨by rw [hs1], by rw [hs1], by rw [hs1], hs1_m.trans hvm.memEq.symm, ?_, fun r hr => ?_⟩
    · rw [Function.update_self, hval]
      simp only [h1lt, ↓reduceIte, List.getD, List.getElem?_eq_getElem hidxLt, Option.getD_some]
    · have hne : r ≠ mRegT2 ∧ r ≠ mRegT5 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [Function.update_of_ne hne.2, Function.update_of_ne hne.1, hs1_r,
        Function.update_of_ne hne.1]
  refine blockOk_ifLtRegExact (rCmp := mRegT1) (r1 := mRegT4) (r2 := mRegWLen)
    (Pre := fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
      st.mem.length + 2 ≤ maxMem ∧ st.mem.length + 2 < 2 ^ W0 ∧ st.regs mRegT4 = idx)
    (Post := fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
      st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
      st'.regs mRegT5 =
        (if idx < wLen then ms.mem.getD (M + 2 + 2 * code.length + idx) 0 else 0) ∧
      ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
        r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
    (BThen := fun _ => 2) (BElse := fun _ => 1) (BIf := fun _ => 9)
    (by decide) (by decide)
    (fun _ h => h.1.wEq ▸ h.1.wPos) (fun _ _ h hpost => by rw [hpost.1]; exact h.1.wEq ▸ h.1.wPos)
    (fun _ _ ⟨hvm, hrun, hmm, hmW, ht4⟩ =>
      ⟨⟨hvm.wEq, hvm.wPos, hvm.dhEq, hvm.whEq, hvm.mEq, hvm.wlEq, hvm.pcEq, hvm.spEq,
        hvm.cspEq, hvm.wbEq, hvm.memEq, hvm.memInv⟩, hrun, hmm, hmW, ht4⟩)
    (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
    (fun s _ ⟨hvm, hrun, hmm, hmW, ht4⟩ => by
      have h1m : mRegM ≠ mRegT1 := by decide
      have h1wl : mRegWLen ≠ mRegT1 := by decide
      have h1pc : mRegPC ≠ mRegT1 := by decide
      have h1sp : mRegSP ≠ mRegT1 := by decide
      have h1csp : mRegCSP ≠ mRegT1 := by decide
      have h1wb : mRegWitBase ≠ mRegT1 := by decide
      have h1run : mRegRun ≠ mRegT1 := by decide
      have h1t4 : mRegT4 ≠ mRegT1 := by decide
      exact ⟨⟨hvm.wEq, hvm.wPos, hvm.dhEq, hvm.whEq,
        by simp [Function.update_of_ne h1m, hvm.mEq],
        by simp [Function.update_of_ne h1wl, hvm.wlEq],
        by simp [Function.update_of_ne h1pc, hvm.pcEq],
        by simp [Function.update_of_ne h1sp, hvm.spEq],
        by simp [Function.update_of_ne h1csp, hvm.cspEq],
        by simp [Function.update_of_ne h1wb, hvm.wbEq],
        hvm.memEq, hvm.memInv⟩,
        by simp [Function.update_of_ne h1run, hrun], hmm, hmW,
        by simp [Function.update_of_ne h1t4, ht4]⟩)
    (fun _ _ _ _ ⟨w', dh', wh', m', t5', pres'⟩ =>
      ⟨w', dh', wh', m', t5', fun r hr => by
        have hr1 : r ≠ mRegT1 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simpa [Function.update_of_ne hr1] using pres' r hr⟩)
    hThen
    (blockOk_mono
      (Pre' := fun st => (MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        st.mem.length + 2 ≤ maxMem ∧ st.mem.length + 2 < 2 ^ W0 ∧ st.regs mRegT4 = idx) ∧
        ¬ st.regs mRegT4 < st.regs mRegWLen ∧ st.regs mRegT1 = 0)
      (fun _ ⟨⟨hvm, _⟩, _⟩ => hvm.wEq ▸ hvm.wPos)
      (fun s s' ⟨⟨hvm, _, _, _, ht4⟩, hge, _⟩ hs' => by
        have hnot : ¬ idx < wLen := by rw [← ht4, ← hvm.wlEq]; exact hge
        rw [hs']; dsimp only
        refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hr => ?_⟩
        · simp [Function.update_self, hnot]
        · have hne : r ≠ mRegT5 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [Function.update_of_ne hne])
      (fun _ _ => le_refl _) (blockOk_zero mRegT5))
    (fun _ _ _ => by decide) (fun _ _ _ => by decide)

/-- Inner word program for safe division `mRegT6 := if mRegT5 = 0 then 0 else mRegT4 / mRegT5`. -/
def divInnerProg : List (WordInstr 16) :=
  ifRegNzProg mRegT5
    (divModProg mRegT6 mRegT7 mRegT4 mRegT5 mRegT1 mRegT2 mRegT3 mRegOp)
    [.zero mRegT6 1]

theorem blockOk_divInner {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem W0 : ℕ} (a b : ℕ) :
    BlockOk divInnerProg dataBits M witBits wLen maxW maxMem
      (fun st => st.width = W0 ∧ 1 ≤ W0 ∧ st.regs mRegT4 = a ∧ st.regs mRegT5 = b)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
        st'.regs mRegT6 = (if b = 0 then 0 else a / b) ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
      (fun _ => 43 + (W0 + 1) * 24) := by
  have hDiv := blockOk_divMod mRegT6 mRegT7 mRegT4 mRegT5 mRegT1 mRegT2 mRegT3 mRegOp
    (by decide) (dataBits := dataBits) (M := M) (witBits := witBits)
    (wLen := wLen) (maxW := maxW) (maxMem := maxMem)
  refine blockOk_ifRegNz (rCond := mRegT5)
    (Pre := fun s => s.width = W0 ∧ 1 ≤ W0 ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b)
    (Post := fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
      s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
      s'.regs mRegT6 = (if b = 0 then 0 else a / b) ∧
      ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
        r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
    (BThen := fun s => 40 + (s.width + 1) * 24) (BElse := fun _ => 1)
    (BIf := fun _ => 43 + (W0 + 1) * 24)
    (fun _ h => h.1 ▸ h.2.1) (fun _ _ h hp => by rw [hp.1, h.1]; exact h.2.1)
    (fun _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
    (blockOk_mono
      (Pre' := fun s => (s.width = W0 ∧ 1 ≤ W0 ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b) ∧
        s.regs mRegT5 ≠ 0)
      (fun _ ⟨h, hnz⟩ => ⟨h.1 ▸ h.2.1, Nat.pos_of_ne_zero hnz⟩)
      (fun s s' ⟨⟨_, _, ha, hb⟩, hnz⟩ ⟨w', m', dh', wh', t6', _, pres'⟩ => by
        have hbnz : b ≠ 0 := by rw [← hb]; exact hnz
        refine ⟨w', dh', wh', m', ?_, fun r hr => pres' r ?_ ?_ ?_ ?_ ?_ ?_⟩
        · simp [t6', ha, hb, hbnz]
        all_goals rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun _ _ => le_refl _) hDiv)
    (blockOk_mono
      (Pre' := fun s => (s.width = W0 ∧ 1 ≤ W0 ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b) ∧
        s.regs mRegT5 = 0)
      (fun _ ⟨h, _⟩ => h.1 ▸ h.2.1)
      (fun s s' ⟨⟨_, _, _, hb⟩, hz⟩ hs' => by
        have hbz : b = 0 := by rw [← hb]; exact hz
        rw [hs']; dsimp only
        refine ⟨rfl, rfl, rfl, rfl, by simp [Function.update_self, hbz], fun r hr => ?_⟩
        have hne : r ≠ mRegT6 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [Function.update_of_ne hne])
      (fun _ _ => le_refl _) (blockOk_zero mRegT6))
    (fun _ h _ => by rw [h.1]; omega) (fun _ _ _ => by omega)

/-- Inner word program for safe modulo `mRegT6 := if mRegT5 = 0 then 0 else mRegT4 % mRegT5`. -/
def modInnerProg : List (WordInstr 16) :=
  ifRegNzProg mRegT5
    (divModProg mRegT7 mRegT6 mRegT4 mRegT5 mRegT1 mRegT2 mRegT3 mRegOp)
    [.zero mRegT6 1]

theorem blockOk_modInner {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem W0 : ℕ} (a b : ℕ) :
    BlockOk modInnerProg dataBits M witBits wLen maxW maxMem
      (fun st => st.width = W0 ∧ 1 ≤ W0 ∧ st.regs mRegT4 = a ∧ st.regs mRegT5 = b)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
        st'.regs mRegT6 = (if b = 0 then 0 else a % b) ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
      (fun _ => 43 + (W0 + 1) * 24) := by
  have hMod := blockOk_divMod mRegT7 mRegT6 mRegT4 mRegT5 mRegT1 mRegT2 mRegT3 mRegOp
    (by decide) (dataBits := dataBits) (M := M) (witBits := witBits)
    (wLen := wLen) (maxW := maxW) (maxMem := maxMem)
  refine blockOk_ifRegNz (rCond := mRegT5)
    (Pre := fun s => s.width = W0 ∧ 1 ≤ W0 ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b)
    (Post := fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
      s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
      s'.regs mRegT6 = (if b = 0 then 0 else a % b) ∧
      ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
        r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
    (BThen := fun s => 40 + (s.width + 1) * 24) (BElse := fun _ => 1)
    (BIf := fun _ => 43 + (W0 + 1) * 24)
    (fun _ h => h.1 ▸ h.2.1) (fun _ _ h hp => by rw [hp.1, h.1]; exact h.2.1)
    (fun _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
    (blockOk_mono
      (Pre' := fun s => (s.width = W0 ∧ 1 ≤ W0 ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b) ∧
        s.regs mRegT5 ≠ 0)
      (fun _ ⟨h, hnz⟩ => ⟨h.1 ▸ h.2.1, Nat.pos_of_ne_zero hnz⟩)
      (fun s s' ⟨⟨_, _, ha, hb⟩, hnz⟩ ⟨w', m', dh', wh', _, t6', pres'⟩ => by
        have hbnz : b ≠ 0 := by rw [← hb]; exact hnz
        refine ⟨w', dh', wh', m', ?_, fun r hr => pres' r ?_ ?_ ?_ ?_ ?_ ?_⟩
        · simp [t6', ha, hb, hbnz]
        all_goals rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun _ _ => le_refl _) hMod)
    (blockOk_mono
      (Pre' := fun s => (s.width = W0 ∧ 1 ≤ W0 ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b) ∧
        s.regs mRegT5 = 0)
      (fun _ ⟨h, _⟩ => h.1 ▸ h.2.1)
      (fun s s' ⟨⟨_, _, _, hb⟩, hz⟩ hs' => by
        have hbz : b = 0 := by rw [← hb]; exact hz
        rw [hs']; dsimp only
        refine ⟨rfl, rfl, rfl, rfl, by simp [Function.update_self, hbz], fun r hr => ?_⟩
        have hne : r ≠ mRegT6 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [Function.update_of_ne hne])
      (fun _ _ => le_refl _) (blockOk_zero mRegT6))
    (fun _ h _ => by rw [h.1]; omega) (fun _ _ _ => by omega)

/-- Inner word program for `shl` (`mRegT6 := mRegT4 <<< mRegT5`). -/
def shlInnerProg : List (WordInstr 16) :=
  ifRegNzProg mRegT4 (shlProg mRegT6 mRegT4 mRegT5 mRegT1) [.zero mRegT6 1]

theorem blockOk_shlInner {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem W0 : ℕ} (a b : ℕ) :
    BlockOk shlInnerProg dataBits M witBits wLen maxW maxMem
      (fun st => st.width = W0 ∧ 1 ≤ W0 ∧ st.regs mRegT4 = a ∧ st.regs mRegT5 = b ∧
        (a = 0 ∨ a <<< b < 2 ^ W0))
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧ st'.regs mRegT6 = a <<< b ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
      (fun _ => 6 + (W0 + 1) * 4) := by
  have hShl := blockOk_shl mRegT6 mRegT4 mRegT5 mRegT1 (by decide) (by decide)
    (dataBits := dataBits) (M := M) (witBits := witBits)
    (wLen := wLen) (maxW := maxW) (maxMem := maxMem)
  refine blockOk_ifRegNz (rCond := mRegT4)
    (Pre := fun s => s.width = W0 ∧ 1 ≤ W0 ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b ∧
      (a = 0 ∨ a <<< b < 2 ^ W0))
    (Post := fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
      s'.witHead = s.witHead ∧ s'.mem = s.mem ∧ s'.regs mRegT6 = a <<< b ∧
      ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
        r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
    (BThen := fun s => 3 + (s.regs mRegT5 + 1) * 4) (BElse := fun _ => 1)
    (BIf := fun _ => 6 + (W0 + 1) * 4)
    (fun _ h => h.1 ▸ h.2.1) (fun _ _ h hp => by rw [hp.1, h.1]; exact h.2.1)
    (fun _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
    (blockOk_mono
      (Pre' := fun s => (s.width = W0 ∧ 1 ≤ W0 ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b ∧
        (a = 0 ∨ a <<< b < 2 ^ W0)) ∧ s.regs mRegT4 ≠ 0)
      (fun _ ⟨h, _⟩ => h.1 ▸ h.2.1)
      (fun s s' ⟨⟨hw, _, ha, hb, hor⟩, hnz⟩ ⟨w', m', dh', wh', t6', pres'⟩ => by
        have hanz : a ≠ 0 := by rw [← ha]; exact hnz
        have hlt : a <<< b < 2 ^ W0 := hor.resolve_left hanz
        refine ⟨w', dh', wh', m', ?_, fun r hr => pres' r ?_ ?_⟩
        · rw [t6', ha, hb, hw, wordMask, Nat.mod_eq_of_lt hlt]
        all_goals rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun _ _ => le_refl _) hShl)
    (blockOk_mono
      (Pre' := fun s => (s.width = W0 ∧ 1 ≤ W0 ∧ s.regs mRegT4 = a ∧ s.regs mRegT5 = b ∧
        (a = 0 ∨ a <<< b < 2 ^ W0)) ∧ s.regs mRegT4 = 0)
      (fun _ ⟨h, _⟩ => h.1 ▸ h.2.1)
      (fun s s' ⟨⟨_, _, ha, _⟩, hz⟩ hs' => by
        have haz : a = 0 := by rw [← ha]; exact hz
        rw [hs']; dsimp only
        refine ⟨rfl, rfl, rfl, rfl, by simp [Function.update_self, haz], fun r hr => ?_⟩
        have hne : r ≠ mRegT6 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [Function.update_of_ne hne])
      (fun _ _ => le_refl _) (blockOk_zero mRegT6))
    (fun s ⟨_, _, ha, hb, hor⟩ hnz => by
      have hanz : a ≠ 0 := by rw [← ha]; exact hnz
      have hlt : a <<< b < 2 ^ W0 := hor.resolve_left hanz
      have hbLt : b < W0 := nat_shift_lt_width hanz hlt
      rw [hb]; nlinarith)
    (fun _ _ _ => by omega)

/-- Value-loader for `MiniOp.memLen`: reads `mem[M]`. -/
def memLenLoadProg : List (WordInstr 16) :=
  seqProg [.copy mRegT1 mRegM 1] [.memLoad mRegT5 mRegT1 1]

theorem blockOk_memLenLoad {dataBits : ℕ → Bool} {M wLen W0 : ℕ}
    {witBits : ℕ → Bool} {code : List MiniInstr} {ms : MiniState} {maxW maxMem : ℕ} :
    BlockOk memLenLoadProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        st.mem.length + 2 ≤ maxMem ∧ st.mem.length + 2 < 2 ^ W0)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧ st'.regs mRegT5 = ms.mem.length ∧
        ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
          r = mRegCSP ∨ r = mRegWitBase → st'.regs r = st.regs r)
      (fun _ => 2) := by
  intro prog off st b remFuel hrel hlen hpc hinv hPre hcont
  have hvm := hPre.1
  have hltM : M < ms.mem.length := by have := hvm.memInv.lenGe; omega
  have hSeq := blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
    (dataBits := dataBits) (M := M) (witBits := witBits)
    (wLen := wLen) (maxW := maxW) (maxMem := maxMem)
    (blockOk_mono
      (Pre' := fun s => MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
        s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0)
      (fun _ ⟨hvm', _⟩ => hvm'.wEq ▸ hvm'.wPos) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_copy mRegT1 mRegM))
    (blockOk_memLoad mRegT5 mRegT1)
    (fun s s1 ⟨hvm', _⟩ hs1 => by
      rw [hs1]; dsimp only
      rw [Function.update_self, hvm'.mEq, hvm'.memEq]
      exact ⟨hvm'.wEq ▸ hvm'.wPos, hltM⟩)
    (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  refine hSeq prog off st b remFuel hrel hlen hpc hinv hPre
    (fun st' hpc' hinv' ⟨s1, hs1, ⟨hlt1, hs'⟩⟩ => ?_)
  have hs1_r : s1.regs = Function.update st.regs mRegT1 M := by rw [hs1, hvm.mEq]
  have hs1_m : s1.mem = ms.mem := by rw [hs1, hvm.memEq]
  have hval : s1.mem[s1.regs mRegT1]'hlt1 = ms.mem.length := by
    have ht1 : s1.regs mRegT1 = M := by rw [hs1_r, Function.update_self]
    simp only [hs1_m, ht1, hvm.memInv.memLenSlot]
  refine hcont st' hpc' hinv' ?_
  rw [hs']; dsimp only
  refine ⟨by rw [hs1], by rw [hs1], by rw [hs1], hs1_m.trans hvm.memEq.symm, ?_, fun r hr => ?_⟩
  · rw [Function.update_self, hval]
  · have hne : r ≠ mRegT1 ∧ r ≠ mRegT5 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Function.update_of_ne hne.2, Function.update_of_ne hne.1, hs1_r,
      Function.update_of_ne hne.1]

/-- WordRAM handler table for the 30 `MiniOp` opcodes (`0 .. 29`). -/
def miniOpHandler : ℕ → List (WordInstr 16)
  | 0 => haltHandlerProg 1
  | 1 => haltHandlerProg 0
  | 2 => pushRegHandlerProg mRegImm []
  | 3 => popHandlerProg
  | 4 => pushRegHandlerProg mRegT5 pickLoadProg
  | 5 => swapHandlerProg
  | 6 => jmpHandlerProg
  | 7 => jzHandlerProg
  | 8 => callHandlerProg
  | 9 => retHandlerProg
  | 10 => binOpHandlerProg [.add mRegT6 mRegT4 mRegT5 1]
  | 11 => binOpHandlerProg subInnerProg
  | 12 => binOpHandlerProg (mulProg mRegT6 mRegT4 mRegT5 mRegT1 mRegT2 mRegT3 mRegT7)
  | 13 => binOpHandlerProg divInnerProg
  | 14 => binOpHandlerProg modInnerProg
  | 15 => binOpHandlerProg [.band mRegT6 mRegT4 mRegT5 1]
  | 16 => binOpHandlerProg [.bxor mRegT6 mRegT4 mRegT5 1]
  | 17 => binOpHandlerProg borInnerProg
  | 18 => binOpHandlerProg shlInnerProg
  | 19 => binOpHandlerProg (shrFastProg mRegT6 mRegT4 mRegT5 mRegT1 mRegT2)
  | 20 => unOpHandlerProg (clog2Prog mRegT5 mRegT4 mRegT1)
  | 21 => binOpHandlerProg (cmpLtToRegProg mRegT6 mRegT4 mRegT5)
  | 22 => binOpHandlerProg eqInnerProg
  | 23 => pushRegHandlerProg mRegT5 memLenLoadProg
  | 24 => allocHandlerProg
  | 25 => unOpHandlerProg [.memLoad mRegT5 mRegT4 1]
  | 26 => storeHandlerProg
  | 27 => pushRegHandlerProg mRegWLen []
  | 28 => unOpHandlerProg witBitInnerProg
  | 29 => pushRegHandlerProg mRegM []
  | _ => []

/-- Uniform per-step `WordRAM` step bound for one `MiniVM` step. -/
def miniStepBound (W0 maxMem maxImm : ℕ) : ℕ :=
  120 * W0 + 4 * maxMem + 15 * maxImm + 550

/-- WordRAM program executing a single `MiniVM` step (`fetchCodeWordProg` + `dispatchRangeProg`). -/
def miniStepWordProg : List (WordInstr 16) :=
  seqProg fetchCodeWordProg (dispatchRangeProg mRegOp mRegT1 mRegT2 miniOpHandler 0 30)

private theorem miniOp_toNat_lt (op : MiniOp) : op.toNat < 30 := by
  cases op <;> decide

private theorem miniOp_toNat_inj {op1 op2 : MiniOp} (h : op1.toNat = op2.toNat) : op1 = op2 := by
  cases op1 <;> cases op2 <;> simp_all [MiniOp.toNat]

theorem blockOk_miniStepWord {dataBits : ℕ → Bool} {M wLen W0 : ℕ}
    {witBits : ℕ → Bool} {code : List MiniInstr} {ms : MiniState} {maxW maxMem maxImm : ℕ} :
    BlockOk miniStepWordProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
        5 ≤ W0 ∧ maxMem < 2 ^ W0 ∧ MiniStepSafe W0 maxMem M wLen code ms ∧
        (code[ms.pc]!.op = .pick → code[ms.pc]!.imm ≤ maxImm))
      (fun _ st' =>
        match stepMini M wLen code ms with
        | Sum.inl b => st'.regs mRegRun = 0 ∧ st'.width = W0 ∧ st'.dataHead = 1 ∧
            st'.witHead = wLen + 1 ∧ st'.regs mRegM = M ∧ st'.mem.length ≤ maxMem ∧
            M + 1 < st'.mem.length ∧ st'.mem[M + 1]? = some (if b then 1 else 0)
        | Sum.inr ms' => MiniVMInv M wLen W0 witBits code ms' st' ∧ st'.regs mRegRun = 1)
      (fun _ => miniStepBound W0 maxMem maxImm) := by
  intro prog off st b0 remFuel hrel hlen hpc hinv ⟨hvm, hrun, h5W, hMaxW, hsafe, hpick⟩ hcont
  rcases hsafe with ⟨hlenGe, hpcLt, hpcW, hmm4, hlenW, hOpSafe⟩
  have hcodeSome : code[ms.pc]? = some (code[ms.pc]!) := by simp [hpcLt]
  let ins := code[ms.pc]!
  let PostStep : WordState 16 → WordState 16 → Prop := fun _ st' =>
    match stepMini M wLen code ms with
    | Sum.inl b => st'.regs mRegRun = 0 ∧ st'.width = W0 ∧ st'.dataHead = 1 ∧
        st'.witHead = wLen + 1 ∧ st'.regs mRegM = M ∧ st'.mem.length ≤ maxMem ∧
        M + 1 < st'.mem.length ∧ st'.mem[M + 1]? = some (if b then 1 else 0)
    | Sum.inr ms' => MiniVMInv M wLen W0 witBits code ms' st' ∧ st'.regs mRegRun = 1
  let BHand : WordState 16 → ℕ := fun _ =>
    100 + (W0 + 1) * 25 + (maxMem + 1) * 4 + (maxImm + 1) * 15
  let PreDisp : WordState 16 → Prop := fun s =>
    MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧ 5 ≤ W0 ∧
    maxMem < 2 ^ W0 ∧ MiniStepSafe W0 maxMem M wLen code ms ∧
    (code[ms.pc]!.op = .pick → code[ms.pc]!.imm ≤ maxImm) ∧
    s.regs mRegOp = ins.op.toNat ∧ s.regs mRegImm = ins.imm
  have h30 : (30 : ℕ) < 2 ^ W0 := lt_of_lt_of_le (by decide : 30 < 2 ^ 5)
    (Nat.pow_le_pow_right (by decide) h5W)
  have hDisp : BlockOk (dispatchRangeProg mRegOp mRegT1 mRegT2 miniOpHandler 0 30)
      dataBits M witBits wLen maxW maxMem PreDisp PostStep
      (fun s => 30 * (3 * s.width + 12) + BHand s) := by
    refine blockOk_dispatchRange mRegOp mRegT1 mRegT2 (by decide) (by decide) (by decide)
      miniOpHandler 0 30 (by decide)
      (fun s ⟨hvm', _⟩ => by rw [hvm'.wEq]; exact h30)
      (fun s ⟨_, _, _, _, _, _, hop, _⟩ => ⟨Nat.zero_le _, by rw [hop]; exact miniOp_toNat_lt _⟩)
      (fun s ⟨hvm', _⟩ => hvm'.wEq ▸ hvm'.wPos)
      (fun s s' ⟨_, _⟩ hp => by
        dsimp only [PostStep] at hp
        cases hsm : stepMini M wLen code ms with
        | inl _ => simp only [hsm] at hp; rw [hp.2.1]; exact le_trans (by decide) h5W
        | inr _ => simp only [hsm] at hp; exact hp.1.wEq ▸ hp.1.wPos)
      (fun s p ⟨hvm', hrun', h5W', hmw', hs', hp', hop', himm'⟩ =>
        ⟨⟨hvm'.wEq, hvm'.wPos, hvm'.dhEq, hvm'.whEq, hvm'.mEq, hvm'.wlEq, hvm'.pcEq, hvm'.spEq,
          hvm'.cspEq, hvm'.wbEq, hvm'.memEq, hvm'.memInv⟩,
          hrun', h5W', hmw', hs', hp', hop', himm'⟩)
      (fun s p1 p2 s' hp => by
        dsimp only [PostStep] at hp ⊢
        cases hsm : stepMini M wLen code ms with
        | inl _ => simp only [hsm] at hp ⊢; exact hp
        | inr ms' =>
          simp only [hsm] at hp ⊢
          exact ⟨⟨hp.1.wEq, hp.1.wPos, hp.1.dhEq, hp.1.whEq, hp.1.mEq, hp.1.wlEq, hp.1.pcEq,
            hp.1.spEq, hp.1.cspEq, hp.1.wbEq, hp.1.memEq, hp.1.memInv⟩, hp.2⟩)
      (fun _ _ => le_refl _)
      (fun s r v hr ⟨hvm', hrun', h5W', hmw', hs', hp', hop', himm'⟩ => by
        have hne : r ≠ mRegM ∧ r ≠ mRegWLen ∧ r ≠ mRegRun ∧ r ≠ mRegPC ∧ r ≠ mRegSP ∧
            r ≠ mRegCSP ∧ r ≠ mRegWitBase ∧ r ≠ mRegOp ∧ r ≠ mRegImm := by
          rcases hr with rfl | rfl <;> decide
        refine ⟨⟨hvm'.wEq, hvm'.wPos, hvm'.dhEq, hvm'.whEq,
          by dsimp only; rw [Function.update_of_ne hne.1.symm, hvm'.mEq],
          by dsimp only; rw [Function.update_of_ne hne.2.1.symm, hvm'.wlEq],
          by dsimp only; rw [Function.update_of_ne hne.2.2.2.1.symm, hvm'.pcEq],
          by dsimp only; rw [Function.update_of_ne hne.2.2.2.2.1.symm, hvm'.spEq],
          by dsimp only; rw [Function.update_of_ne hne.2.2.2.2.2.1.symm, hvm'.cspEq],
          by dsimp only; rw [Function.update_of_ne hne.2.2.2.2.2.2.1.symm, hvm'.wbEq],
          hvm'.memEq, hvm'.memInv⟩,
          by dsimp only; rw [Function.update_of_ne hne.2.2.1.symm, hrun'],
          h5W', hmw', hs', hp',
          by dsimp only; rw [Function.update_of_ne hne.2.2.2.2.2.2.2.1.symm, hop'],
          by dsimp only; rw [Function.update_of_ne hne.2.2.2.2.2.2.2.2.symm, himm']⟩)
      (fun _ _ _ _ _ _ hp => hp)
      (fun _ _ _ _ _ => le_refl _)
      (fun k _ hk => ?_)
    have hk' : k < 30 := hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · -- 0: haltAccept
      refine blockOk_mono
        (Pre' := fun s => PreDisp s ∧ s.regs mRegOp = 0)
        (fun s ⟨h, hop⟩ => ⟨h.1, h.2.1, by rw [h.1.memEq]; exact hlenW⟩)
        (fun s s' ⟨h, hop⟩ hp => by
          have hto : ins.op.toNat = 0 := h.2.2.2.2.2.2.1.symm.trans hop
          have ho : code[ms.pc]!.op = .haltAccept := miniOp_toNat_inj hto
          dsimp only [PostStep, stepMini]
          rw [hcodeSome]
          dsimp only
          rw [ho]
          exact hp)
        (fun _ _ => by dsimp only [BHand]; omega) (blockOk_haltHandler 1 (by decide) (W0 := W0))
    · -- 1: haltReject
      refine blockOk_mono
        (Pre' := fun s => PreDisp s ∧ s.regs mRegOp = 1)
        (fun s ⟨h, hop⟩ => ⟨h.1, h.2.1, by rw [h.1.memEq]; exact hlenW⟩)
        (fun s s' ⟨h, hop⟩ hp => by
          have hto : ins.op.toNat = 1 := h.2.2.2.2.2.2.1.symm.trans hop
          have ho : code[ms.pc]!.op = .haltReject := miniOp_toNat_inj hto
          dsimp only [PostStep, stepMini]
          rw [hcodeSome]
          dsimp only
          rw [ho]
          exact hp)
        (fun _ _ => by dsimp only [BHand]; omega) (blockOk_haltHandler 0 (by decide) (W0 := W0))
    · -- 2: pushConst
      intro p2 o2 s2 bf2 rf2 hr2 hl2 hp2 hi2 ⟨h, hop⟩ hc2
      have hto : ins.op.toNat = 2 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .pushConst := miniOp_toNat_inj hto
      have hps : ins.imm < 2 ^ W0 ∧ ms.mem.length + 2 ≤ maxMem := by
        simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_pushRegHandler mRegImm (by decide) (by decide) [] 0
          (fun s => s.regs mRegImm = ins.imm) ins.imm
          (blockOk_mono (fun _ _ => trivial) (fun s s' ⟨_, _, _, _, himm⟩ hs' => by
            rw [hs']; exact ⟨rfl, rfl, rfl, rfl, himm, fun _ _ => rfl⟩)
            (fun _ _ => le_refl _) blockOk_nop)
          p2 o2 s2 bf2 rf2 hr2 hl2 hp2 hi2
          ⟨h.1, h.2.1, hpcW, hps.2, by omega, h.2.2.2.2.2.2.2⟩
          (fun st' hpc' hinv' hp' => hc2 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho hp'
            rw [ho]; exact hp')))
    · -- 3: pop
      intro p3 o3 s3 bf3 rf3 hr3 hl3 hp3 hi3 ⟨h, hop⟩ hc3
      have hto : ins.op.toNat = 3 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .pop := miniOp_toNat_inj hto
      have hps : ms.sp ≠ 0 ∧ ms.sp + 1 < ms.mem.length := by
        simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_popHandler p3 o3 s3 bf3 rf3 hr3 hl3 hp3 hi3
          ⟨h.1, h.2.1, hpcW, hps.2, hlenW⟩
          (fun st' hpc' hinv' hp' => hc3 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 4: pick
      intro p4 o4 s4 bf4 rf4 hr4 hl4 hp4 hi4 ⟨h, hop⟩ hc4
      have hto : ins.op.toNat = 4 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .pick := miniOp_toNat_inj hto
      have himmMax : ins.imm ≤ maxImm := hpick ho
      have hps : (∀ j ≤ ins.imm, walkStackPtr ms.mem ms.sp j = 0 ∨
            walkStackPtr ms.mem ms.sp j + 1 < ms.mem.length) ∧
          (walkStackPtr ms.mem ms.sp ins.imm = 0 ∨
            walkStackPtr ms.mem ms.sp ins.imm < ms.mem.length) ∧
          ms.mem.length + 2 ≤ maxMem := by
        simpa only [ins, ho] using hOpSafe
      have hPick := blockOk_pushRegHandler mRegT5 (by decide) (by decide) pickLoadProg
        (6 + (maxImm + 1) * 15) (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0)
        (witBits := witBits) (code := code) (ms := ms) (maxW := maxW) (maxMem := maxMem)
        (fun s => s.regs mRegImm = ins.imm)
        (let p := walkStackPtr ms.mem ms.sp ins.imm; if p = 0 then 0 else ms.mem.getD p 0)
        (blockOk_pickLoad maxImm ins.imm himmMax ⟨hps.1, hps.2.1⟩)
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (hPick p4 o4 s4 bf4 rf4 hr4 hl4 hp4 hi4
          ⟨h.1, h.2.1, hpcW, hps.2.2, by omega, h.2.2.2.2.2.2.2⟩
          (fun st' hpc' hinv' hp' => hc4 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho hp'
            rw [ho]; exact hp')))
    · -- 5: swap
      intro p5 o5 s5 bf5 rf5 hr5 hl5 hp5 hi5 ⟨h, hop⟩ hc5
      have hto : ins.op.toNat = 5 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .swap := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_swapHandler p5 o5 s5 bf5 rf5 hr5 hl5 hp5 hi5
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hmm4, by omega⟩
          (fun st' hpc' hinv' hp' => hc5 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 6: jmp
      intro p6 o6 s6 bf6 rf6 hr6 hl6 hp6 hi6 ⟨h, hop⟩ hc6
      have hto : ins.op.toNat = 6 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .jmp := miniOp_toNat_inj hto
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_jmpHandler ins.imm p6 o6 s6 bf6 rf6 hr6 hl6 hp6 hi6
          ⟨h.1, h.2.1, h.2.2.2.2.2.2.2⟩
          (fun st' hpc' hinv' hp' => hc6 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho hp'
            rw [ho]; exact hp')))
    · -- 7: jz
      intro p7 o7 s7 bf7 rf7 hr7 hl7 hp7 hi7 ⟨h, hop⟩ hc7
      have hto : ins.op.toNat = 7 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .jz := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_jzHandler ins.imm p7 o7 s7 bf7 rf7 hr7 hl7 hp7 hi7
          ⟨h.1, h.2.1, h.2.2.2.2.2.2.2, hpcW, hps.2.1, hlenW⟩
          (fun st' hpc' hinv' hp' => hc7 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho hp'
            rw [ho]; exact hp')))
    · -- 8: call
      intro p8 o8 s8 bf8 rf8 hr8 hl8 hp8 hi8 ⟨h, hop⟩ hc8
      have hto : ins.op.toNat = 8 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .call := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_callHandler ins.imm p8 o8 s8 bf8 rf8 hr8 hl8 hp8 hi8
          ⟨h.1, h.2.1, h.2.2.2.2.2.2.2, hpcW, hps.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc8 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho hp'
            rw [ho]; exact hp')))
    · -- 9: ret
      intro p9 o9 s9 bf9 rf9 hr9 hl9 hp9 hi9 ⟨h, hop⟩ hc9
      have hto : ins.op.toNat = 9 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .ret := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_retHandler p9 o9 s9 bf9 rf9 hr9 hl9 hp9 hi9
          ⟨h.1, h.2.1, hps.2, hlenW⟩
          (fun st' hpc' hinv' hp' => hc9 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 10: add
      intro p10 o10 s10 bf10 rf10 hr10 hl10 hp10 hi10 ⟨h, hop⟩ hc10
      have hto : ins.op.toNat = 10 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .add := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hAdd : BlockOk ([.add mRegT6 mRegT4 mRegT5 1] : List (WordInstr 16))
          dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT6 = (miniPop (miniPop ms).2).1 + (miniPop ms).1 ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 1) :=
        blockOk_mono
          (fun s ⟨hvm', _, _, _, ht4, ht5⟩ =>
            ⟨hvm'.wEq ▸ hvm'.wPos, by rw [hvm'.wEq, ht4, ht5]; exact hps.2.2.2.2.1⟩)
          (fun s s' ⟨_, _, _, _, ht4, ht5⟩ hs' => by
            rw [hs']; dsimp only
            refine ⟨rfl, rfl, rfl, rfl, by simp [Function.update_self, ht4, ht5], fun r hr => ?_⟩
            have hne : r ≠ mRegT6 := by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [Function.update_of_ne hne])
          (fun _ _ => le_refl _) (blockOk_add mRegT6 mRegT4 mRegT5)
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler [.add mRegT6 mRegT4 mRegT5 1] 1
          ((miniPop (miniPop ms).2).1 + (miniPop ms).1) hAdd
          p10 o10 s10 bf10 rf10 hr10 hl10 hp10 hi10
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc10 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 11: sub
      intro p11 o11 s11 bf11 rf11 hr11 hl11 hp11 hi11 ⟨h, hop⟩ hc11
      have hto : ins.op.toNat = 11 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .sub := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hSub : BlockOk subInnerProg dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT6 = (miniPop (miniPop ms).2).1 - (miniPop ms).1 ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 7) := blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
          s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
          (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
        (fun _ ⟨hvm', _, _, _, ht4, ht5⟩ => ⟨hvm'.wEq ▸ hvm'.wPos, ht4, ht5⟩)
        (fun _ _ _ ⟨w', dh', wh', m', t6', pres'⟩ =>
          ⟨w', dh', wh', m', t6', fun r hr => pres' r
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩)
        (fun _ _ => le_refl _)
        (blockOk_subInner ((miniPop (miniPop ms).2).1) ((miniPop ms).1)
          (dataBits := dataBits) (M := M) (witBits := witBits)
          (wLen := wLen) (maxW := maxW) (maxMem := maxMem))
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler subInnerProg 7
          ((miniPop (miniPop ms).2).1 - (miniPop ms).1) hSub
          p11 o11 s11 bf11 rf11 hr11 hl11 hp11 hi11
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc11 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 12: mul
      intro p12 o12 s12 bf12 rf12 hr12 hl12 hp12 hi12 ⟨h, hop⟩ hc12
      have hto : ins.op.toNat = 12 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .mul := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hMul : BlockOk (mulProg mRegT6 mRegT4 mRegT5 mRegT1 mRegT2 mRegT3 mRegT7)
          dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT6 = (miniPop (miniPop ms).2).1 * (miniPop ms).1 ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 6 + (W0 + 1) * 11) :=
        blockOk_mono
          (fun _ ⟨hvm', _⟩ => hvm'.wEq ▸ hvm'.wPos)
          (fun _ _ ⟨hvm', _, _, _, ht4, ht5⟩ ⟨w', m', dh', wh', t6', pres'⟩ =>
            ⟨w', dh', wh', m',
              by rw [t6', ht4, ht5, hvm'.wEq, wordMask,
                Nat.mod_eq_of_lt (by simpa [miniPop] using hps.2.2.2.2.1)],
              fun r hr => pres' r
                (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
                (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
                (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
                (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
                (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩)
          (fun s ⟨hvm', _⟩ => by rw [hvm'.wEq])
          (blockOk_mul mRegT6 mRegT4 mRegT5 mRegT1 mRegT2 mRegT3 mRegT7
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler (mulProg mRegT6 mRegT4 mRegT5 mRegT1 mRegT2 mRegT3 mRegT7)
          (6 + (W0 + 1) * 11) ((miniPop (miniPop ms).2).1 * (miniPop ms).1) hMul
          p12 o12 s12 bf12 rf12 hr12 hl12 hp12 hi12
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc12 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 13: div
      intro p13 o13 s13 bf13 rf13 hr13 hl13 hp13 hi13 ⟨h, hop⟩ hc13
      have hto : ins.op.toNat = 13 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .div := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hDiv := blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
          s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
          (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
        (fun _ ⟨hvm', _, _, _, ht4, ht5⟩ => ⟨hvm'.wEq, hvm'.wPos, ht4, ht5⟩)
        (fun _ _ _ hp => hp) (fun _ _ => le_refl _)
        (blockOk_divInner ((miniPop (miniPop ms).2).1) ((miniPop ms).1)
          (dataBits := dataBits) (M := M) (witBits := witBits)
          (wLen := wLen) (maxW := maxW) (maxMem := maxMem) (W0 := W0))
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler divInnerProg (43 + (W0 + 1) * 24)
          (if (miniPop ms).1 = 0 then 0 else (miniPop (miniPop ms).2).1 / (miniPop ms).1)
          hDiv p13 o13 s13 bf13 rf13 hr13 hl13 hp13 hi13
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc13 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 14: mod
      intro p14 o14 s14 bf14 rf14 hr14 hl14 hp14 hi14 ⟨h, hop⟩ hc14
      have hto : ins.op.toNat = 14 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .mod := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hMod := blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
          s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
          (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
        (fun _ ⟨hvm', _, _, _, ht4, ht5⟩ => ⟨hvm'.wEq, hvm'.wPos, ht4, ht5⟩)
        (fun _ _ _ hp => hp) (fun _ _ => le_refl _)
        (blockOk_modInner ((miniPop (miniPop ms).2).1) ((miniPop ms).1)
          (dataBits := dataBits) (M := M) (witBits := witBits)
          (wLen := wLen) (maxW := maxW) (maxMem := maxMem) (W0 := W0))
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler modInnerProg (43 + (W0 + 1) * 24)
          (if (miniPop ms).1 = 0 then 0 else (miniPop (miniPop ms).2).1 % (miniPop ms).1)
          hMod p14 o14 s14 bf14 rf14 hr14 hl14 hp14 hi14
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc14 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 15: band
      intro p15 o15 s15 bf15 rf15 hr15 hl15 hp15 hi15 ⟨h, hop⟩ hc15
      have hto : ins.op.toNat = 15 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .band := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hBand : BlockOk ([.band mRegT6 mRegT4 mRegT5 1] : List (WordInstr 16))
          dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT6 = ((miniPop (miniPop ms).2).1 &&& (miniPop ms).1) ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 1) := by
        intro p o s bf rf hr hl hp hi ⟨hvm', _, _, _, ht4, ht5⟩ hc
        have haW : s.regs mRegT4 < 2 ^ s.width := hi.2.2.1 mRegT4
        refine blockOk_band mRegT6 mRegT4 mRegT5 p o s bf rf hr hl hp hi
          (by dsimp only; rw [hvm'.wEq]; exact hvm'.wPos) (fun st' hpc' hinv' hs' => ?_)
        refine hc st' hpc' hinv'
          ⟨by rw [hs'], by rw [hs'], by rw [hs'], by rw [hs'], ?_, fun r hr => ?_⟩
        · rw [hs']; dsimp only
          rw [Function.update_self, wordMask, Nat.mod_eq_of_lt (nat_and_lt_two_pow haW), ht4, ht5]
        · rw [hs']; dsimp only
          have hne : r ≠ mRegT6 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [Function.update_of_ne hne]
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler [.band mRegT6 mRegT4 mRegT5 1] 1
          ((miniPop (miniPop ms).2).1 &&& (miniPop ms).1) hBand
          p15 o15 s15 bf15 rf15 hr15 hl15 hp15 hi15
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc15 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 16: bxor
      intro p16 o16 s16 bf16 rf16 hr16 hl16 hp16 hi16 ⟨h, hop⟩ hc16
      have hto : ins.op.toNat = 16 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .bxor := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hBxor : BlockOk ([.bxor mRegT6 mRegT4 mRegT5 1] : List (WordInstr 16))
          dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT6 = ((miniPop (miniPop ms).2).1 ^^^ (miniPop ms).1) ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 1) := by
        intro p o s bf rf hr hl hp hi ⟨hvm', _, _, _, ht4, ht5⟩ hc
        have haW : s.regs mRegT4 < 2 ^ s.width := hi.2.2.1 mRegT4
        have hbW : s.regs mRegT5 < 2 ^ s.width := hi.2.2.1 mRegT5
        refine blockOk_bxor mRegT6 mRegT4 mRegT5 p o s bf rf hr hl hp hi
          (by dsimp only; rw [hvm'.wEq]; exact hvm'.wPos) (fun st' hpc' hinv' hs' => ?_)
        refine hc st' hpc' hinv'
          ⟨by rw [hs'], by rw [hs'], by rw [hs'], by rw [hs'], ?_, fun r hr => ?_⟩
        · rw [hs']; dsimp only
          rw [Function.update_self, wordMask, Nat.mod_eq_of_lt (nat_xor_lt_two_pow haW hbW),
            ht4, ht5]
        · rw [hs']; dsimp only
          have hne : r ≠ mRegT6 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [Function.update_of_ne hne]
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler [.bxor mRegT6 mRegT4 mRegT5 1] 1
          ((miniPop (miniPop ms).2).1 ^^^ (miniPop ms).1) hBxor
          p16 o16 s16 bf16 rf16 hr16 hl16 hp16 hi16
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc16 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 17: bor
      intro p17 o17 s17 bf17 rf17 hr17 hl17 hp17 hi17 ⟨h, hop⟩ hc17
      have hto : ins.op.toNat = 17 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .bor := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hBor : BlockOk borInnerProg dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT6 =
              ((miniPop (miniPop ms).2).1 ^^^ (miniPop ms).1) +
              ((miniPop (miniPop ms).2).1 &&& (miniPop ms).1) ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 3) := by
        intro p o s bf rf hr hl hp hi ⟨hvm', _, _, _, ht4, ht5⟩ hc
        have haW : (miniPop (miniPop ms).2).1 < 2 ^ s.width := ht4 ▸ hi.2.2.1 mRegT4
        have hbW : (miniPop ms).1 < 2 ^ s.width := ht5 ▸ hi.2.2.1 mRegT5
        exact blockOk_borInner ((miniPop (miniPop ms).2).1) ((miniPop ms).1)
          p o s bf rf hr hl hp hi ⟨hvm'.wEq ▸ hvm'.wPos, ht4, ht5, haW, hbW⟩
          (fun st' hpc' hinv' ⟨w', dh', wh', m', t6', pres'⟩ =>
            hc st' hpc' hinv' ⟨w', dh', wh', m', t6', fun r hr => pres' r
              (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
              (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩)
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler borInnerProg 3
          (((miniPop (miniPop ms).2).1 ^^^ (miniPop ms).1) +
            ((miniPop (miniPop ms).2).1 &&& (miniPop ms).1)) hBor
          p17 o17 s17 bf17 rf17 hr17 hl17 hp17 hi17
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc17 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 18: shl
      intro p18 o18 s18 bf18 rf18 hr18 hl18 hp18 hi18 ⟨h, hop⟩ hc18
      have hto : ins.op.toNat = 18 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .shl := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hShl := blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
          s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
          (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
        (fun _ ⟨hvm', _, _, _, ht4, ht5⟩ => ⟨hvm'.wEq, hvm'.wPos, ht4, ht5, hps.2.2.2.2.1⟩)
        (fun _ _ _ hp => hp) (fun _ _ => le_refl _)
        (blockOk_shlInner ((miniPop (miniPop ms).2).1) ((miniPop ms).1)
          (dataBits := dataBits) (M := M) (witBits := witBits)
          (wLen := wLen) (maxW := maxW) (maxMem := maxMem) (W0 := W0))
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler shlInnerProg (6 + (W0 + 1) * 4)
          ((miniPop (miniPop ms).2).1 <<< (miniPop ms).1) hShl
          p18 o18 s18 bf18 rf18 hr18 hl18 hp18 hi18
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc18 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 19: shr
      intro p19 o19 s19 bf19 rf19 hr19 hl19 hp19 hi19 ⟨h, hop⟩ hc19
      have hto : ins.op.toNat = 19 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .shr := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hShr : BlockOk (shrFastProg mRegT6 mRegT4 mRegT5 mRegT1 mRegT2)
          dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT6 = ((miniPop (miniPop ms).2).1 >>> (miniPop ms).1) ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 6 + (W0 + 1) * 14) := blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
          s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
          (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
        (fun _ ⟨hvm', _⟩ => hvm'.wEq ▸ hvm'.wPos)
        (fun _ _ ⟨_, _, _, _, ht4, ht5⟩ ⟨w', m', dh', wh', t6', pres'⟩ =>
          ⟨w', dh', wh', m', by rw [t6', ht4, ht5], fun r hr => pres' r
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩)
        (fun s ⟨hvm', _⟩ => by rw [hvm'.wEq])
        (blockOk_shrFast mRegT6 mRegT4 mRegT5 mRegT1 mRegT2
          (by decide) (by decide) (by decide) (by decide))
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler (shrFastProg mRegT6 mRegT4 mRegT5 mRegT1 mRegT2)
          (6 + (W0 + 1) * 14) ((miniPop (miniPop ms).2).1 >>> (miniPop ms).1) hShr
          p19 o19 s19 bf19 rf19 hr19 hl19 hp19 hi19
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc19 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 20: clog2
      intro p20 o20 s20 bf20 rf20 hr20 hl20 hp20 hi20 ⟨h, hop⟩ hc20
      have hto : ins.op.toNat = 20 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .clog2 := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hClog : BlockOk (clog2Prog mRegT5 mRegT4 mRegT1)
          dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop ms).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            s.regs mRegT4 = (miniPop ms).1)
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT5 = Nat.clog 2 (miniPop ms).1 ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 16 + (W0 + 1) * 4) := blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code (miniPop ms).2 s ∧
          s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
          s.regs mRegT4 = (miniPop ms).1)
        (fun _ ⟨hvm', _⟩ => hvm'.wEq ▸ hvm'.wPos)
        (fun _ _ ⟨_, _, _, _, ht4⟩ ⟨w', m', dh', wh', t5', pres'⟩ =>
          ⟨w', dh', wh', m', by rw [t5', ht4], fun r hr => pres' r
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩)
        (fun s ⟨hvm', _⟩ => by rw [hvm'.wEq])
        (blockOk_clog2 mRegT5 mRegT4 mRegT1 (by decide) (by decide) (by decide))
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_unOpHandler (clog2Prog mRegT5 mRegT4 mRegT1) (16 + (W0 + 1) * 4)
          (Nat.clog 2 (miniPop ms).1) hClog
          p20 o20 s20 bf20 rf20 hr20 hl20 hp20 hi20
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc20 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 21: lt
      intro p21 o21 s21 bf21 rf21 hr21 hl21 hp21 hi21 ⟨h, hop⟩ hc21
      have hto : ins.op.toNat = 21 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .lt := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hLt : BlockOk (cmpLtToRegProg mRegT6 mRegT4 mRegT5)
          dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT6 = (if (miniPop (miniPop ms).2).1 < (miniPop ms).1 then 1 else 0) ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 3) := blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
          s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
          (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
        (fun _ ⟨hvm', _⟩ => hvm'.wEq ▸ hvm'.wPos)
        (fun s s' ⟨_, _, _, _, ht4, ht5⟩ hs' => by
          rw [hs']
          refine ⟨rfl, rfl, rfl, rfl, by simp [Function.update_self, ht4, ht5], fun r hr => ?_⟩
          dsimp only
          have hne : r ≠ mRegT6 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [Function.update_of_ne hne])
        (fun _ _ => le_refl _) (blockOk_cmpLtToReg mRegT6 mRegT4 mRegT5)
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler (cmpLtToRegProg mRegT6 mRegT4 mRegT5) 3
          (if (miniPop (miniPop ms).2).1 < (miniPop ms).1 then 1 else 0) hLt
          p21 o21 s21 bf21 rf21 hr21 hl21 hp21 hi21
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc21 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 22: eq
      intro p22 o22 s22 bf22 rf22 hr22 hl22 hp22 hi22 ⟨h, hop⟩ hc22
      have hto : ins.op.toNat = 22 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .eq := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hEq : BlockOk eqInnerProg dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
            s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT6 = (if (miniPop (miniPop ms).2).1 = (miniPop ms).1 then 1 else 0) ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 11) := blockOk_mono
        (Pre' := fun s => MiniVMInv M wLen W0 witBits code (miniPop (miniPop ms).2).2 s ∧
          s.regs mRegRun = 1 ∧ s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
          (s.regs mRegT4 = (miniPop (miniPop ms).2).1 ∧ s.regs mRegT5 = (miniPop ms).1))
        (fun _ ⟨hvm', _, _, _, ht4, ht5⟩ => ⟨hvm'.wEq ▸ hvm'.wPos, ht4, ht5⟩)
        (fun _ _ _ ⟨w', dh', wh', m', t6', pres'⟩ =>
          ⟨w', dh', wh', m', t6', fun r hr => pres' r
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩)
        (fun _ _ => le_refl _)
        (blockOk_eqInner ((miniPop (miniPop ms).2).1) ((miniPop ms).1)
          (dataBits := dataBits) (M := M) (witBits := witBits)
          (wLen := wLen) (maxW := maxW) (maxMem := maxMem))
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_binOpHandler eqInnerProg 11
          (if (miniPop (miniPop ms).2).1 = (miniPop ms).1 then 1 else 0) hEq
          p22 o22 s22 bf22 rf22 hr22 hl22 hp22 hi22
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hps.2.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc22 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 23: memLen
      intro p23 o23 s23 bf23 rf23 hr23 hl23 hp23 hi23 ⟨h, hop⟩ hc23
      have hto : ins.op.toNat = 23 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .memLen := miniOp_toNat_inj hto
      have hps : ms.mem.length + 2 ≤ maxMem := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_pushRegHandler mRegT5 (by decide) (by decide) memLenLoadProg 2
          (fun _ => True) ms.mem.length
          (blockOk_mono (fun _ h' => ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩)
            (fun _ _ _ h' => h') (fun _ _ => le_refl _) blockOk_memLenLoad)
          p23 o23 s23 bf23 rf23 hr23 hl23 hp23 hi23
          ⟨h.1, h.2.1, hpcW, hps, by omega, trivial⟩
          (fun st' hpc' hinv' hp' => hc23 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 24: alloc
      intro p24 o24 s24 bf24 rf24 hr24 hl24 hp24 hi24 ⟨h, hop⟩ hc24
      have hto : ins.op.toNat = 24 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .alloc := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_allocHandler p24 o24 s24 bf24 rf24 hr24 hl24 hp24 hi24
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2, hMaxW⟩
          (fun st' hpc' hinv' hp' => hc24 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 25: load
      intro p25 o25 s25 bf25 rf25 hr25 hl25 hp25 hi25 ⟨h, hop⟩ hc25
      have hto : ins.op.toNat = 25 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .load := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      have hLoad : BlockOk ([.memLoad mRegT5 mRegT4 1] : List (WordInstr 16))
          dataBits M witBits wLen maxW maxMem
          (fun s => MiniVMInv M wLen W0 witBits code (miniPop ms).2 s ∧ s.regs mRegRun = 1 ∧
            s.mem.length + 2 ≤ maxMem ∧ s.mem.length + 2 < 2 ^ W0 ∧
            s.regs mRegT4 = (miniPop ms).1)
          (fun s s' => s'.width = s.width ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧ s'.mem = s.mem ∧
            s'.regs mRegT5 = (miniPop ms).2.mem.getD (miniPop ms).1 0 ∧
            ∀ r, r = mRegM ∨ r = mRegWLen ∨ r = mRegRun ∨ r = mRegPC ∨ r = mRegSP ∨
              r = mRegCSP ∨ r = mRegWitBase → s'.regs r = s.regs r)
          (fun _ => 1) :=
        blockOk_mono
          (fun s ⟨hvm', _, _, _, ht4⟩ =>
            ⟨hvm'.wEq ▸ hvm'.wPos, by rw [ht4, hvm'.memEq]; exact hps.2.2.1⟩)
          (fun s s' ⟨hvm', _, _, _, ht4⟩ ⟨hlt, hs'⟩ => by
            have hvLt : (miniPop ms).1 < (miniPop ms).2.mem.length := hps.2.2.1
            have heqIdx : s.mem[s.regs mRegT4]'hlt = (miniPop ms).2.mem[(miniPop ms).1]'hvLt := by
              simp only [hvm'.memEq, ht4]
            rw [hs']; dsimp only
            refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hr => ?_⟩
            · rw [Function.update_self, heqIdx]
              simp only [List.getD, List.getElem?_eq_getElem hvLt, Option.getD_some]
            · have hne : r ≠ mRegT4 ∧ r ≠ mRegT5 := by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [Function.update_of_ne hne.2, Function.update_of_ne hne.1])
          (fun _ _ => le_refl _) (blockOk_memLoad mRegT5 mRegT4)
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_unOpHandler [.memLoad mRegT5 mRegT4 1] 1
          ((miniPop ms).2.mem.getD (miniPop ms).1 0) hLoad
          p25 o25 s25 bf25 rf25 hr25 hl25 hp25 hi25
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc25 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 26: store
      intro p26 o26 s26 bf26 rf26 hr26 hl26 hp26 hi26 ⟨h, hop⟩ hc26
      have hto : ins.op.toNat = 26 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .store := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_storeHandler p26 o26 s26 bf26 rf26 hr26 hl26 hp26 hi26
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2.2.1, hlenW, hps.2.2.2.2.1, hps.2.2.2.2.2⟩
          (fun st' hpc' hinv' hp' => hc26 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 27: witLen
      intro p27 o27 s27 bf27 rf27 hr27 hl27 hp27 hi27 ⟨h, hop⟩ hc27
      have hto : ins.op.toNat = 27 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .witLen := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_pushRegHandler mRegWLen (by decide) (by decide) [] 0
          (fun _ => True) wLen
          (blockOk_mono (fun _ _ => trivial) (fun s s' ⟨hvm', _⟩ hs' => by
            rw [hs']; exact ⟨rfl, rfl, rfl, rfl, hvm'.wlEq, fun _ _ => rfl⟩)
            (fun _ _ => le_refl _) blockOk_nop)
          p27 o27 s27 bf27 rf27 hr27 hl27 hp27 hi27
          ⟨h.1, h.2.1, hpcW, hps.2, by omega, trivial⟩
          (fun st' hpc' hinv' hp' => hc27 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 28: witBit
      intro p28 o28 s28 bf28 rf28 hr28 hl28 hp28 hi28 ⟨h, hop⟩ hc28
      have hto : ins.op.toNat = 28 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .witBit := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_unOpHandler witBitInnerProg 9
          (if (miniPop ms).1 < wLen then
            (miniPop ms).2.mem.getD (M + 2 + 2 * code.length + (miniPop ms).1) 0 else 0)
          (blockOk_witBitInner (miniPop ms).1)
          p28 o28 s28 bf28 rf28 hr28 hl28 hp28 hi28
          ⟨h.1, h.2.1, hpcW, hps.2.1, hps.2.2, by omega⟩
          (fun st' hpc' hinv' hp' => hc28 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · -- 29: dataLen
      intro p29 o29 s29 bf29 rf29 hr29 hl29 hp29 hi29 ⟨h, hop⟩ hc29
      have hto : ins.op.toNat = 29 := h.2.2.2.2.2.2.1.symm.trans hop
      have ho : ins.op = .dataLen := miniOp_toNat_inj hto
      have hps := by simpa only [ins, ho] using hOpSafe
      exact haltsWith_mono (by dsimp only [BHand]; omega)
        (blockOk_pushRegHandler mRegM (by decide) (by decide) [] 0
          (fun _ => True) M
          (blockOk_mono (fun _ _ => trivial) (fun s s' ⟨hvm', _⟩ hs' => by
            rw [hs']; exact ⟨rfl, rfl, rfl, rfl, hvm'.mEq, fun _ _ => rfl⟩)
            (fun _ _ => le_refl _) blockOk_nop)
          p29 o29 s29 bf29 rf29 hr29 hl29 hp29 hi29
          ⟨h.1, h.2.1, hpcW, hps.2, by omega, trivial⟩
          (fun st' hpc' hinv' hp' => hc29 st' hpc' hinv' (by
            dsimp only [PostStep, stepMini]
            rw [hcodeSome]; dsimp only
            dsimp only [ins] at ho
            rw [ho]; exact hp')))
    · omega
  refine (blockOk_mono (Post' := PostStep) (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h)
    (fun _ _ => le_refl _)
    (blockOk_seq
      (B1 := fun _ => 9)
      (B2 := fun s => 30 * (3 * s.width + 12) + BHand s)
      (Bseq := fun _ => miniStepBound W0 maxMem maxImm)
      (blockOk_mono
        (Pre' := fun st => MiniVMInv M wLen W0 witBits code ms st ∧ st.regs mRegRun = 1 ∧
          5 ≤ W0 ∧ maxMem < 2 ^ W0 ∧ MiniStepSafe W0 maxMem M wLen code ms ∧
          (code[ms.pc]!.op = .pick → code[ms.pc]!.imm ≤ maxImm))
        (fun _ ⟨hvm', _, _, _, hs', _⟩ => ⟨hvm', hs'.2.1, hvm'.memEq ▸ hs'.2.2.2.2.1⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_fetchCodeWord)
      hDisp
      (fun s s1 ⟨hvm', hrun', h5W', hmw', hs', hp'⟩ ⟨w1, dh1, wh1, m1, op1, imm1, pres1⟩ => by
        have hop : s1.regs mRegOp = ins.op.toNat := by simpa only [ins, hcodeSome] using op1
        have himm : s1.regs mRegImm = ins.imm := by simpa only [ins, hcodeSome] using imm1
        refine ⟨⟨w1.trans hvm'.wEq, hvm'.wPos, dh1.trans hvm'.dhEq, wh1.trans hvm'.whEq,
          (pres1 mRegM (by decide) (by decide) (by decide) (by decide)).trans hvm'.mEq,
          (pres1 mRegWLen (by decide) (by decide) (by decide) (by decide)).trans hvm'.wlEq,
          (pres1 mRegPC (by decide) (by decide) (by decide) (by decide)).trans hvm'.pcEq,
          (pres1 mRegSP (by decide) (by decide) (by decide) (by decide)).trans hvm'.spEq,
          (pres1 mRegCSP (by decide) (by decide) (by decide) (by decide)).trans hvm'.cspEq,
          (pres1 mRegWitBase (by decide) (by decide) (by decide) (by decide)).trans hvm'.wbEq,
          m1.trans hvm'.memEq, hvm'.memInv⟩,
          (pres1 mRegRun (by decide) (by decide) (by decide) (by decide)).trans hrun',
          h5W', hmw', hs', hp', hop, himm⟩)
      (fun _ _ => by dsimp only [miniStepBound]; omega)
      (fun _ s1 ⟨hvm', _⟩ ⟨w1, _⟩ => by
        have hw1 : s1.width = W0 := w1.trans hvm'.wEq
        dsimp only [miniStepBound, BHand]
        rw [hw1]
        omega)))
    prog off st b0 remFuel hrel hlen hpc hinv
      ⟨hvm, hrun, h5W, hMaxW, ⟨hlenGe, hpcLt, hpcW, hmm4, hlenW, hOpSafe⟩, hpick⟩ hcont

/-- Exact remaining `MiniVM` steps within `k` steps before halting. -/
def miniStepsLeft (M wLen : ℕ) (code : List MiniInstr) : ℕ → MiniState → ℕ
  | 0, _ => 0
  | k + 1, s =>
    match stepMini M wLen code s with
    | Sum.inl _ => 1
    | Sum.inr s' => 1 + miniStepsLeft M wLen code k s'

private theorem miniStepsLeft_le (M wLen : ℕ) (code : List MiniInstr) (k : ℕ) (s : MiniState) :
    miniStepsLeft M wLen code k s ≤ k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [miniStepsLeft]
    cases stepMini M wLen code s with
    | inl _ => dsimp only; omega
    | inr s' => dsimp only; have := ih s'; omega

private theorem miniStepsLeft_eq_of_exec {M wLen : ℕ} {code : List MiniInstr}
    {k1 k2 : ℕ} {s : MiniState} {b : Bool}
    (h1 : execMiniExact M wLen code k1 s = some b) (hle : k1 ≤ k2) :
    miniStepsLeft M wLen code k2 s = miniStepsLeft M wLen code k1 s := by
  induction k1 generalizing k2 s with
  | zero => simp [execMiniExact] at h1
  | succ n ih =>
    rcases k2 with _ | m; · omega
    simp only [execMiniExact] at h1
    cases hs : stepMini M wLen code s with
    | inl _ => simp [miniStepsLeft, hs]
    | inr s' =>
      rw [hs] at h1; dsimp only at h1
      simp only [miniStepsLeft, hs]
      congr 1
      exact ih h1 (by omega)

/-- Reconstruct `MiniState` from the `WordState 16` interpreter registers and memory. -/
def miniStateOfWord (st : WordState 16) : MiniState :=
  ⟨st.regs mRegPC, st.regs mRegSP, st.regs mRegCSP, st.mem⟩

private theorem miniStateOfWord_eq {M wLen W0 : ℕ} {witBits : ℕ → Bool}
    {code : List MiniInstr} {ms : MiniState} {st : WordState 16}
    (h : MiniVMInv M wLen W0 witBits code ms st) : miniStateOfWord st = ms := by
  rcases ms with ⟨pc, sp, csp, mem⟩
  dsimp only [miniStateOfWord]
  congr 1
  · exact h.pcEq
  · exact h.spEq
  · exact h.cspEq
  · exact h.memEq

/-- Main `WordRAM` interpreter loop for `MiniVM`. -/
def miniVMInterpProg : List (WordInstr 16) :=
  whileRegNzProg [] mRegRun miniStepWordProg

theorem blockOk_miniVMInterp {dataBits : ℕ → Bool} {M wLen W0 : ℕ}
    {witBits : ℕ → Bool} {code : List MiniInstr} {ms0 : MiniState}
    {maxW maxMem maxImm T_mini : ℕ} {b : Bool}
    (h5W : 5 ≤ W0) (hMaxW : maxMem < 2 ^ W0)
    (hPickMax : ∀ ins ∈ code, ins.op = .pick → ins.imm ≤ maxImm)
    (hSafe0 : MiniExecSafe W0 maxMem M wLen code T_mini ms0)
    (hExec0 : execMiniExact M wLen code T_mini ms0 = some b) :
    BlockOk miniVMInterpProg dataBits M witBits wLen maxW maxMem
      (fun st => MiniVMInv M wLen W0 witBits code ms0 st ∧ st.regs mRegRun = 1)
      (fun _ st' => st'.regs mRegRun = 0 ∧ st'.width = W0 ∧ st'.dataHead = 1 ∧
        st'.witHead = wLen + 1 ∧ st'.regs mRegM = M ∧ st'.mem.length ≤ maxMem ∧
        M + 1 < st'.mem.length ∧ st'.mem[M + 1]? = some (if b then 1 else 0))
      (fun _ => (T_mini + 1) * (miniStepBound W0 maxMem maxImm + 2)) := by
  let Inv : WordState 16 → Prop := fun s =>
    (s.regs mRegRun = 0 ∧ s.width = W0 ∧ s.dataHead = 1 ∧ s.witHead = wLen + 1 ∧
      s.regs mRegM = M ∧ s.mem.length ≤ maxMem ∧ M + 1 < s.mem.length ∧
      s.mem[M + 1]? = some (if b then 1 else 0)) ∨
    (∃ ms k, k ≤ T_mini ∧ MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
      MiniExecSafe W0 maxMem M wLen code k ms ∧ execMiniExact M wLen code k ms = some b)
  let BodyPre : WordState 16 → Prop := fun s =>
    ∃ ms k, k ≤ T_mini ∧ MiniVMInv M wLen W0 witBits code ms s ∧ s.regs mRegRun = 1 ∧
      MiniExecSafe W0 maxMem M wLen code k ms ∧ execMiniExact M wLen code k ms = some b
  let PostHalt : WordState 16 → Prop := fun s =>
    s.regs mRegRun = 0 ∧ s.width = W0 ∧ s.dataHead = 1 ∧ s.witHead = wLen + 1 ∧
    s.regs mRegM = M ∧ s.mem.length ≤ maxMem ∧ M + 1 < s.mem.length ∧
    s.mem[M + 1]? = some (if b then 1 else 0)
  let Var : WordState 16 → ℕ := fun s =>
    if s.regs mRegRun = 0 then 0 else miniStepsLeft M wLen code T_mini (miniStateOfWord s)
  have h1W : 1 ≤ W0 := le_trans (by decide) h5W
  have hBody : BlockOk miniStepWordProg dataBits M witBits wLen maxW maxMem BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc)
      (fun _ => miniStepBound W0 maxMem maxImm) := by
    intro prog off s b0 remFuel hrel hlen hpc hinv ⟨ms, k, hkLe, hvm, hrun, hmsSafe, hmsExec⟩
      hcont
    rcases k with _ | k'
    · simp [execMiniExact] at hmsExec
    rcases hmsSafe with ⟨hStepSafe, hNextSafe⟩
    have hpcLt : ms.pc < code.length := hStepSafe.2.1
    have hgetBang : code[ms.pc]! = code[ms.pc] := getElem!_pos code ms.pc hpcLt
    have hPick : code[ms.pc]!.op = .pick → code[ms.pc]!.imm ≤ maxImm := by
      rw [hgetBang]; exact fun hop => hPickMax code[ms.pc] (List.getElem_mem hpcLt) hop
    have hStep := blockOk_miniStepWord (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0)
      (witBits := witBits) (code := code) (ms := ms) (maxW := maxW) (maxMem := maxMem)
      (maxImm := maxImm)
    refine hStep prog off s b0 remFuel hrel hlen hpc hinv
      ⟨hvm, hrun, h5W, hMaxW, hStepSafe, hPick⟩ (fun st' hpc' hinv' hpost => ?_)
    have hvarS : Var s = miniStepsLeft M wLen code (k' + 1) ms := by
      dsimp only [Var]
      rw [hrun, if_neg (by decide), miniStateOfWord_eq hvm,
        miniStepsLeft_eq_of_exec hmsExec hkLe]
    simp only [execMiniExact] at hmsExec
    cases hs : stepMini M wLen code ms with
    | inl b' =>
      rw [hs] at hpost hmsExec
      simp only [Option.some.injEq] at hmsExec
      subst hmsExec
      have hvar' : Var st' = 0 := by dsimp only [Var]; rw [hpost.1]; simp
      have hvarS' : Var s = 1 := by rw [hvarS]; simp [miniStepsLeft, hs]
      exact hcont st' hpc' hinv' ⟨Or.inl hpost, by omega⟩
    | inr ms' =>
      rw [hs] at hpost hmsExec hNextSafe
      dsimp only at hmsExec hNextSafe
      have hrun' : st'.regs mRegRun = 1 := hpost.2
      have hvar' : Var st' = miniStepsLeft M wLen code k' ms' := by
        dsimp only [Var]
        rw [hrun', if_neg (by decide), miniStateOfWord_eq hpost.1,
          miniStepsLeft_eq_of_exec hmsExec (by omega)]
      have hvarS' : Var s = 1 + miniStepsLeft M wLen code k' ms' := by
        rw [hvarS]; simp [miniStepsLeft, hs]
      exact hcont st' hpc' hinv'
        ⟨Or.inr ⟨ms', k', by omega, hpost.1, hrun', hNextSafe, hmsExec⟩, by omega⟩
  have hWhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := miniStepWordProg)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
    (rCond := mRegRun) (Inv := Inv) (BodyPre := BodyPre)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := PostHalt) (Var := Var) 0 (miniStepBound W0 maxMem maxImm)
    (fun s hs => by
      rcases hs with h | ⟨_, _, _, hvm, _⟩
      · exact h.2.1 ▸ h1W
      · exact hvm.wEq ▸ h1W)
    (fun s s' hs hc => by
      rw [hc]
      rcases hs with h | ⟨_, _, _, hvm, _⟩
      · exact h.2.1 ▸ h1W
      · exact hvm.wEq ▸ h1W)
    (fun _ _ h => by
      rcases h with h | ⟨ms, k, hk, hvm, hr, hs, he⟩
      · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
          h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
      · exact Or.inr ⟨ms, k, hk, ⟨hvm.wEq, hvm.wPos, hvm.dhEq, hvm.whEq, hvm.mEq, hvm.wlEq,
          hvm.pcEq, hvm.spEq, hvm.cspEq, hvm.wbEq, hvm.memEq, hvm.memInv⟩, hr, hs, he⟩)
    (fun _ _ ⟨ms, k, hk, hvm, hr, hs, he⟩ => ⟨ms, k, hk, ⟨hvm.wEq, hvm.wPos, hvm.dhEq,
      hvm.whEq, hvm.mEq, hvm.wlEq, hvm.pcEq, hvm.spEq, hvm.cspEq, hvm.wbEq, hvm.memEq,
      hvm.memInv⟩, hr, hs, he⟩)
    (fun _ _ h => h)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_nop)
    hBody
    (fun _ _ hi hc hz => by
      rcases hi with h | ⟨_, _, _, _, hr, _, _⟩
      · exact ⟨by rw [hc]; exact h.1, by rw [hc]; exact h.2.1, by rw [hc]; exact h.2.2.1,
          by rw [hc]; exact h.2.2.2.1, by rw [hc]; exact h.2.2.2.2.1,
          by rw [hc]; exact h.2.2.2.2.2.1, by rw [hc]; exact h.2.2.2.2.2.2.1,
          by rw [hc]; exact h.2.2.2.2.2.2.2⟩
      · rw [hc] at hz; dsimp only at hz; rw [hr] at hz; contradiction)
    (fun _ _ hi hc hnz => by
      rcases hi with h | ⟨ms, k, hk, hvm, hr, hs, he⟩
      · rw [hc] at hnz; dsimp only at hnz; exact absurd h.1 hnz
      · refine ⟨⟨ms, k, hk, ⟨(by rw [hc]; exact hvm.wEq), hvm.wPos,
          (by rw [hc]; exact hvm.dhEq), (by rw [hc]; exact hvm.whEq),
          (by rw [hc]; exact hvm.mEq), (by rw [hc]; exact hvm.wlEq),
          (by rw [hc]; exact hvm.pcEq), (by rw [hc]; exact hvm.spEq),
          (by rw [hc]; exact hvm.cspEq), (by rw [hc]; exact hvm.wbEq),
          (by rw [hc]; exact hvm.memEq), hvm.memInv⟩, by rw [hc]; exact hr, hs, he⟩, ?_⟩
        rw [hc]; rfl)
    (fun s hbp => by
      rcases hbp with ⟨ms, k, hk, hvm, hr, _, he⟩
      dsimp only [Var]
      rw [hr, if_neg (by decide), miniStateOfWord_eq hvm, miniStepsLeft_eq_of_exec he hk]
      rcases k with _ | k'
      · simp [execMiniExact] at he
      · simp only [miniStepsLeft]
        cases stepMini M wLen code ms with
        | inl _ => dsimp only; omega
        | inr _ => dsimp only; omega)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  refine blockOk_mono
    (Pre' := fun st => MiniVMInv M wLen W0 witBits code ms0 st ∧ st.regs mRegRun = 1)
    (fun _ ⟨hvm, hrun⟩ => Or.inr ⟨ms0, T_mini, le_refl _, hvm, hrun, hSafe0, hExec0⟩)
    (fun _ _ _ h => h)
    (fun s ⟨hvm, hrun⟩ => by
      have hle : Var s ≤ T_mini := by
        dsimp only [Var]; rw [hrun, if_neg (by decide)]
        exact miniStepsLeft_le M wLen code T_mini _
      have hmul := Nat.mul_le_mul_right (miniStepBound W0 maxMem maxImm + 2)
        (Nat.succ_le_succ hle)
      simpa using hmul)
    hWhile

private theorem list_set_initMem (a b c : List ℕ) (x : ℕ) :
    ((a ++ [0, 0] ++ b) ++ c).set a.length x = a ++ [x, 0] ++ b ++ c := by
  rw [List.append_assoc, List.append_assoc, List.set_append]
  simp [List.append_assoc]

def initRegsProg : List (WordInstr 16) :=
  seqProg [.zero mRegPC 1]
    (seqProg [.zero mRegSP 1]
      (seqProg [.zero mRegCSP 1]
        (seqProg [.zero mRegRun 1] [.inc mRegRun 1 1])))

private theorem blockOk_initRegs {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} :
    BlockOk initRegsProg dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 1 < 2 ^ st.width)
      (fun st st' => st'.width = st.width ∧ st'.dataHead = st.dataHead ∧
        st'.witHead = st.witHead ∧ st'.mem = st.mem ∧
        st'.regs mRegPC = 0 ∧ st'.regs mRegSP = 0 ∧ st'.regs mRegCSP = 0 ∧
        st'.regs mRegRun = 1 ∧
        ∀ r, r ≠ mRegPC → r ≠ mRegSP → r ≠ mRegCSP → r ≠ mRegRun → st'.regs r = st.regs r)
      (fun _ => 5) := by
  have h12 : mRegPC ≠ mRegSP := by decide
  have h13 : mRegPC ≠ mRegCSP := by decide
  have h14 : mRegPC ≠ mRegRun := by decide
  have h23 : mRegSP ≠ mRegCSP := by decide
  have h24 : mRegSP ≠ mRegRun := by decide
  have h34 : mRegCSP ≠ mRegRun := by decide
  have hRun : BlockOk (seqProg [.zero mRegRun 1] [.inc mRegRun 1 1])
      dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 1 < 2 ^ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs mRegRun 1 })
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_zero mRegRun))
        (blockOk_inc mRegRun)
        (fun _ s1 ⟨hw, h1⟩ hs1 => by rw [hs1]; dsimp only; simp [hw, h1])
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]; dsimp only
    congr 1; funext r
    by_cases hr : r = mRegRun
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  have hCR : BlockOk (seqProg [.zero mRegCSP 1] (seqProg [.zero mRegRun 1] [.inc mRegRun 1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 1 < 2 ^ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update (Function.update st.regs mRegCSP 0) mRegRun 1 })
      (fun _ => 3) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_zero mRegCSP))
        hRun (fun _ s1 ⟨hw, h1⟩ hs1 => by rw [hs1]; exact ⟨hw, h1⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]
  have hSCR : BlockOk (seqProg [.zero mRegSP 1]
      (seqProg [.zero mRegCSP 1] (seqProg [.zero mRegRun 1] [.inc mRegRun 1 1])))
      dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 1 < 2 ^ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update
          (Function.update (Function.update st.regs mRegSP 0) mRegCSP 0) mRegRun 1 })
      (fun _ => 4) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 3) (Bseq := fun _ => 4)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_zero mRegSP))
        hCR (fun _ s1 ⟨hw, h1⟩ hs1 => by rw [hs1]; exact ⟨hw, h1⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]
  refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
    (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 4) (Bseq := fun _ => 5)
      (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_zero mRegPC))
      hSCR (fun _ s1 ⟨hw, h1⟩ hs1 => by rw [hs1]; exact ⟨hw, h1⟩)
      (fun _ _ => by decide) (fun _ _ _ _ => by decide))
  rw [hs', hs1]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun r hr1 hr2 hr3 hr4 => ?_⟩
  · simp [Function.update_of_ne h14, Function.update_of_ne h13, Function.update_of_ne h12]
  · simp [Function.update_of_ne h24, Function.update_of_ne h23]
  · simp [Function.update_of_ne h34]
  · simp
  · simp [Function.update_of_ne hr4, Function.update_of_ne hr3, Function.update_of_ne hr2,
      Function.update_of_ne hr1]

def tailHaltsProg : List (WordInstr 16) :=
  seqProg
    (seqProg [.copy mRegT1 mRegM 1] (seqProg [.inc mRegT1 1 1] [.memLoad mRegT2 mRegT1 1]))
    (ifRegNzProg mRegT2 [.accept] [.reject])

private theorem tailHaltsProg_halts {dataBits : ℕ → Bool} {M wLen W0 : ℕ}
    {witBits : ℕ → Bool} {maxW maxMem : ℕ} (h1W : 1 ≤ W0)
    {prog : List (WordInstr 16)} {off : ℕ} {st : WordState 16} {b : Bool} {remFuel : ℕ}
    (hrel : RelocatesTo tailHaltsProg prog off) (hlen : off + tailHaltsProg.length < prog.length)
    (hpc : st.pc = off) (hinv : WordStateInv M wLen maxW maxMem st)
    (hpre : st.width = W0 ∧ st.regs mRegM = M ∧ M + 1 < st.mem.length ∧
      M + 1 < 2 ^ W0 ∧ st.mem[M + 1]? = some (if b then 1 else 0)) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem st b (5 + remFuel) := by
  have hrelLoad : RelocatesTo
      (seqProg [.copy mRegT1 mRegM 1] (seqProg [.inc mRegT1 1 1] [.memLoad mRegT2 mRegT1 1]))
      prog off := relocatesTo_seq_left hrel
  have hrelIf : RelocatesTo (ifRegNzProg mRegT2 [.accept] [.reject]) prog (off + 3) := by
    simpa [tailHaltsProg, seqProg_length] using relocatesTo_seq_right hrel
  have hLoad : BlockOk
      (seqProg [.copy mRegT1 mRegM 1] (seqProg [.inc mRegT1 1 1] [.memLoad mRegT2 mRegT1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = W0 ∧ s.regs mRegM = M ∧ M + 1 < s.mem.length ∧
        M + 1 < 2 ^ W0 ∧ s.mem[M + 1]? = some (if b then 1 else 0))
      (fun _ s' => s'.width = W0 ∧ s'.regs mRegT2 = (if b then 1 else 0))
      (fun _ => 3) := by
    refine blockOk_mono (fun _ h => h)
      (fun s s' ⟨hw, hm, hlt, _, hslot⟩ ⟨s1, hs1, s2, hs2, ⟨hlt2, hs'⟩⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
        (blockOk_mono (fun _ h => h.1 ▸ h1W) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy mRegT1 mRegM))
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono
            (Pre' := fun s => 1 ≤ s.width ∧ s.regs mRegT1 + 1 < s.mem.length ∧
              s.regs mRegT1 + 1 < 2 ^ s.width)
            (fun _ h => ⟨h.1, h.2.2⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_inc mRegT1))
          (blockOk_memLoad mRegT2 mRegT1)
          (fun s s1 ⟨hw', hlt', _⟩ hs1 => by
            rw [hs1]; dsimp only
            rw [Function.update_self]
            exact ⟨hw', hlt'⟩)
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
        (fun s s1 ⟨hw, hm, hlt, hmW, _⟩ hs1 => by
          rw [hs1]; dsimp only
          rw [Function.update_self, hm, hw]
          exact ⟨h1W, hlt, hmW⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    have hs1_r : s1.regs = Function.update s.regs mRegT1 M := by rw [hs1, hm]
    have hs2_r : s2.regs = Function.update (Function.update s.regs mRegT1 M) mRegT1 (M + 1) := by
      rw [hs2, hs1_r]; dsimp only; rw [Function.update_self]
    have hs2_m : s2.mem = s.mem := by rw [hs2, hs1]
    have ht1 : s2.regs mRegT1 = M + 1 := by rw [hs2_r, Function.update_self]
    have hval : s2.mem[s2.regs mRegT1]'hlt2 = if b then 1 else 0 := by
      have hget : s.mem[M + 1]'hlt = if b then 1 else 0 := by
        simpa only [List.getElem?_eq_getElem hlt, Option.some.injEq] using hslot
      simpa only [hs2_m, ht1] using hget
    rw [hs']; dsimp only
    exact ⟨by rw [hs2, hs1]; exact hw, by rw [Function.update_self, hval]⟩
  have hlen3 : off + 3 < prog.length := by
    have : tailHaltsProg.length = 7 := rfl; omega
  refine haltsWith_mono (by dsimp only; omega)
    (hLoad prog off st b (2 + remFuel) hrelLoad (by simpa using hlen3) hpc hinv hpre
      (fun s1 hpc1 hinv1 ⟨hw1, ht2⟩ => ?_))
  have hlenIf : off + 3 + (ifRegNzProg mRegT2 [.accept] [.reject]).length < prog.length := by
    have hlenT : tailHaltsProg.length = 3 + (ifRegNzProg mRegT2 [.accept] [.reject]).length := rfl
    omega
  have hi0 : prog[off + 3]? = some (.jz mRegT2 (off + 6) (off + 4)) := by
    have hget := relocatesTo_get hrelIf (i := 0) (by simp [ifRegNzProg])
    simpa [ifRegNzProg, shiftWordInstr] using hget
  have hW1s1 : 1 ≤ s1.width := hw1 ▸ h1W
  have hsafe0 : WordStepSafe prog.length maxW maxMem s1 (.jz mRegT2 (off + 6) (off + 4)) :=
    ⟨hW1s1, by simp [ifRegNzProg] at hlenIf; omega, by simp [ifRegNzProg] at hlenIf; omega⟩
  cases hb : b
  · have hz : s1.regs mRegT2 = 0 := by rw [ht2, hb]; rfl
    have hstep0 : stepWordInstr prog dataBits M witBits wLen s1 =
        Sum.inr { s1 with pc := off + 6 } := by
      simp [stepWordInstr, hpc1, hi0, hW1s1, hz]
    let s2 : WordState 16 := { s1 with pc := off + 6 }
    have hi3 : prog[off + 6]? = some .reject := by
      have hget := relocatesTo_get hrelIf (i := 3) (by simp [ifRegNzProg])
      simpa [ifRegNzProg, shiftBlock, shiftWordInstr] using hget
    have hstep1 : stepWordInstr prog dataBits M witBits wLen s2 = Sum.inl false := by
      simp [stepWordInstr, s2, hi3]
    have c1 : HaltsWith prog dataBits M witBits wLen maxW maxMem s2 false (1 + remFuel) :=
      haltsWith_mono (by omega : 1 ≤ 1 + remFuel)
        ⟨⟨.reject, hi3, trivial, by rw [hstep1]; trivial⟩, by simp [execWordExact, hstep1]⟩
    have hinv2 : WordStateInv M wLen maxW maxMem s2 :=
      ⟨hinv1.1, hinv1.2.1, hinv1.2.2.1, hinv1.2.2.2.1, hinv1.2.2.2.2.1, hinv1.2.2.2.2.2.1,
        fun h => by dsimp only [s2] at h; omega⟩
    have c0 := haltsWith_step (ins := .jz mRegT2 (off + 6) (off + 4)) (hpc1 ▸ hi0) hsafe0 hstep0
      ⟨hinv2.1, hinv2.2.1⟩ c1
    exact haltsWith_mono (by omega) c0
  · have hnz : s1.regs mRegT2 ≠ 0 := by rw [ht2, hb]; decide
    have hstep0 : stepWordInstr prog dataBits M witBits wLen s1 =
        Sum.inr { s1 with pc := off + 4 } := by
      simp [stepWordInstr, hpc1, hi0, hW1s1, hnz]
    let s2 : WordState 16 := { s1 with pc := off + 4 }
    have hi1 : prog[off + 4]? = some .accept := by
      have hget := relocatesTo_get hrelIf (i := 1) (by simp [ifRegNzProg])
      simpa [ifRegNzProg, shiftBlock, shiftWordInstr] using hget
    have hstep1 : stepWordInstr prog dataBits M witBits wLen s2 = Sum.inl true := by
      simp [stepWordInstr, s2, hi1]
    have c1 : HaltsWith prog dataBits M witBits wLen maxW maxMem s2 true (1 + remFuel) :=
      haltsWith_mono (by omega : 1 ≤ 1 + remFuel)
        ⟨⟨.accept, hi1, trivial, by rw [hstep1]; trivial⟩, by simp [execWordExact, hstep1]⟩
    have hinv2 : WordStateInv M wLen maxW maxMem s2 :=
      ⟨hinv1.1, hinv1.2.1, hinv1.2.2.1, hinv1.2.2.2.1, hinv1.2.2.2.2.1, hinv1.2.2.2.2.2.1,
        fun h => by dsimp only [s2] at h; omega⟩
    have c0 := haltsWith_step (ins := .jz mRegT2 (off + 6) (off + 4)) (hpc1 ▸ hi0) hsafe0 hstep0
      ⟨hinv2.1, hinv2.2.1⟩ c1
    exact haltsWith_mono (by omega) c0

private theorem codeWords_mem_lt {code : List MiniInstr} {W0 maxImm : ℕ}
    (h5W : 5 ≤ W0) (hImm : ∀ ins ∈ code, ins.imm ≤ maxImm) (hImmW : maxImm < 2 ^ W0) :
    ∀ w ∈ codeWords code, w < 2 ^ W0 := by
  induction code with
  | nil => intro _ hw; simp [codeWords] at hw
  | cons ins rest ih =>
    intro w hw
    simp only [codeWords, List.mem_cons] at hw
    rcases hw with rfl | rfl | hrest
    · have h30 : 30 < 2 ^ W0 := lt_of_lt_of_le (by decide : 30 < 2 ^ 5)
        (Nat.pow_le_pow_right (by decide) h5W)
      have hlt := miniOp_toNat_lt ins.op
      omega
    · exact lt_of_le_of_lt (hImm ins (by simp)) hImmW
    · exact ih (fun i hi => hImm i (by simp [hi])) w hrest

private theorem codeWords_lt_two_pow {code : List MiniInstr} {W0 maxImm : ℕ}
    (h5W : 5 ≤ W0) (hImm : ∀ ins ∈ code, ins.imm ≤ maxImm) (hImmW : maxImm < 2 ^ W0) :
    ∀ w ∈ 0 :: 0 :: codeWords code, w < 2 ^ W0 := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw1
  · exact Nat.two_pow_pos W0
  · rcases List.mem_cons.mp hw1 with rfl | hw2
    · exact Nat.two_pow_pos W0
    · exact codeWords_mem_lt h5W hImm hImmW w hw2

def miniSetupProg (code : List MiniInstr) : List (WordInstr 16) :=
  seqProg [.dataReset 1]
    (seqProg [.copy mRegT1 mRegM 1]
      (seqProg (loadWordsProg mRegT1 (0 :: 0 :: codeWords code))
        (seqProg [.copy mRegWitBase mRegT1 1]
          (seqProg copyWitMemProg
            (seqProg (seqProg [.copy mRegT2 mRegM 1] [.memStore mRegT2 mRegT1 1])
              initRegsProg)))))

private theorem blockOk_miniSetup {dataBits : ℕ → Bool} {M wLen W0 : ℕ}
    {witBits : ℕ → Bool} {code : List MiniInstr} {maxMem maxImm : ℕ}
    (h5W : 5 ≤ W0) (hMaxMem : M + 2 + 2 * code.length + wLen + 4 ≤ maxMem)
    (hMaxW : maxMem < 2 ^ W0)
    (hImm : ∀ ins ∈ code, ins.imm ≤ maxImm) (hImmW : maxImm < 2 ^ W0) :
    BlockOk (miniSetupProg code) dataBits M witBits wLen W0 maxMem
      (fun st => st.width = W0 ∧
        st.mem = List.ofFn (fun j : Fin M => if dataBits j.1 then 1 else 0) ∧
        st.witHead = 1 ∧ st.regs mRegM = M ∧ st.regs mRegWLen = wLen)
      (fun _ st' => MiniVMInv M wLen W0 witBits code
        (miniInitState dataBits witBits M wLen code) st' ∧ st'.regs mRegRun = 1)
      (fun _ => (2 + 2 * code.length) * (3 * W0 + 8) + 25 + (wLen + 2) * 8 + 15) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hw1, hmem1, hwh1, hm1, hwl1⟩ hcont
  have h1W : 1 ≤ W0 := by omega
  have h1lt : 1 < 2 ^ W0 := lt_of_le_of_lt h1W (Nat.lt_pow_self (by decide))
  let dataL := List.ofFn (fun j : Fin M => if dataBits j.1 then 1 else 0)
  have hdataLen : dataL.length = M := List.length_ofFn
  let ws := 0 :: 0 :: codeWords code
  have hwsLen : ws.length = 2 + 2 * code.length := by simp [ws, codeWords_length]; omega
  have hwsLt : ∀ w ∈ ws, w < 2 ^ W0 := codeWords_lt_two_pow h5W hImm hImmW
  have hSetupLen : (miniSetupProg code).length =
      2 + (loadWordsProg mRegT1 ws).length + 1 + copyWitMemProg.length + 2 +
      initRegsProg.length := by
    simp [miniSetupProg, ws, seqProg_length]; omega
  have hrel_dr := relocatesTo_seq_left hrel
  have hrel_r1 := relocatesTo_seq_right hrel
  have hlen_dr : off + 1 < prog.length := by rw [hSetupLen] at hlen; omega
  refine haltsWith_mono (by dsimp only; omega)
    (blockOk_dataReset prog off st b
      ((2 + 2 * code.length) * (3 * W0 + 8) + 25 + (wLen + 2) * 8 + 14 + remFuel)
      hrel_dr hlen_dr hpc hinv (by dsimp only; rw [hw1]; exact h1W)
      (fun s1b hpc1b hinv1b hs1b => ?_))
  have hs1b_w : s1b.width = W0 := by rw [hs1b]; exact hw1
  have hs1b_dh : s1b.dataHead = 1 := by rw [hs1b]
  have hs1b_wh : s1b.witHead = 1 := by rw [hs1b]; exact hwh1
  have hs1b_mem : s1b.mem = dataL := by rw [hs1b]; exact hmem1
  have hs1b_m : s1b.regs mRegM = M := by rw [hs1b]; exact hm1
  have hs1b_wl : s1b.regs mRegWLen = wLen := by rw [hs1b]; exact hwl1
  have hrel_cp1 := relocatesTo_seq_left hrel_r1
  have hrel_r2 := relocatesTo_seq_right hrel_r1
  have hlen_cp1 : off + 1 + 1 < prog.length := by rw [hSetupLen] at hlen; omega
  refine haltsWith_mono (by dsimp only; omega)
    (blockOk_copy mRegT1 mRegM prog (off + 1) s1b b
      ((2 + 2 * code.length) * (3 * W0 + 8) + 25 + (wLen + 2) * 8 + 13 + remFuel)
      hrel_cp1 hlen_cp1 (by simpa using hpc1b) hinv1b (by dsimp only; rw [hs1b_w]; exact h1W)
      (fun s2 hpc2 hinv2 hs2 => ?_))
  have hs2_w : s2.width = W0 := by rw [hs2]; exact hs1b_w
  have hs2_dh : s2.dataHead = 1 := by rw [hs2]; exact hs1b_dh
  have hs2_mem : s2.mem = dataL := by rw [hs2]; exact hs1b_mem
  have hs2_m : s2.regs mRegM = M := by
    rw [hs2]; dsimp only; rw [Function.update_of_ne (by decide), hs1b_m]
  have hs2_wl : s2.regs mRegWLen = wLen := by
    rw [hs2]; dsimp only; rw [Function.update_of_ne (by decide), hs1b_wl]
  have hs2_t1 : s2.regs mRegT1 = dataL.length := by
    rw [hs2]; dsimp only; rw [Function.update_self, hs1b_m, hdataLen]
  have hLoadW := blockOk_loadWords mRegT1 (by decide) (by decide) ws W0 hwsLt
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := W0) (maxMem := maxMem)
  have hrel_lw := relocatesTo_seq_left hrel_r2
  have hrel_r3 := relocatesTo_seq_right hrel_r2
  have hlen_lw : off + 1 + 1 + (loadWordsProg mRegT1 ws).length < prog.length := by
    rw [hSetupLen] at hlen; omega
  refine haltsWith_mono (by dsimp only; rw [hwsLen]; omega)
    (hLoadW prog (off + 1 + 1) s2 b (25 + (wLen + 2) * 8 + 13 + remFuel)
      hrel_lw hlen_lw (by simpa [Nat.add_assoc] using hpc2) hinv2
      ⟨hs2_w, h1W, by rw [hs2_mem, hs2_t1],
        by rw [hs2_mem, hdataLen, hwsLen]; omega,
        by rw [hs2_mem, hdataLen, hwsLen]; exact lt_of_le_of_lt (by omega) hMaxW⟩
      (fun s3 hpc3 hinv3 ⟨w3, dh3, _, m3, t1_3, pres3⟩ => ?_))
  have hs3_m : s3.regs mRegM = M :=
    (pres3 mRegM (by decide) (by decide) (by decide)).trans hs2_m
  have hs3_wl : s3.regs mRegWLen = wLen :=
    (pres3 mRegWLen (by decide) (by decide) (by decide)).trans hs2_wl
  have hrel_wb := relocatesTo_seq_left hrel_r3
  have hrel_r4 := relocatesTo_seq_right hrel_r3
  let oWb := off + 1 + 1 + (loadWordsProg mRegT1 ws).length
  have hlen_wb : oWb + 1 < prog.length := by rw [hSetupLen] at hlen; dsimp only [oWb]; omega
  refine haltsWith_mono (by dsimp only; omega)
    (blockOk_copy mRegWitBase mRegT1 prog oWb s3 b (25 + (wLen + 2) * 8 + 12 + remFuel)
      hrel_wb hlen_wb (by dsimp only [oWb]; rw [hpc3]) hinv3
      (by dsimp only; rw [w3]; exact h1W) (fun s4 hpc4 hinv4 hs4 => ?_))
  have hs4_w : s4.width = W0 := by rw [hs4]; exact w3
  have hs4_dh : s4.dataHead = 1 := by rw [hs4]; exact dh3.trans hs2_dh
  have hs4_mem : s4.mem = dataL ++ ws := by rw [hs4]; exact m3.trans (by rw [hs2_mem])
  have hs4_m : s4.regs mRegM = M := by
    rw [hs4]; dsimp only; rw [Function.update_of_ne (by decide), hs3_m]
  have hs4_wl : s4.regs mRegWLen = wLen := by
    rw [hs4]; dsimp only; rw [Function.update_of_ne (by decide), hs3_wl]
  have hs4_t1 : s4.regs mRegT1 = (dataL ++ ws).length := by
    rw [hs4]; dsimp only
    rw [Function.update_of_ne (by decide), t1_3, hs2_mem, List.length_append]
  have hs4_wb : s4.regs mRegWitBase = M + 2 + 2 * code.length := by
    rw [hs4]; dsimp only; rw [Function.update_self, t1_3, hs2_mem, hdataLen, hwsLen]; omega
  have hrel_cw := relocatesTo_seq_left hrel_r4
  have hrel_r5 := relocatesTo_seq_right hrel_r4
  have hlen_cw : oWb + 1 + copyWitMemProg.length < prog.length := by
    rw [hSetupLen] at hlen; dsimp only [oWb]; omega
  have hCwMem : (dataL ++ ws).length + wLen ≤ maxMem := by
    rw [List.length_append, hdataLen, hwsLen]; omega
  have hCwLt : (dataL ++ ws).length + wLen + 1 < 2 ^ W0 := by
    rw [List.length_append, hdataLen, hwsLen]
    exact lt_of_le_of_lt (by omega) hMaxW
  have hCw := blockOk_copyWitMem (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0)
    (base := dataL ++ ws) (witBits := witBits) (maxW := W0) (maxMem := maxMem)
    hCwMem hCwLt h1W
  refine haltsWith_mono (by dsimp only; omega)
    (hCw prog (oWb + 1) s4 b (12 + remFuel)
      hrel_cw hlen_cw (by simpa [oWb, Nat.add_assoc] using hpc4) hinv4
      ⟨hs4_w, hs4_dh, hs4_mem, hs4_m, hs4_wl, hs4_t1⟩
      (fun s5 hpc5 hinv5 ⟨w5, dh5, wh5, m5, hm5, hwl5, ht1_5, pres5⟩ => ?_))
  have hs5_wb : s5.regs mRegWitBase = M + 2 + 2 * code.length :=
    (pres5 mRegWitBase (by decide) (by decide) (by decide) (by decide)).trans hs4_wb
  have hm5_len : s5.mem.length = M + 2 + 2 * code.length + wLen := by
    rw [m5, List.length_append, List.length_append, hdataLen, hwsLen, List.length_ofFn]; omega
  have hrel_st := relocatesTo_seq_left hrel_r5
  have hrel_ir := relocatesTo_seq_right hrel_r5
  let oSt := oWb + 1 + copyWitMemProg.length
  have hlen_st : oSt + 2 < prog.length := by rw [hSetupLen] at hlen; dsimp only [oSt, oWb]; omega
  have hStoreLen : BlockOk (seqProg [.copy mRegT2 mRegM 1] [.memStore mRegT2 mRegT1 1])
      dataBits M witBits wLen W0 maxMem
      (fun s => 1 ≤ s.width ∧ s.regs mRegM < s.mem.length)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs mRegT2 0
        mem := s.mem.set (s.regs mRegM) (s.regs mRegT1) })
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨sa, hsa, hsb⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy mRegT2 mRegM))
        (blockOk_memStore mRegT2 mRegT1 (by decide))
        (fun s sa ⟨hw, hmLt⟩ hsa => by
          rw [hsa]; dsimp only; rw [Function.update_self]; exact ⟨hw, hmLt⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hsb, hsa]; dsimp only
    simp only [Function.update_self, Function.update_of_ne (by decide : mRegT1 ≠ mRegT2)]
    congr 1; funext r
    by_cases hr : r = mRegT2
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  refine haltsWith_mono (by dsimp only; omega)
    (hStoreLen prog oSt s5 b (10 + remFuel)
      hrel_st hlen_st (by simpa [oSt, oWb, Nat.add_assoc] using hpc5) hinv5
      ⟨w5 ▸ h1W, by rw [hm5, hm5_len]; omega⟩ (fun s6 hpc6 hinv6 hs6 => ?_))
  have hm6_eq : s6.mem = (miniInitState dataBits witBits M wLen code).mem := by
    rw [hs6]; dsimp only; rw [hm5, m5, ht1_5, List.length_append, hdataLen, hwsLen]
    simpa only [ws, dataL, miniInitState, List.length_ofFn, Nat.add_assoc,
      List.cons_append, List.nil_append, List.append_assoc] using
      list_set_initMem dataL (codeWords code)
        (List.ofFn (fun j : Fin wLen => if witBits j.1 then 1 else 0))
        (M + 2 + 2 * code.length + wLen)
  have hlen_ir : oSt + 2 + initRegsProg.length < prog.length := by
    rw [hSetupLen] at hlen; dsimp only [oSt, oWb]; omega
  have hIr := blockOk_initRegs (dataBits := dataBits) (M := M) (witBits := witBits)
    (wLen := wLen) (maxW := W0) (maxMem := maxMem)
  have hstLen : (seqProg [.copy mRegT2 mRegM 1] [.memStore mRegT2 mRegT1 1]).length = 2 := rfl
  refine haltsWith_mono (by dsimp only; omega)
    (hIr prog (oSt + 2) s6 b remFuel
      hrel_ir hlen_ir (by simpa [oSt, oWb, hstLen, Nat.add_assoc] using hpc6) hinv6
      ⟨by rw [hs6]; exact w5 ▸ h1W, by rw [hs6, w5]; exact h1lt⟩
      (fun s7 hpc7 hinv7 ⟨w7, dh7, wh7, m7, pc7, sp7, csp7, run7, pres7⟩ => ?_))
  have hs7_vm : MiniVMInv M wLen W0 witBits code
      (miniInitState dataBits witBits M wLen code) s7 := by
    refine ⟨w7.trans (by rw [hs6]; exact w5), h1W, dh7.trans (by rw [hs6]; exact dh5),
      wh7.trans (by rw [hs6]; exact wh5), ?_, ?_, pc7, sp7, csp7, ?_, m7.trans hm6_eq,
      miniMemInv_init dataBits witBits M wLen code⟩
    · rw [pres7 mRegM (by decide) (by decide) (by decide) (by decide), hs6]; dsimp only
      rw [Function.update_of_ne (by decide), hm5]
    · rw [pres7 mRegWLen (by decide) (by decide) (by decide) (by decide), hs6]; dsimp only
      rw [Function.update_of_ne (by decide), hwl5]
    · rw [pres7 mRegWitBase (by decide) (by decide) (by decide) (by decide), hs6]; dsimp only
      rw [Function.update_of_ne (by decide), hs5_wb]
  exact hcont s7 (by dsimp only [oSt, oWb] at hpc7; rw [hSetupLen]; omega) hinv7 ⟨hs7_vm, run7⟩

/-- Compiled `WordRAM` program simulating any fixed `MiniVM` bytecode program `code` on input
`x` (`0..M-1`) and witness `w` (`wLen`). -/
def miniProgOfCode (code : List MiniInstr) : List (WordInstr 16) :=
  seqProg startupPhase0Prog
    (seqProg (miniSetupProg code) (seqProg miniVMInterpProg tailHaltsProg)) ++ [.reject]

theorem miniVM_to_runVM {code : List MiniInstr} {r T : ℕ}
    (hr : progTotalBits ((miniProgOfCode code).length * wordStride 16) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen maxMem maxImm T_mini rem : ℕ)
    (b : Bool)
    (hmaxMem : M + 2 + 2 * code.length + wLen + 4 ≤ maxMem)
    (hmaxW : maxMem < 2 ^ targetW M)
    (hImm : ∀ ins ∈ code, ins.imm ≤ maxImm)
    (hImmW : maxImm < 2 ^ targetW M)
    (hT : usedTapeLen 16 (targetW M) maxMem ≤ T)
    (hRej : M < 4 ∨ witBound M < wLen → b = false)
    (hValid : 4 ≤ M ∧ wLen ≤ witBound M →
      MiniExecSafe (targetW M) maxMem M wLen code T_mini
        (miniInitState dataBits witBits M wLen code) ∧
      execMiniExact M wLen code T_mini (miniInitState dataBits witBits M wLen code) = some b)
    (hrem : (10500 + (M + 2) * 30 + (targetW M + 1) * 5100 + (witBound M + 2) * 7 +
        (2 + 2 * code.length) * (3 * targetW M + 8) + 25 + (wLen + 2) * 8 +
        (T_mini + 1) * (miniStepBound (targetW M) maxMem maxImm + 2) + 20) *
      wordExecStepBound 16 (targetW M) maxMem M wLen ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r)
        (encodeProgList ((miniProgOfCode code).length * wordStride 16)
          (compileWordTrans (miniProgOfCode code))))
      ((miniProgOfCode code).length * wordStride 16) dataBits M witBits wLen rem
      ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩ = b := by
  let prog := miniProgOfCode code
  let mainProg := seqProg startupPhase0Prog
    (seqProg (miniSetupProg code) (seqProg miniVMInterpProg tailHaltsProg))
  have hMainRel : RelocatesTo mainProg prog 0 := by
    refine ⟨by simp [prog, mainProg, miniProgOfCode], fun i hi => ?_⟩
    simp only [Nat.zero_add, shiftWordInstr_zero, prog, mainProg, miniProgOfCode]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hMainLen : mainProg.length < prog.length := by simp [prog, mainProg, miniProgOfCode]
  have hMainLenEq : mainProg.length = startupPhase0Prog.length + (miniSetupProg code).length +
      miniVMInterpProg.length + tailHaltsProg.length := by
    simp [mainProg, seqProg_length]; omega
  let W0 := targetW M
  have hW0_ge : 3900 ≤ W0 := targetW_ge_3900 M
  have h5W : 5 ≤ W0 := by omega
  have h1W : 1 ≤ W0 := by omega
  let st0 : WordState 16 := ⟨0, 0, fun _ => 0, [], 0, 0⟩
  have hinv0 : WordStateInv M wLen W0 maxMem st0 :=
    ⟨Nat.zero_le _, Nat.zero_le _, fun _ => by simp [st0], fun _ hx => by simp [st0] at hx,
      Nat.zero_le _, Nat.zero_le _, fun _ => rfl⟩
  have hrel0 : RelocatesTo startupPhase0Prog prog 0 := relocatesTo_seq_left hMainRel
  have hrel1 : RelocatesTo (seqProg (miniSetupProg code) (seqProg miniVMInterpProg tailHaltsProg))
      prog startupPhase0Prog.length := by simpa using relocatesTo_seq_right hMainRel
  have hrelSetup := relocatesTo_seq_left hrel1
  have hrel2 := relocatesTo_seq_right hrel1
  have hrelInterp := relocatesTo_seq_left hrel2
  have hrelTail := relocatesTo_seq_right hrel2
  have hlen0 : 0 + startupPhase0Prog.length < prog.length := by omega
  have hlenSetup : startupPhase0Prog.length + (miniSetupProg code).length < prog.length := by omega
  let oInterp := startupPhase0Prog.length + (miniSetupProg code).length
  have hlenInterp : oInterp + miniVMInterpProg.length < prog.length := by
    dsimp only [oInterp]; omega
  let oTail := oInterp + miniVMInterpProg.length
  have hlenTail : oTail + tailHaltsProg.length < prog.length := by
    dsimp only [oTail, oInterp]; omega
  let rem1 := (2 + 2 * code.length) * (3 * W0 + 8) + 25 + (wLen + 2) * 8 +
    (T_mini + 1) * (miniStepBound W0 maxMem maxImm + 2) + 20
  have hHalts : HaltsWith prog dataBits M witBits wLen W0 maxMem st0 b
      (10500 + (M + 2) * 30 + (W0 + 1) * 5100 + (witBound M + 2) * 7 + rem1) := by
    refine startupPhase0_ok (dataBits := dataBits) (M := M) (witBits := witBits)
      (wLen := wLen) (maxW := W0) (maxMem := maxMem) (le_refl W0) (by omega)
      hrel0 hlen0 rfl hinv0 ⟨rfl, rfl, rfl⟩ hRej
      (fun s1 hpc1 hinv1 ⟨hM4, hwLen, hw1, hmem1, hwh1, hm1, hwl1, _⟩ => ?_)
    obtain ⟨hSafe0, hExec0⟩ := hValid ⟨hM4, hwLen⟩
    have hPickMax : ∀ ins ∈ code, ins.op = .pick → ins.imm ≤ maxImm :=
      fun ins hins _ => hImm ins hins
    have hSetup := blockOk_miniSetup (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0)
      (witBits := witBits) (code := code) (maxMem := maxMem) (maxImm := maxImm)
      h5W hmaxMem hmaxW hImm hImmW
    have hInterp := blockOk_miniVMInterp (dataBits := dataBits) (M := M) (wLen := wLen) (W0 := W0)
      (witBits := witBits) (code := code)
      (ms0 := miniInitState dataBits witBits M wLen code) (maxW := W0) (maxMem := maxMem)
      (maxImm := maxImm) (T_mini := T_mini) (b := b) h5W hmaxW hPickMax hSafe0 hExec0
    refine haltsWith_mono (by dsimp only [rem1]; omega)
      (hSetup prog startupPhase0Prog.length s1 b
        ((T_mini + 1) * (miniStepBound W0 maxMem maxImm + 2) + 5)
        hrelSetup hlenSetup (by simpa using hpc1) hinv1 ⟨hw1, hmem1, hwh1, hm1, hwl1⟩
        (fun s7 hpc7 hinv7 ⟨hs7_vm, run7⟩ =>
          hInterp prog oInterp s7 b 5 hrelInterp hlenInterp
            (by simpa [oInterp] using hpc7) hinv7 ⟨hs7_vm, run7⟩
            (fun s8 hpc8 hinv8 ⟨_, hw8, _, _, hm8, hmm8, hm1lt8, hslot8⟩ =>
              haltsWith_mono (by omega)
                (tailHaltsProg_halts (remFuel := 0) h1W
                  (by simpa [oTail, oInterp, Nat.add_assoc] using hrelTail)
                  hlenTail (by simpa [oTail] using hpc8) hinv8
                  ⟨hw8, hm8, hm1lt8, lt_of_lt_of_le (by omega : M + 1 < s8.mem.length)
                    (le_of_lt (lt_of_le_of_lt hmm8 hmaxW)), hslot8⟩))))
  exact wordRAM_init_to_runVM prog hr dataBits M witBits wLen W0 maxMem hT
    _ rem b st0 rfl hHalts.1 hHalts.2 (by
      have := Nat.mul_le_mul_right (wordExecStepBound 16 W0 maxMem M wLen)
        (show 10500 + (M + 2) * 30 + (W0 + 1) * 5100 + (witBound M + 2) * 7 + rem1 ≤
            10500 + (M + 2) * 30 + (targetW M + 1) * 5100 + (witBound M + 2) * 7 +
            (2 + 2 * code.length) * (3 * targetW M + 8) + 25 + (wLen + 2) * 8 +
            (T_mini + 1) * (miniStepBound (targetW M) maxMem maxImm + 2) + 20 by
          dsimp only [rem1, W0]; omega)
      exact le_trans this hrem)

end WordRAMBridge

end Superlinear.ComputationBridge.MiniCEK
