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
# Whole-Program Entry Trampoline for `MiniVM`

`miniInitState` starts executing at `pc = 0` with empty value and call stacks, while every linked
`MiniSubSpec` library is rooted at address `0`. This file provides the fixed 15-instruction root
block `mainTrampoline` (linked first by `CoreSubroutines.coreLib1`): it computes `codeLen - 1`
from `mem[M]`, `dataLen` and `witLen`, overwrites its own call frame with that address and `ret`s
into the final code slot, which holds `jmp mainEntry`.

Main results:
* `miniHaltsWith_trampoline`: 16 exact steps from `miniInitState` to `pc = mainEntry`.
* `mainProgram lib blk`: `lib ++ (blk; jz; haltAccept; haltReject) ++ [jmp lib.length]`.
* `miniHaltsWith_mainProgram`: whole-program `MiniHaltsWith` from a `MiniExecBlockOk` spec of the
  main block leaving `[if b then 1 else 0]` on the value stack.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.MiniEntry

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib

section Trampoline

/-- Root block at `pc = 0`: `call 1; A := memLen - 2; T := ((memLen - M - wLen) >>> 1) - 6;
mem[A] := T; ret`. -/
def mainTrampoline : List MiniInstr :=
  [⟨.call, 1⟩, ⟨.memLen, 0⟩, ⟨.pushConst, 2⟩, ⟨.sub, 0⟩, ⟨.memLen, 0⟩, ⟨.dataLen, 0⟩,
    ⟨.sub, 0⟩, ⟨.witLen, 0⟩, ⟨.sub, 0⟩, ⟨.pushConst, 1⟩, ⟨.shr, 0⟩, ⟨.pushConst, 6⟩,
    ⟨.sub, 0⟩, ⟨.store, 0⟩, ⟨.ret, 0⟩]

theorem mainTrampoline_length : mainTrampoline.length = 15 := rfl

/-- Memory after appending cells `e` to `m0` with `mem[M]` tracking the length. -/
def trMem (m0 : List ℕ) (M : ℕ) (e : List ℕ) : List ℕ :=
  m0.set M (m0.length + e.length) ++ e

/-- The 26 cells appended by the trampoline before the `store`. -/
def trExt (L M wLen : ℕ) : List ℕ :=
  [1, 0, L + 2, 0, 2, L + 2, L + 2 - 2, 0, L + 8, L + 6, M, L + 8, L + 8 - M, L + 6, wLen,
    L + 12, L + 8 - M - wLen, L + 6, 1, L + 16, (L + 8 - M - wLen) >>> 1, L + 6, 6, L + 20,
    (L + 8 - M - wLen) >>> 1 - 6, L + 6]

/-- Return address written into the trampoline call frame (`= codeLen - 1`). -/
def trTarget (L M wLen : ℕ) : ℕ := (L + 8 - M - wLen) >>> 1 - 6

/-- Appended cells after the `store`. -/
def trEndExt (L M wLen : ℕ) : List ℕ := (trExt L M wLen).set 0 (trTarget L M wLen)

/-- Intermediate trampoline state with the first `n` appended cells. -/
def trSt (m0 : List ℕ) (M wLen pc sp csp n : ℕ) : MiniState :=
  ⟨pc, sp, csp, trMem m0 M ((trExt m0.length M wLen).take n)⟩

theorem trMem_length (m0 : List ℕ) (M : ℕ) (e : List ℕ) :
    (trMem m0 M e).length = m0.length + e.length := by
  simp [trMem]

theorem trMem_getD (m0 : List ℕ) (M : ℕ) (e : List ℕ) (i : ℕ) :
    (trMem m0 M e).getD (m0.length + i) 0 = e.getD i 0 := by
  unfold trMem
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

theorem trMem_push {m0 : List ℕ} {M : ℕ} (hM : M < m0.length) (e : List ℕ) (a b : ℕ) :
    (trMem m0 M e ++ [a, b]).set M ((trMem m0 M e ++ [a, b]).length) =
      trMem m0 M (e ++ [a, b]) := by
  unfold trMem
  rw [List.append_assoc,
    List.set_append_left (s := m0.set M (m0.length + e.length)) M _ (by simpa using hM),
    List.set_set]
  simp

theorem m0_push {m0 : List ℕ} {M : ℕ} (hM : M < m0.length) (a b : ℕ) :
    (m0 ++ [a, b]).set M ((m0 ++ [a, b]).length) = trMem m0 M [a, b] := by
  unfold trMem
  rw [List.set_append_left (s := m0) M _ hM]
  simp

theorem trMem_set (m0 : List ℕ) (M : ℕ) (e : List ℕ) (i v : ℕ) :
    (trMem m0 M e).set (m0.length + i) v = trMem m0 M (e.set i v) := by
  unfold trMem
  rw [List.set_append_right (s := m0.set M (m0.length + e.length)) (m0.length + i) v (by simp)]
  simp

theorem trMem_getElem?_lt {m0 : List ℕ} {M j : ℕ} (e : List ℕ) (hj : j < m0.length)
    (hjM : j ≠ M) : (trMem m0 M e)[j]? = m0[j]? := by
  unfold trMem
  rw [List.getElem?_append_left (by simpa using hj), List.getElem?_set_ne (Ne.symm hjM)]

theorem getBang_of_get {code : List MiniInstr} {k : ℕ} {ins : MiniInstr}
    (h : code[k]? = some ins) : code[k]! = ins := by
  rw [List.getElem!_eq_getElem?_getD, h]; rfl

/-! ### One-step semantics on `trMem` states -/

theorem step_call0 {M wLen : ℕ} {code : List MiniInstr} {m0 : List ℕ} (hM : M < m0.length)
    (hf : code[0]? = some ⟨.call, 1⟩) :
    stepMini M wLen code ⟨0, 0, 0, m0⟩ = Sum.inr ⟨1, 0, m0.length, trMem m0 M [1, 0]⟩ := by
  simp only [stepMini, hf, miniCallPush, m0_push hM]

theorem step_memLen {M wLen pc sp csp imm : ℕ} {code : List MiniInstr} {m0 e : List ℕ}
    (hM : M < m0.length) (hf : code[pc]? = some ⟨.memLen, imm⟩) :
    stepMini M wLen code ⟨pc, sp, csp, trMem m0 M e⟩ =
      Sum.inr ⟨pc + 1, m0.length + e.length, csp,
        trMem m0 M (e ++ [m0.length + e.length, sp])⟩ := by
  simp only [stepMini, hf, miniPush, trMem_length, trMem_push hM]

theorem step_pushConst {M wLen pc sp csp imm : ℕ} {code : List MiniInstr} {m0 e : List ℕ}
    (hM : M < m0.length) (hf : code[pc]? = some ⟨.pushConst, imm⟩) :
    stepMini M wLen code ⟨pc, sp, csp, trMem m0 M e⟩ =
      Sum.inr ⟨pc + 1, m0.length + e.length, csp, trMem m0 M (e ++ [imm, sp])⟩ := by
  simp only [stepMini, hf, miniPush, trMem_length, trMem_push hM]

theorem step_dataLen {M wLen pc sp csp imm : ℕ} {code : List MiniInstr} {m0 e : List ℕ}
    (hM : M < m0.length) (hf : code[pc]? = some ⟨.dataLen, imm⟩) :
    stepMini M wLen code ⟨pc, sp, csp, trMem m0 M e⟩ =
      Sum.inr ⟨pc + 1, m0.length + e.length, csp, trMem m0 M (e ++ [M, sp])⟩ := by
  simp only [stepMini, hf, miniPush, trMem_length, trMem_push hM]

theorem step_witLen {M wLen pc sp csp imm : ℕ} {code : List MiniInstr} {m0 e : List ℕ}
    (hM : M < m0.length) (hf : code[pc]? = some ⟨.witLen, imm⟩) :
    stepMini M wLen code ⟨pc, sp, csp, trMem m0 M e⟩ =
      Sum.inr ⟨pc + 1, m0.length + e.length, csp, trMem m0 M (e ++ [wLen, sp])⟩ := by
  simp only [stepMini, hf, miniPush, trMem_length, trMem_push hM]

theorem step_sub {M wLen pc csp imm i j a b sp2 : ℕ} {code : List MiniInstr} {m0 e : List ℕ}
    (hM : M < m0.length) (hf : code[pc]? = some ⟨.sub, imm⟩)
    (hb : e.getD i 0 = b) (hn : e.getD (i + 1) 0 = m0.length + j)
    (ha : e.getD j 0 = a) (hn2 : e.getD (j + 1) 0 = sp2) :
    stepMini M wLen code ⟨pc, m0.length + i, csp, trMem m0 M e⟩ =
      Sum.inr ⟨pc + 1, m0.length + e.length, csp, trMem m0 M (e ++ [a - b, sp2])⟩ := by
  simp only [stepMini, hf, miniPop, miniPush, Nat.add_assoc, trMem_getD, hb, hn, ha, hn2,
    trMem_length, trMem_push hM]

theorem step_shr {M wLen pc csp imm i j a b sp2 : ℕ} {code : List MiniInstr} {m0 e : List ℕ}
    (hM : M < m0.length) (hf : code[pc]? = some ⟨.shr, imm⟩)
    (hb : e.getD i 0 = b) (hn : e.getD (i + 1) 0 = m0.length + j)
    (ha : e.getD j 0 = a) (hn2 : e.getD (j + 1) 0 = sp2) :
    stepMini M wLen code ⟨pc, m0.length + i, csp, trMem m0 M e⟩ =
      Sum.inr ⟨pc + 1, m0.length + e.length, csp, trMem m0 M (e ++ [a >>> b, sp2])⟩ := by
  simp only [stepMini, hf, miniPop, miniPush, Nat.add_assoc, trMem_getD, hb, hn, ha, hn2,
    trMem_length, trMem_push hM]

theorem step_store {M wLen pc csp imm i j k val sp2 : ℕ} {code : List MiniInstr}
    {m0 e : List ℕ} (hf : code[pc]? = some ⟨.store, imm⟩)
    (hv : e.getD i 0 = val) (hn : e.getD (i + 1) 0 = m0.length + j)
    (ha : e.getD j 0 = m0.length + k) (hn2 : e.getD (j + 1) 0 = sp2) :
    stepMini M wLen code ⟨pc, m0.length + i, csp, trMem m0 M e⟩ =
      Sum.inr ⟨pc + 1, sp2, csp, trMem m0 M (e.set k val)⟩ := by
  simp only [stepMini, hf, miniPop, Nat.add_assoc, trMem_getD, hv, hn, ha, hn2, trMem_set]

theorem step_ret {M wLen pc sp imm i rp csp2 : ℕ} {code : List MiniInstr} {m0 e : List ℕ}
    (hf : code[pc]? = some ⟨.ret, imm⟩)
    (hr : e.getD i 0 = rp) (hn : e.getD (i + 1) 0 = csp2) :
    stepMini M wLen code ⟨pc, sp, m0.length + i, trMem m0 M e⟩ =
      Sum.inr ⟨rp, sp, csp2, trMem m0 M e⟩ := by
  simp only [stepMini, hf, miniCallPop, Nat.add_assoc, trMem_getD, hr, hn]

theorem step_jmp {M wLen E : ℕ} {code : List MiniInstr} {s : MiniState}
    (hf : code[s.pc]? = some ⟨.jmp, E⟩) :
    stepMini M wLen code s = Sum.inr { s with pc := E } := by
  simp only [stepMini, hf]

/-! ### One-step safety on `trMem` states -/

theorem safe_call0 {W maxMem M wLen : ℕ} {code : List MiniInstr} {m0 : List ℕ}
    (hL : M + 2 + 2 * code.length + wLen ≤ m0.length) (hC : 1 ≤ code.length)
    (hmax : m0.length + 4 ≤ maxMem) (hW : m0.length < 2 ^ W)
    (hb : code[0]! = ⟨.call, 1⟩) :
    MiniStepSafe W maxMem M wLen code ⟨0, 0, 0, m0⟩ := by
  refine ⟨hL, by change 0 < code.length; omega, by change 0 + 1 < 2 ^ W; omega, hmax, hW, ?_⟩
  rw [hb]
  change 1 < 2 ^ W ∧ m0.length + 2 ≤ maxMem
  omega

theorem safe_push_tr {W maxMem M wLen pc sp csp imm : ℕ} {code : List MiniInstr}
    {m0 e : List ℕ} {op : MiniOp}
    (hop : op = .memLen ∨ op = .pushConst ∨ op = .dataLen ∨ op = .witLen)
    (hL : M + 2 + 2 * code.length + wLen ≤ m0.length) (hpc : pc < code.length)
    (hpcW : pc + 1 < 2 ^ W) (hmax : m0.length + e.length + 4 ≤ maxMem)
    (hW : m0.length + e.length < 2 ^ W) (himm : imm < 2 ^ W) (hMW : M < 2 ^ W)
    (hwW : wLen < 2 ^ W) (hb : code[pc]! = ⟨op, imm⟩) :
    MiniStepSafe W maxMem M wLen code ⟨pc, sp, csp, trMem m0 M e⟩ := by
  have hlen := trMem_length m0 M e
  refine ⟨by change _ ≤ (trMem m0 M e).length; omega, hpc, hpcW,
    by change (trMem m0 M e).length + 4 ≤ maxMem; omega,
    by change (trMem m0 M e).length < 2 ^ W; omega, ?_⟩
  rw [hb]
  rcases hop with rfl | rfl | rfl | rfl
  · change (trMem m0 M e).length + 2 ≤ maxMem; omega
  · change imm < 2 ^ W ∧ (trMem m0 M e).length + 2 ≤ maxMem; omega
  · change M < 2 ^ W ∧ (trMem m0 M e).length + 2 ≤ maxMem; omega
  · change wLen < 2 ^ W ∧ (trMem m0 M e).length + 2 ≤ maxMem; omega

theorem safe_binop_tr {W maxMem M wLen pc csp imm i j : ℕ} {code : List MiniInstr}
    {m0 e : List ℕ} {op : MiniOp} (hop : op = .sub ∨ op = .shr)
    (hL : M + 2 + 2 * code.length + wLen ≤ m0.length) (hpc : pc < code.length)
    (hpcW : pc + 1 < 2 ^ W) (hmax : m0.length + e.length + 4 ≤ maxMem)
    (hW : m0.length + e.length < 2 ^ W) (hi : i + 1 < e.length)
    (hn : e.getD (i + 1) 0 = m0.length + j) (hj : j + 1 < e.length)
    (hb : code[pc]! = ⟨op, imm⟩) :
    MiniStepSafe W maxMem M wLen code ⟨pc, m0.length + i, csp, trMem m0 M e⟩ := by
  have hlen := trMem_length m0 M e
  have hM2 : 1 ≤ m0.length := by omega
  have hg : (trMem m0 M e).getD (m0.length + i + 1) 0 = m0.length + j := by
    rw [Nat.add_assoc, trMem_getD, hn]
  refine ⟨by change _ ≤ (trMem m0 M e).length; omega, hpc, hpcW,
    by change (trMem m0 M e).length + 4 ≤ maxMem; omega,
    by change (trMem m0 M e).length < 2 ^ W; omega, ?_⟩
  rw [hb]
  rcases hop with rfl | rfl
  · change m0.length + i ≠ 0 ∧ m0.length + i + 1 < (trMem m0 M e).length ∧
      (trMem m0 M e).getD (m0.length + i + 1) 0 ≠ 0 ∧
      (trMem m0 M e).getD (m0.length + i + 1) 0 + 1 < (trMem m0 M e).length ∧
      (trMem m0 M e).length + 2 ≤ maxMem
    rw [hg]; omega
  · change m0.length + i ≠ 0 ∧ m0.length + i + 1 < (trMem m0 M e).length ∧
      (trMem m0 M e).getD (m0.length + i + 1) 0 ≠ 0 ∧
      (trMem m0 M e).getD (m0.length + i + 1) 0 + 1 < (trMem m0 M e).length ∧
      (trMem m0 M e).length + 2 ≤ maxMem
    rw [hg]; omega

theorem safe_store_tr {W maxMem M wLen pc csp imm i j k : ℕ} {code : List MiniInstr}
    {m0 e : List ℕ}
    (hL : M + 2 + 2 * code.length + wLen ≤ m0.length) (hpc : pc < code.length)
    (hpcW : pc + 1 < 2 ^ W) (hmax : m0.length + e.length + 4 ≤ maxMem)
    (hW : m0.length + e.length < 2 ^ W) (hi : i + 1 < e.length)
    (hn : e.getD (i + 1) 0 = m0.length + j) (hj : j + 1 < e.length)
    (ha : e.getD j 0 = m0.length + k) (hk : k < e.length)
    (hb : code[pc]! = ⟨.store, imm⟩) :
    MiniStepSafe W maxMem M wLen code ⟨pc, m0.length + i, csp, trMem m0 M e⟩ := by
  have hlen := trMem_length m0 M e
  have hM2 : 1 ≤ m0.length := by omega
  have hg : (trMem m0 M e).getD (m0.length + i + 1) 0 = m0.length + j := by
    rw [Nat.add_assoc, trMem_getD, hn]
  have hg2 : (trMem m0 M e).getD (m0.length + j) 0 = m0.length + k := by
    rw [trMem_getD, ha]
  refine ⟨by change _ ≤ (trMem m0 M e).length; omega, hpc, hpcW,
    by change (trMem m0 M e).length + 4 ≤ maxMem; omega,
    by change (trMem m0 M e).length < 2 ^ W; omega, ?_⟩
  rw [hb]
  change m0.length + i ≠ 0 ∧ m0.length + i + 1 < (trMem m0 M e).length ∧
    (trMem m0 M e).getD (m0.length + i + 1) 0 ≠ 0 ∧
    (trMem m0 M e).getD (m0.length + i + 1) 0 + 1 < (trMem m0 M e).length ∧
    (trMem m0 M e).getD ((trMem m0 M e).getD (m0.length + i + 1) 0) 0 <
      (trMem m0 M e).length ∧
    M + 2 + 2 * code.length + wLen ≤
      (trMem m0 M e).getD ((trMem m0 M e).getD (m0.length + i + 1) 0) 0
  rw [hg, hg2]; omega

theorem safe_ret_tr {W maxMem M wLen pc sp imm i : ℕ} {code : List MiniInstr}
    {m0 e : List ℕ}
    (hL : M + 2 + 2 * code.length + wLen ≤ m0.length) (hpc : pc < code.length)
    (hpcW : pc + 1 < 2 ^ W) (hmax : m0.length + e.length + 4 ≤ maxMem)
    (hW : m0.length + e.length < 2 ^ W) (hi : i + 1 < e.length)
    (hb : code[pc]! = ⟨.ret, imm⟩) :
    MiniStepSafe W maxMem M wLen code ⟨pc, sp, m0.length + i, trMem m0 M e⟩ := by
  have hlen := trMem_length m0 M e
  refine ⟨by change _ ≤ (trMem m0 M e).length; omega, hpc, hpcW,
    by change (trMem m0 M e).length + 4 ≤ maxMem; omega,
    by change (trMem m0 M e).length < 2 ^ W; omega, ?_⟩
  rw [hb]
  change m0.length + i ≠ 0 ∧ m0.length + i + 1 < (trMem m0 M e).length
  omega

theorem safe_jmp {W maxMem M wLen E : ℕ} {code : List MiniInstr} {s : MiniState}
    (hL : M + 2 + 2 * code.length + wLen ≤ s.mem.length) (hpc : s.pc < code.length)
    (hpcW : s.pc + 1 < 2 ^ W) (hmax : s.mem.length + 4 ≤ maxMem)
    (hW : s.mem.length < 2 ^ W) (hEW : E < 2 ^ W) (hb : code[s.pc]! = ⟨.jmp, E⟩) :
    MiniStepSafe W maxMem M wLen code s := by
  refine ⟨hL, hpc, hpcW, hmax, hW, ?_⟩
  rw [hb]
  exact hEW

/-! ### The 16-step trampoline run -/

theorem trTarget_eq {L M wLen C : ℕ} (hL : L = M + 2 + 2 * C + wLen) :
    trTarget L M wLen = C - 1 := by
  unfold trTarget
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

theorem miniHaltsWith_trampoline {W maxMem M wLen E : ℕ} {code : List MiniInstr}
    {m0 : List ℕ} {b : Bool} {fuel : ℕ}
    (hext : CodeExtends mainTrampoline code) (hC : 16 ≤ code.length)
    (hlast : code[code.length - 1]? = some ⟨.jmp, E⟩)
    (hL : m0.length = M + 2 + 2 * code.length + wLen)
    (hmax : m0.length + 30 ≤ maxMem) (hmaxW : maxMem < 2 ^ W)
    (hCW : code.length < 2 ^ W) (hEW : E < 2 ^ W) (hMW : M < 2 ^ W) (hwW : wLen < 2 ^ W)
    (hrest : MiniHaltsWith W maxMem M wLen code
      ⟨E, 0, 0, trMem m0 M (trEndExt m0.length M wLen)⟩ b fuel) :
    MiniHaltsWith W maxMem M wLen code ⟨0, 0, 0, m0⟩ b (fuel + 16) := by
  have hM : M < m0.length := by omega
  have hLe : M + 2 + 2 * code.length + wLen ≤ m0.length := by omega
  have f0 : code[0]? = some ⟨.call, 1⟩ := hext.2 0 (by decide)
  have f1 : code[1]? = some ⟨.memLen, 0⟩ := hext.2 1 (by decide)
  have f2 : code[2]? = some ⟨.pushConst, 2⟩ := hext.2 2 (by decide)
  have f3 : code[3]? = some ⟨.sub, 0⟩ := hext.2 3 (by decide)
  have f4 : code[4]? = some ⟨.memLen, 0⟩ := hext.2 4 (by decide)
  have f5 : code[5]? = some ⟨.dataLen, 0⟩ := hext.2 5 (by decide)
  have f6 : code[6]? = some ⟨.sub, 0⟩ := hext.2 6 (by decide)
  have f7 : code[7]? = some ⟨.witLen, 0⟩ := hext.2 7 (by decide)
  have f8 : code[8]? = some ⟨.sub, 0⟩ := hext.2 8 (by decide)
  have f9 : code[9]? = some ⟨.pushConst, 1⟩ := hext.2 9 (by decide)
  have f10 : code[10]? = some ⟨.shr, 0⟩ := hext.2 10 (by decide)
  have f11 : code[11]? = some ⟨.pushConst, 6⟩ := hext.2 11 (by decide)
  have f12 : code[12]? = some ⟨.sub, 0⟩ := hext.2 12 (by decide)
  have f13 : code[13]? = some ⟨.store, 0⟩ := hext.2 13 (by decide)
  have f14 : code[14]? = some ⟨.ret, 0⟩ := hext.2 14 (by decide)
  have hT : trTarget m0.length M wLen = code.length - 1 := trTarget_eq hL
  have fJ : code[trTarget m0.length M wLen]? = some ⟨.jmp, E⟩ := by rw [hT]; exact hlast
  have hW26 : m0.length + 26 < 2 ^ W := by omega
  have hpW : ∀ p, p < code.length → p + 1 < 2 ^ W := fun p hp => by omega
  have hmx : ∀ n, n ≤ 26 → m0.length + n + 4 ≤ maxMem := fun n hn => by omega
  have hWn : ∀ n, n ≤ 26 → m0.length + n < 2 ^ W := fun n hn => by omega
  -- Step 0: `call 1`.
  have q0 : MiniStepSafe W maxMem M wLen code ⟨0, 0, 0, m0⟩ :=
    safe_call0 hLe (by omega) (by omega) (by omega) (getBang_of_get f0)
  have e0 : stepMini M wLen code ⟨0, 0, 0, m0⟩ = Sum.inr (trSt m0 M wLen 1 0 m0.length 2) :=
    step_call0 hM f0
  -- Steps 1-2: `memLen; pushConst 2`.
  have q1 : MiniStepSafe W maxMem M wLen code (trSt m0 M wLen 1 0 m0.length 2) :=
    safe_push_tr (Or.inl rfl) hLe (by omega) (hpW 1 (by omega)) (hmx 2 (by decide))
      (hWn 2 (by decide)) (by omega) hMW hwW (getBang_of_get f1)
  have e1 : stepMini M wLen code (trSt m0 M wLen 1 0 m0.length 2) =
      Sum.inr (trSt m0 M wLen 2 (m0.length + 2) m0.length 4) := step_memLen hM f1
  have q2 : MiniStepSafe W maxMem M wLen code (trSt m0 M wLen 2 (m0.length + 2) m0.length 4) :=
    safe_push_tr (Or.inr (Or.inl rfl)) hLe (by omega) (hpW 2 (by omega)) (hmx 4 (by decide))
      (hWn 4 (by decide)) (by omega) hMW hwW (getBang_of_get f2)
  have e2 : stepMini M wLen code (trSt m0 M wLen 2 (m0.length + 2) m0.length 4) =
      Sum.inr (trSt m0 M wLen 3 (m0.length + 4) m0.length 6) := step_pushConst hM f2
  -- Step 3: `sub` (A := L).
  have q3 : MiniStepSafe W maxMem M wLen code (trSt m0 M wLen 3 (m0.length + 4) m0.length 6) :=
    safe_binop_tr (j := 2) (Or.inl rfl) hLe (by omega) (hpW 3 (by omega)) (hmx 6 (by decide))
      (hWn 6 (by decide)) (by simp [trExt]) rfl (by simp [trExt]) (getBang_of_get f3)
  have e3 : stepMini M wLen code (trSt m0 M wLen 3 (m0.length + 4) m0.length 6) =
      Sum.inr (trSt m0 M wLen 4 (m0.length + 6) m0.length 8) :=
    step_sub (j := 2) (a := m0.length + 2) (b := 2) (sp2 := 0) hM f3 rfl rfl rfl rfl
  -- Steps 4-5: `memLen; dataLen`.
  have q4 : MiniStepSafe W maxMem M wLen code (trSt m0 M wLen 4 (m0.length + 6) m0.length 8) :=
    safe_push_tr (Or.inl rfl) hLe (by omega) (hpW 4 (by omega)) (hmx 8 (by decide))
      (hWn 8 (by decide)) (by omega) hMW hwW (getBang_of_get f4)
  have e4 : stepMini M wLen code (trSt m0 M wLen 4 (m0.length + 6) m0.length 8) =
      Sum.inr (trSt m0 M wLen 5 (m0.length + 8) m0.length 10) := step_memLen hM f4
  have q5 : MiniStepSafe W maxMem M wLen code (trSt m0 M wLen 5 (m0.length + 8) m0.length 10) :=
    safe_push_tr (Or.inr (Or.inr (Or.inl rfl))) hLe (by omega) (hpW 5 (by omega))
      (hmx 10 (by decide)) (hWn 10 (by decide)) (by omega) hMW hwW (getBang_of_get f5)
  have e5 : stepMini M wLen code (trSt m0 M wLen 5 (m0.length + 8) m0.length 10) =
      Sum.inr (trSt m0 M wLen 6 (m0.length + 10) m0.length 12) := step_dataLen hM f5
  -- Step 6: `sub` (L + 8 - M).
  have q6 : MiniStepSafe W maxMem M wLen code
      (trSt m0 M wLen 6 (m0.length + 10) m0.length 12) :=
    safe_binop_tr (j := 8) (Or.inl rfl) hLe (by omega) (hpW 6 (by omega)) (hmx 12 (by decide))
      (hWn 12 (by decide)) (by simp [trExt]) rfl (by simp [trExt]) (getBang_of_get f6)
  have e6 : stepMini M wLen code (trSt m0 M wLen 6 (m0.length + 10) m0.length 12) =
      Sum.inr (trSt m0 M wLen 7 (m0.length + 12) m0.length 14) :=
    step_sub (j := 8) (a := m0.length + 8) (b := M) (sp2 := m0.length + 6) hM f6 rfl rfl rfl rfl
  -- Step 7: `witLen`.
  have q7 : MiniStepSafe W maxMem M wLen code
      (trSt m0 M wLen 7 (m0.length + 12) m0.length 14) :=
    safe_push_tr (Or.inr (Or.inr (Or.inr rfl))) hLe (by omega) (hpW 7 (by omega))
      (hmx 14 (by decide)) (hWn 14 (by decide)) (by omega) hMW hwW (getBang_of_get f7)
  have e7 : stepMini M wLen code (trSt m0 M wLen 7 (m0.length + 12) m0.length 14) =
      Sum.inr (trSt m0 M wLen 8 (m0.length + 14) m0.length 16) := step_witLen hM f7
  -- Step 8: `sub` (L + 8 - M - wLen).
  have q8 : MiniStepSafe W maxMem M wLen code
      (trSt m0 M wLen 8 (m0.length + 14) m0.length 16) :=
    safe_binop_tr (j := 12) (Or.inl rfl) hLe (by omega) (hpW 8 (by omega)) (hmx 16 (by decide))
      (hWn 16 (by decide)) (by simp [trExt]) rfl (by simp [trExt]) (getBang_of_get f8)
  have e8 : stepMini M wLen code (trSt m0 M wLen 8 (m0.length + 14) m0.length 16) =
      Sum.inr (trSt m0 M wLen 9 (m0.length + 16) m0.length 18) :=
    step_sub (j := 12) (a := m0.length + 8 - M) (b := wLen) (sp2 := m0.length + 6) hM f8
      rfl rfl rfl rfl
  -- Steps 9-10: `pushConst 1; shr`.
  have q9 : MiniStepSafe W maxMem M wLen code
      (trSt m0 M wLen 9 (m0.length + 16) m0.length 18) :=
    safe_push_tr (Or.inr (Or.inl rfl)) hLe (by omega) (hpW 9 (by omega)) (hmx 18 (by decide))
      (hWn 18 (by decide)) (by omega) hMW hwW (getBang_of_get f9)
  have e9 : stepMini M wLen code (trSt m0 M wLen 9 (m0.length + 16) m0.length 18) =
      Sum.inr (trSt m0 M wLen 10 (m0.length + 18) m0.length 20) := step_pushConst hM f9
  have q10 : MiniStepSafe W maxMem M wLen code
      (trSt m0 M wLen 10 (m0.length + 18) m0.length 20) :=
    safe_binop_tr (j := 16) (Or.inr rfl) hLe (by omega) (hpW 10 (by omega))
      (hmx 20 (by decide)) (hWn 20 (by decide)) (by simp [trExt]) rfl (by simp [trExt])
      (getBang_of_get f10)
  have e10 : stepMini M wLen code (trSt m0 M wLen 10 (m0.length + 18) m0.length 20) =
      Sum.inr (trSt m0 M wLen 11 (m0.length + 20) m0.length 22) :=
    step_shr (j := 16) (a := m0.length + 8 - M - wLen) (b := 1) (sp2 := m0.length + 6) hM f10
      rfl rfl rfl rfl
  -- Steps 11-12: `pushConst 6; sub`.
  have q11 : MiniStepSafe W maxMem M wLen code
      (trSt m0 M wLen 11 (m0.length + 20) m0.length 22) :=
    safe_push_tr (Or.inr (Or.inl rfl)) hLe (by omega) (hpW 11 (by omega)) (hmx 22 (by decide))
      (hWn 22 (by decide)) (by omega) hMW hwW (getBang_of_get f11)
  have e11 : stepMini M wLen code (trSt m0 M wLen 11 (m0.length + 20) m0.length 22) =
      Sum.inr (trSt m0 M wLen 12 (m0.length + 22) m0.length 24) := step_pushConst hM f11
  have q12 : MiniStepSafe W maxMem M wLen code
      (trSt m0 M wLen 12 (m0.length + 22) m0.length 24) :=
    safe_binop_tr (j := 20) (Or.inl rfl) hLe (by omega) (hpW 12 (by omega))
      (hmx 24 (by decide)) (hWn 24 (by decide)) (by simp [trExt]) rfl (by simp [trExt])
      (getBang_of_get f12)
  have e12 : stepMini M wLen code (trSt m0 M wLen 12 (m0.length + 22) m0.length 24) =
      Sum.inr (trSt m0 M wLen 13 (m0.length + 24) m0.length 26) :=
    step_sub (j := 20) (a := (m0.length + 8 - M - wLen) >>> 1) (b := 6)
      (sp2 := m0.length + 6) hM f12 rfl rfl rfl rfl
  -- Step 13: `store` into the call frame.
  have h6 : ((trExt m0.length M wLen).take 26).getD 6 0 = m0.length + 0 := by
    change m0.length + 2 - 2 = m0.length + 0
    omega
  have q13 : MiniStepSafe W maxMem M wLen code
      (trSt m0 M wLen 13 (m0.length + 24) m0.length 26) :=
    safe_store_tr (j := 6) (k := 0) hLe (by omega) (hpW 13 (by omega)) (hmx 26 le_rfl)
      (hWn 26 le_rfl) (by simp [trExt]) rfl (by simp [trExt]) h6 (by simp [trExt])
      (getBang_of_get f13)
  have e13 : stepMini M wLen code (trSt m0 M wLen 13 (m0.length + 24) m0.length 26) =
      Sum.inr ⟨14, 0, m0.length, trMem m0 M (trEndExt m0.length M wLen)⟩ :=
    step_store (j := 6) (k := 0) (val := trTarget m0.length M wLen) (sp2 := 0) f13
      rfl rfl h6 rfl
  -- Step 14: `ret` into the final slot.
  have hEndLen : (trEndExt m0.length M wLen).length = 26 := rfl
  have q14 : MiniStepSafe W maxMem M wLen code
      ⟨14, 0, m0.length + 0, trMem m0 M (trEndExt m0.length M wLen)⟩ :=
    safe_ret_tr hLe (by omega) (hpW 14 (by omega)) (by rw [hEndLen]; omega)
      (by rw [hEndLen]; omega) (by rw [hEndLen]; decide) (getBang_of_get f14)
  have e14 : stepMini M wLen code
      ⟨14, 0, m0.length + 0, trMem m0 M (trEndExt m0.length M wLen)⟩ =
      Sum.inr ⟨trTarget m0.length M wLen, 0, 0, trMem m0 M (trEndExt m0.length M wLen)⟩ :=
    step_ret f14 rfl rfl
  -- Step 15: `jmp mainEntry`.
  have hlenE : (trMem m0 M (trEndExt m0.length M wLen)).length = m0.length + 26 := by
    rw [trMem_length, hEndLen]
  have q15 : MiniStepSafe W maxMem M wLen code
      ⟨trTarget m0.length M wLen, 0, 0, trMem m0 M (trEndExt m0.length M wLen)⟩ :=
    safe_jmp (by change _ ≤ (trMem m0 M (trEndExt m0.length M wLen)).length; omega)
      (by change trTarget m0.length M wLen < code.length; omega)
      (by change trTarget m0.length M wLen + 1 < 2 ^ W; omega)
      (by change (trMem m0 M (trEndExt m0.length M wLen)).length + 4 ≤ maxMem; omega)
      (by change (trMem m0 M (trEndExt m0.length M wLen)).length < 2 ^ W; omega)
      hEW (getBang_of_get fJ)
  have e15 : stepMini M wLen code
      ⟨trTarget m0.length M wLen, 0, 0, trMem m0 M (trEndExt m0.length M wLen)⟩ =
      Sum.inr ⟨E, 0, 0, trMem m0 M (trEndExt m0.length M wLen)⟩ :=
    step_jmp fJ
  exact miniHaltsWith_step q0 e0 (miniHaltsWith_step q1 e1 (miniHaltsWith_step q2 e2
    (miniHaltsWith_step q3 e3 (miniHaltsWith_step q4 e4 (miniHaltsWith_step q5 e5
    (miniHaltsWith_step q6 e6 (miniHaltsWith_step q7 e7 (miniHaltsWith_step q8 e8
    (miniHaltsWith_step q9 e9 (miniHaltsWith_step q10 e10 (miniHaltsWith_step q11 e11
    (miniHaltsWith_step q12 e12 (miniHaltsWith_step q13 e13 (miniHaltsWith_step q14 e14
    (miniHaltsWith_step q15 e15 hrest)))))))))))))))

end Trampoline

section MainProgram

theorem miniOp_toNat_lt30 (op : MiniOp) : op.toNat < 30 := by
  cases op <;> decide

theorem codeWords_lt {code : List MiniInstr} {W : ℕ} (hImm : ∀ ins ∈ code, ins.imm < 2 ^ W)
    (h30 : 30 ≤ 2 ^ W) : ∀ x ∈ codeWords code, x < 2 ^ W := by
  induction code with
  | nil => intro x hx; simp [codeWords] at hx
  | cons ins rest ih =>
    intro x hx
    simp only [codeWords, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · have := miniOp_toNat_lt30 ins.op; omega
    · exact hImm _ (List.mem_cons.2 (Or.inl rfl))
    · exact ih (fun i hi => hImm i (List.mem_cons.2 (Or.inr hi))) x hx

theorem miniInitState_mem_lt {dataBits witBits : ℕ → Bool} {M wLen W : ℕ}
    {code : List MiniInstr} (hL : M + 2 + 2 * code.length + wLen < 2 ^ W)
    (hImm : ∀ ins ∈ code, ins.imm < 2 ^ W) (h30 : 30 ≤ 2 ^ W) :
    ∀ x ∈ (miniInitState dataBits witBits M wLen code).mem, x < 2 ^ W := by
  intro x hx
  simp only [miniInitState, List.mem_append, List.mem_ofFn, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with ((⟨i, rfl⟩ | rfl | rfl) | hcw) | ⟨i, rfl⟩
  · split <;> omega
  · omega
  · omega
  · exact codeWords_lt hImm h30 x hcw
  · split <;> omega

theorem miniInitState_data (dataBits witBits : ℕ → Bool) (M wLen : ℕ) (code : List MiniInstr)
    {j : ℕ} (hj : j < M) :
    (miniInitState dataBits witBits M wLen code).mem[j]? = some (if dataBits j then 1 else 0) := by
  simp only [miniInitState]
  rw [List.getElem?_append_left (by simp [codeWords_length]; omega),
    List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
  simp [hj]

theorem trEndExt_le {L M wLen : ℕ} (hM : M ≤ L) (hw : wLen ≤ L) :
    ∀ x ∈ trEndExt L M wLen, x ≤ L + 20 := by
  have hs : (L + 8 - M - wLen) >>> 1 ≤ L + 8 := le_trans (Nat.shiftRight_le _ _) (by omega)
  intro x hx
  simp only [trEndExt, trTarget, trExt, List.set_cons_zero, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> (subst h; omega)

theorem trEndExt_length (L M wLen : ℕ) : (trEndExt L M wLen).length = 26 := rfl

theorem relocSingle {code : List MiniInstr} {off : ℕ} {ins : MiniInstr}
    (hget : code[off]? = some ins) (hloc : shiftMiniLocal off ins = ins) :
    MiniRelocatesTo [ins] code off := by
  have hlt : off < code.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hget
    simp at hget
  refine ⟨by simp; omega, fun i hi => ?_⟩
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  change code[off + 0]? = some (shiftMiniLocal off ins)
  rw [hloc]; exact hget

/-- Boolean halting tail: `jz +2; haltAccept; haltReject` (local offsets). -/
def haltTail : List MiniInstr := [⟨.jz, 2⟩, ⟨.haltAccept, 0⟩, ⟨.haltReject, 0⟩]

/-- Whole program: library `lib` (rooted at `mainTrampoline`), main block `blk` followed by the
boolean halting tail at `lib.length`, and the final landing slot `jmp lib.length`. -/
def mainProgram (lib blk : List MiniInstr) : List MiniInstr :=
  lib ++ shiftMiniBlock lib.length (seqMini blk haltTail) ++ [⟨.jmp, lib.length⟩]

theorem mainProgram_length (lib blk : List MiniInstr) :
    (mainProgram lib blk).length = lib.length + blk.length + 4 := by
  simp only [mainProgram, List.length_append, shiftMiniBlock_length, seqMini_length, haltTail,
    List.length_cons, List.length_nil]
  omega

theorem codeExtends_mainProgram (lib blk : List MiniInstr) :
    CodeExtends lib (mainProgram lib blk) := by
  unfold mainProgram
  rw [List.append_assoc]
  exact codeExtends_append_left _ _

theorem mainProgram_rel (lib blk : List MiniInstr) :
    MiniRelocatesTo (seqMini blk haltTail) (mainProgram lib blk) lib.length :=
  miniRelocatesTo_of_codeExtends (miniRelocatesTo_append_right (lib := lib))
    (codeExtends_append_left _ _)

theorem mainProgram_last (lib blk : List MiniInstr) :
    (mainProgram lib blk)[(mainProgram lib blk).length - 1]? = some ⟨.jmp, lib.length⟩ := by
  unfold mainProgram
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

/-- The boolean halting tail turns `[if b then 1 else 0]` on the value stack into `halt b`. -/
theorem haltTail_halts {lib blk : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {b0 : Bool} {ms : MiniState}
    (hcode : (mainProgram lib blk).length = cfg.codeLen)
    (hpc : ms.pc = lib.length + blk.length)
    (hok : MiniMachineOk cfg Mut dataBits witBits ms [if b0 then 1 else 0] [])
    (hmm : ms.mem.length + 4 ≤ cfg.maxMem) :
    MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen (mainProgram lib blk) ms b0 2 := by
  have hlen := mainProgram_length lib blk
  have hrelTail : MiniRelocatesTo haltTail (mainProgram lib blk) (lib.length + blk.length) :=
    miniRelocatesTo_seq_right (mainProgram_rel lib blk)
  have g0 : (mainProgram lib blk)[lib.length + blk.length]? =
      some ⟨.jz, lib.length + blk.length + 2⟩ := miniRelocatesTo_get hrelTail (i := 0) (by decide)
  have g1 : (mainProgram lib blk)[lib.length + blk.length + 1]? = some ⟨.haltAccept, 0⟩ :=
    miniRelocatesTo_get hrelTail (i := 1) (by decide)
  have g2 : (mainProgram lib blk)[lib.length + blk.length + 2]? = some ⟨.haltReject, 0⟩ :=
    miniRelocatesTo_get hrelTail (i := 2) (by decide)
  obtain ⟨spN, hv, hnx, hsp0, hspl, htail⟩ := miniStack_pop cfg.one_le_minAddr hok.hStack
  rw [List.getD_eq_getElem?_getD] at hv hnx
  have hMaxW := cfg.hMaxW
  have hCLW := cfg.hCLW
  have hminLe : cfg.minAddr ≤ ms.mem.length := hok.hLen
  have hsafe : MiniStepSafe cfg.W cfg.maxMem cfg.M cfg.wLen (mainProgram lib blk) ms := by
    refine ⟨by rw [hcode]; exact hminLe, by rw [hpc]; omega, by rw [hpc]; omega, hmm,
      by omega, ?_⟩
    rw [hpc, getBang_of_get g0]
    change ms.sp ≠ 0 ∧ ms.sp + 1 < ms.mem.length ∧ lib.length + blk.length + 2 < 2 ^ cfg.W
    exact ⟨hsp0, hspl, by omega⟩
  have hok2 : ∀ p : ℕ,
      MiniMachineOk cfg Mut dataBits witBits { ms with sp := spN, pc := p } [] [] :=
    fun _ => ⟨hok.hLen, hok.hMemLt, hok.hData, hok.hWit, htail, hok.hCStack, hok.hMutBound⟩
  cases b0 with
  | true =>
    have hstep : stepMini cfg.M cfg.wLen (mainProgram lib blk) ms =
        Sum.inr { ms with sp := spN, pc := lib.length + blk.length + 1 } := by
      simp [stepMini, hpc, g0, miniPop, hv, hnx]
    have hacc := miniHaltsWith_haltAccept (cfg := cfg) (remFuel := 0)
      (code := mainProgram lib blk) (off := lib.length + blk.length + 1)
      (ms := { ms with sp := spN, pc := lib.length + blk.length + 1 }) hcode
      (relocSingle g1 rfl) (by omega) rfl (hok2 _) hmm
    exact miniHaltsWith_step hsafe hstep hacc
  | false =>
    have hstep : stepMini cfg.M cfg.wLen (mainProgram lib blk) ms =
        Sum.inr { ms with sp := spN, pc := lib.length + blk.length + 2 } := by
      simp [stepMini, hpc, g0, miniPop, hv, hnx]
    have hrej := miniHaltsWith_haltReject (cfg := cfg) (remFuel := 0)
      (code := mainProgram lib blk) (off := lib.length + blk.length + 2)
      (ms := { ms with sp := spN, pc := lib.length + blk.length + 2 }) hcode
      (relocSingle g2 rfl) (by omega) rfl (hok2 _) hmm
    exact miniHaltsWith_step hsafe hstep hrej

/-- Whole-program `MiniHaltsWith` from `miniInitState` via the trampoline and the main block. -/
theorem miniHaltsWith_mainProgram {lib blk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {b0 : Bool} {c : ℕ}
    (hroot : CodeExtends mainTrampoline lib)
    (hcode : (mainProgram lib blk).length = cfg.codeLen)
    (hImm : ∀ ins ∈ mainProgram lib blk, ins.imm < 2 ^ cfg.W)
    (hmax : cfg.minAddr + 30 ≤ cfg.maxMem)
    (hBlk : MiniExecBlockOk lib blk cfg dataBits witBits
      (fun s => MiniMachineOk cfg (fun _ => False) dataBits witBits s [] [] ∧
        s.mem.length = cfg.minAddr + 26)
      (fun _ s' => ∃ Mut : ℕ → Prop,
        MiniMachineOk cfg Mut dataBits witBits s' [if b0 then 1 else 0] [] ∧
        s'.mem.length + 4 ≤ cfg.maxMem)
      (fun _ => c)) :
    MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen (mainProgram lib blk)
      (miniInitState dataBits witBits cfg.M cfg.wLen (mainProgram lib blk)) b0 (c + 2 + 16) := by
  have hext : CodeExtends lib (mainProgram lib blk) := codeExtends_mainProgram lib blk
  have hextT : CodeExtends mainTrampoline (mainProgram lib blk) := codeExtends_trans hroot hext
  have hlenCode := mainProgram_length lib blk
  have hlib15 : 15 ≤ lib.length := by
    have := hroot.1; rw [mainTrampoline_length] at this; exact this
  have hm0 := miniInitState_mem_length dataBits witBits cfg.M cfg.wLen (mainProgram lib blk)
  have hmin : cfg.minAddr = cfg.M + 2 + 2 * (mainProgram lib blk).length + cfg.wLen := by
    unfold MiniCfg.minAddr; rw [hcode]
  have hMaxW := cfg.hMaxW
  have hCLW := cfg.hCLW
  have h30 : 30 ≤ 2 ^ cfg.W := by
    have h5 : 2 ^ 5 ≤ 2 ^ cfg.W := Nat.pow_le_pow_right (by decide) cfg.hW5
    have : (2 : ℕ) ^ 5 = 32 := by decide
    omega
  refine miniHaltsWith_trampoline
    (m0 := (miniInitState dataBits witBits cfg.M cfg.wLen (mainProgram lib blk)).mem) hextT
    (by omega) (mainProgram_last lib blk) hm0 (by omega) hMaxW (by omega) (by omega) cfg.hMW
    cfg.hWLW ?_
  set m0 := (miniInitState dataBits witBits cfg.M cfg.wLen (mainProgram lib blk)).mem
  have hlenE : (trMem m0 cfg.M (trEndExt m0.length cfg.M cfg.wLen)).length = m0.length + 26 := by
    rw [trMem_length, trEndExt_length]
  have hPre : MiniMachineOk cfg (fun _ => False) dataBits witBits
      ⟨lib.length, 0, 0, trMem m0 cfg.M (trEndExt m0.length cfg.M cfg.wLen)⟩ [] [] := by
    refine ⟨by change cfg.minAddr ≤ (trMem m0 cfg.M _).length; omega, ?_, ?_, ?_, .nil, .nil,
      fun _ h => h.elim⟩
    · intro x hx
      have hx' : x ∈ m0.set cfg.M (m0.length + (trEndExt m0.length cfg.M cfg.wLen).length) ∨
          x ∈ trEndExt m0.length cfg.M cfg.wLen := List.mem_append.1 hx
      rcases hx' with hx1 | hx2
      · rcases List.mem_or_eq_of_mem_set hx1 with hx0 | rfl
        · exact miniInitState_mem_lt (by omega) (fun i hi => hImm i hi) h30 x hx0
        · rw [trEndExt_length]; omega
      · have := trEndExt_le (by omega) (by omega) x hx2; omega
    · intro j hj
      change (trMem m0 cfg.M _)[j]? = _
      rw [trMem_getElem?_lt _ (by omega) (by omega)]
      exact miniInitState_data dataBits witBits cfg.M cfg.wLen (mainProgram lib blk) hj
    · intro idx hidx
      change (trMem m0 cfg.M _)[cfg.M + 2 + 2 * cfg.codeLen + idx]? = _
      rw [trMem_getElem?_lt _ (by omega) (by omega)]
      have hw := (miniMemInv_init dataBits witBits cfg.M cfg.wLen
        (mainProgram lib blk)).witOk idx hidx
      rw [← hcode, List.getElem?_eq_getElem (by omega), hw]
  have hrelBlk : MiniRelocatesTo blk (mainProgram lib blk) lib.length :=
    miniRelocatesTo_seq_left (mainProgram_rel lib blk)
  exact hBlk hext hcode hrelBlk (by omega) rfl
    ⟨hPre, by change (trMem m0 cfg.M (trEndExt m0.length cfg.M cfg.wLen)).length = _; omega⟩
    (fun ms' hpc' ⟨_, hok, hmm⟩ => haltTail_halts hcode hpc' hok hmm)

end MainProgram

end Superlinear.ComputationBridge.MiniEntry
