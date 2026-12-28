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

public import Superlinear.Spec
public import Superlinear.ComputationBridge.UniversalNPAndDiag

/-!
# Binary-Word Random-Access Machine (`WordRAM`) Compiled to `Superlinear.runVM`

Provides a `W`-bit binary-register random-access machine (`R` registers, dynamically sized word
width `W ≥ 1`, word-addressable memory `mem : List ℕ`, and sequential access to `dataBits` and
`witBits`), compiled deterministically to `Superlinear.runVM` via `encodeProgList`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.WordRAM

open Superlinear Superlinear.ComputationBridge

/-! ## 1. `WordInstr` Instruction Set & High-Level Semantics -/

/-- Binary-word RAM instructions over `R` registers (`1 ≤ R`) of dynamic width `W`. -/
inductive WordInstr (R : ℕ) : Type
  | initTape (next : ℕ)
  | growWidth (next : ℕ)
  | zero (dst : Fin R) (next : ℕ)
  | inc (dst : Fin R) (onOv next : ℕ)
  | dec (dst : Fin R) (onUnd next : ℕ)
  | copy (dst src : Fin R) (next : ℕ)
  | add (dst r1 r2 : Fin R) (next : ℕ)
  | sub (dst r1 r2 : Fin R) (onUnd next : ℕ)
  | band (dst r1 r2 : Fin R) (next : ℕ)
  | bxor (dst r1 r2 : Fin R) (next : ℕ)
  | shl1 (dst src : Fin R) (next : ℕ)
  | shr1 (dst src : Fin R) (next : ℕ)
  | cmpLt (r1 r2 : Fin R) (onLt onGe : ℕ)
  | jz (r : Fin R) (onZero onNz : ℕ)
  | dataReset (next : ℕ)
  | dataStep (onZero onOne onOOB : ℕ)
  | witReset (next : ℕ)
  | witStep (onZero onOne onOOB : ℕ)
  | allocWord (next : ℕ)
  | memLoad (dst addr : Fin R) (next : ℕ)
  | memStore (addr val : Fin R) (next : ℕ)
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Execution state of a `WordInstr R` program. -/
structure WordState (R : ℕ) where
  pc : ℕ
  width : ℕ
  regs : Fin R → ℕ
  mem : List ℕ
  dataHead : ℕ
  witHead : ℕ

/-- Bitwise truncation modulo `2 ^ W`. -/
def wordMask (W n : ℕ) : ℕ :=
  n % 2 ^ W

/-- Single high-level step of `WordInstr R`. Returns `Sum.inl Bool` on halt, `Sum.inr st'`
otherwise. `initTape` requires `width = 0` and `mem = []`; `growWidth` requires `1 ≤ width`
and `mem = []`. -/
def stepWordInstr {R : ℕ} (prog : List (WordInstr R)) (dataBits : ℕ → Bool) (M : ℕ)
    (witBits : ℕ → Bool) (wLen : ℕ) (st : WordState R) : Bool ⊕ WordState R :=
  match prog[st.pc]? with
  | none => Sum.inl false
  | some ins =>
    let W := st.width
    match ins with
    | WordInstr.initTape next =>
      if W = 0 ∧ st.mem = [] then
        Sum.inr ⟨next, 1, fun _ => 0, [], st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.growWidth next =>
      if 1 ≤ W ∧ st.mem = [] then
        Sum.inr ⟨next, W + 1, st.regs, [], st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.zero dst next =>
      if 1 ≤ W then
        Sum.inr ⟨next, W, Function.update st.regs dst 0, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.inc dst onOv next =>
      if 1 ≤ W then
        let v := st.regs dst + 1
        let nxt := if v = 2 ^ W then onOv else next
        Sum.inr ⟨nxt, W, Function.update st.regs dst (wordMask W v), st.mem,
          st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.dec dst onUnd next =>
      if 1 ≤ W then
        if st.regs dst = 0 then
          Sum.inr ⟨onUnd, W, Function.update st.regs dst (2 ^ W - 1), st.mem,
            st.dataHead, st.witHead⟩
        else
          Sum.inr ⟨next, W, Function.update st.regs dst (st.regs dst - 1), st.mem,
            st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.copy dst src next =>
      if 1 ≤ W then
        Sum.inr ⟨next, W, Function.update st.regs dst (st.regs src), st.mem,
          st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.add dst r1 r2 next =>
      if 1 ≤ W then
        let v := wordMask W (st.regs r1 + st.regs r2)
        Sum.inr ⟨next, W, Function.update st.regs dst v, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.sub dst r1 r2 onUnd next =>
      if 1 ≤ W then
        if st.regs r1 < st.regs r2 then
          let v := wordMask W (2 ^ W + st.regs r1 - st.regs r2)
          Sum.inr ⟨onUnd, W, Function.update st.regs dst v, st.mem, st.dataHead, st.witHead⟩
        else
          Sum.inr ⟨next, W, Function.update st.regs dst (st.regs r1 - st.regs r2), st.mem,
            st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.band dst r1 r2 next =>
      if 1 ≤ W then
        let v := wordMask W (st.regs r1 &&& st.regs r2)
        Sum.inr ⟨next, W, Function.update st.regs dst v, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.bxor dst r1 r2 next =>
      if 1 ≤ W then
        let v := wordMask W (st.regs r1 ^^^ st.regs r2)
        Sum.inr ⟨next, W, Function.update st.regs dst v, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.shl1 dst src next =>
      if 1 ≤ W then
        let v := wordMask W (st.regs src * 2)
        Sum.inr ⟨next, W, Function.update st.regs dst v, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.shr1 dst src next =>
      if 1 ≤ W then
        let v := st.regs src / 2
        Sum.inr ⟨next, W, Function.update st.regs dst v, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.cmpLt r1 r2 onLt onGe =>
      if 1 ≤ W then
        let nxt := if st.regs r1 < st.regs r2 then onLt else onGe
        Sum.inr ⟨nxt, W, st.regs, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.jz r onZero onNz =>
      if 1 ≤ W then
        let nxt := if st.regs r = 0 then onZero else onNz
        Sum.inr ⟨nxt, W, st.regs, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.dataReset next =>
      if 1 ≤ W then
        Sum.inr ⟨next, W, st.regs, st.mem, 1, st.witHead⟩
      else Sum.inl false
    | WordInstr.dataStep onZero onOne onOOB =>
      if 1 ≤ W then
        if st.dataHead = 0 then Sum.inl false
        else if st.dataHead ≤ M then
          let nxt := if dataBits (st.dataHead - 1) then onOne else onZero
          Sum.inr ⟨nxt, W, st.regs, st.mem, st.dataHead + 1, st.witHead⟩
        else Sum.inr ⟨onOOB, W, st.regs, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.witReset next =>
      if 1 ≤ W then
        Sum.inr ⟨next, W, st.regs, st.mem, st.dataHead, 1⟩
      else Sum.inl false
    | WordInstr.witStep onZero onOne onOOB =>
      if 1 ≤ W then
        if st.witHead = 0 then Sum.inl false
        else if st.witHead ≤ wLen then
          let nxt := if witBits (st.witHead - 1) then onOne else onZero
          Sum.inr ⟨nxt, W, st.regs, st.mem, st.dataHead, st.witHead + 1⟩
        else Sum.inr ⟨onOOB, W, st.regs, st.mem, st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.allocWord next =>
      if 1 ≤ W then
        Sum.inr ⟨next, W, st.regs, st.mem ++ [0], st.dataHead, st.witHead⟩
      else Sum.inl false
    | WordInstr.memLoad dst addr next =>
      if 1 ≤ W then
        let idx := st.regs addr
        if h : idx < st.mem.length then
          let v := st.mem[idx]'h
          let regs' := Function.update (Function.update st.regs addr 0) dst v
          Sum.inr ⟨next, W, regs', st.mem, st.dataHead, st.witHead⟩
        else Sum.inl false
      else Sum.inl false
    | WordInstr.memStore addr val next =>
      if 1 ≤ W then
        let idx := st.regs addr
        if _h : idx < st.mem.length then
          let mem' := st.mem.set idx (st.regs val)
          let regs' := Function.update st.regs addr 0
          Sum.inr ⟨next, W, regs', mem', st.dataHead, st.witHead⟩
        else Sum.inl false
      else Sum.inl false
    | WordInstr.accept => Sum.inl true
    | WordInstr.reject => Sum.inl false

/-- Bounded exact execution of `WordInstr R`, enforcing `width ≤ maxW` and
`mem.length ≤ maxMem`. -/
def execWordExact {R : ℕ} (prog : List (WordInstr R)) (dataBits : ℕ → Bool) (M : ℕ)
    (witBits : ℕ → Bool) (wLen maxW maxMem : ℕ) : ℕ → WordState R → Option Bool
  | 0, _ => none
  | fuel + 1, st =>
    match stepWordInstr prog dataBits M witBits wLen st with
    | Sum.inl b => some b
    | Sum.inr st' =>
      if st'.width ≤ maxW ∧ st'.mem.length ≤ maxMem then
        execWordExact prog dataBits M witBits wLen maxW maxMem fuel st'
      else none

/-! ## 2. Work-Tape Layout Invariant -/

/-- Row stride `R + 2` in the register block (`col 0 = flag`, `col 1..R = regs`,
`col (R+1) = mark`). -/
def regColStride (R : ℕ) : ℕ :=
  R + 2

/-- Starting tape cell of memory array (`1 + (W + 1) * (R + 2)`). -/
def memStartCell (R W : ℕ) : ℕ :=
  1 + (W + 1) * regColStride R

/-- Total used work-tape cells strictly before trailing blanks (`1` when `W = 0`). -/
def usedTapeLen (R W memLen : ℕ) : ℕ :=
  if W = 0 then 1 else memStartCell R W + memLen * (3 * (W + 1))

/-- Convert `Bool` to `WorkSym.one` / `WorkSym.zero`. -/
def boolToWorkSym (b : Bool) : WorkSym :=
  if b then WorkSym.one else WorkSym.zero

/-- Register-block cell predicate for `(W, regs, markRow)` (`col 0` = `one` for `row < W`, `zero`
at `row = W`; `col 1 + r` = `testBit (regs r) row`; `col (R+1)` = `one` iff `some row = markRow`).
-/
def regBlockSym (R W : ℕ) (regs : Fin R → ℕ) (markRow : Option ℕ) (row col : ℕ) : WorkSym :=
  if _h0 : col = 0 then
    if row < W then WorkSym.one else WorkSym.zero
  else if _h : col ≤ R then
    if row < W then boolToWorkSym ((regs ⟨col - 1, by omega⟩).testBit row)
    else WorkSym.zero
  else
    if row < W ∧ markRow = some row then WorkSym.one else WorkSym.zero

/-- Memory-token cell predicate at `(mem, memMark)` for `off = cell - memStartCell R W`:
each word `idx < mem.length` occupies `3 * (W + 1)` cells (`tok = 0` boundary `(one, mark, zero)`,
`tok = 1 + bit` data bit `(zero, mark, val)`). -/
def memCellSym (W : ℕ) (mem : List ℕ) (memMark : ℕ → ℕ → Bool) (off : ℕ) : WorkSym :=
  let wordStride := 3 * (W + 1)
  let idx := off / wordStride
  let rem := off % wordStride
  let tok := rem / 3
  let sub := rem % 3
  if h : idx < mem.length then
    if tok = 0 then
      match sub with
      | 0 => WorkSym.one
      | 1 => boolToWorkSym (memMark idx 0)
      | _ => WorkSym.zero
    else
      let b := tok - 1
      match sub with
      | 0 => WorkSym.zero
      | 1 => boolToWorkSym (memMark idx tok)
      | _ => boolToWorkSym ((mem[idx]'h).testBit b)
  else WorkSym.blank

/-- Full work-tape invariant for `WordState R` (`regs` bounded by `2^W`, `mem` entries bounded by
`2^W`, optional `markRow < W`, and `memMark idx tok` token marker flags). -/
def WordTapeExtInv {T R : ℕ} (W : ℕ) (regs : Fin R → ℕ) (mem : List ℕ)
    (markRow : Option ℕ) (memMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) : Prop :=
  usedTapeLen R W mem.length ≤ T + 1 ∧
  (∀ r : Fin R, regs r < 2 ^ W) ∧
  (∀ x ∈ mem, x < 2 ^ W) ∧
  wt ⟨0, Nat.zero_lt_succ T⟩ = WorkSym.blank ∧
  (W = 0 → mem = []) ∧
  (∀ (row col : ℕ) (hk : 1 + row * regColStride R + col < T + 1),
    1 ≤ W → row ≤ W → col < regColStride R →
    wt ⟨1 + row * regColStride R + col, hk⟩ = regBlockSym R W regs markRow row col) ∧
  (∀ (off : ℕ) (hk : memStartCell R W + off < T + 1),
    1 ≤ W → off < mem.length * (3 * (W + 1)) →
    wt ⟨memStartCell R W + off, hk⟩ = memCellSym W mem memMark off) ∧
  (∀ k : Fin (T + 1), usedTapeLen R W mem.length ≤ k.val → wt k = WorkSym.blank)

/-- Clean between-instruction work-tape invariant (`markRow = none`, `memMark = false`). -/
def WordTapeInv {T R : ℕ} (W : ℕ) (regs : Fin R → ℕ) (mem : List ℕ)
    (wt : Fin (T + 1) → WorkSym) : Prop :=
  WordTapeExtInv W regs mem none (fun _ _ => false) wt

theorem wordTapeInv_zero {T R : ℕ} :
    WordTapeInv (T := T) (R := R) 0 (fun _ => 0) [] (fun _ => WorkSym.blank) := by
  refine ⟨by simp [usedTapeLen], fun _ => by simp, fun _ h => by simp at h, rfl,
    fun _ => rfl, fun _ _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega),
    fun _ _ => rfl⟩

/-! ## 3. TM Transition Table Compiler (`compileWordTrans`) -/

/-- Fixed TM state stride per `WordInstr R`. Every instruction uses `< wordStride R` substates. -/
def wordStride (R : ℕ) : ℕ :=
  32 * (R + 2) + 96

/-- Target TM state for `WordInstr` index `tgt`, rejecting (`len * S + 1`) if out of bounds. -/
def wordTarget (S len tgt : ℕ) : ℕ :=
  if tgt < len then tgt * S else len * S + 1

/-- Compile `initTape next`: writes `2 * C` cells (`1 .. 2*C`) and walks left to `0`. -/
def compileInitTape (R len pc sub : ℕ) (wks : WorkSym) (next : ℕ) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  if sub = 0 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc 1⟩
  else if sub < 2 * C then
    let sym := if sub = 1 then WorkSym.one else WorkSym.zero
    ⟨sym, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
  else if sub = 2 * C then
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (2 * C + 1)⟩
  else if sub = 2 * C + 1 then
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, wordTarget S len next⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (2 * C + 1)⟩
  else rej

/-- Compile `growWidth next`: walks right along `col 0` until `zero` (at row `W`), turns it to
`one`, steps `C` cells right writing `zero`s at row `W+1`, and returns left to cell `0`. -/
def compileGrowWidth (R len pc sub : ℕ) (wks : WorkSym) (next : ℕ) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  if sub = 0 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc 1⟩
  else if sub = 1 then
    if wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc 2⟩
    else if wks = WorkSym.zero then
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (C + 2)⟩
    else rej
  else if sub < C + 1 then
    let col := sub - 1
    if col + 1 < C then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc 1⟩
  else if sub < 2 * C + 1 then
    let col := sub - (C + 1)
    if col + 1 < C then
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
    else ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (2 * C + 1)⟩
  else if sub < 3 * C + 1 then
    let col := sub - (2 * C + 1)
    if col + 1 < C then
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
    else ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (3 * C + 1)⟩
  else if sub = 3 * C + 1 then
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, wordTarget S len next⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (3 * C + 1)⟩
  else rej

/-- Convert `Bool` to `0` / `1` index for finite-state encodings. -/
def wBoolIdx (b : Bool) : ℕ :=
  if b then 1 else 0

private lemma wBoolIdx_le_one (b : Bool) : wBoolIdx b ≤ 1 := by
  cases b <;> decide

/-- Generic 1-pass LSB-to-MSB row-wise compiler over all `W` rows (`1 + 14*C + 2` substates). -/
def compileRowPass {R : ℕ} (len pc sub : ℕ) (wks : WorkSym)
    (initC : Bool) (r1 r2 dst : Fin R) (writeDst : Bool)
    (rowFn : Bool → Bool → Bool → Bool × Bool) (onDone : Bool → ℕ) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let baseSR := 1
  let baseSL := 1 + 8 * C
  let baseAR := 1 + 12 * C
  let baseRL := 1 + 14 * C
  if sub = 0 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (baseSR + (wBoolIdx initC * 4) * C)⟩
  else if sub < baseSL then
    let off := sub - baseSR
    let st := off / C
    let col := off % C
    let c := decide ((st / 4) % 2 = 1)
    let b1 := decide ((st / 2) % 2 = 1)
    let b2 := decide (st % 2 = 1)
    if col = 0 then
      if wks = WorkSym.zero then
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (baseRL + wBoolIdx c)⟩
      else if wks = WorkSym.one then
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right,
          loc (baseSR + (wBoolIdx c * 4) * C + 1)⟩
      else rej
    else if col ≤ R then
      let bit := wks == WorkSym.one
      let b1' := if col = 1 + r1.val then bit else b1
      let b2' := if col = 1 + r2.val then bit else b2
      let st' := wBoolIdx c * 4 + wBoolIdx b1' * 2 + wBoolIdx b2'
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (baseSR + st' * C + (col + 1))⟩
    else
      let (c', outB) := rowFn c b1 b2
      let st' := wBoolIdx c' * 2 + wBoolIdx outB
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (baseSL + st' * C + (C - 2))⟩
  else if sub < baseAR then
    let off := sub - baseSL
    let st := off / C
    let col := off % C
    let c' := decide ((st / 2) % 2 = 1)
    let outB := decide (st % 2 = 1)
    let w' := if writeDst ∧ col = 1 + dst.val then boolToWorkSym outB else wks
    if col = 0 then
      ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.right, loc (baseAR + wBoolIdx c' * C + 1)⟩
    else
      ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.left, loc (baseSL + st * C + (col - 1))⟩
  else if sub < baseRL then
    let off := sub - baseAR
    let c' := off / C
    let col := off % C
    if col + 1 < C then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (baseAR + c' * C + (col + 1))⟩
    else
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (baseSR + (c' * 4) * C)⟩
  else if sub < baseRL + 2 then
    let c := decide (sub - baseRL = 1)
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, wordTarget S len (onDone c)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc sub⟩
  else rej

/-- Reverse (MSB-to-LSB) 1-pass compiler for `shr1 dst src next` (`2 + 11*C` substates). -/
def compileShr1 {R : ℕ} (len pc sub : ℕ) (wks : WorkSym)
    (dst src : Fin R) (next : ℕ) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let baseFE := 1
  let baseSL := 1 + C
  let baseSR := 1 + 5 * C
  let baseBR := 1 + 9 * C
  let baseCS := 1 + 11 * C
  if sub = 0 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc baseFE⟩
  else if sub < baseSL then
    let col := sub - baseFE
    if col = 0 then
      if wks = WorkSym.zero then
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (baseSL + (C - 1))⟩
      else if wks = WorkSym.one then
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (baseFE + 1)⟩
      else rej
    else if col + 1 < C then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (baseFE + col + 1)⟩
    else
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc baseFE⟩
  else if sub < baseSR then
    let off := sub - baseSL
    let st := off / C
    let col := off % C
    let oldC := decide ((st / 2) % 2 = 1)
    let newC := decide (st % 2 = 1)
    let newC' := if col = 1 + src.val then wks == WorkSym.one else newC
    let st' := wBoolIdx oldC * 2 + wBoolIdx newC'
    if col = 0 then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (baseSR + st' * C + 1)⟩
    else
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (baseSL + st' * C + (col - 1))⟩
  else if sub < baseBR then
    let off := sub - baseSR
    let st := off / C
    let col := off % C
    let oldC := decide ((st / 2) % 2 = 1)
    let newC := decide (st % 2 = 1)
    let w' := if col = 1 + dst.val then boolToWorkSym oldC else wks
    if col + 1 < C then
      ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.right, loc (baseSR + st * C + (col + 1))⟩
    else
      ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.left, loc (baseBR + wBoolIdx newC * C + (C - 2))⟩
  else if sub < baseCS then
    let off := sub - baseBR
    let c := off / C
    let col := off % C
    if col = 0 then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (baseCS + c)⟩
    else
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (baseBR + c * C + (col - 1))⟩
  else if sub < baseCS + 2 then
    let c := sub - baseCS
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, wordTarget S len next⟩
    else
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc (baseSL + (c * 2) * C + (C - 1))⟩
  else rej

/-- Helper: walk from cell `1` (`col 0` of `row 0`) to `memStartCell R W` (`2*C` substates at
`base .. base + 2*C - 1`), transitioning to `loc nextSub`. -/
def subWalkToMem (R len pc base nextSub sub : ℕ) (wks : WorkSym) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let off := sub - base
  if off = 0 then
    if wks = WorkSym.one then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 1)⟩
    else if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + C + 1)⟩
    else rej
  else if off < C then
    if off + 1 < C then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + off + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc base⟩
  else
    let col := off - C
    if col + 1 < C then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + C + col + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc nextSub⟩

/-- Helper: advance single `col_mark` (`markRow = some r → some (r+1)` or `none` if `r+1 = W`),
using `C + 2` substates at `base .. base + C + 1`:
- `base + 0`: at `col = R + 1` of some `row < W`: if `one`, write `zero` and step right to
  `base + 1` (`col 0` of `row + 1`); if `zero`, step right `C` (`base + 2 .. base + C`) to
  `col = R + 1` of `row + 1`... Wait: if we start at `col = R + 1` of `row 0`, `base + 0` checks
  `col = R + 1`:
  - `wks = zero`: step right `1` to `base + 1` (`col 0` of next row);
  - `wks = one`: write `zero`, step right `1` to `base + C + 1` (`col 0` of next row, marking!).
- `base + 1`: at `col 0`: if `zero` -> jump `onDone` (stay); if `one` -> step right `R + 1`
  (`base + 2 .. base + C`) to `base + 0`.
- `base + C + 1`: at `col 0`: if `zero` -> jump `onDone` (stay); if `one` -> step right `R + 1`
  (`base + C + 2 .. base + 2*C`) to `base + 2*C + 1` (write `one` and step right to `onHit`!).
Uses `2 * C + 2` substates. -/
def subAdvMark (R len pc base onHit onDone sub : ℕ) (wks : WorkSym) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let off := sub - base
  if off = 0 then
    if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 1)⟩
    else if wks = WorkSym.one then
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + C + 1)⟩
    else rej
  else if off = 1 then
    if wks = WorkSym.zero then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc onDone⟩
    else if wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 2)⟩
    else rej
  else if off < C + 1 then
    if off < C then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + off + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc base⟩
  else if off = C + 1 then
    if wks = WorkSym.zero then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc onDone⟩
    else if wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + C + 2)⟩
    else rej
  else if off < 2 * C + 1 then
    if off < 2 * C then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + off + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc (base + 2 * C + 1)⟩
  else if off = 2 * C + 1 then
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc onHit⟩
  else rej

/-- Helper: walk left until `wks = WorkSym.blank`, then execute `onBlank`. -/
def subRetLeft (len pc sub : ℕ) (wks : WorkSym) (onBlank : TransEntry) : TransEntry :=
  if wks = WorkSym.blank then onBlank
  else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * len + sub⟩

/-- Compile `allocWord next`: appends `(one, zero, zero)` + `W * (zero, zero, zero)` at `memEnd`.
Substates (`C = R + 2`):
- `0`: step right to `1`
- `1 .. 2*C`: `subWalkToMem` -> `2*C + 1`
- `2*C + 1`: walk right (`wks ≠ blank`) until `wks = blank`, write `one`, step right -> `2*C + 2`
- `2*C + 2`: write `zero`, step right -> `2*C + 3`
- `2*C + 3`: write `zero`, step left -> `2*C + 4` (`retLeft`)
- `2*C + 4`: walk left until `blank`, step right -> `2*C + 5` (`initMark`: step `R + 1` right to
  `col = R + 1` of row 0, write `one`, step right to `col 0` of row 1!)
- `2*C + 5 .. 3*C + 3`: `col = sub - (2*C + 5)` (`0 .. R`): step right; at `R + 1` (`3*C + 4`),
  write `one`, step right to `2*C + 5`? Wait: at `3*C + 4`, go to `append0` (`5*C + 7`)!
- `3*C + 5 .. 5*C + 6`: `subAdvMark` (`onHit = 5*C + 7`, `onDone = 5*C + 10`)
- `5*C + 7`: walk right until `blank`, write `zero`, step right -> `5*C + 8`
- `5*C + 8`: write `zero`, step right -> `5*C + 9`
- `5*C + 9`: write `zero`, step left -> `5*C + 11` (`retLeftLoop` -> `3*C + 5` via `initRow0`)
- `5*C + 10`: walk left until `blank`, jump `next`!
- `5*C + 11`: walk left until `blank`, step right -> `5*C + 12` (`toMarkCol` of row 0)
- `5*C + 12 .. 6*C + 10`: step `R + 1` right to `col = R + 1` of row 0 -> `3*C + 5` (`subAdvMark`)!
Uses `6*C + 11` substates. -/
def compileAllocWord (R len pc sub : ℕ) (wks : WorkSym) (next : ℕ) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let baseAdv := 3 * C + 5
  let app0 := 5 * C + 7
  let retDone := 5 * C + 10
  let retLoop := 5 * C + 11
  let toMark0 := 5 * C + 12
  if sub = 0 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc 1⟩
  else if sub < 2 * C + 1 then
    subWalkToMem R len pc 1 (2 * C + 1) sub wks
  else if sub = 2 * C + 1 then
    if wks = WorkSym.blank then
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (2 * C + 2)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (2 * C + 1)⟩
  else if sub = 2 * C + 2 then
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (2 * C + 3)⟩
  else if sub = 2 * C + 3 then
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (2 * C + 4)⟩
  else if sub = 2 * C + 4 then
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (2 * C + 5)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (2 * C + 4)⟩
  else if sub < 3 * C + 4 then
    let col := sub - (2 * C + 5)
    if col < R + 1 then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
    else rej
  else if sub = 3 * C + 4 then
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc app0⟩
  else if sub < app0 then
    subAdvMark R len pc baseAdv app0 retDone sub wks
  else if sub = app0 then
    if wks = WorkSym.blank then
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (app0 + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc app0⟩
  else if sub = app0 + 1 then
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (app0 + 2)⟩
  else if sub = app0 + 2 then
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left, loc retLoop⟩
  else if sub = retDone then
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, wordTarget S len next⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc retDone⟩
  else if sub = retLoop then
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc toMark0⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc retLoop⟩
  else if sub < toMark0 + (R + 1) then
    let col := sub - toMark0
    if col + 1 < R + 1 then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc baseAdv⟩
  else rej

/-- Shared seek-phase compiler for `memLoad` and `memStore` (`0 .. 7*C + 15`).
Exits at `8*C + 16` (`startCopy`) with `(one, one, zero)` marking word `origAddr` and
`regs addr = 0`. -/
def compileMemSeek {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (addr : Fin R)
    (startCopy : ℕ) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  if sub = 0 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc 1⟩
  else if sub < 2 * C + 1 then
    subWalkToMem R len pc 1 (2 * C + 1) sub wks
  else if sub = 2 * C + 1 then
    if wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (2 * C + 2)⟩
    else rej
  else if sub = 2 * C + 2 then
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (2 * C + 3)⟩
  else if sub = 2 * C + 3 then
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (2 * C + 4)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (2 * C + 3)⟩
  else if sub = 2 * C + 4 then
    if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc startCopy⟩
    else if wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (2 * C + 5)⟩
    else rej
  else if sub < 3 * C + 4 then
    let col := sub - (2 * C + 4)
    if col = 1 + addr.val ∧ wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (4 * C + 4)⟩
    else if col < R then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (3 * C + 4)⟩
  else if sub = 3 * C + 4 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (2 * C + 4)⟩
  else if sub = 4 * C + 4 then
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (4 * C + 5)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (4 * C + 4)⟩
  else if sub = 4 * C + 5 then
    if wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (4 * C + 6)⟩
    else rej
  else if sub < 5 * C + 5 then
    let col := sub - (4 * C + 5)
    if col = 1 + addr.val then
      if wks = WorkSym.zero then
        if col < R + 1 then
          ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
        else ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (4 * C + 5)⟩
      else if wks = WorkSym.one then
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (5 * C + 6)⟩
      else rej
    else if col < R + 1 then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (4 * C + 5)⟩
  else if sub = 5 * C + 6 then
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (5 * C + 7)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (5 * C + 6)⟩
  else if sub < 7 * C + 7 then
    subWalkToMem R len pc (5 * C + 7) (7 * C + 7) sub wks
  else if sub = 7 * C + 7 then
    if wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 8)⟩
    else if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 9)⟩
    else rej
  else if sub = 7 * C + 8 then
    if wks = WorkSym.one then
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 11)⟩
    else if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 10)⟩
    else rej
  else if sub = 7 * C + 9 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 10)⟩
  else if sub = 7 * C + 10 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 7)⟩
  else if sub = 7 * C + 11 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 12)⟩
  else if sub = 7 * C + 12 then
    if wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 13)⟩
    else if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 14)⟩
    else rej
  else if sub = 7 * C + 13 then
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (2 * C + 3)⟩
  else if sub = 7 * C + 14 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 15)⟩
  else if sub = 7 * C + 15 then
    ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (7 * C + 12)⟩
  else rej

/-- Helper: scan `mem` from `memStart` to `(one, one, zero)`, skip `(zero, one, _)`, access
first `(zero, zero, b)`, and jump to `on0`/`on1` (load) or `onDone` (store). Uses `10` substates at
`base .. base + 9`. -/
def subMemAccess (R len pc base : ℕ) (mode : Fin 3) (on0 on1 : ℕ) (sub : ℕ)
    (wks : WorkSym) : TransEntry :=
  let S := wordStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let off := sub - base
  if off = 0 then
    if wks = WorkSym.one then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 1)⟩
    else if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 2)⟩
    else rej
  else if off = 1 then
    if wks = WorkSym.one then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 4)⟩
    else if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 3)⟩
    else rej
  else if off = 2 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 3)⟩
  else if off = 3 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc base⟩
  else if off = 4 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 5)⟩
  else if off = 5 then
    if wks = WorkSym.zero then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 6)⟩
    else rej
  else if off = 6 then
    if wks = WorkSym.one then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 8)⟩
    else if wks = WorkSym.zero then
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 9)⟩
    else rej
  else if off = 7 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 8)⟩
  else if off = 8 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 5)⟩
  else if off = 9 then
    if mode = 0 then
      if wks = WorkSym.one then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc on1⟩
      else if wks = WorkSym.zero then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc on0⟩
      else rej
    else
      let w' := if mode = 2 then WorkSym.one else WorkSym.zero
      ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.left, loc on0⟩
  else rej

/-- Helper: unmark `(one, one, zero) -> (one, zero, zero)` and all `(zero, one, b) ->
(zero, zero, b)` of the marked word, starting at `memStart` (`8` substates at `base .. base + 7`).
-/
def subMemUnmark (R len pc base retDone sub : ℕ) (wks : WorkSym) : TransEntry :=
  let S := wordStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let off := sub - base
  if off = 0 then
    if wks = WorkSym.one then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 1)⟩
    else if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 2)⟩
    else rej
  else if off = 1 then
    if wks = WorkSym.one then
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 4)⟩
    else if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 3)⟩
    else rej
  else if off = 2 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 3)⟩
  else if off = 3 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc base⟩
  else if off = 4 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 5)⟩
  else if off = 5 then
    if wks = WorkSym.zero then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 6)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc retDone⟩
  else if off = 6 then
    if wks = WorkSym.one then
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 7)⟩
    else if wks = WorkSym.zero then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 7)⟩
    else rej
  else if off = 7 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (base + 5)⟩
  else rej

/-- Init + row-advance portion (`8*C + 16 .. 11*C + 19`) of `compileMemCopy`. -/
def compileMemCopyInit {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let B := 8 * C + 16
  let baseAdv := B + C + 1
  let onHit := baseAdv + 2 * C + 2
  let onDone := 24 * C + 53
  if sub = B then
    if wks = WorkSym.blank then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (B + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc B⟩
  else if sub < B + R + 2 then
    let col := sub - (B + 1)
    if col < R + 1 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
    else rej
  else if sub = B + R + 2 then
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc onHit⟩
  else subAdvMark R len pc baseAdv onHit onDone sub wks

/-- Load-bit portion (`11*C + 20 .. 17*C + 31`) of `compileMemCopy`. -/
def compileMemCopyLoad {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (rVal : Fin R) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let loadWalkMem := 11 * C + 20
  let loadMemAcc := 13 * C + 20
  let loadRet0 := 13 * C + 30
  let loadFindRow := 13 * C + 32
  let loadWriteRow := 15 * C + 32
  let retToAdv := 23 * C + 52
  if sub < loadMemAcc then
    subWalkToMem R len pc loadWalkMem loadMemAcc sub wks
  else if sub < loadRet0 then
    subMemAccess R len pc loadMemAcc 0 loadRet0 (loadRet0 + 1) sub wks
  else if sub < loadFindRow then
    let bit := sub - loadRet0
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (loadFindRow + bit * C)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc sub⟩
  else if sub < loadWriteRow then
    let off := sub - loadFindRow
    let bit := off / C
    let col := off % C
    if col < R + 1 then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (loadFindRow + bit * C + (col + 1))⟩
    else if wks = WorkSym.one then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (loadWriteRow + bit * C + (C - 2))⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (loadFindRow + bit * C)⟩
  else
    let off := sub - loadWriteRow
    let bit := off / C
    let col := off % C
    let w' := if col = 1 + rVal.val then (if bit = 1 then WorkSym.one else WorkSym.zero) else wks
    if col = 0 then ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.left, loc retToAdv⟩
    else ⟨w', TapeMove.stay, TapeMove.stay, TapeMove.left, loc (loadWriteRow + bit * C + (col - 1))⟩

/-- Store-bit portion (`17*C + 32 .. 23*C + 51`) of `compileMemCopy`. -/
def compileMemCopyStore {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (rVal : Fin R) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let storeReadL := 17 * C + 32
  let storeWalkMem := 19 * C + 32
  let storeMemAcc := 23 * C + 32
  let retToAdv := 23 * C + 52
  if sub < storeWalkMem then
    let off := sub - storeReadL
    let bit := off / C
    let col := off % C
    let bit' := if col = 1 + rVal.val then (if wks = WorkSym.one then 1 else 0) else bit
    if col = 0 then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc (storeWalkMem + bit' * (2 * C))⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (storeReadL + bit' * C + (col - 1))⟩
  else if sub < storeMemAcc then
    let bit := (sub - storeWalkMem) / (2 * C)
    subWalkToMem R len pc (storeWalkMem + bit * (2 * C)) (storeMemAcc + bit * 10) sub wks
  else
    let bit := (sub - storeMemAcc) / 10
    let mode : Fin 3 := if bit = 1 then 2 else 1
    subMemAccess R len pc (storeMemAcc + bit * 10) mode retToAdv retToAdv sub wks

/-- Return-advance + cleanup portion (`23*C + 52 .. 26*C + 61`) of `compileMemCopy`. -/
def compileMemCopyDone {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (next : ℕ) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  let baseAdv := 9 * C + 17
  let retToAdv := 23 * C + 52
  let toMark0 := 23 * C + 53
  let onDone := 24 * C + 53
  let unmarkMem := 26 * C + 53
  let retDone := 26 * C + 61
  if sub = retToAdv then
    if wks = WorkSym.blank then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc toMark0⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc retToAdv⟩
  else if sub < onDone then
    let col := sub - toMark0
    if col < R + 1 then ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc (sub + 1)⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, loc baseAdv⟩
  else if sub < unmarkMem then
    subWalkToMem R len pc onDone unmarkMem sub wks
  else if sub < retDone then
    subMemUnmark R len pc unmarkMem retDone sub wks
  else if sub = retDone then
    if wks = WorkSym.blank then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, wordTarget S len next⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc retDone⟩
  else rej

/-- Shared bit-copy + cleanup compiler for `memLoad` (`isStore = false`) and `memStore`
(`isStore = true`), occupying substates `8*C + 16 .. 26*C + 61`. -/
def compileMemCopy {R : ℕ} (len pc sub : ℕ) (wks : WorkSym) (isStore : Bool)
    (rVal : Fin R) (next : ℕ) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let loc (n : ℕ) := pc * S + n
  let onHit := 11 * C + 19
  let loadWalkMem := 11 * C + 20
  let storeReadL := 17 * C + 32
  let retToAdv := 23 * C + 52
  if sub < onHit then compileMemCopyInit (R := R) len pc sub wks
  else if sub = onHit then
    if isStore then
      ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, loc (storeReadL + (C - 2))⟩
    else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, loc loadWalkMem⟩
  else if sub < storeReadL then compileMemCopyLoad len pc sub wks rVal
  else if sub < retToAdv then compileMemCopyStore len pc sub wks rVal
  else compileMemCopyDone (R := R) len pc sub wks next

/-- Compile a single `WordInstr R` at `(pc, sub)` into a `TransEntry`. -/
def compileWordInstr {R : ℕ} (len pc : ℕ) (ins : WordInstr R) (sub : ℕ)
    (ds ws : TapeSym) (wks : WorkSym) : TransEntry :=
  let S := wordStride R
  let C := regColStride R
  let v := len * S
  let rej : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, v + 1⟩
  let acc : TransEntry := ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, v⟩
  let B := 8 * C + 16
  match ins with
  | WordInstr.initTape next => compileInitTape R len pc sub wks next
  | WordInstr.growWidth next => compileGrowWidth R len pc sub wks next
  | WordInstr.zero dst next =>
    compileRowPass len pc sub wks false dst dst dst true
      (fun _ _ _ => (false, false)) (fun _ => next)
  | WordInstr.inc dst onOv next =>
    compileRowPass len pc sub wks true dst dst dst true
      (fun c b1 _ => (c && b1, c != b1)) (fun c => if c then onOv else next)
  | WordInstr.dec dst onUnd next =>
    compileRowPass len pc sub wks true dst dst dst true
      (fun b b1 _ => (b && !b1, b != b1)) (fun b => if b then onUnd else next)
  | WordInstr.copy dst src next =>
    compileRowPass len pc sub wks false src src dst true
      (fun _ b1 _ => (false, b1)) (fun _ => next)
  | WordInstr.add dst r1 r2 next =>
    compileRowPass len pc sub wks false r1 r2 dst true
      (fun c b1 b2 => ((b1 && b2) || (c && (b1 != b2)), (b1 != b2) != c)) (fun _ => next)
  | WordInstr.sub dst r1 r2 onUnd next =>
    compileRowPass len pc sub wks false r1 r2 dst true
      (fun b b1 b2 => ((!b1 && b2) || (b && (b1 == b2)), (b1 != b2) != b))
      (fun b => if b then onUnd else next)
  | WordInstr.band dst r1 r2 next =>
    compileRowPass len pc sub wks false r1 r2 dst true
      (fun _ b1 b2 => (false, b1 && b2)) (fun _ => next)
  | WordInstr.bxor dst r1 r2 next =>
    compileRowPass len pc sub wks false r1 r2 dst true
      (fun _ b1 b2 => (false, b1 != b2)) (fun _ => next)
  | WordInstr.shl1 dst src next =>
    compileRowPass len pc sub wks false src src dst true
      (fun c b1 _ => (b1, c)) (fun _ => next)
  | WordInstr.shr1 dst src next => compileShr1 len pc sub wks dst src next
  | WordInstr.cmpLt r1 r2 onLt onGe =>
    compileRowPass len pc sub wks false r1 r2 r1 false
      (fun lt b1 b2 => (if b1 != b2 then b2 else lt, false))
      (fun lt => if lt then onLt else onGe)
  | WordInstr.jz r onZero onNz =>
    compileRowPass len pc sub wks false r r r false
      (fun nz b1 _ => (nz || b1, false)) (fun nz => if nz then onNz else onZero)
  | WordInstr.dataReset next =>
    if sub = 0 then
      match ds with
      | TapeSym.leftEnd => ⟨wks, TapeMove.right, TapeMove.stay, TapeMove.stay,
          wordTarget S len next⟩
      | _ => ⟨wks, TapeMove.left, TapeMove.stay, TapeMove.stay, pc * S⟩
    else rej
  | WordInstr.dataStep onZero onOne onOOB =>
    if sub = 0 then
      match ds with
      | TapeSym.leftEnd => rej
      | TapeSym.bit0 => ⟨wks, TapeMove.right, TapeMove.stay, TapeMove.stay,
          wordTarget S len onZero⟩
      | TapeSym.bit1 => ⟨wks, TapeMove.right, TapeMove.stay, TapeMove.stay,
          wordTarget S len onOne⟩
      | TapeSym.rightEnd => ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          wordTarget S len onOOB⟩
    else rej
  | WordInstr.witReset next =>
    if sub = 0 then
      match ws with
      | TapeSym.leftEnd => ⟨wks, TapeMove.stay, TapeMove.right, TapeMove.stay,
          wordTarget S len next⟩
      | _ => ⟨wks, TapeMove.stay, TapeMove.left, TapeMove.stay, pc * S⟩
    else rej
  | WordInstr.witStep onZero onOne onOOB =>
    if sub = 0 then
      match ws with
      | TapeSym.leftEnd => rej
      | TapeSym.bit0 => ⟨wks, TapeMove.stay, TapeMove.right, TapeMove.stay,
          wordTarget S len onZero⟩
      | TapeSym.bit1 => ⟨wks, TapeMove.stay, TapeMove.right, TapeMove.stay,
          wordTarget S len onOne⟩
      | TapeSym.rightEnd => ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          wordTarget S len onOOB⟩
    else rej
  | WordInstr.allocWord next => compileAllocWord R len pc sub wks next
  | WordInstr.memLoad dst addr next =>
    if sub < B then compileMemSeek len pc sub wks addr B
    else compileMemCopy len pc sub wks false dst next
  | WordInstr.memStore addr val next =>
    if sub < B then compileMemSeek len pc sub wks addr B
    else compileMemCopy len pc sub wks true val next
  | WordInstr.accept => acc
  | WordInstr.reject => rej

/-- Global TM transition function for a compiled `WordInstr R` program. -/
def compileWordTrans {R : ℕ} (prog : List (WordInstr R)) (q : ℕ)
    (ds ws : TapeSym) (wks : WorkSym) : TransEntry :=
  let S := wordStride R
  let len := prog.length
  let pc := q / S
  let sub := q % S
  match prog[pc]? with
  | none => ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.stay, len * S + 1⟩
  | some ins => compileWordInstr len pc ins sub ds ws wks

/-! ## 4. Next-State Bound & Single-Step `runVM` Lemmas -/

private theorem wordTarget_lt {S len tgt : ℕ} (hS : 0 < S) :
    wordTarget S len tgt < len * S + 2 := by
  unfold wordTarget
  split_ifs with h
  · have := Nat.mul_lt_mul_of_pos_right h hS
    omega
  · omega

private theorem wloc_lt {R len pc sub : ℕ} (hpc : pc < len) (hsub : sub < wordStride R) :
    pc * wordStride R + sub < len * wordStride R + 2 := by
  have : (pc + 1) * wordStride R ≤ len * wordStride R := Nat.mul_le_mul_right _ hpc
  nlinarith

private theorem wloc_ite {P : Prop} [Decidable P] {a b : TransEntry} {B : ℕ}
    (ha : a.nextState < B) (hb : b.nextState < B) : (if P then a else b).nextState < B := by
  split_ifs <;> assumption

private theorem compileInitTape_lt {R len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (next : ℕ) : (compileInitTape R len pc sub wks next).nextState < len * wordStride R + 2 := by
  have hS : 0 < wordStride R := by unfold wordStride; omega
  have hC : regColStride R = R + 2 := rfl
  have hlt1 : 1 < wordStride R := by unfold wordStride; omega
  have hlt2 : 2 * regColStride R + 1 < wordStride R := by unfold wordStride regColStride; omega
  unfold compileInitTape
  dsimp only
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact wloc_lt hpc hlt1
  rw [if_neg h0]
  by_cases h1 : sub < 2 * regColStride R
  · rw [if_pos h1]
    exact wloc_lt hpc (by unfold wordStride regColStride at *; omega)
  rw [if_neg h1]
  by_cases h2 : sub = 2 * regColStride R
  · rw [if_pos h2]; exact wloc_lt hpc hlt2
  rw [if_neg h2]
  by_cases h3 : sub = 2 * regColStride R + 1
  · rw [if_pos h3]
    by_cases hb : wks = WorkSym.blank
    · rw [if_pos hb]; exact wordTarget_lt hS
    · rw [if_neg hb]; exact wloc_lt hpc hlt2
  rw [if_neg h3]; dsimp only; omega

private theorem compileGrowWidth_lt {R len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (next : ℕ) : (compileGrowWidth R len pc sub wks next).nextState < len * wordStride R + 2 := by
  have hS : 0 < wordStride R := by unfold wordStride; omega
  have hlt1 : 1 < wordStride R := by unfold wordStride; omega
  have hlt2 : 2 < wordStride R := by unfold wordStride; omega
  have hltC2 : regColStride R + 2 < wordStride R := by unfold wordStride regColStride; omega
  have hlt2C1 : 2 * regColStride R + 1 < wordStride R := by unfold wordStride regColStride; omega
  have hlt3C1 : 3 * regColStride R + 1 < wordStride R := by unfold wordStride regColStride; omega
  unfold compileGrowWidth
  dsimp only
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact wloc_lt hpc hlt1
  rw [if_neg h0]
  by_cases h1 : sub = 1
  · rw [if_pos h1]
    split_ifs
    · exact wloc_lt hpc hlt2
    · exact wloc_lt hpc hltC2
    · dsimp only; omega
  rw [if_neg h1]
  by_cases h2 : sub < regColStride R + 1
  · rw [if_pos h2]
    split_ifs
    · exact wloc_lt hpc (by unfold wordStride regColStride at *; omega)
    · exact wloc_lt hpc hlt1
  rw [if_neg h2]
  by_cases h3 : sub < 2 * regColStride R + 1
  · rw [if_pos h3]
    split_ifs
    · exact wloc_lt hpc (by unfold wordStride regColStride at *; omega)
    · exact wloc_lt hpc hlt2C1
  rw [if_neg h3]
  by_cases h4 : sub < 3 * regColStride R + 1
  · rw [if_pos h4]
    split_ifs
    · exact wloc_lt hpc (by unfold wordStride regColStride at *; omega)
    · exact wloc_lt hpc hlt3C1
  rw [if_neg h4]
  by_cases h5 : sub = 3 * regColStride R + 1
  · rw [if_pos h5]
    split_ifs
    · exact wordTarget_lt hS
    · exact wloc_lt hpc hlt3C1
  rw [if_neg h5]; exact by dsimp only; omega

private lemma rowPass_sr_bound {a b c C : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (a * 4 + b * 2 + c) * C ≤ 7 * C :=
  Nat.mul_le_mul_right C (by omega)

private lemma rowPass_sl_bound {a b C : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (a * 2 + b) * C ≤ 3 * C :=
  Nat.mul_le_mul_right C (by omega)

private lemma mul_lt_of_lt_bound {a b k m : ℕ} (ha : a < k) (hb : b < m) :
    a * m + b < k * m := by
  have : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
  nlinarith

private lemma mul_le_one_bound {a b : ℕ} (ha : a ≤ 1) :
    a * b ≤ b := by
  nlinarith

private theorem compileRowPass_lt {R : ℕ} {len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (initC : Bool) (r1 r2 dst : Fin R) (writeDst : Bool)
    (rowFn : Bool → Bool → Bool → Bool × Bool) (onDone : Bool → ℕ) :
    (compileRowPass len pc sub wks initC r1 r2 dst writeDst rowFn onDone).nextState <
      len * wordStride R + 2 := by
  have hS : 0 < wordStride R := by unfold wordStride; omega
  have hR : 0 < R := r1.pos
  have hC : regColStride R = R + 2 := rfl
  have hCpos : 0 < regColStride R := by omega
  have hSW : wordStride R = 32 * regColStride R + 96 := rfl
  unfold compileRowPass
  dsimp only
  by_cases h0 : sub = 0
  · rw [if_pos h0]
    have hb : (wBoolIdx initC * 4) * regColStride R ≤ 4 * regColStride R :=
      Nat.mul_le_mul_right _ (by have := wBoolIdx_le_one initC; omega)
    apply wloc_lt hpc; omega
  rw [if_neg h0]
  by_cases h1 : sub < 1 + 8 * regColStride R
  · rw [if_pos h1]
    set off := sub - 1
    set st := off / regColStride R
    set col := off % regColStride R
    have hcol : col < regColStride R := Nat.mod_lt _ hCpos
    have hst : st < 8 := by rw [Nat.div_lt_iff_lt_mul hCpos]; dsimp only [off]; omega
    by_cases hc0 : col = 0
    · rw [if_pos hc0]
      by_cases hw0 : wks = WorkSym.zero
      · rw [if_pos hw0]
        have hwbi := wBoolIdx_le_one (decide ((st / 4) % 2 = 1))
        apply wloc_lt hpc; omega
      rw [if_neg hw0]
      by_cases hw1 : wks = WorkSym.one
      · rw [if_pos hw1]
        have hbi : (wBoolIdx (decide ((st / 4) % 2 = 1)) * 4) * regColStride R ≤
            4 * regColStride R :=
          Nat.mul_le_mul_right _ (by have := wBoolIdx_le_one (decide ((st / 4) % 2 = 1)); omega)
        apply wloc_lt hpc; omega
      rw [if_neg hw1]; dsimp only; omega
    rw [if_neg hc0]
    by_cases hcR : col ≤ R
    · rw [if_pos hcR]
      have h1' := wBoolIdx_le_one (decide ((st / 4) % 2 = 1))
      have h2' := wBoolIdx_le_one (if col = 1 + r1.val then wks == WorkSym.one else
        decide ((st / 2) % 2 = 1))
      have h3' := wBoolIdx_le_one (if col = 1 + r2.val then wks == WorkSym.one else
        decide (st % 2 = 1))
      have hm := rowPass_sr_bound (C := regColStride R) h1' h2' h3'
      apply wloc_lt hpc; omega
    rw [if_neg hcR]
    have h1' := wBoolIdx_le_one (rowFn (decide ((st / 4) % 2 = 1)) (decide ((st / 2) % 2 = 1))
      (decide (st % 2 = 1))).1
    have h2' := wBoolIdx_le_one (rowFn (decide ((st / 4) % 2 = 1)) (decide ((st / 2) % 2 = 1))
      (decide (st % 2 = 1))).2
    have hm := rowPass_sl_bound (C := regColStride R) h1' h2'
    apply wloc_lt hpc; omega
  rw [if_neg h1]
  by_cases h2 : sub < 1 + 12 * regColStride R
  · rw [if_pos h2]
    set off := sub - (1 + 8 * regColStride R)
    set st := off / regColStride R
    set col := off % regColStride R
    have hcol : col < regColStride R := Nat.mod_lt _ hCpos
    have hst : st < 4 := by rw [Nat.div_lt_iff_lt_mul hCpos]; dsimp only [off]; omega
    by_cases hc0 : col = 0
    · rw [if_pos hc0]
      have h1' := Nat.mul_le_mul_right (regColStride R)
        (wBoolIdx_le_one (decide ((st / 2) % 2 = 1)))
      apply wloc_lt hpc; omega
    rw [if_neg hc0]
    have hm := Nat.mul_le_mul_right (regColStride R) (show st ≤ 3 by omega)
    apply wloc_lt hpc; omega
  rw [if_neg h2]
  by_cases h3 : sub < 1 + 14 * regColStride R
  · rw [if_pos h3]
    set off := sub - (1 + 12 * regColStride R)
    set c' := off / regColStride R
    set col := off % regColStride R
    have hcol : col < regColStride R := Nat.mod_lt _ hCpos
    have hc' : c' < 2 := by rw [Nat.div_lt_iff_lt_mul hCpos]; dsimp only [off]; omega
    have hm1 : c' * regColStride R ≤ regColStride R :=
      mul_le_one_bound (show c' ≤ 1 by omega)
    have hm4 : (c' * 4) * regColStride R ≤ 4 * regColStride R :=
      Nat.mul_le_mul_right _ (show c' * 4 ≤ 4 by omega)
    by_cases hcn : col + 1 < regColStride R
    · rw [if_pos hcn]; apply wloc_lt hpc; omega
    rw [if_neg hcn]; apply wloc_lt hpc; omega
  rw [if_neg h3]
  by_cases h4 : sub < 1 + 14 * regColStride R + 2
  · rw [if_pos h4]
    split_ifs
    · exact wordTarget_lt hS
    · exact wloc_lt hpc (by omega)
  rw [if_neg h4]
  dsimp only; omega

private theorem compileShr1_lt {R : ℕ} {len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (dst src : Fin R) (next : ℕ) :
    (compileShr1 len pc sub wks dst src next).nextState < len * wordStride R + 2 := by
  have hS : 0 < wordStride R := by unfold wordStride; omega
  have hR : 0 < R := dst.pos
  have hC : regColStride R = R + 2 := rfl
  have hCpos : 0 < regColStride R := by omega
  have hSW : wordStride R = 32 * regColStride R + 96 := rfl
  unfold compileShr1
  dsimp only
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact wloc_lt hpc (by omega)
  rw [if_neg h0]
  by_cases h1 : sub < 1 + regColStride R
  · rw [if_pos h1]
    split_ifs <;> first | exact wloc_lt hpc (by omega) | (dsimp only; omega)
  rw [if_neg h1]
  by_cases h2 : sub < 1 + 5 * regColStride R
  · rw [if_pos h2]
    set off := sub - (1 + regColStride R)
    set st := off / regColStride R
    set col := off % regColStride R
    have hcol : col < regColStride R := Nat.mod_lt _ hCpos
    have hst : st < 4 := by rw [Nat.div_lt_iff_lt_mul hCpos]; dsimp only [off]; omega
    have h1' := wBoolIdx_le_one (decide ((st / 2) % 2 = 1))
    by_cases hcs : col = 1 + src.val
    · rw [if_pos hcs]
      have h2' := wBoolIdx_le_one (wks == WorkSym.one)
      have hm := rowPass_sl_bound (C := regColStride R) h1' h2'
      by_cases hc0 : col = 0
      · rw [if_pos hc0]; apply wloc_lt hpc; omega
      · rw [if_neg hc0]; apply wloc_lt hpc; omega
    · rw [if_neg hcs]
      have h2' := wBoolIdx_le_one (decide (st % 2 = 1))
      have hm := rowPass_sl_bound (C := regColStride R) h1' h2'
      by_cases hc0 : col = 0
      · rw [if_pos hc0]; apply wloc_lt hpc; omega
      · rw [if_neg hc0]; apply wloc_lt hpc; omega
  rw [if_neg h2]
  by_cases h3 : sub < 1 + 9 * regColStride R
  · rw [if_pos h3]
    set off := sub - (1 + 5 * regColStride R)
    set st := off / regColStride R
    set col := off % regColStride R
    have hcol : col < regColStride R := Nat.mod_lt _ hCpos
    have hst : st < 4 := by rw [Nat.div_lt_iff_lt_mul hCpos]; dsimp only [off]; omega
    have hm1 := Nat.mul_le_mul_right (regColStride R) (show st ≤ 3 by omega)
    have h2' := wBoolIdx_le_one (decide (st % 2 = 1))
    have hm2 := Nat.mul_le_mul_right (regColStride R) h2'
    by_cases hcn : col + 1 < regColStride R
    · rw [if_pos hcn]; apply wloc_lt hpc; omega
    · rw [if_neg hcn]; apply wloc_lt hpc; omega
  rw [if_neg h3]
  by_cases h4 : sub < 1 + 11 * regColStride R
  · rw [if_pos h4]
    set off := sub - (1 + 9 * regColStride R)
    set c := off / regColStride R
    set col := off % regColStride R
    have hcol : col < regColStride R := Nat.mod_lt _ hCpos
    have hc : c < 2 := by rw [Nat.div_lt_iff_lt_mul hCpos]; dsimp only [off]; omega
    have hm := Nat.mul_le_mul_right (regColStride R) (show c ≤ 1 by omega)
    by_cases hc0 : col = 0
    · rw [if_pos hc0]; apply wloc_lt hpc; omega
    · rw [if_neg hc0]; apply wloc_lt hpc; omega
  rw [if_neg h4]
  by_cases h5 : sub < 1 + 11 * regColStride R + 2
  · rw [if_pos h5]
    set c := sub - (1 + 11 * regColStride R)
    have hc : c < 2 := by omega
    have hm := Nat.mul_le_mul_right (regColStride R) (show c * 2 ≤ 2 by omega)
    by_cases hw : wks = WorkSym.blank
    · rw [if_pos hw]; exact wordTarget_lt hS
    · rw [if_neg hw]; apply wloc_lt hpc; omega
  rw [if_neg h5]; dsimp only; omega

private theorem subWalkToMem_lt {R len pc base nextSub sub : ℕ} (hpc : pc < len)
    (wks : WorkSym) (hsb : base + 2 * regColStride R < wordStride R)
    (hnext : nextSub < wordStride R) :
    (subWalkToMem R len pc base nextSub sub wks).nextState < len * wordStride R + 2 := by
  have hC : regColStride R = R + 2 := rfl
  unfold subWalkToMem; dsimp only
  by_cases h0 : sub - base = 0
  · rw [if_pos h0]
    repeat' apply wloc_ite
    all_goals dsimp only; first | exact wloc_lt hpc (by omega) | omega
  rw [if_neg h0]
  by_cases h1 : sub - base < regColStride R
  · rw [if_pos h1]
    repeat' apply wloc_ite
    all_goals dsimp only; exact wloc_lt hpc (by omega)
  rw [if_neg h1]
  by_cases h2 : sub - base - regColStride R + 1 < regColStride R
  · rw [if_pos h2]; apply wloc_lt hpc; omega
  rw [if_neg h2]; exact wloc_lt hpc hnext

private theorem subAdvMark_lt {R len pc base onHit onDone sub : ℕ} (hpc : pc < len)
    (wks : WorkSym) (hsb : base + 2 * regColStride R + 2 ≤ wordStride R)
    (hhit : onHit < wordStride R) (hdn : onDone < wordStride R) :
    (subAdvMark R len pc base onHit onDone sub wks).nextState < len * wordStride R + 2 := by
  have hC : regColStride R = R + 2 := rfl
  unfold subAdvMark; dsimp only
  by_cases h0 : sub - base = 0
  · rw [if_pos h0]
    repeat' apply wloc_ite
    all_goals dsimp only; first | exact wloc_lt hpc (by omega) | omega
  rw [if_neg h0]
  by_cases h1 : sub - base = 1
  · rw [if_pos h1]
    repeat' apply wloc_ite
    all_goals dsimp only; first | exact wloc_lt hpc hdn | exact wloc_lt hpc (by omega) | omega
  rw [if_neg h1]
  by_cases h2 : sub - base < regColStride R + 1
  · rw [if_pos h2]
    by_cases h2a : sub - base < regColStride R
    · rw [if_pos h2a]; exact wloc_lt hpc (by omega)
    · rw [if_neg h2a]; exact wloc_lt hpc (by omega)
  rw [if_neg h2]
  by_cases h3 : sub - base = regColStride R + 1
  · rw [if_pos h3]
    repeat' apply wloc_ite
    all_goals dsimp only; first | exact wloc_lt hpc hdn | exact wloc_lt hpc (by omega) | omega
  rw [if_neg h3]
  by_cases h4 : sub - base < 2 * regColStride R + 1
  · rw [if_pos h4]
    by_cases h4a : sub - base < 2 * regColStride R
    · rw [if_pos h4a]; exact wloc_lt hpc (by omega)
    · rw [if_neg h4a]; exact wloc_lt hpc (by omega)
  rw [if_neg h4]
  by_cases h5 : sub - base = 2 * regColStride R + 1
  · rw [if_pos h5]; exact wloc_lt hpc hhit
  rw [if_neg h5]; dsimp only; omega

private theorem subMemAccess_lt {R len pc base : ℕ} {mode : Fin 3} {on0 on1 sub : ℕ}
    (hpc : pc < len) (wks : WorkSym) (hsb : base + 10 ≤ wordStride R)
    (h0 : on0 < wordStride R) (h1 : on1 < wordStride R) :
    (subMemAccess R len pc base mode on0 on1 sub wks).nextState < len * wordStride R + 2 := by
  unfold subMemAccess
  dsimp only
  repeat' apply wloc_ite
  all_goals
    dsimp only
    first
    | exact wloc_lt (R := R) hpc h0
    | exact wloc_lt (R := R) hpc h1
    | exact wloc_lt (R := R) hpc (by omega)
    | omega

private theorem subMemUnmark_lt {R len pc base retDone sub : ℕ} (hpc : pc < len)
    (wks : WorkSym) (hsb : base + 8 ≤ wordStride R) (hret : retDone < wordStride R) :
    (subMemUnmark R len pc base retDone sub wks).nextState < len * wordStride R + 2 := by
  unfold subMemUnmark
  dsimp only
  repeat' apply wloc_ite
  all_goals
    dsimp only
    first
    | exact wloc_lt (R := R) hpc hret
    | exact wloc_lt (R := R) hpc (by omega)
    | omega

private theorem compileAllocWord_lt {R len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (next : ℕ) : (compileAllocWord R len pc sub wks next).nextState < len * wordStride R + 2 := by
  have hS : 0 < wordStride R := by unfold wordStride; omega
  have hC : regColStride R = R + 2 := rfl
  have hSW : wordStride R = 32 * regColStride R + 96 := rfl
  unfold compileAllocWord; dsimp only
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact wloc_lt hpc (by omega)
  rw [if_neg h0]
  by_cases h1 : sub < 2 * regColStride R + 1
  · rw [if_pos h1]; exact subWalkToMem_lt hpc wks (by omega) (by omega)
  rw [if_neg h1]
  by_cases h2 : sub = 2 * regColStride R + 1
  · rw [if_pos h2]; by_cases hw : wks = WorkSym.blank
    · rw [if_pos hw]; exact wloc_lt hpc (by omega)
    · rw [if_neg hw]; exact wloc_lt hpc (by omega)
  rw [if_neg h2]
  by_cases h3 : sub = 2 * regColStride R + 2
  · rw [if_pos h3]; exact wloc_lt hpc (by omega)
  rw [if_neg h3]
  by_cases h4 : sub = 2 * regColStride R + 3
  · rw [if_pos h4]; exact wloc_lt hpc (by omega)
  rw [if_neg h4]
  by_cases h5 : sub = 2 * regColStride R + 4
  · rw [if_pos h5]; by_cases hw : wks = WorkSym.blank
    · rw [if_pos hw]; exact wloc_lt hpc (by omega)
    · rw [if_neg hw]; exact wloc_lt hpc (by omega)
  rw [if_neg h5]
  by_cases h6 : sub < 3 * regColStride R + 4
  · rw [if_pos h6]; by_cases hc : sub - (2 * regColStride R + 5) < R + 1
    · rw [if_pos hc]; exact wloc_lt hpc (by omega)
    · rw [if_neg hc]; dsimp only; omega
  rw [if_neg h6]
  by_cases h7 : sub = 3 * regColStride R + 4
  · rw [if_pos h7]; exact wloc_lt hpc (by omega)
  rw [if_neg h7]
  by_cases h8 : sub < 5 * regColStride R + 7
  · rw [if_pos h8]; exact subAdvMark_lt hpc wks (by omega) (by omega) (by omega)
  rw [if_neg h8]
  by_cases ha0 : sub = 5 * regColStride R + 7
  · rw [if_pos ha0]
    repeat' apply wloc_ite
    all_goals (dsimp only; exact wloc_lt (R := R) hpc (by omega))
  rw [if_neg ha0]
  by_cases ha1 : sub = 5 * regColStride R + 7 + 1
  · rw [if_pos ha1]; exact wloc_lt hpc (by omega)
  rw [if_neg ha1]
  by_cases ha2 : sub = 5 * regColStride R + 7 + 2
  · rw [if_pos ha2]; exact wloc_lt hpc (by omega)
  rw [if_neg ha2]
  by_cases hrd : sub = 5 * regColStride R + 10
  · rw [if_pos hrd]
    repeat' apply wloc_ite
    all_goals (dsimp only; first | exact wordTarget_lt hS | exact wloc_lt (R := R) hpc (by omega))
  rw [if_neg hrd]
  by_cases hrl : sub = 5 * regColStride R + 11
  · rw [if_pos hrl]
    repeat' apply wloc_ite
    all_goals (dsimp only; exact wloc_lt (R := R) hpc (by omega))
  rw [if_neg hrl]
  by_cases h10 : sub < 5 * regColStride R + 12 + (R + 1)
  · rw [if_pos h10]
    by_cases hc : sub - (5 * regColStride R + 12) + 1 < R + 1
    · rw [if_pos hc]; exact wloc_lt hpc (by omega)
    · rw [if_neg hc]; exact wloc_lt hpc (by omega)
  rw [if_neg h10]; dsimp only; omega

private theorem compileMemSeek_lt {R : ℕ} {len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (addr : Fin R) (startCopy : ℕ) (hsc : startCopy < wordStride R) :
    (compileMemSeek len pc sub wks addr startCopy).nextState < len * wordStride R + 2 := by
  have hC : regColStride R = R + 2 := rfl
  have hSW : wordStride R = 32 * regColStride R + 96 := rfl
  unfold compileMemSeek; dsimp only
  by_cases h0 : sub = 0
  · rw [if_pos h0]; exact wloc_lt hpc (by omega)
  rw [if_neg h0]
  by_cases h1 : sub < 2 * regColStride R + 1
  · rw [if_pos h1]; exact subWalkToMem_lt hpc wks (by omega) (by omega)
  rw [if_neg h1]
  by_cases h21 : sub = 2 * regColStride R + 1
  · rw [if_pos h21]
    repeat' apply wloc_ite
    all_goals (dsimp only; first | exact wloc_lt (R := R) hpc (by omega) | omega)
  rw [if_neg h21]
  by_cases h22 : sub = 2 * regColStride R + 2
  · rw [if_pos h22]; exact wloc_lt hpc (by omega)
  rw [if_neg h22]
  by_cases h23 : sub = 2 * regColStride R + 3
  · rw [if_pos h23]
    repeat' apply wloc_ite
    all_goals (dsimp only; exact wloc_lt (R := R) hpc (by omega))
  rw [if_neg h23]
  by_cases h24 : sub = 2 * regColStride R + 4
  · rw [if_pos h24]
    repeat' apply wloc_ite
    all_goals
      dsimp only
      first | exact wloc_lt (R := R) hpc hsc | exact wloc_lt (R := R) hpc (by omega) | omega
  rw [if_neg h24]
  by_cases h3 : sub < 3 * regColStride R + 4
  · rw [if_pos h3]
    repeat' apply wloc_ite
    all_goals (dsimp only; exact wloc_lt (R := R) hpc (by omega))
  rw [if_neg h3]
  by_cases h34 : sub = 3 * regColStride R + 4
  · rw [if_pos h34]; exact wloc_lt hpc (by omega)
  rw [if_neg h34]
  by_cases h44 : sub = 4 * regColStride R + 4
  · rw [if_pos h44]
    repeat' apply wloc_ite
    all_goals (dsimp only; exact wloc_lt (R := R) hpc (by omega))
  rw [if_neg h44]
  by_cases h45 : sub = 4 * regColStride R + 5
  · rw [if_pos h45]
    repeat' apply wloc_ite
    all_goals (dsimp only; first | exact wloc_lt (R := R) hpc (by omega) | omega)
  rw [if_neg h45]
  by_cases h5 : sub < 5 * regColStride R + 5
  · rw [if_pos h5]
    repeat' apply wloc_ite
    all_goals (dsimp only; first | exact wloc_lt (R := R) hpc (by omega) | omega)
  rw [if_neg h5]
  by_cases h6 : sub = 5 * regColStride R + 6
  · rw [if_pos h6]
    repeat' apply wloc_ite
    all_goals (dsimp only; exact wloc_lt (R := R) hpc (by omega))
  rw [if_neg h6]
  by_cases h7 : sub < 7 * regColStride R + 7
  · rw [if_pos h7]; exact subWalkToMem_lt hpc wks (by omega) (by omega)
  rw [if_neg h7]
  repeat' apply wloc_ite
  all_goals (dsimp only; first | exact wloc_lt (R := R) hpc (by omega) | omega)

private theorem compileMemCopyInit_lt {R : ℕ} {len pc sub : ℕ} (hpc : pc < len)
    (wks : WorkSym) (_hsub : sub < 11 * regColStride R + 19) :
    (compileMemCopyInit (R := R) len pc sub wks).nextState < len * wordStride R + 2 := by
  have hC : regColStride R = R + 2 := rfl
  have hSW : wordStride R = 32 * regColStride R + 96 := rfl
  unfold compileMemCopyInit; dsimp only
  by_cases h0 : sub = 8 * regColStride R + 16
  · rw [if_pos h0]; by_cases hw : wks = WorkSym.blank
    · rw [if_pos hw]; apply wloc_lt hpc; omega
    · rw [if_neg hw]; apply wloc_lt hpc; omega
  rw [if_neg h0]
  by_cases h1 : sub < 8 * regColStride R + 16 + R + 2
  · rw [if_pos h1]
    by_cases hc : sub - (8 * regColStride R + 16 + 1) < R + 1
    · rw [if_pos hc]; apply wloc_lt hpc; omega
    · rw [if_neg hc]; dsimp only; omega
  rw [if_neg h1]
  by_cases h2 : sub = 8 * regColStride R + 16 + R + 2
  · rw [if_pos h2]; apply wloc_lt hpc; omega
  rw [if_neg h2]
  exact subAdvMark_lt hpc wks (by omega) (by omega) (by omega)

private theorem compileMemCopyLoad_lt {R : ℕ} {len pc sub : ℕ} (hpc : pc < len)
    (wks : WorkSym) (rVal : Fin R)
    (_hlo : 11 * regColStride R + 20 ≤ sub) (hhi : sub < 17 * regColStride R + 32) :
    (compileMemCopyLoad len pc sub wks rVal).nextState < len * wordStride R + 2 := by
  have hC : regColStride R = R + 2 := rfl
  have hCpos : 0 < regColStride R := by omega
  have hSW : wordStride R = 32 * regColStride R + 96 := rfl
  unfold compileMemCopyLoad; dsimp only
  by_cases h0 : sub < 13 * regColStride R + 20
  · rw [if_pos h0]; exact subWalkToMem_lt hpc wks (by omega) (by omega)
  rw [if_neg h0]
  by_cases h1 : sub < 13 * regColStride R + 30
  · rw [if_pos h1]; exact subMemAccess_lt hpc wks (by omega) (by omega) (by omega)
  rw [if_neg h1]
  by_cases h2 : sub < 13 * regColStride R + 32
  · rw [if_pos h2]
    have hm : (sub - (13 * regColStride R + 30)) * regColStride R ≤ regColStride R :=
      mul_le_one_bound (show sub - (13 * regColStride R + 30) ≤ 1 by omega)
    by_cases hw : wks = WorkSym.blank
    · rw [if_pos hw]; apply wloc_lt hpc; omega
    · rw [if_neg hw]; apply wloc_lt hpc; omega
  rw [if_neg h2]
  by_cases h3 : sub < 15 * regColStride R + 32
  · rw [if_pos h3]
    set off := sub - (13 * regColStride R + 32)
    have hbit : off / regColStride R < 2 := by
      rw [Nat.div_lt_iff_lt_mul hCpos]; dsimp only [off]; omega
    have hcol : off % regColStride R < regColStride R := Nat.mod_lt _ hCpos
    by_cases hc : off % regColStride R < R + 1
    · rw [if_pos hc]
      have hm := mul_lt_of_lt_bound hbit hcol
      apply wloc_lt hpc; omega
    rw [if_neg hc]
    by_cases hw : wks = WorkSym.one
    · rw [if_pos hw]
      have hm := mul_lt_of_lt_bound hbit (show regColStride R - 2 < regColStride R by omega)
      apply wloc_lt hpc; omega
    rw [if_neg hw]
    have hm : (off / regColStride R) * regColStride R ≤ regColStride R :=
      mul_le_one_bound (show off / regColStride R ≤ 1 by omega)
    apply wloc_lt hpc; omega
  rw [if_neg h3]
  set off := sub - (15 * regColStride R + 32)
  have hbit : off / regColStride R < 2 := by
    rw [Nat.div_lt_iff_lt_mul hCpos]; dsimp only [off]; omega
  have hcol : off % regColStride R < regColStride R := Nat.mod_lt _ hCpos
  by_cases hc0 : off % regColStride R = 0
  · rw [if_pos hc0]; apply wloc_lt hpc; omega
  rw [if_neg hc0]
  have hm := mul_lt_of_lt_bound hbit hcol
  apply wloc_lt hpc; omega

private theorem compileMemCopyStore_lt {R : ℕ} {len pc sub : ℕ} (hpc : pc < len)
    (wks : WorkSym) (rVal : Fin R)
    (hlo : 17 * regColStride R + 32 ≤ sub) (hhi : sub < 23 * regColStride R + 52) :
    (compileMemCopyStore len pc sub wks rVal).nextState < len * wordStride R + 2 := by
  have hC : regColStride R = R + 2 := rfl
  have hCpos : 0 < regColStride R := by omega
  have hSW : wordStride R = 32 * regColStride R + 96 := rfl
  unfold compileMemCopyStore; dsimp only
  by_cases h0 : sub < 19 * regColStride R + 32
  · rw [if_pos h0]
    set off := sub - (17 * regColStride R + 32)
    have hb0 : off / regColStride R < 2 := by
      rw [Nat.div_lt_iff_lt_mul hCpos]; dsimp only [off]; omega
    have hbit : (if off % regColStride R = 1 + rVal.val then
        if wks = WorkSym.one then 1 else 0 else off / regColStride R) < 2 := by
      split_ifs <;> omega
    by_cases hc0 : off % regColStride R = 0
    · rw [if_pos hc0]
      have hm := Nat.mul_le_mul_right (2 * regColStride R) (show
        (if off % regColStride R = 1 + rVal.val then
          if wks = WorkSym.one then 1 else 0 else off / regColStride R) ≤ 1 by omega)
      apply wloc_lt hpc; omega
    rw [if_neg hc0]
    have hcol : off % regColStride R < regColStride R := Nat.mod_lt _ hCpos
    have hm := mul_lt_of_lt_bound hbit hcol
    apply wloc_lt hpc; omega
  rw [if_neg h0]
  by_cases h1 : sub < 23 * regColStride R + 32
  · rw [if_pos h1]
    have h2C : 0 < 2 * regColStride R := by omega
    have hbit : (sub - (19 * regColStride R + 32)) / (2 * regColStride R) ≤ 1 := by
      have : (sub - (19 * regColStride R + 32)) / (2 * regColStride R) < 2 := by
        rw [Nat.div_lt_iff_lt_mul h2C]; omega
      omega
    have hm1 := Nat.mul_le_mul_right (2 * regColStride R) hbit
    have hm2 := Nat.mul_le_mul_right 10 hbit
    exact subWalkToMem_lt hpc wks (by omega) (by omega)
  rw [if_neg h1]
  have hbit : (sub - (23 * regColStride R + 32)) / 10 ≤ 1 := by
    have : (sub - (23 * regColStride R + 32)) / 10 < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    omega
  have hm1 := Nat.mul_le_mul_right 10 hbit
  exact subMemAccess_lt hpc wks (by omega) (by omega) (by omega)

private theorem compileMemCopyDone_lt {R : ℕ} {len pc sub : ℕ} (hpc : pc < len)
    (wks : WorkSym) (next : ℕ) (_hlo : 23 * regColStride R + 52 ≤ sub) :
    (compileMemCopyDone (R := R) len pc sub wks next).nextState < len * wordStride R + 2 := by
  have hS : 0 < wordStride R := by unfold wordStride; omega
  have hC : regColStride R = R + 2 := rfl
  have hSW : wordStride R = 32 * regColStride R + 96 := rfl
  unfold compileMemCopyDone; dsimp only
  by_cases h0 : sub = 23 * regColStride R + 52
  · rw [if_pos h0]; by_cases hw : wks = WorkSym.blank
    · rw [if_pos hw]; apply wloc_lt hpc; omega
    · rw [if_neg hw]; apply wloc_lt hpc; omega
  rw [if_neg h0]
  by_cases h1 : sub < 24 * regColStride R + 53
  · rw [if_pos h1]
    by_cases hc : sub - (23 * regColStride R + 53) < R + 1
    · rw [if_pos hc]; apply wloc_lt hpc; omega
    · rw [if_neg hc]; apply wloc_lt hpc; omega
  rw [if_neg h1]
  by_cases h2 : sub < 26 * regColStride R + 53
  · rw [if_pos h2]; exact subWalkToMem_lt hpc wks (by omega) (by omega)
  rw [if_neg h2]
  by_cases h3 : sub < 26 * regColStride R + 61
  · rw [if_pos h3]; exact subMemUnmark_lt hpc wks (by omega) (by omega)
  rw [if_neg h3]
  by_cases h4 : sub = 26 * regColStride R + 61
  · rw [if_pos h4]; by_cases hw : wks = WorkSym.blank
    · rw [if_pos hw]; exact wordTarget_lt hS
    · rw [if_neg hw]; apply wloc_lt hpc; omega
  rw [if_neg h4]; dsimp only; omega

private theorem compileMemCopy_lt {R : ℕ} {len pc sub : ℕ} (hpc : pc < len) (wks : WorkSym)
    (isStore : Bool) (rVal : Fin R) (next : ℕ) :
    (compileMemCopy len pc sub wks isStore rVal next).nextState < len * wordStride R + 2 := by
  have hC : regColStride R = R + 2 := rfl
  have hSW : wordStride R = 32 * regColStride R + 96 := rfl
  unfold compileMemCopy; dsimp only
  by_cases h0 : sub < 11 * regColStride R + 19
  · rw [if_pos h0]; exact compileMemCopyInit_lt hpc wks h0
  rw [if_neg h0]
  by_cases h1 : sub = 11 * regColStride R + 19
  · rw [if_pos h1]; by_cases hs : isStore = true
    · rw [if_pos hs]; apply wloc_lt hpc; omega
    · rw [if_neg hs]; apply wloc_lt hpc; omega
  rw [if_neg h1]
  by_cases h2 : sub < 17 * regColStride R + 32
  · rw [if_pos h2]; exact compileMemCopyLoad_lt hpc wks rVal (by omega) h2
  rw [if_neg h2]
  by_cases h3 : sub < 23 * regColStride R + 52
  · rw [if_pos h3]; exact compileMemCopyStore_lt hpc wks rVal (by omega) h3
  rw [if_neg h3]
  exact compileMemCopyDone_lt hpc wks next (by omega)

theorem compileWordTrans_nextState_lt {R : ℕ} (prog : List (WordInstr R)) (q : ℕ)
    (ds ws : TapeSym) (wks : WorkSym) :
    (compileWordTrans prog q ds ws wks).nextState < prog.length * wordStride R + 2 := by
  have hS : 0 < wordStride R := by unfold wordStride; omega
  have hC : 8 * regColStride R + 16 < wordStride R := by unfold wordStride regColStride; omega
  unfold compileWordTrans
  dsimp only
  cases hget : prog[q / wordStride R]? with
  | none => dsimp only; omega
  | some ins =>
    have hpc : q / wordStride R < prog.length := (List.getElem?_eq_some_iff.mp hget).1
    unfold compileWordInstr
    cases ins with
    | initTape next => exact compileInitTape_lt hpc wks next
    | growWidth next => exact compileGrowWidth_lt hpc wks next
    | zero dst next => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | inc dst onOv next => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | dec dst onUnd next => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | copy dst src next => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | add dst r1 r2 next => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | sub dst r1 r2 onUnd next => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | band dst r1 r2 next => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | bxor dst r1 r2 next => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | shl1 dst src next => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | shr1 dst src next => exact compileShr1_lt hpc wks dst src next
    | cmpLt r1 r2 onLt onGe => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | jz r onZero onNz => exact compileRowPass_lt hpc wks _ _ _ _ _ _ _
    | dataReset next =>
      by_cases h0 : q % wordStride R = 0
      · dsimp only [compileWordInstr]; rw [if_pos h0]
        cases ds <;> first
          | exact wordTarget_lt hS
          | simpa using wloc_lt (sub := 0) hpc hS
      · dsimp only [compileWordInstr]; rw [if_neg h0]; dsimp only; omega
    | dataStep onZero onOne onOOB =>
      by_cases h0 : q % wordStride R = 0
      · dsimp only [compileWordInstr]; rw [if_pos h0]
        cases ds <;> first | (dsimp only; omega) | exact wordTarget_lt hS
      · dsimp only [compileWordInstr]; rw [if_neg h0]; dsimp only; omega
    | witReset next =>
      by_cases h0 : q % wordStride R = 0
      · dsimp only [compileWordInstr]; rw [if_pos h0]
        cases ws <;> first
          | exact wordTarget_lt hS
          | simpa using wloc_lt (sub := 0) hpc hS
      · dsimp only [compileWordInstr]; rw [if_neg h0]; dsimp only; omega
    | witStep onZero onOne onOOB =>
      by_cases h0 : q % wordStride R = 0
      · dsimp only [compileWordInstr]; rw [if_pos h0]
        cases ws <;> first | (dsimp only; omega) | exact wordTarget_lt hS
      · dsimp only [compileWordInstr]; rw [if_neg h0]; dsimp only; omega
    | allocWord next => exact compileAllocWord_lt hpc wks next
    | memLoad dst addr next =>
      by_cases hsub : q % wordStride R < 8 * regColStride R + 16
      · dsimp only [compileWordInstr]; rw [if_pos hsub]
        exact compileMemSeek_lt hpc wks addr _ hC
      · dsimp only [compileWordInstr]; rw [if_neg hsub]
        exact compileMemCopy_lt hpc wks false dst next
    | memStore addr val next =>
      by_cases hsub : q % wordStride R < 8 * regColStride R + 16
      · dsimp only [compileWordInstr]; rw [if_pos hsub]
        exact compileMemSeek_lt hpc wks addr _ hC
      · dsimp only [compileWordInstr]; rw [if_neg hsub]
        exact compileMemCopy_lt hpc wks true val next
    | accept => dsimp only; omega
    | reject => dsimp only; omega

/-- Single-step reduction of `runVM` executing `compileWordTrans prog`. -/
theorem runVM_wordStep {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen rem : ℕ) (cfg : VMConfig T)
    (hlt : cfg.state < prog.length * wordStride R)
    (dh' wh' kh' : ℕ) (tr : TransEntry)
    (htr : tr = compileWordTrans prog cfg.state
      (readEndmarkedTape dataBits M cfg.dataHead)
      (readEndmarkedTape witBits wLen cfg.witHead)
      (if hk : cfg.workHead < T + 1 then cfg.workTape ⟨cfg.workHead, hk⟩ else WorkSym.blank))
    (hdh : stepHead cfg.dataHead (M + 1) tr.moveData = some dh')
    (hwh : stepHead cfg.witHead (wLen + 1) tr.moveWit = some wh')
    (hkh : stepHead cfg.workHead T tr.moveWork = some kh') :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem + 1) cfg =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨tr.nextState, dh', wh', kh',
        if hk : cfg.workHead < T + 1 then
          Function.update cfg.workTape ⟨cfg.workHead, hk⟩ tr.writeWork
        else cfg.workTape⟩ := by
  set v := prog.length * wordStride R
  have hv : cfg.state ≠ v := by omega
  have hv1 : cfg.state ≠ v + 1 := by omega
  rw [runVM]
  simp only [hv, ↓reduceIte, hv1, hlt]
  set wks := if hk : cfg.workHead < T + 1 then cfg.workTape ⟨cfg.workHead, hk⟩ else WorkSym.blank
  set ds := readEndmarkedTape dataBits M cfg.dataHead
  set ws := readEndmarkedTape witBits wLen cfg.witHead
  have hread := readTransEntry_encodeProg (r := r) v cfg.state hlt (compileWordTrans prog)
    (fun q' _ ds' ws' wks' => compileWordTrans_nextState_lt prog q' ds' ws' wks') hr ds ws wks
  rw [hread, ← htr]
  dsimp only
  rw [hdh, hwh, hkh]

theorem runVM_word_accept {r T v : ℕ} (prog : Fin r → Bool) (dataBits : ℕ → Bool) (M : ℕ)
    (witBits : ℕ → Bool) (wLen rem dh wh kh : ℕ) (wt : Fin (T + 1) → WorkSym) :
    runVM prog v dataBits M witBits wLen rem ⟨v, dh, wh, kh, wt⟩ = true := by
  unfold runVM; simp

theorem runVM_word_reject {r T v : ℕ} (prog : Fin r → Bool) (dataBits : ℕ → Bool) (M : ℕ)
    (witBits : ℕ → Bool) (wLen rem dh wh kh : ℕ) (wt : Fin (T + 1) → WorkSym) :
    runVM prog v dataBits M witBits wLen rem ⟨v + 1, dh, wh, kh, wt⟩ = false := by
  unfold runVM; simp

end Superlinear.ComputationBridge.WordRAM
