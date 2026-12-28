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

public import Superlinear.ComputationBridge.WordRAMInstrProof

/-!
# Remaining Non-Memory `WordRAM` Simulation Lemmas (`WordRAMSimpleProof`)

Proves the 11 row-wise `WordInstr` corollaries (`zero`, `inc`, `dec`, `copy`, `add`, `sub`,
`band`, `bxor`, `shl1`, `cmpLt`, `jz`), `runVM_shr1`, and the tape-head instructions
(`dataReset`, `dataStep`, `witReset`, `witStep`).
-/

@[expose] public section

namespace Superlinear.ComputationBridge.WordRAM

open Superlinear Superlinear.ComputationBridge

/-! ## 1. The 11 Row-Wise `WordInstr` Corollaries -/

theorem runVM_zero {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.zero dst next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst 0) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc (WordInstr.zero dst next) hins
    false dst dst dst true (fun _ _ _ => (false, false)) (fun _ => next)
    (fun s _ _ _ _ => rfl) regs mem wt hinv hW hT dh wh rem hrem
  simpa only [rowPassFold_zero, ↓reduceIte] using h

theorem runVM_inc {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst : Fin R} {onOv next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.inc dst onOv next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    let v := regs dst + 1
    let nxt := if v = 2 ^ W then onOv else next
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst (wordMask W v)) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length nxt, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc (WordInstr.inc dst onOv next) hins
    true dst dst dst true (fun c b1 _ => (c && b1, c != b1)) (fun c => if c then onOv else next)
    (fun s _ _ _ _ => rfl) regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_inc dst regs (hinv.2.1 dst)
  simpa only [hf.1, hf.2, decide_eq_true_eq, ↓reduceIte] using h

theorem runVM_dec {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst : Fin R} {onUnd next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.dec dst onUnd next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    let v := if regs dst = 0 then 2 ^ W - 1 else regs dst - 1
    let nxt := if regs dst = 0 then onUnd else next
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst v) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length nxt, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc (WordInstr.dec dst onUnd next) hins
    true dst dst dst true (fun b b1 _ => (b && !b1, b != b1)) (fun b => if b then onUnd else next)
    (fun s _ _ _ _ => rfl) regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_dec dst regs hW (hinv.2.1 dst)
  simpa only [hf.1, hf.2, decide_eq_true_eq, ↓reduceIte] using h

theorem runVM_copy {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst src : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.copy dst src next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst (regs src)) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc (WordInstr.copy dst src next) hins
    false src src dst true (fun _ b1 _ => (false, b1)) (fun _ => next)
    (fun s _ _ _ _ => rfl) regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_copy src regs (hinv.2.1 src)
  simpa only [hf, ↓reduceIte] using h

theorem runVM_add {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst r1 r2 : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.add dst r1 r2 next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst (wordMask W (regs r1 + regs r2))) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc (WordInstr.add dst r1 r2 next) hins
    false r1 r2 dst true (fun c b1 b2 => ((b1 && b2) || (c && (b1 != b2)), (b1 != b2) != c))
    (fun _ => next) (fun s _ _ _ _ => rfl) regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_add r1 r2 regs (hinv.2.1 r1) (hinv.2.1 r2)
  simpa only [hf, ↓reduceIte] using h

theorem runVM_sub {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst r1 r2 : Fin R} {onUnd next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.sub dst r1 r2 onUnd next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    let v := if regs r1 < regs r2 then wordMask W (2 ^ W + regs r1 - regs r2)
      else regs r1 - regs r2
    let nxt := if regs r1 < regs r2 then onUnd else next
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst v) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length nxt, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc
    (WordInstr.sub dst r1 r2 onUnd next) hins false r1 r2 dst true
    (fun b b1 b2 => ((!b1 && b2) || (b && (b1 == b2)), (b1 != b2) != b))
    (fun b => if b then onUnd else next) (fun s _ _ _ _ => rfl)
    regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_sub r1 r2 regs (hinv.2.1 r1) (hinv.2.1 r2)
  simpa only [hf.1, hf.2, decide_eq_true_eq, ↓reduceIte] using h

theorem runVM_band {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst r1 r2 : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.band dst r1 r2 next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst (wordMask W (regs r1 &&& regs r2))) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc (WordInstr.band dst r1 r2 next) hins
    false r1 r2 dst true (fun _ b1 b2 => (false, b1 && b2)) (fun _ => next)
    (fun s _ _ _ _ => rfl) regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_band (W := W) r1 r2 regs
  simpa only [hf, ↓reduceIte] using h

theorem runVM_bxor {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst r1 r2 : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.bxor dst r1 r2 next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst (wordMask W (regs r1 ^^^ regs r2))) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc (WordInstr.bxor dst r1 r2 next) hins
    false r1 r2 dst true (fun _ b1 b2 => (false, b1 != b2)) (fun _ => next)
    (fun s _ _ _ _ => rfl) regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_bxor (W := W) r1 r2 regs
  simpa only [hf, ↓reduceIte] using h

theorem runVM_shl1 {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst src : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.shl1 dst src next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst (wordMask W (regs src * 2))) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc (WordInstr.shl1 dst src next) hins
    false src src dst true (fun c b1 _ => (b1, c)) (fun _ => next)
    (fun s _ _ _ _ => rfl) regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_shl1 (W := W) src regs
  simpa only [hf, ↓reduceIte] using h

theorem runVM_cmpLt {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {r1 r2 : Fin R} {onLt onGe : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.cmpLt r1 r2 onLt onGe))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    let nxt := if regs r1 < regs r2 then onLt else onGe
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W regs mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length nxt, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc
    (WordInstr.cmpLt r1 r2 onLt onGe) hins false r1 r2 r1 false
    (fun lt b1 b2 => (if b1 != b2 then b2 else lt, false))
    (fun lt => if lt then onLt else onGe) (fun s _ _ _ _ => rfl)
    regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_cmpLt r1 r2 regs (hinv.2.1 r1) (hinv.2.1 r2)
  simpa only [hf, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] using h

theorem runVM_jz {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {reg : Fin R} {onZero onNz : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.jz reg onZero onNz))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    let nxt := if regs reg = 0 then onZero else onNz
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W regs mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 2) + 3))
        ⟨wordTarget (wordStride R) prog.length nxt, dh, wh, 0, wt'⟩ := by
  have h := runVM_rowPass prog hr dataBits M witBits wLen hpc
    (WordInstr.jz reg onZero onNz) hins false reg reg reg false
    (fun nz b1 _ => (nz || b1, false)) (fun nz => if nz then onNz else onZero)
    (fun s _ _ _ _ => rfl) regs mem wt hinv hW hT dh wh rem hrem
  have hf := rowPassFold_jz reg regs (hinv.2.1 reg)
  have hite : (if decide (regs reg ≠ 0) then onNz else onZero) =
      if regs reg = 0 then onZero else onNz := by
    by_cases h0 : regs reg = 0 <;> simp [h0]
  simpa only [hf, hite, Bool.false_eq_true, ↓reduceIte] using h

/-! ## 2. Reverse-Pass `shr1` Simulation -/

/-- Reverse (MSB-to-LSB) bit fold for `shr1` over rows `k - 1 .. 0`. -/
def revShrRec (srcVal : ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, oldC, acc => revShrRec srcVal k (srcVal.testBit k) (setBitNat acc k oldC)

private lemma revShrRec_lt {srcVal W : ℕ} (k : ℕ) (hk : k ≤ W) (oldC : Bool) {acc : ℕ}
    (hacc : acc < 2 ^ W) : revShrRec srcVal k oldC acc < 2 ^ W := by
  induction k generalizing oldC acc with
  | zero => exact hacc
  | succ k ih =>
    unfold revShrRec
    exact ih (by omega) _ (setBitNat_lt hacc (by omega) oldC)

private lemma revShrRec_testBit {srcVal : ℕ} (k : ℕ) (oldC : Bool) (acc i : ℕ) :
    (revShrRec srcVal k oldC acc).testBit i =
      if i < k then (if i + 1 = k then oldC else srcVal.testBit (i + 1)) else acc.testBit i := by
  induction k generalizing oldC acc with
  | zero => simp [revShrRec]
  | succ k ih =>
    unfold revShrRec; rw [ih]
    by_cases hik : i < k
    · have hik1 : i < k + 1 := by omega
      have hne : i + 1 ≠ k + 1 := by omega
      rw [if_pos hik, if_pos hik1, if_neg hne]
      by_cases hlast : i + 1 = k <;> simp [hlast]
    · have heqOrGt : i = k ∨ k < i := by omega
      rcases heqOrGt with rfl | hgt
      · simp [setBitNat_testBit]
      · rw [if_neg hik, if_neg (by omega), setBitNat_testBit, if_neg (by omega)]

private lemma revShrRec_eq_div2 {srcVal dstVal W : ℕ}
    (hs : srcVal < 2 ^ W) (hd : dstVal < 2 ^ W) :
    revShrRec srcVal W false dstVal = srcVal / 2 := by
  have hlt : revShrRec srcVal W false dstVal < 2 ^ W := revShrRec_lt W (le_refl W) false hd
  have hdiv : srcVal / 2 < 2 ^ W :=
    lt_of_le_of_lt (Nat.div_le_self srcVal 2) hs
  apply Nat.eq_of_testBit_eq
  intro i
  rw [revShrRec_testBit]
  have hdivBit : (srcVal / 2).testBit i = srcVal.testBit (i + 1) := by
    rw [show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_div_two_pow]
  rw [hdivBit]
  by_cases hiW : i < W
  · rw [if_pos hiW]
    by_cases hlast : i + 1 = W
    · rw [if_pos hlast, hlast, Nat.testBit_lt_two_pow hs]
    · rw [if_neg hlast]
  · rw [if_neg hiW, Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right
      (by omega) (Nat.le_of_not_lt hiW))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right
        (by omega) (by omega)))]

private lemma shr1_st_decode (oldC newC : Bool) :
    decide ((wBoolIdx oldC * 2 + wBoolIdx newC) / 2 % 2 = 1) = oldC ∧
      decide ((wBoolIdx oldC * 2 + wBoolIdx newC) % 2 = 1) = newC := by
  cases oldC <;> cases newC <;> decide

private lemma shr1_le_one (b : Bool) : wBoolIdx b ≤ 1 := by
  cases b <;> decide

private lemma runVM_shr1_findEnd {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst src : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.shr1 dst src next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh row rem : ℕ) (hrow : row ≤ W) (hrem : (W - row) * regColStride R + 1 ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + 1, dh, wh, 1 + row * regColStride R, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen
      (rem - ((W - row) * regColStride R + 1))
      ⟨pc * wordStride R + (1 + regColStride R + (regColStride R - 1)), dh, wh,
        1 + W * regColStride R - 1, wt⟩ := by
  have hC : 2 ≤ regColStride R := by unfold regColStride; omega
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hT0 : usedTapeLen R W 0 ≤ T := by
    have hU0 := usedTapeLen_eq_of_pos (R := R) (memLen := 0) hW
    rw [hU0]; rw [hU] at hT; omega
  induction hd : (W - row) generalizing row rem with
  | zero =>
    have heq : row = W := by omega
    subst row
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk : 1 + W * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := W) (col := 0) (le_refl W) (by omega)
      omega
    have hpos : 0 < 1 + W * regColStride R := by omega
    have hread : wt ⟨1 + W * regColStride R, hk⟩ = WorkSym.zero := by
      have := workTapeExtInv_read_reg hinv hW (row := W) (col := 0) (le_refl W) (by omega) hk
      simpa [regBlockSym] using this
    have hsLt : 1 < wordStride R := by unfold wordStride; omega
    have htr : compileWordInstr prog.length pc (WordInstr.shr1 dst src next) 1
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + W * regColStride R, hk⟩) =
        ⟨wt ⟨1 + W * regColStride R, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + (1 + regColStride R + (regColStride R - 1))⟩ := by
      unfold compileWordInstr compileShr1; dsimp only
      rw [if_neg (by omega), if_pos (by omega), hread]
      simp
    have hst := runVM_subStep prog hr dataBits M witBits wLen rem' pc 1 dh wh
      (1 + W * regColStride R) wt hpc hsLt (WordInstr.shr1 dst src next) hins hk
      ⟨wt ⟨1 + W * regColStride R, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (1 + regColStride R + (regColStride R - 1))⟩
      htr.symm dh wh (1 + W * regColStride R - 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hpos)
    have hu : Function.update wt ⟨1 + W * regColStride R, hk⟩
        (wt ⟨1 + W * regColStride R, hk⟩) = wt := by
      ext i; by_cases hi : i = ⟨1 + W * regColStride R, hk⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hu] at hst
    dsimp only at hst
    rw [Nat.succ_eq_add_one, hst]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel]
  | succ d' ih =>
    have hlt : row < W := by omega
    rw [show W - row = d' + 1 from hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk0 : 1 + row * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0) (le_of_lt hlt)
        (by omega)
      omega
    have hm0 : 1 + row * regColStride R < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0) (le_of_lt hlt)
        (by omega)
      omega
    have hread0 : wt ⟨1 + row * regColStride R, hk0⟩ = WorkSym.one := by
      have := workTapeExtInv_read_reg hinv hW (row := row) (col := 0) (le_of_lt hlt) (by omega) hk0
      simpa [regBlockSym, hlt] using this
    have hsLt : 1 < wordStride R := by unfold wordStride; omega
    have htr0 : compileWordInstr prog.length pc (WordInstr.shr1 dst src next) 1
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R, hk0⟩) =
        ⟨wt ⟨1 + row * regColStride R, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + 2⟩ := by
      unfold compileWordInstr compileShr1; dsimp only
      rw [if_neg (by omega), if_pos (by omega), hread0]
      simp
    have hst0 := runVM_subStep prog hr dataBits M witBits wLen rem' pc 1 dh wh
      (1 + row * regColStride R) wt hpc hsLt (WordInstr.shr1 dst src next) hins hk0
      ⟨wt ⟨1 + row * regColStride R, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + 2⟩
      htr0.symm dh wh (1 + row * regColStride R + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have hu0 : Function.update wt ⟨1 + row * regColStride R, hk0⟩
        (wt ⟨1 + row * regColStride R, hk0⟩) = wt := by
      ext i; by_cases hi : i = ⟨1 + row * regColStride R, hk0⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hu0] at hst0
    have hwalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc
      (WordInstr.shr1 dst src next) hins (regColStride R - 1)
      (fun i => if i < regColStride R - 1 then 2 + i else 1)
      (fun i _ => by unfold wordStride regColStride; split_ifs <;> omega) ?_ dh wh
      (1 + row * regColStride R + 1) rem' ?_ (by omega) wt
    · simp only [if_pos (by omega : 0 < regColStride R - 1),
        if_neg (by omega : ¬ (regColStride R - 1 < regColStride R - 1)), Nat.add_zero] at hwalk
      rw [show 1 + row * regColStride R + 1 + (regColStride R - 1) =
        1 + (row + 1) * regColStride R by rw [Nat.add_mul, Nat.one_mul]; omega] at hwalk
      have hih := ih (row + 1) (rem' - (regColStride R - 1)) (by omega)
        (by rw [show W - (row + 1) = d' by omega]; omega) (by omega)
      dsimp only at hst0
      rw [Nat.succ_eq_add_one] at hrem ⊢
      rw [hst0, hwalk, hih, Nat.add_mul, Nat.one_mul]
      congr 1; omega
    · intro i hi ds ws wks
      unfold compileWordInstr compileShr1; dsimp only
      rw [if_pos hi, if_neg (by omega), if_pos (by omega)]
      by_cases hlast : i + 1 < regColStride R - 1
      · rw [if_neg (by omega), if_pos (by omega), if_pos hlast]; congr 1; omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg hlast]
    · have h1 := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := 0) (by omega)
        (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega

private lemma runVM_shr1_walkSL {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst src : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.shr1 dst src next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh row : ℕ) (hrow : row < W)
    (oldC newC : Bool) (col : ℕ) (hc2 : col ≤ R + 1) (rem : ℕ) (hrem : col + 1 ≤ rem) :
    let baseSL := 1 + regColStride R
    let baseSR := 1 + 5 * regColStride R
    let st := wBoolIdx oldC * 2 + wBoolIdx newC
    let newC' := if 1 + src.val ≤ col then (regs src).testBit row else newC
    let st' := wBoolIdx oldC * 2 + wBoolIdx newC'
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + (baseSL + st * regColStride R + col), dh, wh,
        1 + row * regColStride R + col, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (col + 1))
      ⟨pc * wordStride R + (baseSR + st' * regColStride R + 1), dh, wh,
        1 + row * regColStride R + 1, wt⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hT0 : usedTapeLen R W 0 ≤ T := by
    have hU0 := usedTapeLen_eq_of_pos (R := R) (memLen := 0) hW
    rw [hU0]; rw [hU] at hT; omega
  induction col generalizing newC rem with
  | zero =>
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hnot : ¬ (1 + src.val ≤ 0) := by omega
    have hstLt : wBoolIdx oldC * 2 + wBoolIdx newC ≤ 3 := by
      have := shr1_le_one oldC; have := shr1_le_one newC; omega
    have hm : (wBoolIdx oldC * 2 + wBoolIdx newC + 1) * regColStride R ≤ 4 * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    have hsLt : 1 + regColStride R + (wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + 0 <
        wordStride R := by unfold wordStride regColStride at *; omega
    have hk0 : 1 + row * regColStride R + 0 < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0) (le_of_lt hrow)
        (by omega)
      omega
    have hm0 : 1 + row * regColStride R + 0 < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0) (le_of_lt hrow)
        (by omega)
      omega
    have hdiv : ((wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + 0) / regColStride R =
        wBoolIdx oldC * 2 + wBoolIdx newC := by
      rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega)]
    have hmod :
        ((wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + 0) % regColStride R = 0 := by
      rw [Nat.add_zero, Nat.mul_mod_left]
    have hdec := shr1_st_decode oldC newC
    have htr : compileWordInstr prog.length pc (WordInstr.shr1 dst src next)
        (1 + regColStride R + (wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + 0)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R + 0, hk0⟩) =
        ⟨wt ⟨1 + row * regColStride R + 0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (1 + 5 * regColStride R +
            (wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + 1)⟩ := by
      unfold compileWordInstr compileShr1; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [show 1 + regColStride R +
        (wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + 0 -
        (1 + regColStride R) = (wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + 0 by omega,
        hdiv, hmod, hdec.1, hdec.2, show ¬ (0 = 1 + src.val) by omega, ↓reduceIte]
    have hst := runVM_subStep prog hr dataBits M witBits wLen rem' pc
      (1 + regColStride R + (wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + 0) dh wh
      (1 + row * regColStride R + 0) wt hpc hsLt (WordInstr.shr1 dst src next) hins hk0
      ⟨wt ⟨1 + row * regColStride R + 0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R +
          (1 + 5 * regColStride R + (wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + 1)⟩
      htr.symm dh wh (1 + row * regColStride R + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have hu : Function.update wt ⟨1 + row * regColStride R + 0, hk0⟩
        (wt ⟨1 + row * regColStride R + 0, hk0⟩) = wt := by
      ext i; by_cases hi : i = ⟨1 + row * regColStride R + 0, hk0⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hu] at hst
    dsimp only at hst ⊢
    rw [if_neg hnot, Nat.succ_eq_add_one, hst]
    congr 1
  | succ col ih =>
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hstLt : wBoolIdx oldC * 2 + wBoolIdx newC ≤ 3 := by
      have := shr1_le_one oldC; have := shr1_le_one newC; omega
    have hm : (wBoolIdx oldC * 2 + wBoolIdx newC + 1) * regColStride R ≤ 4 * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    have hsLt : 1 + regColStride R + (wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R +
        (col + 1) < wordStride R := by unfold wordStride regColStride at *; omega
    have hk : 1 + row * regColStride R + (col + 1) < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := col + 1)
        (le_of_lt hrow) (by omega)
      omega
    have hpos : 0 < 1 + row * regColStride R + (col + 1) := by omega
    have hdiv : ((wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + (col + 1)) /
        regColStride R = wBoolIdx oldC * 2 + wBoolIdx newC := by
      rw [Nat.mul_comm _ (regColStride R), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : ((wBoolIdx oldC * 2 + wBoolIdx newC) * regColStride R + (col + 1)) %
        regColStride R = col + 1 := by
      rw [Nat.mul_comm _ (regColStride R), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdec := shr1_st_decode oldC newC
    set st := wBoolIdx oldC * 2 + wBoolIdx newC
    set newC1 := if col + 1 = 1 + src.val then
      (wt ⟨1 + row * regColStride R + (col + 1), hk⟩ == WorkSym.one) else newC
    set st1 := wBoolIdx oldC * 2 + wBoolIdx newC1
    have htr : compileWordInstr prog.length pc (WordInstr.shr1 dst src next)
        (1 + regColStride R + st * regColStride R + (col + 1))
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R + (col + 1), hk⟩) =
        ⟨wt ⟨1 + row * regColStride R + (col + 1), hk⟩, TapeMove.stay, TapeMove.stay,
          TapeMove.left,
          pc * wordStride R + (1 + regColStride R + st1 * regColStride R + col)⟩ := by
      unfold compileWordInstr compileShr1; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [show 1 + regColStride R + st * regColStride R + (col + 1) -
        (1 + regColStride R) = st * regColStride R + (col + 1) by omega]
      dsimp only [st] at hdiv hmod ⊢
      rw [hdiv, hmod, hdec.1, hdec.2]
      simp only [show col + 1 ≠ 0 by omega, ↓reduceIte, show col + 1 - 1 = col by omega]
      rfl
    have hst := runVM_subStep prog hr dataBits M witBits wLen rem' pc
      (1 + regColStride R + st * regColStride R + (col + 1)) dh wh
      (1 + row * regColStride R + (col + 1)) wt hpc hsLt (WordInstr.shr1 dst src next) hins hk
      ⟨wt ⟨1 + row * regColStride R + (col + 1), hk⟩, TapeMove.stay, TapeMove.stay,
        TapeMove.left, pc * wordStride R + (1 + regColStride R + st1 * regColStride R + col)⟩
      htr.symm dh wh (1 + row * regColStride R + col)
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_left hpos]; congr 1)
    have hu : Function.update wt ⟨1 + row * regColStride R + (col + 1), hk⟩
        (wt ⟨1 + row * regColStride R + (col + 1), hk⟩) = wt := by
      ext i; by_cases hi : i = ⟨1 + row * regColStride R + (col + 1), hk⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hu] at hst
    have hnewC1 : newC1 = if col + 1 = 1 + src.val then (regs src).testBit row else newC := by
      by_cases hsrc : col + 1 = 1 + src.val
      · have hr : wt ⟨1 + row * regColStride R + (col + 1), hk⟩ =
            boolToWorkSym ((regs src).testBit row) := by
          have hfin : (⟨col, by omega⟩ : Fin R) = src := Fin.ext (by simp; omega)
          have hcol2 : col + 1 ≤ R := by omega
          have hread := workTapeExtInv_read_reg hinv hW (row := row) (col := col + 1)
            (le_of_lt hrow) (by omega) hk
          simpa [regBlockSym, hcol2, hrow, hfin] using hread
        simp only [newC1, if_pos hsrc]
        rw [hr]
        cases (regs src).testBit row <;> decide
      · simp [newC1, hsrc]
    have hih := ih newC1 (by omega) rem' (by omega)
    have hmerge : (if 1 + src.val ≤ col then (regs src).testBit row else newC1) =
        if 1 + src.val ≤ col + 1 then (regs src).testBit row else newC := by
      rw [hnewC1]
      by_cases h1 : 1 + src.val ≤ col
      · simp [h1, show 1 + src.val ≤ col + 1 by omega]
      · by_cases h2 : col + 1 = 1 + src.val
        · simp [h1, h2]
        · simp [h1, h2, show ¬ (1 + src.val ≤ col + 1) by omega]
    dsimp only at hst hih ⊢
    dsimp only [st, st1] at hst
    rw [Nat.succ_eq_add_one, hst, hih, hmerge]
    rw [show rem' - (col + 1) = rem' + 1 - (col + 1 + 1) by omega]

private lemma runVM_shr1_walkSR {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst src : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.shr1 dst src next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh row : ℕ) (hrow : row < W)
    (oldC newC : Bool) (col : ℕ) (hc1 : 1 ≤ col) (hc2 : col ≤ R + 1)
    (havoid : col ≤ 1 + dst.val) (rem : ℕ) (hrem : R + 2 - col ≤ rem) :
    let baseSR := 1 + 5 * regColStride R
    let baseBR := 1 + 9 * regColStride R
    let st := wBoolIdx oldC * 2 + wBoolIdx newC
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst (setBitNat (regs dst) row oldC)) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (baseSR + st * regColStride R + col), dh, wh,
          1 + row * regColStride R + col, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - (R + 2 - col))
        ⟨pc * wordStride R + (baseBR + wBoolIdx newC * regColStride R + (regColStride R - 2)),
          dh, wh, 1 + row * regColStride R + (regColStride R - 2), wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hT0 : usedTapeLen R W 0 ≤ T := by
    have hU0 := usedTapeLen_eq_of_pos (R := R) (memLen := 0) hW
    rw [hU0]; rw [hU] at hT; omega
  have hstLt : wBoolIdx oldC * 2 + wBoolIdx newC ≤ 3 := by
    have := shr1_le_one oldC; have := shr1_le_one newC; omega
  have hm : (wBoolIdx oldC * 2 + wBoolIdx newC + 1) * regColStride R ≤ 4 * regColStride R :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  set st := wBoolIdx oldC * 2 + wBoolIdx newC
  have hwWalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc
    (WordInstr.shr1 dst src next) hins (1 + dst.val - col)
    (fun i => 1 + 5 * regColStride R + st * regColStride R + (col + i))
    (fun i _ => by unfold wordStride regColStride at *; omega) ?_ dh wh
    (1 + row * regColStride R + col) rem ?_ (by omega) wt
  · have hremD : 1 + dst.val - col + 1 ≤ rem := by omega
    set remD := rem - (1 + dst.val - col)
    obtain ⟨rD, hrD⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remD ≠ 0)
    have hcolD : col + (1 + dst.val - col) = 1 + dst.val := by omega
    rw [Nat.add_zero, hcolD] at hwWalk
    rw [show 1 + row * regColStride R + col + (1 + dst.val - col) =
      1 + row * regColStride R + (1 + dst.val) by omega] at hwWalk
    have hkD : 1 + row * regColStride R + (1 + dst.val) < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1 + dst.val)
        (le_of_lt hrow) (by omega)
      omega
    have hmD : 1 + row * regColStride R + (1 + dst.val) < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1 + dst.val)
        (le_of_lt hrow) (by omega)
      omega
    have hsLtD : 1 + 5 * regColStride R + st * regColStride R + (1 + dst.val) < wordStride R := by
      unfold wordStride regColStride at *; omega
    have hdivD : (st * regColStride R + (1 + dst.val)) / regColStride R = st := by
      rw [Nat.mul_comm st _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmodD : (st * regColStride R + (1 + dst.val)) % regColStride R = 1 + dst.val := by
      rw [Nat.mul_comm st _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdec := shr1_st_decode oldC newC
    have htrD : compileWordInstr prog.length pc (WordInstr.shr1 dst src next)
        (1 + 5 * regColStride R + st * regColStride R + (1 + dst.val))
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R + (1 + dst.val), hkD⟩) =
        ⟨boolToWorkSym oldC, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R +
          (1 + 5 * regColStride R + st * regColStride R + (1 + dst.val + 1))⟩ := by
      unfold compileWordInstr compileShr1; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [show 1 + 5 * regColStride R + st * regColStride R + (1 + dst.val) -
        (1 + 5 * regColStride R) = st * regColStride R + (1 + dst.val) by omega]
      dsimp only [st] at hdivD hmodD ⊢
      rw [hdivD, hmodD, hdec.1, if_pos rfl, if_pos (by omega)]
    have hstD := runVM_subStep prog hr dataBits M witBits wLen rD pc
      (1 + 5 * regColStride R + st * regColStride R + (1 + dst.val)) dh wh
      (1 + row * regColStride R + (1 + dst.val)) wt hpc hsLtD
      (WordInstr.shr1 dst src next) hins hkD
      ⟨boolToWorkSym oldC, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (1 + 5 * regColStride R + st * regColStride R + (1 + dst.val + 1))⟩
      htrD.symm dh wh (1 + row * regColStride R + (1 + dst.val + 1))
      (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hmD]; congr 1)
    set wt1 := Function.update wt ⟨1 + row * regColStride R + (1 + dst.val), hkD⟩
      (boolToWorkSym oldC)
    have hinv1 :
        WordTapeInv W (Function.update regs dst (setBitNat (regs dst) row oldC)) mem wt1 := by
      apply workTapeExtInv_update_reg_cell hinv hW hrow dst oldC hkD
      · intro r'
        by_cases hr' : r' = dst
        · subst hr'; rw [Function.update_self]; exact setBitNat_lt (hinv.2.1 _) hrow oldC
        · rw [Function.update_of_ne hr']; exact hinv.2.1 _
      · intro r' rw _
        by_cases hr' : r' = dst
        · subst hr'; simp [Function.update_self, setBitNat_testBit]
        · simp [hr']
    have hwWalk2 := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc
      (WordInstr.shr1 dst src next) hins (R - dst.val - 1)
      (fun i => 1 + 5 * regColStride R + st * regColStride R + (1 + dst.val + 1 + i))
      (fun i _ => by unfold wordStride regColStride at *; omega) ?_ dh wh
      (1 + row * regColStride R + (1 + dst.val + 1)) rD ?_ (by omega) wt1
    · rw [Nat.add_zero] at hwWalk2
      rw [show 1 + dst.val + 1 + (R - dst.val - 1) = R + 1 by omega] at hwWalk2
      rw [show 1 + row * regColStride R + (1 + dst.val + 1) + (R - dst.val - 1) =
        1 + row * regColStride R + (R + 1) by omega] at hwWalk2
      set remEnd := rD - (R - dst.val - 1)
      obtain ⟨rEnd, hrEnd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remEnd ≠ 0)
      have hkEnd : 1 + row * regColStride R + (R + 1) < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
          (le_of_lt hrow) (by omega)
        omega
      have hposEnd : 0 < 1 + row * regColStride R + (R + 1) := by omega
      have hsLtEnd : 1 + 5 * regColStride R + st * regColStride R + (R + 1) < wordStride R := by
        unfold wordStride regColStride at *; omega
      have hdivE : (st * regColStride R + (R + 1)) / regColStride R = st := by
        rw [Nat.mul_comm st _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
          Nat.add_zero]
      have hmodE : (st * regColStride R + (R + 1)) % regColStride R = R + 1 := by
        rw [Nat.mul_comm st _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have htrEnd : compileWordInstr prog.length pc (WordInstr.shr1 dst src next)
          (1 + 5 * regColStride R + st * regColStride R + (R + 1))
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨1 + row * regColStride R + (R + 1), hkEnd⟩) =
          ⟨wt1 ⟨1 + row * regColStride R + (R + 1), hkEnd⟩, TapeMove.stay, TapeMove.stay,
            TapeMove.left, pc * wordStride R + (1 + 9 * regColStride R +
              wBoolIdx newC * regColStride R + (regColStride R - 2))⟩ := by
        unfold compileWordInstr compileShr1; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp only [show 1 + 5 * regColStride R + st * regColStride R + (R + 1) -
          (1 + 5 * regColStride R) = st * regColStride R + (R + 1) by omega]
        dsimp only [st] at hdivE hmodE ⊢
        rw [hdivE, hmodE, hdec.2, if_neg (show R + 1 ≠ 1 + dst.val by omega),
          if_neg (show ¬ (R + 1 + 1 < regColStride R) by omega)]
      have hstEnd := runVM_subStep prog hr dataBits M witBits wLen rEnd pc
        (1 + 5 * regColStride R + st * regColStride R + (R + 1)) dh wh
        (1 + row * regColStride R + (R + 1)) wt1 hpc hsLtEnd
        (WordInstr.shr1 dst src next) hins hkEnd
        ⟨wt1 ⟨1 + row * regColStride R + (R + 1), hkEnd⟩, TapeMove.stay, TapeMove.stay,
          TapeMove.left, pc * wordStride R +
            (1 + 9 * regColStride R + wBoolIdx newC * regColStride R + (regColStride R - 2))⟩
        htrEnd.symm dh wh (1 + row * regColStride R + (regColStride R - 2))
        (stepHead_stay _ _) (stepHead_stay _ _)
        (by rw [stepHead_left hposEnd]; congr 1)
      have huEnd : Function.update wt1 ⟨1 + row * regColStride R + (R + 1), hkEnd⟩
          (wt1 ⟨1 + row * regColStride R + (R + 1), hkEnd⟩) = wt1 := by
        ext i; by_cases hi : i = ⟨1 + row * regColStride R + (R + 1), hkEnd⟩
        · subst hi; rw [Function.update_self]
        · rw [Function.update_of_ne hi]
      rw [huEnd] at hstEnd
      refine ⟨wt1, hinv1, ?_⟩
      dsimp only at hstD hstEnd ⊢
      rw [Nat.succ_eq_add_one] at hrD hrEnd
      rw [hwWalk, hrD, hstD, hwWalk2, hrEnd, hstEnd]
      congr 1; omega
    · intro i hi ds ws wks
      unfold compileWordInstr compileShr1; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hdiv2 : (st * regColStride R + (1 + dst.val + 1 + i)) / regColStride R = st := by
        rw [Nat.mul_comm st _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
          Nat.add_zero]
      have hmod2 : (st * regColStride R + (1 + dst.val + 1 + i)) % regColStride R =
          1 + dst.val + 1 + i := by
        rw [Nat.mul_comm st _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [show 1 + 5 * regColStride R + st * regColStride R + (1 + dst.val + 1 + i) -
        (1 + 5 * regColStride R) = st * regColStride R + (1 + dst.val + 1 + i) by omega]
      dsimp only [st] at hdiv2 hmod2 ⊢
      have hne2 : 1 + dst.val + 1 + i ≠ 1 + dst.val := by omega
      have hltC2 : 1 + dst.val + 1 + i + 1 < regColStride R := by
        have := dst.isLt
        have := Nat.sub_add_cancel (by omega : dst.val + 1 ≤ R)
        rw [hC]; omega
      rw [hdiv2, hmod2, if_neg hne2, if_pos hltC2]
      simp only [Nat.add_assoc]
    · have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
        (le_of_lt hrow) (by omega)
      omega
  · intro i hi ds ws wks
    have hltD : col + i < 1 + dst.val := by
      have := Nat.sub_add_cancel havoid
      omega
    unfold compileWordInstr compileShr1; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hdiv1 : (st * regColStride R + (col + i)) / regColStride R = st := by
      rw [Nat.mul_comm st _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod1 : (st * regColStride R + (col + i)) % regColStride R = col + i := by
      rw [Nat.mul_comm st _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [show 1 + 5 * regColStride R + st * regColStride R + (col + i) -
      (1 + 5 * regColStride R) = st * regColStride R + (col + i) by omega]
    dsimp only [st] at hdiv1 hmod1 ⊢
    rw [hdiv1, hmod1, if_neg (Nat.ne_of_lt hltD),
      if_pos (by have := dst.isLt; rw [hC]; omega)]
    simp only [Nat.add_assoc]
  · have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1 + dst.val)
      (le_of_lt hrow) (by omega)
    omega

private lemma runVM_shr1_walkBR {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst src : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.shr1 dst src next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (_hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh row : ℕ) (hrow : row < W)
    (newC : Bool) (rem : ℕ) (hrem : regColStride R ≤ rem) :
    let baseBR := 1 + 9 * regColStride R
    let baseCS := 1 + 11 * regColStride R
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + (baseBR + wBoolIdx newC * regColStride R + (regColStride R - 2)),
        dh, wh, 1 + row * regColStride R + (regColStride R - 2), wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (regColStride R - 1))
      ⟨pc * wordStride R + (baseCS + wBoolIdx newC), dh, wh, 1 + row * regColStride R - 1, wt⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hT0 : usedTapeLen R W 0 ≤ T := by
    have hU0 := usedTapeLen_eq_of_pos (R := R) (memLen := 0) hW
    rw [hU0]; rw [hU] at hT; omega
  have hcLe := shr1_le_one newC
  have hm : (wBoolIdx newC + 1) * regColStride R ≤ 2 * regColStride R :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hwalk := runVM_walkLeft_seq prog hr dataBits M witBits wLen hpc
    (WordInstr.shr1 dst src next) hins R
    (fun i => 1 + 9 * regColStride R + wBoolIdx newC * regColStride R + (R - i))
    (fun i hi => by unfold wordStride regColStride at *; omega) ?_ dh wh
    (1 + row * regColStride R + R) rem (by omega) ?_ (by omega) wt
  · rw [Nat.sub_zero, Nat.sub_self] at hwalk
    set rem0 := rem - R
    obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem0 ≠ 0)
    have hk0 : 1 + row * regColStride R + 0 < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0) (le_of_lt hrow)
        (by omega)
      omega
    have hpos0 : 0 < 1 + row * regColStride R := by omega
    have hsLt0 : 1 + 9 * regColStride R + wBoolIdx newC * regColStride R + 0 < wordStride R := by
      unfold wordStride regColStride at *; omega
    have hdiv0 : (wBoolIdx newC * regColStride R + 0) / regColStride R = wBoolIdx newC := by
      rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega)]
    have hmod0 : (wBoolIdx newC * regColStride R + 0) % regColStride R = 0 := by
      rw [Nat.add_zero, Nat.mul_mod_left]
    have htr0 : compileWordInstr prog.length pc (WordInstr.shr1 dst src next)
        (1 + 9 * regColStride R + wBoolIdx newC * regColStride R + 0)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R, hk0⟩) =
        ⟨wt ⟨1 + row * regColStride R, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + (1 + 11 * regColStride R + wBoolIdx newC)⟩ := by
      unfold compileWordInstr compileShr1; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      simp only [show 1 + 9 * regColStride R + wBoolIdx newC * regColStride R + 0 -
        (1 + 9 * regColStride R) = wBoolIdx newC * regColStride R + 0 by omega,
        hdiv0, hmod0, ↓reduceIte]
    have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc
      (1 + 9 * regColStride R + wBoolIdx newC * regColStride R + 0) dh wh
      (1 + row * regColStride R) wt hpc hsLt0 (WordInstr.shr1 dst src next) hins hk0
      ⟨wt ⟨1 + row * regColStride R, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (1 + 11 * regColStride R + wBoolIdx newC)⟩
      htr0.symm dh wh (1 + row * regColStride R - 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hpos0)
    have hu0 : Function.update wt ⟨1 + row * regColStride R, hk0⟩
        (wt ⟨1 + row * regColStride R, hk0⟩) = wt := by
      ext i; by_cases hi : i = ⟨1 + row * regColStride R, hk0⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hu0] at hst0
    dsimp only at hst0 ⊢
    rw [show regColStride R - 2 = R by omega, show regColStride R - 1 = R + 1 by omega]
    rw [show 1 + row * regColStride R + R - R = 1 + row * regColStride R by omega] at hwalk
    rw [Nat.succ_eq_add_one] at hr0
    rw [hwalk, hr0, hst0]
    congr 1; omega
  · intro i hi ds ws wks
    unfold compileWordInstr compileShr1; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
    have hdiv : (wBoolIdx newC * regColStride R + (R - i)) / regColStride R = wBoolIdx newC := by
      rw [Nat.mul_comm _ (regColStride R), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (wBoolIdx newC * regColStride R + (R - i)) % regColStride R = R - i := by
      rw [Nat.mul_comm _ (regColStride R), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [show 1 + 9 * regColStride R + wBoolIdx newC * regColStride R + (R - i) -
      (1 + 9 * regColStride R) = wBoolIdx newC * regColStride R + (R - i) by omega,
      hdiv, hmod, show R - i ≠ 0 by omega, ↓reduceIte, Nat.sub_sub]
  · have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R) (le_of_lt hrow)
      (by omega)
    omega

theorem runVM_shr1 {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst src : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.shr1 dst src next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 1) + 2 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W (Function.update regs dst (regs src / 2)) mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * (4 * regColStride R - 1) + 2))
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hT0 : usedTapeLen R W 0 ≤ T := by
    have hU0 := usedTapeLen_eq_of_pos (R := R) (memLen := 0) hW
    rw [hU0]; rw [hU] at hT; omega
  have hR1 : 1 ≤ R := dst.pos
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by
    have := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := 0) (Nat.zero_le W) (by omega)
    omega
  have htr0 : compileWordInstr prog.length pc (WordInstr.shr1 dst src next) 0
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩ := by
    unfold compileWordInstr compileShr1; simp
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
    (by unfold wordStride; omega) (WordInstr.shr1 dst src next) hins hk0
    ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩
    htr0.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have hu0 : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt := by
    ext i; by_cases hi : i = ⟨0, hk0⟩
    · subst hi; rw [Function.update_self]
    · rw [Function.update_of_ne hi]
  rw [hu0] at hst0
  dsimp only at hst0
  rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst0
  have hC41 : 4 * regColStride R - 1 = regColStride R + (3 * regColStride R - 1) := by omega
  have hmulW : W * (4 * regColStride R - 1) =
      W * regColStride R + W * (3 * regColStride R - 1) := by
    rw [hC41, Nat.mul_add]
  have hfe := runVM_shr1_findEnd prog hr dataBits M witBits wLen hpc hins regs mem wt hinv hW hT
    dh wh 0 r0 (Nat.zero_le W) (by rw [Nat.sub_zero]; omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hfe
  set rem0 := r0 - (W * regColStride R + 1)
  have hloop : ∀ (k : ℕ), 1 ≤ k → k ≤ W → ∀ (remL : ℕ),
      k * (3 * regColStride R - 1) ≤ remL →
      ∀ (oldC : Bool) (acc : ℕ) (_hacc : acc < 2 ^ W)
        (_hlo : ∀ i < k, acc.testBit i = (regs dst).testBit i)
        (wtL : Fin (T + 1) → WorkSym),
        WordTapeInv W (Function.update regs dst acc) mem wtL →
        ∃ (wt' : Fin (T + 1) → WorkSym),
          WordTapeInv W (Function.update regs dst (revShrRec (regs src) k oldC acc)) mem wt' ∧
          runVM (r := r) (T := T)
            (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
              (compileWordTrans prog)))
            (prog.length * wordStride R) dataBits M witBits wLen remL
            ⟨pc * wordStride R + (1 + regColStride R + (wBoolIdx oldC * 2) * regColStride R +
              (regColStride R - 1)), dh, wh, 1 + (k - 1) * regColStride R + (R + 1), wtL⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
              (compileWordTrans prog)))
            (prog.length * wordStride R) dataBits M witBits wLen
            (remL - k * (3 * regColStride R - 1))
            ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k' ih =>
      intro hkW remL hremL oldC acc hacc hlo wtL hinvL
      rw [Nat.add_mul, Nat.one_mul] at hremL
      have hk'Sub : k' + 1 - 1 = k' := by omega
      rw [hk'Sub]
      have hSL := runVM_shr1_walkSL prog hr dataBits M witBits wLen hpc hins
        (Function.update regs dst acc) mem wtL hinvL hW hT dh wh k' (by omega) oldC false
        (R + 1) (le_refl _) remL (by omega)
      simp only [show 1 + src.val ≤ R + 1 by omega, ↓reduceIte,
        show wBoolIdx false = 0 by rfl, Nat.add_zero] at hSL
      set newC := (Function.update regs dst acc src).testBit k'
      have hnewCEq : newC = (regs src).testBit k' := by
        by_cases hds : src = dst
        · subst hds; simp [newC, Function.update_self, hlo k' (Nat.lt_succ_self k')]
        · simp [newC, Function.update_of_ne hds]
      have hSR := runVM_shr1_walkSR prog hr dataBits M witBits wLen hpc hins
        (Function.update regs dst acc) mem wtL hinvL hW hT dh wh k' (by omega) oldC newC
        1 (le_refl 1) (by omega) (by omega) (remL - (R + 2)) (by omega)
      rcases hSR with ⟨wt1, hinv1, heqSR⟩
      rw [Function.update_self, Function.update_idem] at hinv1
      have hBR := runVM_shr1_walkBR prog hr dataBits M witBits wLen hpc hins
        (Function.update regs dst (setBitNat acc k' oldC)) mem wt1 hinv1 hW hT dh wh k'
        (by omega) newC (remL - (R + 2) - (R + 2 - 1)) (by omega)
      set remCS := remL - (R + 2) - (R + 2 - 1) - (regColStride R - 1)
      obtain ⟨rCS, hrCS⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remCS ≠ 0)
      have hcLe := shr1_le_one newC
      have hsLtCS : 1 + 11 * regColStride R + wBoolIdx newC < wordStride R := by
        unfold wordStride regColStride at *; omega
      by_cases hk0' : k' = 0
      · subst hk0'
        have hpos0 : 1 + 0 * regColStride R - 1 = 0 := by omega
        have htrCS : compileWordInstr prog.length pc (WordInstr.shr1 dst src next)
            (1 + 11 * regColStride R + wBoolIdx newC)
            (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
            (wt1 ⟨0, hk0⟩) =
            ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
              wordTarget (wordStride R) prog.length next⟩ := by
          unfold compileWordInstr compileShr1; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega), workTapeExtInv_read_zero hinv1, if_pos rfl]
        have hstCS := runVM_subStep prog hr dataBits M witBits wLen rCS pc
          (1 + 11 * regColStride R + wBoolIdx newC) dh wh 0 wt1 hpc hsLtCS
          (WordInstr.shr1 dst src next) hins hk0
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            wordTarget (wordStride R) prog.length next⟩
          htrCS.symm dh wh 0 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
        have huCS : Function.update wt1 ⟨0, hk0⟩ WorkSym.blank = wt1 := by
          ext i; by_cases hi : i = ⟨0, hk0⟩
          · subst hi; rw [Function.update_self, workTapeExtInv_read_zero hinv1]
          · rw [Function.update_of_ne hi]
        rw [huCS] at hstCS
        refine ⟨wt1, ?_, ?_⟩
        · simpa [revShrRec, hnewCEq] using hinv1
        · dsimp only at hSL heqSR hBR hstCS ⊢
          rw [show regColStride R - 1 = R + 1 by omega]
          rw [show R + 1 + 1 = R + 2 by omega] at hSL
          rw [hpos0] at hBR
          rw [Nat.succ_eq_add_one] at hrCS
          rw [hSL, heqSR, hBR, hrCS, hstCS]
          congr 1; dsimp only [remCS] at hrCS; rw [Nat.one_mul, hC]; omega
      · have hk'Pos : 1 ≤ k' := Nat.pos_of_ne_zero hk0'
        have hkPrev : 1 + (k' - 1) * regColStride R + (R + 1) < T + 1 := by
          have := regCell_lt_memStart (R := R) (W := W) (row := k' - 1) (col := R + 1)
            (by omega) (by omega)
          omega
        have hheadEq : 1 + k' * regColStride R - 1 =
            1 + (k' - 1) * regColStride R + (R + 1) := by
          have hkmul : k' * regColStride R = (k' - 1) * regColStride R + regColStride R := by
            conv_lhs => rw [show k' = (k' - 1) + 1 by omega]
            rw [Nat.add_mul, Nat.one_mul]
          omega
        have hreadCS : wt1 ⟨1 + (k' - 1) * regColStride R + (R + 1), hkPrev⟩ = WorkSym.zero := by
          have := workTapeExtInv_read_reg hinv1 hW (row := k' - 1) (col := R + 1)
            (by omega) (by omega) hkPrev
          simpa [regBlockSym] using this
        have hsubCS : 1 + 11 * regColStride R + wBoolIdx newC - (1 + 11 * regColStride R) =
            wBoolIdx newC := by omega
        have htrCS : compileWordInstr prog.length pc (WordInstr.shr1 dst src next)
            (1 + 11 * regColStride R + wBoolIdx newC)
            (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
            (wt1 ⟨1 + (k' - 1) * regColStride R + (R + 1), hkPrev⟩) =
            ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.stay,
              pc * wordStride R + (1 + regColStride R + (wBoolIdx newC * 2) * regColStride R +
                (regColStride R - 1))⟩ := by
          unfold compileWordInstr compileShr1; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega), hreadCS, if_neg (by decide), hsubCS]
        have hstCS := runVM_subStep prog hr dataBits M witBits wLen rCS pc
          (1 + 11 * regColStride R + wBoolIdx newC) dh wh
          (1 + (k' - 1) * regColStride R + (R + 1)) wt1 hpc hsLtCS
          (WordInstr.shr1 dst src next) hins hkPrev
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            pc * wordStride R + (1 + regColStride R + (wBoolIdx newC * 2) * regColStride R +
              (regColStride R - 1))⟩
          htrCS.symm dh wh (1 + (k' - 1) * regColStride R + (R + 1))
          (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
        have huCS : Function.update wt1 ⟨1 + (k' - 1) * regColStride R + (R + 1), hkPrev⟩
            WorkSym.zero = wt1 := by
          ext i; by_cases hi : i = ⟨1 + (k' - 1) * regColStride R + (R + 1), hkPrev⟩
          · subst hi; rw [Function.update_self, hreadCS]
          · rw [Function.update_of_ne hi]
        rw [huCS] at hstCS
        have hacc1 : setBitNat acc k' oldC < 2 ^ W := setBitNat_lt hacc (by omega) oldC
        have hlo1 : ∀ i < k', (setBitNat acc k' oldC).testBit i = (regs dst).testBit i := by
          intro i hi; rw [setBitNat_testBit, if_neg (by omega)]; exact hlo i (by omega)
        rcases ih hk'Pos (by omega) rCS (by omega) newC (setBitNat acc k' oldC) hacc1 hlo1
            wt1 hinv1 with ⟨wt', hinv', heqIh⟩
        refine ⟨wt', ?_, ?_⟩
        · simpa [revShrRec, hnewCEq] using hinv'
        · dsimp only at hSL heqSR hBR hstCS heqIh ⊢
          rw [show regColStride R - 1 = R + 1 by omega]
          rw [show R + 1 + 1 = R + 2 by omega] at hSL
          rw [hheadEq] at hBR
          rw [show regColStride R - 1 = R + 1 by omega] at hstCS heqIh
          rw [Nat.succ_eq_add_one] at hrCS
          rw [hSL, heqSR, hBR, hrCS, hstCS, heqIh]
          congr 1; dsimp only [remCS] at hrCS; rw [Nat.add_mul, Nat.one_mul, hC]; omega
  rcases hloop W hW (le_refl W) rem0 (by omega) false (regs dst) (hinv.2.1 dst)
      (fun _ _ => rfl) wt (by simpa [Function.update_eq_self] using hinv) with
    ⟨wt', hinv', heqLoop⟩
  refine ⟨wt', ?_, ?_⟩
  · rwa [revShrRec_eq_div2 (hinv.2.1 src) (hinv.2.1 dst)] at hinv'
  · rw [show 1 + (W - 1) * regColStride R + (R + 1) = 1 + W * regColStride R - 1 by
      have hWmul : W * regColStride R = (W - 1) * regColStride R + regColStride R := by
        conv_lhs => rw [show W = (W - 1) + 1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      omega] at heqLoop
    rw [show 1 + regColStride R + wBoolIdx false * 2 * regColStride R + (regColStride R - 1) =
      1 + regColStride R + (regColStride R - 1) by simp [wBoolIdx]] at heqLoop
    rw [Nat.succ_eq_add_one] at hrem ⊢
    rw [hst0, hfe, heqLoop]
    congr 1; rw [hmulW]; omega

/-! ## 3. Tape-Head Instructions (`dataReset`, `dataStep`, `witReset`, `witStep`) -/

theorem runVM_dataReset {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.dataReset next))
    (wt : Fin (T + 1) → WorkSym) (dh wh rem : ℕ) (hrem : dh + 1 ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (dh + 1))
      ⟨wordTarget (wordStride R) prog.length next, 1, wh, 0, wt⟩ := by
  induction dh generalizing rem with
  | zero =>
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
    have htr : compileWordInstr (R := R) prog.length pc (WordInstr.dataReset next) 0
        (readEndmarkedTape dataBits M 0) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
        ⟨wt ⟨0, hk0⟩, TapeMove.right, TapeMove.stay, TapeMove.stay,
          wordTarget (wordStride R) prog.length next⟩ := by
      unfold compileWordInstr readEndmarkedTape; simp
    have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 0 wh 0 wt hpc
      (by unfold wordStride; omega) (WordInstr.dataReset next) hins hk0
      ⟨wt ⟨0, hk0⟩, TapeMove.right, TapeMove.stay, TapeMove.stay,
        wordTarget (wordStride R) prog.length next⟩
      htr.symm 1 wh 0 (stepHead_right (Nat.zero_lt_succ M))
      (stepHead_stay _ _) (stepHead_stay _ _)
    have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
      Function.update_eq_self ⟨0, hk0⟩ wt
    rw [hu] at hst
    dsimp only at hst
    rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
    rw [Nat.succ_eq_add_one, hst]
    rfl
  | succ dh ih =>
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
    have hne : readEndmarkedTape dataBits M (dh + 1) ≠ TapeSym.leftEnd := by
      unfold readEndmarkedTape
      simp only [show dh + 1 ≠ 0 by omega, ↓reduceIte]
      split_ifs <;> decide
    have htr : compileWordInstr (R := R) prog.length pc (WordInstr.dataReset next) 0
        (readEndmarkedTape dataBits M (dh + 1)) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
        ⟨wt ⟨0, hk0⟩, TapeMove.left, TapeMove.stay, TapeMove.stay, pc * wordStride R⟩ := by
      unfold compileWordInstr; dsimp only
      rw [if_pos rfl]
      cases hds : readEndmarkedTape dataBits M (dh + 1) <;>
        [exact absurd hds hne; rfl; rfl; rfl]
    have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 (dh + 1) wh 0 wt hpc
      (by unfold wordStride; omega) (WordInstr.dataReset next) hins hk0
      ⟨wt ⟨0, hk0⟩, TapeMove.left, TapeMove.stay, TapeMove.stay, pc * wordStride R⟩
      htr.symm dh wh 0 (by rw [stepHead_left (Nat.zero_lt_succ dh)]; congr 1)
      (stepHead_stay _ _) (stepHead_stay _ _)
    have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
      Function.update_eq_self ⟨0, hk0⟩ wt
    rw [hu] at hst
    dsimp only at hst
    rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
    rw [Nat.succ_eq_add_one, hst, ih r0 (by omega)]
    congr 1; omega

theorem runVM_dataStep {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc onZero onOne onOOB : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.dataStep onZero onOne onOOB))
    (wt : Fin (T + 1) → WorkSym) (dh wh rem : ℕ) (hdh : 1 ≤ dh) (hrem : 1 ≤ rem) :
    let nxt := if dh ≤ M then (if dataBits (dh - 1) then onOne else onZero) else onOOB
    let dh' := if dh ≤ M then dh + 1 else dh
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - 1)
      ⟨wordTarget (wordStride R) prog.length nxt, dh', wh, 0, wt⟩ := by
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  by_cases hm : dh ≤ M
  · by_cases hb : dataBits (dh - 1)
    · have htr : compileWordInstr (R := R) prog.length pc
          (WordInstr.dataStep onZero onOne onOOB) 0
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
          ⟨wt ⟨0, hk0⟩, TapeMove.right, TapeMove.stay, TapeMove.stay,
            wordTarget (wordStride R) prog.length onOne⟩ := by
        unfold compileWordInstr readEndmarkedTape
        simp [show dh ≠ 0 by omega, hm, hb]
      have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
        (by unfold wordStride; omega) (WordInstr.dataStep onZero onOne onOOB)
        hins hk0 ⟨wt ⟨0, hk0⟩, TapeMove.right, TapeMove.stay, TapeMove.stay,
          wordTarget (wordStride R) prog.length onOne⟩
        htr.symm (dh + 1) wh 0 (stepHead_right (by omega))
        (stepHead_stay _ _) (stepHead_stay _ _)
      have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
        Function.update_eq_self ⟨0, hk0⟩ wt
      rw [hu] at hst
      dsimp only at hst
      rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
      simp only [hm, hb, ↓reduceIte]
      rw [Nat.succ_eq_add_one, hst]; rfl
    · have hbf : dataBits (dh - 1) = false := Bool.eq_false_iff.mpr hb
      have htr : compileWordInstr (R := R) prog.length pc
          (WordInstr.dataStep onZero onOne onOOB) 0
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
          ⟨wt ⟨0, hk0⟩, TapeMove.right, TapeMove.stay, TapeMove.stay,
            wordTarget (wordStride R) prog.length onZero⟩ := by
        unfold compileWordInstr readEndmarkedTape
        simp [show dh ≠ 0 by omega, hm, hbf]
      have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
        (by unfold wordStride; omega) (WordInstr.dataStep onZero onOne onOOB)
        hins hk0 ⟨wt ⟨0, hk0⟩, TapeMove.right, TapeMove.stay, TapeMove.stay,
          wordTarget (wordStride R) prog.length onZero⟩
        htr.symm (dh + 1) wh 0 (stepHead_right (by omega))
        (stepHead_stay _ _) (stepHead_stay _ _)
      have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
        Function.update_eq_self ⟨0, hk0⟩ wt
      rw [hu] at hst
      dsimp only at hst
      rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
      simp only [hm, hbf, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.succ_eq_add_one, hst]; rfl
  · have htr : compileWordInstr (R := R) prog.length pc
        (WordInstr.dataStep onZero onOne onOOB) 0
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
        ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          wordTarget (wordStride R) prog.length onOOB⟩ := by
      unfold compileWordInstr readEndmarkedTape
      simp [show dh ≠ 0 by omega, hm]
    have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
      (by unfold wordStride; omega) (WordInstr.dataStep onZero onOne onOOB)
      hins hk0 ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        wordTarget (wordStride R) prog.length onOOB⟩
      htr.symm dh wh 0 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
    have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
      Function.update_eq_self ⟨0, hk0⟩ wt
    rw [hu] at hst
    dsimp only at hst
    rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
    simp only [hm, ↓reduceIte]
    rw [Nat.succ_eq_add_one, hst]; rfl

theorem runVM_witReset {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.witReset next))
    (wt : Fin (T + 1) → WorkSym) (dh wh rem : ℕ) (hrem : wh + 1 ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (wh + 1))
      ⟨wordTarget (wordStride R) prog.length next, dh, 1, 0, wt⟩ := by
  induction wh generalizing rem with
  | zero =>
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
    have htr : compileWordInstr (R := R) prog.length pc (WordInstr.witReset next) 0
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen 0) (wt ⟨0, hk0⟩) =
        ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.right, TapeMove.stay,
          wordTarget (wordStride R) prog.length next⟩ := by
      unfold compileWordInstr readEndmarkedTape; simp
    have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh 0 0 wt hpc
      (by unfold wordStride; omega) (WordInstr.witReset next) hins hk0
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.right, TapeMove.stay,
        wordTarget (wordStride R) prog.length next⟩
      htr.symm dh 1 0 (stepHead_stay _ _) (stepHead_right (Nat.zero_lt_succ wLen))
      (stepHead_stay _ _)
    have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
      Function.update_eq_self ⟨0, hk0⟩ wt
    rw [hu] at hst
    dsimp only at hst
    rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
    rw [Nat.succ_eq_add_one, hst]
    rfl
  | succ wh ih =>
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
    have hne : readEndmarkedTape witBits wLen (wh + 1) ≠ TapeSym.leftEnd := by
      unfold readEndmarkedTape
      simp only [show wh + 1 ≠ 0 by omega, ↓reduceIte]
      split_ifs <;> decide
    have htr : compileWordInstr (R := R) prog.length pc (WordInstr.witReset next) 0
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen (wh + 1)) (wt ⟨0, hk0⟩) =
        ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.left, TapeMove.stay, pc * wordStride R⟩ := by
      unfold compileWordInstr; dsimp only
      rw [if_pos rfl]
      cases hws : readEndmarkedTape witBits wLen (wh + 1) <;>
        [exact absurd hws hne; rfl; rfl; rfl]
    have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh (wh + 1) 0 wt hpc
      (by unfold wordStride; omega) (WordInstr.witReset next) hins hk0
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.left, TapeMove.stay, pc * wordStride R⟩
      htr.symm dh wh 0 (stepHead_stay _ _)
      (by rw [stepHead_left (Nat.zero_lt_succ wh)]; congr 1) (stepHead_stay _ _)
    have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
      Function.update_eq_self ⟨0, hk0⟩ wt
    rw [hu] at hst
    dsimp only at hst
    rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
    rw [Nat.succ_eq_add_one, hst, ih r0 (by omega)]
    congr 1; omega

theorem runVM_witStep {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc onZero onOne onOOB : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.witStep onZero onOne onOOB))
    (wt : Fin (T + 1) → WorkSym) (dh wh rem : ℕ) (hwh : 1 ≤ wh) (hrem : 1 ≤ rem) :
    let nxt := if wh ≤ wLen then (if witBits (wh - 1) then onOne else onZero) else onOOB
    let wh' := if wh ≤ wLen then wh + 1 else wh
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - 1)
      ⟨wordTarget (wordStride R) prog.length nxt, dh, wh', 0, wt⟩ := by
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  by_cases hm : wh ≤ wLen
  · by_cases hb : witBits (wh - 1)
    · have htr : compileWordInstr (R := R) prog.length pc
          (WordInstr.witStep onZero onOne onOOB) 0
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
          ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.right, TapeMove.stay,
            wordTarget (wordStride R) prog.length onOne⟩ := by
        unfold compileWordInstr readEndmarkedTape
        simp [show wh ≠ 0 by omega, hm, hb]
      have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
        (by unfold wordStride; omega) (WordInstr.witStep onZero onOne onOOB)
        hins hk0 ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.right, TapeMove.stay,
          wordTarget (wordStride R) prog.length onOne⟩
        htr.symm dh (wh + 1) 0 (stepHead_stay _ _)
        (stepHead_right (by omega)) (stepHead_stay _ _)
      have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
        Function.update_eq_self ⟨0, hk0⟩ wt
      rw [hu] at hst
      dsimp only at hst
      rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
      simp only [hm, hb, ↓reduceIte]
      rw [Nat.succ_eq_add_one, hst]; rfl
    · have hbf : witBits (wh - 1) = false := Bool.eq_false_iff.mpr hb
      have htr : compileWordInstr (R := R) prog.length pc
          (WordInstr.witStep onZero onOne onOOB) 0
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
          ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.right, TapeMove.stay,
            wordTarget (wordStride R) prog.length onZero⟩ := by
        unfold compileWordInstr readEndmarkedTape
        simp [show wh ≠ 0 by omega, hm, hbf]
      have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
        (by unfold wordStride; omega) (WordInstr.witStep onZero onOne onOOB)
        hins hk0 ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.right, TapeMove.stay,
          wordTarget (wordStride R) prog.length onZero⟩
        htr.symm dh (wh + 1) 0 (stepHead_stay _ _)
        (stepHead_right (by omega)) (stepHead_stay _ _)
      have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
        Function.update_eq_self ⟨0, hk0⟩ wt
      rw [hu] at hst
      dsimp only at hst
      rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
      simp only [hm, hbf, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.succ_eq_add_one, hst]; rfl
  · have htr : compileWordInstr (R := R) prog.length pc
        (WordInstr.witStep onZero onOne onOOB) 0
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
        ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          wordTarget (wordStride R) prog.length onOOB⟩ := by
      unfold compileWordInstr readEndmarkedTape
      simp [show wh ≠ 0 by omega, hm]
    have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
      (by unfold wordStride; omega) (WordInstr.witStep onZero onOne onOOB)
      hins hk0 ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        wordTarget (wordStride R) prog.length onOOB⟩
      htr.symm dh wh 0 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
    have hu : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt :=
      Function.update_eq_self ⟨0, hk0⟩ wt
    rw [hu] at hst
    dsimp only at hst
    rw [show pc * wordStride R + 0 = pc * wordStride R from Nat.add_zero _] at hst
    simp only [hm, ↓reduceIte]
    rw [Nat.succ_eq_add_one, hst]; rfl

end Superlinear.ComputationBridge.WordRAM
