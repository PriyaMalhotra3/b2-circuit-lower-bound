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

public import Superlinear.ComputationBridge.WordRAMProof

/-!
# Instruction-Level `WordRAM` Simulation Lemmas (`WordRAMInstrProof`)

Proves `subAdvMark_from_row0`, `runVM_initTape`, `runVM_growWidth`, the generic
`runVM_rowPass` theorem with corollaries for all 11 row-wise `WordInstr` ops,
`runVM_shr1`, and the tape-head instructions (`dataReset`, `dataStep`, `witReset`, `witStep`).
-/

@[expose] public section

namespace Superlinear.ComputationBridge.WordRAM

open Superlinear Superlinear.ComputationBridge

/-! ## 1. `subAdvMark` from Row `0`, `retLeft`, and `setBit` Helpers -/

lemma runVM_subAdvMark_find {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base onHit onDone : ℕ} (hpc : pc < prog.length)
    (hbase : base + 2 * regColStride R + 2 ≤ wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (row : ℕ)
    (hinv : WordTapeExtInv W regs mem (some row) mMark wt)
    (hW : 1 ≤ W) (hrow : row < W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 2 * regColStride R + 2 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subAdvMark R prog.length pc base onHit onDone s wks)
    (dh wh row' rem : ℕ) (hle : row' ≤ row)
    (hrem : (row - row') * (regColStride R + 1) ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + base, dh, wh, 1 + row' * regColStride R + (R + 1), wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen
      (rem - (row - row') * (regColStride R + 1))
      ⟨pc * wordStride R + base, dh, wh, 1 + row * regColStride R + (R + 1), wt⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  induction hd : (row - row') generalizing row' rem with
  | zero =>
    have heq : row' = row := by omega
    subst heq; simp
  | succ d' ih =>
    have hlt : row' < row := by omega
    rw [hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    obtain ⟨rem'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem' ≠ 0)
    have hk0 : 1 + row' * regColStride R + (R + 1) < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row') (col := R + 1)
        (by omega) (by omega)
      rw [hU] at hT; omega
    have hread0 : wt ⟨1 + row' * regColStride R + (R + 1), hk0⟩ = WorkSym.zero := by
      have hr0 := workTapeExtInv_read_reg hinv hW (row := row') (col := R + 1)
        (by omega) (by omega) hk0
      have hne : row ≠ row' := by omega
      simpa [regBlockSym, show row' < W by omega, hne] using hr0
    have hm0 : 1 + row' * regColStride R + (R + 1) < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row') (col := R + 1)
        (by omega) (by omega)
      rw [hU] at hT; omega
    have htr0 : compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row' * regColStride R + (R + 1), hk0⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 1)⟩ := by
      rw [hsub base (le_refl _) (by omega), hread0]; unfold subAdvMark; simp
    have hst0 := runVM_subStep prog hr dataBits M witBits wLen (rem'' + 1) pc base dh wh
      (1 + row' * regColStride R + (R + 1)) wt hpc (by omega) ins hins hk0
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 1)⟩
      htr0.symm dh wh (1 + (row' + 1) * regColStride R)
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_right hm0]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)
    have hu0 : Function.update wt ⟨1 + row' * regColStride R + (R + 1), hk0⟩ WorkSym.zero = wt := by
      ext i; by_cases hi : i = ⟨1 + row' * regColStride R + (R + 1), hk0⟩
      · subst hi; rw [Function.update_self, hread0]
      · rw [Function.update_of_ne hi]
    rw [hu0] at hst0
    have hk1 : 1 + (row' + 1) * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row' + 1) (col := 0)
        (by omega) (by omega)
      rw [hU] at hT; omega
    have hread1 : wt ⟨1 + (row' + 1) * regColStride R, hk1⟩ = WorkSym.one := by
      have hr1 := workTapeExtInv_read_reg hinv hW (row := row' + 1) (col := 0)
        (by omega) (by omega) hk1
      simpa [regBlockSym, show row' + 1 < W by omega] using hr1
    have hm1 : 1 + (row' + 1) * regColStride R < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row' + 1) (col := 0)
        (by omega) (by omega)
      rw [hU] at hT; omega
    have htr1 : compileWordInstr prog.length pc ins (base + 1) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wt ⟨1 + (row' + 1) * regColStride R, hk1⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 2)⟩ := by
      rw [hsub (base + 1) (by omega) (by omega), hread1]
      unfold subAdvMark; dsimp only
      rw [if_neg (by omega), if_pos (by omega), if_neg (by decide), if_pos rfl]
    have hst1 := runVM_subStep prog hr dataBits M witBits wLen rem'' pc (base + 1) dh wh
      (1 + (row' + 1) * regColStride R) wt hpc (by omega) ins hins hk1
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 2)⟩
      htr1.symm dh wh (1 + (row' + 1) * regColStride R + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm1)
    have hu1 : Function.update wt ⟨1 + (row' + 1) * regColStride R, hk1⟩ WorkSym.one = wt := by
      ext i; by_cases hi : i = ⟨1 + (row' + 1) * regColStride R, hk1⟩
      · subst hi; rw [Function.update_self, hread1]
      · rw [Function.update_of_ne hi]
    rw [hu1] at hst1
    have hwalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins R
      (fun i => base + 2 + i) (fun i hi => by omega) ?_ dh wh
      (1 + (row' + 1) * regColStride R + 1) rem'' ?_ ?_ wt
    · obtain ⟨rem3, hrem3⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem'' - R ≠ 0)
      have hk2 : 1 + (row' + 1) * regColStride R + (R + 1) < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row' + 1) (col := R + 1)
          (by omega) (by omega)
        rw [hU] at hT; omega
      have htrStay : compileWordInstr prog.length pc ins (base + 2 + R)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt ⟨1 + (row' + 1) * regColStride R + (R + 1), hk2⟩) =
          ⟨wt ⟨1 + (row' + 1) * regColStride R + (R + 1), hk2⟩,
            TapeMove.stay, TapeMove.stay, TapeMove.stay, pc * wordStride R + base⟩ := by
        rw [hsub (base + 2 + R) (by omega) (by omega)]
        unfold subAdvMark; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      have hstStay := runVM_subStep prog hr dataBits M witBits wLen rem3 pc (base + 2 + R) dh wh
        (1 + (row' + 1) * regColStride R + (R + 1)) wt hpc (by omega) ins hins hk2
        ⟨wt ⟨1 + (row' + 1) * regColStride R + (R + 1), hk2⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.stay, pc * wordStride R + base⟩
        htrStay.symm dh wh (1 + (row' + 1) * regColStride R + (R + 1))
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
      have huStay : Function.update wt ⟨1 + (row' + 1) * regColStride R + (R + 1), hk2⟩
          (wt ⟨1 + (row' + 1) * regColStride R + (R + 1), hk2⟩) = wt := by
        ext i; by_cases hi : i = ⟨1 + (row' + 1) * regColStride R + (R + 1), hk2⟩
        · subst hi; rw [Function.update_self]
        · rw [Function.update_of_ne hi]
      rw [huStay] at hstStay
      dsimp only at hst0 hst1 hstStay
      rw [Nat.add_zero, show 1 + (row' + 1) * regColStride R + 1 + R =
        1 + (row' + 1) * regColStride R + (R + 1) by omega] at hwalk
      have hih := ih (row' + 1) rem3 (by omega)
        (by rw [show row - (row' + 1) = d' by omega]; omega) (by omega)
      rw [show rem''.succ.succ = rem'' + 1 + 1 by rfl, hst0, hst1, hwalk, hrem3, hstStay, hih]
      congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
    · intro i hi ds ws wks
      rw [hsub (base + 2 + i) (by omega) (by omega)]
      unfold subAdvMark; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      congr 1; omega
    · have := regCell_lt_memStart (R := R) (W := W) (row := row' + 1) (col := R + 1)
        (by omega) (by omega)
      rw [hU] at hT; omega
    · omega

theorem runVM_subAdvMark_from_row0 {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base onHit onDone : ℕ} (hpc : pc < prog.length)
    (hbase : base + 2 * regColStride R + 2 ≤ wordStride R)
    (hhit : onHit < wordStride R) (hdn : onDone < wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (row : ℕ)
    (hinv : WordTapeExtInv W regs mem (some row) mMark wt)
    (hR : 1 ≤ R) (hW : 1 ≤ W) (hrow : row < W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 2 * regColStride R + 2 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subAdvMark R prog.length pc base onHit onDone s wks)
    (dh wh rem : ℕ)
    (hrem : row * (regColStride R + 1) + (regColStride R + 2) ≤ rem) :
    let mRow' := if row + 1 < W then some (row + 1) else none
    let targetSub := if row + 1 < W then onHit else onDone
    let targetHead := if row + 1 < W then 1 + (row + 1) * regColStride R + (R + 1)
      else 1 + W * regColStride R
    let steps := row * (regColStride R + 1) + if row + 1 < W then regColStride R + 2 else 2
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeExtInv W regs mem mRow' mMark wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + base, dh, wh, 1 + (R + 1), wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + targetSub, dh, wh, targetHead, wt'⟩ := by
  have hfind := runVM_subAdvMark_find prog hr dataBits M witBits wLen hpc hbase ins hins
    regs mem mMark wt row hinv hW hrow hT hsub dh wh 0 rem (Nat.zero_le _)
    (by rw [Nat.sub_zero]; omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hfind
  rcases runVM_subAdvMark prog hr dataBits M witBits wLen hpc hbase hhit hdn ins hins
      regs mem mMark wt row hinv hR hW hrow hT hsub dh wh (rem - row * (regColStride R + 1))
      (by omega) with ⟨wt', hinv', heq⟩
  refine ⟨wt', hinv', ?_⟩
  rw [hfind, heq]
  by_cases hrw : row + 1 < W
  · simp only [hrw, ↓reduceIte]
    rw [show rem - row * (regColStride R + 1) - (regColStride R + 2) =
      rem - (row * (regColStride R + 1) + (regColStride R + 2)) by omega]
  · simp only [hrw, ↓reduceIte]
    rw [show rem - row * (regColStride R + 1) - 2 =
      rem - (row * (regColStride R + 1) + 2) by omega]

/-! ## 2. `initTape` and `growWidth` -/

private lemma runVM_initTape_fill {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length) (hins : prog[pc]? = some (WordInstr.initTape next))
    (hT : usedTapeLen R 1 0 ≤ T)
    (dh wh sub rem : ℕ) (hs1 : 1 ≤ sub) (hs2 : sub ≤ 2 * regColStride R)
    (hrem : 2 * regColStride R - sub ≤ rem) (wt : Fin (T + 1) → WorkSym) :
    let wt' : Fin (T + 1) → WorkSym := fun k =>
      if 1 ≤ k.val ∧ k.val < sub then (if k.val = 1 then WorkSym.one else WorkSym.zero)
      else wt k
    ∃ (wt'' : Fin (T + 1) → WorkSym),
      (∀ k : Fin (T + 1),
        wt'' k = if 1 ≤ k.val ∧ k.val < 2 * regColStride R then
          (if k.val = 1 then WorkSym.one else WorkSym.zero) else wt k) ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + sub, dh, wh, sub, wt'⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - (2 * regColStride R - sub))
        ⟨pc * wordStride R + 2 * regColStride R, dh, wh, 2 * regColStride R, wt''⟩ := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := 0) (le_refl 1)
  have hM : memStartCell R 1 = 1 + 2 * regColStride R := rfl
  induction hd : (2 * regColStride R - sub) generalizing sub rem with
  | zero =>
    have heq : sub = 2 * regColStride R := by omega
    subst heq
    refine ⟨_, fun k => rfl, ?_⟩
    simp
  | succ d' ih =>
    have hlt : sub < 2 * regColStride R := by omega
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk : sub < T + 1 := by rw [hU, hM] at hT; omega
    have hm : sub < T := by rw [hU, hM] at hT; omega
    have hsubLt : sub < wordStride R := by unfold wordStride; unfold regColStride at hlt; omega
    set wt0 : Fin (T + 1) → WorkSym := fun k =>
      if 1 ≤ k.val ∧ k.val < sub then (if k.val = 1 then WorkSym.one else WorkSym.zero) else wt k
    set sym := if sub = 1 then WorkSym.one else WorkSym.zero
    have htr : compileWordInstr (R := R) prog.length pc (WordInstr.initTape (R := R) next) sub
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt0 ⟨sub, hk⟩) =
        ⟨sym, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (sub + 1)⟩ := by
      unfold compileWordInstr compileInitTape; dsimp only
      rw [if_neg (by omega), if_pos hlt]
    have hst := runVM_subStep prog hr dataBits M witBits wLen rem' pc sub dh wh sub wt0 hpc
      hsubLt (WordInstr.initTape next) hins hk
      ⟨sym, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (sub + 1)⟩
      htr.symm dh wh (sub + 1) (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm)
    have hup : Function.update wt0 ⟨sub, hk⟩ sym = fun k : Fin (T + 1) =>
        if 1 ≤ k.val ∧ k.val < sub + 1 then (if k.val = 1 then WorkSym.one else WorkSym.zero)
        else wt k := by
      ext k; by_cases hkeq : k = ⟨sub, hk⟩
      · subst hkeq; rw [Function.update_self]; simp [hs1, sym]
      · have hne : k.val ≠ sub := fun h => hkeq (Fin.ext h)
        rw [Function.update_of_ne hkeq]
        by_cases h1 : 1 ≤ k.val ∧ k.val < sub
        · simp [wt0, h1, show k.val < sub + 1 by omega]
        · have h2 : ¬ (1 ≤ k.val ∧ k.val < sub + 1) := by omega
          dsimp only [wt0]; rw [if_neg h1, if_neg h2]
    rcases ih (sub + 1) rem' (by omega) (by omega) (by omega) (by omega) with ⟨wt'', hwt'', heq⟩
    refine ⟨wt'', hwt'', ?_⟩
    dsimp only at hst
    rw [hst, hup, heq]
    congr 1; omega

theorem runVM_initTape {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length) (hins : prog[pc]? = some (WordInstr.initTape next))
    (regs : Fin R → ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv 0 regs [] wt) (hT : usedTapeLen R 1 0 ≤ T)
    (dh wh rem : ℕ) (hrem : 4 * regColStride R + 1 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv (R := R) 1 (fun _ => 0) [] wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (4 * regColStride R + 1))
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have hC : 2 ≤ regColStride R := by unfold regColStride; omega
  have hS : 0 < wordStride R := by unfold wordStride; omega
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := 0) (le_refl 1)
  have hM : memStartCell R 1 = 1 + 2 * regColStride R := rfl
  have hblank : ∀ k : Fin (T + 1), wt k = WorkSym.blank := by
    intro k
    by_cases hk0 : k.val = 0
    · have : k = ⟨0, Nat.zero_lt_succ T⟩ := Fin.ext hk0
      rw [this]; exact workTapeExtInv_read_zero hinv
    · apply workTapeExtInv_read_tail hinv
      unfold usedTapeLen; simp; omega
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by rw [hU, hM] at hT; omega
  have htr0 : compileWordInstr (R := R) prog.length pc (WordInstr.initTape (R := R) next) 0
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩ := by
    unfold compileWordInstr compileInitTape; simp
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
    (by unfold wordStride; omega) (WordInstr.initTape (R := R) next) hins hk0
    ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩
    htr0.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have hu0 : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt := by
    ext i; by_cases hi : i = ⟨0, hk0⟩
    · subst hi; rw [Function.update_self]
    · rw [Function.update_of_ne hi]
  rw [hu0] at hst0
  have hwt0 : wt = fun k => if 1 ≤ k.val ∧ k.val < 1 then
      (if k.val = 1 then WorkSym.one else WorkSym.zero) else wt k := by
    ext k
    have hnot : ¬ (1 ≤ k.val ∧ k.val < 1) := by omega
    rw [if_neg hnot]
  rcases runVM_initTape_fill prog hr dataBits M witBits wLen hpc hins hT dh wh 1 r0
      (le_refl 1) (by omega) (by omega) wt with ⟨wt1, hwt1, hfill⟩
  set rem1 := r0 - (2 * regColStride R - 1)
  have hrem1 : 2 * regColStride R + 1 ≤ rem1 := by dsimp [rem1]; omega
  obtain ⟨r1, hr1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 ≠ 0)
  have hk2C : 2 * regColStride R < T + 1 := by rw [hU, hM] at hT; omega
  have hpos2C : 0 < 2 * regColStride R := by omega
  have htr2C : compileWordInstr (R := R) prog.length pc (WordInstr.initTape (R := R) next)
      (2 * regColStride R)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt1 ⟨2 * regColStride R, hk2C⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (2 * regColStride R + 1)⟩ := by
    unfold compileWordInstr compileInitTape; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hst2C := runVM_subStep prog hr dataBits M witBits wLen r1 pc (2 * regColStride R) dh wh
    (2 * regColStride R) wt1 hpc (by unfold wordStride regColStride; omega)
    (WordInstr.initTape next) hins hk2C
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
      pc * wordStride R + (2 * regColStride R + 1)⟩
    htr2C.symm dh wh (2 * regColStride R - 1)
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hpos2C)
  set wt2 := Function.update wt1 ⟨2 * regColStride R, hk2C⟩ WorkSym.zero
  have hwt2 : ∀ k : Fin (T + 1), wt2 k =
      if 1 ≤ k.val ∧ k.val ≤ 2 * regColStride R then
        (if k.val = 1 then WorkSym.one else WorkSym.zero) else WorkSym.blank := by
    intro k
    by_cases hkeq : k = ⟨2 * regColStride R, hk2C⟩
    · subst hkeq; simp [wt2, Function.update_self, show 2 * regColStride R ≠ 1 by omega,
        show 1 ≤ 2 * regColStride R by omega]
    · have hne : k.val ≠ 2 * regColStride R := fun h => hkeq (Fin.ext h)
      dsimp only [wt2]
      rw [Function.update_of_ne hkeq, hwt1 k, hblank k]
      by_cases h1 : 1 ≤ k.val ∧ k.val < 2 * regColStride R
      · simp [h1, show k.val ≤ 2 * regColStride R by omega]
      · have h2 : ¬ (1 ≤ k.val ∧ k.val ≤ 2 * regColStride R) := by omega
        simp [h1, h2]
  have hinv2 : WordTapeInv (R := R) 1 (fun _ => 0) [] wt2 := by
    refine ⟨by simp only [List.length_nil]; rw [hU, hM]; exact Nat.le_trans hT (Nat.le_succ _),
      fun _ => by norm_num, fun _ h => by simp at h,
      by rw [hwt2 ⟨0, hk0⟩]; simp, fun h => absurd h (by omega),
      ?_, fun off _ _ hoff => by simp at hoff, ?_⟩
    · intro row col hk _ hrow hcol
      rw [hwt2 ⟨1 + row * regColStride R + col, hk⟩]
      have hlt : 1 ≤ 1 + row * regColStride R + col ∧
          1 + row * regColStride R + col ≤ 2 * regColStride R := by
        rcases (by omega : row = 0 ∨ row = 1) with rfl | rfl <;> omega
      rw [if_pos hlt]
      unfold regBlockSym
      rcases (by omega : row = 0 ∨ row = 1) with rfl | rfl
      · by_cases c0 : col = 0
        · subst c0; simp
        · rw [dif_neg c0]
          have hc1 : 1 + 0 * regColStride R + col ≠ 1 := by omega
          rw [if_neg hc1]
          by_cases cR : col ≤ R
          · rw [dif_pos cR]; simp [boolToWorkSym]
          · rw [dif_neg cR]; simp
      · have hc1 : 1 + 1 * regColStride R + col ≠ 1 := by omega
        rw [if_neg hc1]
        by_cases c0 : col = 0
        · rw [dif_pos c0]; simp
        · rw [dif_neg c0]
          by_cases cR : col ≤ R <;> [rw [dif_pos cR]; rw [dif_neg cR]] <;> simp
    · intro k hkTail
      simp only [List.length_nil] at hkTail
      rw [hU, hM] at hkTail
      rw [hwt2 k]
      have hnot : ¬ (1 ≤ k.val ∧ k.val ≤ 2 * regColStride R) := by omega
      rw [if_neg hnot]
  have hwalkL := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
    (sub := 2 * regColStride R + 1) hpc (by unfold wordStride regColStride; omega)
    (WordInstr.initTape (R := R) next) hins (fun _ => 0) [] none (fun _ _ => false) wt2 hinv2
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
      wordTarget (wordStride R) prog.length next⟩
    ?_ dh wh (2 * regColStride R - 1) r1
    (by simp only [List.length_nil]; rw [hU, hM]; omega) (by omega)
  · obtain ⟨r2, hr2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 - (2 * regColStride R - 1) ≠ 0)
    have htrEnd : compileWordInstr (R := R) prog.length pc (WordInstr.initTape (R := R) next)
        (2 * regColStride R + 1) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wt2 ⟨0, hk0⟩) =
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          wordTarget (wordStride R) prog.length next⟩ := by
      have hb0 : wt2 ⟨0, hk0⟩ = WorkSym.blank := by rw [hwt2 ⟨0, hk0⟩]; simp
      unfold compileWordInstr compileInitTape; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, hb0, if_pos rfl]
    have hstEnd := runVM_subStep prog hr dataBits M witBits wLen r2 pc (2 * regColStride R + 1)
      dh wh 0 wt2 hpc (by unfold wordStride regColStride; omega)
      (WordInstr.initTape (R := R) next) hins hk0
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        wordTarget (wordStride R) prog.length next⟩
      htrEnd.symm dh wh 0 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
    have huEnd : Function.update wt2 ⟨0, hk0⟩ WorkSym.blank = wt2 := by
      ext i; by_cases hi : i = ⟨0, hk0⟩
      · subst hi; rw [Function.update_self, hwt2 ⟨0, hk0⟩]; simp
      · rw [Function.update_of_ne hi]
    rw [huEnd] at hstEnd
    refine ⟨wt2, hinv2, ?_⟩
    dsimp only at hst0 hst2C hstEnd
    simp only [Nat.add_zero] at hst0
    rw [Nat.succ_eq_add_one] at hr1 hr2 ⊢
    rw [hst0]
    conv_lhs => arg 8; rw [hwt0]
    rw [hfill, hr1, hst2C, hwalkL, hr2, hstEnd]
    congr 1; omega
  · intro ds ws wks
    unfold compileWordInstr compileInitTape; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    by_cases hw : wks = WorkSym.blank
    · simp [hw]
    · simp [hw]

private lemma runVM_growWidth_walk {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.growWidth next))
    (regs : Fin R → ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs [] wt) (hW : 1 ≤ W) (hT : usedTapeLen R (W + 1) 0 ≤ T)
    (dh wh row rem : ℕ) (hrow : row ≤ W) (hrem : (W - row) * regColStride R ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + 1, dh, wh, 1 + row * regColStride R, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (W - row) * regColStride R)
      ⟨pc * wordStride R + 1, dh, wh, 1 + W * regColStride R, wt⟩ := by
  have hC : 2 ≤ regColStride R := by unfold regColStride; omega
  have hU1 := usedTapeLen_eq_of_pos (R := R) (memLen := 0) (show 1 ≤ W + 1 by omega)
  have hM1 : memStartCell R (W + 1) = 1 + (W + 2) * regColStride R := rfl
  induction hd : (W - row) generalizing row rem with
  | zero =>
    have heq : row = W := by omega
    subst heq; simp
  | succ d' ih =>
    have hlt : row < W := by omega
    rw [hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk0 : 1 + row * regColStride R < T + 1 := by
      rw [hU1, hM1, Nat.add_mul] at hT
      have : row * regColStride R ≤ W * regColStride R := Nat.mul_le_mul_right _ (by omega)
      omega
    have hm0 : 1 + row * regColStride R < T := by
      rw [hU1, hM1, Nat.add_mul] at hT
      have : row * regColStride R ≤ W * regColStride R := Nat.mul_le_mul_right _ (by omega)
      omega
    have hread0 : wt ⟨1 + row * regColStride R, hk0⟩ = WorkSym.one := by
      have hr := workTapeExtInv_read_reg hinv hW (row := row) (col := 0) (le_of_lt hlt)
        (by omega) hk0
      simpa [regBlockSym, hlt] using hr
    have htr0 : compileWordInstr (R := R) prog.length pc (WordInstr.growWidth (R := R) next) 1
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R, hk0⟩) =
        ⟨wt ⟨1 + row * regColStride R, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + 2⟩ := by
      unfold compileWordInstr compileGrowWidth; dsimp only
      rw [if_neg (by omega), if_pos rfl, hread0, if_pos rfl]
    have hst0 := runVM_subStep prog hr dataBits M witBits wLen rem' pc 1 dh wh
      (1 + row * regColStride R) wt hpc (by unfold wordStride; omega) (WordInstr.growWidth next)
      hins hk0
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
      (WordInstr.growWidth next) hins (regColStride R - 1)
      (fun i => if i < regColStride R - 1 then 2 + i else 1)
      (fun i _ => by unfold wordStride regColStride; split_ifs <;> omega) ?_ dh wh
      (1 + row * regColStride R + 1) rem' ?_ ?_ wt
    · dsimp only at hst0
      rw [if_pos (by omega), if_neg (by omega)] at hwalk
      rw [show 1 + row * regColStride R + 1 + (regColStride R - 1) =
        1 + (row + 1) * regColStride R by rw [Nat.add_mul, Nat.one_mul]; omega] at hwalk
      have hih := ih (row + 1) (rem' - (regColStride R - 1)) (by omega)
        (by rw [show W - (row + 1) = d' by omega]; omega) (by omega)
      rw [Nat.succ_eq_add_one, hst0, hwalk, hih]
      congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
    · intro i hi ds ws wks
      unfold compileWordInstr compileGrowWidth; dsimp only
      rw [if_pos hi, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      by_cases hlast : i + 1 < regColStride R - 1
      · have hc : 2 + i - 1 + 1 < regColStride R := by omega
        rw [if_pos hc, if_pos hlast]
        congr 1
      · have hc : ¬ (2 + i - 1 + 1 < regColStride R) := by omega
        rw [if_neg hc, if_neg hlast]
    · rw [hU1, hM1, Nat.add_mul] at hT
      have h1 : (row + 1) * regColStride R ≤ W * regColStride R :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · omega

private lemma runVM_growWidth_fill {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.growWidth next))
    (_hT : 1 ≤ T) (dh wh baseSub endSub hiSub nextSub kh0 rem : ℕ)
    (hlo : baseSub ≤ endSub) (hend : endSub ≤ hiSub) (hhi : hiSub < wordStride R)
    (hkh : kh0 + (hiSub - endSub) < T) (hkhPos : 0 < kh0)
    (hstep : ∀ s, baseSub ≤ s → s ≤ hiSub → ∀ ds ws wks,
      compileWordInstr (R := R) prog.length pc (WordInstr.growWidth (R := R) next) s ds ws wks =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay,
          if s = hiSub then TapeMove.left else TapeMove.right,
          pc * wordStride R + (if s = hiSub then nextSub else s + 1)⟩)
    (hrem : (hiSub - endSub) + 1 ≤ rem) (wt : Fin (T + 1) → WorkSym) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      (∀ k : Fin (T + 1), wt' k =
        if kh0 ≤ k.val ∧ k.val ≤ kh0 + (hiSub - endSub) then WorkSym.zero else wt k) ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + endSub, dh, wh, kh0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - (hiSub - endSub + 1))
        ⟨pc * wordStride R + nextSub, dh, wh,
          if hiSub = endSub then kh0 - 1 else kh0 + (hiSub - endSub) - 1, wt'⟩ := by
  induction hd : (hiSub - endSub) generalizing endSub kh0 rem wt with
  | zero =>
    have heq : endSub = hiSub := by omega
    subst heq
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk : kh0 < T + 1 := by omega
    have htr := hstep endSub hlo (le_refl _) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wt ⟨kh0, hk⟩)
    simp only [↓reduceIte] at htr
    have hst := runVM_subStep prog hr dataBits M witBits wLen rem' pc endSub dh wh kh0 wt
      hpc (by omega) (WordInstr.growWidth next) hins hk
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * wordStride R + nextSub⟩
      htr.symm dh wh (kh0 - 1) (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hkhPos)
    refine ⟨Function.update wt ⟨kh0, hk⟩ WorkSym.zero, fun k => ?_, ?_⟩
    · by_cases hkeq : k = ⟨kh0, hk⟩
      · subst hkeq; simp [Function.update_self]
      · have hne : k.val ≠ kh0 := fun h => hkeq (Fin.ext h)
        have hnot : ¬ (kh0 ≤ k.val ∧ k.val ≤ kh0) := by omega
        rw [Function.update_of_ne hkeq]; simp only [Nat.add_zero, if_neg hnot]
    · dsimp only at hst
      simp only [↓reduceIte, Nat.zero_add]
      exact hst
  | succ d' ih =>
    have hlt : endSub < hiSub := by omega
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk : kh0 < T + 1 := by omega
    have hm : kh0 < T := by omega
    have htr := hstep endSub hlo (by omega) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wt ⟨kh0, hk⟩)
    simp only [if_neg (by omega : endSub ≠ hiSub)] at htr
    have hst := runVM_subStep prog hr dataBits M witBits wLen rem' pc endSub dh wh kh0 wt
      hpc (by omega) (WordInstr.growWidth next) hins hk
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (endSub + 1)⟩
      htr.symm dh wh (kh0 + 1) (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm)
    set wt1 := Function.update wt ⟨kh0, hk⟩ WorkSym.zero
    rcases ih (endSub + 1) (kh0 + 1) rem' (by omega) (by omega) (by omega) (by omega)
        (by omega) wt1 (by omega) with ⟨wt', hwt', heq'⟩
    refine ⟨wt', fun k => ?_, ?_⟩
    · rw [hwt' k]
      by_cases hkeq : k = ⟨kh0, hk⟩
      · subst hkeq; simp [wt1, Function.update_self]
      · have hne : k.val ≠ kh0 := fun h => hkeq (Fin.ext h)
        dsimp only [wt1]
        rw [Function.update_of_ne hkeq]
        by_cases h1 : kh0 + 1 ≤ k.val ∧ k.val ≤ kh0 + 1 + d'
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    · dsimp only at hst
      rw [Nat.succ_eq_add_one, hst, heq']
      have hne : hiSub ≠ endSub := by omega
      rw [show rem'.succ - (d' + 1 + 1) = rem' - (d' + 1) by omega]
      by_cases h1 : hiSub = endSub + 1
      · have hd0 : d' = 0 := by omega
        subst hd0
        simp only [if_neg hne, if_pos h1, Nat.add_zero]
      · simp only [if_neg hne, if_neg h1]
        rw [show kh0 + 1 + d' - 1 = kh0 + (d' + 1) - 1 by omega]

theorem runVM_growWidth {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.growWidth next))
    (regs : Fin R → ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs [] wt) (hW : 1 ≤ W) (hT : usedTapeLen R (W + 1) 0 ≤ T)
    (dh wh rem : ℕ) (hrem : (W + 2) * regColStride R * 2 + 4 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv (W + 1) regs [] wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (W * regColStride R + 2 * regColStride R + ((W + 2) * regColStride R - 1) + 2))
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have hC : 2 ≤ regColStride R := by unfold regColStride; omega
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := 0) hW
  have hU1 := usedTapeLen_eq_of_pos (R := R) (memLen := 0) (show 1 ≤ W + 1 by omega)
  have hM : memStartCell R W = 1 + (W + 1) * regColStride R := rfl
  have hM1 : memStartCell R (W + 1) = 1 + (W + 2) * regColStride R := rfl
  have hTpos : 1 ≤ T := by rw [hU1, hM1] at hT; omega
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have htr0 : compileWordInstr (R := R) prog.length pc (WordInstr.growWidth (R := R) next) 0
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩ := by
    unfold compileWordInstr compileGrowWidth; simp
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
    (by unfold wordStride; omega) (WordInstr.growWidth next) hins hk0
    ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩
    htr0.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hTpos)
  have hu0 : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt := by
    ext i; by_cases hi : i = ⟨0, hk0⟩
    · subst hi; rw [Function.update_self]
    · rw [Function.update_of_ne hi]
  rw [hu0] at hst0
  have hmulW : W * regColStride R + 2 * regColStride R + (W + 2) * regColStride R =
      (W + 2) * regColStride R * 2 := by ring
  have hwalkW := runVM_growWidth_walk prog hr dataBits M witBits wLen hpc hins regs wt hinv hW
    hT dh wh 0 r0 (Nat.zero_le _) (by rw [Nat.sub_zero]; omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hwalkW
  set r1 := r0 - W * regColStride R
  have hr1rem : 2 * regColStride R + (W + 2) * regColStride R + 2 ≤ r1 := by
    dsimp [r1]; omega
  obtain ⟨r2, hr2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 ≠ 0)
  have hkW : 1 + W * regColStride R < T + 1 := by
    rw [hU1, hM1, Nat.add_mul] at hT; omega
  have hmW : 1 + W * regColStride R < T := by
    rw [hU1, hM1, Nat.add_mul] at hT; omega
  have hreadW : wt ⟨1 + W * regColStride R, hkW⟩ = WorkSym.zero := by
    have hr := workTapeExtInv_read_reg hinv hW (row := W) (col := 0) (le_refl _) (by omega) hkW
    simpa [regBlockSym] using hr
  have htr1 : compileWordInstr (R := R) prog.length pc (WordInstr.growWidth (R := R) next) 1
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨1 + W * regColStride R, hkW⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (regColStride R + 2)⟩ := by
    unfold compileWordInstr compileGrowWidth; dsimp only
    rw [if_neg (by omega), if_pos rfl, hreadW, if_neg (by decide), if_pos rfl]
  have hst1 := runVM_subStep prog hr dataBits M witBits wLen r2 pc 1 dh wh
    (1 + W * regColStride R) wt hpc (by unfold wordStride; omega) (WordInstr.growWidth next)
    hins hkW
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (regColStride R + 2)⟩
    htr1.symm dh wh (1 + W * regColStride R + 1)
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hmW)
  set wt1 := Function.update wt ⟨1 + W * regColStride R, hkW⟩ WorkSym.one
  have hfill := runVM_growWidth_fill prog hr dataBits M witBits wLen hpc hins hTpos dh wh
    (regColStride R + 2) (regColStride R + 2) (3 * regColStride R) (3 * regColStride R + 1)
    (1 + W * regColStride R + 1) r2 (le_refl _) (by omega)
    (by unfold wordStride regColStride; omega)
    (by rw [hU1, hM1, Nat.add_mul] at hT; omega) (by omega)
    ?_ (by omega) wt1
  · rcases hfill with ⟨wt2, hwt2, heqFill⟩
    have hneEnd : 3 * regColStride R ≠ regColStride R + 2 := by omega
    rw [if_neg hneEnd] at heqFill
    set r3 := r2 - (3 * regColStride R - (regColStride R + 2) + 1)
    have hhead3 : 1 + W * regColStride R + 1 + (3 * regColStride R - (regColStride R + 2)) - 1 =
        1 + (W + 2) * regColStride R - 2 := by
      rw [Nat.add_mul]; omega
    have hinv2 : WordTapeInv (W + 1) regs [] wt2 := by
      refine ⟨by simpa using Nat.le_trans hT (Nat.le_succ _),
        fun r' => lt_of_lt_of_le (hinv.2.1 r') (Nat.pow_le_pow_right (by omega) (by omega)),
        fun _ h => by simp at h, ?_, fun h => absurd h (by omega), ?_,
        fun off _ _ hoff => by simp at hoff, ?_⟩
      · rw [hwt2 ⟨0, hk0⟩, if_neg (by simp)]
        dsimp only [wt1]
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
        exact workTapeExtInv_read_zero hinv
      · intro row col hk _ hrow hcol
        rw [hwt2 ⟨1 + row * regColStride R + col, hk⟩]
        by_cases hltW : row < W
        · have hnot : ¬ (1 + W * regColStride R + 1 ≤ 1 + row * regColStride R + col ∧
              1 + row * regColStride R + col ≤
                1 + W * regColStride R + 1 + (3 * regColStride R - (regColStride R + 2))) := by
            have : (row + 1) * regColStride R ≤ W * regColStride R :=
              Nat.mul_le_mul_right _ hltW
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          rw [if_neg hnot]
          have hneW : (⟨1 + row * regColStride R + col, hk⟩ : Fin (T + 1)) ≠
              ⟨1 + W * regColStride R, hkW⟩ := by
            intro h; have hv := Fin.mk.inj h
            have : (row + 1) * regColStride R ≤ W * regColStride R :=
              Nat.mul_le_mul_right _ hltW
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          dsimp only [wt1]
          rw [Function.update_of_ne hneW, workTapeExtInv_read_reg hinv hW (le_of_lt hltW) hcol hk]
          unfold regBlockSym
          by_cases c0 : col = 0
          · rw [dif_pos c0, dif_pos c0, if_pos hltW, if_pos (by omega)]
          · rw [dif_neg c0, dif_neg c0]
            by_cases cR : col ≤ R
            · rw [dif_pos cR, dif_pos cR, if_pos hltW, if_pos (by omega)]
            · rw [dif_neg cR, dif_neg cR]
              simp
        · have hgeW : W = row ∨ row = W + 1 := by omega
          rcases hgeW with hEq | hEq
          · subst row
            by_cases c0 : col = 0
            · subst c0
              have hnot : ¬ (1 + W * regColStride R + 1 ≤ 1 + W * regColStride R + 0 ∧
                  1 + W * regColStride R + 0 ≤
                    1 + W * regColStride R + 1 +
                      (3 * regColStride R - (regColStride R + 2))) := by
                omega
              rw [if_neg hnot]
              simp [wt1, Function.update_self, regBlockSym]
            · have hin : 1 + W * regColStride R + 1 ≤ 1 + W * regColStride R + col ∧
                  1 + W * regColStride R + col ≤
                    1 + W * regColStride R + 1 +
                      (3 * regColStride R - (regColStride R + 2)) := by
                omega
              rw [if_pos hin]
              unfold regBlockSym
              rw [dif_neg c0]
              by_cases cR : col ≤ R
              · rw [dif_pos cR, if_pos (by omega)]
                have hbit0 : (regs ⟨col - 1, by omega⟩).testBit W = false :=
                  Nat.testBit_lt_two_pow (hinv.2.1 ⟨col - 1, by omega⟩)
                simp [hbit0, boolToWorkSym]
              · rw [dif_neg cR]; simp
          · subst row
            have hin : 1 + W * regColStride R + 1 ≤ 1 + (W + 1) * regColStride R + col ∧
                1 + (W + 1) * regColStride R + col ≤
                  1 + W * regColStride R + 1 +
                    (3 * regColStride R - (regColStride R + 2)) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [if_pos hin]
            unfold regBlockSym
            by_cases c0 : col = 0
            · rw [dif_pos c0]; simp
            · rw [dif_neg c0]
              by_cases cR : col ≤ R <;> [rw [dif_pos cR]; rw [dif_neg cR]] <;> simp
      · intro k hkTail
        simp only [List.length_nil] at hkTail
        rw [hU1, hM1, Nat.add_mul, Nat.zero_mul, Nat.add_zero] at hkTail
        have hnot : ¬ (1 + W * regColStride R + 1 ≤ k.val ∧ k.val ≤
            1 + W * regColStride R + 1 + (3 * regColStride R - (regColStride R + 2))) := by
          omega
        have hneW : k ≠ ⟨1 + W * regColStride R, hkW⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [hwt2 k, if_neg hnot]
        dsimp only [wt1]
        rw [Function.update_of_ne hneW]
        apply workTapeExtInv_read_tail hinv
        simp only [List.length_nil]
        rw [hU, hM, Nat.add_mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        omega
    have hwalkL := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
      (sub := 3 * regColStride R + 1) hpc (by unfold wordStride regColStride; omega)
      (WordInstr.growWidth (R := R) next) hins regs [] none (fun _ _ => false) wt2 hinv2
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        wordTarget (wordStride R) prog.length next⟩
      ?_ dh wh (1 + (W + 2) * regColStride R - 2) r3
      (by simp only [List.length_nil]; rw [hU1, hM1]; omega) (by omega)
    · set r4 := r3 - (1 + (W + 2) * regColStride R - 2)
      obtain ⟨r5, hr5⟩ := Nat.exists_eq_succ_of_ne_zero (by dsimp [r4, r3]; omega : r4 ≠ 0)
      have htrEnd : compileWordInstr (R := R) prog.length pc (WordInstr.growWidth (R := R) next)
          (3 * regColStride R + 1) (readEndmarkedTape dataBits M dh)
          (readEndmarkedTape witBits wLen wh) (wt2 ⟨0, hk0⟩) =
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            wordTarget (wordStride R) prog.length next⟩ := by
        unfold compileWordInstr compileGrowWidth; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos rfl, workTapeExtInv_read_zero hinv2, if_pos rfl]
      have hstEnd := runVM_subStep prog hr dataBits M witBits wLen r5 pc
        (3 * regColStride R + 1) dh wh 0 wt2 hpc (by unfold wordStride regColStride; omega)
        (WordInstr.growWidth (R := R) next) hins hk0
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          wordTarget (wordStride R) prog.length next⟩
        htrEnd.symm dh wh 0 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
      have huEnd : Function.update wt2 ⟨0, hk0⟩ WorkSym.blank = wt2 := by
        ext i; by_cases hi : i = ⟨0, hk0⟩
        · subst hi; rw [Function.update_self, workTapeExtInv_read_zero hinv2]
        · rw [Function.update_of_ne hi]
      rw [huEnd] at hstEnd
      refine ⟨wt2, hinv2, ?_⟩
      dsimp only at hst0 hst1 hstEnd
      simp only [Nat.add_zero] at hst0
      rw [Nat.succ_eq_add_one] at hr2 hr5 ⊢
      rw [hst0, hwalkW, hr2, hst1, heqFill, hhead3, hwalkL, hr5, hstEnd]
      have hWC : 2 ≤ (W + 2) * regColStride R := by nlinarith
      congr 1; dsimp only [r4, r3, r1] at hr5 ⊢; omega
    · intro ds ws wks
      unfold compileWordInstr compileGrowWidth; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl]
      by_cases hw : wks = WorkSym.blank <;> simp [hw]
  · intro s hs1 hs2 ds ws wks
    unfold compileWordInstr compileGrowWidth; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases hs2C : s < 2 * regColStride R + 1
    · rw [if_pos hs2C]
      have hne3 : s ≠ 3 * regColStride R := by omega
      simp only [hne3, ↓reduceIte]
      by_cases hc : s - (regColStride R + 1) + 1 < regColStride R
      · rw [if_pos hc]
      · rw [if_neg hc]; congr 1; omega
    · rw [if_neg hs2C, if_pos (by omega)]
      by_cases hs3C : s = 3 * regColStride R
      · subst hs3C
        have hnc : ¬ (3 * regColStride R - (2 * regColStride R + 1) + 1 < regColStride R) := by
          omega
        simp [hnc]
      · simp only [hs3C, ↓reduceIte]
        rw [if_pos (by omega)]

/-! ## 3. Generic `compileRowPass` Simulation -/

/-- Row-wise state fold of `compileRowPass` from LSB (`0`) to row `k`. -/
def rowPassFold {R : ℕ} (r1 r2 : Fin R) (rowFn : Bool → Bool → Bool → Bool × Bool)
    (regs : Fin R → ℕ) (initC : Bool) : ℕ → Bool × ℕ
  | 0 => (initC, 0)
  | k + 1 =>
    let p := rowPassFold r1 r2 rowFn regs initC k
    let res := rowFn p.1 ((regs r1).testBit k) ((regs r2).testBit k)
    (res.1, setBitNat p.2 k res.2)

lemma rowPassFold_lt {R : ℕ} (r1 r2 : Fin R) (rowFn : Bool → Bool → Bool → Bool × Bool)
    (regs : Fin R → ℕ) (initC : Bool) (k : ℕ) :
    (rowPassFold r1 r2 rowFn regs initC k).2 < 2 ^ k := by
  induction k with
  | zero => simp [rowPassFold]
  | succ k ih =>
    unfold rowPassFold; dsimp only
    exact setBitNat_lt (lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.lt_succ_self k) _

private lemma wBoolIdx_le_one (b : Bool) : wBoolIdx b ≤ 1 := by
  cases b <;> decide

private lemma rowPass_st_decode (c b1 b2 : Bool) :
    decide ((wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2) / 4 % 2 = 1) = c ∧
      decide ((wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2) / 2 % 2 = 1) = b1 ∧
      decide ((wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2) % 2 = 1) = b2 := by
  cases c <;> cases b1 <;> cases b2 <;> decide

private lemma rowPass_st2_decode (c' outB : Bool) :
    decide ((wBoolIdx c' * 2 + wBoolIdx outB) / 2 % 2 = 1) = c' ∧
      decide ((wBoolIdx c' * 2 + wBoolIdx outB) % 2 = 1) = outB := by
  cases c' <;> cases outB <;> decide

private lemma rowPass_sr_lt {R : ℕ} (c b1 b2 : Bool) {col : ℕ} (hcol : col < regColStride R) :
    1 + (wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2) * regColStride R + col <
      1 + 8 * regColStride R := by
  have h1 := wBoolIdx_le_one c
  have h2 := wBoolIdx_le_one b1
  have h3 := wBoolIdx_le_one b2
  have hmul : (wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2 + 1) * regColStride R ≤
      8 * regColStride R := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private lemma runVM_rowPass_read {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (hpc : pc < prog.length) (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (initC : Bool) (r1 r2 dst : Fin R) (writeDst : Bool)
    (rowFn : Bool → Bool → Bool → Bool × Bool) (onDone : Bool → ℕ)
    (hsub : ∀ s, s < wordStride R → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileRowPass prog.length pc s wks initC r1 r2 dst writeDst rowFn onDone)
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh row : ℕ) (hrow : row < W)
    (c : Bool) (col : ℕ) (hc1 : 1 ≤ col) (hc2 : col ≤ R + 1)
    (b1 b2 : Bool) (rem : ℕ) (hrem : R + 1 - col ≤ rem) :
    let st := wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2
    let b1' := if col ≤ 1 + r1.val then (regs r1).testBit row else b1
    let b2' := if col ≤ 1 + r2.val then (regs r2).testBit row else b2
    let st' := wBoolIdx c * 4 + wBoolIdx b1' * 2 + wBoolIdx b2'
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + (1 + st * regColStride R + col), dh, wh,
        1 + row * regColStride R + col, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (R + 1 - col))
      ⟨pc * wordStride R + (1 + st' * regColStride R + (R + 1)), dh, wh,
        1 + row * regColStride R + (R + 1), wt⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  induction hd : (R + 1 - col) generalizing col b1 b2 rem with
  | zero =>
    have heq : col = R + 1 := by omega
    subst heq
    have h1 : ¬ (R + 1 ≤ 1 + r1.val) := by omega
    have h2 : ¬ (R + 1 ≤ 1 + r2.val) := by omega
    simp [h1, h2]
  | succ d' ih =>
    have hcolR : col ≤ R := by omega
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hltSR : 1 + (wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2) * regColStride R + col <
        1 + 8 * regColStride R := rowPass_sr_lt c b1 b2 (by omega)
    have hsubLt : 1 + (wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2) * regColStride R + col <
        wordStride R := by unfold wordStride regColStride at *; omega
    have hk : 1 + row * regColStride R + col < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := col) (le_of_lt hrow)
        (by omega)
      rw [hU] at hT; omega
    have hm : 1 + row * regColStride R + col < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := col) (le_of_lt hrow)
        (by omega)
      rw [hU] at hT; omega
    have hread : wt ⟨1 + row * regColStride R + col, hk⟩ =
        boolToWorkSym ((regs ⟨col - 1, by omega⟩).testBit row) := by
      have hr := workTapeExtInv_read_reg hinv hW (row := row) (col := col) (le_of_lt hrow)
        (by omega) hk
      simpa [regBlockSym, show col ≠ 0 by omega, hcolR, hrow] using hr
    have hbit : (wt ⟨1 + row * regColStride R + col, hk⟩ == WorkSym.one) =
        (regs ⟨col - 1, by omega⟩).testBit row := by
      rw [hread]; cases (regs ⟨col - 1, by omega⟩).testBit row <;> decide
    set st := wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2
    have hdiv : (st * regColStride R + col) / regColStride R = st := by
      rw [Nat.mul_comm st _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (st * regColStride R + col) % regColStride R = col := by
      rw [Nat.mul_comm st _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdec := rowPass_st_decode c b1 b2
    set b1n := if col = 1 + r1.val then (regs ⟨col - 1, by omega⟩).testBit row else b1
    set b2n := if col = 1 + r2.val then (regs ⟨col - 1, by omega⟩).testBit row else b2
    set stn := wBoolIdx c * 4 + wBoolIdx b1n * 2 + wBoolIdx b2n
    have htr : compileWordInstr prog.length pc ins (1 + st * regColStride R + col)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R + col, hk⟩) =
        ⟨wt ⟨1 + row * regColStride R + col, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (1 + stn * regColStride R + (col + 1))⟩ := by
      rw [hsub _ hsubLt]; unfold compileRowPass; dsimp only
      rw [if_neg (by omega), if_pos hltSR]
      simp only [show 1 + st * regColStride R + col - 1 = st * regColStride R + col by omega,
        hdiv, hmod, show col ≠ 0 by omega, ↓reduceIte, hcolR, hbit]
      dsimp only [st, b1n, b2n, stn]
      rw [hdec.1, hdec.2.1, hdec.2.2]
    have hst := runVM_subStep prog hr dataBits M witBits wLen rem' pc
      (1 + st * regColStride R + col) dh wh (1 + row * regColStride R + col) wt hpc hsubLt ins
      hins hk
      ⟨wt ⟨1 + row * regColStride R + col, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (1 + stn * regColStride R + (col + 1))⟩
      htr.symm dh wh (1 + row * regColStride R + (col + 1))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm)
    have hup : Function.update wt ⟨1 + row * regColStride R + col, hk⟩
        (wt ⟨1 + row * regColStride R + col, hk⟩) = wt := by
      ext i; by_cases hi : i = ⟨1 + row * regColStride R + col, hk⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hup] at hst
    have hb1eq : (if col + 1 ≤ 1 + r1.val then (regs r1).testBit row else b1n) =
        if col ≤ 1 + r1.val then (regs r1).testBit row else b1 := by
      by_cases hcol1 : col = 1 + r1.val
      · simp [b1n, hcol1]
      · have : (col + 1 ≤ 1 + r1.val) ↔ (col ≤ 1 + r1.val) := by omega
        simp [b1n, hcol1, this]
    have hb2eq : (if col + 1 ≤ 1 + r2.val then (regs r2).testBit row else b2n) =
        if col ≤ 1 + r2.val then (regs r2).testBit row else b2 := by
      by_cases hcol2 : col = 1 + r2.val
      · simp [b2n, hcol2]
      · have : (col + 1 ≤ 1 + r2.val) ↔ (col ≤ 1 + r2.val) := by omega
        simp [b2n, hcol2, this]
    have hih := ih (col + 1) (by omega) (by omega) b1n b2n rem' (by omega) (by omega)
    dsimp only [b1n, b2n] at hb1eq hb2eq
    dsimp only [st, b1n, b2n, stn] at hst hih ⊢
    rw [Nat.succ_eq_add_one, hst, hih, hb1eq, hb2eq]
    rw [show rem' + 1 - (d' + 1) = rem' - d' by omega]

private lemma runVM_rowPass_write_walk {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (hpc : pc < prog.length) (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (initC : Bool) (r1 r2 dst : Fin R) (writeDst : Bool)
    (rowFn : Bool → Bool → Bool → Bool × Bool) (onDone : Bool → ℕ)
    (hsub : ∀ s, s < wordStride R → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileRowPass prog.length pc s wks initC r1 r2 dst writeDst rowFn onDone)
    (hW : 1 ≤ W) (hT : usedTapeLen R W 0 ≤ T)
    (dh wh row : ℕ) (hrow : row < W) (wt : Fin (T + 1) → WorkSym)
    (c' outB : Bool) (startCol endCol rem : ℕ)
    (he1 : 1 ≤ endCol) (hle : endCol ≤ startCol) (hs2 : startCol ≤ R)
    (havoid : writeDst = true → (1 + dst.val ≤ endCol ∨ startCol < 1 + dst.val))
    (hrem : startCol - endCol ≤ rem) :
    let st := wBoolIdx c' * 2 + wBoolIdx outB
    let baseSL := 1 + 8 * regColStride R
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + (baseSL + st * regColStride R + startCol), dh, wh,
        1 + row * regColStride R + startCol, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (startCol - endCol))
      ⟨pc * wordStride R + (baseSL + st * regColStride R + endCol), dh, wh,
        1 + row * regColStride R + endCol, wt⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := 0) hW
  set st := wBoolIdx c' * 2 + wBoolIdx outB
  have hstLt : st ≤ 3 := by
    have h1 := wBoolIdx_le_one c'; have h2 := wBoolIdx_le_one outB; omega
  have hstMul : (st + 1) * regColStride R ≤ 4 * regColStride R :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hstMul
  have hwalk := runVM_walkLeft_seq prog hr dataBits M witBits wLen hpc ins hins
    (startCol - endCol) (fun i => 1 + 8 * regColStride R + st * regColStride R + (startCol - i))
    (fun i hi => by unfold wordStride regColStride at *; omega) ?_ dh wh
    (1 + row * regColStride R + startCol) rem (by omega)
    (by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := startCol) (le_of_lt hrow)
        (by omega)
      rw [hU] at hT; omega)
    hrem wt
  · simp only [Nat.sub_zero, Nat.sub_sub_self hle] at hwalk
    dsimp only
    rw [hwalk, show 1 + row * regColStride R + startCol - (startCol - endCol) =
      1 + row * regColStride R + endCol by omega]
  · intro i hi ds ws wks
    have hcol : endCol < startCol - i ∧ startCol - i ≤ R := by omega
    have hsubLt : 1 + 8 * regColStride R + st * regColStride R + (startCol - i) <
        wordStride R := by unfold wordStride regColStride at *; omega
    have hltAR : 1 + 8 * regColStride R + st * regColStride R + (startCol - i) <
        1 + 12 * regColStride R := by omega
    have hdiv : (st * regColStride R + (startCol - i)) / regColStride R = st := by
      rw [Nat.mul_comm st _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (st * regColStride R + (startCol - i)) % regColStride R = startCol - i := by
      rw [Nat.mul_comm st _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hnw : ¬ (writeDst ∧ startCol - i = 1 + dst.val) := by
      intro ⟨hw, heq⟩; rcases havoid hw with h1 | h2 <;> omega
    rw [hsub _ hsubLt]; unfold compileRowPass; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos hltAR]
    simp only [show 1 + 8 * regColStride R + st * regColStride R + (startCol - i) -
      (1 + 8 * regColStride R) = st * regColStride R + (startCol - i) by omega,
      hdiv, hmod, hnw, ↓reduceIte, show startCol - i ≠ 0 by omega, Nat.sub_sub]

private lemma runVM_rowPass_row {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (hpc : pc < prog.length) (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (initC : Bool) (r1 r2 dst : Fin R) (writeDst : Bool)
    (rowFn : Bool → Bool → Bool → Bool × Bool) (onDone : Bool → ℕ)
    (hsub : ∀ s, s < wordStride R → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileRowPass prog.length pc s wks initC r1 r2 dst writeDst rowFn onDone)
    (regs0 : Fin R → ℕ) (mem : List ℕ) (hW : 1 ≤ W)
    (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh row : ℕ) (hrow : row < W) (c : Bool) (outVal : ℕ) (hout : outVal < 2 ^ row)
    (regs : Fin R → ℕ)
    (hregs : regs = if writeDst then Function.update regs0 dst (blendBits row outVal (regs0 dst))
      else regs0)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeInv W regs mem wt)
    (hregs0 : ∀ r', regs0 r' < 2 ^ W)
    (rem : ℕ) (hrem : 3 * regColStride R - 2 ≤ rem) :
    let res := rowFn c ((regs0 r1).testBit row) ((regs0 r2).testBit row)
    let outVal' := setBitNat outVal row res.2
    let regs' := if writeDst then
      Function.update regs0 dst (blendBits (row + 1) outVal' (regs0 dst)) else regs0
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W regs' mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (1 + (wBoolIdx c * 4) * regColStride R), dh, wh,
          1 + row * regColStride R, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - (3 * regColStride R - 2))
        ⟨pc * wordStride R + (1 + (wBoolIdx res.1 * 4) * regColStride R), dh, wh,
          1 + (row + 1) * regColStride R, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hT0 : usedTapeLen R W 0 ≤ T := by
    have hU0 := usedTapeLen_eq_of_pos (R := R) (memLen := 0) hW
    rw [hU0]; rw [hU] at hT; omega
  have hR1 : 1 ≤ R := dst.pos
  have hRpos : 1 ≤ R + 1 := by omega
  obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hk0 : 1 + row * regColStride R < T + 1 := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0) (le_of_lt hrow)
      (by omega)
    rw [hU] at hT; omega
  have hm0 : 1 + row * regColStride R < T := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0) (le_of_lt hrow)
      (by omega)
    rw [hU] at hT; omega
  have hread0 : wt ⟨1 + row * regColStride R, hk0⟩ = WorkSym.one := by
    have hr := workTapeExtInv_read_reg hinv hW (row := row) (col := 0) (le_of_lt hrow)
      (by omega) hk0
    simpa [regBlockSym, hrow] using hr
  have hst0Lt : 1 + (wBoolIdx c * 4) * regColStride R < 1 + 8 * regColStride R := by
    have := wBoolIdx_le_one c
    have hm : (wBoolIdx c * 4 + 1) * regColStride R ≤ 8 * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have hsub0Lt : 1 + (wBoolIdx c * 4) * regColStride R < wordStride R := by
    unfold wordStride regColStride at *; omega
  have hdiv0 : ((wBoolIdx c * 4) * regColStride R) / regColStride R = wBoolIdx c * 4 :=
    Nat.mul_div_cancel _ (by omega)
  have hmod0 : ((wBoolIdx c * 4) * regColStride R) % regColStride R = 0 :=
    Nat.mul_mod_left _ _
  have htr0 : compileWordInstr prog.length pc ins (1 + (wBoolIdx c * 4) * regColStride R)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨1 + row * regColStride R, hk0⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (1 + (wBoolIdx c * 4) * regColStride R + 1)⟩ := by
    rw [hsub _ hsub0Lt]; unfold compileRowPass; dsimp only
    rw [if_neg (by omega), if_pos hst0Lt]
    simp only [show 1 + (wBoolIdx c * 4) * regColStride R - 1 = (wBoolIdx c * 4) * regColStride R
      by omega, hdiv0, hmod0, ↓reduceIte, hread0, show WorkSym.one ≠ WorkSym.zero by decide]
    cases c <;> rfl
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen rem' pc
    (1 + (wBoolIdx c * 4) * regColStride R) dh wh (1 + row * regColStride R) wt hpc hsub0Lt ins
    hins hk0
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (1 + (wBoolIdx c * 4) * regColStride R + 1)⟩
    htr0.symm dh wh (1 + row * regColStride R + 1)
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have hu0 : Function.update wt ⟨1 + row * regColStride R, hk0⟩ WorkSym.one = wt := by
    ext i; by_cases hi : i = ⟨1 + row * regColStride R, hk0⟩
    · subst hi; rw [Function.update_self, hread0]
    · rw [Function.update_of_ne hi]
  rw [hu0] at hst0
  have hread := runVM_rowPass_read prog hr dataBits M witBits wLen hpc ins hins initC r1 r2 dst
    writeDst rowFn onDone hsub regs mem wt hinv hW hT dh wh row hrow c 1 (le_refl 1) hRpos
    false false rem' (by omega)
  simp only [show wBoolIdx false = 0 by rfl, Nat.zero_mul, Nat.add_zero] at hread
  have hregs1Bit : (regs r1).testBit row = (regs0 r1).testBit row := by
    rw [hregs]; split_ifs
    · by_cases hdr1 : r1 = dst
      · subst hdr1; simp [Function.update_self, blendBits_testBit]
      · simp [Function.update_of_ne hdr1]
    · rfl
  have hregs2Bit : (regs r2).testBit row = (regs0 r2).testBit row := by
    rw [hregs]; split_ifs
    · by_cases hdr2 : r2 = dst
      · subst hdr2; simp [Function.update_self, blendBits_testBit]
      · simp [Function.update_of_ne hdr2]
    · rfl
  simp only [show 1 ≤ 1 + r1.val by omega, show 1 ≤ 1 + r2.val by omega, ↓reduceIte,
    hregs1Bit, hregs2Bit] at hread
  set b1 := (regs0 r1).testBit row
  set b2 := (regs0 r2).testBit row
  set st1 := wBoolIdx c * 4 + wBoolIdx b1 * 2 + wBoolIdx b2
  set rem1 := rem' - (R + 1 - 1)
  have hrem1 : 2 * regColStride R - 3 ≤ rem1 := by dsimp [rem1]; omega
  obtain ⟨rem2, hrem2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 ≠ 0)
  have hst1Lt : 1 + st1 * regColStride R + (R + 1) < 1 + 8 * regColStride R :=
    rowPass_sr_lt c b1 b2 (by omega)
  have hsub1Lt : 1 + st1 * regColStride R + (R + 1) < wordStride R := by
    unfold wordStride regColStride at *; omega
  have hkR1 : 1 + row * regColStride R + (R + 1) < T + 1 := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1) (le_of_lt hrow)
      (by omega)
    rw [hU] at hT; omega
  have hposR1 : 0 < 1 + row * regColStride R + (R + 1) := by omega
  have hdiv1 : (st1 * regColStride R + (R + 1)) / regColStride R = st1 := by
    rw [Nat.mul_comm st1 _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod1 : (st1 * regColStride R + (R + 1)) % regColStride R = R + 1 := by
    rw [Nat.mul_comm st1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdec1 := rowPass_st_decode c b1 b2
  set res := rowFn c b1 b2
  set st2 := wBoolIdx res.1 * 2 + wBoolIdx res.2
  have htr1 : compileWordInstr prog.length pc ins (1 + st1 * regColStride R + (R + 1))
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩) =
      ⟨wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + R)⟩ := by
    rw [hsub _ hsub1Lt]; unfold compileRowPass; dsimp only
    rw [if_neg (by omega), if_pos hst1Lt]
    simp only [show 1 + st1 * regColStride R + (R + 1) - 1 = st1 * regColStride R + (R + 1)
      by omega, hdiv1, hmod1, show R + 1 ≠ 0 by omega, ↓reduceIte,
      show ¬ (R + 1 ≤ R) by omega]
    dsimp only [st1]; rw [hdec1.1, hdec1.2.1, hdec1.2.2]
    rfl
  have hst1Step := runVM_subStep prog hr dataBits M witBits wLen rem2 pc
    (1 + st1 * regColStride R + (R + 1)) dh wh (1 + row * regColStride R + (R + 1)) wt hpc
    hsub1Lt ins hins hkR1
    ⟨wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
      pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + R)⟩
    htr1.symm dh wh (1 + row * regColStride R + R)
    (stepHead_stay _ _) (stepHead_stay _ _)
    (by rw [stepHead_left hposR1, ← Nat.add_assoc, Nat.add_sub_cancel])
  have hu1 : Function.update wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩
      (wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩) = wt := by
    ext i; by_cases hi : i = ⟨1 + row * regColStride R + (R + 1), hkR1⟩
    · subst hi; rw [Function.update_self]
    · rw [Function.update_of_ne hi]
  rw [hu1] at hst1Step
  have hAR : ∀ (remA : ℕ) (wtA : Fin (T + 1) → WorkSym), regColStride R - 1 ≤ remA →
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen remA
        ⟨pc * wordStride R + (1 + 12 * regColStride R + wBoolIdx res.1 * regColStride R + 1),
          dh, wh, 1 + row * regColStride R + 1, wtA⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (remA - (regColStride R - 1))
        ⟨pc * wordStride R + (1 + (wBoolIdx res.1 * 4) * regColStride R), dh, wh,
          1 + (row + 1) * regColStride R, wtA⟩ := by
    intro remA wtA hremA
    have hmA : (wBoolIdx res.1 * 4 + 1) * regColStride R ≤ 5 * regColStride R :=
      Nat.mul_le_mul_right _ (by have := wBoolIdx_le_one res.1; omega)
    rw [Nat.add_mul, Nat.one_mul] at hmA
    have hmA1 : (wBoolIdx res.1 + 1) * regColStride R ≤ 2 * regColStride R :=
      Nat.mul_le_mul_right _ (by have := wBoolIdx_le_one res.1; omega)
    rw [Nat.add_mul, Nat.one_mul] at hmA1
    have hwA := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins
      (regColStride R - 1)
      (fun i => if i < regColStride R - 1 then
        1 + 12 * regColStride R + wBoolIdx res.1 * regColStride R + (1 + i)
      else 1 + (wBoolIdx res.1 * 4) * regColStride R)
      (fun i _ => by unfold wordStride regColStride at *; split_ifs; omega) ?_ dh wh
      (1 + row * regColStride R + 1) remA ?_ hremA wtA
    · simp only [if_pos (by omega : 0 < regColStride R - 1),
        if_neg (by omega : ¬ (regColStride R - 1 < regColStride R - 1)), Nat.add_zero] at hwA
      rw [show 1 + row * regColStride R + 1 + (regColStride R - 1) =
        1 + (row + 1) * regColStride R by rw [Nat.add_mul, Nat.one_mul]; omega] at hwA
      exact hwA
    · intro i hi ds ws wks
      have h1 : wBoolIdx res.1 ≤ 1 := wBoolIdx_le_one res.1
      have hsLt : 1 + 12 * regColStride R + wBoolIdx res.1 * regColStride R + (1 + i) <
          wordStride R := by unfold wordStride regColStride at *; omega
      have hltRL : 1 + 12 * regColStride R + wBoolIdx res.1 * regColStride R + (1 + i) <
          1 + 14 * regColStride R := by
        have hm : (wBoolIdx res.1 + 1) * regColStride R ≤ 2 * regColStride R :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
      have hdivA : (wBoolIdx res.1 * regColStride R + (1 + i)) / regColStride R =
          wBoolIdx res.1 := by
        rw [Nat.mul_comm _ (regColStride R), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmodA : (wBoolIdx res.1 * regColStride R + (1 + i)) % regColStride R = 1 + i := by
        rw [Nat.mul_comm _ (regColStride R), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos hi, hsub _ hsLt]; unfold compileRowPass; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hltRL]
      simp only [show 1 + 12 * regColStride R + wBoolIdx res.1 * regColStride R + (1 + i) -
        (1 + 12 * regColStride R) = wBoolIdx res.1 * regColStride R + (1 + i) by omega,
        hdivA, hmodA]
      by_cases hlast : i + 1 < regColStride R - 1
      · rw [if_pos (by omega), if_pos hlast]; congr 1
      · rw [if_neg (by omega), if_neg hlast]
    · have h1 := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := 0)
        (by omega) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  have hcol0Step : ∀ (rem0 : ℕ) (wt0 : Fin (T + 1) → WorkSym) {regs0' : Fin R → ℕ}
      (_ : WordTapeInv (R := R) W regs0' mem wt0), 1 ≤ rem0 →
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem0
        ⟨pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + 0), dh, wh,
          1 + row * regColStride R + 0, wt0⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem0 - 1)
        ⟨pc * wordStride R + (1 + 12 * regColStride R + wBoolIdx res.1 * regColStride R + 1),
          dh, wh, 1 + row * regColStride R + 1, wt0⟩ := by
    intro rem0 wt0 _ _ hr0
    obtain ⟨r0', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem0 ≠ 0)
    have hst2Lt : st2 ≤ 3 := by
      have := wBoolIdx_le_one res.1; have := wBoolIdx_le_one res.2; omega
    have hm : (st2 + 1) * regColStride R ≤ 4 * regColStride R := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    have hsLt : 1 + 8 * regColStride R + st2 * regColStride R + 0 < wordStride R := by
      unfold wordStride regColStride at *; omega
    have hltAR : 1 + 8 * regColStride R + st2 * regColStride R + 0 < 1 + 12 * regColStride R := by
      omega
    have hkC0 : 1 + row * regColStride R + 0 < T + 1 := by simpa using hk0
    have hmC0 : 1 + row * regColStride R + 0 < T := by simpa using hm0
    have hdiv2 : (st2 * regColStride R + 0) / regColStride R = st2 := by
      rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega)]
    have hmod2 : (st2 * regColStride R + 0) % regColStride R = 0 := by
      rw [Nat.add_zero, Nat.mul_mod_left]
    have hdec2 := rowPass_st2_decode res.1 res.2
    have htrC0 : compileWordInstr prog.length pc ins
        (1 + 8 * regColStride R + st2 * regColStride R + 0)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt0 ⟨1 + row * regColStride R + 0, hkC0⟩) =
        ⟨wt0 ⟨1 + row * regColStride R + 0, hkC0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (1 + 12 * regColStride R + wBoolIdx res.1 * regColStride R + 1)⟩ := by
      rw [hsub _ hsLt]; unfold compileRowPass; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos hltAR]
      simp only [show 1 + 8 * regColStride R + st2 * regColStride R + 0 -
        (1 + 8 * regColStride R) = st2 * regColStride R + 0 by omega,
        hdiv2, hmod2, ↓reduceIte, show ¬ (writeDst ∧ 0 = 1 + dst.val) by omega]
      dsimp only [st2]; rw [hdec2.1]
    have hstC0 := runVM_subStep prog hr dataBits M witBits wLen r0' pc
      (1 + 8 * regColStride R + st2 * regColStride R + 0) dh wh
      (1 + row * regColStride R + 0) wt0 hpc hsLt ins hins hkC0
      ⟨wt0 ⟨1 + row * regColStride R + 0, hkC0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (1 + 12 * regColStride R + wBoolIdx res.1 * regColStride R + 1)⟩
      htrC0.symm dh wh (1 + row * regColStride R + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hmC0)
    have huC0 : Function.update wt0 ⟨1 + row * regColStride R + 0, hkC0⟩
        (wt0 ⟨1 + row * regColStride R + 0, hkC0⟩) = wt0 := by
      ext i; by_cases hi : i = ⟨1 + row * regColStride R + 0, hkC0⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [huC0] at hstC0
    dsimp only at hstC0
    rw [Nat.succ_eq_add_one, hstC0]; rfl
  by_cases hwd : writeDst
  · subst hwd
    have hw1 := runVM_rowPass_write_walk prog hr dataBits M witBits wLen hpc ins hins initC r1 r2
      dst true rowFn onDone hsub hW hT0 dh wh row hrow wt res.1 res.2 R (1 + dst.val) rem2
      (by omega) (by omega) (le_refl R) (fun _ => Or.inl (le_refl _)) (by omega)
    set rem3 := rem2 - (R - (1 + dst.val))
    have hrem3 : 2 + dst.val + (regColStride R - 1) ≤ rem3 := by dsimp [rem3, rem1] at *; omega
    obtain ⟨rem4, hrem4⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem3 ≠ 0)
    have hst2Lt : st2 ≤ 3 := by
      have := wBoolIdx_le_one res.1; have := wBoolIdx_le_one res.2; omega
    have hm : (st2 + 1) * regColStride R ≤ 4 * regColStride R := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    have hsLt : 1 + 8 * regColStride R + st2 * regColStride R + (1 + dst.val) < wordStride R := by
      unfold wordStride regColStride at *; omega
    have hltAR : 1 + 8 * regColStride R + st2 * regColStride R + (1 + dst.val) <
        1 + 12 * regColStride R := by omega
    have hkD : 1 + row * regColStride R + (1 + dst.val) < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1 + dst.val)
        (le_of_lt hrow) (by omega)
      rw [hU] at hT; omega
    have hposD : 0 < 1 + row * regColStride R + (1 + dst.val) := by omega
    have hdivD : (st2 * regColStride R + (1 + dst.val)) / regColStride R = st2 := by
      rw [Nat.mul_comm st2 _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmodD : (st2 * regColStride R + (1 + dst.val)) % regColStride R = 1 + dst.val := by
      rw [Nat.mul_comm st2 _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdecD := rowPass_st2_decode res.1 res.2
    have htrD : compileWordInstr prog.length pc ins
        (1 + 8 * regColStride R + st2 * regColStride R + (1 + dst.val))
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R + (1 + dst.val), hkD⟩) =
        ⟨boolToWorkSym res.2, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + dst.val)⟩ := by
      rw [hsub _ hsLt]; unfold compileRowPass; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos hltAR]
      simp only [show 1 + 8 * regColStride R + st2 * regColStride R + (1 + dst.val) -
        (1 + 8 * regColStride R) = st2 * regColStride R + (1 + dst.val) by omega,
        hdivD, hmodD, ↓reduceIte, show 1 + dst.val ≠ 0 by omega,
        show 1 + dst.val - 1 = dst.val by omega, true_and]
      dsimp only [st2]; rw [hdecD.2]
    have hstD := runVM_subStep prog hr dataBits M witBits wLen rem4 pc
      (1 + 8 * regColStride R + st2 * regColStride R + (1 + dst.val)) dh wh
      (1 + row * regColStride R + (1 + dst.val)) wt hpc hsLt ins hins hkD
      ⟨boolToWorkSym res.2, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + dst.val)⟩
      htrD.symm dh wh (1 + row * regColStride R + dst.val)
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by
        rw [stepHead_left hposD, Nat.add_sub_assoc (by omega : 1 ≤ 1 + dst.val),
          Nat.add_comm 1 dst.val, Nat.add_sub_cancel])
    set wt1 := Function.update wt ⟨1 + row * regColStride R + (1 + dst.val), hkD⟩
      (boolToWorkSym res.2)
    set outVal' := setBitNat outVal row res.2
    have hinv1 : WordTapeInv W
        (Function.update regs0 dst (blendBits (row + 1) outVal' (regs0 dst))) mem wt1 := by
      apply workTapeExtInv_update_reg_cell hinv hW hrow dst res.2 hkD
      · intro r'
        by_cases hr' : r' = dst
        · subst hr'; rw [Function.update_self]
          exact blendBits_lt (by omega)
            (lt_of_lt_of_le (setBitNat_lt
                (lt_of_lt_of_le hout (Nat.pow_le_pow_right (by omega) (Nat.le_succ row)))
                (Nat.lt_succ_self row) res.2)
              (Nat.pow_le_pow_right (by omega) hrow)) (hregs0 _)
        · rw [Function.update_of_ne hr']; exact hregs0 _
      · intro r' rw hrw
        by_cases hr' : r' = dst
        · subst hr'; rw [Function.update_self, blendBits_testBit, hregs, if_pos rfl]
          by_cases hrwEq : rw = row
          · subst hrwEq; rw [if_pos (by omega), setBitNat_testBit]; simp
          · by_cases hltR : rw < row
            · rw [if_pos (by omega), setBitNat_testBit, if_neg hrwEq, Function.update_self,
                blendBits_testBit, if_pos hltR]
              simp [hrwEq]
            · rw [if_neg (by omega), Function.update_self, blendBits_testBit, if_neg hltR]
              simp [hrwEq]
        · rw [Function.update_of_ne hr', hregs, if_pos rfl, Function.update_of_ne hr']
          simp [hr']
    refine ⟨wt1, hinv1, ?_⟩
    dsimp only at hst0 hst1Step hstD
    rw [Nat.succ_eq_add_one] at hrem hrem2 hrem4 ⊢
    by_cases hdst0 : dst.val = 0
    · rw [hst0, hread, hrem2, hst1Step, hw1, hrem4, hstD, hdst0]
      dsimp only [rem1, rem3] at hrem2 hrem4
      rw [hdst0] at hrem4
      have hstep0 := hcol0Step rem4 wt1 hinv1 (by omega)
      have har := hAR (rem4 - 1) wt1 (by omega)
      rw [hstep0, har]
      congr 1; omega
    · have h1le : 1 ≤ dst.val := Nat.pos_of_ne_zero hdst0
      have hw2 := runVM_rowPass_write_walk prog hr dataBits M witBits wLen hpc ins hins initC r1 r2
        dst true rowFn onDone hsub hW hT0 dh wh row hrow wt1 res.1 res.2 dst.val 1 rem4
        (le_refl 1) h1le (by omega) (fun _ => Or.inr (by omega))
        (by dsimp only [rem1, rem3] at hrem2 hrem4; omega)
      have h1Step : runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (rem4 - (dst.val - 1))
          ⟨pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + 1), dh, wh,
            1 + row * regColStride R + 1, wt1⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (rem4 - (dst.val - 1) - 1)
          ⟨pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + 0), dh, wh,
            1 + row * regColStride R + 0, wt1⟩ := by
        obtain ⟨rx, hrx⟩ := Nat.exists_eq_succ_of_ne_zero
          (by dsimp only [rem1, rem3] at hrem2 hrem4; omega : rem4 - (dst.val - 1) ≠ 0)
        have hk1 : 1 + row * regColStride R + 1 < T + 1 := by
          have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1) (le_of_lt hrow)
            (by omega)
          rw [hU] at hT; omega
        have hpos1 : 0 < 1 + row * regColStride R + 1 := by omega
        have hsLt1 : 1 + 8 * regColStride R + st2 * regColStride R + 1 < wordStride R := by
          unfold wordStride regColStride at *; omega
        have hltAR1 : 1 + 8 * regColStride R + st2 * regColStride R + 1 <
            1 + 12 * regColStride R := by omega
        have hdiv1' : (st2 * regColStride R + 1) / regColStride R = st2 := by
          rw [Nat.mul_comm st2 _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
            Nat.add_zero]
        have hmod1' : (st2 * regColStride R + 1) % regColStride R = 1 := by
          rw [Nat.mul_comm st2 _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have htr1' : compileWordInstr prog.length pc ins
            (1 + 8 * regColStride R + st2 * regColStride R + 1)
            (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
            (wt1 ⟨1 + row * regColStride R + 1, hk1⟩) =
            ⟨wt1 ⟨1 + row * regColStride R + 1, hk1⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
              pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + 0)⟩ := by
          rw [hsub _ hsLt1]; unfold compileRowPass; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_pos hltAR1]
          simp only [show 1 + 8 * regColStride R + st2 * regColStride R + 1 -
            (1 + 8 * regColStride R) = st2 * regColStride R + 1 by omega,
            hdiv1', hmod1', show ¬ (1 = 1 + dst.val) by omega]
          rfl
        have hst1' := runVM_subStep prog hr dataBits M witBits wLen rx pc
          (1 + 8 * regColStride R + st2 * regColStride R + 1) dh wh
          (1 + row * regColStride R + 1) wt1 hpc hsLt1 ins hins hk1
          ⟨wt1 ⟨1 + row * regColStride R + 1, hk1⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + 0)⟩
          htr1'.symm dh wh (1 + row * regColStride R + 0)
          (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_left hpos1]; congr 1)
        have hu1' : Function.update wt1 ⟨1 + row * regColStride R + 1, hk1⟩
            (wt1 ⟨1 + row * regColStride R + 1, hk1⟩) = wt1 := by
          ext i; by_cases hi : i = ⟨1 + row * regColStride R + 1, hk1⟩
          · subst hi; rw [Function.update_self]
          · rw [Function.update_of_ne hi]
        rw [hu1'] at hst1'
        dsimp only at hst1'
        rw [Nat.succ_eq_add_one] at hrx
        rw [hrx, hst1']; rfl
      have hstep0' := hcol0Step (rem4 - (dst.val - 1) - 1) wt1 hinv1
        (by dsimp only [rem1, rem3] at hrem2 hrem4; omega)
      have har' := hAR (rem4 - (dst.val - 1) - 1 - 1) wt1
        (by dsimp only [rem1, rem3] at hrem2 hrem4; omega)
      rw [hst0, hread, hrem2, hst1Step, hw1, hrem4, hstD, hw2, h1Step, hstep0', har']
      dsimp only [rem1, rem3] at hrem2 hrem4
      congr 1; omega
  · have hwf : writeDst = false := Bool.eq_false_iff.mpr hwd
    subst hwf
    have hregsEq : regs = regs0 := by rw [hregs]; simp
    subst hregsEq
    have hw := runVM_rowPass_write_walk prog hr dataBits M witBits wLen hpc ins hins initC r1 r2
      dst false rowFn onDone hsub hW hT0 dh wh row hrow wt res.1 res.2 R 1 rem2
      (le_refl 1) (by omega) (le_refl R) (fun h => absurd h Bool.false_ne_true)
      (by dsimp only [rem1] at hrem2; omega)
    have h1Step : runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem2 - (R - 1))
        ⟨pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + 1), dh, wh,
          1 + row * regColStride R + 1, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem2 - (R - 1) - 1)
        ⟨pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + 0), dh, wh,
          1 + row * regColStride R + 0, wt⟩ := by
      obtain ⟨rx, hrx⟩ := Nat.exists_eq_succ_of_ne_zero
        (by dsimp [rem1] at *; omega : rem2 - (R - 1) ≠ 0)
      have hk1 : 1 + row * regColStride R + 1 < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1) (le_of_lt hrow)
          (by omega)
        rw [hU] at hT; omega
      have hpos1 : 0 < 1 + row * regColStride R + 1 := by omega
      have hst2Lt : st2 ≤ 3 := by
        have := wBoolIdx_le_one res.1; have := wBoolIdx_le_one res.2; omega
      have hm : (st2 + 1) * regColStride R ≤ 4 * regColStride R :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      have hsLt1 : 1 + 8 * regColStride R + st2 * regColStride R + 1 < wordStride R := by
        unfold wordStride regColStride at *; omega
      have hltAR : 1 + 8 * regColStride R + st2 * regColStride R + 1 <
          1 + 12 * regColStride R := by omega
      have hdiv1' : (st2 * regColStride R + 1) / regColStride R = st2 := by
        rw [Nat.mul_comm st2 _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
          Nat.add_zero]
      have hmod1' : (st2 * regColStride R + 1) % regColStride R = 1 := by
        rw [Nat.mul_comm st2 _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdecD := rowPass_st2_decode res.1 res.2
      have htr1' : compileWordInstr prog.length pc ins
          (1 + 8 * regColStride R + st2 * regColStride R + 1)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt ⟨1 + row * regColStride R + 1, hk1⟩) =
          ⟨wt ⟨1 + row * regColStride R + 1, hk1⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + 0)⟩ := by
        rw [hsub _ hsLt1]; unfold compileRowPass; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos hltAR]
        simp only [show 1 + 8 * regColStride R + st2 * regColStride R + 1 -
          (1 + 8 * regColStride R) = st2 * regColStride R + 1 by omega, hdiv1', hmod1']
        rfl
      have hst1' := runVM_subStep prog hr dataBits M witBits wLen rx pc
        (1 + 8 * regColStride R + st2 * regColStride R + 1) dh wh
        (1 + row * regColStride R + 1) wt hpc hsLt1 ins hins hk1
        ⟨wt ⟨1 + row * regColStride R + 1, hk1⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + (1 + 8 * regColStride R + st2 * regColStride R + 0)⟩
        htr1'.symm dh wh (1 + row * regColStride R + 0)
        (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_left hpos1]; congr 1)
      have hu1' : Function.update wt ⟨1 + row * regColStride R + 1, hk1⟩
          (wt ⟨1 + row * regColStride R + 1, hk1⟩) = wt := by
        ext i; by_cases hi : i = ⟨1 + row * regColStride R + 1, hk1⟩
        · subst hi; rw [Function.update_self]
        · rw [Function.update_of_ne hi]
      rw [hu1'] at hst1'
      dsimp only at hst1'
      rw [Nat.succ_eq_add_one] at hrx
      rw [hrx, hst1']; rfl
    have hstep0 := hcol0Step (rem2 - (R - 1) - 1) wt hinv (by omega)
    have har := hAR (rem2 - (R - 1) - 1 - 1) wt (by omega)
    refine ⟨wt, hinv, ?_⟩
    dsimp only at hst0 hst1Step
    rw [Nat.succ_eq_add_one] at hrem hrem2 ⊢
    rw [hst0, hread, hrem2, hst1Step, hw, h1Step, hstep0, har]
    dsimp only [rem1] at hrem2
    congr 1; omega

theorem runVM_rowPass {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (hpc : pc < prog.length) (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (initC : Bool) (r1 r2 dst : Fin R) (writeDst : Bool)
    (rowFn : Bool → Bool → Bool → Bool × Bool) (onDone : Bool → ℕ)
    (hsub : ∀ s, s < wordStride R → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileRowPass prog.length pc s wks initC r1 r2 dst writeDst rowFn onDone)
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : W * (4 * regColStride R - 2) + 3 ≤ rem) :
    let fold := rowPassFold r1 r2 rowFn regs initC W
    let regs' := if writeDst then Function.update regs dst fold.2 else regs
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeInv W regs' mem wt' ∧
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
        ⟨wordTarget (wordStride R) prog.length (onDone fold.1), dh, wh, 0, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by
    have := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := 0) (Nat.zero_le W) (by omega)
    rw [hU] at hT; omega
  have htr0 : compileWordInstr prog.length pc ins 0 (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (1 + (wBoolIdx initC * 4) * regColStride R)⟩ := by
    rw [hsub 0 (by unfold wordStride; omega)]; unfold compileRowPass; simp
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc
    (by unfold wordStride; omega) ins hins hk0
    ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (1 + (wBoolIdx initC * 4) * regColStride R)⟩
    htr0.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have hu0 : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt := by
    ext i; by_cases hi : i = ⟨0, hk0⟩
    · subst hi; rw [Function.update_self]
    · rw [Function.update_of_ne hi]
  rw [hu0] at hst0
  have hloop : ∀ (row remL : ℕ), row ≤ W → (W - row) * (3 * regColStride R - 2) +
      (W * regColStride R + 2) ≤ remL →
      ∀ (wtL : Fin (T + 1) → WorkSym),
      WordTapeInv W (if writeDst then Function.update regs dst
        (blendBits row (rowPassFold r1 r2 rowFn regs initC row).2 (regs dst)) else regs)
        mem wtL →
      ∃ (wt' : Fin (T + 1) → WorkSym),
        WordTapeInv W (if writeDst then Function.update regs dst
          (rowPassFold r1 r2 rowFn regs initC W).2 else regs) mem wt' ∧
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen remL
          ⟨pc * wordStride R + (1 + (wBoolIdx (rowPassFold r1 r2 rowFn regs initC row).1 * 4) *
            regColStride R), dh, wh, 1 + row * regColStride R, wtL⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen
          (remL - ((W - row) * (3 * regColStride R - 2) + (W * regColStride R + 2)))
          ⟨wordTarget (wordStride R) prog.length
            (onDone (rowPassFold r1 r2 rowFn regs initC W).1), dh, wh, 0, wt'⟩ := by
    intro row
    induction hd : (W - row) generalizing row with
    | zero =>
      intro remL hrow hremL wtL hinvL
      have heq : row = W := by omega
      subst row
      have hfull : (if writeDst then Function.update regs dst
          (blendBits W (rowPassFold r1 r2 rowFn regs initC W).2 (regs dst)) else regs) =
          if writeDst then Function.update regs dst (rowPassFold r1 r2 rowFn regs initC W).2
          else regs := by
        split_ifs
        · rw [blendBits_full (rowPassFold_lt r1 r2 rowFn regs initC W) (hinv.2.1 dst)]
        · rfl
      rw [hfull] at hinvL
      obtain ⟨rA, hrA⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remL ≠ 0)
      set cW := (rowPassFold r1 r2 rowFn regs initC W).1
      have hstLt : 1 + (wBoolIdx cW * 4) * regColStride R < 1 + 8 * regColStride R := by
        have := wBoolIdx_le_one cW
        have hm : (wBoolIdx cW * 4 + 1) * regColStride R ≤ 8 * regColStride R :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
      have hsLt : 1 + (wBoolIdx cW * 4) * regColStride R < wordStride R := by
        unfold wordStride regColStride at *; omega
      have hkW : 1 + W * regColStride R < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := W) (col := 0) (le_refl W)
          (by omega)
        rw [hU] at hT; omega
      have hposW : 0 < 1 + W * regColStride R := by omega
      have hreadW : wtL ⟨1 + W * regColStride R, hkW⟩ = WorkSym.zero := by
        have hr := workTapeExtInv_read_reg hinvL hW (row := W) (col := 0) (le_refl W)
          (by omega) hkW
        simpa [regBlockSym] using hr
      have hdivW : ((wBoolIdx cW * 4) * regColStride R) / regColStride R = wBoolIdx cW * 4 :=
        Nat.mul_div_cancel _ (by omega)
      have hmodW : ((wBoolIdx cW * 4) * regColStride R) % regColStride R = 0 :=
        Nat.mul_mod_left _ _
      have hcW4 : decide (((wBoolIdx cW * 4) / 4) % 2 = 1) = cW := by cases cW <;> decide
      have htrW : compileWordInstr prog.length pc ins (1 + (wBoolIdx cW * 4) * regColStride R)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wtL ⟨1 + W * regColStride R, hkW⟩) =
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * wordStride R + (1 + 14 * regColStride R + wBoolIdx cW)⟩ := by
        rw [hsub _ hsLt]; unfold compileRowPass; dsimp only
        rw [if_neg (by omega), if_pos hstLt]
        simp only [show 1 + (wBoolIdx cW * 4) * regColStride R - 1 =
          (wBoolIdx cW * 4) * regColStride R by omega, hdivW, hmodW, ↓reduceIte, hreadW, hcW4]
      have hstW := runVM_subStep prog hr dataBits M witBits wLen rA pc
        (1 + (wBoolIdx cW * 4) * regColStride R) dh wh (1 + W * regColStride R) wtL hpc hsLt ins
        hins hkW
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + (1 + 14 * regColStride R + wBoolIdx cW)⟩
        htrW.symm dh wh (1 + W * regColStride R - 1)
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hposW)
      have huW : Function.update wtL ⟨1 + W * regColStride R, hkW⟩ WorkSym.zero = wtL := by
        ext i; by_cases hi : i = ⟨1 + W * regColStride R, hkW⟩
        · subst hi; rw [Function.update_self, hreadW]
        · rw [Function.update_of_ne hi]
      rw [huW] at hstW
      have hwalkL := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
        (sub := 1 + 14 * regColStride R + wBoolIdx cW) hpc
        (by have := wBoolIdx_le_one cW; unfold wordStride regColStride; omega)
        ins hins _ mem none (fun _ _ => false) wtL hinvL
        ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          wordTarget (wordStride R) prog.length (onDone cW)⟩
        ?_ dh wh (1 + W * regColStride R - 1) rA
        (by
          rw [hU]
          have := regCell_lt_memStart (R := R) (W := W) (row := W) (col := 0)
            (le_refl W) (by omega)
          omega) (by omega)
      · obtain ⟨rB, hrB⟩ := Nat.exists_eq_succ_of_ne_zero
          (by omega : rA - (1 + W * regColStride R - 1) ≠ 0)
        have htrEnd : compileWordInstr prog.length pc ins
            (1 + 14 * regColStride R + wBoolIdx cW)
            (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
            (wtL ⟨0, hk0⟩) =
            ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
              wordTarget (wordStride R) prog.length (onDone cW)⟩ := by
          have hsL : 1 + 14 * regColStride R + wBoolIdx cW < wordStride R := by
            have := wBoolIdx_le_one cW; unfold wordStride regColStride; omega
          have hdecC : decide (wBoolIdx cW = 1) = cW := by cases cW <;> decide
          have hcWLe := wBoolIdx_le_one cW
          rw [hsub _ hsL]; unfold compileRowPass; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_pos (by omega), workTapeExtInv_read_zero hinvL, if_pos rfl]
          simp only [show 1 + 14 * regColStride R + wBoolIdx cW - (1 + 14 * regColStride R) =
            wBoolIdx cW by omega, hdecC]
        have hstEnd := runVM_subStep prog hr dataBits M witBits wLen rB pc
          (1 + 14 * regColStride R + wBoolIdx cW) dh wh 0 wtL hpc
          (by have := wBoolIdx_le_one cW; unfold wordStride regColStride; omega) ins hins hk0
          ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            wordTarget (wordStride R) prog.length (onDone cW)⟩
          htrEnd.symm dh wh 0 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
        have huEnd : Function.update wtL ⟨0, hk0⟩ WorkSym.blank = wtL := by
          ext i; by_cases hi : i = ⟨0, hk0⟩
          · subst hi; rw [Function.update_self, workTapeExtInv_read_zero hinvL]
          · rw [Function.update_of_ne hi]
        rw [huEnd] at hstEnd
        refine ⟨wtL, hinvL, ?_⟩
        dsimp only at hstW hstEnd
        rw [Nat.succ_eq_add_one] at hrA hrB
        rw [hrA, hstW, hwalkL, hrB, hstEnd]
        congr 1; omega
      · intro ds ws wks
        have hcWLe := wBoolIdx_le_one cW
        have hdecC : decide (wBoolIdx cW = 1) = cW := by cases cW <;> decide
        have hsL : 1 + 14 * regColStride R + wBoolIdx cW < wordStride R := by
          unfold wordStride regColStride; omega
        rw [hsub _ hsL]; unfold compileRowPass; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
        simp only [show 1 + 14 * regColStride R + wBoolIdx cW - (1 + 14 * regColStride R) =
          wBoolIdx cW by omega, hdecC]
        by_cases hw : wks = WorkSym.blank <;> simp [hw]
    | succ d' ih =>
      intro remL hrow hremL wtL hinvL
      have hlt : row < W := by omega
      rw [Nat.add_mul, Nat.one_mul] at hremL
      rcases runVM_rowPass_row prog hr dataBits M witBits wLen hpc ins hins initC r1 r2 dst
          writeDst rowFn onDone hsub regs mem hW hT dh wh row hlt
          (rowPassFold r1 r2 rowFn regs initC row).1
          (rowPassFold r1 r2 rowFn regs initC row).2
          (rowPassFold_lt r1 r2 rowFn regs initC row) _ rfl wtL hinvL hinv.2.1 remL
          (by omega) with ⟨wt1, hinv1, heq1⟩
      rcases ih (row + 1) (by omega) (remL - (3 * regColStride R - 2)) (by omega)
          (by omega) wt1 hinv1 with
        ⟨wt', hinv', heq2⟩
      refine ⟨wt', hinv', ?_⟩
      dsimp only [rowPassFold] at heq2
      rw [heq1, heq2, show remL - (3 * regColStride R - 2) -
        (d' * (3 * regColStride R - 2) + (W * regColStride R + 2)) =
        remL - ((d' + 1) * (3 * regColStride R - 2) + (W * regColStride R + 2)) by
          rw [Nat.add_mul, Nat.one_mul]; omega]
  have hC4 : 4 * regColStride R - 2 = (3 * regColStride R - 2) + regColStride R := by
    unfold regColStride; omega
  have hmul4 : W * (3 * regColStride R - 2) + (W * regColStride R + 2) + 1 =
      W * (4 * regColStride R - 2) + 3 := by
    rw [hC4, Nat.mul_add]; omega
  rcases hloop 0 r0 (Nat.zero_le W) (by rw [Nat.sub_zero]; omega) wt
      (by
        convert hinv using 2
        split_ifs
        · rw [blendBits_zero, Function.update_eq_self]
        · rfl) with ⟨wt', hinv', heqLoop⟩
  refine ⟨wt', hinv', ?_⟩
  dsimp only at hst0
  simp only [Nat.add_zero] at hst0
  dsimp only [rowPassFold] at heqLoop
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at heqLoop
  rw [Nat.succ_eq_add_one] at hrem ⊢
  rw [hst0, heqLoop]
  rw [show r0 - (W * (3 * regColStride R - 2) + (W * regColStride R + 2)) =
    r0 + 1 - (W * (4 * regColStride R - 2) + 3) by omega]

/-! ## 4. Bit-Blasting Lemmas for the 11 Row-Pass Ops -/

private lemma testBit_add_two_pow_self {x k : ℕ} (hx : x < 2 ^ k) :
    (x + 2 ^ k).testBit k = true := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : (x + 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hx]
  have h0 : ((x + 2 ^ k) / 2 ^ k).testBit 0 = (x + 2 ^ k).testBit k := by
    rw [Nat.testBit_div_two_pow, Nat.zero_add]
  rw [← h0, hdiv]; rfl

lemma setBitNat_of_lt {x k : ℕ} (hx : x < 2 ^ k) (b : Bool) :
    setBitNat x k b = x + if b then 2 ^ k else 0 := by
  have hb : x.testBit k = false := Nat.testBit_lt_two_pow hx
  unfold setBitNat
  cases b
  · simp [hb]
  · simp only [hb, ↓reduceIte, Bool.false_eq_true]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · have hlt' : decide (k = i) = false := decide_eq_false (by omega)
      rw [hlt', Bool.xor_false, Nat.add_comm, Nat.testBit_two_pow_add_gt hlt]
    · simp [hb, testBit_add_two_pow_self hx]
    · have hx' : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      have hgt' : decide (k = i) = false := decide_eq_false (by omega)
      have hsum : x + 2 ^ k < 2 ^ i := by
        have h1 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
        have h2 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [hx', hgt', Bool.false_xor, Nat.testBit_lt_two_pow hsum]

lemma mod_two_pow_succ (x k : ℕ) :
    x % 2 ^ (k + 1) = x % 2 ^ k + if x.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  have hlt : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  by_cases hi : i < k
  · have hi1 : i < k + 1 := by omega
    rw [decide_eq_true hi1, Bool.true_and, Nat.add_comm (x % 2 ^ k)]
    cases x.testBit k
    · simp [Nat.testBit_mod_two_pow, hi]
    · simp [Nat.testBit_two_pow_add_gt hi, Nat.testBit_mod_two_pow, hi]
  · by_cases hik : i = k
    · subst hik
      rw [decide_eq_true (Nat.lt_succ_self i), Bool.true_and]
      cases hb : x.testBit i
      · simp [Nat.testBit_mod_two_pow]
      · simp [testBit_add_two_pow_self hlt]
    · have hni : ¬ (i < k + 1) := by omega
      rw [decide_eq_false hni, Bool.false_and]
      have hsum : x % 2 ^ k + (if x.testBit k then 2 ^ k else 0) < 2 ^ i := by
        have h1 : x % 2 ^ k + (if x.testBit k then 2 ^ k else 0) < 2 ^ (k + 1) := by
          split_ifs <;> omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hsum]

lemma rowPassFold_zero {R W : ℕ} (dst : Fin R) (regs : Fin R → ℕ) :
    (rowPassFold dst dst (fun _ _ _ => (false, false)) regs false W).2 = 0 := by
  induction W with
  | zero => rfl
  | succ k ih =>
    unfold rowPassFold; dsimp only
    rw [ih]; simp [setBitNat]

lemma rowPassFold_copy {R W : ℕ} (src : Fin R) (regs : Fin R → ℕ) (hsrc : regs src < 2 ^ W) :
    (rowPassFold src src (fun _ b1 _ => (false, b1)) regs false W).2 = regs src := by
  have hbit : ∀ k b, b < k →
      (rowPassFold src src (fun _ b1 _ => (false, b1)) regs false k).2.testBit b =
        (regs src).testBit b := by
    intro k
    induction k with
    | zero => intro b hb; omega
    | succ k ih =>
      intro b hb
      unfold rowPassFold; dsimp only
      rw [setBitNat_testBit]
      by_cases hbk : b = k
      · subst hbk; simp
      · rw [if_neg hbk]; exact ih b (by omega)
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < W
  · exact hbit W b hb
  · have hlt := rowPassFold_lt src src (fun _ b1 _ => (false, b1)) regs false W
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hsrc (Nat.pow_le_pow_right (by omega) (by omega)))]

lemma rowPassFold_band {R W : ℕ} (r1 r2 : Fin R) (regs : Fin R → ℕ) :
    (rowPassFold r1 r2 (fun _ b1 b2 => (false, b1 && b2)) regs false W).2 =
      wordMask W (regs r1 &&& regs r2) := by
  have hbit : ∀ k b, b < k →
      (rowPassFold r1 r2 (fun _ b1 b2 => (false, b1 && b2)) regs false k).2.testBit b =
        ((regs r1).testBit b && (regs r2).testBit b) := by
    intro k; induction k with
    | zero => intro b hb; omega
    | succ k ih =>
      intro b hb; unfold rowPassFold; dsimp only; rw [setBitNat_testBit]
      by_cases hbk : b = k
      · subst hbk; simp
      · rw [if_neg hbk]; exact ih b (by omega)
  apply Nat.eq_of_testBit_eq; intro b
  unfold wordMask; rw [Nat.testBit_mod_two_pow]
  by_cases hb : b < W
  · rw [decide_eq_true hb, Bool.true_and, hbit W b hb, Nat.testBit_and]
  · rw [decide_eq_false hb, Bool.false_and]
    have hlt := rowPassFold_lt r1 r2 (fun _ b1 b2 => (false, b1 && b2)) regs false W
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))

lemma rowPassFold_bxor {R W : ℕ} (r1 r2 : Fin R) (regs : Fin R → ℕ) :
    (rowPassFold r1 r2 (fun _ b1 b2 => (false, b1 != b2)) regs false W).2 =
      wordMask W (regs r1 ^^^ regs r2) := by
  have hbit : ∀ k b, b < k →
      (rowPassFold r1 r2 (fun _ b1 b2 => (false, b1 != b2)) regs false k).2.testBit b =
        ((regs r1).testBit b != (regs r2).testBit b) := by
    intro k; induction k with
    | zero => intro b hb; omega
    | succ k ih =>
      intro b hb; unfold rowPassFold; dsimp only; rw [setBitNat_testBit]
      by_cases hbk : b = k
      · subst hbk; simp
      · rw [if_neg hbk]; exact ih b (by omega)
  apply Nat.eq_of_testBit_eq; intro b
  unfold wordMask; rw [Nat.testBit_mod_two_pow]
  by_cases hb : b < W
  · rw [decide_eq_true hb, Bool.true_and, hbit W b hb, Nat.testBit_xor]
  · rw [decide_eq_false hb, Bool.false_and]
    have hlt := rowPassFold_lt r1 r2 (fun _ b1 b2 => (false, b1 != b2)) regs false W
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))

lemma rowPassFold_shl1 {R W : ℕ} (src : Fin R) (regs : Fin R → ℕ) :
    (rowPassFold src src (fun c b1 _ => (b1, c)) regs false W).2 =
      wordMask W (regs src * 2) := by
  have hc : ∀ k, (rowPassFold src src (fun c b1 _ => (b1, c)) regs false k).1 =
      if k = 0 then false else (regs src).testBit (k - 1) := by
    intro k; cases k <;> rfl
  have hbit : ∀ k b, b < k →
      (rowPassFold src src (fun c b1 _ => (b1, c)) regs false k).2.testBit b =
        (if b = 0 then false else (regs src).testBit (b - 1)) := by
    intro k; induction k with
    | zero => intro b hb; omega
    | succ k ih =>
      intro b hb; unfold rowPassFold; dsimp only; rw [setBitNat_testBit]
      by_cases hbk : b = k
      · subst hbk; rw [if_pos rfl, hc]
      · rw [if_neg hbk]; exact ih b (by omega)
  apply Nat.eq_of_testBit_eq; intro b
  unfold wordMask; rw [Nat.testBit_mod_two_pow]
  by_cases hb : b < W
  · rw [decide_eq_true hb, Bool.true_and, hbit W b hb]
    cases b with
    | zero => simp
    | succ b' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [show regs src * 2 = regs src <<< 1 by simp [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
      simp
  · rw [decide_eq_false hb, Bool.false_and]
    have hlt := rowPassFold_lt src src (fun c b1 _ => (b1, c)) regs false W
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))

lemma rowPassFold_add {R W : ℕ} (r1 r2 : Fin R) (regs : Fin R → ℕ)
    (h1 : regs r1 < 2 ^ W) (h2 : regs r2 < 2 ^ W) :
    (rowPassFold r1 r2 (fun c b1 b2 => ((b1 && b2) || (c && (b1 != b2)), (b1 != b2) != c))
      regs false W).2 = wordMask W (regs r1 + regs r2) := by
  let fn : Bool → Bool → Bool → Bool × Bool :=
    fun c b1 b2 => ((b1 && b2) || (c && (b1 != b2)), (b1 != b2) != c)
  have hsum : ∀ k, (rowPassFold r1 r2 fn regs false k).2 +
      (if (rowPassFold r1 r2 fn regs false k).1 then 2 ^ k else 0) =
      regs r1 % 2 ^ k + regs r2 % 2 ^ k := by
    intro k; induction k with
    | zero => simp [rowPassFold, Nat.mod_one]
    | succ k ih =>
      have hlt := rowPassFold_lt r1 r2 fn regs false k
      unfold rowPassFold; dsimp only
      rw [setBitNat_of_lt hlt, mod_two_pow_succ (regs r1) k, mod_two_pow_succ (regs r2) k,
        pow_succ]
      dsimp only [fn] at ih ⊢
      by_cases hc : (rowPassFold r1 r2
          (fun c b1 b2 => ((b1 && b2) || (c && (b1 != b2)), (b1 != b2) != c)) regs false k).1
      · rw [if_pos hc] at ih
        simp only [hc]
        cases (regs r1).testBit k <;> cases (regs r2).testBit k <;>
          simp at ih ⊢ <;> linarith
      · have hcf : (rowPassFold r1 r2
            (fun c b1 b2 => ((b1 && b2) || (c && (b1 != b2)), (b1 != b2) != c)) regs false k).1 =
            false := Bool.eq_false_iff.mpr hc
        rw [if_neg hc] at ih
        simp only [hcf]
        cases (regs r1).testBit k <;> cases (regs r2).testBit k <;>
          simp at ih ⊢ <;> linarith
  have hW := hsum W
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hW
  have hlt := rowPassFold_lt r1 r2 fn regs false W
  unfold wordMask
  cases hc : (rowPassFold r1 r2 fn regs false W).1
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hW
    rw [← hW, Nat.mod_eq_of_lt hlt]
  · simp only [hc, ↓reduceIte] at hW
    rw [← hW, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

lemma rowPassFold_inc {R W : ℕ} (dst : Fin R) (regs : Fin R → ℕ) (hd : regs dst < 2 ^ W) :
    let fold := rowPassFold dst dst (fun c b1 _ => (c && b1, c != b1)) regs true W
    fold.1 = decide (regs dst + 1 = 2 ^ W) ∧ fold.2 = wordMask W (regs dst + 1) := by
  let fn : Bool → Bool → Bool → Bool × Bool := fun c b1 _ => (c && b1, c != b1)
  have hsum : ∀ k, (rowPassFold dst dst fn regs true k).2 +
      (if (rowPassFold dst dst fn regs true k).1 then 2 ^ k else 0) =
      regs dst % 2 ^ k + 1 := by
    intro k; induction k with
    | zero => simp [rowPassFold, Nat.mod_one]
    | succ k ih =>
      have hlt := rowPassFold_lt dst dst fn regs true k
      unfold rowPassFold; dsimp only
      rw [setBitNat_of_lt hlt, mod_two_pow_succ (regs dst) k, pow_succ]
      by_cases hc : (rowPassFold dst dst fn regs true k).1
      · rw [if_pos hc] at ih
        cases (regs dst).testBit k <;> simp [fn, hc] <;> linarith
      · have hcf : (rowPassFold dst dst fn regs true k).1 = false := Bool.eq_false_iff.mpr hc
        rw [if_neg hc] at ih
        cases (regs dst).testBit k <;> simp [fn, hcf] <;> linarith
  have hW := hsum W
  rw [Nat.mod_eq_of_lt hd] at hW
  have hlt := rowPassFold_lt dst dst fn regs true W
  dsimp only [fn] at hW hlt ⊢
  unfold wordMask
  cases hc : (rowPassFold dst dst (fun c b1 _ => (c && b1, c != b1)) regs true W).1
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hW
    have hne : regs dst + 1 ≠ 2 ^ W := by omega
    exact ⟨by simp [hne], by rw [← hW, Nat.mod_eq_of_lt hlt]⟩
  · simp only [hc, ↓reduceIte] at hW
    have hpos : (rowPassFold dst dst (fun c b1 _ => (c && b1, c != b1)) regs true W).2 = 0 := by
      omega
    have heq : regs dst + 1 = 2 ^ W := by omega
    exact ⟨by simp [heq], by rw [← hW, hpos, Nat.zero_add, Nat.mod_self]⟩

lemma rowPassFold_sub {R W : ℕ} (r1 r2 : Fin R) (regs : Fin R → ℕ)
    (h1 : regs r1 < 2 ^ W) (h2 : regs r2 < 2 ^ W) :
    let fold := rowPassFold r1 r2
      (fun b b1 b2 => ((!b1 && b2) || (b && (b1 == b2)), (b1 != b2) != b)) regs false W
    fold.1 = decide (regs r1 < regs r2) ∧
      fold.2 = if regs r1 < regs r2 then wordMask W (2 ^ W + regs r1 - regs r2)
        else regs r1 - regs r2 := by
  let fn : Bool → Bool → Bool → Bool × Bool :=
    fun b b1 b2 => ((!b1 && b2) || (b && (b1 == b2)), (b1 != b2) != b)
  have hinv : ∀ k, regs r1 % 2 ^ k + (if (rowPassFold r1 r2 fn regs false k).1 then 2 ^ k else 0) =
      (rowPassFold r1 r2 fn regs false k).2 + regs r2 % 2 ^ k := by
    intro k; induction k with
    | zero => simp [rowPassFold, Nat.mod_one]
    | succ k ih =>
      have hlt := rowPassFold_lt r1 r2 fn regs false k
      unfold rowPassFold; dsimp only
      rw [setBitNat_of_lt hlt, mod_two_pow_succ (regs r1) k, mod_two_pow_succ (regs r2) k,
        pow_succ]
      dsimp only [fn] at ih ⊢
      by_cases hc : (rowPassFold r1 r2
          (fun b b1 b2 => ((!b1 && b2) || (b && (b1 == b2)), (b1 != b2) != b)) regs false k).1
      · rw [if_pos hc] at ih
        simp only [hc]
        cases (regs r1).testBit k <;> cases (regs r2).testBit k <;> simp at ih ⊢ <;> omega
      · have hcf : (rowPassFold r1 r2
            (fun b b1 b2 => ((!b1 && b2) || (b && (b1 == b2)), (b1 != b2) != b)) regs false k).1 =
            false := Bool.eq_false_iff.mpr hc
        rw [if_neg hc] at ih
        simp only [hcf]
        cases (regs r1).testBit k <;> cases (regs r2).testBit k <;> simp at ih ⊢ <;> omega
  have hW := hinv W
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hW
  have hlt := rowPassFold_lt r1 r2 fn regs false W
  dsimp only [fn] at hW hlt ⊢
  cases hc : (rowPassFold r1 r2
      (fun b b1 b2 => ((!b1 && b2) || (b && (b1 == b2)), (b1 != b2) != b)) regs false W).1
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hW
    have hge : ¬ (regs r1 < regs r2) := by omega
    exact ⟨by simp only [decide_eq_false hge], by rw [if_neg hge]; omega⟩
  · simp only [hc, ↓reduceIte] at hW
    have hlt12 : regs r1 < regs r2 := by omega
    have hval : (rowPassFold r1 r2
        (fun b b1 b2 => ((!b1 && b2) || (b && (b1 == b2)), (b1 != b2) != b)) regs false W).2 =
        2 ^ W + regs r1 - regs r2 := by omega
    have hltVal : 2 ^ W + regs r1 - regs r2 < 2 ^ W := by omega
    exact ⟨by simp only [decide_eq_true hlt12],
      by rw [if_pos hlt12, hval, wordMask, Nat.mod_eq_of_lt hltVal]⟩

lemma rowPassFold_dec {R W : ℕ} (dst : Fin R) (regs : Fin R → ℕ)
    (_hW : 1 ≤ W) (hd : regs dst < 2 ^ W) :
    let fold := rowPassFold dst dst (fun b b1 _ => (b && !b1, b != b1)) regs true W
    fold.1 = decide (regs dst = 0) ∧
      fold.2 = if regs dst = 0 then 2 ^ W - 1 else regs dst - 1 := by
  let fn : Bool → Bool → Bool → Bool × Bool := fun b b1 _ => (b && !b1, b != b1)
  have hinv : ∀ k, regs dst % 2 ^ k +
      (if (rowPassFold dst dst fn regs true k).1 then 2 ^ k else 0) =
      (rowPassFold dst dst fn regs true k).2 + 1 := by
    intro k; induction k with
    | zero => simp [rowPassFold, Nat.mod_one]
    | succ k ih =>
      have hlt := rowPassFold_lt dst dst fn regs true k
      unfold rowPassFold; dsimp only
      rw [setBitNat_of_lt hlt, mod_two_pow_succ (regs dst) k, pow_succ]
      dsimp only [fn] at ih ⊢
      by_cases hc : (rowPassFold dst dst (fun b b1 _ => (b && !b1, b != b1)) regs true k).1
      · rw [if_pos hc] at ih
        simp only [hc]
        cases (regs dst).testBit k <;> simp at ih ⊢ <;> omega
      · have hcf : (rowPassFold dst dst (fun b b1 _ => (b && !b1, b != b1)) regs true k).1 =
            false := Bool.eq_false_iff.mpr hc
        rw [if_neg hc] at ih
        simp only [hcf]
        cases (regs dst).testBit k <;> simp at ih ⊢ <;> omega
  have hW' := hinv W
  rw [Nat.mod_eq_of_lt hd] at hW'
  have hlt := rowPassFold_lt dst dst fn regs true W
  have hp : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by omega)
  dsimp only [fn] at hW' hlt ⊢
  cases hc : (rowPassFold dst dst (fun b b1 _ => (b && !b1, b != b1)) regs true W).1
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hW'
    have hne : regs dst ≠ 0 := by omega
    exact ⟨by simp only [decide_eq_false hne], by rw [if_neg hne]; omega⟩
  · simp only [hc, ↓reduceIte] at hW'
    have h0 : regs dst = 0 := by omega
    exact ⟨by simp only [decide_eq_true h0], by rw [if_pos h0]; omega⟩

lemma rowPassFold_cmpLt {R W : ℕ} (r1 r2 : Fin R) (regs : Fin R → ℕ)
    (h1 : regs r1 < 2 ^ W) (h2 : regs r2 < 2 ^ W) :
    (rowPassFold r1 r2 (fun lt b1 b2 => (if b1 != b2 then b2 else lt, false)) regs false W).1 =
      decide (regs r1 < regs r2) := by
  let fn : Bool → Bool → Bool → Bool × Bool := fun lt b1 b2 => (if b1 != b2 then b2 else lt, false)
  have hlt : ∀ k, (rowPassFold r1 r2 fn regs false k).1 =
      decide (regs r1 % 2 ^ k < regs r2 % 2 ^ k) := by
    intro k; induction k with
    | zero => simp [rowPassFold, Nat.mod_one]
    | succ k ih =>
      unfold rowPassFold; dsimp only
      rw [mod_two_pow_succ (regs r1) k, mod_two_pow_succ (regs r2) k, ih]
      have hm1 := Nat.mod_lt (regs r1) (Nat.two_pow_pos k)
      have hm2 := Nat.mod_lt (regs r2) (Nat.two_pow_pos k)
      cases (regs r1).testBit k <;> cases (regs r2).testBit k <;> simp [fn] <;> omega
  rw [hlt W, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

lemma rowPassFold_jz {R W : ℕ} (r : Fin R) (regs : Fin R → ℕ) (hr : regs r < 2 ^ W) :
    (rowPassFold r r (fun nz b1 _ => (nz || b1, false)) regs false W).1 =
      decide (regs r ≠ 0) := by
  let fn : Bool → Bool → Bool → Bool × Bool := fun nz b1 _ => (nz || b1, false)
  have hnz : ∀ k, (rowPassFold r r fn regs false k).1 = decide (regs r % 2 ^ k ≠ 0) := by
    intro k; induction k with
    | zero => simp [rowPassFold, Nat.mod_one]
    | succ k ih =>
      unfold rowPassFold; dsimp only
      rw [mod_two_pow_succ (regs r) k, ih]
      cases (regs r).testBit k <;> simp [fn]
  rw [hnz W, Nat.mod_eq_of_lt hr]

end Superlinear.ComputationBridge.WordRAM

