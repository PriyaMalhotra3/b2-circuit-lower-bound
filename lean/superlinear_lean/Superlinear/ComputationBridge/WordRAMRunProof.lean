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

public import Superlinear.ComputationBridge.WordRAMExecProof

/-!
# Full `WordRAM` Simulation (`WordRAMRunProof`)

Proves `memLoad` and `memStore` simulation (`compileMemCopy`) and lifts multi-step
`execWordExact` runs satisfying `WordExecSafe` to `Superlinear.runVM`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.WordRAM

open Superlinear Superlinear.ComputationBridge

/-! ## 1. Arithmetic, Blend, and Substate Helpers -/

private lemma blendBits_step {r lo hi : ℕ} :
    setBitNat (blendBits r lo hi) r (lo.testBit r) = blendBits (r + 1) lo hi := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [setBitNat_testBit, blendBits_testBit, blendBits_testBit]
  by_cases hb : b = r
  · subst hb; simp
  · by_cases hlt : b < r
    · have hlt1 : b < r + 1 := by omega
      simp [hb, hlt, hlt1]
    · have hlt1 : ¬ (b < r + 1) := by omega
      simp [hb, hlt, hlt1]

private lemma wordTarget_eq_of_lt {S len tgt : ℕ} (h : tgt < len) :
    wordTarget S len tgt = tgt * S := by
  unfold wordTarget; exact if_pos h

private lemma compileMemCopy_of_sub {R len pc sub : ℕ} (ins : WordInstr R)
    (addr rVal : Fin R) (next : ℕ) (isStore : Bool)
    (hins : (isStore = false ∧ ins = WordInstr.memLoad rVal addr next) ∨
      (isStore = true ∧ ins = WordInstr.memStore addr rVal next))
    (hge : 8 * regColStride R + 16 ≤ sub) (ds ws : TapeSym) (wks : WorkSym) :
    compileWordInstr len pc ins sub ds ws wks =
      compileMemCopy len pc sub wks isStore rVal next := by
  rcases hins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold compileWordInstr; dsimp only; rw [if_neg (by omega)]
  · unfold compileWordInstr; dsimp only; rw [if_neg (by omega)]

private lemma memCopy_lt_stride {R : ℕ} : 27 * regColStride R + 62 ≤ wordStride R := by
  unfold wordStride regColStride; omega

/-! ## 2. `compileMemCopy` Row & Loop Lemmas -/

private lemma runVM_memCopy_init {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr rVal : Fin R) (next : ℕ) (isStore : Bool)
    (hkind : (isStore = false ∧ ins = WordInstr.memLoad rVal addr next) ∨
      (isStore = true ∧ ins = WordInstr.memStore addr rVal next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym) (idx : ℕ)
    (hinv : WordTapeExtInv W regs mem none (fun j t => j = idx ∧ t = 0) wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T) (dh wh rem : ℕ)
    (hrem : W * regColStride R + regColStride R + 2 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ W * regColStride R + regColStride R + 2 ∧
      WordTapeExtInv W regs mem (some 0) (fun j t => j = idx ∧ t = 0) wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (8 * regColStride R + 16), dh, wh, 1 + W * regColStride R - 1, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + (11 * regColStride R + 19), dh, wh,
          1 + (R + 1), wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hS := memCopy_lt_stride (R := R)
  have hposU : 1 + W * regColStride R - 1 < usedTapeLen R W mem.length := by
    have hm := regCell_lt_memStart (R := R) (W := W) (row := W - 1) (col := R + 1)
      (by omega) (by omega)
    have hms := memStartCell_le_usedTapeLen R W mem.length hW
    have hWC_ge : regColStride R ≤ W * regColStride R := by
      simpa using Nat.mul_le_mul_right (regColStride R) hW
    have hrow : 1 + (W - 1) * regColStride R + (R + 1) = 1 + W * regColStride R - 1 := by
      rw [Nat.sub_mul, Nat.one_mul]; omega
    omega
  have hposRem : 1 + W * regColStride R - 1 ≤ rem := by omega
  have hwalkL := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
    (sub := 8 * regColStride R + 16) hpc (by omega) ins hins regs mem none
    (fun j t => j = idx ∧ t = 0) wt hinv
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (8 * regColStride R + 17)⟩
    (fun ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega) ds ws wks]
      unfold compileMemCopy compileMemCopyInit
      rw [if_pos (by omega), if_pos rfl]
      split_ifs with hw
      · subst hw; rfl
      · rfl)
    dh wh (1 + W * regColStride R - 1) rem hposU hposRem
  set rem1 := rem - (1 + W * regColStride R - 1)
  obtain ⟨r1, hr1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by
    have hm := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1)
      (by omega) (by omega)
    have hms := memStartCell_le_usedTapeLen R W mem.length hW
    omega
  have htr1 : compileWordInstr prog.length pc ins (8 * regColStride R + 16)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (8 * regColStride R + 17)⟩ := by
    rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega),
      workTapeExtInv_read_zero hinv]
    unfold compileMemCopy compileMemCopyInit
    rw [if_pos (by omega), if_pos rfl, if_pos rfl]
  have hst1 := runVM_subStep prog hr dataBits M witBits wLen r1 pc
    (8 * regColStride R + 16) dh wh 0 wt hpc (by omega) ins hins hk0
    ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (8 * regColStride R + 17)⟩
    htr1.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  rw [Function.update_eq_self] at hst1
  have hwalkR := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins (R + 1)
    (fun i => 8 * regColStride R + 17 + i) (fun i hi => by omega)
    (fun i hi ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega)]
      unfold compileMemCopy compileMemCopyInit
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      dsimp only
      rw [show 8 * regColStride R + 17 + (i + 1) = 8 * regColStride R + 17 + i + 1 by omega])
    dh wh 1 r1 (by
      have hm := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1)
        (by omega) (by omega)
      have hms := memStartCell_le_usedTapeLen R W mem.length hW
      omega)
    (by rw [Nat.succ_eq_add_one] at hr1; omega) wt
  set rem2 := r1 - (R + 1)
  obtain ⟨r2, hr2⟩ := Nat.exists_eq_succ_of_ne_zero (by
    rw [Nat.succ_eq_add_one] at hr1; dsimp only [rem2, rem1] at *; omega : rem2 ≠ 0)
  have hkMark : 1 + (R + 1) < T + 1 := by
    have hm := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1)
      (by omega) (by omega)
    have hms := memStartCell_le_usedTapeLen R W mem.length hW
    omega
  have hmMark : 1 + (R + 1) < T := by
    have hm := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1)
      (by omega) (by omega)
    have hms := memStartCell_le_usedTapeLen R W mem.length hW
    omega
  have hsubMark : 8 * regColStride R + 17 + (R + 1) = 8 * regColStride R + 16 + R + 2 := by omega
  have htr2 : compileWordInstr prog.length pc ins (8 * regColStride R + 17 + (R + 1))
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨1 + (R + 1), hkMark⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        pc * wordStride R + (11 * regColStride R + 19)⟩ := by
    rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega)]
    unfold compileMemCopy compileMemCopyInit
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    dsimp only
    rw [show (8 * regColStride R + 16 + regColStride R + 1 + 2 * regColStride R + 2) =
      11 * regColStride R + 19 by omega]
  have hst2 := runVM_subStep prog hr dataBits M witBits wLen r2 pc
    (8 * regColStride R + 17 + (R + 1)) dh wh (1 + (R + 1)) wt hpc (by omega) ins hins hkMark
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay,
      pc * wordStride R + (11 * regColStride R + 19)⟩
    htr2.symm dh wh (1 + (R + 1)) (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
  have hinv' := workTapeExtInv_set_markRow hinv hW (row := 0) hW true
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hkMark) (mRow' := some 0)
    (fun rw _ => by by_cases h : rw = 0 <;> simp [h, Ne.symm])
  have hwtEq : Function.update wt ⟨1 + 0 * regColStride R + (R + 1),
      (by simpa only [Nat.zero_mul, Nat.add_zero] using hkMark)⟩ (boolToWorkSym true) =
      Function.update wt ⟨1 + (R + 1), hkMark⟩ WorkSym.one := by
    simp [boolToWorkSym]
  rw [hwtEq] at hinv'
  let steps := (1 + W * regColStride R - 1) + 1 + (R + 1) + 1
  refine ⟨_, steps, by dsimp only [steps]; omega, hinv', ?_⟩
  rw [Nat.succ_eq_add_one] at hr1 hr2
  have hr2Eq : r2 = rem - steps := by
    dsimp only [steps, rem2, rem1] at *; omega
  dsimp only at hst1 hst2
  rw [hwalkL, hr1, hst1, hwalkR, hr2, hst2, hr2Eq]

private lemma runVM_memCopy_loadFindRow {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr rVal : Fin R) (next : ℕ) (hinsEq : ins = WordInstr.memLoad rVal addr next)
    (regs : Fin R → ℕ) (mem : List ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (row bit : ℕ) (hrow : row < W) (hbit : bit ≤ 1)
    (hinv : WordTapeExtInv W regs mem (some row) mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T) (dh wh rem : ℕ)
    (hrem : (row + 1) * regColStride R ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + (13 * regColStride R + 32 + bit * regColStride R), dh, wh, 1, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen
      (rem - (row + 1) * regColStride R)
      ⟨pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + R), dh, wh,
        1 + row * regColStride R + R, wt⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hS := memCopy_lt_stride (R := R)
  have hbitC : bit * regColStride R ≤ regColStride R := by nlinarith
  have hloop : ∀ (d r' remL : ℕ), row - r' = d → r' ≤ row →
      (d + 1) * regColStride R ≤ remL →
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen remL
        ⟨pc * wordStride R + (13 * regColStride R + 32 + bit * regColStride R), dh, wh,
          1 + r' * regColStride R, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (remL - (d + 1) * regColStride R)
        ⟨pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + R), dh, wh,
          1 + row * regColStride R + R, wt⟩ := by
    intro d
    induction d with
    | zero =>
      intro r' remL hd hr' hremL
      have hrEq : r' = row := by omega
      subst r'
      simp only [Nat.zero_add, Nat.one_mul] at hremL ⊢
      have hwalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins (R + 1)
        (fun i => 13 * regColStride R + 32 + bit * regColStride R + i)
        (fun i hi => by omega)
        (fun i hi ds ws wks => by
          rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega)]
          unfold compileMemCopy compileMemCopyLoad
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          dsimp only
          have hsub : 13 * regColStride R + 32 + bit * regColStride R + i -
              (13 * regColStride R + 32) = bit * regColStride R + i := by omega
          have hdiv : (bit * regColStride R + i) / regColStride R = bit := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (bit * regColStride R + i) % regColStride R = i := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, hdiv, hmod, if_pos hi])
        dh wh (1 + row * regColStride R) remL (by
          have hm := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
            (le_of_lt hrow) (by omega)
          have hms := memStartCell_le_usedTapeLen R W mem.length hW
          omega)
        (by omega) wt
      set rem1 := remL - (R + 1)
      obtain ⟨r1, hr1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 ≠ 0)
      have hk : 1 + row * regColStride R + (R + 1) < T + 1 := by
        have hm := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
          (le_of_lt hrow) (by omega)
        have hms := memStartCell_le_usedTapeLen R W mem.length hW
        omega
      have hmPos : 0 < 1 + row * regColStride R + (R + 1) := by omega
      have hread : wt ⟨1 + row * regColStride R + (R + 1), hk⟩ = WorkSym.one := by
        rw [workTapeExtInv_read_reg hinv hW (by omega) (by omega)]
        unfold regBlockSym
        rw [dif_neg (by omega), dif_neg (by omega), if_pos ⟨hrow, rfl⟩]
      have htr : compileWordInstr prog.length pc ins
          (13 * regColStride R + 32 + bit * regColStride R + (R + 1))
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt ⟨1 + row * regColStride R + (R + 1), hk⟩) =
          ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + R)⟩ := by
        rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega), hread]
        unfold compileMemCopy compileMemCopyLoad
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        dsimp only
        have hsub : 13 * regColStride R + 32 + bit * regColStride R + (R + 1) -
            (13 * regColStride R + 32) = bit * regColStride R + (R + 1) := by omega
        have hdiv : (bit * regColStride R + (R + 1)) / regColStride R = bit := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod : (bit * regColStride R + (R + 1)) % regColStride R = R + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hsub, hdiv, hmod, if_neg (by omega), if_pos rfl]
        rw [show regColStride R - 2 = R by omega, ← Nat.add_assoc]
      have hst := runVM_subStep prog hr dataBits M witBits wLen r1 pc
        (13 * regColStride R + 32 + bit * regColStride R + (R + 1)) dh wh
        (1 + row * regColStride R + (R + 1)) wt hpc (by omega) ins hins hk
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + R)⟩
        htr.symm dh wh (1 + row * regColStride R + R)
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hmPos)
      rw [show Function.update wt ⟨1 + row * regColStride R + (R + 1), hk⟩ WorkSym.one = wt from
        by ext i; by_cases hi : i = ⟨1 + row * regColStride R + (R + 1), hk⟩ <;>
          simp [Function.update, hi, hread]] at hst
      rw [Nat.succ_eq_add_one] at hr1
      have hremEq : r1 = remL - regColStride R := by dsimp only [rem1] at hr1; omega
      simp only [Nat.add_zero] at hwalk
      rw [hwalk, hr1, hst, hremEq]
    | succ d' ih =>
      intro r' remL hd hr' hremL
      have hwalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins (R + 1)
        (fun i => 13 * regColStride R + 32 + bit * regColStride R + i)
        (fun i hi => by omega)
        (fun i hi ds ws wks => by
          rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega)]
          unfold compileMemCopy compileMemCopyLoad
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          dsimp only
          have hsub : 13 * regColStride R + 32 + bit * regColStride R + i -
              (13 * regColStride R + 32) = bit * regColStride R + i := by omega
          have hdiv : (bit * regColStride R + i) / regColStride R = bit := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (bit * regColStride R + i) % regColStride R = i := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, hdiv, hmod, if_pos hi])
        dh wh (1 + r' * regColStride R) remL (by
          have hm := regCell_lt_memStart (R := R) (W := W) (row := r') (col := R + 1)
            (by omega) (by omega)
          have hms := memStartCell_le_usedTapeLen R W mem.length hW
          omega)
        (by
          have hmul : 1 * regColStride R ≤ (d' + 1 + 1) * regColStride R :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.one_mul] at hmul; omega) wt
      set rem1 := remL - (R + 1)
      obtain ⟨r1, hr1⟩ := Nat.exists_eq_succ_of_ne_zero (by
        have hmul : 1 * regColStride R ≤ (d' + 1 + 1) * regColStride R :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.one_mul] at hmul; omega : rem1 ≠ 0)
      have hk : 1 + r' * regColStride R + (R + 1) < T + 1 := by
        have hm := regCell_lt_memStart (R := R) (W := W) (row := r') (col := R + 1)
          (by omega) (by omega)
        have hms := memStartCell_le_usedTapeLen R W mem.length hW
        omega
      have hmPos : 1 + r' * regColStride R + (R + 1) < T := by
        have hm := regCell_lt_memStart (R := R) (W := W) (row := r' + 1) (col := 0)
          (by omega) (by omega)
        have hms := memStartCell_le_usedTapeLen R W mem.length hW
        have hC1 : (r' + 1) * regColStride R = r' * regColStride R + regColStride R := by ring
        omega
      have hread : wt ⟨1 + r' * regColStride R + (R + 1), hk⟩ = WorkSym.zero := by
        rw [workTapeExtInv_read_reg hinv hW (by omega) (by omega)]
        unfold regBlockSym
        rw [dif_neg (by omega), dif_neg (by omega), if_neg (fun ⟨_, h⟩ => by cases h; omega)]
      have htr : compileWordInstr prog.length pc ins
          (13 * regColStride R + 32 + bit * regColStride R + (R + 1))
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt ⟨1 + r' * regColStride R + (R + 1), hk⟩) =
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * wordStride R + (13 * regColStride R + 32 + bit * regColStride R)⟩ := by
        rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega), hread]
        unfold compileMemCopy compileMemCopyLoad
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        dsimp only
        have hsub : 13 * regColStride R + 32 + bit * regColStride R + (R + 1) -
            (13 * regColStride R + 32) = bit * regColStride R + (R + 1) := by omega
        have hdiv : (bit * regColStride R + (R + 1)) / regColStride R = bit := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod : (bit * regColStride R + (R + 1)) % regColStride R = R + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hsub, hdiv, hmod, if_neg (by omega), if_neg (by simp)]
      have hst := runVM_subStep prog hr dataBits M witBits wLen r1 pc
        (13 * regColStride R + 32 + bit * regColStride R + (R + 1)) dh wh
        (1 + r' * regColStride R + (R + 1)) wt hpc (by omega) ins hins hk
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (13 * regColStride R + 32 + bit * regColStride R)⟩
        htr.symm dh wh (1 + (r' + 1) * regColStride R)
        (stepHead_stay _ _) (stepHead_stay _ _) (by
          simpa only [show 1 + r' * regColStride R + (R + 1) + 1 =
            1 + (r' + 1) * regColStride R by rw [hC]; ring] using stepHead_right hmPos)
      rw [show Function.update wt ⟨1 + r' * regColStride R + (R + 1), hk⟩ WorkSym.zero = wt from
        by ext i; by_cases hi : i = ⟨1 + r' * regColStride R + (R + 1), hk⟩ <;>
          simp [Function.update, hi, hread]] at hst
      rw [Nat.succ_eq_add_one] at hr1
      have hih := ih (r' + 1) r1 (by omega) (by omega) (by
        rw [Nat.add_mul, Nat.one_mul] at hremL
        dsimp only [rem1] at hr1; omega)
      have hremEq : r1 - (d' + 1) * regColStride R = remL - (d' + 1 + 1) * regColStride R := by
        have hdm : (d' + 1) * regColStride R = d' * regColStride R + regColStride R := by ring
        have hdm2 : (d' + 1 + 1) * regColStride R =
            d' * regColStride R + regColStride R + regColStride R := by ring
        rw [hdm2] at hremL ⊢; rw [hdm]
        dsimp only [rem1] at hr1; omega
      simp only [Nat.add_zero] at hwalk
      rw [hwalk, hr1, hst, hih, hremEq]
  have hres := hloop row 0 rem (Nat.sub_zero row) (Nat.zero_le row) hrem
  simpa only [Nat.zero_mul, Nat.add_zero] using hres

private lemma runVM_memCopy_loadWriteRow {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr rVal : Fin R) (next : ℕ) (hinsEq : ins = WordInstr.memLoad rVal addr next)
    (regs : Fin R → ℕ) (mem : List ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (row bit : ℕ) (hrow : row < W) (hbit : bit ≤ 1)
    (hinv : WordTapeExtInv W regs mem (some row) mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T) (dh wh rem : ℕ)
    (hrem : R + 1 ≤ rem) :
    let regs' := Function.update regs rVal (setBitNat (regs rVal) row (decide (bit = 1)))
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeExtInv W regs' mem (some row) mMark wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + R), dh, wh,
          1 + row * regColStride R + R, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - (R + 1))
        ⟨pc * wordStride R + (23 * regColStride R + 52), dh, wh, row * regColStride R, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hS := memCopy_lt_stride (R := R)
  have hbitC : bit * regColStride R ≤ regColStride R := by nlinarith
  set bitB := decide (bit = 1)
  let regsGoal := Function.update regs rVal (setBitNat (regs rVal) row bitB)
  have hloop : ∀ (col remL : ℕ) (wtL : Fin (T + 1) → WorkSym),
      col ≤ R → col + 1 ≤ remL →
      (let regsL := if 1 + rVal.val ≤ col then regs else regsGoal
       WordTapeExtInv W regsL mem (some row) mMark wtL) →
      ∃ (wt' : Fin (T + 1) → WorkSym),
        WordTapeExtInv W regsGoal mem (some row) mMark wt' ∧
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen remL
          ⟨pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + col), dh, wh,
            1 + row * regColStride R + col, wtL⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (remL - (col + 1))
          ⟨pc * wordStride R + (23 * regColStride R + 52), dh, wh, row * regColStride R, wt'⟩ := by
    intro col
    induction col with
    | zero =>
      intro remL wtL _ hremL hinvL
      rw [if_neg (by omega)] at hinvL
      obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remL ≠ 0)
      have hk : 1 + row * regColStride R < T + 1 := by
        have hm := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0)
          (le_of_lt hrow) (by omega)
        have hms := memStartCell_le_usedTapeLen R W mem.length hW
        omega
      have hmPos : 0 < 1 + row * regColStride R := by omega
      have htr : compileWordInstr prog.length pc ins
          (15 * regColStride R + 32 + bit * regColStride R + 0)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wtL ⟨1 + row * regColStride R, hk⟩) =
          ⟨wtL ⟨1 + row * regColStride R, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * wordStride R + (23 * regColStride R + 52)⟩ := by
        rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega)]
        unfold compileMemCopy compileMemCopyLoad
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        dsimp only
        have hsub : 15 * regColStride R + 32 + bit * regColStride R + 0 -
            (15 * regColStride R + 32) = bit * regColStride R + 0 := by omega
        have hdiv : (bit * regColStride R + 0) / regColStride R = bit := by
          rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega)]
        have hmod : (bit * regColStride R + 0) % regColStride R = 0 := by
          rw [Nat.add_zero, Nat.mul_mod_left]
        rw [hsub, hdiv, hmod, if_pos rfl, if_neg (by omega)]
      have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc
        (15 * regColStride R + 32 + bit * regColStride R + 0) dh wh
        (1 + row * regColStride R) wtL hpc (by omega) ins hins hk
        ⟨wtL ⟨1 + row * regColStride R, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + (23 * regColStride R + 52)⟩
        htr.symm dh wh (row * regColStride R)
        (stepHead_stay _ _) (stepHead_stay _ _) (by
          simpa only [show 1 + row * regColStride R - 1 = row * regColStride R by omega] using
            stepHead_left hmPos)
      rw [Function.update_eq_self] at hst
      refine ⟨wtL, hinvL, ?_⟩
      rw [Nat.succ_eq_add_one] at hr0
      rw [show 1 + row * regColStride R + 0 = 1 + row * regColStride R from Nat.add_zero _]
      rw [hr0, hst, show r0 + 1 - (0 + 1) = r0 by omega]
    | succ c' ih =>
      intro remL wtL hcol hremL hinvL
      obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remL ≠ 0)
      have hk : 1 + row * regColStride R + (c' + 1) < T + 1 := by
        have hm := regCell_lt_memStart (R := R) (W := W) (row := row) (col := c' + 1)
          (le_of_lt hrow) (by omega)
        have hms := memStartCell_le_usedTapeLen R W mem.length hW
        omega
      have hmPos : 0 < 1 + row * regColStride R + (c' + 1) := by omega
      have hdiv : (bit * regColStride R + (c' + 1)) / regColStride R = bit := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (bit * regColStride R + (c' + 1)) % regColStride R = c' + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      by_cases hhit : c' + 1 = 1 + rVal.val
      · have hle1 : 1 + rVal.val ≤ c' + 1 := by omega
        have hgt1 : ¬ (1 + rVal.val ≤ c') := by omega
        rw [if_pos hle1] at hinvL
        have hbitSym : (if bit = 1 then WorkSym.one else WorkSym.zero) = boolToWorkSym bitB := by
          dsimp only [bitB]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit with rfl | rfl <;> rfl
        have htr : compileWordInstr prog.length pc ins
            (15 * regColStride R + 32 + bit * regColStride R + (c' + 1))
            (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
            (wtL ⟨1 + row * regColStride R + (c' + 1), hk⟩) =
            ⟨boolToWorkSym bitB, TapeMove.stay, TapeMove.stay, TapeMove.left,
              pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + c')⟩ := by
          rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega)]
          unfold compileMemCopy compileMemCopyLoad
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          dsimp only
          rw [show 15 * regColStride R + 32 + bit * regColStride R + (c' + 1) -
            (15 * regColStride R + 32) = bit * regColStride R + (c' + 1) by omega,
            hdiv, hmod, if_neg (by omega), if_pos hhit, hbitSym]
          rw [Nat.add_sub_cancel, ← Nat.add_assoc]
        have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc
          (15 * regColStride R + 32 + bit * regColStride R + (c' + 1)) dh wh
          (1 + row * regColStride R + (c' + 1)) wtL hpc (by omega) ins hins hk
          ⟨boolToWorkSym bitB, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + c')⟩
          htr.symm dh wh (1 + row * regColStride R + c')
          (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hmPos)
        have hkHit : 1 + row * regColStride R + (1 + rVal.val) < T + 1 := by omega
        have hregBound : ∀ r', regsGoal r' < 2 ^ W := by
          intro r'
          by_cases hr' : r' = rVal
          · subst hr'; simp only [regsGoal, Function.update_self]
            exact setBitNat_lt (hinvL.2.1 r') hrow bitB
          · simp only [regsGoal, Function.update_of_ne hr']
            exact hinvL.2.1 r'
        have hinvUp := workTapeExtInv_update_reg_cell hinvL hW hrow rVal bitB hkHit hregBound
          (fun r' rw hrw => by
            by_cases hr' : r' = rVal
            · subst hr'; simp only [regsGoal, Function.update_self, setBitNat_testBit]
              by_cases hrrw : rw = row
              · simp [hrrw]
              · simp [hrrw]
            · simp [regsGoal, hr'])
        have hinvUp' : WordTapeExtInv W (if 1 + rVal.val ≤ c' then regs else regsGoal)
            mem (some row) mMark
            (Function.update wtL ⟨1 + row * regColStride R + (c' + 1), hk⟩
              (boolToWorkSym bitB)) := by
          rw [if_neg hgt1]
          have hwtEq : Function.update wtL ⟨1 + row * regColStride R + (1 + rVal.val), hkHit⟩
              (boolToWorkSym bitB) =
              Function.update wtL ⟨1 + row * regColStride R + (c' + 1), hk⟩
              (boolToWorkSym bitB) := by
            congr 1; exact Fin.ext (by simp [hhit])
          rw [← hwtEq]; exact hinvUp
        rcases ih r0 _ (by omega) (by rw [Nat.succ_eq_add_one] at hr0; omega) hinvUp' with
          ⟨wt', hinv', heq⟩
        refine ⟨wt', hinv', ?_⟩
        rw [Nat.succ_eq_add_one] at hr0
        rw [hr0, hst, heq]; congr 1; omega
      · have hleIff : (1 + rVal.val ≤ c' + 1) ↔ (1 + rVal.val ≤ c') := by omega
        have htr : compileWordInstr prog.length pc ins
            (15 * regColStride R + 32 + bit * regColStride R + (c' + 1))
            (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
            (wtL ⟨1 + row * regColStride R + (c' + 1), hk⟩) =
            ⟨wtL ⟨1 + row * regColStride R + (c' + 1), hk⟩,
              TapeMove.stay, TapeMove.stay, TapeMove.left,
              pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + c')⟩ := by
          rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega)]
          unfold compileMemCopy compileMemCopyLoad
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          dsimp only
          rw [show 15 * regColStride R + 32 + bit * regColStride R + (c' + 1) -
            (15 * regColStride R + 32) = bit * regColStride R + (c' + 1) by omega,
            hdiv, hmod, if_neg (by omega), if_neg hhit]
          rw [show c' + 1 - 1 = c' by omega]
        have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc
          (15 * regColStride R + 32 + bit * regColStride R + (c' + 1)) dh wh
          (1 + row * regColStride R + (c' + 1)) wtL hpc (by omega) ins hins hk
          ⟨wtL ⟨1 + row * regColStride R + (c' + 1), hk⟩,
            TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * wordStride R + (15 * regColStride R + 32 + bit * regColStride R + c')⟩
          htr.symm dh wh (1 + row * regColStride R + c')
          (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hmPos)
        rw [Function.update_eq_self] at hst
        have hinvC : WordTapeExtInv W (if 1 + rVal.val ≤ c' then regs else regsGoal)
            mem (some row) mMark wtL := by
          simpa only [hleIff] using hinvL
        rcases ih r0 wtL (by omega) (by rw [Nat.succ_eq_add_one] at hr0; omega) hinvC with
          ⟨wt', hinv', heq⟩
        refine ⟨wt', hinv', ?_⟩
        rw [Nat.succ_eq_add_one] at hr0
        rw [hr0, hst, heq]; congr 1; omega
  have hres := hloop R rem wt (le_refl R) hrem
    (by rw [if_pos (by have := rVal.isLt; omega)]; exact hinv)
  exact hres

private lemma runVM_memCopy_loadRow {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr rVal : Fin R) (next : ℕ) (hinsEq : ins = WordInstr.memLoad rVal addr next)
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (idx row : ℕ) (hidx : idx < mem.length) (hrow : row < W)
    (hinv : WordTapeExtInv W regs mem (some row) (fun j t => j = idx ∧ t ≤ row) wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T) (dh wh rem : ℕ)
    (hrem : 2 * usedTapeLen R W mem.length + 2 * (W + 1) * regColStride R + 4 ≤ rem) :
    let regs' := Function.update regs rVal (setBitNat (regs rVal) row ((mem[idx]'hidx).testBit row))
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ 2 * usedTapeLen R W mem.length + 2 * (W + 1) * regColStride R + 4 ∧
      WordTapeExtInv W regs' mem (some row) (fun j t => j = idx ∧ t ≤ row + 1) wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (11 * regColStride R + 19), dh, wh,
          1 + row * regColStride R + (R + 1), wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + (23 * regColStride R + 52), dh, wh, row * regColStride R, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hS := memCopy_lt_stride (R := R)
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  rw [Nat.mul_assoc 2 (W + 1) (regColStride R)] at hrem
  obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hkHit : 1 + row * regColStride R + (R + 1) < T + 1 := by
    have hm := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
      (le_of_lt hrow) (by omega)
    have hms := memStartCell_le_usedTapeLen R W mem.length hW
    omega
  have hmHit : 1 + row * regColStride R + (R + 1) < T := by
    have hm := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := 0)
      (by omega) (by omega)
    have hms := memStartCell_le_usedTapeLen R W mem.length hW
    have hmul : (row + 1) * regColStride R = row * regColStride R + regColStride R := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hreadHit : wt ⟨1 + row * regColStride R + (R + 1), hkHit⟩ = WorkSym.one := by
    rw [workTapeExtInv_read_reg hinv hW (by omega) (by omega)]
    unfold regBlockSym
    rw [dif_neg (by omega), dif_neg (by omega), if_pos ⟨hrow, rfl⟩]
  have htr0 : compileWordInstr prog.length pc ins (11 * regColStride R + 19)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨1 + row * regColStride R + (R + 1), hkHit⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (11 * regColStride R + 20)⟩ := by
    rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega), hreadHit]
    unfold compileMemCopy
    rw [if_neg (by omega), if_pos rfl]; rfl
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc
    (11 * regColStride R + 19) dh wh (1 + row * regColStride R + (R + 1)) wt hpc (by omega)
    ins hins hkHit ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (11 * regColStride R + 20)⟩
    htr0.symm dh wh (1 + (row + 1) * regColStride R)
    (stepHead_stay _ _) (stepHead_stay _ _)
    (by rw [stepHead_right hmHit]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)
  rw [show Function.update wt ⟨1 + row * regColStride R + (R + 1), hkHit⟩ WorkSym.one = wt from
    by ext i; by_cases hi : i = ⟨1 + row * regColStride R + (R + 1), hkHit⟩ <;>
      simp [Function.update, hi, hreadHit]] at hst0
  have hwalkM := runVM_subWalkToMem prog hr dataBits M witBits wLen
    (base := 11 * regColStride R + 20) (nextSub := 13 * regColStride R + 20) hpc
    (by omega) (by omega) ins hins regs mem (some row) (fun j t => j = idx ∧ t ≤ row) wt hinv
    hW hT
    (fun s hs1 hs2 ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega)]
      unfold compileMemCopy compileMemCopyLoad
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_pos (by omega : s < 13 * regColStride R + 20)])
    dh wh (row + 1) r0 (by omega) (by
      have hle : (W - (row + 1)) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
        have h1 : W - (row + 1) + 1 ≤ W + 1 := by omega
        have := Nat.mul_le_mul_right (regColStride R) h1
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      rw [Nat.succ_eq_add_one] at hr0; omega)
  set remM := r0 - ((W - (row + 1)) * regColStride R + regColStride R)
  have hmemAccBound : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ remM := by
    have h1 : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ mem.length * (3 * (W + 1)) := by
      have hidx1 : idx + 1 ≤ mem.length := hidx
      have := Nat.mul_le_mul_right (3 * (W + 1)) hidx1
      rw [Nat.add_mul, Nat.one_mul] at this
      have hr2 : (row + 2) * 3 ≤ 3 * (W + 1) := by nlinarith
      omega
    have hle : (W - (row + 1)) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (show W - (row + 1) + 1 ≤ W + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hmU := memStartCell_le_usedTapeLen R W mem.length hW
    rw [Nat.succ_eq_add_one] at hr0
    dsimp only [remM]; omega
  have hmemAcc := runVM_subMemAccess prog hr dataBits M witBits wLen
    (base := 13 * regColStride R + 20)
    (mode := 0) (on0 := 13 * regColStride R + 30) (on1 := 13 * regColStride R + 31) hpc
    (by omega) ins hins regs mem (some row) (fun j t => j = idx ∧ t ≤ row) wt hinv hW hT
    (fun s hs1 hs2 ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega)]
      unfold compileMemCopy compileMemCopyLoad
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
        if_pos (by omega : s < 13 * regColStride R + 30)])
    idx row hidx hrow (fun k hk => by simp [show k ≠ idx by omega]) (by simp)
    (fun t ht1 ht2 => by simp; omega) (by simp) dh wh remM hmemAccBound
  rcases hmemAcc with ⟨wtA, hinvA, heqA⟩
  rw [if_pos rfl] at heqA hinvA
  have hinvA' : WordTapeExtInv W regs mem (some row) (fun j t => j = idx ∧ t ≤ row + 1) wtA := by
    apply workTapeExtInv_congr_mMark hinvA
    intro j t _ _
    by_cases hj : j = idx
    · subst hj
      by_cases ht : t = row + 1
      · simp [ht]
      · simp [ht, show t ≤ row + 1 ↔ t ≤ row by omega]
    · simp [hj]
  set bitB := (mem[idx]'hidx).testBit row
  set bit := wBoolIdx bitB
  have hbitLe : bit ≤ 1 := by
    by_cases hb : bitB = true
    · simp [bit, wBoolIdx, hb]
    · simp [bit, wBoolIdx, Bool.eq_false_iff.mpr hb]
  have htgtEq : (if bitB then 13 * regColStride R + 31 else 13 * regColStride R + 30) =
      13 * regColStride R + 30 + bit := by
    by_cases hb : bitB = true
    · simp [bit, wBoolIdx, hb]
    · simp [bit, wBoolIdx, Bool.eq_false_iff.mpr hb]
  rw [htgtEq] at heqA
  set remA := remM - (idx * (3 * (W + 1)) + (row + 2) * 3)
  set accPos := memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1)
  have haccPosLt : accPos < usedTapeLen R W mem.length := by
    have hmemOff : idx * (3 * (W + 1)) + (row + 1) * 3 + 1 < mem.length * (3 * (W + 1)) := by
      have := Nat.mul_le_mul_right (3 * (W + 1)) (show idx + 1 ≤ mem.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (row + 1) * 3 + 1 < 3 * (W + 1) := by omega
      omega
    dsimp only [accPos]; rw [hU]; omega
  have haccBound : accPos ≤ remA := by
    have hle : (W - (row + 1)) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (show W - (row + 1) + 1 ≤ W + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h1 : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ usedTapeLen R W mem.length := by
      have := Nat.mul_le_mul_right (3 * (W + 1)) (show idx + 1 ≤ mem.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (row + 2) * 3 ≤ 3 * (W + 1) := by omega
      rw [hU]; omega
    rw [Nat.succ_eq_add_one] at hr0
    dsimp only [remA, remM]; omega
  have hwalkRet := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
    (sub := 13 * regColStride R + 30 + bit) hpc (by omega) ins hins regs mem (some row)
    (fun j t => j = idx ∧ t ≤ row + 1) wtA hinvA'
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (13 * regColStride R + 32 + bit * regColStride R)⟩
    (fun ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega)]
      unfold compileMemCopy compileMemCopyLoad
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only
      rw [show 13 * regColStride R + 30 + bit - (13 * regColStride R + 30) = bit by omega]
      split_ifs with hw
      · subst hw; rfl
      · rfl)
    dh wh accPos remA haccPosLt haccBound
  set remR := remA - accPos
  obtain ⟨rR, hrR⟩ := Nat.exists_eq_succ_of_ne_zero (by
    have hle : (W - (row + 1)) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (show W - (row + 1) + 1 ≤ W + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h1 : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ usedTapeLen R W mem.length := by
      have := Nat.mul_le_mul_right (3 * (W + 1)) (show idx + 1 ≤ mem.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (row + 2) * 3 ≤ 3 * (W + 1) := by omega
      rw [hU]; omega
    rw [Nat.succ_eq_add_one] at hr0
    dsimp only [remR, remA, remM]; omega : remR ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by
    have := memStartCell_le_usedTapeLen R W mem.length hW
    have : 1 ≤ memStartCell R W := by unfold memStartCell; omega
    omega
  have htrR : compileWordInstr prog.length pc ins (13 * regColStride R + 30 + bit)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wtA ⟨0, hk0⟩) =
      ⟨wtA ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (13 * regColStride R + 32 + bit * regColStride R)⟩ := by
    rw [compileMemCopy_of_sub ins addr rVal next false (Or.inl ⟨rfl, hinsEq⟩) (by omega),
      workTapeExtInv_read_zero hinvA']
    unfold compileMemCopy compileMemCopyLoad
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    dsimp only
    rw [show 13 * regColStride R + 30 + bit - (13 * regColStride R + 30) = bit by omega,
      if_pos rfl]
  have hstR := runVM_subStep prog hr dataBits M witBits wLen rR pc
    (13 * regColStride R + 30 + bit) dh wh 0 wtA hpc (by omega) ins hins hk0
    ⟨wtA ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (13 * regColStride R + 32 + bit * regColStride R)⟩
    htrR.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  rw [Function.update_eq_self] at hstR
  have hfindBound : (row + 1) * regColStride R ≤ rR := by
    have hle : (W - (row + 1)) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (show W - (row + 1) + 1 ≤ W + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h1 : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ usedTapeLen R W mem.length := by
      have := Nat.mul_le_mul_right (3 * (W + 1)) (show idx + 1 ≤ mem.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (row + 2) * 3 ≤ 3 * (W + 1) := by omega
      rw [hU]; omega
    have hr1 : (row + 1) * regColStride R ≤ (W + 1) * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_eq_add_one] at hr0 hrR
    dsimp only [remR, remA, remM] at hrR; omega
  have hfind := runVM_memCopy_loadFindRow prog hr dataBits M witBits wLen ins hpc hins
    addr rVal next hinsEq regs mem (fun j t => j = idx ∧ t ≤ row + 1) wtA row bit hrow hbitLe
    hinvA' hW hT dh wh rR hfindBound
  set remF := rR - (row + 1) * regColStride R
  have hwriteBound : R + 1 ≤ remF := by
    have hle : (W - (row + 1)) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (show W - (row + 1) + 1 ≤ W + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h1 : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ usedTapeLen R W mem.length := by
      have := Nat.mul_le_mul_right (3 * (W + 1)) (show idx + 1 ≤ mem.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (row + 2) * 3 ≤ 3 * (W + 1) := by omega
      rw [hU]; omega
    have hr1 : (row + 1) * regColStride R + (R + 1) ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (by omega : row + 1 + 1 ≤ W + 1)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [Nat.succ_eq_add_one] at hr0 hrR
    dsimp only [remF, remR, remA, remM]; omega
  rcases runVM_memCopy_loadWriteRow prog hr dataBits M witBits wLen ins hpc hins
      addr rVal next hinsEq regs mem (fun j t => j = idx ∧ t ≤ row + 1) wtA row bit hrow hbitLe
      hinvA' hW hT dh wh remF hwriteBound with ⟨wt', hinv', heqW⟩
  have hdecEq : decide (bit = 1) = bitB := by
    by_cases hb : bitB = true
    · simp [bit, wBoolIdx, hb]
    · simp [bit, wBoolIdx, Bool.eq_false_iff.mpr hb]
  rw [hdecEq] at hinv'
  let steps := 1 + ((W - (row + 1)) * regColStride R + regColStride R) +
    (idx * (3 * (W + 1)) + (row + 2) * 3) + accPos + 1 + (row + 1) * regColStride R + (R + 1)
  have hstepsLe : steps ≤ 2 * usedTapeLen R W mem.length + 2 * (W + 1) * regColStride R + 4 := by
    have hle : (W - (row + 1)) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (show W - (row + 1) + 1 ≤ W + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h1 : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ usedTapeLen R W mem.length := by
      have := Nat.mul_le_mul_right (3 * (W + 1)) (show idx + 1 ≤ mem.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (row + 2) * 3 ≤ 3 * (W + 1) := by omega
      rw [hU]; omega
    have hr1 : (row + 1) * regColStride R + (R + 1) ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (by omega : row + 1 + 1 ≤ W + 1)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    dsimp only [steps]; rw [Nat.mul_assoc 2 (W + 1) (regColStride R)]; omega
  refine ⟨wt', steps, hstepsLe, hinv', ?_⟩
  rw [Nat.succ_eq_add_one] at hr0 hrR
  have hremEq : remF - (R + 1) = rem - steps := by
    dsimp only [steps, remF, remR, remA, remM]; omega
  dsimp only at hst0
  rw [hr0, hst0, hwalkM, heqA, hwalkRet, hrR, hstR, hfind, heqW, hremEq, ← hr0]

private lemma runVM_memCopy_storeReadLoop {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr rVal : Fin R) (next : ℕ) (hinsEq : ins = WordInstr.memStore addr rVal next)
    (regs : Fin R → ℕ) (mem : List ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (row : ℕ) (hrow : row < W)
    (hinv : WordTapeExtInv W regs mem (some row) mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T) (dh wh : ℕ) :
    ∀ (col remL bit : ℕ), col ≤ R → bit ≤ 1 → col + 1 ≤ remL →
      (col < 1 + rVal.val → bit = wBoolIdx ((regs rVal).testBit row)) →
      (1 + rVal.val ≤ col → bit = 0) →
      let bitFinal := wBoolIdx ((regs rVal).testBit row)
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen remL
        ⟨pc * wordStride R + (17 * regColStride R + 32 + bit * regColStride R + col), dh, wh,
          1 + row * regColStride R + col, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (remL - (col + 1))
        ⟨pc * wordStride R + (19 * regColStride R + 32 + bitFinal * (2 * regColStride R)),
          dh, wh, 1 + row * regColStride R, wt⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hS := memCopy_lt_stride (R := R)
  intro col
  induction col with
  | zero =>
    intro remL bit _ hbit hremL hlt _
    have hbitEq : bit = wBoolIdx ((regs rVal).testBit row) := hlt (by omega)
    obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remL ≠ 0)
    have hk : 1 + row * regColStride R < T + 1 := by
      have hm := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0)
        (le_of_lt hrow) (by omega)
      have hms := memStartCell_le_usedTapeLen R W mem.length hW
      omega
    have hbitC : bit * regColStride R ≤ regColStride R := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit with rfl | rfl <;> simp
    have htr : compileWordInstr prog.length pc ins
        (17 * regColStride R + 32 + bit * regColStride R + 0)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R, hk⟩) =
        ⟨wt ⟨1 + row * regColStride R, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          pc * wordStride R + (19 * regColStride R + 32 +
            wBoolIdx ((regs rVal).testBit row) * (2 * regColStride R))⟩ := by
      rw [compileMemCopy_of_sub ins addr rVal next true (Or.inr ⟨rfl, hinsEq⟩) (by omega)]
      unfold compileMemCopy compileMemCopyStore
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_pos (by omega)]
      dsimp only
      have hsub : 17 * regColStride R + 32 + bit * regColStride R + 0 -
          (17 * regColStride R + 32) = bit * regColStride R + 0 := by omega
      have hdiv : (bit * regColStride R + 0) / regColStride R = bit := by
        rw [Nat.add_zero, Nat.mul_div_cancel _ (by omega)]
      have hmod : (bit * regColStride R + 0) % regColStride R = 0 := by
        rw [Nat.add_zero, Nat.mul_mod_left]
      rw [hsub, hdiv, hmod, if_pos rfl, if_neg (by omega), ← hbitEq]
    have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc
      (17 * regColStride R + 32 + bit * regColStride R + 0) dh wh
      (1 + row * regColStride R) wt hpc (by omega) ins hins hk
      ⟨wt ⟨1 + row * regColStride R, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        pc * wordStride R + (19 * regColStride R + 32 +
          wBoolIdx ((regs rVal).testBit row) * (2 * regColStride R))⟩
      htr.symm dh wh (1 + row * regColStride R)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
    rw [Function.update_eq_self] at hst
    rw [Nat.succ_eq_add_one] at hr0
    simp only [Nat.add_zero] at hst ⊢
    rw [hr0, hst]; congr 1
  | succ c' ih =>
    intro remL bit hcol hbit hremL hlt hge
    obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remL ≠ 0)
    have hk : 1 + row * regColStride R + (c' + 1) < T + 1 := by
      have hm := regCell_lt_memStart (R := R) (W := W) (row := row) (col := c' + 1)
        (le_of_lt hrow) (by omega)
      have hms := memStartCell_le_usedTapeLen R W mem.length hW
      omega
    have hmPos : 0 < 1 + row * regColStride R + (c' + 1) := by omega
    have hdiv : (bit * regColStride R + (c' + 1)) / regColStride R = bit := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (bit * regColStride R + (c' + 1)) % regColStride R = c' + 1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    let bit' := if c' + 1 = 1 + rVal.val then wBoolIdx ((regs rVal).testBit row) else bit
    have hbit'Le : bit' ≤ 1 := by
      by_cases hh : c' + 1 = 1 + rVal.val
      · simp only [bit', hh, ↓reduceIte]; cases (regs rVal).testBit row <;> simp [wBoolIdx]
      · simp only [bit', hh, ↓reduceIte]; exact hbit
    have hbitC : bit * regColStride R ≤ regColStride R := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit with rfl | rfl <;> simp
    have hbit'C : bit' * regColStride R ≤ regColStride R := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit'Le with h0 | h1
      · simp [h0]
      · simp [h1]
    have htr : compileWordInstr prog.length pc ins
        (17 * regColStride R + 32 + bit * regColStride R + (c' + 1))
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R + (c' + 1), hk⟩) =
        ⟨wt ⟨1 + row * regColStride R + (c' + 1), hk⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + (17 * regColStride R + 32 + bit' * regColStride R + c')⟩ := by
      rw [compileMemCopy_of_sub ins addr rVal next true (Or.inr ⟨rfl, hinsEq⟩) (by omega)]
      unfold compileMemCopy compileMemCopyStore
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_pos (by omega)]
      dsimp only
      rw [show 17 * regColStride R + 32 + bit * regColStride R + (c' + 1) -
        (17 * regColStride R + 32) = bit * regColStride R + (c' + 1) by omega,
        hdiv, hmod, if_neg (by omega)]
      by_cases hh : c' + 1 = 1 + rVal.val
      · have hread : wt ⟨1 + row * regColStride R + (c' + 1), hk⟩ =
            boolToWorkSym ((regs rVal).testBit row) := by
          rw [workTapeExtInv_read_reg hinv hW (by omega) (by omega)]
          unfold regBlockSym
          have hfin : (⟨c' + 1 - 1, by omega⟩ : Fin R) = rVal := Fin.ext (by simp; omega)
          rw [dif_neg (by omega), dif_pos (by omega), if_pos hrow, hfin]
        have hif : (if wt ⟨1 + row * regColStride R + (c' + 1), hk⟩ = WorkSym.one then 1 else 0) =
            wBoolIdx ((regs rVal).testBit row) := by
          rw [hread]; cases (regs rVal).testBit row <;> simp [wBoolIdx, boolToWorkSym]
        rw [if_pos hh, hif]
        simp only [bit', hh, ↓reduceIte, Nat.add_assoc]
        congr 1; omega
      · rw [if_neg hh]
        simp only [bit', hh, ↓reduceIte, Nat.add_assoc]
        congr 1
    have hst := runVM_subStep prog hr dataBits M witBits wLen r0 pc
      (17 * regColStride R + 32 + bit * regColStride R + (c' + 1)) dh wh
      (1 + row * regColStride R + (c' + 1)) wt hpc (by omega) ins hins hk
      ⟨wt ⟨1 + row * regColStride R + (c' + 1), hk⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (17 * regColStride R + 32 + bit' * regColStride R + c')⟩
      htr.symm dh wh (1 + row * regColStride R + c')
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hmPos)
    rw [Function.update_eq_self] at hst
    have hih := ih r0 bit' (by omega) hbit'Le (by rw [Nat.succ_eq_add_one] at hr0; omega)
      (fun hc => by
        by_cases hh : c' + 1 = 1 + rVal.val
        · simp [bit', hh]
        · simp [bit', hh, hlt (by omega)])
      (fun hc => by
        have hh : c' + 1 ≠ 1 + rVal.val := by omega
        simp [bit', hh, hge (by omega)])
    rw [Nat.succ_eq_add_one] at hr0
    rw [hr0, hst, hih]; congr 1; omega

private lemma runVM_memCopy_storeRow {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr rVal : Fin R) (next : ℕ) (hinsEq : ins = WordInstr.memStore addr rVal next)
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (idx row : ℕ) (hidx : idx < mem.length) (hrow : row < W)
    (hinv : WordTapeExtInv W regs mem (some row) (fun j t => j = idx ∧ t ≤ row) wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T) (dh wh rem : ℕ)
    (hrem : usedTapeLen R W mem.length + (W + 1) * regColStride R + regColStride R + 2 ≤ rem) :
    let mem' := mem.set idx (setBitNat (mem[idx]'hidx) row ((regs rVal).testBit row))
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ usedTapeLen R W mem.length + (W + 1) * regColStride R + regColStride R + 2 ∧
      WordTapeExtInv W regs mem' (some row) (fun j t => j = idx ∧ t ≤ row + 1) wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (11 * regColStride R + 19), dh, wh,
          1 + row * regColStride R + (R + 1), wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + (23 * regColStride R + 52), dh, wh,
          memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1), wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hS := memCopy_lt_stride (R := R)
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hkHit : 1 + row * regColStride R + (R + 1) < T + 1 := by
    have hm := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
      (le_of_lt hrow) (by omega)
    have hms := memStartCell_le_usedTapeLen R W mem.length hW
    omega
  have hmHit : 0 < 1 + row * regColStride R + (R + 1) := by omega
  have hreadHit : wt ⟨1 + row * regColStride R + (R + 1), hkHit⟩ = WorkSym.one := by
    rw [workTapeExtInv_read_reg hinv hW (by omega) (by omega)]
    unfold regBlockSym
    rw [dif_neg (by omega), dif_neg (by omega), if_pos ⟨hrow, rfl⟩]
  have htr0 : compileWordInstr prog.length pc ins (11 * regColStride R + 19)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨1 + row * regColStride R + (R + 1), hkHit⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (17 * regColStride R + 32 + R)⟩ := by
    rw [compileMemCopy_of_sub ins addr rVal next true (Or.inr ⟨rfl, hinsEq⟩) (by omega), hreadHit]
    unfold compileMemCopy
    rw [if_neg (by omega), if_pos rfl, if_pos rfl]
    dsimp only; rw [show regColStride R - 2 = R by omega]
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc
    (11 * regColStride R + 19) dh wh (1 + row * regColStride R + (R + 1)) wt hpc (by omega)
    ins hins hkHit ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
      pc * wordStride R + (17 * regColStride R + 32 + R)⟩
    htr0.symm dh wh (1 + row * regColStride R + R)
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hmHit)
  rw [show Function.update wt ⟨1 + row * regColStride R + (R + 1), hkHit⟩ WorkSym.one = wt from
    by ext i; by_cases hi : i = ⟨1 + row * regColStride R + (R + 1), hkHit⟩ <;>
      simp [Function.update, hi, hreadHit]] at hst0
  have hreadLoop := runVM_memCopy_storeReadLoop prog hr dataBits M witBits wLen ins hpc hins
    addr rVal next hinsEq regs mem (fun j t => j = idx ∧ t ≤ row) wt row hrow hinv hW hT
    dh wh R r0 0 (le_refl R) (by omega) (by rw [Nat.succ_eq_add_one] at hr0; omega)
    (fun hc => by have := rVal.isLt; omega) (fun _ => rfl)
  simp only [Nat.zero_mul, Nat.add_zero] at hreadLoop
  set bitB := (regs rVal).testBit row
  set bit := wBoolIdx bitB
  have hbitLe : bit ≤ 1 := by
    by_cases hb : bitB = true
    · simp [bit, wBoolIdx, hb]
    · simp [bit, wBoolIdx, Bool.eq_false_iff.mpr hb]
  have hbit2C : bit * (2 * regColStride R) ≤ 2 * regColStride R := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbitLe with h0 | h1
    · simp [h0]
    · simp [h1]
  set remR := r0 - (R + 1)
  have hwalkM := runVM_subWalkToMem prog hr dataBits M witBits wLen
    (base := 19 * regColStride R + 32 + bit * (2 * regColStride R))
    (nextSub := 23 * regColStride R + 32 + bit * 10) hpc
    (by omega) (by omega)
    ins hins regs mem (some row) (fun j t => j = idx ∧ t ≤ row) wt hinv hW hT
    (fun s hs1 hs2 ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next true (Or.inr ⟨rfl, hinsEq⟩) (by omega)]
      unfold compileMemCopy compileMemCopyStore
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hsub : s - (19 * regColStride R + 32) = bit * (2 * regColStride R) +
          (s - (19 * regColStride R + 32 + bit * (2 * regColStride R))) := by
        omega
      have hdiv : (s - (19 * regColStride R + 32)) / (2 * regColStride R) = bit := by
        rw [hsub, Nat.mul_comm bit (2 * regColStride R), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by rw [Nat.mul_comm (2 * regColStride R) bit]; omega), Nat.add_zero]
      rw [hdiv])
    dh wh row remR (le_of_lt hrow) (by
      have hle : (W - row) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
        have := Nat.mul_le_mul_right (regColStride R) (show W - row + 1 ≤ W + 1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      rw [Nat.succ_eq_add_one] at hr0
      dsimp only [remR]; omega)
  set remM := remR - ((W - row) * regColStride R + regColStride R)
  let mode : Fin 3 := if bit = 1 then 2 else 1
  have hmodeVal : decide (mode = 2) = bitB := by
    by_cases hb : bitB = true
    · simp [mode, bit, wBoolIdx, hb]
    · simp [mode, bit, wBoolIdx, Bool.eq_false_iff.mpr hb]
  have hmodeNe : mode ≠ 0 := by
    by_cases hb : bitB = true
    · simp [mode, bit, wBoolIdx, hb]
    · simp [mode, bit, wBoolIdx, Bool.eq_false_iff.mpr hb]
  have haccBound : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ remM := by
    have hle : (W - row) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (show W - row + 1 ≤ W + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h1 : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ usedTapeLen R W mem.length := by
      have := Nat.mul_le_mul_right (3 * (W + 1)) (show idx + 1 ≤ mem.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (row + 2) * 3 ≤ 3 * (W + 1) := by omega
      have hmU := memStartCell_le_usedTapeLen R W mem.length hW
      rw [hU]; omega
    rw [Nat.succ_eq_add_one] at hr0
    dsimp only [remM, remR]; omega
  have hmemAcc := runVM_subMemAccess prog hr dataBits M witBits wLen
    (base := 23 * regColStride R + 32 + bit * 10)
    (mode := mode) (on0 := 23 * regColStride R + 52) (on1 := 23 * regColStride R + 52) hpc
    (by omega)
    ins hins regs mem (some row) (fun j t => j = idx ∧ t ≤ row) wt hinv hW hT
    (fun s hs1 hs2 ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next true (Or.inr ⟨rfl, hinsEq⟩) (by omega)]
      unfold compileMemCopy compileMemCopyStore
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega)]
      dsimp only
      have hsub : s - (23 * regColStride R + 32) =
          bit * 10 + (s - (23 * regColStride R + 32 + bit * 10)) := by omega
      have hdiv : (s - (23 * regColStride R + 32)) / 10 = bit := by
        rw [hsub, Nat.mul_comm bit 10, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hdiv])
    idx row hidx hrow (fun k hk => by simp [show k ≠ idx by omega]) (by simp)
    (fun t ht1 ht2 => by simp; omega) (by simp) dh wh remM haccBound
  rcases hmemAcc with ⟨wt', hinv', heqA⟩
  rw [if_neg hmodeNe] at hinv' heqA
  rw [hmodeVal] at hinv'
  have hinv'' : WordTapeExtInv W regs
      (mem.set idx (setBitNat (mem[idx]'hidx) row ((regs rVal).testBit row)))
      (some row) (fun j t => j = idx ∧ t ≤ row + 1) wt' := by
    apply workTapeExtInv_congr_mMark hinv'
    intro j t _ _
    by_cases hj : j = idx
    · subst hj
      by_cases ht : t = row + 1
      · simp [ht]
      · simp [ht, show t ≤ row + 1 ↔ t ≤ row by omega]
    · simp [hj]
  let steps := 1 + (R + 1) + ((W - row) * regColStride R + regColStride R) +
    (idx * (3 * (W + 1)) + (row + 2) * 3)
  have hstepsLe : steps ≤ usedTapeLen R W mem.length + (W + 1) * regColStride R +
      regColStride R + 2 := by
    have hle : (W - row) * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (show W - row + 1 ≤ W + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h1 : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ usedTapeLen R W mem.length := by
      have := Nat.mul_le_mul_right (3 * (W + 1)) (show idx + 1 ≤ mem.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (row + 2) * 3 ≤ 3 * (W + 1) := by omega
      have hmU := memStartCell_le_usedTapeLen R W mem.length hW
      rw [hU]; omega
    dsimp only [steps]; omega
  refine ⟨wt', steps, hstepsLe, hinv'', ?_⟩
  rw [Nat.succ_eq_add_one] at hr0
  have hremEq : remM - (idx * (3 * (W + 1)) + (row + 2) * 3) = rem - steps := by
    dsimp only [steps, remM, remR]; omega
  dsimp only at hst0 hreadLoop
  rw [hr0, hst0, hreadLoop, hwalkM, heqA, hremEq, ← hr0]

private lemma runVM_memCopy_advRow {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr rVal : Fin R) (next : ℕ) (isStore : Bool)
    (hkind : (isStore = false ∧ ins = WordInstr.memLoad rVal addr next) ∨
      (isStore = true ∧ ins = WordInstr.memStore addr rVal next))
    (regs : Fin R → ℕ) (mem : List ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (row pos : ℕ) (hrow : row < W)
    (hpos : pos < usedTapeLen R W mem.length)
    (hinv : WordTapeExtInv W regs mem (some row) mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T) (dh wh rem : ℕ)
    (hrem : usedTapeLen R W mem.length + (W + 1) * (regColStride R + 2) +
      regColStride R + 4 ≤ rem) :
    let mRow' := if row + 1 < W then some (row + 1) else none
    let targetSub := if row + 1 < W then 11 * regColStride R + 19 else 24 * regColStride R + 53
    let targetHead := if row + 1 < W then 1 + (row + 1) * regColStride R + (R + 1)
      else 1 + W * regColStride R
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ usedTapeLen R W mem.length + (W + 1) * (regColStride R + 2) +
        regColStride R + 4 ∧
      WordTapeExtInv W regs mem mRow' mMark wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (23 * regColStride R + 52), dh, wh, pos, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + targetSub, dh, wh, targetHead, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hS := memCopy_lt_stride (R := R)
  have hwalkL := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
    (sub := 23 * regColStride R + 52) hpc (by omega) ins hins regs mem (some row) mMark wt hinv
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (23 * regColStride R + 53)⟩
    (fun ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega) ds ws wks]
      unfold compileMemCopy compileMemCopyDone
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos rfl]
      split_ifs with hw
      · subst hw; rfl
      · rfl)
    dh wh pos rem hpos (by omega)
  set rem1 := rem - pos
  obtain ⟨r1, hr1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by
    have hm := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1)
      (by omega) (by omega)
    have hms := memStartCell_le_usedTapeLen R W mem.length hW
    omega
  have htr1 : compileWordInstr prog.length pc ins (23 * regColStride R + 52)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (23 * regColStride R + 53)⟩ := by
    rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega),
      workTapeExtInv_read_zero hinv]
    unfold compileMemCopy compileMemCopyDone
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos rfl, if_pos rfl]
  have hst1 := runVM_subStep prog hr dataBits M witBits wLen r1 pc
    (23 * regColStride R + 52) dh wh 0 wt hpc (by omega) ins hins hk0
    ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (23 * regColStride R + 53)⟩
    htr1.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  rw [Function.update_eq_self] at hst1
  have hwalkR := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins (R + 1)
    (fun i => 23 * regColStride R + 53 + i) (fun i hi => by omega)
    (fun i hi ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega)]
      unfold compileMemCopy compileMemCopyDone
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
      dsimp only
      rw [if_pos (by omega)]
      rw [show 23 * regColStride R + 53 + (i + 1) = 23 * regColStride R + 53 + i + 1 by omega])
    dh wh 1 r1 (by
      have hm := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1)
        (by omega) (by omega)
      have hms := memStartCell_le_usedTapeLen R W mem.length hW
      omega)
    (by rw [Nat.succ_eq_add_one] at hr1; dsimp only [rem1] at hr1; omega) wt
  set rem2 := r1 - (R + 1)
  obtain ⟨r2, hr2⟩ := Nat.exists_eq_succ_of_ne_zero (by
    rw [Nat.succ_eq_add_one] at hr1; dsimp only [rem2, rem1] at *; omega : rem2 ≠ 0)
  have hkMark : 1 + (R + 1) < T + 1 := by
    have hm := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1)
      (by omega) (by omega)
    have hms := memStartCell_le_usedTapeLen R W mem.length hW
    omega
  have htr2 : compileWordInstr prog.length pc ins (23 * regColStride R + 53 + (R + 1))
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨1 + (R + 1), hkMark⟩) =
      ⟨wt ⟨1 + (R + 1), hkMark⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        pc * wordStride R + (9 * regColStride R + 17)⟩ := by
    rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega)]
    unfold compileMemCopy compileMemCopyDone
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]
    dsimp only
    rw [if_neg (by omega)]
  have hst2 := runVM_subStep prog hr dataBits M witBits wLen r2 pc
    (23 * regColStride R + 53 + (R + 1)) dh wh (1 + (R + 1)) wt hpc (by omega) ins hins hkMark
    ⟨wt ⟨1 + (R + 1), hkMark⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
      pc * wordStride R + (9 * regColStride R + 17)⟩
    htr2.symm dh wh (1 + (R + 1)) (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
  rw [Function.update_eq_self] at hst2
  have hadvBound : row * (regColStride R + 1) + (regColStride R + 2) ≤ r2 := by
    have h1 : row * (regColStride R + 1) + (regColStride R + 2) ≤
        (W + 1) * (regColStride R + 2) := by
      have hle : row * (regColStride R + 1) + (regColStride R + 2) ≤
          row * (regColStride R + 2) + (regColStride R + 2) := by
        have := Nat.mul_le_mul_left row (by omega : regColStride R + 1 ≤ regColStride R + 2)
        omega
      have := Nat.mul_le_mul_right (regColStride R + 2) (by omega : row + 1 ≤ W + 1)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [Nat.succ_eq_add_one] at hr1 hr2
    dsimp only [rem2, rem1] at hr2; omega
  rcases runVM_subAdvMark_from_row0 prog hr dataBits M witBits wLen
      (base := 9 * regColStride R + 17) (onHit := 11 * regColStride R + 19)
      (onDone := 24 * regColStride R + 53) hpc (by omega) (by omega) (by omega) ins hins
      regs mem mMark wt row hinv (Fin.pos rVal) hW hrow hT
      (fun s hs1 hs2 ds ws wks => by
        rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega)]
        unfold compileMemCopy compileMemCopyInit
        rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [show 8 * regColStride R + 16 + regColStride R + 1 = 9 * regColStride R + 17 by omega,
          show 9 * regColStride R + 17 + 2 * regColStride R + 2 = 11 * regColStride R + 19 by
            omega])
      dh wh r2 hadvBound with ⟨wt', hinv', heqAdv⟩
  let advSteps := row * (regColStride R + 1) +
    if row + 1 < W then regColStride R + 2 else 2
  let steps := pos + 1 + (R + 1) + 1 + advSteps
  have hstepsLe : steps ≤ usedTapeLen R W mem.length + (W + 1) * (regColStride R + 2) +
      regColStride R + 4 := by
    have h1 : advSteps ≤ (W + 1) * (regColStride R + 2) := by
      have hadv1 : advSteps ≤ row * (regColStride R + 1) + (regColStride R + 2) := by
        dsimp only [advSteps]; split_ifs <;> omega
      have hadv2 : row * (regColStride R + 1) + (regColStride R + 2) ≤
          (W + 1) * (regColStride R + 2) := by
        have := Nat.mul_le_mul_left row (by omega : regColStride R + 1 ≤ regColStride R + 2)
        have h2 := Nat.mul_le_mul_right (regColStride R + 2) (by omega : row + 1 ≤ W + 1)
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      omega
    dsimp only [steps]; omega
  refine ⟨wt', steps, hstepsLe, hinv', ?_⟩
  rw [Nat.succ_eq_add_one] at hr1 hr2
  have hremEq : r2 - advSteps = rem - steps := by
    dsimp only [steps, rem2, rem1] at *; omega
  dsimp only at hst1 hst2 heqAdv
  rw [hwalkL, hr1, hst1, hwalkR, show 1 + (R + 1) = 1 + (R + 1) from rfl, hr2, hst2,
    heqAdv, hremEq]

private lemma runVM_memCopy_loop {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr rVal : Fin R) (next : ℕ) (isStore : Bool)
    (hkind : (isStore = false ∧ ins = WordInstr.memLoad rVal addr next) ∨
      (isStore = true ∧ ins = WordInstr.memStore addr rVal next))
    (regs0 : Fin R → ℕ) (mem0 : List ℕ) (idx : ℕ) (hidx : idx < mem0.length)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem0.length ≤ T)
    (dh wh : ℕ) :
    ∀ (d row remL : ℕ) (wtL : Fin (T + 1) → WorkSym),
      W - row = d → row < W →
      (let regsCur := if isStore then regs0
         else Function.update regs0 rVal (blendBits row (mem0[idx]'hidx) (regs0 rVal))
       let memCur := if isStore then
         mem0.set idx (blendBits row (regs0 rVal) (mem0[idx]'hidx))
         else mem0
       WordTapeExtInv W regsCur memCur (some row) (fun j t => j = idx ∧ t ≤ row) wtL) →
      d * (3 * usedTapeLen R W mem0.length + 4 * (W + 1) * (regColStride R + 2) + 12) ≤ remL →
      let regsEnd := if isStore then regs0
        else Function.update regs0 rVal (blendBits W (mem0[idx]'hidx) (regs0 rVal))
      let memEnd := if isStore then
        mem0.set idx (blendBits W (regs0 rVal) (mem0[idx]'hidx))
        else mem0
      ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
        steps ≤ d * (3 * usedTapeLen R W mem0.length + 4 * (W + 1) * (regColStride R + 2) + 12) ∧
        WordTapeExtInv W regsEnd memEnd none (fun j t => j = idx ∧ t ≤ W) wt' ∧
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen remL
          ⟨pc * wordStride R + (11 * regColStride R + 19), dh, wh,
            1 + row * regColStride R + (R + 1), wtL⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (remL - steps)
          ⟨pc * wordStride R + (24 * regColStride R + 53), dh, wh,
            1 + W * regColStride R, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  let unit := 3 * usedTapeLen R W mem0.length + 4 * (W + 1) * (regColStride R + 2) + 12
  intro d
  induction d with
  | zero =>
    intro row remL wtL hd hrow
    exfalso; omega
  | succ d' ih =>
    intro row remL wtL hd hrow hinvL hremL
    rw [Nat.add_mul, Nat.one_mul] at hremL
    have h2WC : 2 * (W + 1) * regColStride R = 2 * ((W + 1) * regColStride R) := by ring
    have h4WC : 4 * (W + 1) * (regColStride R + 2) =
        4 * ((W + 1) * (regColStride R + 2)) := by ring
    have hunit1 : 2 * usedTapeLen R W mem0.length + 2 * (W + 1) * regColStride R + 4 +
        (usedTapeLen R W mem0.length + (W + 1) * (regColStride R + 2) + regColStride R + 4) ≤
        unit := by
      have h1 : (W + 1) * regColStride R ≤ (W + 1) * (regColStride R + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : regColStride R ≤ (W + 1) * (regColStride R + 2) := by
        have := Nat.mul_le_mul_right (regColStride R + 2) (by omega : 1 ≤ W + 1)
        rw [Nat.one_mul] at this; omega
      dsimp only [unit]; omega
    dsimp only [unit] at hunit1
    rcases eq_or_ne isStore false with rfl | hstTrue
    · have hinsEq : ins = WordInstr.memLoad rVal addr next := by
        rcases hkind with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · simp at h
      simp only [Bool.false_eq_true, ↓reduceIte] at hinvL ⊢
      have hrowStep := runVM_memCopy_loadRow prog hr dataBits M witBits wLen ins hpc hins
        addr rVal next hinsEq
        (Function.update regs0 rVal (blendBits row (mem0[idx]'hidx) (regs0 rVal)))
        mem0 wtL idx row hidx hrow hinvL hW hT dh wh remL (by omega)
      rcases hrowStep with ⟨wtMid, rowSteps, hrowLe, hinvMid, heqRow⟩
      have hupEq : Function.update
          (Function.update regs0 rVal (blendBits row (mem0[idx]'hidx) (regs0 rVal))) rVal
          (setBitNat
            (Function.update regs0 rVal (blendBits row (mem0[idx]'hidx) (regs0 rVal)) rVal)
            row ((mem0[idx]'hidx).testBit row)) =
          Function.update regs0 rVal (blendBits (row + 1) (mem0[idx]'hidx) (regs0 rVal)) := by
        rw [Function.update_self, Function.update_idem, blendBits_step]
      rw [hupEq] at hinvMid
      have hadv := runVM_memCopy_advRow prog hr dataBits M witBits wLen ins hpc hins
        addr rVal next false (Or.inl ⟨rfl, hinsEq⟩)
        (Function.update regs0 rVal (blendBits (row + 1) (mem0[idx]'hidx) (regs0 rVal)))
        mem0 (fun j t => j = idx ∧ t ≤ row + 1) wtMid row (row * regColStride R) hrow
        (by
          have hm := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0)
            (le_of_lt hrow) (by omega)
          have hms := memStartCell_le_usedTapeLen R W mem0.length hW
          omega)
        hinvMid hW hT dh wh (remL - rowSteps) (by omega)
      rcases hadv with ⟨wtAdv, advSteps, hadvLe, hinvAdv, heqAdv⟩
      by_cases hlast : row + 1 < W
      · simp only [hlast, ↓reduceIte] at hinvAdv heqAdv
        have hih := ih (row + 1) (remL - rowSteps - advSteps) wtAdv (by omega) hlast
          (by simpa only [Bool.false_eq_true, ↓reduceIte] using hinvAdv)
          (by omega)
        rcases hih with ⟨wt', subSteps, hsubLe, hinv', heqIh⟩
        refine ⟨wt', rowSteps + advSteps + subSteps, ?_, hinv', ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · rw [heqRow, heqAdv, heqIh]; congr 1; omega
      · have hrowEnd : row + 1 = W := by omega
        simp only [hlast, ↓reduceIte] at hinvAdv heqAdv
        rw [hrowEnd] at hinvAdv
        refine ⟨wtAdv, rowSteps + advSteps, ?_, hinvAdv, ?_⟩
        · rw [show d' = 0 by omega, Nat.zero_add, Nat.one_mul]
          clear heqRow heqAdv
          rw [Nat.mul_assoc 2 (W + 1) (regColStride R)] at hrowLe
          have hLleM : (W + 1) * regColStride R ≤ (W + 1) * (regColStride R + 2) :=
            Nat.mul_le_mul_left (W + 1) (by omega)
          have hCleM : regColStride R + 2 ≤ (W + 1) * (regColStride R + 2) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos W)
          omega
        · rw [heqRow, heqAdv, Nat.sub_sub]
    · have hstEq : isStore = true := by cases isStore <;> simp_all
      subst hstEq
      have hinsEq : ins = WordInstr.memStore addr rVal next := by
        rcases hkind with ⟨h, _⟩ | ⟨_, h⟩
        · simp at h
        · exact h
      simp only [↓reduceIte] at hinvL ⊢
      have hlenSet : (mem0.set idx (blendBits row (regs0 rVal) (mem0[idx]'hidx))).length =
          mem0.length := List.length_set
      have hidx' : idx < (mem0.set idx (blendBits row (regs0 rVal) (mem0[idx]'hidx))).length := by
        rw [hlenSet]; exact hidx
      have hLleM : (W + 1) * regColStride R ≤ (W + 1) * (regColStride R + 2) :=
        Nat.mul_le_mul_left (W + 1) (by omega)
      have hCleM : regColStride R + 2 ≤ (W + 1) * (regColStride R + 2) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos W)
      have hrowStep := runVM_memCopy_storeRow prog hr dataBits M witBits wLen ins hpc hins
        addr rVal next hinsEq regs0 (mem0.set idx (blendBits row (regs0 rVal) (mem0[idx]'hidx)))
        wtL idx row hidx' hrow hinvL hW (by rw [hlenSet]; exact hT) dh wh remL (by
          rw [hlenSet]; omega)
      rcases hrowStep with ⟨wtMid, rowSteps, hrowLe, hinvMid, heqRow⟩
      rw [hlenSet] at hrowLe
      have hsetEq : (mem0.set idx (blendBits row (regs0 rVal) (mem0[idx]'hidx))).set idx
          (setBitNat ((mem0.set idx (blendBits row (regs0 rVal) (mem0[idx]'hidx)))[idx]'hidx')
            row ((regs0 rVal).testBit row)) =
          mem0.set idx (blendBits (row + 1) (regs0 rVal) (mem0[idx]'hidx)) := by
        rw [List.getElem_set_self, List.set_set, blendBits_step]
      rw [hsetEq] at hinvMid
      have hlenSet1 : (mem0.set idx (blendBits (row + 1) (regs0 rVal) (mem0[idx]'hidx))).length =
          mem0.length := List.length_set
      have hadv := runVM_memCopy_advRow prog hr dataBits M witBits wLen ins hpc hins
        addr rVal next true (Or.inr ⟨rfl, hinsEq⟩) regs0
        (mem0.set idx (blendBits (row + 1) (regs0 rVal) (mem0[idx]'hidx)))
        (fun j t => j = idx ∧ t ≤ row + 1) wtMid row
        (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1)) hrow
        (by
          rw [hlenSet1, usedTapeLen_eq_of_pos (R := R) (memLen := mem0.length) hW]
          have hmemOff : idx * (3 * (W + 1)) + (row + 1) * 3 + 1 < mem0.length * (3 * (W + 1)) := by
            have := Nat.mul_le_mul_right (3 * (W + 1)) (show idx + 1 ≤ mem0.length by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            have : (row + 1) * 3 + 1 < 3 * (W + 1) := by omega
            omega
          omega)
        hinvMid hW (by rw [hlenSet1]; exact hT) dh wh (remL - rowSteps) (by
          rw [hlenSet1]; omega)
      rcases hadv with ⟨wtAdv, advSteps, hadvLe, hinvAdv, heqAdv⟩
      rw [hlenSet1] at hadvLe
      by_cases hlast : row + 1 < W
      · simp only [hlast, ↓reduceIte] at hinvAdv heqAdv
        have hih := ih (row + 1) (remL - rowSteps - advSteps) wtAdv (by omega) hlast
          (by simpa only [↓reduceIte] using hinvAdv)
          (by omega)
        rcases hih with ⟨wt', subSteps, hsubLe, hinv', heqIh⟩
        refine ⟨wt', rowSteps + advSteps + subSteps, ?_, hinv', ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · rw [heqRow, heqAdv, heqIh]; congr 1; omega
      · have hrowEnd : row + 1 = W := by omega
        simp only [hlast, ↓reduceIte] at hinvAdv heqAdv
        rw [hrowEnd] at hinvAdv
        refine ⟨wtAdv, rowSteps + advSteps, ?_, hinvAdv, ?_⟩
        · rw [show d' = 0 by omega, Nat.zero_add, Nat.one_mul]
          clear heqRow heqAdv
          omega
        · rw [heqRow, heqAdv, Nat.sub_sub]

private lemma runVM_memCopy_cleanup {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr rVal : Fin R) (next : ℕ) (isStore : Bool)
    (hkind : (isStore = false ∧ ins = WordInstr.memLoad rVal addr next) ∨
      (isStore = true ∧ ins = WordInstr.memStore addr rVal next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (idx : ℕ) (hidx : idx < mem.length)
    (hinv : WordTapeExtInv W regs mem none (fun j t => j = idx ∧ t ≤ W) wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T) (dh wh rem : ℕ)
    (hrem : 2 * usedTapeLen R W mem.length + regColStride R + 2 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ 2 * usedTapeLen R W mem.length + regColStride R + 2 ∧
      WordTapeInv W regs mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (24 * regColStride R + 53), dh, wh, 1 + W * regColStride R, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hS := memCopy_lt_stride (R := R)
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hwalkM := runVM_subWalkToMem prog hr dataBits M witBits wLen
    (base := 24 * regColStride R + 53) (nextSub := 26 * regColStride R + 53) hpc
    (by omega) (by omega) ins hins regs mem none (fun j t => j = idx ∧ t ≤ W) wt hinv hW hT
    (fun s hs1 hs2 ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega)]
      unfold compileMemCopy compileMemCopyDone
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)])
    dh wh W rem (le_refl W) (by rw [Nat.sub_self, Nat.zero_mul, Nat.zero_add]; omega)
  simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add] at hwalkM
  set rem1 := rem - regColStride R
  have hunmarkBound : (idx + 1) * (3 * (W + 1)) + 1 ≤ rem1 := by
    have h1 : (idx + 1) * (3 * (W + 1)) ≤ mem.length * (3 * (W + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmU := memStartCell_le_usedTapeLen R W mem.length hW
    have hpos : 1 ≤ memStartCell R W := by unfold memStartCell; omega
    dsimp only [rem1]; rw [hU] at hrem; omega
  have hunmark := runVM_subMemUnmark prog hr dataBits M witBits wLen
    (base := 26 * regColStride R + 53) (retDone := 26 * regColStride R + 61) hpc
    (by omega) ins hins regs mem none (fun j t => j = idx ∧ t ≤ W) wt hinv hW hT
    (fun s hs1 hs2 ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega)]
      unfold compileMemCopy compileMemCopyDone
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])
    idx hidx (fun k hk => by simp [show k ≠ idx by omega]) (by simp) dh wh rem1 hunmarkBound
  rcases hunmark with ⟨wt', hinvU, heqU⟩
  have hinv' : WordTapeInv W regs mem wt' := by
    apply workTapeExtInv_congr_mMark hinvU
    intro j t _ _
    by_cases hj : j = idx
    · simp [hj]
    · simp [hj]
  set rem2 := rem1 - ((idx + 1) * (3 * (W + 1)) + 1)
  set posU := memStartCell R W + (idx + 1) * (3 * (W + 1)) - 1
  have hposULt : posU < usedTapeLen R W mem.length := by
    have h1 : (idx + 1) * (3 * (W + 1)) ≤ mem.length * (3 * (W + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ memStartCell R W := by unfold memStartCell; omega
    dsimp only [posU]; rw [hU]; omega
  have hposUBound : posU ≤ rem2 := by
    have h1 : (idx + 1) * (3 * (W + 1)) ≤ mem.length * (3 * (W + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ memStartCell R W := by unfold memStartCell; omega
    dsimp only [rem2, rem1, posU]; rw [hU] at hrem; omega
  have hwalkRet := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
    (sub := 26 * regColStride R + 61) hpc (by omega) ins hins regs mem none
    (fun _ _ => false) wt' hinv'
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.stay,
      wordTarget (wordStride R) prog.length next⟩
    (fun ds ws wks => by
      rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega)]
      unfold compileMemCopy compileMemCopyDone
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      split_ifs with hw
      · subst hw; rfl
      · rfl)
    dh wh posU rem2 hposULt hposUBound
  set rem3 := rem2 - posU
  obtain ⟨r3, hr3⟩ := Nat.exists_eq_succ_of_ne_zero (by
    have h1 : (idx + 1) * (3 * (W + 1)) ≤ mem.length * (3 * (W + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ memStartCell R W := by unfold memStartCell; omega
    dsimp only [rem3, rem2, rem1, posU]; rw [hU] at hrem; omega : rem3 ≠ 0)
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have htr3 : compileWordInstr prog.length pc ins (26 * regColStride R + 61)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt' ⟨0, hk0⟩) =
      ⟨wt' ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        wordTarget (wordStride R) prog.length next⟩ := by
    rw [compileMemCopy_of_sub ins addr rVal next isStore hkind (by omega),
      workTapeExtInv_read_zero hinv']
    unfold compileMemCopy compileMemCopyDone
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos rfl, if_pos rfl]
  have hst3 := runVM_subStep prog hr dataBits M witBits wLen r3 pc
    (26 * regColStride R + 61) dh wh 0 wt' hpc (by omega) ins hins hk0
    ⟨wt' ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
      wordTarget (wordStride R) prog.length next⟩
    htr3.symm dh wh 0 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
  rw [Function.update_eq_self] at hst3
  let steps := regColStride R + ((idx + 1) * (3 * (W + 1)) + 1) + posU + 1
  have hstepsLe : steps ≤ 2 * usedTapeLen R W mem.length + regColStride R + 2 := by
    have h1 : (idx + 1) * (3 * (W + 1)) ≤ mem.length * (3 * (W + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ memStartCell R W := by unfold memStartCell; omega
    dsimp only [steps, posU]; rw [hU]; omega
  refine ⟨wt', steps, hstepsLe, hinv', ?_⟩
  rw [Nat.succ_eq_add_one] at hr3
  have hremEq : r3 = rem - steps := by
    dsimp only [steps, rem3, rem2, rem1]; omega
  rw [hwalkM, heqU, hwalkRet, hr3, hst3, hremEq]

/-! ## 3. Full `memLoad` and `memStore` Simulation Theorems -/

def wordExecStepBound (R maxW maxMem M wLen : ℕ) : ℕ :=
  let U := usedTapeLen R maxW maxMem
  (maxMem + 2) * (6 * (maxW + 1) * regColStride R + 3 * (maxW + 1) * maxMem + 4 * U + 32) +
    (maxW + 4) * (4 * U + 4 * (maxW + 1) * (regColStride R + 2) + 32) + M + wLen + 64

private lemma memOp_seekLe (R W memLen maxW maxMem idx : ℕ)
    (hW : 1 ≤ W) (hWmax : W ≤ maxW) (hMmax : memLen ≤ maxMem) (hidx : idx < memLen) :
    (idx + 1) * (3 * (W + 1) * regColStride R + 3 * (W + 1) * memLen +
      3 * usedTapeLen R W memLen + 24) ≤
    (maxMem + 2) * (6 * (maxW + 1) * regColStride R + 3 * (maxW + 1) * maxMem +
      4 * usedTapeLen R maxW maxMem + 32) := by
  have hUle : usedTapeLen R W memLen ≤ usedTapeLen R maxW maxMem := by
    rw [usedTapeLen_eq_of_pos (R := R) hW,
      usedTapeLen_eq_of_pos (R := R) (le_trans hW hWmax)]
    unfold memStartCell
    have h1 : (W + 1) * regColStride R ≤ (maxW + 1) * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : memLen * (3 * (W + 1)) ≤ maxMem * (3 * (maxW + 1)) :=
      Nat.mul_le_mul hMmax (by omega)
    omega
  have hs1 : 3 * (W + 1) * regColStride R + 3 * (W + 1) * memLen +
      3 * usedTapeLen R W memLen + 24 ≤
      6 * (maxW + 1) * regColStride R + 3 * (maxW + 1) * maxMem +
      4 * usedTapeLen R maxW maxMem + 32 := by
    have hWC : (W + 1) * regColStride R ≤ (maxW + 1) * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    have hWM : (W + 1) * memLen ≤ (maxW + 1) * maxMem := Nat.mul_le_mul (by omega) hMmax
    nlinarith
  exact Nat.mul_le_mul (by omega) hs1

private lemma memOp_copyLe (R W memLen maxW maxMem : ℕ)
    (hW : 1 ≤ W) (hWmax : W ≤ maxW) (hMmax : memLen ≤ maxMem) :
    (W * regColStride R + regColStride R + 2) +
      W * (3 * usedTapeLen R W memLen + 4 * (W + 1) * (regColStride R + 2) + 12) +
      (2 * usedTapeLen R W memLen + regColStride R + 2) ≤
    (maxW + 4) * (4 * usedTapeLen R maxW maxMem +
      4 * (maxW + 1) * (regColStride R + 2) + 32) := by
  have hUle : usedTapeLen R W memLen ≤ usedTapeLen R maxW maxMem := by
    rw [usedTapeLen_eq_of_pos (R := R) hW,
      usedTapeLen_eq_of_pos (R := R) (le_trans hW hWmax)]
    unfold memStartCell
    have h1 : (W + 1) * regColStride R ≤ (maxW + 1) * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : memLen * (3 * (W + 1)) ≤ maxMem * (3 * (maxW + 1)) :=
      Nat.mul_le_mul hMmax (by omega)
    omega
  have h1 : W * (3 * usedTapeLen R W memLen + 4 * (W + 1) * (regColStride R + 2) + 12) ≤
      maxW * (4 * usedTapeLen R maxW maxMem +
        4 * (maxW + 1) * (regColStride R + 2) + 32) := by
    apply Nat.mul_le_mul hWmax
    have hWC : (W + 1) * (regColStride R + 2) ≤ (maxW + 1) * (regColStride R + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h2 : (W * regColStride R + regColStride R + 2) +
      (2 * usedTapeLen R W memLen + regColStride R + 2) ≤
      4 * (4 * usedTapeLen R maxW maxMem +
        4 * (maxW + 1) * (regColStride R + 2) + 32) := by
    have hW1 : W * regColStride R + regColStride R = (W + 1) * regColStride R := by ring
    have hWC : (W + 1) * regColStride R ≤ (maxW + 1) * (regColStride R + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hC1 : regColStride R ≤ (maxW + 1) * (regColStride R + 2) := by
      have := Nat.mul_le_mul_right (regColStride R + 2) (by omega : 1 ≤ maxW + 1)
      rw [Nat.one_mul] at this; omega
    have h16 : 4 * (4 * (maxW + 1) * (regColStride R + 2)) =
        16 * ((maxW + 1) * (regColStride R + 2)) := by ring
    nlinarith
  have hsum := Nat.add_le_add h1 h2
  rw [← Nat.add_mul] at hsum
  exact le_trans (by omega) hsum

theorem runVM_memLoad {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {dst addr : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.memLoad dst addr next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hidx : regs addr < mem.length) (hmemB : ∀ x ∈ mem, x < 2 ^ W)
    (dh wh rem maxW maxMem : ℕ) (hWmax : W ≤ maxW) (hMmax : mem.length ≤ maxMem)
    (hrem : wordExecStepBound R maxW maxMem M wLen ≤ rem) :
    let v := mem[regs addr]'hidx
    let regs' := Function.update (Function.update regs addr 0) dst v
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ wordExecStepBound R maxW maxMem M wLen ∧
      WordTapeInv W regs' mem wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  set idx := regs addr
  have hseekLe := memOp_seekLe R W mem.length maxW maxMem idx hW hWmax hMmax hidx
  have hcopyLe := memOp_copyLe R W mem.length maxW maxMem hW hWmax hMmax
  have hseek := runVM_memSeek prog hr dataBits M witBits wLen (WordInstr.memLoad dst addr next)
    hpc hins addr (8 * regColStride R + 16) rfl
    (fun s hs ds ws wks => by unfold compileWordInstr; dsimp only; rw [if_pos hs])
    regs mem wt hinv hW hT hidx dh wh rem (by
      unfold wordExecStepBound at hrem; dsimp only at hrem; exact le_trans hseekLe (by omega))
  rcases hseek with ⟨wt1, s1, hs1, hinv1, heq1⟩
  have hs1' : s1 ≤ (idx + 1) * (3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
      3 * usedTapeLen R W mem.length + 24) := hs1
  have hinit := runVM_memCopy_init prog hr dataBits M witBits wLen
    (WordInstr.memLoad dst addr next) hpc hins addr dst next false (Or.inl ⟨rfl, rfl⟩)
    (Function.update regs addr 0) mem wt1 idx hinv1 hW hT dh wh (rem - s1) (by
      unfold wordExecStepBound at hrem; dsimp only at hrem; omega)
  rcases hinit with ⟨wt2, s2, hs2, hinv2, heq2⟩
  have hinv2' : WordTapeExtInv W
      (Function.update (Function.update regs addr 0) dst
        (blendBits 0 (mem[idx]'hidx) (Function.update regs addr 0 dst)))
      mem (some 0) (fun j t => j = idx ∧ t ≤ 0) wt2 := by
    rw [blendBits_zero, Function.update_eq_self]
    apply workTapeExtInv_congr_mMark hinv2
    intro j t _ _; by_cases hj : j = idx <;> simp [hj]
  have hloop := runVM_memCopy_loop prog hr dataBits M witBits wLen
    (WordInstr.memLoad dst addr next) hpc hins addr dst next false (Or.inl ⟨rfl, rfl⟩)
    (Function.update regs addr 0) mem idx hidx hW hT dh wh W 0 (rem - s1 - s2) wt2
    (Nat.sub_zero W) hW (by simpa only [Bool.false_eq_true, ↓reduceIte] using hinv2')
    (by unfold wordExecStepBound at hrem; dsimp only at hrem; omega)
  rcases hloop with ⟨wt3, s3, hs3, hinv3, heq3⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hinv3
  have hvLt : mem[idx]'hidx < 2 ^ W := hmemB _ (List.getElem_mem hidx)
  have hdstLt : Function.update regs addr 0 dst < 2 ^ W := hinv1.2.1 dst
  rw [blendBits_full hvLt hdstLt] at hinv3
  have hclean := runVM_memCopy_cleanup prog hr dataBits M witBits wLen
    (WordInstr.memLoad dst addr next) hpc hins addr dst next false (Or.inl ⟨rfl, rfl⟩)
    (Function.update (Function.update regs addr 0) dst (mem[idx]'hidx)) mem wt3 idx hidx hinv3
    hW hT dh wh (rem - s1 - s2 - s3) (by
      unfold wordExecStepBound at hrem; dsimp only at hrem; omega)
  rcases hclean with ⟨wt4, s4, hs4, hinv4, heq4⟩
  refine ⟨wt4, s1 + s2 + s3 + s4, ?_, hinv4, ?_⟩
  · unfold wordExecStepBound; dsimp only; omega
  · simp only [Nat.zero_mul, Nat.add_zero] at heq3
    rw [heq1, heq2, heq3, heq4]; congr 1; omega

theorem runVM_memStore {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} {addr val : Fin R} {next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.memStore addr val next))
    (hne : val ≠ addr)
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hidx : regs addr < mem.length) (hmemB : ∀ x ∈ mem, x < 2 ^ W)
    (dh wh rem maxW maxMem : ℕ) (hWmax : W ≤ maxW) (hMmax : mem.length ≤ maxMem)
    (hrem : wordExecStepBound R maxW maxMem M wLen ≤ rem) :
    let mem' := mem.set (regs addr) (regs val)
    let regs' := Function.update regs addr 0
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ wordExecStepBound R maxW maxMem M wLen ∧
      WordTapeInv W regs' mem' wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  set idx := regs addr
  have hseekLe := memOp_seekLe R W mem.length maxW maxMem idx hW hWmax hMmax hidx
  have hcopyLe := memOp_copyLe R W mem.length maxW maxMem hW hWmax hMmax
  have hseek := runVM_memSeek prog hr dataBits M witBits wLen (WordInstr.memStore addr val next)
    hpc hins addr (8 * regColStride R + 16) rfl
    (fun s hs ds ws wks => by unfold compileWordInstr; dsimp only; rw [if_pos hs])
    regs mem wt hinv hW hT hidx dh wh rem (by
      unfold wordExecStepBound at hrem; dsimp only at hrem; exact le_trans hseekLe (by omega))
  rcases hseek with ⟨wt1, s1, hs1, hinv1, heq1⟩
  have hs1' : s1 ≤ (idx + 1) * (3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
      3 * usedTapeLen R W mem.length + 24) := hs1
  have hinit := runVM_memCopy_init prog hr dataBits M witBits wLen
    (WordInstr.memStore addr val next) hpc hins addr val next true (Or.inr ⟨rfl, rfl⟩)
    (Function.update regs addr 0) mem wt1 idx hinv1 hW hT dh wh (rem - s1) (by
      unfold wordExecStepBound at hrem; dsimp only at hrem; omega)
  rcases hinit with ⟨wt2, s2, hs2, hinv2, heq2⟩
  have hinv2' : WordTapeExtInv W (Function.update regs addr 0)
      (mem.set idx (blendBits 0 (Function.update regs addr 0 val) (mem[idx]'hidx)))
      (some 0) (fun j t => j = idx ∧ t ≤ 0) wt2 := by
    rw [blendBits_zero, List.set_getElem_self]
    apply workTapeExtInv_congr_mMark hinv2
    intro j t _ _; by_cases hj : j = idx <;> simp [hj]
  have hloop := runVM_memCopy_loop prog hr dataBits M witBits wLen
    (WordInstr.memStore addr val next) hpc hins addr val next true (Or.inr ⟨rfl, rfl⟩)
    (Function.update regs addr 0) mem idx hidx hW hT dh wh W 0 (rem - s1 - s2) wt2
    (Nat.sub_zero W) hW (by simpa only [↓reduceIte] using hinv2')
    (by unfold wordExecStepBound at hrem; dsimp only at hrem; omega)
  rcases hloop with ⟨wt3, s3, hs3, hinv3, heq3⟩
  simp only [↓reduceIte] at hinv3
  have hvLt : mem[idx]'hidx < 2 ^ W := hmemB _ (List.getElem_mem hidx)
  have hvalLt : Function.update regs addr 0 val < 2 ^ W := hinv1.2.1 val
  rw [blendBits_full hvalLt hvLt, Function.update_of_ne hne] at hinv3
  have hidxSet : idx < (mem.set idx (regs val)).length := by rw [List.length_set]; exact hidx
  have hclean := runVM_memCopy_cleanup prog hr dataBits M witBits wLen
    (WordInstr.memStore addr val next) hpc hins addr val next true (Or.inr ⟨rfl, rfl⟩)
    (Function.update regs addr 0) (mem.set idx (regs val)) wt3 idx hidxSet hinv3 hW
    (by rw [List.length_set]; exact hT) dh wh (rem - s1 - s2 - s3) (by
      rw [List.length_set]
      unfold wordExecStepBound at hrem; dsimp only at hrem; omega)
  rcases hclean with ⟨wt4, s4, hs4, hinv4, heq4⟩
  refine ⟨wt4, s1 + s2 + s3 + s4, ?_, hinv4, ?_⟩
  · rw [List.length_set] at hs4
    unfold wordExecStepBound; dsimp only; omega
  · simp only [Nat.zero_mul, Nat.add_zero] at heq3
    rw [heq1, heq2, heq3, heq4]; congr 1; omega

/-! ## 4. Safe Multi-Step Execution Soundness (`execWordExact_to_runVM`) -/

def WordStateInv {R : ℕ} (M wLen maxW maxMem : ℕ) (st : WordState R) : Prop :=
  st.width ≤ maxW ∧
  st.mem.length ≤ maxMem ∧
  (∀ j : Fin R, st.regs j < 2 ^ st.width) ∧
  (∀ x ∈ st.mem, x < 2 ^ st.width) ∧
  st.dataHead ≤ M + 1 ∧
  st.witHead ≤ wLen + 1 ∧
  (st.width = 0 → st.mem = [])

def WordStepSafe {R : ℕ} (len maxW maxMem : ℕ) (st : WordState R) : WordInstr R → Prop
  | WordInstr.initTape next => st.width = 0 ∧ st.mem = [] ∧ 1 ≤ maxW ∧ next < len
  | WordInstr.growWidth next => 1 ≤ st.width ∧ st.mem = [] ∧ st.width + 1 ≤ maxW ∧ next < len
  | WordInstr.zero _ next => 1 ≤ st.width ∧ next < len
  | WordInstr.inc _ onOv next => 1 ≤ st.width ∧ onOv < len ∧ next < len
  | WordInstr.dec _ onUnd next => 1 ≤ st.width ∧ onUnd < len ∧ next < len
  | WordInstr.copy _ _ next => 1 ≤ st.width ∧ next < len
  | WordInstr.add _ _ _ next => 1 ≤ st.width ∧ next < len
  | WordInstr.sub _ _ _ onUnd next => 1 ≤ st.width ∧ onUnd < len ∧ next < len
  | WordInstr.band _ _ _ next => 1 ≤ st.width ∧ next < len
  | WordInstr.bxor _ _ _ next => 1 ≤ st.width ∧ next < len
  | WordInstr.shl1 _ _ next => 1 ≤ st.width ∧ next < len
  | WordInstr.shr1 _ _ next => 1 ≤ st.width ∧ next < len
  | WordInstr.cmpLt _ _ onLt onGe => 1 ≤ st.width ∧ onLt < len ∧ onGe < len
  | WordInstr.jz _ onZero onNz => 1 ≤ st.width ∧ onZero < len ∧ onNz < len
  | WordInstr.dataReset next => 1 ≤ st.width ∧ next < len
  | WordInstr.dataStep onZero onOne onOOB =>
    1 ≤ st.width ∧ 1 ≤ st.dataHead ∧ onZero < len ∧ onOne < len ∧ onOOB < len
  | WordInstr.witReset next => 1 ≤ st.width ∧ next < len
  | WordInstr.witStep onZero onOne onOOB =>
    1 ≤ st.width ∧ 1 ≤ st.witHead ∧ onZero < len ∧ onOne < len ∧ onOOB < len
  | WordInstr.allocWord next => 1 ≤ st.width ∧ st.mem.length + 1 ≤ maxMem ∧ next < len
  | WordInstr.memLoad _ addr next => 1 ≤ st.width ∧ st.regs addr < st.mem.length ∧ next < len
  | WordInstr.memStore addr val next =>
    1 ≤ st.width ∧ val ≠ addr ∧ st.regs addr < st.mem.length ∧ next < len
  | WordInstr.accept => True
  | WordInstr.reject => True

def WordExecSafe {R : ℕ} (prog : List (WordInstr R)) (dataBits : ℕ → Bool) (M : ℕ)
    (witBits : ℕ → Bool) (wLen maxW maxMem : ℕ) : ℕ → WordState R → Prop
  | 0, _ => True
  | fuel + 1, st =>
    ∃ (ins : WordInstr R),
      prog[st.pc]? = some ins ∧
      WordStepSafe prog.length maxW maxMem st ins ∧
      match stepWordInstr prog dataBits M witBits wLen st with
      | Sum.inl _ => True
      | Sum.inr st' => WordExecSafe prog dataBits M witBits wLen maxW maxMem fuel st'

private lemma usedTapeLen_le_max {R W memLen maxW maxMem : ℕ}
    (hW1 : 1 ≤ W) (hW : W ≤ maxW) (hM : memLen ≤ maxMem) :
    usedTapeLen R W memLen ≤ usedTapeLen R maxW maxMem := by
  rw [usedTapeLen_eq_of_pos (R := R) hW1, usedTapeLen_eq_of_pos (R := R) (le_trans hW1 hW)]
  unfold memStartCell
  have h1 : (W + 1) * regColStride R ≤ (maxW + 1) * regColStride R :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : memLen * (3 * (W + 1)) ≤ maxMem * (3 * (maxW + 1)) :=
    Nat.mul_le_mul hM (by omega)
  omega

private lemma wordMask_lt {W n : ℕ} : wordMask W n < 2 ^ W :=
  Nat.mod_lt n (Nat.two_pow_pos W)

private lemma wordExecStepBound_initTape (R maxW maxMem M wLen : ℕ) :
    4 * regColStride R + 1 ≤ wordExecStepBound R maxW maxMem M wLen := by
  have hle : regColStride R ≤ (maxW + 1) * (regColStride R + 2) := by
    have := Nat.mul_le_mul_right (regColStride R + 2) (by omega : 1 ≤ maxW + 1)
    rw [Nat.one_mul] at this; omega
  have h1 : 4 * regColStride R + 1 ≤ (maxW + 4) *
      (4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32) := by
    have h4 : 4 * regColStride R + 1 ≤ 4 * ((maxW + 1) * (regColStride R + 2)) + 32 := by omega
    have hm : 4 * (maxW + 1) * (regColStride R + 2) =
        4 * ((maxW + 1) * (regColStride R + 2)) := by ring
    have hmul : 1 * (4 * ((maxW + 1) * (regColStride R + 2)) + 32) ≤
        (maxW + 4) * (4 * usedTapeLen R maxW maxMem +
          4 * ((maxW + 1) * (regColStride R + 2)) + 32) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.one_mul] at hmul; rw [hm]; omega
  unfold wordExecStepBound; dsimp only; omega

private lemma wordExecStepBound_growWidth (R W maxW maxMem M wLen : ℕ) (hW : W + 1 ≤ maxW) :
    W * regColStride R + 2 * regColStride R + ((W + 2) * regColStride R - 1) + 2 ≤
      wordExecStepBound R maxW maxMem M wLen := by
  have hW2 : W * regColStride R + 2 * regColStride R = (W + 2) * regColStride R := by ring
  have hsub : (W + 2) * regColStride R - 1 ≤ (W + 2) * regColStride R := Nat.sub_le _ 1
  have h2C : 2 * regColStride R + 2 ≤
      4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32 := by
    have h1 : 1 * (regColStride R + 2) ≤ (maxW + 1) * (regColStride R + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1
    have h4 : 4 * (maxW + 1) * (regColStride R + 2) =
        4 * ((maxW + 1) * (regColStride R + 2)) := by ring
    omega
  have hmul : (W + 2) * (2 * regColStride R + 2) ≤ (maxW + 4) *
      (4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32) :=
    Nat.mul_le_mul (by omega) h2C
  have hring : W * regColStride R + 2 * regColStride R + (W + 2) * regColStride R + 2 ≤
      (W + 2) * (2 * regColStride R + 2) := by
    have h0 : 0 ≤ W * 2 := Nat.zero_le _
    nlinarith
  unfold wordExecStepBound; dsimp only; omega

private lemma wordExecStepBound_rowPass (R W maxW maxMem M wLen : ℕ) (hW : W ≤ maxW) :
    W * (4 * regColStride R - 2) + 3 ≤ wordExecStepBound R maxW maxMem M wLen := by
  have hle : 4 * regColStride R - 2 ≤
      4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32 := by
    have h1 : 1 * (regColStride R + 2) ≤ (maxW + 1) * (regColStride R + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1
    have h4 : 4 * (maxW + 1) * (regColStride R + 2) =
        4 * ((maxW + 1) * (regColStride R + 2)) := by ring
    omega
  have hmul : W * (4 * regColStride R - 2) ≤ maxW *
      (4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32) :=
    Nat.mul_le_mul hW hle
  have h4 : 3 ≤ 4 * (4 * usedTapeLen R maxW maxMem +
      4 * (maxW + 1) * (regColStride R + 2) + 32) := by omega
  have hsum : W * (4 * regColStride R - 2) + 3 ≤ (maxW + 4) *
      (4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32) := by
    have := Nat.add_le_add hmul h4
    rw [← Nat.add_mul] at this; exact this
  unfold wordExecStepBound; dsimp only; omega

private lemma wordExecStepBound_shr1 (R W maxW maxMem M wLen : ℕ) (hW : W ≤ maxW) :
    W * (4 * regColStride R - 1) + 2 ≤ wordExecStepBound R maxW maxMem M wLen := by
  have hle : 4 * regColStride R - 1 ≤
      4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32 := by
    have h1 : 1 * (regColStride R + 2) ≤ (maxW + 1) * (regColStride R + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1
    have h4 : 4 * (maxW + 1) * (regColStride R + 2) =
        4 * ((maxW + 1) * (regColStride R + 2)) := by ring
    omega
  have hmul : W * (4 * regColStride R - 1) ≤ maxW *
      (4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32) :=
    Nat.mul_le_mul hW hle
  have h4 : 2 ≤ 4 * (4 * usedTapeLen R maxW maxMem +
      4 * (maxW + 1) * (regColStride R + 2) + 32) := by omega
  have hsum : W * (4 * regColStride R - 1) + 2 ≤ (maxW + 4) *
      (4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32) := by
    have := Nat.add_le_add hmul h4
    rw [← Nat.add_mul] at this; exact this
  unfold wordExecStepBound; dsimp only; omega

private lemma wordExecStepBound_allocWord (R W memLen maxW maxMem M wLen : ℕ)
    (hW1 : 1 ≤ W) (hW : W ≤ maxW) (hM : memLen + 1 ≤ maxMem) :
    (W + 3) * (2 * usedTapeLen R W (memLen + 1) + 2 * W * regColStride R +
        4 * regColStride R + 16) ≤
      wordExecStepBound R maxW maxMem M wLen := by
  have hUle := usedTapeLen_le_max (R := R) hW1 hW hM
  have hWC : 2 * W * regColStride R + 4 * regColStride R ≤
      4 * (maxW + 1) * (regColStride R + 2) := by
    have h1 : 2 * W * regColStride R + 4 * regColStride R = (2 * W + 4) * regColStride R := by ring
    have h2 : 2 * W + 4 ≤ 4 * (maxW + 1) := by omega
    have h3 := Nat.mul_le_mul h2 (show regColStride R ≤ regColStride R + 2 by omega)
    omega
  have hmul : (W + 3) * (2 * usedTapeLen R W (memLen + 1) + 2 * W * regColStride R +
      4 * regColStride R + 16) ≤ (maxW + 4) *
      (4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold wordExecStepBound; dsimp only; omega

private lemma stepWordInstr_reg_to_runVM {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen maxW maxMem : ℕ)
    (hT : usedTapeLen R maxW maxMem ≤ T)
    (st : WordState R) (ins : WordInstr R)
    (hpc : st.pc < prog.length) (hins : prog[st.pc]? = some ins)
    (hsafe : WordStepSafe prog.length maxW maxMem st ins)
    (hstInv : WordStateInv M wLen maxW maxMem st)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeInv st.width st.regs st.mem wt)
    (rem : ℕ) (hrem : wordExecStepBound R maxW maxMem M wLen ≤ rem)
    (hreg : match ins with
      | WordInstr.zero _ _ | WordInstr.inc _ _ _ | WordInstr.dec _ _ _ | WordInstr.copy _ _ _
      | WordInstr.add _ _ _ _ | WordInstr.sub _ _ _ _ _ | WordInstr.band _ _ _ _
      | WordInstr.bxor _ _ _ _ | WordInstr.shl1 _ _ _ | WordInstr.shr1 _ _ _
      | WordInstr.cmpLt _ _ _ _ | WordInstr.jz _ _ _ => True
      | _ => False) :
    match stepWordInstr prog dataBits M witBits wLen st with
    | Sum.inl b =>
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨st.pc * wordStride R, st.dataHead, st.witHead, 0, wt⟩ = b
    | Sum.inr st' =>
      ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
        steps ≤ wordExecStepBound R maxW maxMem M wLen ∧
        WordStateInv M wLen maxW maxMem st' ∧
        WordTapeInv st'.width st'.regs st'.mem wt' ∧
        st'.pc < prog.length ∧
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen rem
          ⟨st.pc * wordStride R, st.dataHead, st.witHead, 0, wt⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
          ⟨st'.pc * wordStride R, st'.dataHead, st'.witHead, 0, wt'⟩ := by
  rcases hstInv with ⟨hWmax, hMmax, hregB, hmemB, hdhB, hwhB, hzeroMem⟩
  cases ins with
  | zero dst next =>
    rcases hsafe with ⟨hW1, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_zero prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
      ⟨hWmax, hMmax, fun j => by
          by_cases hj : j = dst
          · subst hj; simp
          · simp [Function.update_of_ne hj, hregB j],
        hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | inc dst onOv next =>
    rcases hsafe with ⟨hW1, honOv, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_inc prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    have hnxtLt : (if st.regs dst + 1 = 2 ^ st.width then onOv else next) < prog.length := by
      split_ifs <;> assumption
    refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
      ⟨hWmax, hMmax, fun j => by
          by_cases hj : j = dst
          · subst hj; simp [wordMask_lt]
          · simp [Function.update_of_ne hj, hregB j],
        hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnxtLt, ?_⟩
    rwa [wordTarget_eq_of_lt hnxtLt] at heq
  | dec dst onUnd next =>
    rcases hsafe with ⟨hW1, honUnd, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_dec prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    split_ifs with h0
    · refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
        ⟨hWmax, hMmax, fun j => by
            by_cases hj : j = dst
            · subst hj; simp only [Function.update_self]; have := Nat.two_pow_pos st.width; omega
            · simp [Function.update_of_ne hj, hregB j],
          hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
        (by simpa only [h0, ↓reduceIte] using hinv'), honUnd, ?_⟩
      simpa only [h0, ↓reduceIte, wordTarget_eq_of_lt honUnd] using heq
    · refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
        ⟨hWmax, hMmax, fun j => by
            by_cases hj : j = dst
            · subst hj; simp only [Function.update_self]; have := hregB j; omega
            · simp [Function.update_of_ne hj, hregB j],
          hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
        (by simpa only [h0, ↓reduceIte] using hinv'), hnext, ?_⟩
      simpa only [h0, ↓reduceIte, wordTarget_eq_of_lt hnext] using heq
  | copy dst src next =>
    rcases hsafe with ⟨hW1, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_copy prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
      ⟨hWmax, hMmax, fun j => by
          by_cases hj : j = dst
          · subst hj; simp [hregB src]
          · simp [Function.update_of_ne hj, hregB j],
        hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | add dst r1 r2 next =>
    rcases hsafe with ⟨hW1, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_add prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
      ⟨hWmax, hMmax, fun j => by
          by_cases hj : j = dst
          · subst hj; simp [wordMask_lt]
          · simp [Function.update_of_ne hj, hregB j],
        hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | sub dst r1 r2 onUnd next =>
    rcases hsafe with ⟨hW1, honUnd, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_sub prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    split_ifs with hlt
    · refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
        ⟨hWmax, hMmax, fun j => by
            by_cases hj : j = dst
            · subst hj; simp [wordMask_lt]
            · simp [Function.update_of_ne hj, hregB j],
          hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
        (by simpa only [hlt, ↓reduceIte] using hinv'), honUnd, ?_⟩
      simpa only [hlt, ↓reduceIte, wordTarget_eq_of_lt honUnd] using heq
    · refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
        ⟨hWmax, hMmax, fun j => by
            by_cases hj : j = dst
            · subst hj; simp; have := hregB r1; omega
            · simp [Function.update_of_ne hj, hregB j],
          hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
        (by simpa only [hlt, ↓reduceIte] using hinv'), hnext, ?_⟩
      simpa only [hlt, ↓reduceIte, wordTarget_eq_of_lt hnext] using heq
  | band dst r1 r2 next =>
    rcases hsafe with ⟨hW1, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_band prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
      ⟨hWmax, hMmax, fun j => by
          by_cases hj : j = dst
          · subst hj; simp [wordMask_lt]
          · simp [Function.update_of_ne hj, hregB j],
        hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | bxor dst r1 r2 next =>
    rcases hsafe with ⟨hW1, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_bxor prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
      ⟨hWmax, hMmax, fun j => by
          by_cases hj : j = dst
          · subst hj; simp [wordMask_lt]
          · simp [Function.update_of_ne hj, hregB j],
        hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | shl1 dst src next =>
    rcases hsafe with ⟨hW1, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_shl1 prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
      ⟨hWmax, hMmax, fun j => by
          by_cases hj : j = dst
          · subst hj; simp [wordMask_lt]
          · simp [Function.update_of_ne hj, hregB j],
        hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | shr1 dst src next =>
    rcases hsafe with ⟨hW1, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_shr1 R st.width maxW maxMem M wLen hWmax
    rcases runVM_shr1 prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt', st.width * (4 * regColStride R - 1) + 2, hstepLe,
      ⟨hWmax, hMmax, fun j => by
          by_cases hj : j = dst
          · subst hj; simp only [Function.update_self]
            exact lt_of_le_of_lt (Nat.div_le_self _ 2) (hregB src)
          · simp [Function.update_of_ne hj, hregB j],
        hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | cmpLt r1 r2 onLt onGe =>
    rcases hsafe with ⟨hW1, honLt, honGe⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_cmpLt prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    have hnxtLt : (if st.regs r1 < st.regs r2 then onLt else onGe) < prog.length := by
      split_ifs <;> assumption
    refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
      ⟨hWmax, hMmax, hregB, hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnxtLt, ?_⟩
    rwa [wordTarget_eq_of_lt hnxtLt] at heq
  | jz reg onZero onNz =>
    rcases hsafe with ⟨hW1, honZero, honNz⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    have hstepLe := wordExecStepBound_rowPass R st.width maxW maxMem M wLen hWmax
    rcases runVM_jz prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    have hnxtLt : (if st.regs reg = 0 then onZero else onNz) < prog.length := by
      split_ifs <;> assumption
    refine ⟨wt', st.width * (4 * regColStride R - 2) + 3, hstepLe,
      ⟨hWmax, hMmax, hregB, hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnxtLt, ?_⟩
    rwa [wordTarget_eq_of_lt hnxtLt] at heq
  | initTape _ | growWidth _ | dataReset _ | dataStep _ _ _ | witReset _ | witStep _ _ _
  | allocWord _ | memLoad _ _ _ | memStore _ _ _ | accept | reject =>
    exact absurd hreg id

private lemma stepWordInstr_to_runVM {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen maxW maxMem : ℕ)
    (hT : usedTapeLen R maxW maxMem ≤ T)
    (st : WordState R) (ins : WordInstr R)
    (hpc : st.pc < prog.length) (hins : prog[st.pc]? = some ins)
    (hsafe : WordStepSafe prog.length maxW maxMem st ins)
    (hstInv : WordStateInv M wLen maxW maxMem st)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeInv st.width st.regs st.mem wt)
    (rem : ℕ) (hrem : wordExecStepBound R maxW maxMem M wLen ≤ rem) :
    match stepWordInstr prog dataBits M witBits wLen st with
    | Sum.inl b =>
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨st.pc * wordStride R, st.dataHead, st.witHead, 0, wt⟩ = b
    | Sum.inr st' =>
      ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
        steps ≤ wordExecStepBound R maxW maxMem M wLen ∧
        WordStateInv M wLen maxW maxMem st' ∧
        WordTapeInv st'.width st'.regs st'.mem wt' ∧
        st'.pc < prog.length ∧
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen rem
          ⟨st.pc * wordStride R, st.dataHead, st.witHead, 0, wt⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
          ⟨st'.pc * wordStride R, st'.dataHead, st'.witHead, 0, wt'⟩ := by
  have hS : 0 < wordStride R := by unfold wordStride; omega
  rcases hstInv with ⟨hWmax, hMmax, hregB, hmemB, hdhB, hwhB, hzeroMem⟩
  have hstInv' : WordStateInv M wLen maxW maxMem st :=
    ⟨hWmax, hMmax, hregB, hmemB, hdhB, hwhB, hzeroMem⟩
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  cases ins with
  | zero _ _ | inc _ _ _ | dec _ _ _ | copy _ _ _ | add _ _ _ _ | sub _ _ _ _ _
  | band _ _ _ _ | bxor _ _ _ _ | shl1 _ _ _ | shr1 _ _ _ | cmpLt _ _ _ _ | jz _ _ _ =>
    exact stepWordInstr_reg_to_runVM prog hr dataBits M witBits wLen maxW maxMem hT st _
      hpc hins hsafe hstInv' wt hinv rem hrem trivial
  | initTape next =>
    rcases hsafe with ⟨hW0, hmem0, h1maxW, hnext⟩
    have hinv0 : WordTapeInv (R := R) 0 st.regs [] wt := by
      rw [hW0, hmem0] at hinv; exact hinv
    have hU1 : usedTapeLen R 1 0 ≤ T :=
      le_trans (usedTapeLen_le_max (le_refl 1) h1maxW (Nat.zero_le _)) hT
    have hstepLe := wordExecStepBound_initTape R maxW maxMem M wLen
    rcases runVM_initTape prog hr dataBits M witBits wLen hpc hins st.regs wt hinv0 hU1
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW0, hmem0, and_self, ↓reduceIte]
    refine ⟨wt', 4 * regColStride R + 1, hstepLe,
      ⟨h1maxW, Nat.zero_le _, fun _ => by simp, fun _ h => by simp at h, hdhB, hwhB,
        fun h => absurd h (Nat.one_ne_zero)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | growWidth next =>
    rcases hsafe with ⟨hW1, hmem0, hW1max, hnext⟩
    have hinv0 : WordTapeInv (R := R) st.width st.regs [] wt := by
      rw [hmem0] at hinv; exact hinv
    have hU1 : usedTapeLen R (st.width + 1) 0 ≤ T :=
      le_trans (usedTapeLen_le_max (by omega) hW1max (Nat.zero_le _)) hT
    have hstepLe := wordExecStepBound_growWidth R st.width maxW maxMem M wLen hW1max
    have hrem1 : (st.width + 2) * regColStride R * 2 + 4 ≤ rem := by
      clear hinv hinv0 hU1
      have hsub : (st.width + 2) * regColStride R - 1 ≤ (st.width + 2) * regColStride R :=
        Nat.sub_le _ 1
      have hle : (st.width + 2) * regColStride R * 2 + 4 ≤
          wordExecStepBound R maxW maxMem M wLen := by
        have hm := Nat.mul_le_mul_right (2 * regColStride R + 2)
          (by omega : st.width + 2 ≤ maxW + 4)
        have hC2 : 2 * regColStride R + 2 ≤
            4 * usedTapeLen R maxW maxMem + 4 * (maxW + 1) * (regColStride R + 2) + 32 := by
          have h1 : 1 * (regColStride R + 2) ≤ (maxW + 1) * (regColStride R + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.one_mul] at h1
          have h4 : 4 * (maxW + 1) * (regColStride R + 2) =
              4 * ((maxW + 1) * (regColStride R + 2)) := by ring
          omega
        have hmul := le_trans hm (Nat.mul_le_mul_left (maxW + 4) hC2)
        have hring : (st.width + 2) * regColStride R * 2 + 4 ≤
            (st.width + 2) * (2 * regColStride R + 2) := by nlinarith
        unfold wordExecStepBound; dsimp only; omega
      exact le_trans hle hrem
    rcases runVM_growWidth prog hr dataBits M witBits wLen hpc hins st.regs wt hinv0 hW1 hU1
        st.dataHead st.witHead rem hrem1 with ⟨wt', hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, hmem0, and_self, ↓reduceIte]
    refine ⟨wt', _, hstepLe,
      ⟨hW1max, Nat.zero_le _, fun j => lt_of_lt_of_le (hregB j)
          (Nat.pow_le_pow_right (by omega) (by dsimp only; omega)),
        fun _ h => by simp at h, hdhB, hwhB, fun h => absurd h (by dsimp only; omega)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | dataReset next =>
    rcases hsafe with ⟨hW1, hnext⟩
    have hrem1 : st.dataHead + 1 ≤ rem := by
      clear hinv hregB hmemB
      unfold wordExecStepBound at hrem; dsimp only at hrem; omega
    have heq := runVM_dataReset prog hr dataBits M witBits wLen hpc hins wt st.dataHead st.witHead
      rem hrem1
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt, st.dataHead + 1, by
        clear hinv hregB hmemB heq; unfold wordExecStepBound; dsimp only; omega,
      ⟨hWmax, hMmax, hregB, hmemB, by dsimp only; omega, hwhB,
        fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv, hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | dataStep onZero onOne onOOB =>
    rcases hsafe with ⟨hW1, hdh1, hon0, hon1, honOOB⟩
    have hrem1 : 1 ≤ rem := by
      clear hinv hregB hmemB; unfold wordExecStepBound at hrem; dsimp only at hrem; omega
    have heq := runVM_dataStep prog hr dataBits M witBits wLen hpc hins wt st.dataHead st.witHead
      rem hdh1 hrem1
    have hdh0 : st.dataHead ≠ 0 := by omega
    simp only [stepWordInstr, hins, hW1, ↓reduceIte, hdh0]
    have hnxtLt : (if st.dataHead ≤ M then (if dataBits (st.dataHead - 1) then onOne else onZero)
        else onOOB) < prog.length := by
      split_ifs <;> assumption
    have hdhB' : (if st.dataHead ≤ M then st.dataHead + 1 else st.dataHead) ≤ M + 1 := by
      split_ifs <;> omega
    by_cases hM : st.dataHead ≤ M
    · simp only [hM, ↓reduceIte] at heq hnxtLt hdhB' ⊢
      refine ⟨wt, 1, by clear hinv hregB hmemB heq; unfold wordExecStepBound; dsimp only; omega,
        ⟨hWmax, hMmax, hregB, hmemB, by omega, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
        hinv, hnxtLt, ?_⟩
      rwa [wordTarget_eq_of_lt hnxtLt] at heq
    · simp only [hM, ↓reduceIte] at heq hnxtLt hdhB' ⊢
      refine ⟨wt, 1, by clear hinv hregB hmemB heq; unfold wordExecStepBound; dsimp only; omega,
        ⟨hWmax, hMmax, hregB, hmemB, by omega, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
        hinv, hnxtLt, ?_⟩
      rwa [wordTarget_eq_of_lt hnxtLt] at heq
  | witReset next =>
    rcases hsafe with ⟨hW1, hnext⟩
    have hrem1 : st.witHead + 1 ≤ rem := by
      clear hinv hregB hmemB; unfold wordExecStepBound at hrem; dsimp only at hrem; omega
    have heq := runVM_witReset prog hr dataBits M witBits wLen hpc hins wt st.dataHead st.witHead
      rem hrem1
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt, st.witHead + 1, by
        clear hinv hregB hmemB heq; unfold wordExecStepBound; dsimp only; omega,
      ⟨hWmax, hMmax, hregB, hmemB, hdhB, by dsimp only; omega,
        fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv, hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | witStep onZero onOne onOOB =>
    rcases hsafe with ⟨hW1, hwh1, hon0, hon1, honOOB⟩
    have hrem1 : 1 ≤ rem := by
      clear hinv hregB hmemB; unfold wordExecStepBound at hrem; dsimp only at hrem; omega
    have heq := runVM_witStep prog hr dataBits M witBits wLen hpc hins wt st.dataHead st.witHead
      rem hwh1 hrem1
    have hwh0 : st.witHead ≠ 0 := by omega
    simp only [stepWordInstr, hins, hW1, ↓reduceIte, hwh0]
    have hnxtLt : (if st.witHead ≤ wLen then (if witBits (st.witHead - 1) then onOne else onZero)
        else onOOB) < prog.length := by
      split_ifs <;> assumption
    by_cases hwL : st.witHead ≤ wLen
    · simp only [hwL, ↓reduceIte] at heq hnxtLt ⊢
      refine ⟨wt, 1, by clear hinv hregB hmemB heq; unfold wordExecStepBound; dsimp only; omega,
        ⟨hWmax, hMmax, hregB, hmemB, hdhB, by dsimp only; omega,
        fun h => absurd h (Nat.ne_of_gt hW1)⟩,
        hinv, hnxtLt, ?_⟩
      rwa [wordTarget_eq_of_lt hnxtLt] at heq
    · simp only [hwL, ↓reduceIte] at heq hnxtLt ⊢
      refine ⟨wt, 1, by clear hinv hregB hmemB heq; unfold wordExecStepBound; dsimp only; omega,
        ⟨hWmax, hMmax, hregB, hmemB, hdhB, by dsimp only; omega,
        fun h => absurd h (Nat.ne_of_gt hW1)⟩,
        hinv, hnxtLt, ?_⟩
      rwa [wordTarget_eq_of_lt hnxtLt] at heq
  | allocWord next =>
    rcases hsafe with ⟨hW1, hM1, hnext⟩
    have hU1 : usedTapeLen R st.width (st.mem.length + 1) ≤ T :=
      le_trans (usedTapeLen_le_max hW1 hWmax hM1) hT
    have hstepLe := wordExecStepBound_allocWord R st.width st.mem.length maxW maxMem M wLen
      hW1 hWmax hM1
    rcases runVM_allocWord prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hU1
        st.dataHead st.witHead rem (le_trans hstepLe hrem) with ⟨wt', k, hkLe, hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, ↓reduceIte]
    refine ⟨wt', k, le_trans hkLe hstepLe,
      ⟨hWmax, by simp [hM1], hregB, fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact hmemB x h
          · simp only [List.mem_singleton] at h; subst h; exact Nat.two_pow_pos st.width,
        hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | memLoad dst addr next =>
    rcases hsafe with ⟨hW1, hidx, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    rcases runVM_memLoad prog hr dataBits M witBits wLen hpc hins st.regs st.mem wt hinv hW1 hT0
        hidx hmemB st.dataHead st.witHead rem maxW maxMem hWmax hMmax hrem with
      ⟨wt', k, hkLe, hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, hidx, ↓reduceDIte, ↓reduceIte]
    refine ⟨wt', k, hkLe,
      ⟨hWmax, hMmax, fun j => by
          by_cases hj : j = dst
          · subst hj; simp only [Function.update_self]; exact hmemB _ (List.getElem_mem hidx)
          · by_cases ha : j = addr
            · subst ha; simp [Function.update_of_ne hj]
            · simp [Function.update_of_ne hj, Function.update_of_ne ha, hregB j],
        hmemB, hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | memStore addr val next =>
    rcases hsafe with ⟨hW1, hne, hidx, hnext⟩
    have hT0 := le_trans (usedTapeLen_le_max hW1 hWmax hMmax) hT
    rcases runVM_memStore prog hr dataBits M witBits wLen hpc hins hne st.regs st.mem wt hinv hW1
        hT0 hidx hmemB st.dataHead st.witHead rem maxW maxMem hWmax hMmax hrem with
      ⟨wt', k, hkLe, hinv', heq⟩
    simp only [stepWordInstr, hins, hW1, hidx, ↓reduceDIte, ↓reduceIte]
    refine ⟨wt', k, hkLe,
      ⟨hWmax, by simp [hMmax], fun j => by
          by_cases ha : j = addr
          · subst ha; simp
          · simp [Function.update_of_ne ha, hregB j],
        fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          by_cases hii : i = st.regs addr
          · subst hii; simp [hregB val]
          · rw [List.getElem_set_ne (Ne.symm hii) hi]
            exact hmemB _ (List.getElem_mem (by simp only [List.length_set] at hi; exact hi)),
        hdhB, hwhB, fun h => absurd h (Nat.ne_of_gt hW1)⟩,
      hinv', hnext, ?_⟩
    rwa [wordTarget_eq_of_lt hnext] at heq
  | accept =>
    simp only [stepWordInstr, hins]
    obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by
      clear hinv hregB hmemB; unfold wordExecStepBound at hrem; dsimp only at hrem; omega : rem ≠ 0)
    have htr : compileWordTrans prog (st.pc * wordStride R)
        (readEndmarkedTape dataBits M st.dataHead) (readEndmarkedTape witBits wLen st.witHead)
        (wt ⟨0, hk0⟩) =
        ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay, prog.length * wordStride R⟩ := by
      unfold compileWordTrans; dsimp only
      rw [Nat.mul_div_cancel _ hS, Nat.mul_mod_left, hins]; rfl
    have hst := runVM_wordStep prog hr dataBits M witBits wLen r0
      ⟨st.pc * wordStride R, st.dataHead, st.witHead, 0, wt⟩ (by
        dsimp only
        have := Nat.mul_le_mul_right (wordStride R) (show st.pc + 1 ≤ prog.length by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega)
      st.dataHead st.witHead 0
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay, prog.length * wordStride R⟩
      (by simp only [hk0, ↓reduceDIte, htr]) (stepHead_stay _ _) (stepHead_stay _ _)
        (stepHead_stay _ _)
    simp only [hk0, ↓reduceDIte, Function.update_eq_self] at hst
    rw [hr0, hst, runVM_word_accept]
  | reject =>
    simp only [stepWordInstr, hins]
    obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by
      clear hinv hregB hmemB; unfold wordExecStepBound at hrem; dsimp only at hrem; omega : rem ≠ 0)
    have htr : compileWordTrans prog (st.pc * wordStride R)
        (readEndmarkedTape dataBits M st.dataHead) (readEndmarkedTape witBits wLen st.witHead)
        (wt ⟨0, hk0⟩) =
        ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          prog.length * wordStride R + 1⟩ := by
      unfold compileWordTrans; dsimp only
      rw [Nat.mul_div_cancel _ hS, Nat.mul_mod_left, hins]; rfl
    have hst := runVM_wordStep prog hr dataBits M witBits wLen r0
      ⟨st.pc * wordStride R, st.dataHead, st.witHead, 0, wt⟩ (by
        dsimp only
        have := Nat.mul_le_mul_right (wordStride R) (show st.pc + 1 ≤ prog.length by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega)
      st.dataHead st.witHead 0
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        prog.length * wordStride R + 1⟩
      (by simp only [hk0, ↓reduceDIte, htr]) (stepHead_stay _ _) (stepHead_stay _ _)
        (stepHead_stay _ _)
    simp only [hk0, ↓reduceDIte, Function.update_eq_self] at hst
    rw [hr0, hst, runVM_word_reject]

theorem execWordExact_to_runVM {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen maxW maxMem : ℕ)
    (hT : usedTapeLen R maxW maxMem ≤ T)
    (fuel rem : ℕ) (st : WordState R) (b : Bool)
    (hstInv : WordStateInv M wLen maxW maxMem st)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeInv st.width st.regs st.mem wt)
    (hsafe : WordExecSafe prog dataBits M witBits wLen maxW maxMem fuel st)
    (hexec : execWordExact prog dataBits M witBits wLen maxW maxMem fuel st = some b)
    (hrem : fuel * wordExecStepBound R maxW maxMem M wLen ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨st.pc * wordStride R, st.dataHead, st.witHead, 0, wt⟩ = b := by
  induction fuel generalizing rem st wt with
  | zero => simp [execWordExact] at hexec
  | succ f' ih =>
    rcases hsafe with ⟨ins, hins, hstepSafe, hnextSafe⟩
    have hpc : st.pc < prog.length := by
      have : prog[st.pc]?.isSome := by simp [hins]
      simpa using this
    rw [Nat.add_mul, Nat.one_mul] at hrem
    have hstep := stepWordInstr_to_runVM prog hr dataBits M witBits wLen maxW maxMem hT st ins
      hpc hins hstepSafe hstInv wt hinv rem (by omega)
    unfold execWordExact at hexec
    cases hst : stepWordInstr prog dataBits M witBits wLen st with
    | inl b' =>
      rw [hst] at hexec hstep
      simp only [Option.some.injEq] at hexec
      subst hexec
      exact hstep
    | inr st' =>
      rw [hst] at hexec hstep hnextSafe
      dsimp only at hexec hstep hnextSafe
      rcases hstep with ⟨wt', steps, hstepsLe, hstInv', hinv', _, heq⟩
      rw [if_pos ⟨hstInv'.1, hstInv'.2.1⟩] at hexec
      rw [heq]
      exact ih (rem - steps) st' hstInv' wt' hinv' hnextSafe hexec (by omega)

theorem wordRAM_init_to_runVM {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen maxW maxMem : ℕ)
    (hT : usedTapeLen R maxW maxMem ≤ T)
    (fuel rem : ℕ) (b : Bool)
    (st0 : WordState R)
    (hst0 : st0 = ⟨0, 0, fun _ => 0, [], 0, 0⟩)
    (hsafe : WordExecSafe prog dataBits M witBits wLen maxW maxMem fuel st0)
    (hexec : execWordExact prog dataBits M witBits wLen maxW maxMem fuel st0 = some b)
    (hrem : fuel * wordExecStepBound R maxW maxMem M wLen ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩ = b := by
  subst hst0
  have hstInv0 : WordStateInv M wLen maxW maxMem (⟨0, 0, fun _ => 0, [], 0, 0⟩ : WordState R) :=
    ⟨Nat.zero_le _, Nat.zero_le _, fun _ => by simp, fun _ h => by simp at h,
      Nat.zero_le _, Nat.zero_le _, fun _ => rfl⟩
  simpa only [Nat.zero_mul] using execWordExact_to_runVM prog hr dataBits M witBits wLen
    maxW maxMem hT fuel rem ⟨0, 0, fun _ => 0, [], 0, 0⟩ b hstInv0 (fun _ => WorkSym.blank)
    wordTapeInv_zero hsafe hexec hrem

end Superlinear.ComputationBridge.WordRAM
