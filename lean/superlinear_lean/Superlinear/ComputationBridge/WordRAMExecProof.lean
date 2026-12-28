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
public import Superlinear.ComputationBridge.WordRAMSimpleProof

/-!
# Memory & Whole-Program `WordRAM` Simulation (`WordRAMExecProof`)

Proves simulation of `allocWord`, `memLoad`, and `memStore`, and lifts full safe
`execWordExact` runs to `runVM`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.WordRAM

open Superlinear Superlinear.ComputationBridge

/-! ## 1. Generic Tape Walk & Bit Helpers -/

private lemma runVM_walkLeft_to_blank_gen {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc sub : ℕ} (hpc : pc < prog.length) (hsub : sub < wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (wt : Fin (T + 1) → WorkSym) (_h0 : wt ⟨0, Nat.zero_lt_succ T⟩ = WorkSym.blank)
    (hstep : ∀ ds ws wks, wks ≠ WorkSym.blank →
      compileWordInstr prog.length pc ins sub ds ws wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * wordStride R + sub⟩)
    (dh wh pos rem : ℕ) (hpos : pos < T + 1)
    (hnonblank : ∀ j, 1 ≤ j → j ≤ pos → (hj : j < T + 1) → wt ⟨j, hj⟩ ≠ WorkSym.blank)
    (hrem : pos ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + sub, dh, wh, pos, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - pos)
      ⟨pc * wordStride R + sub, dh, wh, 0, wt⟩ := by
  induction pos generalizing rem with
  | zero => simp only [Nat.sub_zero]
  | succ p ih =>
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hnb : wt ⟨p + 1, hpos⟩ ≠ WorkSym.blank :=
      hnonblank (p + 1) (by omega) (le_refl _) hpos
    have htr : compileWordInstr prog.length pc ins sub
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨p + 1, hpos⟩) =
        ⟨wt ⟨p + 1, hpos⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + sub⟩ := hstep _ _ _ hnb
    have hst := runVM_subStep prog hr dataBits M witBits wLen rem' pc sub dh wh (p + 1) wt
      hpc hsub ins hins hpos
      ⟨wt ⟨p + 1, hpos⟩, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * wordStride R + sub⟩
      htr.symm dh wh p (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_left (Nat.zero_lt_succ p)]; congr 1)
    have hu : Function.update wt ⟨p + 1, hpos⟩ (wt ⟨p + 1, hpos⟩) = wt :=
      Function.update_eq_self ⟨p + 1, hpos⟩ wt
    rw [hu] at hst
    have hih := ih rem' (by omega) (fun j hj1 hj2 hj => hnonblank j hj1 (by omega) hj) (by omega)
    dsimp only at hst
    rw [Nat.succ_eq_add_one]
    rw [hst, hih]
    congr 1; omega

private lemma runVM_walkRight_to_blank_gen {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc sub : ℕ} (hpc : pc < prog.length) (hsub : sub < wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (wt : Fin (T + 1) → WorkSym)
    (hstep : ∀ ds ws wks, wks ≠ WorkSym.blank →
      compileWordInstr prog.length pc ins sub ds ws wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + sub⟩)
    (dh wh pos endPos rem : ℕ) (hle : pos ≤ endPos) (hend : endPos < T + 1)
    (hnonblank : ∀ j, pos ≤ j → j < endPos → (hj : j < T + 1) → wt ⟨j, hj⟩ ≠ WorkSym.blank)
    (hrem : endPos - pos ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + sub, dh, wh, pos, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (endPos - pos))
      ⟨pc * wordStride R + sub, dh, wh, endPos, wt⟩ := by
  induction hd : (endPos - pos) generalizing pos rem with
  | zero =>
    have heq : pos = endPos := by omega
    subst pos
    simp only [Nat.sub_zero]
  | succ d ih =>
    have hlt : pos < endPos := by omega
    have hk : pos < T + 1 := by omega
    have hm : pos < T := by omega
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hnb : wt ⟨pos, hk⟩ ≠ WorkSym.blank := hnonblank pos (le_refl _) hlt hk
    have htr : compileWordInstr prog.length pc ins sub
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨pos, hk⟩) =
        ⟨wt ⟨pos, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + sub⟩ := hstep _ _ _ hnb
    have hst := runVM_subStep prog hr dataBits M witBits wLen rem' pc sub dh wh pos wt
      hpc hsub ins hins hk
      ⟨wt ⟨pos, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + sub⟩
      htr.symm dh wh (pos + 1) (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm)
    have hu : Function.update wt ⟨pos, hk⟩ (wt ⟨pos, hk⟩) = wt :=
      Function.update_eq_self ⟨pos, hk⟩ wt
    rw [hu] at hst
    have hih := ih (pos + 1) rem' (by omega)
      (fun j hj1 hj2 hj => hnonblank j (by omega) hj2 hj) (by omega) (by omega)
    dsimp only at hst
    rw [Nat.succ_eq_add_one, hst, hih]
    congr 1; omega

private lemma exists_lsb_of_ne_zero {x W : ℕ} (hx : x < 2 ^ W) (hne : x ≠ 0) :
    ∃ row0 < W, x.testBit row0 = true ∧ ∀ r < row0, x.testBit r = false := by
  have hex : ∃ k, k < W ∧ x.testBit k = true := by
    by_contra hnone
    push Not at hnone
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < W
    · exact Bool.eq_false_iff.mpr (hnone k hk)
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
  let P : ℕ → Prop := fun k => k < W ∧ x.testBit k = true
  have hdec : DecidablePred P := inferInstance
  let row0 := @Nat.find P hdec hex
  have hspec := @Nat.find_spec P hdec hex
  refine ⟨row0, hspec.1, hspec.2, fun r hr => ?_⟩
  have hmin := @Nat.find_min P hdec hex r hr
  by_cases hbt : x.testBit r = true
  · exact absurd ⟨lt_trans hr hspec.1, hbt⟩ hmin
  · exact Bool.eq_false_iff.mpr hbt

private lemma sub_one_testBit_of_lsb {x W row0 : ℕ} (hx : x < 2 ^ W) (hrow0 : row0 < W)
    (h1 : x.testBit row0 = true) (h0 : ∀ r < row0, x.testBit r = false) :
    ∀ b, (x - 1).testBit b =
      if b < row0 then true else if b = row0 then false else x.testBit b := by
  let y := Nat.ofBits (fun (i : Fin W) =>
    if i.val < row0 then true else if i.val = row0 then false else x.testBit i.val)
  have hyLt : y < 2 ^ W := Nat.ofBits_lt_two_pow _
  have hxPos : 0 < x := by
    by_contra h0
    have hz : x = 0 := by omega
    subst hz
    simp at h1
  have hsum : y + 1 = x := by
    have hp : ∀ k ≤ row0 + 1,
        (y % 2 ^ k) + 1 = (x % 2 ^ k) + if k ≤ row0 then 2 ^ k else 0 := by
      intro k hk
      induction k with
      | zero => simp [Nat.mod_one]
      | succ k' ih =>
        have hk' : k' ≤ row0 := by omega
        have ih' := ih (by omega)
        rw [if_pos hk'] at ih'
        rw [mod_two_pow_succ y k', mod_two_pow_succ x k']
        have hkW : k' < W := lt_of_le_of_lt hk' hrow0
        have hyBit : y.testBit k' = if k' < row0 then true else false := by
          by_cases hlt : k' < row0
          · simp [y, hkW, hlt]
          · have heq : k' = row0 := by omega
            subst heq
            simp [y, hkW]
        by_cases hlt : k' < row0
        · rw [if_pos (by omega : k' + 1 ≤ row0), hyBit, if_pos hlt, h0 k' hlt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · have heq : k' = row0 := by omega
          subst heq
          rw [if_neg (by omega : ¬ (k' + 1 ≤ k')), hyBit, if_neg (by omega : ¬ (k' < k')), h1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
    have hspec := hp (row0 + 1) (le_refl _)
    rw [if_neg (by omega : ¬ (row0 + 1 ≤ row0)), Nat.add_zero] at hspec
    have hhigh : ∀ k, row0 + 1 ≤ k → k ≤ W → y % 2 ^ k = x % 2 ^ k - 1 := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ k' ih =>
        by_cases heq : k' = row0
        · subst heq; omega
        · have hkW : k' < W := by omega
          have hyBit : y.testBit k' = x.testBit k' := by
            simp only [y, Nat.testBit_ofBits, hkW, dite_true,
              if_neg (by omega : ¬ (k' < row0)), if_neg (by omega : k' ≠ row0)]
          have hxModPos : 0 < x % 2 ^ k' := by
            by_contra h0
            have hz : x % 2 ^ k' = 0 := by omega
            have ht := Nat.testBit_mod_two_pow x k' row0
            have hlt : row0 < k' := by omega
            rw [hz, Nat.zero_testBit] at ht
            simp [hlt, h1] at ht
          have ih' := ih (by omega) (by omega)
          rw [mod_two_pow_succ y k', mod_two_pow_succ x k', hyBit, ih']
          omega
    have hW := hhigh W (by omega) (le_refl W)
    rw [Nat.mod_eq_of_lt hyLt, Nat.mod_eq_of_lt hx] at hW
    omega
  have hyEq : y = x - 1 := by omega
  intro b
  rw [← hyEq]
  by_cases hb : b < W
  · simp [y, hb]
  · have hxBit : x.testBit b = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hb)))
    have hyBit : y.testBit b = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hyLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hb)))
    rw [hyBit, if_neg (by omega), if_neg (by omega), hxBit]

/-! ## 2. `allocWord` Simulation -/

lemma memStartCell_le_usedTapeLen (R W memLen : ℕ) (hW : 1 ≤ W) :
    memStartCell R W ≤ usedTapeLen R W memLen := by
  rw [usedTapeLen_eq_of_pos (R := R) (memLen := memLen) hW]
  omega

private def AllocRowInv {T R : ℕ} (W : ℕ) (regs : Fin R → ℕ) (mem : List ℕ)
    (mRow : Option ℕ) (doneRows : ℕ) (wt : Fin (T + 1) → WorkSym) : Prop :=
  let base := usedTapeLen R W mem.length
  let endPos := base + 3 * (doneRows + 1)
  endPos ≤ T + 1 ∧ (∀ r, regs r < 2 ^ W) ∧ (∀ v ∈ mem, v < 2 ^ W) ∧
  wt ⟨0, Nat.zero_lt_succ T⟩ = WorkSym.blank ∧
  (∀ row col (hk : 1 + row * regColStride R + col < T + 1),
    1 ≤ W → row ≤ W → col < regColStride R →
    wt ⟨1 + row * regColStride R + col, hk⟩ = regBlockSym R W regs mRow row col) ∧
  (∀ off (hk : memStartCell R W + off < T + 1),
    1 ≤ W → off < mem.length * (3 * (W + 1)) →
    wt ⟨memStartCell R W + off, hk⟩ = memCellSym W mem (fun _ _ => false) off) ∧
  (∀ tok (hk0 : base + tok * 3 < T + 1) (hk1 : base + tok * 3 + 1 < T + 1)
      (hk2 : base + tok * 3 + 2 < T + 1),
    tok ≤ doneRows →
    wt ⟨base + tok * 3, hk0⟩ = (if tok = 0 then WorkSym.one else WorkSym.zero) ∧
    wt ⟨base + tok * 3 + 1, hk1⟩ = WorkSym.zero ∧
    wt ⟨base + tok * 3 + 2, hk2⟩ = WorkSym.zero) ∧
  (∀ (k : Fin (T + 1)), endPos ≤ k.val → wt k = WorkSym.blank)

private lemma allocRowInv_nonblank {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {doneRows : ℕ} {wt : Fin (T + 1) → WorkSym}
    (hinv : AllocRowInv W regs mem mRow doneRows wt) (hW : 1 ≤ W)
    {pos : ℕ} (h1 : 1 ≤ pos) (h2 : pos < usedTapeLen R W mem.length + 3 * (doneRows + 1))
    (hk : pos < T + 1) : wt ⟨pos, hk⟩ ≠ WorkSym.blank := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  by_cases hmem : pos < memStartCell R W
  · have hsub : pos - 1 < (W + 1) * regColStride R := by unfold memStartCell at hmem; omega
    have hCpos : 0 < regColStride R := by unfold regColStride; omega
    let row := (pos - 1) / regColStride R
    let col := (pos - 1) % regColStride R
    have hrow : row ≤ W := by
      have hdiv : (pos - 1) / regColStride R < W + 1 :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsub)
      omega
    have hcol : col < regColStride R := Nat.mod_lt _ hCpos
    have hposEq : pos = 1 + row * regColStride R + col := by
      have hdm := Nat.div_add_mod (pos - 1) (regColStride R)
      rw [Nat.mul_comm] at hdm
      change row * regColStride R + col = pos - 1 at hdm
      omega
    have hk' : 1 + row * regColStride R + col < T + 1 := by
      have h1T := hinv.1
      have hltM := regCell_lt_memStart (R := R) (W := W) hrow hcol
      have hmU := memStartCell_le_usedTapeLen R W mem.length hW
      omega
    have heq := hinv.2.2.2.2.1 row col hk' hW hrow hcol
    have hne : wt ⟨pos, hk⟩ = wt ⟨1 + row * regColStride R + col, hk'⟩ := by
      congr 1; apply Fin.ext; simp [hposEq]
    rw [hne, heq]
    unfold regBlockSym boolToWorkSym
    split_ifs <;> decide
  · by_cases hbase : pos < usedTapeLen R W mem.length
    · have hoff : pos - memStartCell R W < mem.length * (3 * (W + 1)) := by omega
      have hk' : memStartCell R W + (pos - memStartCell R W) < T + 1 := by omega
      have heq := hinv.2.2.2.2.2.1 (pos - memStartCell R W) hk' hW hoff
      have hne : wt ⟨pos, hk⟩ = wt ⟨memStartCell R W + (pos - memStartCell R W), hk'⟩ := by
        congr 1; apply Fin.ext; simp; omega
      rw [hne, heq]
      exact memCellSym_ne_blank hoff
    · let d := pos - usedTapeLen R W mem.length
      let tok := d / 3
      let s := d % 3
      have htok : tok ≤ doneRows := by omega
      have hposEq : pos = usedTapeLen R W mem.length + tok * 3 + s := by omega
      have hk0 : usedTapeLen R W mem.length + tok * 3 < T + 1 := by
        have := hinv.1; omega
      have hk1 : usedTapeLen R W mem.length + tok * 3 + 1 < T + 1 := by
        have := hinv.1; omega
      have hk2 : usedTapeLen R W mem.length + tok * 3 + 2 < T + 1 := by
        have := hinv.1; omega
      have hcells := hinv.2.2.2.2.2.2.1 tok hk0 hk1 hk2 htok
      have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs with hs0 | hs1 | hs2
      · have heq : wt ⟨pos, hk⟩ = wt ⟨usedTapeLen R W mem.length + tok * 3, hk0⟩ := by
          congr 1; apply Fin.ext; simp [hposEq, hs0]
        rw [heq, hcells.1]; split_ifs <;> decide
      · have heq : wt ⟨pos, hk⟩ = wt ⟨usedTapeLen R W mem.length + tok * 3 + 1, hk1⟩ := by
          congr 1; apply Fin.ext; simp [hposEq, hs1]
        rw [heq, hcells.2.1]; decide
      · have heq : wt ⟨pos, hk⟩ = wt ⟨usedTapeLen R W mem.length + tok * 3 + 2, hk2⟩ := by
          congr 1; apply Fin.ext; simp [hposEq, hs2]
        rw [heq, hcells.2.2]; decide

private lemma allocRowInv_append_zero {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {doneRows : ℕ} {wt : Fin (T + 1) → WorkSym}
    (hinv : AllocRowInv W regs mem mRow doneRows wt)
    (hT : usedTapeLen R W mem.length + 3 * (doneRows + 2) ≤ T + 1)
    (hk0 : usedTapeLen R W mem.length + (doneRows + 1) * 3 < T + 1)
    (hk1 : usedTapeLen R W mem.length + (doneRows + 1) * 3 + 1 < T + 1)
    (hk2 : usedTapeLen R W mem.length + (doneRows + 1) * 3 + 2 < T + 1) :
    let wt1 := Function.update wt ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3, hk0⟩
      WorkSym.zero
    let wt2 := Function.update wt1 ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 1, hk1⟩
      WorkSym.zero
    let wt3 := Function.update wt2 ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 2, hk2⟩
      WorkSym.zero
    AllocRowInv W regs mem mRow (doneRows + 1) wt3 := by
  intro wt1 wt2 wt3
  refine ⟨by simpa [Nat.add_assoc] using hT, hinv.2.1, hinv.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [wt3, wt2, wt1]
    rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
      Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
      Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
    exact hinv.2.2.2.1
  · intro row col hk hW hrow hcol
    have hltM := regCell_lt_memStart (R := R) (W := W) (row := row) (col := col) hrow hcol
    have hmU := memStartCell_le_usedTapeLen R W mem.length hW
    dsimp only [wt3, wt2, wt1]
    rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
      Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
      Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
    exact hinv.2.2.2.2.1 row col hk hW hrow hcol
  · intro off hk hW hoff
    have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
    dsimp only [wt3, wt2, wt1]
    rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
      Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
      Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
    exact hinv.2.2.2.2.2.1 off hk hW hoff
  · intro tok hka hkb hkc htok
    by_cases heq : tok = doneRows + 1
    · subst heq
      have hne0 : (⟨usedTapeLen R W mem.length + (doneRows + 1) * 3, hk0⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 1, hk1⟩ := by
        apply Fin.ne_of_val_ne; simp
      have hne02 : (⟨usedTapeLen R W mem.length + (doneRows + 1) * 3, hk0⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 2, hk2⟩ := by
        apply Fin.ne_of_val_ne; simp
      have hne12 : (⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 1, hk1⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 2, hk2⟩ := by
        apply Fin.ne_of_val_ne; simp
      simp only [show doneRows + 1 ≠ 0 by omega, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · simp [wt3, wt2, wt1]
      · simp [wt3, wt2]
      · simp [wt3]
    · have hlt : tok ≤ doneRows := by omega
      have hprev := hinv.2.2.2.2.2.2.1 tok hka hkb hkc hlt
      have hne0 : (⟨usedTapeLen R W mem.length + tok * 3, hka⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3, hk0⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; omega
      have hne1 : (⟨usedTapeLen R W mem.length + tok * 3, hka⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 1, hk1⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; omega
      have hne2 : (⟨usedTapeLen R W mem.length + tok * 3, hka⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 2, hk2⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; omega
      have hne10 : (⟨usedTapeLen R W mem.length + tok * 3 + 1, hkb⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3, hk0⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; omega
      have hne11 : (⟨usedTapeLen R W mem.length + tok * 3 + 1, hkb⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 1, hk1⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; omega
      have hne12 : (⟨usedTapeLen R W mem.length + tok * 3 + 1, hkb⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 2, hk2⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; omega
      have hne20 : (⟨usedTapeLen R W mem.length + tok * 3 + 2, hkc⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3, hk0⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; omega
      have hne21 : (⟨usedTapeLen R W mem.length + tok * 3 + 2, hkc⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 1, hk1⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; omega
      have hne22 : (⟨usedTapeLen R W mem.length + tok * 3 + 2, hkc⟩ : Fin (T + 1)) ≠
          ⟨usedTapeLen R W mem.length + (doneRows + 1) * 3 + 2, hk2⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; omega
      dsimp only [wt3, wt2, wt1]
      refine ⟨?_, ?_, ?_⟩
      · simp only [Function.update_of_ne hne2, Function.update_of_ne hne1,
          Function.update_of_ne hne0]
        exact hprev.1
      · simp only [Function.update_of_ne hne12, Function.update_of_ne hne11,
          Function.update_of_ne hne10]
        exact hprev.2.1
      · simp only [Function.update_of_ne hne22, Function.update_of_ne hne21,
          Function.update_of_ne hne20]
        exact hprev.2.2
  · intro k hk
    have hk' : usedTapeLen R W mem.length + 3 * (doneRows + 1) ≤ k.val := by omega
    dsimp only [wt3, wt2, wt1]
    rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
      Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
      Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
    exact hinv.2.2.2.2.2.2.2 k hk'

private lemma allocRowInv_set_markRow {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {doneRows : ℕ} {wt : Fin (T + 1) → WorkSym}
    (hinv : AllocRowInv W regs mem mRow doneRows wt) (hW : 1 ≤ W)
    {row : ℕ} (hrow : row < W) (flag : Bool)
    (hk : 1 + row * regColStride R + (R + 1) < T + 1)
    {mRow' : Option ℕ}
    (hmEq : ∀ rw, rw < W → (mRow' = some rw ↔
      if rw = row then flag = true else mRow = some rw)) :
    AllocRowInv W regs mem mRow' doneRows
      (Function.update wt ⟨1 + row * regColStride R + (R + 1), hk⟩
        (if flag then WorkSym.one else WorkSym.zero)) := by
  have hltM := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
    (le_of_lt hrow) (by unfold regColStride; omega)
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
    exact hinv.2.2.2.1
  · intro r' c' hk' _ hr' hc'
    by_cases hhit : r' = row ∧ c' = R + 1
    · rcases hhit with ⟨rfl, rfl⟩
      have heqIdx : (⟨1 + r' * regColStride R + (R + 1), hk'⟩ : Fin (T + 1)) =
          ⟨1 + r' * regColStride R + (R + 1), hk⟩ := rfl
      rw [heqIdx, Function.update_self]
      unfold regBlockSym
      have hne0 : R + 1 ≠ 0 := by omega
      have hnle : ¬ (R + 1 ≤ R) := by omega
      rw [dif_neg hne0, dif_neg hnle]
      have hiff := hmEq r' hrow
      by_cases hf : flag = true
      · simp [hf, hiff, hrow]
      · simp [hf, hiff]
    · have hne : (⟨1 + r' * regColStride R + c', hk'⟩ : Fin (T + 1)) ≠
          ⟨1 + row * regColStride R + (R + 1), hk⟩ := by
        apply Fin.ne_of_val_ne; dsimp only; intro heq
        have hdiv := congrArg (· / regColStride R) (show r' * regColStride R + c' =
          row * regColStride R + (R + 1) by omega)
        rw [Nat.mul_comm r' _, Nat.mul_add_div (by unfold regColStride; omega),
          Nat.div_eq_of_lt hc', Nat.add_zero,
          Nat.mul_comm row _, Nat.mul_add_div (by unfold regColStride; omega),
          Nat.div_eq_of_lt (by unfold regColStride; omega), Nat.add_zero] at hdiv
        subst hdiv
        exact hhit ⟨rfl, by omega⟩
      rw [Function.update_of_ne hne, hinv.2.2.2.2.1 r' c' hk' hW hr' hc']
      unfold regBlockSym
      by_cases h0 : c' = 0
      · simp [h0]
      · by_cases hR : c' ≤ R
        · simp [h0, hR]
        · have hcEq : c' = R + 1 := by unfold regColStride at hc'; omega
          subst hcEq
          have hrNe : r' ≠ row := fun heq => hhit ⟨heq, rfl⟩
          by_cases hrW : r' < W
          · have hiff := hmEq r' hrW
            rw [if_neg hrNe] at hiff
            simp [hR, hrW, hiff]
          · simp [hR, hrW]
  · intro off hk' _ hoff
    rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
    exact hinv.2.2.2.2.2.1 off hk' hW hoff
  · intro tok hka hkb hkc htok
    have hprev := hinv.2.2.2.2.2.2.1 tok hka hkb hkc htok
    have hne0 : (⟨usedTapeLen R W mem.length + tok * 3, hka⟩ : Fin (T + 1)) ≠
        ⟨1 + row * regColStride R + (R + 1), hk⟩ := by
      apply Fin.ne_of_val_ne; dsimp only; omega
    have hne1 : (⟨usedTapeLen R W mem.length + tok * 3 + 1, hkb⟩ : Fin (T + 1)) ≠
        ⟨1 + row * regColStride R + (R + 1), hk⟩ := by
      apply Fin.ne_of_val_ne; dsimp only; omega
    have hne2 : (⟨usedTapeLen R W mem.length + tok * 3 + 2, hkc⟩ : Fin (T + 1)) ≠
        ⟨1 + row * regColStride R + (R + 1), hk⟩ := by
      apply Fin.ne_of_val_ne; dsimp only; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne hne0]; exact hprev.1
    · rw [Function.update_of_ne hne1]; exact hprev.2.1
    · rw [Function.update_of_ne hne2]; exact hprev.2.2
  · intro k hk'
    rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
    exact hinv.2.2.2.2.2.2.2 k hk'

private lemma allocRowInv_to_wordTapeInv {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {wt : Fin (T + 1) → WorkSym} (hinv : AllocRowInv W regs mem none W wt)
    (hW : 1 ≤ W) : WordTapeInv W regs (mem ++ [0]) wt := by
  have hU1 := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length + 1) hW
  have hU0 := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hlen : (mem ++ [0]).length = mem.length + 1 := by simp
  refine ⟨?_, hinv.2.1, ?_, hinv.2.2.2.1, fun h => by omega, hinv.2.2.2.2.1, ?_, ?_⟩
  · rw [hlen, hU1, Nat.add_mul, Nat.one_mul]
    have h1 := hinv.1
    rw [hU0] at h1
    have h3 : 3 * (W + 1) = 3 * W + 3 := by ring
    omega
  · intro v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hinv.2.2.1 v hv
    · exact Nat.pow_pos (by omega)
  · intro off hk _ hoff
    rw [hlen] at hoff
    by_cases hprev : off < mem.length * (3 * (W + 1))
    · have := hinv.2.2.2.2.2.1 off hk hW hprev
      rw [this]
      have hidx : off / (3 * (W + 1)) < mem.length :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hprev)
      have hidx' : off / (3 * (W + 1)) < (mem ++ [0]).length := by simp; omega
      unfold memCellSym; dsimp only
      rw [dif_pos hidx, dif_pos hidx']
      simp [List.getElem_append_left hidx]
    · have h2 : off < 3 * (W + 1) * mem.length + 3 * (W + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm mem.length _] at hoff; exact hoff
      have hprev' : ¬ off < 3 * (W + 1) * mem.length := by
        rw [Nat.mul_comm] at hprev; exact hprev
      have hdiv : off / (3 * (W + 1)) = mem.length := by
        have hoffEq : off = 3 * (W + 1) * mem.length + (off - 3 * (W + 1) * mem.length) := by
          omega
        rw [hoffEq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : off % (3 * (W + 1)) = off - 3 * (W + 1) * mem.length := by
        have hoffEq : off = 3 * (W + 1) * mem.length + (off - 3 * (W + 1) * mem.length) := by
          omega
        conv_lhs => rw [hoffEq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      let d := off - 3 * (W + 1) * mem.length
      let tok := d / 3
      let s := d % 3
      have htok : tok ≤ W := by omega
      have h1 := hinv.1
      have h3 : 3 * (W + 1) = 3 * W + 3 := by ring
      have hk0 : usedTapeLen R W mem.length + tok * 3 < T + 1 := by omega
      have hk1 : usedTapeLen R W mem.length + tok * 3 + 1 < T + 1 := by omega
      have hk2 : usedTapeLen R W mem.length + tok * 3 + 2 < T + 1 := by omega
      have hcells := hinv.2.2.2.2.2.2.1 tok hk0 hk1 hk2 htok
      have helem : (mem ++ [0])[mem.length]'(by simp) = 0 := by simp
      have heqS : (off - 3 * (W + 1) * mem.length) / 3 = tok := rfl
      have heqM : (off - 3 * (W + 1) * mem.length) % 3 = s := rfl
      unfold memCellSym boolToWorkSym; dsimp only
      rw [dif_pos (by rw [hdiv]; simp)]
      simp only [hdiv, hmod, heqS, heqM]
      have hdEq : tok * 3 + s = d := by
        have := Nat.div_add_mod d 3
        rw [Nat.mul_comm] at this
        exact this
      have heComm : mem.length * (3 * (W + 1)) = 3 * (W + 1) * mem.length := Nat.mul_comm _ _
      have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs with hs0 | hs1 | hs2
      · have heq : wt ⟨memStartCell R W + off, hk⟩ =
            wt ⟨usedTapeLen R W mem.length + tok * 3, hk0⟩ := by
          congr 1; apply Fin.ext; dsimp only; rw [hU0, heComm]; omega
        rw [heq, hcells.1]
        by_cases ht0 : tok = 0 <;> simp [ht0, hs0]
      · have heq : wt ⟨memStartCell R W + off, hk⟩ =
            wt ⟨usedTapeLen R W mem.length + tok * 3 + 1, hk1⟩ := by
          congr 1; apply Fin.ext; dsimp only; rw [hU0, heComm]; omega
        rw [heq, hcells.2.1]
        by_cases ht0 : tok = 0 <;> simp [ht0, hs1]
      · have heq : wt ⟨memStartCell R W + off, hk⟩ =
            wt ⟨usedTapeLen R W mem.length + tok * 3 + 2, hk2⟩ := by
          congr 1; apply Fin.ext; dsimp only; rw [hU0, heComm]; omega
        rw [heq, hcells.2.2]
        by_cases ht0 : tok = 0 <;> simp [ht0, hs2, helem]
  · intro k hk
    rw [hlen, hU1, Nat.add_mul, Nat.one_mul] at hk
    apply hinv.2.2.2.2.2.2.2 k
    rw [hU0]
    have h3 : 3 * (W + 1) = 3 * W + 3 := by ring
    omega

private lemma runVM_allocWord_advMark_find {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.allocWord next))
    (regs : Fin R → ℕ) (mem : List ℕ) (doneRows : ℕ) (wt : Fin (T + 1) → WorkSym)
    (row : ℕ) (hinv : AllocRowInv W regs mem (some row) doneRows wt)
    (hW : 1 ≤ W) (hrow : row < W)
    (dh wh k rem : ℕ) (hkLe : k ≤ row) (hrem : (row - k) * (regColStride R + 1) ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + (3 * regColStride R + 5), dh, wh,
        1 + k * regColStride R + (R + 1), wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen
      (rem - (row - k) * (regColStride R + 1))
      ⟨pc * wordStride R + (3 * regColStride R + 5), dh, wh,
        1 + row * regColStride R + (R + 1), wt⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  have hTmem : memStartCell R W ≤ T + 1 := by have := hinv.1; omega
  have hsubAdv : ∀ s, 3 * regColStride R + 5 ≤ s →
      s < 3 * regColStride R + 5 + (2 * regColStride R + 2) → ∀ _ds _ws wks,
      compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next) s _ds _ws wks =
        subAdvMark R prog.length pc (3 * regColStride R + 5)
          (5 * regColStride R + 7) (5 * regColStride R + 10) s wks := by
    intro s hs1 hs2 ds ws wks
    unfold compileWordInstr compileAllocWord; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
  induction hd : (row - k) generalizing k rem with
  | zero =>
    have heq : k = row := by omega
    subst k; simp only [Nat.zero_mul, Nat.sub_zero]
  | succ d ih =>
    have hlt : k < row := by omega
    rw [show row - k = d + 1 from hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hkM : 1 + k * regColStride R + (R + 1) < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := k) (col := R + 1)
        (by omega) (by omega)
      omega
    have hmM : 1 + k * regColStride R + (R + 1) < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := k + 1) (col := R + 1)
        (by omega) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hread0 : wt ⟨1 + k * regColStride R + (R + 1), hkM⟩ = WorkSym.zero := by
      have := hinv.2.2.2.2.1 k (R + 1) hkM hW (by omega) (by omega)
      simpa [regBlockSym, show R + 1 ≠ 0 by omega, show ¬ (R + 1 ≤ R) by omega,
        show k < W by omega, show row ≠ k by omega] using this
    have hsLt0 : 3 * regColStride R + 5 < wordStride R := by unfold wordStride regColStride; omega
    have htr0 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (3 * regColStride R + 5) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wt ⟨1 + k * regColStride R + (R + 1), hkM⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (3 * regColStride R + 5 + 1)⟩ := by
      rw [hsubAdv _ (le_refl _) (by omega)]; unfold subAdvMark; simp [hread0]
    have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc
      (3 * regColStride R + 5) dh wh (1 + k * regColStride R + (R + 1)) wt hpc hsLt0
      (WordInstr.allocWord next) hins hkM
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (3 * regColStride R + 5 + 1)⟩
      htr0.symm dh wh (1 + (k + 1) * regColStride R)
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_right hmM]; congr 1; rw [Nat.add_mul, Nat.one_mul, hC]; omega)
    have hu0 : Function.update wt ⟨1 + k * regColStride R + (R + 1), hkM⟩ WorkSym.zero = wt := by
      ext i; by_cases hi : i = ⟨1 + k * regColStride R + (R + 1), hkM⟩
      · subst hi; rw [Function.update_self, hread0]
      · rw [Function.update_of_ne hi]
    rw [hu0] at hst0
    obtain ⟨r1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r0 ≠ 0)
    have hk1 : 1 + (k + 1) * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := k + 1) (col := 0) (by omega) (by omega)
      omega
    have hm1 : 1 + (k + 1) * regColStride R < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := k + 1) (col := 1) (by omega) (by omega)
      omega
    have hread1 : wt ⟨1 + (k + 1) * regColStride R, hk1⟩ = WorkSym.one := by
      have := hinv.2.2.2.2.1 (k + 1) 0 hk1 hW (by omega) (by omega)
      simpa [regBlockSym, show k + 1 < W by omega] using this
    have hsLt1 : 3 * regColStride R + 5 + 1 < wordStride R := by
      unfold wordStride regColStride; omega
    have htr1 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (3 * regColStride R + 5 + 1) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wt ⟨1 + (k + 1) * regColStride R, hk1⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (3 * regColStride R + 5 + 2)⟩ := by
      rw [hsubAdv _ (by omega) (by omega)]; unfold subAdvMark; simp [hread1]
    have hst1 := runVM_subStep prog hr dataBits M witBits wLen r1 pc
      (3 * regColStride R + 5 + 1) dh wh (1 + (k + 1) * regColStride R) wt hpc hsLt1
      (WordInstr.allocWord next) hins hk1
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (3 * regColStride R + 5 + 2)⟩
      htr1.symm dh wh (1 + (k + 1) * regColStride R + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm1)
    have hu1 : Function.update wt ⟨1 + (k + 1) * regColStride R, hk1⟩ WorkSym.one = wt := by
      ext i; by_cases hi : i = ⟨1 + (k + 1) * regColStride R, hk1⟩
      · subst hi; rw [Function.update_self, hread1]
      · rw [Function.update_of_ne hi]
    rw [hu1] at hst1
    have hwWalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc
      (WordInstr.allocWord next) hins (regColStride R - 2)
      (fun i => 3 * regColStride R + 5 + (2 + i))
      (fun i hi => by unfold wordStride regColStride at *; omega) ?_ dh wh
      (1 + (k + 1) * regColStride R + 1) r1 ?_ (by omega) wt
    · rw [Nat.add_zero] at hwWalk
      set rem2 := r1 - (regColStride R - 2)
      obtain ⟨r2, hr2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem2 ≠ 0)
      have hk2 : 1 + (k + 1) * regColStride R + (R + 1) < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := k + 1) (col := R + 1)
          (by omega) (by omega)
        omega
      have hsLt2 : 3 * regColStride R + 5 + regColStride R < wordStride R := by
        unfold wordStride regColStride; omega
      have htr2 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
          (3 * regColStride R + 5 + regColStride R) (readEndmarkedTape dataBits M dh)
          (readEndmarkedTape witBits wLen wh) (wt ⟨1 + (k + 1) * regColStride R + (R + 1), hk2⟩) =
          ⟨wt ⟨1 + (k + 1) * regColStride R + (R + 1), hk2⟩, TapeMove.stay, TapeMove.stay,
            TapeMove.stay, pc * wordStride R + (3 * regColStride R + 5)⟩ := by
        rw [hsubAdv _ (by omega) (by omega)]; unfold subAdvMark; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      have hst2 := runVM_subStep prog hr dataBits M witBits wLen r2 pc
        (3 * regColStride R + 5 + regColStride R) dh wh
        (1 + (k + 1) * regColStride R + (R + 1)) wt hpc hsLt2
        (WordInstr.allocWord next) hins hk2
        ⟨wt ⟨1 + (k + 1) * regColStride R + (R + 1), hk2⟩, TapeMove.stay, TapeMove.stay,
          TapeMove.stay, pc * wordStride R + (3 * regColStride R + 5)⟩
        htr2.symm dh wh (1 + (k + 1) * regColStride R + (R + 1))
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
      have hu2 : Function.update wt ⟨1 + (k + 1) * regColStride R + (R + 1), hk2⟩
          (wt ⟨1 + (k + 1) * regColStride R + (R + 1), hk2⟩) = wt :=
        Function.update_eq_self _ wt
      rw [hu2] at hst2
      have hih := ih (k + 1) r2 (by omega)
        (by
          rw [show row - (k + 1) = d by omega]
          rw [Nat.succ_eq_add_one] at hr2
          dsimp only [rem2] at hr2
          omega)
        (by omega)
      dsimp only at hst0 hst1 hst2
      rw [Nat.succ_eq_add_one] at hr2 ⊢
      rw [show 2 + (regColStride R - 2) = regColStride R by omega] at hwWalk
      rw [show 1 + (k + 1) * regColStride R + 1 + (regColStride R - 2) =
        1 + (k + 1) * regColStride R + (R + 1) by omega] at hwWalk
      rw [hst0, hst1, hwWalk, hr2, hst2, hih]
      congr 1
      dsimp only [rem2] at hr2
      have hC2 : (d + 1) * (regColStride R + 1) =
          d * (regColStride R + 1) + (regColStride R + 1) := by ring
      omega
    · intro i hi ds ws wks
      rw [hsubAdv _ (by omega) (by omega)]; unfold subAdvMark; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      congr 1; omega
    · have := regCell_lt_memStart (R := R) (W := W) (row := k + 1) (col := R + 1)
        (by omega) (by omega)
      omega

private lemma runVM_allocWord_advMark_from_row0 {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.allocWord next))
    (regs : Fin R → ℕ) (mem : List ℕ) (doneRows : ℕ) (wt : Fin (T + 1) → WorkSym)
    (row : ℕ) (hinv : AllocRowInv W regs mem (some row) doneRows wt)
    (hW : 1 ≤ W) (hrow : row < W)
    (dh wh rem : ℕ) (hrem : row * (regColStride R + 1) + (regColStride R + 2) ≤ rem) :
    let mRow' := if row + 1 < W then some (row + 1) else none
    let targetSub := if row + 1 < W then 5 * regColStride R + 7 else 5 * regColStride R + 10
    let targetHead := if row + 1 < W then 1 + (row + 1) * regColStride R + (R + 1)
      else 1 + W * regColStride R
    let steps := if row + 1 < W then row * (regColStride R + 1) + (regColStride R + 2)
      else row * (regColStride R + 1) + 2
    ∃ (wt' : Fin (T + 1) → WorkSym),
      AllocRowInv W regs mem mRow' doneRows wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (3 * regColStride R + 5), dh, wh, 1 + R + 1, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + targetSub, dh, wh, targetHead, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  have hTmem : memStartCell R W ≤ T + 1 := by have := hinv.1; omega
  have hsubAdv : ∀ s, 3 * regColStride R + 5 ≤ s →
      s < 3 * regColStride R + 5 + (2 * regColStride R + 2) → ∀ _ds _ws wks,
      compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next) s _ds _ws wks =
        subAdvMark R prog.length pc (3 * regColStride R + 5)
          (5 * regColStride R + 7) (5 * regColStride R + 10) s wks := by
    intro s hs1 hs2 ds ws wks
    unfold compileWordInstr compileAllocWord; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
  have hfind := runVM_allocWord_advMark_find prog hr dataBits M witBits wLen hpc hins
    regs mem doneRows wt row hinv hW hrow dh wh 0 rem (Nat.zero_le _) (by rw [Nat.sub_zero]; omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hfind
  set remA := rem - row * (regColStride R + 1)
  obtain ⟨rA, hrA⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remA ≠ 0)
  have hkM : 1 + row * regColStride R + (R + 1) < T + 1 := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
      (le_of_lt hrow) (by omega)
    omega
  have hmM : 1 + row * regColStride R + (R + 1) < T := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := 0)
      (by omega) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hread1 : wt ⟨1 + row * regColStride R + (R + 1), hkM⟩ = WorkSym.one := by
    have := hinv.2.2.2.2.1 row (R + 1) hkM hW (le_of_lt hrow) (by omega)
    simpa [regBlockSym, show R + 1 ≠ 0 by omega, show ¬ (R + 1 ≤ R) by omega, hrow] using this
  have hsLt0 : 3 * regColStride R + 5 < wordStride R := by unfold wordStride regColStride; omega
  have htr0 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
      (3 * regColStride R + 5) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wt ⟨1 + row * regColStride R + (R + 1), hkM⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (3 * regColStride R + 5 + regColStride R + 1)⟩ := by
    rw [hsubAdv _ (le_refl _) (by omega)]; unfold subAdvMark; simp [hread1]
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen rA pc
    (3 * regColStride R + 5) dh wh (1 + row * regColStride R + (R + 1)) wt hpc hsLt0
    (WordInstr.allocWord next) hins hkM
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (3 * regColStride R + 5 + regColStride R + 1)⟩
    htr0.symm dh wh (1 + (row + 1) * regColStride R)
    (stepHead_stay _ _) (stepHead_stay _ _)
    (by rw [stepHead_right hmM]; congr 1; rw [Nat.add_mul, Nat.one_mul, hC]; omega)
  set wt1 := Function.update wt ⟨1 + row * regColStride R + (R + 1), hkM⟩ WorkSym.zero
  have hinv1 : AllocRowInv W regs mem none doneRows wt1 := by
    have := allocRowInv_set_markRow hinv hW hrow false hkM (mRow' := none) (fun rw hrw => by
      by_cases heq : rw = row
      · simp [heq]
      · simp [heq, Ne.symm heq])
    simpa only [Bool.false_eq_true, ↓reduceIte] using this
  obtain ⟨rB, hrB⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rA ≠ 0)
  have hkC : 1 + (row + 1) * regColStride R < T + 1 := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := 0)
      (by omega) (by omega)
    omega
  by_cases hltW : row + 1 < W
  · have hmC : 1 + (row + 1) * regColStride R < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := 1)
        (by omega) (by omega)
      omega
    have hreadC : wt1 ⟨1 + (row + 1) * regColStride R, hkC⟩ = WorkSym.one := by
      have := hinv1.2.2.2.2.1 (row + 1) 0 hkC hW (by omega) (by omega)
      simpa [regBlockSym, hltW] using this
    have hsLt1 : 3 * regColStride R + 5 + regColStride R + 1 < wordStride R := by
      unfold wordStride regColStride; omega
    have htr1 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (3 * regColStride R + 5 + regColStride R + 1) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wt1 ⟨1 + (row + 1) * regColStride R, hkC⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (3 * regColStride R + 5 + regColStride R + 2)⟩ := by
      rw [hsubAdv _ (by omega) (by omega)]; unfold subAdvMark; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hreadC]
      simp
    have hst1 := runVM_subStep prog hr dataBits M witBits wLen rB pc
      (3 * regColStride R + 5 + regColStride R + 1) dh wh (1 + (row + 1) * regColStride R) wt1
      hpc hsLt1 (WordInstr.allocWord next) hins hkC
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (3 * regColStride R + 5 + regColStride R + 2)⟩
      htr1.symm dh wh (1 + (row + 1) * regColStride R + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hmC)
    have hu1 : Function.update wt1 ⟨1 + (row + 1) * regColStride R, hkC⟩ WorkSym.one = wt1 := by
      ext i; by_cases hi : i = ⟨1 + (row + 1) * regColStride R, hkC⟩
      · subst hi; rw [Function.update_self, hreadC]
      · rw [Function.update_of_ne hi]
    rw [hu1] at hst1
    have hwWalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc
      (WordInstr.allocWord next) hins (regColStride R - 2)
      (fun i => 3 * regColStride R + 5 + (regColStride R + 2 + i))
      (fun i hi => by unfold wordStride regColStride at *; omega) ?_ dh wh
      (1 + (row + 1) * regColStride R + 1) rB ?_ (by omega) wt1
    · rw [Nat.add_zero, show 3 * regColStride R + 5 + (regColStride R + 2) =
        3 * regColStride R + 5 + regColStride R + 2 by ring] at hwWalk
      set remEnd := rB - (regColStride R - 2)
      obtain ⟨rEnd, hrEnd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remEnd ≠ 0)
      have hkEnd : 1 + (row + 1) * regColStride R + (R + 1) < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := R + 1)
          (by omega) (by omega)
        omega
      have hsLtEnd : 3 * regColStride R + 5 + 2 * regColStride R < wordStride R := by
        unfold wordStride regColStride; omega
      have htr2C : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
          (3 * regColStride R + 5 + 2 * regColStride R) (readEndmarkedTape dataBits M dh)
          (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hkEnd⟩) =
          ⟨wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hkEnd⟩, TapeMove.stay, TapeMove.stay,
            TapeMove.stay,
            pc * wordStride R + (3 * regColStride R + 5 + 2 * regColStride R + 1)⟩ := by
        rw [hsubAdv _ (by omega) (by omega)]; unfold subAdvMark; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), if_neg (by omega)]
      have hst2C := runVM_subStep prog hr dataBits M witBits wLen rEnd pc
        (3 * regColStride R + 5 + 2 * regColStride R) dh wh
        (1 + (row + 1) * regColStride R + (R + 1)) wt1 hpc hsLtEnd
        (WordInstr.allocWord next) hins hkEnd
        ⟨wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hkEnd⟩, TapeMove.stay, TapeMove.stay,
          TapeMove.stay, pc * wordStride R + (3 * regColStride R + 5 + 2 * regColStride R + 1)⟩
        htr2C.symm dh wh (1 + (row + 1) * regColStride R + (R + 1))
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
      have hu2C : Function.update wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hkEnd⟩
          (wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hkEnd⟩) = wt1 :=
        Function.update_eq_self _ wt1
      rw [hu2C] at hst2C
      obtain ⟨rFin, hrFin⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rEnd ≠ 0)
      have hsLtFin : 3 * regColStride R + 5 + 2 * regColStride R + 1 < wordStride R := by
        unfold wordStride regColStride; omega
      have htrFin : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
          (3 * regColStride R + 5 + 2 * regColStride R + 1) (readEndmarkedTape dataBits M dh)
          (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hkEnd⟩) =
          ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            pc * wordStride R + (5 * regColStride R + 7)⟩ := by
        rw [hsubAdv _ (by omega) (by omega)]; unfold subAdvMark; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
      have hstFin := runVM_subStep prog hr dataBits M witBits wLen rFin pc
        (3 * regColStride R + 5 + 2 * regColStride R + 1) dh wh
        (1 + (row + 1) * regColStride R + (R + 1)) wt1 hpc hsLtFin
        (WordInstr.allocWord next) hins hkEnd
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          pc * wordStride R + (5 * regColStride R + 7)⟩
        htrFin.symm dh wh (1 + (row + 1) * regColStride R + (R + 1))
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
      set wt2 := Function.update wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hkEnd⟩ WorkSym.one
      have hinv2 : AllocRowInv W regs mem (some (row + 1)) doneRows wt2 := by
        have := allocRowInv_set_markRow hinv1 hW hltW true hkEnd (mRow' := some (row + 1))
          (fun rw _ => by
            by_cases heq : rw = row + 1
            · simp [heq]
            · simp [heq, Ne.symm heq])
        simpa only [↓reduceIte] using this
      refine ⟨wt2, ?_, ?_⟩
      · simpa [hltW] using hinv2
      · simp only [hltW, ↓reduceIte]
        dsimp only at hst0 hst1 hst2C hstFin
        rw [show 1 + (row + 1) * regColStride R + 1 + (regColStride R - 2) =
          1 + (row + 1) * regColStride R + (R + 1) by omega] at hwWalk
        rw [show regColStride R + 2 + (regColStride R - 2) = 2 * regColStride R by omega] at hwWalk
        rw [Nat.succ_eq_add_one] at hrA hrB hrEnd hrFin
        rw [show 1 + R + 1 = 1 + (R + 1) from rfl, hfind, hrA, hst0, hrB, hst1, hwWalk, hrEnd,
          hst2C, hrFin, hstFin]
        congr 1; omega
    · intro i hi ds ws wks
      rw [hsubAdv _ (by omega) (by omega)]; unfold subAdvMark; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), if_pos (by omega)]
      congr 1; omega
    · have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := R + 1)
        (by omega) (by omega)
      omega
  · have hEqW : row + 1 = W := by omega
    have hreadC : wt1 ⟨1 + (row + 1) * regColStride R, hkC⟩ = WorkSym.zero := by
      have := hinv1.2.2.2.2.1 (row + 1) 0 hkC hW (by omega) (by omega)
      simpa [regBlockSym, hEqW] using this
    have hsLt1 : 3 * regColStride R + 5 + regColStride R + 1 < wordStride R := by
      unfold wordStride regColStride; omega
    have htr1 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (3 * regColStride R + 5 + regColStride R + 1) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wt1 ⟨1 + (row + 1) * regColStride R, hkC⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          pc * wordStride R + (5 * regColStride R + 10)⟩ := by
      rw [hsubAdv _ (by omega) (by omega)]; unfold subAdvMark; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hreadC]
      simp
    have hst1 := runVM_subStep prog hr dataBits M witBits wLen rB pc
      (3 * regColStride R + 5 + regColStride R + 1) dh wh (1 + (row + 1) * regColStride R) wt1
      hpc hsLt1 (WordInstr.allocWord next) hins hkC
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        pc * wordStride R + (5 * regColStride R + 10)⟩
      htr1.symm dh wh (1 + (row + 1) * regColStride R)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
    have hu1 : Function.update wt1 ⟨1 + (row + 1) * regColStride R, hkC⟩ WorkSym.zero = wt1 := by
      ext i; by_cases hi : i = ⟨1 + (row + 1) * regColStride R, hkC⟩
      · subst hi; rw [Function.update_self, hreadC]
      · rw [Function.update_of_ne hi]
    rw [hu1] at hst1
    refine ⟨wt1, ?_, ?_⟩
    · simpa [hltW] using hinv1
    · simp only [hltW, ↓reduceIte]
      dsimp only at hst0 hst1
      rw [Nat.succ_eq_add_one] at hrA hrB
      rw [show 1 + R + 1 = 1 + (R + 1) from rfl, hfind, hrA, hst0, hrB, hst1, hEqW]
      congr 1; omega

private lemma runVM_allocWord_loop {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.allocWord next))
    (regs : Fin R → ℕ) (mem : List ℕ) (hW : 1 ≤ W)
    (hT : usedTapeLen R W (mem.length + 1) ≤ T) (dh wh : ℕ) :
    ∀ (row remL : ℕ), row ≤ W → ∀ (wtL : Fin (T + 1) → WorkSym),
      AllocRowInv W regs mem (if row < W then some row else none) row wtL →
      (W - row) * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
        4 * regColStride R + 12) + 2 * regColStride R + 2 * W * regColStride R + 4 ≤ remL →
      ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
        steps ≤ (W - row) * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
          4 * regColStride R + 12) + 2 * regColStride R + 2 * W * regColStride R + 4 ∧
        WordTapeInv W regs (mem ++ [0]) wt' ∧
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen remL
          ⟨pc * wordStride R + (if row < W then 5 * regColStride R + 7
            else 5 * regColStride R + 10), dh, wh,
            if row < W then 1 + row * regColStride R + (R + 1)
            else 1 + W * regColStride R, wtL⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (remL - steps)
          ⟨wordTarget (wordStride R) prog.length next, dh, wh, 0, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  let base := usedTapeLen R W mem.length
  have hU0 : base = memStartCell R W + mem.length * (3 * (W + 1)) :=
    usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hU1 := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length + 1) hW
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  have hUle : base + 3 * (W + 1) = usedTapeLen R W (mem.length + 1) := by
    rw [hU0, hU1, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hT0 : base ≤ T := by omega
  have hmemPos : 1 ≤ memStartCell R W := by unfold memStartCell; omega
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by
    have h1 : 1 ≤ memStartCell R W := hmemPos
    have h2 : memStartCell R W ≤ usedTapeLen R W (mem.length + 1) :=
      memStartCell_le_usedTapeLen R W (mem.length + 1) hW
    omega
  have hW1 : W * (regColStride R + 1) = W * regColStride R + W := by ring
  have h2 : W ≤ W * regColStride R := Nat.le_mul_of_pos_right W (by rw [hC]; omega)
  have hRC : R + 1 ≤ regColStride R := by rw [hC]; omega
  have h2WC : 2 * W * regColStride R = W * regColStride R + W * regColStride R := by ring
  intro row
  induction hd : (W - row) generalizing row with
  | zero =>
    intro remL hrow wtL hinvL hneed
    have hEqW : row = W := by omega
    subst row
    simp only [lt_irrefl, ↓reduceIte] at hinvL ⊢
    rw [Nat.zero_mul, Nat.zero_add] at hneed ⊢
    have hposW : 1 + W * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := W) (col := 0) (le_refl W) (by omega)
      omega
    have hwalkDone := runVM_walkLeft_to_blank_gen prog hr dataBits M witBits wLen
      (sub := 5 * regColStride R + 10) hpc
      (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins wtL
      hinvL.2.2.2.1
      (fun ds ws wks hne => by
        unfold compileWordInstr compileAllocWord; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos rfl, if_neg hne])
      dh wh (1 + W * regColStride R) remL hposW
      (fun j hj1 hj2 hj => allocRowInv_nonblank hinvL hW hj1 (by
        have := regCell_lt_memStart (R := R) (W := W) (row := W) (col := 0) (le_refl W)
          (by omega)
        omega) hj)
      (by omega)
    set remD := remL - (1 + W * regColStride R)
    obtain ⟨rD, hrD⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remD ≠ 0)
    have htrD : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (5 * regColStride R + 10) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wtL ⟨0, hk0⟩) =
        ⟨wtL ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          wordTarget (wordStride R) prog.length next⟩ := by
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos rfl, hinvL.2.2.2.1, if_pos rfl]
    have hstD := runVM_subStep prog hr dataBits M witBits wLen rD pc
      (5 * regColStride R + 10) dh wh 0 wtL hpc (by unfold wordStride regColStride; omega)
      (WordInstr.allocWord next) hins hk0
      ⟨wtL ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        wordTarget (wordStride R) prog.length next⟩
      htrD.symm dh wh 0 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
    have huD : Function.update wtL ⟨0, hk0⟩ (wtL ⟨0, hk0⟩) = wtL :=
      Function.update_eq_self _ wtL
    rw [huD] at hstD
    refine ⟨wtL, 1 + W * regColStride R + 1, by omega, allocRowInv_to_wordTapeInv hinvL hW, ?_⟩
    dsimp only at hstD
    rw [Nat.succ_eq_add_one] at hrD
    have hremEq : rD = remL - (1 + W * regColStride R + 1) := by
      clear hwalkDone hstD htrD huD
      omega
    rw [hwalkDone, hrD, hstD, hremEq]
  | succ d ih =>
    intro remL hrow wtL hinvL hneed
    have hltW : row < W := by omega
    simp only [hltW, ↓reduceIte] at hinvL ⊢
    let stepCost := 2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
      4 * regColStride R + 12
    have hneedMul : (W - row) * stepCost + 2 * regColStride R + 2 * W * regColStride R + 4 =
        d * stepCost + stepCost + 2 * regColStride R + 2 * W * regColStride R + 4 := by
      dsimp only [stepCost]
      rw [show W - row = d + 1 from hd, Nat.add_mul, Nat.one_mul]
    have hneed' : d * stepCost + stepCost + 2 * regColStride R +
        2 * W * regColStride R + 4 ≤ remL := by
      have h1 := hneed
      dsimp only [stepCost]
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    have hposR : 1 + row * regColStride R + (R + 1) ≤ base + 3 * (row + 1) := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
        (le_of_lt hltW) (by omega)
      omega
    have hkEnd : base + 3 * (row + 1) < T + 1 := by
      have : base + 3 * (row + 2) ≤ base + 3 * (W + 1) := by omega
      omega
    have hwalkApp := runVM_walkRight_to_blank_gen prog hr dataBits M witBits wLen
      (sub := 5 * regColStride R + 7) hpc
      (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins wtL
      (fun ds ws wks hne => by
        unfold compileWordInstr compileAllocWord; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos rfl, if_neg hne])
      dh wh (1 + row * regColStride R + (R + 1)) (base + 3 * (row + 1)) remL hposR hkEnd
      (fun j hj1 hj2 hj => allocRowInv_nonblank hinvL hW (by omega) hj2 hj)
      (by clear hneedMul; omega)
    set endPos := base + 3 * (row + 1)
    set remApp := remL - (endPos - (1 + row * regColStride R + (R + 1)))
    obtain ⟨rApp0, hrApp0⟩ := Nat.exists_eq_succ_of_ne_zero (by
      clear hwalkApp hneedMul; omega : remApp ≠ 0)
    have hblankApp : wtL ⟨endPos, hkEnd⟩ = WorkSym.blank :=
      hinvL.2.2.2.2.2.2.2 ⟨endPos, hkEnd⟩ (le_refl endPos)
    have hmEnd0 : endPos < T := by omega
    have htrApp0 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (5 * regColStride R + 7) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wtL ⟨endPos, hkEnd⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (5 * regColStride R + 8)⟩ := by
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl, hblankApp, if_pos rfl]
    have hstApp0 := runVM_subStep prog hr dataBits M witBits wLen rApp0 pc
      (5 * regColStride R + 7) dh wh endPos wtL hpc (by unfold wordStride regColStride; omega)
      (WordInstr.allocWord next) hins hkEnd
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (5 * regColStride R + 8)⟩
      htrApp0.symm dh wh (endPos + 1) (stepHead_stay _ _) (stepHead_stay _ _)
      (stepHead_right hmEnd0)
    set wtE1 := Function.update wtL ⟨endPos, hkEnd⟩ WorkSym.zero
    obtain ⟨rApp1, hrApp1⟩ := Nat.exists_eq_succ_of_ne_zero (by
      clear hwalkApp hstApp0 hneedMul; omega : rApp0 ≠ 0)
    have hkEnd1 : endPos + 1 < T + 1 := by omega
    have hmEnd1 : endPos + 1 < T := by omega
    have htrApp1 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (5 * regColStride R + 8) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wtE1 ⟨endPos + 1, hkEnd1⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (5 * regColStride R + 9)⟩ := by
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hstApp1 := runVM_subStep prog hr dataBits M witBits wLen rApp1 pc
      (5 * regColStride R + 8) dh wh (endPos + 1) wtE1 hpc
      (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins hkEnd1
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (5 * regColStride R + 9)⟩
      htrApp1.symm dh wh (endPos + 2) (stepHead_stay _ _) (stepHead_stay _ _)
      (stepHead_right hmEnd1)
    set wtE2 := Function.update wtE1 ⟨endPos + 1, hkEnd1⟩ WorkSym.zero
    obtain ⟨rApp2, hrApp2⟩ := Nat.exists_eq_succ_of_ne_zero (by
      clear hwalkApp hstApp0 hstApp1 hneedMul; omega : rApp1 ≠ 0)
    have hkEnd2 : endPos + 2 < T + 1 := by omega
    have hposEnd2 : 0 < endPos + 2 := Nat.zero_lt_succ _
    have htrApp2 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (5 * regColStride R + 9) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wtE2 ⟨endPos + 2, hkEnd2⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + (5 * regColStride R + 11)⟩ := by
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hstApp2 := runVM_subStep prog hr dataBits M witBits wLen rApp2 pc
      (5 * regColStride R + 9) dh wh (endPos + 2) wtE2 hpc
      (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins hkEnd2
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (5 * regColStride R + 11)⟩
      htrApp2.symm dh wh (endPos + 1) (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_left hposEnd2]; congr 1)
    set wtE3 := Function.update wtE2 ⟨endPos + 2, hkEnd2⟩ WorkSym.zero
    have hinvE3 : AllocRowInv W regs mem (some row) (row + 1) wtE3 := by
      have hthis := allocRowInv_append_zero hinvL (by omega)
        (by simpa [endPos, base, Nat.mul_comm] using hkEnd)
        (by simpa [endPos, base, Nat.mul_comm] using hkEnd1)
        (by simpa [endPos, base, Nat.mul_comm] using hkEnd2)
      dsimp only at hthis
      have hwt : Function.update (Function.update (Function.update wtL
          ⟨usedTapeLen R W mem.length + (row + 1) * 3,
            by simpa [endPos, base, Nat.mul_comm] using hkEnd⟩ WorkSym.zero)
          ⟨usedTapeLen R W mem.length + (row + 1) * 3 + 1,
            by simpa [endPos, base, Nat.mul_comm] using hkEnd1⟩ WorkSym.zero)
          ⟨usedTapeLen R W mem.length + (row + 1) * 3 + 2,
            by simpa [endPos, base, Nat.mul_comm] using hkEnd2⟩ WorkSym.zero = wtE3 := by
        dsimp only [wtE3, wtE2, wtE1, endPos, base]
        simp only [Nat.mul_comm 3 (row + 1)]
      rwa [hwt] at hthis
    have hwalkRL := runVM_walkLeft_to_blank_gen prog hr dataBits M witBits wLen
      (sub := 5 * regColStride R + 11) hpc
      (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins wtE3
      hinvE3.2.2.2.1
      (fun ds ws wks hne => by
        unfold compileWordInstr compileAllocWord; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos rfl, if_neg hne])
      dh wh (endPos + 1) rApp2 (by omega)
      (fun j hj1 hj2 hj => allocRowInv_nonblank hinvE3 hW hj1 (by omega) hj)
      (by clear hwalkApp hstApp0 hstApp1 hstApp2 hneedMul; omega)
    set remRL := rApp2 - (endPos + 1)
    obtain ⟨rRL, hrRL⟩ := Nat.exists_eq_succ_of_ne_zero (by
      clear hwalkApp hstApp0 hstApp1 hstApp2 hwalkRL hneedMul; omega : remRL ≠ 0)
    have htrRL : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (5 * regColStride R + 11) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wtE3 ⟨0, hk0⟩) =
        ⟨wtE3 ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (5 * regColStride R + 12)⟩ := by
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl, hinvE3.2.2.2.1, if_pos rfl]
    have hstRL := runVM_subStep prog hr dataBits M witBits wLen rRL pc
      (5 * regColStride R + 11) dh wh 0 wtE3 hpc (by unfold wordStride regColStride; omega)
      (WordInstr.allocWord next) hins hk0
      ⟨wtE3 ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (5 * regColStride R + 12)⟩
      htrRL.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have huRL : Function.update wtE3 ⟨0, hk0⟩ (wtE3 ⟨0, hk0⟩) = wtE3 :=
      Function.update_eq_self _ wtE3
    rw [huRL] at hstRL
    have hwalkToAdv := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc
      (WordInstr.allocWord next) hins R (fun i => 5 * regColStride R + 12 + i)
      (fun i hi => by unfold wordStride regColStride at *; omega) ?_ dh wh 1 rRL ?_
      (by clear hwalkApp hstApp0 hstApp1 hstApp2 hwalkRL hstRL hneedMul; omega) wtE3
    · rw [Nat.add_zero] at hwalkToAdv
      set remAdv0 := rRL - R
      obtain ⟨rAdv0, hrAdv0⟩ := Nat.exists_eq_succ_of_ne_zero (by
        clear hwalkApp hstApp0 hstApp1 hstApp2 hwalkRL hstRL hwalkToAdv hneedMul
        omega : remAdv0 ≠ 0)
      have hkAdv0 : 1 + R < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R) (Nat.zero_le W)
          (by omega)
        omega
      have hmAdv0 : 1 + R < T := by
        have := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1) (Nat.zero_le W)
          (by omega)
        omega
      have htrAdv0 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
          (5 * regColStride R + 12 + R) (readEndmarkedTape dataBits M dh)
          (readEndmarkedTape witBits wLen wh) (wtE3 ⟨1 + R, hkAdv0⟩) =
          ⟨wtE3 ⟨1 + R, hkAdv0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * wordStride R + (3 * regColStride R + 5)⟩ := by
        unfold compileWordInstr compileAllocWord; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [show 5 * regColStride R + 12 + R - (5 * regColStride R + 12) = R by omega,
          if_neg (by omega)]
      have hstAdv0 := runVM_subStep prog hr dataBits M witBits wLen rAdv0 pc
        (5 * regColStride R + 12 + R) dh wh (1 + R) wtE3 hpc
        (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins hkAdv0
        ⟨wtE3 ⟨1 + R, hkAdv0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (3 * regColStride R + 5)⟩
        htrAdv0.symm dh wh (1 + R + 1) (stepHead_stay _ _) (stepHead_stay _ _)
        (stepHead_right hmAdv0)
      have huAdv0 : Function.update wtE3 ⟨1 + R, hkAdv0⟩ (wtE3 ⟨1 + R, hkAdv0⟩) = wtE3 :=
        Function.update_eq_self _ wtE3
      rw [huAdv0] at hstAdv0
      have he1 : endPos < usedTapeLen R W (mem.length + 1) := by omega
      have hadvBound : row * (regColStride R + 1) + (regColStride R + 2) ≤ rAdv0 := by
        clear hwalkApp hstApp0 hstApp1 hstApp2 hwalkRL hstRL hwalkToAdv hstAdv0 hneedMul
        have h1 : row * (regColStride R + 1) ≤ W * (regColStride R + 1) :=
          Nat.mul_le_mul_right _ (le_of_lt hltW)
        dsimp only [remAdv0, remRL, remApp, stepCost, endPos, base] at hrApp0 hrApp1 hrApp2 hrRL
        dsimp only [remAdv0, remRL, remApp, stepCost, endPos, base] at hrAdv0 he1 hneed'
        rw [Nat.succ_eq_add_one] at hrApp0 hrApp1 hrApp2 hrRL hrAdv0
        omega
      have hadv := runVM_allocWord_advMark_from_row0 prog hr dataBits M witBits wLen hpc hins
        regs mem (row + 1) wtE3 row hinvE3 hW hltW dh wh rAdv0 hadvBound
      rcases hadv with ⟨wtNext, hinvNext, heqAdv⟩
      set advSteps := if row + 1 < W then row * (regColStride R + 1) + (regColStride R + 2)
        else row * (regColStride R + 1) + 2
      have hadvBound' : advSteps ≤ rAdv0 := by
        dsimp only [advSteps]; split_ifs <;> omega
      have hadvLe : advSteps ≤ W * (regColStride R + 1) + regColStride R + 2 := by
        clear hwalkApp hstApp0 hstApp1 hstApp2 hwalkRL hstRL hwalkToAdv hstAdv0 heqAdv hneedMul
        have h1 : row * (regColStride R + 1) ≤ W * (regColStride R + 1) :=
          Nat.mul_le_mul_right _ (le_of_lt hltW)
        dsimp only [advSteps]; split_ifs <;> omega
      have hcurCost : (endPos - (1 + row * regColStride R + (R + 1))) + 3 + (endPos + 1) +
          1 + R + 1 + advSteps ≤ stepCost := by
        clear hwalkApp hstApp0 hstApp1 hstApp2 hwalkRL hstRL hwalkToAdv hstAdv0 heqAdv hneedMul
        have h2WC : 2 * W * regColStride R = W * regColStride R + W * regColStride R := by ring
        dsimp only [stepCost, endPos, base] at he1 ⊢
        omega
      have hih := ih (row + 1) (by omega) (rAdv0 - advSteps) (by omega) wtNext hinvNext
        (by
          clear hwalkApp hstApp0 hstApp1 hstApp2 hwalkRL hstRL hwalkToAdv hstAdv0 heqAdv hneedMul
          dsimp only [remAdv0, remRL, remApp, endPos, base] at hrApp0 hrApp1 hrApp2 hrRL hrAdv0
          dsimp only [stepCost] at hneed' hcurCost
          rw [Nat.succ_eq_add_one] at hrApp0 hrApp1 hrApp2 hrRL hrAdv0
          omega)
      rcases hih with ⟨wt', subSteps, hsubLe, hinv', heqIh⟩
      let curSteps := (endPos - (1 + row * regColStride R + (R + 1))) + 3 + (endPos + 1) +
        1 + R + 1 + advSteps
      refine ⟨wt', curSteps + subSteps, ?_, hinv', ?_⟩
      · clear hwalkApp hstApp0 hstApp1 hstApp2 hwalkRL hstRL hwalkToAdv hstAdv0 heqAdv heqIh
          hneedMul
        dsimp only [curSteps]
        dsimp only [stepCost] at hneed' hcurCost
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only at hstApp0 hstApp1 hstApp2 hstRL hstAdv0 heqAdv
        rw [Nat.succ_eq_add_one] at hrApp0 hrApp1 hrApp2 hrRL hrAdv0
        have hremEq : rAdv0 - advSteps - subSteps = remL - (curSteps + subSteps) := by
          clear hwalkApp hstApp0 hstApp1 hstApp2 hwalkRL hstRL hwalkToAdv hstAdv0 heqAdv heqIh
            hneedMul
          dsimp only [curSteps, remRL, remAdv0, remApp] at hrApp0 hrApp1 hrApp2 hrRL hrAdv0 ⊢
          omega
        rw [hwalkApp]
        rw [hrApp0]
        rw [hstApp0]
        rw [hrApp1]
        rw [hstApp1]
        rw [hrApp2]
        rw [hstApp2]
        rw [hwalkRL]
        rw [hrRL]
        rw [hstRL]
        rw [hwalkToAdv]
        rw [hrAdv0]
        rw [hstAdv0]
        rw [heqAdv]
        rw [heqIh]
        rw [hremEq]
    · intro i hi ds ws wks
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show 5 * regColStride R + 12 + i - (5 * regColStride R + 12) = i by omega,
        if_pos (by omega), Nat.add_assoc]
    · have := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1) (Nat.zero_le W)
        (by omega)
      omega

theorem runVM_allocWord {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc next : ℕ} (hpc : pc < prog.length)
    (hins : prog[pc]? = some (WordInstr.allocWord next))
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W)
    (hT : usedTapeLen R W (mem.length + 1) ≤ T)
    (dh wh rem : ℕ)
    (hrem : (W + 3) * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
      4 * regColStride R + 16) ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ (W + 3) * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
        4 * regColStride R + 16) ∧
      WordTapeInv W regs (mem ++ [0]) wt' ∧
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
  have hC : regColStride R = R + 2 := rfl
  have hU0 := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hU1 := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length + 1) hW
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  have hUle : usedTapeLen R W mem.length + 3 * (W + 1) = usedTapeLen R W (mem.length + 1) := by
    rw [hU0, hU1, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hmemPos : 1 ≤ memStartCell R W := by unfold memStartCell; omega
  have hT0 : usedTapeLen R W mem.length ≤ T := by omega
  have hU1leT : usedTapeLen R W (mem.length + 1) ≤ T := hT
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by
    have h1 : 1 ≤ memStartCell R W := by unfold memStartCell; omega
    have h2 : memStartCell R W ≤ usedTapeLen R W (mem.length + 1) :=
      memStartCell_le_usedTapeLen R W (mem.length + 1) hW
    omega
  have h1rem : 2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
      4 * regColStride R + 16 ≤ rem := by
    have hmul : (W + 3) * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
        4 * regColStride R + 16) ≥
        1 * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
        4 * regColStride R + 16) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hsLt0 : 0 < wordStride R := by unfold wordStride; omega
  have htr0 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next) 0
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩ := by
    unfold compileWordInstr compileAllocWord; simp
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc hsLt0
    (WordInstr.allocWord next) hins hk0
    ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩
    htr0.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have hu0 : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt := Function.update_eq_self _ wt
  rw [hu0] at hst0
  have hWC : W * regColStride R + regColStride R = (W + 1) * regColStride R := by ring
  have hWle : (W + 1) * regColStride R ≤ 2 * W * regColStride R + 4 * regColStride R := by
    have := Nat.mul_le_mul_right (regColStride R) (by omega : W + 1 ≤ 2 * W + 4)
    rw [Nat.add_mul (2 * W) 4] at this
    exact this
  have hRC1 : (W + 1) * regColStride R + (R + 1) + 1 ≤
      2 * W * regColStride R + 4 * regColStride R := by
    have h1 := Nat.mul_le_mul_right (regColStride R) (by omega : (W + 1) + 1 ≤ 2 * W + 4)
    rw [Nat.add_mul (2 * W) 4, Nat.add_mul, Nat.one_mul] at h1
    have h2 : R + 1 + 1 = regColStride R := by rw [hC]
    omega
  have hwalkM := runVM_subWalkToMem prog hr dataBits M witBits wLen
    (base := 1) (nextSub := 2 * regColStride R + 1) hpc
    (by unfold wordStride regColStride; omega) (by unfold wordStride regColStride; omega)
    (WordInstr.allocWord next) hins regs mem none (fun _ _ => false) wt hinv hW hT0
    (fun s hs1 hs2 ds ws wks => by
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_pos (by omega)])
    dh wh 0 r0 (Nat.zero_le W) (by
      rw [Nat.sub_zero]
      rw [Nat.succ_eq_add_one] at hr0
      omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hwalkM
  rw [hWC] at hwalkM
  set rem1 := r0 - (W + 1) * regColStride R
  have hbasePos : memStartCell R W ≤ usedTapeLen R W mem.length := hmU
  have hwalkE := runVM_walkRight_to_blank_gen prog hr dataBits M witBits wLen
    (sub := 2 * regColStride R + 1) hpc
    (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins wt
    (fun ds ws wks hne => by
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg hne])
    dh wh (memStartCell R W) (usedTapeLen R W mem.length) rem1 hbasePos (by omega)
    (fun j hj1 hj2 hj => workTapeExtInv_nonblank hinv (by omega) hj2 hj) (by
      rw [Nat.succ_eq_add_one] at hr0
      dsimp only [rem1]
      omega)
  set base := usedTapeLen R W mem.length
  set rem2 := rem1 - (base - memStartCell R W)
  obtain ⟨r1, hr1⟩ := Nat.exists_eq_succ_of_ne_zero (by
    rw [Nat.succ_eq_add_one] at hr0
    dsimp only [rem2, rem1, base]
    omega : rem2 ≠ 0)
  have h36 : 6 ≤ 3 * (W + 1) := by omega
  have hkB0 : base < T + 1 := by omega
  have hmB0 : base < T := by omega
  have hblankB0 : wt ⟨base, hkB0⟩ = WorkSym.blank :=
    workTapeExtInv_read_tail hinv (le_refl base)
  have htrB0 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
      (2 * regColStride R + 1) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wt ⟨base, hkB0⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (2 * regColStride R + 2)⟩ := by
    unfold compileWordInstr compileAllocWord; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl, hblankB0, if_pos rfl]
  have hstB0 := runVM_subStep prog hr dataBits M witBits wLen r1 pc (2 * regColStride R + 1)
    dh wh base wt hpc (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins
    hkB0 ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (2 * regColStride R + 2)⟩
    htrB0.symm dh wh (base + 1) (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hmB0)
  set wtA1 := Function.update wt ⟨base, hkB0⟩ WorkSym.one
  obtain ⟨r2, hr2⟩ := Nat.exists_eq_succ_of_ne_zero (by
    dsimp only [rem2, rem1, base] at hr1
    rw [Nat.succ_eq_add_one] at hr0 hr1
    omega : r1 ≠ 0)
  have hkB1 : base + 1 < T + 1 := by omega
  have hmB1 : base + 1 < T := by omega
  have htrB1 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
      (2 * regColStride R + 2) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wtA1 ⟨base + 1, hkB1⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (2 * regColStride R + 3)⟩ := by
    unfold compileWordInstr compileAllocWord; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hstB1 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (2 * regColStride R + 2)
    dh wh (base + 1) wtA1 hpc (by unfold wordStride regColStride; omega) (WordInstr.allocWord next)
    hins hkB1 ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (2 * regColStride R + 3)⟩
    htrB1.symm dh wh (base + 2) (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hmB1)
  set wtA2 := Function.update wtA1 ⟨base + 1, hkB1⟩ WorkSym.zero
  obtain ⟨r3, hr3⟩ := Nat.exists_eq_succ_of_ne_zero (by
    clear hst0 hwalkM hwalkE hstB0 hstB1
    dsimp only [rem2, rem1, base] at hr1 hr2
    rw [Nat.succ_eq_add_one] at hr0 hr1 hr2
    omega : r2 ≠ 0)
  have hkB2 : base + 2 < T + 1 := by omega
  have hposB2 : 0 < base + 2 := by omega
  have htrB2 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
      (2 * regColStride R + 3) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wtA2 ⟨base + 2, hkB2⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (2 * regColStride R + 4)⟩ := by
    unfold compileWordInstr compileAllocWord; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hstB2 := runVM_subStep prog hr dataBits M witBits wLen r3 pc (2 * regColStride R + 3)
    dh wh (base + 2) wtA2 hpc (by unfold wordStride regColStride; omega) (WordInstr.allocWord next)
    hins hkB2 ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
      pc * wordStride R + (2 * regColStride R + 4)⟩
    htrB2.symm dh wh (base + 1) (stepHead_stay _ _) (stepHead_stay _ _)
    (stepHead_left hposB2)
  set wtA3 := Function.update wtA2 ⟨base + 2, hkB2⟩ WorkSym.zero
  have hinvA3 : AllocRowInv W regs mem none 0 wtA3 := by
    refine ⟨?_, hinv.2.1, hinv.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · have h3W : 3 * (0 + 1) ≤ 3 * (W + 1) := by omega
      omega
    · dsimp only [wtA3, wtA2, wtA1]
      rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
        Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
        Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
      exact workTapeExtInv_read_zero hinv
    · intro row col hk _ hrow hcol
      have hltM := regCell_lt_memStart (R := R) (W := W) (row := row) (col := col) hrow hcol
      dsimp only [wtA3, wtA2, wtA1]
      rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
        Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
        Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
      exact workTapeExtInv_read_reg hinv hW hrow hcol hk
    · intro off hk _ hoff
      dsimp only [wtA3, wtA2, wtA1]
      rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
        Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
        Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
      exact workTapeExtInv_read_mem hinv hW hoff hk
    · intro tok hka hkb hkc htok
      have ht0 : tok = 0 := by omega
      subst ht0
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [show (⟨usedTapeLen R W mem.length + 0 * 3, hka⟩ : Fin (T + 1)) =
            ⟨base, hkB0⟩ from Fin.ext (by simp [base])]
        dsimp only [wtA3, wtA2, wtA1]
        rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
          Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
          Function.update_self]
      · rw [show (⟨usedTapeLen R W mem.length + (0 * 3 + 1), hkb⟩ : Fin (T + 1)) =
            ⟨base + 1, hkB1⟩ from Fin.ext (by simp [base])]
        dsimp only [wtA3, wtA2]
        rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
          Function.update_self]
      · rw [show (⟨usedTapeLen R W mem.length + (0 * 3 + 2), hkc⟩ : Fin (T + 1)) =
            ⟨base + 2, hkB2⟩ from Fin.ext (by simp [base])]
        simp [wtA3]
    · intro k hk
      have hk' : base ≤ k.val := by omega
      dsimp only [wtA3, wtA2, wtA1]
      rw [Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
        Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega),
        Function.update_of_ne (by apply Fin.ne_of_val_ne; dsimp only; omega)]
      exact workTapeExtInv_read_tail hinv hk'
  have hwalkL := runVM_walkLeft_to_blank_gen prog hr dataBits M witBits wLen
    (sub := 2 * regColStride R + 4) hpc
    (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins wtA3
    hinvA3.2.2.2.1
    (fun ds ws wks hne => by
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl, if_neg hne])
    dh wh (base + 1) r3 (by omega)
    (fun j hj1 hj2 hj => allocRowInv_nonblank hinvA3 hW hj1 (by omega) hj) (by
      clear hst0 hwalkM hwalkE hstB0 hstB1 hstB2
      dsimp only [rem2, rem1, base] at hr1 hr2 hr3
      rw [Nat.succ_eq_add_one] at hr0 hr1 hr2 hr3
      omega)
  set remL := r3 - (base + 1)
  obtain ⟨rL, hrL⟩ := Nat.exists_eq_succ_of_ne_zero (by
    clear hst0 hwalkM hwalkE hstB0 hstB1 hstB2 hwalkL
    dsimp only [remL, rem2, rem1, base] at hr1 hr2 hr3 ⊢
    rw [Nat.succ_eq_add_one] at hr0 hr1 hr2 hr3
    omega : remL ≠ 0)
  have htrL0 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
      (2 * regColStride R + 4) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wtA3 ⟨0, hk0⟩) =
      ⟨wtA3 ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (2 * regColStride R + 5)⟩ := by
    unfold compileWordInstr compileAllocWord; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl, hinvA3.2.2.2.1, if_pos rfl]
  have hstL0 := runVM_subStep prog hr dataBits M witBits wLen rL pc (2 * regColStride R + 4)
    dh wh 0 wtA3 hpc (by unfold wordStride regColStride; omega) (WordInstr.allocWord next) hins hk0
    ⟨wtA3 ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (2 * regColStride R + 5)⟩
    htrL0.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have huL0 : Function.update wtA3 ⟨0, hk0⟩ (wtA3 ⟨0, hk0⟩) = wtA3 :=
    Function.update_eq_self _ wtA3
  rw [huL0] at hstL0
  have hwalkToM0 := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc
    (WordInstr.allocWord next) hins (R + 1) (fun i => 2 * regColStride R + 5 + i)
    (fun i hi => by unfold wordStride regColStride at *; omega) ?_ dh wh 1 rL ?_
    (by
      clear hst0 hwalkM hwalkE hstB0 hstB1 hstB2 hwalkL hstL0
      dsimp only [remL, rem2, rem1, base] at hr1 hr2 hr3 hrL
      rw [Nat.succ_eq_add_one] at hr0 hr1 hr2 hr3 hrL
      omega) wtA3
  · rw [Nat.add_zero] at hwalkToM0
    set remM0 := rL - (R + 1)
    obtain ⟨rM0, hrM0⟩ := Nat.exists_eq_succ_of_ne_zero (by
      clear hst0 hwalkM hwalkE hstB0 hstB1 hstB2 hwalkL hstL0 hwalkToM0
      dsimp only [remM0, remL, rem2, rem1, base] at hr1 hr2 hr3 hrL ⊢
      rw [Nat.succ_eq_add_one] at hr0 hr1 hr2 hr3 hrL
      omega : remM0 ≠ 0)
    have hkM0 : 1 + (R + 1) < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1) (Nat.zero_le W)
        (by omega)
      omega
    have hkM0' : 1 + 0 * regColStride R + (R + 1) < T + 1 := by simpa using hkM0
    have htrM0 : compileWordInstr (R := R) prog.length pc (WordInstr.allocWord next)
        (3 * regColStride R + 4) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wtA3 ⟨1 + (R + 1), hkM0⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          pc * wordStride R + (5 * regColStride R + 7)⟩ := by
      unfold compileWordInstr compileAllocWord; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hstM0 := runVM_subStep prog hr dataBits M witBits wLen rM0 pc (3 * regColStride R + 4)
      dh wh (1 + (R + 1)) wtA3 hpc (by unfold wordStride regColStride; omega)
      (WordInstr.allocWord next) hins hkM0
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay,
        pc * wordStride R + (5 * regColStride R + 7)⟩
      htrM0.symm dh wh (1 + (R + 1)) (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
    set wtA4 := Function.update wtA3 ⟨1 + 0 * regColStride R + (R + 1), hkM0'⟩ WorkSym.one
    have hinvA4 : AllocRowInv W regs mem (some 0) 0 wtA4 := by
      have := allocRowInv_set_markRow hinvA3 hW hW true hkM0' (mRow' := some 0)
        (fun rw _ => by by_cases heq : rw = 0 <;> simp [heq, eq_comm])
      simpa only [↓reduceIte] using this
    let initSteps := 1 + (W + 1) * regColStride R + (base - memStartCell R W) + 3 +
      (base + 1) + 1 + (R + 1) + 1
    have hmul16 : (W + 3) * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
        4 * regColStride R + 16) =
        W * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
          4 * regColStride R + 16) +
        3 * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
          4 * regColStride R + 16) := by ring
    have h3mul16 : 3 * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
        4 * regColStride R + 16) =
        6 * usedTapeLen R W (mem.length + 1) + 6 * W * regColStride R +
          12 * regColStride R + 48 := by ring
    have hstep12 : W * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
        4 * regColStride R + 12) ≤
        W * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
          4 * regColStride R + 16) := by gcongr; omega
    have hloopNeed : W * (2 * usedTapeLen R W (mem.length + 1) + 2 * W * regColStride R +
        4 * regColStride R + 12) + 2 * regColStride R + 2 * W * regColStride R + 4 ≤ rM0 := by
      clear hst0 hwalkM hwalkE hstB0 hstB1 hstB2 hwalkL hstL0 hwalkToM0 hstM0
      dsimp only [initSteps, remM0, remL, rem2, rem1, base] at hr1 hr2 hr3 hrL hrM0 ⊢
      rw [Nat.succ_eq_add_one] at hr0 hr1 hr2 hr3 hrL hrM0
      omega
    have hrun := runVM_allocWord_loop prog hr dataBits M witBits wLen hpc hins regs mem hW hT
      dh wh 0 rM0 (Nat.zero_le W) wtA4
      (by simpa [show 0 < W by omega] using hinvA4) (by simpa [Nat.sub_zero] using hloopNeed)
    rcases hrun with ⟨wt', loopSteps, hloopLe, hinv', heqLoop⟩
    simp only [Nat.sub_zero] at hloopLe heqLoop
    simp only [show 0 < W by omega, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at heqLoop
    refine ⟨wt', initSteps + loopSteps, ?_, hinv', ?_⟩
    · clear hst0 hwalkM hwalkE hstB0 hstB1 hstB2 hwalkL hstL0 hwalkToM0 hstM0 heqLoop
      dsimp only [initSteps]
      omega
    · dsimp only at hst0 hstB0 hstB1 hstB2 hstL0 hstM0 heqLoop
      rw [Nat.succ_eq_add_one] at hr0 hr1 hr2 hr3 hrL hrM0
      have hremEq : rM0 - loopSteps = r0 + 1 - (initSteps + loopSteps) := by
        clear hst0 hwalkM hwalkE hstB0 hstB1 hstB2 hwalkL hstL0 hwalkToM0 hstM0 heqLoop
        dsimp only [initSteps, remM0, remL, rem2, rem1, base] at hr0 hr1 hr2 hr3 hrL hrM0 ⊢
        omega
      have hst0' : runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (r0 + 1)
          ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen r0
          ⟨pc * wordStride R + 1, dh, wh, 1, wt⟩ := hst0
      rw [hr0, hst0', hwalkM, hwalkE]
      erw [hr1]
      rw [hstB0, hr2, hstB1, hr3, hstB2, hwalkL]
      erw [hrL]
      rw [hstL0, hwalkToM0]
      erw [hrM0]
      rw [show pc * wordStride R + (2 * regColStride R + 5 + (R + 1)) =
        pc * wordStride R + (3 * regColStride R + 4) by rw [hC]; ring,
        hstM0,
        show Function.update wtA3 ⟨1 + (R + 1), hkM0⟩ WorkSym.one = wtA4 from by
          dsimp only [wtA4]; simp only [Nat.zero_mul, Nat.add_zero],
        heqLoop, hremEq]
  · intro i hi ds ws wks
    unfold compileWordInstr compileAllocWord; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show 2 * regColStride R + 5 + i - (2 * regColStride R + 5) = i by omega, if_pos hi,
      Nat.add_assoc]
  · have := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := R + 1) (Nat.zero_le W)
      (by omega)
    omega

/-! ## 3. Shared `compileMemSeek` Simulation -/

private lemma runVM_memSeek_scanRows {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr : Fin R) (startCopy : ℕ)
    (hsub : ∀ s, 2 * regColStride R + 4 ≤ s → s ≤ 3 * regColStride R + 4 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileMemSeek (R := R) prog.length pc s wks addr startCopy)
    (regs : Fin R → ℕ) (mem : List ℕ) (mMark : ℕ → ℕ → Bool) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeExtInv W regs mem none mMark wt) (hW : 1 ≤ W)
    (hT : usedTapeLen R W mem.length ≤ T)
    (row k : ℕ) (hk : row + k ≤ W)
    (hzero : ∀ r', row ≤ r' → r' < row + k → (regs addr).testBit r' = false)
    (dh wh rem : ℕ) (hrem : k * regColStride R ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + (2 * regColStride R + 4), dh, wh, 1 + row * regColStride R, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - k * regColStride R)
      ⟨pc * wordStride R + (2 * regColStride R + 4), dh, wh,
        1 + (row + k) * regColStride R, wt⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  induction k generalizing row rem with
  | zero => simp only [Nat.zero_mul, Nat.sub_zero, Nat.add_zero]
  | succ k' ih =>
    rw [Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hltW : row < W := by omega
    have hk0 : 1 + row * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0)
        (le_of_lt hltW) (by omega)
      omega
    have hm0 : 1 + row * regColStride R < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1)
        (le_of_lt hltW) (by omega)
      omega
    have hread0 : wt ⟨1 + row * regColStride R, hk0⟩ = WorkSym.one := by
      have := workTapeExtInv_read_reg hinv hW (row := row) (col := 0) (le_of_lt hltW) (by omega) hk0
      simpa [regBlockSym, hltW] using this
    have hsLt0 : 2 * regColStride R + 4 < wordStride R := by unfold wordStride regColStride; omega
    have htr0 : compileWordInstr prog.length pc ins (2 * regColStride R + 4)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R, hk0⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (2 * regColStride R + 5)⟩ := by
      rw [hsub _ (le_refl _) (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl, hread0]
      simp
    have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc (2 * regColStride R + 4)
      dh wh (1 + row * regColStride R) wt hpc hsLt0 ins hins hk0
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (2 * regColStride R + 5)⟩
      htr0.symm dh wh (1 + row * regColStride R + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have hu0 : Function.update wt ⟨1 + row * regColStride R, hk0⟩ WorkSym.one = wt := by
      ext i; by_cases hi : i = ⟨1 + row * regColStride R, hk0⟩
      · subst hi; rw [Function.update_self, hread0]
      · rw [Function.update_of_ne hi]
    rw [hu0] at hst0
    have hR1 : 1 ≤ R := addr.pos
    have hwalk1 := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins addr.val
      (fun i => 2 * regColStride R + 5 + i)
      (fun i hi => by unfold wordStride regColStride at *; omega)
      (fun i hi ds ws wks => by
        rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [show 2 * regColStride R + 5 + i - (2 * regColStride R + 4) = 1 + i by omega]
        have hneA : ¬ (1 + i = 1 + addr.val ∧ wks = WorkSym.one) := by
          intro ⟨h, _⟩; omega
        rw [if_neg hneA, if_pos (by omega), Nat.add_assoc])
      dh wh (1 + row * regColStride R + 1) r0
      (by
        have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1 + addr.val)
          (le_of_lt hltW) (by omega)
        omega)
      (by omega) wt
    rw [Nat.add_zero] at hwalk1
    set remA := r0 - addr.val
    obtain ⟨rA, hrA⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remA ≠ 0)
    have hkA : 1 + row * regColStride R + (1 + addr.val) < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1 + addr.val)
        (le_of_lt hltW) (by omega)
      omega
    have hmA : 1 + row * regColStride R + (1 + addr.val) < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 1 + addr.val + 1)
        (le_of_lt hltW) (by omega)
      omega
    have hreadA : wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩ = WorkSym.zero := by
      have := workTapeExtInv_read_reg hinv hW (row := row) (col := 1 + addr.val)
        (le_of_lt hltW) (by omega) hkA
      have hbit : (regs addr).testBit row = false := hzero row (le_refl _) (by omega)
      simpa [regBlockSym, show 1 + addr.val ≠ 0 by omega, show 1 + addr.val ≤ R by omega,
        hbit, hltW, boolToWorkSym] using this
    have hkR1 : 1 + row * regColStride R + (R + 1) < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
        (le_of_lt hltW) (by omega)
      omega
    have hmR1 : 1 + row * regColStride R + (R + 1) < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := 0)
        (by omega) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hsLt2 : 3 * regColStride R + 4 < wordStride R := by unfold wordStride regColStride; omega
    have htr2 : compileWordInstr prog.length pc ins (3 * regColStride R + 4)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩) =
        ⟨wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩, TapeMove.stay, TapeMove.stay,
          TapeMove.right, pc * wordStride R + (2 * regColStride R + 4)⟩ := by
      rw [hsub _ (by omega) (le_refl _)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hto3C4 : ∃ rTail : ℕ, rTail = r0 - R ∧
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen r0
          ⟨pc * wordStride R + (2 * regColStride R + 5), dh, wh,
            1 + row * regColStride R + 1, wt⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen rTail
          ⟨pc * wordStride R + (3 * regColStride R + 4), dh, wh,
            1 + row * regColStride R + (R + 1), wt⟩ := by
      by_cases hadr : 1 + addr.val = R
      · refine ⟨rA, by rw [Nat.succ_eq_add_one] at hrA; omega, ?_⟩
        have hsLtA : 2 * regColStride R + 5 + addr.val < wordStride R := by
          unfold wordStride regColStride; omega
        have htrA : compileWordInstr prog.length pc ins (2 * regColStride R + 5 + addr.val)
            (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
            (wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩) =
            ⟨wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩, TapeMove.stay, TapeMove.stay,
              TapeMove.right, pc * wordStride R + (3 * regColStride R + 4)⟩ := by
          rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega), hreadA]
          rw [show 2 * regColStride R + 5 + addr.val - (2 * regColStride R + 4) =
            1 + addr.val by omega]
          rw [if_neg (by simp), if_neg (by omega)]
        have hstA := runVM_subStep prog hr dataBits M witBits wLen rA pc
          (2 * regColStride R + 5 + addr.val) dh wh (1 + row * regColStride R + (1 + addr.val)) wt
          hpc hsLtA ins hins hkA
          ⟨wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩, TapeMove.stay, TapeMove.stay,
            TapeMove.right, pc * wordStride R + (3 * regColStride R + 4)⟩
          htrA.symm dh wh (1 + row * regColStride R + (R + 1))
          (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hmA]; congr 1; omega)
        have huA : Function.update wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩
            (wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩) = wt :=
          Function.update_eq_self _ wt
        rw [huA] at hstA
        dsimp only at hstA
        rw [Nat.succ_eq_add_one] at hrA
        rw [hwalk1, Nat.add_assoc (1 + row * regColStride R) 1 addr.val, hrA, hstA]
      · have hsLtA : 2 * regColStride R + 5 + addr.val < wordStride R := by
          unfold wordStride regColStride; omega
        have htrA : compileWordInstr prog.length pc ins (2 * regColStride R + 5 + addr.val)
            (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
            (wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩) =
            ⟨wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩, TapeMove.stay, TapeMove.stay,
              TapeMove.right, pc * wordStride R + (2 * regColStride R + 5 + addr.val + 1)⟩ := by
          rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega), hreadA]
          rw [show 2 * regColStride R + 5 + addr.val - (2 * regColStride R + 4) =
            1 + addr.val by omega]
          rw [if_neg (by simp), if_pos (by omega)]
        have hstA := runVM_subStep prog hr dataBits M witBits wLen rA pc
          (2 * regColStride R + 5 + addr.val) dh wh (1 + row * regColStride R + (1 + addr.val)) wt
          hpc hsLtA ins hins hkA
          ⟨wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩, TapeMove.stay, TapeMove.stay,
            TapeMove.right, pc * wordStride R + (2 * regColStride R + 5 + addr.val + 1)⟩
          htrA.symm dh wh (1 + row * regColStride R + (1 + addr.val + 1))
          (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hmA]; congr 1)
        have huA : Function.update wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩
            (wt ⟨1 + row * regColStride R + (1 + addr.val), hkA⟩) = wt :=
          Function.update_eq_self _ wt
        rw [huA] at hstA
        have hwalk2 := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins
          (R - addr.val - 2) (fun i => 2 * regColStride R + 5 + addr.val + 1 + i)
          (fun i hi => by unfold wordStride regColStride at *; omega)
          (fun i hi ds ws wks => by
            rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            rw [show 2 * regColStride R + 5 + addr.val + 1 + i - (2 * regColStride R + 4) =
              1 + addr.val + 1 + i by omega]
            have hneA : ¬ (1 + addr.val + 1 + i = 1 + addr.val ∧ wks = WorkSym.one) := by
              intro ⟨h, _⟩; omega
            rw [if_neg hneA, if_pos (by omega), Nat.add_assoc])
          dh wh (1 + row * regColStride R + (1 + addr.val + 1)) rA
          (by
            have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
              (le_of_lt hltW) (by omega)
            omega)
          (by omega) wt
        have hkR : 1 + row * regColStride R + R < T + 1 := by
          have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R)
            (le_of_lt hltW) (by omega)
          omega
        have hmR : 1 + row * regColStride R + R < T := by
          have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
            (le_of_lt hltW) (by omega)
          omega
        obtain ⟨rR, hrR⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rA - (R - addr.val - 2) ≠ 0)
        have hsLtR : 2 * regColStride R + 4 + R < wordStride R := by
          unfold wordStride regColStride; omega
        have htrR : compileWordInstr prog.length pc ins (2 * regColStride R + 4 + R)
            (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
            (wt ⟨1 + row * regColStride R + R, hkR⟩) =
            ⟨wt ⟨1 + row * regColStride R + R, hkR⟩, TapeMove.stay, TapeMove.stay,
              TapeMove.right, pc * wordStride R + (3 * regColStride R + 4)⟩ := by
          rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [show 2 * regColStride R + 4 + R - (2 * regColStride R + 4) = R by omega]
          have hneR : ¬ (R = 1 + addr.val ∧ wt ⟨1 + row * regColStride R + R, hkR⟩ = WorkSym.one) :=
            by intro ⟨h, _⟩; omega
          rw [if_neg hneR, if_neg (by omega)]
        have hstR := runVM_subStep prog hr dataBits M witBits wLen rR pc
          (2 * regColStride R + 4 + R) dh wh (1 + row * regColStride R + R) wt
          hpc hsLtR ins hins hkR
          ⟨wt ⟨1 + row * regColStride R + R, hkR⟩, TapeMove.stay, TapeMove.stay,
            TapeMove.right, pc * wordStride R + (3 * regColStride R + 4)⟩
          htrR.symm dh wh (1 + row * regColStride R + (R + 1))
          (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hmR]; congr 1)
        have huR : Function.update wt ⟨1 + row * regColStride R + R, hkR⟩
            (wt ⟨1 + row * regColStride R + R, hkR⟩) = wt :=
          Function.update_eq_self _ wt
        rw [huR] at hstR
        refine ⟨rR, by rw [Nat.succ_eq_add_one] at hrA hrR; omega, ?_⟩
        dsimp only at hstA hstR
        rw [Nat.add_zero] at hwalk2
        rw [show 2 * regColStride R + 5 + addr.val + 1 + (R - addr.val - 2) =
          2 * regColStride R + 4 + R by omega] at hwalk2
        rw [show 1 + row * regColStride R + (1 + addr.val + 1) + (R - addr.val - 2) =
          1 + row * regColStride R + R by omega] at hwalk2
        rw [Nat.succ_eq_add_one] at hrA hrR
        rw [hwalk1, Nat.add_assoc (1 + row * regColStride R) 1 addr.val,
          hrA, hstA, hwalk2, hrR, hstR]
    rcases hto3C4 with ⟨rTail, hrTail, heqTail⟩
    obtain ⟨r2, hr2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rTail ≠ 0)
    have hst2 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (3 * regColStride R + 4)
      dh wh (1 + row * regColStride R + (R + 1)) wt hpc hsLt2 ins hins hkR1
      ⟨wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩, TapeMove.stay, TapeMove.stay,
        TapeMove.right, pc * wordStride R + (2 * regColStride R + 4)⟩
      htr2.symm dh wh (1 + (row + 1) * regColStride R)
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_right hmR1]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)
    have hu2 : Function.update wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩
        (wt ⟨1 + row * regColStride R + (R + 1), hkR1⟩) = wt := Function.update_eq_self _ wt
    rw [hu2] at hst2
    have hih := ih (row + 1) (by omega) (fun r' hr1 hr2 => hzero r' (by omega) (by omega))
      r2 (by rw [Nat.succ_eq_add_one] at hr2 hrem; omega)
    rw [show row + 1 + k' = row + (k' + 1) by omega] at hih
    dsimp only at hst0 hst2
    rw [Nat.succ_eq_add_one] at hr2 ⊢
    rw [hst0, heqTail, hr2, hst2, hih]
    congr 1
    clear hst0 heqTail hst2 hih htr0 htr2 hu2 hwalk1
    have hmulC : (k' + 1) * regColStride R = k' * regColStride R + regColStride R := by ring
    rw [Nat.succ_eq_add_one] at hrem
    omega

private lemma runVM_memSeek_incRows {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr : Fin R) (startCopy : ℕ)
    (hsub : ∀ s, 4 * regColStride R + 5 ≤ s → s < 5 * regColStride R + 5 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileMemSeek (R := R) prog.length pc s wks addr startCopy)
    (regs : Fin R → ℕ) (mem : List ℕ) (mMark : ℕ → ℕ → Bool) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeExtInv W regs mem none mMark wt) (hW : 1 ≤ W)
    (hT : usedTapeLen R W mem.length ≤ T)
    (row0 : ℕ) (hrow0 : row0 < W)
    (hzero : ∀ r', r' < row0 → (regs addr).testBit r' = false)
    (h1 : (regs addr).testBit row0 = true)
    (dh wh rem : ℕ) (hrem : (row0 + 1) * regColStride R ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ (row0 + 1) * regColStride R ∧
      WordTapeExtInv W (Function.update regs addr (regs addr - 1)) mem none mMark wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (4 * regColStride R + 5), dh, wh, 1, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + (5 * regColStride R + 6), dh, wh,
          1 + row0 * regColStride R + addr.val, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  have hbits := sub_one_testBit_of_lsb (hinv.2.1 addr) hrow0 h1 hzero
  have hloop : ∀ (k remL : ℕ) (hk : k ≤ row0) (regsL : Fin R → ℕ)
      (wtL : Fin (T + 1) → WorkSym),
      WordTapeExtInv W regsL mem none mMark wtL →
      (∀ r', r' ≠ addr → regsL r' = regs r') →
      (∀ b, b < W → (regsL addr).testBit b =
        if b < k then true else (regs addr).testBit b) →
      (row0 - k) * regColStride R + 1 + addr.val + 1 ≤ remL →
      ∃ (wt1 : Fin (T + 1) → WorkSym) (regs1 : Fin R → ℕ) (steps : ℕ),
        steps ≤ (row0 - k) * regColStride R ∧
        (∀ r', r' ≠ addr → regs1 r' = regs r') ∧
        (∀ b, b < W → (regs1 addr).testBit b =
          if b < row0 then true else (regs addr).testBit b) ∧
        WordTapeExtInv W regs1 mem none mMark wt1 ∧
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen remL
          ⟨pc * wordStride R + (4 * regColStride R + 5), dh, wh,
            1 + k * regColStride R, wtL⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (remL - steps)
          ⟨pc * wordStride R + (4 * regColStride R + 5), dh, wh,
            1 + row0 * regColStride R, wt1⟩ := by
    intro k
    induction hd : (row0 - k) generalizing k with
    | zero =>
      intro remL hk regsL wtL hinvL hneL hbitL _
      have heq : k = row0 := by omega
      subst k
      exact ⟨wtL, regsL, 0, Nat.zero_le _, hneL, hbitL, hinvL, by simp only [Nat.sub_zero]⟩
    | succ d ih =>
      intro remL hk regsL wtL hinvL hneL hbitL hremL
      have hlt : k < row0 := by omega
      have hltW : k < W := lt_trans hlt hrow0
      rw [Nat.add_mul, Nat.one_mul] at hremL
      obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remL ≠ 0)
      have hk0 : 1 + k * regColStride R < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := k) (col := 0)
          (le_of_lt hltW) (by omega)
        omega
      have hm0 : 1 + k * regColStride R < T := by
        have := regCell_lt_memStart (R := R) (W := W) (row := k) (col := 1)
          (le_of_lt hltW) (by omega)
        omega
      have hread0 : wtL ⟨1 + k * regColStride R, hk0⟩ = WorkSym.one := by
        have := workTapeExtInv_read_reg hinvL hW (row := k) (col := 0) (le_of_lt hltW)
          (by omega) hk0
        simpa [regBlockSym, hltW] using this
      have hsLt0 : 4 * regColStride R + 5 < wordStride R := by
        unfold wordStride regColStride; omega
      have htr0 : compileWordInstr prog.length pc ins (4 * regColStride R + 5)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wtL ⟨1 + k * regColStride R, hk0⟩) =
          ⟨wtL ⟨1 + k * regColStride R, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * wordStride R + (4 * regColStride R + 6)⟩ := by
        rw [hsub _ (le_refl _) (by omega)]; unfold compileMemSeek; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos rfl, hread0, if_pos rfl]
      have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc (4 * regColStride R + 5)
        dh wh (1 + k * regColStride R) wtL hpc hsLt0 ins hins hk0
        ⟨wtL ⟨1 + k * regColStride R, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (4 * regColStride R + 6)⟩
        htr0.symm dh wh (1 + k * regColStride R + 1)
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
      have hu0 : Function.update wtL ⟨1 + k * regColStride R, hk0⟩
          (wtL ⟨1 + k * regColStride R, hk0⟩) = wtL := Function.update_eq_self _ wtL
      rw [hu0] at hst0
      have hwalk1 := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins addr.val
        (fun i => 4 * regColStride R + 6 + i)
        (fun i hi => by unfold wordStride regColStride at *; omega)
        (fun i hi ds ws wks => by
          rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [show 4 * regColStride R + 6 + i - (4 * regColStride R + 5) = 1 + i by omega,
            if_neg (by omega), if_pos (by omega), Nat.add_assoc])
        dh wh (1 + k * regColStride R + 1) r0
        (by
          have := regCell_lt_memStart (R := R) (W := W) (row := k) (col := 1 + addr.val)
            (le_of_lt hltW) (by omega)
          omega)
        (by omega) wtL
      rw [Nat.add_zero] at hwalk1
      set remA := r0 - addr.val
      obtain ⟨rA, hrA⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remA ≠ 0)
      have hkA : 1 + k * regColStride R + (1 + addr.val) < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := k) (col := 1 + addr.val)
          (le_of_lt hltW) (by omega)
        omega
      have hmA : 1 + k * regColStride R + (1 + addr.val) < T := by
        have := regCell_lt_memStart (R := R) (W := W) (row := k) (col := 1 + addr.val + 1)
          (le_of_lt hltW) (by omega)
        omega
      have hreadA : wtL ⟨1 + k * regColStride R + (1 + addr.val), hkA⟩ = WorkSym.zero := by
        have := workTapeExtInv_read_reg hinvL hW (row := k) (col := 1 + addr.val)
          (le_of_lt hltW) (by omega) hkA
        have hbit : (regsL addr).testBit k = false := by
          rw [hbitL k hltW, if_neg (by omega)]; exact hzero k hlt
        simpa [regBlockSym, show 1 + addr.val ≠ 0 by omega, show 1 + addr.val ≤ R by omega,
          hbit, hltW, boolToWorkSym] using this
      have hsLtA : 4 * regColStride R + 6 + addr.val < wordStride R := by
        unfold wordStride regColStride; omega
      have htrA : compileWordInstr prog.length pc ins (4 * regColStride R + 6 + addr.val)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wtL ⟨1 + k * regColStride R + (1 + addr.val), hkA⟩) =
          ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * wordStride R + (4 * regColStride R + 6 + addr.val + 1)⟩ := by
        rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega), hreadA]
        rw [show 4 * regColStride R + 6 + addr.val - (4 * regColStride R + 5) =
          1 + addr.val by omega, if_pos rfl, if_pos rfl, if_pos (by omega)]
      have hstA := runVM_subStep prog hr dataBits M witBits wLen rA pc
        (4 * regColStride R + 6 + addr.val) dh wh (1 + k * regColStride R + (1 + addr.val)) wtL
        hpc hsLtA ins hins hkA
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (4 * regColStride R + 6 + addr.val + 1)⟩
        htrA.symm dh wh (1 + k * regColStride R + (1 + addr.val + 1))
        (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hmA]; congr 1)
      set regsNext := Function.update regsL addr (setBitNat (regsL addr) k true)
      set wtNext := Function.update wtL ⟨1 + k * regColStride R + (1 + addr.val), hkA⟩ WorkSym.one
      have hinvNext : WordTapeExtInv W regsNext mem none mMark wtNext := by
        apply workTapeExtInv_update_reg_cell hinvL hW hltW addr true hkA
        · intro r'
          by_cases hr' : r' = addr
          · subst hr'; dsimp only [regsNext]; rw [Function.update_self]
            exact setBitNat_lt (hinvL.2.1 _) hltW true
          · dsimp only [regsNext]; rw [Function.update_of_ne hr']; exact hinvL.2.1 _
        · intro r' rw _
          by_cases hr' : r' = addr
          · subst hr'; simp [regsNext, Function.update_self, setBitNat_testBit]
          · simp [regsNext, hr']
      have hwalk2 := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins
        (R - addr.val)
        (fun i => if i = R - addr.val then 4 * regColStride R + 5
          else 4 * regColStride R + 6 + addr.val + 1 + i)
        (fun i hi => by
          rw [if_neg (by omega)]; unfold wordStride regColStride at *; omega)
        (fun i hi ds ws wks => by
          rw [if_neg (by omega)]
          rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [show 4 * regColStride R + 6 + addr.val + 1 + i - (4 * regColStride R + 5) =
            1 + addr.val + 1 + i by omega, if_neg (by omega)]
          by_cases hltR : 1 + addr.val + 1 + i < R + 1
          · rw [if_pos hltR, if_neg (by omega)]; congr 1
          · rw [if_neg hltR, if_pos (by omega)])
        dh wh (1 + k * regColStride R + (1 + addr.val + 1)) rA
        (by
          have := regCell_lt_memStart (R := R) (W := W) (row := k + 1) (col := 0)
            (by omega) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega)
        (by omega) wtNext
      have hih := ih (k + 1) (by omega) (rA - (R - addr.val)) (by omega) regsNext wtNext hinvNext
        (fun r' hr' => by simp [regsNext, Function.update_of_ne hr', hneL r' hr'])
        (fun b hb => by
          simp only [regsNext, Function.update_self, setBitNat_testBit]
          by_cases hbk : b = k
          · subst hbk; simp
          · rw [if_neg hbk, hbitL b hb]
            by_cases hlt1 : b < k
            · simp [hlt1, show b < k + 1 by omega]
            · simp [hlt1, show ¬ (b < k + 1) by omega])
        (by
          clear hst0 hwalk1 hstA hwalk2
          rw [Nat.succ_eq_add_one] at hrA
          omega)
      rcases hih with ⟨wt1, regs1, subSteps, hsubLe, hne1, hbit1, hinv1, heqIh⟩
      refine ⟨wt1, regs1, regColStride R + subSteps, ?_, hne1, hbit1, hinv1, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only at hst0 hstA
        rw [Nat.add_zero] at hwalk2
        rw [if_neg (by have := addr.isLt; omega), if_pos rfl] at hwalk2
        rw [show 1 + k * regColStride R + (1 + addr.val + 1) + (R - addr.val) =
          1 + (k + 1) * regColStride R by rw [Nat.add_mul, Nat.one_mul]; omega] at hwalk2
        rw [Nat.succ_eq_add_one] at hrA ⊢
        rw [hst0, hwalk1, Nat.add_assoc (1 + k * regColStride R) 1 addr.val,
          hrA, hstA, hwalk2, heqIh]
        congr 1
        clear hst0 hwalk1 hstA hwalk2 heqIh htr0 htrA
        omega
  have hmulR : (row0 + 1) * regColStride R = row0 * regColStride R + regColStride R := by ring
  have hrun := hloop 0 rem (Nat.zero_le _) regs wt hinv (fun _ _ => rfl)
    (fun _ _ => by simp) (by
      have := addr.isLt
      simpa only [Nat.sub_zero] using (by omega : row0 * regColStride R + 1 + addr.val + 1 ≤ rem))
  rcases hrun with ⟨wt1, regs1, loopSteps, hloopLe, hne1, hbit1, hinv1, heqLoop⟩
  rw [Nat.sub_zero] at hloopLe
  set rem1 := rem - loopSteps
  obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 ≠ 0)
  have hk0 : 1 + row0 * regColStride R < T + 1 := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := 0)
      (le_of_lt hrow0) (by omega)
    omega
  have hm0 : 1 + row0 * regColStride R < T := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := 1)
      (le_of_lt hrow0) (by omega)
    omega
  have hread0 : wt1 ⟨1 + row0 * regColStride R, hk0⟩ = WorkSym.one := by
    have := workTapeExtInv_read_reg hinv1 hW (row := row0) (col := 0)
      (le_of_lt hrow0) (by omega) hk0
    simpa [regBlockSym, hrow0] using this
  have hsLt0 : 4 * regColStride R + 5 < wordStride R := by unfold wordStride regColStride; omega
  have htr0 : compileWordInstr prog.length pc ins (4 * regColStride R + 5)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt1 ⟨1 + row0 * regColStride R, hk0⟩) =
      ⟨wt1 ⟨1 + row0 * regColStride R, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (4 * regColStride R + 6)⟩ := by
    rw [hsub _ (le_refl _) (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl, hread0, if_pos rfl]
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc (4 * regColStride R + 5)
    dh wh (1 + row0 * regColStride R) wt1 hpc hsLt0 ins hins hk0
    ⟨wt1 ⟨1 + row0 * regColStride R, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (4 * regColStride R + 6)⟩
    htr0.symm dh wh (1 + row0 * regColStride R + 1)
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have hu0 : Function.update wt1 ⟨1 + row0 * regColStride R, hk0⟩
      (wt1 ⟨1 + row0 * regColStride R, hk0⟩) = wt1 := Function.update_eq_self _ wt1
  rw [hu0] at hst0
  have hwalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins addr.val
    (fun i => 4 * regColStride R + 6 + i)
    (fun i hi => by unfold wordStride regColStride at *; omega)
    (fun i hi ds ws wks => by
      rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show 4 * regColStride R + 6 + i - (4 * regColStride R + 5) = 1 + i by omega,
        if_neg (by omega), if_pos (by omega), Nat.add_assoc])
    dh wh (1 + row0 * regColStride R + 1) r0
    (by
      have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := 1 + addr.val)
        (le_of_lt hrow0) (by omega)
      omega)
    (by omega) wt1
  rw [Nat.add_zero] at hwalk
  set remA := r0 - addr.val
  obtain ⟨rA, hrA⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remA ≠ 0)
  have hkA : 1 + row0 * regColStride R + (1 + addr.val) < T + 1 := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := 1 + addr.val)
      (le_of_lt hrow0) (by omega)
    omega
  have hposA : 0 < 1 + row0 * regColStride R + (1 + addr.val) := by omega
  have hreadA : wt1 ⟨1 + row0 * regColStride R + (1 + addr.val), hkA⟩ = WorkSym.one := by
    have := workTapeExtInv_read_reg hinv1 hW (row := row0) (col := 1 + addr.val)
      (le_of_lt hrow0) (by omega) hkA
    have hbit : (regs1 addr).testBit row0 = true := by
      rw [hbit1 row0 hrow0, if_neg (by omega)]; exact h1
    simpa [regBlockSym, show 1 + addr.val ≠ 0 by omega, show 1 + addr.val ≤ R by omega,
      hbit, hrow0, boolToWorkSym] using this
  have hsLtA : 4 * regColStride R + 6 + addr.val < wordStride R := by
    unfold wordStride regColStride; omega
  have htrA : compileWordInstr prog.length pc ins (4 * regColStride R + 6 + addr.val)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt1 ⟨1 + row0 * regColStride R + (1 + addr.val), hkA⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (5 * regColStride R + 6)⟩ := by
    rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega), hreadA]
    rw [show 4 * regColStride R + 6 + addr.val - (4 * regColStride R + 5) =
      1 + addr.val by omega, if_pos rfl, if_neg (by decide), if_pos rfl]
  have hstA := runVM_subStep prog hr dataBits M witBits wLen rA pc
    (4 * regColStride R + 6 + addr.val) dh wh (1 + row0 * regColStride R + (1 + addr.val)) wt1
    hpc hsLtA ins hins hkA
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
      pc * wordStride R + (5 * regColStride R + 6)⟩
    htrA.symm dh wh (1 + row0 * regColStride R + addr.val)
    (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_left hposA]; congr 1; omega)
  set wt' := Function.update wt1 ⟨1 + row0 * regColStride R + (1 + addr.val), hkA⟩ WorkSym.zero
  have hregsEq : Function.update regs1 addr (setBitNat (regs1 addr) row0 false) =
      Function.update regs addr (regs addr - 1) := by
    ext r'
    by_cases hr' : r' = addr
    · rw [hr', Function.update_self, Function.update_self]
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hbW : b < W
      · rw [setBitNat_testBit]
        by_cases hbr : b = row0
        · subst hbr; simp [hbits]
        · rw [if_neg hbr, hbit1 b hbW, hbits b]
          by_cases hbl : b < row0 <;> simp [hbl, hbr]
      · have hL : setBitNat (regs1 addr) row0 false < 2 ^ W :=
          setBitNat_lt (hinv1.2.1 _) hrow0 false
        have hR : regs addr - 1 < 2 ^ W := lt_of_le_of_lt (Nat.sub_le _ 1) (hinv.2.1 _)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL
            (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hbW))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hR
            (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hbW)))]
    · rw [Function.update_of_ne hr', Function.update_of_ne hr', hne1 r' hr']
  have hinv' : WordTapeExtInv W (Function.update regs addr (regs addr - 1)) mem none mMark wt' := by
    rw [← hregsEq]
    apply workTapeExtInv_update_reg_cell hinv1 hW hrow0 addr false hkA
    · intro r'
      by_cases hr' : r' = addr
      · rw [hr', Function.update_self]; exact setBitNat_lt (hinv1.2.1 _) hrow0 false
      · rw [Function.update_of_ne hr']; exact hinv1.2.1 _
    · intro r' rw _
      by_cases hr' : r' = addr
      · rw [hr']; simp [Function.update_self, setBitNat_testBit]
      · simp [hr']
  refine ⟨wt', loopSteps + 1 + addr.val + 1, ?_, hinv', ?_⟩
  · clear hst0 hwalk hstA heqLoop htr0 htrA
    have := addr.isLt; omega
  · dsimp only at hst0 hstA
    simp only [Nat.zero_mul, Nat.add_zero] at heqLoop
    rw [Nat.succ_eq_add_one] at hr0 hrA
    rw [heqLoop]
    erw [hr0]
    rw [hst0, hwalk, Nat.add_assoc (1 + row0 * regColStride R) 1 addr.val, hrA, hstA]
    congr 1
    clear hst0 hwalk hstA heqLoop htr0 htrA
    omega

private lemma runVM_memSeek_advance {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr : Fin R) (startCopy : ℕ)
    (hsub : ∀ s, 7 * regColStride R + 7 ≤ s → s ≤ 7 * regColStride R + 15 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileMemSeek (R := R) prog.length pc s wks addr startCopy)
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (curIdx : ℕ) (hcur : curIdx + 1 < mem.length)
    (hinv : WordTapeExtInv W regs mem none (fun j t => j = curIdx ∧ t = 0) wt) (hW : 1 ≤ W)
    (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh rem : ℕ) (hrem : (curIdx + 1) * (3 * (W + 1)) + 2 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ (curIdx + 1) * (3 * (W + 1)) + 2 ∧
      WordTapeExtInv W regs mem none (fun j t => j = curIdx + 1 ∧ t = 0) wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (7 * regColStride R + 7), dh, wh, memStartCell R W, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + (2 * regColStride R + 3), dh, wh,
          memStartCell R W + (curIdx + 1) * (3 * (W + 1)), wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hskip : ∀ j remL, j ≤ curIdx → (curIdx - j) * (3 * (W + 1)) + 3 * (W + 1) + 2 ≤ remL →
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen remL
        ⟨pc * wordStride R + (7 * regColStride R + 7), dh, wh,
          memStartCell R W + j * (3 * (W + 1)), wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (remL - (curIdx - j) * (3 * (W + 1)))
        ⟨pc * wordStride R + (7 * regColStride R + 7), dh, wh,
          memStartCell R W + curIdx * (3 * (W + 1)), wt⟩ := by
    intro j remL hj hremL
    induction hd : (curIdx - j) generalizing j remL with
    | zero =>
      have heq : j = curIdx := by omega
      subst j; simp only [Nat.zero_mul, Nat.sub_zero]
    | succ d ih =>
      have hlt : j < curIdx := by omega
      have hjLen : j < mem.length := by omega
      rw [show curIdx - j = d + 1 from hd, Nat.add_mul, Nat.one_mul] at hremL
      have htokLoop : ∀ tok remT, tok ≤ W + 1 → (W + 1 - tok) * 3 ≤ remT →
          runVM (r := r) (T := T)
            (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
              (compileWordTrans prog)))
            (prog.length * wordStride R) dataBits M witBits wLen remT
            ⟨pc * wordStride R + (7 * regColStride R + 7), dh, wh,
              memStartCell R W + (j * (3 * (W + 1)) + tok * 3), wt⟩ =
          runVM (r := r) (T := T)
            (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
              (compileWordTrans prog)))
            (prog.length * wordStride R) dataBits M witBits wLen (remT - (W + 1 - tok) * 3)
            ⟨pc * wordStride R + (7 * regColStride R + 7), dh, wh,
              memStartCell R W + (j * (3 * (W + 1)) + (W + 1) * 3), wt⟩ := by
        intro tok remT htok hremT
        induction htd : (W + 1 - tok) generalizing tok remT with
        | zero =>
          have heq : tok = W + 1 := by omega
          subst tok; simp only [Nat.zero_mul, Nat.sub_zero]
        | succ td ihT =>
          have htokLt : tok < W + 1 := by omega
          rw [show W + 1 - tok = td + 1 from htd, Nat.add_mul, Nat.one_mul] at hremT
          obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
          obtain ⟨r1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r0 ≠ 0)
          obtain ⟨r2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 ≠ 0)
          have hoff0 : j * (3 * (W + 1)) + tok * 3 + 3 ≤ mem.length * (3 * (W + 1)) := by
            have h1 := Nat.mul_le_mul_right (3 * (W + 1)) (by omega : j + 1 ≤ mem.length)
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          have hk0 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3) < T + 1 := by omega
          have hm0 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3) < T := by omega
          have hk1 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1) < T + 1 := by omega
          have hm1 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1) < T := by omega
          have hk2 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2) < T + 1 := by omega
          have hm2 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2) < T := by omega
          have hdiv : (j * (3 * (W + 1)) + tok * 3) / (3 * (W + 1)) = j := by
            rw [Nat.mul_comm j _, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (j * (3 * (W + 1)) + tok * 3) % (3 * (W + 1)) = tok * 3 := by
            rw [Nat.mul_comm j _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hdiv1 : (j * (3 * (W + 1)) + tok * 3 + 1) / (3 * (W + 1)) = j := by
            rw [Nat.add_assoc, Nat.mul_comm j _, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod1 : (j * (3 * (W + 1)) + tok * 3 + 1) % (3 * (W + 1)) = tok * 3 + 1 := by
            rw [Nat.add_assoc, Nat.mul_comm j _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hread0 : wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3), hk0⟩ =
              if tok = 0 then WorkSym.one else WorkSym.zero := by
            have := workTapeExtInv_read_mem hinv hW (by omega : j * (3 * (W + 1)) + tok * 3 <
              mem.length * (3 * (W + 1))) hk0
            rw [this]; unfold memCellSym; dsimp only
            simp only [hdiv, hmod, dif_pos hjLen]
            simp only [show tok * 3 % 3 = 0 by omega, show tok * 3 / 3 = tok by omega]
          have hread1 : wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩ =
              WorkSym.zero := by
            have := workTapeExtInv_read_mem hinv hW (by omega : j * (3 * (W + 1)) + tok * 3 + 1 <
              mem.length * (3 * (W + 1))) hk1
            rw [this]; unfold memCellSym; dsimp only
            simp only [hdiv1, hmod1, dif_pos hjLen]
            simp only [show (tok * 3 + 1) % 3 = 1 by omega,
              show (tok * 3 + 1) / 3 = tok by omega,
              show j = curIdx ↔ False from ⟨fun h => by omega, False.elim⟩,
              false_and, boolToWorkSym]
            by_cases ht0 : tok = 0 <;> simp [ht0]
          have hmid : ∃ next7, next7 = 7 * regColStride R + 10 ∧
              runVM (r := r) (T := T)
                (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
                  (compileWordTrans prog)))
                (prog.length * wordStride R) dataBits M witBits wLen (r2 + 1 + 1 + 1)
                ⟨pc * wordStride R + (7 * regColStride R + 7), dh, wh,
                  memStartCell R W + (j * (3 * (W + 1)) + tok * 3), wt⟩ =
              runVM (r := r) (T := T)
                (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
                  (compileWordTrans prog)))
                (prog.length * wordStride R) dataBits M witBits wLen (r2 + 1)
                ⟨pc * wordStride R + next7, dh, wh,
                  memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), wt⟩ := by
            by_cases ht0 : tok = 0
            · rw [if_pos ht0] at hread0
              have htrA : compileWordInstr prog.length pc ins (7 * regColStride R + 7)
                  (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
                  (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3), hk0⟩) =
                  ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
                    pc * wordStride R + (7 * regColStride R + 8)⟩ := by
                rw [hsub _ (le_refl _) (by omega)]; unfold compileMemSeek; dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_pos rfl, hread0, if_pos rfl]
              have hstA := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1 + 1) pc
                (7 * regColStride R + 7) dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3))
                wt hpc (by unfold wordStride regColStride; omega) ins hins hk0
                ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
                  pc * wordStride R + (7 * regColStride R + 8)⟩
                htrA.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1))
                (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
              have huA : Function.update wt
                  ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3), hk0⟩ WorkSym.one = wt := by
                ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3), hk0⟩
                · subst hi; rw [Function.update_self, hread0]
                · rw [Function.update_of_ne hi]
              rw [huA] at hstA
              have htrB : compileWordInstr prog.length pc ins (7 * regColStride R + 8)
                  (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
                  (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩) =
                  ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
                    pc * wordStride R + (7 * regColStride R + 10)⟩ := by
                rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_pos rfl, hread1]
                simp
              have hstB := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1) pc
                (7 * regColStride R + 8) dh wh
                (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1)) wt hpc
                (by unfold wordStride regColStride; omega) ins hins hk1
                ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
                  pc * wordStride R + (7 * regColStride R + 10)⟩
                htrB.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2))
                (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hm1, Nat.add_assoc])
              have huB : Function.update wt
                  ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
                  WorkSym.zero = wt := by
                ext i
                by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
                · subst hi; rw [Function.update_self, hread1]
                · rw [Function.update_of_ne hi]
              rw [huB] at hstB
              dsimp only at hstA hstB
              exact ⟨_, rfl, by rw [hstA, hstB]⟩
            · rw [if_neg ht0] at hread0
              have htrA : compileWordInstr prog.length pc ins (7 * regColStride R + 7)
                  (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
                  (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3), hk0⟩) =
                  ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
                    pc * wordStride R + (7 * regColStride R + 9)⟩ := by
                rw [hsub _ (le_refl _) (by omega)]; unfold compileMemSeek; dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_pos rfl, hread0]
                simp
              have hstA := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1 + 1) pc
                (7 * regColStride R + 7) dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3))
                wt hpc (by unfold wordStride regColStride; omega) ins hins hk0
                ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
                  pc * wordStride R + (7 * regColStride R + 9)⟩
                htrA.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1))
                (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
              have huA : Function.update wt
                  ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3), hk0⟩ WorkSym.zero = wt := by
                ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3), hk0⟩
                · subst hi; rw [Function.update_self, hread0]
                · rw [Function.update_of_ne hi]
              rw [huA] at hstA
              have htrB : compileWordInstr prog.length pc ins (7 * regColStride R + 9)
                  (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
                  (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩) =
                  ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩, TapeMove.stay,
                    TapeMove.stay, TapeMove.right,
                    pc * wordStride R + (7 * regColStride R + 10)⟩ := by
                rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
              have hstB := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1) pc
                (7 * regColStride R + 9) dh wh
                (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1)) wt hpc
                (by unfold wordStride regColStride; omega) ins hins hk1
                ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩, TapeMove.stay,
                  TapeMove.stay, TapeMove.right, pc * wordStride R + (7 * regColStride R + 10)⟩
                htrB.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2))
                (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hm1, Nat.add_assoc])
              have huB : Function.update wt
                  ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
                  (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩) = wt :=
                Function.update_eq_self _ wt
              rw [huB] at hstB
              dsimp only at hstA hstB
              exact ⟨_, rfl, by rw [hstA, hstB]⟩
          rcases hmid with ⟨next7, hnext7, heqMid⟩
          subst hnext7
          have htrC : compileWordInstr prog.length pc ins (7 * regColStride R + 10)
              (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
              (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) =
              ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩, TapeMove.stay,
                TapeMove.stay, TapeMove.right, pc * wordStride R + (7 * regColStride R + 7)⟩ := by
            rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos rfl]
          have hstC := runVM_subStep prog hr dataBits M witBits wLen r2 pc
            (7 * regColStride R + 10) dh wh
            (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2)) wt hpc
            (by unfold wordStride regColStride; omega) ins hins hk2
            ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩, TapeMove.stay,
              TapeMove.stay, TapeMove.right, pc * wordStride R + (7 * regColStride R + 7)⟩
            htrC.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + (tok + 1) * 3))
            (stepHead_stay _ _) (stepHead_stay _ _) (by
              rw [stepHead_right hm2, Nat.add_assoc (memStartCell R W)]
              congr 1
              rw [Nat.add_assoc (j * (3 * (W + 1)))]
              congr 1
              rw [Nat.add_mul, Nat.one_mul]
              omega)
          have huC : Function.update wt
              ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩
              (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) = wt :=
            Function.update_eq_self _ wt
          rw [huC] at hstC
          have hihT := ihT (tok + 1) r2 (by omega) (by omega) (by omega)
          dsimp only at hstC
          rw [heqMid, hstC, hihT]
          congr 1
          clear heqMid hstC hihT htrC huC
          rw [Nat.add_mul, Nat.one_mul]; omega
      have htok := htokLoop 0 remL (Nat.zero_le _) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at htok
      have hih := ih (j + 1) (remL - 3 * (W + 1)) (by omega)
        (by rw [show curIdx - (j + 1) = d by omega]; omega) (by omega)
      rw [show (W + 1) * 3 = 3 * (W + 1) by omega] at htok
      rw [show j * (3 * (W + 1)) + 3 * (W + 1) = (j + 1) * (3 * (W + 1)) by
        rw [Nat.add_mul, Nat.one_mul]] at htok
      rw [htok, hih]
      congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
  have hrem1 : curIdx * (3 * (W + 1)) + 3 * (W + 1) + 2 ≤ rem := by
    have := hrem
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hsk := hskip 0 rem (Nat.zero_le _) (by simpa [Nat.sub_zero] using hrem1)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hsk
  set remC := rem - curIdx * (3 * (W + 1))
  obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by clear hskip hsk; omega : remC ≠ 0)
  obtain ⟨r1, hr1⟩ := Nat.exists_eq_succ_of_ne_zero (by clear hskip hsk; omega : r0 ≠ 0)
  obtain ⟨r2, hr2⟩ := Nat.exists_eq_succ_of_ne_zero (by clear hskip hsk; omega : r1 ≠ 0)
  have hoff0 : curIdx * (3 * (W + 1)) + 3 ≤ mem.length * (3 * (W + 1)) := by
    clear hskip hsk
    have h1 := Nat.mul_le_mul_right (3 * (W + 1)) (by omega : curIdx + 1 ≤ mem.length)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hk0 : memStartCell R W + curIdx * (3 * (W + 1)) < T + 1 := by omega
  have hm0 : memStartCell R W + curIdx * (3 * (W + 1)) < T := by omega
  have hk1 : memStartCell R W + (curIdx * (3 * (W + 1)) + 1) < T + 1 := by omega
  have hm1 : memStartCell R W + (curIdx * (3 * (W + 1)) + 1) < T := by omega
  have hk2 : memStartCell R W + (curIdx * (3 * (W + 1)) + 2) < T + 1 := by omega
  have hm2 : memStartCell R W + (curIdx * (3 * (W + 1)) + 2) < T := by omega
  have hdiv0 : curIdx * (3 * (W + 1)) / (3 * (W + 1)) = curIdx :=
    Nat.mul_div_cancel _ (by omega)
  have hmod0 : curIdx * (3 * (W + 1)) % (3 * (W + 1)) = 0 := Nat.mul_mod_left _ _
  have hdiv1 : (curIdx * (3 * (W + 1)) + 1) / (3 * (W + 1)) = curIdx := by
    rw [Nat.mul_comm curIdx _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
      Nat.add_zero]
  have hmod1 : (curIdx * (3 * (W + 1)) + 1) % (3 * (W + 1)) = 1 := by
    rw [Nat.mul_comm curIdx _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hread0 : wt ⟨memStartCell R W + curIdx * (3 * (W + 1)), hk0⟩ = WorkSym.one := by
    have := workTapeExtInv_read_mem hinv hW (by omega : curIdx * (3 * (W + 1)) <
      mem.length * (3 * (W + 1))) hk0
    rw [this]; unfold memCellSym; dsimp only
    simp only [hdiv0, hmod0, dif_pos (by omega : curIdx < mem.length)]
    simp
  have hread1 : wt ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + 1), hk1⟩ = WorkSym.one := by
    have := workTapeExtInv_read_mem hinv hW (by omega : curIdx * (3 * (W + 1)) + 1 <
      mem.length * (3 * (W + 1))) hk1
    rw [this]; unfold memCellSym; dsimp only
    simp only [hdiv1, hmod1, dif_pos (by omega : curIdx < mem.length)]
    simp [boolToWorkSym]
  have htr0 : compileWordInstr prog.length pc ins (7 * regColStride R + 7)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + curIdx * (3 * (W + 1)), hk0⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (7 * regColStride R + 8)⟩ := by
    rw [hsub _ (le_refl _) (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl, hread0, if_pos rfl]
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc (7 * regColStride R + 7)
    dh wh (memStartCell R W + curIdx * (3 * (W + 1))) wt hpc
    (by unfold wordStride regColStride; omega) ins hins hk0
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (7 * regColStride R + 8)⟩
    htr0.symm dh wh (memStartCell R W + (curIdx * (3 * (W + 1)) + 1))
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have hu0 : Function.update wt ⟨memStartCell R W + curIdx * (3 * (W + 1)), hk0⟩
      WorkSym.one = wt := by
    ext i; by_cases hi : i = ⟨memStartCell R W + curIdx * (3 * (W + 1)), hk0⟩
    · subst hi; rw [Function.update_self, hread0]
    · rw [Function.update_of_ne hi]
  rw [hu0] at hst0
  have htr1 : compileWordInstr prog.length pc ins (7 * regColStride R + 8)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + 1), hk1⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (7 * regColStride R + 11)⟩ := by
    rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl, hread1, if_pos rfl]
  have hst1 := runVM_subStep prog hr dataBits M witBits wLen r1 pc (7 * regColStride R + 8)
    dh wh (memStartCell R W + (curIdx * (3 * (W + 1)) + 1)) wt hpc
    (by unfold wordStride regColStride; omega) ins hins hk1
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (7 * regColStride R + 11)⟩
    htr1.symm dh wh (memStartCell R W + (curIdx * (3 * (W + 1)) + 2))
    (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hm1]; congr 1)
  set wt1 := Function.update wt ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + 1), hk1⟩ WorkSym.zero
  have hinv1 : WordTapeExtInv W regs mem none (fun _ _ => false) wt1 := by
    have := workTapeExtInv_update_mem_mark hinv hW (idx := curIdx) (tok := 0) (by omega)
      (Nat.zero_lt_succ W) false hk1
    apply workTapeExtInv_congr_mMark this
    intro j t _ _
    by_cases hjt : j = curIdx ∧ t = 0
    · simp [hjt]
    · simp [hjt]
  have htr2 : compileWordInstr prog.length pc ins (7 * regColStride R + 11)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + 2), hk2⟩) =
      ⟨wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + 2), hk2⟩, TapeMove.stay,
        TapeMove.stay, TapeMove.right, pc * wordStride R + (7 * regColStride R + 12)⟩ := by
    rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]
  have hst2 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (7 * regColStride R + 11)
    dh wh (memStartCell R W + (curIdx * (3 * (W + 1)) + 2)) wt1 hpc
    (by unfold wordStride regColStride; omega) ins hins hk2
    ⟨wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + 2), hk2⟩, TapeMove.stay,
      TapeMove.stay, TapeMove.right, pc * wordStride R + (7 * regColStride R + 12)⟩
    htr2.symm dh wh (memStartCell R W + (curIdx * (3 * (W + 1)) + 1 * 3))
    (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hm2]; congr 1)
  have hu2 : Function.update wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + 2), hk2⟩
      (wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + 2), hk2⟩) = wt1 :=
    Function.update_eq_self _ wt1
  rw [hu2] at hst2
  have htail : ∀ tok remT, 1 ≤ tok → tok ≤ W + 1 → (W + 1 - tok) * 3 + 2 ≤ remT →
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen remT
        ⟨pc * wordStride R + (7 * regColStride R + 12), dh, wh,
          memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3), wt1⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (remT - (W + 1 - tok) * 3)
        ⟨pc * wordStride R + (7 * regColStride R + 12), dh, wh,
          memStartCell R W + (curIdx + 1) * (3 * (W + 1)), wt1⟩ := by
    intro tok remT htok1 htok2 hremT
    induction htd : (W + 1 - tok) generalizing tok remT with
    | zero =>
      have heq : tok = W + 1 := by omega
      subst tok
      simp only [Nat.zero_mul, Nat.sub_zero]
      rw [show curIdx * (3 * (W + 1)) + (W + 1) * 3 = (curIdx + 1) * (3 * (W + 1)) by
        rw [Nat.add_mul, Nat.one_mul]; ring]
    | succ td ihT =>
      have htokLt : tok < W + 1 := by omega
      rw [show W + 1 - tok = td + 1 from htd, Nat.add_mul, Nat.one_mul] at hremT
      obtain ⟨s0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
      obtain ⟨s1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s0 ≠ 0)
      obtain ⟨s2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s1 ≠ 0)
      have hoffT : curIdx * (3 * (W + 1)) + tok * 3 + 3 ≤ mem.length * (3 * (W + 1)) := by
        have h1 := Nat.mul_le_mul_right (3 * (W + 1)) (by omega : curIdx + 1 ≤ mem.length)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hkt0 : memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3) < T + 1 := by omega
      have hmt0 : memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3) < T := by omega
      have hkt1 : memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 1) < T + 1 := by omega
      have hmt1 : memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 1) < T := by omega
      have hkt2 : memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 2) < T + 1 := by omega
      have hmt2 : memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 2) < T := by omega
      have hdivT : (curIdx * (3 * (W + 1)) + tok * 3) / (3 * (W + 1)) = curIdx := by
        rw [Nat.mul_comm curIdx _, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmodT : (curIdx * (3 * (W + 1)) + tok * 3) % (3 * (W + 1)) = tok * 3 := by
        rw [Nat.mul_comm curIdx _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hreadT : wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3), hkt0⟩ =
          WorkSym.zero := by
        have := workTapeExtInv_read_mem hinv1 hW (by omega : curIdx * (3 * (W + 1)) + tok * 3 <
          mem.length * (3 * (W + 1))) hkt0
        rw [this]; unfold memCellSym; dsimp only
        simp only [hdivT, hmodT, dif_pos (by omega : curIdx < mem.length)]
        simp [show tok * 3 % 3 = 0 by omega, show tok ≠ 0 by omega]
      have htrA : compileWordInstr prog.length pc ins (7 * regColStride R + 12)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3), hkt0⟩) =
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
            pc * wordStride R + (7 * regColStride R + 14)⟩ := by
        rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos rfl, hreadT]
        simp
      have hstA := runVM_subStep prog hr dataBits M witBits wLen (s2 + 1 + 1) pc
        (7 * regColStride R + 12) dh wh
        (memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3)) wt1 hpc
        (by unfold wordStride regColStride; omega) ins hins hkt0
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (7 * regColStride R + 14)⟩
        htrA.symm dh wh (memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 1))
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hmt0)
      have huA : Function.update wt1
          ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3), hkt0⟩ WorkSym.zero = wt1 := by
        ext i; by_cases hi : i = ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3), hkt0⟩
        · subst hi; rw [Function.update_self, hreadT]
        · rw [Function.update_of_ne hi]
      rw [huA] at hstA
      have htrB : compileWordInstr prog.length pc ins (7 * regColStride R + 14)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 1), hkt1⟩) =
          ⟨wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 1), hkt1⟩, TapeMove.stay,
            TapeMove.stay, TapeMove.right, pc * wordStride R + (7 * regColStride R + 15)⟩ := by
        rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      have hstB := runVM_subStep prog hr dataBits M witBits wLen (s2 + 1) pc
        (7 * regColStride R + 14) dh wh
        (memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 1)) wt1 hpc
        (by unfold wordStride regColStride; omega) ins hins hkt1
        ⟨wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 1), hkt1⟩, TapeMove.stay,
          TapeMove.stay, TapeMove.right, pc * wordStride R + (7 * regColStride R + 15)⟩
        htrB.symm dh wh (memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 2))
        (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hmt1]; congr 1)
      have huB : Function.update wt1
          ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 1), hkt1⟩
          (wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 1), hkt1⟩) = wt1 :=
        Function.update_eq_self _ wt1
      rw [huB] at hstB
      have htrC : compileWordInstr prog.length pc ins (7 * regColStride R + 15)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 2), hkt2⟩) =
          ⟨wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 2), hkt2⟩, TapeMove.stay,
            TapeMove.stay, TapeMove.right, pc * wordStride R + (7 * regColStride R + 12)⟩ := by
        rw [hsub _ (by omega) (le_refl _)]; unfold compileMemSeek; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos rfl]
      have hstC := runVM_subStep prog hr dataBits M witBits wLen s2 pc (7 * regColStride R + 15)
        dh wh (memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 2)) wt1 hpc
        (by unfold wordStride regColStride; omega) ins hins hkt2
        ⟨wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 2), hkt2⟩, TapeMove.stay,
          TapeMove.stay, TapeMove.right, pc * wordStride R + (7 * regColStride R + 12)⟩
        htrC.symm dh wh (memStartCell R W + (curIdx * (3 * (W + 1)) + (tok + 1) * 3))
        (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hmt2]; congr 1; omega)
      have huC : Function.update wt1
          ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 2), hkt2⟩
          (wt1 ⟨memStartCell R W + (curIdx * (3 * (W + 1)) + tok * 3 + 2), hkt2⟩) = wt1 :=
        Function.update_eq_self _ wt1
      rw [huC] at hstC
      have hihT := ihT (tok + 1) s2 (by omega) (by omega) (by omega) (by omega)
      dsimp only at hstA hstB hstC
      rw [Nat.succ_eq_add_one]
      rw [hstA, hstB, hstC, hihT]
      congr 1
      clear hstA hstB hstC hihT htrA htrB htrC huA huB huC
      rw [Nat.add_mul, Nat.one_mul]; omega
  have h3W : 3 * (W + 1) = W * 3 + 3 := by ring
  have htl := htail 1 r2 (le_refl 1) (by omega) (by
    clear hskip hsk htail hst0 hst1 hst2
    dsimp only [remC] at hr0 hr1 hr2
    rw [Nat.succ_eq_add_one] at hr0 hr1 hr2
    omega)
  set remN := r2 - W * 3
  obtain ⟨rN0, hrN0⟩ := Nat.exists_eq_succ_of_ne_zero (by
    clear hskip hsk htail htl hst0 hst1 hst2
    dsimp only [remN, remC] at hr0 hr1 hr2 ⊢
    rw [Nat.succ_eq_add_one] at hr0 hr1 hr2
    omega : remN ≠ 0)
  obtain ⟨rN1, hrN1⟩ := Nat.exists_eq_succ_of_ne_zero (by
    clear hskip hsk htail htl hst0 hst1 hst2
    dsimp only [remN, remC] at hr0 hr1 hr2 hrN0 ⊢
    rw [Nat.succ_eq_add_one] at hr0 hr1 hr2 hrN0
    omega : rN0 ≠ 0)
  have hcurMul : (curIdx + 1) * (3 * (W + 1)) + 6 ≤ mem.length * (3 * (W + 1)) := by
    clear hskip hsk htail htl hst0 hst1 hst2
    have h1 := Nat.mul_le_mul_right (3 * (W + 1)) (by omega : curIdx + 1 + 1 ≤ mem.length)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : 6 ≤ 3 * (W + 1) := by omega
    omega
  have hcurT : memStartCell R W + ((curIdx + 1) * (3 * (W + 1)) + 6) ≤ T := by
    have h1 := Nat.add_le_add_left hcurMul (memStartCell R W)
    exact le_trans h1 (by rw [← hU]; exact hT)
  have hkN0 : memStartCell R W + (curIdx + 1) * (3 * (W + 1)) < T + 1 := by
    clear hskip hsk htail htl hst0 hst1 hst2; omega
  have hmN0 : memStartCell R W + (curIdx + 1) * (3 * (W + 1)) < T := by
    clear hskip hsk htail htl hst0 hst1 hst2; omega
  have hkN1 : memStartCell R W + ((curIdx + 1) * (3 * (W + 1)) + 1) < T + 1 := by
    clear hskip hsk htail htl hst0 hst1 hst2; omega
  have hposN1 : 0 < memStartCell R W + ((curIdx + 1) * (3 * (W + 1)) + 1) := Nat.zero_lt_succ _
  have hdivN0 : (curIdx + 1) * (3 * (W + 1)) / (3 * (W + 1)) = curIdx + 1 :=
    Nat.mul_div_cancel _ (by omega)
  have hmodN0 : (curIdx + 1) * (3 * (W + 1)) % (3 * (W + 1)) = 0 := Nat.mul_mod_left _ _
  have hreadN0 : wt1 ⟨memStartCell R W + (curIdx + 1) * (3 * (W + 1)), hkN0⟩ = WorkSym.one := by
    have := workTapeExtInv_read_mem hinv1 hW
      (Nat.mul_lt_mul_of_pos_right hcur (by omega)) hkN0
    rw [this]; unfold memCellSym; dsimp only
    simp only [hdivN0, hmodN0, dif_pos hcur]
    simp
  have htrN0 : compileWordInstr prog.length pc ins (7 * regColStride R + 12)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt1 ⟨memStartCell R W + (curIdx + 1) * (3 * (W + 1)), hkN0⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (7 * regColStride R + 13)⟩ := by
    rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl, hreadN0, if_pos rfl]
  have hstN0 := runVM_subStep prog hr dataBits M witBits wLen rN0 pc (7 * regColStride R + 12)
    dh wh (memStartCell R W + (curIdx + 1) * (3 * (W + 1))) wt1 hpc
    (by unfold wordStride regColStride; omega) ins hins hkN0
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (7 * regColStride R + 13)⟩
    htrN0.symm dh wh (memStartCell R W + ((curIdx + 1) * (3 * (W + 1)) + 1))
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hmN0)
  have huN0 : Function.update wt1 ⟨memStartCell R W + (curIdx + 1) * (3 * (W + 1)), hkN0⟩
      WorkSym.one = wt1 := by
    ext i; by_cases hi : i = ⟨memStartCell R W + (curIdx + 1) * (3 * (W + 1)), hkN0⟩
    · subst hi; rw [Function.update_self, hreadN0]
    · rw [Function.update_of_ne hi]
  rw [huN0] at hstN0
  have htrN1 : compileWordInstr prog.length pc ins (7 * regColStride R + 13)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt1 ⟨memStartCell R W + ((curIdx + 1) * (3 * (W + 1)) + 1), hkN1⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (2 * regColStride R + 3)⟩ := by
    rw [hsub _ (by omega) (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hstN1 := runVM_subStep prog hr dataBits M witBits wLen rN1 pc (7 * regColStride R + 13)
    dh wh (memStartCell R W + ((curIdx + 1) * (3 * (W + 1)) + 1)) wt1 hpc
    (by unfold wordStride regColStride; omega) ins hins hkN1
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
      pc * wordStride R + (2 * regColStride R + 3)⟩
    htrN1.symm dh wh (memStartCell R W + (curIdx + 1) * (3 * (W + 1)))
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hposN1)
  set wt' := Function.update wt1 ⟨memStartCell R W + ((curIdx + 1) * (3 * (W + 1)) + 1), hkN1⟩
    WorkSym.one
  have hinv' : WordTapeExtInv W regs mem none (fun j t => j = curIdx + 1 ∧ t = 0) wt' := by
    have := workTapeExtInv_update_mem_mark hinv1 hW (idx := curIdx + 1) (tok := 0) hcur
      (Nat.zero_lt_succ W) true hkN1
    apply workTapeExtInv_congr_mMark this
    intro j t _ _
    by_cases hjt : j = curIdx + 1 ∧ t = 0 <;> simp [hjt]
  refine ⟨wt', curIdx * (3 * (W + 1)) + 3 + W * 3 + 2, ?_, hinv', ?_⟩
  · have : curIdx * (3 * (W + 1)) + 3 + W * 3 + 2 = (curIdx + 1) * (3 * (W + 1)) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; ring
    omega
  · dsimp only at hst0 hst1 hst2 hstN0 hstN1
    rw [show 1 * 3 = 3 by rfl] at hst2
    rw [show W + 1 - 1 = W by omega] at htl
    rw [Nat.succ_eq_add_one] at hr0 hr1 hr2 hrN0 hrN1
    have hremEq : rN1 = rem - (curIdx * (3 * (W + 1)) + 3 + W * 3 + 2) := by
      clear hskip hsk htail htl hst0 hst1 hst2 hstN0 hstN1 htr0 htr1 htr2 htrN0 htrN1 huN0
      dsimp only [remN, remC] at hr0 hr1 hr2 hrN0 hrN1
      omega
    rw [hsk, hr0, hst0, hr1, hst1, hr2, hst2, htl, show r2 - W * 3 = remN from rfl,
      hrN0, hstN0, hrN1, hstN1, hremEq]

private lemma compileMemSeek_4C4 {R len pc : ℕ} (addr : Fin R) (startCopy : ℕ) :
    compileMemSeek (R := R) len pc (4 * regColStride R + 4) WorkSym.blank addr startCopy =
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (4 * regColStride R + 5)⟩ := by
  have hC : regColStride R = R + 2 := rfl
  unfold compileMemSeek; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl, if_pos rfl]

private lemma compileMemSeek_5C6 {R len pc : ℕ} (addr : Fin R) (startCopy : ℕ) :
    compileMemSeek (R := R) len pc (5 * regColStride R + 6) WorkSym.blank addr startCopy =
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (5 * regColStride R + 7)⟩ := by
  have hC : regColStride R = R + 2 := rfl
  unfold compileMemSeek; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]

private lemma compileMemSeek_2C3 {R len pc : ℕ} (addr : Fin R) (startCopy : ℕ) :
    compileMemSeek (R := R) len pc (2 * regColStride R + 3) WorkSym.blank addr startCopy =
      ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (2 * regColStride R + 4)⟩ := by
  have hC : regColStride R = R + 2 := rfl
  unfold compileMemSeek; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl, if_pos rfl]

private lemma runVM_memSeek_step {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr : Fin R) (startCopy : ℕ)
    (_hstart : startCopy = 8 * regColStride R + 16)
    (hsub : ∀ s < 8 * regColStride R + 16, ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileMemSeek (R := R) prog.length pc s wks addr startCopy)
    (mem : List ℕ) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (dh wh curIdx remL : ℕ) (regsL : Fin R → ℕ) (wtL : Fin (T + 1) → WorkSym)
    (hcur1 : curIdx + 1 < mem.length) (hne0 : regsL addr ≠ 0)
    (hinvL : WordTapeExtInv W regsL mem none (fun j t => j = curIdx ∧ t = 0) wtL)
    (hremL : 3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
      3 * usedTapeLen R W mem.length + 24 ≤ remL) :
    ∃ (wtAdv : Fin (T + 1) → WorkSym) (curSteps : ℕ),
      curSteps ≤ 3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
        3 * usedTapeLen R W mem.length + 24 ∧
      WordTapeExtInv W (Function.update regsL addr (regsL addr - 1)) mem none
        (fun j t => j = curIdx + 1 ∧ t = 0) wtAdv ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen remL
        ⟨pc * wordStride R + (2 * regColStride R + 4), dh, wh, 1, wtL⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (remL - curSteps)
        ⟨pc * wordStride R + (2 * regColStride R + 4), dh, wh, 1, wtAdv⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have h2C3 : 2 * regColStride R + 3 < wordStride R := by unfold wordStride regColStride; omega
  have h4C4 : 4 * regColStride R + 4 < wordStride R := by unfold wordStride regColStride; omega
  have h5C6 : 5 * regColStride R + 6 < wordStride R := by unfold wordStride regColStride; omega
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by
    have := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := 0) (Nat.zero_le W) (by omega)
    omega
  let stepUnit := 3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
    3 * usedTapeLen R W mem.length + 24
  have hSUval : stepUnit = 3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
      3 * usedTapeLen R W mem.length + 24 := rfl
  have h3W : (W + 1) * regColStride R ≤ 3 * (W + 1) * regColStride R :=
    Nat.mul_le_mul_right _ (by omega)
  have h3WC : (W + 1) * regColStride R + (W + 1) * regColStride R + (W + 1) * regColStride R =
      3 * (W + 1) * regColStride R := by ring
  obtain ⟨row0, hrow0, h1, h0⟩ := exists_lsb_of_ne_zero (hinvL.2.1 addr) hne0
  have haddrC : addr.val < regColStride R := by rw [hC]; have := addr.isLt; omega
  have hrow1C : row0 * regColStride R + regColStride R ≤ (W + 1) * regColStride R := by
    have := Nat.mul_le_mul_right (regColStride R) (by omega : row0 + 1 ≤ W + 1)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hposLe : 1 + row0 * regColStride R + addr.val < usedTapeLen R W mem.length := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := addr.val)
      (le_of_lt hrow0) (by omega)
    omega
  have hleMem : memStartCell R W + (curIdx + 1) * (3 * (W + 1)) ≤
      usedTapeLen R W mem.length := by
    have := Nat.mul_le_mul_right (3 * (W + 1)) (by omega : curIdx + 1 ≤ mem.length)
    omega
  have hcurLe : (curIdx + 1) * (3 * (W + 1)) ≤ 3 * (W + 1) * mem.length := by
    have : (curIdx + 1) * (3 * (W + 1)) ≤ mem.length * (3 * (W + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm mem.length _] at this; omega
  have hrowC : row0 * regColStride R ≤ (W + 1) * regColStride R :=
    Nat.mul_le_mul_right _ (by omega)
  have hscanRem : row0 * regColStride R ≤ remL := by omega
  have hscan := runVM_memSeek_scanRows prog hr dataBits M witBits wLen ins hpc hins addr
    startCopy (fun s hs1 hs2 => hsub s (by omega)) regsL mem
    (fun j t => j = curIdx ∧ t = 0) wtL hinvL hW hT 0 row0
    (by omega) (fun r' _ hr' => h0 r' (by omega)) dh wh remL hscanRem
  rw [show 1 + 0 * regColStride R = 1 by ring, Nat.zero_add] at hscan
  set remS := remL - row0 * regColStride R
  obtain ⟨rS0, hrS0⟩ := Nat.exists_eq_succ_of_ne_zero (by clear hscan; omega : remS ≠ 0)
  have hkS0 : 1 + row0 * regColStride R < T + 1 := by
    clear hscan
    have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := 0)
      (le_of_lt hrow0) (by omega)
    omega
  have hmS0 : 1 + row0 * regColStride R < T := by
    clear hscan
    have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := 1)
      (le_of_lt hrow0) (by omega)
    omega
  have hreadS0 : wtL ⟨1 + row0 * regColStride R, hkS0⟩ = WorkSym.one := by
    have := workTapeExtInv_read_reg hinvL hW (row := row0) (col := 0)
      (le_of_lt hrow0) (by omega) hkS0
    simpa [regBlockSym, hrow0] using this
  have htrS0 : compileWordInstr prog.length pc ins (2 * regColStride R + 4)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wtL ⟨1 + row0 * regColStride R, hkS0⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (2 * regColStride R + 5)⟩ := by
    rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl, hreadS0]
    simp
  have hstS0 := runVM_subStep prog hr dataBits M witBits wLen rS0 pc (2 * regColStride R + 4)
    dh wh (1 + row0 * regColStride R) wtL hpc (by unfold wordStride regColStride; omega)
    ins hins hkS0 ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (2 * regColStride R + 5)⟩
    htrS0.symm dh wh (1 + row0 * regColStride R + 1)
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hmS0)
  have huS0 : Function.update wtL ⟨1 + row0 * regColStride R, hkS0⟩ WorkSym.one = wtL := by
    ext i; by_cases hi : i = ⟨1 + row0 * regColStride R, hkS0⟩
    · subst hi; rw [Function.update_self, hreadS0]
    · rw [Function.update_of_ne hi]
  rw [huS0] at hstS0
  have hwalkA := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins addr.val
    (fun i => 2 * regColStride R + 5 + i)
    (fun i hi => by unfold wordStride regColStride at *; omega)
    (fun i hi ds ws wks => by
      rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show 2 * regColStride R + 5 + i - (2 * regColStride R + 4) = 1 + i by omega]
      have hneA : ¬ (1 + i = 1 + addr.val ∧ wks = WorkSym.one) := by
        intro ⟨h, _⟩; omega
      rw [if_neg hneA, if_pos (by omega), Nat.add_assoc])
    dh wh (1 + row0 * regColStride R + 1) rS0
    (by
      clear hscan hstS0
      have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := 1 + addr.val)
        (le_of_lt hrow0) (by omega)
      omega)
    (by
      clear hscan hstS0
      have : addr.val < regColStride R := by rw [hC]; have := addr.isLt; omega
      have : (row0 + 1) * regColStride R ≤ (W + 1) * regColStride R :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega)
    wtL
  rw [Nat.add_zero] at hwalkA
  set remHit := rS0 - addr.val
  obtain ⟨rHit, hrHit⟩ := Nat.exists_eq_succ_of_ne_zero (by
    clear hscan hstS0 hwalkA
    have : addr.val < regColStride R := by rw [hC]; have := addr.isLt; omega
    have : (row0 + 1) * regColStride R ≤ (W + 1) * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega : remHit ≠ 0)
  have hkHit : 1 + row0 * regColStride R + (1 + addr.val) < T + 1 := by
    clear hscan hstS0 hwalkA
    have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := 1 + addr.val)
      (le_of_lt hrow0) (by omega)
    omega
  have hposHit : 0 < 1 + row0 * regColStride R + (1 + addr.val) := by omega
  have hreadHit : wtL ⟨1 + row0 * regColStride R + (1 + addr.val), hkHit⟩ = WorkSym.one := by
    have := workTapeExtInv_read_reg hinvL hW (row := row0) (col := 1 + addr.val)
      (le_of_lt hrow0) (by omega) hkHit
    simpa [regBlockSym, show 1 + addr.val ≠ 0 by omega, show 1 + addr.val ≤ R by omega,
      hrow0, boolToWorkSym, h1] using this
  have htrHit : compileWordInstr prog.length pc ins (2 * regColStride R + 5 + addr.val)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wtL ⟨1 + row0 * regColStride R + (1 + addr.val), hkHit⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (4 * regColStride R + 4)⟩ := by
    rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega), hreadHit]
    rw [show 2 * regColStride R + 5 + addr.val - (2 * regColStride R + 4) =
      1 + addr.val by omega, if_pos ⟨rfl, rfl⟩]
  have hstHit := runVM_subStep prog hr dataBits M witBits wLen rHit pc
    (2 * regColStride R + 5 + addr.val) dh wh (1 + row0 * regColStride R + (1 + addr.val)) wtL
    hpc (by unfold wordStride regColStride; omega) ins hins hkHit
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
      pc * wordStride R + (4 * regColStride R + 4)⟩
    htrHit.symm dh wh (1 + row0 * regColStride R + addr.val)
    (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_left hposHit]; congr 1; omega)
  have huHit : Function.update wtL ⟨1 + row0 * regColStride R + (1 + addr.val), hkHit⟩
      WorkSym.one = wtL := by
    ext i; by_cases hi : i = ⟨1 + row0 * regColStride R + (1 + addr.val), hkHit⟩
    · subst hi; rw [Function.update_self, hreadHit]
    · rw [Function.update_of_ne hi]
  rw [huHit] at hstHit
  have hret1 := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
    (sub := 4 * regColStride R + 4) hpc
    (by unfold wordStride regColStride; omega) ins hins regsL mem none
    (fun j t => j = curIdx ∧ t = 0) wtL hinvL
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (4 * regColStride R + 5)⟩
    (fun ds ws wks => by
      rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos rfl]
      split_ifs with hw
      · subst hw; rfl
      · rfl)
    dh wh (1 + row0 * regColStride R + addr.val) rHit
    (by
      clear hscan hstS0 hwalkA hstHit
      have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := addr.val)
        (le_of_lt hrow0) (by omega)
      omega)
    (by
      clear hscan hstS0 hwalkA hstHit
      have hposLe : 1 + row0 * regColStride R + addr.val < usedTapeLen R W mem.length := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := addr.val)
          (le_of_lt hrow0) (by omega)
        omega
      have haddrC : addr.val < regColStride R := by rw [hC]; have := addr.isLt; omega
      have hrow1C : (row0 + 1) * regColStride R ≤ (W + 1) * regColStride R :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hrow1C
      omega)
  set remR1 := rHit - (1 + row0 * regColStride R + addr.val)
  obtain ⟨rR1, hrR1⟩ := Nat.exists_eq_succ_of_ne_zero (by
    clear hscan hstS0 hwalkA hstHit hret1
    have hposLe : 1 + row0 * regColStride R + addr.val < usedTapeLen R W mem.length := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row0) (col := addr.val)
        (le_of_lt hrow0) (by omega)
      omega
    have haddrC : addr.val < regColStride R := by rw [hC]; have := addr.isLt; omega
    have hrow1C : (row0 + 1) * regColStride R ≤ (W + 1) * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hrow1C
    omega : remR1 ≠ 0)
  have htrR1 : compileWordInstr prog.length pc ins (4 * regColStride R + 4)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wtL ⟨0, hk0⟩) =
      ⟨wtL ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (4 * regColStride R + 5)⟩ := by
    rw [hsub _ (by omega), workTapeExtInv_read_zero hinvL, compileMemSeek_4C4]
  have hstR1 := runVM_subStep prog hr dataBits M witBits wLen rR1 pc (4 * regColStride R + 4)
    dh wh 0 wtL hpc h4C4 ins hins hk0
    ⟨wtL ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (4 * regColStride R + 5)⟩
    htrR1.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have huR1 : Function.update wtL ⟨0, hk0⟩ (wtL ⟨0, hk0⟩) = wtL :=
    Function.update_eq_self _ wtL
  rw [huR1] at hstR1
  have hincBound : (row0 + 1) * regColStride R ≤ rR1 := by
    clear hscan hstS0 hwalkA hstHit hret1 hstR1
    dsimp only [remR1, remHit, remS] at hrS0 hrHit hrR1
    rw [Nat.succ_eq_add_one] at hrS0 hrHit hrR1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hinc := runVM_memSeek_incRows prog hr dataBits M witBits wLen ins hpc hins addr
    startCopy (fun s hs1 hs2 => hsub s (by omega)) regsL mem _ wtL hinvL hW hT row0 hrow0
    h0 h1 dh wh rR1 hincBound
  rcases hinc with ⟨wtInc, incSteps, hincLe, hinvInc, heqInc⟩
  have hincC : incSteps ≤ (W + 1) * regColStride R := by
    rw [Nat.add_mul, Nat.one_mul] at hincLe
    exact le_trans hincLe hrow1C
  set remI := rR1 - incSteps
  have hret2 := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
    (sub := 5 * regColStride R + 6) hpc
    (by unfold wordStride regColStride; omega) ins hins
    (Function.update regsL addr (regsL addr - 1))
    mem none (fun j t => j = curIdx ∧ t = 0) wtInc hinvInc
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (5 * regColStride R + 7)⟩
    (fun ds ws wks => by
      rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      split_ifs with hw
      · subst hw; rfl
      · rfl)
    dh wh (1 + row0 * regColStride R + addr.val) remI hposLe
    (by
      clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc
      dsimp only [remI, remR1, remHit, remS] at hrS0 hrHit hrR1 ⊢
      rw [Nat.succ_eq_add_one] at hrS0 hrHit hrR1
      omega)
  set remR2 := remI - (1 + row0 * regColStride R + addr.val)
  obtain ⟨rR2, hrR2⟩ := Nat.exists_eq_succ_of_ne_zero (by
    clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2
    dsimp only [remR2, remI, remR1, remHit, remS] at hrS0 hrHit hrR1 ⊢
    rw [Nat.succ_eq_add_one] at hrS0 hrHit hrR1
    omega : remR2 ≠ 0)
  have hrS0_add : remL = row0 * regColStride R + rS0 + 1 := by
    clear hscan; dsimp only [remS] at hrS0; rw [Nat.succ_eq_add_one] at hrS0; omega
  have hrHit_add : rS0 = addr.val + rHit + 1 := by
    clear hscan hstS0 hwalkA; dsimp only [remHit] at hrHit; rw [Nat.succ_eq_add_one] at hrHit; omega
  have hrR1_add : rHit = (1 + row0 * regColStride R + addr.val) + rR1 + 1 := by
    clear hscan hstS0 hwalkA hstHit hret1; dsimp only [remR1] at hrR1
    rw [Nat.succ_eq_add_one] at hrR1; omega
  have hrR2_add : rR1 = incSteps + (1 + row0 * regColStride R + addr.val) + rR2 + 1 := by
    clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2; dsimp only [remI, remR2] at hrR2
    rw [Nat.succ_eq_add_one] at hrR2; omega
  have h2WC_eq : 2 * (W + 1) * regColStride R =
      (W + 1) * regColStride R + (W + 1) * regColStride R := by ring
  have hW1C : W * regColStride R + regColStride R = (W + 1) * regColStride R := by
    rw [Nat.add_mul, Nat.one_mul]
  have h3used_eq : 3 * usedTapeLen R W mem.length =
      3 * memStartCell R W + 3 * (mem.length * (3 * (W + 1))) := by
    rw [hU]; ring
  have hcomm_mem : (3 * (W + 1)) * mem.length = mem.length * (3 * (W + 1)) := Nat.mul_comm _ _
  have hrR2_ge : 2 * (W + 1) * regColStride R +
      2 * (mem.length * (3 * (W + 1))) + 20 ≤ rR2 := by
    clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2
    have hms : memStartCell R W = 1 + (W + 1) * regColStride R := rfl
    have h3pos : row0 * regColStride R + addr.val + (1 + row0 * regColStride R + addr.val) +
        (1 + row0 * regColStride R + addr.val) ≤ 3 * memStartCell R W := by omega
    have h3C : incSteps + 2 * (W + 1) * regColStride R ≤ 3 * (W + 1) * regColStride R := by
      have h1 : 3 * (W + 1) * regColStride R =
          (W + 1) * regColStride R + 2 * (W + 1) * regColStride R := by ring
      omega
    have h3M : 3 * (W + 1) * mem.length = mem.length * (3 * (W + 1)) := by ring
    omega
  have htrR2 : compileWordInstr prog.length pc ins (5 * regColStride R + 6)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wtInc ⟨0, hk0⟩) =
      ⟨wtInc ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (5 * regColStride R + 7)⟩ := by
    rw [hsub _ (by omega), workTapeExtInv_read_zero hinvInc, compileMemSeek_5C6]
  have hstR2 := runVM_subStep prog hr dataBits M witBits wLen rR2 pc (5 * regColStride R + 6)
    dh wh 0 wtInc hpc h5C6 ins hins hk0
    ⟨wtInc ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (5 * regColStride R + 7)⟩
    htrR2.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have huR2 : Function.update wtInc ⟨0, hk0⟩ (wtInc ⟨0, hk0⟩) = wtInc :=
    Function.update_eq_self _ wtInc
  rw [huR2] at hstR2
  have hwalkM2 := runVM_subWalkToMem prog hr dataBits M witBits wLen
    (base := 5 * regColStride R + 7) (nextSub := 7 * regColStride R + 7) hpc
    (by unfold wordStride regColStride; omega) (by unfold wordStride regColStride; omega)
    ins hins (Function.update regsL addr (regsL addr - 1)) mem none
    (fun j t => j = curIdx ∧ t = 0) wtInc hinvInc hW hT
    (fun s hs1 hs2 ds ws wks => by
      rw [hsub s (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)])
    dh wh 0 rR2 (Nat.zero_le W) (by
      clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2 hstR2
      rw [Nat.sub_zero, hW1C]
      omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hwalkM2
  set remM2 := rR2 - (W + 1) * regColStride R
  have hcurMul : (curIdx + 1) * (3 * (W + 1)) < mem.length * (3 * (W + 1)) :=
    Nat.mul_lt_mul_of_pos_right hcur1 (by omega)
  have h2mul_eq : 2 * (mem.length * (3 * (W + 1))) =
      mem.length * (3 * (W + 1)) + mem.length * (3 * (W + 1)) := by ring
  have hadvBound : (curIdx + 1) * (3 * (W + 1)) + 2 ≤ remM2 := by
    clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2 hstR2 hwalkM2 hrS0 hrHit hrR1 hrR2
      hrS0_add hrHit_add hrR1_add hrR2_add
    dsimp only [remM2]
    omega
  have hadv := runVM_memSeek_advance prog hr dataBits M witBits wLen ins hpc hins addr
    startCopy (fun s hs1 hs2 => hsub s (by omega))
    (Function.update regsL addr (regsL addr - 1)) mem wtInc curIdx hcur1 hinvInc hW hT
    dh wh remM2 hadvBound
  rcases hadv with ⟨wtAdv, advSteps, hadvLe, hinvAdv, heqAdv⟩
  set remAdv := remM2 - advSteps
  have hret3 := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
    (sub := 2 * regColStride R + 3) hpc
    (by unfold wordStride regColStride; omega) ins hins
    (Function.update regsL addr (regsL addr - 1)) mem none
    (fun j t => j = curIdx + 1 ∧ t = 0) wtAdv hinvAdv
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (2 * regColStride R + 4)⟩
    (fun ds ws wks => by
      rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos rfl]
      split_ifs with hw
      · subst hw; rfl
      · rfl)
    dh wh (memStartCell R W + (curIdx + 1) * (3 * (W + 1))) remAdv
    (by
      clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2 hstR2 hwalkM2 heqAdv
      rw [hU]; omega)
    (by
      clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2 hstR2 hwalkM2 heqAdv
        hrS0 hrHit hrR1 hrR2 hrS0_add hrHit_add hrR1_add hrR2_add
      dsimp only [remAdv, remM2]
      have hms : memStartCell R W = 1 + (W + 1) * regColStride R := rfl
      omega)
  set remR3 := remAdv - (memStartCell R W + (curIdx + 1) * (3 * (W + 1)))
  have hremR3_ne : remR3 ≠ 0 := by
    clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2 hstR2 hwalkM2 heqAdv hret3
      hrS0 hrHit hrR1 hrR2 hrS0_add hrHit_add hrR1_add hrR2_add
    dsimp only [remR3, remAdv, remM2]
    have hms : memStartCell R W = 1 + (W + 1) * regColStride R := rfl
    omega
  rcases Nat.exists_eq_succ_of_ne_zero hremR3_ne with ⟨rR3, hrR3⟩
  have htrR3 : compileWordInstr prog.length pc ins (2 * regColStride R + 3)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wtAdv ⟨0, hk0⟩) =
      ⟨wtAdv ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (2 * regColStride R + 4)⟩ := by
    rw [hsub _ (by omega), workTapeExtInv_read_zero hinvAdv, compileMemSeek_2C3]
  have hstR3 := runVM_subStep prog hr dataBits M witBits wLen rR3 pc (2 * regColStride R + 3)
    dh wh 0 wtAdv hpc h2C3 ins hins hk0
    ⟨wtAdv ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (2 * regColStride R + 4)⟩
    htrR3.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have huR3 : Function.update wtAdv ⟨0, hk0⟩ (wtAdv ⟨0, hk0⟩) = wtAdv :=
    Function.update_eq_self _ wtAdv
  rw [huR3] at hstR3
  have htotIter : row0 * regColStride R + 1 + addr.val + 1 +
      (1 + row0 * regColStride R + addr.val) + 1 + incSteps +
      (1 + row0 * regColStride R + addr.val) + 1 + (W + 1) * regColStride R + advSteps +
      (memStartCell R W + (curIdx + 1) * (3 * (W + 1))) + 1 ≤ stepUnit := by
    clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2 hstR2 hwalkM2 heqAdv hret3 hstR3
    rw [Nat.add_mul, Nat.one_mul] at hincLe
    omega
  let curSteps := row0 * regColStride R + 1 + addr.val + 1 +
    (1 + row0 * regColStride R + addr.val) + 1 + incSteps +
    (1 + row0 * regColStride R + addr.val) + 1 + (W + 1) * regColStride R + advSteps +
    (memStartCell R W + (curIdx + 1) * (3 * (W + 1))) + 1
  refine ⟨wtAdv, curSteps, ?_, hinvAdv, ?_⟩
  · dsimp only [curSteps]; exact htotIter
  · dsimp only at hstS0 hstHit hstR1 hstR2 hstR3
    rw [Nat.succ_eq_add_one] at hrS0 hrHit hrR1 hrR2 hrR3
    have hremEq : rR3 = remL - curSteps := by
      clear hscan hstS0 hwalkA hstHit hret1 hstR1 heqInc hret2 hstR2 hwalkM2 heqAdv hret3 hstR3
        hrS0 hrHit hrR1 hrR2
      dsimp only [curSteps, remR3, remAdv, remM2] at hrR3 ⊢
      omega
    rw [hscan, hrS0, hstS0, hwalkA, Nat.add_assoc (1 + row0 * regColStride R) 1 addr.val]
    erw [hrHit]
    rw [hstHit, hret1]
    erw [hrR1]
    rw [hstR1, heqInc, hret2]
    erw [hrR2]
    rw [hstR2, hwalkM2, show rR2 - (W * regColStride R + regColStride R) = remM2 from by
        dsimp only [remM2]; rw [Nat.add_mul, Nat.one_mul],
      heqAdv, hret3]
    erw [hrR3]
    rw [hstR3, hremEq]

private lemma runVM_memSeek_loop {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr : Fin R) (startCopy : ℕ)
    (hstart : startCopy = 8 * regColStride R + 16)
    (hsub : ∀ s < 8 * regColStride R + 16, ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileMemSeek (R := R) prog.length pc s wks addr startCopy)
    (regs : Fin R → ℕ) (mem : List ℕ) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (idx : ℕ) (hidx : idx < mem.length) (dh wh : ℕ) :
    ∀ (remIdx curIdx remL : ℕ) (regsL : Fin R → ℕ) (wtL : Fin (T + 1) → WorkSym),
      curIdx + remIdx = idx → regsL addr = remIdx →
      (∀ r', r' ≠ addr → regsL r' = regs r') →
      WordTapeExtInv W regsL mem none (fun j t => j = curIdx ∧ t = 0) wtL →
      remIdx * (3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
        3 * usedTapeLen R W mem.length + 24) + (W * regColStride R + 1) ≤ remL →
      ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
        steps ≤ remIdx * (3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
          3 * usedTapeLen R W mem.length + 24) + (W * regColStride R + 1) ∧
        WordTapeExtInv W (Function.update regs addr 0) mem none
          (fun j t => j = idx ∧ t = 0) wt' ∧
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen remL
          ⟨pc * wordStride R + (2 * regColStride R + 4), dh, wh, 1, wtL⟩ =
        runVM (r := r) (T := T)
          (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
            (compileWordTrans prog)))
          (prog.length * wordStride R) dataBits M witBits wLen (remL - steps)
          ⟨pc * wordStride R + startCopy, dh, wh, 1 + W * regColStride R - 1, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  intro remIdx
  induction remIdx with
  | zero =>
    intro curIdx remL regsL wtL hsum hreg hne hinvL hremL
    have hcurEq : curIdx = idx := by omega
    subst hcurEq
    have hregs0 : regsL = Function.update regs addr 0 := by
      ext r'; by_cases hr' : r' = addr
      · subst hr'; simp [hreg]
      · rw [Function.update_of_ne hr', hne r' hr']
    have hscan := runVM_memSeek_scanRows prog hr dataBits M witBits wLen ins hpc hins addr
      startCopy (fun s hs1 hs2 => hsub s (by omega)) regsL mem _ wtL hinvL hW hT 0 W
      (by omega) (fun r' _ _ => by simp [hreg]) dh wh remL (by omega)
    obtain ⟨rZ, hrZ⟩ := Nat.exists_eq_succ_of_ne_zero (by
      clear hscan; omega : remL - W * regColStride R ≠ 0)
    have hkW : 1 + W * regColStride R < T + 1 := by
      clear hscan
      have := regCell_lt_memStart (R := R) (W := W) (row := W) (col := 0) (le_refl W) (by omega)
      omega
    have hposW : 0 < 1 + W * regColStride R := Nat.add_pos_left Nat.zero_lt_one _
    have hreadW : wtL ⟨1 + W * regColStride R, hkW⟩ = WorkSym.zero := by
      have := workTapeExtInv_read_reg hinvL hW (row := W) (col := 0) (le_refl W) (by omega) hkW
      simpa [regBlockSym] using this
    have htrZ : compileWordInstr prog.length pc ins (2 * regColStride R + 4)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wtL ⟨1 + W * regColStride R, hkW⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + startCopy⟩ := by
      rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl, hreadW, if_pos rfl]
    have hstZ := runVM_subStep prog hr dataBits M witBits wLen rZ pc (2 * regColStride R + 4)
      dh wh (1 + W * regColStride R) wtL hpc (by unfold wordStride regColStride; omega) ins hins
      hkW ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + startCopy⟩
      htrZ.symm dh wh (1 + W * regColStride R - 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hposW)
    have huZ : Function.update wtL ⟨1 + W * regColStride R, hkW⟩ WorkSym.zero = wtL := by
      ext i; by_cases hi : i = ⟨1 + W * regColStride R, hkW⟩
      · subst hi; rw [Function.update_self, hreadW]
      · rw [Function.update_of_ne hi]
    rw [huZ] at hstZ
    refine ⟨wtL, W * regColStride R + 1, by clear hscan hstZ; omega, hregs0 ▸ hinvL, ?_⟩
    rw [show 1 + 0 * regColStride R = 1 by ring, Nat.zero_add] at hscan
    dsimp only at hstZ
    rw [Nat.succ_eq_add_one] at hrZ
    have hrZ' : rZ = remL - (W * regColStride R + 1) := by
      clear hscan htrZ hstZ huZ
      omega
    rw [hscan, hrZ, hstZ, hrZ']
  | succ rem' ih =>
    intro curIdx remL regsL wtL hsum hreg hne hinvL hremL
    rw [Nat.add_mul, Nat.one_mul] at hremL
    have hstep := runVM_memSeek_step prog hr dataBits M witBits wLen ins hpc hins addr startCopy
      hstart hsub mem hW hT dh wh curIdx remL regsL wtL (by omega) (by omega) hinvL (by omega)
    rcases hstep with ⟨wtAdv, curSteps, hcurLe, hinvAdv, heqStep⟩
    have hih := ih (curIdx + 1) (remL - curSteps) (Function.update regsL addr (regsL addr - 1))
      wtAdv (by omega) (by simp [hreg])
      (fun r' hr' => by simp [Function.update_of_ne hr', hne r' hr'])
      hinvAdv (by clear heqStep; omega)
    rcases hih with ⟨wt', subSteps, hsubLe, hinv', heqIh⟩
    refine ⟨wt', curSteps + subSteps, ?_, hinv', ?_⟩
    · clear heqStep heqIh
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [heqStep, heqIh, Nat.sub_sub]

theorem runVM_memSeek {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (ins : WordInstr R) (hpc : pc < prog.length) (hins : prog[pc]? = some ins)
    (addr : Fin R) (startCopy : ℕ)
    (hstart : startCopy = 8 * regColStride R + 16)
    (hsub : ∀ s < 8 * regColStride R + 16, ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        compileMemSeek (R := R) prog.length pc s wks addr startCopy)
    (regs : Fin R → ℕ) (mem : List ℕ) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeInv W regs mem wt) (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hidx : regs addr < mem.length)
    (dh wh rem : ℕ)
    (hrem : (regs addr + 1) * (3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
      3 * usedTapeLen R W mem.length + 24) ≤ rem) :
    let idx := regs addr
    ∃ (wt' : Fin (T + 1) → WorkSym) (steps : ℕ),
      steps ≤ (idx + 1) * (3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
        3 * usedTapeLen R W mem.length + 24) ∧
      WordTapeExtInv W (Function.update regs addr 0) mem none
        (fun j t => j = idx ∧ t = 0) wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + startCopy, dh, wh, 1 + W * regColStride R - 1, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have h2C3 : 2 * regColStride R + 3 < wordStride R := by unfold wordStride regColStride; omega
  have h4C4 : 4 * regColStride R + 4 < wordStride R := by unfold wordStride regColStride; omega
  have h5C6 : 5 * regColStride R + 6 < wordStride R := by unfold wordStride regColStride; omega
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hmU := memStartCell_le_usedTapeLen R W mem.length hW
  have hk0 : 0 < T + 1 := Nat.zero_lt_succ T
  have hm0 : 0 < T := by
    have := regCell_lt_memStart (R := R) (W := W) (row := 0) (col := 0) (Nat.zero_le W) (by omega)
    omega
  set idx := regs addr
  have hboundInit : 1 + (W + 1) * regColStride R + 2 + memStartCell R W + 1 ≤
      3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
        3 * usedTapeLen R W mem.length + 24 := by
    have : memStartCell R W ≤ usedTapeLen R W mem.length := hmU
    have : (W + 1) * regColStride R ≤ 3 * (W + 1) * regColStride R :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hboundMul : 3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
      3 * usedTapeLen R W mem.length + 24 ≤ rem := by
    have h1 := Nat.mul_le_mul_right (3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
      3 * usedTapeLen R W mem.length + 24) (by omega : 1 ≤ idx + 1)
    rw [Nat.one_mul] at h1
    exact le_trans h1 hrem
  obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hsLt0 : 0 < wordStride R := by unfold wordStride; omega
  have htr0 : compileWordInstr prog.length pc ins 0
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wt ⟨0, hk0⟩) =
      ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩ := by
    rw [hsub 0 (by omega)]; unfold compileMemSeek; simp
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen r0 pc 0 dh wh 0 wt hpc hsLt0 ins hins
    hk0 ⟨wt ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + 1⟩
    htr0.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have hu0 : Function.update wt ⟨0, hk0⟩ (wt ⟨0, hk0⟩) = wt := Function.update_eq_self _ wt
  rw [hu0] at hst0
  have hWC : W * regColStride R + regColStride R = (W + 1) * regColStride R := by ring
  have hwalkM := runVM_subWalkToMem prog hr dataBits M witBits wLen
    (base := 1) (nextSub := 2 * regColStride R + 1) hpc
    (by unfold wordStride regColStride; omega) (by unfold wordStride regColStride; omega)
    ins hins regs mem none (fun _ _ => false) wt hinv hW hT
    (fun s hs1 hs2 ds ws wks => by
      rw [hsub s (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_pos (by omega)])
    dh wh 0 r0 (Nat.zero_le W) (by
      rw [Nat.sub_zero]
      rw [Nat.succ_eq_add_one] at hr0
      omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hwalkM
  rw [hWC] at hwalkM
  set rem1 := r0 - (W + 1) * regColStride R
  obtain ⟨r1, hr1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 ≠ 0)
  obtain ⟨r2, hr2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 ≠ 0)
  have hkM0 : memStartCell R W < T + 1 := by omega
  have hmM0 : memStartCell R W < T := by
    have : 0 < mem.length * (3 * (W + 1)) := by nlinarith
    omega
  have hkM1 : memStartCell R W + 1 < T + 1 := by
    have : 0 < mem.length * (3 * (W + 1)) := by nlinarith
    omega
  have hposM1 : 0 < memStartCell R W + 1 := by omega
  have hreadM0 : wt ⟨memStartCell R W, hkM0⟩ = WorkSym.one := by
    have := workTapeExtInv_read_mem hinv hW (off := 0) (by nlinarith) (by simpa using hkM0)
    simp only [Nat.add_zero] at this
    rw [this]; unfold memCellSym; dsimp only
    simp only [Nat.zero_div, Nat.zero_mod, dif_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx)]
    simp
  have htrM0 : compileWordInstr prog.length pc ins (2 * regColStride R + 1)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W, hkM0⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (2 * regColStride R + 2)⟩ := by
    rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl, hreadM0, if_pos rfl]
  have hstM0 := runVM_subStep prog hr dataBits M witBits wLen r1 pc (2 * regColStride R + 1)
    dh wh (memStartCell R W) wt hpc (by unfold wordStride regColStride; omega) ins hins hkM0
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (2 * regColStride R + 2)⟩
    htrM0.symm dh wh (memStartCell R W + 1) (stepHead_stay _ _) (stepHead_stay _ _)
    (stepHead_right hmM0)
  have huM0 : Function.update wt ⟨memStartCell R W, hkM0⟩ WorkSym.one = wt := by
    ext i; by_cases hi : i = ⟨memStartCell R W, hkM0⟩
    · subst hi; rw [Function.update_self, hreadM0]
    · rw [Function.update_of_ne hi]
  rw [huM0] at hstM0
  have htrM1 : compileWordInstr prog.length pc ins (2 * regColStride R + 2)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + 1, hkM1⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + (2 * regColStride R + 3)⟩ := by
    rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hstM1 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (2 * regColStride R + 2)
    dh wh (memStartCell R W + 1) wt hpc (by unfold wordStride regColStride; omega) ins hins hkM1
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
      pc * wordStride R + (2 * regColStride R + 3)⟩
    htrM1.symm dh wh (memStartCell R W) (stepHead_stay _ _) (stepHead_stay _ _)
    (stepHead_left hposM1)
  set wtM := Function.update wt ⟨memStartCell R W + 1, hkM1⟩ WorkSym.one
  have hinvM : WordTapeExtInv W regs mem none (fun j t => j = 0 ∧ t = 0) wtM := by
    have hthis : WordTapeExtInv W regs mem none (fun j t => if j = 0 ∧ t = 0 then true else false)
        wtM := by
      simpa [boolToWorkSym] using workTapeExtInv_update_mem_mark hinv hW (idx := 0) (tok := 0)
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx) (Nat.zero_lt_succ W) true (by simpa using hkM1)
    apply workTapeExtInv_congr_mMark hthis
    intro j t _ _
    by_cases hjt : j = 0 ∧ t = 0 <;> simp [hjt]
  have h3W0 : (W + 1) * regColStride R ≤ 3 * (W + 1) * regColStride R :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_eq_add_one] at hr0 hr1 hr2
  have hMemPos : 0 < mem.length * (3 * (W + 1)) := Nat.mul_pos (by omega) (by omega)
  have hwalkRet0 := runVM_walkLeft_to_blank prog hr dataBits M witBits wLen
    (sub := 2 * regColStride R + 3) hpc
    (by unfold wordStride regColStride; omega) ins hins regs mem none
    (fun j t => j = 0 ∧ t = 0) wtM hinvM
    ⟨WorkSym.blank, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (2 * regColStride R + 4)⟩
    (fun ds ws wks => by
      rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      split_ifs with hw
      · subst hw; rfl
      · rfl)
    dh wh (memStartCell R W) r2 (by omega) (by omega)
  set remR0 := r2 - memStartCell R W
  obtain ⟨rR0, hrR0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remR0 ≠ 0)
  have htrR0 : compileWordInstr prog.length pc ins (2 * regColStride R + 3)
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh) (wtM ⟨0, hk0⟩) =
      ⟨wtM ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (2 * regColStride R + 4)⟩ := by
    rw [hsub _ (by omega)]; unfold compileMemSeek; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos rfl, workTapeExtInv_read_zero hinvM, if_pos rfl]
  have hstR0 := runVM_subStep prog hr dataBits M witBits wLen rR0 pc (2 * regColStride R + 3)
    dh wh 0 wtM hpc (by unfold wordStride regColStride; omega) ins hins hk0
    ⟨wtM ⟨0, hk0⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (2 * regColStride R + 4)⟩
    htrR0.symm dh wh 1 (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
  have huR0 : Function.update wtM ⟨0, hk0⟩ (wtM ⟨0, hk0⟩) = wtM := Function.update_eq_self _ wtM
  rw [huR0] at hstR0
  let stepUnit := 3 * (W + 1) * regColStride R + 3 * (W + 1) * mem.length +
    3 * usedTapeLen R W mem.length + 24
  have hremSU : (idx + 1) * stepUnit ≤ rem := hrem
  have hmulSU : (idx + 1) * stepUnit = idx * stepUnit + stepUnit := by ring
  have hstepUnitGe : 1 + (W + 1) * regColStride R + 2 + memStartCell R W + 1 +
      (W * regColStride R + 1) ≤ stepUnit := by
    clear hst0 hwalkM hstM0 hstM1 hwalkRet0 hstR0
    have h2W : (W + 1) * regColStride R + W * regColStride R ≤
        3 * (W + 1) * regColStride R := by
      have := Nat.mul_le_mul_right (regColStride R) (by omega : W + 1 + W ≤ 3 * (W + 1))
      rw [Nat.add_mul] at this
      exact this
    have hmU : memStartCell R W ≤ usedTapeLen R W mem.length :=
      memStartCell_le_usedTapeLen R W mem.length hW
    dsimp only [stepUnit]; omega
  have hrR0_ge : idx * stepUnit + (W * regColStride R + 1) ≤ rR0 := by
    clear hst0 hwalkM hstM0 hstM1 hwalkRet0 hstR0
    dsimp only [remR0, rem1] at hr0 hr1 hr2 hrR0
    rw [Nat.succ_eq_add_one] at hrR0
    omega
  have hloopRun := runVM_memSeek_loop prog hr dataBits M witBits wLen ins hpc hins addr
    startCopy hstart hsub regs mem hW hT idx hidx dh wh
    idx 0 rR0 regs wtM (Nat.zero_add idx) rfl (fun _ _ => rfl) hinvM
    (by simpa only [stepUnit] using hrR0_ge)
  rcases hloopRun with ⟨wt', loopSteps, hloopLe, hinv', heqLoop⟩
  let initSteps := 1 + (W + 1) * regColStride R + 1 + 1 + memStartCell R W + 1
  refine ⟨wt', initSteps + loopSteps, ?_, hinv', ?_⟩
  · clear hst0 hwalkM hstM0 hstM1 hwalkRet0 hstR0 heqLoop
    have hloopLe' : loopSteps ≤ idx * stepUnit + (W * regColStride R + 1) := hloopLe
    clear hloopLe
    change initSteps + loopSteps ≤ (idx + 1) * stepUnit
    dsimp only [initSteps]
    omega
  · dsimp only at hst0 hstM0 hstM1 hstR0
    rw [Nat.add_zero] at hst0
    rw [Nat.succ_eq_add_one] at hrR0
    have hremEq : rR0 - loopSteps = r0 + 1 - (initSteps + loopSteps) := by
      clear hst0 hwalkM hstM0 hstM1 hwalkRet0 hstR0 heqLoop htr0 htrM0 htrM1 htrR0 hu0 huM0 huR0
      dsimp only [initSteps, remR0, rem1] at hr0 hr1 hr2 hrR0 ⊢
      omega
    have hst0' : runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (r0 + 1)
        ⟨pc * wordStride R, dh, wh, 0, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen r0
        ⟨pc * wordStride R + 1, dh, wh, 1, wt⟩ := hst0
    rw [hr0, hst0', hwalkM, hr1, hstM0, hr2, hstM1]
    change runVM (r := r) (T := T) _ _ _ _ _ _ r2
        ⟨pc * wordStride R + (2 * regColStride R + 3), dh, wh, memStartCell R W, wtM⟩ = _
    erw [hwalkRet0]
    rw [hrR0, hstR0, heqLoop, hremEq]

end Superlinear.ComputationBridge.WordRAM


