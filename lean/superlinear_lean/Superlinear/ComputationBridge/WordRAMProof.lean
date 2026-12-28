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

public import Superlinear.ComputationBridge.WordRAM

/-!
# Soundness of `WordRAM` Compilation to `Superlinear.runVM`

Proves cell-level invariant preservation (`WordTapeExtInv`), sub-automaton lemmas
(`subWalkToMem`, `subAdvMark`, `subMemAccess`, `subMemUnmark`), instruction-level simulation
lemmas, and the top-level exact simulation theorem `execWordExact_to_runVM`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.WordRAM

open Superlinear Superlinear.ComputationBridge

/-! ## 1. Arithmetic, `blendBits`, and `stepHead` Helpers -/

/-- Step bound on one `WordInstr R` instruction in `runVM` steps. -/
def wordInstrMaxSteps (R maxW maxMem M wLen : ℕ) : ℕ :=
  let U := usedTapeLen R maxW maxMem
  (maxMem + 2) * (6 * regColStride R + 3 * (maxW + 1) * (maxMem + 1) + 2 * U + 32) +
    M + wLen + (maxW + 4) * U + 64

/-- Blend low `r` bits of `lo` with bits `≥ r` of `hi`. -/
def blendBits (r lo hi : ℕ) : ℕ :=
  (lo % 2 ^ r) ||| ((hi / 2 ^ r) <<< r)

lemma blendBits_zero (lo hi : ℕ) : blendBits 0 lo hi = hi := by
  unfold blendBits
  rw [Nat.pow_zero, Nat.mod_one, Nat.div_one, Nat.shiftLeft_zero, Nat.zero_or]

lemma blendBits_testBit (r lo hi b : ℕ) :
    (blendBits r lo hi).testBit b = if b < r then lo.testBit b else hi.testBit b := by
  unfold blendBits
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : b < r
  · have hge : ¬ (r ≤ b) := by omega
    simp [h, hge]
  · have hge : r ≤ b := by omega
    have hsub : r + (b - r) = b := by omega
    simp [h, hge, Nat.testBit_div_two_pow]

lemma blendBits_lt {W r lo hi : ℕ} (hr : r ≤ W) (_hlo : lo < 2 ^ W) (hhi : hi < 2 ^ W) :
    blendBits r lo hi < 2 ^ W := by
  unfold blendBits
  have h1 : lo % 2 ^ r < 2 ^ W :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos r)) (Nat.pow_le_pow_right (by omega) hr)
  have h2 : (hi / 2 ^ r) <<< r < 2 ^ W := by
    rw [Nat.shiftLeft_eq]
    have hdiv : hi / 2 ^ r < 2 ^ (W - r) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← Nat.pow_add]
      have : W - r + r = W := by omega
      rwa [this]
    have hmul : (hi / 2 ^ r) * 2 ^ r < 2 ^ (W - r) * 2 ^ r :=
      Nat.mul_lt_mul_of_pos_right hdiv (Nat.two_pow_pos r)
    rwa [← Nat.pow_add, show W - r + r = W by omega] at hmul
  exact Nat.or_lt_two_pow h1 h2

lemma blendBits_full {W lo hi : ℕ} (hlo : lo < 2 ^ W) (hhi : hi < 2 ^ W) :
    blendBits W lo hi = lo := by
  unfold blendBits
  rw [Nat.mod_eq_of_lt hlo, Nat.div_eq_of_lt hhi, Nat.zero_shiftLeft, Nat.or_zero]

lemma stepHead_stay (pos maxPos : ℕ) :
    stepHead pos maxPos TapeMove.stay = some pos := rfl

lemma stepHead_right {pos maxPos : ℕ} (h : pos < maxPos) :
    stepHead pos maxPos TapeMove.right = some (pos + 1) := by
  simp [stepHead, h]

lemma stepHead_left {pos maxPos : ℕ} (h0 : 0 < pos) :
    stepHead pos maxPos TapeMove.left = some (pos - 1) := by
  have hne : pos ≠ 0 := by omega
  simp [stepHead, hne]

/-! ## 2. `WordTapeExtInv` Read, Non-Blank, and Update Lemmas -/

lemma workTapeExtInv_le_T {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) :
    usedTapeLen R W mem.length ≤ T + 1 :=
  hinv.1

lemma workTapeExtInv_read_zero {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) :
    wt ⟨0, Nat.zero_lt_succ T⟩ = WorkSym.blank :=
  hinv.2.2.2.1

lemma workTapeExtInv_read_reg {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) {row col : ℕ}
    (hW : 1 ≤ W) (hrow : row ≤ W) (hcol : col < regColStride R)
    (hk : 1 + row * regColStride R + col < T + 1) :
    wt ⟨1 + row * regColStride R + col, hk⟩ = regBlockSym R W regs mRow row col :=
  hinv.2.2.2.2.2.1 row col hk hW hrow hcol

lemma workTapeExtInv_read_mem {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) {off : ℕ}
    (hW : 1 ≤ W) (hoff : off < mem.length * (3 * (W + 1)))
    (hk : memStartCell R W + off < T + 1) :
    wt ⟨memStartCell R W + off, hk⟩ = memCellSym W mem mMark off :=
  hinv.2.2.2.2.2.2.1 off hk hW hoff

lemma workTapeExtInv_read_tail {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) {k : Fin (T + 1)}
    (hk : usedTapeLen R W mem.length ≤ k.val) :
    wt k = WorkSym.blank :=
  hinv.2.2.2.2.2.2.2 k hk

lemma boolToWorkSym_ne_blank (b : Bool) : boolToWorkSym b ≠ WorkSym.blank := by
  cases b <;> decide

lemma regBlockSym_ne_blank (R W : ℕ) (regs : Fin R → ℕ) (mRow : Option ℕ) (row col : ℕ) :
    regBlockSym R W regs mRow row col ≠ WorkSym.blank := by
  unfold regBlockSym
  by_cases h0 : col = 0
  · rw [dif_pos h0]; by_cases hw : row < W <;> simp [hw]
  rw [dif_neg h0]
  by_cases hR : col ≤ R
  · rw [dif_pos hR]; by_cases hw : row < W
    · simp [hw, boolToWorkSym_ne_blank]
    · simp [hw]
  rw [dif_neg hR]
  by_cases hm : row < W ∧ mRow = some row <;> simp [hm]

lemma memCellSym_ne_blank {W : ℕ} {mem : List ℕ} {mMark : ℕ → ℕ → Bool}
    {off : ℕ} (hoff : off < mem.length * (3 * (W + 1))) :
    memCellSym W mem mMark off ≠ WorkSym.blank := by
  unfold memCellSym
  have hpos : 0 < 3 * (W + 1) := by omega
  have hidx : off / (3 * (W + 1)) < mem.length := by
    rw [Nat.div_lt_iff_lt_mul hpos]; exact hoff
  dsimp only
  rw [dif_pos hidx]
  by_cases htok : off % (3 * (W + 1)) / 3 = 0
  · rw [if_pos htok]
    have hsub3 : off % (3 * (W + 1)) % 3 < 3 := Nat.mod_lt _ (by omega)
    rcases (by omega : off % (3 * (W + 1)) % 3 = 0 ∨ off % (3 * (W + 1)) % 3 = 1 ∨
        off % (3 * (W + 1)) % 3 = 2) with hs | hs | hs <;>
      simp [hs, boolToWorkSym_ne_blank]
  · rw [if_neg htok]
    have hsub3 : off % (3 * (W + 1)) % 3 < 3 := Nat.mod_lt _ (by omega)
    rcases (by omega : off % (3 * (W + 1)) % 3 = 0 ∨ off % (3 * (W + 1)) % 3 = 1 ∨
        off % (3 * (W + 1)) % 3 = 2) with hs | hs | hs <;>
      simp [hs, boolToWorkSym_ne_blank]

lemma usedTapeLen_pos (R W memLen : ℕ) : 0 < usedTapeLen R W memLen := by
  unfold usedTapeLen memStartCell
  split_ifs <;> omega

lemma usedTapeLen_eq_of_pos {R W memLen : ℕ} (hW : 1 ≤ W) :
    usedTapeLen R W memLen = memStartCell R W + memLen * (3 * (W + 1)) := by
  unfold usedTapeLen
  have hne : W ≠ 0 := by omega
  rw [if_neg hne]

lemma cell_lt_memStart_decomp {R W pos : ℕ} (hpos : 1 ≤ pos)
    (hlt : pos < memStartCell R W) :
    let row := (pos - 1) / regColStride R
    let col := (pos - 1) % regColStride R
    row ≤ W ∧ col < regColStride R ∧ pos = 1 + row * regColStride R + col := by
  unfold memStartCell at hlt
  have hC : 0 < regColStride R := by unfold regColStride; omega
  have hdiv : (pos - 1) / regColStride R < W + 1 := by
    rw [Nat.div_lt_iff_lt_mul hC]; omega
  have hmod : (pos - 1) % regColStride R < regColStride R := Nat.mod_lt _ hC
  have heq : pos = 1 + ((pos - 1) / regColStride R) * regColStride R +
      ((pos - 1) % regColStride R) := by
    have := Nat.div_add_mod (pos - 1) (regColStride R)
    rw [Nat.mul_comm] at this
    omega
  exact ⟨by omega, hmod, heq⟩

lemma workTapeExtInv_nonblank {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) {pos : ℕ}
    (h1 : 1 ≤ pos) (h2 : pos < usedTapeLen R W mem.length) (hk : pos < T + 1) :
    wt ⟨pos, hk⟩ ≠ WorkSym.blank := by
  by_cases hW : W = 0
  · subst hW; unfold usedTapeLen at h2; rw [if_pos rfl] at h2; omega
  have hW1 : 1 ≤ W := by omega
  rw [usedTapeLen_eq_of_pos hW1] at h2
  by_cases hm : pos < memStartCell R W
  · obtain ⟨hrow, hcol, heq⟩ := cell_lt_memStart_decomp h1 hm
    have hk' : 1 + ((pos - 1) / regColStride R) * regColStride R +
        ((pos - 1) % regColStride R) < T + 1 := by omega
    have hread := workTapeExtInv_read_reg hinv hW1 hrow hcol hk'
    have heqFin : (⟨pos, hk⟩ : Fin (T + 1)) =
        ⟨1 + ((pos - 1) / regColStride R) * regColStride R +
          ((pos - 1) % regColStride R), hk'⟩ := Fin.ext heq
    rw [heqFin, hread]
    exact regBlockSym_ne_blank _ _ _ _ _ _
  · set off := pos - memStartCell R W
    have hoff : off < mem.length * (3 * (W + 1)) := by omega
    have hk' : memStartCell R W + off < T + 1 := by omega
    have hread := workTapeExtInv_read_mem hinv hW1 hoff hk'
    have heqFin : (⟨pos, hk⟩ : Fin (T + 1)) = ⟨memStartCell R W + off, hk'⟩ :=
      Fin.ext (by dsimp only [off]; omega)
    rw [heqFin, hread]
    exact memCellSym_ne_blank hoff

lemma regCell_lt_memStart {R W row col : ℕ} (hrow : row ≤ W) (hcol : col < regColStride R) :
    1 + row * regColStride R + col < memStartCell R W := by
  unfold memStartCell
  have h1 : row * regColStride R + col < (row + 1) * regColStride R := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (row + 1) * regColStride R ≤ (W + 1) * regColStride R :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma regCell_inj {R rw1 col1 rw2 col2 : ℕ} (hc1 : col1 < regColStride R)
    (hc2 : col2 < regColStride R)
    (heq : 1 + rw1 * regColStride R + col1 = 1 + rw2 * regColStride R + col2) :
    rw1 = rw2 ∧ col1 = col2 := by
  have hC : 0 < regColStride R := by unfold regColStride; omega
  have h1 : (rw1 * regColStride R + col1) / regColStride R = rw1 := by
    rw [Nat.mul_comm rw1 _, Nat.mul_add_div hC, Nat.div_eq_of_lt hc1, Nat.add_zero]
  have h2 : (rw2 * regColStride R + col2) / regColStride R = rw2 := by
    rw [Nat.mul_comm rw2 _, Nat.mul_add_div hC, Nat.div_eq_of_lt hc2, Nat.add_zero]
  have hsub : rw1 * regColStride R + col1 = rw2 * regColStride R + col2 := by omega
  have hrw : rw1 = rw2 := by rw [← h1, hsub, h2]
  exact ⟨hrw, by subst hrw; omega⟩

lemma workTapeExtInv_update_reg_cell {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) (hW : 1 ≤ W)
    {row : ℕ} (hrow : row < W) (r : Fin R) (bitVal : Bool)
    (hk : 1 + row * regColStride R + (1 + r.val) < T + 1)
    {regs' : Fin R → ℕ} (hregBound : ∀ r', regs' r' < 2 ^ W)
    (hregEq : ∀ (r' : Fin R) (rw : ℕ), rw < W →
      (regs' r').testBit rw = if r' = r ∧ rw = row then bitVal else (regs r').testBit rw) :
    WordTapeExtInv W regs' mem mRow mMark
      (Function.update wt ⟨1 + row * regColStride R + (1 + r.val), hk⟩
        (boolToWorkSym bitVal)) := by
  have hC : 1 + r.val < regColStride R := by unfold regColStride; omega
  refine ⟨hinv.1, hregBound, hinv.2.2.1, ?_, hinv.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠
        1 + row * regColStride R + (1 + r.val) by omega)), hinv.2.2.2.1]
  · intro rw' col' hk' hW' hrow' hcol'
    by_cases heq : 1 + rw' * regColStride R + col' = 1 + row * regColStride R + (1 + r.val)
    · rcases regCell_inj hcol' hC heq with ⟨rfl, rfl⟩
      simp only [Function.update_self]
      unfold regBlockSym
      have hrlt := r.isLt
      rw [dif_neg (by omega), dif_pos (by omega), if_pos hrow]
      have hrFin : (⟨1 + r.val - 1, by omega⟩ : Fin R) = r := Fin.ext (by simp)
      rw [hrFin, hregEq r rw' (by omega)]
      simp
    · have hne : (⟨1 + rw' * regColStride R + col', hk'⟩ : Fin (T + 1)) ≠
          ⟨1 + row * regColStride R + (1 + r.val), hk⟩ := fun h => heq (Fin.mk.inj h)
      rw [Function.update_of_ne hne, workTapeExtInv_read_reg hinv hW' hrow' hcol' hk']
      unfold regBlockSym
      by_cases c0 : col' = 0
      · rw [dif_pos c0, dif_pos c0]
      rw [dif_neg c0, dif_neg c0]
      by_cases cR : col' ≤ R
      · rw [dif_pos cR, dif_pos cR]
        by_cases hrw : rw' < W
        · rw [if_pos hrw, if_pos hrw]
          congr 1
          rw [hregEq ⟨col' - 1, by omega⟩ rw' hrw]
          have hneq : ¬ ((⟨col' - 1, by omega⟩ : Fin R) = r ∧ rw' = row) := by
            rintro ⟨h1, rfl⟩
            apply heq
            have hc1 : 1 ≤ col' := Nat.pos_of_ne_zero c0
            have hcr : col' - 1 = r.val := congrArg Fin.val h1
            omega
          simp [hneq]
        · rw [if_neg hrw, if_neg hrw]
      rw [dif_neg cR, dif_neg cR]
  · intro off hk' hW' hoff
    have hlt := regCell_lt_memStart (show row ≤ W by omega) hC
    have hne : (⟨memStartCell R W + off, hk'⟩ : Fin (T + 1)) ≠
        ⟨1 + row * regColStride R + (1 + r.val), hk⟩ := fun h => by have := Fin.mk.inj h; omega
    rw [Function.update_of_ne hne]
    exact workTapeExtInv_read_mem hinv hW' hoff hk'
  · intro k hk'
    have hlt1 := regCell_lt_memStart (show row ≤ W by omega) hC
    have hlt : 1 + row * regColStride R + (1 + r.val) < usedTapeLen R W mem.length := by
      rw [usedTapeLen_eq_of_pos hW]; omega
    have hne : k ≠ ⟨1 + row * regColStride R + (1 + r.val), hk⟩ := by
      intro h; have : k.val = 1 + row * regColStride R + (1 + r.val) := congrArg Fin.val h; omega
    rw [Function.update_of_ne hne]
    exact workTapeExtInv_read_tail hinv hk'

lemma workTapeExtInv_set_markRow {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) (hW : 1 ≤ W)
    {row : ℕ} (hrow : row < W) (flag : Bool)
    (hk : 1 + row * regColStride R + (R + 1) < T + 1)
    {mRow' : Option ℕ}
    (hmEq : ∀ rw, rw < W →
      ((mRow' = some rw) ↔ if rw = row then flag = true else mRow = some rw)) :
    WordTapeExtInv W regs mem mRow' mMark
      (Function.update wt ⟨1 + row * regColStride R + (R + 1), hk⟩ (boolToWorkSym flag)) := by
  have hC : R + 1 < regColStride R := by unfold regColStride; omega
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, ?_, hinv.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠
        1 + row * regColStride R + (R + 1) by omega)), hinv.2.2.2.1]
  · intro rw' col' hk' hW' hrow' hcol'
    by_cases heq : 1 + rw' * regColStride R + col' = 1 + row * regColStride R + (R + 1)
    · rcases regCell_inj hcol' hC heq with ⟨rfl, rfl⟩
      simp only [Function.update_self]
      unfold regBlockSym
      rw [dif_neg (by omega), dif_neg (by omega)]
      have hm : (mRow' = some rw') ↔ (flag = true) := by simpa using hmEq rw' hrow
      cases flag <;> simp [hm, hrow, boolToWorkSym]
    · have hne : (⟨1 + rw' * regColStride R + col', hk'⟩ : Fin (T + 1)) ≠
          ⟨1 + row * regColStride R + (R + 1), hk⟩ := fun h => heq (Fin.mk.inj h)
      rw [Function.update_of_ne hne, workTapeExtInv_read_reg hinv hW' hrow' hcol' hk']
      unfold regBlockSym
      by_cases c0 : col' = 0
      · rw [dif_pos c0, dif_pos c0]
      rw [dif_neg c0, dif_neg c0]
      by_cases cR : col' ≤ R
      · rw [dif_pos cR, dif_pos cR]
      rw [dif_neg cR, dif_neg cR]
      by_cases hrw : rw' < W
      · have hneRow : rw' ≠ row := by
          intro hrwEq; subst hrwEq
          have hneCol : col' ≠ R + 1 := fun hc => heq (by rw [hc])
          unfold regColStride at hcol'; omega
        have hm := hmEq rw' hrw
        simp only [hneRow, ↓reduceIte] at hm
        simp [hrw, hm]
      · simp [hrw]
  · intro off hk' hW' hoff
    have hlt := regCell_lt_memStart (show row ≤ W by omega) hC
    have hne : (⟨memStartCell R W + off, hk'⟩ : Fin (T + 1)) ≠
        ⟨1 + row * regColStride R + (R + 1), hk⟩ := fun h => by have := Fin.mk.inj h; omega
    rw [Function.update_of_ne hne]
    exact workTapeExtInv_read_mem hinv hW' hoff hk'
  · intro k hk'
    have hlt1 := regCell_lt_memStart (show row ≤ W by omega) hC
    have hlt : 1 + row * regColStride R + (R + 1) < usedTapeLen R W mem.length := by
      rw [usedTapeLen_eq_of_pos hW]; omega
    have hne : k ≠ ⟨1 + row * regColStride R + (R + 1), hk⟩ := by
      intro h; have : k.val = 1 + row * regColStride R + (R + 1) := congrArg Fin.val h; omega
    rw [Function.update_of_ne hne]
    exact workTapeExtInv_read_tail hinv hk'

lemma memOff_decomp {W idx tok sub : ℕ} (htok : tok < W + 1) (hsub : sub < 3) :
    let off := idx * (3 * (W + 1)) + tok * 3 + sub
    off / (3 * (W + 1)) = idx ∧
      off % (3 * (W + 1)) / 3 = tok ∧ off % (3 * (W + 1)) % 3 = sub := by
  have hS : 0 < 3 * (W + 1) := by omega
  have hremLt : tok * 3 + sub < 3 * (W + 1) := by omega
  have hdiv : (idx * (3 * (W + 1)) + (tok * 3 + sub)) / (3 * (W + 1)) = idx := by
    rw [Nat.mul_comm idx _, Nat.mul_add_div hS, Nat.div_eq_of_lt hremLt, Nat.add_zero]
  have hmod : (idx * (3 * (W + 1)) + (tok * 3 + sub)) % (3 * (W + 1)) = tok * 3 + sub := by
    rw [Nat.mul_comm idx _, Nat.mul_add_mod, Nat.mod_eq_of_lt hremLt]
  have hadd : idx * (3 * (W + 1)) + tok * 3 + sub = idx * (3 * (W + 1)) + (tok * 3 + sub) := by
    omega
  rw [hadd]
  refine ⟨hdiv, ?_, ?_⟩
  · rw [hmod, Nat.mul_comm tok 3, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsub, Nat.add_zero]
  · rw [hmod, Nat.mul_comm tok 3, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]

lemma memOff_lt {W memLen idx tok sub : ℕ} (hidx : idx < memLen) (htok : tok < W + 1)
    (hsub : sub < 3) :
    idx * (3 * (W + 1)) + tok * 3 + sub < memLen * (3 * (W + 1)) := by
  have h1 : (idx + 1) * (3 * (W + 1)) ≤ memLen * (3 * (W + 1)) :=
    Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

lemma workTapeExtInv_update_mem_mark {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) (hW : 1 ≤ W)
    {idx tok : ℕ} (hidx : idx < mem.length) (htok : tok < W + 1) (flag : Bool)
    (hk : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1) < T + 1) :
    WordTapeExtInv W regs mem mRow
      (fun j t => if j = idx ∧ t = tok then flag else mMark j t)
      (Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1), hk⟩
        (boolToWorkSym flag)) := by
  set off0 := idx * (3 * (W + 1)) + tok * 3 + 1
  have hoff0 : off0 < mem.length * (3 * (W + 1)) := memOff_lt hidx htok (by omega)
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, ?_, hinv.2.2.2.2.1, ?_, ?_, ?_⟩
  · have hpos : 0 < memStartCell R W + off0 := by unfold memStartCell; omega
    rw [Function.update_of_ne (Fin.ne_of_val_ne (Ne.symm (LT.lt.ne' hpos))), hinv.2.2.2.1]
  · intro rw' col' hk' hW' hrow' hcol'
    have hlt := regCell_lt_memStart hrow' hcol'
    have hne : (⟨1 + rw' * regColStride R + col', hk'⟩ : Fin (T + 1)) ≠
        ⟨memStartCell R W + off0, hk⟩ := fun h => by have := Fin.mk.inj h; omega
    rw [Function.update_of_ne hne]
    exact workTapeExtInv_read_reg hinv hW' hrow' hcol' hk'
  · intro off hk' hW' hoff
    by_cases heq : off = off0
    · subst heq
      dsimp only [off0]
      simp only [Function.update_self]
      unfold memCellSym
      have hdec := memOff_decomp htok (sub := 1) (idx := idx) (by omega)
      dsimp only [off0]
      rw [dif_pos (by omega)]
      simp only [hdec.1, hdec.2.1, hdec.2.2]
      by_cases ht0 : tok = 0
      · subst ht0; simp
      · simp [ht0]
    · have hne : (⟨memStartCell R W + off, hk'⟩ : Fin (T + 1)) ≠
          ⟨memStartCell R W + off0, hk⟩ := fun h => heq (by have := Fin.mk.inj h; omega)
      rw [Function.update_of_ne hne, workTapeExtInv_read_mem hinv hW' hoff hk']
      unfold memCellSym
      have hpos : 0 < 3 * (W + 1) := by omega
      have hj : off / (3 * (W + 1)) < mem.length := by
        rw [Nat.div_lt_iff_lt_mul hpos]; exact hoff
      dsimp only
      rw [dif_pos hj, dif_pos hj]
      set j := off / (3 * (W + 1))
      set t := off % (3 * (W + 1)) / 3
      set s := off % (3 * (W + 1)) % 3
      have hjne : ¬ (j = idx ∧ t = tok ∧ s = 1) := by
        rintro ⟨rfl, rfl, hs⟩
        apply heq
        have h1 := Nat.div_add_mod off (3 * (W + 1))
        have h2 := Nat.div_add_mod (off % (3 * (W + 1))) 3
        have hmul : j * (3 * (W + 1)) + t * 3 + s = off := by
          dsimp only [j, t, s]
          rw [Nat.mul_comm _ (3 * (W + 1)), Nat.mul_comm _ 3]
          omega
        dsimp only [off0]; omega
      by_cases ht0 : t = 0
      · rw [if_pos ht0, if_pos ht0]
        cases hs : s with
        | zero => rfl
        | succ s' => cases s' with
          | zero =>
            have hn : ¬ (j = idx ∧ 0 = tok) := fun ⟨h1, h2⟩ => hjne ⟨h1, ht0.trans h2, hs⟩
            change boolToWorkSym (mMark j 0) =
              boolToWorkSym (if j = idx ∧ 0 = tok then flag else mMark j 0)
            simp [hn]
          | succ _ => rfl
      · rw [if_neg ht0, if_neg ht0]
        cases hs : s with
        | zero => rfl
        | succ s' => cases s' with
          | zero =>
            have hn : ¬ (j = idx ∧ t = tok) := fun ⟨h1, h2⟩ => hjne ⟨h1, h2, hs⟩
            change boolToWorkSym (mMark j t) =
              boolToWorkSym (if j = idx ∧ t = tok then flag else mMark j t)
            simp [hn]
          | succ _ => rfl
  · intro k hk'
    have hlt : memStartCell R W + off0 < usedTapeLen R W mem.length := by
      rw [usedTapeLen_eq_of_pos hW]
      exact Nat.add_lt_add_left hoff0 _
    have hne : k ≠ ⟨memStartCell R W + off0, hk⟩ := fun h => by
      have : k.val = memStartCell R W + off0 := congrArg Fin.val h; omega
    rw [Function.update_of_ne hne]
    exact workTapeExtInv_read_tail hinv hk'

lemma workTapeExtInv_update_mem_bit {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) (hW : 1 ≤ W)
    {idx row : ℕ} (hidx : idx < mem.length) (hrow : row < W) (bitVal : Bool)
    (hk : memStartCell R W + (idx * (3 * (W + 1)) + (1 + row) * 3 + 2) < T + 1)
    {val' : ℕ} (hvBound : val' < 2 ^ W)
    (hvEq : ∀ b, b < W → (val'.testBit b = if b = row then bitVal else (mem[idx]'hidx).testBit b)) :
    WordTapeExtInv W regs (mem.set idx val') mRow mMark
      (Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + (1 + row) * 3 + 2), hk⟩
        (boolToWorkSym bitVal)) := by
  set off0 := idx * (3 * (W + 1)) + (1 + row) * 3 + 2
  have hoff0 : off0 < mem.length * (3 * (W + 1)) := memOff_lt hidx (by omega) (by omega)
  have hmemBound : ∀ x ∈ mem.set idx val', x < 2 ^ W := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [List.length_set] at hj
    by_cases hji : j = idx
    · subst hji; simpa [hidx] using hvBound
    · rw [List.getElem_set_ne (Ne.symm hji)]
      exact hinv.2.2.1 _ (List.getElem_mem _)
  refine ⟨by simpa using hinv.1, hinv.2.1, hmemBound, ?_, fun h0 => absurd h0 (by omega),
    ?_, ?_, ?_⟩
  · have hpos : 0 < memStartCell R W + off0 := by unfold memStartCell; omega
    rw [Function.update_of_ne (Fin.ne_of_val_ne (Ne.symm (LT.lt.ne' hpos))), hinv.2.2.2.1]
  · intro rw' col' hk' hW' hrow' hcol'
    have hlt := regCell_lt_memStart hrow' hcol'
    have hne : (⟨1 + rw' * regColStride R + col', hk'⟩ : Fin (T + 1)) ≠
        ⟨memStartCell R W + off0, hk⟩ := fun h => by have := Fin.mk.inj h; omega
    rw [Function.update_of_ne hne]
    exact workTapeExtInv_read_reg hinv hW' hrow' hcol' hk'
  · intro off hk' hW' hoff
    rw [List.length_set] at hoff
    by_cases heq : off = off0
    · subst heq
      dsimp only [off0]
      simp only [Function.update_self]
      unfold memCellSym
      have hdec := memOff_decomp (W := W) (idx := idx) (tok := 1 + row) (sub := 2)
        (by omega) (by omega)
      dsimp only [off0]
      simp only [hdec.1, hdec.2.1, hdec.2.2]
      rw [dif_pos (by simpa using hidx)]
      rw [if_neg (by omega)]
      simp [List.getElem_set_self, hvEq row hrow]
    · have hne : (⟨memStartCell R W + off, hk'⟩ : Fin (T + 1)) ≠
          ⟨memStartCell R W + off0, hk⟩ := fun h => heq (by have := Fin.mk.inj h; omega)
      rw [Function.update_of_ne hne, workTapeExtInv_read_mem hinv hW' hoff hk']
      unfold memCellSym
      have hpos : 0 < 3 * (W + 1) := by omega
      have hj : off / (3 * (W + 1)) < mem.length := by
        rw [Nat.div_lt_iff_lt_mul hpos]; exact hoff
      dsimp only
      rw [dif_pos hj, dif_pos (by simpa using hj)]
      set j := off / (3 * (W + 1))
      set t := off % (3 * (W + 1)) / 3
      set s := off % (3 * (W + 1)) % 3
      have hjne : ¬ (j = idx ∧ t = 1 + row ∧ s = 2) := by
        rintro ⟨rfl, ht, hs⟩
        apply heq
        have h1 := Nat.div_add_mod off (3 * (W + 1))
        have h2 := Nat.div_add_mod (off % (3 * (W + 1))) 3
        have hmul : j * (3 * (W + 1)) + t * 3 + s = off := by
          dsimp only [j, t, s]
          rw [Nat.mul_comm _ (3 * (W + 1)), Nat.mul_comm _ 3]
          omega
        dsimp only [off0]; omega
      by_cases ht0 : t = 0
      · rw [if_pos ht0, if_pos ht0]
      rw [if_neg ht0, if_neg ht0]
      have hs3 : s < 3 := Nat.mod_lt _ (by omega)
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with hs0 | hs1 | hs2
      · simp [hs0]
      · simp [hs1]
      · simp only [hs2]
        congr 1
        by_cases hji : j = idx
        · subst hji
          have htb : t - 1 < W := by
            have hml : off % (3 * (W + 1)) < 3 * (W + 1) := Nat.mod_lt _ hpos
            have : t < W + 1 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
            omega
          have hneb : t - 1 ≠ row := fun h => hjne ⟨rfl, by omega, hs2⟩
          rw [List.getElem_set_self, hvEq (t - 1) htb, if_neg hneb]
        · rw [List.getElem_set_ne (Ne.symm hji)]
  · intro k hk'
    rw [List.length_set] at hk'
    have hlt : memStartCell R W + off0 < usedTapeLen R W mem.length := by
      rw [usedTapeLen_eq_of_pos hW]
      exact Nat.add_lt_add_left hoff0 _
    have hne : k ≠ ⟨memStartCell R W + off0, hk⟩ := fun h => by
      have : k.val = memStartCell R W + off0 := congrArg Fin.val h; omega
    rw [Function.update_of_ne hne]
    exact workTapeExtInv_read_tail hinv hk'

/-! ## 3. Generic Multi-Step Runner & Sub-Automaton Lemmas -/

theorem runVM_subStep {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen rem : ℕ)
    (pc sub dh wh kh : ℕ) (wt : Fin (T + 1) → WorkSym)
    (hpc : pc < prog.length) (hsub : sub < wordStride R) (ins : WordInstr R)
    (hins : prog[pc]? = some ins)
    (hk : kh < T + 1)
    (tr : TransEntry)
    (htr : tr = compileWordInstr prog.length pc ins sub
      (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨kh, hk⟩))
    (dh' wh' kh' : ℕ)
    (hdh : stepHead dh (M + 1) tr.moveData = some dh')
    (hwh : stepHead wh (wLen + 1) tr.moveWit = some wh')
    (hkh : stepHead kh T tr.moveWork = some kh') :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem + 1)
      ⟨pc * wordStride R + sub, dh, wh, kh, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨tr.nextState, dh', wh', kh', Function.update wt ⟨kh, hk⟩ tr.writeWork⟩ := by
  have hS : 0 < wordStride R := by unfold wordStride; omega
  have hlt : pc * wordStride R + sub < prog.length * wordStride R := by
    have : (pc + 1) * wordStride R ≤ prog.length * wordStride R := Nat.mul_le_mul_right _ hpc
    nlinarith
  have hdiv : (pc * wordStride R + sub) / wordStride R = pc := by
    rw [Nat.mul_comm pc _, Nat.mul_add_div hS, Nat.div_eq_of_lt hsub, Nat.add_zero]
  have hmod : (pc * wordStride R + sub) % wordStride R = sub := by
    rw [Nat.mul_comm pc _, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
  have hstep := runVM_wordStep prog hr dataBits M witBits wLen rem
    ⟨pc * wordStride R + sub, dh, wh, kh, wt⟩ hlt dh' wh' kh' tr ?_ hdh hwh hkh
  · simpa [hk] using hstep
  · rw [htr]
    unfold compileWordTrans
    dsimp only
    rw [hdiv, hmod, hins]
    simp [hk]

theorem runVM_walkLeft_to_blank {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc sub : ℕ} (hpc : pc < prog.length) (hsub : sub < wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (onBlank : TransEntry)
    (hstep : ∀ ds ws wks,
      compileWordInstr prog.length pc ins sub ds ws wks =
        if wks = WorkSym.blank then onBlank
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * wordStride R + sub⟩)
    (dh wh pos rem : ℕ) (hpos : pos < usedTapeLen R W mem.length) (hrem : pos ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + sub, dh, wh, pos, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - pos)
      ⟨pc * wordStride R + sub, dh, wh, 0, wt⟩ := by
  induction pos generalizing rem with
  | zero => simp
  | succ p ih =>
    have hrem1 : 1 ≤ rem := by omega
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_add_of_le' hrem1
    have hpU : p + 1 < usedTapeLen R W mem.length := hpos
    have hk : p + 1 < T + 1 := lt_of_lt_of_le hpU hinv.1
    have hlt := workTapeExtInv_nonblank hinv (by omega) hpU hk
    have htr := hstep (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨p + 1, hk⟩)
    rw [if_neg hlt] at htr
    rw [runVM_subStep prog hr dataBits M witBits wLen rem' pc sub dh wh (p + 1) wt hpc hsub ins
      hins hk ⟨wt ⟨p + 1, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + sub⟩ htr.symm dh wh p (stepHead_stay _ _) (stepHead_stay _ _)
      (stepHead_left (Nat.zero_lt_succ p))]
    have hup : Function.update wt ⟨p + 1, hk⟩ (wt ⟨p + 1, hk⟩) = wt := by
      ext i; by_cases hi : i = ⟨p + 1, hk⟩ <;> simp [Function.update, hi]
    rw [hup]
    have hih := ih rem' (by omega) (by omega)
    rw [show rem' + 1 - (p + 1) = rem' - p by omega]
    exact hih

theorem runVM_walkRight_seq {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (hpc : pc < prog.length) (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (k : ℕ) (subAt : ℕ → ℕ) (hsub : ∀ i < k, subAt i < wordStride R)
    (hstep : ∀ i < k, ∀ ds ws wks,
      compileWordInstr prog.length pc ins (subAt i) ds ws wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + subAt (i + 1)⟩)
    (dh wh pos rem : ℕ) (hpos : pos + k ≤ T) (hrem : k ≤ rem)
    (wt : Fin (T + 1) → WorkSym) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + subAt 0, dh, wh, pos, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - k)
      ⟨pc * wordStride R + subAt k, dh, wh, pos + k, wt⟩ := by
  induction k generalizing pos rem subAt with
  | zero => simp
  | succ k' ih =>
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk : pos < T + 1 := by omega
    have htr := hstep 0 (Nat.zero_lt_succ k') (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wt ⟨pos, hk⟩)
    rw [runVM_subStep prog hr dataBits M witBits wLen rem' pc (subAt 0) dh wh pos wt hpc
      (hsub 0 (Nat.zero_lt_succ k')) ins hins hk
      ⟨wt ⟨pos, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + subAt 1⟩
      htr.symm dh wh (pos + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right (by omega))]
    have hup : Function.update wt ⟨pos, hk⟩ (wt ⟨pos, hk⟩) = wt := by
      ext i; by_cases hi : i = ⟨pos, hk⟩ <;> simp [Function.update, hi]
    rw [hup]
    have hih := ih (fun i => subAt (i + 1)) (fun i hi => hsub (i + 1) (by omega))
      (fun i hi ds ws wks => hstep (i + 1) (by omega) ds ws wks)
      (pos + 1) rem' (by omega) (by omega)
    rw [show rem' + 1 - (k' + 1) = rem' - k' by omega,
      show pos + (k' + 1) = pos + 1 + k' by omega]
    exact hih

theorem runVM_walkLeft_seq {r T R : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc : ℕ} (hpc : pc < prog.length) (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (k : ℕ) (subAt : ℕ → ℕ) (hsub : ∀ i < k, subAt i < wordStride R)
    (hstep : ∀ i < k, ∀ ds ws wks,
      compileWordInstr prog.length pc ins (subAt i) ds ws wks =
        ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * wordStride R + subAt (i + 1)⟩)
    (dh wh pos rem : ℕ) (hk0 : k ≤ pos) (hpos : pos ≤ T) (hrem : k ≤ rem)
    (wt : Fin (T + 1) → WorkSym) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + subAt 0, dh, wh, pos, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - k)
      ⟨pc * wordStride R + subAt k, dh, wh, pos - k, wt⟩ := by
  induction k generalizing pos rem subAt with
  | zero => simp
  | succ k' ih =>
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk : pos < T + 1 := by omega
    have htr := hstep 0 (Nat.zero_lt_succ k') (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wt ⟨pos, hk⟩)
    rw [runVM_subStep prog hr dataBits M witBits wLen rem' pc (subAt 0) dh wh pos wt hpc
      (hsub 0 (Nat.zero_lt_succ k')) ins hins hk
      ⟨wt ⟨pos, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.left, pc * wordStride R + subAt 1⟩
      htr.symm dh wh (pos - 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left (by omega))]
    have hup : Function.update wt ⟨pos, hk⟩ (wt ⟨pos, hk⟩) = wt := by
      ext i; by_cases hi : i = ⟨pos, hk⟩ <;> simp [Function.update, hi]
    rw [hup]
    have hih := ih (fun i => subAt (i + 1)) (fun i hi => hsub (i + 1) (by omega))
      (fun i hi ds ws wks => hstep (i + 1) (by omega) ds ws wks)
      (pos - 1) rem' (by omega) (by omega) (by omega)
    rw [show rem' + 1 - (k' + 1) = rem' - k' by omega,
      show pos - (k' + 1) = pos - 1 - k' by omega]
    exact hih

theorem runVM_walkRight_until_blank {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc sub : ℕ} (hpc : pc < prog.length) (hsub : sub < wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (hT : usedTapeLen R W mem.length ≤ T)
    (onBlank : TransEntry)
    (hstep : ∀ ds ws wks,
      compileWordInstr prog.length pc ins sub ds ws wks =
        if wks = WorkSym.blank then onBlank
        else ⟨wks, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + sub⟩)
    (dh wh pos rem : ℕ) (h1 : 1 ≤ pos) (hpos : pos ≤ usedTapeLen R W mem.length)
    (hrem : usedTapeLen R W mem.length - pos ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + sub, dh, wh, pos, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen
      (rem - (usedTapeLen R W mem.length - pos))
      ⟨pc * wordStride R + sub, dh, wh, usedTapeLen R W mem.length, wt⟩ := by
  induction hn : (usedTapeLen R W mem.length - pos) generalizing pos rem with
  | zero =>
    have heq : pos = usedTapeLen R W mem.length := by omega
    simp [heq]
  | succ n' ih =>
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hltU : pos < usedTapeLen R W mem.length := by omega
    have hk : pos < T + 1 := lt_of_lt_of_le hltU hinv.1
    have hnb : wt ⟨pos, hk⟩ ≠ WorkSym.blank := workTapeExtInv_nonblank hinv h1 hltU hk
    have htr := hstep (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
      (wt ⟨pos, hk⟩)
    rw [if_neg hnb] at htr
    rw [runVM_subStep prog hr dataBits M witBits wLen rem' pc sub dh wh pos wt hpc hsub ins
      hins hk ⟨wt ⟨pos, hk⟩, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + sub⟩ htr.symm dh wh (pos + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right (by omega))]
    have hup : Function.update wt ⟨pos, hk⟩ (wt ⟨pos, hk⟩) = wt := by
      ext i; by_cases hi : i = ⟨pos, hk⟩ <;> simp [Function.update, hi]
    rw [hup]
    have hih := ih (pos + 1) rem' (by omega) (by omega) (by omega) (by omega)
    rw [show rem' + 1 - (n' + 1) = rem' - n' by omega]
    exact hih

theorem runVM_subWalkToMem {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base nextSub : ℕ} (hpc : pc < prog.length)
    (hbase : base + 2 * regColStride R ≤ wordStride R) (_hnext : nextSub < wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 2 * regColStride R → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subWalkToMem R prog.length pc base nextSub s wks)
    (dh wh row rem : ℕ) (hrow : row ≤ W)
    (hrem : (W - row) * regColStride R + regColStride R ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + base, dh, wh, 1 + row * regColStride R, wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen
      (rem - ((W - row) * regColStride R + regColStride R))
      ⟨pc * wordStride R + nextSub, dh, wh, memStartCell R W, wt⟩ := by
  have hC : 2 ≤ regColStride R := by unfold regColStride; omega
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  induction hd : (W - row) generalizing row rem with
  | zero =>
    have hrowW : row = W := by omega
    rw [hd] at hrem
    simp only [Nat.zero_mul, Nat.zero_add] at hrem ⊢
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk0 : 1 + row * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0) hrow (by omega)
      rw [hU] at hT; omega
    have hread0 : wt ⟨1 + row * regColStride R, hk0⟩ = WorkSym.zero := by
      have hr := workTapeExtInv_read_reg hinv hW (row := row) (col := 0) hrow (by omega) hk0
      simpa [regBlockSym, hrowW] using hr
    have htr0 : compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wt ⟨1 + row * regColStride R, hk0⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + regColStride R + 1)⟩ := by
      rw [hsub base (le_refl _) (by omega), hread0]
      unfold subWalkToMem; dsimp only
      rw [if_pos (Nat.sub_self base), if_neg (by decide), if_pos rfl]
    have hm1 : 1 + row * regColStride R < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0) hrow (by omega)
      rw [hU] at hT; omega
    rw [runVM_subStep prog hr dataBits M witBits wLen rem' pc base dh wh
      (1 + row * regColStride R) wt hpc (by omega) ins hins hk0
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + regColStride R + 1)⟩ htr0.symm dh wh
      (1 + row * regColStride R + 1) (stepHead_stay _ _) (stepHead_stay _ _)
      (stepHead_right hm1)]
    have hup0 : Function.update wt ⟨1 + row * regColStride R, hk0⟩ WorkSym.zero = wt := by
      ext i; by_cases hi : i = ⟨1 + row * regColStride R, hk0⟩
      · subst hi; simp [Function.update, hread0]
      · simp [Function.update, hi]
    rw [hup0]
    have hwalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins
      (regColStride R - 2) (fun i => base + regColStride R + 1 + i)
      (fun i hi => by omega) ?_ dh wh (1 + row * regColStride R + 1) rem' ?_ ?_ wt
    · rw [Nat.add_zero, show 1 + row * regColStride R + 1 + (regColStride R - 2) =
        1 + row * regColStride R + (regColStride R - 1) by omega] at hwalk
      rw [hwalk]
      obtain ⟨rem'', hrem''⟩ := Nat.exists_eq_succ_of_ne_zero
        (by omega : rem' - (regColStride R - 2) ≠ 0)
      rw [hrem'']
      have hkL : 1 + row * regColStride R + (regColStride R - 1) < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := regColStride R - 1)
          hrow (by omega)
        rw [hU] at hT; omega
      have htrL : compileWordInstr prog.length pc ins
          (base + regColStride R + 1 + (regColStride R - 2))
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩) =
          ⟨wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩,
            TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + nextSub⟩ := by
        rw [hsub (base + regColStride R + 1 + (regColStride R - 2)) (by omega) (by omega)]
        unfold subWalkToMem; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hmL : 1 + row * regColStride R + (regColStride R - 1) < T := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := regColStride R - 1)
          hrow (by omega)
        rw [hU] at hT; omega
      rw [runVM_subStep prog hr dataBits M witBits wLen rem'' pc
        (base + regColStride R + 1 + (regColStride R - 2)) dh wh
        (1 + row * regColStride R + (regColStride R - 1)) wt hpc (by omega) ins hins hkL
        ⟨wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + nextSub⟩ htrL.symm
        dh wh (memStartCell R W) (stepHead_stay _ _) (stepHead_stay _ _)
        (by rw [stepHead_right hmL]; congr 1; unfold memStartCell; rw [hrowW, Nat.add_mul,
          Nat.one_mul]; omega)]
      dsimp only
      have hupL : Function.update wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩
          (wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩) = wt := by
        ext i; by_cases hi : i = ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩ <;>
          simp [Function.update, hi]
      rw [hupL, show rem'' = rem' + 1 - regColStride R by omega]
    · intro i hi ds ws wks
      rw [hsub (base + regColStride R + 1 + i) (by omega) (by omega)]
      unfold subWalkToMem; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := regColStride R - 1)
        hrow (by omega)
      rw [hU] at hT; omega
    · omega
  | succ d' ih =>
    have hrowLt : row < W := by omega
    rw [hd] at hrem
    rw [Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk0 : 1 + row * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0)
        (le_of_lt hrowLt) (by omega)
      rw [hU] at hT; omega
    have hread0 : wt ⟨1 + row * regColStride R, hk0⟩ = WorkSym.one := by
      have hr := workTapeExtInv_read_reg hinv hW (row := row) (col := 0)
        (le_of_lt hrowLt) (by omega) hk0
      simpa [regBlockSym, hrowLt] using hr
    have htr0 : compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh) (wt ⟨1 + row * regColStride R, hk0⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 1)⟩ := by
      rw [hsub base (le_refl _) (by omega), hread0]
      unfold subWalkToMem; dsimp only
      rw [if_pos (Nat.sub_self base), if_pos rfl]
    have hm0 : 1 + row * regColStride R < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := 0)
        (le_of_lt hrowLt) (by omega)
      rw [hU] at hT; omega
    rw [runVM_subStep prog hr dataBits M witBits wLen rem' pc base dh wh
      (1 + row * regColStride R) wt hpc (by omega) ins hins hk0
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 1)⟩
      htr0.symm dh wh (1 + row * regColStride R + 1)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)]
    dsimp only
    have hup0 : Function.update wt ⟨1 + row * regColStride R, hk0⟩ WorkSym.one = wt := by
      ext i; by_cases hi : i = ⟨1 + row * regColStride R, hk0⟩
      · subst hi; simp [Function.update, hread0]
      · simp [Function.update, hi]
    rw [hup0]
    have hwalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins
      (regColStride R - 2) (fun i => base + 1 + i) (fun i hi => by omega) ?_
      dh wh (1 + row * regColStride R + 1) rem' ?_ ?_ wt
    · rw [show 1 + row * regColStride R + 1 + (regColStride R - 2) =
          1 + row * regColStride R + (regColStride R - 1) by omega] at hwalk
      rw [hwalk]
      obtain ⟨rem'', hrem''⟩ := Nat.exists_eq_succ_of_ne_zero
        (by omega : rem' - (regColStride R - 2) ≠ 0)
      rw [hrem'']
      have hkL : 1 + row * regColStride R + (regColStride R - 1) < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := regColStride R - 1)
          (le_of_lt hrowLt) (by omega)
        rw [hU] at hT; omega
      have htrL : compileWordInstr prog.length pc ins (base + 1 + (regColStride R - 2))
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩) =
          ⟨wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩,
            TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩ := by
        rw [hsub (base + 1 + (regColStride R - 2)) (by omega) (by omega)]
        unfold subWalkToMem; dsimp only
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      have hmL : 1 + row * regColStride R + (regColStride R - 1) < T := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := regColStride R - 1)
          (le_of_lt hrowLt) (by omega)
        rw [hU] at hT; omega
      rw [runVM_subStep prog hr dataBits M witBits wLen rem'' pc (base + 1 + (regColStride R - 2))
        dh wh (1 + row * regColStride R + (regColStride R - 1)) wt hpc (by omega) ins hins hkL
        ⟨wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩ htrL.symm
        dh wh (1 + (row + 1) * regColStride R)
        (stepHead_stay _ _) (stepHead_stay _ _)
        (by rw [stepHead_right hmL]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)]
      dsimp only
      have hupL : Function.update wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩
          (wt ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩) = wt := by
        ext i; by_cases hi : i = ⟨1 + row * regColStride R + (regColStride R - 1), hkL⟩ <;>
          simp [Function.update, hi]
      rw [hupL]
      have hih := ih (row + 1) rem'' (by omega)
        (by rw [show W - (row + 1) = d' by omega]; omega) (by omega)
      rw [hih, Nat.add_mul, Nat.one_mul]
      congr 1; omega
    · intro i hi ds ws wks
      rw [hsub (base + 1 + i) (by omega) (by omega)]
      unfold subWalkToMem; dsimp only
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      congr 1; omega
    · have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := regColStride R - 1)
        (le_of_lt hrowLt) (by omega)
      rw [hU] at hT; omega
    · omega

theorem runVM_subAdvMark {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base onHit onDone : ℕ} (hpc : pc < prog.length)
    (hbase : base + 2 * regColStride R + 2 ≤ wordStride R)
    (_hhit : onHit < wordStride R) (_hdn : onDone < wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (row : ℕ)
    (hinv : WordTapeExtInv W regs mem (some row) mMark wt)
    (hR : 1 ≤ R) (hW : 1 ≤ W) (hrow : row < W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 2 * regColStride R + 2 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subAdvMark R prog.length pc base onHit onDone s wks)
    (dh wh rem : ℕ) (hrem : regColStride R + 2 ≤ rem) :
    let mRow' := if row + 1 < W then some (row + 1) else none
    let targetSub := if row + 1 < W then onHit else onDone
    let targetHead := if row + 1 < W then 1 + (row + 1) * regColStride R + (R + 1)
      else 1 + W * regColStride R
    let steps := if row + 1 < W then regColStride R + 2 else 2
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeExtInv W regs mem mRow' mMark wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + base, dh, wh, 1 + row * regColStride R + (R + 1), wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - steps)
        ⟨pc * wordStride R + targetSub, dh, wh, targetHead, wt'⟩ := by
  have hC : regColStride R = R + 2 := rfl
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hk0 : 1 + row * regColStride R + (R + 1) < T + 1 := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
      (le_of_lt hrow) (by omega)
    rw [hU] at hT; omega
  have hread0 : wt ⟨1 + row * regColStride R + (R + 1), hk0⟩ = WorkSym.one := by
    have hr := workTapeExtInv_read_reg hinv hW (row := row) (col := R + 1)
      (le_of_lt hrow) (by omega) hk0
    simpa [regBlockSym, hrow] using hr
  have hinv1 : WordTapeExtInv W regs mem none mMark
      (Function.update wt ⟨1 + row * regColStride R + (R + 1), hk0⟩ WorkSym.zero) := by
    apply workTapeExtInv_set_markRow hinv hW hrow false hk0
    intro rw _; by_cases h : rw = row
    · simp [h]
    · simp [Ne.symm h]
  set wt1 := Function.update wt ⟨1 + row * regColStride R + (R + 1), hk0⟩ WorkSym.zero
  obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have htr0 : compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh) (wt ⟨1 + row * regColStride R + (R + 1), hk0⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + regColStride R + 1)⟩ := by
    rw [hsub base (le_refl _) (by omega), hread0]
    unfold subAdvMark; simp
  have hm0 : 1 + row * regColStride R + (R + 1) < T := by
    have := regCell_lt_memStart (R := R) (W := W) (row := row) (col := R + 1)
      (le_of_lt hrow) (by omega)
    rw [hU] at hT; omega
  have hstep0 := runVM_subStep prog hr dataBits M witBits wLen rem' pc base dh wh
    (1 + row * regColStride R + (R + 1)) wt hpc (by omega) ins hins hk0
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
      pc * wordStride R + (base + regColStride R + 1)⟩ htr0.symm dh wh
    (1 + (row + 1) * regColStride R) (stepHead_stay _ _) (stepHead_stay _ _)
    (by rw [stepHead_right hm0]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)
  by_cases hnextR : row + 1 < W
  · obtain ⟨rem'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem' ≠ 0)
    have hk1 : 1 + (row + 1) * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := 0)
        (le_of_lt hnextR) (by omega)
      rw [hU] at hT; omega
    have hread1 : wt1 ⟨1 + (row + 1) * regColStride R, hk1⟩ = WorkSym.one := by
      have hr := workTapeExtInv_read_reg hinv1 hW (row := row + 1) (col := 0)
        (le_of_lt hnextR) (by omega) hk1
      simpa [regBlockSym, hnextR] using hr
    have htr1 : compileWordInstr prog.length pc ins (base + regColStride R + 1)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt1 ⟨1 + (row + 1) * regColStride R, hk1⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + regColStride R + 2)⟩ := by
      rw [hsub (base + regColStride R + 1) (by omega) (by omega), hread1]
      unfold subAdvMark; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by decide), if_pos rfl]
    have hm1 : 1 + (row + 1) * regColStride R < T := by
      have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := 0)
        (le_of_lt hnextR) (by omega)
      rw [hU] at hT; omega
    have hstep1 := runVM_subStep prog hr dataBits M witBits wLen rem'' pc
      (base + regColStride R + 1) dh wh (1 + (row + 1) * regColStride R) wt1 hpc
      (by omega) ins hins hk1
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + regColStride R + 2)⟩ htr1.symm dh wh
      (1 + (row + 1) * regColStride R + 1) (stepHead_stay _ _) (stepHead_stay _ _)
      (stepHead_right hm1)
    have hup1 : Function.update wt1 ⟨1 + (row + 1) * regColStride R, hk1⟩ WorkSym.one = wt1 := by
      ext i; by_cases hi : i = ⟨1 + (row + 1) * regColStride R, hk1⟩
      · subst hi; simp [Function.update, hread1]
      · simp [Function.update, hi]
    rw [hup1] at hstep1
    have hwalk := runVM_walkRight_seq prog hr dataBits M witBits wLen hpc ins hins R
      (fun i => base + regColStride R + 2 + i) (fun i hi => by omega) ?_ dh wh
      (1 + (row + 1) * regColStride R + 1) rem'' ?_ ?_ wt1
    · have hk2 : 1 + (row + 1) * regColStride R + (R + 1) < T + 1 := by
        have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := R + 1)
          (le_of_lt hnextR) (by omega)
        rw [hU] at hT; omega
      have hinv2 : WordTapeExtInv W regs mem (some (row + 1)) mMark
          (Function.update wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hk2⟩ WorkSym.one) := by
        apply workTapeExtInv_set_markRow hinv1 hW hnextR true hk2
        intro rw _; by_cases h : rw = row + 1
        · simp [h]
        · simp [h, Ne.symm h]
      refine ⟨Function.update wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hk2⟩ WorkSym.one,
        ?_, ?_⟩
      · simp only [hnextR, ↓reduceIte]; exact hinv2
      obtain ⟨rem3, hrem3⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem'' - R ≠ 0)
      obtain ⟨rem4, hrem4⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem3 ≠ 0)
      have htrStay : compileWordInstr prog.length pc ins (base + regColStride R + 2 + R)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hk2⟩) =
          ⟨wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hk2⟩,
            TapeMove.stay, TapeMove.stay, TapeMove.stay,
            pc * wordStride R + (base + 2 * regColStride R + 1)⟩ := by
        rw [hsub (base + regColStride R + 2 + R) (by omega) (by omega)]
        unfold subAdvMark; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), if_neg (by omega)]
      have htrHit : compileWordInstr prog.length pc ins (base + 2 * regColStride R + 1)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hk2⟩) =
          ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay,
            pc * wordStride R + onHit⟩ := by
        rw [hsub (base + 2 * regColStride R + 1) (by omega) (by omega)]
        unfold subAdvMark; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
      have hstepStay := runVM_subStep prog hr dataBits M witBits wLen rem3 pc
        (base + regColStride R + 2 + R) dh wh (1 + (row + 1) * regColStride R + (R + 1)) wt1
        hpc (by omega) ins hins hk2
        ⟨wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hk2⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.stay,
          pc * wordStride R + (base + 2 * regColStride R + 1)⟩ htrStay.symm dh wh
        (1 + (row + 1) * regColStride R + (R + 1))
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
      have hupStay : Function.update wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hk2⟩
          (wt1 ⟨1 + (row + 1) * regColStride R + (R + 1), hk2⟩) = wt1 := by
        ext i; by_cases hi : i = ⟨1 + (row + 1) * regColStride R + (R + 1), hk2⟩ <;>
          simp [Function.update, hi]
      rw [hupStay] at hstepStay
      have hstepHit := runVM_subStep prog hr dataBits M witBits wLen rem4 pc
        (base + 2 * regColStride R + 1) dh wh (1 + (row + 1) * regColStride R + (R + 1)) wt1
        hpc (by omega) ins hins hk2
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.stay, pc * wordStride R + onHit⟩
        htrHit.symm dh wh (1 + (row + 1) * regColStride R + (R + 1))
        (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
      dsimp only at hstep0 hstep1 hstepStay hstepHit
      rw [Nat.add_zero, show 1 + (row + 1) * regColStride R + 1 + R =
        1 + (row + 1) * regColStride R + (R + 1) by omega] at hwalk
      simp only [hnextR, ↓reduceIte]
      rw [hstep0, hstep1, hwalk]
      rw [show rem'' - R = rem3 + 1 by omega, hstepStay, hrem4, hstepHit]
      congr 1; omega
    · intro i hi ds ws wks
      rw [hsub (base + regColStride R + 2 + i) (by omega) (by omega)]
      unfold subAdvMark; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), if_pos (by omega)]
      congr 1; omega
    · have := regCell_lt_memStart (R := R) (W := W) (row := row + 1) (col := R + 1)
        (le_of_lt hnextR) (by omega)
      rw [hU] at hT; omega
    · omega
  · have hrowEnd : row + 1 = W := by omega
    obtain ⟨rem'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem' ≠ 0)
    have hk1 : 1 + W * regColStride R < T + 1 := by
      have := regCell_lt_memStart (R := R) (W := W) (row := W) (col := 0) (le_refl W) (by omega)
      rw [hU] at hT; omega
    have hread1 : wt1 ⟨1 + W * regColStride R, hk1⟩ = WorkSym.zero := by
      have hr := workTapeExtInv_read_reg hinv1 hW (row := W) (col := 0) (le_refl W) (by omega) hk1
      simpa [regBlockSym] using hr
    have htr1 : compileWordInstr prog.length pc ins (base + regColStride R + 1)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt1 ⟨1 + W * regColStride R, hk1⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.stay,
          pc * wordStride R + onDone⟩ := by
      rw [hsub (base + regColStride R + 1) (by omega) (by omega), hread1]
      unfold subAdvMark; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_pos rfl]
    have hstep1 := runVM_subStep prog hr dataBits M witBits wLen rem'' pc
      (base + regColStride R + 1) dh wh (1 + W * regColStride R) wt1 hpc (by omega) ins hins hk1
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.stay, pc * wordStride R + onDone⟩
      htr1.symm dh wh (1 + W * regColStride R)
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_stay _ _)
    have hup1 : Function.update wt1 ⟨1 + W * regColStride R, hk1⟩ WorkSym.zero = wt1 := by
      ext i; by_cases hi : i = ⟨1 + W * regColStride R, hk1⟩
      · subst hi; simp [Function.update, hread1]
      · simp [Function.update, hi]
    rw [hup1] at hstep1
    dsimp only at hstep0 hstep1
    rw [hrowEnd] at hstep0
    refine ⟨wt1, ?_, ?_⟩
    · simp only [hnextR, ↓reduceIte]; exact hinv1
    simp only [hnextR, ↓reduceIte]
    rw [show rem''.succ.succ - 2 = rem'' by omega]
    rw [hstep0, hstep1]

private lemma memCell_read_of_inv {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) (hW : 1 ≤ W)
    {idx tok sub : ℕ} (hidx : idx < mem.length) (htok : tok < W + 1) (hsub : sub < 3)
    (hk : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + sub) < T + 1) :
    wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + sub), hk⟩ =
      memCellSym W mem mMark (idx * (3 * (W + 1)) + tok * 3 + sub) :=
  workTapeExtInv_read_mem hinv hW (memOff_lt hidx htok hsub) hk

private lemma memCellSym_at {W : ℕ} (mem : List ℕ) (mMark : ℕ → ℕ → Bool)
    {idx tok sub : ℕ} (hidx : idx < mem.length) (htok : tok < W + 1) (hsub : sub < 3) :
    memCellSym W mem mMark (idx * (3 * (W + 1)) + tok * 3 + sub) =
      if tok = 0 then
        if sub = 0 then WorkSym.one
        else if sub = 1 then boolToWorkSym (mMark idx 0)
        else WorkSym.zero
      else
        if sub = 0 then WorkSym.zero
        else if sub = 1 then boolToWorkSym (mMark idx tok)
        else boolToWorkSym (mem[idx].testBit (tok - 1)) := by
  have hdec := memOff_decomp htok hsub (idx := idx)
  dsimp only at hdec
  unfold memCellSym; dsimp only
  simp only [hdec.1, hdec.2.1, hdec.2.2, hidx, ↓reduceDIte]
  by_cases htok0 : tok = 0 <;> rcases sub with _ | _ | _ <;> simp [htok0]

private lemma runVM_subMemAccess_skipToks {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base : ℕ} (mode : Fin 3) (on0 on1 : ℕ) (hpc : pc < prog.length)
    (hbase : base + 10 ≤ wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 10 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subMemAccess R prog.length pc base mode on0 on1 s wks)
    (idx : ℕ) (hidx : idx < mem.length) (dh wh : ℕ)
    (tok goalTok rem : ℕ) (ht0 : 1 ≤ tok) (hle : tok ≤ goalTok) (hgoal : goalTok ≤ W)
    (hmark : ∀ t, tok ≤ t → t < goalTok → mMark idx t = true)
    (hrem : (goalTok - tok) * 3 ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + (base + 5), dh, wh,
        memStartCell R W + (idx * (3 * (W + 1)) + tok * 3), wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (goalTok - tok) * 3)
      ⟨pc * wordStride R + (base + 5), dh, wh,
        memStartCell R W + (idx * (3 * (W + 1)) + goalTok * 3), wt⟩ := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  induction hd : (goalTok - tok) generalizing tok rem with
  | zero =>
    have heq : tok = goalTok := by omega
    subst heq; simp
  | succ d' ih =>
    have hlt : tok < goalTok := by omega
    have htokW : tok < W + 1 := by omega
    rw [hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    obtain ⟨r1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r0 ≠ 0)
    obtain ⟨r2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 ≠ 0)
    have hoff0 := memOff_lt (W := W) hidx htokW (by omega : 0 < 3)
    have hoff1 := memOff_lt (W := W) hidx htokW (by omega : 1 < 3)
    have hoff2 := memOff_lt (W := W) hidx htokW (by omega : 2 < 3)
    have hk0 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0) < T + 1 := by omega
    have hk1 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1) < T + 1 := by omega
    have hk2 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2) < T + 1 := by omega
    have hm0 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0) < T := by omega
    have hm1 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1) < T := by omega
    have hm2 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2) < T := by omega
    have hr0 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0), hk0⟩ =
        WorkSym.zero := by
      rw [memCell_read_of_inv hinv hW hidx htokW (by omega) hk0,
        memCellSym_at mem mMark hidx htokW (by omega)]
      simp [show tok ≠ 0 by omega]
    have hr1 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1), hk1⟩ =
        WorkSym.one := by
      rw [memCell_read_of_inv hinv hW hidx htokW (by omega) hk1,
        memCellSym_at mem mMark hidx htokW (by omega)]
      simp [show tok ≠ 0 by omega, hmark tok (le_refl _) hlt, boolToWorkSym]
    have htr5 : compileWordInstr prog.length pc ins (base + 5) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0), hk0⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 6)⟩ := by
      rw [hsub (base + 5) (by omega) (by omega), hr0]; unfold subMemAccess; simp
    have htr6 : compileWordInstr prog.length pc ins (base + 6) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1), hk1⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 8)⟩ := by
      rw [hsub (base + 6) (by omega) (by omega), hr1]; unfold subMemAccess; simp
    have htr8 : compileWordInstr prog.length pc ins (base + 8) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) =
        ⟨wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 5)⟩ := by
      rw [hsub (base + 8) (by omega) (by omega)]; unfold subMemAccess; simp
    have hstep5 := runVM_subStep prog hr dataBits M witBits wLen (r2.succ + 1) pc (base + 5)
      dh wh (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0)) wt hpc (by omega) ins
      hins hk0 ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 6)⟩ htr5.symm dh wh
      (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have hup0 : Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0), hk0⟩
        WorkSym.zero = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0), hk0⟩
      · subst hi; rw [Function.update_self, hr0]
      · rw [Function.update_of_ne hi]
    rw [hup0] at hstep5
    have hstep6 := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1) pc (base + 6)
      dh wh (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1)) wt hpc (by omega) ins
      hins hk1 ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 8)⟩ htr6.symm dh wh
      (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm1)
    have hup1 : Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
        WorkSym.one = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
      · subst hi; rw [Function.update_self, hr1]
      · rw [Function.update_of_ne hi]
    rw [hup1] at hstep6
    have hstep8 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (base + 8)
      dh wh (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2)) wt hpc (by omega) ins
      hins hk2 ⟨wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 5)⟩
      htr8.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + (tok + 1) * 3))
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_right hm2]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)
    have hup2 : Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩
        (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hup2] at hstep8
    dsimp only at hstep5 hstep6 hstep8
    simp only [Nat.add_zero] at hstep5
    rw [show r2.succ.succ.succ = r2 + 3 by omega, hstep5,
      show r2.succ + 1 = r2 + 1 + 1 by omega, hstep6, hstep8]
    have hih := ih (tok + 1) r2 (by omega) (by omega)
      (fun t ht1 ht2 => hmark t (by omega) ht2) (by omega) (by omega)
    rw [hih]
    congr 1; omega

private lemma runVM_subMemAccess_skipWordToks {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base : ℕ} (mode : Fin 3) (on0 on1 : ℕ) (hpc : pc < prog.length)
    (hbase : base + 10 ≤ wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 10 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subMemAccess R prog.length pc base mode on0 on1 s wks)
    (j : ℕ) (hj : j < mem.length) (dh wh tok rem : ℕ)
    (ht0 : 1 ≤ tok) (htW : tok ≤ W + 1) (hrem : (W + 1 - tok) * 3 ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + base, dh, wh,
        memStartCell R W + (j * (3 * (W + 1)) + tok * 3), wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (W + 1 - tok) * 3)
      ⟨pc * wordStride R + base, dh, wh,
        memStartCell R W + (j + 1) * (3 * (W + 1)), wt⟩ := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  induction hd : (W + 1 - tok) generalizing tok rem with
  | zero =>
    have heq : tok = W + 1 := by omega
    subst heq
    simp only [Nat.zero_mul, Nat.sub_zero]
    congr 2; rw [Nat.add_mul j 1, Nat.one_mul]; omega
  | succ d' ih =>
    have htokW : tok < W + 1 := by omega
    rw [hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    obtain ⟨r1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r0 ≠ 0)
    obtain ⟨r2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 ≠ 0)
    have hoff0 := memOff_lt (W := W) hj htokW (by omega : 0 < 3)
    have hoff1 := memOff_lt (W := W) hj htokW (by omega : 1 < 3)
    have hoff2 := memOff_lt (W := W) hj htokW (by omega : 2 < 3)
    have hk0 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0) < T + 1 := by omega
    have hk1 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1) < T + 1 := by omega
    have hk2 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2) < T + 1 := by omega
    have hm0 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0) < T := by omega
    have hm1 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1) < T := by omega
    have hm2 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2) < T := by omega
    have hr0 : wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0), hk0⟩ = WorkSym.zero := by
      rw [memCell_read_of_inv hinv hW hj htokW (by omega) hk0,
        memCellSym_at mem mMark hj htokW (by omega)]
      simp [show tok ≠ 0 by omega]
    have htr0 : compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0), hk0⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 2)⟩ := by
      rw [hsub base (le_refl _) (by omega), hr0]; unfold subMemAccess; simp
    have htr2 : compileWordInstr prog.length pc ins (base + 2) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩) =
        ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 3)⟩ := by
      rw [hsub (base + 2) (by omega) (by omega)]; unfold subMemAccess; simp
    have htr3 : compileWordInstr prog.length pc ins (base + 3) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) =
        ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩ := by
      rw [hsub (base + 3) (by omega) (by omega)]; unfold subMemAccess; simp
    have hstep0 := runVM_subStep prog hr dataBits M witBits wLen (r2.succ + 1) pc base dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0)) wt hpc (by omega) ins hins hk0
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 2)⟩
      htr0.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have hup0 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0), hk0⟩
        WorkSym.zero = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0), hk0⟩
      · subst hi; rw [Function.update_self, hr0]
      · rw [Function.update_of_ne hi]
    rw [hup0] at hstep0
    have hstep2 := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1) pc (base + 2) dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1)) wt hpc (by omega) ins hins hk1
      ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 3)⟩
      htr2.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm1)
    have hup1 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩) = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hup1] at hstep2
    have hstep3 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (base + 3) dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2)) wt hpc (by omega) ins hins hk2
      ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩
      htr3.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + (tok + 1) * 3))
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_right hm2]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)
    have hup2 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hup2] at hstep3
    dsimp only at hstep0 hstep2 hstep3
    simp only [Nat.add_zero] at hstep0
    rw [show r2.succ.succ.succ = r2 + 3 by omega, hstep0,
      show r2.succ + 1 = r2 + 1 + 1 by omega, hstep2, hstep3]
    have hih := ih (tok + 1) r2 (by omega) (by omega) (by omega) (by omega)
    rw [hih]; congr 1; omega

private lemma runVM_subMemAccess_skipWords {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base : ℕ} (mode : Fin 3) (on0 on1 : ℕ) (hpc : pc < prog.length)
    (hbase : base + 10 ≤ wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 10 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subMemAccess R prog.length pc base mode on0 on1 s wks)
    (dh wh j goalIdx rem : ℕ) (hgoal : goalIdx < mem.length) (hle : j ≤ goalIdx)
    (hzero : ∀ k, j ≤ k → k < goalIdx → mMark k 0 = false)
    (hrem : (goalIdx - j) * (3 * (W + 1)) ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + base, dh, wh, memStartCell R W + j * (3 * (W + 1)), wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R) (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen
      (rem - (goalIdx - j) * (3 * (W + 1)))
      ⟨pc * wordStride R + base, dh, wh, memStartCell R W + goalIdx * (3 * (W + 1)), wt⟩ := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  induction hd : (goalIdx - j) generalizing j rem with
  | zero =>
    have heq : j = goalIdx := by omega
    subst heq; simp
  | succ d' ih =>
    have hj : j < mem.length := by omega
    rw [hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    obtain ⟨r1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r0 ≠ 0)
    obtain ⟨r2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 ≠ 0)
    have hoff0 := memOff_lt (W := W) (tok := 0) hj (by omega) (by omega : 0 < 3)
    have hoff1 := memOff_lt (W := W) (tok := 0) hj (by omega) (by omega : 1 < 3)
    have hoff2 := memOff_lt (W := W) (tok := 0) hj (by omega) (by omega : 2 < 3)
    have hk0 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0) < T + 1 := by omega
    have hk1 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1) < T + 1 := by omega
    have hk2 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2) < T + 1 := by omega
    have hm0 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0) < T := by omega
    have hm1 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1) < T := by omega
    have hm2 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2) < T := by omega
    have hr0 : wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0), hk0⟩ = WorkSym.one := by
      rw [memCell_read_of_inv hinv hW hj (by omega) (by omega) hk0,
        memCellSym_at mem mMark hj (by omega) (by omega)]
      simp
    have hr1 : wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1), hk1⟩ = WorkSym.zero := by
      rw [memCell_read_of_inv hinv hW hj (by omega) (by omega) hk1,
        memCellSym_at mem mMark hj (by omega) (by omega)]
      simp [hzero j (le_refl _) (by omega), boolToWorkSym]
    have htr0 : compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0), hk0⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 1)⟩ := by
      rw [hsub base (le_refl _) (by omega), hr0]; unfold subMemAccess; simp
    have htr1 : compileWordInstr prog.length pc ins (base + 1) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1), hk1⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 3)⟩ := by
      rw [hsub (base + 1) (by omega) (by omega), hr1]; unfold subMemAccess; simp
    have htr3 : compileWordInstr prog.length pc ins (base + 3) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩) =
        ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩ := by
      rw [hsub (base + 3) (by omega) (by omega)]; unfold subMemAccess; simp
    have hstep0 := runVM_subStep prog hr dataBits M witBits wLen (r2.succ + 1) pc base dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0)) wt hpc (by omega) ins hins hk0
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 1)⟩
      htr0.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have hup0 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0), hk0⟩
        WorkSym.one = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0), hk0⟩
      · subst hi; rw [Function.update_self, hr0]
      · rw [Function.update_of_ne hi]
    rw [hup0] at hstep0
    have hstep1 := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1) pc (base + 1) dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1)) wt hpc (by omega) ins hins hk1
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 3)⟩
      htr1.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm1)
    have hup1 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1), hk1⟩
        WorkSym.zero = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1), hk1⟩
      · subst hi; rw [Function.update_self, hr1]
      · rw [Function.update_of_ne hi]
    rw [hup1] at hstep1
    have hstep3 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (base + 3) dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2)) wt hpc (by omega) ins hins hk2
      ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩
      htr3.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + 1 * 3))
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_right hm2]; congr 1)
    have hup2 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩) = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hup2] at hstep3
    dsimp only at hstep0 hstep1 hstep3
    simp only [Nat.zero_mul, Nat.add_zero] at hstep0 hstep1 hstep3
    rw [show r2.succ.succ.succ = r2 + 3 by omega, hstep0,
      show r2.succ + 1 = r2 + 1 + 1 by omega, hstep1, hstep3]
    have hskip := runVM_subMemAccess_skipWordToks prog hr dataBits M witBits wLen mode on0 on1
      hpc hbase ins hins regs mem mRow mMark wt hinv hW hT hsub j hj dh wh 1 r2
      (le_refl _) (by omega) (by omega)
    rw [show W + 1 - 1 = W by omega] at hskip
    rw [hskip]
    have hih := ih (j + 1) (r2 - W * 3) (by omega) (fun k hk1 hk2 => hzero k (by omega) hk2)
      (by rw [show goalIdx - (j + 1) = d' by omega]; omega) (by omega)
    rw [hih]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega

/-- Set or clear bit `row` of `x`. -/
def setBitNat (x row : ℕ) (b : Bool) : ℕ :=
  if x.testBit row = b then x else x ^^^ 2 ^ row

lemma setBitNat_lt {W x row : ℕ} (hx : x < 2 ^ W) (hrow : row < W) (b : Bool) :
    setBitNat x row b < 2 ^ W := by
  unfold setBitNat
  split_ifs
  · exact hx
  · exact Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by omega) hrow)

lemma setBitNat_testBit {x row c : ℕ} (b : Bool) :
    (setBitNat x row b).testBit c = if c = row then b else x.testBit c := by
  unfold setBitNat
  by_cases h : x.testBit row = b
  · rw [if_pos h]
    by_cases hc : c = row
    · subst hc; simp [h]
    · simp [hc]
  · rw [if_neg h, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hc : c = row
    · subst hc
      cases hb : b <;> cases hx : x.testBit c <;> simp_all
    · have hne : decide (row = c) = false := decide_eq_false (Ne.symm hc)
      rw [if_neg hc]; simp [hne]

lemma workTapeExtInv_congr_mMark {T R W : ℕ} {regs : Fin R → ℕ} {mem : List ℕ}
    {mRow : Option ℕ} {mMark1 mMark2 : ℕ → ℕ → Bool} {wt : Fin (T + 1) → WorkSym}
    (hinv : WordTapeExtInv W regs mem mRow mMark1 wt)
    (heq : ∀ j t, j < mem.length → t < W + 1 → mMark1 j t = mMark2 j t) :
    WordTapeExtInv W regs mem mRow mMark2 wt := by
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
    hinv.2.2.2.2.2.1, ?_, hinv.2.2.2.2.2.2.2⟩
  intro off hk hW hoff
  rw [workTapeExtInv_read_mem hinv hW hoff hk]
  unfold memCellSym
  have hpos : 0 < 3 * (W + 1) := by omega
  have hj : off / (3 * (W + 1)) < mem.length := by
    rw [Nat.div_lt_iff_lt_mul hpos]; exact hoff
  have ht : off % (3 * (W + 1)) / 3 < W + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (W + 1) 3]
    exact Nat.mod_lt _ hpos
  dsimp only
  rw [dif_pos hj, dif_pos hj]
  by_cases ht0 : off % (3 * (W + 1)) / 3 = 0
  · rw [if_pos ht0, if_pos ht0]
    simp [heq _ 0 hj (by omega)]
  · rw [if_neg ht0, if_neg ht0]
    simp [heq _ _ hj ht]

theorem runVM_subMemAccess {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base : ℕ} (mode : Fin 3) (on0 on1 : ℕ) (hpc : pc < prog.length)
    (hbase : base + 10 ≤ wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 10 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subMemAccess R prog.length pc base mode on0 on1 s wks)
    (idx row : ℕ) (hidx : idx < mem.length) (hrow : row < W)
    (hzero : ∀ k < idx, mMark k 0 = false) (hmark0 : mMark idx 0 = true)
    (hmark : ∀ t, 1 ≤ t → t < row + 1 → mMark idx t = true)
    (hunmark : mMark idx (row + 1) = false)
    (dh wh rem : ℕ) (hrem : idx * (3 * (W + 1)) + (row + 2) * 3 ≤ rem) :
    let bit := (mem[idx]'hidx).testBit row
    let mMark' := fun j t => if j = idx ∧ t = row + 1 then true else mMark j t
    let mem' := if mode = 0 then mem else
      mem.set idx (setBitNat (mem[idx]'hidx) row (decide (mode = 2)))
    let targetSub := if mode = 0 then (if bit then on1 else on0) else on0
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeExtInv W regs mem' mRow mMark' wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + base, dh, wh, memStartCell R W, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - (idx * (3 * (W + 1)) + (row + 2) * 3))
        ⟨pc * wordStride R + targetSub, dh, wh,
          memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1), wt'⟩ := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hskipW := runVM_subMemAccess_skipWords prog hr dataBits M witBits wLen mode on0 on1
    hpc hbase ins hins regs mem mRow mMark wt hinv hW hT hsub dh wh 0 idx rem hidx
    (Nat.zero_le _) (fun k _ hk => hzero k hk) (by rw [Nat.sub_zero]; omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hskipW
  rw [hskipW]
  set rem1 := rem - idx * (3 * (W + 1))
  have hrem1 : (row + 2) * 3 ≤ rem1 := by dsimp [rem1]; omega
  obtain ⟨ra, hra⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 ≠ 0)
  obtain ⟨rb, hrb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ra ≠ 0)
  obtain ⟨rc, hrc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rb ≠ 0)
  have h00 := memOff_lt (W := W) (tok := 0) hidx (by omega) (by omega : 0 < 3)
  have h01 := memOff_lt (W := W) (tok := 0) hidx (by omega) (by omega : 1 < 3)
  have h02 := memOff_lt (W := W) (tok := 0) hidx (by omega) (by omega : 2 < 3)
  have hk00 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0) < T + 1 := by omega
  have hk01 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1) < T + 1 := by omega
  have hk02 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2) < T + 1 := by omega
  have hm00 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0) < T := by omega
  have hm01 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1) < T := by omega
  have hm02 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2) < T := by omega
  have hr00 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0), hk00⟩ =
      WorkSym.one := by
    rw [memCell_read_of_inv hinv hW hidx (by omega) (by omega) hk00,
      memCellSym_at mem mMark hidx (by omega) (by omega)]
    simp
  have hr01 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1), hk01⟩ =
      WorkSym.one := by
    rw [memCell_read_of_inv hinv hW hidx (by omega) (by omega) hk01,
      memCellSym_at mem mMark hidx (by omega) (by omega)]
    simp [hmark0, boolToWorkSym]
  have hr02 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩ =
      WorkSym.zero := by
    rw [memCell_read_of_inv hinv hW hidx (by omega) (by omega) hk02,
      memCellSym_at mem mMark hidx (by omega) (by omega)]
    simp
  have htr0 := show compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0), hk00⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 1)⟩ by
    rw [hsub base (le_refl _) (by omega), hr00]; unfold subMemAccess; simp
  have htr1 := show compileWordInstr prog.length pc ins (base + 1) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1), hk01⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 4)⟩ by
    rw [hsub (base + 1) (by omega) (by omega), hr01]; unfold subMemAccess; simp
  have htr4 := show compileWordInstr prog.length pc ins (base + 4) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 5)⟩ by
    rw [hsub (base + 4) (by omega) (by omega), hr02]; unfold subMemAccess; simp
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen ra pc base dh wh
    (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0)) wt hpc (by omega) ins hins hk00
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 1)⟩
    htr0.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1))
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm00)
  have hu0 : Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0), hk00⟩
      WorkSym.one = wt := by
    ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0), hk00⟩
    · subst hi; rw [Function.update_self, hr00]
    · rw [Function.update_of_ne hi]
  rw [hu0] at hst0
  have hst1 := runVM_subStep prog hr dataBits M witBits wLen rb pc (base + 1) dh wh
    (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1)) wt hpc (by omega) ins hins hk01
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 4)⟩
    htr1.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2))
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm01)
  have hu1 : Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1), hk01⟩
      WorkSym.one = wt := by
    ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1), hk01⟩
    · subst hi; rw [Function.update_self, hr01]
    · rw [Function.update_of_ne hi]
  rw [hu1] at hst1
  have hst4 := runVM_subStep prog hr dataBits M witBits wLen rc pc (base + 4) dh wh
    (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2)) wt hpc (by omega) ins hins hk02
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 5)⟩
    htr4.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + 1 * 3))
    (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hm02]; congr 1)
  have hu2 : Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩
      WorkSym.zero = wt := by
    ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩
    · subst hi; rw [Function.update_self, hr02]
    · rw [Function.update_of_ne hi]
  rw [hu2] at hst4
  dsimp only at hst0 hst1 hst4
  simp only [Nat.zero_mul, Nat.add_zero] at hst0 hst1 hst4
  have hskipT := runVM_subMemAccess_skipToks prog hr dataBits M witBits wLen mode on0 on1
    hpc hbase ins hins regs mem mRow mMark wt hinv hW hT hsub idx hidx dh wh 1 (row + 1) rc
    (le_refl _) (by omega) (by omega) hmark (by omega)
  set rem2 := rc - (row + 1 - 1) * 3
  have hrem2 : 3 ≤ rem2 := by dsimp [rem2]; omega
  obtain ⟨r3, hr3⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem2 ≠ 0)
  obtain ⟨r4, hr4⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r3 ≠ 0)
  obtain ⟨r5, hr5⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r4 ≠ 0)
  have ht0 := memOff_lt (W := W) (tok := row + 1) hidx (by omega) (by omega : 0 < 3)
  have ht1 := memOff_lt (W := W) (tok := row + 1) hidx (by omega) (by omega : 1 < 3)
  have ht2 := memOff_lt (W := W) (tok := row + 1) hidx (by omega) (by omega : 2 < 3)
  have hk5 : memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 0) < T + 1 := by omega
  have hk6 : memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1) < T + 1 := by omega
  have hk9 : memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2) < T + 1 := by omega
  have hm5 : memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 0) < T := by omega
  have hm6 : memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1) < T := by omega
  have hr5v : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 0), hk5⟩ =
      WorkSym.zero := by
    rw [memCell_read_of_inv hinv hW hidx (by omega) (by omega) hk5,
      memCellSym_at mem mMark hidx (by omega) (by omega)]
    simp
  have hr6v : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1), hk6⟩ =
      WorkSym.zero := by
    rw [memCell_read_of_inv hinv hW hidx (by omega) (by omega) hk6,
      memCellSym_at mem mMark hidx (by omega) (by omega)]
    simp [hunmark, boolToWorkSym]
  have htr5 : compileWordInstr prog.length pc ins (base + 5) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 0), hk5⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 6)⟩ := by
    rw [hsub (base + 5) (by omega) (by omega), hr5v]; unfold subMemAccess; simp
  have htr6 : compileWordInstr prog.length pc ins (base + 6) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1), hk6⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 9)⟩ := by
    rw [hsub (base + 6) (by omega) (by omega), hr6v]; unfold subMemAccess; simp
  have hst5 := runVM_subStep prog hr dataBits M witBits wLen r3 pc (base + 5) dh wh
    (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 0)) wt hpc (by omega) ins hins hk5
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 6)⟩
    htr5.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1))
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm5)
  have hu5 : Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 0), hk5⟩
      WorkSym.zero = wt := by
    ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 0), hk5⟩
    · subst hi; rw [Function.update_self, hr5v]
    · rw [Function.update_of_ne hi]
  rw [hu5] at hst5
  have hst6 := runVM_subStep prog hr dataBits M witBits wLen r4 pc (base + 6) dh wh
    (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1)) wt hpc (by omega) ins hins hk6
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 9)⟩
    htr6.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2))
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm6)
  set wt1 := Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1), hk6⟩
    WorkSym.one
  have hinv1 : WordTapeExtInv W regs mem mRow
      (fun j t => if j = idx ∧ t = row + 1 then true else mMark j t) wt1 :=
    workTapeExtInv_update_mem_mark hinv hW hidx (by omega) true hk6
  have hr9v : wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩ =
      boolToWorkSym ((mem[idx]'hidx).testBit row) := by
    rw [memCell_read_of_inv hinv1 hW hidx (by omega) (by omega) hk9,
      memCellSym_at mem _ hidx (by omega) (by omega)]
    simp
  have hpos9 : 0 < memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2) := by omega
  dsimp only at hst5 hst6
  simp only [Nat.add_zero] at hst5
  rw [hra, hst0, hrb, hst1, hrc, hst4, hskipT]
  rw [hr3, hst5, hr4, hst6]
  by_cases hmode : mode = 0
  · refine ⟨wt1, ?_, ?_⟩
    · simp only [hmode, ↓reduceIte]; exact hinv1
    simp only [hmode, ↓reduceIte]
    by_cases hbit : (mem[idx]'hidx).testBit row
    · simp only [hbit, ↓reduceIte]
      have htr9 : compileWordInstr prog.length pc ins (base + 9)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩) =
          ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * wordStride R + on1⟩ := by
        rw [hsub (base + 9) (by omega) (by omega), hr9v, hbit]
        unfold subMemAccess; simp [hmode, boolToWorkSym]
      have hst9 := runVM_subStep prog hr dataBits M witBits wLen r5 pc (base + 9) dh wh
        (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2)) wt1 hpc (by omega) ins
        hins hk9 ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + on1⟩ htr9.symm dh wh
        (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1))
        (stepHead_stay _ _) (stepHead_stay _ _)
        (by rw [stepHead_left hpos9]; congr 1)
      have hu9 : Function.update wt1
          ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩ WorkSym.one =
          wt1 := by
        ext i; by_cases hi :
            i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩
        · subst hi; rw [Function.update_self, hr9v, hbit]; rfl
        · rw [Function.update_of_ne hi]
      rw [hu9] at hst9
      dsimp only at hst9
      rw [hr5, hst9]
      congr 1; omega
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      have htr9 : compileWordInstr prog.length pc ins (base + 9)
          (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
          (wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩) =
          ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
            pc * wordStride R + on0⟩ := by
        rw [hsub (base + 9) (by omega) (by omega), hr9v]
        simp only [hbit, boolToWorkSym]; unfold subMemAccess; simp [hmode]
      have hst9 := runVM_subStep prog hr dataBits M witBits wLen r5 pc (base + 9) dh wh
        (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2)) wt1 hpc (by omega) ins
        hins hk9 ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + on0⟩ htr9.symm dh wh
        (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1))
        (stepHead_stay _ _) (stepHead_stay _ _)
        (by rw [stepHead_left hpos9]; congr 1)
      have hu9 : Function.update wt1
          ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩ WorkSym.zero =
          wt1 := by
        ext i; by_cases hi :
            i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩
        · subst hi; rw [Function.update_self, hr9v]; simp [hbit, boolToWorkSym]
        · rw [Function.update_of_ne hi]
      rw [hu9] at hst9
      dsimp only at hst9
      rw [hr5, hst9]
      congr 1; omega
  · have htr9 : compileWordInstr prog.length pc ins (base + 9)
        (readEndmarkedTape dataBits M dh) (readEndmarkedTape witBits wLen wh)
        (wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩) =
        ⟨boolToWorkSym (decide (mode = 2)), TapeMove.stay, TapeMove.stay, TapeMove.left,
          pc * wordStride R + on0⟩ := by
      rw [hsub (base + 9) (by omega) (by omega)]
      unfold subMemAccess; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), if_neg hmode]
      by_cases hm2 : mode = 2
      · simp [hm2, boolToWorkSym]
      · simp [hm2, boolToWorkSym]
    have hst9 := runVM_subStep prog hr dataBits M witBits wLen r5 pc (base + 9) dh wh
      (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2)) wt1 hpc (by omega) ins
      hins hk9 ⟨boolToWorkSym (decide (mode = 2)), TapeMove.stay, TapeMove.stay, TapeMove.left,
        pc * wordStride R + on0⟩ htr9.symm dh wh
      (memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 1))
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_left hpos9]; congr 1)
    have hk9' : memStartCell R W + (idx * (3 * (W + 1)) + (1 + row) * 3 + 2) < T + 1 := by
      rw [Nat.add_comm 1 row]; exact hk9
    have hinv2 := workTapeExtInv_update_mem_bit hinv1 hW hidx hrow (decide (mode = 2)) hk9'
      (setBitNat_lt (hinv1.2.2.1 _ (List.getElem_mem hidx)) hrow _)
      (fun b _ => setBitNat_testBit _)
    set wt2 := Function.update wt1
      ⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩
      (boolToWorkSym (decide (mode = 2)))
    refine ⟨wt2, ?_, ?_⟩
    · simp only [hmode, ↓reduceIte]
      have hfin : (⟨memStartCell R W + (idx * (3 * (W + 1)) + (row + 1) * 3 + 2), hk9⟩ :
            Fin (T + 1)) =
          ⟨memStartCell R W + (idx * (3 * (W + 1)) + (1 + row) * 3 + 2), hk9'⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp only [wt2]
      rw [hfin]
      exact hinv2
    simp only [hmode, ↓reduceIte]
    dsimp only at hst9
    rw [hr5, hst9]
    congr 1; omega

private lemma runVM_subMemUnmark_skipWordToks {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base retDone : ℕ} (hpc : pc < prog.length) (hbase : base + 8 ≤ wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 8 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subMemUnmark R prog.length pc base retDone s wks)
    (j : ℕ) (hj : j < mem.length) (dh wh tok rem : ℕ)
    (ht0 : 1 ≤ tok) (htW : tok ≤ W + 1) (hrem : (W + 1 - tok) * 3 ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + base, dh, wh,
        memStartCell R W + (j * (3 * (W + 1)) + tok * 3), wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen (rem - (W + 1 - tok) * 3)
      ⟨pc * wordStride R + base, dh, wh,
        memStartCell R W + (j + 1) * (3 * (W + 1)), wt⟩ := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  induction hd : (W + 1 - tok) generalizing tok rem with
  | zero =>
    have heq : tok = W + 1 := by omega
    subst heq; simp only [Nat.zero_mul, Nat.sub_zero]
    congr 2; rw [Nat.add_mul j 1, Nat.one_mul]; omega
  | succ d' ih =>
    have htokW : tok < W + 1 := by omega
    rw [hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    obtain ⟨r1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r0 ≠ 0)
    obtain ⟨r2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 ≠ 0)
    have hoff0 := memOff_lt (W := W) hj htokW (by omega : 0 < 3)
    have hoff1 := memOff_lt (W := W) hj htokW (by omega : 1 < 3)
    have hoff2 := memOff_lt (W := W) hj htokW (by omega : 2 < 3)
    have hk0 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0) < T + 1 := by omega
    have hk1 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1) < T + 1 := by omega
    have hk2 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2) < T + 1 := by omega
    have hm0 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0) < T := by omega
    have hm1 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1) < T := by omega
    have hm2 : memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2) < T := by omega
    have hr0 : wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0), hk0⟩ =
        WorkSym.zero := by
      rw [memCell_read_of_inv hinv hW hj htokW (by omega) hk0,
        memCellSym_at mem mMark hj htokW (by omega)]
      simp [show tok ≠ 0 by omega]
    have htr0 : compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0), hk0⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 2)⟩ := by
      rw [hsub base (le_refl _) (by omega), hr0]; unfold subMemUnmark; simp
    have htr2 : compileWordInstr prog.length pc ins (base + 2) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩) =
        ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 3)⟩ := by
      rw [hsub (base + 2) (by omega) (by omega)]; unfold subMemUnmark; simp
    have htr3 : compileWordInstr prog.length pc ins (base + 3) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) =
        ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩ := by
      rw [hsub (base + 3) (by omega) (by omega)]; unfold subMemUnmark; simp
    have hst0 := runVM_subStep prog hr dataBits M witBits wLen (r2.succ + 1) pc base dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0)) wt hpc (by omega) ins hins hk0
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 2)⟩
      htr0.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have hu0 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0), hk0⟩
        WorkSym.zero = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 0), hk0⟩
      · subst hi; rw [Function.update_self, hr0]
      · rw [Function.update_of_ne hi]
    rw [hu0] at hst0
    have hst2 := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1) pc (base + 2) dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1)) wt hpc (by omega) ins hins hk1
      ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 3)⟩
      htr2.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm1)
    have hu1 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩) = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hu1] at hst2
    have hst3 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (base + 3) dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2)) wt hpc (by omega) ins hins hk2
      ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩
      htr3.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + (tok + 1) * 3))
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_right hm2]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)
    have hu2 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + tok * 3 + 2), hk2⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hu2] at hst3
    dsimp only at hst0 hst2 hst3
    simp only [Nat.add_zero] at hst0
    rw [show r2.succ.succ.succ = r2 + 3 by omega, hst0,
      show r2.succ + 1 = r2 + 1 + 1 by omega, hst2, hst3]
    have hih := ih (tok + 1) r2 (by omega) (by omega) (by omega) (by omega)
    rw [hih]; congr 1; omega

private lemma runVM_subMemUnmark_skipWords {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base retDone : ℕ} (hpc : pc < prog.length) (hbase : base + 8 ≤ wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 8 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subMemUnmark R prog.length pc base retDone s wks)
    (dh wh j goalIdx rem : ℕ) (hgoal : goalIdx < mem.length) (hle : j ≤ goalIdx)
    (hzero : ∀ k, j ≤ k → k < goalIdx → mMark k 0 = false)
    (hrem : (goalIdx - j) * (3 * (W + 1)) ≤ rem) :
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen rem
      ⟨pc * wordStride R + base, dh, wh, memStartCell R W + j * (3 * (W + 1)), wt⟩ =
    runVM (r := r) (T := T)
      (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
        (compileWordTrans prog)))
      (prog.length * wordStride R) dataBits M witBits wLen
      (rem - (goalIdx - j) * (3 * (W + 1)))
      ⟨pc * wordStride R + base, dh, wh, memStartCell R W + goalIdx * (3 * (W + 1)), wt⟩ := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  induction hd : (goalIdx - j) generalizing j rem with
  | zero =>
    have heq : j = goalIdx := by omega
    subst heq; simp
  | succ d' ih =>
    have hj : j < mem.length := by omega
    rw [hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    obtain ⟨r1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r0 ≠ 0)
    obtain ⟨r2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 ≠ 0)
    have hoff0 := memOff_lt (W := W) (tok := 0) hj (by omega) (by omega : 0 < 3)
    have hoff1 := memOff_lt (W := W) (tok := 0) hj (by omega) (by omega : 1 < 3)
    have hoff2 := memOff_lt (W := W) (tok := 0) hj (by omega) (by omega : 2 < 3)
    have hk0 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0) < T + 1 := by omega
    have hk1 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1) < T + 1 := by omega
    have hk2 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2) < T + 1 := by omega
    have hm0 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0) < T := by omega
    have hm1 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1) < T := by omega
    have hm2 : memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2) < T := by omega
    have hr0 : wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0), hk0⟩ = WorkSym.one := by
      rw [memCell_read_of_inv hinv hW hj (by omega) (by omega) hk0,
        memCellSym_at mem mMark hj (by omega) (by omega)]
      simp
    have hr1 : wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1), hk1⟩ = WorkSym.zero := by
      rw [memCell_read_of_inv hinv hW hj (by omega) (by omega) hk1,
        memCellSym_at mem mMark hj (by omega) (by omega)]
      simp [hzero j (le_refl _) (by omega), boolToWorkSym]
    have htr0 : compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0), hk0⟩) =
        ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 1)⟩ := by
      rw [hsub base (le_refl _) (by omega), hr0]; unfold subMemUnmark; simp
    have htr1 : compileWordInstr prog.length pc ins (base + 1) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1), hk1⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 3)⟩ := by
      rw [hsub (base + 1) (by omega) (by omega), hr1]; unfold subMemUnmark; simp
    have htr3 : compileWordInstr prog.length pc ins (base + 3) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩) =
        ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩ := by
      rw [hsub (base + 3) (by omega) (by omega)]; unfold subMemUnmark; simp
    have hst0 := runVM_subStep prog hr dataBits M witBits wLen (r2.succ + 1) pc base dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0)) wt hpc (by omega) ins hins hk0
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 1)⟩
      htr0.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have hu0 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0), hk0⟩
        WorkSym.one = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 0), hk0⟩
      · subst hi; rw [Function.update_self, hr0]
      · rw [Function.update_of_ne hi]
    rw [hu0] at hst0
    have hst1 := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1) pc (base + 1) dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1)) wt hpc (by omega) ins hins hk1
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 3)⟩
      htr1.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm1)
    have hu1 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1), hk1⟩
        WorkSym.zero = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 1), hk1⟩
      · subst hi; rw [Function.update_self, hr1]
      · rw [Function.update_of_ne hi]
    rw [hu1] at hst1
    have hst3 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (base + 3) dh wh
      (memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2)) wt hpc (by omega) ins hins hk2
      ⟨wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + base⟩
      htr3.symm dh wh (memStartCell R W + (j * (3 * (W + 1)) + 1 * 3))
      (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hm2]; congr 1)
    have hu2 : Function.update wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩
        (wt ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩) = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (j * (3 * (W + 1)) + 0 * 3 + 2), hk2⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hu2] at hst3
    dsimp only at hst0 hst1 hst3
    simp only [Nat.zero_mul, Nat.add_zero] at hst0 hst1 hst3
    rw [show r2.succ.succ.succ = r2 + 3 by omega, hst0,
      show r2.succ + 1 = r2 + 1 + 1 by omega, hst1, hst3]
    have hskip := runVM_subMemUnmark_skipWordToks prog hr dataBits M witBits wLen hpc hbase ins
      hins regs mem mRow mMark wt hinv hW hT hsub j hj dh wh 1 r2
      (le_refl _) (by omega) (by omega)
    rw [show W + 1 - 1 = W by omega] at hskip
    rw [hskip]
    have hih := ih (j + 1) (r2 - W * 3) (by omega) (fun k hk1 hk2 => hzero k (by omega) hk2)
      (by rw [show goalIdx - (j + 1) = d' by omega]; omega) (by omega)
    rw [hih]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega

private lemma runVM_subMemUnmark_clearToks {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base retDone : ℕ} (hpc : pc < prog.length) (hbase : base + 8 ≤ wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 8 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subMemUnmark R prog.length pc base retDone s wks)
    (idx : ℕ) (hidx : idx < mem.length) (dh wh tok rem : ℕ)
    (ht0 : 1 ≤ tok) (htW : tok ≤ W + 1) (hrem : (W + 1 - tok) * 3 ≤ rem)
    (mMark : ℕ → ℕ → Bool) (wt : Fin (T + 1) → WorkSym)
    (hinv : WordTapeExtInv W regs mem mRow mMark wt) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeExtInv W regs mem mRow
        (fun j t => if j = idx ∧ tok ≤ t ∧ t ≤ W then false else mMark j t) wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + (base + 5), dh, wh,
          memStartCell R W + (idx * (3 * (W + 1)) + tok * 3), wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen (rem - (W + 1 - tok) * 3)
        ⟨pc * wordStride R + (base + 5), dh, wh,
          memStartCell R W + (idx + 1) * (3 * (W + 1)), wt'⟩ := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  induction hd : (W + 1 - tok) generalizing tok rem mMark wt with
  | zero =>
    have heq : tok = W + 1 := by omega
    subst heq
    refine ⟨wt, workTapeExtInv_congr_mMark hinv (fun j t _ ht => ?_), ?_⟩
    · have hcond : ¬ (j = idx ∧ W + 1 ≤ t ∧ t ≤ W) := by omega
      rw [if_neg hcond]
    simp only [Nat.zero_mul, Nat.sub_zero]
    congr 2; rw [Nat.add_mul idx 1, Nat.one_mul]; omega
  | succ d' ih =>
    have htokW : tok < W + 1 := by omega
    rw [hd, Nat.add_mul, Nat.one_mul] at hrem
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    obtain ⟨r1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r0 ≠ 0)
    obtain ⟨r2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r1 ≠ 0)
    have hoff0 := memOff_lt (W := W) hidx htokW (by omega : 0 < 3)
    have hoff1 := memOff_lt (W := W) hidx htokW (by omega : 1 < 3)
    have hoff2 := memOff_lt (W := W) hidx htokW (by omega : 2 < 3)
    have hk0 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0) < T + 1 := by omega
    have hk1 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1) < T + 1 := by omega
    have hk2 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2) < T + 1 := by omega
    have hm0 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0) < T := by omega
    have hm1 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1) < T := by omega
    have hm2 : memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2) < T := by omega
    have hr0 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0), hk0⟩ =
        WorkSym.zero := by
      rw [memCell_read_of_inv hinv hW hidx htokW (by omega) hk0,
        memCellSym_at mem mMark hidx htokW (by omega)]
      simp [show tok ≠ 0 by omega]
    have htr5 : compileWordInstr prog.length pc ins (base + 5) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0), hk0⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 6)⟩ := by
      rw [hsub (base + 5) (by omega) (by omega), hr0]; unfold subMemUnmark; simp
    have hst5 := runVM_subStep prog hr dataBits M witBits wLen (r2.succ + 1) pc (base + 5)
      dh wh (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0)) wt hpc (by omega) ins
      hins hk0 ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 6)⟩ htr5.symm dh wh
      (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm0)
    have hu0 : Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0), hk0⟩
        WorkSym.zero = wt := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 0), hk0⟩
      · subst hi; rw [Function.update_self, hr0]
      · rw [Function.update_of_ne hi]
    rw [hu0] at hst5
    have hr1 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1), hk1⟩ =
        boolToWorkSym (mMark idx tok) := by
      rw [memCell_read_of_inv hinv hW hidx htokW (by omega) hk1,
        memCellSym_at mem mMark hidx htokW (by omega)]
      simp [show tok ≠ 0 by omega]
    have htr6 : compileWordInstr prog.length pc ins (base + 6) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1), hk1⟩) =
        ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
          pc * wordStride R + (base + 7)⟩ := by
      rw [hsub (base + 6) (by omega) (by omega), hr1]
      unfold subMemUnmark
      cases hmk : mMark idx tok <;> simp [boolToWorkSym]
    have hst6 := runVM_subStep prog hr dataBits M witBits wLen (r2 + 1) pc (base + 6)
      dh wh (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1)) wt hpc (by omega) ins
      hins hk1 ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 7)⟩ htr6.symm dh wh
      (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2))
      (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm1)
    set wt1 := Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 1), hk1⟩
      WorkSym.zero
    have hinv1 := workTapeExtInv_update_mem_mark hinv hW hidx htokW false hk1
    have htr7 : compileWordInstr prog.length pc ins (base + 7) (readEndmarkedTape dataBits M dh)
        (readEndmarkedTape witBits wLen wh)
        (wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) =
        ⟨wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩,
          TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 5)⟩ := by
      rw [hsub (base + 7) (by omega) (by omega)]; unfold subMemUnmark; simp
    have hst7 := runVM_subStep prog hr dataBits M witBits wLen r2 pc (base + 7)
      dh wh (memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2)) wt1 hpc (by omega) ins
      hins hk2 ⟨wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 5)⟩
      htr7.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + (tok + 1) * 3))
      (stepHead_stay _ _) (stepHead_stay _ _)
      (by rw [stepHead_right hm2]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)
    have hu2 : Function.update wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩
        (wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩) = wt1 := by
      ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + tok * 3 + 2), hk2⟩
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]
    rw [hu2] at hst7
    rcases ih (tok + 1) r2 (by omega) (by omega) (by omega) _ wt1 hinv1 (by omega) with
      ⟨wt', hinv', heq'⟩
    refine ⟨wt', workTapeExtInv_congr_mMark hinv' (fun j t _ ht => ?_), ?_⟩
    · by_cases hj : j = idx
      · subst hj
        by_cases h1 : t = tok
        · subst h1; simp [show t ≤ W by omega]
        · by_cases h2 : tok + 1 ≤ t
          · simp [h2, show tok ≤ t by omega, show t ≤ W by omega]
          · have hnt : ¬ tok ≤ t := by omega
            simp [h1, h2, hnt]
      · simp [hj]
    dsimp only at hst5 hst6 hst7
    simp only [Nat.add_zero] at hst5
    rw [show r2.succ.succ.succ = r2 + 3 by omega, hst5,
      show r2.succ + 1 = r2 + 1 + 1 by omega, hst6, hst7, heq']
    congr 1; omega

theorem runVM_subMemUnmark {r T R W : ℕ} (prog : List (WordInstr R))
    (hr : progTotalBits (prog.length * wordStride R) ≤ r)
    (dataBits : ℕ → Bool) (M : ℕ) (witBits : ℕ → Bool) (wLen : ℕ)
    {pc base retDone : ℕ} (hpc : pc < prog.length) (hbase : base + 8 ≤ wordStride R)
    (ins : WordInstr R) (hins : prog[pc]? = some ins)
    (regs : Fin R → ℕ) (mem : List ℕ) (mRow : Option ℕ) (mMark : ℕ → ℕ → Bool)
    (wt : Fin (T + 1) → WorkSym) (hinv : WordTapeExtInv W regs mem mRow mMark wt)
    (hW : 1 ≤ W) (hT : usedTapeLen R W mem.length ≤ T)
    (hsub : ∀ s, base ≤ s → s < base + 8 → ∀ ds ws wks,
      compileWordInstr prog.length pc ins s ds ws wks =
        subMemUnmark R prog.length pc base retDone s wks)
    (idx : ℕ) (hidx : idx < mem.length)
    (hzero : ∀ k < idx, mMark k 0 = false) (hmark0 : mMark idx 0 = true)
    (dh wh rem : ℕ) (hrem : (idx + 1) * (3 * (W + 1)) + 1 ≤ rem) :
    ∃ (wt' : Fin (T + 1) → WorkSym),
      WordTapeExtInv W regs mem mRow (fun j t => if j = idx then false else mMark j t) wt' ∧
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen rem
        ⟨pc * wordStride R + base, dh, wh, memStartCell R W, wt⟩ =
      runVM (r := r) (T := T)
        (progFromList (r := r) (encodeProgList (prog.length * wordStride R)
          (compileWordTrans prog)))
        (prog.length * wordStride R) dataBits M witBits wLen
        (rem - ((idx + 1) * (3 * (W + 1)) + 1))
        ⟨pc * wordStride R + retDone, dh, wh, memStartCell R W + (idx + 1) * (3 * (W + 1)) - 1,
          wt'⟩ := by
  have hU := usedTapeLen_eq_of_pos (R := R) (memLen := mem.length) hW
  have hremMul : idx * (3 * (W + 1)) + 3 * (W + 1) + 1 ≤ rem := by
    rw [Nat.add_mul, Nat.one_mul] at hrem; exact hrem
  have hskipW := runVM_subMemUnmark_skipWords prog hr dataBits M witBits wLen hpc hbase ins hins
    regs mem mRow mMark wt hinv hW hT hsub dh wh 0 idx rem hidx (Nat.zero_le _)
    (fun k _ hk => hzero k hk) (by rw [Nat.sub_zero]; omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hskipW
  set rem1 := rem - idx * (3 * (W + 1))
  have hrem1 : 3 * (W + 1) + 1 ≤ rem1 := by dsimp [rem1]; omega
  obtain ⟨ra, hra⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 ≠ 0)
  obtain ⟨rb, hrb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ra ≠ 0)
  obtain ⟨rc, hrc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rb ≠ 0)
  have h00 := memOff_lt (W := W) (tok := 0) hidx (by omega) (by omega : 0 < 3)
  have h01 := memOff_lt (W := W) (tok := 0) hidx (by omega) (by omega : 1 < 3)
  have h02 := memOff_lt (W := W) (tok := 0) hidx (by omega) (by omega : 2 < 3)
  have hk00 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0) < T + 1 := by omega
  have hk01 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1) < T + 1 := by omega
  have hk02 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2) < T + 1 := by omega
  have hm00 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0) < T := by omega
  have hm01 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1) < T := by omega
  have hm02 : memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2) < T := by omega
  have hr00 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0), hk00⟩ =
      WorkSym.one := by
    rw [memCell_read_of_inv hinv hW hidx (by omega) (by omega) hk00,
      memCellSym_at mem mMark hidx (by omega) (by omega)]
    simp
  have hr01 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1), hk01⟩ =
      WorkSym.one := by
    rw [memCell_read_of_inv hinv hW hidx (by omega) (by omega) hk01,
      memCellSym_at mem mMark hidx (by omega) (by omega)]
    simp [hmark0, boolToWorkSym]
  have hr02 : wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩ =
      WorkSym.zero := by
    rw [memCell_read_of_inv hinv hW hidx (by omega) (by omega) hk02,
      memCellSym_at mem mMark hidx (by omega) (by omega)]
    simp
  have htr0 : compileWordInstr prog.length pc ins base (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0), hk00⟩) =
      ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 1)⟩ := by
    rw [hsub base (le_refl _) (by omega), hr00]; unfold subMemUnmark; simp
  have htr1 : compileWordInstr prog.length pc ins (base + 1) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh)
      (wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1), hk01⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 4)⟩ := by
    rw [hsub (base + 1) (by omega) (by omega), hr01]; unfold subMemUnmark; simp
  have hst0 := runVM_subStep prog hr dataBits M witBits wLen ra pc base dh wh
    (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0)) wt hpc (by omega) ins hins hk00
    ⟨WorkSym.one, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 1)⟩
    htr0.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1))
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm00)
  have hu0 : Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0), hk00⟩
      WorkSym.one = wt := by
    ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 0), hk00⟩
    · subst hi; rw [Function.update_self, hr00]
    · rw [Function.update_of_ne hi]
  rw [hu0] at hst0
  have hst1 := runVM_subStep prog hr dataBits M witBits wLen rb pc (base + 1) dh wh
    (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1)) wt hpc (by omega) ins hins hk01
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 4)⟩
    htr1.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2))
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_right hm01)
  set wt1 := Function.update wt ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1), hk01⟩
    WorkSym.zero
  have hinv1 := workTapeExtInv_update_mem_mark hinv hW hidx (tok := 0) (by omega) false hk01
  have hne02 : (⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩ : Fin (T + 1)) ≠
      ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 1), hk01⟩ :=
    fun h => by have := Fin.mk.inj h; omega
  have hr02' : wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩ =
      WorkSym.zero := by
    dsimp only [wt1]; rw [Function.update_of_ne hne02, hr02]
  have htr4' : compileWordInstr prog.length pc ins (base + 4) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh)
      (wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩) =
      ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right,
        pc * wordStride R + (base + 5)⟩ := by
    rw [hsub (base + 4) (by omega) (by omega), hr02']; unfold subMemUnmark; simp
  have hst4 := runVM_subStep prog hr dataBits M witBits wLen rc pc (base + 4) dh wh
    (memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2)) wt1 hpc (by omega) ins hins hk02
    ⟨WorkSym.zero, TapeMove.stay, TapeMove.stay, TapeMove.right, pc * wordStride R + (base + 5)⟩
    htr4'.symm dh wh (memStartCell R W + (idx * (3 * (W + 1)) + 1 * 3))
    (stepHead_stay _ _) (stepHead_stay _ _) (by rw [stepHead_right hm02]; congr 1)
  have hu2 : Function.update wt1 ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩
      WorkSym.zero = wt1 := by
    ext i; by_cases hi : i = ⟨memStartCell R W + (idx * (3 * (W + 1)) + 0 * 3 + 2), hk02⟩
    · subst hi; rw [Function.update_self, hr02']
    · rw [Function.update_of_ne hi]
  rw [hu2] at hst4
  have hclear := runVM_subMemUnmark_clearToks prog hr dataBits M witBits wLen hpc hbase ins hins
    regs mem mRow hW hT hsub idx hidx dh wh 1 rc (le_refl _) (by omega)
    (by rw [show W + 1 - 1 = W by omega]; omega) _ wt1 hinv1
  rcases hclear with ⟨wt2, hinv2, heqClear⟩
  have hEndPos : memStartCell R W + (idx + 1) * (3 * (W + 1)) < T + 1 := by
    have : (idx + 1) * (3 * (W + 1)) ≤ mem.length * (3 * (W + 1)) :=
      Nat.mul_le_mul_right _ hidx
    rw [hU] at hT; omega
  have hEndNeZero : wt2 ⟨memStartCell R W + (idx + 1) * (3 * (W + 1)), hEndPos⟩ ≠
      WorkSym.zero := by
    by_cases hnext : idx + 1 < mem.length
    · have hoffE := memOff_lt (W := W) (tok := 0) hnext (by omega) (by omega : 0 < 3)
      have hkE : memStartCell R W + ((idx + 1) * (3 * (W + 1)) + 0 * 3 + 0) < T + 1 := by omega
      have hreadE : wt2 ⟨memStartCell R W + (idx + 1) * (3 * (W + 1)), hEndPos⟩ = WorkSym.one := by
        convert memCell_read_of_inv hinv2 hW hnext (by omega) (by omega) hkE using 1
        · simp
        · rw [memCellSym_at mem _ hnext (by omega) (by omega)]; simp
      rw [hreadE]; decide
    · have heqLen : idx + 1 = mem.length := by omega
      have htail : usedTapeLen R W mem.length ≤
          (⟨memStartCell R W + (idx + 1) * (3 * (W + 1)), hEndPos⟩ : Fin (T + 1)).val := by
        dsimp; rw [hU, heqLen]
      rw [workTapeExtInv_read_tail hinv2 htail]; decide
  have htr5End : compileWordInstr prog.length pc ins (base + 5) (readEndmarkedTape dataBits M dh)
      (readEndmarkedTape witBits wLen wh)
      (wt2 ⟨memStartCell R W + (idx + 1) * (3 * (W + 1)), hEndPos⟩) =
      ⟨wt2 ⟨memStartCell R W + (idx + 1) * (3 * (W + 1)), hEndPos⟩,
        TapeMove.stay, TapeMove.stay, TapeMove.left, pc * wordStride R + retDone⟩ := by
    rw [hsub (base + 5) (by omega) (by omega)]
    unfold subMemUnmark; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega), if_neg hEndNeZero]
  set remEnd := rc - (W + 1 - 1) * 3
  have hremEndPos : 1 ≤ remEnd := by
    have h2 : 3 * (W + 1) + 1 ≤ rc + 3 := by
      have : rem1 = rc + 3 := by rw [hra, hrb, hrc]
      omega
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 3 W] at h2
    dsimp [remEnd]; omega
  obtain ⟨rEnd, hrEnd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remEnd ≠ 0)
  have hposEnd : 0 < memStartCell R W + (idx + 1) * (3 * (W + 1)) := by
    unfold memStartCell; omega
  have hstEnd := runVM_subStep prog hr dataBits M witBits wLen rEnd pc (base + 5) dh wh
    (memStartCell R W + (idx + 1) * (3 * (W + 1))) wt2 hpc (by omega) ins hins hEndPos
    ⟨wt2 ⟨memStartCell R W + (idx + 1) * (3 * (W + 1)), hEndPos⟩,
      TapeMove.stay, TapeMove.stay, TapeMove.left, pc * wordStride R + retDone⟩
    htr5End.symm dh wh (memStartCell R W + (idx + 1) * (3 * (W + 1)) - 1)
    (stepHead_stay _ _) (stepHead_stay _ _) (stepHead_left hposEnd)
  have huEnd : Function.update wt2 ⟨memStartCell R W + (idx + 1) * (3 * (W + 1)), hEndPos⟩
      (wt2 ⟨memStartCell R W + (idx + 1) * (3 * (W + 1)), hEndPos⟩) = wt2 := by
    ext i; by_cases hi : i = ⟨memStartCell R W + (idx + 1) * (3 * (W + 1)), hEndPos⟩
    · subst hi; rw [Function.update_self]
    · rw [Function.update_of_ne hi]
  rw [huEnd] at hstEnd
  refine ⟨wt2, workTapeExtInv_congr_mMark hinv2 (fun j t _ ht => ?_), ?_⟩
  · by_cases hj : j = idx
    · subst hj
      by_cases ht0 : t = 0
      · simp [ht0]
      · simp [show 1 ≤ t by omega, show t ≤ W by omega]
    · simp [hj]
  dsimp only at hst0 hst1 hst4 hstEnd
  simp only [Nat.zero_mul, Nat.add_zero] at hst0 hst1 hst4
  rw [hskipW, hra, hst0, hrb, hst1, hrc, hst4, heqClear, hrEnd, hstEnd]
  congr 1; rw [Nat.add_mul idx 1, Nat.one_mul]; omega

end Superlinear.ComputationBridge.WordRAM
