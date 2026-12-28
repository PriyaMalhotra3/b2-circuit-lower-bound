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

public import Superlinear.ComputationBridge.CircuitAndRAMSubroutines

/-!
# `checkBStarWitness` `MiniCEK` Subroutines

Provides verified `MiniSubSpec` implementations for `hybridLbl`, `readLblElem`,
`bstarHashCheck`, `bstarCircuitCheck`, and `checkBStarWitness`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.CheckBStarSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines

section BStarModel

/-- Parameters stored in the 18-word `cfgPtr` struct for `checkBStarWitness`. -/
structure BStarParams where
  irred : ℕ
  m : ℕ
  irredQ : ℕ
  logQ : ℕ
  hIdx : ℕ
  D : ℕ
  a : ℕ
  wT : ℕ
  wH : ℕ
  Q : ℕ
  jBlk : ℕ
  tPos : ℕ
  cBit : ℕ
  rp0 : ℕ
  a0 : ℕ
  tblOffPtr : ℕ
  tblLenPtr : ℕ
  tblEntries : ℕ

/-- Slot layout of `BStarParams` inside `mem[cfgPtr .. cfgPtr + 18)`. -/
def BStarParams.slot (bp : BStarParams) : ℕ → ℕ
  | 0 => bp.irred
  | 1 => bp.m
  | 2 => bp.irredQ
  | 3 => bp.logQ
  | 4 => bp.hIdx
  | 5 => bp.D
  | 6 => bp.a
  | 7 => bp.wT
  | 8 => bp.wH
  | 9 => bp.Q
  | 10 => bp.jBlk
  | 11 => bp.tPos
  | 12 => bp.cBit
  | 13 => bp.rp0
  | 14 => bp.a0
  | 15 => bp.tblOffPtr
  | 16 => bp.tblLenPtr
  | 17 => bp.tblEntries
  | _ => 0

/-- Arithmetic and range validity invariant for `BStarParams`. -/
def BStarParams.Valid (cfg : MiniCfg) (bp : BStarParams) : Prop :=
  1 ≤ bp.m ∧ 2 ^ bp.m ≤ bp.irred ∧ bp.irred < 2 ^ (bp.m + 1) ∧ 2 * bp.m + 1 < cfg.W ∧
  2 ^ bp.logQ ≤ bp.irredQ ∧ bp.irredQ < 2 ^ (bp.logQ + 1) ∧ bp.a ≤ 2 ^ bp.logQ ∧
  2 * bp.logQ + 1 < cfg.W ∧ 31 < cfg.W ∧
  2 ^ bp.hIdx < 2 ^ cfg.W ∧
  2 * bp.hIdx + 2 ^ bp.hIdx * (2 * bp.hIdx + 4) < 2 ^ cfg.W ∧
  2 + bp.a + 2 ^ bp.hIdx < 2 ^ cfg.W ∧ bp.D < 2 ^ cfg.W ∧ 2 + bp.a + bp.D < 2 ^ cfg.W ∧
  bp.tblEntries = (bp.D + 1) * (bp.wT + bp.wH) ∧ bp.tblEntries < 2 ^ cfg.W ∧
  2 * bp.m + 1 ≤ bp.wH ∧ bp.Q = 2 ^ bp.logQ ∧
  bp.jBlk < bp.D + 1 ∧ bp.tPos < bp.wT + bp.wH ∧ bp.cBit < 2 ∧
  bp.rp0 + (bp.wT + bp.wH) ≤ cfg.M ∧ bp.a0 + bp.a * bp.Q ≤ cfg.M

/-- Heap invariant linking `(cfgPtr, yPtr, storedTbl)` in `mem` to `bp`. -/
def BStarMemOk (cfg : MiniCfg) (mem : List ℕ) (cfgPtr yPtr : ℕ) (bp : BStarParams)
    (storedTbl : Array (Array Bool)) : Prop :=
  cfgPtr + 18 < 2 ^ cfg.W ∧ yPtr + bp.a < 2 ^ cfg.W ∧
  bp.tblOffPtr + bp.tblEntries < 2 ^ cfg.W ∧
  bp.tblLenPtr + bp.tblEntries < 2 ^ cfg.W ∧
  (∀ i, i < 18 → cfgPtr + i < mem.length ∧ cfgPtr + i ≠ cfg.M ∧
    mem.getD (cfgPtr + i) 0 = bp.slot i) ∧
  (∀ j, j < bp.a → yPtr + j < mem.length ∧ yPtr + j ≠ cfg.M ∧
    mem.getD (yPtr + j) 0 < 2) ∧
  (∀ e, e < bp.tblEntries →
    bp.tblOffPtr + e < mem.length ∧ bp.tblOffPtr + e ≠ cfg.M ∧
    bp.tblLenPtr + e < mem.length ∧ bp.tblLenPtr + e ≠ cfg.M ∧
    mem.getD (bp.tblLenPtr + e) 0 = (storedTbl.getD e #[]).size ∧
    mem.getD (bp.tblOffPtr + e) 0 + (storedTbl.getD e #[]).size < 2 ^ cfg.W) ∧
  (∀ e, e < bp.tblEntries → ∀ pat, pat < (storedTbl.getD e #[]).size →
    let off := mem.getD (bp.tblOffPtr + e) 0
    off + pat < mem.length ∧ off + pat ≠ cfg.M ∧
    mem.getD (off + pat) 0 = if (storedTbl.getD e #[]).getD pat false then 1 else 0)

theorem bstarParams_eq_of_memOk {cfg : MiniCfg} {mem : List ℕ} {cfgPtr yPtr : ℕ}
    {bp1 bp2 : BStarParams} {tbl1 tbl2 : Array (Array Bool)}
    (hm1 : BStarMemOk cfg mem cfgPtr yPtr bp1 tbl1)
    (hm2 : BStarMemOk cfg mem cfgPtr yPtr bp2 tbl2) :
    bp1 = bp2 := by
  have hs : ∀ i, i < 18 → bp1.slot i = bp2.slot i := fun i hi => by
    rw [← (hm1.2.2.2.2.1 i hi).2.2, (hm2.2.2.2.2.1 i hi).2.2]
  cases bp1; cases bp2
  have h0 := hs 0 (by decide); have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide); have h3 := hs 3 (by decide)
  have h4 := hs 4 (by decide); have h5 := hs 5 (by decide)
  have h6 := hs 6 (by decide); have h7 := hs 7 (by decide)
  have h8 := hs 8 (by decide); have h9 := hs 9 (by decide)
  have h10 := hs 10 (by decide); have h11 := hs 11 (by decide)
  have h12 := hs 12 (by decide); have h13 := hs 13 (by decide)
  have h14 := hs 14 (by decide); have h15 := hs 15 (by decide)
  have h16 := hs 16 (by decide); have h17 := hs 17 (by decide)
  dsimp only [BStarParams.slot] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  rfl

private theorem array_getD_neg {α : Type*} (a : Array α) {i : ℕ} (d : α) (hi : ¬ i < a.size) :
    a.getD i d = d :=
  dif_neg hi

theorem bstarTbl_getD_eq_of_memOk {cfg : MiniCfg} {mem : List ℕ} {cfgPtr yPtr : ℕ}
    {bp : BStarParams} {tbl1 tbl2 : Array (Array Bool)}
    (hm1 : BStarMemOk cfg mem cfgPtr yPtr bp tbl1)
    (hm2 : BStarMemOk cfg mem cfgPtr yPtr bp tbl2)
    {e pat : ℕ} (he : e < bp.tblEntries) :
    (tbl1.getD e #[]).getD pat false = (tbl2.getD e #[]).getD pat false := by
  have hsz : (tbl1.getD e #[]).size = (tbl2.getD e #[]).size := by
    rw [← (hm1.2.2.2.2.2.2.1 e he).2.2.2.2.1, (hm2.2.2.2.2.2.2.1 e he).2.2.2.2.1]
  by_cases hp : pat < (tbl1.getD e #[]).size
  · have hp2 : pat < (tbl2.getD e #[]).size := hsz ▸ hp
    have hb1 := (hm1.2.2.2.2.2.2.2 e he pat hp).2.2
    have hb2 := (hm2.2.2.2.2.2.2.2 e he pat hp2).2.2
    have heq : (if (tbl1.getD e #[]).getD pat false then 1 else 0) =
        (if (tbl2.getD e #[]).getD pat false then 1 else 0) := by
      rw [← hb1, hb2]
    cases h1 : (tbl1.getD e #[]).getD pat false <;>
      cases h2 : (tbl2.getD e #[]).getD pat false <;> simp_all
  · have hp2 : ¬ pat < (tbl2.getD e #[]).size := by omega
    rw [array_getD_neg _ false hp, array_getD_neg _ false hp2]

theorem bstarMemOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {cfgPtr yPtr : ℕ} {bp : BStarParams} {storedTbl : Array (Array Bool)}
    (hfr : MemFrame cfg.M Mut s1 s2)
    (hdisj : ∀ x, x < s1.mem.length → ¬ Mut x)
    (hm : BStarMemOk cfg s1.mem cfgPtr yPtr bp storedTbl) :
    BStarMemOk cfg s2.mem cfgPtr yPtr bp storedTbl := by
  rcases hm with ⟨hcW, hyW, htoW, htlW, hcfg, hy, htbl, hpat⟩
  have heq : ∀ x, x < s1.mem.length → x ≠ cfg.M → s2.mem.getD x 0 = s1.mem.getD x 0 :=
    fun x hx hM => by
      rw [List.getD_eq_getElem?_getD, hfr.2 x hx (hdisj x hx) hM,
        ← List.getD_eq_getElem?_getD]
  refine ⟨hcW, hyW, htoW, htlW, fun i hi => ?_, fun j hj => ?_, fun e he => ?_,
    fun e he p hp => ?_⟩
  · have h := hcfg i hi
    refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, ?_⟩
    rw [heq _ h.1 h.2.1, h.2.2]
  · have h := hy j hj
    refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, ?_⟩
    rw [heq _ h.1 h.2.1]; exact h.2.2
  · have h := htbl e he
    refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, lt_of_lt_of_le h.2.2.1 hfr.1, h.2.2.2.1, ?_, ?_⟩
    · rw [heq _ h.2.2.1 h.2.2.2.1]; exact h.2.2.2.2.1
    · rw [heq _ h.1 h.2.1]; exact h.2.2.2.2.2
  · have hte := htbl e he
    have hp0 := hpat e he p hp
    have hoff : s2.mem.getD (bp.tblOffPtr + e) 0 = s1.mem.getD (bp.tblOffPtr + e) 0 :=
      heq _ hte.1 hte.2.1
    dsimp only at hp0 ⊢
    rw [hoff]
    refine ⟨lt_of_lt_of_le hp0.1 hfr.1, hp0.2.1, ?_⟩
    rw [heq _ hp0.1 hp0.2.1]; exact hp0.2.2

theorem bstarMemOk_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState}
    {cfgPtr yPtr : ℕ} {bp : BStarParams} {storedTbl : Array (Array Bool)}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : BStarMemOk cfg s1.mem cfgPtr yPtr bp storedTbl) :
    BStarMemOk cfg s2.mem cfgPtr yPtr bp storedTbl :=
  bstarMemOk_frame hfr (fun _ _ h => h) hm

theorem bstarMemOk_frame_above {cfg : MiniCfg} {Mut : ℕ → Prop} {orig s0 s : MiniState}
    {cut cfgPtr yPtr : ℕ} {bp : BStarParams} {storedTbl : Array (Array Bool)}
    (hcut : orig.mem.length ≤ cut)
    (hdisj : ∀ x, Mut x → cut ≤ x)
    (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hfr : MemFrame cfg.M Mut s0 s)
    (hm0 : BStarMemOk cfg orig.mem cfgPtr yPtr bp storedTbl) :
    BStarMemOk cfg s.mem cfgPtr yPtr bp storedTbl ∧
    (∀ j, j < bp.a → s.mem.getD (yPtr + j) 0 = orig.mem.getD (yPtr + j) 0) := by
  rcases hm0 with ⟨hcW, hyW, htoW, htlW, hcfg, hy, htbl, hpat⟩
  have heq : ∀ x, x < orig.mem.length → x ≠ cfg.M →
      s.mem.getD x 0 = orig.mem.getD x 0 := fun x hx hM => by
    have hs0 := lt_of_lt_of_le hx hfr0.1
    have hnot : ¬ Mut x := fun hm => absurd (hdisj x hm) (by omega)
    rw [List.getD_eq_getElem?_getD, hfr.2 x hs0 hnot hM, hfr0.2 x hx (fun z => z) hM,
      ← List.getD_eq_getElem?_getD]
  have hlen : orig.mem.length ≤ s.mem.length := le_trans hfr0.1 hfr.1
  refine ⟨⟨hcW, hyW, htoW, htlW, fun i hi => ?_, fun j hj => ?_, fun e he => ?_,
      fun e he p hp => ?_⟩, fun j hj => heq _ (hy j hj).1 (hy j hj).2.1⟩
  · have h := hcfg i hi
    refine ⟨lt_of_lt_of_le h.1 hlen, h.2.1, ?_⟩
    rw [heq _ h.1 h.2.1, h.2.2]
  · have h := hy j hj
    refine ⟨lt_of_lt_of_le h.1 hlen, h.2.1, ?_⟩
    rw [heq _ h.1 h.2.1]; exact h.2.2
  · have h := htbl e he
    refine ⟨lt_of_lt_of_le h.1 hlen, h.2.1, lt_of_lt_of_le h.2.2.1 hlen, h.2.2.2.1, ?_, ?_⟩
    · rw [heq _ h.2.2.1 h.2.2.2.1]; exact h.2.2.2.2.1
    · rw [heq _ h.1 h.2.1]; exact h.2.2.2.2.2
  · have hte := htbl e he
    have hp0 := hpat e he p hp
    have hoff := heq _ hte.1 hte.2.1
    dsimp only at hp0 ⊢
    rw [hoff]
    refine ⟨lt_of_lt_of_le hp0.1 hlen, hp0.2.1, ?_⟩
    rw [heq _ hp0.1 hp0.2.1]; exact hp0.2.2

theorem bstarMemOk_callPush {cfg : MiniCfg} {m : MiniState}
    {v cfgPtr yPtr : ℕ} {bp : BStarParams} {storedTbl : Array (Array Bool)}
    (hm : BStarMemOk cfg m.mem cfgPtr yPtr bp storedTbl) :
    BStarMemOk cfg (miniCallPush cfg.M v m).mem cfgPtr yPtr bp storedTbl ∧
    (∀ j, j < bp.a →
      (miniCallPush cfg.M v m).mem.getD (yPtr + j) 0 = m.mem.getD (yPtr + j) 0) := by
  rcases hm with ⟨hcW, hyW, htoW, htlW, hcfg, hy, htbl, hpat⟩
  have hlen : m.mem.length ≤ (miniCallPush cfg.M v m).mem.length := by
    dsimp only [miniCallPush]; simp [List.length_set, List.length_append]
  have heq : ∀ x, x < m.mem.length → x ≠ cfg.M →
      (miniCallPush cfg.M v m).mem.getD x 0 = m.mem.getD x 0 := fun x hx hM => by
    dsimp only [miniCallPush]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne hM.symm, List.getElem?_append_left hx]
  refine ⟨⟨hcW, hyW, htoW, htlW, fun i hi => ?_, fun j hj => ?_, fun e he => ?_,
      fun e he p hp => ?_⟩, fun j hj => heq _ (hy j hj).1 (hy j hj).2.1⟩
  · have h := hcfg i hi
    refine ⟨lt_of_lt_of_le h.1 hlen, h.2.1, ?_⟩
    rw [heq _ h.1 h.2.1, h.2.2]
  · have h := hy j hj
    refine ⟨lt_of_lt_of_le h.1 hlen, h.2.1, ?_⟩
    rw [heq _ h.1 h.2.1]; exact h.2.2
  · have h := htbl e he
    refine ⟨lt_of_lt_of_le h.1 hlen, h.2.1, lt_of_lt_of_le h.2.2.1 hlen, h.2.2.2.1, ?_, ?_⟩
    · rw [heq _ h.2.2.1 h.2.2.2.1]; exact h.2.2.2.2.1
    · rw [heq _ h.1 h.2.1]; exact h.2.2.2.2.2
  · have hte := htbl e he
    have hp0 := hpat e he p hp
    have hoff := heq _ hte.1 hte.2.1
    dsimp only at hp0 ⊢
    rw [hoff]
    refine ⟨lt_of_lt_of_le hp0.1 hlen, hp0.2.1, ?_⟩
    rw [heq _ hp0.1 hp0.2.1]; exact hp0.2.2

/-- Reference `hybridLbl` semantics matching `checkBStarWitness`. -/
def hybridLblSpec (dataBits : ℕ → Bool) (bp : BStarParams) (yQ : ℕ → Bool)
    (storedTbl : Array (Array Bool)) (blk pos : ℕ) : Bool :=
  let targetPoly := bp.jBlk * (bp.wT + bp.wH) + bp.tPos
  let eIdx := blk * (bp.wT + bp.wH) + pos
  let cmn := findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly
  let pat := commonRowsPattern cmn (fun r => yQ r.1)
  if blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos then
    if pos < bp.tPos then dataBits (bp.rp0 + pos)
    else decide (bp.cBit = 1)
  else (storedTbl.getD eIdx #[]).getD pat false

theorem hybridLblSpec_congr (dataBits : ℕ → Bool) (bp : BStarParams)
    {yQ1 yQ2 : ℕ → Bool} (hy : ∀ j, j < bp.a → yQ1 j = yQ2 j)
    (storedTbl : Array (Array Bool)) (blk pos : ℕ) :
    hybridLblSpec dataBits bp yQ1 storedTbl blk pos =
      hybridLblSpec dataBits bp yQ2 storedTbl blk pos := by
  dsimp only [hybridLblSpec]
  have hp : commonRowsPattern
      (findCommonRows bp.irredQ bp.logQ bp.a (blk * (bp.wT + bp.wH) + pos)
        (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)) (fun r => yQ1 r.1) =
      commonRowsPattern
      (findCommonRows bp.irredQ bp.logQ bp.a (blk * (bp.wT + bp.wH) + pos)
        (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)) (fun r => yQ2 r.1) := by
    congr 1; funext r; exact hy r.1 r.2
  rw [hp]

theorem hybridLblSpec_eq_of_memOk {cfg : MiniCfg} {mem : List ℕ} {cfgPtr yPtr : ℕ}
    {bp1 bp2 : BStarParams} {tbl1 tbl2 : Array (Array Bool)}
    (hm1 : BStarMemOk cfg mem cfgPtr yPtr bp1 tbl1)
    (hm2 : BStarMemOk cfg mem cfgPtr yPtr bp2 tbl2)
    (hvalid1 : bp1.Valid cfg)
    (dataBits : ℕ → Bool) (yQ : ℕ → Bool) {blk pos : ℕ}
    (hb : blk < bp1.D + 1) (hp : pos < bp1.wT + bp1.wH) :
    hybridLblSpec dataBits bp1 yQ tbl1 blk pos =
      hybridLblSpec dataBits bp2 yQ tbl2 blk pos := by
  obtain rfl := bstarParams_eq_of_memOk hm1 hm2
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, htblE, _⟩ := hvalid1
  have he : blk * (bp1.wT + bp1.wH) + pos < bp1.tblEntries := by
    rw [htblE]
    have h1 : blk * (bp1.wT + bp1.wH) + pos <
        blk * (bp1.wT + bp1.wH) + (bp1.wT + bp1.wH) := Nat.add_lt_add_left hp _
    have h2 : blk * (bp1.wT + bp1.wH) + (bp1.wT + bp1.wH) = (blk + 1) * (bp1.wT + bp1.wH) := by
      rw [Nat.add_mul, Nat.one_mul]
    exact lt_of_lt_of_le (lt_of_lt_of_eq h1 h2) (Nat.mul_le_mul_right _ hb)
  dsimp only [hybridLblSpec]
  split_ifs
  · rfl
  · rfl
  · exact bstarTbl_getD_eq_of_memOk hm1 hm2 he

theorem hybridLblSpec_eq (dataBits : ℕ → Bool) (bp : BStarParams) (yQ : ℕ → Bool)
    (storedTbl : Array (Array Bool)) {blk pos : ℕ} (hpos : pos < bp.wT + bp.wH) :
    let hybridLbl : ℕ → ℕ → Bool := fun b p =>
      let targetPoly := bp.jBlk * (bp.wT + bp.wH) + bp.tPos
      if b = bp.jBlk then
        if _hpos : p < bp.wT + bp.wH then
          if p < bp.tPos then dataBits (bp.rp0 + p)
          else if p = bp.tPos then decide (bp.cBit = 1)
          else
            let eIdx := b * (bp.wT + bp.wH) + p
            let cmn := findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly
            let pat := commonRowsPattern cmn (fun r => yQ r.1)
            (storedTbl.getD eIdx #[]).getD pat false
        else false
      else
        let eIdx := b * (bp.wT + bp.wH) + p
        let cmn := findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly
        let pat := commonRowsPattern cmn (fun r => yQ r.1)
        (storedTbl.getD eIdx #[]).getD pat false
    hybridLblSpec dataBits bp yQ storedTbl blk pos = hybridLbl blk pos := by
  dsimp only [hybridLblSpec]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Reference `readLblElem` prefix recursion. -/
def readLblElemPref (lblFn : ℕ → Bool) (r : ℕ) : ℕ :=
  (List.range r).foldl (fun acc bit => if lblFn bit then acc + 2 ^ bit else acc) 0

theorem readLblElemPref_succ (lblFn : ℕ → Bool) (r : ℕ) :
    readLblElemPref lblFn (r + 1) =
      if lblFn r then readLblElemPref lblFn r + 2 ^ r else readLblElemPref lblFn r := by
  simp [readLblElemPref, List.range_succ, List.foldl_append]

theorem readLblElemPref_lt (lblFn : ℕ → Bool) (r : ℕ) :
    readLblElemPref lblFn r < 2 ^ r := by
  induction r with
  | zero => simp [readLblElemPref]
  | succ r ih =>
    rw [readLblElemPref_succ, Nat.pow_succ, Nat.mul_two]
    split_ifs <;> omega

theorem readLblElemPref_eq_finRange (lblFn : ℕ → Bool) (m : ℕ) :
    readLblElemPref lblFn m =
      (List.finRange m).foldl (fun acc (bit : Fin m) =>
        if lblFn bit.val then acc + 2 ^ bit.val else acc) 0 := by
  dsimp only [readLblElemPref]
  have hr : List.range m = (List.finRange m).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hr, List.foldl_map]

end BStarModel

/-! ### Subroutine 1: `hybridLbl` -/

section HybridLbl

def hlLoadSlot (slotIdx : ℕ) : MiniExpr 14 :=
  .load (.bin .add (.var 0) (.const slotIdx))

def hlEIdxExpr : MiniExpr 14 :=
  .bin .add (.bin .mul (.var 4) (.bin .add (.var 7) (.var 8))) (.var 5)

def hlTargetPolyExpr : MiniExpr 14 :=
  .bin .add (.bin .mul (.var 6) (.bin .add (.var 7) (.var 8))) (.var 9)

def hlCondDirectExpr : MiniExpr 14 :=
  .bin .mul (.bin .eq (.var 4) (.var 6))
    (.bin .mul (.bin .lt (.var 5) (.bin .add (.var 7) (.var 8)))
      (.bin .lt (.var 5) (.bin .add (.var 9) (.const 1))))

def hlLoadRPrefExpr : MiniExpr 14 :=
  .load (.bin .add (hlLoadSlot 13) (.var 5))

def hlLoadCBitExpr : MiniExpr 14 :=
  hlLoadSlot 12

def hlCondTblExpr : MiniExpr 14 :=
  .bin .mul (.bin .lt (.var 10) (hlLoadSlot 17))
    (.bin .lt (.var 12) (.load (.bin .add (hlLoadSlot 16) (.var 10))))

def hlLoadTblBitExpr : MiniExpr 14 :=
  .load (.bin .add (.load (.bin .add (hlLoadSlot 15) (.var 10))) (.var 12))

/-- Locals (`K = 14`): `0: cfgPtr`, `1: yPtr`, `2: a`, `3: logQ`, `4: blk`, `5: pos`,
`6: jBlk`, `7: wT`, `8: wH`, `9: tPos`, `10: eIdx`, `11: targetPoly`, `12: pat`, `13: res`. -/
def hybridLblBody (fcrpOff : ℕ) : List MiniInstr :=
  let s1 := seqMini ((hlLoadSlot 10).compile 0) (setLocalProg 0 6)
  let s2 := seqMini ((hlLoadSlot 7).compile 0) (setLocalProg 0 7)
  let s3 := seqMini ((hlLoadSlot 8).compile 0) (setLocalProg 0 8)
  let s4 := seqMini ((hlLoadSlot 11).compile 0) (setLocalProg 0 9)
  let s5 := seqMini (hlEIdxExpr.compile 0) (setLocalProg 0 10)
  let s6 := seqMini (hlTargetPolyExpr.compile 0) (setLocalProg 0 11)
  let ifPosLt := seqMini ((MiniExpr.bin .lt (.var 5) (.var 9) : MiniExpr 14).compile 0)
    (ifJzMini (seqMini (hlLoadCBitExpr.compile 0) (setLocalProg 0 13))
      (seqMini (hlLoadRPrefExpr.compile 0) (setLocalProg 0 13)))
  let callPatArgs : List (MiniExpr 14) :=
    [hlLoadSlot 2, .var 3, .var 2, .var 10, .var 11, .var 1]
  let callPat := seqMini (compileArgs 0 callPatArgs)
    (seqMini [⟨.call, fcrpOff⟩] (setLocalProg 0 12))
  let ifInTbl := seqMini (hlCondTblExpr.compile 0)
    (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 13))
      (seqMini (hlLoadTblBitExpr.compile 0) (setLocalProg 0 13)))
  let elseBranch := seqMini callPat ifInTbl
  let ifDirect := seqMini (hlCondDirectExpr.compile 0) (ifJzMini elseBranch ifPosLt)
  let ret := seqMini ((MiniExpr.var 13 : MiniExpr 14).compile 0) freeFrameProg
  seqMini s1 (seqMini s2 (seqMini s3 (seqMini s4 (seqMini s5 (seqMini s6
    (seqMini ifDirect ret))))))

def hybridLblCode (fcrpOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 6 14) (hybridLblBody fcrpOff)

def hlBodyMem (a logQ : ℕ) : ℕ :=
  600 + fcrpMem a logQ

def hlMem (a logQ : ℕ) : ℕ :=
  14 + 4 + 14 * 6 + hlBodyMem a logQ

def hlBodyTime (a logQ : ℕ) : ℕ :=
  600 + fcrpTime a logQ

def hlTime (a logQ : ℕ) : ℕ :=
  2 + 6 * 6 + hlBodyTime a logQ

def hlEnv (c y a lQ blk pos jBlk wT wH tPos eIdx tPoly pat res : ℕ) : Fin 14 → ℕ
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => a
  | ⟨3, _⟩ => lQ
  | ⟨4, _⟩ => blk
  | ⟨5, _⟩ => pos
  | ⟨6, _⟩ => jBlk
  | ⟨7, _⟩ => wT
  | ⟨8, _⟩ => wH
  | ⟨9, _⟩ => tPos
  | ⟨10, _⟩ => eIdx
  | ⟨11, _⟩ => tPoly
  | ⟨12, _⟩ => pat
  | ⟨13, _⟩ => res

private theorem hlEnv_upd (c y a lQ blk pos j wt wh tp ei tpo pat res v : ℕ) :
    (Function.update (hlEnv c y a lQ blk pos j wt wh tp ei tpo pat res) (6 : Fin 14) v =
      hlEnv c y a lQ blk pos v wt wh tp ei tpo pat res) ∧
    (Function.update (hlEnv c y a lQ blk pos j wt wh tp ei tpo pat res) (7 : Fin 14) v =
      hlEnv c y a lQ blk pos j v wh tp ei tpo pat res) ∧
    (Function.update (hlEnv c y a lQ blk pos j wt wh tp ei tpo pat res) (8 : Fin 14) v =
      hlEnv c y a lQ blk pos j wt v tp ei tpo pat res) ∧
    (Function.update (hlEnv c y a lQ blk pos j wt wh tp ei tpo pat res) (9 : Fin 14) v =
      hlEnv c y a lQ blk pos j wt wh v ei tpo pat res) ∧
    (Function.update (hlEnv c y a lQ blk pos j wt wh tp ei tpo pat res) (10 : Fin 14) v =
      hlEnv c y a lQ blk pos j wt wh tp v tpo pat res) ∧
    (Function.update (hlEnv c y a lQ blk pos j wt wh tp ei tpo pat res) (11 : Fin 14) v =
      hlEnv c y a lQ blk pos j wt wh tp ei v pat res) ∧
    (Function.update (hlEnv c y a lQ blk pos j wt wh tp ei tpo pat res) (12 : Fin 14) v =
      hlEnv c y a lQ blk pos j wt wh tp ei tpo v res) ∧
    (Function.update (hlEnv c y a lQ blk pos j wt wh tp ei tpo pat res) (13 : Fin 14) v =
      hlEnv c y a lQ blk pos j wt wh tp ei tpo pat v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)

def HybridLblPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ cfgPtr yPtr blk pos bp storedTbl,
    args = [cfgPtr, yPtr, bp.a, bp.logQ, blk, pos] ∧
    bp.Valid cfg ∧ BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl ∧
    blk < bp.D + 1 ∧ pos < bp.wT + bp.wH ∧
    (∀ e, e < bp.tblEntries →
      (findCommonRows bp.irredQ bp.logQ bp.a e
        (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)).length ≤ 30 ∨
      (storedTbl.getD e #[]).size = 0)

def HybridLblPost (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args _m1 res : List ℕ) : Prop :=
  ∃ cfgPtr yPtr a logQ blk pos v,
    args = [cfgPtr, yPtr, a, logQ, blk, pos] ∧
    res = [v] ∧ v < 2 ∧
    (∀ bp storedTbl, bp.a = a → bp.logQ = logQ →
      bp.Valid cfg → BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl →
      blk < bp.D + 1 → pos < bp.wT + bp.wH →
      (∀ e, e < bp.tblEntries →
        (findCommonRows bp.irredQ bp.logQ bp.a e
          (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)).length ≤ 30 ∨
        (storedTbl.getD e #[]).size = 0) →
      v = if hybridLblSpec dataBits bp
        (fun j => decide (m0.getD (yPtr + j) 0 = 1))
        storedTbl blk pos then 1 else 0)

theorem hybridLblPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : HybridLblPre cfg m0.mem args) :
    HybridLblPre cfg m1.mem args := by
  rcases hpre with ⟨c, y, blk, pos, bp, tbl, rfl, hv, hm, hb, hp, hcmn⟩
  exact ⟨c, y, blk, pos, bp, tbl, rfl, hv, bstarMemOk_frameFalse hfr hm, hb, hp, hcmn⟩

theorem hybridLblPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : HybridLblPre cfg m.mem args) :
    HybridLblPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨c, y, blk, pos, bp, tbl, rfl, hv, hm, hb, hp, hcmn⟩
  exact ⟨c, y, blk, pos, bp, tbl, rfl, hv, (bstarMemOk_callPush hm).1, hb, hp, hcmn⟩

theorem hybridLblPost_frame {cfg : MiniCfg} {dataBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : HybridLblPost cfg dataBits m1.mem args m2.mem res) :
    HybridLblPost cfg dataBits m0.mem args m2.mem res := by
  rcases hpost with ⟨c, y, a, logQ, blk, pos, v, rfl, hres, hvlt, hv⟩
  refine ⟨c, y, a, logQ, blk, pos, v, rfl, hres, hvlt,
    fun bp tbl ha hl hval hm0 hb hp hcmn => ?_⟩
  have hm1 := bstarMemOk_frameFalse h01 hm0
  rw [hv bp tbl ha hl hval hm1 hb hp hcmn]
  have hy : ∀ j, j < bp.a →
      decide (m1.mem.getD (y + j) 0 = 1) = decide (m0.mem.getD (y + j) 0 = 1) := by
    intro j hj
    have hg := memFrame_false_range_getD h01 (fun k hk =>
      ⟨(hm0.2.2.2.2.2.1 k hk).1, (hm0.2.2.2.2.2.1 k hk).2.1⟩) j hj
    rw [hg.2.2]
  rw [hybridLblSpec_congr dataBits bp hy]

theorem hybridLbl_execOk {lib : List MiniInstr} {evalDeg30Off fcrpOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hFcrp : MiniSubSpec (findCommonRowsPatternCode evalDeg30Off) lib fcrpOff cfg dataBits witBits
      (fun m0 args => ∃ irredQ logQ a poly1 poly2 yPtr,
        args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧
        2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
        2 * logQ + 1 < cfg.W ∧ 31 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W ∧
        ∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2)
      (fun m0 args _ res => ∃ irredQ logQ a poly1 poly2 yPtr pat,
        args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧ res = [pat] ∧ pat < 2 ^ 31 ∧
        ((∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2) →
          (findCommonRows irredQ logQ a poly1 poly2).length ≤ 30 →
            pat = commonRowsPattern (findCommonRows irredQ logQ a poly1 poly2)
              (fun r => decide (m0.getD (yPtr + r.1) 0 = 1))))
      (fun args => fcrpMem (args.getD 2 0) (args.getD 1 0))
      (fun args => fcrpTime (args.getD 2 0) (args.getD 1 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (hybridLblCode fcrpOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          HybridLblPre cfg s.mem args ∧
          s.mem.length + hlMem (args.getD 2 0) (args.getD 3 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + hlMem (args.getD 2 0) (args.getD 3 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          HybridLblPost cfg dataBits s.mem args s'.mem res)
        (fun _ => hlTime (args.getD 2 0) (args.getD 3 0)) := by
  let bodyMem : List ℕ → ℕ := fun args => hlBodyMem (args.getD 2 0) (args.getD 3 0)
  let bodyTime : List ℕ → ℕ := fun args => hlBodyTime (args.getD 2 0) (args.getD 3 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 6) (K := 14) bodyMem bodyTime
    (PreMem := HybridLblPre cfg) (PostMem := HybridLblPost cfg dataBits) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut args vs cs fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => ?_)
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨cfgPtr, yPtr, blk, pos, bp, storedTbl, rfl, hval, hmem0, hblk, hpos, hcmn⟩
  have hmemS0 : BStarMemOk cfg s0.mem cfgPtr yPtr bp storedTbl :=
    bstarMemOk_frameFalse hfr0 hmem0
  have hmemS0 : BStarMemOk cfg s0.mem cfgPtr yPtr bp storedTbl :=
    bstarMemOk_frameFalse hfr0 hmem0
  let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
  have henv0 : (fun j : Fin 14 =>
      ([cfgPtr, yPtr, bp.a, bp.logQ, blk, pos] : List ℕ).getD j.1 0) =
      hlEnv cfgPtr yPtr bp.a bp.logQ blk pos 0 0 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  let targetPoly := bp.jBlk * (bp.wT + bp.wH) + bp.tPos
  let eIdx := blk * (bp.wT + bp.wH) + pos
  let memBud := bodyMem [cfgPtr, yPtr, bp.a, bp.logQ, blk, pos]
  have hmmBud : s0.mem.length + (600 + fcrpMem bp.a bp.logQ) ≤ cfg.maxMem :=
    Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
  have hbodyTimeEq : bodyTime [cfgPtr, yPtr, bp.a, bp.logQ, blk, pos] =
      600 + fcrpTime bp.a bp.logQ := rfl
  have hvalCopy := hval
  rcases hval with ⟨hm1, hiq0, hiq1, hmW, hiqQ0, hiqQ1, haQ, h2W, h31W, hhW1, hhW2, hhaW, hDW,
    hadW, htblE, htblW, hwH, hQ, hjB, htP, hcB, hrpM, ha0M⟩
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have heIdxLt : eIdx < bp.tblEntries := by
    dsimp only [eIdx]; rw [htblE]
    have h1 : blk * (bp.wT + bp.wH) + pos < blk * (bp.wT + bp.wH) + (bp.wT + bp.wH) :=
      Nat.add_lt_add_left hpos _
    have h2 : blk * (bp.wT + bp.wH) + (bp.wT + bp.wH) = (blk + 1) * (bp.wT + bp.wH) := by
      rw [Nat.add_mul, Nat.one_mul]
    exact lt_of_lt_of_le (lt_of_lt_of_eq h1 h2) (Nat.mul_le_mul_right _ hblk)
  have htPolyLt : targetPoly < bp.tblEntries := by
    dsimp only [targetPoly]; rw [htblE]
    have h1 : bp.jBlk * (bp.wT + bp.wH) + bp.tPos <
        bp.jBlk * (bp.wT + bp.wH) + (bp.wT + bp.wH) := Nat.add_lt_add_left htP _
    have h2 : bp.jBlk * (bp.wT + bp.wH) + (bp.wT + bp.wH) =
        (bp.jBlk + 1) * (bp.wT + bp.wH) := by
      rw [Nat.add_mul, Nat.one_mul]
    exact lt_of_lt_of_le (lt_of_lt_of_eq h1 h2) (Nat.mul_le_mul_right _ hjB)
  have hSlotSafe : ∀ {s : MiniState} (i : ℕ), i < 18 →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 14) s0 s →
      cfgPtr + i < s.mem.length ∧ cfgPtr + i ≠ cfg.M ∧
      s.mem.getD (cfgPtr + i) 0 = bp.slot i := by
    intro s i hi hfr
    have h0 := hmem0.2.2.2.2.1 i hi
    have hs0 := hmemS0.2.2.2.2.1 i hi
    have hnot : ¬ (fp ≤ cfgPtr + i ∧ cfgPtr + i < fp + 14) := by omega
    refine ⟨lt_of_lt_of_le hs0.1 hfr.1, h0.2.1, ?_⟩
    rw [List.getD_eq_getElem?_getD, hfr.2 (cfgPtr + i) hs0.1 hnot h0.2.1,
      ← List.getD_eq_getElem?_getD, hs0.2.2]
  have hySafe : ∀ {s : MiniState} (j : ℕ), j < bp.a →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 14) s0 s →
      yPtr + j < s.mem.length ∧ yPtr + j ≠ cfg.M ∧
        s.mem.getD (yPtr + j) 0 = orig.mem.getD (yPtr + j) 0 := by
    intro s j hj hfr
    have h0 := hmem0.2.2.2.2.2.1 j hj
    have hs0 := hmemS0.2.2.2.2.2.1 j hj
    have hnot : ¬ (fp ≤ yPtr + j ∧ yPtr + j < fp + 14) := by omega
    refine ⟨lt_of_lt_of_le hs0.1 hfr.1, h0.2.1, ?_⟩
    rw [List.getD_eq_getElem?_getD, hfr.2 (yPtr + j) hs0.1 hnot h0.2.1,
      hfr0.2 (yPtr + j) h0.1 (fun x => x) h0.2.1, ← List.getD_eq_getElem?_getD]
  have hTblSafe : ∀ {s : MiniState} (e : ℕ), e < bp.tblEntries →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 14) s0 s →
      bp.tblOffPtr + e < s.mem.length ∧ bp.tblOffPtr + e ≠ cfg.M ∧
      bp.tblLenPtr + e < s.mem.length ∧ bp.tblLenPtr + e ≠ cfg.M ∧
      s.mem.getD (bp.tblLenPtr + e) 0 = (storedTbl.getD e #[]).size ∧
      s.mem.getD (bp.tblOffPtr + e) 0 = orig.mem.getD (bp.tblOffPtr + e) 0 := by
    intro s e he hfr
    have h0 := hmem0.2.2.2.2.2.2.1 e he
    have hs0 := hmemS0.2.2.2.2.2.2.1 e he
    have hnotO : ¬ (fp ≤ bp.tblOffPtr + e ∧ bp.tblOffPtr + e < fp + 14) := by omega
    have hnotL : ¬ (fp ≤ bp.tblLenPtr + e ∧ bp.tblLenPtr + e < fp + 14) := by omega
    refine ⟨lt_of_lt_of_le hs0.1 hfr.1, h0.2.1, lt_of_lt_of_le hs0.2.2.1 hfr.1, h0.2.2.2.1, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, hfr.2 (bp.tblLenPtr + e) hs0.2.2.1 hnotL h0.2.2.2.1,
        ← List.getD_eq_getElem?_getD, hs0.2.2.2.2.1]
    · rw [List.getD_eq_getElem?_getD, hfr.2 (bp.tblOffPtr + e) hs0.1 hnotO h0.2.1,
        hfr0.2 (bp.tblOffPtr + e) h0.1 (fun x => x) h0.2.1, ← List.getD_eq_getElem?_getD]
  have hPatSafe : ∀ {s : MiniState} (e pat : ℕ), e < bp.tblEntries →
      pat < (storedTbl.getD e #[]).size →
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 14) s0 s →
      let off := orig.mem.getD (bp.tblOffPtr + e) 0
      off + pat < s.mem.length ∧ off + pat ≠ cfg.M ∧
      s.mem.getD (off + pat) 0 = if (storedTbl.getD e #[]).getD pat false then 1 else 0 := by
    intro s e pat he hp hfr
    have hp0 := hmem0.2.2.2.2.2.2.2 e he pat hp
    have hps0 := hmemS0.2.2.2.2.2.2.2 e he pat hp
    have hoffS0 : s0.mem.getD (bp.tblOffPtr + e) 0 = orig.mem.getD (bp.tblOffPtr + e) 0 := by
      have h0 := hmem0.2.2.2.2.2.2.1 e he
      rw [List.getD_eq_getElem?_getD, hfr0.2 _ h0.1 (fun x => x) h0.2.1,
        ← List.getD_eq_getElem?_getD]
    dsimp only at hp0 hps0
    rw [hoffS0] at hps0
    have hnot : ¬ (fp ≤ orig.mem.getD (bp.tblOffPtr + e) 0 + pat ∧
        orig.mem.getD (bp.tblOffPtr + e) 0 + pat < fp + 14) := by omega
    refine ⟨lt_of_lt_of_le hps0.1 hfr.1, hp0.2.1, ?_⟩
    rw [List.getD_eq_getElem?_getD, hfr.2 _ hps0.1 hnot hp0.2.1,
      ← List.getD_eq_getElem?_getD, hps0.2.2]
  let S1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk 0 0 0 0 0 0 0) vs cs 24 s
  let S2 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT 0 0 0 0 0 0) vs cs 48 s
  let S3 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH 0 0 0 0 0) vs cs 72 s
  let S4 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos 0 0 0 0) vs cs 96 s
  let S5 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos eIdx 0 0 0) vs cs 144 s
  let S6 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos eIdx targetPoly 0 0)
      vs cs 192 s
  let resBool := hybridLblSpec dataBits bp yQ storedTbl blk pos
  let resVal := if resBool then 1 else 0
  let SPost : MiniState → Prop := fun s =>
    ∃ pat, FrameInv cfg Mut dataBits witBits fp 14 s0
      (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos eIdx targetPoly pat
        resVal) vs cs (490 + fcrpMem bp.a bp.logQ) s
  have hloadSafe : ∀ (i : ℕ) (hi : i < 18) (s : MiniState) (Δ : ℕ) env,
      FrameInv cfg Mut dataBits witBits fp 14 s0 env vs cs Δ s →
      env 0 = cfgPtr →
      (hlLoadSlot i).safe cfg witBits s.mem env ∧
      (hlLoadSlot i).eval cfg witBits s.mem env = bp.slot i := by
    intro i hi s Δ env hf he0
    have hs := hSlotSafe i hi hf.2.1
    have hiW : i < 2 ^ cfg.W := lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by decide) cfg.hW5)
    have hcW : cfgPtr + i < 2 ^ cfg.W := by have := hmem0.1; omega
    refine ⟨⟨⟨Or.inl rfl, trivial, hiW,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hcW⟩,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hs.1,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hs.2.1⟩, ?_⟩
    dsimp only [hlLoadSlot, MiniExpr.eval, miniBinEval]; rw [he0]; exact hs.2.2
  have hmSlot : ∀ i, (hlLoadSlot i).memCost = 14 := fun _ => rfl
  have hs1 : MiniStateOk lib (seqMini ((hlLoadSlot 10).compile 0) (setLocalProg 0 6))
      cfg dataBits witBits (fun s => FrameInv cfg Mut dataBits witBits fp 14 s0
        (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos 0 0 0 0 0 0 0 0) vs cs 0 s) S1 13 :=
    miniStateOk_mono (c' := 13) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (lib := lib) (i := 6) (e := hlLoadSlot 10)
        (P := fun s => FrameInv cfg Mut dataBits witBits fp 14 s0
          (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos 0 0 0 0 0 0 0 0) vs cs 0 s)
        (Q := S1) (envOf := readEnv fp 14)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs, _⟩ := hloadSafe 10 (by decide) s 0 _ hf rfl
          have hm := hmSlot 10
          exact ⟨hf, hs, by have := hf.2.2; have := hmmBud; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1, (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1] at hf'
          have ⟨_, hev⟩ := hloadSafe 10 (by decide) s 0 _ hf rfl
          rw [hev] at hf'
          have hm := hmSlot 10
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hs2 : MiniStateOk lib (seqMini ((hlLoadSlot 7).compile 0) (setLocalProg 0 7))
      cfg dataBits witBits S1 S2 13 :=
    miniStateOk_mono (c' := 13) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (lib := lib) (i := 7) (e := hlLoadSlot 7) (P := S1) (Q := S2)
        (envOf := readEnv fp 14)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs, _⟩ := hloadSafe 7 (by decide) s 24 _ hf rfl
          have hm := hmSlot 7
          exact ⟨hf, hs, by have := hf.2.2; have := hmmBud; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1, (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1] at hf'
          have ⟨_, hev⟩ := hloadSafe 7 (by decide) s 24 _ hf rfl
          rw [hev] at hf'
          have hm := hmSlot 7
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hs3 : MiniStateOk lib (seqMini ((hlLoadSlot 8).compile 0) (setLocalProg 0 8))
      cfg dataBits witBits S2 S3 13 :=
    miniStateOk_mono (c' := 13) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (lib := lib) (i := 8) (e := hlLoadSlot 8) (P := S2) (Q := S3)
        (envOf := readEnv fp 14)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs, _⟩ := hloadSafe 8 (by decide) s 48 _ hf rfl
          have hm := hmSlot 8
          exact ⟨hf, hs, by have := hf.2.2; have := hmmBud; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1] at hf'
          have ⟨_, hev⟩ := hloadSafe 8 (by decide) s 48 _ hf rfl
          rw [hev] at hf'
          have hm := hmSlot 8
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hs4 : MiniStateOk lib (seqMini ((hlLoadSlot 11).compile 0) (setLocalProg 0 9))
      cfg dataBits witBits S3 S4 13 :=
    miniStateOk_mono (c' := 13) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (lib := lib) (i := 9) (e := hlLoadSlot 11) (P := S3) (Q := S4)
        (envOf := readEnv fp 14)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs, _⟩ := hloadSafe 11 (by decide) s 72 _ hf rfl
          have hm := hmSlot 11
          exact ⟨hf, hs, by have := hf.2.2; have := hmmBud; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.1] at hf'
          have ⟨_, hev⟩ := hloadSafe 11 (by decide) s 72 _ hf rfl
          rw [hev] at hf'
          have hm := hmSlot 11
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hs5 : MiniStateOk lib (seqMini (hlEIdxExpr.compile 0) (setLocalProg 0 10))
      cfg dataBits witBits S4 S5 26 :=
    miniStateOk_mono (c' := 26) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (lib := lib) (i := 10) (e := hlEIdxExpr) (P := S4) (Q := S5)
        (envOf := readEnv fp 14)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hwthW : bp.wT + bp.wH < 2 ^ cfg.W := by
            have : bp.wT + bp.wH ≤ bp.tblEntries := by
              rw [htblE]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            omega
          have hmulW : blk * (bp.wT + bp.wH) < 2 ^ cfg.W := by
            have : blk * (bp.wT + bp.wH) ≤ eIdx := Nat.le_add_right _ _
            omega
          have hs : hlEIdxExpr.safe cfg witBits s.mem
              (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos 0 0 0 0) :=
            ⟨Or.inl rfl, ⟨by simp [isMiniBinOp], trivial, ⟨Or.inl rfl, trivial, trivial, hwthW⟩,
              hmulW⟩, trivial, lt_trans heIdxLt htblW⟩
          have hm5 : hlEIdxExpr.memCost = 38 := rfl
          exact ⟨hf, hs, by have := hf.2.2; have := hmmBud; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.1] at hf'
          have hev : hlEIdxExpr.eval cfg witBits s.mem
              (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos 0 0 0 0) =
              eIdx := rfl
          rw [hev] at hf'
          have hm5 : hlEIdxExpr.memCost = 38 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hs6 : MiniStateOk lib (seqMini (hlTargetPolyExpr.compile 0) (setLocalProg 0 11))
      cfg dataBits witBits S5 S6 26 :=
    miniStateOk_mono (c' := 26) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (lib := lib) (i := 11) (e := hlTargetPolyExpr) (P := S5) (Q := S6)
        (envOf := readEnv fp 14)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hwthW : bp.wT + bp.wH < 2 ^ cfg.W := by
            have : bp.wT + bp.wH ≤ bp.tblEntries := by
              rw [htblE]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            omega
          have hmulW : bp.jBlk * (bp.wT + bp.wH) < 2 ^ cfg.W := by
            have : bp.jBlk * (bp.wT + bp.wH) ≤ targetPoly := Nat.le_add_right _ _
            omega
          have hs : hlTargetPolyExpr.safe cfg witBits s.mem
              (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos eIdx
                0 0 0) :=
            ⟨Or.inl rfl, ⟨by simp [isMiniBinOp], trivial, ⟨Or.inl rfl, trivial, trivial, hwthW⟩,
              hmulW⟩, trivial, lt_trans htPolyLt htblW⟩
          have hm6 : hlTargetPolyExpr.memCost = 38 := rfl
          exact ⟨hf, hs, by have := hf.2.2; have := hmmBud; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.1] at hf'
          have hev : hlTargetPolyExpr.eval cfg witBits s.mem
              (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos eIdx
                0 0 0) = targetPoly := rfl
          rw [hev] at hf'
          have hm6 : hlTargetPolyExpr.memCost = 38 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  let ifPosLt := seqMini ((MiniExpr.bin .lt (.var 5) (.var 9) : MiniExpr 14).compile 0)
    (ifJzMini (seqMini (hlLoadCBitExpr.compile 0) (setLocalProg 0 13))
      (seqMini (hlLoadRPrefExpr.compile 0) (setLocalProg 0 13)))
  let callPatArgs : List (MiniExpr 14) :=
    [hlLoadSlot 2, .var 3, .var 2, .var 10, .var 11, .var 1]
  let callPat := seqMini (compileArgs 0 callPatArgs)
    (seqMini [⟨.call, fcrpOff⟩] (setLocalProg 0 12))
  let ifInTbl := seqMini (hlCondTblExpr.compile 0)
    (ifJzMini (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 13))
      (seqMini (hlLoadTblBitExpr.compile 0) (setLocalProg 0 13)))
  let elseBranch := seqMini callPat ifInTbl
  let ifDirect := seqMini (hlCondDirectExpr.compile 0) (ifJzMini elseBranch ifPosLt)
  have hIfDirect : MiniStateOk lib ifDirect cfg dataBits witBits S6 SPost
      (450 + fcrpTime bp.a bp.logQ) :=
    let hDirectThen : MiniStateOk lib elseBranch cfg dataBits witBits
        (fun s => ∃ sm, S6 sm ∧
          hlCondDirectExpr.eval cfg witBits sm.mem (readEnv fp 14 sm) = 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + hlCondDirectExpr.memCost)
        SPost (360 + fcrpTime bp.a bp.logQ) :=
      let MidPat : MiniState → Prop := fun s =>
        ∃ pat, pat < 2 ^ 31 ∧
          ((findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly).length ≤ 30 →
            pat = commonRowsPattern (findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly)
              (fun r => yQ r.1)) ∧
          ¬ (blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos) ∧
          FrameInv cfg Mut dataBits witBits fp 14 s0
            (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
              eIdx targetPoly pat 0) vs cs (340 + fcrpMem bp.a bp.logQ) s
      have hCallPat : MiniStateOk lib callPat cfg dataBits witBits
          (fun s => ∃ sm, S6 sm ∧
            hlCondDirectExpr.eval cfg witBits sm.mem (readEnv fp 14 sm) = 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) sm s ∧
            s.mem.length ≤ sm.mem.length + hlCondDirectExpr.memCost)
          MidPat (220 + fcrpTime bp.a bp.logQ) :=
        let PCall : MiniState → Prop := fun s =>
          ¬ (blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos) ∧
          FrameInv cfg Mut dataBits witBits fp 14 s0
            (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
              eIdx targetPoly 0 0) vs cs 264 s
        let hPreOk : ∀ s, (∃ sm, S6 sm ∧
            hlCondDirectExpr.eval cfg witBits sm.mem (readEnv fp 14 sm) = 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) sm s ∧
            s.mem.length ≤ sm.mem.length + hlCondDirectExpr.memCost) → PCall s :=
          fun s ⟨sm, hf1, hev, hfs, hfr, hml⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1] at hev hfs
            have hnot : ¬ (blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos) := by
              dsimp only [hlCondDirectExpr, MiniExpr.eval, miniBinEval, hlEnv] at hev
              intro ⟨h1, h2, h3⟩
              have h3' : pos < bp.tPos + 1 := by omega
              simp [h1, h2, h3'] at hev
            have hmcd : hlCondDirectExpr.memCost = 72 := rfl
            exact ⟨hnot, hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
              by have := hf1.2.2; rw [hmcd] at hml; omega⟩
        let hCallRaw : MiniStateOk lib callPat cfg dataBits witBits PCall MidPat
            (argsTimeCost callPatArgs + fcrpTime bp.a bp.logQ + 7) :=
          miniStateOk_callSet (Mut := Mut) (i := 12) (argEs := callPatArgs)
            (P := PCall) (Q := MidPat) (envOf := readEnv fp 14)
            (maxExtra := fcrpMem bp.a bp.logQ)
            (maxTime := fcrpTime bp.a bp.logQ) hFcrp
            (fun m0 m1 args hfr ⟨iQ, lQ, a', p1, p2, yp, ha, h1, h2, h3, h4, h5, h6, h7, hy⟩ =>
              ⟨iQ, lQ, a', p1, p2, yp, ha, h1, h2, h3, h4, h5, h6, h7, fun j hj => by
                have hg := memFrame_false_range_getD hfr
                  (fun k hk => ⟨(hy k hk).1, (hy k hk).2.1⟩) j hj
                exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hy j hj).2.2⟩⟩)
            (fun m args vs0 cs0 pc0 hm0
                ⟨iQ, lQ, a', p1, p2, yp, ha, h1, h2, h3, h4, h5, h6, h7, hy⟩ =>
              ⟨iQ, lQ, a', p1, p2, yp, ha, h1, h2, h3, h4, h5, h6, h7, fun j hj => by
                have hg := (miniCallPush_range_getD (M := cfg.M) (v := pc0 + 1) (m := m)
                  (fun k hk => ⟨(hy k hk).1, (hy k hk).2.1⟩)).2 j hj
                exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hy j hj).2.2⟩⟩)
            (fun m0 m1 m2 a' res h01 h12 ⟨iQ, lQ, a'', p1, p2, yp, pat, ha, hr, hlt, hpat⟩ =>
              ⟨iQ, lQ, a'', p1, p2, yp, pat, ha, hr, hlt, fun hy0 hle => by
                have hy1 : ∀ j, j < a'' → yp + j < m1.mem.length ∧ yp + j ≠ cfg.M ∧
                    m1.mem.getD (yp + j) 0 < 2 := fun j hj => by
                  have hg := memFrame_false_range_getD h01
                    (fun k hk => ⟨(hy0 k hk).1, (hy0 k hk).2.1⟩) j hj
                  exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hy0 j hj).2.2⟩
                rw [hpat hy1 hle]; congr 1; funext r
                have hg := (memFrame_false_range_getD h01
                  (fun k hk => ⟨(hy0 k hk).1, (hy0 k hk).2.1⟩) r.1 r.2).2.2
                rw [hg]⟩)
            (fun _ _ _ _ _ _ _ _ h => h)
            (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
            (fun s ⟨hnot, hf1⟩ => by
              rw [miniFrameOk_readEnv_eq hf1.1]
              have ⟨hs2, hev2⟩ := hloadSafe 2 (by decide) s 264 _ hf1 rfl
              have has : argsSafe cfg witBits s.mem
                  (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                    eIdx targetPoly 0 0) callPatArgs :=
                ⟨hs2, trivial, trivial, trivial, trivial, trivial, trivial⟩
              have hevArgs : evalArgs cfg witBits s.mem
                  (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                    eIdx targetPoly 0 0) callPatArgs =
                  [bp.irredQ, bp.logQ, bp.a, eIdx, targetPoly, yPtr] := by
                dsimp only [callPatArgs, evalArgs, List.map]; rw [hev2]; rfl
              have hmA : argsMemCost callPatArgs ≤ 60 := by decide
              refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
              · rw [hevArgs]
                refine ⟨bp.irredQ, bp.logQ, bp.a, eIdx, targetPoly, yPtr, rfl,
                  hiqQ0, hiqQ1, haQ, h2W, h31W, lt_trans heIdxLt htblW,
                  lt_trans htPolyLt htblW, fun j hj => ?_⟩
                have hsj := hySafe j hj hf1.2.1
                exact ⟨hsj.1, hsj.2.1, by rw [hsj.2.2]; exact (hmem0.2.2.2.2.2.1 j hj).2.2⟩
              · rw [hevArgs]; exact le_rfl
              · rw [hevArgs]; exact le_rfl
              · rw [hevArgs]; dsimp only [List.getD, List.getElem?_cons_succ,
                  List.getElem?_cons_zero, Option.getD_some]
                have := hf1.2.2; have := hmmBud; omega)
            (fun s s' retVal ⟨hnot, hf1⟩ hf' hfr' hpost => by
              rcases hpost with ⟨iQ, lQ, a'', p1, p2, yp, pat, ha, hr, hlt, hp⟩
              have hev2 : (hlLoadSlot 2).eval cfg witBits s.mem
                  (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                    eIdx targetPoly 0 0) = bp.irredQ :=
                (hloadSafe 2 (by decide) s 264 _ hf1 rfl).2
              have hevArgs : evalArgs cfg witBits s.mem
                  (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                    eIdx targetPoly 0 0) callPatArgs =
                  [bp.irredQ, bp.logQ, bp.a, eIdx, targetPoly, yPtr] := by
                dsimp only [callPatArgs, evalArgs, List.map]; rw [hev2]; rfl
              rw [miniFrameOk_readEnv_eq hf1.1] at ha
              rw [hevArgs] at ha
              simp only [List.cons.injEq, and_true] at ha
              rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              cases hr
              have hmA : argsMemCost callPatArgs ≤ 60 := by decide
              rw [miniFrameOk_readEnv_eq hf1.1,
                (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1] at hf'
              have hpatY : (findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly).length ≤ 30 →
                  retVal = commonRowsPattern
                    (findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly) (fun r => yQ r.1) := by
                intro hle
                have hyS : ∀ j, j < bp.a → yPtr + j < s.mem.length ∧ yPtr + j ≠ cfg.M ∧
                    s.mem.getD (yPtr + j) 0 < 2 := fun j hj => by
                  have hsj := hySafe j hj hf1.2.1
                  exact ⟨hsj.1, hsj.2.1, by rw [hsj.2.2]; exact (hmem0.2.2.2.2.2.1 j hj).2.2⟩
                rw [hp hyS hle]; congr 1; funext r
                rw [(hySafe r.1 r.2 hf1.2.1).2.2]
              refine ⟨retVal, hlt, hpatY, hnot, hf'.1, hf'.2.1, ?_⟩
              have := hf'.2.2; exact le_trans this (by omega))
        miniStateOk_mono (c' := 220 + fcrpTime bp.a bp.logQ) hPreOk (fun _ h => h)
          (by
            have : argsTimeCost callPatArgs ≤ 40 := by decide
            omega)
          hCallRaw
      let hIfInTbl : MiniStateOk lib ifInTbl cfg dataBits witBits MidPat SPost 120 :=
        let hTblEval : ∀ (pat : ℕ) (s : MiniState) (Δ : ℕ),
            FrameInv cfg Mut dataBits witBits fp 14 s0
              (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                eIdx targetPoly pat 0) vs cs Δ s →
            hlCondTblExpr.safe cfg witBits s.mem
              (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                eIdx targetPoly pat 0) ∧
            (hlCondTblExpr.eval cfg witBits s.mem
              (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                eIdx targetPoly pat 0) ≠ 0 ↔ pat < (storedTbl.getD eIdx #[]).size) := by
          intro pat s Δ hf1
          have ⟨hs17, hev17⟩ := hloadSafe 17 (by decide) s Δ _ hf1 rfl
          have ⟨hs16, hev16⟩ := hloadSafe 16 (by decide) s Δ _ hf1 rfl
          have htblS := hTblSafe eIdx heIdxLt hf1.2.1
          have haddW : bp.tblLenPtr + eIdx < 2 ^ cfg.W := lt_trans (by omega) hmem0.2.2.2.1
          have hsafe : hlCondTblExpr.safe cfg witBits s.mem
              (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                eIdx targetPoly pat 0) := by
            refine ⟨by simp [isMiniBinOp],
              ⟨by simp [isMiniBinOp], trivial, hs17, trivial⟩,
              ⟨by simp [isMiniBinOp], trivial,
                ⟨⟨Or.inl rfl, hs16, trivial, by rw [hev16]; exact haddW⟩,
                  by dsimp only [MiniExpr.eval, miniBinEval]; rw [hev16]; exact htblS.2.2.1,
                  by dsimp only [MiniExpr.eval, miniBinEval]; rw [hev16]; exact htblS.2.2.2.1⟩,
                trivial⟩, ?_⟩
            dsimp only [MiniExpr.eval, miniBinEval, hlEnv]
            have h1 : (if eIdx < (hlLoadSlot 17).eval cfg witBits s.mem
                (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                  eIdx targetPoly pat 0) then 1 else 0) ≤ 1 := by split_ifs <;> decide
            have h2 : (if pat < s.mem.getD ((hlLoadSlot 16).eval cfg witBits s.mem
                (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                  eIdx targetPoly pat 0) + eIdx) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
            exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) h1W
          refine ⟨hsafe, ?_⟩
          dsimp only [hlCondTblExpr, MiniExpr.eval, miniBinEval, hlEnv]
          simp only [hev17, hev16, BStarParams.slot, htblS.2.2.2.2.1]
          rw [if_pos heIdxLt, Nat.one_mul]
          by_cases hp : pat < (storedTbl.getD eIdx #[]).size
          · simp only [hp, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
          · simp only [hp, ↓reduceIte, ne_eq, not_true_eq_false]
        let hmct : hlCondTblExpr.memCost = 62 := rfl
        let htct : hlCondTblExpr.timeCost = 31 := rfl
        let hTblThen : MiniStateOk lib
            (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 13))
            cfg dataBits witBits
            (fun s => ∃ sm, MidPat sm ∧
              hlCondTblExpr.eval cfg witBits sm.mem (readEnv fp 14 sm) = 0 ∧
              MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
              MemFrame cfg.M (fun _ => False) sm s ∧
              s.mem.length ≤ sm.mem.length + hlCondTblExpr.memCost)
            SPost 10 :=
          let PThen : MiniState → Prop := fun s =>
            ∃ pat, pat < 2 ^ 31 ∧
              ¬ pat < (storedTbl.getD eIdx #[]).size ∧
              ((findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly).length ≤ 30 →
                pat = commonRowsPattern (findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly)
                  (fun r => yQ r.1)) ∧
              ¬ (blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos) ∧
              FrameInv cfg Mut dataBits witBits fp 14 s0
                (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                  eIdx targetPoly pat 0) vs cs (410 + fcrpMem bp.a bp.logQ) s
          let hPreThen : ∀ s, (∃ sm, MidPat sm ∧
              hlCondTblExpr.eval cfg witBits sm.mem (readEnv fp 14 sm) = 0 ∧
              MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
              MemFrame cfg.M (fun _ => False) sm s ∧
              s.mem.length ≤ sm.mem.length + hlCondTblExpr.memCost) → PThen s := by
            rintro s ⟨sm, ⟨pat, hpLt, hpEq, hnot, hf1⟩, hev0, hfs, hfr, hml⟩
            rw [miniFrameOk_readEnv_eq hf1.1] at hev0 hfs
            have hnp : ¬ pat < (storedTbl.getD eIdx #[]).size := by
              intro h; exact ((hTblEval pat sm _ hf1).2.mpr h) hev0
            exact ⟨pat, hpLt, hnp, hpEq, hnot, hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
              by have := hf1.2.2; rw [hmct] at hml; omega⟩
          miniStateOk_mono (c' := 10) hPreThen (fun _ h => h)
            (by
              have : (MiniExpr.const 0 : MiniExpr 14).timeCost ≤ 5 := by decide
              omega)
            (miniStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut)
              (dataBits := dataBits) (witBits := witBits)
              (i := 13) (e := (MiniExpr.const 0 : MiniExpr 14))
              (P := PThen) (Q := SPost) (envOf := readEnv fp 14)
              (fun s ⟨pat, hpLt, hnp, hpEq, hnot, hf1⟩ => by
                rw [miniFrameOk_readEnv_eq hf1.1]
                have h0W : 0 < 2 ^ cfg.W := Nat.pow_pos (by decide)
                have hmc0 : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 5 := by decide
                exact ⟨hf1, h0W, by have := hf1.2.2; have := hmmBud; omega⟩)
              (fun s s' ⟨pat, hpLt, hnp, hpEq, hnot, hf1⟩ hf' _ => by
                rw [miniFrameOk_readEnv_eq hf1.1,
                  (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2] at hf'
                dsimp only [MiniExpr.eval] at hf'
                have hfalse : resBool = false := by
                  dsimp only [resBool, hybridLblSpec]
                  rw [if_neg hnot]
                  rcases hcmn eIdx heIdxLt with hle30 | hsz0
                  · rw [← hpEq hle30]; exact array_getD_neg _ false hnp
                  · exact array_getD_neg _ false (by rw [hsz0]; exact Nat.not_lt_zero _)
                have hrv : (0 : ℕ) = resVal := by dsimp only [resVal]; simp [hfalse]
                have hmc0 : (MiniExpr.const 0 : MiniExpr 14).memCost ≤ 5 := by decide
                refine ⟨pat, ?_, ?_, ?_⟩
                · rw [← hrv]; exact hf'.1
                · exact hf'.2.1
                · have := hf'.2.2; omega))
        let hTblElse : MiniStateOk lib
            (seqMini (hlLoadTblBitExpr.compile 0) (setLocalProg 0 13))
            cfg dataBits witBits
            (fun s => ∃ sm, MidPat sm ∧
              hlCondTblExpr.eval cfg witBits sm.mem (readEnv fp 14 sm) ≠ 0 ∧
              MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
              MemFrame cfg.M (fun _ => False) sm s ∧
              s.mem.length ≤ sm.mem.length + hlCondTblExpr.memCost)
            SPost 40 :=
          let PElse : MiniState → Prop := fun s =>
            ∃ pat, pat < 2 ^ 31 ∧
              pat < (storedTbl.getD eIdx #[]).size ∧
              ((findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly).length ≤ 30 →
                pat = commonRowsPattern (findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly)
                  (fun r => yQ r.1)) ∧
              ¬ (blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos) ∧
              FrameInv cfg Mut dataBits witBits fp 14 s0
                (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                  eIdx targetPoly pat 0) vs cs (410 + fcrpMem bp.a bp.logQ) s
          let hPreElse : ∀ s, (∃ sm, MidPat sm ∧
              hlCondTblExpr.eval cfg witBits sm.mem (readEnv fp 14 sm) ≠ 0 ∧
              MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
              MemFrame cfg.M (fun _ => False) sm s ∧
              s.mem.length ≤ sm.mem.length + hlCondTblExpr.memCost) → PElse s := by
            rintro s ⟨sm, ⟨pat, hpLt, hpEq, hnot, hf1⟩, hevNe, hfs, hfr, hml⟩
            rw [miniFrameOk_readEnv_eq hf1.1] at hevNe hfs
            have hpin := (hTblEval pat sm _ hf1).2.mp hevNe
            exact ⟨pat, hpLt, hpin, hpEq, hnot, hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
              by have := hf1.2.2; rw [hmct] at hml; omega⟩
          let hLoadTblSafe : ∀ (pat : ℕ) (s : MiniState) (Δ : ℕ),
              pat < (storedTbl.getD eIdx #[]).size →
              FrameInv cfg Mut dataBits witBits fp 14 s0
                (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                  eIdx targetPoly pat 0) vs cs Δ s →
              hlLoadTblBitExpr.safe cfg witBits s.mem
                (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                  eIdx targetPoly pat 0) ∧
              hlLoadTblBitExpr.eval cfg witBits s.mem
                (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                  eIdx targetPoly pat 0) =
                if (storedTbl.getD eIdx #[]).getD pat false then 1 else 0 := by
            intro pat s Δ hp hf1
            have ⟨hs15, hev15⟩ := hloadSafe 15 (by decide) s Δ _ hf1 rfl
            have htblS := hTblSafe eIdx heIdxLt hf1.2.1
            have hpatS := hPatSafe eIdx pat heIdxLt hp hf1.2.1
            have hoffW : orig.mem.getD (bp.tblOffPtr + eIdx) 0 + pat < 2 ^ cfg.W := by
              have h0 := hmem0.2.2.2.2.2.2.1 eIdx heIdxLt
              omega
            have haddW : bp.tblOffPtr + eIdx < 2 ^ cfg.W := lt_trans (by omega) hmem0.2.2.1
            have hinner : (MiniExpr.load (.bin .add (hlLoadSlot 15) (.var 10)) :
                MiniExpr 14).safe cfg witBits s.mem
                  (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
                    eIdx targetPoly pat 0) :=
              ⟨⟨Or.inl rfl, hs15, trivial, by rw [hev15]; exact haddW⟩,
                by dsimp only [MiniExpr.eval, miniBinEval]; rw [hev15]; exact htblS.1,
                by dsimp only [MiniExpr.eval, miniBinEval]; rw [hev15]; exact htblS.2.1⟩
            refine ⟨⟨⟨Or.inl rfl, hinner, trivial, by
                dsimp only [MiniExpr.eval, miniBinEval, hlEnv]
                rw [hev15]; simp only [BStarParams.slot]
                rw [htblS.2.2.2.2.2]; exact hoffW⟩,
              by dsimp only [MiniExpr.eval, miniBinEval, hlEnv]
                 rw [hev15]; simp only [BStarParams.slot]
                 rw [htblS.2.2.2.2.2]; exact hpatS.1,
              by dsimp only [MiniExpr.eval, miniBinEval, hlEnv]
                 rw [hev15]; simp only [BStarParams.slot]
                 rw [htblS.2.2.2.2.2]; exact hpatS.2.1⟩, ?_⟩
            dsimp only [hlLoadTblBitExpr, MiniExpr.eval, miniBinEval, hlEnv]
            rw [hev15]; simp only [BStarParams.slot]
            rw [htblS.2.2.2.2.2]; exact hpatS.2.2
          miniStateOk_mono (c' := 40) hPreElse (fun _ h => h)
            (by
              have : hlLoadTblBitExpr.timeCost ≤ 30 := by decide
              omega)
            (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
              (witBits := witBits)
              (i := 13) (e := hlLoadTblBitExpr) (P := PElse) (Q := SPost) (envOf := readEnv fp 14)
              (fun s ⟨pat, hpLt, hpin, hpEq, hnot, hf1⟩ => by
                rw [miniFrameOk_readEnv_eq hf1.1]
                have ⟨hs, _⟩ := hLoadTblSafe pat s _ hpin hf1
                have hm : hlLoadTblBitExpr.memCost ≤ 60 := by decide
                exact ⟨hf1, hs, by have := hf1.2.2; have := hmmBud; omega⟩)
              (fun s s' ⟨pat, hpLt, hpin, hpEq, hnot, hf1⟩ hf' _ => by
                rw [miniFrameOk_readEnv_eq hf1.1,
                  (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2] at hf'
                have ⟨_, hev⟩ := hLoadTblSafe pat s _ hpin hf1
                rw [hev] at hf'
                have hszNe : (storedTbl.getD eIdx #[]).size ≠ 0 := by omega
                have hle30 : (findCommonRows bp.irredQ bp.logQ bp.a eIdx targetPoly).length ≤ 30 :=
                  (hcmn eIdx heIdxLt).resolve_right hszNe
                have hpeq := hpEq hle30
                have hresEq : resBool = (storedTbl.getD eIdx #[]).getD pat false := by
                  dsimp only [resBool, hybridLblSpec]
                  dsimp only [eIdx, targetPoly] at hpeq ⊢
                  rw [if_neg hnot, ← hpeq]
                have hrv :
                    (if (storedTbl.getD eIdx #[]).getD pat false then 1 else 0) = resVal := by
                  dsimp only [resVal]; rw [hresEq]
                have hm : hlLoadTblBitExpr.memCost ≤ 60 := by decide
                refine ⟨pat, ?_, ?_, ?_⟩
                · rw [← hrv]; exact hf'.1
                · exact hf'.2.1
                · have := hf'.2.2; omega))
        miniStateOk_mono (c' := 120) (fun _ h => h) (fun _ h => h) (by rw [htct]; omega)
          (miniStateOk_ifExpr (readEnv fp 14) hlCondTblExpr vs cs
            (fun s ⟨pat, hpLt, hpEq, hnot, hf1⟩ => by
              rw [miniFrameOk_readEnv_eq hf1.1]
              have ⟨hs, _⟩ := hTblEval pat s _ hf1
              exact ⟨hf1.1, hs, by have := hf1.2.2; rw [hmct]; have := hmmBud; omega⟩)
            hTblThen hTblElse
            (fun s ⟨pat, h⟩ => ⟨h.1.1.hLen, by
              have := h.2.2; have := hmmBud; omega⟩)
            (fun s p ⟨pat, h⟩ => ⟨pat, frameInv_with_pc p h⟩))
      miniStateOk_mono (c' := 360 + fcrpTime bp.a bp.logQ) (fun _ h => h) (fun _ h => h)
        (by omega) (miniStateOk_seq hCallPat hIfInTbl)
    let hDirectElse : MiniStateOk lib ifPosLt cfg dataBits witBits
        (fun s => ∃ sm, S6 sm ∧
          hlCondDirectExpr.eval cfg witBits sm.mem (readEnv fp 14 sm) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + hlCondDirectExpr.memCost)
        SPost 80 :=
      let PPos : MiniState → Prop := fun s =>
        (blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos) ∧
        FrameInv cfg Mut dataBits witBits fp 14 s0
          (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
            eIdx targetPoly 0 0) vs cs 264 s
      let hPrePos : ∀ s, (∃ sm, S6 sm ∧
          hlCondDirectExpr.eval cfg witBits sm.mem (readEnv fp 14 sm) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + hlCondDirectExpr.memCost) → PPos s := by
        rintro s ⟨sm, hf1, hevNe, hfs, hfr, hml⟩
        rw [miniFrameOk_readEnv_eq hf1.1] at hevNe hfs
        have hcond : blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos := by
          dsimp only [hlCondDirectExpr, MiniExpr.eval, miniBinEval, hlEnv] at hevNe
          have h1 : blk = bp.jBlk := by
            by_contra hn; simp [hn] at hevNe
          have h2 : pos < bp.wT + bp.wH := by
            by_contra hn; simp [hn] at hevNe
          have h3 : pos < bp.tPos + 1 := by
            by_contra hn; simp [hn] at hevNe
          exact ⟨h1, h2, by omega⟩
        have hmcd : hlCondDirectExpr.memCost = 72 := rfl
        exact ⟨hcond, hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
          by have := hf1.2.2; rw [hmcd] at hml; omega⟩
      let cPos : MiniExpr 14 := .bin .lt (.var 5) (.var 9)
      let PPosThen : MiniState → Prop := fun s =>
        (blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos) ∧ ¬ pos < bp.tPos ∧
        FrameInv cfg Mut dataBits witBits fp 14 s0
          (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
            eIdx targetPoly 0 0) vs cs 284 s
      let hPrePosThen : ∀ s, (∃ sm, PPos sm ∧
          cPos.eval cfg witBits sm.mem (readEnv fp 14 sm) = 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + cPos.memCost) → PPosThen s := by
        rintro s ⟨sm, ⟨hcnd, hf1⟩, hev0, hfs, hfr, hml⟩
        rw [miniFrameOk_readEnv_eq hf1.1] at hev0 hfs
        have hnp : ¬ pos < bp.tPos := by
          dsimp only [cPos, MiniExpr.eval, miniBinEval, hlEnv] at hev0
          intro h; simp [h] at hev0
        have hmcp : cPos.memCost ≤ 20 := by decide
        exact ⟨hcnd, hnp, hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
          by have := hf1.2.2; omega⟩
      let hPosThen : MiniStateOk lib
          (seqMini (hlLoadCBitExpr.compile 0) (setLocalProg 0 13))
          cfg dataBits witBits
          (fun s => ∃ sm, PPos sm ∧
            cPos.eval cfg witBits sm.mem (readEnv fp 14 sm) = 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) sm s ∧
            s.mem.length ≤ sm.mem.length + cPos.memCost)
          SPost 25 :=
        miniStateOk_mono (c' := 25) hPrePosThen (fun _ h => h)
          (by
            have : hlLoadCBitExpr.timeCost ≤ 15 := by decide
            omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
            (i := 13) (e := hlLoadCBitExpr) (P := PPosThen) (Q := SPost) (envOf := readEnv fp 14)
            (fun s ⟨_, _, hf1⟩ => by
              rw [miniFrameOk_readEnv_eq hf1.1]
              have ⟨hs, _⟩ := hloadSafe 12 (by decide) s _ _ hf1 rfl
              have hmc : hlLoadCBitExpr.memCost ≤ 20 := by decide
              exact ⟨hf1, hs, by have := hf1.2.2; have := hmmBud; omega⟩)
            (fun s s' ⟨hcnd, hnp, hf1⟩ hf' _ => by
              rw [miniFrameOk_readEnv_eq hf1.1,
                (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2] at hf'
              have ⟨_, hev⟩ := hloadSafe 12 (by decide) s _ _ hf1 rfl
              change (hlLoadCBitExpr).eval cfg witBits s.mem _ = bp.slot 12 at hev
              rw [hev] at hf'
              have hresEq : resBool = decide (bp.cBit = 1) := by
                dsimp only [resBool, hybridLblSpec]
                rw [if_pos hcnd, if_neg hnp]
              have hrv : bp.cBit = resVal := by
                dsimp only [resVal]; rw [hresEq]
                rcases (by omega : bp.cBit = 0 ∨ bp.cBit = 1) with h | h <;> simp [h]
              have hmc : hlLoadCBitExpr.memCost ≤ 20 := by decide
              refine ⟨0, ?_, ?_, ?_⟩
              · rw [← hrv]; exact hf'.1
              · exact hf'.2.1
              · have := hf'.2.2; omega))
      let hrpSafe : ∀ (s : MiniState) (Δ : ℕ), pos < bp.tPos →
          FrameInv cfg Mut dataBits witBits fp 14 s0
            (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
              eIdx targetPoly 0 0) vs cs Δ s →
          hlLoadRPrefExpr.safe cfg witBits s.mem
            (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
              eIdx targetPoly 0 0) ∧
          hlLoadRPrefExpr.eval cfg witBits s.mem
            (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
              eIdx targetPoly 0 0) = if dataBits (bp.rp0 + pos) then 1 else 0 := by
        intro s Δ hplt hf1
        have ⟨hs13, hev13⟩ := hloadSafe 13 (by decide) s Δ _ hf1 rfl
        have hltM : bp.rp0 + pos < cfg.M := by have := htP; omega
        have hltW : bp.rp0 + pos < 2 ^ cfg.W := lt_trans hltM cfg.hMW
        have hsD := miniMachineOk_data_safe hf1.1.1 hltM
        have hgD := miniMachineOk_data_getD hf1.1.1 hltM
        refine ⟨⟨⟨Or.inl rfl, hs13, trivial, by rw [hev13]; exact hltW⟩,
          by dsimp only [MiniExpr.eval, miniBinEval]; rw [hev13]; exact hsD.1,
          by dsimp only [MiniExpr.eval, miniBinEval]; rw [hev13]; exact hsD.2⟩, ?_⟩
        dsimp only [hlLoadRPrefExpr, MiniExpr.eval, miniBinEval]
        rw [hev13]; exact hgD
      let PPosElse : MiniState → Prop := fun s =>
        (blk = bp.jBlk ∧ pos < bp.wT + bp.wH ∧ pos ≤ bp.tPos) ∧ pos < bp.tPos ∧
        FrameInv cfg Mut dataBits witBits fp 14 s0
          (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
            eIdx targetPoly 0 0) vs cs 284 s
      let hPrePosElse : ∀ s, (∃ sm, PPos sm ∧
          cPos.eval cfg witBits sm.mem (readEnv fp 14 sm) ≠ 0 ∧
          MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
          MemFrame cfg.M (fun _ => False) sm s ∧
          s.mem.length ≤ sm.mem.length + cPos.memCost) → PPosElse s := by
        rintro s ⟨sm, ⟨hcnd, hf1⟩, hevNe, hfs, hfr, hml⟩
        rw [miniFrameOk_readEnv_eq hf1.1] at hevNe hfs
        have hplt : pos < bp.tPos := by
          dsimp only [cPos, MiniExpr.eval, miniBinEval, hlEnv] at hevNe
          by_contra h; simp [h] at hevNe
        have hmcp : cPos.memCost ≤ 20 := by decide
        exact ⟨hcnd, hplt, hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
          by have := hf1.2.2; omega⟩
      let hPosElse : MiniStateOk lib
          (seqMini (hlLoadRPrefExpr.compile 0) (setLocalProg 0 13))
          cfg dataBits witBits
          (fun s => ∃ sm, PPos sm ∧
            cPos.eval cfg witBits sm.mem (readEnv fp 14 sm) ≠ 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 sm) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) sm s ∧
            s.mem.length ≤ sm.mem.length + cPos.memCost)
          SPost 25 :=
        miniStateOk_mono (c' := 25) hPrePosElse (fun _ h => h)
          (by
            have : hlLoadRPrefExpr.timeCost ≤ 15 := by decide
            omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
            (i := 13) (e := hlLoadRPrefExpr) (P := PPosElse) (Q := SPost) (envOf := readEnv fp 14)
            (fun s ⟨_, hplt, hf1⟩ => by
              rw [miniFrameOk_readEnv_eq hf1.1]
              have ⟨hs, _⟩ := hrpSafe s _ hplt hf1
              have hmc : hlLoadRPrefExpr.memCost ≤ 30 := by decide
              exact ⟨hf1, hs, by have := hf1.2.2; have := hmmBud; omega⟩)
            (fun s s' ⟨hcnd, hplt, hf1⟩ hf' _ => by
              rw [miniFrameOk_readEnv_eq hf1.1,
                (hlEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2] at hf'
              have ⟨_, hev⟩ := hrpSafe s _ hplt hf1
              rw [hev] at hf'
              have hresEq : resBool = dataBits (bp.rp0 + pos) := by
                dsimp only [resBool, hybridLblSpec]
                rw [if_pos hcnd, if_pos hplt]
              have hrv : (if dataBits (bp.rp0 + pos) then 1 else 0) = resVal := by
                dsimp only [resVal]; rw [hresEq]
              have hmc : hlLoadRPrefExpr.memCost ≤ 30 := by decide
              refine ⟨0, ?_, ?_, ?_⟩
              · rw [← hrv]; exact hf'.1
              · exact hf'.2.1
              · have := hf'.2.2; omega))
      miniStateOk_mono (c' := 80) hPrePos (fun _ h => h)
        (by
          have : cPos.timeCost ≤ 10 := by decide
          omega)
        (miniStateOk_ifExpr (readEnv fp 14) cPos vs cs
          (fun s ⟨_, hf1⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hmcp : cPos.memCost ≤ 20 := by decide
            exact ⟨hf1.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
              by have := hf1.2.2; have := hmmBud; omega⟩)
          hPosThen hPosElse
          (fun s ⟨pat, h⟩ => ⟨h.1.1.hLen, by
            have := h.2.2; have := hmmBud; omega⟩)
          (fun s p ⟨pat, h⟩ => ⟨pat, frameInv_with_pc p h⟩))
    let hDirCondOk : ∀ s, S6 s →
        MiniFrameOk cfg Mut dataBits witBits s fp 14 (readEnv fp 14 s) [] vs cs ∧
        hlCondDirectExpr.safe cfg witBits s.mem (readEnv fp 14 s) ∧
        s.mem.length + hlCondDirectExpr.memCost + 12 ≤ cfg.maxMem := by
      intro s hf1
      rw [miniFrameOk_readEnv_eq hf1.1]
      have hwthW : bp.wT + bp.wH < 2 ^ cfg.W := by
        have : bp.wT + bp.wH ≤ bp.tblEntries := by
          rw [htblE]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
      have htPos1W : bp.tPos + 1 < 2 ^ cfg.W := by
        have : bp.tPos + 1 ≤ bp.wT + bp.wH := htP; omega
      have hsafe : hlCondDirectExpr.safe cfg witBits s.mem
          (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos bp.jBlk bp.wT bp.wH bp.tPos
            eIdx targetPoly 0 0) := by
        refine ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
          ⟨by simp [isMiniBinOp],
            ⟨by simp [isMiniBinOp], trivial, ⟨Or.inl rfl, trivial, trivial, hwthW⟩, trivial⟩,
            ⟨by simp [isMiniBinOp], trivial, ⟨Or.inl rfl, trivial, h1W, htPos1W⟩, trivial⟩, ?_⟩, ?_⟩
        · dsimp only [MiniExpr.eval, miniBinEval, hlEnv]
          have ha : (if pos < bp.wT + bp.wH then 1 else 0) ≤ 1 := by rw [if_pos hpos]
          have hb : (if pos < bp.tPos + 1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
          exact lt_of_le_of_lt (Nat.mul_le_mul ha hb) h1W
        · dsimp only [MiniExpr.eval, miniBinEval, hlEnv]
          have ha : (if blk = bp.jBlk then 1 else 0) ≤ 1 := by split_ifs <;> decide
          have hb : (if pos < bp.wT + bp.wH then 1 else 0) ≤ 1 := by rw [if_pos hpos]
          have hc' : (if pos < bp.tPos + 1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
          have hbc : (if pos < bp.wT + bp.wH then 1 else 0) *
              (if pos < bp.tPos + 1 then 1 else 0) ≤ 1 := by
            have := Nat.mul_le_mul hb hc'; simpa using this
          exact lt_of_le_of_lt (Nat.mul_le_mul ha hbc) h1W
      have hmcd : hlCondDirectExpr.memCost ≤ 80 := by decide
      exact ⟨hf1.1, hsafe, by have := hf1.2.2; have := hmmBud; omega⟩
    let htcd : hlCondDirectExpr.timeCost ≤ 40 := by decide
    miniStateOk_mono (c' := 450 + fcrpTime bp.a bp.logQ) (fun _ h => h) (fun _ h => h)
      (by omega)
      (miniStateOk_ifExpr (readEnv fp 14) hlCondDirectExpr vs cs hDirCondOk hDirectThen hDirectElse
        (fun s ⟨pat, h⟩ => ⟨h.1.1.hLen, by
          have := h.2.2; have := hmmBud; omega⟩)
        (fun s p ⟨pat, h⟩ => ⟨pat, frameInv_with_pc p h⟩))
  have hRetRaw : MiniStateOk lib (seqMini ((MiniExpr.var 13 : MiniExpr 14).compile 0) freeFrameProg)
      cfg dataBits witBits SPost
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + (490 + fcrpMem bp.a bp.logQ) +
          (MiniExpr.var 13 : MiniExpr 14).memCost + 4 ∧
        HybridLblPost cfg dataBits s0.mem [cfgPtr, yPtr, bp.a, bp.logQ, blk, pos] s'.mem res)
      ((MiniExpr.var 13 : MiniExpr 14).timeCost + 2) :=
    miniStateOk_returnExpr (K := 14) (envOf := readEnv fp 14) (Δ := 490 + fcrpMem bp.a bp.logQ)
      (PostMem := HybridLblPost cfg dataBits) (args := [cfgPtr, yPtr, bp.a, bp.logQ, blk, pos])
      hBound
      (fun s ⟨pat, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hm13 : (MiniExpr.var 13 : MiniExpr 14).memCost ≤ 20 := by decide
        exact ⟨hf, trivial, by have := hf.2.2; have := hmmBud; omega⟩)
      (fun s s' ⟨pat, hf⟩ _ _ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        refine ⟨cfgPtr, yPtr, bp.a, bp.logQ, blk, pos, resVal, rfl, rfl, ?_,
          fun bp1 tbl1 _ _ _ hm1 hb1 hp1 _ => ?_⟩
        · dsimp only [resVal]; split_ifs <;> decide
        · dsimp only [resVal, resBool]
          have hy0S : ∀ j, j < bp.a → decide (s0.mem.getD (yPtr + j) 0 = 1) = yQ j :=
            fun j hj => by
              have hg := memFrame_false_range_getD hfr0 (fun k hk =>
                ⟨(hmem0.2.2.2.2.2.1 k hk).1, (hmem0.2.2.2.2.2.1 k hk).2.1⟩) j hj
              dsimp only [yQ]; rw [hg.2.2]
          have hb1' := bstarParams_eq_of_memOk hmemS0 hm1
          subst hb1'
          have hcongr := hybridLblSpec_congr dataBits bp hy0S tbl1 blk pos
          have heq := hybridLblSpec_eq_of_memOk hmemS0 hm1 hvalCopy dataBits yQ hblk hpos
          rw [hcongr, ← heq])
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 13 : MiniExpr 14).compile 0) freeFrameProg)
      cfg dataBits witBits SPost
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + memBud ∧
        HybridLblPost cfg dataBits orig.mem [cfgPtr, yPtr, bp.a, bp.logQ, blk, pos] s'.mem res)
      10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h)
      (fun _ ⟨res, hm, hf, hml, hp⟩ => ⟨res, hm, hf, by
        have hm13 : (MiniExpr.var 13 : MiniExpr 14).memCost ≤ 20 := by decide
        dsimp only [memBud, bodyMem, hlBodyMem, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
        omega, hybridLblPost_frame hfr0 hp⟩)
      (by decide) hRetRaw
  have hBody : MiniStateOk lib (hybridLblBody fcrpOff) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 14 s0
        (hlEnv cfgPtr yPtr bp.a bp.logQ blk pos 0 0 0 0 0 0 0 0) vs cs 0 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + memBud ∧
        HybridLblPost cfg dataBits orig.mem [cfgPtr, yPtr, bp.a, bp.logQ, blk, pos] s'.mem res)
      (bodyTime [cfgPtr, yPtr, bp.a, bp.logQ, blk, pos]) := by
    rw [hbodyTimeEq]
    exact miniStateOk_mono (c' := 600 + fcrpTime bp.a bp.logQ) (fun _ h => h) (fun _ h => h)
      (by omega)
      (miniStateOk_seq hs1 (miniStateOk_seq hs2 (miniStateOk_seq hs3 (miniStateOk_seq hs4
        (miniStateOk_seq hs5 (miniStateOk_seq hs6 (miniStateOk_seq hIfDirect hRet)))))))
  exact hBody hext hc hrel hlenC hpc hf0 fun ms' hpc' hpost =>
    hcont ms' hpc' hpost

theorem hybridLbl_spec {lib : List MiniInstr} {evalDeg30Off fcrpOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hFcrp : MiniSubSpec (findCommonRowsPatternCode evalDeg30Off) lib fcrpOff cfg dataBits witBits
      (fun m0 args => ∃ irredQ logQ a poly1 poly2 yPtr,
        args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧
        2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ a ≤ 2 ^ logQ ∧
        2 * logQ + 1 < cfg.W ∧ 31 < cfg.W ∧ poly1 < 2 ^ cfg.W ∧ poly2 < 2 ^ cfg.W ∧
        ∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2)
      (fun m0 args _ res => ∃ irredQ logQ a poly1 poly2 yPtr pat,
        args = [irredQ, logQ, a, poly1, poly2, yPtr] ∧ res = [pat] ∧ pat < 2 ^ 31 ∧
        ((∀ j, j < a → yPtr + j < m0.length ∧ yPtr + j ≠ cfg.M ∧ m0.getD (yPtr + j) 0 < 2) →
          (findCommonRows irredQ logQ a poly1 poly2).length ≤ 30 →
            pat = commonRowsPattern (findCommonRows irredQ logQ a poly1 poly2)
              (fun r => decide (m0.getD (yPtr + r.1) 0 = 1))))
      (fun args => fcrpMem (args.getD 2 0) (args.getD 1 0))
      (fun args => fcrpTime (args.getD 2 0) (args.getD 1 0)))
    (entryOff : ℕ)
    (hLen : entryOff + (hybridLblCode fcrpOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (hybridLblCode fcrpOff ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniSubSpec (hybridLblCode fcrpOff) lib entryOff cfg dataBits witBits
      (HybridLblPre cfg) (HybridLblPost cfg dataBits)
      (fun args => hlMem (args.getD 2 0) (args.getD 3 0))
      (fun args => hlTime (args.getD 2 0) (args.getD 3 0)) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (hybridLbl_execOk hFcrp)

end HybridLbl

/-! ### Subroutine 2: `readLblElem` -/

section ReadLblElem

/-- Locals (`K = 12`): `0: cfgPtr`, `1: yPtr`, `2: m`, `3: a`, `4: logQ`, `5: wT`, `6: blk`,
`7: off`, `8: bit`, `9: acc`, `10: pow2`, `11: lblBit`. -/
def readLblElemBody (hlOff : ℕ) : List MiniInstr :=
  let initPow := seqMini ((MiniExpr.const 1 : MiniExpr 12).compile 0) (setLocalProg 0 10)
  let cond := (MiniExpr.bin .lt (.var 8) (.var 2) : MiniExpr 12).compile 0
  let posE : MiniExpr 12 := .bin .add (.bin .add (.var 5) (.var 7)) (.var 8)
  let callArgs : List (MiniExpr 12) := [.var 0, .var 1, .var 3, .var 4, .var 6, posE]
  let callHl := seqMini (compileArgs 0 callArgs) (seqMini [⟨.call, hlOff⟩] (setLocalProg 0 11))
  let addBit := seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 0)
    (ifJzMini []
      (seqMini ((MiniExpr.bin .add (.var 9) (.var 10) : MiniExpr 12).compile 0)
        (setLocalProg 0 9)))
  let mulPow := seqMini ((MiniExpr.bin .mul (.const 2) (.var 10) : MiniExpr 12).compile 0)
    (setLocalProg 0 10)
  let incBit := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 12).compile 0)
    (setLocalProg 0 8)
  let body := seqMini callHl (seqMini addBit (seqMini mulPow incBit))
  let loop := whileMini cond body
  let ret := seqMini ((MiniExpr.var 9 : MiniExpr 12).compile 0) freeFrameProg
  seqMini initPow (seqMini loop ret)

def readLblElemCode (hlOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 8 12) (readLblElemBody hlOff)

def rleIterMem (a logQ : ℕ) : ℕ :=
  hlMem a logQ + 280

def rleBodyMem (m a logQ : ℕ) : ℕ :=
  200 + m * rleIterMem a logQ

def rleMem (m a logQ : ℕ) : ℕ :=
  12 + 4 + 14 * 8 + rleBodyMem m a logQ

def rleIterTime (a logQ : ℕ) : ℕ :=
  hlTime a logQ + 150

def rleBodyTime (m a logQ : ℕ) : ℕ :=
  50 + (m + 1) * rleIterTime a logQ

def rleTime (m a logQ : ℕ) : ℕ :=
  2 + 6 * 8 + rleBodyTime m a logQ

def rleEnv (c y m a lQ wT blk off bit acc pow2 lb : ℕ) : Fin 12 → ℕ
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => m
  | ⟨3, _⟩ => a
  | ⟨4, _⟩ => lQ
  | ⟨5, _⟩ => wT
  | ⟨6, _⟩ => blk
  | ⟨7, _⟩ => off
  | ⟨8, _⟩ => bit
  | ⟨9, _⟩ => acc
  | ⟨10, _⟩ => pow2
  | ⟨11, _⟩ => lb

private theorem rleEnv_upd (c y m a lQ wT blk off bit acc pow2 lb v : ℕ) :
    (Function.update (rleEnv c y m a lQ wT blk off bit acc pow2 lb) (8 : Fin 12) v =
      rleEnv c y m a lQ wT blk off v acc pow2 lb) ∧
    (Function.update (rleEnv c y m a lQ wT blk off bit acc pow2 lb) (9 : Fin 12) v =
      rleEnv c y m a lQ wT blk off bit v pow2 lb) ∧
    (Function.update (rleEnv c y m a lQ wT blk off bit acc pow2 lb) (10 : Fin 12) v =
      rleEnv c y m a lQ wT blk off bit acc v lb) ∧
    (Function.update (rleEnv c y m a lQ wT blk off bit acc pow2 lb) (11 : Fin 12) v =
      rleEnv c y m a lQ wT blk off bit acc pow2 v) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)

def ReadLblElemPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ cfgPtr yPtr blk off bp storedTbl,
    args = [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, off] ∧
    bp.Valid cfg ∧ BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl ∧
    blk < bp.D + 1 ∧ off + bp.m ≤ bp.wH ∧
    (∀ e, e < bp.tblEntries →
      (findCommonRows bp.irredQ bp.logQ bp.a e
        (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)).length ≤ 30 ∨
      (storedTbl.getD e #[]).size = 0)

def ReadLblElemPost (cfg : MiniCfg) (dataBits : ℕ → Bool)
    (m0 args _m1 res : List ℕ) : Prop :=
  ∃ cfgPtr yPtr m a logQ wT blk off v,
    args = [cfgPtr, yPtr, m, a, logQ, wT, blk, off] ∧
    res = [v] ∧ v < 2 ^ m ∧
    (∀ bp storedTbl, bp.m = m → bp.a = a → bp.logQ = logQ → bp.wT = wT →
      bp.Valid cfg → BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl →
      blk < bp.D + 1 → off + bp.m ≤ bp.wH →
      (∀ e, e < bp.tblEntries →
        (findCommonRows bp.irredQ bp.logQ bp.a e
          (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)).length ≤ 30 ∨
        (storedTbl.getD e #[]).size = 0) →
      v = readLblElemPref
        (fun bit => hybridLblSpec dataBits bp
          (fun j => decide (m0.getD (yPtr + j) 0 = 1))
          storedTbl blk (bp.wT + off + bit))
        bp.m)

theorem readLblElemPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : ReadLblElemPre cfg m0.mem args) :
    ReadLblElemPre cfg m1.mem args := by
  rcases hpre with ⟨c, y, blk, off, bp, tbl, rfl, hv, hm, hb, ho, hcmn⟩
  exact ⟨c, y, blk, off, bp, tbl, rfl, hv, bstarMemOk_frameFalse hfr hm, hb, ho, hcmn⟩

theorem readLblElemPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : ReadLblElemPre cfg m.mem args) :
    ReadLblElemPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨c, y, blk, off, bp, tbl, rfl, hv, hm, hb, ho, hcmn⟩
  exact ⟨c, y, blk, off, bp, tbl, rfl, hv, (bstarMemOk_callPush hm).1, hb, ho, hcmn⟩

theorem readLblElemPost_frame {cfg : MiniCfg} {dataBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : ReadLblElemPost cfg dataBits m1.mem args m2.mem res) :
    ReadLblElemPost cfg dataBits m0.mem args m2.mem res := by
  rcases hpost with ⟨c, y, m, a, logQ, wT, blk, off, v, rfl, hres, hvlt, hv⟩
  refine ⟨c, y, m, a, logQ, wT, blk, off, v, rfl, hres, hvlt,
    fun bp tbl hm ha hl hwt hval hm0 hb ho hcmn => ?_⟩
  have hm1 := bstarMemOk_frameFalse h01 hm0
  rw [hv bp tbl hm ha hl hwt hval hm1 hb ho hcmn]
  have hy : ∀ j, j < bp.a →
      decide (m1.mem.getD (y + j) 0 = 1) = decide (m0.mem.getD (y + j) 0 = 1) := by
    intro j hj
    have hg := memFrame_false_range_getD h01 (fun k hk =>
      ⟨(hm0.2.2.2.2.2.1 k hk).1, (hm0.2.2.2.2.2.1 k hk).2.1⟩) j hj
    rw [hg.2.2]
  dsimp only [readLblElemPref]
  congr 1; funext acc bit
  simp only [hybridLblSpec_congr dataBits bp hy]

theorem readLblElem_execOk {lib : List MiniInstr} {fcrpOff hlOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hHl : MiniSubSpec (hybridLblCode fcrpOff) lib hlOff cfg dataBits witBits
      (HybridLblPre cfg) (HybridLblPost cfg dataBits)
      (fun args => hlMem (args.getD 2 0) (args.getD 3 0))
      (fun args => hlTime (args.getD 2 0) (args.getD 3 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (readLblElemCode hlOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          ReadLblElemPre cfg s.mem args ∧
          s.mem.length + rleMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) + 4 ≤
            cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤
            s.mem.length + rleMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          ReadLblElemPost cfg dataBits s.mem args s'.mem res)
        (fun _ => rleTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)) := by
  let bodyMem : List ℕ → ℕ := fun args =>
    rleBodyMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
  let bodyTime : List ℕ → ℕ := fun args =>
    rleBodyTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 8) (K := 12) bodyMem bodyTime
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := ReadLblElemPre cfg) (PostMem := ReadLblElemPost cfg dataBits) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut args vs cs fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => ?_)
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨cfgPtr, yPtr, blk, offLbl, bp, storedTbl, rfl, hval, hmem0, hblk, hoff,
    hcmn⟩
  have hmemS0 : BStarMemOk cfg s0.mem cfgPtr yPtr bp storedTbl :=
    bstarMemOk_frameFalse hfr0 hmem0
  let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
  let lblFn : ℕ → Bool := fun bit =>
    hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + offLbl + bit)
  have henv0 : (fun j : Fin 12 =>
      ([cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, offLbl] : List ℕ).getD j.1 0) =
      rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  let memBud := bodyMem [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, offLbl]
  have hmmBud : s0.mem.length + (200 + bp.m * rleIterMem bp.a bp.logQ) ≤ cfg.maxMem :=
    Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
  have hbodyTimeEq : bodyTime [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, offLbl] =
      50 + (bp.m + 1) * rleIterTime bp.a bp.logQ := rfl
  have hPreValid := hval
  rcases hval with ⟨hm1, hiq0, hiq1, hmW, hiqQ0, hiqQ1, haQ, h2W, h31W, hhW1, hhW2, hhaW, hDW,
    hadW, htblE, htblW, hwH, hQ, hjB, htP, hcB, hrpM, ha0M⟩
  have h2m1W : 2 ^ (bp.m + 1) ≤ 2 ^ cfg.W :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W' : 2 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  let SInit : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 12 s0
      (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl 0 0 1 0) vs cs 12 s
  have hInit : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 12).compile 0) (setLocalProg 0 10))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 12 s0
        (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl 0 0 0 0) vs cs 0 s)
      SInit 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits)
        (i := 10) (e := (MiniExpr.const 1 : MiniExpr 12))
        (P := fun s => FrameInv cfg Mut dataBits witBits fp 12 s0
          (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl 0 0 0 0) vs cs 0 s)
        (Q := SInit) (envOf := readEnv fp 12)
      (fun s hf => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc1 : (MiniExpr.const 1 : MiniExpr 12).memCost = 2 := rfl
        exact ⟨hf, h1W, by have := hf.2.2; have := hmmBud; omega⟩)
      (fun s s' hf hf' _ => by
        rw [miniFrameOk_readEnv_eq hf.1,
          (rleEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1] at hf'
        have hmc1 : (MiniExpr.const 1 : MiniExpr 12).memCost = 2 := rfl
        exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; rw [hmc1] at this; omega⟩))
  let Inv : MiniState → Prop := fun s =>
    ∃ bit lb, bit ≤ bp.m ∧
      FrameInv cfg Mut dataBits witBits fp 12 s0
        (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit
          (readLblElemPref lblFn bit) (2 ^ bit) lb)
        vs cs (50 + bit * rleIterMem bp.a bp.logQ) s
  let BodyPre : MiniState → Prop := fun s =>
    ∃ bit lb, bit < bp.m ∧
      FrameInv cfg Mut dataBits witBits fp 12 s0
        (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit
          (readLblElemPref lblFn bit) (2 ^ bit) lb)
        vs cs (70 + bit * rleIterMem bp.a bp.logQ) s
  let PostLoop : MiniState → Prop := fun s =>
    ∃ lb, FrameInv cfg Mut dataBits witBits fp 12 s0
      (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bp.m
        (readLblElemPref lblFn bp.m) (2 ^ bp.m) lb)
      vs cs (70 + bp.m * rleIterMem bp.a bp.logQ) s
  let Var : MiniState → ℕ := fun s => bp.m - (readEnv fp 12 s 8)
  let condE : MiniExpr 12 := .bin .lt (.var 8) (.var 2)
  have hmcc : condE.memCost ≤ 20 := by decide
  have htcc : condE.timeCost ≤ 10 := by decide
  let posE : MiniExpr 12 := .bin .add (.bin .add (.var 5) (.var 7)) (.var 8)
  let callArgs : List (MiniExpr 12) := [.var 0, .var 1, .var 3, .var 4, .var 6, posE]
  let callHl := seqMini (compileArgs 0 callArgs) (seqMini [⟨.call, hlOff⟩] (setLocalProg 0 11))
  let addBit := seqMini ((MiniExpr.var 11 : MiniExpr 12).compile 0)
    (ifJzMini []
      (seqMini ((MiniExpr.bin .add (.var 9) (.var 10) : MiniExpr 12).compile 0)
        (setLocalProg 0 9)))
  let mulPow := seqMini ((MiniExpr.bin .mul (.const 2) (.var 10) : MiniExpr 12).compile 0)
    (setLocalProg 0 10)
  let incBit := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 12).compile 0)
    (setLocalProg 0 8)
  let body := seqMini callHl (seqMini addBit (seqMini mulPow incBit))
  have hBodyOk : MiniExecBlockOk lib body cfg dataBits witBits BodyPre
      (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => rleIterTime bp.a bp.logQ - 15) := by
    refine miniExecBlockOk_mono
      (Pre' := BodyPre) (Post' := fun sc s' => Inv s' ∧ Var s' < Var sc)
      (fun _ h => h) (fun _ _ _ h => h) (fun _ _ => le_rfl) ?_
    intro code' hext' off' ms' b' rem' hc' hrel' hlen' hpc' hbp hcont'
    obtain ⟨bit0, lb0, hbitLt, hfB0⟩ := hbp
    let B1 : MiniState → Prop := fun s =>
      let res := if lblFn bit0 then 1 else 0
      FrameInv cfg Mut dataBits witBits fp 12 s0
        (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
          (readLblElemPref lblFn bit0) (2 ^ bit0) res)
        vs cs (70 + bit0 * rleIterMem bp.a bp.logQ + 110 + hlMem bp.a bp.logQ) s
    let B2 : MiniState → Prop := fun s =>
      let res := if lblFn bit0 then 1 else 0
      FrameInv cfg Mut dataBits witBits fp 12 s0
        (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
          (readLblElemPref lblFn (bit0 + 1)) (2 ^ bit0) res)
        vs cs (70 + bit0 * rleIterMem bp.a bp.logQ + 175 + hlMem bp.a bp.logQ) s
    let B3 : MiniState → Prop := fun s =>
      let res := if lblFn bit0 then 1 else 0
      FrameInv cfg Mut dataBits witBits fp 12 s0
        (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
          (readLblElemPref lblFn (bit0 + 1)) (2 ^ (bit0 + 1)) res)
        vs cs (70 + bit0 * rleIterMem bp.a bp.logQ + 210 + hlMem bp.a bp.logQ) s
    let B4 : MiniState → Prop := fun s =>
      let res := if lblFn bit0 then 1 else 0
      FrameInv cfg Mut dataBits witBits fp 12 s0
        (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl (bit0 + 1)
          (readLblElemPref lblFn (bit0 + 1)) (2 ^ (bit0 + 1)) res)
        vs cs (50 + (bit0 + 1) * rleIterMem bp.a bp.logQ) s
    have hCall : MiniStateOk lib callHl cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 12 s0
          (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
            (readLblElemPref lblFn bit0) (2 ^ bit0) lb0)
          vs cs (70 + bit0 * rleIterMem bp.a bp.logQ) s)
        B1 (hlTime bp.a bp.logQ + 70) :=
      let hmca : argsMemCost callArgs ≤ 90 := by decide
      let htca : argsTimeCost callArgs ≤ 60 := by decide
      let hposLtW : bp.wT + offLbl + bit0 < 2 ^ cfg.W := by
        have hltH : bp.wT + offLbl + bit0 < bp.wT + bp.wH := by omega
        have hleE : bp.wT + bp.wH ≤ bp.tblEntries := by
          rw [htblE]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
      miniStateOk_mono (c' := hlTime bp.a bp.logQ + 70) (fun _ h => h) (fun _ h => h)
        (by omega)
        (miniStateOk_callSet (Mut := Mut) (i := 11) (argEs := callArgs)
          (P := fun s => FrameInv cfg Mut dataBits witBits fp 12 s0
            (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
              (readLblElemPref lblFn bit0) (2 ^ bit0) lb0)
            vs cs (70 + bit0 * rleIterMem bp.a bp.logQ) s)
          (Q := B1) (envOf := readEnv fp 12) (maxExtra := hlMem bp.a bp.logQ)
          (maxTime := hlTime bp.a bp.logQ) hHl
          (fun _ _ _ => hybridLblPre_frameFalse)
          (fun _ _ _ _ _ _ => hybridLblPre_callPush)
          (fun _ _ _ _ _ h01 _ hp => hybridLblPost_frame h01 hp)
          (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
          (fun s hf1 => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have has : argsSafe cfg witBits s.mem
                (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
                  (readLblElemPref lblFn bit0) (2 ^ bit0) lb0) callArgs := by
              have hwtOff : bp.wT + offLbl < 2 ^ cfg.W := by omega
              exact ⟨trivial, trivial, trivial, trivial, trivial,
                ⟨Or.inl rfl, ⟨Or.inl rfl, trivial, trivial, hwtOff⟩, trivial, hposLtW⟩, trivial⟩
            have hevArgs' : evalArgs cfg witBits s.mem
                (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
                  (readLblElemPref lblFn bit0) (2 ^ bit0) lb0) callArgs =
                [cfgPtr, yPtr, bp.a, bp.logQ, blk, bp.wT + offLbl + bit0] := rfl
            have hmCur := bstarMemOk_frame_above (cut := fp) (by omega)
              (fun _ h => h.1) hfr0 hf1.2.1 hmem0
            refine ⟨hf1, has, ?_, ?_, ?_, ?_⟩
            · rw [hevArgs']
              exact ⟨cfgPtr, yPtr, blk, bp.wT + offLbl + bit0, bp, storedTbl, rfl,
                hPreValid, hmCur.1, hblk, by omega, hcmn⟩
            · rw [hevArgs']; exact le_rfl
            · rw [hevArgs']; exact le_rfl
            · rw [hevArgs']; dsimp only [List.getD, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.getD_some]
              have hlen1 := hf1.2.2
              have hbl : bit0 + 1 ≤ bp.m := hbitLt
              have hbm : (bit0 + 1) * rleIterMem bp.a bp.logQ ≤ bp.m * rleIterMem bp.a bp.logQ :=
                Nat.mul_le_mul_right _ hbl
              have hi : rleIterMem bp.a bp.logQ = hlMem bp.a bp.logQ + 280 := rfl
              rw [Nat.add_mul, Nat.one_mul, hi] at hbm
              have hmmB := hmmBud
              rw [hi] at hlen1 hmmB
              omega)
          (fun s s' retVal hf1 hf' _ hpost => by
            rcases hpost with ⟨c, y, a', lQ', bl, po, v, ha, hr, hvlt, hv⟩
            have hevArgs' : evalArgs cfg witBits s.mem
                (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
                  (readLblElemPref lblFn bit0) (2 ^ bit0) lb0) callArgs =
                [cfgPtr, yPtr, bp.a, bp.logQ, blk, bp.wT + offLbl + bit0] := rfl
            rw [miniFrameOk_readEnv_eq hf1.1, hevArgs'] at ha
            simp only [List.cons.injEq, and_true] at ha
            rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            cases hr
            have hmemS := bstarMemOk_frame_above (cut := fp) (by omega)
              (fun _ h => h.1) hfr0 hf1.2.1 hmem0
            have hevRet : retVal = if lblFn bit0 then 1 else 0 := by
              rw [hv bp storedTbl rfl rfl hPreValid hmemS.1 hblk (by omega) hcmn]
              have hyS : ∀ j, j < bp.a → decide (s.mem.getD (yPtr + j) 0 = 1) = yQ j := by
                intro j hj; dsimp only [yQ]; rw [hmemS.2 j hj]
              dsimp only [lblFn]
              rw [hybridLblSpec_congr dataBits bp hyS]
            rw [miniFrameOk_readEnv_eq hf1.1,
              (rleEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2] at hf'
            rw [hevRet] at hf'
            refine ⟨hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2; exact le_trans this (by omega)))
    have hAddBit : MiniStateOk lib addBit cfg dataBits witBits B1 B2 25 :=
      let cAdd : MiniExpr 12 := .var 11
      let hAThen : MiniStateOk lib [] cfg dataBits witBits
          (fun s => ∃ sm, B1 sm ∧ cAdd.eval cfg witBits sm.mem (readEnv fp 12 sm) = 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 12 (readEnv fp 12 sm) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) sm s ∧
            s.mem.length ≤ sm.mem.length + cAdd.memCost)
          B2 0 :=
        miniStateOk_mono (c' := 0)
          (fun s ⟨sm, hf1, hev0, hfs, hfr, hml⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1] at hev0 hfs
            have hfalse : lblFn bit0 = false := by
              dsimp only [cAdd, MiniExpr.eval, rleEnv] at hev0
              cases h : lblFn bit0 <;> simp_all
            have heq : readLblElemPref lblFn (bit0 + 1) = readLblElemPref lblFn bit0 := by
              rw [readLblElemPref_succ, hfalse]; rfl
            have hmca : cAdd.memCost ≤ 20 := by decide
            dsimp only [B2]; rw [heq]
            exact ⟨hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
              by have := hf1.2.2; omega⟩)
          (fun _ h => h) le_rfl miniStateOk_nil
      let hAElse : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 9) (.var 10) : MiniExpr 12).compile 0)
            (setLocalProg 0 9))
          cfg dataBits witBits
          (fun s => ∃ sm, B1 sm ∧ cAdd.eval cfg witBits sm.mem (readEnv fp 12 sm) ≠ 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 12 (readEnv fp 12 sm) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) sm s ∧
            s.mem.length ≤ sm.mem.length + cAdd.memCost)
          B2 15 :=
        let PAdd : MiniState → Prop := fun s =>
          lblFn bit0 = true ∧
          FrameInv cfg Mut dataBits witBits fp 12 s0
            (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
              (readLblElemPref lblFn bit0) (2 ^ bit0) (if lblFn bit0 then 1 else 0))
            vs cs (70 + bit0 * rleIterMem bp.a bp.logQ + 130 + hlMem bp.a bp.logQ) s
        let hPreA : ∀ s, (∃ sm, B1 sm ∧ cAdd.eval cfg witBits sm.mem (readEnv fp 12 sm) ≠ 0 ∧
            MiniFrameOk cfg Mut dataBits witBits s fp 12 (readEnv fp 12 sm) [] vs cs ∧
            MemFrame cfg.M (fun _ => False) sm s ∧
            s.mem.length ≤ sm.mem.length + cAdd.memCost) → PAdd s := by
          rintro s ⟨sm, hf1, hevNe, hfs, hfr, hml⟩
          rw [miniFrameOk_readEnv_eq hf1.1] at hevNe hfs
          have htrue : lblFn bit0 = true := by
            dsimp only [cAdd, MiniExpr.eval, rleEnv] at hevNe
            cases h : lblFn bit0 <;> simp_all
          have hmca : cAdd.memCost ≤ 20 := by decide
          exact ⟨htrue, hfs, memFrame_false_to_frameMut hf1.2.1 hfr,
            by have := hf1.2.2; omega⟩
        let eSum : MiniExpr 12 := .bin .add (.var 9) (.var 10)
        miniStateOk_mono (c' := 15) hPreA (fun _ h => h)
          (by
            have : eSum.timeCost ≤ 10 := by decide
            omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
            (i := 9) (e := eSum) (P := PAdd) (Q := B2) (envOf := readEnv fp 12)
            (fun s ⟨_, hf1⟩ => by
              rw [miniFrameOk_readEnv_eq hf1.1]
              have hlt : readLblElemPref lblFn bit0 + 2 ^ bit0 < 2 ^ cfg.W := by
                have h1 := readLblElemPref_lt lblFn bit0
                have h2 : 2 ^ (bit0 + 1) ≤ 2 ^ bp.m := Nat.pow_le_pow_right (by decide) hbitLt
                have h3 : 2 ^ bp.m ≤ 2 ^ cfg.W :=
                  Nat.pow_le_pow_right (by decide) (by omega)
                rw [Nat.pow_succ, Nat.mul_two] at h2
                omega
              have hmce : eSum.memCost ≤ 30 := by decide
              have hbm : (bit0 + 1) * rleIterMem bp.a bp.logQ ≤ bp.m * rleIterMem bp.a bp.logQ :=
                Nat.mul_le_mul_right _ hbitLt
              have hi : rleIterMem bp.a bp.logQ = hlMem bp.a bp.logQ + 280 := rfl
              rw [Nat.add_mul, Nat.one_mul, hi] at hbm
              have hlen1 := hf1.2.2; have hmmB := hmmBud
              rw [hi] at hlen1 hmmB
              exact ⟨hf1, ⟨Or.inl rfl, trivial, trivial, hlt⟩, by omega⟩)
            (fun s s' ⟨htrue, hf1⟩ hf' _ => by
              rw [miniFrameOk_readEnv_eq hf1.1,
                (rleEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _).2.1] at hf'
              have hev : eSum.eval cfg witBits s.mem
                  (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
                    (readLblElemPref lblFn bit0) (2 ^ bit0) (if lblFn bit0 then 1 else 0)) =
                  readLblElemPref lblFn (bit0 + 1) := by
                dsimp only [eSum, MiniExpr.eval, miniBinEval, rleEnv]
                rw [readLblElemPref_succ, htrue]; rfl
              rw [hev] at hf'
              have hmce : eSum.memCost ≤ 30 := by decide
              exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
      miniStateOk_mono (c' := 25) (fun _ h => h) (fun _ h => h)
        (by
          have : cAdd.timeCost ≤ 5 := by decide
          omega)
        (miniStateOk_ifExpr (readEnv fp 12) cAdd vs cs
          (fun s hf1 => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hmca : cAdd.memCost ≤ 20 := by decide
            have hbm : (bit0 + 1) * rleIterMem bp.a bp.logQ ≤ bp.m * rleIterMem bp.a bp.logQ :=
              Nat.mul_le_mul_right _ hbitLt
            have hi : rleIterMem bp.a bp.logQ = hlMem bp.a bp.logQ + 280 := rfl
            rw [Nat.add_mul, Nat.one_mul, hi] at hbm
            have hlen1 := hf1.2.2; have hmmB := hmmBud
            rw [hi] at hlen1 hmmB
            exact ⟨hf1.1, trivial, by omega⟩)
          hAThen hAElse
          (fun s hf => ⟨hf.1.1.hLen, by
            have hlen1 := hf.2.2
            have hbm : (bit0 + 1) * rleIterMem bp.a bp.logQ ≤ bp.m * rleIterMem bp.a bp.logQ :=
              Nat.mul_le_mul_right _ hbitLt
            have hi : rleIterMem bp.a bp.logQ = hlMem bp.a bp.logQ + 280 := rfl
            rw [Nat.add_mul, Nat.one_mul, hi] at hbm
            have hmmB := hmmBud
            rw [hi] at hlen1 hmmB
            omega⟩)
          (fun s p hf => frameInv_with_pc p hf))
    have hMulPow : MiniStateOk lib mulPow cfg dataBits witBits B2 B3 15 :=
      let eMul : MiniExpr 12 := .bin .mul (.const 2) (.var 10)
      miniStateOk_mono (c' := 15) (fun _ h => h) (fun _ h => h)
        (by
          have : eMul.timeCost ≤ 10 := by decide
          omega)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (i := 10) (e := eMul) (P := B2) (Q := B3) (envOf := readEnv fp 12)
          (fun s hf1 => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hlt : 2 * 2 ^ bit0 < 2 ^ cfg.W := by
              rw [← Nat.mul_comm (2 ^ bit0) 2, ← Nat.pow_succ]
              have h1 : 2 ^ (bit0 + 1) ≤ 2 ^ bp.m := Nat.pow_le_pow_right (by decide) hbitLt
              have h2 : 2 ^ bp.m < 2 ^ (bp.m + 1) :=
                Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
              omega
            have hmcm : eMul.memCost ≤ 20 := by decide
            have hbm : (bit0 + 1) * rleIterMem bp.a bp.logQ ≤ bp.m * rleIterMem bp.a bp.logQ :=
              Nat.mul_le_mul_right _ hbitLt
            have hi : rleIterMem bp.a bp.logQ = hlMem bp.a bp.logQ + 280 := rfl
            rw [Nat.add_mul, Nat.one_mul, hi] at hbm
            have hlen1 := hf1.2.2; have hmmB := hmmBud
            rw [hi] at hlen1 hmmB
            exact ⟨hf1, ⟨by simp [isMiniBinOp], h2W', trivial, hlt⟩, by omega⟩)
          (fun s s' hf1 hf' _ => by
            rw [miniFrameOk_readEnv_eq hf1.1,
              (rleEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1] at hf'
            have hev : eMul.eval cfg witBits s.mem
                (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
                  (readLblElemPref lblFn (bit0 + 1)) (2 ^ bit0) (if lblFn bit0 then 1 else 0)) =
                2 ^ (bit0 + 1) := by
              dsimp only [eMul, MiniExpr.eval, miniBinEval, rleEnv]
              rw [Nat.pow_succ, Nat.mul_comm]
            rw [hev] at hf'
            have hmcm : eMul.memCost ≤ 20 := by decide
            exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
    have hIncBit : MiniStateOk lib incBit cfg dataBits witBits B3 B4 15 :=
      let eInc : MiniExpr 12 := .bin .add (.var 8) (.const 1)
      miniStateOk_mono (c' := 15) (fun _ h => h) (fun _ h => h)
        (by
          have : eInc.timeCost ≤ 10 := by decide
          omega)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (i := 8) (e := eInc) (P := B3) (Q := B4) (envOf := readEnv fp 12)
          (fun s hf1 => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hlt : bit0 + 1 < 2 ^ cfg.W := by
              have h1 : bit0 + 1 ≤ bp.m := hbitLt
              have h2 : bp.m + 1 < 2 ^ cfg.W :=
                lt_of_lt_of_le (Nat.lt_pow_self (a := 2) (n := bp.m + 1) (by decide)) h2m1W
              omega
            have hmci : eInc.memCost ≤ 20 := by decide
            have hbm : (bit0 + 1) * rleIterMem bp.a bp.logQ ≤ bp.m * rleIterMem bp.a bp.logQ :=
              Nat.mul_le_mul_right _ hbitLt
            have hi : rleIterMem bp.a bp.logQ = hlMem bp.a bp.logQ + 280 := rfl
            rw [Nat.add_mul, Nat.one_mul, hi] at hbm
            have hlen1 := hf1.2.2; rw [hi] at hlen1
            have hmmB := hmmBud; rw [hi] at hmmB
            exact ⟨hf1, ⟨Or.inl rfl, trivial, h1W, hlt⟩, by omega⟩)
          (fun s s' hf1 hf' _ => by
            rw [miniFrameOk_readEnv_eq hf1.1,
              (rleEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _).1] at hf'
            have hmci : eInc.memCost ≤ 20 := by decide
            have hi : rleIterMem bp.a bp.logQ = hlMem bp.a bp.logQ + 280 := rfl
            exact ⟨hf'.1, hf'.2.1, by
              have := hf'.2.2; rw [hi] at this; rw [Nat.add_mul, Nat.one_mul, hi]; omega⟩))
    have hSeq : MiniStateOk lib body cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 12 s0
          (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl bit0
            (readLblElemPref lblFn bit0) (2 ^ bit0) lb0)
          vs cs (70 + bit0 * rleIterMem bp.a bp.logQ) s)
        B4 (hlTime bp.a bp.logQ + 70 + (25 + (15 + 15))) :=
      miniStateOk_seq hCall (miniStateOk_seq hAddBit (miniStateOk_seq hMulPow hIncBit))
    have hSub : hlTime bp.a bp.logQ + 70 + (25 + (15 + 15)) ≤
        rleIterTime bp.a bp.logQ - 15 := by
      dsimp only [rleIterTime]; omega
    have hPostB4 : ∀ s, B4 s → Inv s ∧ Var s < Var ms' := fun s hf4 => by
      have hVms : Var ms' = bp.m - bit0 := by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfB0.1]; rfl
      have hVs : Var s = bp.m - (bit0 + 1) := by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf4.1]; rfl
      refine ⟨⟨bit0 + 1, if lblFn bit0 then 1 else 0, hbitLt, hf4⟩, by omega⟩
    exact miniHaltsWith_mono (Nat.add_le_add_right hSub rem')
      (hSeq hext' hc' hrel' hlen' hpc' hfB0 fun ms'' hpc'' hb4 =>
        hcont' ms'' hpc'' (hPostB4 ms'' hb4))
  have hLoop : MiniStateOk lib (whileMini (condE.compile 0) body) cfg dataBits witBits
      SInit PostLoop ((bp.m + 1) * rleIterTime bp.a bp.logQ) :=
    let hW : MiniExecBlockOk lib (whileMini (condE.compile 0) body) cfg dataBits witBits
        Inv (fun _ s' => PostLoop s')
        (fun s => (Var s + 1) * (condE.timeCost + (rleIterTime bp.a bp.logQ - 15) + 2)) :=
      miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 12) condE
        (rleIterTime bp.a bp.logQ - 15) vs cs
        (fun s ⟨bit, lb, hle, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hbitW : bit < 2 ^ cfg.W := by
            have : bit ≤ bp.m := hle
            have h2 : bp.m + 1 < 2 ^ cfg.W :=
              lt_of_lt_of_le (Nat.lt_pow_self (a := 2) (n := bp.m + 1) (by decide)) h2m1W
            omega
          have hbm : bit * rleIterMem bp.a bp.logQ ≤ bp.m * rleIterMem bp.a bp.logQ :=
            Nat.mul_le_mul_right _ hle
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
            by have := hf.2.2; have := hmmBud; have := hmcc; omega⟩)
        hBodyOk
        (fun s s1 ⟨bit, lb, hle, hf⟩ hfr hml hfs hev0 => by
          rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
          have hge : ¬ bit < bp.m := by
            dsimp only [condE, MiniExpr.eval, miniBinEval, rleEnv] at hev0
            intro h; simp [h] at hev0
          have hbeq : bit = bp.m := by omega
          subst hbeq
          exact ⟨lb, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
            by have := hf.2.2; have := hmcc; omega⟩)
        (fun s s1 ⟨bit, lb, hle, hf⟩ hfr hml hfs hevNe => by
          rw [miniFrameOk_readEnv_eq hf.1] at hevNe hfs
          have hlt : bit < bp.m := by
            dsimp only [condE, MiniExpr.eval, miniBinEval, rleEnv] at hevNe
            by_contra h; simp [h] at hevNe
          have hV1 : Var s1 = bp.m - bit := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs]; rfl
          have Vs0 : Var s = bp.m - bit := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
          exact ⟨⟨bit, lb, hlt, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
            by have := hf.2.2; have := hmcc; omega⟩, by omega⟩)
        (fun sc s' _ ⟨bit, lb, hle, hf⟩ => by
          have hbm : bit * rleIterMem bp.a bp.logQ ≤ bp.m * rleIterMem bp.a bp.logQ :=
            Nat.mul_le_mul_right _ hle
          exact ⟨hf.1.1.hLen, by have := hf.2.2; have := hmmBud; omega⟩)
        (fun s p ⟨bit, lb, hlt, hf⟩ => ⟨bit, lb, hlt, frameInv_with_pc p hf⟩)
        (fun s p => rfl)
        (fun s p ⟨bit, lb, hle, hf⟩ => ⟨bit, lb, hle, frameInv_with_pc p hf⟩)
        (fun s p ⟨lb, hf⟩ => ⟨lb, frameInv_with_pc p hf⟩)
        (fun s ⟨bit, lb, hlt, hf⟩ => by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hlt)
    miniExecBlockOk_mono
      (fun s hf => ⟨0, 0, Nat.zero_le _, by
        refine ⟨hf.1, hf.2.1, by have := hf.2.2; omega⟩⟩)
      (fun _ _ _ h => h)
      (fun s hs => by
        have heq : Var s = bp.m := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hs.1]; rfl
        rw [heq]
        have hmul : condE.timeCost + (rleIterTime bp.a bp.logQ - 15) + 2 ≤
            rleIterTime bp.a bp.logQ := by
          dsimp only [rleIterTime]; have := htcc; omega
        exact Nat.mul_le_mul_left _ hmul)
      hW
  have hRetRaw : MiniStateOk lib (seqMini ((MiniExpr.var 9 : MiniExpr 12).compile 0) freeFrameProg)
      cfg dataBits witBits PostLoop
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 12) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + (70 + bp.m * rleIterMem bp.a bp.logQ) +
          (MiniExpr.var 9 : MiniExpr 12).memCost + 4 ∧
        ReadLblElemPost cfg dataBits s0.mem
          [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, offLbl] s'.mem res)
      ((MiniExpr.var 9 : MiniExpr 12).timeCost + 2) :=
    miniStateOk_returnExpr (K := 12) (envOf := readEnv fp 12)
      (Δ := 70 + bp.m * rleIterMem bp.a bp.logQ)
      (PostMem := ReadLblElemPost cfg dataBits)
      (args := [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, offLbl])
      hBound
      (fun s ⟨lb, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hm9 : (MiniExpr.var 9 : MiniExpr 12).memCost ≤ 20 := by decide
        exact ⟨hf, trivial, by have := hf.2.2; have := hmmBud; omega⟩)
      (fun s s' ⟨lb, hf⟩ _ _ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        refine ⟨cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, offLbl,
          readLblElemPref lblFn bp.m, rfl, rfl, readLblElemPref_lt lblFn bp.m,
          fun bp1 tbl1 _ _ _ _ hval1 hm1 hb1 ho1 _ => ?_⟩
        have hb1' := bstarParams_eq_of_memOk hmemS0 hm1
        subst hb1'
        rw [readLblElemPref_eq_finRange, readLblElemPref_eq_finRange]
        congr 1; funext acc bit
        have hpos : bp.wT + offLbl + bit.val < bp.wT + bp.wH := by omega
        have hy0S : ∀ j, j < bp.a → decide (s0.mem.getD (yPtr + j) 0 = 1) = yQ j :=
          fun j hj => by
            have hg := memFrame_false_range_getD hfr0 (fun k hk =>
              ⟨(hmem0.2.2.2.2.2.1 k hk).1, (hmem0.2.2.2.2.2.1 k hk).2.1⟩) j hj
            dsimp only [yQ]; rw [hg.2.2]
        have hcongr := hybridLblSpec_congr dataBits bp hy0S tbl1 blk (bp.wT + offLbl + bit.val)
        have heq := hybridLblSpec_eq_of_memOk hmemS0 hm1 hval1 dataBits yQ hblk hpos
        dsimp only [lblFn]
        rw [hcongr, ← heq])
  have hRet : MiniStateOk lib (seqMini ((MiniExpr.var 9 : MiniExpr 12).compile 0) freeFrameProg)
      cfg dataBits witBits PostLoop
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 12) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + memBud ∧
        ReadLblElemPost cfg dataBits orig.mem
          [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, offLbl] s'.mem res) 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h)
      (fun _ ⟨res, hm, hf, hml, hp⟩ => ⟨res, hm, hf, by
        have hm9 : (MiniExpr.var 9 : MiniExpr 12).memCost ≤ 20 := by decide
        dsimp only [memBud, bodyMem, rleBodyMem, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
        omega, readLblElemPost_frame hfr0 hp⟩) (by decide) hRetRaw
  have hBody : MiniStateOk lib (readLblElemBody hlOff) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 12 s0
        (rleEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.wT blk offLbl 0 0 0 0) vs cs 0 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 12) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + memBud ∧
        ReadLblElemPost cfg dataBits orig.mem
          [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, offLbl] s'.mem res)
      (bodyTime [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, offLbl]) := by
    rw [hbodyTimeEq]
    exact miniStateOk_mono (c' := 50 + (bp.m + 1) * rleIterTime bp.a bp.logQ)
      (fun _ h => h) (fun _ h => h) (by omega)
      (miniStateOk_seq hInit (miniStateOk_seq hLoop hRet))
  exact hBody hext hc hrel hlenC hpc hf0 fun ms' hpc' hpost =>
    hcont ms' hpc' hpost

theorem readLblElem_spec {lib : List MiniInstr} {fcrpOff hlOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hHl : MiniSubSpec (hybridLblCode fcrpOff) lib hlOff cfg dataBits witBits
      (HybridLblPre cfg) (HybridLblPost cfg dataBits)
      (fun args => hlMem (args.getD 2 0) (args.getD 3 0))
      (fun args => hlTime (args.getD 2 0) (args.getD 3 0)))
    (entryOff : ℕ)
    (hLen : entryOff + (readLblElemCode hlOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (readLblElemCode hlOff ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniSubSpec (readLblElemCode hlOff) lib entryOff cfg dataBits witBits
      (ReadLblElemPre cfg) (ReadLblElemPost cfg dataBits)
      (fun args => rleMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))
      (fun args => rleTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (readLblElem_execOk hHl)

end ReadLblElem

/-! ### Shared Helpers for `checkBStarWitness` -/

section BStarHelpers

theorem evalDeg30Addr_lt {irredQ logQ polyCode rowVal : ℕ}
    (hpLo : 2 ^ logQ ≤ irredQ) (hpHi : irredQ < 2 ^ (logQ + 1)) :
    evalDeg30Addr irredQ logQ polyCode rowVal < 2 ^ logQ := by
  dsimp only [evalDeg30Addr, evalGFPoly]
  rw [evalGFPolyLoop_eq]
  exact evalGFPolyLoop_lt hpLo hpHi (Nat.two_pow_pos logQ) fun _ _ =>
    Nat.mod_lt _ (Nat.two_pow_pos logQ)

def bstarArrExt (dataBits : ℕ → Bool) (bp : BStarParams) : Fin bp.a → Fin bp.Q → Bool :=
  fun r col => dataBits (bp.a0 + r.1 * bp.Q + col.1)

def BStarTableOk (bp : BStarParams) (storedTbl : Array (Array Bool)) : Prop :=
  ∀ e, e < bp.tblEntries →
    (findCommonRows bp.irredQ bp.logQ bp.a e
      (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)).length ≤ 30 ∨
    (storedTbl.getD e #[]).size = 0

def bstarHashAccPref (irred m hashGam : ℕ) (pBits : ℕ → Bool) (blk k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc d =>
    acc ^^^ gfMul irred m (if pBits (blk + 1 + d) then 1 else 0)
      (gfPowLoop irred m hashGam d 1 m)) 0

theorem bstarHashAccPref_succ (irred m hashGam : ℕ) (pBits : ℕ → Bool) (blk k : ℕ) :
    bstarHashAccPref irred m hashGam pBits blk (k + 1) =
      bstarHashAccPref irred m hashGam pBits blk k ^^^
        gfMul irred m (if pBits (blk + 1 + k) then 1 else 0)
          (gfPowLoop irred m hashGam k 1 m) := by
  simp [bstarHashAccPref, List.range_succ, List.foldl_append]

theorem bstarHashAccPref_lt {irred m hashGam : ℕ} {pBits : ℕ → Bool} {blk k : ℕ}
    (hpLo : 2 ^ m ≤ irred) (hpHi : irred < 2 ^ (m + 1)) :
    bstarHashAccPref irred m hashGam pBits blk k < 2 ^ m := by
  induction k with
  | zero => simp [bstarHashAccPref]
  | succ k ih =>
    rw [bstarHashAccPref_succ]
    exact Nat.xor_lt_two_pow ih (gfMul_lt hpLo hpHi)

private theorem ite_bool_congr {α : Type} {b1 b2 : Bool} {x y : α} (h : b1 = b2) :
    (if b1 then x else y) = if b2 then x else y := by
  subst h; rfl

private theorem readLblElemPref_congr {f1 f2 : ℕ → Bool} {n : ℕ}
    (h : ∀ k, k < n → f1 k = f2 k) :
    readLblElemPref f1 n = readLblElemPref f2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [readLblElemPref_succ, readLblElemPref_succ,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private theorem xor_mod2_eq_bool (p hE : Bool) (prod : ℕ) :
    (if ((if p then 1 else 0) ^^^ (prod % 2)) = (if hE then 1 else 0) then 1 else 0) =
      if decide (Bool.xor p (gfLambda prod) = hE) then 1 else 0 := by
  dsimp only [gfLambda]
  rcases Nat.mod_two_eq_zero_or_one prod with hmod | hmod <;>
    cases p <;> cases hE <;> simp [hmod]

private theorem list_range_all_eq_finRange (n : ℕ) (f : ℕ → Bool) :
    (List.range n).all f = (List.finRange n).all (fun k => f k.val) := by
  have hr : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hr, List.all_map]; rfl

private theorem list_range_all_succ (n : ℕ) (f : ℕ → Bool) :
    (List.range (n + 1)).all f = ((List.range n).all f && f n) := by
  simp [List.range_succ]

end BStarHelpers

/-! ### Subroutine 3: `bstarHashCheck` -/

section BStarHashCheck

def bhcLoadSlot (slotIdx : ℕ) : MiniExpr 15 :=
  .load (.bin .add (.var 0) (.const slotIdx))

def bhcLimExpr : MiniExpr 15 :=
  .bin .sub (.var 5) (.bin .add (.var 7) (.const 1))

def bhcPrExpr : MiniExpr 15 :=
  .witBit (.bin .add (.var 6) (.bin .add (.bin .add (.var 7) (.const 1)) (.var 12)))

def bhcRetExpr : MiniExpr 15 :=
  .bin .eq
    (.bin .bxor (.witBit (.bin .add (.var 6) (.var 7))) (.bin .mod (.var 14) (.const 2)))
    (.var 10)

/-- Locals (`K = 15`): `0: cfgPtr`, `1: yPtr`, `2: m`, `3: a`, `4: logQ`, `5: D`, `6: pOff`,
`7: blk`, `8: hashGam`, `9: hashBet`, `10: hashE`, `11: lim`, `12: d`, `13: acc`, `14: tmp`. -/
def bstarHashCheckBody (gfMulOff gfPowOff hlOff rleOff : ℕ) : List MiniInstr :=
  let argsRle0 : List (MiniExpr 15) :=
    [.var 0, .var 1, .var 2, .var 3, .var 4, bhcLoadSlot 7, .var 7, .const 0]
  let argsRleM : List (MiniExpr 15) :=
    [.var 0, .var 1, .var 2, .var 3, .var 4, bhcLoadSlot 7, .var 7, .var 2]
  let argsHl : List (MiniExpr 15) :=
    [.var 0, .var 1, .var 3, .var 4, .var 7,
      .bin .add (bhcLoadSlot 7) (.bin .mul (.const 2) (.var 2))]
  let s1 := seqMini (compileArgs 0 argsRle0) (seqMini [⟨.call, rleOff⟩] (setLocalProg 0 8))
  let s2 := seqMini (compileArgs 0 argsRleM) (seqMini [⟨.call, rleOff⟩] (setLocalProg 0 9))
  let s3 := seqMini (compileArgs 0 argsHl) (seqMini [⟨.call, hlOff⟩] (setLocalProg 0 10))
  let s4 := seqMini (bhcLimExpr.compile 0) (setLocalProg 0 11)
  let s5 := seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 12)
  let s6 := seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 13)
  let argsPow : List (MiniExpr 15) :=
    [bhcLoadSlot 0, .var 2, .var 8, .var 12, .const 1, .var 2]
  let argsMul : List (MiniExpr 15) :=
    [bhcLoadSlot 0, .var 2, bhcPrExpr, .var 14]
  let loopStep := seqMini
    (seqMini (compileArgs 0 argsPow) (seqMini [⟨.call, gfPowOff⟩] (setLocalProg 0 14)))
    (seqMini
      (seqMini (compileArgs 0 argsMul) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
      (seqMini
        (seqMini ((MiniExpr.bin .bxor (.var 13) (.var 14) : MiniExpr 15).compile 0)
          (setLocalProg 0 13))
        (seqMini ((MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 15).compile 0)
          (setLocalProg 0 12))))
  let loop := whileMini ((MiniExpr.bin .lt (.var 12) (.var 11) : MiniExpr 15).compile 0)
    loopStep
  let argsMulFin : List (MiniExpr 15) :=
    [bhcLoadSlot 0, .var 2, .var 9, .var 13]
  let postLoop := seqMini (compileArgs 0 argsMulFin)
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14))
  let ret := seqMini (bhcRetExpr.compile 0) freeFrameProg
  seqMini s1 (seqMini s2 (seqMini s3 (seqMini s4 (seqMini s5 (seqMini s6
    (seqMini loop (seqMini postLoop ret)))))))

def bstarHashCheckCode (gfMulOff gfPowOff hlOff rleOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 8 15) (bstarHashCheckBody gfMulOff gfPowOff hlOff rleOff)

def bhcIterMem (m : ℕ) : ℕ :=
  gfPowMem m m + (m * 370 + 360) + 600

def bhcBodyMem (m a logQ D : ℕ) : ℕ :=
  2 * rleMem m a logQ + hlMem a logQ + (D + 1) * bhcIterMem m + (m * 370 + 360) + 1200

def bhcMem (m a logQ D : ℕ) : ℕ :=
  15 + 4 + 14 * 8 + bhcBodyMem m a logQ D

def bhcIterTime (m : ℕ) : ℕ :=
  gfPowTime m m + (m * 198 + 262) + 500

def bhcBodyTime (m a logQ D : ℕ) : ℕ :=
  2 * rleTime m a logQ + hlTime a logQ + (D + 1) * (bhcIterTime m + 15) +
    (m * 198 + 262) + 800

def bhcTime (m a logQ D : ℕ) : ℕ :=
  2 + 6 * 8 + bhcBodyTime m a logQ D

def bhcEnv (c y m a lQ D pOff blk gam bet hE lim d acc tmp : ℕ) : Fin 15 → ℕ
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => m
  | ⟨3, _⟩ => a
  | ⟨4, _⟩ => lQ
  | ⟨5, _⟩ => D
  | ⟨6, _⟩ => pOff
  | ⟨7, _⟩ => blk
  | ⟨8, _⟩ => gam
  | ⟨9, _⟩ => bet
  | ⟨10, _⟩ => hE
  | ⟨11, _⟩ => lim
  | ⟨12, _⟩ => d
  | ⟨13, _⟩ => acc
  | ⟨14, _⟩ => tmp

private theorem bhcEnv_upd (c y m a lQ D pOff blk gam bet hE lim d acc tmp v : ℕ) :
    (Function.update (bhcEnv c y m a lQ D pOff blk gam bet hE lim d acc tmp) (8 : Fin 15) v =
      bhcEnv c y m a lQ D pOff blk v bet hE lim d acc tmp) ∧
    (Function.update (bhcEnv c y m a lQ D pOff blk gam bet hE lim d acc tmp) (9 : Fin 15) v =
      bhcEnv c y m a lQ D pOff blk gam v hE lim d acc tmp) ∧
    (Function.update (bhcEnv c y m a lQ D pOff blk gam bet hE lim d acc tmp) (10 : Fin 15) v =
      bhcEnv c y m a lQ D pOff blk gam bet v lim d acc tmp) ∧
    (Function.update (bhcEnv c y m a lQ D pOff blk gam bet hE lim d acc tmp) (11 : Fin 15) v =
      bhcEnv c y m a lQ D pOff blk gam bet hE v d acc tmp) ∧
    (Function.update (bhcEnv c y m a lQ D pOff blk gam bet hE lim d acc tmp) (12 : Fin 15) v =
      bhcEnv c y m a lQ D pOff blk gam bet hE lim v acc tmp) ∧
    (Function.update (bhcEnv c y m a lQ D pOff blk gam bet hE lim d acc tmp) (13 : Fin 15) v =
      bhcEnv c y m a lQ D pOff blk gam bet hE lim d v tmp) ∧
    (Function.update (bhcEnv c y m a lQ D pOff blk gam bet hE lim d acc tmp) (14 : Fin 15) v =
      bhcEnv c y m a lQ D pOff blk gam bet hE lim d acc v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)

def BStarHashCheckPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ cfgPtr yPtr pOff blk bp storedTbl,
    args = [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk] ∧
    bp.Valid cfg ∧ BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl ∧ blk < bp.D ∧
    pOff + bp.D < 2 ^ cfg.W ∧ pOff + 2 * bp.hIdx < 2 ^ cfg.W ∧
    BStarTableOk bp storedTbl

def bstarHashRowSpec (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (bp : BStarParams)
    (yQ : ℕ → Bool) (storedTbl : Array (Array Bool)) (pOff blk : ℕ) : Bool :=
  let pBits : ℕ → Bool := fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false
  let hashGam := readLblElemPref
    (fun bit => hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + bit)) bp.m
  let hashBet := readLblElemPref
    (fun bit => hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + bp.m + bit)) bp.m
  let hashE := hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + 2 * bp.m)
  let accSum := bstarHashAccPref bp.irred bp.m hashGam pBits blk (bp.D - (blk + 1))
  let rhs := gfLambda (gfMul bp.irred bp.m hashBet accSum)
  decide (Bool.xor (pBits blk) rhs = hashE)

theorem bstarHashRowSpec_congr (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) {yQ1 yQ2 : ℕ → Bool} (hy : ∀ j, j < bp.a → yQ1 j = yQ2 j)
    (storedTbl : Array (Array Bool)) (pOff blk : ℕ) :
    bstarHashRowSpec cfg dataBits witBits bp yQ1 storedTbl pOff blk =
      bstarHashRowSpec cfg dataBits witBits bp yQ2 storedTbl pOff blk := by
  dsimp only [bstarHashRowSpec]
  have hgam : readLblElemPref
      (fun bit => hybridLblSpec dataBits bp yQ1 storedTbl blk (bp.wT + bit)) bp.m =
      readLblElemPref
        (fun bit => hybridLblSpec dataBits bp yQ2 storedTbl blk (bp.wT + bit)) bp.m := by
    dsimp only [readLblElemPref]; congr 1; funext acc bit
    exact ite_bool_congr (hybridLblSpec_congr dataBits bp hy storedTbl blk _)
  have hbet : readLblElemPref
      (fun bit => hybridLblSpec dataBits bp yQ1 storedTbl blk (bp.wT + bp.m + bit)) bp.m =
      readLblElemPref
        (fun bit => hybridLblSpec dataBits bp yQ2 storedTbl blk (bp.wT + bp.m + bit)) bp.m := by
    dsimp only [readLblElemPref]; congr 1; funext acc bit
    exact ite_bool_congr (hybridLblSpec_congr dataBits bp hy storedTbl blk _)
  have he : hybridLblSpec dataBits bp yQ1 storedTbl blk (bp.wT + 2 * bp.m) =
      hybridLblSpec dataBits bp yQ2 storedTbl blk (bp.wT + 2 * bp.m) :=
    hybridLblSpec_congr dataBits bp hy storedTbl blk _
  rw [hgam, hbet, he]

def BStarHashCheckPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (m0 args _m1 res : List ℕ) : Prop :=
  ∃ cfgPtr yPtr m a logQ D pOff blk v,
    args = [cfgPtr, yPtr, m, a, logQ, D, pOff, blk] ∧
    res = [v] ∧ v < 2 ∧
    (∀ bp storedTbl, bp.m = m → bp.a = a → bp.logQ = logQ → bp.D = D →
      bp.Valid cfg → BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl → blk < bp.D →
      pOff + bp.D < 2 ^ cfg.W → pOff + 2 * bp.hIdx < 2 ^ cfg.W →
      BStarTableOk bp storedTbl →
      v = if bstarHashRowSpec cfg dataBits witBits bp
        (fun j => decide (m0.getD (yPtr + j) 0 = 1)) storedTbl pOff blk then 1 else 0)

theorem bstarHashCheckPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : BStarHashCheckPre cfg m0.mem args) :
    BStarHashCheckPre cfg m1.mem args := by
  rcases hpre with ⟨c, y, pOff, blk, bp, tbl, rfl, hv, hm, hblk, hpD, hpH, htb⟩
  exact ⟨c, y, pOff, blk, bp, tbl, rfl, hv, bstarMemOk_frameFalse hfr hm, hblk, hpD, hpH, htb⟩

theorem bstarHashCheckPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : BStarHashCheckPre cfg m.mem args) :
    BStarHashCheckPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨c, y, pOff, blk, bp, tbl, rfl, hv, hm, hblk, hpD, hpH, htb⟩
  exact ⟨c, y, pOff, blk, bp, tbl, rfl, hv, (bstarMemOk_callPush hm).1, hblk, hpD, hpH, htb⟩

theorem bstarHashCheckPost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : BStarHashCheckPost cfg dataBits witBits m1.mem args m2.mem res) :
    BStarHashCheckPost cfg dataBits witBits m0.mem args m2.mem res := by
  rcases hpost with ⟨c, y, m, a, logQ, D, pOff, blk, v, rfl, hres, hvlt, hv⟩
  refine ⟨c, y, m, a, logQ, D, pOff, blk, v, rfl, hres, hvlt,
    fun bp tbl hm ha hl hD hval hm0 hb hpD hpH htb => ?_⟩
  have hm1 := bstarMemOk_frameFalse h01 hm0
  rw [hv bp tbl hm ha hl hD hval hm1 hb hpD hpH htb]
  have hy : ∀ j, j < bp.a →
      decide (m1.mem.getD (y + j) 0 = 1) = decide (m0.mem.getD (y + j) 0 = 1) := by
    intro j hj
    have hg := memFrame_false_range_getD h01 (fun k hk =>
      ⟨(hm0.2.2.2.2.2.1 k hk).1, (hm0.2.2.2.2.2.1 k hk).2.1⟩) j hj
    rw [hg.2.2]
  rw [bstarHashRowSpec_congr cfg dataBits witBits bp hy]

private theorem ite_witBit_eq (f : ℕ → Bool) (wLen idx : ℕ) :
    (if idx < wLen then (if f idx then 1 else 0) else 0) =
      if (if idx < wLen then f idx else false) then 1 else 0 := by
  by_cases h : idx < wLen <;> simp [h]

private theorem bhc_s2_pre {sLen s0Len maxM rleM hlM d iterM gfpM D c370 argsM bud : ℕ}
    (hs : sLen ≤ s0Len + (2 * rleM + hlM + 440 + d * iterM + gfpM + 250))
    (hbud : s0Len + bud ≤ maxM)
    (hdef : bud = 2 * rleM + hlM + (D + 1) * iterM + c370 + 1200)
    (hd : D * iterM ≤ (D + 1) * iterM) (hi : iterM = gfpM + c370 + 600)
    (hm1 : d * iterM + iterM ≤ D * iterM) (hma : argsM ≤ 120) :
    sLen + argsM + (5 + 4 + 14 * 4 + c370) + 20 ≤ maxM := by omega

private theorem bhc_s2_post {sLen s0Len rleM hlM d iterM gfpM argsM c370 : ℕ}
    (hs : sLen ≤ s0Len + ((2 * rleM + hlM + 440 + d * iterM + gfpM + 250) + argsM +
      (5 + 4 + 14 * 4 + c370) + 12)) (hma : argsM ≤ 120) :
    sLen ≤ s0Len + (2 * rleM + hlM + 440 + d * iterM + gfpM + c370 + 480) := by omega

private theorem bhc_s3_post {sLen s0Len rleM hlM d iterM gfpM c370 mx : ℕ}
    (hs : sLen ≤ s0Len + ((2 * rleM + hlM + 440 + d * iterM + gfpM + c370 + 480) + mx + 10))
    (hmx : mx ≤ 25) :
    sLen ≤ s0Len + (2 * rleM + hlM + 440 + d * iterM + gfpM + c370 + 520) := by omega

private theorem bhc_fin_pre {sLen s0Len maxM rleM hlM D iterM argsM c370 bud : ℕ}
    (hs : sLen ≤ s0Len + (2 * rleM + hlM + 440 + D * iterM + 30))
    (hbud : s0Len + bud ≤ maxM)
    (hdef : bud = 2 * rleM + hlM + (D + 1) * iterM + c370 + 1200)
    (hd : D * iterM ≤ (D + 1) * iterM) (hma : argsM ≤ 100) :
    sLen + argsM + (5 + 4 + 14 * 4 + c370) + 20 ≤ maxM := by omega

private theorem bhc_fin_post {sLen s0Len rleM hlM D iterM c370 argsM : ℕ}
    (hs : sLen ≤ s0Len + ((2 * rleM + hlM + 440 + D * iterM + 30) + argsM +
      (5 + 4 + 14 * 4 + c370) + 12)) (hma : argsM ≤ 100) :
    sLen ≤ s0Len + (2 * rleM + hlM + 440 + D * iterM + c370 + 250) := by omega

private theorem bhc_ret_pre {sLen s0Len maxM rleM hlM D iterM c370 mr bud : ℕ}
    (hs : sLen ≤ s0Len + (2 * rleM + hlM + 440 + D * iterM + c370 + 250))
    (hbud : s0Len + bud ≤ maxM)
    (hdef : bud = 2 * rleM + hlM + (D + 1) * iterM + c370 + 1200)
    (hd : D * iterM ≤ (D + 1) * iterM) (hmr : mr ≤ 50) :
    sLen + mr + 12 ≤ maxM := by omega

private theorem bhc_ret_post {sLen s0Len rleM hlM D iterM c370 mr bud : ℕ}
    (hs : sLen ≤ s0Len + (2 * rleM + hlM + 440 + D * iterM + c370 + 250) + mr + 4)
    (hdef : bud = 2 * rleM + hlM + (D + 1) * iterM + c370 + 1200)
    (hd : D * iterM ≤ (D + 1) * iterM) (hmr : mr ≤ 50) :
    sLen ≤ s0Len + bud := by omega

theorem bstarHashCheck_execOk {lib : List MiniInstr}
    {gfMulOff gfPowOff hlOff rleOff fcrpOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib
      gfMulOff cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hGfPow : MiniSubSpec (gfPowLoopCode gfMulOff) lib gfPowOff cfg dataBits witBits
      (fun _ args => ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ base < 2 ^ m ∧ acc < 2 ^ m ∧
        2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W ∧ fuel < 2 ^ cfg.W)
      (fun _ args _ res => ∃ irred m base e acc fuel,
        args = [irred, m, base, e, acc, fuel] ∧
        res = [gfPowLoop irred m base e acc fuel])
      (fun args => 7 + 4 + 14 * 6 + gfPowMem (args.getD 1 0) (args.getD 5 0))
      (fun args => 2 + 6 * 6 + gfPowTime (args.getD 1 0) (args.getD 5 0)))
    (hHl : MiniSubSpec (hybridLblCode fcrpOff) lib hlOff cfg dataBits witBits
      (HybridLblPre cfg) (HybridLblPost cfg dataBits)
      (fun args => hlMem (args.getD 2 0) (args.getD 3 0))
      (fun args => hlTime (args.getD 2 0) (args.getD 3 0)))
    (hRle : MiniSubSpec (readLblElemCode hlOff) lib rleOff cfg dataBits witBits
      (ReadLblElemPre cfg) (ReadLblElemPost cfg dataBits)
      (fun args => rleMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))
      (fun args => rleTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (bstarHashCheckCode gfMulOff gfPowOff hlOff rleOff)
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          BStarHashCheckPre cfg s.mem args ∧
          s.mem.length + bhcMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
            (args.getD 5 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length +
            bhcMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          BStarHashCheckPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => bhcTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)) := by
  let bodyMem : List ℕ → ℕ := fun args =>
    bhcBodyMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
  let bodyTime : List ℕ → ℕ := fun args =>
    bhcBodyTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 8) (K := 15) bodyMem bodyTime
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := BStarHashCheckPre cfg) (PostMem := BStarHashCheckPost cfg dataBits witBits)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut args vs cs fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => ?_)
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨cfgPtr, yPtr, pOff, blk, bp, storedTbl, rfl, hval, hmem0, hblk, hpD, hpH,
    htb⟩
  have hmemS0 : BStarMemOk cfg s0.mem cfgPtr yPtr bp storedTbl :=
    bstarMemOk_frameFalse hfr0 hmem0
  have hmemS0 : BStarMemOk cfg s0.mem cfgPtr yPtr bp storedTbl :=
    bstarMemOk_frameFalse hfr0 hmem0
  let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
  let pBits : ℕ → Bool := fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false
  let hashGam := readLblElemPref
    (fun bit => hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + bit)) bp.m
  let hashBet := readLblElemPref
    (fun bit => hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + bp.m + bit)) bp.m
  let hashE := if hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + 2 * bp.m)
    then 1 else 0
  let lim := bp.D - (blk + 1)
  have henv0 : (fun j : Fin 15 =>
      ([cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk] : List ℕ).getD j.1 0) =
      bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk 0 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hmmBud : s0.mem.length + bhcBodyMem bp.m bp.a bp.logQ bp.D ≤ cfg.maxMem :=
    Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
  have hDStep : bp.D * bhcIterMem bp.m ≤ (bp.D + 1) * bhcIterMem bp.m :=
    Nat.mul_le_mul_right _ (Nat.le_add_right bp.D 1)
  have hbhcIterEq : bhcIterMem bp.m = gfPowMem bp.m bp.m + (bp.m * 370 + 360) + 600 := rfl
  have hvalCopy := hval
  rcases hval with ⟨hm1, hiq0, hiq1, hmW, hiqQ0, hiqQ1, haQ, h2W, h31W, hhW1, hhW2, hhaW, hDW,
    hadW, htblE, htblW, hwH, hQ, hjB, htP, hcB, hrpM, ha0M⟩
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W' : 2 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hW2W : cfg.W < 2 ^ cfg.W := Nat.lt_pow_self (by decide)
  have hmLTW : bp.m < 2 ^ cfg.W := by omega
  have h2mLTW : 2 * bp.m < 2 ^ cfg.W := by omega
  have hwt2mW : bp.wT + 2 * bp.m < 2 ^ cfg.W := by
    have h1 : bp.wT + 2 * bp.m < bp.wT + bp.wH := by omega
    have h2 : bp.wT + bp.wH ≤ (bp.D + 1) * (bp.wT + bp.wH) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos bp.D)
    omega
  have hloadSafe : ∀ (i : ℕ) (hi : i < 18) (s : MiniState) (Δ : ℕ) env,
      FrameInv cfg Mut dataBits witBits fp 15 s0 env vs cs Δ s →
      env 0 = cfgPtr →
      (bhcLoadSlot i).safe cfg witBits s.mem env ∧
      (bhcLoadSlot i).eval cfg witBits s.mem env = bp.slot i := by
    intro i hi s Δ env hf he0
    have h0 := hmem0.2.2.2.2.1 i hi
    have hs0 := hmemS0.2.2.2.2.1 i hi
    have hnot : ¬ (fp ≤ cfgPtr + i ∧ cfgPtr + i < fp + 15) := by omega
    have hiW : i < 2 ^ cfg.W := lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by decide) cfg.hW5)
    have hcW : cfgPtr + i < 2 ^ cfg.W := by have := hmem0.1; omega
    have hsLen : cfgPtr + i < s.mem.length := lt_of_lt_of_le hs0.1 hf.2.1.1
    have hget : s.mem.getD (cfgPtr + i) 0 = bp.slot i := by
      rw [List.getD_eq_getElem?_getD, hf.2.1.2 (cfgPtr + i) hs0.1 hnot h0.2.1,
        ← List.getD_eq_getElem?_getD, hs0.2.2]
    refine ⟨⟨⟨Or.inl rfl, trivial, hiW,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hcW⟩,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hsLen,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact h0.2.1⟩, ?_⟩
    dsimp only [bhcLoadSlot, MiniExpr.eval, miniBinEval]; rw [he0]; exact hget
  have hbstarMem : ∀ {s : MiniState} {Δ : ℕ} {env : Fin 15 → ℕ},
      FrameInv cfg Mut dataBits witBits fp 15 s0 env vs cs Δ s →
      BStarMemOk cfg s.mem cfgPtr yPtr bp storedTbl ∧
      (∀ j, j < bp.a → s.mem.getD (yPtr + j) 0 = orig.mem.getD (yPtr + j) 0) :=
    fun hf => bstarMemOk_frame_above (cut := fp) (by omega) (fun _ h => h.1) hfr0 hf.2.1 hmem0
  let argsRle0 : List (MiniExpr 15) :=
    [.var 0, .var 1, .var 2, .var 3, .var 4, bhcLoadSlot 7, .var 7, .const 0]
  let argsRleM : List (MiniExpr 15) :=
    [.var 0, .var 1, .var 2, .var 3, .var 4, bhcLoadSlot 7, .var 7, .var 2]
  let argsHl : List (MiniExpr 15) :=
    [.var 0, .var 1, .var 3, .var 4, .var 7,
      .bin .add (bhcLoadSlot 7) (.bin .mul (.const 2) (.var 2))]
  let S1 : MiniState → Prop := fun s =>
    hashGam < 2 ^ bp.m ∧
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam 0 0 0 0 0 0) vs cs
      (rleMem bp.m bp.a bp.logQ + 120) s
  let S2 : MiniState → Prop := fun s =>
    hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet 0 0 0 0 0) vs cs
      (2 * rleMem bp.m bp.a bp.logQ + 240) s
  let S3 : MiniState → Prop := fun s =>
    hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE 0 0 0 0) vs cs
      (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 360) s
  let S4 : MiniState → Prop := fun s =>
    hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim 0 0 0) vs cs
      (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 400) s
  let S5 : MiniState → Prop := fun s =>
    hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim 0 0 0) vs cs
      (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 420) s
  let S6 : MiniState → Prop := fun s =>
    hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim 0 0 0) vs cs
      (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440) s
  have hS1 : MiniStateOk lib
      (seqMini (compileArgs 0 argsRle0) (seqMini [⟨.call, rleOff⟩] (setLocalProg 0 8)))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
        (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk 0 0 0 0 0 0 0) vs cs 0 s)
      S1 (rleTime bp.m bp.a bp.logQ + 100) :=
    let hCall : MiniStateOk lib
        (seqMini (compileArgs 0 argsRle0) (seqMini [⟨.call, rleOff⟩] (setLocalProg 0 8)))
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
          (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk 0 0 0 0 0 0 0) vs cs 0 s)
        S1 (argsTimeCost argsRle0 + rleTime bp.m bp.a bp.logQ + 7) :=
      miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 8) (argEs := argsRle0)
        (PreMem := ReadLblElemPre cfg) (PostMem := ReadLblElemPost cfg dataBits)
        (MemExtra := fun args => rleMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))
        (TimeCost := fun args => rleTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))
        (maxExtra := rleMem bp.m bp.a bp.logQ) (maxTime := rleTime bp.m bp.a bp.logQ)
        (envOf := readEnv fp 15) hRle
        (fun _ _ _ hfr hp => readLblElemPre_frameFalse hfr hp)
        (fun _ _ _ _ _ _ hp => readLblElemPre_callPush hp)
        (fun _ _ _ _ _ h01 _ hp => readLblElemPost_frame h01 hp)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs7, hev7⟩ := hloadSafe 7 (by decide) s 0 _ hf rfl
          change (bhcLoadSlot 7).eval cfg witBits s.mem _ = bp.wT at hev7
          have has : argsSafe cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk 0 0 0 0 0 0 0) argsRle0 :=
            ⟨trivial, trivial, trivial, trivial, trivial, hs7, trivial, Nat.two_pow_pos _, trivial⟩
          have hevA : evalArgs cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk 0 0 0 0 0 0 0) argsRle0 =
              [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, 0] := by
            dsimp only [argsRle0, evalArgs, List.map]; rw [hev7]; rfl
          have hmA : argsMemCost argsRle0 ≤ 100 := by decide
          refine ⟨hf, has, ?_, le_rfl, le_rfl, ?_⟩
          · rw [hevA]
            exact ⟨cfgPtr, yPtr, blk, 0, bp, storedTbl, rfl, hvalCopy, (hbstarMem hf).1,
              by omega, by omega, htb⟩
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD_some]
            have := hf.2.2; have hmm := hmmBud; have := hDStep
            dsimp only [bhcBodyMem] at hmm
            omega)
        (fun s s' retVal hf hf' _ hpost => by
          rcases hpost with ⟨c', y', m', a', lQ', wT', blk', off', v', ha, hres, hvlt, hv⟩
          have hev7 : (bhcLoadSlot 7).eval cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk 0 0 0 0 0 0 0) = bp.wT :=
            (hloadSafe 7 (by decide) s 0 _ hf rfl).2
          have hevA : evalArgs cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk 0 0 0 0 0 0 0) argsRle0 =
              [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, 0] := by
            dsimp only [argsRle0, evalArgs, List.map]; rw [hev7]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at ha
          rw [hevA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          cases hres
          have hmemS := hbstarMem hf
          have hveq := hv bp storedTbl rfl rfl rfl rfl hvalCopy hmemS.1 (by omega) (by omega) htb
          have hgamEq : retVal = hashGam := by
            rw [hveq]; dsimp only [hashGam]
            apply readLblElemPref_congr
            intro bit _
            have hy : ∀ j, j < bp.a →
                decide (s.mem.getD (yPtr + j) 0 = 1) = yQ j := fun j hj => by
              dsimp only [yQ]; rw [hmemS.2 j hj]
            rw [hybridLblSpec_congr dataBits bp hy storedTbl blk (bp.wT + 0 + bit), Nat.add_zero]
          have hmA : argsMemCost argsRle0 ≤ 100 := by decide
          rw [miniFrameOk_readEnv_eq hf.1,
            (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1, hgamEq] at hf'
          refine ⟨by rw [← hgamEq]; exact hvlt, hf'.1, hf'.2.1, ?_⟩
          have := hf'.2.2
          omega)
    miniStateOk_mono (c' := rleTime bp.m bp.a bp.logQ + 100) (fun _ h => h) (fun _ h => h)
      (by have : argsTimeCost argsRle0 ≤ 60 := (by decide); omega) hCall
  have hS2 : MiniStateOk lib
      (seqMini (compileArgs 0 argsRleM) (seqMini [⟨.call, rleOff⟩] (setLocalProg 0 9)))
      cfg dataBits witBits S1 S2 (rleTime bp.m bp.a bp.logQ + 100) :=
    let hCall : MiniStateOk lib
        (seqMini (compileArgs 0 argsRleM) (seqMini [⟨.call, rleOff⟩] (setLocalProg 0 9)))
        cfg dataBits witBits S1 S2 (argsTimeCost argsRleM + rleTime bp.m bp.a bp.logQ + 7) :=
      miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 9) (argEs := argsRleM)
        (PreMem := ReadLblElemPre cfg) (PostMem := ReadLblElemPost cfg dataBits)
        (MemExtra := fun args => rleMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))
        (TimeCost := fun args => rleTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))
        (maxExtra := rleMem bp.m bp.a bp.logQ) (maxTime := rleTime bp.m bp.a bp.logQ)
        (envOf := readEnv fp 15) hRle
        (fun _ _ _ hfr hp => readLblElemPre_frameFalse hfr hp)
        (fun _ _ _ _ _ _ hp => readLblElemPre_callPush hp)
        (fun _ _ _ _ _ h01 _ hp => readLblElemPost_frame h01 hp)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
        (fun s ⟨_, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs7, hev7⟩ := hloadSafe 7 (by decide) s _ _ hf rfl
          change (bhcLoadSlot 7).eval cfg witBits s.mem _ = bp.wT at hev7
          have has : argsSafe cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam 0 0 0 0 0 0)
              argsRleM :=
            ⟨trivial, trivial, trivial, trivial, trivial, hs7, trivial, trivial, trivial⟩
          have hevA : evalArgs cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam 0 0 0 0 0 0)
              argsRleM =
              [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, bp.m] := by
            dsimp only [argsRleM, evalArgs, List.map]; rw [hev7]; rfl
          have hmA : argsMemCost argsRleM ≤ 100 := by decide
          refine ⟨hf, has, ?_, le_rfl, le_rfl, ?_⟩
          · rw [hevA]
            exact ⟨cfgPtr, yPtr, blk, bp.m, bp, storedTbl, rfl, hvalCopy, (hbstarMem hf).1,
              by omega, by omega, htb⟩
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD_some]
            have := hf.2.2; have hmm := hmmBud; have := hDStep
            dsimp only [bhcBodyMem] at hmm
            omega)
        (fun s s' retVal ⟨hglt, hf⟩ hf' _ hpost => by
          rcases hpost with ⟨c', y', m', a', lQ', wT', blk', off', v', ha, hres, hvlt, hv⟩
          have hev7 : (bhcLoadSlot 7).eval cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam 0 0 0 0 0 0) = bp.wT :=
            (hloadSafe 7 (by decide) s _ _ hf rfl).2
          have hevA : evalArgs cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam 0 0 0 0 0 0)
              argsRleM =
              [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.wT, blk, bp.m] := by
            dsimp only [argsRleM, evalArgs, List.map]; rw [hev7]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at ha
          rw [hevA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          cases hres
          have hmemS := hbstarMem hf
          have hveq := hv bp storedTbl rfl rfl rfl rfl hvalCopy hmemS.1 (by omega) (by omega) htb
          have hbetEq : retVal = hashBet := by
            rw [hveq]; dsimp only [hashBet]
            apply readLblElemPref_congr
            intro bit _
            have hy : ∀ j, j < bp.a →
                decide (s.mem.getD (yPtr + j) 0 = 1) = yQ j := fun j hj => by
              dsimp only [yQ]; rw [hmemS.2 j hj]
            rw [hybridLblSpec_congr dataBits bp hy storedTbl blk (bp.wT + bp.m + bit)]
          have hmA : argsMemCost argsRleM ≤ 100 := by decide
          rw [miniFrameOk_readEnv_eq hf.1,
            (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1, hbetEq] at hf'
          refine ⟨hglt, by rw [← hbetEq]; exact hvlt, hf'.1, hf'.2.1, ?_⟩
          have := hf'.2.2
          omega)
    miniStateOk_mono (c' := rleTime bp.m bp.a bp.logQ + 100) (fun _ h => h) (fun _ h => h)
      (by have : argsTimeCost argsRleM ≤ 60 := (by decide); omega) hCall
  have hS3 : MiniStateOk lib
      (seqMini (compileArgs 0 argsHl) (seqMini [⟨.call, hlOff⟩] (setLocalProg 0 10)))
      cfg dataBits witBits S2 S3 (hlTime bp.a bp.logQ + 100) :=
    let hCall : MiniStateOk lib
        (seqMini (compileArgs 0 argsHl) (seqMini [⟨.call, hlOff⟩] (setLocalProg 0 10)))
        cfg dataBits witBits S2 S3 (argsTimeCost argsHl + hlTime bp.a bp.logQ + 7) :=
      miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 10) (argEs := argsHl)
        (PreMem := HybridLblPre cfg) (PostMem := HybridLblPost cfg dataBits)
        (MemExtra := fun args => hlMem (args.getD 2 0) (args.getD 3 0))
        (TimeCost := fun args => hlTime (args.getD 2 0) (args.getD 3 0))
        (maxExtra := hlMem bp.a bp.logQ) (maxTime := hlTime bp.a bp.logQ)
        (envOf := readEnv fp 15) hHl
        (fun _ _ _ hfr hp => hybridLblPre_frameFalse hfr hp)
        (fun _ _ _ _ _ _ hp => hybridLblPre_callPush hp)
        (fun _ _ _ _ _ h01 _ hp => hybridLblPost_frame h01 hp)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
        (fun s ⟨_, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs7, hev7⟩ := hloadSafe 7 (by decide) s _ _ hf rfl
          change (bhcLoadSlot 7).eval cfg witBits s.mem _ = bp.wT at hev7
          have hsPos : (MiniExpr.bin .add (bhcLoadSlot 7) (.bin .mul (.const 2) (.var 2)) :
              MiniExpr 15).safe cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet 0 0 0 0 0) := by
            refine ⟨by simp [isMiniBinOp], hs7, ⟨by simp [isMiniBinOp], h2W', trivial, ?_⟩, ?_⟩
            · dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bhcEnv]; exact h2mLTW
            · dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bhcEnv]
              rw [hev7]; exact hwt2mW
          have has : argsSafe cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet 0 0 0 0 0)
              argsHl :=
            ⟨trivial, trivial, trivial, trivial, trivial, hsPos, trivial⟩
          have hevA : evalArgs cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet 0 0 0 0 0)
              argsHl =
              [cfgPtr, yPtr, bp.a, bp.logQ, blk, bp.wT + 2 * bp.m] := by
            dsimp only [argsHl, evalArgs, List.map, MiniExpr.eval, miniBinEval]; rw [hev7]; rfl
          have hmA : argsMemCost argsHl ≤ 100 := by decide
          refine ⟨hf, has, ?_, le_rfl, le_rfl, ?_⟩
          · rw [hevA]
            exact ⟨cfgPtr, yPtr, blk, bp.wT + 2 * bp.m, bp, storedTbl, rfl, hvalCopy,
              (hbstarMem hf).1, by omega, by omega, htb⟩
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD_some]
            have := hf.2.2; have hmm := hmmBud; have := hDStep
            dsimp only [bhcBodyMem] at hmm
            omega)
        (fun s s' retVal ⟨hglt, hblt, hf⟩ hf' _ hpost => by
          rcases hpost with ⟨c', y', a', lQ', blk', pos', v', ha, hres, _, hv⟩
          have hev7 : (bhcLoadSlot 7).eval cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet 0 0 0 0 0) =
              bp.wT :=
            (hloadSafe 7 (by decide) s _ _ hf rfl).2
          have hevA : evalArgs cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet 0 0 0 0 0)
              argsHl =
              [cfgPtr, yPtr, bp.a, bp.logQ, blk, bp.wT + 2 * bp.m] := by
            dsimp only [argsHl, evalArgs, List.map, MiniExpr.eval, miniBinEval]; rw [hev7]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at ha
          rw [hevA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          cases hres
          have hmemS := hbstarMem hf
          have hveq := hv bp storedTbl rfl rfl hvalCopy hmemS.1 (by omega) (by omega) htb
          have hhEEq : retVal = hashE := by
            rw [hveq]; dsimp only [hashE]
            have hy : ∀ j, j < bp.a →
                decide (s.mem.getD (yPtr + j) 0 = 1) = yQ j := fun j hj => by
              dsimp only [yQ]; rw [hmemS.2 j hj]
            rw [hybridLblSpec_congr dataBits bp hy storedTbl blk (bp.wT + 2 * bp.m)]
          have hmA : argsMemCost argsHl ≤ 100 := by decide
          rw [miniFrameOk_readEnv_eq hf.1,
            (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1, hhEEq] at hf'
          refine ⟨hglt, hblt, hf'.1, hf'.2.1, ?_⟩
          have := hf'.2.2
          omega)
    miniStateOk_mono (c' := hlTime bp.a bp.logQ + 100) (fun _ h => h) (fun _ h => h)
      (by have : argsTimeCost argsHl ≤ 60 := (by decide); omega) hCall
  have hS4 : MiniStateOk lib (seqMini (bhcLimExpr.compile 0) (setLocalProg 0 11))
      cfg dataBits witBits S3 S4 30 :=
    miniStateOk_mono (c' := 30) (fun _ h => h) (fun _ h => h)
      (by have : bhcLimExpr.timeCost ≤ 25 := (by decide); omega)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 11) (e := bhcLimExpr) (P := S3) (Q := S4) (envOf := readEnv fp 15)
        (fun s ⟨_, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hsL : bhcLimExpr.safe cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE
                0 0 0 0) :=
            ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bhcEnv]; omega⟩,
              trivial⟩
          have hmL : bhcLimExpr.memCost ≤ 30 := by decide
          exact ⟨hf, hsL, by
            have := hf.2.2; have hmm := hmmBud; have := hDStep
            dsimp only [bhcBodyMem] at hmm
            omega⟩)
        (fun s s' ⟨hglt, hblt, hf⟩ hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.1] at hf'
          have hmL : bhcLimExpr.memCost ≤ 30 := by decide
          exact ⟨hglt, hblt, hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS5 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 12))
      cfg dataBits witBits S4 S5 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 12) (e := (MiniExpr.const 0 : MiniExpr 15)) (P := S4) (Q := S5)
        (envOf := readEnv fp 15)
        (fun s ⟨_, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm0 : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
          exact ⟨hf, Nat.two_pow_pos _, by
            have := hf.2.2; have hmm := hmmBud; have := hDStep
            dsimp only [bhcBodyMem] at hmm
            omega⟩)
        (fun s s' ⟨hglt, hblt, hf⟩ hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.1] at hf'
          have hm0 : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
          exact ⟨hglt, hblt, hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS6 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 15).compile 0) (setLocalProg 0 13))
      cfg dataBits witBits S5 S6 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 13) (e := (MiniExpr.const 0 : MiniExpr 15)) (P := S5) (Q := S6)
        (envOf := readEnv fp 15)
        (fun s ⟨_, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm0 : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
          exact ⟨hf, Nat.two_pow_pos _, by
            have := hf.2.2; have hmm := hmmBud; have := hDStep
            dsimp only [bhcBodyMem] at hmm
            omega⟩)
        (fun s s' ⟨hglt, hblt, hf⟩ hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.1] at hf'
          have hm0 : (MiniExpr.const 0 : MiniExpr 15).memCost = 2 := rfl
          exact ⟨hglt, hblt, hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  let Inv : MiniState → Prop := fun s =>
    ∃ d tmp, d ≤ lim ∧ hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
      FrameInv cfg Mut dataBits witBits fp 15 s0
        (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
          (bstarHashAccPref bp.irred bp.m hashGam pBits blk d) tmp) vs cs
        (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 + d * bhcIterMem bp.m) s
  let BodyPreAt : ℕ → MiniState → Prop := fun d s =>
    ∃ tmp, hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
      FrameInv cfg Mut dataBits witBits fp 15 s0
        (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
          (bstarHashAccPref bp.irred bp.m hashGam pBits blk d) tmp) vs cs
        (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 + d * bhcIterMem bp.m + 30) s
  let BodyPre : MiniState → Prop := fun s => ∃ d, d < lim ∧ BodyPreAt d s
  let PostLoop : MiniState → Prop := fun s =>
    ∃ tmp, hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
      FrameInv cfg Mut dataBits witBits fp 15 s0
        (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim lim
          (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim) tmp) vs cs
        (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 + bp.D * bhcIterMem bp.m + 30) s
  let Var : MiniState → ℕ := fun s => lim - readEnv fp 15 s 12
  let argsPow : List (MiniExpr 15) :=
    [bhcLoadSlot 0, .var 2, .var 8, .var 12, .const 1, .var 2]
  let argsMul : List (MiniExpr 15) :=
    [bhcLoadSlot 0, .var 2, bhcPrExpr, .var 14]
  let loopStep := seqMini
    (seqMini (compileArgs 0 argsPow) (seqMini [⟨.call, gfPowOff⟩] (setLocalProg 0 14)))
    (seqMini
      (seqMini (compileArgs 0 argsMul) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
      (seqMini
        (seqMini ((MiniExpr.bin .bxor (.var 13) (.var 14) : MiniExpr 15).compile 0)
          (setLocalProg 0 13))
        (seqMini ((MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 15).compile 0)
          (setLocalProg 0 12))))
  let Step1At : ℕ → MiniState → Prop := fun d s =>
    hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
      FrameInv cfg Mut dataBits witBits fp 15 s0
        (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
          (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
          (gfPowLoop bp.irred bp.m hashGam d 1 bp.m)) vs cs
        (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 + d * bhcIterMem bp.m +
          gfPowMem bp.m bp.m + 250) s
  let Step2At : ℕ → MiniState → Prop := fun d s =>
    hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
      FrameInv cfg Mut dataBits witBits fp 15 s0
        (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
          (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
          (gfMul bp.irred bp.m (if pBits (blk + 1 + d) then 1 else 0)
            (gfPowLoop bp.irred bp.m hashGam d 1 bp.m))) vs cs
        (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 + d * bhcIterMem bp.m +
          gfPowMem bp.m bp.m + (bp.m * 370 + 360) + 480) s
  let Step3At : ℕ → MiniState → Prop := fun d s =>
    hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
      FrameInv cfg Mut dataBits witBits fp 15 s0
        (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
          (bstarHashAccPref bp.irred bp.m hashGam pBits blk (d + 1))
          (gfMul bp.irred bp.m (if pBits (blk + 1 + d) then 1 else 0)
            (gfPowLoop bp.irred bp.m hashGam d 1 bp.m))) vs cs
        (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 + d * bhcIterMem bp.m +
          gfPowMem bp.m bp.m + (bp.m * 370 + 360) + 520) s
  let NextAt : ℕ → MiniState → Prop := fun d s =>
    hashGam < 2 ^ bp.m ∧ hashBet < 2 ^ bp.m ∧
      FrameInv cfg Mut dataBits witBits fp 15 s0
        (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim (d + 1)
          (bstarHashAccPref bp.irred bp.m hashGam pBits blk (d + 1))
          (gfMul bp.irred bp.m (if pBits (blk + 1 + d) then 1 else 0)
            (gfPowLoop bp.irred bp.m hashGam d 1 bp.m))) vs cs
        (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 + (d + 1) * bhcIterMem bp.m) s
  have hIter : ∀ d, d < lim →
      MiniStateOk lib loopStep cfg dataBits witBits (BodyPreAt d) (NextAt d)
        (bhcIterTime bp.m) := by
    intro d hdl
    have hStep1 : MiniStateOk lib
        (seqMini (compileArgs 0 argsPow) (seqMini [⟨.call, gfPowOff⟩] (setLocalProg 0 14)))
        cfg dataBits witBits (BodyPreAt d) (Step1At d) (gfPowTime bp.m bp.m + 120) :=
      let hCall : MiniStateOk lib
          (seqMini (compileArgs 0 argsPow) (seqMini [⟨.call, gfPowOff⟩] (setLocalProg 0 14)))
          cfg dataBits witBits (BodyPreAt d) (Step1At d)
          (argsTimeCost argsPow + (2 + 6 * 6 + gfPowTime bp.m bp.m) + 7) :=
        miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 14) (argEs := argsPow)
          (PreMem := fun _ args => ∃ irred m base e acc fuel,
            args = [irred, m, base, e, acc, fuel] ∧ 2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧
            base < 2 ^ m ∧ acc < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W ∧ fuel < 2 ^ cfg.W)
          (PostMem := fun _ args _ res => ∃ irred m base e acc fuel,
            args = [irred, m, base, e, acc, fuel] ∧
            res = [gfPowLoop irred m base e acc fuel])
          (MemExtra := fun args => 7 + 4 + 14 * 6 + gfPowMem (args.getD 1 0) (args.getD 5 0))
          (TimeCost := fun args => 2 + 6 * 6 + gfPowTime (args.getD 1 0) (args.getD 5 0))
          (maxExtra := 7 + 4 + 14 * 6 + gfPowMem bp.m bp.m)
          (maxTime := 2 + 6 * 6 + gfPowTime bp.m bp.m)
          (envOf := readEnv fp 15) hGfPow
          (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, _, _, _, hres⟩ => by rw [hres]; rfl)
          (fun s ⟨tmp, hglt, hblt, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have ⟨hs0, hev0⟩ := hloadSafe 0 (by decide) s _ _ hf rfl
            change (bhcLoadSlot 0).eval cfg witBits s.mem _ = bp.irred at hev0
            have has : argsSafe cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d) tmp) argsPow :=
              ⟨hs0, trivial, trivial, trivial, h1W, trivial, trivial⟩
            have hevA : evalArgs cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d) tmp) argsPow =
                [bp.irred, bp.m, hashGam, d, 1, bp.m] := by
              dsimp only [argsPow, evalArgs, List.map]; rw [hev0]; rfl
            have hmA : argsMemCost argsPow ≤ 100 := by decide
            have h1m : 1 < 2 ^ bp.m :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm1)
            have hdW : d < 2 ^ cfg.W := by
              have : d < bp.D := by omega
              exact lt_trans this hDW
            have hm1' : d * bhcIterMem bp.m + bhcIterMem bp.m ≤ bp.D * bhcIterMem bp.m := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right _ (by omega)
            refine ⟨hf, has, ?_, le_rfl, le_rfl, ?_⟩
            · rw [hevA]
              exact ⟨bp.irred, bp.m, hashGam, d, 1, bp.m, rfl, hiq0, hiq1, hglt, h1m,
                hmW, hdW, hmLTW⟩
            · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.getD_some]
              have := hf.2.2; have hmm := hmmBud; have := hDStep; have := hbhcIterEq
              dsimp only [bhcBodyMem] at hmm ⊢
              omega)
          (fun s s' retVal ⟨tmp, hglt, hblt, hf⟩ hf' _ hpost => by
            rcases hpost with ⟨irred', m', base', e', acc', fuel', ha, hres⟩
            have hev0 : (bhcLoadSlot 0).eval cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d) tmp) = bp.irred :=
              (hloadSafe 0 (by decide) s _ _ hf rfl).2
            have hevA : evalArgs cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d) tmp) argsPow =
                [bp.irred, bp.m, hashGam, d, 1, bp.m] := by
              dsimp only [argsPow, evalArgs, List.map]; rw [hev0]; rfl
            rw [miniFrameOk_readEnv_eq hf.1] at ha
            rw [hevA] at ha
            simp only [List.cons.injEq, and_true] at ha
            rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            cases hres
            have hmA : argsMemCost argsPow ≤ 100 := by decide
            rw [miniFrameOk_readEnv_eq hf.1,
              (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2] at hf'
            refine ⟨hglt, hblt, hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2
            omega)
      miniStateOk_mono (c' := gfPowTime bp.m bp.m + 120) (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost argsPow ≤ 60 := (by decide); omega) hCall
    have hStep2 : MiniStateOk lib
        (seqMini (compileArgs 0 argsMul) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
        cfg dataBits witBits (Step1At d) (Step2At d) ((bp.m * 198 + 262) + 120) :=
      let hCall : MiniStateOk lib
          (seqMini (compileArgs 0 argsMul) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
          cfg dataBits witBits (Step1At d) (Step2At d)
          (argsTimeCost argsMul + (2 + 6 * 4 + (bp.m * 198 + 262)) + 7) :=
        miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 14) (argEs := argsMul)
          (PreMem := fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧
            2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
          (PostMem := fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧
            res = [gfMul irred m a b])
          (MemExtra := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
          (TimeCost := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
          (maxExtra := 5 + 4 + 14 * 4 + (bp.m * 370 + 360))
          (maxTime := 2 + 6 * 4 + (bp.m * 198 + 262))
          (envOf := readEnv fp 15) hGfMul
          (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
          (fun s ⟨hglt, hblt, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have ⟨hs0, hev0⟩ := hloadSafe 0 (by decide) s _ _ hf rfl
            change (bhcLoadSlot 0).eval cfg witBits s.mem _ = bp.irred at hev0
            have hidxLT : pOff + (blk + 1 + d) < 2 ^ cfg.W := by
              have : blk + 1 + d < bp.D := by omega
              omega
            have hsPr : bhcPrExpr.safe cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
                  (gfPowLoop bp.irred bp.m hashGam d 1 bp.m)) :=
              ⟨by simp [isMiniBinOp], trivial,
                ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, h1W,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bhcEnv]; omega⟩, trivial,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bhcEnv]; omega⟩,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bhcEnv]; exact hidxLT⟩
            have has : argsSafe cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
                  (gfPowLoop bp.irred bp.m hashGam d 1 bp.m)) argsMul :=
              ⟨hs0, trivial, hsPr, trivial, trivial⟩
            have hevPr : bhcPrExpr.eval cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
                  (gfPowLoop bp.irred bp.m hashGam d 1 bp.m)) =
                if pBits (blk + 1 + d) then 1 else 0 := by
              dsimp only [bhcPrExpr, MiniExpr.eval, miniBinEval, bhcEnv, pBits]
              exact ite_witBit_eq witBits cfg.wLen (pOff + (blk + 1 + d))
            have hevA : evalArgs cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
                  (gfPowLoop bp.irred bp.m hashGam d 1 bp.m)) argsMul =
                [bp.irred, bp.m, if pBits (blk + 1 + d) then 1 else 0,
                  gfPowLoop bp.irred bp.m hashGam d 1 bp.m] := by
              dsimp only [argsMul, evalArgs, List.map]; rw [hev0, hevPr]; rfl
            have hmA : argsMemCost argsMul ≤ 120 := by decide
            have h1m : 1 < 2 ^ bp.m :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm1)
            have hprM : (if pBits (blk + 1 + d) then 1 else 0) < 2 ^ bp.m := by
              split_ifs <;> [exact h1m; exact Nat.two_pow_pos _]
            have hgpM : gfPowLoop bp.irred bp.m hashGam d 1 bp.m < 2 ^ bp.m :=
              gfPowLoop_lt hiq0 hiq1 h1m
            have hm1' : d * bhcIterMem bp.m + bhcIterMem bp.m ≤ bp.D * bhcIterMem bp.m := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right _ (by omega)
            refine ⟨hf, has, ?_, le_rfl, le_rfl, ?_⟩
            · rw [hevA]
              exact ⟨bp.irred, bp.m, if pBits (blk + 1 + d) then 1 else 0,
                gfPowLoop bp.irred bp.m hashGam d 1 bp.m, rfl, hiq0, hiq1, hprM, hgpM, hmW⟩
            · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.getD_some]
              exact bhc_s2_pre hf.2.2 hmmBud rfl hDStep hbhcIterEq hm1' hmA)
          (fun s s' retVal ⟨hglt, hblt, hf⟩ hf' _ hpost => by
            rcases hpost with ⟨irred', m', a', b', ha, hres⟩
            have hev0 : (bhcLoadSlot 0).eval cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
                  (gfPowLoop bp.irred bp.m hashGam d 1 bp.m)) = bp.irred :=
              (hloadSafe 0 (by decide) s _ _ hf rfl).2
            have hevPr : bhcPrExpr.eval cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
                  (gfPowLoop bp.irred bp.m hashGam d 1 bp.m)) =
                if pBits (blk + 1 + d) then 1 else 0 := by
              dsimp only [bhcPrExpr, MiniExpr.eval, miniBinEval, bhcEnv, pBits]
              exact ite_witBit_eq witBits cfg.wLen (pOff + (blk + 1 + d))
            have hevA : evalArgs cfg witBits s.mem
                (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim d
                  (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
                  (gfPowLoop bp.irred bp.m hashGam d 1 bp.m)) argsMul =
                [bp.irred, bp.m, if pBits (blk + 1 + d) then 1 else 0,
                  gfPowLoop bp.irred bp.m hashGam d 1 bp.m] := by
              dsimp only [argsMul, evalArgs, List.map]; rw [hev0, hevPr]; rfl
            rw [miniFrameOk_readEnv_eq hf.1] at ha
            rw [hevA] at ha
            simp only [List.cons.injEq, and_true] at ha
            rcases ha with ⟨rfl, rfl, rfl, rfl⟩
            cases hres
            have hmA : argsMemCost argsMul ≤ 120 := by decide
            rw [miniFrameOk_readEnv_eq hf.1,
              (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2] at hf'
            refine ⟨hglt, hblt, hf'.1, hf'.2.1, bhc_s2_post hf'.2.2 hmA⟩)
      miniStateOk_mono (c' := (bp.m * 198 + 262) + 120) (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost argsMul ≤ 80 := (by decide); omega) hCall
    have hStep3 : MiniStateOk lib
        (seqMini ((MiniExpr.bin .bxor (.var 13) (.var 14) : MiniExpr 15).compile 0)
          (setLocalProg 0 13))
        cfg dataBits witBits (Step2At d) (Step3At d) 20 :=
      miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
        (by have : (MiniExpr.bin .bxor (.var 13) (.var 14) : MiniExpr 15).timeCost ≤ 15 := by
              decide
            omega)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 13)
          (e := (MiniExpr.bin .bxor (.var 13) (.var 14) : MiniExpr 15))
          (P := Step2At d) (Q := Step3At d) (envOf := readEnv fp 15)
          (fun s ⟨_, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmX : (MiniExpr.bin .bxor (.var 13) (.var 14) : MiniExpr 15).memCost ≤ 25 := by
              decide
            have hm1' : d * bhcIterMem bp.m + bhcIterMem bp.m ≤ bp.D * bhcIterMem bp.m := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right _ (by omega)
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by
              have := hf.2.2; have hmm := hmmBud; have := hDStep; have := hbhcIterEq
              dsimp only [bhcBodyMem] at hmm ⊢
              omega⟩)
          (fun s s' ⟨hglt, hblt, hf⟩ hf' _ => by
            rw [miniFrameOk_readEnv_eq hf.1,
              (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.1] at hf'
            have hacc : (MiniExpr.bin .bxor (.var 13) (.var 14) : MiniExpr 15).eval cfg witBits
                s.mem (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE
                  lim d (bstarHashAccPref bp.irred bp.m hashGam pBits blk d)
                  (gfMul bp.irred bp.m (if pBits (blk + 1 + d) then 1 else 0)
                    (gfPowLoop bp.irred bp.m hashGam d 1 bp.m))) =
                bstarHashAccPref bp.irred bp.m hashGam pBits blk (d + 1) := by
              dsimp only [MiniExpr.eval, miniBinEval, bhcEnv]
              rw [bstarHashAccPref_succ]
            rw [hacc] at hf'
            have hmX : (MiniExpr.bin .bxor (.var 13) (.var 14) : MiniExpr 15).memCost ≤ 25 := by
              decide
            exact ⟨hglt, hblt, hf'.1, hf'.2.1, bhc_s3_post hf'.2.2 hmX⟩))
    have hStep4 : MiniStateOk lib
        (seqMini ((MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 15).compile 0)
          (setLocalProg 0 12))
        cfg dataBits witBits (Step3At d) (NextAt d) 20 :=
      miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
        (by have : (MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 15).timeCost ≤ 15 := by
              decide
            omega)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 12)
          (e := (MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 15))
          (P := Step3At d) (Q := NextAt d) (envOf := readEnv fp 15)
          (fun s ⟨_, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hd1W : d + 1 < 2 ^ cfg.W := by
              have : d + 1 ≤ bp.D := by omega
              exact lt_of_le_of_lt this hDW
            have hmA : (MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 15).memCost ≤ 25 := by
              decide
            have hm1' : d * bhcIterMem bp.m + bhcIterMem bp.m ≤ bp.D * bhcIterMem bp.m := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right _ (by omega)
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bhcEnv]; exact hd1W⟩, by
              have := hf.2.2; have hmm := hmmBud; have := hDStep; have := hbhcIterEq
              dsimp only [bhcBodyMem] at hmm ⊢
              omega⟩)
          (fun s s' ⟨hglt, hblt, hf⟩ hf' _ => by
            rw [miniFrameOk_readEnv_eq hf.1,
              (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.1] at hf'
            have hmA : (MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 15).memCost ≤ 25 := by
              decide
            have hiter : d * bhcIterMem bp.m + bhcIterMem bp.m = (d + 1) * bhcIterMem bp.m := by
              rw [Nat.succ_mul]
            refine ⟨hglt, hblt, hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2
            dsimp only [bhcIterMem] at this hiter ⊢
            omega))
    intro code' hext'
    exact miniStateOk_mono (c' := bhcIterTime bp.m) (fun _ h => h) (fun _ h => h)
      (by dsimp only [bhcIterTime]; omega)
      (miniStateOk_seq hStep1 (miniStateOk_seq hStep2 (miniStateOk_seq hStep3 hStep4)))
      hext'
  let condE : MiniExpr 15 := .bin .lt (.var 12) (.var 11)
  let hW : MiniExecBlockOk lib (whileMini (condE.compile 0) loopStep) cfg dataBits witBits Inv
      (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condE.timeCost + bhcIterTime bp.m + 2)) :=
    miniStateOk_whileExpr (lib := lib) (Inv := Inv) (BodyPre := BodyPre) (Post := PostLoop)
      (Var := Var) (envOf := readEnv fp 15) (condE := condE) (BBodyMax := bhcIterTime bp.m)
      (vs := vs) (cs := cs)
      (fun s ⟨d, tmp, hdl, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : condE.memCost ≤ 25 := by decide
        have hmul : d * bhcIterMem bp.m + 45 ≤ bp.D * bhcIterMem bp.m + 45 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by
          have := hf.2.2; have hmm := hmmBud; have := hDStep
          dsimp only [bhcBodyMem] at hmm ⊢
          omega⟩)
      (fun {code'} hext' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨d, hdl, tmp, hglt, hblt, hf⟩
          hcont' => by
        have hvar0 : Var ms' = lim - d := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter d hdl hext' hc' hrel' hlen' hpc' ⟨tmp, hglt, hblt, hf⟩
          fun s1 hpc1 ⟨hglt', hblt', hf1⟩ => by
            have hvar1 : Var s1 = lim - (d + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            have hdec : Var s1 < Var ms' := by
              rw [hvar1, hvar0]; omega
            exact hcont' s1 hpc1 ⟨⟨d + 1, _, hdl, hglt', hblt', hf1⟩, hdec⟩)
      (fun s s1 ⟨d, tmp, hdl, hglt, hblt, hf⟩ hfr hml hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hge : lim ≤ d := by
          dsimp only [condE, MiniExpr.eval, miniBinEval, bhcEnv] at hcz
          by_contra hn
          have hlt : d < lim := by omega
          simp [hlt] at hcz
        have hdeq : d = lim := by omega
        subst hdeq
        have hmc : condE.memCost ≤ 25 := by decide
        have hmul : lim * bhcIterMem bp.m ≤ bp.D * bhcIterMem bp.m :=
          Nat.mul_le_mul_right _ (by omega)
        exact ⟨tmp, hglt, hblt, hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
          have := hf.2.2; omega⟩)
      (fun s s1 ⟨d, tmp, hdl, hglt, hblt, hf⟩ hfr hml hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hlt : d < lim := by
          dsimp only [condE, MiniExpr.eval, miniBinEval, bhcEnv] at hcnz
          by_contra hn; simp [hn] at hcnz
        have hmc : condE.memCost ≤ 25 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨d, hlt, tmp, hglt, hblt, hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
          have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨d, tmp, hdl, hglt, hblt, hf⟩ => by
        have hmul : d * bhcIterMem bp.m ≤ bp.D * bhcIterMem bp.m :=
          Nat.mul_le_mul_right _ (by omega)
        exact ⟨hf.1.1.hLen, by
          have := hf.2.2; have hmm := hmmBud; have := hDStep
          dsimp only [bhcBodyMem] at hmm ⊢
          omega⟩)
      (fun _ p ⟨d, tmp, hdl, hglt, hblt, hf⟩ =>
        ⟨d, tmp, hdl, hglt, hblt, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨d, hdl, tmp, hglt, hblt, hf⟩ =>
        ⟨d, hdl, tmp, hglt, hblt, frameInv_with_pc p hf⟩)
      (fun _ p ⟨tmp, hglt, hblt, hf⟩ => ⟨tmp, hglt, hblt, frameInv_with_pc p hf⟩)
      (fun s ⟨d, hlt, _, _, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hlt)
  have hWhile : MiniStateOk lib (whileMini (condE.compile 0) loopStep) cfg dataBits witBits S6
      PostLoop ((bp.D + 1) * (bhcIterTime bp.m + 15)) :=
    miniExecBlockOk_mono (Pre' := S6) (Post' := fun _ s' => PostLoop s')
      (Cost' := fun _ => (bp.D + 1) * (bhcIterTime bp.m + 15))
      (fun s ⟨hglt, hblt, hf⟩ => ⟨0, 0, Nat.zero_le _, hglt, hblt,
        by simpa [Nat.zero_mul, bstarHashAccPref] using hf⟩)
      (fun _ _ _ h => h)
      (fun s ⟨_, _, hf⟩ => by
        have hvar : Var s ≤ bp.D := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; dsimp only [bhcEnv, lim]; omega
        have hct : condE.timeCost ≤ 12 := by decide
        exact Nat.mul_le_mul (Nat.add_le_add_right hvar 1) (by omega))
      hW
  let argsMulFin : List (MiniExpr 15) := [bhcLoadSlot 0, .var 2, .var 9, .var 13]
  let PostMulFin : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 15 s0
      (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim lim
        (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim)
        (gfMul bp.irred bp.m hashBet (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim)))
      vs cs
      (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 +
        bp.D * bhcIterMem bp.m + (bp.m * 370 + 360) + 250) s
  have hMulFin : MiniStateOk lib
      (seqMini (compileArgs 0 argsMulFin) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
      cfg dataBits witBits PostLoop PostMulFin ((bp.m * 198 + 262) + 120) :=
    let hCall : MiniStateOk lib
        (seqMini (compileArgs 0 argsMulFin) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 14)))
        cfg dataBits witBits PostLoop PostMulFin
        (argsTimeCost argsMulFin + (2 + 6 * 4 + (bp.m * 198 + 262)) + 7) :=
      miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 15) (s0 := s0) (vs := vs) (cs := cs) (i := 14) (argEs := argsMulFin)
        (PreMem := fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧
          2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
        (PostMem := fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧
          res = [gfMul irred m a b])
        (MemExtra := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
        (TimeCost := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
        (maxExtra := 5 + 4 + 14 * 4 + (bp.m * 370 + 360))
        (maxTime := 2 + 6 * 4 + (bp.m * 198 + 262))
        (envOf := readEnv fp 15) hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
        (fun s ⟨tmp, hglt, hblt, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs0, hev0⟩ := hloadSafe 0 (by decide) s _ _ hf rfl
          change (bhcLoadSlot 0).eval cfg witBits s.mem _ = bp.irred at hev0
          have has : argsSafe cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim lim
                (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim) tmp) argsMulFin :=
            ⟨hs0, trivial, trivial, trivial, trivial⟩
          have hevA : evalArgs cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim lim
                (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim) tmp) argsMulFin =
              [bp.irred, bp.m, hashBet,
                bstarHashAccPref bp.irred bp.m hashGam pBits blk lim] := by
            dsimp only [argsMulFin, evalArgs, List.map]; rw [hev0]; rfl
          have hmA : argsMemCost argsMulFin ≤ 100 := by decide
          refine ⟨hf, has, ?_, le_rfl, le_rfl, ?_⟩
          · rw [hevA]
            exact ⟨bp.irred, bp.m, hashBet,
              bstarHashAccPref bp.irred bp.m hashGam pBits blk lim, rfl, hiq0, hiq1, hblt,
              bstarHashAccPref_lt hiq0 hiq1, hmW⟩
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD_some]
            exact bhc_fin_pre hf.2.2 hmmBud rfl hDStep hmA)
        (fun s s' retVal ⟨tmp, hglt, hblt, hf⟩ hf' _ hpost => by
          rcases hpost with ⟨irred', m', a', b', ha, hres⟩
          have hev0 : (bhcLoadSlot 0).eval cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim lim
                (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim) tmp) = bp.irred :=
            (hloadSafe 0 (by decide) s _ _ hf rfl).2
          have hevA : evalArgs cfg witBits s.mem
              (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim lim
                (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim) tmp) argsMulFin =
              [bp.irred, bp.m, hashBet,
                bstarHashAccPref bp.irred bp.m hashGam pBits blk lim] := by
            dsimp only [argsMulFin, evalArgs, List.map]; rw [hev0]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at ha
          rw [hevA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl⟩
          cases hres
          have hmA : argsMemCost argsMulFin ≤ 100 := by decide
          rw [miniFrameOk_readEnv_eq hf.1,
            (bhcEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2] at hf'
          exact ⟨hf'.1, hf'.2.1, bhc_fin_post hf'.2.2 hmA⟩)
    miniStateOk_mono (c' := (bp.m * 198 + 262) + 120) (fun _ h => h) (fun _ h => h)
      (by have : argsTimeCost argsMulFin ≤ 60 := (by decide); omega) hCall
  have hRetRaw : MiniStateOk lib (seqMini (bhcRetExpr.compile 0) freeFrameProg)
      cfg dataBits witBits PostMulFin
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
        s'.mem.length ≤ s0.mem.length +
          (2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 +
            bp.D * bhcIterMem bp.m + (bp.m * 370 + 360) + 250) + bhcRetExpr.memCost + 4 ∧
        BStarHashCheckPost cfg dataBits witBits s0.mem
          [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk] s'.mem res)
      (bhcRetExpr.timeCost + 2) :=
    miniStateOk_returnExpr (K := 15) (envOf := readEnv fp 15)
      (Δ := 2 * rleMem bp.m bp.a bp.logQ + hlMem bp.a bp.logQ + 440 +
        bp.D * bhcIterMem bp.m + (bp.m * 370 + 360) + 250)
      (PostMem := BStarHashCheckPost cfg dataBits witBits)
      (args := [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk])
      hBound
      (fun s hf => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hsR : bhcRetExpr.safe cfg witBits s.mem
            (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim lim
              (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim)
              (gfMul bp.irred bp.m hashBet
                (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim))) :=
          ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, trivial,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bhcEnv]; omega⟩,
            ⟨by simp [isMiniBinOp], trivial, h2W', trivial⟩, trivial⟩,
            trivial, trivial⟩
        have hmR : bhcRetExpr.memCost ≤ 50 := by decide
        exact ⟨hf, hsR, bhc_ret_pre hf.2.2 hmmBud rfl hDStep hmR⟩)
      (fun s s' hf _ _ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hevR : bhcRetExpr.eval cfg witBits s.mem
            (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk hashGam hashBet hashE lim lim
              (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim)
              (gfMul bp.irred bp.m hashBet
                (bstarHashAccPref bp.irred bp.m hashGam pBits blk lim))) =
            if bstarHashRowSpec cfg dataBits witBits bp yQ storedTbl pOff blk then 1 else 0 := by
          dsimp only [bhcRetExpr, MiniExpr.eval, miniBinEval, bhcEnv, bstarHashRowSpec, hashE,
            hashGam, hashBet, lim, pBits]
          by_cases hw : pOff + blk < cfg.wLen
          · simp only [hw, ↓reduceIte, Nat.reduceEqDiff]
            exact xor_mod2_eq_bool (witBits (pOff + blk)) _ _
          · simp only [hw, ↓reduceIte, Nat.reduceEqDiff]
            exact xor_mod2_eq_bool false _ _
        rw [hevR]
        refine ⟨cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk, _, rfl, rfl,
          by split_ifs <;> decide,
          fun bp1 tbl1 hm1 ha1 hl1 hD1 hval1 hmS1 _ _ _ _ => ?_⟩
        obtain rfl := bstarParams_eq_of_memOk hmemS0 hmS1
        have hy0S : ∀ j, j < bp.a → decide (s0.mem.getD (yPtr + j) 0 = 1) = yQ j :=
          fun j hj => by
            have hg := memFrame_false_range_getD hfr0 (fun k hk =>
              ⟨(hmem0.2.2.2.2.2.1 k hk).1, (hmem0.2.2.2.2.2.1 k hk).2.1⟩) j hj
            dsimp only [yQ]; rw [hg.2.2]
        rw [bstarHashRowSpec_congr cfg dataBits witBits bp hy0S]
        apply ite_bool_congr
        have hce : hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + 2 * bp.m) =
            hybridLblSpec dataBits bp yQ tbl1 blk (bp.wT + 2 * bp.m) :=
          hybridLblSpec_eq_of_memOk hmemS0 hmS1 hval1 dataBits yQ (by omega) (by omega)
        have hcg : readLblElemPref
            (fun bit => hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + bit)) bp.m =
            readLblElemPref
              (fun bit => hybridLblSpec dataBits bp yQ tbl1 blk (bp.wT + bit)) bp.m := by
          rw [readLblElemPref_eq_finRange, readLblElemPref_eq_finRange]
          congr 1; funext acc bit
          have hpos : bp.wT + bit.val < bp.wT + bp.wH := by omega
          exact ite_bool_congr
            (hybridLblSpec_eq_of_memOk hmemS0 hmS1 hval1 dataBits yQ (by omega) hpos)
        have hcb : readLblElemPref
            (fun bit => hybridLblSpec dataBits bp yQ storedTbl blk (bp.wT + bp.m + bit)) bp.m =
            readLblElemPref
              (fun bit => hybridLblSpec dataBits bp yQ tbl1 blk (bp.wT + bp.m + bit))
              bp.m := by
          rw [readLblElemPref_eq_finRange, readLblElemPref_eq_finRange]
          congr 1; funext acc bit
          have hpos : bp.wT + bp.m + bit.val < bp.wT + bp.wH := by omega
          exact ite_bool_congr
            (hybridLblSpec_eq_of_memOk hmemS0 hmS1 hval1 dataBits yQ (by omega) hpos)
        dsimp only [bstarHashRowSpec]
        rw [hce, hcg, hcb])
  have hRet : MiniStateOk lib (seqMini (bhcRetExpr.compile 0) freeFrameProg)
      cfg dataBits witBits PostMulFin
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bhcBodyMem bp.m bp.a bp.logQ bp.D ∧
        BStarHashCheckPost cfg dataBits witBits orig.mem
          [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk] s'.mem res) 40 :=
    miniStateOk_mono (c' := 40) (fun _ h => h)
      (fun _ ⟨res, hm, hf, hml, hp⟩ => ⟨res, hm, hf,
        bhc_ret_post hml rfl hDStep (by decide : bhcRetExpr.memCost ≤ 50),
        bstarHashCheckPost_frame hfr0 hp⟩)
      (by have : bhcRetExpr.timeCost ≤ 35 := (by decide); omega) hRetRaw
  have hBody : MiniStateOk lib (bstarHashCheckBody gfMulOff gfPowOff hlOff rleOff)
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
        (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk 0 0 0 0 0 0 0) vs cs 0 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + bhcBodyMem bp.m bp.a bp.logQ bp.D ∧
        BStarHashCheckPost cfg dataBits witBits orig.mem
          [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk] s'.mem res)
      (bodyTime [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk]) :=
    let hRawSeq : MiniStateOk lib (bstarHashCheckBody gfMulOff gfPowOff hlOff rleOff)
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 15 s0
          (bhcEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D pOff blk 0 0 0 0 0 0 0) vs cs 0 s)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 15) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bhcBodyMem bp.m bp.a bp.logQ bp.D ∧
          BStarHashCheckPost cfg dataBits witBits orig.mem
            [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk] s'.mem res)
        ((rleTime bp.m bp.a bp.logQ + 100) + ((rleTime bp.m bp.a bp.logQ + 100) +
          ((hlTime bp.a bp.logQ + 100) + (30 + (10 + (10 +
            ((bp.D + 1) * (bhcIterTime bp.m + 15) + (((bp.m * 198 + 262) + 120) + 40)))))))) :=
      miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hS3
        (miniStateOk_seq hS4 (miniStateOk_seq hS5 (miniStateOk_seq hS6
          (miniStateOk_seq hWhile (miniStateOk_seq hMulFin hRet)))))))
    miniStateOk_mono (c' := bodyTime [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk])
      (fun _ h => h) (fun _ h => h)
      (by
        dsimp only [bodyTime, bhcBodyTime, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
        omega)
      hRawSeq
  exact hBody hext hc hrel hlenC hpc hf0 fun ms' hpc' hpost => hcont ms' hpc' hpost

theorem bstarHashCheck_spec {lib : List MiniInstr}
    {gfMulOff gfPowOff hlOff rleOff fcrpOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib
      gfMulOff cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hGfPow : MiniSubSpec (gfPowLoopCode gfMulOff) lib gfPowOff cfg dataBits witBits
      (fun _ args => ∃ irred m base e acc fuel, args = [irred, m, base, e, acc, fuel] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ base < 2 ^ m ∧ acc < 2 ^ m ∧
        2 * m + 1 < cfg.W ∧ e < 2 ^ cfg.W ∧ fuel < 2 ^ cfg.W)
      (fun _ args _ res => ∃ irred m base e acc fuel,
        args = [irred, m, base, e, acc, fuel] ∧
        res = [gfPowLoop irred m base e acc fuel])
      (fun args => 7 + 4 + 14 * 6 + gfPowMem (args.getD 1 0) (args.getD 5 0))
      (fun args => 2 + 6 * 6 + gfPowTime (args.getD 1 0) (args.getD 5 0)))
    (hHl : MiniSubSpec (hybridLblCode fcrpOff) lib hlOff cfg dataBits witBits
      (HybridLblPre cfg) (HybridLblPost cfg dataBits)
      (fun args => hlMem (args.getD 2 0) (args.getD 3 0))
      (fun args => hlTime (args.getD 2 0) (args.getD 3 0)))
    (hRle : MiniSubSpec (readLblElemCode hlOff) lib rleOff cfg dataBits witBits
      (ReadLblElemPre cfg) (ReadLblElemPost cfg dataBits)
      (fun args => rleMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))
      (fun args => rleTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)))
    (entryOff : ℕ)
    (hLen : entryOff + (bstarHashCheckCode gfMulOff gfPowOff hlOff rleOff).length + 1 ≤
      lib.length)
    (hRel : MiniRelocatesTo (bstarHashCheckCode gfMulOff gfPowOff hlOff rleOff ++ [⟨.ret, 0⟩])
      lib entryOff) :
    MiniSubSpec (bstarHashCheckCode gfMulOff gfPowOff hlOff rleOff) lib entryOff cfg
      dataBits witBits (BStarHashCheckPre cfg) (BStarHashCheckPost cfg dataBits witBits)
      (fun args => bhcMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
      (fun args => bhcTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel
    (bstarHashCheck_execOk hGfMul hGfPow hHl hRle)

end BStarHashCheck

/-! ### Subroutine 4: `bstarCircuitRow` -/

section BStarCircuitRow

def bcrLoadSlot (slotIdx : ℕ) : MiniExpr 18 :=
  .load (.bin .add (.var 0) (.const slotIdx))

def bcrEIdxExpr : MiniExpr 18 :=
  .bin .add (.bin .mul (.var 8) (.bin .add (.var 6) (bcrLoadSlot 8))) (.var 9)

def bcrTargetPolyExpr : MiniExpr 18 :=
  .bin .add (.bin .mul (bcrLoadSlot 10) (.bin .add (.var 6) (bcrLoadSlot 8)))
    (bcrLoadSlot 11)

def bcrYLoadExpr : MiniExpr 18 :=
  .load (.bin .add (.var 1) (.var 13))

def bcrArrLoadExpr : MiniExpr 18 :=
  .load (.bin .add (bcrLoadSlot 14) (.bin .add (.bin .mul (.var 13) (bcrLoadSlot 9)) (.var 14)))

/-- Locals (`K = 18`): `0: cfgPtr`, `1: yPtr`, `2: D`, `3: hIdx`, `4: a`, `5: logQ`, `6: wT`,
`7: pOff`, `8: blk`, `9: k`, `10: eIdx`, `11: targetPoly`, `12: xPtr`, `13: r`, `14: col`,
`15: tCol`, `16: bit/evalBit`, `17: lblBit`. -/
def bstarCircuitRowBody (evalDeg30Off evalB2Off hlOff : ℕ) : List MiniInstr :=
  let s1 := seqMini (bcrEIdxExpr.compile 0) (setLocalProg 0 10)
  let s2 := seqMini (bcrTargetPolyExpr.compile 0) (setLocalProg 0 11)
  let s3 := seqMini ((MiniExpr.var 4 : MiniExpr 18).compile 0)
    (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 12))
  let s4 := seqMini ((MiniExpr.const 0 : MiniExpr 18).compile 0) (setLocalProg 0 13)
  let argsCol : List (MiniExpr 18) := [bcrLoadSlot 2, .var 5, .var 10, .var 13]
  let argsTCol : List (MiniExpr 18) := [bcrLoadSlot 2, .var 5, .var 11, .var 13]
  let callCol := seqMini (compileArgs 0 argsCol)
    (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 14))
  let callTCol := seqMini (compileArgs 0 argsTCol)
    (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 15))
  let ifMatch := seqMini ((MiniExpr.bin .eq (.var 14) (.var 15) : MiniExpr 18).compile 0)
    (ifJzMini (seqMini (bcrArrLoadExpr.compile 0) (setLocalProg 0 16))
      (seqMini (bcrYLoadExpr.compile 0) (setLocalProg 0 16)))
  let storeBit := seqMini ((MiniExpr.bin .add (.var 12) (.var 13) : MiniExpr 18).compile 0)
    (seqMini ((MiniExpr.var 16 : MiniExpr 18).compile 1) [⟨.store, 0⟩])
  let incR := seqMini ((MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 18).compile 0)
    (setLocalProg 0 13)
  let loop := whileMini ((MiniExpr.bin .lt (.var 13) (.var 4) : MiniExpr 18).compile 0)
    (seqMini callCol (seqMini callTCol (seqMini ifMatch (seqMini storeBit incR))))
  let argsB2 : List (MiniExpr 18) := [.var 2, .var 3, .var 4, .var 7, .var 12]
  let callB2 := seqMini (compileArgs 0 argsB2)
    (seqMini [⟨.call, evalB2Off⟩] (setLocalProg 0 16))
  let argsHl : List (MiniExpr 18) := [.var 0, .var 1, .var 4, .var 5, .var 8, .var 9]
  let callHl := seqMini (compileArgs 0 argsHl)
    (seqMini [⟨.call, hlOff⟩] (setLocalProg 0 17))
  let ret := seqMini ((MiniExpr.bin .eq (.var 16) (.var 17) : MiniExpr 18).compile 0)
    freeFrameProg
  seqMini s1 (seqMini s2 (seqMini s3 (seqMini s4
    (seqMini loop (seqMini callB2 (seqMini callHl ret))))))

def bstarCircuitRowCode (evalDeg30Off evalB2Off hlOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 10 18) (bstarCircuitRowBody evalDeg30Off evalB2Off hlOff)

def bcrStepMem (logQ : ℕ) : ℕ :=
  2 * evalDeg30Mem logQ + 540

def bcrBodyMem (D hIdx a logQ : ℕ) : ℕ :=
  a + (a + 1) * bcrStepMem logQ + evalB2FlatWitMem D hIdx a + hlMem a logQ + 900

def bcrMem (D hIdx a logQ : ℕ) : ℕ :=
  18 + 4 + 14 * 10 + bcrBodyMem D hIdx a logQ

def bcrStepTime (logQ : ℕ) : ℕ :=
  2 * evalDeg30Time logQ + 380

def bcrBodyTime (D hIdx a logQ : ℕ) : ℕ :=
  (a + 1) * (bcrStepTime logQ + 15) + evalB2FlatWitTime D hIdx a + hlTime a logQ + 550

def bcrTime (D hIdx a logQ : ℕ) : ℕ :=
  2 + 6 * 10 + bcrBodyTime D hIdx a logQ

def bcrEnv (c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lblBit : ℕ) :
    Fin 18 → ℕ
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => D
  | ⟨3, _⟩ => hI
  | ⟨4, _⟩ => a
  | ⟨5, _⟩ => lQ
  | ⟨6, _⟩ => wT
  | ⟨7, _⟩ => pOff
  | ⟨8, _⟩ => blk
  | ⟨9, _⟩ => k
  | ⟨10, _⟩ => eIdx
  | ⟨11, _⟩ => tPoly
  | ⟨12, _⟩ => xPtr
  | ⟨13, _⟩ => r
  | ⟨14, _⟩ => col
  | ⟨15, _⟩ => tCol
  | ⟨16, _⟩ => bit
  | ⟨17, _⟩ => lblBit
  | _ => 0

private theorem bcrEnv_upd (c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lbl v : ℕ) :
    (Function.update (bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lbl)
      (10 : Fin 18) v =
      bcrEnv c y D hI a lQ wT pOff blk k v tPoly xPtr r col tCol bit lbl) ∧
    (Function.update (bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lbl)
      (11 : Fin 18) v =
      bcrEnv c y D hI a lQ wT pOff blk k eIdx v xPtr r col tCol bit lbl) ∧
    (Function.update (bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lbl)
      (12 : Fin 18) v =
      bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly v r col tCol bit lbl) ∧
    (Function.update (bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lbl)
      (13 : Fin 18) v =
      bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr v col tCol bit lbl) ∧
    (Function.update (bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lbl)
      (14 : Fin 18) v =
      bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r v tCol bit lbl) ∧
    (Function.update (bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lbl)
      (15 : Fin 18) v =
      bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col v bit lbl) ∧
    (Function.update (bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lbl)
      (16 : Fin 18) v =
      bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol v lbl) ∧
    (Function.update (bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit lbl)
      (17 : Fin 18) v =
      bcrEnv c y D hI a lQ wT pOff blk k eIdx tPoly xPtr r col tCol bit v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (funext m; fin_cases m <;> rfl)

def BStarCircuitRowPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ cfgPtr yPtr pOff blk k bp storedTbl,
    args = [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk, k] ∧
    bp.Valid cfg ∧ BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl ∧
    blk < bp.D + 1 ∧ k < bp.wT ∧
    pOff + bp.D < 2 ^ cfg.W ∧ pOff + 2 * bp.hIdx < 2 ^ cfg.W ∧
    BStarTableOk bp storedTbl

def bstarCircuitRowSpec (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (bp : BStarParams)
    (yQ : ℕ → Bool) (storedTbl : Array (Array Bool)) (pOff blk k : ℕ) : Bool :=
  let pBits : ℕ → Bool := fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false
  let targetPoly := bp.jBlk * (bp.wT + bp.wH) + bp.tPos
  let arrPrime : Fin bp.a → Fin bp.Q → Bool := fun r col =>
    if col.val = evalDeg30Addr bp.irredQ bp.logQ targetPoly r.val then yQ r.1
    else bstarArrExt dataBits bp r col
  let addr := evalT2SampleAddr bp.irredQ bp.logQ (blk * (bp.wT + bp.wH) + k) arrPrime
  decide (evalB2Flat bp.D bp.hIdx bp.a pBits addr =
    hybridLblSpec dataBits bp yQ storedTbl blk k)

theorem bstarCircuitRowSpec_congr (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) {yQ1 yQ2 : ℕ → Bool} (hy : ∀ j, j < bp.a → yQ1 j = yQ2 j)
    (storedTbl : Array (Array Bool)) (pOff blk k : ℕ) :
    bstarCircuitRowSpec cfg dataBits witBits bp yQ1 storedTbl pOff blk k =
      bstarCircuitRowSpec cfg dataBits witBits bp yQ2 storedTbl pOff blk k := by
  dsimp only [bstarCircuitRowSpec]
  have haddr : evalT2SampleAddr bp.irredQ bp.logQ (blk * (bp.wT + bp.wH) + k)
      (fun r col =>
        if col.val = evalDeg30Addr bp.irredQ bp.logQ (bp.jBlk * (bp.wT + bp.wH) + bp.tPos) r.val
        then yQ1 r.1 else bstarArrExt dataBits bp r col) =
      evalT2SampleAddr bp.irredQ bp.logQ (blk * (bp.wT + bp.wH) + k)
      (fun r col =>
        if col.val = evalDeg30Addr bp.irredQ bp.logQ (bp.jBlk * (bp.wT + bp.wH) + bp.tPos) r.val
        then yQ2 r.1 else bstarArrExt dataBits bp r col) := by
    funext r
    dsimp only [evalT2SampleAddr]
    split_ifs <;> [rw [hy r.1 r.2]; rfl; rfl]
  rw [haddr, hybridLblSpec_congr dataBits bp hy storedTbl blk k]

def BStarCircuitRowPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (m0 args _m1 res : List ℕ) : Prop :=
  ∃ cfgPtr yPtr D hIdx a logQ wT pOff blk k v,
    args = [cfgPtr, yPtr, D, hIdx, a, logQ, wT, pOff, blk, k] ∧
    res = [v] ∧ v < 2 ∧
    (∀ bp storedTbl, bp.D = D → bp.hIdx = hIdx → bp.a = a → bp.logQ = logQ → bp.wT = wT →
      bp.Valid cfg → BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl →
      blk < bp.D + 1 → k < bp.wT →
      pOff + bp.D < 2 ^ cfg.W → pOff + 2 * bp.hIdx < 2 ^ cfg.W →
      BStarTableOk bp storedTbl →
      v = if bstarCircuitRowSpec cfg dataBits witBits bp
        (fun j => decide (m0.getD (yPtr + j) 0 = 1)) storedTbl pOff blk k then 1 else 0)

theorem bstarCircuitRowPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : BStarCircuitRowPre cfg m0.mem args) :
    BStarCircuitRowPre cfg m1.mem args := by
  rcases hpre with ⟨c, y, pOff, blk, k, bp, tbl, rfl, hv, hm, hblk, hk, hpD, hpH, htb⟩
  exact ⟨c, y, pOff, blk, k, bp, tbl, rfl, hv, bstarMemOk_frameFalse hfr hm, hblk, hk, hpD,
    hpH, htb⟩

theorem bstarCircuitRowPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : BStarCircuitRowPre cfg m.mem args) :
    BStarCircuitRowPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨c, y, pOff, blk, k, bp, tbl, rfl, hv, hm, hblk, hk, hpD, hpH, htb⟩
  exact ⟨c, y, pOff, blk, k, bp, tbl, rfl, hv, (bstarMemOk_callPush hm).1, hblk, hk, hpD,
    hpH, htb⟩

theorem bstarCircuitRowPost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : BStarCircuitRowPost cfg dataBits witBits m1.mem args m2.mem res) :
    BStarCircuitRowPost cfg dataBits witBits m0.mem args m2.mem res := by
  rcases hpost with ⟨c, y, D, hIdx, a, logQ, wT, pOff, blk, k, v, rfl, hres, hvlt, hv⟩
  refine ⟨c, y, D, hIdx, a, logQ, wT, pOff, blk, k, v, rfl, hres, hvlt,
    fun bp tbl hD hh ha hl hw hval hm0 hb hk hpD hpH htb => ?_⟩
  have hm1 := bstarMemOk_frameFalse h01 hm0
  rw [hv bp tbl hD hh ha hl hw hval hm1 hb hk hpD hpH htb]
  have hy : ∀ j, j < bp.a →
      decide (m1.mem.getD (y + j) 0 = 1) = decide (m0.mem.getD (y + j) 0 = 1) := by
    intro j hj
    have hg := memFrame_false_range_getD h01 (fun j' hj' =>
      ⟨(hm0.2.2.2.2.2.1 j' hj').1, (hm0.2.2.2.2.2.1 j' hj').2.1⟩) j hj
    rw [hg.2.2]
  rw [bstarCircuitRowSpec_congr cfg dataBits witBits bp hy]

theorem bstarCircuitRow_execOk {lib : List MiniInstr}
    {evalDeg30Off evalB2Off hlOff fcrpOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode fieldOffs.offEvalGFPoly) lib evalDeg30Off
      cfg dataBits witBits
      (fun _ args => ∃ irredQ logQ polyCode rowVal, args = [irredQ, logQ, polyCode, rowVal] ∧
        2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ rowVal < 2 ^ logQ ∧
        2 * logQ + 1 < cfg.W ∧ polyCode < 2 ^ cfg.W)
      (fun _ args _ res => ∃ irredQ logQ polyCode rowVal,
        args = [irredQ, logQ, polyCode, rowVal] ∧
        res = [evalDeg30Addr irredQ logQ polyCode rowVal])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0)))
    (hB2 : MiniSubSpec (evalB2FlatWitCode coreOffs.offReadBEWit) lib evalB2Off cfg dataBits witBits
      (fun m0 args => ∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧
        2 ^ hIdx < 2 ^ cfg.W ∧ 2 * hIdx + 2 ^ hIdx * (2 * hIdx + 4) < 2 ^ cfg.W ∧
        2 + nIn + 2 ^ hIdx < 2 ^ cfg.W ∧ D < 2 ^ cfg.W ∧ 2 + nIn + D < 2 ^ cfg.W ∧
        witOff + D < 2 ^ cfg.W ∧ witOff + 2 * hIdx < 2 ^ cfg.W ∧ xPtr + nIn < 2 ^ cfg.W ∧
        ∀ j, j < nIn → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2)
      (fun m0 args _ res => ∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧
        res.length = 1 ∧
        ((∀ j, j < nIn → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2) →
          res = [if evalB2Flat D hIdx nIn
            (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false)
            (fun r => decide (m0.getD (xPtr + r.1) 0 = 1)) then 1 else 0]))
      (fun args => 15 + 4 + 14 * 5 +
        evalB2FlatWitMem (args.getD 0 0) (args.getD 1 0) (args.getD 2 0))
      (fun args => 2 + 6 * 5 +
        evalB2FlatWitTime (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)))
    (hHl : MiniSubSpec (hybridLblCode fcrpOff) lib hlOff cfg dataBits witBits
      (HybridLblPre cfg) (HybridLblPost cfg dataBits)
      (fun args => hlMem (args.getD 2 0) (args.getD 3 0))
      (fun args => hlTime (args.getD 2 0) (args.getD 3 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (bstarCircuitRowCode evalDeg30Off evalB2Off hlOff)
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          BStarCircuitRowPre cfg s.mem args ∧
          s.mem.length + bcrMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
            (args.getD 5 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length +
            bcrMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          BStarCircuitRowPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => bcrTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)) := by
  let bodyMem : List ℕ → ℕ := fun args =>
    bcrBodyMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
  let bodyTime : List ℕ → ℕ := fun args =>
    bcrBodyTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 10) (K := 18) bodyMem bodyTime
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := BStarCircuitRowPre cfg) (PostMem := BStarCircuitRowPost cfg dataBits witBits)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut args vs cs fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => ?_)
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨cfgPtr, yPtr, pOff, blk, k, bp, storedTbl, rfl, hval, hmem0, hblk, hk,
    hpD, hpH, htb⟩
  have hmemS0 : BStarMemOk cfg s0.mem cfgPtr yPtr bp storedTbl :=
    bstarMemOk_frameFalse hfr0 hmem0
  let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
  let pBits : ℕ → Bool := fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false
  let eIdx := blk * (bp.wT + bp.wH) + k
  let targetPoly := bp.jBlk * (bp.wT + bp.wH) + bp.tPos
  let addrFn : ℕ → Bool := fun j =>
    let col := evalDeg30Addr bp.irredQ bp.logQ eIdx j
    if col = evalDeg30Addr bp.irredQ bp.logQ targetPoly j then yQ j
    else dataBits (bp.a0 + j * bp.Q + col)
  have henv0 : (fun j : Fin 18 =>
      ([cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk, k] : List ℕ).getD j.1 0) =
      bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hmmBud : s0.mem.length + bcrBodyMem bp.D bp.hIdx bp.a bp.logQ ≤ cfg.maxMem :=
    Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
  have haStep : bp.a * bcrStepMem bp.logQ ≤ (bp.a + 1) * bcrStepMem bp.logQ :=
    Nat.mul_le_mul_right _ (Nat.le_add_right bp.a 1)
  have hbcrStepEq : bcrStepMem bp.logQ = 2 * evalDeg30Mem bp.logQ + 540 := rfl
  have hvalCopy := hval
  rcases hval with ⟨hm1, hiq0, hiq1, hmW, hiqQ0, hiqQ1, haQ, h2W, h31W, hhW1, hhW2, hhaW, hDW,
    hadW, htblE, htblW, hwH, hQ, hjB, htP, hcB, hrpM, ha0M⟩
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have heIdxLt : eIdx < bp.tblEntries := by
    dsimp only [eIdx]; rw [htblE]
    have h1 : blk * (bp.wT + bp.wH) + k < blk * (bp.wT + bp.wH) + (bp.wT + bp.wH) :=
      Nat.add_lt_add_left (by omega) _
    have h2 : blk * (bp.wT + bp.wH) + (bp.wT + bp.wH) = (blk + 1) * (bp.wT + bp.wH) := by
      rw [Nat.add_mul, Nat.one_mul]
    exact lt_of_lt_of_le (lt_of_lt_of_eq h1 h2) (Nat.mul_le_mul_right _ hblk)
  have htPolyLt : targetPoly < bp.tblEntries := by
    dsimp only [targetPoly]; rw [htblE]
    have h1 : bp.jBlk * (bp.wT + bp.wH) + bp.tPos <
        bp.jBlk * (bp.wT + bp.wH) + (bp.wT + bp.wH) := Nat.add_lt_add_left htP _
    have h2 : bp.jBlk * (bp.wT + bp.wH) + (bp.wT + bp.wH) =
        (bp.jBlk + 1) * (bp.wT + bp.wH) := by
      rw [Nat.add_mul, Nat.one_mul]
    exact lt_of_lt_of_le (lt_of_lt_of_eq h1 h2) (Nat.mul_le_mul_right _ hjB)
  have heIdxW : eIdx < 2 ^ cfg.W := lt_trans heIdxLt htblW
  have htPolyW : targetPoly < 2 ^ cfg.W := lt_trans htPolyLt htblW
  have hwtWhW : bp.wT + bp.wH < 2 ^ cfg.W := by
    have h1 : bp.wT + bp.wH ≤ (bp.D + 1) * (bp.wT + bp.wH) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos bp.D)
    omega
  have hloadSafe : ∀ (i : ℕ) (hi : i < 18) (s : MiniState) (Δ : ℕ) env,
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 18) s0 s →
      env 0 = cfgPtr →
      (bcrLoadSlot i).safe cfg witBits s.mem env ∧
      (bcrLoadSlot i).eval cfg witBits s.mem env = bp.slot i := by
    intro i hi s Δ env hfr he0
    have h0 := hmem0.2.2.2.2.1 i hi
    have hs0 := hmemS0.2.2.2.2.1 i hi
    have hnot : ¬ (fp ≤ cfgPtr + i ∧ cfgPtr + i < fp + 18) := by omega
    have hiW : i < 2 ^ cfg.W := lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by decide) cfg.hW5)
    have hcW : cfgPtr + i < 2 ^ cfg.W := by have := hmem0.1; omega
    have hsLen : cfgPtr + i < s.mem.length := lt_of_lt_of_le hs0.1 hfr.1
    have hget : s.mem.getD (cfgPtr + i) 0 = bp.slot i := by
      rw [List.getD_eq_getElem?_getD, hfr.2 (cfgPtr + i) hs0.1 hnot h0.2.1,
        ← List.getD_eq_getElem?_getD, hs0.2.2]
    refine ⟨⟨⟨Or.inl rfl, trivial, hiW,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hcW⟩,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hsLen,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact h0.2.1⟩, ?_⟩
    dsimp only [bcrLoadSlot, MiniExpr.eval, miniBinEval]; rw [he0]; exact hget
  have hbstarMem : ∀ {s : MiniState},
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 18) s0 s →
      BStarMemOk cfg s.mem cfgPtr yPtr bp storedTbl ∧
      (∀ j, j < bp.a → s.mem.getD (yPtr + j) 0 = orig.mem.getD (yPtr + j) 0) :=
    fun hfr => bstarMemOk_frame_above (cut := fp) (by omega) (fun _ h => h.1) hfr0 hfr hmem0
  let S1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 18 s0
      (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx 0 0 0 0 0 0 0)
      vs cs 55 s
  let S2 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 18 s0
      (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
        0 0 0 0 0 0) vs cs 125 s
  let S3At : ℕ → MiniState → Prop := fun xPtr s =>
    s0.mem.length ≤ xPtr ∧ xPtr ≤ s0.mem.length + 140 ∧
    (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
    FrameInv cfg (fun x => Mut x ∨ (xPtr ≤ x ∧ x < xPtr + bp.a)) dataBits witBits fp 18 s0
      (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
        xPtr 0 0 0 0 0) vs cs (bp.a + 145) s
  let S4At : ℕ → MiniState → Prop := fun xPtr s =>
    s0.mem.length ≤ xPtr ∧ xPtr ≤ s0.mem.length + 140 ∧
    (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
    FrameInv cfg (fun x => Mut x ∨ (xPtr ≤ x ∧ x < xPtr + bp.a)) dataBits witBits fp 18 s0
      (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
        xPtr 0 0 0 0 0) vs cs (bp.a + 160) s
  have hS1 : MiniStateOk lib (seqMini (bcrEIdxExpr.compile 0) (setLocalProg 0 10))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 18 s0
        (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0)
        vs cs 0 s)
      S1 40 :=
    miniStateOk_mono (c' := 40) (fun _ h => h) (fun _ h => h)
      (by have : bcrEIdxExpr.timeCost ≤ 35 := (by decide); omega)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 10) (e := bcrEIdxExpr)
        (P := fun s => FrameInv cfg Mut dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0)
          vs cs 0 s)
        (Q := S1) (envOf := readEnv fp 18)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs8, hev8⟩ := hloadSafe 8 (by decide) s 0
            (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0)
            hf.2.1 rfl
          change (bcrLoadSlot 8).eval cfg witBits s.mem _ = bp.wH at hev8
          have hsE : bcrEIdxExpr.safe cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0) := by
            refine ⟨?_, ⟨?_, trivial, ⟨?_, trivial, hs8, by rw [hev8]; exact hwtWhW⟩, by
              dsimp only [MiniExpr.eval, miniBinEval, bcrEnv]; rw [hev8]
              exact lt_of_le_of_lt (Nat.le_add_right _ k) heIdxW⟩, trivial, by
              dsimp only [MiniExpr.eval, miniBinEval, bcrEnv]; rw [hev8]; exact heIdxW⟩
            · simp [isMiniBinOp]
            · simp [isMiniBinOp]
            · simp [isMiniBinOp]
          have hmE : bcrEIdxExpr.memCost ≤ 45 := by decide
          exact ⟨hf, hsE, by
            have := hf.2.2; have hmm := hmmBud; have := haStep
            dsimp only [bcrBodyMem] at hmm
            omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          have hev8 : (bcrLoadSlot 8).eval cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0) =
              bp.wH :=
            (hloadSafe 8 (by decide) s 0
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0)
              hf.2.1 rfl).2
          have hevE : bcrEIdxExpr.eval cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0) =
              eIdx := by
            dsimp only [bcrEIdxExpr, MiniExpr.eval, miniBinEval, bcrEnv]
            change blk * (bp.wT + (bcrLoadSlot 8).eval cfg witBits s.mem _) + k = _
            rw [hev8]
          rw [hevE, (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1] at hf'
          have hmE : bcrEIdxExpr.memCost ≤ 45 := by decide
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS2 : MiniStateOk lib (seqMini (bcrTargetPolyExpr.compile 0) (setLocalProg 0 11))
      cfg dataBits witBits S1 S2 40 :=
    miniStateOk_mono (c' := 40) (fun _ h => h) (fun _ h => h)
      (by have : bcrTargetPolyExpr.timeCost ≤ 35 := (by decide); omega)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 11) (e := bcrTargetPolyExpr) (P := S1) (Q := S2) (envOf := readEnv fp 18)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          let eS1 := bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx 0 0 0 0
            0 0 0
          have ⟨hs8, hev8⟩ := hloadSafe 8 (by decide) s 55 eS1 hf.2.1 rfl
          have ⟨hs10, hev10⟩ := hloadSafe 10 (by decide) s 55 eS1 hf.2.1 rfl
          have ⟨hs11, hev11⟩ := hloadSafe 11 (by decide) s 55 eS1 hf.2.1 rfl
          change (bcrLoadSlot 8).eval cfg witBits s.mem _ = bp.wH at hev8
          change (bcrLoadSlot 10).eval cfg witBits s.mem _ = bp.jBlk at hev10
          change (bcrLoadSlot 11).eval cfg witBits s.mem _ = bp.tPos at hev11
          have hsT : bcrTargetPolyExpr.safe cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k
                eIdx 0 0 0 0 0 0 0) := by
            refine ⟨?_, ⟨?_, hs10, ⟨?_, trivial, hs8, by rw [hev8]; exact hwtWhW⟩, by
              dsimp only [MiniExpr.eval, miniBinEval, bcrEnv]; rw [hev10, hev8]
              exact lt_of_le_of_lt (Nat.le_add_right _ bp.tPos) htPolyW⟩, hs11, by
              dsimp only [MiniExpr.eval, miniBinEval, bcrEnv]; rw [hev10, hev8, hev11]
              exact htPolyW⟩
            · simp [isMiniBinOp]
            · simp [isMiniBinOp]
            · simp [isMiniBinOp]
          have hmT : bcrTargetPolyExpr.memCost ≤ 60 := by decide
          exact ⟨hf, hsT, by
            have := hf.2.2; have hmm := hmmBud; have := haStep
            dsimp only [bcrBodyMem] at hmm
            omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          let eS1 := bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx 0 0 0 0
            0 0 0
          have hev8 : (bcrLoadSlot 8).eval cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k
                eIdx 0 0 0 0 0 0 0) = bp.wH :=
            (hloadSafe 8 (by decide) s 55 eS1 hf.2.1 rfl).2
          have hev10 : (bcrLoadSlot 10).eval cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k
                eIdx 0 0 0 0 0 0 0) = bp.jBlk :=
            (hloadSafe 10 (by decide) s 55 eS1 hf.2.1 rfl).2
          have hev11 : (bcrLoadSlot 11).eval cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k
                eIdx 0 0 0 0 0 0 0) = bp.tPos :=
            (hloadSafe 11 (by decide) s 55 eS1 hf.2.1 rfl).2
          have hevT : bcrTargetPolyExpr.eval cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k
                eIdx 0 0 0 0 0 0 0) = targetPoly := by
            dsimp only [bcrTargetPolyExpr, MiniExpr.eval, miniBinEval, bcrEnv]
            change (bcrLoadSlot 10).eval cfg witBits s.mem _ *
              (bp.wT + (bcrLoadSlot 8).eval cfg witBits s.mem _) +
              (bcrLoadSlot 11).eval cfg witBits s.mem _ = _
            rw [hev10, hev8, hev11]
          rw [hevT, (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1] at hf'
          have hmT : bcrTargetPolyExpr.memCost ≤ 60 := by decide
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS3 : MiniStateOk lib
      (seqMini ((MiniExpr.var 4 : MiniExpr 18).compile 0)
        (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 12)))
      cfg dataBits witBits S2 (fun s => ∃ xPtr, S3At xPtr s) 20 :=
    miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_allocSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 12) (lenE := (MiniExpr.var 4 : MiniExpr 18))
        (P := S2) (Q := fun s => ∃ xPtr, S3At xPtr s) (envOf := readEnv fp 18)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm4 : (MiniExpr.var 4 : MiniExpr 18).memCost = 8 := rfl
          have hev4 : (MiniExpr.var 4 : MiniExpr 18).eval cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k
                eIdx targetPoly 0 0 0 0 0 0) = bp.a := rfl
          rw [hev4]
          exact ⟨hf, trivial, by
            have := hf.2.2; have hmm := hmmBud; have := haStep
            dsimp only [bcrBodyMem] at hmm
            omega⟩)
        (fun s s' ptr hf h1 h2 hf' _ hz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf' hz
          have hm4 : (MiniExpr.var 4 : MiniExpr 18).memCost = 8 := rfl
          have hev4 : (MiniExpr.var 4 : MiniExpr 18).eval cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k
                eIdx targetPoly 0 0 0 0 0 0) = bp.a := rfl
          rw [(bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1, hev4] at hf'
          have hxLen : 0 < bp.a → ptr + bp.a ≤ s'.mem.length := fun haPos => by
            have hpos : bp.a - 1 < bp.a := by omega
            have hsome := hz (bp.a - 1) hpos
            have hlt : ptr + (bp.a - 1) < s'.mem.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at hsome
              cases hsome
            omega
          refine ⟨ptr, le_trans hf.2.1.1 h1, by have := hf.2.2; omega, hxLen,
            hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS4 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 18).compile 0) (setLocalProg 0 13))
      cfg dataBits witBits (fun s => ∃ xPtr, S3At xPtr s) (fun s => ∃ xPtr, S4At xPtr s) 10 :=
    fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨xPtr, hx1, hx2, hxLen, hf⟩ hcont' =>
      let Mut' : ℕ → Prop := fun x => Mut x ∨ (xPtr ≤ x ∧ x < xPtr + bp.a)
      let hSet : MiniStateOk lib
          (seqMini ((MiniExpr.const 0 : MiniExpr 18).compile 0) (setLocalProg 0 13))
          cfg dataBits witBits (S3At xPtr) (S4At xPtr) 10 :=
        miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
            (witBits := witBits) (i := 13) (e := (MiniExpr.const 0 : MiniExpr 18))
            (P := S3At xPtr) (Q := S4At xPtr) (envOf := readEnv fp 18)
            (fun s ⟨_, _, _, hf1⟩ => by
              rw [miniFrameOk_readEnv_eq hf1.1]
              have hm0 : (MiniExpr.const 0 : MiniExpr 18).memCost = 2 := rfl
              exact ⟨hf1, Nat.two_pow_pos _, by
                have := hf1.2.2; have hmm := hmmBud; have := haStep
                dsimp only [bcrBodyMem] at hmm
                omega⟩)
            (fun s s' ⟨ha1, ha2, haLen, hf1⟩ hf' hfr' => by
              rw [miniFrameOk_readEnv_eq hf1.1,
                (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.1] at hf'
              have hm0 : (MiniExpr.const 0 : MiniExpr 18).memCost = 2 := rfl
              refine ⟨ha1, ha2, fun ha => le_trans (haLen ha) hfr'.1, hf'.1, hf'.2.1,
                by have := hf'.2.2; omega⟩))
      hSet he' hc' hrel' hlen' hpc' ⟨hx1, hx2, hxLen, hf⟩ fun s' hpc'' hpost =>
        hcont' s' hpc'' ⟨xPtr, hpost⟩
  let loop := whileMini ((MiniExpr.bin .lt (.var 13) (.var 4) : MiniExpr 18).compile 0)
    (seqMini
      (seqMini (compileArgs 0 [bcrLoadSlot 2, .var 5, .var 10, .var 13])
        (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 14)))
      (seqMini
        (seqMini (compileArgs 0 [bcrLoadSlot 2, .var 5, .var 11, .var 13])
          (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 15)))
        (seqMini
          (seqMini ((MiniExpr.bin .eq (.var 14) (.var 15) : MiniExpr 18).compile 0)
            (ifJzMini (seqMini (bcrArrLoadExpr.compile 0) (setLocalProg 0 16))
              (seqMini (bcrYLoadExpr.compile 0) (setLocalProg 0 16))))
          (seqMini
            (seqMini ((MiniExpr.bin .add (.var 12) (.var 13) : MiniExpr 18).compile 0)
              (seqMini ((MiniExpr.var 16 : MiniExpr 18).compile 1) [⟨.store, 0⟩]))
            (seqMini ((MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 18).compile 0)
              (setLocalProg 0 13))))))
  let argsB2 : List (MiniExpr 18) := [.var 2, .var 3, .var 4, .var 7, .var 12]
  let callB2 := seqMini (compileArgs 0 argsB2)
    (seqMini [⟨.call, evalB2Off⟩] (setLocalProg 0 16))
  let argsHl : List (MiniExpr 18) := [.var 0, .var 1, .var 4, .var 5, .var 8, .var 9]
  let callHl := seqMini (compileArgs 0 argsHl)
    (seqMini [⟨.call, hlOff⟩] (setLocalProg 0 17))
  let ret := seqMini ((MiniExpr.bin .eq (.var 16) (.var 17) : MiniExpr 18).compile 0)
    freeFrameProg
  let afterS4 := seqMini loop (seqMini callB2 (seqMini callHl ret))
  let PostAll : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 18) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + bcrBodyMem bp.D bp.hIdx bp.a bp.logQ ∧
      BStarCircuitRowPost cfg dataBits witBits orig.mem
        [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk, k] s'.mem res
  have hAfterS4 : MiniStateOk lib afterS4 cfg dataBits witBits
      (fun s => ∃ xPtr, S4At xPtr s) PostAll
      ((bp.a + 1) * (bcrStepTime bp.logQ + 15) + evalB2FlatWitTime bp.D bp.hIdx bp.a +
        hlTime bp.a bp.logQ + 400) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨xPtr, hx1, hx2, hxLen, hfInit⟩ hcont'
    let Mut' : ℕ → Prop := fun x => Mut x ∨ (xPtr ≤ x ∧ x < xPtr + bp.a)
    let Inv : MiniState → Prop := fun s =>
      ∃ r col tCol bit, r ≤ bp.a ∧
        (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
        (∀ j, j < r → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
            xPtr r col tCol bit 0) vs cs (bp.a + 160 + r * bcrStepMem bp.logQ) s
    let BodyPreAt : ℕ → MiniState → Prop := fun r s =>
      ∃ col tCol bit,
        (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
        (∀ j, j < r → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
            xPtr r col tCol bit 0) vs cs (bp.a + 160 + r * bcrStepMem bp.logQ + 30) s
    let BodyPre : MiniState → Prop := fun s => ∃ r, r < bp.a ∧ BodyPreAt r s
    let PostLoop : MiniState → Prop := fun s =>
      ∃ col tCol bit, (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
        (∀ j, j < bp.a → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
            xPtr bp.a col tCol bit 0) vs cs
          (bp.a + 160 + bp.a * bcrStepMem bp.logQ + 30) s
    let Var : MiniState → ℕ := fun s => bp.a - readEnv fp 18 s 13
    let argsCol : List (MiniExpr 18) := [bcrLoadSlot 2, .var 5, .var 10, .var 13]
    let argsTCol : List (MiniExpr 18) := [bcrLoadSlot 2, .var 5, .var 11, .var 13]
    let Step1At : ℕ → MiniState → Prop := fun r s =>
      ∃ tCol bit,
        (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
        (∀ j, j < r → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
            xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r) tCol bit 0) vs cs
          (bp.a + 160 + r * bcrStepMem bp.logQ + evalDeg30Mem bp.logQ + 200) s
    let Step2At : ℕ → MiniState → Prop := fun r s =>
      ∃ bit,
        (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
        (∀ j, j < r → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
            xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
            (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0) vs cs
          (bp.a + 160 + r * bcrStepMem bp.logQ + 2 * evalDeg30Mem bp.logQ + 380) s
    let Step3At : ℕ → MiniState → Prop := fun r s =>
      (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
        (∀ j, j < r → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
            xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
            (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) (if addrFn r then 1 else 0) 0) vs cs
          (bp.a + 160 + r * bcrStepMem bp.logQ + 2 * evalDeg30Mem bp.logQ + 465) s
    let Step4At : ℕ → MiniState → Prop := fun r s =>
      (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
        (∀ j, j < r + 1 → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
            xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
            (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) (if addrFn r then 1 else 0) 0) vs cs
          (bp.a + 160 + r * bcrStepMem bp.logQ + 2 * evalDeg30Mem bp.logQ + 508) s
    let NextAt : ℕ → MiniState → Prop := fun r s =>
      (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
        (∀ j, j < r + 1 → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
            xPtr (r + 1) (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
            (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) (if addrFn r then 1 else 0) 0) vs cs
          (bp.a + 160 + (r + 1) * bcrStepMem bp.logQ) s
    have hIter : ∀ r, r < bp.a →
        MiniStateOk lib
          (seqMini (seqMini (compileArgs 0 argsCol) (seqMini [⟨.call, evalDeg30Off⟩]
            (setLocalProg 0 14)))
            (seqMini (seqMini (compileArgs 0 argsTCol) (seqMini [⟨.call, evalDeg30Off⟩]
              (setLocalProg 0 15)))
              (seqMini (seqMini ((MiniExpr.bin .eq (.var 14) (.var 15) : MiniExpr 18).compile 0)
                (ifJzMini (seqMini (bcrArrLoadExpr.compile 0) (setLocalProg 0 16))
                  (seqMini (bcrYLoadExpr.compile 0) (setLocalProg 0 16))))
                (seqMini (seqMini ((MiniExpr.bin .add (.var 12) (.var 13) : MiniExpr 18).compile 0)
                  (seqMini ((MiniExpr.var 16 : MiniExpr 18).compile 1) [⟨.store, 0⟩]))
                  (seqMini ((MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 18).compile 0)
                    (setLocalProg 0 13))))))
          cfg dataBits witBits (BodyPreAt r) (NextAt r) (bcrStepTime bp.logQ) := by
      intro r hr
      have hStep1 : MiniStateOk lib
          (seqMini (compileArgs 0 argsCol) (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 14)))
          cfg dataBits witBits (BodyPreAt r) (Step1At r) (evalDeg30Time bp.logQ + 100) :=
        let hCall : MiniStateOk lib
            (seqMini (compileArgs 0 argsCol) (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 14)))
            cfg dataBits witBits (BodyPreAt r) (Step1At r)
            (argsTimeCost argsCol + (2 + 6 * 4 + evalDeg30Time bp.logQ) + 7) :=
          miniStateOk_callSet (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 18) (s0 := s0) (vs := vs) (cs := cs) (i := 14) (argEs := argsCol)
            (PreMem := fun _ args => ∃ irredQ logQ polyCode rowVal,
              args = [irredQ, logQ, polyCode, rowVal] ∧ 2 ^ logQ ≤ irredQ ∧
              irredQ < 2 ^ (logQ + 1) ∧ rowVal < 2 ^ logQ ∧ 2 * logQ + 1 < cfg.W ∧
              polyCode < 2 ^ cfg.W)
            (PostMem := fun _ args _ res => ∃ irredQ logQ polyCode rowVal,
              args = [irredQ, logQ, polyCode, rowVal] ∧
              res = [evalDeg30Addr irredQ logQ polyCode rowVal])
            (MemExtra := fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
            (TimeCost := fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0))
            (maxExtra := 7 + 4 + 14 * 4 + evalDeg30Mem bp.logQ)
            (maxTime := 2 + 6 * 4 + evalDeg30Time bp.logQ)
            (envOf := readEnv fp 18) hDeg30
            (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
            (fun _ _ _ _ _ _ _ _ h => h)
            (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
            (fun s ⟨col, tCol, bit, hxL, hmem, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              let env1 := bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx
                targetPoly xPtr r col tCol bit 0
              have ⟨hs2, hev2⟩ := hloadSafe 2 (by decide) s
                (bp.a + 160 + r * bcrStepMem bp.logQ + 30) env1 hf.2.1 rfl
              change (bcrLoadSlot 2).eval cfg witBits s.mem env1 = bp.irredQ at hev2
              have has : argsSafe cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r col tCol bit 0) argsCol :=
                ⟨hs2, trivial, trivial, trivial, trivial⟩
              have hevA : evalArgs cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r col tCol bit 0) argsCol =
                  [bp.irredQ, bp.logQ, eIdx, r] := by
                dsimp only [argsCol, evalArgs, List.map]; rw [hev2]; rfl
              have hmA : argsMemCost argsCol ≤ 80 := by decide
              have hm1 : r * bcrStepMem bp.logQ + bcrStepMem bp.logQ ≤ bp.a * bcrStepMem bp.logQ :=
                by
                rw [← Nat.succ_mul]
                exact Nat.mul_le_mul_right _ (by omega)
              refine ⟨hf, has, ?_, le_rfl, le_rfl, ?_⟩
              · rw [hevA]
                exact ⟨bp.irredQ, bp.logQ, eIdx, r, rfl, hiqQ0, hiqQ1, lt_of_lt_of_le hr haQ,
                  h2W, heIdxW⟩
              · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
                  List.getElem?_cons_zero, Option.getD_some]
                have := hf.2.2; have hmm := hmmBud; have := haStep; have := hbcrStepEq
                dsimp only [bcrBodyMem] at hmm ⊢
                omega)
            (fun s s' retVal ⟨col, tCol, bit, hxL, hmem, hf⟩ hf' hfr' hpost => by
              rcases hpost with ⟨iQ', lQ', pC', rv', ha, hres⟩
              have hev2 : (bcrLoadSlot 2).eval cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r col tCol bit 0) = bp.irredQ :=
                (hloadSafe 2 (by decide) s 0 _ hf.2.1 rfl).2
              have hevA : evalArgs cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r col tCol bit 0) argsCol =
                  [bp.irredQ, bp.logQ, eIdx, r] := by
                dsimp only [argsCol, evalArgs, List.map]; rw [hev2]; rfl
              rw [miniFrameOk_readEnv_eq hf.1] at ha
              rw [hevA] at ha
              simp only [List.cons.injEq, and_true] at ha
              rcases ha with ⟨rfl, rfl, rfl, rfl⟩
              cases hres
              have hmem' : ∀ j, j < r → s'.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 := by
                intro j hj
                have hnot : ¬ (fp ≤ xPtr + j ∧ xPtr + j < fp + 18) := by omega
                have hlt : xPtr + j < s.mem.length := by have := hxL (by omega); omega
                have hneM : xPtr + j ≠ cfg.M := by
                  have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                have hg := hfr'.2 (xPtr + j) hlt hnot hneM
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
              have hmA : argsMemCost argsCol ≤ 80 := by decide
              rw [miniFrameOk_readEnv_eq hf.1,
                (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.1] at hf'
              refine ⟨tCol, bit, fun ha => le_trans (hxL ha) hfr'.1, hmem', hf'.1, hf'.2.1, ?_⟩
              have := hf'.2.2
              omega)
        miniStateOk_mono (c' := evalDeg30Time bp.logQ + 100) (fun _ h => h) (fun _ h => h)
          (by have : argsTimeCost argsCol ≤ 60 := (by decide); omega) hCall
      have hStep2 : MiniStateOk lib
          (seqMini (compileArgs 0 argsTCol) (seqMini [⟨.call, evalDeg30Off⟩] (setLocalProg 0 15)))
          cfg dataBits witBits (Step1At r) (Step2At r) (evalDeg30Time bp.logQ + 100) :=
        let hCall : MiniStateOk lib
            (seqMini (compileArgs 0 argsTCol) (seqMini [⟨.call, evalDeg30Off⟩]
              (setLocalProg 0 15)))
            cfg dataBits witBits (Step1At r) (Step2At r)
            (argsTimeCost argsTCol + (2 + 6 * 4 + evalDeg30Time bp.logQ) + 7) :=
          miniStateOk_callSet (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 18) (s0 := s0) (vs := vs) (cs := cs) (i := 15) (argEs := argsTCol)
            (PreMem := fun _ args => ∃ irredQ logQ polyCode rowVal,
              args = [irredQ, logQ, polyCode, rowVal] ∧ 2 ^ logQ ≤ irredQ ∧
              irredQ < 2 ^ (logQ + 1) ∧ rowVal < 2 ^ logQ ∧ 2 * logQ + 1 < cfg.W ∧
              polyCode < 2 ^ cfg.W)
            (PostMem := fun _ args _ res => ∃ irredQ logQ polyCode rowVal,
              args = [irredQ, logQ, polyCode, rowVal] ∧
              res = [evalDeg30Addr irredQ logQ polyCode rowVal])
            (MemExtra := fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
            (TimeCost := fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0))
            (maxExtra := 7 + 4 + 14 * 4 + evalDeg30Mem bp.logQ)
            (maxTime := 2 + 6 * 4 + evalDeg30Time bp.logQ)
            (envOf := readEnv fp 18) hDeg30
            (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
            (fun _ _ _ _ _ _ _ _ h => h)
            (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
            (fun s ⟨tCol, bit, hxL, hmem, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              let env2 := bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx
                targetPoly xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r) tCol bit 0
              have ⟨hs2, hev2⟩ := hloadSafe 2 (by decide) s
                (bp.a + 160 + r * bcrStepMem bp.logQ + evalDeg30Mem bp.logQ + 200) env2 hf.2.1 rfl
              change (bcrLoadSlot 2).eval cfg witBits s.mem env2 = bp.irredQ at hev2
              have has : argsSafe cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r) tCol bit 0) argsTCol :=
                ⟨hs2, trivial, trivial, trivial, trivial⟩
              have hevA : evalArgs cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r) tCol bit 0) argsTCol =
                  [bp.irredQ, bp.logQ, targetPoly, r] := by
                dsimp only [argsTCol, evalArgs, List.map]; rw [hev2]; rfl
              have hmA : argsMemCost argsTCol ≤ 80 := by decide
              have hm1 : r * bcrStepMem bp.logQ + bcrStepMem bp.logQ ≤ bp.a * bcrStepMem bp.logQ :=
                by
                rw [← Nat.succ_mul]
                exact Nat.mul_le_mul_right _ (by omega)
              refine ⟨hf, has, ?_, le_rfl, le_rfl, ?_⟩
              · rw [hevA]
                exact ⟨bp.irredQ, bp.logQ, targetPoly, r, rfl, hiqQ0, hiqQ1, lt_of_lt_of_le hr haQ,
                  h2W, htPolyW⟩
              · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
                  List.getElem?_cons_zero, Option.getD_some]
                have := hf.2.2; have hmm := hmmBud; have := haStep; have := hbcrStepEq
                dsimp only [bcrBodyMem] at hmm ⊢
                omega)
            (fun s s' retVal ⟨tCol, bit, hxL, hmem, hf⟩ hf' hfr' hpost => by
              rcases hpost with ⟨iQ', lQ', pC', rv', ha, hres⟩
              have hev2 : (bcrLoadSlot 2).eval cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r) tCol bit 0) = bp.irredQ :=
                (hloadSafe 2 (by decide) s 0 _ hf.2.1 rfl).2
              have hevA : evalArgs cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r) tCol bit 0) argsTCol =
                  [bp.irredQ, bp.logQ, targetPoly, r] := by
                dsimp only [argsTCol, evalArgs, List.map]; rw [hev2]; rfl
              rw [miniFrameOk_readEnv_eq hf.1] at ha
              rw [hevA] at ha
              simp only [List.cons.injEq, and_true] at ha
              rcases ha with ⟨rfl, rfl, rfl, rfl⟩
              cases hres
              have hmem' : ∀ j, j < r → s'.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 := by
                intro j hj
                have hnot : ¬ (fp ≤ xPtr + j ∧ xPtr + j < fp + 18) := by omega
                have hlt : xPtr + j < s.mem.length := by have := hxL (by omega); omega
                have hneM : xPtr + j ≠ cfg.M := by
                  have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                have hg := hfr'.2 (xPtr + j) hlt hnot hneM
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
              have hmA : argsMemCost argsTCol ≤ 80 := by decide
              rw [miniFrameOk_readEnv_eq hf.1,
                (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.1] at hf'
              refine ⟨bit, fun ha => le_trans (hxL ha) hfr'.1, hmem', hf'.1, hf'.2.1, ?_⟩
              have := hf'.2.2
              omega)
        miniStateOk_mono (c' := evalDeg30Time bp.logQ + 100) (fun _ h => h) (fun _ h => h)
          (by have : argsTimeCost argsTCol ≤ 60 := (by decide); omega) hCall
      have hStep3 : MiniStateOk lib
          (seqMini ((MiniExpr.bin .eq (.var 14) (.var 15) : MiniExpr 18).compile 0)
            (ifJzMini (seqMini (bcrArrLoadExpr.compile 0) (setLocalProg 0 16))
              (seqMini (bcrYLoadExpr.compile 0) (setLocalProg 0 16))))
          cfg dataBits witBits (Step2At r) (Step3At r) 80 :=
        let ifCond : MiniExpr 18 := .bin .eq (.var 14) (.var 15)
        let ThenP : MiniState → Prop := fun s =>
          ∃ bit,
            evalDeg30Addr bp.irredQ bp.logQ eIdx r ≠
              evalDeg30Addr bp.irredQ bp.logQ targetPoly r ∧
            (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
            (∀ j, j < r → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
            FrameInv cfg Mut' dataBits witBits fp 18 s0
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0) vs cs
              (bp.a + 160 + r * bcrStepMem bp.logQ + 2 * evalDeg30Mem bp.logQ + 400) s
        let ElseP : MiniState → Prop := fun s =>
          ∃ bit,
            evalDeg30Addr bp.irredQ bp.logQ eIdx r =
              evalDeg30Addr bp.irredQ bp.logQ targetPoly r ∧
            (0 < bp.a → xPtr + bp.a ≤ s.mem.length) ∧
            (∀ j, j < r → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0) ∧
            FrameInv cfg Mut' dataBits witBits fp 18 s0
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0) vs cs
              (bp.a + 160 + r * bcrStepMem bp.logQ + 2 * evalDeg30Mem bp.logQ + 400) s
        let hThen : MiniStateOk lib (seqMini (bcrArrLoadExpr.compile 0) (setLocalProg 0 16))
            cfg dataBits witBits ThenP (Step3At r) 50 :=
          miniStateOk_mono (c' := 50) (fun _ h => h) (fun _ h => h)
            (by have : bcrArrLoadExpr.timeCost ≤ 45 := (by decide); omega)
            (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 18) (s0 := s0) (vs := vs) (cs := cs)
              (i := 16) (e := bcrArrLoadExpr) (P := ThenP) (Q := Step3At r) (envOf := readEnv fp 18)
              (fun s ⟨bit, hne, hxL, hmem, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                let env3 := bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx
                  targetPoly xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                  (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0
                let d3 := bp.a + 160 + r * bcrStepMem bp.logQ + 2 * evalDeg30Mem bp.logQ + 400
                have ⟨hs14, hev14⟩ := hloadSafe 14 (by decide) s d3 env3 hf.2.1 rfl
                have ⟨hs9, hev9⟩ := hloadSafe 9 (by decide) s d3 env3 hf.2.1 rfl
                change (bcrLoadSlot 14).eval cfg witBits s.mem env3 = bp.a0 at hev14
                change (bcrLoadSlot 9).eval cfg witBits s.mem env3 = bp.Q at hev9
                have hcolQ : evalDeg30Addr bp.irredQ bp.logQ eIdx r < bp.Q := by
                  rw [hQ]; exact evalDeg30Addr_lt hiqQ0 hiqQ1
                have hmulQ : r * bp.Q < bp.a * bp.Q :=
                  Nat.mul_lt_mul_of_pos_right hr (by rw [hQ]; exact Nat.two_pow_pos _)
                have hrcQ : r * bp.Q + evalDeg30Addr bp.irredQ bp.logQ eIdx r < bp.a * bp.Q := by
                  have h1 : r * bp.Q + evalDeg30Addr bp.irredQ bp.logQ eIdx r < r * bp.Q + bp.Q :=
                    Nat.add_lt_add_left hcolQ _
                  have h2 : r * bp.Q + bp.Q = (r + 1) * bp.Q := by rw [Nat.add_mul, Nat.one_mul]
                  exact lt_of_lt_of_le (lt_of_lt_of_eq h1 h2) (Nat.mul_le_mul_right _ hr)
                have hidxM : bp.a0 + (r * bp.Q + evalDeg30Addr bp.irredQ bp.logQ eIdx r) < cfg.M :=
                  by omega
                have hidxW :
                    bp.a0 + (r * bp.Q + evalDeg30Addr bp.irredQ bp.logQ eIdx r) < 2 ^ cfg.W :=
                  lt_trans hidxM cfg.hMW
                have hsD := miniMachineOk_data_safe hf.1.1 hidxM
                have hsA : bcrArrLoadExpr.safe cfg witBits s.mem
                    (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                      xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                      (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0) := by
                  refine ⟨⟨?_, hs14, ⟨?_, ⟨?_, trivial, hs9, by
                    dsimp only [MiniExpr.eval, miniBinEval, bcrEnv]; rw [hev9]
                    exact lt_trans (lt_of_lt_of_le hmulQ (Nat.le_add_left _ bp.a0))
                      (lt_of_le_of_lt ha0M cfg.hMW)⟩, trivial, by
                    dsimp only [MiniExpr.eval, miniBinEval, bcrEnv]; rw [hev9]
                    exact lt_trans (lt_of_lt_of_le hrcQ (Nat.le_add_left _ bp.a0))
                      (lt_of_le_of_lt ha0M cfg.hMW)⟩, by
                    dsimp only [MiniExpr.eval, miniBinEval, bcrEnv]; rw [hev14, hev9]; exact hidxW⟩,
                    ?_, ?_⟩
                  · simp [isMiniBinOp]
                  · simp [isMiniBinOp]
                  · simp [isMiniBinOp]
                  · dsimp only [MiniExpr.eval, miniBinEval, bcrEnv]; rw [hev14, hev9]; exact hsD.1
                  · dsimp only [MiniExpr.eval, miniBinEval, bcrEnv]; rw [hev14, hev9]; exact hsD.2
                have hmA : bcrArrLoadExpr.memCost ≤ 55 := by decide
                have hm1 :
                    r * bcrStepMem bp.logQ + bcrStepMem bp.logQ ≤ bp.a * bcrStepMem bp.logQ := by
                  rw [← Nat.succ_mul]
                  exact Nat.mul_le_mul_right _ (by omega)
                exact ⟨hf, hsA, by
                  have := hf.2.2; have hmm := hmmBud; have := haStep; have := hbcrStepEq
                  dsimp only [bcrBodyMem] at hmm ⊢
                  omega⟩)
              (fun s s' ⟨bit, hne, hxL, hmem, hf⟩ hf' hfr' => by
                rw [miniFrameOk_readEnv_eq hf.1] at hf'
                let env3 := bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx
                  targetPoly xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                  (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0
                have hev14 := (hloadSafe 14 (by decide) s 0 env3 hf.2.1 rfl).2
                have hev9 := (hloadSafe 9 (by decide) s 0 env3 hf.2.1 rfl).2
                change (bcrLoadSlot 14).eval cfg witBits s.mem env3 = bp.a0 at hev14
                change (bcrLoadSlot 9).eval cfg witBits s.mem env3 = bp.Q at hev9
                have hcolQ : evalDeg30Addr bp.irredQ bp.logQ eIdx r < bp.Q := by
                  rw [hQ]; exact evalDeg30Addr_lt hiqQ0 hiqQ1
                have hrcQ : r * bp.Q + evalDeg30Addr bp.irredQ bp.logQ eIdx r < bp.a * bp.Q := by
                  have h1 : r * bp.Q + evalDeg30Addr bp.irredQ bp.logQ eIdx r < r * bp.Q + bp.Q :=
                    Nat.add_lt_add_left hcolQ _
                  have h2 : r * bp.Q + bp.Q = (r + 1) * bp.Q := by rw [Nat.add_mul, Nat.one_mul]
                  exact lt_of_lt_of_le (lt_of_lt_of_eq h1 h2) (Nat.mul_le_mul_right _ hr)
                have hidxM : bp.a0 + (r * bp.Q + evalDeg30Addr bp.irredQ bp.logQ eIdx r) < cfg.M :=
                  by omega
                have hgD := miniMachineOk_data_getD hf.1.1 hidxM
                have hevA : bcrArrLoadExpr.eval cfg witBits s.mem
                    (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                      xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                      (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0) =
                    if addrFn r then 1 else 0 := by
                  dsimp only [bcrArrLoadExpr, MiniExpr.eval, miniBinEval, bcrEnv]
                  change s.mem.getD ((bcrLoadSlot 14).eval cfg witBits s.mem _ +
                    (r * (bcrLoadSlot 9).eval cfg witBits s.mem _ +
                      evalDeg30Addr bp.irredQ bp.logQ eIdx r)) 0 = _
                  rw [hev14, hev9, hgD]
                  have hfn : addrFn r =
                      dataBits (bp.a0 + (r * bp.Q + evalDeg30Addr bp.irredQ bp.logQ eIdx r)) := by
                    dsimp only [addrFn]; rw [if_neg hne, Nat.add_assoc]
                  simp only [hfn]
                rw [hevA, (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1] at hf'
                have hmem' : ∀ j, j < r → s'.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 :=
                  by
                  intro j hj
                  have hnot : ¬ (fp ≤ xPtr + j ∧ xPtr + j < fp + 18) := by omega
                  have hlt : xPtr + j < s.mem.length := by have := hxL (by omega); omega
                  have hneM : xPtr + j ≠ cfg.M := by
                    have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                  have hg := hfr'.2 (xPtr + j) hlt hnot hneM
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
                have hmA : bcrArrLoadExpr.memCost ≤ 55 := by decide
                exact ⟨fun ha => le_trans (hxL ha) hfr'.1, hmem', hf'.1, hf'.2.1, by
                  have := hf'.2.2; omega⟩))
        let hElse : MiniStateOk lib (seqMini (bcrYLoadExpr.compile 0) (setLocalProg 0 16))
            cfg dataBits witBits ElseP (Step3At r) 50 :=
          miniStateOk_mono (c' := 50) (fun _ h => h) (fun _ h => h)
            (by have : bcrYLoadExpr.timeCost ≤ 45 := (by decide); omega)
            (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 18) (s0 := s0) (vs := vs) (cs := cs)
              (i := 16) (e := bcrYLoadExpr) (P := ElseP) (Q := Step3At r) (envOf := readEnv fp 18)
              (fun s ⟨bit, heq, hxL, hmem, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hmY := (hbstarMem hf.2.1).1.2.2.2.2.2.1 r hr
                have hyW : yPtr + r < 2 ^ cfg.W := by have := hmem0.2.1; omega
                have hsY : bcrYLoadExpr.safe cfg witBits s.mem
                    (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                      xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                      (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0) :=
                  ⟨⟨Or.inl rfl, trivial, trivial, hyW⟩, hmY.1, hmY.2.1⟩
                have hmY' : bcrYLoadExpr.memCost ≤ 30 := by decide
                have hm1 :
                    r * bcrStepMem bp.logQ + bcrStepMem bp.logQ ≤ bp.a * bcrStepMem bp.logQ := by
                  rw [← Nat.succ_mul]
                  exact Nat.mul_le_mul_right _ (by omega)
                exact ⟨hf, hsY, by
                  have := hf.2.2; have hmm := hmmBud; have := haStep; have := hbcrStepEq
                  dsimp only [bcrBodyMem] at hmm ⊢
                  omega⟩)
              (fun s s' ⟨bit, heq, hxL, hmem, hf⟩ hf' hfr' => by
                rw [miniFrameOk_readEnv_eq hf.1] at hf'
                have hg := (hbstarMem hf.2.1).2 r hr
                have hyLt : orig.mem.getD (yPtr + r) 0 < 2 := (hmem0.2.2.2.2.2.1 r hr).2.2
                have hevY : bcrYLoadExpr.eval cfg witBits s.mem
                    (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                      xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                      (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0) =
                    if addrFn r then 1 else 0 := by
                  have hfn : addrFn r = yQ r := by
                    dsimp only [addrFn]; exact if_pos heq
                  dsimp only [bcrYLoadExpr, MiniExpr.eval, miniBinEval, bcrEnv]
                  change s.mem.getD (yPtr + r) 0 = if addrFn r = true then 1 else 0
                  rw [hg, hfn]
                  have hbit : ∀ v : ℕ, v < 2 → v = if decide (v = 1) = true then 1 else 0 :=
                    fun v hv => by rcases (by omega : v = 0 ∨ v = 1) with h | h <;> simp [h]
                  exact hbit _ hyLt
                have hevEq : Function.update
                    (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx
                      targetPoly xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                      (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0) 16
                    (bcrYLoadExpr.eval cfg witBits s.mem
                      (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx
                        targetPoly xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                        (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) bit 0)) =
                    bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                      xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                      (evalDeg30Addr bp.irredQ bp.logQ targetPoly r)
                      (if addrFn r then 1 else 0) 0 := by
                  rw [hevY]
                  exact (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
                rw [hevEq] at hf'
                have hmem' : ∀ j, j < r → s'.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 :=
                  by
                  intro j hj
                  have hnot : ¬ (fp ≤ xPtr + j ∧ xPtr + j < fp + 18) := by omega
                  have hlt : xPtr + j < s.mem.length := by have := hxL (by omega); omega
                  have hneM : xPtr + j ≠ cfg.M := by
                    have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                  have hg' := hfr'.2 (xPtr + j) hlt hnot hneM
                  rw [List.getD_eq_getElem?_getD, hg', ← List.getD_eq_getElem?_getD, hmem j hj]
                have hmY' : bcrYLoadExpr.memCost ≤ 30 := by decide
                exact ⟨fun ha => le_trans (hxL ha) hfr'.1, hmem', hf'.1, hf'.2.1, by
                  have := hf'.2.2; omega⟩))
        miniStateOk_mono (c' := 80) (fun _ h => h) (fun _ h => h)
          (by have : ifCond.timeCost ≤ 15 := (by decide); omega)
          (miniStateOk_ifExpr (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 18) (P := Step2At r) (Q := Step3At r) (envOf := readEnv fp 18)
            (condE := ifCond) (vs := vs) (cs := cs) (BThen := 50) (BElse := 50)
            (fun s ⟨bit, hxL, hmem, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmc : ifCond.memCost ≤ 20 := by decide
              have hm1 : r * bcrStepMem bp.logQ + bcrStepMem bp.logQ ≤ bp.a * bcrStepMem bp.logQ :=
                by
                rw [← Nat.succ_mul]
                exact Nat.mul_le_mul_right _ (by omega)
              exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by
                have := hf.2.2; have hmm := hmmBud; have := haStep; have := hbcrStepEq
                dsimp only [bcrBodyMem] at hmm ⊢
                omega⟩)
            (miniStateOk_mono (c' := 50)
              (fun s ⟨sm, ⟨bit, hxL, hmem, hf⟩, hev0, hfs, hfr, hml⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
                have hne : evalDeg30Addr bp.irredQ bp.logQ eIdx r ≠
                    evalDeg30Addr bp.irredQ bp.logQ targetPoly r := by
                  change (if evalDeg30Addr bp.irredQ bp.logQ eIdx r =
                      evalDeg30Addr bp.irredQ bp.logQ targetPoly r then 1 else 0) = 0 at hev0
                  intro h
                  exact absurd ((if_pos h).symm.trans hev0) (by decide)
                have hmem' : ∀ j, j < r → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 :=
                  by
                  intro j hj
                  have hlt : xPtr + j < sm.mem.length := by have := hxL (by omega); omega
                  have hneM : xPtr + j ≠ cfg.M := by
                    have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                  have hg := hfr.2 (xPtr + j) hlt (fun z => z) hneM
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
                have hmc : ifCond.memCost ≤ 20 := by decide
                exact ⟨bit, hne, fun ha => le_trans (hxL ha) hfr.1, hmem', hfs,
                  memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
              (fun _ h => h) le_rfl hThen)
            (miniStateOk_mono (c' := 50)
              (fun s ⟨sm, ⟨bit, hxL, hmem, hf⟩, hevnz, hfs, hfr, hml⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
                have heq : evalDeg30Addr bp.irredQ bp.logQ eIdx r =
                    evalDeg30Addr bp.irredQ bp.logQ targetPoly r := by
                  dsimp only [ifCond, MiniExpr.eval, miniBinEval, bcrEnv] at hevnz
                  by_contra h
                  exact hevnz (if_neg h)
                have hmem' : ∀ j, j < r → s.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 :=
                  by
                  intro j hj
                  have hlt : xPtr + j < sm.mem.length := by have := hxL (by omega); omega
                  have hneM : xPtr + j ≠ cfg.M := by
                    have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                  have hg := hfr.2 (xPtr + j) hlt (fun z => z) hneM
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
                have hmc : ifCond.memCost ≤ 20 := by decide
                exact ⟨bit, heq, fun ha => le_trans (hxL ha) hfr.1, hmem', hfs,
                  memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
              (fun _ h => h) le_rfl hElse)
            (fun _ ⟨hxL, _, hf⟩ => ⟨hf.1.1.hLen, by
              have := hf.2.2; have hmm := hmmBud; have := haStep; have := hbcrStepEq
              have hm1 : r * bcrStepMem bp.logQ + bcrStepMem bp.logQ ≤ bp.a * bcrStepMem bp.logQ :=
                by
                rw [← Nat.succ_mul]
                exact Nat.mul_le_mul_right _ (by omega)
              dsimp only [bcrBodyMem] at hmm ⊢
              omega⟩)
            (fun _ p ⟨hxL, hm, hf⟩ => ⟨hxL, hm, frameInv_with_pc p hf⟩))
      have hStep4 : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 12) (.var 13) : MiniExpr 18).compile 0)
            (seqMini ((MiniExpr.var 16 : MiniExpr 18).compile 1) [⟨.store, 0⟩]))
          cfg dataBits witBits (Step3At r) (Step4At r) 25 :=
        let addrE : MiniExpr 18 := .bin .add (.var 12) (.var 13)
        let valE : MiniExpr 18 := .var 16
        miniStateOk_mono (c' := 25) (fun _ h => h) (fun _ h => h)
          (by have : addrE.timeCost ≤ 15 := (by decide)
              have : valE.timeCost ≤ 8 := (by decide); omega)
          (miniStateOk_store (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 18) (s0 := s0) (vs := vs) (cs := cs) (addrE := addrE) (valE := valE)
            (P := Step3At r) (Q := Step4At r) (envOf := readEnv fp 18)
            (fun s ⟨hxL, hmem, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hltW : xPtr + r < 2 ^ cfg.W := by
                have : xPtr + r < cfg.maxMem := by
                  have := hf.2.2; have hmm := hmmBud; have := haStep; have := hbcrStepEq
                  have hm1 : r * bcrStepMem bp.logQ + bcrStepMem bp.logQ ≤
                      bp.a * bcrStepMem bp.logQ := by
                    rw [← Nat.succ_mul]
                    exact Nat.mul_le_mul_right _ (by omega)
                  dsimp only [bcrBodyMem] at hmm ⊢
                  omega
                exact lt_trans this cfg.hMaxW
              have hmA : addrE.memCost ≤ 20 := by decide
              have hmV : valE.memCost ≤ 12 := by decide
              have hm1 : r * bcrStepMem bp.logQ + bcrStepMem bp.logQ ≤ bp.a * bcrStepMem bp.logQ :=
                by
                rw [← Nat.succ_mul]
                exact Nat.mul_le_mul_right _ (by omega)
              have hAddr : addrE.eval cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                    (evalDeg30Addr bp.irredQ bp.logQ targetPoly r)
                    (if addrFn r then 1 else 0) 0) = xPtr + r := rfl
              refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bcrEnv]; exact hltW⟩,
                trivial, ?_, ?_, ?_, ?_, ?_⟩
              · have := hf.2.2; have hmm := hmmBud; have := haStep; have := hbcrStepEq
                dsimp only [bcrBodyMem] at hmm ⊢
                omega
              · rw [hAddr]; exact Or.inr ⟨by omega, by omega⟩
              · rw [hAddr]; have := hxL (by omega); have := hf.1.2.1
                unfold MiniCfg.minAddr at *; omega
              · rw [hAddr]; have := hxL (by omega); have := hf.1.2.1
                unfold MiniCfg.minAddr at *; omega
              · rw [hAddr]; have := hxL (by omega); have := hf.1.2.1
                unfold MiniCfg.minAddr at *; omega)
            (fun s s' ⟨hxL, hmem, hf⟩ hf' hml' hpres hset => by
              rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hset
              have hevA : addrE.eval cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                    (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) (if addrFn r then 1 else 0) 0) =
                  xPtr + r := rfl
              have hevV : valE.eval cfg witBits s.mem
                  (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                    xPtr r (evalDeg30Addr bp.irredQ bp.logQ eIdx r)
                    (evalDeg30Addr bp.irredQ bp.logQ targetPoly r) (if addrFn r then 1 else 0) 0) =
                  if addrFn r then 1 else 0 := rfl
              rw [hevA] at hpres hset
              rw [hevV] at hset
              have hlen' : 0 < bp.a → xPtr + bp.a ≤ s'.mem.length := fun _ => by
                have hneM' : xPtr + (bp.a - 1) ≠ cfg.M := by
                  have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                have hltS : xPtr + (bp.a - 1) < s.mem.length := by
                  have := hxL (by omega); omega
                have hnotNone : s'.mem[xPtr + (bp.a - 1)]? ≠ none := by
                  by_cases he : bp.a - 1 = r
                  · rw [he, hset]; simp
                  · rw [hpres (xPtr + (bp.a - 1)) hltS (by omega) hneM']
                    exact Option.ne_none_iff_exists'.mpr ⟨s.mem[xPtr + (bp.a - 1)],
                      List.getElem?_eq_getElem hltS⟩
                by_contra hge
                rw [List.getElem?_eq_none (by omega)] at hnotNone
                exact hnotNone rfl
              have hmem' : ∀ j, j < r + 1 →
                  s'.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 := by
                intro j hj
                by_cases hjr : j = r
                · subst hjr; rw [List.getD_eq_getElem?_getD, hset]; rfl
                · have hjr' : j < r := by omega
                  have hlt : xPtr + j < s.mem.length := by have := hxL (by omega); omega
                  have hneM : xPtr + j ≠ cfg.M := by
                    have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                  have hg := hpres (xPtr + j) hlt (by omega) hneM
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hjr']
              have hmA : addrE.memCost ≤ 20 := by decide
              have hmV : valE.memCost ≤ 12 := by decide
              exact ⟨hlen', hmem', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
      have hStep5 : MiniStateOk lib
          (seqMini ((MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 18).compile 0)
            (setLocalProg 0 13))
          cfg dataBits witBits (Step4At r) (NextAt r) 20 :=
        miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
          (by have : (MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 18).timeCost ≤ 15 := by
                decide
              omega)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 18) (s0 := s0) (vs := vs) (cs := cs)
            (i := 13) (e := (MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 18))
            (P := Step4At r) (Q := NextAt r) (envOf := readEnv fp 18)
            (fun s ⟨hxL, hmem, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have haW : bp.a < 2 ^ cfg.W := by omega
              have hr1W : r + 1 < 2 ^ cfg.W := lt_of_le_of_lt hr haW
              have hmA : (MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 18).memCost ≤ 20 := by
                decide
              have hm1 : r * bcrStepMem bp.logQ + bcrStepMem bp.logQ ≤ bp.a * bcrStepMem bp.logQ :=
                by
                rw [← Nat.succ_mul]
                exact Nat.mul_le_mul_right _ (by omega)
              exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bcrEnv]; exact hr1W⟩, by
                have := hf.2.2; have hmm := hmmBud; have := haStep; have := hbcrStepEq
                dsimp only [bcrBodyMem] at hmm ⊢
                omega⟩)
            (fun s s' ⟨hxL, hmem, hf⟩ hf' hfr' => by
              rw [miniFrameOk_readEnv_eq hf.1,
                (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.1] at hf'
              have hmem' : ∀ j, j < r + 1 →
                  s'.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 := by
                intro j hj
                have hnot : ¬ (fp ≤ xPtr + j ∧ xPtr + j < fp + 18) := by omega
                have hlt : xPtr + j < s.mem.length := by have := hxL (by omega); omega
                have hneM : xPtr + j ≠ cfg.M := by
                  have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                have hg := hfr'.2 (xPtr + j) hlt hnot hneM
                rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
              have hmA : (MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 18).memCost ≤ 20 := by
                decide
              have hstep : r * bcrStepMem bp.logQ + bcrStepMem bp.logQ =
                  (r + 1) * bcrStepMem bp.logQ := by rw [Nat.succ_mul]
              refine ⟨fun ha => le_trans (hxL ha) hfr'.1, hmem', hf'.1, hf'.2.1, ?_⟩
              have := hf'.2.2
              dsimp only [bcrStepMem] at this hstep ⊢
              omega))
      intro codeH hextH
      exact miniStateOk_mono (c' := bcrStepTime bp.logQ) (fun _ h => h) (fun _ h => h)
        (by dsimp only [bcrStepTime]; omega)
        (miniStateOk_seq hStep1 (miniStateOk_seq hStep2 (miniStateOk_seq hStep3
          (miniStateOk_seq hStep4 hStep5)))) hextH
    let condE : MiniExpr 18 := .bin .lt (.var 13) (.var 4)
    let hW : MiniExecBlockOk lib (whileMini (condE.compile 0) _) cfg dataBits witBits Inv
        (fun _ s' => PostLoop s')
        (fun s => (Var s + 1) * (condE.timeCost + bcrStepTime bp.logQ + 2)) :=
      miniStateOk_whileExpr (lib := lib) (Inv := Inv) (BodyPre := BodyPre) (Post := PostLoop)
        (Var := Var) (envOf := readEnv fp 18) (condE := condE) (BBodyMax := bcrStepTime bp.logQ)
        (vs := vs) (cs := cs)
        (fun s ⟨r, col, tCol, bit, hr, hxL, hmem, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : condE.memCost ≤ 25 := by decide
          have hm1 : r * bcrStepMem bp.logQ + 45 ≤ bp.a * bcrStepMem bp.logQ + 45 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by
            have := hf.2.2; have hmm := hmmBud; have := haStep
            dsimp only [bcrBodyMem] at hmm ⊢
            omega⟩)
        (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW
            ⟨r, hr, col, tCol, bit, hxL, hmem, hf⟩ hcontW => by
          have hvar0 : Var msW = bp.a - r := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
          exact hIter r hr hextW hcW hrelW hlenW hpcW ⟨col, tCol, bit, hxL, hmem, hf⟩
            fun s1 hpc1 ⟨hxL', hmem', hf1⟩ => by
              have hvar1 : Var s1 = bp.a - (r + 1) := by
                dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
              exact hcontW s1 hpc1 ⟨⟨r + 1, _, _, _, hr, hxL', hmem', hf1⟩,
                by rw [hvar1, hvar0]; omega⟩)
        (fun s s1 ⟨r, col, tCol, bit, hr, hxL, hmem, hf⟩ hfr hml hfs hcz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
          have hge : bp.a ≤ r := by
            change (if r < bp.a then 1 else 0) = 0 at hcz
            by_contra hn
            exact absurd ((if_pos (by omega : r < bp.a)).symm.trans hcz) (by decide)
          have hreq : r = bp.a := by omega
          subst hreq
          have hmem' : ∀ j, j < bp.a → s1.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 := by
            intro j hj
            have hlt : xPtr + j < s.mem.length := by have := hxL (by omega); omega
            have hneM : xPtr + j ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            have hg := hfr.2 (xPtr + j) hlt (fun z => z) hneM
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
          have hmc : condE.memCost ≤ 25 := by decide
          exact ⟨col, tCol, bit, fun ha => le_trans (hxL ha) hfr.1, hmem', hfs,
            memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
        (fun s s1 ⟨r, col, tCol, bit, hr, hxL, hmem, hf⟩ hfr hml hfs hcnz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
          have hlt : r < bp.a := by
            dsimp only [condE, MiniExpr.eval, miniBinEval, bcrEnv] at hcnz
            by_contra hn
            exact hcnz (if_neg hn)
          have hmem' : ∀ j, j < r → s1.mem.getD (xPtr + j) 0 = if addrFn j then 1 else 0 := by
            intro j hj
            have hltS : xPtr + j < s.mem.length := by have := hxL (by omega); omega
            have hneM : xPtr + j ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            have hg := hfr.2 (xPtr + j) hltS (fun z => z) hneM
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hmem j hj]
          have hmc : condE.memCost ≤ 25 := by decide
          have hvarEq : Var s1 = Var s := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
          exact ⟨⟨r, hlt, col, tCol, bit, fun ha => le_trans (hxL ha) hfr.1, hmem', hfs,
            memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, by omega⟩)
        (fun _ s' _ ⟨r, _, _, _, hr, _, _, hf⟩ => by
          have hmul : r * bcrStepMem bp.logQ ≤ bp.a * bcrStepMem bp.logQ :=
            Nat.mul_le_mul_right _ hr
          exact ⟨hf.1.1.hLen, by
            have := hf.2.2; have hmm := hmmBud; have := haStep
            dsimp only [bcrBodyMem] at hmm ⊢
            omega⟩)
        (fun _ p ⟨r, hr, col, tCol, bit, hxL, hm, hf⟩ =>
          ⟨r, hr, col, tCol, bit, hxL, hm, frameInv_with_pc p hf⟩)
        (fun _ _ => rfl)
        (fun _ p ⟨r, col, tCol, bit, hr, hxL, hm, hf⟩ =>
          ⟨r, col, tCol, bit, hr, hxL, hm, frameInv_with_pc p hf⟩)
        (fun _ p ⟨col, tCol, bit, hxL, hm, hf⟩ =>
          ⟨col, tCol, bit, hxL, hm, frameInv_with_pc p hf⟩)
        (fun s ⟨r, hr, _, _, _, _, _, hf⟩ => by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hr)
    have hWhile : MiniStateOk lib loop cfg dataBits witBits (S4At xPtr) PostLoop
        ((bp.a + 1) * (bcrStepTime bp.logQ + 15)) :=
      miniExecBlockOk_mono (Pre' := S4At xPtr) (Post' := fun _ s' => PostLoop s')
        (Cost' := fun _ => (bp.a + 1) * (bcrStepTime bp.logQ + 15))
        (fun s ⟨_, _, hxL, hf⟩ => ⟨0, 0, 0, 0, Nat.zero_le _, hxL,
          fun _ hj => absurd hj (Nat.not_lt_zero _), by simpa [Nat.zero_mul] using hf⟩)
        (fun _ _ _ h => h)
        (fun s ⟨_, _, _, hf⟩ => by
          have hvar : Var s = bp.a := by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
          have hct : condE.timeCost ≤ 12 := by decide
          rw [hvar]
          exact Nat.mul_le_mul_left _ (by omega))
        hW
    let evalBool := evalB2Flat bp.D bp.hIdx bp.a pBits
      (evalT2SampleAddr bp.irredQ bp.logQ eIdx
        (fun r col => if col.val = evalDeg30Addr bp.irredQ bp.logQ targetPoly r.val then yQ r.1
          else bstarArrExt dataBits bp r col))
    let evalVal := if evalBool then 1 else 0
    let lblVal := if hybridLblSpec dataBits bp yQ storedTbl blk k then 1 else 0
    let MidB2 : MiniState → Prop := fun s =>
      ∃ col tCol lbl, FrameInv cfg Mut' dataBits witBits fp 18 s0
        (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
          xPtr bp.a col tCol evalVal lbl) vs cs
        (bp.a + 160 + bp.a * bcrStepMem bp.logQ + evalB2FlatWitMem bp.D bp.hIdx bp.a + 220) s
    let MidHl : MiniState → Prop := fun s =>
      ∃ col tCol, FrameInv cfg Mut' dataBits witBits fp 18 s0
        (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
          xPtr bp.a col tCol evalVal lblVal) vs cs
        (bp.a + 160 + bp.a * bcrStepMem bp.logQ + evalB2FlatWitMem bp.D bp.hIdx bp.a +
          hlMem bp.a bp.logQ + 400) s
    have hCallB2 : MiniStateOk lib callB2 cfg dataBits witBits PostLoop MidB2
        (evalB2FlatWitTime bp.D bp.hIdx bp.a + 100) :=
      let hCall : MiniStateOk lib callB2 cfg dataBits witBits PostLoop MidB2
          (argsTimeCost argsB2 + (2 + 6 * 5 + evalB2FlatWitTime bp.D bp.hIdx bp.a) + 7) :=
        miniStateOk_callSet (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 18) (s0 := s0) (vs := vs) (cs := cs) (i := 16) (argEs := argsB2)
          (PreMem := fun m0 args => ∃ D hIdx nIn witOff xP,
            args = [D, hIdx, nIn, witOff, xP] ∧
            2 ^ hIdx < 2 ^ cfg.W ∧ 2 * hIdx + 2 ^ hIdx * (2 * hIdx + 4) < 2 ^ cfg.W ∧
            2 + nIn + 2 ^ hIdx < 2 ^ cfg.W ∧ D < 2 ^ cfg.W ∧ 2 + nIn + D < 2 ^ cfg.W ∧
            witOff + D < 2 ^ cfg.W ∧ witOff + 2 * hIdx < 2 ^ cfg.W ∧ xP + nIn < 2 ^ cfg.W ∧
            ∀ j, j < nIn → xP + j < m0.length ∧ xP + j ≠ cfg.M ∧ m0.getD (xP + j) 0 < 2)
          (PostMem := fun m0 args _ res => ∃ D hIdx nIn witOff xP,
            args = [D, hIdx, nIn, witOff, xP] ∧ res.length = 1 ∧
            ((∀ j, j < nIn → xP + j < m0.length ∧ xP + j ≠ cfg.M ∧ m0.getD (xP + j) 0 < 2) →
              res = [if evalB2Flat D hIdx nIn
                (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false)
                (fun r => decide (m0.getD (xP + r.1) 0 = 1)) then 1 else 0]))
          (MemExtra := fun args => 15 + 4 + 14 * 5 +
            evalB2FlatWitMem (args.getD 0 0) (args.getD 1 0) (args.getD 2 0))
          (TimeCost := fun args => 2 + 6 * 5 +
            evalB2FlatWitTime (args.getD 0 0) (args.getD 1 0) (args.getD 2 0))
          (maxExtra := 15 + 4 + 14 * 5 + evalB2FlatWitMem bp.D bp.hIdx bp.a)
          (maxTime := 2 + 6 * 5 + evalB2FlatWitTime bp.D bp.hIdx bp.a)
          (envOf := readEnv fp 18) hB2
          (fun m0 m1 args hfr ⟨D', hI', nI', wO', xP', ha, h1, h2, h3, h4, h5, h6, h7, h8, hx⟩ =>
            ⟨D', hI', nI', wO', xP', ha, h1, h2, h3, h4, h5, h6, h7, h8, fun j hj => by
              have hg := memFrame_false_range_getD hfr
                (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩) j hj
              exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx j hj).2.2⟩⟩)
          (fun m args vs0 cs0 pc0 hm0 ⟨D', hI', nI', wO', xP', ha, h1, h2, h3, h4, h5, h6, h7, h8,
              hx⟩ =>
            ⟨D', hI', nI', wO', xP', ha, h1, h2, h3, h4, h5, h6, h7, h8, fun j hj => by
              have hg := (miniCallPush_range_getD (M := cfg.M) (v := pc0 + 1) (m := m)
                (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩)).2 j hj
              exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx j hj).2.2⟩⟩)
          (fun m0 m1 m2 a' res h01 _ ⟨D', hI', nI', wO', xP', ha, hlenR, hpat⟩ =>
            ⟨D', hI', nI', wO', xP', ha, hlenR, fun hx0 => by
              have hx1 : ∀ j, j < nI' → xP' + j < m1.mem.length ∧ xP' + j ≠ cfg.M ∧
                  m1.mem.getD (xP' + j) 0 < 2 := fun j hj => by
                have hg := memFrame_false_range_getD h01
                  (fun u hu => ⟨(hx0 u hu).1, (hx0 u hu).2.1⟩) j hj
                exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx0 j hj).2.2⟩
              rw [hpat hx1]
              refine congrArg (fun fn =>
                [if evalB2Flat D' hI' nI'
                  (fun i => if wO' + i < cfg.wLen then witBits (wO' + i) else false)
                  fn = true then 1 else 0]) ?_
              funext r
              have hg := (memFrame_false_range_getD h01
                (fun u hu => ⟨(hx0 u hu).1, (hx0 u hu).2.1⟩) r.1 r.2).2.2
              rw [hg]⟩)
          (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ res ⟨_, _, _, _, _, _, hlenR, _⟩ => by
            cases res with
            | nil => simp at hlenR
            | cons x xs =>
              cases xs with
              | nil => rfl
              | cons _ _ => simp at hlenR)
          (fun s ⟨col, tCol, bit, hxL, hmem, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmA : argsMemCost argsB2 ≤ 60 := by decide
            have hxW : xPtr + bp.a < 2 ^ cfg.W := by
              have hltM : xPtr + bp.a < cfg.maxMem := by
                by_cases ha0 : bp.a = 0
                · have hmm := hmmBud
                  dsimp only [bcrBodyMem] at hmm
                  omega
                · have : xPtr + bp.a ≤ s.mem.length := hxL (Nat.pos_of_ne_zero ha0)
                  have : s.mem.length < cfg.maxMem := by
                    have := hf.2.2; have hmm := hmmBud; have := haStep
                    dsimp only [bcrBodyMem] at hmm ⊢
                    omega
                  omega
              exact lt_trans hltM cfg.hMaxW
            refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, ?_, le_rfl,
              le_rfl, ?_⟩
            · refine ⟨bp.D, bp.hIdx, bp.a, pOff, xPtr, rfl, hhW1, hhW2, hhaW, hDW, hadW,
                hpD, hpH, hxW, fun j hj => ?_⟩
              have hneM : xPtr + j ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              have hltM : xPtr + j < s.mem.length := by have := hxL (by omega); omega
              refine ⟨hltM, hneM, ?_⟩
              rw [hmem j hj]; split_ifs <;> decide
            · change s.mem.length + argsMemCost argsB2 +
                (15 + 4 + 14 * 5 + evalB2FlatWitMem bp.D bp.hIdx bp.a) + 20 ≤ cfg.maxMem
              have := hf.2.2; have hmm := hmmBud; have := haStep
              dsimp only [bcrBodyMem] at hmm ⊢
              omega)
          (fun s s' retVal ⟨col, tCol, bit, hxL, hmem, hf⟩ hf' _ hpost => by
            rcases hpost with ⟨D', hI', nI', wO', xP', ha, _, hp⟩
            rw [miniFrameOk_readEnv_eq hf.1] at ha
            dsimp only [argsB2, evalArgs, List.map, bcrEnv] at ha
            simp only [List.cons.injEq, and_true] at ha
            rcases ha with ⟨rfl, rfl, rfl, rfl, rfl⟩
            have hxPre : ∀ j, j < bp.a → xPtr + j < s.mem.length ∧ xPtr + j ≠ cfg.M ∧
                s.mem.getD (xPtr + j) 0 < 2 := fun j hj => by
              have hneM : xPtr + j ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              have hltM : xPtr + j < s.mem.length := by have := hxL (by omega); omega
              refine ⟨hltM, hneM, ?_⟩
              rw [hmem j hj]; split_ifs <;> decide
            have hres := hp hxPre
            have hretEq : retVal = evalVal := by
              have h0 := congrArg List.head? hres
              simp only [List.head?_cons, Option.some.injEq] at h0
              rw [h0]
              dsimp only [evalVal, evalBool]
              have hfn : (fun r : Fin bp.a => decide (s.mem.getD (xPtr + r.1) 0 = 1)) =
                  evalT2SampleAddr bp.irredQ bp.logQ eIdx
                    (fun r col =>
                      if col.val = evalDeg30Addr bp.irredQ bp.logQ targetPoly r.val
                      then yQ r.1 else bstarArrExt dataBits bp r col) := by
                funext r
                rw [hmem r.1 r.2]
                dsimp only [evalT2SampleAddr, addrFn, yQ, bstarArrExt]
                have hcol : evalDeg30Addr bp.irredQ bp.logQ eIdx r.val < bp.Q := by
                  rw [hQ]; exact evalDeg30Addr_lt hiqQ0 hiqQ1
                rw [dif_pos hcol]
                by_cases heq : evalDeg30Addr bp.irredQ bp.logQ eIdx r.val =
                    evalDeg30Addr bp.irredQ bp.logQ targetPoly r.val
                · simp only [heq, ↓reduceIte]
                  cases decide (orig.mem.getD (yPtr + r.1) 0 = 1) <;> rfl
                · simp only [heq, ↓reduceIte]
                  cases dataBits (bp.a0 + r.1 * bp.Q + evalDeg30Addr bp.irredQ bp.logQ eIdx r.1) <;>
                    rfl
              have hpfn : (fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false) =
                  pBits := rfl
              change (if evalB2Flat bp.D bp.hIdx bp.a
                  (fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false)
                  (fun r => decide (s.mem.getD (xPtr + r.1) 0 = 1)) = true then 1 else 0) = _
              rw [hfn, hpfn]
            have hmA : argsMemCost argsB2 ≤ 60 := by decide
            rw [miniFrameOk_readEnv_eq hf.1,
              (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1, hretEq] at hf'
            refine ⟨col, tCol, 0, hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2
            omega)
      miniStateOk_mono (c' := evalB2FlatWitTime bp.D bp.hIdx bp.a + 100)
        (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost argsB2 ≤ 45 := (by decide); omega) hCall
    have hCallHl : MiniStateOk lib callHl cfg dataBits witBits MidB2 MidHl
        (hlTime bp.a bp.logQ + 100) :=
      let hCall : MiniStateOk lib callHl cfg dataBits witBits MidB2 MidHl
          (argsTimeCost argsHl + hlTime bp.a bp.logQ + 7) :=
        miniStateOk_callSet (cfg := cfg) (Mut := Mut') (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 18) (s0 := s0) (vs := vs) (cs := cs) (i := 17) (argEs := argsHl)
          (PreMem := HybridLblPre cfg) (PostMem := HybridLblPost cfg dataBits)
          (MemExtra := fun args => hlMem (args.getD 2 0) (args.getD 3 0))
          (TimeCost := fun args => hlTime (args.getD 2 0) (args.getD 3 0))
          (maxExtra := hlMem bp.a bp.logQ) (maxTime := hlTime bp.a bp.logQ)
          (envOf := readEnv fp 18) hHl
          (fun _ _ _ hfr hp => hybridLblPre_frameFalse hfr hp)
          (fun _ _ _ _ _ _ hp => hybridLblPre_callPush hp)
          (fun _ _ _ _ _ h01 _ hp => hybridLblPost_frame h01 hp)
          (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
          (fun s ⟨col, tCol, lbl, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmA : argsMemCost argsHl ≤ 60 := by decide
            have hmemS := hbstarMem hf.2.1
            refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
              ⟨cfgPtr, yPtr, blk, k, bp, storedTbl, rfl, hvalCopy, hmemS.1, hblk, by omega,
                htb⟩,
              le_rfl, le_rfl, ?_⟩
            change s.mem.length + argsMemCost argsHl + hlMem bp.a bp.logQ + 20 ≤ cfg.maxMem
            have := hf.2.2; have hmm := hmmBud; have := haStep
            dsimp only [bcrBodyMem] at hmm ⊢
            omega)
          (fun s s' retVal ⟨col, tCol, lbl, hf⟩ hf' _ hpost => by
            rcases hpost with ⟨c', y', a', lQ', blk', pos', v', ha, hres, _, hv⟩
            rw [miniFrameOk_readEnv_eq hf.1] at ha
            dsimp only [argsHl, evalArgs, List.map, bcrEnv] at ha
            simp only [List.cons.injEq, and_true] at ha
            rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            cases hres
            have hmemS := hbstarMem hf.2.1
            have hveq := hv bp storedTbl rfl rfl hvalCopy hmemS.1 hblk
              (by change k < bp.wT + bp.wH; omega) htb
            have hlblEq : retVal = lblVal := by
              rw [hveq]; dsimp only [lblVal]
              have hy : ∀ j, j < bp.a → decide (s.mem.getD (yPtr + j) 0 = 1) = yQ j :=
                fun j hj => by dsimp only [yQ]; rw [hmemS.2 j hj]
              change (if hybridLblSpec dataBits bp
                  (fun j => decide (s.mem.getD (yPtr + j) 0 = 1)) storedTbl blk k = true
                then 1 else 0) = _
              rw [hybridLblSpec_congr dataBits bp hy storedTbl blk k]
            have hmA : argsMemCost argsHl ≤ 60 := by decide
            rw [miniFrameOk_readEnv_eq hf.1,
              (bcrEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2, hlblEq] at hf'
            refine ⟨col, tCol, hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2
            omega)
      miniStateOk_mono (c' := hlTime bp.a bp.logQ + 100) (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost argsHl ≤ 45 := (by decide); omega) hCall
    let retE : MiniExpr 18 := .bin .eq (.var 16) (.var 17)
    have hRetRaw : MiniStateOk lib (seqMini (retE.compile 0) freeFrameProg)
        cfg dataBits witBits MidHl
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 18) s0 s' ∧
          s'.mem.length ≤ s0.mem.length +
            (bp.a + 160 + bp.a * bcrStepMem bp.logQ + evalB2FlatWitMem bp.D bp.hIdx bp.a +
              hlMem bp.a bp.logQ + 400) + retE.memCost + 4 ∧
          BStarCircuitRowPost cfg dataBits witBits s0.mem
            [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk, k] s'.mem res)
        (retE.timeCost + 2) :=
      miniStateOk_returnExpr_shrink_pres (OrigMut := Mut) (Mut := Mut') (K := 18)
        (envOf := readEnv fp 18)
        (Δ := bp.a + 160 + bp.a * bcrStepMem bp.logQ + evalB2FlatWitMem bp.D bp.hIdx bp.a +
          hlMem bp.a bp.logQ + 400)
        (PostMem := BStarCircuitRowPost cfg dataBits witBits)
        (args := [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk, k])
        (fun x hx => Or.inl hx) hBound
        (fun s ⟨col, tCol, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmR : retE.memCost ≤ 25 := by decide
          exact ⟨⟨hf.1, hf.2.1, hf.2.2⟩, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by
            have := hf.2.2; have hmm := hmmBud; have := haStep
            dsimp only [bcrBodyMem] at hmm ⊢
            omega⟩)
        (fun s s' ⟨col, tCol, hf⟩ _ _ _ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hevR : retE.eval cfg witBits s.mem
              (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                xPtr bp.a col tCol evalVal lblVal) =
              if bstarCircuitRowSpec cfg dataBits witBits bp yQ storedTbl pOff blk k
              then 1 else 0 := by
            have hev16 : (MiniExpr.var 16 : MiniExpr 18).eval cfg witBits s.mem
                (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                  xPtr bp.a col tCol evalVal lblVal) = evalVal := rfl
            have hev17 : (MiniExpr.var 17 : MiniExpr 18).eval cfg witBits s.mem
                (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k eIdx targetPoly
                  xPtr bp.a col tCol evalVal lblVal) = lblVal := rfl
            change (if (MiniExpr.var 16 : MiniExpr 18).eval cfg witBits s.mem _ =
                (MiniExpr.var 17 : MiniExpr 18).eval cfg witBits s.mem _ then 1 else 0) = _
            rw [hev16, hev17]
            have hbool : ∀ a b : Bool,
                (if (if a = true then 1 else 0) = (if b = true then 1 else 0) then 1 else 0) =
                  if decide (a = b) = true then 1 else 0 := by
              intro a b; cases a <;> cases b <;> rfl
            exact hbool evalBool (hybridLblSpec dataBits bp yQ storedTbl blk k)
          rw [hevR]
          refine ⟨cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk, k, _,
            rfl, rfl, by split_ifs <;> decide,
            fun bp1 tbl1 hD1 hh1 ha1 hl1 hw1 hval1 hm1 _ _ _ _ _ => ?_⟩
          obtain rfl := bstarParams_eq_of_memOk hmemS0 hm1
          have hy0S : ∀ j, j < bp.a → decide (s0.mem.getD (yPtr + j) 0 = 1) = yQ j :=
            fun j hj => by
              have hg := memFrame_false_range_getD hfr0 (fun u hu =>
                ⟨(hmem0.2.2.2.2.2.1 u hu).1, (hmem0.2.2.2.2.2.1 u hu).2.1⟩) j hj
              dsimp only [yQ]; rw [hg.2.2]
          apply ite_bool_congr
          rw [bstarCircuitRowSpec_congr cfg dataBits witBits bp hy0S]
          dsimp only [bstarCircuitRowSpec]
          have hce := hybridLblSpec_eq_of_memOk hmemS0 hm1 hval1 dataBits yQ hblk
            (pos := k) (by omega)
          rw [hce])
    have hRet : MiniStateOk lib ret cfg dataBits witBits MidHl PostAll 20 :=
      miniStateOk_mono (c' := 20) (fun _ h => h)
        (fun _ ⟨res, hm, hf, hml, hp⟩ => ⟨res, hm, hf, by
          have hmR : retE.memCost ≤ 25 := by decide
          have hmStep : bp.a * bcrStepMem bp.logQ ≤ (bp.a + 1) * bcrStepMem bp.logQ :=
            Nat.mul_le_mul_right _ (Nat.le_add_right bp.a 1)
          dsimp only [bcrBodyMem]
          omega, bstarCircuitRowPost_frame hfr0 hp⟩)
        (by have : retE.timeCost ≤ 15 := (by decide); omega) hRetRaw
    have hSeq : MiniStateOk lib afterS4 cfg dataBits witBits (S4At xPtr) PostAll
        ((bp.a + 1) * (bcrStepTime bp.logQ + 15) +
          ((evalB2FlatWitTime bp.D bp.hIdx bp.a + 100) + ((hlTime bp.a bp.logQ + 100) + 20))) :=
      miniStateOk_seq hWhile (miniStateOk_seq hCallB2 (miniStateOk_seq hCallHl hRet))
    exact (miniStateOk_mono (c' := (bp.a + 1) * (bcrStepTime bp.logQ + 15) +
        evalB2FlatWitTime bp.D bp.hIdx bp.a + hlTime bp.a bp.logQ + 400)
      (fun _ h => h) (fun _ h => h) (by omega) hSeq)
      he' hc' hrel' hlen' hpc' ⟨hx1, hx2, hxLen, hfInit⟩ hcont'
  have hBody : MiniStateOk lib (bstarCircuitRowBody evalDeg30Off evalB2Off hlOff)
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 18 s0
        (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0)
        vs cs 0 s)
      PostAll
      (bodyTime [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk, k]) :=
    let hRaw : MiniStateOk lib (bstarCircuitRowBody evalDeg30Off evalB2Off hlOff)
        cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 18 s0
          (bcrEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk k 0 0 0 0 0 0 0 0)
          vs cs 0 s)
        PostAll
        (40 + (40 + (20 + (10 + ((bp.a + 1) * (bcrStepTime bp.logQ + 15) +
          evalB2FlatWitTime bp.D bp.hIdx bp.a + hlTime bp.a bp.logQ + 400))))) :=
      miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hS3
        (miniStateOk_seq hS4 hAfterS4)))
    miniStateOk_mono (c' := bodyTime [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT,
        pOff, blk, k])
      (fun _ h => h) (fun _ h => h)
      (by
        dsimp only [bodyTime, bcrBodyTime, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
        omega)
      hRaw
  exact hBody hext hc hrel hlenC hpc hf0 fun ms' hpc' hpost => hcont ms' hpc' hpost

theorem bstarCircuitRow_spec {lib : List MiniInstr}
    {evalDeg30Off evalB2Off hlOff fcrpOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hDeg30 : MiniSubSpec (evalDeg30AddrCode fieldOffs.offEvalGFPoly) lib evalDeg30Off
      cfg dataBits witBits
      (fun _ args => ∃ irredQ logQ polyCode rowVal, args = [irredQ, logQ, polyCode, rowVal] ∧
        2 ^ logQ ≤ irredQ ∧ irredQ < 2 ^ (logQ + 1) ∧ rowVal < 2 ^ logQ ∧
        2 * logQ + 1 < cfg.W ∧ polyCode < 2 ^ cfg.W)
      (fun _ args _ res => ∃ irredQ logQ polyCode rowVal,
        args = [irredQ, logQ, polyCode, rowVal] ∧
        res = [evalDeg30Addr irredQ logQ polyCode rowVal])
      (fun args => 7 + 4 + 14 * 4 + evalDeg30Mem (args.getD 1 0))
      (fun args => 2 + 6 * 4 + evalDeg30Time (args.getD 1 0)))
    (hB2 : MiniSubSpec (evalB2FlatWitCode coreOffs.offReadBEWit) lib evalB2Off cfg dataBits witBits
      (fun m0 args => ∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧
        2 ^ hIdx < 2 ^ cfg.W ∧ 2 * hIdx + 2 ^ hIdx * (2 * hIdx + 4) < 2 ^ cfg.W ∧
        2 + nIn + 2 ^ hIdx < 2 ^ cfg.W ∧ D < 2 ^ cfg.W ∧ 2 + nIn + D < 2 ^ cfg.W ∧
        witOff + D < 2 ^ cfg.W ∧ witOff + 2 * hIdx < 2 ^ cfg.W ∧ xPtr + nIn < 2 ^ cfg.W ∧
        ∀ j, j < nIn → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2)
      (fun m0 args _ res => ∃ D hIdx nIn witOff xPtr, args = [D, hIdx, nIn, witOff, xPtr] ∧
        res.length = 1 ∧
        ((∀ j, j < nIn → xPtr + j < m0.length ∧ xPtr + j ≠ cfg.M ∧ m0.getD (xPtr + j) 0 < 2) →
          res = [if evalB2Flat D hIdx nIn
            (fun i => if witOff + i < cfg.wLen then witBits (witOff + i) else false)
            (fun r => decide (m0.getD (xPtr + r.1) 0 = 1)) then 1 else 0]))
      (fun args => 15 + 4 + 14 * 5 +
        evalB2FlatWitMem (args.getD 0 0) (args.getD 1 0) (args.getD 2 0))
      (fun args => 2 + 6 * 5 +
        evalB2FlatWitTime (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)))
    (hHl : MiniSubSpec (hybridLblCode fcrpOff) lib hlOff cfg dataBits witBits
      (HybridLblPre cfg) (HybridLblPost cfg dataBits)
      (fun args => hlMem (args.getD 2 0) (args.getD 3 0))
      (fun args => hlTime (args.getD 2 0) (args.getD 3 0)))
    (entryOff : ℕ)
    (hLen : entryOff + (bstarCircuitRowCode evalDeg30Off evalB2Off hlOff).length + 1 ≤
      lib.length)
    (hRel : MiniRelocatesTo (bstarCircuitRowCode evalDeg30Off evalB2Off hlOff ++ [⟨.ret, 0⟩])
      lib entryOff) :
    MiniSubSpec (bstarCircuitRowCode evalDeg30Off evalB2Off hlOff) lib entryOff cfg
      dataBits witBits (BStarCircuitRowPre cfg) (BStarCircuitRowPost cfg dataBits witBits)
      (fun args => bcrMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
      (fun args => bcrTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (bstarCircuitRow_execOk hDeg30 hB2 hHl)

end BStarCircuitRow

/-! ### Subroutine 5: `bstarCircuitCheck` -/

section BStarCircuitCheck

private theorem list_range_all_false_mono {k n : ℕ} {f : ℕ → Bool}
    (hkn : k ≤ n) (hf : (List.range k).all f = false) :
    (List.range n).all f = false := by
  rw [← Nat.add_sub_of_le hkn, List.range_add, List.all_append, List.all_map, hf]
  rfl

/-- Locals (`K = 11`): `0: cfgPtr`, `1: yPtr`, `2: D`, `3: hIdx`, `4: a`, `5: logQ`, `6: wT`,
`7: pOff`, `8: blk`, `9: ok`, `10: k`. -/
def bstarCircuitCheckBody (bcrOff : ℕ) : List MiniInstr :=
  let s1 := seqMini ((MiniExpr.const 1 : MiniExpr 11).compile 0) (setLocalProg 0 9)
  let s2 := seqMini ((MiniExpr.const 0 : MiniExpr 11).compile 0) (setLocalProg 0 10)
  let condE : MiniExpr 11 := .bin .band (.var 9) (.bin .lt (.var 10) (.var 6))
  let callArgs : List (MiniExpr 11) :=
    [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 10]
  let callRow := seqMini (compileArgs 0 callArgs)
    (seqMini [⟨.call, bcrOff⟩] (setLocalProg 0 9))
  let incK := seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 11).compile 0)
    (setLocalProg 0 10)
  let loop := whileMini (condE.compile 0) (seqMini callRow incK)
  let ret := seqMini ((MiniExpr.var 9 : MiniExpr 11).compile 0) freeFrameProg
  seqMini s1 (seqMini s2 (seqMini loop ret))

def bstarCircuitCheckCode (bcrOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 9 11) (bstarCircuitCheckBody bcrOff)

def bccIterMem (D hIdx a logQ : ℕ) : ℕ :=
  bcrMem D hIdx a logQ + 180

def bccBodyMem (D hIdx a logQ wT : ℕ) : ℕ :=
  (wT + 1) * bccIterMem D hIdx a logQ + 200

def bccMem (D hIdx a logQ wT : ℕ) : ℕ :=
  11 + 4 + 14 * 9 + bccBodyMem D hIdx a logQ wT

def bccIterTime (D hIdx a logQ : ℕ) : ℕ :=
  bcrTime D hIdx a logQ + 120

def bccBodyTime (D hIdx a logQ wT : ℕ) : ℕ :=
  (wT + 1) * (bccIterTime D hIdx a logQ + 20) + 120

def bccTime (D hIdx a logQ wT : ℕ) : ℕ :=
  2 + 6 * 9 + bccBodyTime D hIdx a logQ wT

def bccEnv (c y D hI a lQ wT pOff blk ok k : ℕ) : Fin 11 → ℕ
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => D
  | ⟨3, _⟩ => hI
  | ⟨4, _⟩ => a
  | ⟨5, _⟩ => lQ
  | ⟨6, _⟩ => wT
  | ⟨7, _⟩ => pOff
  | ⟨8, _⟩ => blk
  | ⟨9, _⟩ => ok
  | ⟨10, _⟩ => k

private theorem bccEnv_upd (c y D hI a lQ wT pOff blk ok k v : ℕ) :
    (Function.update (bccEnv c y D hI a lQ wT pOff blk ok k) (9 : Fin 11) v =
      bccEnv c y D hI a lQ wT pOff blk v k) ∧
    (Function.update (bccEnv c y D hI a lQ wT pOff blk ok k) (10 : Fin 11) v =
      bccEnv c y D hI a lQ wT pOff blk ok v) := by
  refine ⟨?_, ?_⟩ <;> (funext m; fin_cases m <;> rfl)

def BStarCircuitCheckPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ cfgPtr yPtr pOff blk bp storedTbl,
    args = [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk] ∧
    bp.Valid cfg ∧ BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl ∧ blk < bp.D + 1 ∧
    pOff + bp.D < 2 ^ cfg.W ∧ pOff + 2 * bp.hIdx < 2 ^ cfg.W ∧
    BStarTableOk bp storedTbl

def bstarCircuitCheckSpec (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (bp : BStarParams)
    (yQ : ℕ → Bool) (storedTbl : Array (Array Bool)) (pOff blk : ℕ) : Bool :=
  (List.range bp.wT).all fun k =>
    bstarCircuitRowSpec cfg dataBits witBits bp yQ storedTbl pOff blk k

theorem bstarCircuitCheckSpec_congr (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) {yQ1 yQ2 : ℕ → Bool} (hy : ∀ j, j < bp.a → yQ1 j = yQ2 j)
    (storedTbl : Array (Array Bool)) (pOff blk : ℕ) :
    bstarCircuitCheckSpec cfg dataBits witBits bp yQ1 storedTbl pOff blk =
      bstarCircuitCheckSpec cfg dataBits witBits bp yQ2 storedTbl pOff blk := by
  dsimp only [bstarCircuitCheckSpec]
  congr 1; funext k
  exact bstarCircuitRowSpec_congr cfg dataBits witBits bp hy storedTbl pOff blk k

def BStarCircuitCheckPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (m0 args _m1 res : List ℕ) : Prop :=
  ∃ cfgPtr yPtr D hIdx a logQ wT pOff blk v,
    args = [cfgPtr, yPtr, D, hIdx, a, logQ, wT, pOff, blk] ∧
    res = [v] ∧ v < 2 ∧
    (∀ bp storedTbl, bp.D = D → bp.hIdx = hIdx → bp.a = a → bp.logQ = logQ → bp.wT = wT →
      bp.Valid cfg → BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl → blk < bp.D + 1 →
      pOff + bp.D < 2 ^ cfg.W → pOff + 2 * bp.hIdx < 2 ^ cfg.W →
      BStarTableOk bp storedTbl →
      v = if bstarCircuitCheckSpec cfg dataBits witBits bp
        (fun j => decide (m0.getD (yPtr + j) 0 = 1)) storedTbl pOff blk then 1 else 0)

theorem bstarCircuitCheckPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : BStarCircuitCheckPre cfg m0.mem args) :
    BStarCircuitCheckPre cfg m1.mem args := by
  rcases hpre with ⟨c, y, pOff, blk, bp, tbl, rfl, hv, hm, hblk, hpD, hpH, htb⟩
  exact ⟨c, y, pOff, blk, bp, tbl, rfl, hv, bstarMemOk_frameFalse hfr hm, hblk, hpD, hpH, htb⟩

theorem bstarCircuitCheckPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : BStarCircuitCheckPre cfg m.mem args) :
    BStarCircuitCheckPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨c, y, pOff, blk, bp, tbl, rfl, hv, hm, hblk, hpD, hpH, htb⟩
  exact ⟨c, y, pOff, blk, bp, tbl, rfl, hv, (bstarMemOk_callPush hm).1, hblk, hpD, hpH, htb⟩

theorem bstarCircuitCheckPost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : BStarCircuitCheckPost cfg dataBits witBits m1.mem args m2.mem res) :
    BStarCircuitCheckPost cfg dataBits witBits m0.mem args m2.mem res := by
  rcases hpost with ⟨c, y, D, hIdx, a, logQ, wT, pOff, blk, v, rfl, hres, hvlt, hv⟩
  refine ⟨c, y, D, hIdx, a, logQ, wT, pOff, blk, v, rfl, hres, hvlt,
    fun bp tbl hD hh ha hl hw hval hm0 hb hpD hpH htb => ?_⟩
  have hm1 := bstarMemOk_frameFalse h01 hm0
  rw [hv bp tbl hD hh ha hl hw hval hm1 hb hpD hpH htb]
  have hy : ∀ j, j < bp.a →
      decide (m1.mem.getD (y + j) 0 = 1) = decide (m0.mem.getD (y + j) 0 = 1) := by
    intro j hj
    have hg := memFrame_false_range_getD h01 (fun j' hj' =>
      ⟨(hm0.2.2.2.2.2.1 j' hj').1, (hm0.2.2.2.2.2.1 j' hj').2.1⟩) j hj
    rw [hg.2.2]
  rw [bstarCircuitCheckSpec_congr cfg dataBits witBits bp hy]

theorem bstarCircuitCheck_execOk {lib : List MiniInstr}
    {evalDeg30Off evalB2Off hlOff bcrOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hBcr : MiniSubSpec (bstarCircuitRowCode evalDeg30Off evalB2Off hlOff) lib bcrOff
      cfg dataBits witBits (BStarCircuitRowPre cfg) (BStarCircuitRowPost cfg dataBits witBits)
      (fun args => bcrMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
      (fun args => bcrTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (bstarCircuitCheckCode bcrOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          BStarCircuitCheckPre cfg s.mem args ∧
          s.mem.length + bccMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
            (args.getD 5 0) (args.getD 6 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + bccMem (args.getD 2 0) (args.getD 3 0)
            (args.getD 4 0) (args.getD 5 0) (args.getD 6 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          BStarCircuitCheckPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => bccTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
          (args.getD 6 0)) := by
  let bodyMem : List ℕ → ℕ := fun args =>
    bccBodyMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 6 0)
  let bodyTime : List ℕ → ℕ := fun args =>
    bccBodyTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 6 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 9) (K := 11) bodyMem bodyTime
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := BStarCircuitCheckPre cfg)
    (PostMem := BStarCircuitCheckPost cfg dataBits witBits)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut args vs cs fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => ?_)
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨cfgPtr, yPtr, pOff, blk, bp, storedTbl, rfl, hval, hmem0, hblk, hpD, hpH,
    htb⟩
  have hmemS0 : BStarMemOk cfg s0.mem cfgPtr yPtr bp storedTbl :=
    bstarMemOk_frameFalse hfr0 hmem0
  let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
  let rowFn : ℕ → Bool := fun row =>
    bstarCircuitRowSpec cfg dataBits witBits bp yQ storedTbl pOff blk row
  have henv0 : (fun j : Fin 11 =>
      ([cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk] : List ℕ).getD j.1 0) =
      bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hmmBud : s0.mem.length + bccBodyMem bp.D bp.hIdx bp.a bp.logQ bp.wT ≤ cfg.maxMem :=
    Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
  have hwTStep : bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ ≤
      (bp.wT + 1) * bccIterMem bp.D bp.hIdx bp.a bp.logQ :=
    Nat.mul_le_mul_right _ (Nat.le_add_right bp.wT 1)
  have hbccIterEq : bccIterMem bp.D bp.hIdx bp.a bp.logQ =
      bcrMem bp.D bp.hIdx bp.a bp.logQ + 180 := rfl
  have hvalCopy := hval
  rcases hval with ⟨hm1, hiq0, hiq1, hmW, hiqQ0, hiqQ1, haQ, h2W, h31W, hhW1, hhW2, hhaW, hDW,
    hadW, htblE, htblW, hwH, hQ, hjB, htP, hcB, hrpM, ha0M⟩
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hwTW : bp.wT < 2 ^ cfg.W := by
    have h1 : bp.wT ≤ bp.wT + bp.wH := Nat.le_add_right _ _
    have h2 : bp.wT + bp.wH ≤ (bp.D + 1) * (bp.wT + bp.wH) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos bp.D)
    omega
  have hbstarMem : ∀ {s : MiniState} {Δ : ℕ} {env : Fin 11 → ℕ},
      FrameInv cfg Mut dataBits witBits fp 11 s0 env vs cs Δ s →
      BStarMemOk cfg s.mem cfgPtr yPtr bp storedTbl ∧
      (∀ j, j < bp.a → s.mem.getD (yPtr + j) 0 = orig.mem.getD (yPtr + j) 0) :=
    fun hf => bstarMemOk_frame_above (cut := fp) (by omega) (fun _ h => h.1) hfr0 hf.2.1 hmem0
  let S1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 11 s0
      (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 1 0) vs cs 15 s
  let S2 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 11 s0
      (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 1 0) vs cs 30 s
  have hS1 : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 11).compile 0) (setLocalProg 0 9))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 11 s0
        (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 0 0) vs cs 0 s) S1 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 9) (e := (MiniExpr.const 1 : MiniExpr 11))
        (P := fun s => FrameInv cfg Mut dataBits witBits fp 11 s0
          (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 0 0) vs cs 0 s)
        (Q := S1) (envOf := readEnv fp 11)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm1' : (MiniExpr.const 1 : MiniExpr 11).memCost = 2 := rfl
          exact ⟨hf, h1W, by
            have := hf.2.2; have hmm := hmmBud; have := hwTStep
            dsimp only [bccBodyMem] at hmm
            omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (bccEnv_upd _ _ _ _ _ _ _ _ _ _ _ _).1] at hf'
          have hm1' : (MiniExpr.const 1 : MiniExpr 11).memCost = 2 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS2 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 11).compile 0) (setLocalProg 0 10))
      cfg dataBits witBits S1 S2 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 10) (e := (MiniExpr.const 0 : MiniExpr 11)) (P := S1) (Q := S2)
        (envOf := readEnv fp 11)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm0' : (MiniExpr.const 0 : MiniExpr 11).memCost = 2 := rfl
          exact ⟨hf, Nat.two_pow_pos _, by
            have := hf.2.2; have hmm := hmmBud; have := hwTStep
            dsimp only [bccBodyMem] at hmm
            omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (bccEnv_upd _ _ _ _ _ _ _ _ _ _ _ _).2] at hf'
          have hm0' : (MiniExpr.const 0 : MiniExpr 11).memCost = 2 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  let Inv : MiniState → Prop := fun s =>
    ∃ ok rIdx, rIdx ≤ bp.wT ∧ ok < 2 ∧ (ok = 1 ↔ (List.range rIdx).all rowFn = true) ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk ok rIdx) vs cs
        (30 + rIdx * bccIterMem bp.D bp.hIdx bp.a bp.logQ) s
  let BodyPreAt : ℕ → MiniState → Prop := fun rIdx s =>
    (List.range rIdx).all rowFn = true ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 1 rIdx) vs cs
        (30 + rIdx * bccIterMem bp.D bp.hIdx bp.a bp.logQ + 30) s
  let BodyPre : MiniState → Prop := fun s => ∃ rIdx, rIdx < bp.wT ∧ BodyPreAt rIdx s
  let PostLoop : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 11 s0
      (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk
        (if (List.range bp.wT).all rowFn then 1 else 0) bp.wT) vs cs
      (30 + bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ + 30) s ∨
    ∃ rIdx, rIdx ≤ bp.wT ∧ (List.range bp.wT).all rowFn = false ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 0 rIdx) vs cs
        (30 + bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ + 30) s
  let Var : MiniState → ℕ := fun s =>
    if readEnv fp 11 s 9 = 0 then 0 else bp.wT - readEnv fp 11 s 10
  let condE : MiniExpr 11 := .bin .band (.var 9) (.bin .lt (.var 10) (.var 6))
  let callArgs : List (MiniExpr 11) :=
    [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 10]
  let callRow := seqMini (compileArgs 0 callArgs) (seqMini [⟨.call, bcrOff⟩] (setLocalProg 0 9))
  let incK := seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 11).compile 0)
    (setLocalProg 0 10)
  let Step1At : ℕ → MiniState → Prop := fun rIdx s =>
    ∃ ok', ok' < 2 ∧ (ok' = 1 ↔ (List.range (rIdx + 1)).all rowFn = true) ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk ok' rIdx) vs cs
        (30 + rIdx * bccIterMem bp.D bp.hIdx bp.a bp.logQ +
          bcrMem bp.D bp.hIdx bp.a bp.logQ + 145) s
  let NextAt : ℕ → MiniState → Prop := fun rIdx s =>
    ∃ ok', ok' < 2 ∧ (ok' = 1 ↔ (List.range (rIdx + 1)).all rowFn = true) ∧
      FrameInv cfg Mut dataBits witBits fp 11 s0
        (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk ok' (rIdx + 1)) vs cs
        (30 + (rIdx + 1) * bccIterMem bp.D bp.hIdx bp.a bp.logQ) s
  have hIter : ∀ rIdx, rIdx < bp.wT →
      MiniStateOk lib (seqMini callRow incK) cfg dataBits witBits (BodyPreAt rIdx) (NextAt rIdx)
        (bccIterTime bp.D bp.hIdx bp.a bp.logQ) := by
    intro rIdx hr
    have hStep1 : MiniStateOk lib callRow cfg dataBits witBits (BodyPreAt rIdx) (Step1At rIdx)
        (bcrTime bp.D bp.hIdx bp.a bp.logQ + 90) :=
      let hCall : MiniStateOk lib callRow cfg dataBits witBits (BodyPreAt rIdx) (Step1At rIdx)
          (argsTimeCost callArgs + bcrTime bp.D bp.hIdx bp.a bp.logQ + 7) :=
        miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 11) (s0 := s0) (vs := vs) (cs := cs) (i := 9) (argEs := callArgs)
          (PreMem := BStarCircuitRowPre cfg) (PostMem := BStarCircuitRowPost cfg dataBits witBits)
          (MemExtra := fun args => bcrMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
            (args.getD 5 0))
          (TimeCost := fun args => bcrTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
            (args.getD 5 0))
          (maxExtra := bcrMem bp.D bp.hIdx bp.a bp.logQ)
          (maxTime := bcrTime bp.D bp.hIdx bp.a bp.logQ)
          (envOf := readEnv fp 11) hBcr
          (fun _ _ _ hfr hp => bstarCircuitRowPre_frameFalse hfr hp)
          (fun _ _ _ _ _ _ hp => bstarCircuitRowPre_callPush hp)
          (fun _ _ _ _ _ h01 _ hp => bstarCircuitRowPost_frame h01 hp)
          (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
          (fun s ⟨hall, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmA : argsMemCost callArgs ≤ 100 := by decide
            have hm1 : rIdx * bccIterMem bp.D bp.hIdx bp.a bp.logQ +
                bccIterMem bp.D bp.hIdx bp.a bp.logQ ≤
                bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
              trivial, trivial, trivial⟩,
              ⟨cfgPtr, yPtr, pOff, blk, rIdx, bp, storedTbl, rfl, hvalCopy, (hbstarMem hf).1, hblk,
                hr, hpD, hpH, htb⟩,
              le_rfl, le_rfl, ?_⟩
            have hArgsEq : evalArgs cfg witBits s.mem
                (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 1 rIdx) callArgs =
                [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk, rIdx] := rfl
            rw [hArgsEq]
            dsimp only [List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD_some]
            have := hf.2.2; have hmm := hmmBud; have := hwTStep; have := hbccIterEq
            dsimp only [bccBodyMem] at hmm ⊢
            omega)
          (fun s s' retVal ⟨hall, hf⟩ hf' _ hpost => by
            rcases hpost with ⟨c', y', D', hI', a', lQ', wT', pO', blk', k', v', ha, hres, hvlt,
              hv⟩
            rw [miniFrameOk_readEnv_eq hf.1] at ha
            dsimp only [callArgs, evalArgs, List.map, MiniExpr.eval, bccEnv] at ha
            simp only [List.cons.injEq, and_true] at ha
            rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            cases hres
            have hmemS := hbstarMem hf
            have hveq := hv bp storedTbl rfl rfl rfl rfl rfl hvalCopy hmemS.1 hblk hr hpD hpH htb
            have hrowEq : bstarCircuitRowSpec cfg dataBits witBits bp
                (fun j => decide (s.mem.getD (yPtr + j) 0 = 1)) storedTbl pOff blk rIdx =
                rowFn rIdx := by
              dsimp only [rowFn]
              exact bstarCircuitRowSpec_congr cfg dataBits witBits bp
                (fun j hj => by dsimp only [yQ]; rw [hmemS.2 j hj]) storedTbl pOff blk rIdx
            rw [hrowEq] at hveq
            have hiff : retVal = 1 ↔ (List.range (rIdx + 1)).all rowFn = true := by
              rw [hveq, list_range_all_succ, hall]
              cases rowFn rIdx <;> simp
            have hmA : argsMemCost callArgs ≤ 100 := by decide
            rw [miniFrameOk_readEnv_eq hf.1, (bccEnv_upd _ _ _ _ _ _ _ _ _ _ _ _).1] at hf'
            refine ⟨retVal, hvlt, hiff, hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2
            omega)
      miniStateOk_mono (c' := bcrTime bp.D bp.hIdx bp.a bp.logQ + 90)
        (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost callArgs ≤ 70 := (by decide); omega) hCall
    have hStep2 : MiniStateOk lib incK cfg dataBits witBits (Step1At rIdx) (NextAt rIdx) 20 :=
      miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
        (by have : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 11).timeCost ≤ 15 := by
              decide
            omega)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 11) (s0 := s0) (vs := vs) (cs := cs)
          (i := 10) (e := (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 11))
          (P := Step1At rIdx) (Q := NextAt rIdx) (envOf := readEnv fp 11)
          (fun s ⟨ok', _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hr1W : rIdx + 1 < 2 ^ cfg.W := lt_of_le_of_lt hr hwTW
            have hmA : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 11).memCost ≤ 25 := by
              decide
            have hm1 : rIdx * bccIterMem bp.D bp.hIdx bp.a bp.logQ +
                bccIterMem bp.D bp.hIdx bp.a bp.logQ ≤
                bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, bccEnv]; exact hr1W⟩, by
              have := hf.2.2; have hmm := hmmBud; have := hwTStep; have := hbccIterEq
              dsimp only [bccBodyMem] at hmm ⊢
              omega⟩)
          (fun s s' ⟨ok', hok, hiff, hf⟩ hf' _ => by
            rw [miniFrameOk_readEnv_eq hf.1, (bccEnv_upd _ _ _ _ _ _ _ _ _ _ _ _).2] at hf'
            have hmA : (MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 11).memCost ≤ 25 := by
              decide
            have hiter : rIdx * bccIterMem bp.D bp.hIdx bp.a bp.logQ +
                bccIterMem bp.D bp.hIdx bp.a bp.logQ =
                (rIdx + 1) * bccIterMem bp.D bp.hIdx bp.a bp.logQ := by rw [Nat.succ_mul]
            refine ⟨ok', hok, hiff, hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2; dsimp only [bccIterMem] at this hiter ⊢; omega))
    have hSeq : MiniStateOk lib (seqMini callRow incK) cfg dataBits witBits
        (BodyPreAt rIdx) (NextAt rIdx) (bcrTime bp.D bp.hIdx bp.a bp.logQ + 90 + 20) :=
      miniStateOk_seq hStep1 hStep2
    have hRes : MiniStateOk lib (seqMini callRow incK) cfg dataBits witBits
        (BodyPreAt rIdx) (NextAt rIdx) (bccIterTime bp.D bp.hIdx bp.a bp.logQ) :=
      miniStateOk_mono (c' := bccIterTime bp.D bp.hIdx bp.a bp.logQ)
        (fun _ h => h) (fun _ h => h)
        (by dsimp only [bccIterTime]; omega) hSeq
    exact @hRes
  let hW : MiniExecBlockOk lib (whileMini (condE.compile 0) (seqMini callRow incK))
      cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condE.timeCost + bccIterTime bp.D bp.hIdx bp.a bp.logQ + 2)) :=
    miniStateOk_whileExpr (lib := lib) (Inv := Inv) (BodyPre := BodyPre) (Post := PostLoop)
      (Var := Var) (envOf := readEnv fp 11) (condE := condE)
      (BBodyMax := bccIterTime bp.D bp.hIdx bp.a bp.logQ) (vs := vs) (cs := cs)
      (fun s ⟨ok, rIdx, hr, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : condE.memCost ≤ 30 := by decide
        have hm1 : rIdx * bccIterMem bp.D bp.hIdx bp.a bp.logQ + 45 ≤
            bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ + 45 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial,
          ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, trivial⟩, by
          have := hf.2.2; have hmm := hmmBud; have := hwTStep
          dsimp only [bccBodyMem] at hmm ⊢
          omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW ⟨rIdx, hr, hall, hf⟩ hcontW => by
        have hvar0 : Var msW = bp.wT - rIdx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter rIdx hr hextW hcW hrelW hlenW hpcW ⟨hall, hf⟩
          fun s1 hpc1 ⟨ok', hok', hiff', hf1⟩ => by
            have hvar1 : Var s1 = if ok' = 0 then 0 else bp.wT - (rIdx + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            have hdec : Var s1 < Var msW := by
              rw [hvar1, hvar0]; split_ifs <;> omega
            exact hcontW s1 hpc1 ⟨⟨ok', rIdx + 1, hr, hok', hiff', hf1⟩, hdec⟩)
      (fun s s1 ⟨ok, rIdx, hr, hok, hiff, hf⟩ hfr hml hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hmc : condE.memCost ≤ 30 := by decide
        have hm1 : rIdx * bccIterMem bp.D bp.hIdx bp.a bp.logQ ≤
            bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ :=
          Nat.mul_le_mul_right _ hr
        have hf1' : FrameInv cfg Mut dataBits witBits fp 11 s0
            (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk ok rIdx) vs cs
            (30 + bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ + 30) s1 :=
          ⟨hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩
        rcases (by omega : ok = 0 ∨ ok = 1) with rfl | rfl
        · have hallF : (List.range rIdx).all rowFn = false := by
            cases ha : (List.range rIdx).all rowFn <;> [rfl; (exfalso; have := hiff.mpr ha; omega)]
          exact Or.inr ⟨rIdx, hr, list_range_all_false_mono hr hallF, hf1'⟩
        · have hge : bp.wT ≤ rIdx := by
            dsimp only [condE, MiniExpr.eval, miniBinEval, bccEnv] at hcz
            by_contra hn; have hlt : rIdx < bp.wT := (by omega); simp [hlt] at hcz
          have hreq : rIdx = bp.wT := by omega
          subst hreq
          have hallT : (List.range bp.wT).all rowFn = true := hiff.mp rfl
          dsimp only [PostLoop]; rw [hallT]
          exact Or.inl hf1')
      (fun s s1 ⟨ok, rIdx, hr, hok, hiff, hf⟩ hfr hml hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hok1 : ok = 1 ∧ rIdx < bp.wT := by
          dsimp only [condE, MiniExpr.eval, miniBinEval, bccEnv] at hcnz
          rcases (by omega : ok = 0 ∨ ok = 1) with rfl | rfl
          · simp at hcnz
          · by_cases hlt : rIdx < bp.wT
            · exact ⟨rfl, hlt⟩
            · simp [hlt] at hcnz
        rcases hok1 with ⟨rfl, hlt⟩
        have hmc : condE.memCost ≤ 30 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨rIdx, hlt, hiff.mp rfl, hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
          have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨_, rIdx, hr, _, _, hf⟩ => by
        have hm1 : rIdx * bccIterMem bp.D bp.hIdx bp.a bp.logQ ≤
            bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ := Nat.mul_le_mul_right _ hr
        exact ⟨hf.1.1.hLen, by
          have := hf.2.2; have hmm := hmmBud; have := hwTStep
          dsimp only [bccBodyMem] at hmm ⊢
          omega⟩)
      (fun _ p ⟨rIdx, hr, hall, hf⟩ => ⟨rIdx, hr, hall, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨ok, rIdx, hr, hok, hiff, hf⟩ => ⟨ok, rIdx, hr, hok, hiff, frameInv_with_pc p hf⟩)
      (fun _ p hpost => by
        rcases hpost with hf | ⟨rIdx, hr, hf0', hf⟩
        · exact Or.inl (frameInv_with_pc p hf)
        · exact Or.inr ⟨rIdx, hr, hf0', frameInv_with_pc p hf⟩)
      (fun s ⟨rIdx, hr, _, hf⟩ => by
        have hvar : Var s = bp.wT - rIdx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hvar]; exact Nat.sub_pos_of_lt hr)
  have hWhile : MiniStateOk lib (whileMini (condE.compile 0) (seqMini callRow incK))
      cfg dataBits witBits S2 PostLoop
      ((bp.wT + 1) * (bccIterTime bp.D bp.hIdx bp.a bp.logQ + 20)) :=
    miniExecBlockOk_mono (Pre' := S2) (Post' := fun _ s' => PostLoop s')
      (Cost' := fun _ => (bp.wT + 1) * (bccIterTime bp.D bp.hIdx bp.a bp.logQ + 20))
      (fun s hf => ⟨1, 0, Nat.zero_le _, by decide,
        by rw [List.range_zero, List.all_nil]; decide, by simpa [Nat.zero_mul] using hf⟩)
      (fun _ _ _ h => h)
      (fun s hf => by
        have hvar : Var s = bp.wT := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        have hct : condE.timeCost ≤ 18 := by decide
        rw [hvar]
        exact Nat.mul_le_mul_left _ (by omega))
      hW
  let PostAll : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 11) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + bccBodyMem bp.D bp.hIdx bp.a bp.logQ bp.wT ∧
      BStarCircuitCheckPost cfg dataBits witBits orig.mem
        [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk] s'.mem res
  have hRetRaw : MiniStateOk lib
      (seqMini ((MiniExpr.var 9 : MiniExpr 11).compile 0) freeFrameProg)
      cfg dataBits witBits PostLoop
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 11) s0 s' ∧
        s'.mem.length ≤ s0.mem.length +
          (30 + bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ + 30) +
          (MiniExpr.var 9 : MiniExpr 11).memCost + 4 ∧
        BStarCircuitCheckPost cfg dataBits witBits s0.mem
          [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk] s'.mem res)
      ((MiniExpr.var 9 : MiniExpr 11).timeCost + 2) :=
    let envOf : MiniState → Fin 11 → ℕ := readEnv fp 11
    miniStateOk_returnExpr (K := 11) (envOf := envOf)
      (Δ := 30 + bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ + 30)
      (PostMem := BStarCircuitCheckPost cfg dataBits witBits)
      (args := [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk])
      hBound
      (fun s hpost => by
        have hm9 : (MiniExpr.var 9 : MiniExpr 11).memCost ≤ 20 := by decide
        have hm1 : bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ ≤
            (bp.wT + 1) * bccIterMem bp.D bp.hIdx bp.a bp.logQ :=
          Nat.mul_le_mul_right _ (Nat.le_add_right bp.wT 1)
        rcases hpost with hf | ⟨_, _, _, hf⟩ <;>
        · dsimp only [envOf]; rw [miniFrameOk_readEnv_eq hf.1]
          exact ⟨hf, trivial, by
            have := hf.2.2; have hmm := hmmBud; have := hwTStep
            dsimp only [bccBodyMem] at hmm ⊢
            omega⟩)
      (fun s s' hpost _ _ => by
        have hev : (MiniExpr.var 9 : MiniExpr 11).eval cfg witBits s.mem (envOf s) =
            if (List.range bp.wT).all rowFn then 1 else 0 := by
          rcases hpost with hf | ⟨_, _, hallF, hf⟩
          · dsimp only [envOf]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
          · dsimp only [envOf]; rw [miniFrameOk_readEnv_eq hf.1]
            simp only [MiniExpr.eval, bccEnv, hallF]; rfl
        rw [hev]
        refine ⟨cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk, _, rfl, rfl,
          by split_ifs <;> decide,
          fun bp1 tbl1 hD1 hh1 ha1 hl1 hw1 hval1 hm1 _ _ _ _ => ?_⟩
        obtain rfl := bstarParams_eq_of_memOk hmemS0 hm1
        have hy0S : ∀ j, j < bp.a → decide (s0.mem.getD (yPtr + j) 0 = 1) = yQ j :=
          fun j hj => by
            have hg := memFrame_false_range_getD hfr0 (fun u hu =>
              ⟨(hmem0.2.2.2.2.2.1 u hu).1, (hmem0.2.2.2.2.2.1 u hu).2.1⟩) j hj
            dsimp only [yQ]; rw [hg.2.2]
        apply ite_bool_congr
        rw [bstarCircuitCheckSpec_congr cfg dataBits witBits bp hy0S]
        dsimp only [bstarCircuitCheckSpec, rowFn]
        rw [list_range_all_eq_finRange, list_range_all_eq_finRange]
        congr 1; funext kFin
        dsimp only [bstarCircuitRowSpec]
        have hce := hybridLblSpec_eq_of_memOk hmemS0 hm1 hval1 dataBits yQ hblk
          (pos := kFin.1) (by have := kFin.2; omega)
        rw [hce])
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 9 : MiniExpr 11).compile 0) freeFrameProg)
      cfg dataBits witBits PostLoop PostAll 20 :=
    miniStateOk_mono (c' := 20) (fun _ h => h)
      (fun _ ⟨res, hm, hf, hml, hp⟩ => ⟨res, hm, hf, by
        have hm9 : (MiniExpr.var 9 : MiniExpr 11).memCost ≤ 20 := by decide
        have hm1 : bp.wT * bccIterMem bp.D bp.hIdx bp.a bp.logQ ≤
            (bp.wT + 1) * bccIterMem bp.D bp.hIdx bp.a bp.logQ :=
          Nat.mul_le_mul_right _ (Nat.le_add_right bp.wT 1)
        dsimp only [bccBodyMem]
        omega, bstarCircuitCheckPost_frame hfr0 hp⟩)
      (by have : (MiniExpr.var 9 : MiniExpr 11).timeCost ≤ 12 := (by decide); omega) hRetRaw
  have hBody : MiniStateOk lib (bstarCircuitCheckBody bcrOff) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 11 s0
        (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 0 0) vs cs 0 s)
      PostAll
      (bodyTime [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk]) :=
    let hRaw : MiniStateOk lib (bstarCircuitCheckBody bcrOff) cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 11 s0
          (bccEnv cfgPtr yPtr bp.D bp.hIdx bp.a bp.logQ bp.wT pOff blk 0 0) vs cs 0 s)
        PostAll
        (10 + (10 + ((bp.wT + 1) * (bccIterTime bp.D bp.hIdx bp.a bp.logQ + 20) + 20))) :=
      miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hWhile hRet))
    miniStateOk_mono
      (c' := bodyTime [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk])
      (fun _ h => h) (fun _ h => h)
      (by
        dsimp only [bodyTime, bccBodyTime, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
        omega)
      hRaw
  exact hBody hext hc hrel hlenC hpc hf0 fun ms' hpc' hpost => hcont ms' hpc' hpost

theorem bstarCircuitCheck_spec {lib : List MiniInstr}
    {evalDeg30Off evalB2Off hlOff bcrOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hBcr : MiniSubSpec (bstarCircuitRowCode evalDeg30Off evalB2Off hlOff) lib bcrOff
      cfg dataBits witBits (BStarCircuitRowPre cfg) (BStarCircuitRowPost cfg dataBits witBits)
      (fun args => bcrMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
      (fun args => bcrTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)))
    (entryOff : ℕ)
    (hLen : entryOff + (bstarCircuitCheckCode bcrOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (bstarCircuitCheckCode bcrOff ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniSubSpec (bstarCircuitCheckCode bcrOff) lib entryOff cfg dataBits witBits
      (BStarCircuitCheckPre cfg) (BStarCircuitCheckPost cfg dataBits witBits)
      (fun args => bccMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0))
      (fun args => bccTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0)) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (bstarCircuitCheck_execOk hBcr)

end BStarCircuitCheck

/-! ### Subroutine 6: `checkBStar` -/

section CheckBStar

def cbLoadSlot (slotIdx : ℕ) : MiniExpr 13 :=
  .load (.bin .add (.var 0) (.const slotIdx))

def cbSplitIdxExpr : MiniExpr 13 :=
  .bin .add (cbLoadSlot 10) (.bin .eq (.bin .lt (cbLoadSlot 11) (.var 7)) (.const 0))

/-- Locals (`K = 13`): `0: cfgPtr`, `1: yPtr`, `2: m`, `3: a`, `4: logQ`, `5: D`, `6: hIdx`,
`7: wT`, `8: pOff`, `9: splitIdx`, `10: lim`, `11: ok`, `12: blk`. -/
def checkBStarBody (bhcOff bccOff : ℕ) : List MiniInstr :=
  let s1 := seqMini (cbSplitIdxExpr.compile 0) (setLocalProg 0 9)
  let s2 := seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 13).compile 0)
    (setLocalProg 0 10)
  let s3 := seqMini ((MiniExpr.const 1 : MiniExpr 13).compile 0) (setLocalProg 0 11)
  let s4 := seqMini ((MiniExpr.const 0 : MiniExpr 13).compile 0) (setLocalProg 0 12)
  let condE : MiniExpr 13 := .bin .band (.var 11) (.bin .lt (.var 12) (.var 10))
  let argsBhc : List (MiniExpr 13) :=
    [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 8, .var 12]
  let argsBcc : List (MiniExpr 13) :=
    [.var 0, .var 1, .var 5, .var 6, .var 3, .var 4, .var 7, .var 8, .var 12]
  let callBhc := seqMini (compileArgs 0 argsBhc) (seqMini [⟨.call, bhcOff⟩] (setLocalProg 0 11))
  let setZero := seqMini ((MiniExpr.const 0 : MiniExpr 13).compile 0) (setLocalProg 0 11)
  let ifBlkLtD := seqMini ((MiniExpr.bin .lt (.var 12) (.var 5) : MiniExpr 13).compile 0)
    (ifJzMini setZero callBhc)
  let callBcc := seqMini (compileArgs 0 argsBcc) (seqMini [⟨.call, bccOff⟩] (setLocalProg 0 11))
  let ifSplit := seqMini ((MiniExpr.bin .lt (.var 12) (.var 9) : MiniExpr 13).compile 0)
    (ifJzMini callBcc ifBlkLtD)
  let incBlk := seqMini ((MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 13).compile 0)
    (setLocalProg 0 12)
  let loop := whileMini (condE.compile 0) (seqMini ifSplit incBlk)
  let ret := seqMini ((MiniExpr.var 11 : MiniExpr 13).compile 0) freeFrameProg
  seqMini s1 (seqMini s2 (seqMini s3 (seqMini s4 (seqMini loop ret))))

def checkBStarCode (bhcOff bccOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 9 13) (checkBStarBody bhcOff bccOff)

def cbIterMem (m a logQ D hIdx wT : ℕ) : ℕ :=
  max (bhcMem m a logQ D) (bccMem D hIdx a logQ wT) + 210

def cbBodyMem (m a logQ D hIdx wT : ℕ) : ℕ :=
  (D + 2) * cbIterMem m a logQ D hIdx wT + 250

def cbMem (m a logQ D hIdx wT : ℕ) : ℕ :=
  13 + 4 + 14 * 9 + cbBodyMem m a logQ D hIdx wT

def cbIterTime (m a logQ D hIdx wT : ℕ) : ℕ :=
  max (bhcTime m a logQ D) (bccTime D hIdx a logQ wT) + 180

def cbBodyTime (m a logQ D hIdx wT : ℕ) : ℕ :=
  (D + 2) * (cbIterTime m a logQ D hIdx wT + 20) + 180

def cbTime (m a logQ D hIdx wT : ℕ) : ℕ :=
  2 + 6 * 9 + cbBodyTime m a logQ D hIdx wT

def cbEnv (c y m a lQ D hI wT pOff spIdx lim ok blk : ℕ) : Fin 13 → ℕ
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => m
  | ⟨3, _⟩ => a
  | ⟨4, _⟩ => lQ
  | ⟨5, _⟩ => D
  | ⟨6, _⟩ => hI
  | ⟨7, _⟩ => wT
  | ⟨8, _⟩ => pOff
  | ⟨9, _⟩ => spIdx
  | ⟨10, _⟩ => lim
  | ⟨11, _⟩ => ok
  | ⟨12, _⟩ => blk

private theorem cbEnv_upd (c y m a lQ D hI wT pOff spIdx lim ok blk v : ℕ) :
    (Function.update (cbEnv c y m a lQ D hI wT pOff spIdx lim ok blk) (9 : Fin 13) v =
      cbEnv c y m a lQ D hI wT pOff v lim ok blk) ∧
    (Function.update (cbEnv c y m a lQ D hI wT pOff spIdx lim ok blk) (10 : Fin 13) v =
      cbEnv c y m a lQ D hI wT pOff spIdx v ok blk) ∧
    (Function.update (cbEnv c y m a lQ D hI wT pOff spIdx lim ok blk) (11 : Fin 13) v =
      cbEnv c y m a lQ D hI wT pOff spIdx lim v blk) ∧
    (Function.update (cbEnv c y m a lQ D hI wT pOff spIdx lim ok blk) (12 : Fin 13) v =
      cbEnv c y m a lQ D hI wT pOff spIdx lim ok v) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)

def CheckBStarPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ cfgPtr yPtr pOff bp storedTbl,
    args = [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, bp.hIdx, bp.wT, pOff] ∧
    bp.Valid cfg ∧ BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl ∧
    pOff + bp.D < 2 ^ cfg.W ∧ pOff + 2 * bp.hIdx < 2 ^ cfg.W ∧
    BStarTableOk bp storedTbl

def checkBStarStepSpec (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (bp : BStarParams)
    (yQ : ℕ → Bool) (storedTbl : Array (Array Bool)) (pOff blk : ℕ) : Bool :=
  let splitIdx := if bp.tPos < bp.wT then bp.jBlk else bp.jBlk + 1
  if blk < splitIdx then
    if blk < bp.D then bstarHashRowSpec cfg dataBits witBits bp yQ storedTbl pOff blk else false
  else bstarCircuitCheckSpec cfg dataBits witBits bp yQ storedTbl pOff blk

theorem checkBStarStepSpec_congr (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) {yQ1 yQ2 : ℕ → Bool} (hy : ∀ j, j < bp.a → yQ1 j = yQ2 j)
    (storedTbl : Array (Array Bool)) (pOff blk : ℕ) :
    checkBStarStepSpec cfg dataBits witBits bp yQ1 storedTbl pOff blk =
      checkBStarStepSpec cfg dataBits witBits bp yQ2 storedTbl pOff blk := by
  dsimp only [checkBStarStepSpec]
  by_cases hsp : blk < (if bp.tPos < bp.wT then bp.jBlk else bp.jBlk + 1)
  · by_cases hd : blk < bp.D
    · simp only [hsp, hd, ↓reduceIte]
      exact bstarHashRowSpec_congr cfg dataBits witBits bp hy storedTbl pOff blk
    · simp [hsp, hd]
  · simp only [hsp, ↓reduceIte]
    exact bstarCircuitCheckSpec_congr cfg dataBits witBits bp hy storedTbl pOff blk

theorem checkBStarWitness_eq_all (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) (hval : bp.Valid cfg) (yQ : ℕ → Bool)
    (storedTbl : Array (Array Bool)) (pOff : ℕ) :
    checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH bp.Q
      bp.jBlk bp.tPos (decide (bp.cBit = 1)) (fun pos => dataBits (bp.rp0 + pos.1))
      (bstarArrExt dataBits bp) storedTbl (fun r => yQ r.1)
      (fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false) =
      (List.range (bp.D + 1)).all
        (checkBStarStepSpec cfg dataBits witBits bp yQ storedTbl pOff) := by
  rw [list_range_all_eq_finRange]
  dsimp only [checkBStarWitness]
  congr 1; funext blk
  rcases hval with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwH, _, _, _, _, _, _⟩
  dsimp only [checkBStarStepSpec]
  by_cases hsp : blk.val < (if bp.tPos < bp.wT then bp.jBlk else bp.jBlk + 1)
  · by_cases hd : blk.val < bp.D
    · simp only [hsp, hd, ↓reduceIte]
      dsimp only [bstarHashRowSpec]
      have hlblEq : ∀ pos, pos < bp.wT + bp.wH →
          (if blk.val = bp.jBlk then
            if hpos : pos < bp.wT + bp.wH then
              if pos < bp.tPos then dataBits (bp.rp0 + pos)
              else if pos = bp.tPos then decide (bp.cBit = 1)
              else
                let eIdx := blk.val * (bp.wT + bp.wH) + pos
                let cmn := findCommonRows bp.irredQ bp.logQ bp.a eIdx
                  (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)
                let pat := commonRowsPattern cmn (fun r => yQ r.1)
                (storedTbl.getD eIdx #[]).getD pat false
            else false
          else
            let eIdx := blk.val * (bp.wT + bp.wH) + pos
            let cmn := findCommonRows bp.irredQ bp.logQ bp.a eIdx
              (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)
            let pat := commonRowsPattern cmn (fun r => yQ r.1)
            (storedTbl.getD eIdx #[]).getD pat false) =
          hybridLblSpec dataBits bp yQ storedTbl blk.val pos := fun pos hp =>
        (hybridLblSpec_eq dataBits bp yQ storedTbl hp).symm
      have hgam : (List.finRange bp.m).foldl (fun acc bit =>
          if (if blk.val = bp.jBlk then
            if hpos : bp.wT + 0 + bit.val < bp.wT + bp.wH then
              if bp.wT + 0 + bit.val < bp.tPos then dataBits (bp.rp0 + (bp.wT + 0 + bit.val))
              else if bp.wT + 0 + bit.val = bp.tPos then decide (bp.cBit = 1)
              else (storedTbl.getD (blk.val * (bp.wT + bp.wH) + (bp.wT + 0 + bit.val)) #[]).getD
                (commonRowsPattern (findCommonRows bp.irredQ bp.logQ bp.a
                  (blk.val * (bp.wT + bp.wH) + (bp.wT + 0 + bit.val))
                  (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)) (fun r => yQ r.1)) false
            else false
          else (storedTbl.getD (blk.val * (bp.wT + bp.wH) + (bp.wT + 0 + bit.val)) #[]).getD
            (commonRowsPattern (findCommonRows bp.irredQ bp.logQ bp.a
              (blk.val * (bp.wT + bp.wH) + (bp.wT + 0 + bit.val))
              (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)) (fun r => yQ r.1)) false)
          then acc + 2 ^ bit.val else acc) 0 =
          readLblElemPref (fun bit => hybridLblSpec dataBits bp yQ storedTbl blk.val
            (bp.wT + bit)) bp.m := by
        rw [readLblElemPref_eq_finRange]
        congr 1; funext acc bit
        have hp : bp.wT + 0 + bit.val < bp.wT + bp.wH := by have := bit.2; omega
        have heq := hlblEq (bp.wT + 0 + bit.val) hp
        simp only [Nat.add_zero] at heq ⊢
        exact ite_bool_congr heq
      have hbet : (List.finRange bp.m).foldl (fun acc bit =>
          if (if blk.val = bp.jBlk then
            if hpos : bp.wT + bp.m + bit.val < bp.wT + bp.wH then
              if bp.wT + bp.m + bit.val < bp.tPos then dataBits (bp.rp0 + (bp.wT + bp.m + bit.val))
              else if bp.wT + bp.m + bit.val = bp.tPos then decide (bp.cBit = 1)
              else (storedTbl.getD (blk.val * (bp.wT + bp.wH) + (bp.wT + bp.m + bit.val)) #[]).getD
                (commonRowsPattern (findCommonRows bp.irredQ bp.logQ bp.a
                  (blk.val * (bp.wT + bp.wH) + (bp.wT + bp.m + bit.val))
                  (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)) (fun r => yQ r.1)) false
            else false
          else (storedTbl.getD (blk.val * (bp.wT + bp.wH) + (bp.wT + bp.m + bit.val)) #[]).getD
            (commonRowsPattern (findCommonRows bp.irredQ bp.logQ bp.a
              (blk.val * (bp.wT + bp.wH) + (bp.wT + bp.m + bit.val))
              (bp.jBlk * (bp.wT + bp.wH) + bp.tPos)) (fun r => yQ r.1)) false)
          then acc + 2 ^ bit.val else acc) 0 =
          readLblElemPref (fun bit => hybridLblSpec dataBits bp yQ storedTbl blk.val
            (bp.wT + bp.m + bit)) bp.m := by
        rw [readLblElemPref_eq_finRange]
        congr 1; funext acc bit
        have hp : bp.wT + bp.m + bit.val < bp.wT + bp.wH := by have := bit.2; omega
        have heq := hlblEq (bp.wT + bp.m + bit.val) hp
        dsimp only at heq
        exact ite_bool_congr heq
      have hE := hlblEq (bp.wT + 2 * bp.m) (by omega)
      dsimp only at hE
      rw [hgam, hbet, hE]; rfl
    · simp [hsp, hd]
  · simp only [hsp, ↓reduceIte]
    dsimp only [bstarCircuitCheckSpec]
    rw [list_range_all_eq_finRange]
    congr 1; funext k
    dsimp only [bstarCircuitRowSpec]
    have hhl := (hybridLblSpec_eq dataBits bp yQ storedTbl (blk := blk.val) (pos := k.val)
      (by have := k.2; omega)).symm
    exact congrArg (fun z => decide
      (evalB2Flat bp.D bp.hIdx bp.a
        (fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false)
        (evalT2SampleAddr bp.irredQ bp.logQ (blk.val * (bp.wT + bp.wH) + k.val)
          (fun r col =>
            if col.val = evalDeg30Addr bp.irredQ bp.logQ
              (bp.jBlk * (bp.wT + bp.wH) + bp.tPos) r.val
            then yQ r.1 else bstarArrExt dataBits bp r col)) = z)) hhl

def CheckBStarPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (m0 args _m1 res : List ℕ) : Prop :=
  ∃ cfgPtr yPtr m a logQ D hIdx wT pOff v,
    args = [cfgPtr, yPtr, m, a, logQ, D, hIdx, wT, pOff] ∧
    res = [v] ∧ v < 2 ∧
    (∀ bp storedTbl, bp.m = m → bp.a = a → bp.logQ = logQ → bp.D = D →
      bp.hIdx = hIdx → bp.wT = wT → bp.Valid cfg →
      BStarMemOk cfg m0 cfgPtr yPtr bp storedTbl →
      pOff + bp.D < 2 ^ cfg.W → pOff + 2 * bp.hIdx < 2 ^ cfg.W →
      BStarTableOk bp storedTbl →
      v = if checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH
        bp.Q bp.jBlk bp.tPos (decide (bp.cBit = 1)) (fun pos => dataBits (bp.rp0 + pos.1))
        (bstarArrExt dataBits bp) storedTbl (fun r => decide (m0.getD (yPtr + r.1) 0 = 1))
        (fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false)
        then 1 else 0)

theorem checkBStarPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : CheckBStarPre cfg m0.mem args) :
    CheckBStarPre cfg m1.mem args := by
  rcases hpre with ⟨c, y, pOff, bp, tbl, rfl, hv, hm, hpD, hpH, htb⟩
  exact ⟨c, y, pOff, bp, tbl, rfl, hv, bstarMemOk_frameFalse hfr hm, hpD, hpH, htb⟩

theorem checkBStarPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : CheckBStarPre cfg m.mem args) :
    CheckBStarPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨c, y, pOff, bp, tbl, rfl, hv, hm, hpD, hpH, htb⟩
  exact ⟨c, y, pOff, bp, tbl, rfl, hv, (bstarMemOk_callPush hm).1, hpD, hpH, htb⟩

theorem checkBStarPost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : CheckBStarPost cfg dataBits witBits m1.mem args m2.mem res) :
    CheckBStarPost cfg dataBits witBits m0.mem args m2.mem res := by
  rcases hpost with ⟨c, y, m, a, logQ, D, hIdx, wT, pOff, v, rfl, hres, hvlt, hv⟩
  refine ⟨c, y, m, a, logQ, D, hIdx, wT, pOff, v, rfl, hres, hvlt,
    fun bp tbl hm ha hl hD hh hw hval hm0 hpD hpH htb => ?_⟩
  have hm1 := bstarMemOk_frameFalse h01 hm0
  rw [hv bp tbl hm ha hl hD hh hw hval hm1 hpD hpH htb]
  have hy : ∀ j, j < bp.a →
      decide (m1.mem.getD (y + j) 0 = 1) = decide (m0.mem.getD (y + j) 0 = 1) := by
    intro j hj
    have hg := memFrame_false_range_getD h01 (fun u hu =>
      ⟨(hm0.2.2.2.2.2.1 u hu).1, (hm0.2.2.2.2.2.1 u hu).2.1⟩) j hj
    rw [hg.2.2]
  apply ite_bool_congr
  rw [checkBStarWitness_eq_all cfg dataBits witBits bp hval
      (fun j => decide (m1.mem.getD (y + j) 0 = 1)),
    checkBStarWitness_eq_all cfg dataBits witBits bp hval
      (fun j => decide (m0.mem.getD (y + j) 0 = 1))]
  congr 1; funext blk
  exact checkBStarStepSpec_congr cfg dataBits witBits bp hy tbl pOff blk

private theorem checkBStar_iterOk {lib : List MiniInstr}
    {gfMulOff gfPowOff hlOff rleOff bcrOff bhcOff bccOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hBhc : MiniSubSpec (bstarHashCheckCode gfMulOff gfPowOff hlOff rleOff) lib bhcOff
      cfg dataBits witBits (BStarHashCheckPre cfg) (BStarHashCheckPost cfg dataBits witBits)
      (fun args => bhcMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
      (fun args => bhcTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)))
    (hBcc : MiniSubSpec (bstarCircuitCheckCode bcrOff) lib bccOff cfg dataBits witBits
      (BStarCircuitCheckPre cfg) (BStarCircuitCheckPost cfg dataBits witBits)
      (fun args => bccMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0))
      (fun args => bccTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0)))
    {Mut : ℕ → Prop} {vs cs : List ℕ} {fp : ℕ} {orig s0 : MiniState}
    {cfgPtr yPtr pOff : ℕ} {bp : BStarParams} {storedTbl : Array (Array Bool)}
    (hval : bp.Valid cfg) (_hmem0 : BStarMemOk cfg orig.mem cfgPtr yPtr bp storedTbl)
    (hpD : pOff + bp.D < 2 ^ cfg.W) (hpH : pOff + 2 * bp.hIdx < 2 ^ cfg.W)
    (htb : BStarTableOk bp storedTbl) (_hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hmmBud : s0.mem.length + cbBodyMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤ cfg.maxMem)
    (hbstarMem : ∀ {s : MiniState} {Δ : ℕ} {env : Fin 13 → ℕ},
      FrameInv cfg Mut dataBits witBits fp 13 s0 env vs cs Δ s →
      BStarMemOk cfg s.mem cfgPtr yPtr bp storedTbl ∧
      (∀ j, j < bp.a → s.mem.getD (yPtr + j) 0 = orig.mem.getD (yPtr + j) 0)) :
    let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
    let blkFn : ℕ → Bool := checkBStarStepSpec cfg dataBits witBits bp yQ storedTbl pOff
    let splitIdx := if bp.tPos < bp.wT then bp.jBlk else bp.jBlk + 1
    let lim := bp.D + 1
    let argsBhc : List (MiniExpr 13) :=
      [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 8, .var 12]
    let argsBcc : List (MiniExpr 13) :=
      [.var 0, .var 1, .var 5, .var 6, .var 3, .var 4, .var 7, .var 8, .var 12]
    let callBhc := seqMini (compileArgs 0 argsBhc) (seqMini [⟨.call, bhcOff⟩] (setLocalProg 0 11))
    let setZero := seqMini ((MiniExpr.const 0 : MiniExpr 13).compile 0) (setLocalProg 0 11)
    let ifBlkLtD := seqMini ((MiniExpr.bin .lt (.var 12) (.var 5) : MiniExpr 13).compile 0)
      (ifJzMini setZero callBhc)
    let callBcc := seqMini (compileArgs 0 argsBcc) (seqMini [⟨.call, bccOff⟩] (setLocalProg 0 11))
    let ifSplit := seqMini ((MiniExpr.bin .lt (.var 12) (.var 9) : MiniExpr 13).compile 0)
      (ifJzMini callBcc ifBlkLtD)
    let incBlk := seqMini ((MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 13).compile 0)
      (setLocalProg 0 12)
    ∀ blk, blk < lim →
      MiniStateOk lib (seqMini ifSplit incBlk) cfg dataBits witBits
        (fun s => (List.range blk).all blkFn = true ∧
          FrameInv cfg Mut dataBits witBits fp 13 s0
            (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
            vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 30) s)
        (fun s => ∃ ok', ok' < 2 ∧ (ok' = 1 ↔ (List.range (blk + 1)).all blkFn = true) ∧
          FrameInv cfg Mut dataBits witBits fp 13 s0
            (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim ok'
              (blk + 1))
            vs cs (120 + (blk + 1) * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT) s)
        (cbIterTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT) := by
  let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
  let blkFn : ℕ → Bool := checkBStarStepSpec cfg dataBits witBits bp yQ storedTbl pOff
  let splitIdx := if bp.tPos < bp.wT then bp.jBlk else bp.jBlk + 1
  let lim := bp.D + 1
  have hlim : lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
      (bp.D + 2) * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT :=
    Nat.mul_le_mul_right _ (by dsimp only [lim]; omega)
  have hcbIterEq : cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT =
      max (bhcMem bp.m bp.a bp.logQ bp.D) (bccMem bp.D bp.hIdx bp.a bp.logQ bp.wT) + 210 := rfl
  have hvalCopy := hval
  rcases hval with ⟨hm1, hiq0, hiq1, hmW, hiqQ0, hiqQ1, haQ, h2W, h31W, hhW1, hhW2, hhaW, hDW,
    hadW, htblE, htblW, hwH, hQ, hjB, htP, hcB, hrpM, ha0M⟩
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hlimW : bp.D + 1 < 2 ^ cfg.W := by omega
  let argsBhc : List (MiniExpr 13) :=
    [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 8, .var 12]
  let argsBcc : List (MiniExpr 13) :=
    [.var 0, .var 1, .var 5, .var 6, .var 3, .var 4, .var 7, .var 8, .var 12]
  let callBhc := seqMini (compileArgs 0 argsBhc) (seqMini [⟨.call, bhcOff⟩] (setLocalProg 0 11))
  let setZero := seqMini ((MiniExpr.const 0 : MiniExpr 13).compile 0) (setLocalProg 0 11)
  let ifBlkLtD := seqMini ((MiniExpr.bin .lt (.var 12) (.var 5) : MiniExpr 13).compile 0)
    (ifJzMini setZero callBhc)
  let callBcc := seqMini (compileArgs 0 argsBcc) (seqMini [⟨.call, bccOff⟩] (setLocalProg 0 11))
  let ifSplit := seqMini ((MiniExpr.bin .lt (.var 12) (.var 9) : MiniExpr 13).compile 0)
    (ifJzMini callBcc ifBlkLtD)
  let incBlk := seqMini ((MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 13).compile 0)
    (setLocalProg 0 12)
  let BodyPreAt : ℕ → MiniState → Prop := fun blk s =>
    (List.range blk).all blkFn = true ∧
      FrameInv cfg Mut dataBits witBits fp 13 s0
        (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
        vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 30) s
  let Step1At : ℕ → MiniState → Prop := fun blk s =>
    ∃ ok', ok' < 2 ∧ (ok' = 1 ↔ (List.range (blk + 1)).all blkFn = true) ∧
      FrameInv cfg Mut dataBits witBits fp 13 s0
        (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim ok' blk)
        vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
          max (bhcMem bp.m bp.a bp.logQ bp.D) (bccMem bp.D bp.hIdx bp.a bp.logQ bp.wT) + 170) s
  let NextAt : ℕ → MiniState → Prop := fun blk s =>
    ∃ ok', ok' < 2 ∧ (ok' = 1 ↔ (List.range (blk + 1)).all blkFn = true) ∧
      FrameInv cfg Mut dataBits witBits fp 13 s0
        (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim ok' (blk + 1))
        vs cs (120 + (blk + 1) * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT) s
  have hIter : ∀ blk, blk < lim →
      MiniStateOk lib (seqMini ifSplit incBlk) cfg dataBits witBits (BodyPreAt blk) (NextAt blk)
        (cbIterTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT) := by
    intro blk hbl
    have hIfBlk : MiniStateOk lib ifBlkLtD cfg dataBits witBits
        (fun s => blk < splitIdx ∧ (List.range blk).all blkFn = true ∧
          FrameInv cfg Mut dataBits witBits fp 13 s0
            (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
            vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 50) s)
        (Step1At blk) (bhcTime bp.m bp.a bp.logQ bp.D + 100) :=
      let condD : MiniExpr 13 := .bin .lt (.var 12) (.var 5)
      let PreD := fun s => blk < splitIdx ∧ (List.range blk).all blkFn = true ∧
        FrameInv cfg Mut dataBits witBits fp 13 s0
          (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
          vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 50) s
      let ThenZeroP : MiniState → Prop := fun s =>
        blk < splitIdx ∧ ¬ blk < bp.D ∧ (List.range blk).all blkFn = true ∧
          FrameInv cfg Mut dataBits witBits fp 13 s0
            (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
            vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 75) s
      let ElseBhcP : MiniState → Prop := fun s =>
        blk < splitIdx ∧ blk < bp.D ∧ (List.range blk).all blkFn = true ∧
          FrameInv cfg Mut dataBits witBits fp 13 s0
            (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
            vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 75) s
      have hThenZero : MiniStateOk lib setZero cfg dataBits witBits ThenZeroP (Step1At blk) 20 :=
        miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 13) (s0 := s0) (vs := vs) (cs := cs)
            (i := 11) (e := (MiniExpr.const 0 : MiniExpr 13))
            (P := ThenZeroP) (Q := Step1At blk) (envOf := readEnv fp 13)
            (fun s ⟨_, _, _, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hm0' : (MiniExpr.const 0 : MiniExpr 13).memCost = 2 := rfl
              have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                  cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
                  lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hbl
              exact ⟨hf, Nat.two_pow_pos _, by
                have := hf.2.2; have hmm := hmmBud; have := hlim; have := hcbIterEq
                dsimp only [cbBodyMem] at hmm ⊢
                omega⟩)
            (fun s s' ⟨hsp, hnd, hall, hf⟩ hf' _ => by
              rw [miniFrameOk_readEnv_eq hf.1,
                (cbEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1] at hf'
              have hbf : blkFn blk = false := by
                dsimp only [blkFn, checkBStarStepSpec]
                rw [if_pos hsp, if_neg hnd]
              have hiff : 0 = 1 ↔ (List.range (blk + 1)).all blkFn = true := by
                rw [list_range_all_succ, hall, hbf]; simp
              have hm0' : (MiniExpr.const 0 : MiniExpr 13).memCost = 2 := rfl
              exact ⟨0, by decide, hiff, hf'.1, hf'.2.1, by
                have := hf'.2.2; omega⟩))
      have hElseBhc : MiniStateOk lib callBhc cfg dataBits witBits ElseBhcP (Step1At blk)
          (bhcTime bp.m bp.a bp.logQ bp.D + 80) :=
        have hCall : MiniStateOk lib callBhc cfg dataBits witBits ElseBhcP (Step1At blk)
            (argsTimeCost argsBhc + bhcTime bp.m bp.a bp.logQ bp.D + 7) :=
          miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
            (fp := fp) (K := 13) (s0 := s0) (vs := vs) (cs := cs) (i := 11) (argEs := argsBhc)
            (PreMem := BStarHashCheckPre cfg) (PostMem := BStarHashCheckPost cfg dataBits witBits)
            (MemExtra := fun args => bhcMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
              (args.getD 5 0))
            (TimeCost := fun args => bhcTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
              (args.getD 5 0))
            (maxExtra := bhcMem bp.m bp.a bp.logQ bp.D)
            (maxTime := bhcTime bp.m bp.a bp.logQ bp.D)
            (envOf := readEnv fp 13) hBhc
            (fun _ _ _ hfr hp => bstarHashCheckPre_frameFalse hfr hp)
            (fun _ _ _ _ _ _ hp => bstarHashCheckPre_callPush hp)
            (fun _ _ _ _ _ h01 _ hp => bstarHashCheckPost_frame h01 hp)
            (fun _ _ _ _ _ _ _ _ h => h)
            (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
            (fun s ⟨hsp, hd, hall, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hmA : argsMemCost argsBhc ≤ 80 := by decide
              have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                  cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
                  lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hbl
              refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                trivial⟩,
                ⟨cfgPtr, yPtr, pOff, blk, bp, storedTbl, rfl, hvalCopy, (hbstarMem hf).1, hd, hpD,
                  hpH, htb⟩,
                le_rfl, le_rfl, ?_⟩
              have hArgsEq : evalArgs cfg witBits s.mem
                  (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
                  argsBhc = [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, pOff, blk] := rfl
              rw [hArgsEq]
              dsimp only [List.getD, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.getD_some]
              have := hf.2.2; have hmm := hmmBud; have := hlim; have := hcbIterEq
              dsimp only [cbBodyMem] at hmm ⊢
              omega)
            (fun s s' retVal ⟨hsp, hd, hall, hf⟩ hf' _ hpost => by
              rcases hpost with ⟨c', y', m', a', lQ', D', pO', blk', v', ha, hres, hvlt, hv⟩
              rw [miniFrameOk_readEnv_eq hf.1] at ha
              dsimp only [argsBhc, evalArgs, List.map, MiniExpr.eval, cbEnv] at ha
              simp only [List.cons.injEq, and_true] at ha
              rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              cases hres
              have hmemS := hbstarMem hf
              have hveq := hv bp storedTbl rfl rfl rfl rfl hvalCopy hmemS.1 hd hpD hpH htb
              have hrowEq : bstarHashRowSpec cfg dataBits witBits bp
                  (fun j => decide (s.mem.getD (yPtr + j) 0 = 1)) storedTbl pOff blk =
                  blkFn blk := by
                dsimp only [blkFn, checkBStarStepSpec]
                rw [if_pos hsp, if_pos hd]
                exact bstarHashRowSpec_congr cfg dataBits witBits bp
                  (fun j hj => by dsimp only [yQ]; rw [hmemS.2 j hj]) storedTbl pOff blk
              rw [hrowEq] at hveq
              have hiff : retVal = 1 ↔ (List.range (blk + 1)).all blkFn = true := by
                rw [hveq, list_range_all_succ, hall]
                cases blkFn blk <;> simp
              have hmA : argsMemCost argsBhc ≤ 80 := by decide
              rw [miniFrameOk_readEnv_eq hf.1,
                (cbEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1] at hf'
              refine ⟨retVal, hvlt, hiff, hf'.1, hf'.2.1, ?_⟩
              have := hf'.2.2
              omega)
        miniStateOk_mono (c' := bhcTime bp.m bp.a bp.logQ bp.D + 80)
          (fun _ h => h) (fun _ h => h)
          (by have : argsTimeCost argsBhc ≤ 60 := (by decide); omega) hCall
      miniStateOk_mono (c' := bhcTime bp.m bp.a bp.logQ bp.D + 100) (fun _ h => h) (fun _ h => h)
        (by have : condD.timeCost ≤ 15 := (by decide); omega)
        (miniStateOk_ifExpr (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 13) (P := PreD) (Q := Step1At blk) (envOf := readEnv fp 13)
          (condE := condD) (vs := vs) (cs := cs) (BThen := 20)
          (BElse := bhcTime bp.m bp.a bp.logQ bp.D + 80)
          (fun s ⟨_, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : condD.memCost ≤ 25 := by decide
            have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
                lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hbl
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by
              have := hf.2.2; have hmm := hmmBud; have := hlim
              dsimp only [cbBodyMem] at hmm ⊢
              omega⟩)
          (miniStateOk_mono (c' := 20)
            (fun s ⟨sm, ⟨hsp, hall, hf⟩, hev0, hfs, hfr, hml⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
              have hnd : ¬ blk < bp.D := by
                dsimp only [condD, MiniExpr.eval, miniBinEval, cbEnv] at hev0
                intro h; simp [h] at hev0
              have hmc : condD.memCost ≤ 25 := by decide
              exact ⟨hsp, hnd, hall, hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
                have := hf.2.2; omega⟩)
            (fun _ h => h) le_rfl hThenZero)
          (miniStateOk_mono (c' := bhcTime bp.m bp.a bp.logQ bp.D + 80)
            (fun s ⟨sm, ⟨hsp, hall, hf⟩, hevnz, hfs, hfr, hml⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
              have hd : blk < bp.D := by
                dsimp only [condD, MiniExpr.eval, miniBinEval, cbEnv] at hevnz
                by_contra h; simp [h] at hevnz
              have hmc : condD.memCost ≤ 25 := by decide
              exact ⟨hsp, hd, hall, hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
                have := hf.2.2; omega⟩)
            (fun _ h => h) le_rfl hElseBhc)
          (fun _ ⟨ok', hok', _, hf⟩ => ⟨hf.1.1.hLen, by
            have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
                lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hbl
            have := hf.2.2; have hmm := hmmBud; have := hlim; have := hcbIterEq
            dsimp only [cbBodyMem] at hmm ⊢
            omega⟩)
          (fun _ p ⟨ok', hok, hiff, hf⟩ =>
            ⟨ok', hok, hiff, frameInv_with_pc p hf⟩))
    have hCallBcc : MiniStateOk lib callBcc cfg dataBits witBits
        (fun s => ¬ blk < splitIdx ∧ (List.range blk).all blkFn = true ∧
          FrameInv cfg Mut dataBits witBits fp 13 s0
            (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
            vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 50) s)
        (Step1At blk) (bccTime bp.D bp.hIdx bp.a bp.logQ bp.wT + 100) :=
      have hCall : MiniStateOk lib callBcc cfg dataBits witBits _ (Step1At blk)
          (argsTimeCost argsBcc + bccTime bp.D bp.hIdx bp.a bp.logQ bp.wT + 7) :=
        miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 13) (s0 := s0) (vs := vs) (cs := cs) (i := 11) (argEs := argsBcc)
          (PreMem := BStarCircuitCheckPre cfg)
          (PostMem := BStarCircuitCheckPost cfg dataBits witBits)
          (MemExtra := fun args => bccMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
            (args.getD 5 0) (args.getD 6 0))
          (TimeCost := fun args => bccTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
            (args.getD 5 0) (args.getD 6 0))
          (maxExtra := bccMem bp.D bp.hIdx bp.a bp.logQ bp.wT)
          (maxTime := bccTime bp.D bp.hIdx bp.a bp.logQ bp.wT)
          (envOf := readEnv fp 13) hBcc
          (fun _ _ _ hfr hp => bstarCircuitCheckPre_frameFalse hfr hp)
          (fun _ _ _ _ _ _ hp => bstarCircuitCheckPre_callPush hp)
          (fun _ _ _ _ _ h01 _ hp => bstarCircuitCheckPost_frame h01 hp)
          (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
          (fun s ⟨_, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmA : argsMemCost argsBcc ≤ 90 := by decide
            have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
                lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hbl
            refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
              trivial, trivial⟩,
              ⟨cfgPtr, yPtr, pOff, blk, bp, storedTbl, rfl, hvalCopy, (hbstarMem hf).1, hbl, hpD,
                hpH, htb⟩,
              le_rfl, le_rfl, ?_⟩
            have hArgsEq : evalArgs cfg witBits s.mem
                (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
                argsBcc = [cfgPtr, yPtr, bp.D, bp.hIdx, bp.a, bp.logQ, bp.wT, pOff, blk] := rfl
            rw [hArgsEq]
            dsimp only [List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD_some]
            have := hf.2.2; have hmm := hmmBud; have := hlim; have := hcbIterEq
            dsimp only [cbBodyMem] at hmm ⊢
            omega)
          (fun s s' retVal ⟨hns, hall, hf⟩ hf' _ hpost => by
            rcases hpost with ⟨c', y', D', hI', a', lQ', wT', pO', blk', v', ha, hres, hvlt, hv⟩
            rw [miniFrameOk_readEnv_eq hf.1] at ha
            dsimp only [argsBcc, evalArgs, List.map, MiniExpr.eval, cbEnv] at ha
            simp only [List.cons.injEq, and_true] at ha
            rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            cases hres
            have hmemS := hbstarMem hf
            have hveq := hv bp storedTbl rfl rfl rfl rfl rfl hvalCopy hmemS.1 hbl hpD hpH htb
            have hrowEq : bstarCircuitCheckSpec cfg dataBits witBits bp
                (fun j => decide (s.mem.getD (yPtr + j) 0 = 1)) storedTbl pOff blk =
                blkFn blk := by
              dsimp only [blkFn, checkBStarStepSpec]
              rw [if_neg hns]
              exact bstarCircuitCheckSpec_congr cfg dataBits witBits bp
                (fun j hj => by dsimp only [yQ]; rw [hmemS.2 j hj]) storedTbl pOff blk
            rw [hrowEq] at hveq
            have hiff : retVal = 1 ↔ (List.range (blk + 1)).all blkFn = true := by
              rw [hveq, list_range_all_succ, hall]
              cases blkFn blk <;> simp
            have hmA : argsMemCost argsBcc ≤ 90 := by decide
            rw [miniFrameOk_readEnv_eq hf.1,
              (cbEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1] at hf'
            refine ⟨retVal, hvlt, hiff, hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2
            omega)
      miniStateOk_mono (c' := bccTime bp.D bp.hIdx bp.a bp.logQ bp.wT + 100)
        (fun _ h => h) (fun _ h => h)
        (by have : argsTimeCost argsBcc ≤ 65 := (by decide); omega) hCall
    have hStep1 : MiniStateOk lib ifSplit cfg dataBits witBits (BodyPreAt blk) (Step1At blk)
        (max (bhcTime bp.m bp.a bp.logQ bp.D) (bccTime bp.D bp.hIdx bp.a bp.logQ bp.wT) + 120) :=
      let condS : MiniExpr 13 := .bin .lt (.var 12) (.var 9)
      miniStateOk_mono
        (c' := max (bhcTime bp.m bp.a bp.logQ bp.D) (bccTime bp.D bp.hIdx bp.a bp.logQ bp.wT) +
          120)
        (fun _ h => h) (fun _ h => h)
        (by have : condS.timeCost ≤ 15 := (by decide); omega)
        (miniStateOk_ifExpr (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 13) (P := BodyPreAt blk) (Q := Step1At blk) (envOf := readEnv fp 13)
          (condE := condS) (vs := vs) (cs := cs)
          (BThen := bccTime bp.D bp.hIdx bp.a bp.logQ bp.wT + 100)
          (BElse := bhcTime bp.m bp.a bp.logQ bp.D + 100)
          (fun s ⟨_, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmc : condS.memCost ≤ 20 := by decide
            have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
                lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hbl
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by
              have := hf.2.2; have hmm := hmmBud; have := hlim
              dsimp only [cbBodyMem] at hmm ⊢
              omega⟩)
          (miniStateOk_mono (c' := bccTime bp.D bp.hIdx bp.a bp.logQ bp.wT + 100)
            (fun s ⟨sm, ⟨hall, hf⟩, hev0, hfs, hfr, hml⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
              have hns : ¬ blk < splitIdx := by
                dsimp only [condS, MiniExpr.eval, miniBinEval, cbEnv] at hev0
                intro h; simp [h] at hev0
              have hmc : condS.memCost ≤ 20 := by decide
              exact ⟨hns, hall, hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
                have := hf.2.2; omega⟩)
            (fun _ h => h) le_rfl hCallBcc)
          (miniStateOk_mono (c' := bhcTime bp.m bp.a bp.logQ bp.D + 100)
            (fun s ⟨sm, ⟨hall, hf⟩, hevnz, hfs, hfr, hml⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
              have hsp : blk < splitIdx := by
                dsimp only [condS, MiniExpr.eval, miniBinEval, cbEnv] at hevnz
                by_contra h; simp [h] at hevnz
              have hmc : condS.memCost ≤ 20 := by decide
              exact ⟨hsp, hall, hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
                have := hf.2.2; omega⟩)
            (fun _ h => h) le_rfl hIfBlk)
          (fun _ ⟨_, _, _, hf⟩ => ⟨hf.1.1.hLen, by
            have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
                lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hbl
            have := hf.2.2; have hmm := hmmBud; have := hlim; have := hcbIterEq
            dsimp only [cbBodyMem] at hmm ⊢
            omega⟩)
          (fun _ p ⟨ok', hok, hiff, hf⟩ =>
            ⟨ok', hok, hiff, frameInv_with_pc p hf⟩))
    have hStep2 : MiniStateOk lib incBlk cfg dataBits witBits (Step1At blk) (NextAt blk) 20 :=
      miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
        (by have : (MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 13).timeCost ≤ 15 := by
              decide
            omega)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
          (fp := fp) (K := 13) (s0 := s0) (vs := vs) (cs := cs)
          (i := 12) (e := (MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 13))
          (P := Step1At blk) (Q := NextAt blk) (envOf := readEnv fp 13)
          (fun s ⟨ok', _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hb1W : blk + 1 < 2 ^ cfg.W := lt_of_le_of_lt hbl hlimW
            have hmA : (MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 13).memCost ≤ 25 := by
              decide
            have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
                lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hbl
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, cbEnv]; exact hb1W⟩, by
              have := hf.2.2; have hmm := hmmBud; have := hlim; have := hcbIterEq
              dsimp only [cbBodyMem] at hmm ⊢
              omega⟩)
          (fun s s' ⟨ok', hok, hiff, hf⟩ hf' _ => by
            rw [miniFrameOk_readEnv_eq hf.1,
              (cbEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2] at hf'
            have hmA : (MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 13).memCost ≤ 25 := by
              decide
            have hiter : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT =
                (blk + 1) * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT := by
              rw [Nat.succ_mul]
            refine ⟨ok', hok, hiff, hf'.1, hf'.2.1, ?_⟩
            have := hf'.2.2; dsimp only [cbIterMem] at this hiter ⊢; omega))
    intro codeW hextW
    exact miniStateOk_mono (c' := cbIterTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT)
      (fun _ h => h) (fun _ h => h)
      (by dsimp only [cbIterTime]; omega)
      (miniStateOk_seq hStep1 hStep2) hextW
  exact hIter

private theorem splitIdx_eval_eq (a b wT : ℕ) :
    miniBinEval .add a (miniBinEval .eq (miniBinEval .lt b wT) 0) =
      if b < wT then a else a + 1 := by
  dsimp only [miniBinEval]; by_cases h : b < wT <;> simp [h]

private theorem cb_ret_pre {sLen s0Len maxM D lim iterM m11 bud : ℕ}
    (hs : sLen ≤ s0Len + (120 + lim * iterM + 30))
    (hbud : s0Len + bud ≤ maxM) (hdef : bud = (D + 2) * iterM + 250)
    (hm1 : lim * iterM ≤ (D + 2) * iterM) (hm11 : m11 ≤ 20) :
    sLen + m11 + 12 ≤ maxM := by omega

private theorem cb_ret_post {sLen s0Len D lim iterM m11 : ℕ}
    (hs : sLen ≤ s0Len + (120 + lim * iterM + 30) + m11 + 4)
    (hm1 : lim * iterM ≤ (D + 2) * iterM) (hm11 : m11 ≤ 20) :
    sLen ≤ s0Len + ((D + 2) * iterM + 250) := by omega

private theorem checkBStar_postEq (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    {orig s0 : MiniState} {cfgPtr yPtr pOff : ℕ} {bp : BStarParams}
    {storedTbl tbl1 : Array (Array Bool)}
    (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hmem0 : BStarMemOk cfg orig.mem cfgPtr yPtr bp storedTbl)
    (hm1S : BStarMemOk cfg s0.mem cfgPtr yPtr bp tbl1) (hval1 : bp.Valid cfg)
    (v : ℕ) (hv : v = if (List.range (bp.D + 1)).all
        (checkBStarStepSpec cfg dataBits witBits bp
          (fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)) storedTbl pOff)
        then 1 else 0) :
    v = if checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH bp.Q
        bp.jBlk bp.tPos (decide (bp.cBit = 1)) (fun pos => dataBits (bp.rp0 + pos.1))
        (bstarArrExt dataBits bp) tbl1 (fun r => decide (s0.mem.getD (yPtr + r.1) 0 = 1))
        (fun i => if pOff + i < cfg.wLen then witBits (pOff + i) else false)
        then 1 else 0 := by
  have hmemS0 : BStarMemOk cfg s0.mem cfgPtr yPtr bp storedTbl :=
    bstarMemOk_frameFalse hfr0 hmem0
  let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
  have hvalCopy := hval1
  rcases hval1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwH, _, _, _, _, _, _⟩
  rw [hv]
  apply ite_bool_congr
  rw [checkBStarWitness_eq_all cfg dataBits witBits bp hvalCopy
    (fun j => decide (s0.mem.getD (yPtr + j) 0 = 1)) tbl1 pOff]
  rw [list_range_all_eq_finRange, list_range_all_eq_finRange]
  congr 1; funext blkFin
  have hy0S : ∀ j, j < bp.a → decide (s0.mem.getD (yPtr + j) 0 = 1) = yQ j := fun j hj => by
    have hg := memFrame_false_range_getD hfr0 (fun u hu =>
      ⟨(hmem0.2.2.2.2.2.1 u hu).1, (hmem0.2.2.2.2.2.1 u hu).2.1⟩) j hj
    dsimp only [yQ]; rw [hg.2.2]
  change checkBStarStepSpec cfg dataBits witBits bp yQ storedTbl pOff blkFin.1 = _
  rw [checkBStarStepSpec_congr cfg dataBits witBits bp hy0S tbl1 pOff blkFin.1]
  dsimp only [checkBStarStepSpec]
  by_cases hsp : blkFin.1 < (if bp.tPos < bp.wT then bp.jBlk else bp.jBlk + 1)
  · by_cases hd : blkFin.1 < bp.D
    · simp only [hsp, hd, ↓reduceIte]
      dsimp only [bstarHashRowSpec]
      have hce := hybridLblSpec_eq_of_memOk hmemS0 hm1S hvalCopy dataBits yQ blkFin.2
        (pos := bp.wT + 2 * bp.m) (by omega)
      have hcg : readLblElemPref
          (fun bit => hybridLblSpec dataBits bp yQ storedTbl blkFin.1 (bp.wT + bit)) bp.m =
          readLblElemPref
            (fun bit => hybridLblSpec dataBits bp yQ tbl1 blkFin.1 (bp.wT + bit)) bp.m := by
        rw [readLblElemPref_eq_finRange, readLblElemPref_eq_finRange]
        congr 1; funext acc bit
        exact ite_bool_congr
          (hybridLblSpec_eq_of_memOk hmemS0 hm1S hvalCopy dataBits yQ blkFin.2
            (pos := bp.wT + bit.1) (by have := bit.2; omega))
      have hcb : readLblElemPref
          (fun bit => hybridLblSpec dataBits bp yQ storedTbl blkFin.1 (bp.wT + bp.m + bit)) bp.m =
          readLblElemPref
            (fun bit => hybridLblSpec dataBits bp yQ tbl1 blkFin.1 (bp.wT + bp.m + bit)) bp.m := by
        rw [readLblElemPref_eq_finRange, readLblElemPref_eq_finRange]
        congr 1; funext acc bit
        exact ite_bool_congr
          (hybridLblSpec_eq_of_memOk hmemS0 hm1S hvalCopy dataBits yQ blkFin.2
            (pos := bp.wT + bp.m + bit.1) (by have := bit.2; omega))
      rw [hce, hcg, hcb]
    · simp [hsp, hd]
  · simp only [hsp, ↓reduceIte]
    dsimp only [bstarCircuitCheckSpec]
    rw [list_range_all_eq_finRange, list_range_all_eq_finRange]
    congr 1; funext rowFin
    dsimp only [bstarCircuitRowSpec]
    have hce := hybridLblSpec_eq_of_memOk hmemS0 hm1S hvalCopy dataBits yQ blkFin.2
      (pos := rowFin.1) (by have := rowFin.2; omega)
    rw [hce]

theorem checkBStar_execOk {lib : List MiniInstr}
    {gfMulOff gfPowOff hlOff rleOff bcrOff bhcOff bccOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hBhc : MiniSubSpec (bstarHashCheckCode gfMulOff gfPowOff hlOff rleOff) lib bhcOff
      cfg dataBits witBits (BStarHashCheckPre cfg) (BStarHashCheckPost cfg dataBits witBits)
      (fun args => bhcMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
      (fun args => bhcTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)))
    (hBcc : MiniSubSpec (bstarCircuitCheckCode bcrOff) lib bccOff cfg dataBits witBits
      (BStarCircuitCheckPre cfg) (BStarCircuitCheckPost cfg dataBits witBits)
      (fun args => bccMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0))
      (fun args => bccTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (checkBStarCode bhcOff bccOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          CheckBStarPre cfg s.mem args ∧
          s.mem.length + cbMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
            (args.getD 5 0) (args.getD 6 0) (args.getD 7 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + cbMem (args.getD 2 0) (args.getD 3 0)
            (args.getD 4 0) (args.getD 5 0) (args.getD 6 0) (args.getD 7 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          CheckBStarPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => cbTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
          (args.getD 6 0) (args.getD 7 0)) := by
  let bodyMem : List ℕ → ℕ := fun args =>
    cbBodyMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
      (args.getD 6 0) (args.getD 7 0)
  let bodyTime : List ℕ → ℕ := fun args =>
    cbBodyTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
      (args.getD 6 0) (args.getD 7 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 9) (K := 13) bodyMem bodyTime
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := CheckBStarPre cfg) (PostMem := CheckBStarPost cfg dataBits witBits)
    (by decide) (fun _ _ ⟨_, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut args vs cs fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => ?_)
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨cfgPtr, yPtr, pOff, bp, storedTbl, rfl, hval, hmem0, hpD, hpH, htb⟩
  have hmemS0 : BStarMemOk cfg s0.mem cfgPtr yPtr bp storedTbl :=
    bstarMemOk_frameFalse hfr0 hmem0
  let yQ : ℕ → Bool := fun j => decide (orig.mem.getD (yPtr + j) 0 = 1)
  let blkFn : ℕ → Bool := checkBStarStepSpec cfg dataBits witBits bp yQ storedTbl pOff
  let splitIdx := if bp.tPos < bp.wT then bp.jBlk else bp.jBlk + 1
  let lim := bp.D + 1
  have hlim : lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
      (bp.D + 2) * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT :=
    Nat.mul_le_mul_right _ (by dsimp only [lim]; omega)
  have henv0 : (fun j : Fin 13 =>
      ([cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, bp.hIdx, bp.wT, pOff] : List ℕ).getD j.1 0) =
      cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hmmBud : s0.mem.length + cbBodyMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤ cfg.maxMem :=
    Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
  have hcbIterEq : cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT =
      max (bhcMem bp.m bp.a bp.logQ bp.D) (bccMem bp.D bp.hIdx bp.a bp.logQ bp.wT) + 210 := rfl
  have hvalCopy := hval
  rcases hval with ⟨hm1, hiq0, hiq1, hmW, hiqQ0, hiqQ1, haQ, h2W, h31W, hhW1, hhW2, hhaW, hDW,
    hadW, htblE, htblW, hwH, hQ, hjB, htP, hcB, hrpM, ha0M⟩
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hlimW : bp.D + 1 < 2 ^ cfg.W := by omega
  have hloadSafe : ∀ (i : ℕ) (hi : i < 18) (s : MiniState) (Δ : ℕ) env,
      FrameInv cfg Mut dataBits witBits fp 13 s0 env vs cs Δ s →
      env 0 = cfgPtr →
      (cbLoadSlot i).safe cfg witBits s.mem env ∧
      (cbLoadSlot i).eval cfg witBits s.mem env = bp.slot i := by
    intro i hi s Δ env hf he0
    have h0 := hmem0.2.2.2.2.1 i hi
    have hs0 := hmemS0.2.2.2.2.1 i hi
    have hnot : ¬ (fp ≤ cfgPtr + i ∧ cfgPtr + i < fp + 13) := by omega
    have hiW : i < 2 ^ cfg.W := lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by decide) cfg.hW5)
    have hcW : cfgPtr + i < 2 ^ cfg.W := by have := hmem0.1; omega
    have hsLen : cfgPtr + i < s.mem.length := lt_of_lt_of_le hs0.1 hf.2.1.1
    have hget : s.mem.getD (cfgPtr + i) 0 = bp.slot i := by
      rw [List.getD_eq_getElem?_getD, hf.2.1.2 (cfgPtr + i) hs0.1 hnot h0.2.1,
        ← List.getD_eq_getElem?_getD, hs0.2.2]
    refine ⟨⟨⟨Or.inl rfl, trivial, hiW,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hcW⟩,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hsLen,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact h0.2.1⟩, ?_⟩
    dsimp only [cbLoadSlot, MiniExpr.eval, miniBinEval]; rw [he0]; exact hget
  have hbstarMem : ∀ {s : MiniState} {Δ : ℕ} {env : Fin 13 → ℕ},
      FrameInv cfg Mut dataBits witBits fp 13 s0 env vs cs Δ s →
      BStarMemOk cfg s.mem cfgPtr yPtr bp storedTbl ∧
      (∀ j, j < bp.a → s.mem.getD (yPtr + j) 0 = orig.mem.getD (yPtr + j) 0) :=
    fun hf => bstarMemOk_frame_above (cut := fp) (by omega) (fun _ h => h.1) hfr0 hf.2.1 hmem0
  let S1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 13 s0
      (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx 0 0 0) vs cs 60 s
  let S2 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 13 s0
      (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 0 0) vs cs 90 s
  let S3 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 13 s0
      (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 0) vs cs 105 s
  let S4 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 13 s0
      (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 0) vs cs 120 s
  have hS1 : MiniStateOk lib (seqMini (cbSplitIdxExpr.compile 0) (setLocalProg 0 9))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 13 s0
        (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff 0 0 0 0) vs cs 0 s)
      S1 40 :=
    miniStateOk_mono (c' := 40) (fun _ h => h) (fun _ h => h)
      (by have : cbSplitIdxExpr.timeCost ≤ 35 := (by decide); omega)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 9) (e := cbSplitIdxExpr)
        (P := fun s => FrameInv cfg Mut dataBits witBits fp 13 s0
          (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff 0 0 0 0) vs cs 0 s)
        (Q := S1) (envOf := readEnv fp 13)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have ⟨hs10, hev10⟩ := hloadSafe 10 (by decide) s 0 _ hf rfl
          have ⟨hs11, hev11⟩ := hloadSafe 11 (by decide) s 0 _ hf rfl
          change (cbLoadSlot 10).eval cfg witBits s.mem _ = bp.jBlk at hev10
          change (cbLoadSlot 11).eval cfg witBits s.mem _ = bp.tPos at hev11
          have hsS : cbSplitIdxExpr.safe cfg witBits s.mem
              (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff 0 0 0 0) :=
            ⟨by simp [isMiniBinOp], hs10,
              ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], hs11, trivial, trivial⟩,
                Nat.two_pow_pos _, trivial⟩,
              by
                dsimp only [MiniBinSafe, MiniExpr.eval, cbEnv]
                change miniBinEval .add ((cbLoadSlot 10).eval cfg witBits s.mem _)
                  (miniBinEval .eq
                    (miniBinEval .lt ((cbLoadSlot 11).eval cfg witBits s.mem _) bp.wT) 0) <
                  2 ^ cfg.W
                rw [hev10, hev11, splitIdx_eval_eq]
                split_ifs <;> omega⟩
          have hmS : cbSplitIdxExpr.memCost ≤ 45 := by decide
          exact ⟨hf, hsS, by
            have := hf.2.2; have hmm := hmmBud; have := hlim
            dsimp only [cbBodyMem] at hmm
            omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          have hev10 := (hloadSafe 10 (by decide) s 0 _ hf rfl).2
          have hev11 := (hloadSafe 11 (by decide) s 0 _ hf rfl).2
          have hevS : cbSplitIdxExpr.eval cfg witBits s.mem
              (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff 0 0 0 0) =
              splitIdx := by
            dsimp only [cbSplitIdxExpr, MiniExpr.eval, cbEnv, splitIdx]
            rw [hev10, hev11, splitIdx_eval_eq]; rfl
          rw [hevS, (cbEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _).1] at hf'
          have hmS : cbSplitIdxExpr.memCost ≤ 45 := by decide
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS2 : MiniStateOk lib
      (seqMini ((MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 13).compile 0)
        (setLocalProg 0 10))
      cfg dataBits witBits S1 S2 20 :=
    miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
      (by have : (MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 13).timeCost ≤ 15 := by
            decide
          omega)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 10) (e := (MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 13))
        (P := S1) (Q := S2) (envOf := readEnv fp 13)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmA : (MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 13).memCost ≤ 20 := by
            decide
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, cbEnv]; exact hlimW⟩, by
            have := hf.2.2; have hmm := hmmBud; have := hlim
            dsimp only [cbBodyMem] at hmm
            omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (cbEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1] at hf'
          have hmA : (MiniExpr.bin .add (.var 5) (.const 1) : MiniExpr 13).memCost ≤ 20 := by
            decide
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS3 : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 13).compile 0) (setLocalProg 0 11))
      cfg dataBits witBits S2 S3 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 11) (e := (MiniExpr.const 1 : MiniExpr 13)) (P := S2) (Q := S3)
        (envOf := readEnv fp 13)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm1' : (MiniExpr.const 1 : MiniExpr 13).memCost = 2 := rfl
          exact ⟨hf, h1W, by
            have := hf.2.2; have hmm := hmmBud; have := hlim
            dsimp only [cbBodyMem] at hmm
            omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (cbEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1] at hf'
          have hm1' : (MiniExpr.const 1 : MiniExpr 13).memCost = 2 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS4 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 13).compile 0) (setLocalProg 0 12))
      cfg dataBits witBits S3 S4 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (i := 12) (e := (MiniExpr.const 0 : MiniExpr 13)) (P := S3) (Q := S4)
        (envOf := readEnv fp 13)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm0' : (MiniExpr.const 0 : MiniExpr 13).memCost = 2 := rfl
          exact ⟨hf, Nat.two_pow_pos _, by
            have := hf.2.2; have hmm := hmmBud; have := hlim
            dsimp only [cbBodyMem] at hmm
            omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            (cbEnv_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.2] at hf'
          have hm0' : (MiniExpr.const 0 : MiniExpr 13).memCost = 2 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  let Inv : MiniState → Prop := fun s =>
    ∃ ok blk, blk ≤ lim ∧ ok < 2 ∧ (ok = 1 ↔ (List.range blk).all blkFn = true) ∧
      FrameInv cfg Mut dataBits witBits fp 13 s0
        (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim ok blk)
        vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT) s
  let BodyPreAt : ℕ → MiniState → Prop := fun blk s =>
    (List.range blk).all blkFn = true ∧
      FrameInv cfg Mut dataBits witBits fp 13 s0
        (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 1 blk)
        vs cs (120 + blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 30) s
  let BodyPre : MiniState → Prop := fun s => ∃ blk, blk < lim ∧ BodyPreAt blk s
  let PostLoop : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 13 s0
      (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim
        (if (List.range lim).all blkFn then 1 else 0) lim) vs cs
      (120 + lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 30) s ∨
    ∃ blk, blk ≤ lim ∧ (List.range lim).all blkFn = false ∧
      FrameInv cfg Mut dataBits witBits fp 13 s0
        (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim 0 blk)
        vs cs (120 + lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 30) s
  let Var : MiniState → ℕ := fun s =>
    if readEnv fp 13 s 11 = 0 then 0 else lim - readEnv fp 13 s 12
  let condE : MiniExpr 13 := .bin .band (.var 11) (.bin .lt (.var 12) (.var 10))
  let argsBhc : List (MiniExpr 13) :=
    [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 8, .var 12]
  let argsBcc : List (MiniExpr 13) :=
    [.var 0, .var 1, .var 5, .var 6, .var 3, .var 4, .var 7, .var 8, .var 12]
  let callBhc := seqMini (compileArgs 0 argsBhc) (seqMini [⟨.call, bhcOff⟩] (setLocalProg 0 11))
  let setZero := seqMini ((MiniExpr.const 0 : MiniExpr 13).compile 0) (setLocalProg 0 11)
  let ifBlkLtD := seqMini ((MiniExpr.bin .lt (.var 12) (.var 5) : MiniExpr 13).compile 0)
    (ifJzMini setZero callBhc)
  let callBcc := seqMini (compileArgs 0 argsBcc) (seqMini [⟨.call, bccOff⟩] (setLocalProg 0 11))
  let ifSplit := seqMini ((MiniExpr.bin .lt (.var 12) (.var 9) : MiniExpr 13).compile 0)
    (ifJzMini callBcc ifBlkLtD)
  let incBlk := seqMini ((MiniExpr.bin .add (.var 12) (.const 1) : MiniExpr 13).compile 0)
    (setLocalProg 0 12)
  let NextAt : ℕ → MiniState → Prop := fun blk s =>
    ∃ ok', ok' < 2 ∧ (ok' = 1 ↔ (List.range (blk + 1)).all blkFn = true) ∧
      FrameInv cfg Mut dataBits witBits fp 13 s0
        (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim ok' (blk + 1))
        vs cs (120 + (blk + 1) * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT) s
  have hIter : ∀ blk, blk < lim →
      MiniStateOk lib (seqMini ifSplit incBlk) cfg dataBits witBits (BodyPreAt blk) (NextAt blk)
        (cbIterTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT) :=
    checkBStar_iterOk hBhc hBcc hvalCopy hmem0 hpD hpH htb hfr0 hmmBud hbstarMem
  have hW : MiniExecBlockOk lib (whileMini (condE.compile 0) (seqMini ifSplit incBlk))
      cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) *
        (condE.timeCost + cbIterTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 2)) :=
    miniStateOk_whileExpr (lib := lib) (Inv := Inv) (BodyPre := BodyPre) (Post := PostLoop)
      (Var := Var) (envOf := readEnv fp 13) (condE := condE)
      (BBodyMax := cbIterTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT) (vs := vs) (cs := cs)
      (fun s ⟨ok, blk, hbl, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : condE.memCost ≤ 30 := by decide
        have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 45 ≤
            lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 45 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hbl) _
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial,
          ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, trivial⟩, by
          have := hf.2.2; have hmm := hmmBud; have := hlim
          dsimp only [cbBodyMem] at hmm ⊢
          omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW ⟨blk, hbl, hall, hf⟩ hcontW => by
        have hvar0 : Var msW = lim - blk := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter blk hbl hextW hcW hrelW hlenW hpcW ⟨hall, hf⟩
          fun s1 hpc1 ⟨ok', hok', hiff', hf1⟩ => by
            have he12 : Var s1 = if ok' = 0 then 0 else lim - (blk + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            have hdec : Var s1 < Var msW := by
              rw [he12, hvar0]; split_ifs <;> omega
            exact hcontW s1 hpc1 ⟨⟨ok', blk + 1, hbl, hok', hiff', hf1⟩, hdec⟩)
      (fun s s1 ⟨ok, blk, hbl, hok, hiff, hf⟩ hfr hml hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hmc : condE.memCost ≤ 30 := by decide
        have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
            lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT :=
          Nat.mul_le_mul_right _ hbl
        have hf1' : FrameInv cfg Mut dataBits witBits fp 13 s0
            (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff splitIdx lim ok blk)
            vs cs (120 + lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 30) s1 :=
          ⟨hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩
        rcases (by omega : ok = 0 ∨ ok = 1) with rfl | rfl
        · have hallF : (List.range blk).all blkFn = false := by
            cases ha : (List.range blk).all blkFn <;> [rfl; (exfalso; have := hiff.mpr ha; omega)]
          exact Or.inr ⟨blk, hbl, list_range_all_false_mono hbl hallF, hf1'⟩
        · have hge : lim ≤ blk := by
            dsimp only [condE, MiniExpr.eval, miniBinEval, cbEnv] at hcz
            by_contra hn; have hlt : blk < lim := (by omega); simp [hlt] at hcz
          have hbeq : blk = lim := by omega
          subst hbeq
          have hallT : (List.range lim).all blkFn = true := hiff.mp rfl
          dsimp only [PostLoop]; rw [hallT]
          exact Or.inl hf1')
      (fun s s1 ⟨ok, blk, hbl, hok, hiff, hf⟩ hfr hml hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hok1 : ok = 1 ∧ blk < lim := by
          dsimp only [condE, MiniExpr.eval, miniBinEval, cbEnv] at hcnz
          rcases (by omega : ok = 0 ∨ ok = 1) with rfl | rfl
          · simp at hcnz
          · by_cases hlt : blk < lim
            · exact ⟨rfl, hlt⟩
            · simp [hlt] at hcnz
        rcases hok1 with ⟨rfl, hlt⟩
        have hmc : condE.memCost ≤ 30 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨blk, hlt, hiff.mp rfl, hfs, memFrame_false_to_frameMut hf.2.1 hfr, by
          have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨_, blk, hbl, _, _, hf⟩ => by
        have hm1 : blk * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
            lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT :=
          Nat.mul_le_mul_right _ hbl
        exact ⟨hf.1.1.hLen, by
          have := hf.2.2; have hmm := hmmBud; have := hlim
          dsimp only [cbBodyMem] at hmm ⊢
          omega⟩)
      (fun _ p ⟨blk, hbl, hall, hf⟩ => ⟨blk, hbl, hall, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨ok, blk, hbl, hok, hiff, hf⟩ => ⟨ok, blk, hbl, hok, hiff, frameInv_with_pc p hf⟩)
      (fun _ p hpost => by
        rcases hpost with hf | ⟨blk, hbl, hallF, hf⟩
        · exact Or.inl (frameInv_with_pc p hf)
        · exact Or.inr ⟨blk, hbl, hallF, frameInv_with_pc p hf⟩)
      (fun s ⟨blk, hlt, _, hf⟩ => by
        have hvar : Var s = lim - blk := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        rw [hvar]; exact Nat.sub_pos_of_lt hlt)
  have hWhile : MiniStateOk lib (whileMini (condE.compile 0) (seqMini ifSplit incBlk))
      cfg dataBits witBits S4 PostLoop
      ((bp.D + 2) * (cbIterTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 20)) :=
    miniExecBlockOk_mono (Pre' := S4) (Post' := fun _ s' => PostLoop s')
      (Cost' := fun _ =>
        (bp.D + 2) * (cbIterTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 20))
      (fun s hf => ⟨1, 0, Nat.zero_le _, by decide,
        by rw [List.range_zero, List.all_nil]; decide, by simpa [Nat.zero_mul] using hf⟩)
      (fun _ _ _ h => h)
      (fun s hf => by
        have hvar : Var s = bp.D + 1 := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        have hct : condE.timeCost ≤ 18 := by dsimp only [condE, MiniExpr.timeCost]; omega
        rw [hvar]
        exact Nat.mul_le_mul (by omega) (by omega))
      hW
  let PostAll : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 13) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + cbBodyMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ∧
      CheckBStarPost cfg dataBits witBits orig.mem
        [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, bp.hIdx, bp.wT, pOff] s'.mem res
  have hRetRaw : MiniStateOk lib
      (seqMini ((MiniExpr.var 11 : MiniExpr 13).compile 0) freeFrameProg)
      cfg dataBits witBits PostLoop
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 13) s0 s' ∧
        s'.mem.length ≤ s0.mem.length +
          (120 + lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 30) +
          (MiniExpr.var 11 : MiniExpr 13).memCost + 4 ∧
        CheckBStarPost cfg dataBits witBits s0.mem
          [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, bp.hIdx, bp.wT, pOff] s'.mem res)
      ((MiniExpr.var 11 : MiniExpr 13).timeCost + 2) :=
    let envOf : MiniState → Fin 13 → ℕ := readEnv fp 13
    miniStateOk_returnExpr (K := 13) (envOf := envOf)
      (Δ := 120 + lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 30)
      (PostMem := CheckBStarPost cfg dataBits witBits)
      (args := [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, bp.hIdx, bp.wT, pOff])
      hBound
      (fun s hpost => by
        have hm11 : (MiniExpr.var 11 : MiniExpr 13).memCost ≤ 20 := by decide
        have hm1 : lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
            (bp.D + 2) * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT :=
          Nat.mul_le_mul_right _ (by dsimp only [lim]; omega)
        rcases hpost with hf | ⟨_, _, _, hf⟩ <;>
        · dsimp only [envOf]; rw [miniFrameOk_readEnv_eq hf.1]
          exact ⟨hf, trivial, cb_ret_pre hf.2.2 hmmBud rfl hm1 hm11⟩)
      (fun s s' hpost _ _ => by
        have hev : (MiniExpr.var 11 : MiniExpr 13).eval cfg witBits s.mem (envOf s) =
            if (List.range lim).all blkFn then 1 else 0 := by
          rcases hpost with hf | ⟨_, _, hallF, hf⟩
          · dsimp only [envOf]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
          · dsimp only [envOf]; rw [miniFrameOk_readEnv_eq hf.1]
            simp only [MiniExpr.eval, cbEnv, hallF]; rfl
        rw [hev]
        refine ⟨cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, bp.hIdx, bp.wT, pOff, _, rfl, rfl,
          by split_ifs <;> decide,
          fun bp1 tbl1 hm1 ha1 hl1 hD1 hh1 hw1 hval1 hm1S _ _ _ => ?_⟩
        obtain rfl := bstarParams_eq_of_memOk hmemS0 hm1S
        exact checkBStar_postEq cfg dataBits witBits hfr0 hmem0 hm1S hval1 _ rfl)
  have hRet : MiniStateOk lib
      (seqMini ((MiniExpr.var 11 : MiniExpr 13).compile 0) freeFrameProg)
      cfg dataBits witBits PostLoop PostAll 20 :=
    miniStateOk_mono (c' := 20) (fun _ h => h)
      (fun _ ⟨res, hm, hf, hml, hp⟩ => ⟨res, hm, hf, by
        have hm11 : (MiniExpr.var 11 : MiniExpr 13).memCost ≤ 20 := by decide
        have hm1 : lim * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT ≤
            (bp.D + 2) * cbIterMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT :=
          Nat.mul_le_mul_right _ (by dsimp only [lim]; omega)
        exact cb_ret_post hml hm1 hm11, checkBStarPost_frame hfr0 hp⟩)
      (by have : (MiniExpr.var 11 : MiniExpr 13).timeCost ≤ 12 := (by decide); omega) hRetRaw
  have hBody : MiniStateOk lib (checkBStarBody bhcOff bccOff) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 13 s0
        (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff 0 0 0 0) vs cs 0 s)
      PostAll
      (bodyTime [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, bp.hIdx, bp.wT, pOff]) :=
    have hRaw : MiniStateOk lib (checkBStarBody bhcOff bccOff) cfg dataBits witBits
        (fun s => FrameInv cfg Mut dataBits witBits fp 13 s0
          (cbEnv cfgPtr yPtr bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT pOff 0 0 0 0) vs cs 0 s)
        PostAll
        (40 + (20 + (10 + (10 +
          ((bp.D + 2) * (cbIterTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 20) + 20))))) :=
      miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hS3
        (miniStateOk_seq hS4 (miniStateOk_seq hWhile hRet))))
    miniStateOk_mono
      (c' := bodyTime [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, bp.hIdx, bp.wT, pOff])
      (fun _ h => h) (fun _ h => h)
      (by
        dsimp only [bodyTime, cbBodyTime, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
        omega)
      hRaw
  exact hBody hext hc hrel hlenC hpc hf0 fun ms' hpc' hpost => hcont ms' hpc' hpost

theorem checkBStar_spec {lib : List MiniInstr}
    {gfMulOff gfPowOff hlOff rleOff bcrOff bhcOff bccOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hBhc : MiniSubSpec (bstarHashCheckCode gfMulOff gfPowOff hlOff rleOff) lib bhcOff
      cfg dataBits witBits (BStarHashCheckPre cfg) (BStarHashCheckPost cfg dataBits witBits)
      (fun args => bhcMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
      (fun args => bhcTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)))
    (hBcc : MiniSubSpec (bstarCircuitCheckCode bcrOff) lib bccOff cfg dataBits witBits
      (BStarCircuitCheckPre cfg) (BStarCircuitCheckPost cfg dataBits witBits)
      (fun args => bccMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0))
      (fun args => bccTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0)))
    (entryOff : ℕ)
    (hLen : entryOff + (checkBStarCode bhcOff bccOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (checkBStarCode bhcOff bccOff ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniSubSpec (checkBStarCode bhcOff bccOff) lib entryOff cfg dataBits witBits
      (CheckBStarPre cfg) (CheckBStarPost cfg dataBits witBits)
      (fun args => cbMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0) (args.getD 7 0))
      (fun args => cbTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0) (args.getD 7 0)) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (checkBStar_execOk hBhc hBcc)

end CheckBStar

/-! ### `BStarOffsets`, `BStarSpecs`, and `bstarLib` -/

section BStarLib

/-- Entry offsets of the 6 `checkBStarWitness` subroutines. -/
structure BStarOffsets where
  offHybridLbl : ℕ
  offReadLblElem : ℕ
  offBStarHashCheck : ℕ
  offBStarCircuitRow : ℕ
  offBStarCircuitCheck : ℕ
  offCheckBStar : ℕ

/-- Bundled `MiniSubSpec` proofs for all 6 subroutines in `CheckBStarSubroutines`. -/
structure BStarSpecs (lib : List MiniInstr) (fOffs : FieldOffsets) (mOffs : CmnOffsets)
    (bOffs : BStarOffsets) (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) : Prop where
  specHybridLbl : MiniSubSpec (hybridLblCode mOffs.offFindCommonRowsPattern) lib
      bOffs.offHybridLbl cfg dataBits witBits
    (HybridLblPre cfg) (HybridLblPost cfg dataBits)
    (fun args => hlMem (args.getD 2 0) (args.getD 3 0))
    (fun args => hlTime (args.getD 2 0) (args.getD 3 0))
  specReadLblElem : MiniSubSpec (readLblElemCode bOffs.offHybridLbl) lib
      bOffs.offReadLblElem cfg dataBits witBits
    (ReadLblElemPre cfg) (ReadLblElemPost cfg dataBits)
    (fun args => rleMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))
    (fun args => rleTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0))
  specBStarHashCheck : MiniSubSpec
      (bstarHashCheckCode fOffs.offGfMul fOffs.offGfPowLoop bOffs.offHybridLbl
        bOffs.offReadLblElem)
      lib bOffs.offBStarHashCheck cfg dataBits witBits
    (BStarHashCheckPre cfg) (BStarHashCheckPost cfg dataBits witBits)
    (fun args => bhcMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
    (fun args => bhcTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
  specBStarCircuitRow : MiniSubSpec
      (bstarCircuitRowCode fOffs.offEvalDeg30 fOffs.offEvalB2FlatWit bOffs.offHybridLbl)
      lib bOffs.offBStarCircuitRow cfg dataBits witBits
    (BStarCircuitRowPre cfg) (BStarCircuitRowPost cfg dataBits witBits)
    (fun args => bcrMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
    (fun args => bcrTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0))
  specBStarCircuitCheck : MiniSubSpec
      (bstarCircuitCheckCode bOffs.offBStarCircuitRow) lib bOffs.offBStarCircuitCheck
      cfg dataBits witBits
    (BStarCircuitCheckPre cfg) (BStarCircuitCheckPost cfg dataBits witBits)
    (fun args => bccMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
      (args.getD 6 0))
    (fun args => bccTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
      (args.getD 6 0))
  specCheckBStar : MiniSubSpec
      (checkBStarCode bOffs.offBStarHashCheck bOffs.offBStarCircuitCheck)
      lib bOffs.offCheckBStar cfg dataBits witBits
    (CheckBStarPre cfg) (CheckBStarPost cfg dataBits witBits)
    (fun args => cbMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
      (args.getD 6 0) (args.getD 7 0))
    (fun args => cbTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
      (args.getD 6 0) (args.getD 7 0))

theorem bstarSpecs_mono_lib {lib1 lib2 : List MiniInstr} {fOffs : FieldOffsets}
    {mOffs : CmnOffsets} {bOffs : BStarOffsets} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hext : CodeExtends lib1 lib2)
    (h : BStarSpecs lib1 fOffs mOffs bOffs cfg dataBits witBits) :
    BStarSpecs lib2 fOffs mOffs bOffs cfg dataBits witBits :=
  ⟨miniSubSpec_mono_lib hext h.specHybridLbl,
   miniSubSpec_mono_lib hext h.specReadLblElem,
   miniSubSpec_mono_lib hext h.specBStarHashCheck,
   miniSubSpec_mono_lib hext h.specBStarCircuitRow,
   miniSubSpec_mono_lib hext h.specBStarCircuitCheck,
   miniSubSpec_mono_lib hext h.specCheckBStar⟩

def bstarLib1 : List MiniInstr :=
  appendSubLib cmnLib (hybridLblCode cmnOffs.offFindCommonRowsPattern)

def bstarLib2 : List MiniInstr :=
  appendSubLib bstarLib1 (readLblElemCode cmnLib.length)

def bstarLib3 : List MiniInstr :=
  appendSubLib bstarLib2
    (bstarHashCheckCode fieldOffs.offGfMul fieldOffs.offGfPowLoop cmnLib.length bstarLib1.length)

def bstarLib4 : List MiniInstr :=
  appendSubLib bstarLib3
    (bstarCircuitRowCode fieldOffs.offEvalDeg30 fieldOffs.offEvalB2FlatWit cmnLib.length)

def bstarLib5 : List MiniInstr :=
  appendSubLib bstarLib4 (bstarCircuitCheckCode bstarLib3.length)

def bstarLib : List MiniInstr :=
  appendSubLib bstarLib5 (checkBStarCode bstarLib2.length bstarLib4.length)

def bstarOffs : BStarOffsets where
  offHybridLbl := cmnLib.length
  offReadLblElem := bstarLib1.length
  offBStarHashCheck := bstarLib2.length
  offBStarCircuitRow := bstarLib3.length
  offBStarCircuitCheck := bstarLib4.length
  offCheckBStar := bstarLib5.length

theorem codeExtends_cmnLib_bstarLib : CodeExtends cmnLib bstarLib := by
  have he1 : CodeExtends cmnLib bstarLib1 := codeExtends_appendSubLib _ _
  have he2 : CodeExtends bstarLib1 bstarLib2 := codeExtends_appendSubLib _ _
  have he3 : CodeExtends bstarLib2 bstarLib3 := codeExtends_appendSubLib _ _
  have he4 : CodeExtends bstarLib3 bstarLib4 := codeExtends_appendSubLib _ _
  have he5 : CodeExtends bstarLib4 bstarLib5 := codeExtends_appendSubLib _ _
  have he6 : CodeExtends bstarLib5 bstarLib := codeExtends_appendSubLib _ _
  exact codeExtends_trans he1 (codeExtends_trans he2 (codeExtends_trans he3
    (codeExtends_trans he4 (codeExtends_trans he5 he6))))

theorem bstarSpecs_bstarLib (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) :
    BStarSpecs bstarLib fieldOffs cmnOffs bstarOffs cfg dataBits witBits := by
  have he01 : CodeExtends cmnLib bstarLib1 := codeExtends_appendSubLib _ _
  have he12 : CodeExtends bstarLib1 bstarLib2 := codeExtends_appendSubLib _ _
  have he23 : CodeExtends bstarLib2 bstarLib3 := codeExtends_appendSubLib _ _
  have he34 : CodeExtends bstarLib3 bstarLib4 := codeExtends_appendSubLib _ _
  have he45 : CodeExtends bstarLib4 bstarLib5 := codeExtends_appendSubLib _ _
  have he56 : CodeExtends bstarLib5 bstarLib := codeExtends_appendSubLib _ _
  have he46 : CodeExtends bstarLib4 bstarLib := codeExtends_trans he45 he56
  have he36 : CodeExtends bstarLib3 bstarLib := codeExtends_trans he34 he46
  have he26 : CodeExtends bstarLib2 bstarLib := codeExtends_trans he23 he36
  have he16 : CodeExtends bstarLib1 bstarLib := codeExtends_trans he12 he26
  have he35 : CodeExtends bstarLib3 bstarLib5 := codeExtends_trans he34 he45
  have he24 : CodeExtends bstarLib2 bstarLib4 := codeExtends_trans he23 he34
  have he14 : CodeExtends bstarLib1 bstarLib4 := codeExtends_trans he12 he24
  have he13 : CodeExtends bstarLib1 bstarLib3 := codeExtends_trans he12 he23
  have he04 : CodeExtends cmnLib bstarLib4 := codeExtends_trans he01 he14
  have he03 : CodeExtends cmnLib bstarLib3 := codeExtends_trans he01 he13
  have hF0 := fieldSpecs_mono_lib codeExtends_fieldLib_cmnLib
    (fieldSpecs_fieldLib cfg dataBits witBits)
  have hF3 := fieldSpecs_mono_lib he03 hF0
  have hF4 := fieldSpecs_mono_lib he04 hF0
  have hC0 := cmnSpecs_cmnLib cfg dataBits witBits
  let hlPre := HybridLblPre cfg
  let hlPost := HybridLblPost cfg dataBits
  let hlMemFn : List ℕ → ℕ := fun args => hlMem (args.getD 2 0) (args.getD 3 0)
  let hlTimeFn : List ℕ → ℕ := fun args => hlTime (args.getD 2 0) (args.getD 3 0)
  have sHl1 : MiniSubSpec (hybridLblCode cmnOffs.offFindCommonRowsPattern) bstarLib1
      cmnLib.length cfg dataBits witBits hlPre hlPost hlMemFn hlTimeFn :=
    miniSubSpec_appendSubLib (lib := cmnLib)
      (sub := hybridLblCode cmnOffs.offFindCommonRowsPattern)
      hlPre hlPost hlMemFn hlTimeFn
      (hybridLbl_execOk (miniSubSpec_mono_lib he01 hC0.specFindCommonRowsPattern))
  have sHl := miniSubSpec_mono_lib he16 sHl1
  let rlePre := ReadLblElemPre cfg
  let rlePost := ReadLblElemPost cfg dataBits
  let rleMemFn : List ℕ → ℕ := fun args => rleMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
  let rleTimeFn : List ℕ → ℕ := fun args => rleTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
  have sRle2 : MiniSubSpec (readLblElemCode cmnLib.length) bstarLib2
      bstarLib1.length cfg dataBits witBits rlePre rlePost rleMemFn rleTimeFn :=
    miniSubSpec_appendSubLib (lib := bstarLib1) (sub := readLblElemCode cmnLib.length)
      rlePre rlePost rleMemFn rleTimeFn (readLblElem_execOk (miniSubSpec_mono_lib he12 sHl1))
  have sRle := miniSubSpec_mono_lib he26 sRle2
  let bhcPre := BStarHashCheckPre cfg
  let bhcPost := BStarHashCheckPost cfg dataBits witBits
  let bhcMemFn : List ℕ → ℕ := fun args =>
    bhcMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
  let bhcTimeFn : List ℕ → ℕ := fun args =>
    bhcTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
  have sBhc3 : MiniSubSpec
      (bstarHashCheckCode fieldOffs.offGfMul fieldOffs.offGfPowLoop cmnLib.length bstarLib1.length)
      bstarLib3 bstarLib2.length cfg dataBits witBits bhcPre bhcPost bhcMemFn bhcTimeFn :=
    miniSubSpec_appendSubLib (lib := bstarLib2)
      (sub := bstarHashCheckCode fieldOffs.offGfMul fieldOffs.offGfPowLoop cmnLib.length
        bstarLib1.length)
      bhcPre bhcPost bhcMemFn bhcTimeFn
      (bstarHashCheck_execOk hF3.specGfMul hF3.specGfPowLoop
        (miniSubSpec_mono_lib he13 sHl1) (miniSubSpec_mono_lib he23 sRle2))
  have sBhc := miniSubSpec_mono_lib he36 sBhc3
  let bcrPre := BStarCircuitRowPre cfg
  let bcrPost := BStarCircuitRowPost cfg dataBits witBits
  let bcrMemFn : List ℕ → ℕ := fun args =>
    bcrMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
  let bcrTimeFn : List ℕ → ℕ := fun args =>
    bcrTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
  have sBcr4 : MiniSubSpec
      (bstarCircuitRowCode fieldOffs.offEvalDeg30 fieldOffs.offEvalB2FlatWit cmnLib.length)
      bstarLib4 bstarLib3.length cfg dataBits witBits bcrPre bcrPost bcrMemFn bcrTimeFn :=
    miniSubSpec_appendSubLib (lib := bstarLib3)
      (sub := bstarCircuitRowCode fieldOffs.offEvalDeg30 fieldOffs.offEvalB2FlatWit cmnLib.length)
      bcrPre bcrPost bcrMemFn bcrTimeFn
      (bstarCircuitRow_execOk hF4.specEvalDeg30 hF4.specEvalB2FlatWit
        (miniSubSpec_mono_lib he14 sHl1))
  have sBcr := miniSubSpec_mono_lib he46 sBcr4
  let bccPre := BStarCircuitCheckPre cfg
  let bccPost := BStarCircuitCheckPost cfg dataBits witBits
  let bccMemFn : List ℕ → ℕ := fun args =>
    bccMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 6 0)
  let bccTimeFn : List ℕ → ℕ := fun args =>
    bccTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 6 0)
  have sBcc5 : MiniSubSpec (bstarCircuitCheckCode bstarLib3.length) bstarLib5 bstarLib4.length
      cfg dataBits witBits bccPre bccPost bccMemFn bccTimeFn :=
    miniSubSpec_appendSubLib (lib := bstarLib4) (sub := bstarCircuitCheckCode bstarLib3.length)
      bccPre bccPost bccMemFn bccTimeFn (bstarCircuitCheck_execOk (miniSubSpec_mono_lib he45 sBcr4))
  have sBcc := miniSubSpec_mono_lib he56 sBcc5
  let cbPre := CheckBStarPre cfg
  let cbPost := CheckBStarPost cfg dataBits witBits
  let cbMemFn : List ℕ → ℕ := fun args =>
    cbMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 6 0)
      (args.getD 7 0)
  let cbTimeFn : List ℕ → ℕ := fun args =>
    cbTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 6 0)
      (args.getD 7 0)
  have sCb : MiniSubSpec (checkBStarCode bstarLib2.length bstarLib4.length) bstarLib
      bstarLib5.length cfg dataBits witBits cbPre cbPost cbMemFn cbTimeFn :=
    miniSubSpec_appendSubLib (lib := bstarLib5)
      (sub := checkBStarCode bstarLib2.length bstarLib4.length)
      cbPre cbPost cbMemFn cbTimeFn
      (checkBStar_execOk (miniSubSpec_mono_lib he36 sBhc3) (miniSubSpec_mono_lib he56 sBcc5))
  exact ⟨sHl, sRle, sBhc, sBcr, sBcc, sCb⟩

end BStarLib

end Superlinear.ComputationBridge.CheckBStarSubroutines

