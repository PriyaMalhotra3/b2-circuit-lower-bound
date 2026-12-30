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

public import Superlinear.ComputationBridge.CheckBStarSubroutines

/-!
# `checkT3MajorityCert` `MiniCEK` Subroutines

Provides verified `MiniSubSpec` implementations for `t3CheckSlot`, `t3ScoreRow`, `t3Trial`,
and `checkT3Majority` matching `UniversalNPAndDiag.checkT3MajorityCert`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.CheckT3Subroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines

section T3Model

/-- Read-only heap part of `BStarMemOk` independent of any temporary `yPtr` query buffer. -/
def BStarBaseMemOk (cfg : MiniCfg) (mem : List ℕ) (cfgPtr : ℕ) (bp : BStarParams)
    (storedTbl : Array (Array Bool)) : Prop :=
  cfgPtr + 18 < 2 ^ cfg.W ∧
  bp.tblOffPtr + bp.tblEntries < 2 ^ cfg.W ∧
  bp.tblLenPtr + bp.tblEntries < 2 ^ cfg.W ∧
  (∀ i, i < 18 → cfgPtr + i < mem.length ∧ cfgPtr + i ≠ cfg.M ∧
    mem.getD (cfgPtr + i) 0 = bp.slot i) ∧
  (∀ e, e < bp.tblEntries →
    bp.tblOffPtr + e < mem.length ∧ bp.tblOffPtr + e ≠ cfg.M ∧
    bp.tblLenPtr + e < mem.length ∧ bp.tblLenPtr + e ≠ cfg.M ∧
    mem.getD (bp.tblLenPtr + e) 0 = (storedTbl.getD e #[]).size ∧
    mem.getD (bp.tblOffPtr + e) 0 + (storedTbl.getD e #[]).size < 2 ^ cfg.W) ∧
  (∀ e, e < bp.tblEntries → ∀ pat, pat < (storedTbl.getD e #[]).size →
    let off := mem.getD (bp.tblOffPtr + e) 0
    off + pat < mem.length ∧ off + pat ≠ cfg.M ∧
    mem.getD (off + pat) 0 = if (storedTbl.getD e #[]).getD pat false then 1 else 0)

theorem bstarMemOk_of_base {cfg : MiniCfg} {mem : List ℕ} {cfgPtr yPtr : ℕ}
    {bp : BStarParams} {storedTbl : Array (Array Bool)}
    (hbase : BStarBaseMemOk cfg mem cfgPtr bp storedTbl)
    (hyW : yPtr + bp.a < 2 ^ cfg.W)
    (hy : ∀ j, j < bp.a → yPtr + j < mem.length ∧ yPtr + j ≠ cfg.M ∧ mem.getD (yPtr + j) 0 < 2) :
    BStarMemOk cfg mem cfgPtr yPtr bp storedTbl :=
  ⟨hbase.1, hyW, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hy, hbase.2.2.2.2.1, hbase.2.2.2.2.2⟩

theorem bstarBaseMemOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {cfgPtr : ℕ} {bp : BStarParams} {storedTbl : Array (Array Bool)}
    (hfr : MemFrame cfg.M Mut s1 s2)
    (hdisj : ∀ x, x < s1.mem.length → ¬ Mut x)
    (hm : BStarBaseMemOk cfg s1.mem cfgPtr bp storedTbl) :
    BStarBaseMemOk cfg s2.mem cfgPtr bp storedTbl := by
  rcases hm with ⟨hcW, htoW, htlW, hcfg, htbl, hpat⟩
  have heq : ∀ x, x < s1.mem.length → x ≠ cfg.M → s2.mem.getD x 0 = s1.mem.getD x 0 :=
    fun x hx hM => by
      rw [List.getD_eq_getElem?_getD, hfr.2 x hx (hdisj x hx) hM,
        ← List.getD_eq_getElem?_getD]
  refine ⟨hcW, htoW, htlW, fun i hi => ?_, fun e he => ?_, fun e he p hp => ?_⟩
  · have h := hcfg i hi
    refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, ?_⟩
    rw [heq _ h.1 h.2.1, h.2.2]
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

theorem bstarBaseMemOk_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState}
    {cfgPtr : ℕ} {bp : BStarParams} {storedTbl : Array (Array Bool)}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : BStarBaseMemOk cfg s1.mem cfgPtr bp storedTbl) :
    BStarBaseMemOk cfg s2.mem cfgPtr bp storedTbl :=
  bstarBaseMemOk_frame hfr (fun _ _ h => h) hm

theorem bstarBaseMemOk_callPush {cfg : MiniCfg} {m : MiniState}
    {cfgPtr v : ℕ} {bp : BStarParams} {storedTbl : Array (Array Bool)}
    (hm : BStarBaseMemOk cfg m.mem cfgPtr bp storedTbl) :
    BStarBaseMemOk cfg (miniCallPush cfg.M v m).mem cfgPtr bp storedTbl := by
  have hfr : MemFrame cfg.M (fun _ => False) m (miniCallPush cfg.M v m) := by
    refine ⟨by simp [miniCallPush], fun a ha _ hne => ?_⟩
    simp only [miniCallPush]
    rw [List.getElem?_set_ne hne.symm, List.getElem?_append_left ha]
  exact bstarBaseMemOk_frameFalse hfr hm

theorem bstarParams_eq_of_base {cfg : MiniCfg} {mem : List ℕ} {cfgPtr : ℕ}
    {bp1 bp2 : BStarParams} {tbl1 tbl2 : Array (Array Bool)}
    (hm1 : BStarBaseMemOk cfg mem cfgPtr bp1 tbl1)
    (hm2 : BStarBaseMemOk cfg mem cfgPtr bp2 tbl2) : bp1 = bp2 := by
  have hs : ∀ i, i < 18 → bp1.slot i = bp2.slot i := fun i hi => by
    rw [← (hm1.2.2.2.1 i hi).2.2, (hm2.2.2.2.1 i hi).2.2]
  cases bp1; cases bp2
  congr 1
  · exact hs 0 (by decide)
  · exact hs 1 (by decide)
  · exact hs 2 (by decide)
  · exact hs 3 (by decide)
  · exact hs 4 (by decide)
  · exact hs 5 (by decide)
  · exact hs 6 (by decide)
  · exact hs 7 (by decide)
  · exact hs 8 (by decide)
  · exact hs 9 (by decide)
  · exact hs 10 (by decide)
  · exact hs 11 (by decide)
  · exact hs 12 (by decide)
  · exact hs 13 (by decide)
  · exact hs 14 (by decide)
  · exact hs 15 (by decide)
  · exact hs 16 (by decide)
  · exact hs 17 (by decide)

theorem bstarTbl_getD_eq_of_base {cfg : MiniCfg} {mem : List ℕ} {cfgPtr : ℕ}
    {bp : BStarParams} {tbl1 tbl2 : Array (Array Bool)}
    (hm1 : BStarBaseMemOk cfg mem cfgPtr bp tbl1)
    (hm2 : BStarBaseMemOk cfg mem cfgPtr bp tbl2)
    {e pat : ℕ} (he : e < bp.tblEntries) :
    (tbl1.getD e #[]).getD pat false = (tbl2.getD e #[]).getD pat false := by
  have hsz : (tbl1.getD e #[]).size = (tbl2.getD e #[]).size := by
    rw [← (hm1.2.2.2.2.1 e he).2.2.2.2.1, (hm2.2.2.2.2.1 e he).2.2.2.2.1]
  by_cases hp : pat < (tbl1.getD e #[]).size
  · have hp2 : pat < (tbl2.getD e #[]).size := hsz ▸ hp
    have hb1 := (hm1.2.2.2.2.2 e he pat hp).2.2
    have hb2 := (hm2.2.2.2.2.2 e he pat hp2).2.2
    have heq : (if (tbl1.getD e #[]).getD pat false then 1 else 0) =
        (if (tbl2.getD e #[]).getD pat false then 1 else 0) := by
      rw [← hb1, hb2]
    cases h1 : (tbl1.getD e #[]).getD pat false <;>
      cases h2 : (tbl2.getD e #[]).getD pat false <;> simp_all
  · have hp2 : ¬ pat < (tbl2.getD e #[]).size := by omega
    simp only [Array.getD, hp, hp2, ↓reduceDIte]

theorem hybridLblSpec_eq_of_base {cfg : MiniCfg} {mem : List ℕ} {cfgPtr : ℕ}
    {bp : BStarParams} {tbl1 tbl2 : Array (Array Bool)}
    (hm1 : BStarBaseMemOk cfg mem cfgPtr bp tbl1)
    (hm2 : BStarBaseMemOk cfg mem cfgPtr bp tbl2)
    (hvalid : bp.Valid cfg) (dataBits : ℕ → Bool) (yQ : ℕ → Bool) {blk pos : ℕ}
    (hb : blk < bp.D + 1) (hp : pos < bp.wT + bp.wH) :
    hybridLblSpec dataBits bp yQ tbl1 blk pos =
      hybridLblSpec dataBits bp yQ tbl2 blk pos := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, htblE, _⟩ := hvalid
  have he : blk * (bp.wT + bp.wH) + pos < bp.tblEntries := by
    rw [htblE]
    have h1 : blk * (bp.wT + bp.wH) + pos <
        blk * (bp.wT + bp.wH) + (bp.wT + bp.wH) := Nat.add_lt_add_left hp _
    have h2 : blk * (bp.wT + bp.wH) + (bp.wT + bp.wH) = (blk + 1) * (bp.wT + bp.wH) := by
      rw [Nat.add_mul, Nat.one_mul]
    exact lt_of_lt_of_le (lt_of_lt_of_eq h1 h2) (Nat.mul_le_mul_right _ hb)
  dsimp only [hybridLblSpec]
  split_ifs <;> first | rfl | exact bstarTbl_getD_eq_of_base hm1 hm2 he

private theorem t3_list_range_all_eq_finRange (n : ℕ) (f : ℕ → Bool) :
    (List.range n).all f = (List.finRange n).all (fun i : Fin n => f i.1) := by
  have h : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [h, List.all_map]; rfl

theorem checkBStarWitness_tbl_congr {cfg : MiniCfg} {mem : List ℕ} {cfgPtr : ℕ}
    (dataBits witBits : ℕ → Bool) {bp : BStarParams} {tbl1 tbl2 : Array (Array Bool)}
    (hm1 : BStarBaseMemOk cfg mem cfgPtr bp tbl1)
    (hm2 : BStarBaseMemOk cfg mem cfgPtr bp tbl2)
    (hvalid : bp.Valid cfg) (yQ : Fin bp.a → Bool) (pOff : ℕ) :
    checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH bp.Q
        bp.jBlk bp.tPos (decide (bp.cBit = 1)) (fun pos => dataBits (bp.rp0 + pos.1))
        (bstarArrExt dataBits bp) tbl1 yQ
        (fun d => if pOff + d < cfg.wLen then witBits (pOff + d) else false) =
      checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH bp.Q
        bp.jBlk bp.tPos (decide (bp.cBit = 1)) (fun pos => dataBits (bp.rp0 + pos.1))
        (bstarArrExt dataBits bp) tbl2 yQ
        (fun d => if pOff + d < cfg.wLen then witBits (pOff + d) else false) := by
  have hwH : 2 * bp.m + 1 ≤ bp.wH := hvalid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let yQNat : ℕ → Bool := fun j => if h : j < bp.a then yQ ⟨j, h⟩ else false
  have hyEq : (fun r : Fin bp.a => yQNat r.1) = yQ := funext fun r => dif_pos r.2
  rw [← hyEq, checkBStarWitness_eq_all cfg dataBits witBits bp hvalid yQNat tbl1 pOff,
    checkBStarWitness_eq_all cfg dataBits witBits bp hvalid yQNat tbl2 pOff]
  rw [t3_list_range_all_eq_finRange, t3_list_range_all_eq_finRange]
  congr 1; funext blkFin
  dsimp only [checkBStarStepSpec]
  by_cases hsp : blkFin.1 < (if bp.tPos < bp.wT then bp.jBlk else bp.jBlk + 1)
  · by_cases hd : blkFin.1 < bp.D
    · simp only [hsp, hd, ↓reduceIte]
      dsimp only [bstarHashRowSpec]
      have hce := hybridLblSpec_eq_of_base hm1 hm2 hvalid dataBits (fun j =>
        if h : j < bp.a then yQ ⟨j, h⟩ else false) blkFin.2
        (pos := bp.wT + 2 * bp.m) (by omega)
      have hcg : readLblElemPref (fun bit => hybridLblSpec dataBits bp (fun j =>
          if h : j < bp.a then yQ ⟨j, h⟩ else false) tbl1 blkFin.1 (bp.wT + bit)) bp.m =
          readLblElemPref (fun bit => hybridLblSpec dataBits bp (fun j =>
            if h : j < bp.a then yQ ⟨j, h⟩ else false) tbl2 blkFin.1 (bp.wT + bit)) bp.m := by
        rw [readLblElemPref_eq_finRange, readLblElemPref_eq_finRange]
        congr 1; funext acc bit
        have he := hybridLblSpec_eq_of_base hm1 hm2 hvalid dataBits (fun j =>
          if h : j < bp.a then yQ ⟨j, h⟩ else false) blkFin.2
          (pos := bp.wT + bit.1) (by have := bit.2; omega)
        cases h1 : hybridLblSpec dataBits bp _ tbl1 blkFin.1 (bp.wT + bit.1) <;>
          cases h2 : hybridLblSpec dataBits bp _ tbl2 blkFin.1 (bp.wT + bit.1) <;> simp_all
      have hcb : readLblElemPref (fun bit => hybridLblSpec dataBits bp (fun j =>
          if h : j < bp.a then yQ ⟨j, h⟩ else false) tbl1 blkFin.1 (bp.wT + bp.m + bit)) bp.m =
          readLblElemPref (fun bit => hybridLblSpec dataBits bp (fun j =>
            if h : j < bp.a then yQ ⟨j, h⟩ else false) tbl2 blkFin.1
            (bp.wT + bp.m + bit)) bp.m := by
        rw [readLblElemPref_eq_finRange, readLblElemPref_eq_finRange]
        congr 1; funext acc bit
        have he := hybridLblSpec_eq_of_base hm1 hm2 hvalid dataBits (fun j =>
          if h : j < bp.a then yQ ⟨j, h⟩ else false) blkFin.2
          (pos := bp.wT + bp.m + bit.1) (by have := bit.2; omega)
        cases h1 : hybridLblSpec dataBits bp _ tbl1 blkFin.1 (bp.wT + bp.m + bit.1) <;>
          cases h2 : hybridLblSpec dataBits bp _ tbl2 blkFin.1 (bp.wT + bp.m + bit.1) <;>
          simp_all
      rw [hce, hcg, hcb]
    · simp [hsp, hd]
  · simp only [hsp, ↓reduceIte]
    dsimp only [bstarCircuitCheckSpec]
    rw [t3_list_range_all_eq_finRange, t3_list_range_all_eq_finRange]
    congr 1; funext rowFin
    dsimp only [bstarCircuitRowSpec]
    have hce := hybridLblSpec_eq_of_base hm1 hm2 hvalid dataBits (fun j =>
      if h : j < bp.a then yQ ⟨j, h⟩ else false) blkFin.2
      (pos := rowFin.1) (by have := rowFin.2; omega)
    rw [hce]

/-- Extra parameters stored in the 9-word `t3Ptr` struct for `checkT3MajorityCert`. -/
structure T3Params where
  b : ℕ
  degBound : ℕ
  T : ℕ
  q : ℕ
  densInt : ℕ
  t0 : ℕ
  trialBits : ℕ
  coeffBits : ℕ
  trialStride : ℕ
  csMemCap : ℕ
  csTimeCap : ℕ
  ttMemCap : ℕ
  ttTimeCap : ℕ

/-- Slot layout of `T3Params` inside `mem[t3Ptr .. t3Ptr + 13)`. -/
def T3Params.slot (tp : T3Params) : ℕ → ℕ
  | 0 => tp.b
  | 1 => tp.degBound
  | 2 => tp.T
  | 3 => tp.q
  | 4 => tp.densInt
  | 5 => tp.t0
  | 6 => tp.trialBits
  | 7 => tp.coeffBits
  | 8 => tp.trialStride
  | 9 => tp.csMemCap
  | 10 => tp.csTimeCap
  | 11 => tp.ttMemCap
  | 12 => tp.ttTimeCap
  | _ => 0

/-- Arithmetic and overflow safety invariant for `T3Params` paired with `bp : BStarParams`. -/
def T3Params.Valid (cfg : MiniCfg) (bp : BStarParams) (tp : T3Params) : Prop :=
  1 ≤ tp.b ∧ bp.a = (tp.b + 1) * bp.m ∧ tp.q = 2 ^ bp.m ∧
  tp.coeffBits = (tp.degBound + 1) * bp.m ∧
  tp.trialStride = tp.coeffBits + tp.q * tp.q * (1 + bp.D) ∧
  tp.trialBits = (2 * tp.b + 2) * bp.m ∧
  tp.t0 + tp.T * tp.trialBits ≤ cfg.M ∧
  2 * tp.q < 2 ^ cfg.W ∧ tp.q * tp.q < 2 ^ cfg.W ∧
  tp.q * tp.q * (1 + bp.D) < 2 ^ cfg.W ∧
  128 * cfg.M ^ 4 * (tp.q * tp.q) + tp.q * tp.q < 2 ^ cfg.W ∧
  tp.q * tp.q * tp.densInt < 2 ^ cfg.W ∧
  2 * cfg.M ^ 4 * (tp.q * tp.q) < 2 ^ cfg.W ∧
  2 * tp.q < 2 ^ cfg.W ∧ 2 * tp.b < 2 ^ cfg.W ∧
  tp.degBound + 1 + 2 * tp.b < 2 ^ cfg.W ∧
  tp.trialStride < 2 ^ cfg.W ∧ tp.T * tp.trialStride < 2 ^ cfg.W ∧
  2 * tp.T < 2 ^ cfg.W ∧ 2 ^ bp.m < 2 ^ cfg.W ∧
  tp.csMemCap < 2 ^ cfg.W ∧ tp.csTimeCap < 2 ^ cfg.W ∧
  tp.ttMemCap < 2 ^ cfg.W ∧ tp.ttTimeCap < 2 ^ cfg.W

/-- Heap invariant linking `(cfgPtr, t3Ptr, xPtPtr, storedTbl)` to `(bp, tp, xPt)`. -/
def T3MemOk (cfg : MiniCfg) (mem : List ℕ) (cfgPtr t3Ptr xPtPtr : ℕ)
    (bp : BStarParams) (tp : T3Params) (storedTbl : Array (Array Bool))
    (xPt : ℕ → ℕ) : Prop :=
  BStarBaseMemOk cfg mem cfgPtr bp storedTbl ∧
  t3Ptr + 13 < 2 ^ cfg.W ∧ xPtPtr + tp.b < 2 ^ cfg.W ∧
  (∀ i, i < 13 → t3Ptr + i < mem.length ∧ t3Ptr + i ≠ cfg.M ∧
    mem.getD (t3Ptr + i) 0 = tp.slot i) ∧
  (∀ idx, idx < tp.b → xPtPtr + idx < mem.length ∧ xPtPtr + idx ≠ cfg.M ∧
    mem.getD (xPtPtr + idx) 0 = xPt idx ∧ xPt idx < 2 ^ bp.m)

theorem t3MemOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {cfgPtr t3Ptr xPtPtr : ℕ} {bp : BStarParams} {tp : T3Params}
    {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (hfr : MemFrame cfg.M Mut s1 s2)
    (hdisj : ∀ x, x < s1.mem.length → ¬ Mut x)
    (hm : T3MemOk cfg s1.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt) :
    T3MemOk cfg s2.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt := by
  rcases hm with ⟨hb, htW, hxW, ht, hx⟩
  have heq : ∀ x, x < s1.mem.length → x ≠ cfg.M → s2.mem.getD x 0 = s1.mem.getD x 0 :=
    fun x hx' hM => by
      rw [List.getD_eq_getElem?_getD, hfr.2 x hx' (hdisj x hx') hM,
        ← List.getD_eq_getElem?_getD]
  refine ⟨bstarBaseMemOk_frame hfr hdisj hb, htW, hxW, fun i hi => ?_, fun idx hidx => ?_⟩
  · have h := ht i hi
    refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, ?_⟩
    rw [heq _ h.1 h.2.1, h.2.2]
  · have h := hx idx hidx
    refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, ?_, h.2.2.2⟩
    rw [heq _ h.1 h.2.1, h.2.2.1]

theorem t3MemOk_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState}
    {cfgPtr t3Ptr xPtPtr : ℕ} {bp : BStarParams} {tp : T3Params}
    {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : T3MemOk cfg s1.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt) :
    T3MemOk cfg s2.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
  t3MemOk_frame hfr (fun _ _ h => h) hm

theorem t3MemOk_callPush {cfg : MiniCfg} {m : MiniState}
    {cfgPtr t3Ptr xPtPtr v : ℕ} {bp : BStarParams} {tp : T3Params}
    {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (hm : T3MemOk cfg m.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt) :
    T3MemOk cfg (miniCallPush cfg.M v m).mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt := by
  have hfr : MemFrame cfg.M (fun _ => False) m (miniCallPush cfg.M v m) := by
    refine ⟨by simp [miniCallPush], fun a ha _ hne => ?_⟩
    simp only [miniCallPush]
    rw [List.getElem?_set_ne hne.symm, List.getElem?_append_left ha]
  exact t3MemOk_frame hfr (fun _ _ h => h) hm

private theorem t3MemOk_frame_fromOrig {cfg : MiniCfg} {fp K : ℕ} {orig s0 s : MiniState}
    {cfgPtr t3Ptr xPtPtr : ℕ} {bp : BStarParams} {tp : T3Params}
    {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (horigFp : orig.mem.length ≤ fp)
    (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hfrS : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) s0 s)
    (hm : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt) :
    T3MemOk cfg s.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt := by
  have hcomp : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) orig s :=
    ⟨le_trans hfr0.1 hfrS.1, fun a ha hnot hne => by
      rw [hfrS.2 a (lt_of_lt_of_le ha hfr0.1) hnot hne, hfr0.2 a ha (fun f => f) hne]⟩
  exact t3MemOk_frame hcomp (fun x hx ⟨h1, _⟩ => by omega) hm

private theorem t3_ite_bool_congr {a b : Bool} (h : a = b) :
    (if a = true then 1 else 0) = (if b = true then 1 else 0) := by
  cases a <;> cases b <;> simp_all

private theorem t3_list_range_foldl_eq_finRange {α : Type*} (n : ℕ) (init : α)
    (f : α → ℕ → α) :
    (List.range n).foldl f init = (List.finRange n).foldl (fun a (i : Fin n) => f a i.1) init := by
  have h : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [h, List.foldl_map]

private theorem t3_list_range_map_eq_finRange {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = (List.finRange n).map (fun (i : Fin n) => f i.1) := by
  have h : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [h, List.map_map]; rfl

private theorem t3_list_range_all_succ (n : ℕ) (f : ℕ → Bool) :
    (List.range (n + 1)).all f = ((List.range n).all f && f n) := by
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

private theorem t3_shr_and_one (x bit : ℕ) :
    ((x >>> bit) &&& 1) = if x.testBit bit then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  cases Nat.mod_two_eq_zero_or_one (x / 2 ^ bit) with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem t3_band_one_eq (n : ℕ) : n &&& 1 = if gfLambda n then 1 else 0 := by
  rw [Nat.and_one_is_mod]
  dsimp only [gfLambda]
  cases Nat.mod_two_eq_zero_or_one n with
  | inl h => simp [h]
  | inr h => simp [h]

theorem t3_evalGFPoly_lt {irred m : ℕ} {f : ℕ → ℕ} {t len : ℕ}
    (hpLo : 2 ^ m ≤ irred) (hpHi : irred < 2 ^ (m + 1))
    (hf : ∀ j, j < len → f j < 2 ^ m) :
    evalGFPoly irred m ((List.range len).map f) t < 2 ^ m := by
  dsimp only [evalGFPoly]
  rw [evalGFPolyLoop_eq]
  exact evalGFPolyLoop_lt hpLo hpHi (Nat.two_pow_pos m) hf

private theorem packFieldQuery_eq_mem {m b : ℕ} {yAt : ℕ → ℕ} {ui : ℕ}
    {mem : List ℕ} {yPtr : ℕ}
    (hmY : ∀ idx bit, idx < b → bit < m →
      mem.getD (yPtr + idx * m + bit) 0 = if (yAt idx).testBit bit then 1 else 0)
    (hmU : ∀ bit, bit < m →
      mem.getD (yPtr + b * m + bit) 0 = if ui.testBit bit then 1 else 0)
    (j : ℕ) (hj : j < (b + 1) * m) :
    decide (mem.getD (yPtr + j) 0 = 1) =
      packFieldQuery m b (fun idx => yAt idx.1) ui ⟨j, hj⟩ := by
  have hmPos : 0 < m := by
    by_contra hm0
    have hz : m = 0 := by omega
    rw [hz, Nat.mul_zero] at hj
    exact Nat.not_lt_zero _ hj
  have hdiv : (j / m) * m + j % m = j := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j m
  have hmod : j % m < m := Nat.mod_lt j hmPos
  dsimp only [packFieldQuery]
  by_cases hslot : j / m < b
  · rw [dif_pos hslot]
    have hget := hmY (j / m) (j % m) hslot hmod
    rw [Nat.add_assoc, hdiv] at hget
    rw [hget]
    cases (yAt (j / m)).testBit (j % m) <;> decide
  · have hlt : j / m < b + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have heq : j / m = b := by omega
    rw [dif_neg hslot]
    have hget := hmU (j % m) hmod
    rw [← heq, Nat.add_assoc, hdiv] at hget
    rw [hget]
    cases ui.testBit (j % m) <;> decide

/-- Stage audit record read from `dataBits` at `(bp, tp)`. -/
def t3StageParam (dataBits : ℕ → Bool) (bp : BStarParams) (tp : T3Params) :
    StageAuditParam bp.D bp.a bp.wT bp.wH bp.Q tp.T tp.b where
  jBlk := bp.jBlk
  tPos := bp.tPos
  cBit := decide (bp.cBit = 1)
  rPref := fun p => dataBits (bp.rp0 + p.1)
  arrExt := fun r col => dataBits (bp.a0 + r.1 * bp.Q + col.1)
  densInt := tp.densInt
  trials := fun t =>
    let off := tp.t0 + t.1 * tp.trialBits
    (readBigEndian bp.m dataBits off,
     fun idx => readBigEndian bp.m dataBits (off + bp.m + idx.1 * bp.m),
     fun idx => readBigEndian bp.m dataBits (off + (tp.b + 1) * bp.m + idx.1 * bp.m),
     readBigEndian bp.m dataBits (off + (2 * tp.b + 1) * bp.m))

def t3TrialV2Spec (bp : BStarParams) (tp : T3Params) (dataBits : ℕ → Bool) (xPt : ℕ → ℕ)
    (t idx : ℕ) : ℕ :=
  let off := tp.t0 + t * tp.trialBits
  let aVal := readBigEndian bp.m dataBits off
  let aSqInv := gfInv bp.irred bp.m (gfMul bp.irred bp.m aVal aVal)
  let zVal := readBigEndian bp.m dataBits (off + bp.m + idx * bp.m)
  let v1Val := readBigEndian bp.m dataBits (off + (tp.b + 1) * bp.m + idx * bp.m)
  gfMul bp.irred bp.m (zVal ^^^ (xPt idx ^^^ gfMul bp.irred bp.m aVal v1Val)) aSqInv

def t3SlotYSpec (irred m : ℕ) (xPt v1 v2 : ℕ → ℕ) (ti idx : ℕ) : ℕ :=
  xPt idx ^^^ gfMul irred m ti (v1 idx) ^^^ gfMul irred m (gfMul irred m ti ti) (v2 idx)

theorem t3SlotYSpec_lt {irred m : ℕ} {xPt v1 v2 : ℕ → ℕ} {ti idx : ℕ}
    (hpLo : 2 ^ m ≤ irred) (hpHi : irred < 2 ^ (m + 1)) (hx : xPt idx < 2 ^ m) :
    t3SlotYSpec irred m xPt v1 v2 ti idx < 2 ^ m :=
  Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow hx (gfMul_lt hpLo hpHi))
    (gfMul_lt hpLo hpHi)

def t3ZeroPref (witBits : ℕ → Bool) (wLen pOff len : ℕ) : Bool :=
  (List.range len).all fun d => !(if pOff + d < wLen then witBits (pOff + d) else false)

theorem t3ZeroPref_succ (witBits : ℕ → Bool) (wLen pOff len : ℕ) :
    t3ZeroPref witBits wLen pOff (len + 1) =
      (t3ZeroPref witBits wLen pOff len &&
        !(if pOff + len < wLen then witBits (pOff + len) else false)) :=
  t3_list_range_all_succ len _

def t3CheckSlotSpec (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (bp : BStarParams)
    (storedTbl : Array (Array Bool)) (xPt v1 v2 : ℕ → ℕ) (b ti ui slotOff : ℕ) : Bool :=
  let pOff := slotOff + 1
  if slotOff < cfg.wLen ∧ witBits slotOff then
    let yQ : Fin bp.a → Bool := fun j =>
      let slot := j.1 / bp.m
      let bit := j.1 % bp.m
      if slot < b then (t3SlotYSpec bp.irred bp.m xPt v1 v2 ti slot).testBit bit
      else ui.testBit bit
    checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH bp.Q
      bp.jBlk bp.tPos (decide (bp.cBit = 1)) (fun pos => dataBits (bp.rp0 + pos.1))
      (bstarArrExt dataBits bp) storedTbl yQ
      (fun d => if pOff + d < cfg.wLen then witBits (pOff + d) else false)
  else t3ZeroPref witBits cfg.wLen pOff bp.D

def t3RowAgreePref (irred m : ℕ) (coeffs : List ℕ) (witBits : ℕ → Bool)
    (wLen slotBase slotStride ti len : ℕ) : ℕ :=
  let gT := evalGFPoly irred m coeffs ti
  (List.range len).foldl (fun acc ui =>
    let uBit := if slotBase + ui * slotStride < wLen then
      witBits (slotBase + ui * slotStride) else false
    if uBit == gfLambda (gfMul irred m ui gT) then acc + 1 else acc) 0

theorem t3RowAgreePref_succ (irred m : ℕ) (coeffs : List ℕ) (witBits : ℕ → Bool)
    (wLen slotBase slotStride ti len : ℕ) :
    t3RowAgreePref irred m coeffs witBits wLen slotBase slotStride ti (len + 1) =
      let gT := evalGFPoly irred m coeffs ti
      let uBit := if slotBase + len * slotStride < wLen then
        witBits (slotBase + len * slotStride) else false
      if uBit == gfLambda (gfMul irred m len gT) then
        t3RowAgreePref irred m coeffs witBits wLen slotBase slotStride ti len + 1
      else t3RowAgreePref irred m coeffs witBits wLen slotBase slotStride ti len := by
  simp [t3RowAgreePref, List.range_succ, List.foldl_append]

theorem t3RowAgreePref_le (irred m : ℕ) (coeffs : List ℕ) (witBits : ℕ → Bool)
    (wLen slotBase slotStride ti len : ℕ) :
    t3RowAgreePref irred m coeffs witBits wLen slotBase slotStride ti len ≤ len := by
  induction len with
  | zero => simp [t3RowAgreePref]
  | succ k ih => rw [t3RowAgreePref_succ]; dsimp only; split_ifs <;> omega

def t3AbsInnerSpec (irred m q : ℕ) (coeffs : List ℕ) (witBits : ℕ → Bool)
    (wLen slotBase slotStride ti : ℕ) : ℕ :=
  let cntAgree := t3RowAgreePref irred m coeffs witBits wLen slotBase slotStride ti q
  if q ≤ 2 * cntAgree then 2 * cntAgree - q else q - 2 * cntAgree

theorem t3AbsInnerSpec_le (irred m q : ℕ) (coeffs : List ℕ) (witBits : ℕ → Bool)
    (wLen slotBase slotStride ti : ℕ) :
    t3AbsInnerSpec irred m q coeffs witBits wLen slotBase slotStride ti ≤ q := by
  have hc := t3RowAgreePref_le irred m coeffs witBits wLen slotBase slotStride ti q
  dsimp only [t3AbsInnerSpec]
  split_ifs <;> omega

def t3RowSlotsOkPref (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (bp : BStarParams)
    (storedTbl : Array (Array Bool)) (xPt v1 v2 : ℕ → ℕ)
    (b q slotBase slotStride ti len : ℕ) : Bool :=
  let _ := q
  (List.range len).all fun ui =>
    t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1 v2 b ti ui
      (slotBase + ui * slotStride)

def t3RowOnesPref (witBits : ℕ → Bool) (wLen slotBase slotStride len : ℕ) : ℕ :=
  (List.range len).foldl (fun acc ui =>
    if slotBase + ui * slotStride < wLen ∧ witBits (slotBase + ui * slotStride) then acc + 1
    else acc) 0

theorem t3RowOnesPref_le (witBits : ℕ → Bool) (wLen slotBase slotStride len : ℕ) :
    t3RowOnesPref witBits wLen slotBase slotStride len ≤ len := by
  induction len with
  | zero => simp [t3RowOnesPref]
  | succ k ih =>
    simp [t3RowOnesPref, List.range_succ, List.foldl_append] at ih ⊢
    split_ifs <;> omega

def t3AllSlotsOkPref (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (bp : BStarParams)
    (storedTbl : Array (Array Bool)) (xPt v1 v2 : ℕ → ℕ)
    (b q tBase coeffBits slotStride len : ℕ) : Bool :=
  (List.range len).all fun ti =>
    t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1 v2 b q
      (tBase + coeffBits + ti * q * slotStride) slotStride ti q

def t3AllOnesPref (witBits : ℕ → Bool) (wLen tBase coeffBits slotStride q len : ℕ) : ℕ :=
  (List.range len).foldl (fun acc ti =>
    acc + t3RowOnesPref witBits wLen (tBase + coeffBits + ti * q * slotStride) slotStride q) 0

theorem t3AllOnesPref_le (witBits : ℕ → Bool) (wLen tBase coeffBits slotStride q len : ℕ) :
    t3AllOnesPref witBits wLen tBase coeffBits slotStride q len ≤ len * q := by
  induction len with
  | zero => simp [t3AllOnesPref]
  | succ k ih =>
    simp only [t3AllOnesPref, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    have hrow := t3RowOnesPref_le witBits wLen (tBase + coeffBits + k * q * slotStride)
      slotStride q
    rw [Nat.succ_mul]
    omega

def t3ScoreSumPref (irred m q : ℕ) (coeffs : List ℕ) (witBits : ℕ → Bool)
    (wLen tBase coeffBits slotStride len : ℕ) : ℕ :=
  (List.range len).foldl (fun acc ti =>
    acc + t3AbsInnerSpec irred m q coeffs witBits wLen
      (tBase + coeffBits + ti * q * slotStride) slotStride ti) 0

theorem t3ScoreSumPref_le (irred m q : ℕ) (coeffs : List ℕ) (witBits : ℕ → Bool)
    (wLen tBase coeffBits slotStride len : ℕ) :
    t3ScoreSumPref irred m q coeffs witBits wLen tBase coeffBits slotStride len ≤ len * q := by
  induction len with
  | zero => simp [t3ScoreSumPref]
  | succ k ih =>
    simp only [t3ScoreSumPref, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    have hrow := t3AbsInnerSpec_le irred m q coeffs witBits wLen
      (tBase + coeffBits + k * q * slotStride) slotStride k
    rw [Nat.succ_mul]
    omega

end T3Model

/-! ### Subroutine 1: `t3CheckSlot` -/

section T3CheckSlot

def csLoadBp (slotIdx : ℕ) : MiniExpr 20 :=
  .load (.bin .add (.var 0) (.const slotIdx))

def csZeroCheckProg : List MiniInstr :=
  let s1 := seqMini (csLoadBp 5 |>.compile 0) (setLocalProg 0 18)
  let s2 := seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0) (setLocalProg 0 19)
  let s3 := seqMini ((MiniExpr.const 1 : MiniExpr 20).compile 0) (setLocalProg 0 10)
  let condZ : MiniExpr 20 := .bin .band (.var 10) (.bin .lt (.var 19) (.var 18))
  let wExpr : MiniExpr 20 :=
    .bin .eq (.witBit (.bin .add (.bin .add (.var 7) (.const 1)) (.var 19))) (.const 0)
  let chk := seqMini (wExpr.compile 0) (setLocalProg 0 10)
  let incD := seqMini ((MiniExpr.bin .add (.var 19) (.const 1) : MiniExpr 20).compile 0)
    (setLocalProg 0 19)
  seqMini s1 (seqMini s2 (seqMini s3 (whileMini (condZ.compile 0) (seqMini chk incD))))

def csBitStoreProg (dstExpr valExpr : MiniExpr 20) : List MiniInstr :=
  let bitVal : MiniExpr 20 := .bin .band (.bin .shr valExpr (.var 14)) (.const 1)
  let addrE : MiniExpr 20 := .bin .add (.bin .add (.var 12) dstExpr) (.var 14)
  seqMini (addrE.compile 0) (seqMini (bitVal.compile 1) [⟨.store, 0⟩])

def csBStarProg (gfMulOff cbOff : ℕ) : List MiniInstr :=
  let sM := seqMini (csLoadBp 1 |>.compile 0) (setLocalProg 0 18)
  let sI := seqMini (csLoadBp 0 |>.compile 0) (setLocalProg 0 19)
  let callT2 :=
    seqMini (compileArgs 0 ([.var 19, .var 18, .var 5, .var 5] : List (MiniExpr 20)))
      (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 11))
  let allocY := seqMini (csLoadBp 6 |>.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 12))
  let initIdx := seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0) (setLocalProg 0 13)
  let loadV1 : MiniExpr 20 := .load (.bin .add (.var 2) (.var 13))
  let callTV1 := seqMini (compileArgs 0 [.var 19, .var 18, .var 5, loadV1])
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 16))
  let loadV2 : MiniExpr 20 := .load (.bin .add (.var 3) (.var 13))
  let callT2V2 := seqMini (compileArgs 0 [.var 19, .var 18, .var 11, loadV2])
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 17))
  let yValE : MiniExpr 20 :=
    .bin .bxor (.bin .bxor (.load (.bin .add (.var 1) (.var 13))) (.var 16)) (.var 17)
  let setYVal := seqMini (yValE.compile 0) (setLocalProg 0 15)
  let initBit := seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0) (setLocalProg 0 14)
  let incBit := seqMini ((MiniExpr.bin .add (.var 14) (.const 1) : MiniExpr 20).compile 0)
    (setLocalProg 0 14)
  let yOffE : MiniExpr 20 := .bin .mul (.var 13) (.var 18)
  let bitLoopY := whileMini ((MiniExpr.bin .lt (.var 14) (.var 18) : MiniExpr 20).compile 0)
    (seqMini (csBitStoreProg yOffE (.var 15)) incBit)
  let incIdx := seqMini ((MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 20).compile 0)
    (setLocalProg 0 13)
  let idxBody := seqMini callTV1 (seqMini callT2V2 (seqMini setYVal
    (seqMini initBit (seqMini bitLoopY incIdx))))
  let idxLoop := whileMini ((MiniExpr.bin .lt (.var 13) (.var 4) : MiniExpr 20).compile 0) idxBody
  let uOffE : MiniExpr 20 := .bin .mul (.var 4) (.var 18)
  let bitLoopU := whileMini ((MiniExpr.bin .lt (.var 14) (.var 18) : MiniExpr 20).compile 0)
    (seqMini (csBitStoreProg uOffE (.var 6)) incBit)
  let argsCb : List (MiniExpr 20) :=
    [.var 0, .var 12, .var 18, csLoadBp 6, csLoadBp 3, csLoadBp 5, csLoadBp 4, csLoadBp 7,
      .bin .add (.var 7) (.const 1)]
  let callCb := seqMini (compileArgs 0 argsCb)
    (seqMini [⟨.call, cbOff⟩] (setLocalProg 0 10))
  seqMini sM (seqMini sI (seqMini callT2 (seqMini allocY (seqMini initIdx
    (seqMini idxLoop (seqMini initBit (seqMini bitLoopU callCb)))))))

/-- Locals (`K = 20`): `0: cfgPtr`, `1: xPtPtr`, `2: v1Ptr`, `3: v2Ptr`, `4: b`, `5: ti`,
`6: ui`, `7: slotOff`, `8: memCap`, `9: timeCap`, `10..19`: scratch/result (`10: resOk`). -/
def t3CheckSlotBody (gfMulOff cbOff : ℕ) : List MiniInstr :=
  let ret := seqMini ((MiniExpr.var 10 : MiniExpr 20).compile 0) freeFrameProg
  seqMini ((MiniExpr.witBit (.var 7) : MiniExpr 20).compile 0)
    (ifJzMini (seqMini csZeroCheckProg ret) (seqMini (csBStarProg gfMulOff cbOff) ret))

def t3CheckSlotCode (gfMulOff cbOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 10 20) (t3CheckSlotBody gfMulOff cbOff)

def csBitStepMem : ℕ := 120
def csBitStepTime : ℕ := 70

def csIdxStepMem (m : ℕ) : ℕ :=
  2 * (5 + 4 + 14 * 4 + (m * 370 + 360)) + (m + 1) * csBitStepMem + 450

def csIdxStepTime (m : ℕ) : ℕ :=
  2 * (2 + 6 * 4 + (m * 198 + 262)) + (m + 1) * csBitStepTime + 320

def csBodyMem (m a b D hIdx logQ wT : ℕ) : ℕ :=
  a + (m * 370 + 360) + (b + 1) * csIdxStepMem m + (m + 1) * csBitStepMem +
    cbMem m a logQ D hIdx wT + (D + 1) * 100 + 900

def csMem (m a b D hIdx logQ wT : ℕ) : ℕ :=
  20 + 4 + 14 * 10 + csBodyMem m a b D hIdx logQ wT

def csBodyTime (m a b D hIdx logQ wT : ℕ) : ℕ :=
  (m * 198 + 262) + (b + 1) * (csIdxStepTime m + 20) + (m + 1) * csBitStepTime +
    cbTime m a logQ D hIdx wT + (D + 1) * 75 + 700

def csTime (m a b D hIdx logQ wT : ℕ) : ℕ :=
  2 + 6 * 10 + csBodyTime m a b D hIdx logQ wT

def csEnv (c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17 : ℕ) :
    Fin 20 → ℕ
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => xP
  | ⟨2, _⟩ => v1P
  | ⟨3, _⟩ => v2P
  | ⟨4, _⟩ => b
  | ⟨5, _⟩ => ti
  | ⟨6, _⟩ => ui
  | ⟨7, _⟩ => sOff
  | ⟨8, _⟩ => mCap
  | ⟨9, _⟩ => tCap
  | ⟨10, _⟩ => l10
  | ⟨11, _⟩ => l11
  | ⟨12, _⟩ => l12
  | ⟨13, _⟩ => l13
  | ⟨14, _⟩ => l14
  | ⟨15, _⟩ => l15
  | ⟨16, _⟩ => l16
  | ⟨17, _⟩ => l17
  | ⟨18, _⟩ => l18
  | ⟨19, _⟩ => l19
  | _ => 0

private theorem csEnv_upd {c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15
    l16 l17 v : ℕ} :
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (18 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap v l19 l10 l11 l12 l13 l14 l15 l16 l17) ∧
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (19 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 v l10 l11 l12 l13 l14 l15 l16 l17) ∧
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (10 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 v l11 l12 l13 l14 l15 l16 l17) ∧
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (11 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 v l12 l13 l14 l15 l16 l17) ∧
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (12 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 v l13 l14 l15 l16 l17) ∧
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (13 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 v l14 l15 l16 l17) ∧
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (14 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 v l15 l16 l17) ∧
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (15 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 v l16 l17) ∧
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (16 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 v l17) ∧
    (Function.update
        (csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 l17)
        (17 : Fin 20) v =
      csEnv c xP v1P v2P b ti ui sOff mCap tCap l18 l19 l10 l11 l12 l13 l14 l15 l16 v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)

def T3SlotVecMemOk (cfg : MiniCfg) (mem : List ℕ) (xPtPtr v1Ptr v2Ptr b m : ℕ)
    (xPt v1 v2 : ℕ → ℕ) : Prop :=
  xPtPtr + b < 2 ^ cfg.W ∧ v1Ptr + b < 2 ^ cfg.W ∧ v2Ptr + b < 2 ^ cfg.W ∧
  (∀ idx, idx < b →
    xPtPtr + idx < mem.length ∧ xPtPtr + idx ≠ cfg.M ∧
      mem.getD (xPtPtr + idx) 0 = xPt idx ∧ xPt idx < 2 ^ m ∧
    v1Ptr + idx < mem.length ∧ v1Ptr + idx ≠ cfg.M ∧
      mem.getD (v1Ptr + idx) 0 = v1 idx ∧ v1 idx < 2 ^ m ∧
    v2Ptr + idx < mem.length ∧ v2Ptr + idx ≠ cfg.M ∧
      mem.getD (v2Ptr + idx) 0 = v2 idx ∧ v2 idx < 2 ^ m)

theorem t3SlotVecMemOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {xPtPtr v1Ptr v2Ptr b m : ℕ} {xPt v1 v2 : ℕ → ℕ}
    (hfr : MemFrame cfg.M Mut s1 s2) (hdisj : ∀ x, x < s1.mem.length → ¬ Mut x)
    (hm : T3SlotVecMemOk cfg s1.mem xPtPtr v1Ptr v2Ptr b m xPt v1 v2) :
    T3SlotVecMemOk cfg s2.mem xPtPtr v1Ptr v2Ptr b m xPt v1 v2 := by
  rcases hm with ⟨hxW, h1W, h2W, hall⟩
  have heq : ∀ x, x < s1.mem.length → x ≠ cfg.M → s2.mem.getD x 0 = s1.mem.getD x 0 :=
    fun x hx' hM => by
      rw [List.getD_eq_getElem?_getD, hfr.2 x hx' (hdisj x hx') hM,
        ← List.getD_eq_getElem?_getD]
  refine ⟨hxW, h1W, h2W, fun idx hidx => ?_⟩
  rcases hall idx hidx with ⟨hx1, hx2, hx3, hx4, h11, h12, h13, h14, h21, h22, h23, h24⟩
  refine ⟨lt_of_lt_of_le hx1 hfr.1, hx2, ?_, hx4,
    lt_of_lt_of_le h11 hfr.1, h12, ?_, h14,
    lt_of_lt_of_le h21 hfr.1, h22, ?_, h24⟩
  · rw [heq _ hx1 hx2, hx3]
  · rw [heq _ h11 h12, h13]
  · rw [heq _ h21 h22, h23]

theorem t3SlotVecMemOk_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState}
    {xPtPtr v1Ptr v2Ptr b m : ℕ} {xPt v1 v2 : ℕ → ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : T3SlotVecMemOk cfg s1.mem xPtPtr v1Ptr v2Ptr b m xPt v1 v2) :
    T3SlotVecMemOk cfg s2.mem xPtPtr v1Ptr v2Ptr b m xPt v1 v2 :=
  t3SlotVecMemOk_frame hfr (fun _ _ h => h) hm

private theorem memFrame_alloc_fp_step {M fp K : ℕ} {Alloc : ℕ → Prop} {sAlloc s s' : MiniState}
    (hA : MemFrame M (fun x => Alloc x ∨ (fp ≤ x ∧ x < fp + K)) sAlloc s)
    (hS : MemFrame M (fun x => fp ≤ x ∧ x < fp + K) s s') :
    MemFrame M (fun x => Alloc x ∨ (fp ≤ x ∧ x < fp + K)) sAlloc s' := by
  refine ⟨le_trans hA.1 hS.1, fun a ha hnot hne => ?_⟩
  rw [hS.2 a (lt_of_lt_of_le ha hA.1) (fun h => hnot (Or.inr h)) hne, hA.2 a ha hnot hne]

private theorem memFrame_alloc_sub_step {M fp K : ℕ} {Alloc Sub : ℕ → Prop}
    {sAlloc s s' : MiniState}
    (hA : MemFrame M (fun x => Alloc x ∨ (fp ≤ x ∧ x < fp + K)) sAlloc s)
    (hSub : ∀ x, Sub x → Alloc x)
    (hS : MemFrame M Sub s s') :
    MemFrame M (fun x => Alloc x ∨ (fp ≤ x ∧ x < fp + K)) sAlloc s' := by
  refine ⟨le_trans hA.1 hS.1, fun a ha hnot hne => ?_⟩
  rw [hS.2 a (lt_of_lt_of_le ha hA.1) (fun h => hnot (Or.inl (hSub a h))) hne, hA.2 a ha hnot hne]

private theorem t3SlotVecMemOk_frame_fp24 {cfg : MiniCfg} {orig s1 s2 : MiniState}
    {cfgPtr t3Ptr xPtPtr v1Ptr v2Ptr fp K : ℕ} {bp : BStarParams} {tp : T3Params}
    {tbl : Array (Array Bool)} {xPt v1 v2 : ℕ → ℕ}
    (hmOrig : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp tbl xPt)
    (horigFp : orig.mem.length ≤ fp) (hv1Fp : fp + K ≤ v1Ptr) (hv2Fp : fp + K ≤ v2Ptr)
    (hfr : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) s1 s2)
    (hm : T3SlotVecMemOk cfg s1.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1 v2) :
    T3SlotVecMemOk cfg s2.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1 v2 := by
  refine ⟨hm.1, hm.2.1, hm.2.2.1, fun idx hidx => ?_⟩
  have h := hm.2.2.2 idx hidx
  have hxO : xPtPtr + idx < orig.mem.length := (hmOrig.2.2.2.2 idx hidx).1
  have hnfX : ¬ (fp ≤ xPtPtr + idx ∧ xPtPtr + idx < fp + K) := by omega
  have hnfV1 : ¬ (fp ≤ v1Ptr + idx ∧ v1Ptr + idx < fp + K) := by omega
  have hnfV2 : ¬ (fp ≤ v2Ptr + idx ∧ v2Ptr + idx < fp + K) := by omega
  refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, ?_, h.2.2.2.1,
    lt_of_lt_of_le h.2.2.2.2.1 hfr.1, h.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2.1,
    lt_of_lt_of_le h.2.2.2.2.2.2.2.2.1 hfr.1, h.2.2.2.2.2.2.2.2.2.1, ?_,
    h.2.2.2.2.2.2.2.2.2.2.2⟩
  · rw [List.getD_eq_getElem?_getD, hfr.2 _ h.1 hnfX h.2.1,
      ← List.getD_eq_getElem?_getD, h.2.2.1]
  · rw [List.getD_eq_getElem?_getD, hfr.2 _ h.2.2.2.2.1 hnfV1 h.2.2.2.2.2.1,
      ← List.getD_eq_getElem?_getD, h.2.2.2.2.2.2.1]
  · rw [List.getD_eq_getElem?_getD, hfr.2 _ h.2.2.2.2.2.2.2.2.1 hnfV2 h.2.2.2.2.2.2.2.2.2.1,
      ← List.getD_eq_getElem?_getD, h.2.2.2.2.2.2.2.2.2.2.1]

theorem t3SlotVecMemOk_callPush {cfg : MiniCfg} {mState : MiniState}
    {xPtPtr v1Ptr v2Ptr b m v : ℕ} {xPt v1 v2 : ℕ → ℕ}
    (hm : T3SlotVecMemOk cfg mState.mem xPtPtr v1Ptr v2Ptr b m xPt v1 v2) :
    T3SlotVecMemOk cfg (miniCallPush cfg.M v mState).mem xPtPtr v1Ptr v2Ptr b m xPt v1 v2 := by
  have hfr : MemFrame cfg.M (fun _ => False) mState (miniCallPush cfg.M v mState) := by
    refine ⟨by simp [miniCallPush], fun a ha _ hne => ?_⟩
    simp only [miniCallPush]
    rw [List.getElem?_set_ne hne.symm, List.getElem?_append_left ha]
  exact t3SlotVecMemOk_frame hfr (fun _ _ h => h) hm

def T3CheckSlotPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp storedTbl xPt v1 v2,
    args = [cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap] ∧
    bp.Valid cfg ∧ BStarBaseMemOk cfg m0 cfgPtr bp storedTbl ∧
    T3SlotVecMemOk cfg m0 xPtPtr v1Ptr v2Ptr b bp.m xPt v1 v2 ∧
    bp.a = (b + 1) * bp.m ∧ ti < 2 ^ bp.m ∧ ui < 2 ^ bp.m ∧
    slotOff + 1 + bp.D < 2 ^ cfg.W ∧ slotOff + 1 + 2 * bp.hIdx < 2 ^ cfg.W ∧
    csMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT ≤ memCap ∧
    csTime bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT ≤ timeCap ∧
    BStarTableOk bp storedTbl

def T3CheckSlotPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (m0 args _m1 res : List ℕ) : Prop :=
  ∃ cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap v,
    args = [cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap] ∧
    res = [v] ∧ v < 2 ∧
    (∀ bp storedTbl xPt v1 v2,
      bp.Valid cfg → BStarBaseMemOk cfg m0 cfgPtr bp storedTbl →
      T3SlotVecMemOk cfg m0 xPtPtr v1Ptr v2Ptr b bp.m xPt v1 v2 →
      bp.a = (b + 1) * bp.m → ti < 2 ^ bp.m → ui < 2 ^ bp.m →
      slotOff + 1 + bp.D < 2 ^ cfg.W → slotOff + 1 + 2 * bp.hIdx < 2 ^ cfg.W →
      BStarTableOk bp storedTbl →
      v = if t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1 v2 b ti ui slotOff
        then 1 else 0)

theorem t3CheckSlotPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : T3CheckSlotPre cfg m0.mem args) :
    T3CheckSlotPre cfg m1.mem args := by
  rcases hpre with ⟨c, xP, v1P, v2P, b, ti, ui, sO, mC, tC, bp, tbl, xPt, v1, v2, rfl,
    hv, hb, hvM, ha, hti, hui, hsD, hsH, hmC, htC, htb⟩
  exact ⟨c, xP, v1P, v2P, b, ti, ui, sO, mC, tC, bp, tbl, xPt, v1, v2, rfl, hv,
    bstarBaseMemOk_frameFalse hfr hb, t3SlotVecMemOk_frameFalse hfr hvM,
    ha, hti, hui, hsD, hsH, hmC, htC, htb⟩

theorem t3CheckSlotPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : T3CheckSlotPre cfg m.mem args) :
    T3CheckSlotPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨c, xP, v1P, v2P, b, ti, ui, sO, mC, tC, bp, tbl, xPt, v1, v2, rfl,
    hv, hb, hvM, ha, hti, hui, hsD, hsH, hmC, htC, htb⟩
  exact ⟨c, xP, v1P, v2P, b, ti, ui, sO, mC, tC, bp, tbl, xPt, v1, v2, rfl, hv,
    bstarBaseMemOk_callPush hb, t3SlotVecMemOk_callPush hvM, ha, hti, hui, hsD, hsH,
    hmC, htC, htb⟩

theorem t3CheckSlotPost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : T3CheckSlotPost cfg dataBits witBits m1.mem args m2.mem res) :
    T3CheckSlotPost cfg dataBits witBits m0.mem args m2.mem res := by
  rcases hpost with ⟨c, xP, v1P, v2P, b, ti, ui, sO, mC, tC, v, rfl, hres, hvlt, hv⟩
  refine ⟨c, xP, v1P, v2P, b, ti, ui, sO, mC, tC, v, rfl, hres, hvlt,
    fun bp tbl xPt v1 v2 hval hb0 hvM0 haE hti hui hsD hsH htb => ?_⟩
  exact hv bp tbl xPt v1 v2 hval
    (bstarBaseMemOk_frameFalse h01 hb0) (t3SlotVecMemOk_frameFalse h01 hvM0)
    haE hti hui hsD hsH htb

private theorem t3ZeroPref_false_mono (witBits : ℕ → Bool) (wLen pOff : ℕ) :
    ∀ {k n : ℕ}, k ≤ n → t3ZeroPref witBits wLen pOff k = false →
      t3ZeroPref witBits wLen pOff n = false := by
  intro k n hkn hk
  induction hkn with
  | refl => exact hk
  | step _ ih => rw [t3ZeroPref_succ, ih, Bool.false_and]

private theorem t3_bud_add (sLen s0Len Δ0 extra memBud req : ℕ)
    (hs : sLen ≤ s0Len + Δ0) (hm : s0Len + memBud ≤ req)
    (hle : Δ0 + extra ≤ memBud) : sLen + extra ≤ req := by
  omega

private theorem cs_zero_step_le (d D Δ0 : ℕ) (hd : d < D) (hΔ : Δ0 ≤ d * 100 + 66) :
    Δ0 + 24 ≤ (d + 1) * 100 ∧ Δ0 + 35 ≤ (D + 1) * 100 := by
  rw [Nat.succ_mul]
  have h1 := Nat.mul_le_mul_right 100 hd
  rw [Nat.succ_mul] at h1
  constructor <;> omega

private theorem cs_memFrame_fromOrig {M fp K : ℕ} {orig s0 s : MiniState}
    (hfr0 : MemFrame M (fun _ => False) orig s0)
    (hfr : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s0 s) :
    MemFrame M (fun a => fp ≤ a ∧ a < fp + K) orig s :=
  ⟨le_trans hfr0.1 hfr.1, fun a ha hnot hne => by
    rw [hfr.2 a (lt_of_lt_of_le ha hfr0.1) hnot hne, hfr0.2 a ha (fun f => f) hne]⟩

private theorem csZeroCheck_execOk {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap : ℕ} {bp : BStarParams}
    {storedTbl : Array (Array Bool)}
    (hbp : bp.Valid cfg) (hb : BStarBaseMemOk cfg orig.mem cfgPtr bp storedTbl)
    (horigFp : orig.mem.length ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hsD : slotOff + 1 + bp.D < 2 ^ cfg.W)
    (hpre : ∀ s Δ, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 20) s0 s →
      s.mem.length ≤ s0.mem.length + Δ → Δ ≤ (bp.D + 1) * 100 + 100 →
      s.mem.length + 80 ≤ cfg.maxMem) :
    MiniStateOk lib csZeroCheckProg cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          0 0 0 0 0 0 0 0 0 0) vs cs 20 s)
      (fun s => FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D bp.D
          (if t3ZeroPref witBits cfg.wLen (slotOff + 1) bp.D then 1 else 0)
          0 0 0 0 0 0 0) vs cs ((bp.D + 1) * 100 + 100) s ∨
        ∃ d, d ≤ bp.D ∧ t3ZeroPref witBits cfg.wLen (slotOff + 1) bp.D = false ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 0 0 0 0 0 0 0 0)
            vs cs ((bp.D + 1) * 100 + 100) s)
      ((bp.D + 1) * 60 + 80) := by
  have hDW : bp.D < 2 ^ cfg.W := hbp.2.2.2.2.2.2.2.2.2.2.2.2.1
  let S1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
        bp.D 0 0 0 0 0 0 0 0 0) vs cs 50 s
  let S2 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
        bp.D 0 0 0 0 0 0 0 0 0) vs cs 62 s
  let S3 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
        bp.D 0 1 0 0 0 0 0 0 0) vs cs 74 s
  let loadD := csLoadBp 5
  let S0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
        0 0 0 0 0 0 0 0 0 0) vs cs 20 s
  have hS1 : MiniStateOk lib (seqMini (loadD.compile 0) (setLocalProg 0 18))
      cfg dataBits witBits S0 S1 20 :=
    miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
      (by have : loadD.timeCost ≤ 12 := (by decide); omega)
      (miniStateOk_setVar (i := 18) (e := loadD) (P := S0) (Q := S1) (Δ := 20)
        (envOf := readEnv fp 20)
        (fun s hf => by
          have hbS := bstarBaseMemOk_frame (hfr := cs_memFrame_fromOrig hfr0 hf.2.1)
            (fun x hx ⟨h1, _⟩ => by omega) hb
          have h5 := hbS.2.2.2.1 5 (by decide)
          have h5W : (5 : ℕ) < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
            (Nat.pow_le_pow_right (by decide) cfg.hW5)
          have hc5W : cfgPtr + 5 < 2 ^ cfg.W := by have := hbS.1; omega
          have hmD : loadD.memCost ≤ 14 := by decide
          have hsL : loadD.safe cfg witBits s.mem (readEnv fp 20 s) := by
            rw [miniFrameOk_readEnv_eq hf.1]
            exact ⟨⟨Or.inl rfl, trivial, h5W, hc5W⟩, h5.1, h5.2.1⟩
          rw [miniFrameOk_readEnv_eq hf.1] at hsL ⊢
          exact ⟨hf, hsL, by
            have := hpre s 20 hf.2.1 hf.2.2 (by omega); omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          have hbS := bstarBaseMemOk_frame (hfr := cs_memFrame_fromOrig hfr0 hf.2.1)
            (fun x hx ⟨h1, _⟩ => by omega) hb
          have hevD : loadD.eval cfg witBits s.mem
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                0 0 0 0 0 0 0 0 0 0) = bp.D :=
            (hbS.2.2.2.1 5 (by decide)).2.2
          rw [hevD, csEnv_upd.1] at hf'
          have hmD : loadD.memCost ≤ 14 := by decide
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS2 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0) (setLocalProg 0 19))
      cfg dataBits witBits S1 S2 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 19) (e := (MiniExpr.const 0 : MiniExpr 20)) (envOf := readEnv fp 20)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm0 : (MiniExpr.const 0 : MiniExpr 20).memCost = 2 := rfl
          exact ⟨hf, Nat.two_pow_pos _,
            by have := hpre s 50 hf.2.1 hf.2.2 (by omega); omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1, csEnv_upd.2.1] at hf'
          have hm0 : (MiniExpr.const 0 : MiniExpr 20).memCost = 2 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS3 : MiniStateOk lib
      (seqMini ((MiniExpr.const 1 : MiniExpr 20).compile 0) (setLocalProg 0 10))
      cfg dataBits witBits S2 S3 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 10) (e := (MiniExpr.const 1 : MiniExpr 20)) (envOf := readEnv fp 20)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm1 : (MiniExpr.const 1 : MiniExpr 20).memCost = 2 := rfl
          have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
            (Nat.pow_le_pow_right (by decide) cfg.hW5)
          exact ⟨hf, h1W, by have := hpre s 62 hf.2.1 hf.2.2 (by omega); omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            csEnv_upd.2.2.1] at hf'
          have hm1 : (MiniExpr.const 1 : MiniExpr 20).memCost = 2 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  let Inv : MiniState → Prop := fun s =>
    ∃ ok d, d ≤ bp.D ∧ ok < 2 ∧ (ok = 1 ↔ t3ZeroPref witBits cfg.wLen (slotOff + 1) d = true) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D d ok 0 0 0 0 0 0 0)
        vs cs (74 + d * 100) s
  let BodyPre : MiniState → Prop := fun s =>
    ∃ d, d < bp.D ∧ t3ZeroPref witBits cfg.wLen (slotOff + 1) d = true ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D d 1 0 0 0 0 0 0 0)
        vs cs (74 + d * 100 + 28) s
  let PostLoop : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D bp.D
        (if t3ZeroPref witBits cfg.wLen (slotOff + 1) bp.D then 1 else 0) 0 0 0 0 0 0 0)
      vs cs ((bp.D + 1) * 100 + 100) s ∨
    ∃ d, d ≤ bp.D ∧ t3ZeroPref witBits cfg.wLen (slotOff + 1) bp.D = false ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D d 0 0 0 0 0 0 0 0)
        vs cs ((bp.D + 1) * 100 + 100) s
  let Var : MiniState → ℕ := fun s =>
    if readEnv fp 20 s 10 = 0 then 0 else bp.D - readEnv fp 20 s 19
  let condZ : MiniExpr 20 := .bin .band (.var 10) (.bin .lt (.var 19) (.var 18))
  let wExpr : MiniExpr 20 :=
    .bin .eq (.witBit (.bin .add (.bin .add (.var 7) (.const 1)) (.var 19))) (.const 0)
  let chk := seqMini (wExpr.compile 0) (setLocalProg 0 10)
  let incD := seqMini ((MiniExpr.bin .add (.var 19) (.const 1) : MiniExpr 20).compile 0)
    (setLocalProg 0 19)
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hStep1 : ∀ d, d < bp.D →
      MiniStateOk lib chk cfg dataBits witBits
        (fun s => t3ZeroPref witBits cfg.wLen (slotOff + 1) d = true ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D d 1 0 0 0 0 0 0 0)
            vs cs (74 + d * 100 + 28) s)
        (fun s => ∃ ok', ok' < 2 ∧
          (ok' = 1 ↔ t3ZeroPref witBits cfg.wLen (slotOff + 1) (d + 1) = true) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d ok' 0 0 0 0 0 0 0)
            vs cs (74 + d * 100 + 66) s) 20 := by
    intro d hd
    refine miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
      (by have : wExpr.timeCost ≤ 14 := (by decide); omega)
      (miniStateOk_setVar (i := 10) (e := wExpr) (envOf := readEnv fp 20)
        (fun s ⟨_, hf⟩ => by
          have hmW : wExpr.memCost ≤ 28 := by decide
          have h7 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 1 0 0 0 0 0 0 0 7 = slotOff := rfl
          have h19 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 1 0 0 0 0 0 0 0 19 = d := rfl
          have hsW : wExpr.safe cfg witBits s.mem (readEnv fp 20 s) := by
            rw [miniFrameOk_readEnv_eq hf.1]
            exact ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp],
              trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [h7]; omega⟩,
              trivial,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [h7, h19]; omega⟩,
              Nat.two_pow_pos _, trivial⟩
          rw [miniFrameOk_readEnv_eq hf.1] at hsW ⊢
          have hdm := cs_zero_step_le d bp.D (d * 100 + 28) hd (by omega)
          have hbd := hpre s (74 + d * 100 + 28) hf.2.1 hf.2.2 (by omega)
          exact ⟨hf, hsW, by omega⟩)
        (fun s s' ⟨ht0, hf⟩ hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1,
            csEnv_upd.2.2.1] at hf'
          have h7 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 1 0 0 0 0 0 0 0 7 = slotOff := rfl
          have h19 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 1 0 0 0 0 0 0 0 19 = d := rfl
          have hevW : wExpr.eval cfg witBits s.mem
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.D d 1 0 0 0 0 0 0 0) =
              if (if slotOff + 1 + d < cfg.wLen then witBits (slotOff + 1 + d) else false)
                = false then 1 else 0 := by
            dsimp only [wExpr, MiniExpr.eval, miniBinEval]; simp only [h7, h19]
            by_cases hlt : slotOff + 1 + d < cfg.wLen
            · cases witBits (slotOff + 1 + d) <;> simp [hlt]
            · simp [hlt]
          have hlt2 : (if (if slotOff + 1 + d < cfg.wLen then witBits (slotOff + 1 + d)
              else false) = false then 1 else 0) < 2 := by split_ifs <;> decide
          have hiff : (if (if slotOff + 1 + d < cfg.wLen then witBits (slotOff + 1 + d)
              else false) = false then 1 else 0) = 1 ↔
              t3ZeroPref witBits cfg.wLen (slotOff + 1) (d + 1) = true := by
            rw [t3ZeroPref_succ, ht0, Bool.true_and]
            simp only [Nat.add_assoc]
            by_cases hlt : slotOff + (1 + d) < cfg.wLen
            · cases witBits (slotOff + (1 + d)) <;> simp [hlt]
            · simp [hlt]
          have hmW : wExpr.memCost ≤ 28 := by decide
          rw [hevW] at hf'
          exact ⟨_, hlt2, hiff, hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hStep2 : ∀ d, d < bp.D →
      MiniStateOk lib incD cfg dataBits witBits
        (fun s => ∃ ok', ok' < 2 ∧
          (ok' = 1 ↔ t3ZeroPref witBits cfg.wLen (slotOff + 1) (d + 1) = true) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d ok' 0 0 0 0 0 0 0)
            vs cs (74 + d * 100 + 66) s)
        (fun s => ∃ ok', ok' < 2 ∧
          (ok' = 1 ↔ t3ZeroPref witBits cfg.wLen (slotOff + 1) (d + 1) = true) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D (d + 1) ok' 0 0 0 0 0 0 0)
            vs cs (74 + (d + 1) * 100) s) 18 := by
    intro d hd
    let incE : MiniExpr 20 := .bin .add (.var 19) (.const 1)
    let PStep2 : MiniState → Prop := fun s => ∃ ok', ok' < 2 ∧
      (ok' = 1 ↔ t3ZeroPref witBits cfg.wLen (slotOff + 1) (d + 1) = true) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D d ok' 0 0 0 0 0 0 0)
        vs cs (74 + d * 100 + 66) s
    let QStep2 : MiniState → Prop := fun s => ∃ ok', ok' < 2 ∧
      (ok' = 1 ↔ t3ZeroPref witBits cfg.wLen (slotOff + 1) (d + 1) = true) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.D (d + 1) ok' 0 0 0 0 0 0 0)
        vs cs (74 + (d + 1) * 100) s
    let hAll : MiniStateOk lib incD cfg dataBits witBits PStep2 QStep2 18 :=
      miniStateOk_mono (c' := 18) (fun _ h => h) (fun _ h => h)
        (by have : incE.timeCost ≤ 12 := (by decide); omega)
        (miniStateOk_setVar (i := 19) (e := incE) (P := PStep2) (Q := QStep2)
          (Δ := 74 + d * 100 + 66) (envOf := readEnv fp 20)
          (fun s ⟨ok', _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmI : incE.memCost ≤ 14 := by decide
            have hdW : d + 1 < 2 ^ cfg.W := lt_of_le_of_lt hd hDW
            have hsI : incE.safe cfg witBits s.mem
                (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                  bp.D d ok' 0 0 0 0 0 0 0) :=
              ⟨by simp [isMiniBinOp], trivial, h1W,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, csEnv]; exact hdW⟩
            have hdm := cs_zero_step_le d bp.D (d * 100 + 66) hd (by omega)
            have hbd := hpre s (74 + d * 100 + 66) hf.2.1 hf.2.2 (by omega)
            exact ⟨hf, hsI, by omega⟩)
          (fun s s' ⟨ok', hok, hiff, hf⟩ hf' _ => by
            rw [miniFrameOk_readEnv_eq hf.1, csEnv_upd.2.1] at hf'
            have hmI : incE.memCost ≤ 14 := by decide
            have hstep := (cs_zero_step_le d bp.D (d * 100 + 66) hd (by omega)).1
            refine ⟨ok', hok, hiff, hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
    exact fun {_} hext => hAll hext
  have hIter : ∀ d, d < bp.D →
      MiniStateOk lib (seqMini chk incD) cfg dataBits witBits
        (fun s => t3ZeroPref witBits cfg.wLen (slotOff + 1) d = true ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D d 1 0 0 0 0 0 0 0)
            vs cs (74 + d * 100 + 28) s)
        (fun s => ∃ ok', ok' < 2 ∧
          (ok' = 1 ↔ t3ZeroPref witBits cfg.wLen (slotOff + 1) (d + 1) = true) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D (d + 1) ok' 0 0 0 0 0 0 0)
            vs cs (74 + (d + 1) * 100) s) 38 :=
    fun d hd => miniStateOk_seq (hStep1 d hd) (hStep2 d hd)
  let hW : MiniExecBlockOk lib (whileMini (condZ.compile 0) (seqMini chk incD))
      cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condZ.timeCost + 38 + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 20) condZ 38 vs cs
      (fun s ⟨ok, d, hd, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : condZ.memCost ≤ 28 := by decide
        have hdl : d * 100 ≤ bp.D * 100 := Nat.mul_le_mul_right 100 hd
        have hbd := hpre s (74 + d * 100) hf.2.1 hf.2.2 (by rw [Nat.succ_mul]; omega)
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], trivial, trivial,
          trivial⟩, trivial⟩, by omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW ⟨d, hd, hp, hf⟩ hcontW => by
        have hvar0 : Var msW = bp.D - d := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter d hd hextW hcW hrelW hlenW hpcW ⟨hp, hf⟩
          fun s1 hpc1 ⟨ok', hok', hiff', hf1⟩ => by
            have hvar1 : Var s1 = if ok' = 0 then 0 else bp.D - (d + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            have hdec : Var s1 < Var msW := by rw [hvar1, hvar0]; split_ifs <;> omega
            exact hcontW s1 hpc1 ⟨⟨ok', d + 1, hd, hok', hiff', hf1⟩, hdec⟩)
      (fun s s1 ⟨ok, d, hd, hok, hiff, hf⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hmc : condZ.memCost ≤ 28 := by decide
        have hdl : d * 100 ≤ bp.D * 100 := Nat.mul_le_mul_right 100 hd
        have hfin : 74 + d * 100 + condZ.memCost ≤ (bp.D + 1) * 100 + 100 := by
          rw [Nat.succ_mul]; omega
        have hf1' : FrameInv cfg Mut dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D d ok 0 0 0 0 0 0 0)
            vs cs ((bp.D + 1) * 100 + 100) s1 :=
          ⟨hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩
        by_cases hok0 : ok = 0
        · subst hok0
          have hf0' : t3ZeroPref witBits cfg.wLen (slotOff + 1) d = false := by
            by_contra ht
            exact absurd (hiff.mpr (Bool.eq_true_of_not_eq_false ht)) (by decide)
          exact Or.inr ⟨d, hd, t3ZeroPref_false_mono witBits cfg.wLen (slotOff + 1) hd hf0', hf1'⟩
        · have hok1 : ok = 1 := by omega
          subst hok1
          have h10 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 1 0 0 0 0 0 0 0 10 = 1 := rfl
          have h18 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 1 0 0 0 0 0 0 0 18 = bp.D := rfl
          have h19 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 1 0 0 0 0 0 0 0 19 = d := rfl
          have hge : bp.D ≤ d := by
            by_contra hn
            have hlt : d < bp.D := by omega
            have hevZ : condZ.eval cfg witBits s.mem
                (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                  bp.D d 1 0 0 0 0 0 0 0) = 1 := by
              let env := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.D d 1 0 0 0 0 0 0 0
              have h10' : (MiniExpr.var 10 : MiniExpr 20).eval cfg witBits s.mem env = 1 := rfl
              have h18' : (MiniExpr.var 18 : MiniExpr 20).eval cfg witBits s.mem env = bp.D := rfl
              have h19' : (MiniExpr.var 19 : MiniExpr 20).eval cfg witBits s.mem env = d := rfl
              dsimp only [condZ]; rw [MiniExpr.eval]; dsimp only [miniBinEval]
              rw [h10', MiniExpr.eval]; dsimp only [miniBinEval]; rw [h19', h18']
              simp [hlt]
            rw [hevZ] at hcz; cases hcz
          have heq : d = bp.D := by omega
          subst heq
          have htrue : t3ZeroPref witBits cfg.wLen (slotOff + 1) bp.D = true := hiff.mp rfl
          dsimp only [PostLoop]; rw [htrue]; exact Or.inl hf1')
      (fun s s1 ⟨ok, d, hd, hok, hiff, hf⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hok1 : ok = 1 := by
          by_contra hne
          have hok0 : ok = 0 := by omega
          subst hok0
          have hevZ : condZ.eval cfg witBits s.mem
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.D d 0 0 0 0 0 0 0 0) = 0 := by
            let env := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 0 0 0 0 0 0 0 0
            have h10' : (MiniExpr.var 10 : MiniExpr 20).eval cfg witBits s.mem env = 0 := rfl
            have h18' : (MiniExpr.var 18 : MiniExpr 20).eval cfg witBits s.mem env = bp.D := rfl
            have h19' : (MiniExpr.var 19 : MiniExpr 20).eval cfg witBits s.mem env = d := rfl
            dsimp only [condZ]; rw [MiniExpr.eval]; dsimp only [miniBinEval]
            rw [h10', MiniExpr.eval]; dsimp only [miniBinEval]; rw [h19', h18']
            by_cases hlt : d < bp.D <;> simp [hlt]
          exact hcnz hevZ
        subst hok1
        have hlt : d < bp.D := by
          by_contra hn
          have hevZ : condZ.eval cfg witBits s.mem
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.D d 1 0 0 0 0 0 0 0) = 0 := by
            let env := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.D d 1 0 0 0 0 0 0 0
            have h10' : (MiniExpr.var 10 : MiniExpr 20).eval cfg witBits s.mem env = 1 := rfl
            have h18' : (MiniExpr.var 18 : MiniExpr 20).eval cfg witBits s.mem env = bp.D := rfl
            have h19' : (MiniExpr.var 19 : MiniExpr 20).eval cfg witBits s.mem env = d := rfl
            dsimp only [condZ]; rw [MiniExpr.eval]; dsimp only [miniBinEval]
            rw [h10', MiniExpr.eval]; dsimp only [miniBinEval]; rw [h19', h18']
            simp [hn]
          exact hcnz hevZ
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        have hmc : condZ.memCost ≤ 28 := by decide
        exact ⟨⟨d, hlt, hiff.mp rfl, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨_, d, hd, _, _, hf⟩ => by
        have hdl : d * 100 ≤ bp.D * 100 := Nat.mul_le_mul_right 100 hd
        have hbd := hpre s' (74 + d * 100) hf.2.1 hf.2.2 (by rw [Nat.succ_mul]; omega)
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p ⟨d, hd, hp, hf⟩ => ⟨d, hd, hp, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨ok, d, hd, hok, hiff, hf⟩ => ⟨ok, d, hd, hok, hiff, frameInv_with_pc p hf⟩)
      (fun _ p h => h.elim
        (fun hf => Or.inl (frameInv_with_pc p hf))
        (fun ⟨d, hd, hp, hf⟩ => Or.inr ⟨d, hd, hp, frameInv_with_pc p hf⟩))
      (fun s ⟨d, hd, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hd)
  have hW' : MiniStateOk lib (whileMini (condZ.compile 0) (seqMini chk incD)) cfg dataBits
      witBits S3 PostLoop ((bp.D + 1) * 60 + 20) :=
    miniExecBlockOk_mono
      (fun s hf => ⟨1, 0, Nat.zero_le _, by decide, by simp [t3ZeroPref], hf⟩)
      (fun _ _ _ h => h)
      (fun s hf => by
        have hvar : Var s = bp.D := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        have hct : condZ.timeCost ≤ 20 := by decide
        rw [hvar]
        exact le_trans (Nat.mul_le_mul_left _ (by omega : condZ.timeCost + 38 + 2 ≤ 60))
          (Nat.le_add_right _ 20))
      hW
  have hAll : MiniStateOk lib csZeroCheckProg cfg dataBits witBits S0 PostLoop
      ((bp.D + 1) * 60 + 80) :=
    miniStateOk_mono (c' := (bp.D + 1) * 60 + 80) (fun _ h => h) (fun _ h => h)
      (by omega) (miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hS3 hW')))
  exact fun {_} hext => hAll hext

private theorem csZeroCheckRet_execOk {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap : ℕ} {bp : BStarParams}
    {storedTbl : Array (Array Bool)}
    (hbp : bp.Valid cfg) (hb : BStarBaseMemOk cfg orig.mem cfgPtr bp storedTbl)
    (horigFp : orig.mem.length ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hsD : slotOff + 1 + bp.D < 2 ^ cfg.W)
    (hBound : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (hnotW : ¬ (slotOff < cfg.wLen ∧ witBits slotOff = true))
    (hmmBud : s0.mem.length + csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT ≤ cfg.maxMem) :
    MiniStateOk lib
      (seqMini csZeroCheckProg
        (seqMini ((MiniExpr.var 10 : MiniExpr 20).compile 0) freeFrameProg))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          0 0 0 0 0 0 0 0 0 0) vs cs 10 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 20) s0 s' ∧
        s'.mem.length + 10 ≤ s0.mem.length + csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT ∧
        T3CheckSlotPost cfg dataBits witBits s0.mem
          [cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap] s'.mem res)
      ((bp.D + 1) * 60 + 100) := by
  let MidZ : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.D bp.D
        (if t3ZeroPref witBits cfg.wLen (slotOff + 1) bp.D then 1 else 0)
        0 0 0 0 0 0 0) vs cs ((bp.D + 1) * 100 + 100) s ∨
    ∃ d, d ≤ bp.D ∧ t3ZeroPref witBits cfg.wLen (slotOff + 1) bp.D = false ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.D d 0 0 0 0 0 0 0 0)
        vs cs ((bp.D + 1) * 100 + 100) s
  have hZ : MiniStateOk lib csZeroCheckProg cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          0 0 0 0 0 0 0 0 0 0) vs cs 10 s)
      MidZ ((bp.D + 1) * 60 + 80) :=
    miniStateOk_mono (c' := (bp.D + 1) * 60 + 80)
      (fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩) (fun _ h => h) le_rfl
      (csZeroCheck_execOk hbp hb horigFp hfr0 hsD fun s Δ _ hs hΔ => by
        have hmm := hmmBud; dsimp only [csBodyMem] at hmm; omega)
  let retE : MiniExpr 20 := .var 10
  have hR : MiniStateOk lib (seqMini ((MiniExpr.var 10 : MiniExpr 20).compile 0) freeFrameProg)
      cfg dataBits witBits MidZ
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 20) s0 s' ∧
        s'.mem.length + 10 ≤ s0.mem.length + csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT ∧
        T3CheckSlotPost cfg dataBits witBits s0.mem
          [cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap] s'.mem res)
      15 :=
    miniStateOk_mono (c' := 15) (fun _ h => h)
      (fun _ ⟨res, hm, hf, hml, hp⟩ => ⟨res, hm, hf, by
        have hmR : (MiniExpr.var 10 : MiniExpr 20).memCost = 8 := rfl
        have hmm := hmmBud; dsimp only [csBodyMem] at hmm hml ⊢; omega, hp⟩)
      (by have : (MiniExpr.var 10 : MiniExpr 20).timeCost = 4 := rfl; omega)
      (miniStateOk_returnExpr (Mut := Mut) (K := 20) (envOf := readEnv fp 20)
        (Δ := (bp.D + 1) * 100 + 100)
        (PostMem := T3CheckSlotPost cfg dataBits witBits)
        (args := [cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap])
        hBound
        (fun s hmid => by
          have hmR : (MiniExpr.var 10 : MiniExpr 20).memCost = 8 := rfl
          have hmm := hmmBud; dsimp only [csBodyMem] at hmm
          rcases hmid with hf | ⟨_, _, _, hf⟩ <;>
          · rw [miniFrameOk_readEnv_eq hf.1]
            exact ⟨hf, trivial, by have := hf.2.2; omega⟩)
        (fun s s' hmid _ _ => by
          have hevR : retE.eval cfg witBits s.mem (readEnv fp 20 s) =
              if t3ZeroPref witBits cfg.wLen (slotOff + 1) bp.D then 1 else 0 := by
            rcases hmid with hf | ⟨_, _, hzf, hf⟩
            · rw [miniFrameOk_readEnv_eq hf.1]; rfl
            · rw [miniFrameOk_readEnv_eq hf.1, hzf]; rfl
          rw [hevR]
          have hb0 := bstarBaseMemOk_frameFalse hfr0 hb
          refine ⟨cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap,
            _, rfl, rfl, by split_ifs <;> decide,
            fun bp1 _ _ _ _ _ hb1 _ _ _ _ _ _ _ => by
              obtain rfl := bstarParams_eq_of_base hb0 hb1
              simp only [t3CheckSlotSpec, if_neg hnotW]⟩))
  have hAll : MiniStateOk lib
      (seqMini csZeroCheckProg
        (seqMini ((MiniExpr.var 10 : MiniExpr 20).compile 0) freeFrameProg))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          0 0 0 0 0 0 0 0 0 0) vs cs 10 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 20) s0 s' ∧
        s'.mem.length + 10 ≤ s0.mem.length + csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT ∧
        T3CheckSlotPost cfg dataBits witBits s0.mem
          [cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap] s'.mem res)
      ((bp.D + 1) * 60 + 100) :=
    miniStateOk_mono (c' := (bp.D + 1) * 60 + 100) (fun _ h => h) (fun _ h => h)
      (by omega) (miniStateOk_seq hZ hR)
  exact fun {_} hext => hAll hext

private theorem memFrame_refl_t3 (M : ℕ) (Mut : ℕ → Prop) (s : MiniState) :
    MemFrame M Mut s s :=
  ⟨le_rfl, fun _ _ _ _ => rfl⟩

private theorem add2_le_assoc (d a b bound : ℕ) (h : a + b ≤ bound) :
    d + a + b ≤ d + bound := by omega

private theorem add3_le_assoc (d a b c bound : ℕ) (h : a + (b + c) ≤ bound) :
    d + a + b + c ≤ d + bound := by omega

private theorem add4_le_assoc (d a b c e bound : ℕ) (h : a + (b + c + e) ≤ bound) :
    d + a + b + c + e ≤ d + bound := by omega

private theorem add5_le_assoc (d a b c e f bound : ℕ) (h : a + (b + c + e + f) ≤ bound) :
    d + a + b + c + e + f ≤ d + bound := by omega

private theorem bd_mem_max {l s0 Δ extra bud maxM : ℕ}
    (hl : l ≤ s0 + Δ) (hd : Δ + extra ≤ bud) (hm : s0 + bud ≤ maxM) :
    l + extra ≤ maxM := by omega

private theorem bd_mem2_max {l s0 Δ a b bud maxM : ℕ}
    (hl : l ≤ s0 + Δ) (hd : Δ + a + b ≤ bud) (hm : s0 + bud ≤ maxM) :
    l + a + b ≤ maxM := by omega

private theorem bd_mem3_max {l s0 Δ a b c bud maxM : ℕ}
    (hl : l ≤ s0 + Δ) (hd : Δ + a + b + c ≤ bud) (hm : s0 + bud ≤ maxM) :
    l + a + b + c ≤ maxM := by omega

private theorem bd_post1 {l s0 Δ a Δ' : ℕ}
    (hl : l ≤ s0 + (Δ + a)) (hd : Δ + a ≤ Δ') : l ≤ s0 + Δ' := by omega

private theorem bd_post2 {l s0 Δ a b Δ' : ℕ}
    (hl : l ≤ s0 + (Δ + a + b)) (hd : Δ + a + b ≤ Δ') : l ≤ s0 + Δ' := by omega

private theorem bd_post3 {l s0 Δ a b c Δ' : ℕ}
    (hl : l ≤ s0 + (Δ + a + b + c)) (hd : Δ + a + b + c ≤ Δ') : l ≤ s0 + Δ' := by omega

private theorem bd_post3_assoc {l s0 Δ a b c Δ' : ℕ}
    (hl : l ≤ s0 + Δ + a + b + c) (hd : Δ + a + b + c ≤ Δ') : l ≤ s0 + Δ' := by omega

private theorem bd_add3_pull {l s0 Δ a b c : ℕ} (hl : l ≤ s0 + Δ) :
    l + a + b + c ≤ s0 + (Δ + a + b + c) := by omega

private theorem cs_y_gmem_110 (gMem : ℕ) : 20 + (gMem + 90) ≤ gMem + 110 := by omega

private theorem cs_y_gmem_200 (gMem : ℕ) : gMem + 110 + (gMem + 90) ≤ 2 * gMem + 200 := by omega

private theorem cs_idx_bd_off (m : ℕ) :
    2 * (5 + 4 + 14 * 4 + (m * 370 + 360)) + (m + 1) * csBitStepMem + 280 + (14 + 10) ≤
      csIdxStepMem m := by
  dsimp only [csIdxStepMem]; omega

private theorem cs_bstar_step3 (c m : ℕ) (hc : c ≤ 50) :
    70 + c + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 12 ≤ m * 370 + 360 + 200 := by omega

private theorem cs_bstar_step4 (m a mc : ℕ) (hmc : mc ≤ 14) :
    (m * 370 + 360 + 200) + a + mc + 12 ≤ a + (m * 370 + 360) + 900 := by omega

private theorem cs_bstar_s4_post (m a mc : ℕ) (hmc : mc ≤ 14) :
    (m * 370 + 360 + 200) + a + mc + 12 ≤ a + (m * 370 + 360) + 226 := by omega

private theorem cs_bstar_s3_alloc (m a mc b D hIdx logQ wT : ℕ) (hmc : mc ≤ 14) :
    (m * 370 + 360 + 200) + a + mc + 18 ≤ csBodyMem m a b D hIdx logQ wT := by
  dsimp only [csBodyMem]; omega

private theorem cs_bstar_s4_pre (m a b D hIdx logQ wT : ℕ) :
    a + (m * 370 + 360) + 226 + 2 + 14 ≤ csBodyMem m a b D hIdx logQ wT := by
  dsimp only [csBodyMem]; omega

private theorem cs_bstar_s5_post (m a : ℕ) :
    a + (m * 370 + 360) + 226 + 2 + 10 ≤ a + (m * 370 + 360) + 240 := by omega

private theorem cs_bit_step_le (bit m Δ0 : ℕ) (hb : bit < m) (hΔ : Δ0 ≤ bit * csBitStepMem + 15) :
    Δ0 + 102 ≤ (bit + 1) * csBitStepMem + 15 ∧
      Δ0 + 20 ≤ (m + 1) * csBitStepMem := by
  dsimp only [csBitStepMem] at hΔ ⊢
  rw [Nat.succ_mul]
  have hm : bit * 120 + 120 ≤ m * 120 := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 120 hb
  omega

private theorem csWriteBits_execOk {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 sStart : MiniState} {vs cs : List ℕ}
    {yPtr a dstOff val m Δ0 : ℕ} {dstExpr valExpr : MiniExpr 20}
    {envAt : ℕ → Fin 20 → ℕ}
    (hEnv18 : ∀ r, envAt r 18 = m) (hEnv12 : ∀ r, envAt r 12 = yPtr)
    (hEnv14 : ∀ r, envAt r 14 = r)
    (hUpd14 : ∀ r r', Function.update (envAt r) 14 r' = envAt r')
    (hMut : ∀ x, yPtr ≤ x → x < yPtr + a → Mut x)
    (hyFp : fp + 20 ≤ yPtr) (hyLen : yPtr + a ≤ sStart.mem.length)
    (hdstOff : dstOff + m ≤ a) (hyW : yPtr + a < 2 ^ cfg.W) (hmW : m < 2 ^ cfg.W)
    (hdst : ∀ mem r, r < m → dstExpr.safe cfg witBits mem (envAt r) ∧
      dstExpr.eval cfg witBits mem (envAt r) = dstOff)
    (hval : ∀ mem r, r < m → valExpr.safe cfg witBits mem (envAt r) ∧
      valExpr.eval cfg witBits mem (envAt r) = val)
    (hCost : dstExpr.memCost ≤ 20 ∧ dstExpr.timeCost ≤ 15 ∧
      valExpr.memCost ≤ 12 ∧ valExpr.timeCost ≤ 10)
    (hBud : ∀ (s : MiniState) (Δ : ℕ), s.mem.length ≤ s0.mem.length + Δ →
      Δ ≤ Δ0 + (m + 1) * csBitStepMem → s.mem.length + 120 ≤ cfg.maxMem)
    (hAlloc : s0.mem.length ≤ yPtr) :
    MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var 14) (.var 18) : MiniExpr 20).compile 0)
        (seqMini (csBitStoreProg dstExpr valExpr)
          (seqMini ((MiniExpr.bin .add (.var 14) (.const 1) : MiniExpr 20).compile 0)
            (setLocalProg 0 14))))
      cfg dataBits witBits
      (fun s => MemFrame cfg.M (fun x =>
          (yPtr + dstOff ≤ x ∧ x < yPtr + dstOff + m) ∨ (fp ≤ x ∧ x < fp + 20)) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt 0) vs cs Δ0 s)
      (fun s => MemFrame cfg.M (fun x =>
          (yPtr + dstOff ≤ x ∧ x < yPtr + dstOff + m) ∨ (fp ≤ x ∧ x < fp + 20)) sStart s ∧
        (∀ bit, bit < m →
          s.mem.getD (yPtr + dstOff + bit) 0 = if val.testBit bit then 1 else 0) ∧
        FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt m) vs cs
          (Δ0 + (m + 1) * csBitStepMem) s)
      ((m + 1) * csBitStepTime) := by
  let condB : MiniExpr 20 := .bin .lt (.var 14) (.var 18)
  let incBit := seqMini ((MiniExpr.bin .add (.var 14) (.const 1) : MiniExpr 20).compile 0)
    (setLocalProg 0 14)
  let MutSub : ℕ → Prop :=
    fun x => (yPtr + dstOff ≤ x ∧ x < yPtr + dstOff + m) ∨ (fp ≤ x ∧ x < fp + 20)
  let Inv : MiniState → Prop := fun s =>
    ∃ bit, bit ≤ m ∧ MemFrame cfg.M MutSub sStart s ∧
      (∀ j, j < bit → s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs (Δ0 + bit * csBitStepMem + 15) s
  let BodyPre : MiniState → Prop := fun s =>
    ∃ bit, bit < m ∧ MemFrame cfg.M MutSub sStart s ∧
      (∀ j, j < bit → s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs
        (Δ0 + bit * csBitStepMem + 35) s
  let PostLoop : MiniState → Prop := fun s =>
    MemFrame cfg.M MutSub sStart s ∧
      (∀ j, j < m → s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt m) vs cs (Δ0 + (m + 1) * csBitStepMem) s
  let Var : MiniState → ℕ := fun s => m - readEnv fp 20 s 14
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hStep1 : ∀ bit, bit < m →
      MiniStateOk lib (csBitStoreProg dstExpr valExpr) cfg dataBits witBits
        (fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit → s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs
            (Δ0 + bit * csBitStepMem + 35) s)
        (fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit + 1 → s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs
            (Δ0 + bit * csBitStepMem + 102) s) 43 := by
    intro bit hb
    let bitVal : MiniExpr 20 := .bin .band (.bin .shr valExpr (.var 14)) (.const 1)
    let addrE : MiniExpr 20 := .bin .add (.bin .add (.var 12) dstExpr) (.var 14)
    let hAll : MiniStateOk lib (csBitStoreProg dstExpr valExpr) cfg dataBits witBits
        (fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit →
            s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs
            (Δ0 + bit * csBitStepMem + 35) s)
        (fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit + 1 →
            s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs
            (Δ0 + bit * csBitStepMem + 102) s) 43 :=
      miniStateOk_mono (c' := 43) (fun _ h => h) (fun _ h => h)
      (by
        have haT : addrE.timeCost = dstExpr.timeCost + 10 := by
          dsimp only [addrE, MiniExpr.timeCost]; omega
        have hvT : bitVal.timeCost = valExpr.timeCost + 7 := rfl
        omega)
      (miniStateOk_store (addrE := addrE) (valE := bitVal) (envOf := readEnv fp 20)
        (P := fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit → s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs
            (Δ0 + bit * csBitStepMem + 35) s)
        (Q := fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit + 1 →
            s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs
            (Δ0 + bit * csBitStepMem + 102) s)
        (Δ := Δ0 + bit * csBitStepMem + 35)
        (fun s ⟨hfrS, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hdS := hdst s.mem bit hb
          have hvS := hval s.mem bit hb
          have haM : addrE.memCost ≤ 40 := by dsimp only [addrE, MiniExpr.memCost]; omega
          have hvM : bitVal.memCost ≤ 26 := by dsimp only [bitVal, MiniExpr.memCost]; omega
          have hV12 : (MiniExpr.var 12 : MiniExpr 20).eval cfg witBits s.mem (envAt bit) =
              yPtr := hEnv12 bit
          have hV14 : (MiniExpr.var 14 : MiniExpr 20).eval cfg witBits s.mem (envAt bit) =
              bit := hEnv14 bit
          have hEv1 : (MiniExpr.bin .add (.var 12) dstExpr).eval cfg witBits s.mem (envAt bit) =
              yPtr + dstOff := by
            rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [hV12, hdS.2]
          have hsA : addrE.safe cfg witBits s.mem (envAt bit) :=
            ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, hdS.1, by
              dsimp only [MiniBinSafe]; rw [hV12, hdS.2]; omega⟩,
              trivial, by
                dsimp only [MiniBinSafe]; rw [hEv1, hV14]; omega⟩
          have hsV : bitVal.safe cfg witBits s.mem (envAt bit) :=
            ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], hvS.1, trivial, trivial⟩, h1W, trivial⟩
          have hevA : addrE.eval cfg witBits s.mem (envAt bit) = yPtr + dstOff + bit := by
            rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [hEv1, hV14]
          rw [hevA]
          have hStepB : bit * csBitStepMem + 35 ≤ (m + 1) * csBitStepMem := by
            have h1 := Nat.mul_le_mul_right csBitStepMem (Nat.le_of_lt hb)
            dsimp only [csBitStepMem] at h1 ⊢; rw [Nat.succ_mul]; omega
          have hbd := hBud s (Δ0 + bit * csBitStepMem + 35) hf.2.2 (by omega)
          have hySL : yPtr + dstOff + bit < s.mem.length :=
            lt_of_lt_of_le (by omega) (le_trans hyLen hfrS.1)
          have hnotFp : ¬ (fp ≤ yPtr + dstOff + bit ∧ yPtr + dstOff + bit < fp + 20) := by omega
          exact ⟨hf, hsA, hsV, by omega, hMut _ (by omega) (by omega), hnotFp,
            by omega, hySL⟩)
        (fun s s' ⟨hfrS, hmem, hf⟩ hf' hml' hpres hset => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hset
          have hV12 : (MiniExpr.var 12 : MiniExpr 20).eval cfg witBits s.mem (envAt bit) =
              yPtr := hEnv12 bit
          have hV14 : (MiniExpr.var 14 : MiniExpr 20).eval cfg witBits s.mem (envAt bit) =
              bit := hEnv14 bit
          have hEv1 : (MiniExpr.bin .add (.var 12) dstExpr).eval cfg witBits s.mem (envAt bit) =
              yPtr + dstOff := by
            rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [hV12, (hdst s.mem bit hb).2]
          have hevA : addrE.eval cfg witBits s.mem (envAt bit) = yPtr + dstOff + bit := by
            rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [hEv1, hV14]
          have hevV : bitVal.eval cfg witBits s.mem (envAt bit) =
              if val.testBit bit then 1 else 0 := by
            dsimp only [bitVal, MiniExpr.eval, miniBinEval]
            rw [(hval s.mem bit hb).2, hEnv14]
            exact t3_shr_and_one val bit
          rw [hevA] at hpres hset
          rw [hevV] at hset
          have hsLe : s.mem.length ≤ s'.mem.length := by
            have hltA : yPtr + dstOff + bit < s'.mem.length := getElem?_some_lt hset
            by_cases htop : yPtr + dstOff + bit + 1 = s.mem.length
            · omega
            · have hne0 : 0 < s.mem.length := by have := hf.1.2.2.1; omega
              have hltLast : s.mem.length - 1 < s.mem.length := Nat.sub_lt hne0 Nat.one_pos
              have hneM' : s.mem.length - 1 ≠ cfg.M := by
                have := hf.1.2.1; have := hf.1.2.2.1; have := cfg.minAddr_ge
                unfold MiniCfg.minAddr at *; omega
              have hEqLast := hpres (s.mem.length - 1) hltLast (by omega) hneM'
              have hsome : s'.mem[s.mem.length - 1]? =
                  some (s.mem[s.mem.length - 1]'hltLast) := by
                rw [hEqLast, List.getElem?_eq_getElem hltLast]
              have hltS := getElem?_some_lt hsome
              omega
          have hfrSub : MemFrame cfg.M MutSub sStart s' := by
            refine ⟨le_trans hfrS.1 hsLe, fun a ha hnot hne => ?_⟩
            have haS : a < s.mem.length := lt_of_lt_of_le ha hfrS.1
            have hneA : a ≠ yPtr + dstOff + bit := fun heq => hnot (Or.inl ⟨by omega, by omega⟩)
            rw [hpres a haS hneA hne, hfrS.2 a ha hnot hne]
          have hmem' : ∀ j, j < bit + 1 →
              s'.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0 := by
            intro j hj
            by_cases hjb : j = bit
            · subst hjb; rw [List.getD_eq_getElem?_getD, hset]; rfl
            · have hlt : yPtr + dstOff + j < s.mem.length :=
                lt_of_lt_of_le (by omega) (le_trans hyLen hfrS.1)
              have hneM : yPtr + dstOff + j ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hpres _ hlt (by omega) hneM,
                ← List.getD_eq_getElem?_getD, hmem j (by omega)]
          have haM : addrE.memCost ≤ 40 := by dsimp only [addrE, MiniExpr.memCost]; omega
          have hvM : bitVal.memCost ≤ 26 := by dsimp only [bitVal, MiniExpr.memCost]; omega
          exact ⟨hfrSub, hmem', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
    exact fun {_} hext => hAll hext
  have hStep2 : ∀ bit, bit < m →
      MiniStateOk lib incBit cfg dataBits witBits
        (fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit + 1 → s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs
            (Δ0 + bit * csBitStepMem + 102) s)
        (fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit + 1 → s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt (bit + 1)) vs cs
            (Δ0 + (bit + 1) * csBitStepMem + 15) s) 14 := by
    intro bit hb
    let incE : MiniExpr 20 := .bin .add (.var 14) (.const 1)
    let hAll : MiniStateOk lib incBit cfg dataBits witBits
        (fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit + 1 →
            s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt bit) vs cs
            (Δ0 + bit * csBitStepMem + 102) s)
        (fun s => MemFrame cfg.M MutSub sStart s ∧
          (∀ j, j < bit + 1 →
            s.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0) ∧
          FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt (bit + 1)) vs cs
            (Δ0 + (bit + 1) * csBitStepMem + 15) s) 14 :=
      miniStateOk_mono (c' := 14) (fun _ h => h) (fun _ h => h)
        (by have : incE.timeCost ≤ 8 := (by decide); omega)
        (miniStateOk_setVar (i := 14) (e := incE) (envOf := readEnv fp 20)
          (fun s ⟨_, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmI : incE.memCost ≤ 14 := by decide
            have hsI : incE.safe cfg witBits s.mem (envAt bit) :=
              ⟨by simp [isMiniBinOp], trivial, h1W, by
                dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hEnv14]
                exact lt_of_le_of_lt hb hmW⟩
            have hStepB : bit * csBitStepMem + 102 ≤ (m + 1) * csBitStepMem := by
              have h1 := Nat.mul_le_mul_right csBitStepMem (Nat.le_of_lt hb)
              dsimp only [csBitStepMem] at h1 ⊢; rw [Nat.succ_mul]; omega
            have hbd := hBud s (Δ0 + bit * csBitStepMem + 102) hf.2.2 (by omega)
            exact ⟨hf, hsI, by omega⟩)
          (fun s s' ⟨hfrS, hmem, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            have hevI : incE.eval cfg witBits s.mem (envAt bit) = bit + 1 := by
              dsimp only [incE, MiniExpr.eval, miniBinEval]; rw [hEnv14]
            rw [hevI, hUpd14] at hf'
            have hfrSub : MemFrame cfg.M MutSub sStart s' := by
              refine ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => ?_⟩
              have haS : a < s.mem.length := lt_of_lt_of_le ha hfrS.1
              have hnotFp : ¬ (fp ≤ a ∧ a < fp + 20) := fun hfp => hnot (Or.inr hfp)
              rw [hfr'.2 a haS hnotFp hne, hfrS.2 a ha hnot hne]
            have hmem' : ∀ j, j < bit + 1 →
                s'.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0 := by
              intro j hj
              have hlt : yPtr + dstOff + j < s.mem.length :=
                lt_of_lt_of_le (by omega) (le_trans hyLen hfrS.1)
              have hnotFp : ¬ (fp ≤ yPtr + dstOff + j ∧ yPtr + dstOff + j < fp + 20) := by omega
              have hneM : yPtr + dstOff + j ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hfr'.2 _ hlt hnotFp hneM,
                ← List.getD_eq_getElem?_getD, hmem j hj]
            have hmI : incE.memCost ≤ 14 := by decide
            have hStepNext : bit * csBitStepMem + 102 + incE.memCost + 10 ≤
                (bit + 1) * csBitStepMem + 15 := by
              dsimp only [csBitStepMem]; rw [Nat.succ_mul]; omega
            exact ⟨hfrSub, hmem', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
    exact fun {_} hext => hAll hext
  let hW : MiniExecBlockOk lib
      (whileMini (condB.compile 0) (seqMini (csBitStoreProg dstExpr valExpr) incBit))
      cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condB.timeCost + 58 + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 20) condB 58 vs cs
      (fun s ⟨bit, hb, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : condB.memCost ≤ 20 := by decide
        have hbl : bit * csBitStepMem + 15 ≤ (m + 1) * csBitStepMem := by
          have := Nat.mul_le_mul_right csBitStepMem hb
          dsimp only [csBitStepMem] at this ⊢; omega
        have hbd := hBud s (Δ0 + bit * csBitStepMem + 15) hf.2.2 (by omega)
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW ⟨bit, hb, hfrS, hm, hf⟩ hcontW => by
        have hvar0 : Var msW = m - bit := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, hEnv14]
        exact
          (miniStateOk_mono (c' := 58) (fun _ h => h) (fun _ h => h) (by omega)
            (miniStateOk_seq
              (miniStateOk_mono (c' := 43) (fun _ h => h) (fun _ h => h)
                (by omega) (hStep1 bit hb))
              (hStep2 bit hb)))
          hextW hcW hrelW hlenW hpcW
          ⟨hfrS, hm, hf⟩ fun s1 hpc1 ⟨hfr1, hm1, hf1⟩ => by
            have hvar1 : Var s1 = m - (bit + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1, hEnv14]
            exact hcontW s1 hpc1 ⟨⟨bit + 1, hb, hfr1, hm1, hf1⟩, by rw [hvar1, hvar0]; omega⟩)
      (fun s s1 ⟨bit, hb, hfrS, hm, hf⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hge : m ≤ bit := by
          simp only [condB, MiniExpr.eval, miniBinEval, hEnv14, hEnv18] at hcz
          by_contra hn
          rw [if_pos (by omega : bit < m)] at hcz
          revert hcz; decide
        have heq : bit = m := by omega
        subst bit
        have hfrSub : MemFrame cfg.M MutSub sStart s1 :=
          ⟨le_trans hfrS.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrS.1) (fun f => f) hne, hfrS.2 a ha hnot hne]⟩
        have hmem' : ∀ j, j < m →
            s1.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0 := by
          intro j hj
          have hlt : yPtr + dstOff + j < s.mem.length :=
            lt_of_lt_of_le (by omega) (le_trans hyLen hfrS.1)
          have hneM : yPtr + dstOff + j ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt (fun f => f) hneM,
            ← List.getD_eq_getElem?_getD, hm j hj]
        have hmc : condB.memCost ≤ 20 := by decide
        have hfin : Δ0 + m * csBitStepMem + 15 + condB.memCost ≤ Δ0 + (m + 1) * csBitStepMem := by
          dsimp only [csBitStepMem]; rw [Nat.succ_mul]; omega
        exact ⟨hfrSub, hmem', hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; omega⟩)
      (fun s s1 ⟨bit, hb, hfrS, hm, hf⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hlt : bit < m := by
          simp only [condB, MiniExpr.eval, miniBinEval, hEnv14, hEnv18] at hcnz
          by_contra hn; exact hcnz (if_neg hn)
        have hfrSub : MemFrame cfg.M MutSub sStart s1 :=
          ⟨le_trans hfrS.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrS.1) (fun f => f) hne, hfrS.2 a ha hnot hne]⟩
        have hmem' : ∀ j, j < bit →
            s1.mem.getD (yPtr + dstOff + j) 0 = if val.testBit j then 1 else 0 := by
          intro j hj
          have hltS : yPtr + dstOff + j < s.mem.length :=
            lt_of_lt_of_le (by omega) (le_trans hyLen hfrS.1)
          have hneM : yPtr + dstOff + j ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          rw [List.getD_eq_getElem?_getD, hfr.2 _ hltS (fun f => f) hneM,
            ← List.getD_eq_getElem?_getD, hm j hj]
        have hmc : condB.memCost ≤ 20 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨bit, hlt, hfrSub, hmem', hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨bit, hb, _, _, hf⟩ => by
        have hbl : bit * csBitStepMem + 15 ≤ (m + 1) * csBitStepMem := by
          have := Nat.mul_le_mul_right csBitStepMem hb
          dsimp only [csBitStepMem] at this ⊢; omega
        have hbd := hBud s' (Δ0 + bit * csBitStepMem + 15) hf.2.2 (by omega)
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p ⟨bit, hb, hfr, hm, hf⟩ => ⟨bit, hb, hfr, hm, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨bit, hb, hfr, hm, hf⟩ => ⟨bit, hb, hfr, hm, frameInv_with_pc p hf⟩)
      (fun _ p ⟨hfr, hm, hf⟩ => ⟨hfr, hm, frameInv_with_pc p hf⟩)
      (fun s ⟨bit, hb, _, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, hEnv14]; exact Nat.sub_pos_of_lt hb)
  have hPre : ∀ s, MemFrame cfg.M MutSub sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt 0) vs cs Δ0 s → Inv s := by
    intro s ⟨hfr, hf⟩
    refine ⟨0, Nat.zero_le _, hfr, fun _ hj => absurd hj (Nat.not_lt_zero _),
      hf.1, hf.2.1, ?_⟩
    have := hf.2.2; rw [Nat.zero_mul, Nat.add_zero]
    exact le_trans this (Nat.le_add_right _ 15)
  have hCostMono : ∀ s, MemFrame cfg.M MutSub sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0 (envAt 0) vs cs Δ0 s →
      (Var s + 1) * (condB.timeCost + 58 + 2) ≤ (m + 1) * csBitStepTime := by
    intro s ⟨_, hf⟩
    have hvar : Var s = m := by
      dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1, hEnv14]; exact Nat.sub_zero m
    have hct : condB.timeCost ≤ 10 := by decide
    rw [hvar]; dsimp only [csBitStepTime]; exact Nat.mul_le_mul_left _ (by omega)
  intro _ hext
  exact miniBlockOkFor_mono (_dataBits := dataBits) (_witBits := witBits)
    (Pre := Inv) (Post := fun _ s' => PostLoop s')
    hPre (fun _ _ _ h => h) hCostMono (hW hext)

private theorem cs_idx_step_le (idx b m Δ0 : ℕ) (hi : idx < b)
    (hΔ : Δ0 ≤ idx * csIdxStepMem m + 20) :
    Δ0 + (m + 1) * csBitStepMem + 2 * (5 + 4 + 14 * 4 + (m * 370 + 360)) + 260 ≤
      (idx + 1) * csIdxStepMem m ∧
    Δ0 + (m + 1) * csBitStepMem + 2 * (5 + 4 + 14 * 4 + (m * 370 + 360)) + 260 ≤
      (b + 1) * csIdxStepMem m := by
  have h1 : (idx + 1) * csIdxStepMem m = idx * csIdxStepMem m + csIdxStepMem m := Nat.succ_mul _ _
  have h2 : (b + 1) * csIdxStepMem m = b * csIdxStepMem m + csIdxStepMem m := Nat.succ_mul _ _
  have hstep0 : (idx + 1) * csIdxStepMem m ≤ (b + 1) * csIdxStepMem m :=
    Nat.mul_le_mul_right _ (by omega)
  have hstep : idx * csIdxStepMem m + csIdxStepMem m ≤ (b + 1) * csIdxStepMem m := by
    rwa [Nat.succ_mul] at hstep0
  dsimp only [csIdxStepMem] at h1 h2 hΔ hstep ⊢
  omega

private theorem cs_y_cell_lt (yPtr a b m j bit sLen : ℕ)
    (haE : a = (b + 1) * m) (hj : j < b) (hbit : bit < m) (hy : yPtr + a ≤ sLen) :
    yPtr + j * m + bit < sLen := by
  have h1 : (j + 1) * m ≤ b * m := Nat.mul_le_mul_right m hj
  have h2 : b * m ≤ (b + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ b)
  rw [Nat.succ_mul] at h1
  omega

private theorem cs_y_not_fp (fp K yPtr jm bit : ℕ) (hyFp : fp + K ≤ yPtr) :
    ¬ (fp ≤ yPtr + jm + bit ∧ yPtr + jm + bit < fp + K) := by
  omega

private theorem cs_y_not_sub (yPtr m j idx bit : ℕ) (hji : j ≠ idx) (hbit : bit < m) :
    ¬ (yPtr + idx * m ≤ yPtr + j * m + bit ∧ yPtr + j * m + bit < yPtr + idx * m + m) := by
  intro ⟨h1, h2⟩
  by_cases hlt : j < idx
  · have h3 : (j + 1) * m ≤ idx * m := Nat.mul_le_mul_right m hlt
    rw [Nat.succ_mul] at h3; omega
  · have hgt : idx + 1 ≤ j := by omega
    have h3 : (idx + 1) * m ≤ j * m := Nat.mul_le_mul_right m hgt
    rw [Nat.succ_mul] at h3; omega

private theorem cs_idx_step_bound (idx b m off : ℕ) (hi : idx < b) (hoff : off ≤ csIdxStepMem m) :
    idx * csIdxStepMem m + off ≤ (b + 1) * csIdxStepMem m := by
  have h1 : (idx + 1) * csIdxStepMem m ≤ (b + 1) * csIdxStepMem m :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h1
  omega

private theorem cs_idx_call_bd (sLen aM gM cMax : ℕ) (ha : aM ≤ 70)
    (hbd : sLen + gM + 220 ≤ cMax) :
    sLen + aM + (5 + 4 + 14 * 4 + gM) + 20 ≤ cMax := by
  omega

private theorem cs_y_step_mem_le (sLen s0Len ΔBase offIn idx stepM aM aMax offOut : ℕ)
    (hs : sLen ≤ s0Len + (ΔBase + idx * stepM + offIn + aM)) (ha : aM ≤ aMax)
    (hoff : offIn + aMax ≤ offOut) :
    sLen ≤ s0Len + (ΔBase + idx * stepM + offOut) := by
  omega

private theorem cs_y_step1_post_lin {sLen s0Len aM : ℕ} (d gM : ℕ)
    (ha : aM ≤ 70) (hs : sLen ≤ s0Len + (d + 20 + aM + gM + 12)) :
    sLen ≤ s0Len + (d + gM + 110) := by
  omega

private theorem cs_y_step2_post_lin {sLen s0Len aM : ℕ} (d gM : ℕ)
    (ha : aM ≤ 70) (hs : sLen ≤ s0Len + (d + gM + 110 + aM + gM + 12)) :
    sLen ≤ s0Len + (d + 2 * gM + 200) := by
  omega

private theorem cs_idx_step_rem2 (d idx b m off r1 r2 : ℕ) (hi : idx < b)
    (hoff : off ≤ csIdxStepMem m) (hreq : r1 + r2 ≤ csIdxStepMem m) :
    d + idx * csIdxStepMem m + off + r1 + r2 ≤ d + (b + 1) * csIdxStepMem m := by
  have h1 : (idx + 1) * csIdxStepMem m ≤ b * csIdxStepMem m := Nat.mul_le_mul_right _ hi
  have h2 : idx * csIdxStepMem m + csIdxStepMem m + csIdxStepMem m ≤
      b * csIdxStepMem m + csIdxStepMem m := by
    rw [Nat.succ_mul] at h1; omega
  rw [Nat.succ_mul]; omega

private theorem cs_idx_add4_rem2 (d idx b m a1 a2 a3 r1 r2 Δ' : ℕ) (hi : idx < b)
    (hΔ : Δ' ≤ d + idx * csIdxStepMem m + a1 + a2 + a3)
    (hoff : a1 + a2 + a3 ≤ csIdxStepMem m) (hreq : r1 + r2 ≤ csIdxStepMem m) :
    Δ' + r1 + r2 ≤ d + (b + 1) * csIdxStepMem m := by
  have h1 : (idx + 1) * csIdxStepMem m ≤ b * csIdxStepMem m := Nat.mul_le_mul_right _ hi
  have h2 : idx * csIdxStepMem m + csIdxStepMem m + csIdxStepMem m ≤
      b * csIdxStepMem m + csIdxStepMem m := by
    rw [Nat.succ_mul] at h1; omega
  rw [Nat.succ_mul]; omega

private theorem cs_idx_head_rem2 (d idx b m r1 r2 : ℕ) (hi : idx ≤ b)
    (hreq : r1 + r2 ≤ csIdxStepMem m) :
    d + idx * csIdxStepMem m + r1 + r2 ≤ d + (b + 1) * csIdxStepMem m := by
  have h1 : idx * csIdxStepMem m ≤ b * csIdxStepMem m := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul]; omega

private theorem csFillYLoop_execOk {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 sAlloc : MiniState} {vs cs : List ℕ}
    {cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap yPtr ΔBase : ℕ} {bp : BStarParams}
    {xPt v1 v2 : ℕ → ℕ} (gfMulOff : ℕ)
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hbp : bp.Valid cfg) (haE : bp.a = (b + 1) * bp.m) (hti : ti < 2 ^ bp.m)
    (hvM : T3SlotVecMemOk cfg orig.mem xPtPtr v1Ptr v2Ptr b bp.m xPt v1 v2)
    (horigFp : orig.mem.length ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hMut : ∀ x, yPtr ≤ x → x < yPtr + bp.a → Mut x)
    (hyFp : fp + 20 ≤ yPtr) (_hyLen : yPtr + bp.a ≤ sAlloc.mem.length)
    (hAlloc : s0.mem.length ≤ yPtr)
    (hyW : yPtr + bp.a < 2 ^ cfg.W) (hbW : b < 2 ^ cfg.W)
    (hBud : ∀ (s : MiniState) (Δ : ℕ), s.mem.length ≤ s0.mem.length + Δ →
      Δ + (bp.m * 370 + 360) + 220 ≤ ΔBase + (b + 1) * csIdxStepMem bp.m →
      s.mem.length + (bp.m * 370 + 360) + 220 ≤ cfg.maxMem) :
    let t2 := gfMul bp.irred bp.m ti ti
    let yFn : ℕ → ℕ := t3SlotYSpec bp.irred bp.m xPt v1 v2 ti
    let loadV1 : MiniExpr 20 := .load (.bin .add (.var 2) (.var 13))
    let callTV1 := seqMini (compileArgs 0 [.var 19, .var 18, .var 5, loadV1])
      (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 16))
    let loadV2 : MiniExpr 20 := .load (.bin .add (.var 3) (.var 13))
    let callT2V2 := seqMini (compileArgs 0 [.var 19, .var 18, .var 11, loadV2])
      (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 17))
    let yValE : MiniExpr 20 :=
      .bin .bxor (.bin .bxor (.load (.bin .add (.var 1) (.var 13))) (.var 16)) (.var 17)
    let setYVal := seqMini (yValE.compile 0) (setLocalProg 0 15)
    let initBit := seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0) (setLocalProg 0 14)
    let incBit := seqMini ((MiniExpr.bin .add (.var 14) (.const 1) : MiniExpr 20).compile 0)
      (setLocalProg 0 14)
    let yOffE : MiniExpr 20 := .bin .mul (.var 13) (.var 18)
    let bitLoopY := whileMini ((MiniExpr.bin .lt (.var 14) (.var 18) : MiniExpr 20).compile 0)
      (seqMini (csBitStoreProg yOffE (.var 15)) incBit)
    let incIdx := seqMini ((MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 20).compile 0)
      (setLocalProg 0 13)
    let idxBody := seqMini callTV1 (seqMini callT2V2 (seqMini setYVal
      (seqMini initBit (seqMini bitLoopY incIdx))))
    MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var 13) (.var 4) : MiniExpr 20).compile 0) idxBody)
      cfg dataBits witBits
      (fun s => yPtr + bp.a ≤ s.mem.length ∧
        MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
          sAlloc s ∧
        FrameInv cfg Mut dataBits witBits fp 20 s0
          (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr 0 0 0 0 0)
          vs cs ΔBase s)
      (fun s => ∃ l14 l15 l16 l17, yPtr + bp.a ≤ s.mem.length ∧
        MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
          sAlloc s ∧
        (∀ idx bit, idx < b → bit < bp.m →
          s.mem.getD (yPtr + idx * bp.m + bit) 0 = if (yFn idx).testBit bit then 1 else 0) ∧
        FrameInv cfg Mut dataBits witBits fp 20 s0
          (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr b l14 l15
            l16 l17)
          vs cs (ΔBase + (b + 1) * csIdxStepMem bp.m) s)
      ((b + 1) * (csIdxStepTime bp.m + 20)) := by
  intro t2 yFn loadV1 callTV1 loadV2 callT2V2 yValE setYVal initBit incBit yOffE bitLoopY
    incIdx idxBody
  have hm1 : 1 ≤ bp.m := hbp.1
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have hmW : bp.m < 2 ^ cfg.W := lt_trans (Nat.lt_pow_self (by decide : 1 < 2))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  have ht2Lt : t2 < 2 ^ bp.m := gfMul_lt hir0 hir1
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  let Inv : MiniState → Prop := fun s =>
    ∃ idx l14 l15 l16 l17, idx ≤ b ∧ yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      (∀ j bit, j < idx → bit < bp.m →
        s.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr idx l14 l15
          l16 l17)
        vs cs (ΔBase + idx * csIdxStepMem bp.m) s
  let BodyPreAt : ℕ → MiniState → Prop := fun idx s =>
    ∃ l14 l15 l16 l17, yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      (∀ j bit, j < idx → bit < bp.m →
        s.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr idx l14 l15
          l16 l17)
        vs cs (ΔBase + idx * csIdxStepMem bp.m + 20) s
  let BodyPre : MiniState → Prop := fun s => ∃ idx, idx < b ∧ BodyPreAt idx s
  let PostLoop : MiniState → Prop := fun s =>
    ∃ l14 l15 l16 l17, yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      (∀ idx bit, idx < b → bit < bp.m →
        s.mem.getD (yPtr + idx * bp.m + bit) 0 = if (yFn idx).testBit bit then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr b l14 l15
          l16 l17)
        vs cs (ΔBase + (b + 1) * csIdxStepMem bp.m) s
  let Var : MiniState → ℕ := fun s => b - readEnv fp 20 s 13
  let condE : MiniExpr 20 := .bin .lt (.var 13) (.var 4)
  have hvPres : ∀ {s : MiniState} {Δ : ℕ} {env : Fin 20 → ℕ},
      FrameInv cfg Mut dataBits witBits fp 20 s0 env vs cs Δ s →
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr b bp.m xPt v1 v2 := by
    intro s _ _ hf
    exact t3SlotVecMemOk_frame (cs_memFrame_fromOrig hfr0 hf.2.1)
      (fun x hx ⟨h1, _⟩ => by omega) hvM
  let gMem := 5 + 4 + 14 * 4 + (bp.m * 370 + 360)
  let gTime := 2 + 6 * 4 + (bp.m * 198 + 262)
  let Step1At : ℕ → MiniState → Prop := fun idx s =>
    ∃ l14 l15 l17, yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      (∀ j bit, j < idx → bit < bp.m →
        s.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr idx l14 l15
          (gfMul bp.irred bp.m ti (v1 idx)) l17)
        vs cs (ΔBase + idx * csIdxStepMem bp.m + gMem + 110) s
  let Step2At : ℕ → MiniState → Prop := fun idx s =>
    ∃ l14 l15, yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      (∀ j bit, j < idx → bit < bp.m →
        s.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr idx l14 l15
          (gfMul bp.irred bp.m ti (v1 idx)) (gfMul bp.irred bp.m t2 (v2 idx)))
        vs cs (ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + 200) s
  let Step3At : ℕ → MiniState → Prop := fun idx s =>
    ∃ l14, yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      (∀ j bit, j < idx → bit < bp.m →
        s.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr idx l14
          (yFn idx) (gfMul bp.irred bp.m ti (v1 idx)) (gfMul bp.irred bp.m t2 (v2 idx)))
        vs cs (ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + 260) s
  let Step4At : ℕ → MiniState → Prop := fun idx s =>
    yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      (∀ j bit, j < idx → bit < bp.m →
        s.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr idx 0
          (yFn idx) (gfMul bp.irred bp.m ti (v1 idx)) (gfMul bp.irred bp.m t2 (v2 idx)))
        vs cs (ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + 280) s
  let Step5At : ℕ → MiniState → Prop := fun idx s =>
    yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      (∀ j bit, j < idx + 1 → bit < bp.m →
        s.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr idx bp.m
          (yFn idx) (gfMul bp.irred bp.m ti (v1 idx)) (gfMul bp.irred bp.m t2 (v2 idx)))
        vs cs (ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + (bp.m + 1) * csBitStepMem + 280) s
  let NextAt : ℕ → MiniState → Prop := fun idx s =>
    ∃ l14 l15 l16 l17, yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      (∀ j bit, j < idx + 1 → bit < bp.m →
        s.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0) ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr (idx + 1)
          l14 l15 l16 l17)
        vs cs (ΔBase + (idx + 1) * csIdxStepMem bp.m) s
  have hIter : ∀ idx, idx < b →
      MiniStateOk lib idxBody cfg dataBits witBits (BodyPreAt idx) (NextAt idx)
        (csIdxStepTime bp.m) := by
    intro idx hidx
    let a1Es : List (MiniExpr 20) := [.var 19, .var 18, .var 5, loadV1]
    have hStep1 : MiniStateOk lib callTV1 cfg dataBits witBits (BodyPreAt idx) (Step1At idx)
        (gTime + 80) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib) (c' := gTime + 80) (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 20) (s0 := s0) (vs := vs) (cs := cs)
        (P := BodyPreAt idx) (Q := Step1At idx) (Δ := ΔBase + idx * csIdxStepMem bp.m + 20)
        (i := 16) (argEs := a1Es)
        (PreMem := fun _ args => ∃ irred m a b', args = [irred, m, a, b'] ∧ 2 ^ m ≤ irred ∧
          irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b' < 2 ^ m ∧ 2 * m + 1 < cfg.W)
        (PostMem := fun _ args _ res => ∃ irred m a b', args = [irred, m, a, b'] ∧
          res = [gfMul irred m a b'])
        (MemExtra := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
        (TimeCost := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
        (maxExtra := gMem) (maxTime := gTime) (envOf := readEnv fp 20) hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
        (fun s ⟨l14, l15, l16, l17, hyl, hfrA, hm, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hvS := hvPres hf
          have h1 := (hvS.2.2.2 idx hidx).2.2.2.2
          have hv1W : v1Ptr + idx < 2 ^ cfg.W :=
            lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt hidx) v1Ptr) hvS.2.1
          let env0 := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr idx l14 l15 l16 l17
          have hsl1 : loadV1.safe cfg witBits s.mem env0 :=
            ⟨⟨by simp [isMiniBinOp], trivial, trivial, hv1W⟩, h1.1, h1.2.1⟩
          have hev1 : loadV1.eval cfg witBits s.mem env0 = v1 idx := h1.2.2.1
          have has : argsSafe cfg witBits s.mem env0 a1Es :=
            ⟨trivial, trivial, trivial, hsl1, trivial⟩
          have hevA : evalArgs cfg witBits s.mem env0 a1Es = [bp.irred, bp.m, ti, v1 idx] := by
            dsimp only [a1Es, evalArgs, List.map]; rw [hev1]; rfl
          have hmA : argsMemCost a1Es ≤ 70 := by decide
          have hbd := hBud s (ΔBase + idx * csIdxStepMem bp.m + 20) hf.2.2
            (cs_idx_step_rem2 ΔBase idx b bp.m 20 (bp.m * 370 + 360) 220 hidx
              (by dsimp only [csIdxStepMem]; omega) (by dsimp only [csIdxStepMem]; omega))
          refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; exact ⟨bp.irred, bp.m, ti, v1 idx, rfl, hir0, hir1, hti, h1.2.2.2.1, hm2W⟩
          · rw [hevA]; exact le_rfl
          · rw [hevA]; exact le_rfl
          · rw [hevA]
            rw [show ([bp.irred, bp.m, ti, v1 idx] : List ℕ).getD 1 0 = bp.m from rfl]
            exact cs_idx_call_bd s.mem.length (argsMemCost a1Es) (bp.m * 370 + 360) cfg.maxMem
              hmA hbd)
        (fun s s' rv ⟨l14, l15, l16, l17, hyl, hfrA, hm, hf⟩ hf' hfr' hpost => by
          rcases hpost with ⟨ir', m', a', b', ha, hres⟩
          have hvS := hvPres hf
          have hev1 : loadV1.eval cfg witBits s.mem
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.m bp.irred 0 t2 yPtr idx
                l14 l15 l16 l17) = v1 idx :=
            (hvS.2.2.2 idx hidx).2.2.2.2.2.2.1
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          have hEvA : evalArgs cfg witBits s.mem
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.m bp.irred 0 t2 yPtr idx l14 l15 l16 l17) a1Es =
              [bp.irred, bp.m, ti, v1 idx] := by
            dsimp only [a1Es, evalArgs, List.map]; rw [hev1]; rfl
          rw [hEvA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl⟩; cases hres
          rw [csEnv_upd.2.2.2.2.2.2.2.2.1] at hf'
          have hfrA' := memFrame_alloc_fp_step hfrA hfr'
          have hm' : ∀ j bit, j < idx → bit < bp.m →
              s'.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0 := by
            intro j bit hj hb
            have hlt : yPtr + j * bp.m + bit < s.mem.length :=
              cs_y_cell_lt yPtr bp.a b bp.m j bit s.mem.length haE (Nat.lt_trans hj hidx) hb hyl
            have hnotFp : ¬ (fp ≤ yPtr + j * bp.m + bit ∧ yPtr + j * bp.m + bit < fp + 20) :=
              cs_y_not_fp fp 20 yPtr (j * bp.m) bit hyFp
            have hneM : yPtr + j * bp.m + bit ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            rw [List.getD_eq_getElem?_getD, hfr'.2 _ hlt hnotFp hneM,
              ← List.getD_eq_getElem?_getD, hm j bit hj hb]
          have hmA : argsMemCost a1Es ≤ 70 := by decide
          exact ⟨l14, l15, l17, le_trans hyl hfr'.1, hfrA', hm', hf'.1, hf'.2.1,
            cs_y_step1_post_lin (ΔBase + idx * csIdxStepMem bp.m) gMem hmA hf'.2.2⟩))) hext
      have : argsTimeCost a1Es ≤ 60 := by decide
      dsimp only [gTime]; omega
    let a2Es : List (MiniExpr 20) := [.var 19, .var 18, .var 11, loadV2]
    have hStep2 : MiniStateOk lib callT2V2 cfg dataBits witBits (Step1At idx) (Step2At idx)
        (gTime + 80) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib) (c' := gTime + 80) (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 20) (s0 := s0) (vs := vs) (cs := cs)
        (P := Step1At idx) (Q := Step2At idx)
        (Δ := ΔBase + idx * csIdxStepMem bp.m + gMem + 110)
        (i := 17) (argEs := a2Es)
        (PreMem := fun _ args => ∃ irred m a b', args = [irred, m, a, b'] ∧ 2 ^ m ≤ irred ∧
          irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b' < 2 ^ m ∧ 2 * m + 1 < cfg.W)
        (PostMem := fun _ args _ res => ∃ irred m a b', args = [irred, m, a, b'] ∧
          res = [gfMul irred m a b'])
        (MemExtra := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
        (TimeCost := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
        (maxExtra := gMem) (maxTime := gTime) (envOf := readEnv fp 20) hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
        (fun s ⟨l14, l15, l17, hyl, hfrA, hm, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hvS := hvPres hf
          have h2 := (hvS.2.2.2 idx hidx).2.2.2.2.2.2.2.2
          have hv2W : v2Ptr + idx < 2 ^ cfg.W :=
            lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt hidx) v2Ptr) hvS.2.2.1
          let env1 := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr idx l14 l15 (gfMul bp.irred bp.m ti (v1 idx)) l17
          have hsl2 : loadV2.safe cfg witBits s.mem env1 :=
            ⟨⟨by simp [isMiniBinOp], trivial, trivial, hv2W⟩, h2.1, h2.2.1⟩
          have hev2 : loadV2.eval cfg witBits s.mem env1 = v2 idx := h2.2.2.1
          have has : argsSafe cfg witBits s.mem env1 a2Es :=
            ⟨trivial, trivial, trivial, hsl2, trivial⟩
          have hevA : evalArgs cfg witBits s.mem env1 a2Es = [bp.irred, bp.m, t2, v2 idx] := by
            dsimp only [a2Es, evalArgs, List.map]; rw [hev2]; rfl
          have hmA : argsMemCost a2Es ≤ 70 := by decide
          have hbd := hBud s (ΔBase + idx * csIdxStepMem bp.m + gMem + 110) hf.2.2
            (cs_idx_add4_rem2 ΔBase idx b bp.m gMem 110 0 (bp.m * 370 + 360) 220 _ hidx
              le_rfl (by dsimp only [csIdxStepMem, gMem]; omega)
              (by dsimp only [csIdxStepMem]; omega))
          refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; exact ⟨bp.irred, bp.m, t2, v2 idx, rfl, hir0, hir1, ht2Lt, h2.2.2.2, hm2W⟩
          · rw [hevA]; exact le_rfl
          · rw [hevA]; exact le_rfl
          · rw [hevA]
            rw [show ([bp.irred, bp.m, t2, v2 idx] : List ℕ).getD 1 0 = bp.m from rfl]
            exact cs_idx_call_bd s.mem.length (argsMemCost a2Es) (bp.m * 370 + 360) cfg.maxMem
              hmA hbd)
        (fun s s' rv ⟨l14, l15, l17, hyl, hfrA, hm, hf⟩ hf' hfr' hpost => by
          rcases hpost with ⟨ir', m', a', b', ha, hres⟩
          have hvS := hvPres hf
          have hev2 : loadV2.eval cfg witBits s.mem
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.m bp.irred 0 t2 yPtr idx
                l14 l15 (gfMul bp.irred bp.m ti (v1 idx)) l17) = v2 idx :=
            (hvS.2.2.2 idx hidx).2.2.2.2.2.2.2.2.2.2.1
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          have hEvA : evalArgs cfg witBits s.mem
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.m bp.irred 0 t2 yPtr idx l14 l15 (gfMul bp.irred bp.m ti (v1 idx)) l17) a2Es =
              [bp.irred, bp.m, t2, v2 idx] := by
            dsimp only [a2Es, evalArgs, List.map]; rw [hev2]; rfl
          rw [hEvA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl⟩; cases hres
          rw [csEnv_upd.2.2.2.2.2.2.2.2.2] at hf'
          have hfrA' := memFrame_alloc_fp_step hfrA hfr'
          have hm' : ∀ j bit, j < idx → bit < bp.m →
              s'.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0 := by
            intro j bit hj hb
            have hlt : yPtr + j * bp.m + bit < s.mem.length :=
              cs_y_cell_lt yPtr bp.a b bp.m j bit s.mem.length haE (Nat.lt_trans hj hidx) hb hyl
            have hnotFp : ¬ (fp ≤ yPtr + j * bp.m + bit ∧ yPtr + j * bp.m + bit < fp + 20) :=
              cs_y_not_fp fp 20 yPtr (j * bp.m) bit hyFp
            have hneM : yPtr + j * bp.m + bit ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            rw [List.getD_eq_getElem?_getD, hfr'.2 _ hlt hnotFp hneM,
              ← List.getD_eq_getElem?_getD, hm j bit hj hb]
          have hmA : argsMemCost a2Es ≤ 70 := by decide
          exact ⟨l14, l15, le_trans hyl hfr'.1, hfrA', hm', hf'.1, hf'.2.1,
            cs_y_step2_post_lin (ΔBase + idx * csIdxStepMem bp.m) gMem hmA hf'.2.2⟩))) hext
      have : argsTimeCost a2Es ≤ 60 := by decide
      dsimp only [gTime]; omega
    have hStep3 : MiniStateOk lib setYVal cfg dataBits witBits (Step2At idx) (Step3At idx) 45 :=
      miniStateOk_mono (c' := 45) (fun _ h => h) (fun _ h => h)
        (by have : yValE.timeCost ≤ 35 := (by decide); omega)
        (miniStateOk_setVar (i := 15) (e := yValE) (P := Step2At idx) (Q := Step3At idx)
          (Δ := ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + 200) (envOf := readEnv fp 20)
          (fun s ⟨l14, l15, hyl, hfrA, hm, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hvS := hvPres hf
            have hx := hvS.2.2.2 idx hidx
            have hxW : xPtPtr + idx < 2 ^ cfg.W :=
              lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt hidx) xPtPtr) hvS.1
            let env2 := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.m bp.irred 0 t2 yPtr idx l14 l15
              (gfMul bp.irred bp.m ti (v1 idx)) (gfMul bp.irred bp.m t2 (v2 idx))
            have hsY : yValE.safe cfg witBits s.mem env2 :=
              ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp],
                ⟨⟨by simp [isMiniBinOp], trivial, trivial,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, env2]; exact hxW⟩,
                  hx.1, hx.2.1⟩, trivial, trivial⟩,
                trivial, trivial⟩
            have hmY : yValE.memCost ≤ 45 := by decide
            have hbd := hBud s (ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + 200) hf.2.2
              (cs_idx_add4_rem2 ΔBase idx b bp.m (2 * gMem) 200 0 (bp.m * 370 + 360) 220 _ hidx
                le_rfl (by dsimp only [csIdxStepMem, gMem]; omega)
                (by dsimp only [csIdxStepMem]; omega))
            exact ⟨hf, hsY, by omega⟩)
          (fun s s' ⟨l14, l15, hyl, hfrA, hm, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            have hevY : yValE.eval cfg witBits s.mem
                (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                  bp.m bp.irred 0 t2 yPtr idx
                  l14 l15 (gfMul bp.irred bp.m ti (v1 idx)) (gfMul bp.irred bp.m t2 (v2 idx))) =
                yFn idx := by
              let env2 := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.m bp.irred 0 t2 yPtr idx
                l14 l15 (gfMul bp.irred bp.m ti (v1 idx)) (gfMul bp.irred bp.m t2 (v2 idx))
              have hx1 : env2 1 = xPtPtr := rfl
              have hx13 : env2 13 = idx := rfl
              dsimp only [yValE, MiniExpr.eval, miniBinEval, yFn, t3SlotYSpec]
              change ((s.mem.getD (env2 1 + env2 13) 0 ^^^ env2 16) ^^^ env2 17) = _
              rw [hx1, hx13, (hvPres hf).2.2.2 idx hidx |>.2.2.1]; rfl
            rw [hevY, csEnv_upd.2.2.2.2.2.2.2.1] at hf'
            have hfrA' := memFrame_alloc_fp_step hfrA hfr'
            have hm' : ∀ j bit, j < idx → bit < bp.m →
                s'.mem.getD (yPtr + j * bp.m + bit) 0 =
                  if (yFn j).testBit bit then 1 else 0 := by
              intro j bit hj hb
              have hlt : yPtr + j * bp.m + bit < s.mem.length :=
                cs_y_cell_lt yPtr bp.a b bp.m j bit s.mem.length haE (Nat.lt_trans hj hidx) hb hyl
              have hnotFp : ¬ (fp ≤ yPtr + j * bp.m + bit ∧ yPtr + j * bp.m + bit < fp + 20) :=
                cs_y_not_fp fp 20 yPtr (j * bp.m) bit hyFp
              have hneM : yPtr + j * bp.m + bit ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hfr'.2 _ hlt hnotFp hneM,
                ← List.getD_eq_getElem?_getD, hm j bit hj hb]
            have hmY : yValE.memCost ≤ 45 := by decide
            have hbdEnd := cs_y_step_mem_le s'.mem.length s0.mem.length ΔBase (2 * gMem + 200) idx
              (csIdxStepMem bp.m) (yValE.memCost + 10) 60 (2 * gMem + 260)
              (by simpa only [Nat.add_assoc] using hf'.2.2) (by omega) (by omega)
            exact ⟨l14, le_trans hyl hfr'.1, hfrA', hm', hf'.1, hf'.2.1,
              by simpa only [Nat.add_assoc] using hbdEnd⟩))
    have hStep4 : MiniStateOk lib initBit cfg dataBits witBits (Step3At idx) (Step4At idx) 10 :=
      miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := 14) (e := (MiniExpr.const 0 : MiniExpr 20))
          (envOf := readEnv fp 20)
          (fun s ⟨l14, hyl, hfrA, hm, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hm0 : (MiniExpr.const 0 : MiniExpr 20).memCost = 2 := rfl
            have hbd := hBud s (ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + 260) hf.2.2
              (cs_idx_add4_rem2 ΔBase idx b bp.m (2 * gMem) 260 0 (bp.m * 370 + 360) 220 _ hidx
                le_rfl (by dsimp only [csIdxStepMem, gMem]; omega)
                (by dsimp only [csIdxStepMem]; omega))
            exact ⟨hf, Nat.two_pow_pos _, by omega⟩)
          (fun s s' ⟨l14, hyl, hfrA, hm, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1,
              csEnv_upd.2.2.2.2.2.2.1] at hf'
            have hfrA' := memFrame_alloc_fp_step hfrA hfr'
            have hm' : ∀ j bit, j < idx → bit < bp.m →
                s'.mem.getD (yPtr + j * bp.m + bit) 0 =
                  if (yFn j).testBit bit then 1 else 0 := by
              intro j bit hj hb
              have hlt : yPtr + j * bp.m + bit < s.mem.length :=
                cs_y_cell_lt yPtr bp.a b bp.m j bit s.mem.length haE (Nat.lt_trans hj hidx) hb hyl
              have hnotFp : ¬ (fp ≤ yPtr + j * bp.m + bit ∧ yPtr + j * bp.m + bit < fp + 20) :=
                cs_y_not_fp fp 20 yPtr (j * bp.m) bit hyFp
              have hneM : yPtr + j * bp.m + bit ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hfr'.2 _ hlt hnotFp hneM,
                ← List.getD_eq_getElem?_getD, hm j bit hj hb]
            have hm0 : (MiniExpr.const 0 : MiniExpr 20).memCost = 2 := rfl
            have hbdEnd := cs_y_step_mem_le s'.mem.length s0.mem.length ΔBase (2 * gMem + 260) idx
              (csIdxStepMem bp.m) ((MiniExpr.const 0 : MiniExpr 20).memCost + 10) 20
              (2 * gMem + 280) (by simpa only [Nat.add_assoc] using hf'.2.2) (by omega) (by omega)
            exact ⟨le_trans hyl hfr'.1, hfrA', hm', hf'.1, hf'.2.1,
              by simpa only [Nat.add_assoc] using hbdEnd⟩))
    have hStep5 : MiniStateOk lib bitLoopY cfg dataBits witBits (Step4At idx) (Step5At idx)
        ((bp.m + 1) * csBitStepTime) := by
      intro codeW hextW offW msW bW remW hcW hrelW hlenW hpcW ⟨hyl, hfrA, hm, hf⟩ hcontW
      let envBit : ℕ → Fin 20 → ℕ := fun bit =>
        csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr idx bit
          (yFn idx) (gfMul bp.irred bp.m ti (v1 idx)) (gfMul bp.irred bp.m t2 (v2 idx))
      have haB : idx * bp.m + bp.m ≤ bp.a := by
        rw [← Nat.succ_mul, haE]; exact Nat.mul_le_mul_right bp.m (by omega : idx + 1 ≤ b + 1)
      exact csWriteBits_execOk (hAlloc := hAlloc) (lib := lib) (cfg := cfg) (Mut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (sStart := msW)
        (vs := vs) (cs := cs) (yPtr := yPtr) (a := bp.a) (dstOff := idx * bp.m)
        (val := yFn idx) (m := bp.m)
        (Δ0 := ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + 280)
        (dstExpr := yOffE) (valExpr := .var 15) (envAt := envBit)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun r r' => csEnv_upd.2.2.2.2.2.2.1)
        hMut hyFp hyl haB hyW hmW
        (fun mem r _ => ⟨⟨by simp [isMiniBinOp], trivial, trivial,
          by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, envBit]
             exact lt_of_le_of_lt (le_trans (Nat.le_add_right _ bp.m) haB)
               (by have := hbp.2.2.2.2.2.2.2.2.2.2.2.1; omega)⟩, rfl⟩)
        (fun _ _ _ => ⟨trivial, rfl⟩)
        ⟨by decide, by decide, by decide, by decide⟩
        (fun s Δ' hs' hΔ' => by
          have hbd := hBud s Δ' hs'
            (cs_idx_add4_rem2 ΔBase idx b bp.m (2 * gMem) 280 ((bp.m + 1) * csBitStepMem)
              (bp.m * 370 + 360) 220 Δ' hidx hΔ'
              (by dsimp only [csIdxStepMem, gMem]; omega)
              (by dsimp only [csIdxStepMem]; omega))
          omega)
        hextW hcW hrelW hlenW hpcW ⟨memFrame_refl_t3 _ _ msW, hf⟩
        fun s' hpc' ⟨hfrSub, hbits, hf'⟩ => by
          have hfrA' : MemFrame cfg.M
              (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20)) sAlloc s' :=
            memFrame_trans hfrA hfrSub fun _ _ hx =>
              hx.elim (fun ⟨h1, h2⟩ => Or.inl ⟨by omega, by omega⟩) Or.inr
          have hm' : ∀ j bit, j < idx + 1 → bit < bp.m →
              s'.mem.getD (yPtr + j * bp.m + bit) 0 =
                if (yFn j).testBit bit then 1 else 0 := by
            intro j bit hj hb
            by_cases hji : j = idx
            · subst hji; exact hbits bit hb
            · have hj' : j < b :=
                Nat.lt_trans (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hji) hidx
              have hlt : yPtr + j * bp.m + bit < msW.mem.length :=
                cs_y_cell_lt yPtr bp.a b bp.m j bit msW.mem.length haE hj' hb hyl
              have hnotSub : ¬ ((yPtr + idx * bp.m ≤ yPtr + j * bp.m + bit ∧
                  yPtr + j * bp.m + bit < yPtr + idx * bp.m + bp.m) ∨
                  (fp ≤ yPtr + j * bp.m + bit ∧ yPtr + j * bp.m + bit < fp + 20)) :=
                fun h => h.elim (cs_y_not_sub yPtr bp.m j idx bit hji hb)
                  (cs_y_not_fp fp 20 yPtr (j * bp.m) bit hyFp)
              have hneM : yPtr + j * bp.m + bit ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hfrSub.2 _ hlt hnotSub hneM,
                ← List.getD_eq_getElem?_getD, hm j bit (by omega) hb]
          have hSwap : ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + 280 +
              (bp.m + 1) * csBitStepMem ≤
              ΔBase + idx * csIdxStepMem bp.m + 2 * gMem + (bp.m + 1) * csBitStepMem + 280 := by
            omega
          exact hcontW s' hpc' ⟨le_trans hyl hfrSub.1, hfrA', hm', hf'.1, hf'.2.1,
            le_trans hf'.2.2 (Nat.add_le_add_left hSwap s0.mem.length)⟩
    have hStep6 : MiniStateOk lib incIdx cfg dataBits witBits (Step5At idx) (NextAt idx) 18 := by
      let incE : MiniExpr 20 := .bin .add (.var 13) (.const 1)
      let hAll : MiniStateOk lib incIdx cfg dataBits witBits (Step5At idx) (NextAt idx) 18 :=
        miniStateOk_mono (c' := 18) (fun _ h => h) (fun _ h => h)
        (by have : incE.timeCost ≤ 12 := (by decide); omega)
        (miniStateOk_setVar (i := 13) (e := incE) (envOf := readEnv fp 20)
          (fun s ⟨hyl, hfrA, hm, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            let env5 := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.m bp.irred 0 t2 yPtr idx bp.m (yFn idx)
              (gfMul bp.irred bp.m ti (v1 idx)) (gfMul bp.irred bp.m t2 (v2 idx))
            have hmI : incE.memCost ≤ 14 := by decide
            have hsI : incE.safe cfg witBits s.mem env5 :=
              ⟨by simp [isMiniBinOp], trivial, h1W,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, env5]
                   exact lt_of_le_of_lt hidx hbW⟩
            have hbd := hBud s (ΔBase + idx * csIdxStepMem bp.m + 2 * gMem +
              (bp.m + 1) * csBitStepMem + 280) hf.2.2
              (cs_idx_add4_rem2 ΔBase idx b bp.m (2 * gMem) ((bp.m + 1) * csBitStepMem) 280
                (bp.m * 370 + 360) 220 _ hidx le_rfl
                (by dsimp only [csIdxStepMem, gMem]; omega)
                (by dsimp only [csIdxStepMem]; omega))
            exact ⟨hf, hsI, by omega⟩)
          (fun s s' ⟨hyl, hfrA, hm, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1,
              csEnv_upd.2.2.2.2.2.1] at hf'
            have hfrA' := memFrame_alloc_fp_step hfrA hfr'
            have hm' : ∀ j bit, j < idx + 1 → bit < bp.m →
                s'.mem.getD (yPtr + j * bp.m + bit) 0 =
                  if (yFn j).testBit bit then 1 else 0 := by
              intro j bit hj hb
              have hlt : yPtr + j * bp.m + bit < s.mem.length :=
                cs_y_cell_lt yPtr bp.a b bp.m j bit s.mem.length haE
                  (Nat.lt_of_lt_of_le hj hidx) hb hyl
              have hnotFp : ¬ (fp ≤ yPtr + j * bp.m + bit ∧ yPtr + j * bp.m + bit < fp + 20) :=
                cs_y_not_fp fp 20 yPtr (j * bp.m) bit hyFp
              have hneM : yPtr + j * bp.m + bit ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hfr'.2 _ hlt hnotFp hneM,
                ← List.getD_eq_getElem?_getD, hm j bit hj hb]
            have hmI : incE.memCost ≤ 14 := by decide
            have hbdOff : 2 * gMem + (bp.m + 1) * csBitStepMem + 280 + (incE.memCost + 10) ≤
                csIdxStepMem bp.m :=
              le_trans (Nat.add_le_add_left (Nat.add_le_add_right hmI 10) _)
                (cs_idx_bd_off bp.m)
            have hstep : idx * csIdxStepMem bp.m +
                (2 * gMem + (bp.m + 1) * csBitStepMem + 280 + (incE.memCost + 10)) ≤
                (idx + 1) * csIdxStepMem bp.m := by
              have hstep' := Nat.add_le_add_left hbdOff (idx * csIdxStepMem bp.m)
              rwa [← Nat.succ_mul] at hstep'
            have hbdSucc :
                s'.mem.length ≤ s0.mem.length + (ΔBase + (idx + 1) * csIdxStepMem bp.m) := by
              exact le_trans hf'.2.2 (Nat.add_le_add_left (add5_le_assoc ΔBase
                (idx * csIdxStepMem bp.m) (2 * gMem) ((bp.m + 1) * csBitStepMem) 280
                (incE.memCost + 10) _ hstep) s0.mem.length)
            exact ⟨_, _, _, _, le_trans hyl hfr'.1, hfrA', hm', hf'.1, hf'.2.1, hbdSucc⟩))
      exact fun {_} hext => hAll hext
    let hAll : MiniStateOk lib idxBody cfg dataBits witBits (BodyPreAt idx) (NextAt idx)
        (csIdxStepTime bp.m) :=
      miniStateOk_mono (c' := csIdxStepTime bp.m) (fun _ h => h) (fun _ h => h)
        (by dsimp only [csIdxStepTime, gTime]; omega)
        (miniStateOk_seq hStep1 (miniStateOk_seq hStep2 (miniStateOk_seq hStep3
          (miniStateOk_seq hStep4 (miniStateOk_seq hStep5 hStep6)))))
    exact fun {_} hext => hAll hext
  let hW : MiniExecBlockOk lib (whileMini (condE.compile 0) idxBody) cfg dataBits witBits
      Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condE.timeCost + csIdxStepTime bp.m + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 20) condE (csIdxStepTime bp.m)
      vs cs
      (fun s ⟨idx, l14, l15, l16, l17, hi, hyl, hfrA, hm, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : condE.memCost ≤ 20 := by decide
        have hbd := hBud s (ΔBase + idx * csIdxStepMem bp.m) hf.2.2
          (cs_idx_head_rem2 ΔBase idx b bp.m (bp.m * 370 + 360) 220 hi
            (by dsimp only [csIdxStepMem]; omega))
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW
          ⟨idx, hidx, l14, l15, l16, l17, hyl, hfrA, hm, hf⟩ hcontW => by
        have hvar0 : Var msW = b - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter idx hidx hextW hcW hrelW hlenW hpcW ⟨l14, l15, l16, l17, hyl, hfrA, hm, hf⟩
          fun s1 hpc1 ⟨l14', l15', l16', l17', hyl', hfrA', hm', hf1⟩ => by
            have hvar1 : Var s1 = b - (idx + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            exact hcontW s1 hpc1
              ⟨⟨idx + 1, l14', l15', l16', l17', hidx, hyl', hfrA', hm', hf1⟩,
                by rw [hvar1, hvar0]; omega⟩)
      (fun s s1 ⟨idx, l14, l15, l16, l17, hi, hyl, hfrA, hm, hf⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have h13 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr idx l14 l15 l16 l17 13 = idx := rfl
        have h4 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr idx l14 l15 l16 l17 4 = b := rfl
        have hge : b ≤ idx := by
          simp only [condE, MiniExpr.eval, miniBinEval, h13, h4] at hcz
          by_contra hn; simp [show idx < b by omega] at hcz
        have heq : idx = b := by omega
        subst idx
        have hfrA' : MemFrame cfg.M
            (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20)) sAlloc s1 :=
          ⟨le_trans hfrA.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrA.1) (fun f => f) hne, hfrA.2 a ha hnot hne]⟩
        have hm' : ∀ j bit, j < b → bit < bp.m →
            s1.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0 := by
          intro j bit hj hb
          have haE' : b * bp.m + bp.m = bp.a := by rw [haE, Nat.succ_mul]
          have hlt : yPtr + j * bp.m + bit < s.mem.length := by
            have : j * bp.m + bit < bp.a := by
              have := Nat.mul_le_mul_right bp.m (by omega : j + 1 ≤ b)
              rw [Nat.succ_mul] at this; omega
            omega
          have hneM : yPtr + j * bp.m + bit ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt (fun f => f) hneM,
            ← List.getD_eq_getElem?_getD, hm j bit hj hb]
        have hmc : condE.memCost ≤ 20 := by decide
        have hfin : b * csIdxStepMem bp.m + condE.memCost ≤ (b + 1) * csIdxStepMem bp.m := by
          have hmul : (b + 1) * csIdxStepMem bp.m = b * csIdxStepMem bp.m + csIdxStepMem bp.m :=
            Nat.succ_mul _ _
          have h20 : 20 ≤ csIdxStepMem bp.m := by dsimp only [csIdxStepMem]; omega
          omega
        exact ⟨l14, l15, l16, l17, le_trans hyl hfr.1, hfrA', hm', hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
      (fun s s1 ⟨idx, l14, l15, l16, l17, hi, hyl, hfrA, hm, hf⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have h13 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr idx l14 l15 l16 l17 13 = idx := rfl
        have h4 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr idx l14 l15 l16 l17 4 = b := rfl
        have hlt : idx < b := by
          simp only [condE, MiniExpr.eval, miniBinEval, h13, h4] at hcnz
          by_contra hn; exact hcnz (if_neg hn)
        have hfrA' : MemFrame cfg.M
            (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20)) sAlloc s1 :=
          ⟨le_trans hfrA.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrA.1) (fun f => f) hne, hfrA.2 a ha hnot hne]⟩
        have hm' : ∀ j bit, j < idx → bit < bp.m →
            s1.mem.getD (yPtr + j * bp.m + bit) 0 = if (yFn j).testBit bit then 1 else 0 := by
          intro j bit hj hb
          have haE' : b * bp.m + bp.m = bp.a := by rw [haE, Nat.succ_mul]
          have hltS : yPtr + j * bp.m + bit < s.mem.length := by
            have : j * bp.m + bit < bp.a := by
              have := Nat.mul_le_mul_right bp.m (by omega : j + 1 ≤ b)
              rw [Nat.succ_mul] at this; omega
            omega
          have hneM : yPtr + j * bp.m + bit ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          rw [List.getD_eq_getElem?_getD, hfr.2 _ hltS (fun f => f) hneM,
            ← List.getD_eq_getElem?_getD, hm j bit hj hb]
        have hmc : condE.memCost ≤ 20 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨idx, hlt, l14, l15, l16, l17, le_trans hyl hfr.1, hfrA', hm', hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨idx, _, _, _, _, hi, _, _, _, hf⟩ => by
        have hbd := hBud s' (ΔBase + idx * csIdxStepMem bp.m) hf.2.2
          (cs_idx_head_rem2 ΔBase idx b bp.m (bp.m * 370 + 360) 220 hi
            (by dsimp only [csIdxStepMem]; omega))
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p ⟨idx, hi, l14, l15, l16, l17, hyl, hfrA, hm, hf⟩ =>
        ⟨idx, hi, l14, l15, l16, l17, hyl, hfrA, hm, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨idx, l14, l15, l16, l17, hi, hyl, hfrA, hm, hf⟩ =>
        ⟨idx, l14, l15, l16, l17, hi, hyl, hfrA, hm, frameInv_with_pc p hf⟩)
      (fun _ p ⟨l14, l15, l16, l17, hyl, hfrA, hm, hf⟩ =>
        ⟨l14, l15, l16, l17, hyl, hfrA, hm, frameInv_with_pc p hf⟩)
      (fun s ⟨idx, hidx, _, _, _, _, _, _, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hidx)
  have hCostMono : ∀ s, yPtr + bp.a ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20)) sAlloc s ∧
      FrameInv cfg Mut dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr 0 0 0 0 0) vs cs ΔBase s →
      (Var s + 1) * (condE.timeCost + csIdxStepTime bp.m + 2) ≤
        (b + 1) * (csIdxStepTime bp.m + 20) := by
    intro s ⟨_, _, hf⟩
    have hvar : Var s = b := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
    have hct : condE.timeCost ≤ 10 := by decide
    rw [hvar]; exact Nat.mul_le_mul_left _ (by omega)
  intro _ hext
  exact miniBlockOkFor_mono (_dataBits := dataBits) (_witBits := witBits)
    (Pre := Inv) (Post := fun _ s' => PostLoop s')
    (fun s ⟨hyl, hfrA, hf⟩ => ⟨0, 0, 0, 0, 0, Nat.zero_le _, hyl, hfrA,
      fun _ _ hj => absurd hj (Nat.not_lt_zero _),
      by simp only [Nat.zero_mul, Nat.add_zero]; exact hf⟩)
    (fun _ _ _ h => h) hCostMono (hW hext)

private theorem cs_bstar_fill_bud {sLen s0Len Δ g req A B maxM : ℕ}
    (hs : sLen ≤ s0Len + Δ) (hΔ : Δ + g + req ≤ A + 240) (hB : A + 900 ≤ B)
    (hmax : s0Len + B ≤ maxM) :
    sLen + g + req ≤ maxM := by omega

private theorem cs_bstar_fill_hA (a g bstep Δ req1 req2 : ℕ)
    (h : Δ + req1 + req2 ≤ a + g + 240 + bstep) :
    Δ + req1 + req2 ≤ a + g + bstep + 240 := by omega

private theorem ct3_seqMini_assoc (b1 b2 b3 : List MiniInstr) :
    seqMini (seqMini b1 b2) b3 = seqMini b1 (seqMini b2 b3) := by
  simp only [seqMini, shiftMiniBlock, List.map_append, List.map_map, List.append_assoc,
    List.length_append, List.length_map]
  congr 2
  exact List.map_congr_left fun ins _ => (shiftMiniLocal_add b1.length b2.length ins).symm

private theorem csBStar_execOk {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ}
    {cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap : ℕ} {bp : BStarParams}
    {storedTbl : Array (Array Bool)} {xPt v1 v2 : ℕ → ℕ}
    {gfMulOff cbOff : ℕ}
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hCb : MiniSubSpec
      (checkBStarCode bstarOffs.offBStarHashCheck bstarOffs.offBStarCircuitCheck) lib cbOff
      cfg dataBits witBits (CheckBStarPre cfg) (CheckBStarPost cfg dataBits witBits)
      (fun args => cbMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0) (args.getD 7 0))
      (fun args => cbTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0) (args.getD 7 0)))
    (hbp : bp.Valid cfg) (hb : BStarBaseMemOk cfg orig.mem cfgPtr bp storedTbl)
    (hvM : T3SlotVecMemOk cfg orig.mem xPtPtr v1Ptr v2Ptr b bp.m xPt v1 v2)
    (horigFp : orig.mem.length ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (haE : bp.a = (b + 1) * bp.m) (hti : ti < 2 ^ bp.m) (_hui : ui < 2 ^ bp.m)
    (hsD : slotOff + 1 + bp.D < 2 ^ cfg.W) (hsH : slotOff + 1 + 2 * bp.hIdx < 2 ^ cfg.W)
    (htb : BStarTableOk bp storedTbl)
    (hBound : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (_hfp : cfg.minAddr ≤ fp) (hfps0 : fp + 20 ≤ s0.mem.length)
    (hw : slotOff < cfg.wLen ∧ witBits slotOff = true)
    (hmmBud : s0.mem.length + csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT ≤ cfg.maxMem) :
    MiniStateOk lib
      (seqMini (csBStarProg gfMulOff cbOff)
        (seqMini ((MiniExpr.var 10 : MiniExpr 20).compile 0) freeFrameProg))
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 20 s0
          (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            0 0 0 0 0 0 0 0 0 0) vs cs 10 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 20) s0 s' ∧
        s'.mem.length + 10 ≤ s0.mem.length + csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT ∧
        T3CheckSlotPost cfg dataBits witBits s0.mem
          [cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap] s'.mem res)
      ((bp.m * 198 + 262) + (b + 1) * (csIdxStepTime bp.m + 20) +
        (bp.m + 1) * csBitStepTime + cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 500) := by
  have hm1 : 1 ≤ bp.m := hbp.1
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have ha2W : 2 + bp.a + 2 ^ bp.hIdx < 2 ^ cfg.W := hbp.2.2.2.2.2.2.2.2.2.2.2.1
  have haW : bp.a < 2 ^ cfg.W := by
    have h2h : 1 ≤ 2 ^ bp.hIdx := Nat.one_le_two_pow; omega
  have haPos : 0 < bp.a := by rw [haE]; exact Nat.mul_pos (Nat.succ_pos b) hm1
  have hmW : bp.m < 2 ^ cfg.W := lt_trans (Nat.lt_pow_self (by decide : 1 < 2))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  have hbW : b < 2 ^ cfg.W := lt_of_le_of_lt
    (by rw [haE]; exact le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_right _ hm1)) haW
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hload : ∀ (i : ℕ) (hi : i < 18) (s : MiniState) (Δ : ℕ) env,
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 20) s0 s → env 0 = cfgPtr →
      (csLoadBp i).safe cfg witBits s.mem env ∧
        (csLoadBp i).eval cfg witBits s.mem env = bp.slot i := by
    intro i hi s _ env hfr he0
    have hbS := bstarBaseMemOk_frame (cs_memFrame_fromOrig hfr0 hfr)
      (fun x hx ⟨h1, _⟩ => absurd h1 (Nat.not_le_of_gt (lt_of_lt_of_le hx horigFp))) hb
    have hi0 := hbS.2.2.2.1 i hi
    have hiW : i < 2 ^ cfg.W := lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by decide) cfg.hW5)
    have hcW : cfgPtr + i < 2 ^ cfg.W := by have := hbS.1; omega
    refine ⟨⟨⟨Or.inl rfl, trivial, hiW,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hcW⟩,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hi0.1,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hi0.2.1⟩, ?_⟩
    dsimp only [csLoadBp, MiniExpr.eval, miniBinEval]; rw [he0]; exact hi0.2.2
  let t2 := gfMul bp.irred bp.m ti ti
  let yFn : ℕ → ℕ := t3SlotYSpec bp.irred bp.m xPt v1 v2 ti
  let S0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
        0 0 0 0 0 0 0 0 0 0) vs cs 10 s
  let S1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
        bp.m 0 0 0 0 0 0 0 0 0) vs cs 40 s
  let S2 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
        bp.m bp.irred 0 0 0 0 0 0 0 0)
      vs cs 70 s
  let S3 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 20 s0
      (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
        bp.m bp.irred 0 t2 0 0 0 0 0 0)
      vs cs (bp.m * 370 + 360 + 200) s
  let S4At : ℕ → MiniState → Prop := fun yPtr s =>
    ∃ sAlloc, s0.mem.length ≤ yPtr ∧ yPtr + bp.a ≤ s.mem.length ∧ yPtr + bp.a < 2 ^ cfg.W ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      yPtr + bp.a ≤ sAlloc.mem.length ∧
      FrameInv cfg (fun x => Mut x ∨ (yPtr ≤ x ∧ x < yPtr + bp.a)) dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr 0 0 0 0 0)
        vs cs (bp.a + (bp.m * 370 + 360) + 226) s
  let S5At : ℕ → MiniState → Prop := fun yPtr s =>
    ∃ sAlloc, s0.mem.length ≤ yPtr ∧ yPtr + bp.a ≤ s.mem.length ∧ yPtr + bp.a < 2 ^ cfg.W ∧
      MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
        sAlloc s ∧
      yPtr + bp.a ≤ sAlloc.mem.length ∧
      FrameInv cfg (fun x => Mut x ∨ (yPtr ≤ x ∧ x < yPtr + bp.a)) dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr 0 0 0 0 0)
        vs cs (bp.a + (bp.m * 370 + 360) + 240) s
  let PostAll : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 20) s0 s' ∧
      s'.mem.length + 10 ≤ s0.mem.length + csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT ∧
      T3CheckSlotPost cfg dataBits witBits s0.mem
        [cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap] s'.mem res
  have hS1 : MiniStateOk lib (seqMini (csLoadBp 1 |>.compile 0) (setLocalProg 0 18))
      cfg dataBits witBits S0 S1 20 :=
    miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
      (by have : (csLoadBp 1).timeCost ≤ 12 := (by decide); omega)
      (miniStateOk_setVar (i := 18) (e := csLoadBp 1) (P := S0) (Q := S1) (Δ := 10)
        (envOf := readEnv fp 20)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hs := (hload 1 (by decide) s 10
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              0 0 0 0 0 0 0 0 0 0) hf.2.1 rfl).1
          have hm : (csLoadBp 1).memCost ≤ 14 := by decide
          exact ⟨hf, hs, by
            have := hf.2.2; have hmm := hmmBud; dsimp only [csBodyMem] at hmm; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          have hev := (hload 1 (by decide) s 10
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              0 0 0 0 0 0 0 0 0 0) hf.2.1 rfl).2
          change (csLoadBp 1).eval cfg witBits s.mem _ = bp.m at hev
          rw [hev, csEnv_upd.1] at hf'
          have hm : (csLoadBp 1).memCost ≤ 14 := by decide
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS2 : MiniStateOk lib (seqMini (csLoadBp 0 |>.compile 0) (setLocalProg 0 19))
      cfg dataBits witBits S1 S2 20 :=
    miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
      (by have : (csLoadBp 0).timeCost ≤ 12 := (by decide); omega)
      (miniStateOk_setVar (i := 19) (e := csLoadBp 0) (P := S1) (Q := S2) (Δ := 40)
        (envOf := readEnv fp 20)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hs := (hload 0 (by decide) s 40
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.m 0 0 0 0 0 0 0 0 0) hf.2.1 rfl).1
          have hm : (csLoadBp 0).memCost ≤ 14 := by decide
          exact ⟨hf, hs, by
            have := hf.2.2; have hmm := hmmBud; dsimp only [csBodyMem] at hmm; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          have hev := (hload 0 (by decide) s 40
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.m 0 0 0 0 0 0 0 0 0) hf.2.1 rfl).2
          change (csLoadBp 0).eval cfg witBits s.mem _ = bp.irred at hev
          rw [hev, csEnv_upd.2.1] at hf'
          have hm : (csLoadBp 0).memCost ≤ 14 := by decide
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  let aT2 : List (MiniExpr 20) := [.var 19, .var 18, .var 5, .var 5]
  have hS3 : MiniStateOk lib (seqMini (compileArgs 0 aT2)
      (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 11)))
      cfg dataBits witBits S2 S3 (bp.m * 198 + 340) := by
    intro _ hext
    refine (miniStateOk_mono (lib := lib) (c' := bp.m * 198 + 340) (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 20) (s0 := s0) (vs := vs) (cs := cs)
      (P := S2) (Q := S3) (Δ := 70) (i := 11) (argEs := aT2)
      (PreMem := fun _ args => ∃ irred m a b', args = [irred, m, a, b'] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b' < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (PostMem := fun _ args _ res => ∃ irred m a b', args = [irred, m, a, b'] ∧
        res = [gfMul irred m a b'])
      (MemExtra := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (TimeCost := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
      (maxExtra := 5 + 4 + 14 * 4 + (bp.m * 370 + 360))
      (maxTime := 2 + 6 * 4 + (bp.m * 198 + 262)) (envOf := readEnv fp 20) hGfMul
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s hf => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmA : argsMemCost aT2 ≤ 50 := by decide
        have hm70 : 70 + argsMemCost aT2 + (5 + 4 + 14 * 4 + (bp.m * 370 + 360)) + 20 ≤
            csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT := by
          dsimp only [csBodyMem]
          have h1 : 70 + argsMemCost aT2 + (5 + 4 + 14 * 4 + (bp.m * 370 + 360)) + 20 ≤
              (bp.m * 370 + 360) + 900 :=
            (fun c (hc : c ≤ 50) x => by omega :
              ∀ c, c ≤ 50 → ∀ x, 70 + c + (5 + 4 + 14 * 4 + x) + 20 ≤ x + 900)
              (argsMemCost aT2) hmA (bp.m * 370 + 360)
          have h2 : (bp.m * 370 + 360) + 900 ≤
              bp.a + (bp.m * 370 + 360) + (b + 1) * csIdxStepMem bp.m +
                (bp.m + 1) * csBitStepMem + cbMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
                (bp.D + 1) * 100 + 900 := by
            have ha := Nat.le_add_left (bp.m * 370 + 360) bp.a
            have hb1 := Nat.le_trans ha (Nat.le_add_right _ ((b + 1) * csIdxStepMem bp.m))
            have hb2 := Nat.le_trans hb1 (Nat.le_add_right _ ((bp.m + 1) * csBitStepMem))
            have hb3 := Nat.le_trans hb2
              (Nat.le_add_right _ (cbMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT))
            have hb4 := Nat.le_trans hb3 (Nat.le_add_right _ ((bp.D + 1) * 100))
            exact Nat.add_le_add_right hb4 900
          exact Nat.le_trans h1 h2
        have hEvA : evalArgs cfg witBits s.mem
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.m bp.irred 0 0 0 0 0 0 0 0) aT2 = [bp.irred, bp.m, ti, ti] := rfl
        refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial⟩,
          ⟨bp.irred, bp.m, ti, ti, rfl, hir0, hir1, hti, hti, hm2W⟩, le_rfl, le_rfl, ?_⟩
        rw [hEvA]
        rw [show ([bp.irred, bp.m, ti, ti] : List ℕ).getD 1 0 = bp.m from rfl]
        have hbd1 : s.mem.length + argsMemCost aT2 +
            (5 + 4 + 14 * 4 + (bp.m * 370 + 360)) + 20 ≤
            s0.mem.length + (70 + argsMemCost aT2 +
              (5 + 4 + 14 * 4 + (bp.m * 370 + 360)) + 20) :=
          bd_add3_pull hf.2.2
        exact le_trans hbd1 (le_trans (Nat.add_le_add_left hm70 s0.mem.length)
          (by simpa only [Nat.add_assoc] using hmmBud)))
      (fun s s' rv hf hf' _ hpost => by
        rcases hpost with ⟨ir', m', a', b', ha, hres⟩
        rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
        have hEvA : evalArgs cfg witBits s.mem
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.m bp.irred 0 0 0 0 0 0 0 0) aT2 = [bp.irred, bp.m, ti, ti] := rfl
        rw [hEvA] at ha
        simp only [List.cons.injEq, and_true] at ha
        rcases ha with ⟨rfl, rfl, rfl, rfl⟩; cases hres
        rw [csEnv_upd.2.2.2.1] at hf'
        have hmA : argsMemCost aT2 ≤ 50 := by decide
        have hmStep : 70 + argsMemCost aT2 + (5 + 4 + 14 * 4 + (bp.m * 370 + 360)) + 12 ≤
            bp.m * 370 + 360 + 200 :=
          cs_bstar_step3 (argsMemCost aT2) bp.m hmA
        exact ⟨hf'.1, hf'.2.1, bd_post3 hf'.2.2 hmStep⟩))) hext
    have : argsTimeCost aT2 ≤ 40 := by decide
    omega
  have hS4 : MiniStateOk lib (seqMini (csLoadBp 6 |>.compile 0)
      (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 12)))
      cfg dataBits witBits S3 (fun s => ∃ yPtr, S4At yPtr s) 25 :=
    miniStateOk_mono (c' := 25) (fun _ h => h) (fun _ h => h)
      (by have : (csLoadBp 6).timeCost ≤ 12 := (by decide); omega)
      (miniStateOk_allocSet (i := 12) (lenE := csLoadBp 6) (envOf := readEnv fp 20)
        (P := S3) (Q := fun s => ∃ yPtr, S4At yPtr s)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          let env3 := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 0 0 0 0 0 0
          have hs := (hload 6 (by decide) s (bp.m * 370 + 360 + 200) env3 hf.2.1 rfl).1
          have hev := (hload 6 (by decide) s (bp.m * 370 + 360 + 200) env3 hf.2.1 rfl).2
          change (csLoadBp 6).eval cfg witBits s.mem env3 = bp.a at hev
          have hm : (csLoadBp 6).memCost ≤ 14 := by decide
          rw [hev]
          exact ⟨hf, hs,
            bd_mem3_max hf.2.2 (cs_bstar_s3_alloc _ _ _ b bp.D bp.hIdx bp.logQ bp.wT hm) hmmBud⟩)
        (fun s s' ptr hf h1 _ hf' _ hz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf' hz
          let env3 := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 0 0 0 0 0 0
          have hev := (hload 6 (by decide) s (bp.m * 370 + 360 + 200) env3 hf.2.1 rfl).2
          change (csLoadBp 6).eval cfg witBits s.mem env3 = bp.a at hev
          have hm : (csLoadBp 6).memCost ≤ 14 := by decide
          rw [hev] at hz
          rw [hev, csEnv_upd.2.2.2.2.1] at hf'
          have hyLen : ptr + bp.a ≤ s'.mem.length := by
            have hsome := hz (bp.a - 1) (Nat.sub_lt haPos Nat.one_pos)
            have hlt : ptr + (bp.a - 1) < s'.mem.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsome; cases hsome
            omega
          have hyW : ptr + bp.a < 2 ^ cfg.W := by
            have h1 := hf'.2.2
            have hStep4 : (bp.m * 370 + 360 + 200) + bp.a + (csLoadBp 6).memCost + 12 ≤
                bp.a + (bp.m * 370 + 360) + 900 :=
              cs_bstar_step4 bp.m bp.a (csLoadBp 6).memCost hm
            have hBody : bp.a + (bp.m * 370 + 360) + 900 ≤
                csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT := by
              dsimp only [csBodyMem]
              have ha := Nat.le_add_right (bp.a + (bp.m * 370 + 360))
                ((b + 1) * csIdxStepMem bp.m)
              have hb1 := Nat.le_trans ha (Nat.le_add_right _ ((bp.m + 1) * csBitStepMem))
              have hb2 := Nat.le_trans hb1
                (Nat.le_add_right _ (cbMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT))
              have hb3 := Nat.le_trans hb2 (Nat.le_add_right _ ((bp.D + 1) * 100))
              exact Nat.add_le_add_right hb3 900
            exact lt_of_le_of_lt (le_trans hyLen (le_trans h1
              (le_trans (Nat.add_le_add_left (le_trans hStep4 hBody) s0.mem.length) hmmBud)))
              cfg.hMaxW
          exact ⟨ptr, s', le_trans hf.2.1.1 h1, hyLen, hyW, memFrame_refl_t3 _ _ s', hyLen,
            hf'.1, hf'.2.1,
            bd_post3 hf'.2.2 (cs_bstar_s4_post bp.m bp.a (csLoadBp 6).memCost hm)⟩))
  have hS5 : MiniStateOk lib (seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0)
      (setLocalProg 0 13))
      cfg dataBits witBits (fun s => ∃ yPtr, S4At yPtr s) (fun s => ∃ yPtr, S5At yPtr s) 10 :=
    fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨yPtr, sAlloc, hA1, hA2, hyW, hfrA, hAL,
        hf⟩ hcont' =>
      let Mut' := fun x => Mut x ∨ (yPtr ≤ x ∧ x < yPtr + bp.a)
      let hSet := miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 20) (s0 := s0) (vs := vs) (cs := cs)
          (i := 13) (e := (MiniExpr.const 0 : MiniExpr 20))
          (P := fun s =>
            MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
              sAlloc s ∧
            yPtr + bp.a ≤ s.mem.length ∧
            FrameInv cfg Mut' dataBits witBits fp 20 s0
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
                bp.m bp.irred 0 t2 yPtr 0
                0 0 0 0) vs cs (bp.a + (bp.m * 370 + 360) + 226) s)
          (Q := S5At yPtr) (envOf := readEnv fp 20)
          (fun s ⟨_, _, hf1⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hm0 : (MiniExpr.const 0 : MiniExpr 20).memCost = 2 := rfl
            rw [hm0]
            exact ⟨hf1, Nat.two_pow_pos _,
              bd_mem2_max hf1.2.2 (cs_bstar_s4_pre bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT) hmmBud⟩)
          (fun s s' ⟨hfrS, hyl, hf1⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf1.1,
              csEnv_upd.2.2.2.2.2.1] at hf'
            have hfrS' := memFrame_alloc_fp_step hfrS hfr'
            have hm0 : (MiniExpr.const 0 : MiniExpr 20).memCost = 2 := rfl
            rw [hm0] at hf'
            exact ⟨sAlloc, hA1, le_trans hyl hfr'.1, hyW, hfrS', hAL, hf'.1, hf'.2.1,
              bd_post2 hf'.2.2 (cs_bstar_s5_post bp.m bp.a)⟩))
      hSet he' hc' hrel' hlen' hpc' ⟨hfrA, hA2, hf⟩ fun s' hpc'' hpost =>
        hcont' s' hpc'' ⟨yPtr, hpost⟩
  let restProg := seqMini
    (whileMini ((MiniExpr.bin .lt (.var 13) (.var 4) : MiniExpr 20).compile 0)
      (seqMini (seqMini (compileArgs 0 ([.var 19, .var 18, .var 5,
          .load (.bin .add (.var 2) (.var 13))] : List (MiniExpr 20)))
        (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 16)))
      (seqMini (seqMini (compileArgs 0 ([.var 19, .var 18, .var 11,
          .load (.bin .add (.var 3) (.var 13))] : List (MiniExpr 20)))
        (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 17)))
      (seqMini (seqMini ((MiniExpr.bin .bxor (.bin .bxor (.load (.bin .add (.var 1) (.var 13)))
          (.var 16)) (.var 17) : MiniExpr 20).compile 0) (setLocalProg 0 15))
      (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0) (setLocalProg 0 14))
      (seqMini (whileMini ((MiniExpr.bin .lt (.var 14) (.var 18) : MiniExpr 20).compile 0)
        (seqMini (csBitStoreProg (.bin .mul (.var 13) (.var 18)) (.var 15))
          (seqMini ((MiniExpr.bin .add (.var 14) (.const 1) : MiniExpr 20).compile 0)
            (setLocalProg 0 14))))
      (seqMini ((MiniExpr.bin .add (.var 13) (.const 1) : MiniExpr 20).compile 0)
        (setLocalProg 0 13))))))))
    (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0) (setLocalProg 0 14))
    (seqMini (whileMini ((MiniExpr.bin .lt (.var 14) (.var 18) : MiniExpr 20).compile 0)
      (seqMini (csBitStoreProg (.bin .mul (.var 4) (.var 18)) (.var 6))
        (seqMini ((MiniExpr.bin .add (.var 14) (.const 1) : MiniExpr 20).compile 0)
          (setLocalProg 0 14))))
    (seqMini (seqMini (compileArgs 0 [.var 0, .var 12, .var 18, csLoadBp 6, csLoadBp 3, csLoadBp 5,
        csLoadBp 4, csLoadBp 7, .bin .add (.var 7) (.const 1)])
      (seqMini [⟨.call, cbOff⟩] (setLocalProg 0 10)))
    (seqMini ((MiniExpr.var 10 : MiniExpr 20).compile 0) freeFrameProg))))
  have hRest : MiniStateOk lib restProg cfg dataBits witBits (fun s => ∃ yPtr, S5At yPtr s)
      PostAll ((b + 1) * (csIdxStepTime bp.m + 20) + (bp.m + 1) * csBitStepTime +
        cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 300) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
      ⟨yPtr, sAlloc, hA1, hA2, hyW, hfrA, hAL, hf5⟩ hcont'
    let Mut' := fun x => Mut x ∨ (yPtr ≤ x ∧ x < yPtr + bp.a)
    let ΔBase := bp.a + (bp.m * 370 + 360) + 240
    let PAfterFill : MiniState → Prop := fun s =>
      ∃ l14 l15 l16 l17, yPtr + bp.a ≤ s.mem.length ∧
        MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
          sAlloc s ∧
        (∀ idx bit, idx < b → bit < bp.m →
          s.mem.getD (yPtr + idx * bp.m + bit) 0 = if (yFn idx).testBit bit then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 20 s0
          (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr b l14 l15
            l16 l17)
          vs cs (ΔBase + (b + 1) * csIdxStepMem bp.m) s
    have hFill : MiniStateOk lib _ cfg dataBits witBits
        (fun s => yPtr + bp.a ≤ s.mem.length ∧
          MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
            sAlloc s ∧
          FrameInv cfg Mut' dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
              bp.m bp.irred 0 t2 yPtr 0 0 0 0 0)
            vs cs ΔBase s)
        PAfterFill ((b + 1) * (csIdxStepTime bp.m + 20)) :=
      csFillYLoop_execOk (lib := lib) (cfg := cfg) (Mut := Mut')
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (orig := orig) (s0 := s0)
        (sAlloc := sAlloc) (vs := vs) (cs := cs) (cfgPtr := cfgPtr) (xPtPtr := xPtPtr)
        (v1Ptr := v1Ptr) (v2Ptr := v2Ptr) (b := b) (ti := ti) (ui := ui) (slotOff := slotOff)
        (yPtr := yPtr) (ΔBase := ΔBase) (bp := bp) (xPt := xPt) (v1 := v1) (v2 := v2) gfMulOff
        hGfMul hbp haE hti hvM horigFp hfr0
        (fun _ h1 h2 => Or.inr ⟨h1, h2⟩) (by omega) hAL hA1 hyW hbW
        (fun s Δ hs hΔ => by
          have hB : bp.a + (bp.m * 370 + 360) + (b + 1) * csIdxStepMem bp.m + 900 ≤
              csBodyMem bp.m bp.a b bp.D bp.hIdx bp.logQ bp.wT := by
            dsimp only [csBodyMem]
            have h1 := Nat.le_add_right
              (bp.a + (bp.m * 370 + 360) + (b + 1) * csIdxStepMem bp.m)
              ((bp.m + 1) * csBitStepMem)
            have h2 := Nat.le_trans h1 (Nat.le_add_right _ (cbMem bp.m bp.a bp.logQ bp.D bp.hIdx
              bp.wT))
            have h3 := Nat.le_trans h2 (Nat.le_add_right _ ((bp.D + 1) * 100))
            exact Nat.add_le_add_right h3 900
          have hA : Δ + (bp.m * 370 + 360) + 220 ≤
              bp.a + (bp.m * 370 + 360) + (b + 1) * csIdxStepMem bp.m + 240 :=
            cs_bstar_fill_hA bp.a (bp.m * 370 + 360) ((b + 1) * csIdxStepMem bp.m) Δ
              (bp.m * 370 + 360) 220 hΔ
          exact cs_bstar_fill_bud hs hA hB hmmBud)
    let PAfterInitU : MiniState → Prop := fun s =>
      ∃ l15 l16 l17, yPtr + bp.a ≤ s.mem.length ∧
        MemFrame cfg.M (fun x => (yPtr ≤ x ∧ x < yPtr + bp.a) ∨ (fp ≤ x ∧ x < fp + 20))
          sAlloc s ∧
        (∀ idx bit, idx < b → bit < bp.m →
          s.mem.getD (yPtr + idx * bp.m + bit) 0 = if (yFn idx).testBit bit then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 20 s0
          (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr b 0 l15
            l16 l17)
          vs cs (ΔBase + (b + 1) * csIdxStepMem bp.m + 15) s
    let PAfterU : MiniState → Prop := fun s =>
      ∃ l15 l16 l17, yPtr + bp.a ≤ s.mem.length ∧
        (∀ idx bit, idx < b → bit < bp.m →
          s.mem.getD (yPtr + idx * bp.m + bit) 0 = if (yFn idx).testBit bit then 1 else 0) ∧
        (∀ bit, bit < bp.m →
          s.mem.getD (yPtr + b * bp.m + bit) 0 = if ui.testBit bit then 1 else 0) ∧
        FrameInv cfg Mut' dataBits witBits fp 20 s0
          (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr b bp.m l15
            l16 l17)
          vs cs (ΔBase + (b + 1) * csIdxStepMem bp.m + 15 + (bp.m + 1) * csBitStepMem) s
    let PAfterCb : MiniState → Prop := fun s =>
      ∃ l15 l16 l17, FrameInv cfg Mut' dataBits witBits fp 20 s0
        (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.m bp.irred
          (if t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1 v2 b ti ui slotOff
            then 1 else 0)
          t2 yPtr b bp.m l15 l16 l17)
        vs cs (ΔBase + (b + 1) * csIdxStepMem bp.m + 15 + (bp.m + 1) * csBitStepMem +
          cbMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 200) s
    have hInitU : MiniStateOk lib
        (seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0) (setLocalProg 0 14))
        cfg dataBits witBits PAfterFill PAfterInitU 10 :=
      miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 20) (s0 := s0) (vs := vs) (cs := cs)
          (i := 14) (e := (MiniExpr.const 0 : MiniExpr 20)) (envOf := readEnv fp 20)
          (fun s ⟨l14, l15, l16, l17, hyl, hfrS, hm, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hm0 : (MiniExpr.const 0 : MiniExpr 20).memCost = 2 := rfl
            exact ⟨hf, Nat.two_pow_pos _, by
              have := hf.2.2; have hmm := hmmBud; dsimp only [csBodyMem, ΔBase] at hmm; omega⟩)
          (fun s s' ⟨l14, l15, l16, l17, hyl, hfrS, hm, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1,
              csEnv_upd.2.2.2.2.2.2.1] at hf'
            have hfrS' := memFrame_alloc_fp_step hfrS hfr'
            have hm' : ∀ idx bit, idx < b → bit < bp.m →
                s'.mem.getD (yPtr + idx * bp.m + bit) 0 =
                  if (yFn idx).testBit bit then 1 else 0 := by
              intro idx bit hidx hb'
              have hlt : yPtr + idx * bp.m + bit < s.mem.length := by
                have h1 := Nat.mul_le_mul_right bp.m (by omega : idx + 1 ≤ b)
                rw [Nat.succ_mul] at h1
                have : idx * bp.m + bit < bp.a := by rw [haE, Nat.succ_mul]; omega
                omega
              have hnotFp : ¬ (fp ≤ yPtr + idx * bp.m + bit ∧
                  yPtr + idx * bp.m + bit < fp + 20) := by omega
              have hneM : yPtr + idx * bp.m + bit ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hfr'.2 _ hlt hnotFp hneM,
                ← List.getD_eq_getElem?_getD, hm idx bit hidx hb']
            have hm0 : (MiniExpr.const 0 : MiniExpr 20).memCost = 2 := rfl
            exact ⟨l15, l16, l17, le_trans hyl hfr'.1, hfrS', hm', hf'.1, hf'.2.1,
              by have := hf'.2.2; omega⟩))
    have hBitU : MiniStateOk lib
        (whileMini ((MiniExpr.bin .lt (.var 14) (.var 18) : MiniExpr 20).compile 0)
          (seqMini (csBitStoreProg (.bin .mul (.var 4) (.var 18)) (.var 6))
            (seqMini ((MiniExpr.bin .add (.var 14) (.const 1) : MiniExpr 20).compile 0)
              (setLocalProg 0 14))))
        cfg dataBits witBits PAfterInitU PAfterU ((bp.m + 1) * csBitStepTime) := by
      intro codeW hextW offW msW bW remW hcW hrelW hlenW hpcW ⟨l15, l16, l17, hyl, hfrS, hm, hf⟩
        hcontW
      let envU : ℕ → Fin 20 → ℕ := fun bit =>
        csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
          bp.m bp.irred 0 t2 yPtr b bit l15 l16 l17
      have haU : b * bp.m + bp.m ≤ bp.a := by rw [haE, Nat.add_mul, Nat.one_mul]
      exact csWriteBits_execOk (hAlloc := by omega) (lib := lib) (cfg := cfg) (Mut := Mut')
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (s0 := s0) (sStart := msW)
        (vs := vs) (cs := cs) (yPtr := yPtr) (a := bp.a) (dstOff := b * bp.m)
        (val := ui) (m := bp.m) (Δ0 := ΔBase + (b + 1) * csIdxStepMem bp.m + 15)
        (dstExpr := .bin .mul (.var 4) (.var 18)) (valExpr := .var 6) (envAt := envU)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun r r' => csEnv_upd.2.2.2.2.2.2.1)
        (fun _ h1 h2 => Or.inr ⟨h1, h2⟩) (by omega) hyl haU hyW hmW
        (fun mem r _ => ⟨⟨by simp [isMiniBinOp], trivial, trivial,
          by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, envU]
             have h1 : b * bp.m + bp.m ≤ bp.a := haU
             have h2 : bp.a < 2 ^ cfg.W := by omega
             exact lt_of_le_of_lt (Nat.le_add_right _ bp.m) (lt_of_le_of_lt h1 h2)⟩, rfl⟩)
        (fun _ _ _ => ⟨trivial, rfl⟩)
        ⟨by decide, by decide, by decide, by decide⟩
        (fun s Δ' hs' hΔ' => by
          have hmm := hmmBud; dsimp only [csBodyMem, ΔBase] at hmm; omega)
        hextW hcW hrelW hlenW hpcW ⟨memFrame_refl_t3 _ _ msW, hf⟩
        fun s' hpc' ⟨hfrSub, hbitsU, hf'⟩ => by
          have hm' : ∀ idx bit, idx < b → bit < bp.m →
              s'.mem.getD (yPtr + idx * bp.m + bit) 0 =
                if (yFn idx).testBit bit then 1 else 0 := by
            intro idx bit hidx hb'
            have hlt : yPtr + idx * bp.m + bit < msW.mem.length := by
              have : idx * bp.m + bit < bp.a := by
                have := Nat.mul_le_mul_right bp.m (by omega : idx + 1 ≤ b)
                rw [Nat.succ_mul] at this; omega
              omega
            have hnotSub : ¬ ((yPtr + b * bp.m ≤ yPtr + idx * bp.m + bit ∧
                yPtr + idx * bp.m + bit < yPtr + b * bp.m + bp.m) ∨
                (fp ≤ yPtr + idx * bp.m + bit ∧ yPtr + idx * bp.m + bit < fp + 20)) := by
              intro h
              rcases h with ⟨h1, _⟩ | ⟨_, _⟩
              · have h2 : (idx + 1) * bp.m ≤ b * bp.m := Nat.mul_le_mul_right bp.m hidx
                rw [Nat.succ_mul] at h2; omega
              · omega
            have hneM : yPtr + idx * bp.m + bit ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            rw [List.getD_eq_getElem?_getD, hfrSub.2 _ hlt hnotSub hneM,
              ← List.getD_eq_getElem?_getD, hm idx bit hidx hb']
          exact hcontW s' hpc' ⟨l15, l16, l17, le_trans hyl hfrSub.1, hm', hbitsU, hf'.1,
            hf'.2.1, by have := hf'.2.2; omega⟩
    let argsCb : List (MiniExpr 20) :=
      [.var 0, .var 12, .var 18, csLoadBp 6, csLoadBp 3, csLoadBp 5, csLoadBp 4, csLoadBp 7,
        .bin .add (.var 7) (.const 1)]
    have hCbCall : MiniStateOk lib
        (seqMini (compileArgs 0 argsCb) (seqMini [⟨.call, cbOff⟩] (setLocalProg 0 10)))
        cfg dataBits witBits PAfterU PAfterCb
        (cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 150) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib)
        (c' := cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 150)
        (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 20) (s0 := s0) (vs := vs) (cs := cs)
        (i := 10) (argEs := argsCb)
        (PreMem := CheckBStarPre cfg) (PostMem := CheckBStarPost cfg dataBits witBits)
        (MemExtra := fun args => cbMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
          (args.getD 5 0) (args.getD 6 0) (args.getD 7 0))
        (TimeCost := fun args => cbTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
          (args.getD 5 0) (args.getD 6 0) (args.getD 7 0))
        (maxExtra := cbMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT)
        (maxTime := cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT)
        (envOf := readEnv fp 20) hCb
        (fun _ _ _ hfr hp => checkBStarPre_frameFalse hfr hp)
        (fun _ _ _ _ _ _ hp => checkBStarPre_callPush hp)
        (fun _ _ _ _ _ h01 _ hp => checkBStarPost_frame h01 hp)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, hres, _, _⟩ => by rw [hres]; rfl)
        (fun s ⟨l15, l16, l17, hyl, hmY, hmU, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          let envC := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr
            b bp.m l15 l16 l17
          have hs6 := (hload 6 (by decide) s 0 envC hf.2.1 rfl).1
          have hev6 := (hload 6 (by decide) s 0 envC hf.2.1 rfl).2
          have hs3 := (hload 3 (by decide) s 0 envC hf.2.1 rfl).1
          have hev3 := (hload 3 (by decide) s 0 envC hf.2.1 rfl).2
          have hs5 := (hload 5 (by decide) s 0 envC hf.2.1 rfl).1
          have hev5 := (hload 5 (by decide) s 0 envC hf.2.1 rfl).2
          have hs4 := (hload 4 (by decide) s 0 envC hf.2.1 rfl).1
          have hev4 := (hload 4 (by decide) s 0 envC hf.2.1 rfl).2
          have hs7 := (hload 7 (by decide) s 0 envC hf.2.1 rfl).1
          have hev7 := (hload 7 (by decide) s 0 envC hf.2.1 rfl).2
          change (csLoadBp 6).eval cfg witBits s.mem envC = bp.a at hev6
          change (csLoadBp 3).eval cfg witBits s.mem envC = bp.logQ at hev3
          change (csLoadBp 5).eval cfg witBits s.mem envC = bp.D at hev5
          change (csLoadBp 4).eval cfg witBits s.mem envC = bp.hIdx at hev4
          change (csLoadBp 7).eval cfg witBits s.mem envC = bp.wT at hev7
          have hev7r : envC 7 = slotOff := rfl
          have hev8 : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 20).eval cfg witBits
              s.mem envC = slotOff + 1 := rfl
          have has : argsSafe cfg witBits s.mem envC argsCb :=
            ⟨trivial, trivial, trivial, hs6, hs3, hs5, hs4, hs7,
              ⟨by simp [isMiniBinOp], trivial, h1W,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hev7r]; omega⟩,
              trivial⟩
          have hevA : evalArgs cfg witBits s.mem envC argsCb =
              [cfgPtr, yPtr, bp.m, bp.a, bp.logQ, bp.D, bp.hIdx, bp.wT, slotOff + 1] := by
            dsimp only [argsCb, evalArgs, List.map]
            rw [hev6, hev3, hev5, hev4, hev7, hev8]; rfl
          have hbS := bstarBaseMemOk_frame (cs_memFrame_fromOrig hfr0 hf.2.1)
            (fun x hx ⟨h1, _⟩ => absurd h1 (Nat.not_le_of_gt (lt_of_lt_of_le hx horigFp))) hb
          have hyB : ∀ j, j < bp.a → yPtr + j < s.mem.length ∧ yPtr + j ≠ cfg.M ∧
              s.mem.getD (yPtr + j) 0 < 2 := by
            intro j hj
            have hneM : yPtr + j ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            have hpe := packFieldQuery_eq_mem hmY hmU j (by rw [← haE]; exact hj)
            refine ⟨by omega, hneM, ?_⟩
            by_cases h1 : s.mem.getD (yPtr + j) 0 = 1
            · rw [h1]; decide
            · have hmPos : 0 < bp.m := hm1
              have hmod : j % bp.m < bp.m := Nat.mod_lt j hmPos
              have hdiv : (j / bp.m) * bp.m + j % bp.m = j := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod j bp.m
              by_cases hs : j / bp.m < b
              · have hg := hmY (j / bp.m) (j % bp.m) hs hmod
                rw [Nat.add_assoc, hdiv] at hg; rw [hg]; split_ifs <;> decide
              · have hlt : j / bp.m < b + 1 :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← haE]; exact hj)
                have heq : j / bp.m = b := by omega
                have hg := hmU (j % bp.m) hmod
                rw [← heq, Nat.add_assoc, hdiv] at hg; rw [hg]; split_ifs <;> decide
          have hmS := bstarMemOk_of_base hbS hyW hyB
          have hmA : argsMemCost argsCb ≤ 180 := by decide
          refine ⟨hf, has, by rw [hevA]; exact ⟨cfgPtr, yPtr, slotOff + 1, bp, storedTbl, rfl, hbp,
            hmS, by omega, by omega, htb⟩, ?_, ?_, ?_⟩
          · rw [hevA]; exact le_rfl
          · rw [hevA]; exact le_rfl
          · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD_some]
            have := hf.2.2; have hmm := hmmBud; dsimp only [csBodyMem, ΔBase] at hmm; omega)
        (fun s s' rv ⟨l15, l16, l17, hyl, hmY, hmU, hf⟩ hf' _ hpost => by
          rcases hpost with ⟨c', y', m', a', lQ', D', hI', wT', pO', v', ha, hres, _, hv⟩
          let envC := csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap
            bp.m bp.irred 0 t2 yPtr
            b bp.m l15 l16 l17
          have hev6 := (hload 6 (by decide) s 0 envC hf.2.1 rfl).2
          have hev3 := (hload 3 (by decide) s 0 envC hf.2.1 rfl).2
          have hev5 := (hload 5 (by decide) s 0 envC hf.2.1 rfl).2
          have hev4 := (hload 4 (by decide) s 0 envC hf.2.1 rfl).2
          have hev7 := (hload 7 (by decide) s 0 envC hf.2.1 rfl).2
          have hev8 : (MiniExpr.bin .add (.var 7) (.const 1) : MiniExpr 20).eval cfg witBits
              s.mem envC = slotOff + 1 := rfl
          change (csLoadBp 6).eval cfg witBits s.mem envC = bp.a at hev6
          change (csLoadBp 3).eval cfg witBits s.mem envC = bp.logQ at hev3
          change (csLoadBp 5).eval cfg witBits s.mem envC = bp.D at hev5
          change (csLoadBp 4).eval cfg witBits s.mem envC = bp.hIdx at hev4
          change (csLoadBp 7).eval cfg witBits s.mem envC = bp.wT at hev7
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          dsimp only [argsCb, evalArgs, List.map] at ha
          rw [hev6, hev3, hev5, hev4, hev7, hev8] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; cases hres
          have hbS := bstarBaseMemOk_frame (cs_memFrame_fromOrig hfr0 hf.2.1)
            (fun x hx ⟨h1, _⟩ => absurd h1 (Nat.not_le_of_gt (lt_of_lt_of_le hx horigFp))) hb
          have hyB : ∀ j, j < bp.a → yPtr + j < s.mem.length ∧ yPtr + j ≠ cfg.M ∧
              s.mem.getD (yPtr + j) 0 < 2 := by
            intro j hj
            have hneM : yPtr + j ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            refine ⟨by omega, hneM, ?_⟩
            have hmPos : 0 < bp.m := hm1
            have hmod : j % bp.m < bp.m := Nat.mod_lt j hmPos
            have hdiv : (j / bp.m) * bp.m + j % bp.m = j := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod j bp.m
            by_cases hs : j / bp.m < b
            · have hg := hmY (j / bp.m) (j % bp.m) hs hmod
              rw [Nat.add_assoc, hdiv] at hg; rw [hg]; split_ifs <;> decide
            · have hlt : j / bp.m < b + 1 :=
                Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← haE]; exact hj)
              have heq : j / bp.m = b := by omega
              have hg := hmU (j % bp.m) hmod
              rw [← heq, Nat.add_assoc, hdiv] at hg; rw [hg]; split_ifs <;> decide
          have hmS := bstarMemOk_of_base hbS hyW hyB
          have hveq := hv bp storedTbl rfl rfl rfl rfl rfl rfl hbp hmS
            (by omega) (by omega) htb
          have hyEq : (fun r : Fin bp.a => decide (s.mem.getD (yPtr + r.1) 0 = 1)) =
              (fun j : Fin bp.a =>
                let slot := j.1 / bp.m
                let bit := j.1 % bp.m
                if slot < b then (yFn slot).testBit bit else ui.testBit bit) := by
            funext j
            have hpf := packFieldQuery_eq_mem hmY hmU j.1 (by rw [← haE]; exact j.2)
            rw [hpf]
            dsimp only [packFieldQuery]
            split_ifs <;> rfl
          have hev12 : (MiniExpr.var 12 : MiniExpr 20).eval cfg witBits s.mem
              (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.m bp.irred 0
                t2 yPtr b bp.m l15 l16 l17) = yPtr := rfl
          have hspecEq : checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a
              bp.wT bp.wH bp.Q bp.jBlk bp.tPos (decide (bp.cBit = 1))
              (fun pos => dataBits (bp.rp0 + pos.1)) (bstarArrExt dataBits bp) storedTbl
              (fun r => decide (s.mem.getD (yPtr + r.1) 0 = 1))
              (fun i => if slotOff + 1 + i < cfg.wLen then witBits (slotOff + 1 + i) else false) =
              t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1 v2 b ti ui slotOff := by
            dsimp only [t3CheckSlotSpec]
            rw [if_pos hw, hyEq]
          rw [hev12] at hveq
          rw [hspecEq] at hveq
          rw [csEnv_upd.2.2.1, hveq] at hf'
          have hmA : argsMemCost argsCb ≤ 180 := by decide
          exact ⟨l15, l16, l17, hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))) hext
      have : argsTimeCost argsCb ≤ 120 := by decide
      omega
    have hb0 := bstarBaseMemOk_frameFalse hfr0 hb
    have hvM0 := t3SlotVecMemOk_frameFalse hfr0 hvM
    let retE : MiniExpr 20 := .var 10
    have hRet : MiniStateOk lib (seqMini (retE.compile 0) freeFrameProg) cfg dataBits witBits
        PAfterCb PostAll 15 :=
      miniStateOk_mono (c' := 15) (fun _ h => h)
        (fun _ ⟨res, hm, hf, hml, hp⟩ => ⟨res, hm, hf, by
          have hmR : retE.memCost = 8 := rfl
          have hmm := hmmBud
          dsimp only [csBodyMem, ΔBase] at hmm hml ⊢
          rw [hmR] at hml
          omega, hp⟩)
        (by have : retE.timeCost = 4 := rfl; omega)
        (miniStateOk_returnExpr_shrink_pres (OrigMut := Mut) (Mut := Mut') (K := 20)
          (envOf := readEnv fp 20)
          (Δ := ΔBase + (b + 1) * csIdxStepMem bp.m + 15 + (bp.m + 1) * csBitStepMem +
            cbMem bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 200)
          (PostMem := T3CheckSlotPost cfg dataBits witBits)
          (args := [cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap])
          (fun x hx => Or.inl hx) hBound
          (fun s ⟨l15, l16, l17, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmR : retE.memCost = 8 := rfl
            have hmm := hmmBud; dsimp only [csBodyMem, ΔBase] at hmm
            rw [hmR]
            exact ⟨hf, trivial, by have := hf.2.2; omega⟩)
          (fun s s' ⟨l15, l16, l17, hf⟩ _ _ _ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hevR : retE.eval cfg witBits s.mem
                (csEnv cfgPtr xPtPtr v1Ptr v2Ptr b ti ui slotOff memCap timeCap bp.m bp.irred
                  (if t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1 v2 b ti ui slotOff
                    then 1 else 0)
                  t2 yPtr b bp.m l15 l16 l17) =
                if t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1 v2 b ti ui slotOff
                  then 1 else 0 := rfl
            rw [hevR]
            refine ⟨cfgPtr, xPtPtr, v1Ptr, v2Ptr, b, ti, ui, slotOff, memCap, timeCap,
              _, rfl, rfl, by split_ifs <;> decide,
              fun bp1 tbl1 xPt1 v11 v21 hval1 hb1 hvM1 haE1 hti1
                hui1 hsD1 hsH1 htb1 => ?_⟩
            obtain rfl := bstarParams_eq_of_base hb0 hb1
            have hxEq : ∀ idx, idx < b → xPt1 idx = xPt idx := fun idx hidx => by
              rw [← (hvM1.2.2.2 idx hidx).2.2.1, (hvM0.2.2.2 idx hidx).2.2.1]
            have hv1Eq : ∀ idx, idx < b → v11 idx = v1 idx := fun idx hidx => by
              rw [← (hvM1.2.2.2 idx hidx).2.2.2.2.2.2.1, (hvM0.2.2.2 idx hidx).2.2.2.2.2.2.1]
            have hv2Eq : ∀ idx, idx < b → v21 idx = v2 idx := fun idx hidx => by
              rw [← (hvM1.2.2.2 idx hidx).2.2.2.2.2.2.2.2.2.2.1,
                (hvM0.2.2.2 idx hidx).2.2.2.2.2.2.2.2.2.2.1]
            let yQ : Fin bp.a → Bool := fun j =>
              if j.1 / bp.m < b then
                (t3SlotYSpec bp.irred bp.m xPt v1 v2 ti (j.1 / bp.m)).testBit (j.1 % bp.m)
              else ui.testBit (j.1 % bp.m)
            let yQ1 : Fin bp.a → Bool := fun j =>
              if j.1 / bp.m < b then
                (t3SlotYSpec bp.irred bp.m xPt1 v11 v21 ti (j.1 / bp.m)).testBit (j.1 % bp.m)
              else ui.testBit (j.1 % bp.m)
            have hyEq' : yQ1 = yQ := by
              funext j
              by_cases hj : j.1 / bp.m < b
              · simp only [yQ1, yQ, hj, ↓reduceIte, t3SlotYSpec]
                rw [hxEq _ hj, hv1Eq _ hj, hv2Eq _ hj]
              · simp only [yQ1, yQ, hj, ↓reduceIte]
            apply t3_ite_bool_congr
            dsimp only [t3CheckSlotSpec]
            rw [if_pos hw, if_pos hw]
            change checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH
                bp.Q bp.jBlk bp.tPos (decide (bp.cBit = 1)) (fun pos => dataBits (bp.rp0 + pos.1))
                (bstarArrExt dataBits bp) storedTbl yQ
                (fun d => if slotOff + 1 + d < cfg.wLen then witBits (slotOff + 1 + d) else false) =
              checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH bp.Q
                bp.jBlk bp.tPos (decide (bp.cBit = 1)) (fun pos => dataBits (bp.rp0 + pos.1))
                (bstarArrExt dataBits bp) tbl1 yQ1
                (fun d => if slotOff + 1 + d < cfg.wLen then witBits (slotOff + 1 + d) else false)
            rw [hyEq',
              checkBStarWitness_tbl_congr dataBits witBits hb0 hb1 hval1 yQ (slotOff + 1)]))
    exact (miniStateOk_mono
      (c' := (b + 1) * (csIdxStepTime bp.m + 20) + (bp.m + 1) * csBitStepTime +
        cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 300)
      (fun _ h => h) (fun _ h => h) (by omega)
      (miniStateOk_seq hFill
        (miniStateOk_seq hInitU (miniStateOk_seq hBitU (miniStateOk_seq hCbCall hRet)))))
      he' hc' hrel' hlen' hpc' ⟨hA2, hfrA, hf5⟩ hcont'
  have hBlkEq :
      seqMini (seqMini (csLoadBp 1 |>.compile 0) (setLocalProg 0 18))
        (seqMini (seqMini (csLoadBp 0 |>.compile 0) (setLocalProg 0 19))
          (seqMini (seqMini (compileArgs 0 aT2)
              (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 11)))
            (seqMini (seqMini (csLoadBp 6 |>.compile 0)
                (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 12)))
              (seqMini (seqMini ((MiniExpr.const 0 : MiniExpr 20).compile 0)
                  (setLocalProg 0 13))
                restProg)))) =
        seqMini (csBStarProg gfMulOff cbOff)
          (seqMini ((MiniExpr.var 10 : MiniExpr 20).compile 0) freeFrameProg) := by
    dsimp only [csBStarProg, restProg, aT2]
    simp only [ct3_seqMini_assoc]
  rw [← hBlkEq]
  intro code hext
  exact miniStateOk_mono
    (c' := (bp.m * 198 + 262) + (b + 1) * (csIdxStepTime bp.m + 20) +
      (bp.m + 1) * csBitStepTime + cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 500)
    (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hS3
      (miniStateOk_seq hS4 (miniStateOk_seq hS5 hRest))))) hext

theorem t3CheckSlot_execOk {lib : List MiniInstr} {gfMulOff cbOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hCb : MiniSubSpec
      (checkBStarCode bstarOffs.offBStarHashCheck bstarOffs.offBStarCircuitCheck) lib cbOff
      cfg dataBits witBits (CheckBStarPre cfg) (CheckBStarPost cfg dataBits witBits)
      (fun args => cbMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0) (args.getD 7 0))
      (fun args => cbTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0) (args.getD 7 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (t3CheckSlotCode gfMulOff cbOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          T3CheckSlotPre cfg s.mem args ∧ s.mem.length + args.getD 8 0 + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + args.getD 8 0 ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          T3CheckSlotPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => args.getD 9 0) := by
  intro Mut args vs r cs
  let bodyMem : List ℕ → ℕ := fun a => a.getD 8 0 - (20 + 4 + 14 * 10)
  let bodyTime : List ℕ → ℕ := fun a => a.getD 9 0 - (2 + 6 * 10)
  have hBase : ∀ (Mut1 : ℕ → Prop) (args1 vs1 : List ℕ) (r1 : ℕ) (cs1 : List ℕ),
      MiniExecBlockOk lib (seqMini (allocFrameProg 10 20) (t3CheckSlotBody gfMulOff cbOff))
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut1 dataBits witBits s (args1 ++ vs1) (r1 :: cs1) ∧
          T3CheckSlotPre cfg s.mem args1 ∧
          s.mem.length + (20 + 4 + 14 * 10 + bodyMem args1) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut1 dataBits witBits s' (res ++ vs1) (r1 :: cs1) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (20 + 4 + 14 * 10 + bodyMem args1) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          T3CheckSlotPost cfg dataBits witBits s.mem args1 s'.mem res)
        (fun _ => 2 + 6 * 10 + bodyTime args1) :=
    miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 10) (K := 20)
      bodyMem bodyTime (body := t3CheckSlotBody gfMulOff cbOff)
      (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
      (PreMem := T3CheckSlotPre cfg) (PostMem := T3CheckSlotPost cfg dataBits witBits)
      (by decide)
      (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
      (fun Mut0 a0 vs0 cs0 fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => by
      intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
      rcases hpre with ⟨cfgPtr, xPtPtr, v1Ptr, v2Ptr, bArg, ti, ui, slotOff, memCap, timeCap,
        bp, storedTbl, xPt, v1, v2, rfl, hval, hb, hvM, haE, hti, hui, hsD, hsH,
        hmemC, htimeC, htb⟩
      have henv0 : (fun j : Fin 20 =>
          ([cfgPtr, xPtPtr, v1Ptr, v2Ptr, bArg, ti, ui, slotOff, memCap, timeCap] : List ℕ).getD
            j.1 0) =
          csEnv cfgPtr xPtPtr v1Ptr v2Ptr bArg ti ui slotOff memCap timeCap
            0 0 0 0 0 0 0 0 0 0 := by
        funext j; fin_cases j <;> rfl
      rw [henv0] at hf0
      have hbdM : csBodyMem bp.m bp.a bArg bp.D bp.hIdx bp.logQ bp.wT ≤
          bodyMem [cfgPtr, xPtPtr, v1Ptr, v2Ptr, bArg, ti, ui, slotOff, memCap, timeCap] := by
        dsimp only [bodyMem, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, csMem] at hmemC ⊢
        omega
      have hbdT : csBodyTime bp.m bp.a bArg bp.D bp.hIdx bp.logQ bp.wT ≤
          bodyTime [cfgPtr, xPtPtr, v1Ptr, v2Ptr, bArg, ti, ui, slotOff, memCap, timeCap] := by
        dsimp only [bodyTime, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, csTime] at htimeC ⊢
        omega
      have hmmBud : s0.mem.length +
          csBodyMem bp.m bp.a bArg bp.D bp.hIdx bp.logQ bp.wT ≤ cfg.maxMem := by
        have := Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
        omega
      let condW : MiniExpr 20 := .witBit (.var 7)
      let PostAll : MiniState → Prop := fun s' =>
        ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs0) cs0 ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 20) s0 s' ∧
          s'.mem.length ≤ s0.mem.length +
            bodyMem [cfgPtr, xPtPtr, v1Ptr, v2Ptr, bArg, ti, ui, slotOff, memCap, timeCap] ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          T3CheckSlotPost cfg dataBits witBits orig.mem
            [cfgPtr, xPtPtr, v1Ptr, v2Ptr, bArg, ti, ui, slotOff, memCap, timeCap] s'.mem res
      let ThenPre : MiniState → Prop := fun s =>
        ¬ (slotOff < cfg.wLen ∧ witBits slotOff = true) ∧
        FrameInv cfg Mut0 dataBits witBits fp 20 s0
          (csEnv cfgPtr xPtPtr v1Ptr v2Ptr bArg ti ui slotOff memCap timeCap
            0 0 0 0 0 0 0 0 0 0) vs0 cs0 10 s
      let ElsePre : MiniState → Prop := fun s =>
        (slotOff < cfg.wLen ∧ witBits slotOff = true) ∧
        FrameInv cfg Mut0 dataBits witBits fp 20 s0
          (csEnv cfgPtr xPtPtr v1Ptr v2Ptr bArg ti ui slotOff memCap timeCap
            0 0 0 0 0 0 0 0 0 0) vs0 cs0 10 s
      have hThen : MiniStateOk lib
          (seqMini csZeroCheckProg
            (seqMini ((MiniExpr.var 10 : MiniExpr 20).compile 0) freeFrameProg))
          cfg dataBits witBits ThenPre PostAll ((bp.D + 1) * 60 + 100) := by
        intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨hnotW, hf⟩ hcont'
        exact (miniStateOk_mono (c' := (bp.D + 1) * 60 + 100)
          (fun _ h => h)
          (fun _ ⟨res, hm, hf', hml, hp⟩ => ⟨res, hm, hf', by omega,
            by have := hmmBud; omega, t3CheckSlotPost_frame hfr0 hp⟩)
          le_rfl
          (csZeroCheckRet_execOk (memCap := memCap) (timeCap := timeCap)
            hval hb (by omega) hfr0 hsD hBound hnotW hmmBud))
          he' hc' hrel' hlen' hpc' hf hcont'
      have hElse : MiniStateOk lib
          (seqMini (csBStarProg gfMulOff cbOff)
            (seqMini ((MiniExpr.var 10 : MiniExpr 20).compile 0) freeFrameProg))
          cfg dataBits witBits ElsePre PostAll
          ((bp.m * 198 + 262) + (bArg + 1) * (csIdxStepTime bp.m + 20) +
            (bp.m + 1) * csBitStepTime + cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 500) := by
        intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨hw, hf⟩ hcont'
        exact (miniStateOk_mono
          (c' := (bp.m * 198 + 262) + (bArg + 1) * (csIdxStepTime bp.m + 20) +
            (bp.m + 1) * csBitStepTime + cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 500)
          (fun _ h => h)
          (fun _ ⟨res, hm, hf', hml, hp⟩ => ⟨res, hm, hf', by omega,
            by have := hmmBud; omega, t3CheckSlotPost_frame hfr0 hp⟩)
          le_rfl
          (csBStar_execOk (memCap := memCap) (timeCap := timeCap) hGfMul hCb hval hb hvM
            (by omega) hfr0 haE hti hui hsD hsH htb hBound hfp hfps0 hw hmmBud))
          he' hc' hrel' hlen' hpc' hf hcont'
      have hIf : MiniStateOk lib (t3CheckSlotBody gfMulOff cbOff) cfg dataBits witBits
          (fun s => FrameInv cfg Mut0 dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr bArg ti ui slotOff memCap timeCap
              0 0 0 0 0 0 0 0 0 0) vs0 cs0 0 s)
          PostAll
          (condW.timeCost + max ((bp.D + 1) * 60 + 100)
            ((bp.m * 198 + 262) + (bArg + 1) * (csIdxStepTime bp.m + 20) +
              (bp.m + 1) * csBitStepTime + cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT +
              500) + 2) :=
        miniStateOk_ifExpr (Mut := Mut0) (fp := fp)
          (P := fun s => FrameInv cfg Mut0 dataBits witBits fp 20 s0
            (csEnv cfgPtr xPtPtr v1Ptr v2Ptr bArg ti ui slotOff memCap timeCap
              0 0 0 0 0 0 0 0 0 0) vs0 cs0 0 s)
          (Q := PostAll) (readEnv fp 20) condW vs0 cs0
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : condW.memCost ≤ 10 := by decide
          have h100 : 100 ≤ csBodyMem bp.m bp.a bArg bp.D bp.hIdx bp.logQ bp.wT := by
            dsimp only [csBodyMem]; omega
          have hmm := hmmBud
          exact ⟨hf.1, trivial, by have := hf.2.2; omega⟩)
        (miniStateOk_mono (c' := (bp.D + 1) * 60 + 100)
          (fun s ⟨sm, hf, hev0, hfs, hfr, hml⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hnotW : ¬ (slotOff < cfg.wLen ∧ witBits slotOff = true) := by
              have h7 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr bArg ti ui slotOff memCap timeCap
                  0 0 0 0 0 0 0 0 0 0 7 = slotOff := rfl
              dsimp only [condW, MiniExpr.eval] at hev0
              simp only [h7] at hev0
              intro ⟨h1, h2⟩; simp [h1, h2] at hev0
            have hmc : condW.memCost ≤ 10 := by decide
            exact ⟨hnotW, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              by have := hf.2.2; omega⟩)
          (fun _ h => h) le_rfl hThen)
        (miniStateOk_mono
          (c' := (bp.m * 198 + 262) + (bArg + 1) * (csIdxStepTime bp.m + 20) +
            (bp.m + 1) * csBitStepTime + cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 500)
          (fun s ⟨sm, hf, hevnz, hfs, hfr, hml⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hw : slotOff < cfg.wLen ∧ witBits slotOff = true := by
              have h7 : csEnv cfgPtr xPtPtr v1Ptr v2Ptr bArg ti ui slotOff memCap timeCap
                  0 0 0 0 0 0 0 0 0 0 7 = slotOff := rfl
              dsimp only [condW, MiniExpr.eval] at hevnz
              simp only [h7] at hevnz
              by_cases h1 : slotOff < cfg.wLen <;> by_cases h2 : witBits slotOff = true <;> simp_all
            have hmc : condW.memCost ≤ 10 := by decide
            exact ⟨hw, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              by have := hf.2.2; omega⟩)
          (fun _ h => h) le_rfl hElse)
        (fun s ⟨_, hm, _, _, h4m, _⟩ => ⟨hm.hLen, h4m⟩)
        (fun s p ⟨res, hm, hfr, hml, h4m, hp⟩ => ⟨res,
          ⟨hm.hLen, hm.hMemLt, hm.hData, hm.hWit, hm.hStack, hm.hCStack, hm.hMutBound⟩,
          hfr, hml, h4m, hp⟩)
      have hTimeLe :
          condW.timeCost + max ((bp.D + 1) * 60 + 100)
            ((bp.m * 198 + 262) + (bArg + 1) * (csIdxStepTime bp.m + 20) +
              (bp.m + 1) * csBitStepTime + cbTime bp.m bp.a bp.logQ bp.D bp.hIdx bp.wT + 500) +
            2 ≤
          bodyTime [cfgPtr, xPtPtr, v1Ptr, v2Ptr, bArg, ti, ui, slotOff, memCap, timeCap] := by
        have hct : condW.timeCost ≤ 10 := by decide
        have hd : (bp.D + 1) * 60 ≤ (bp.D + 1) * 75 := Nat.mul_le_mul_left _ (by decide)
        dsimp only [csBodyTime] at hbdT
        omega
      exact (miniStateOk_mono
        (c' := bodyTime [cfgPtr, xPtPtr, v1Ptr, v2Ptr, bArg, ti, ui, slotOff, memCap, timeCap])
        (fun _ h => h) (fun _ ⟨res, hm, hfr, hml, _, hp⟩ => ⟨res, hm, hfr, hml, hp⟩)
        hTimeLe hIf)
        hext hc hrel hlenC hpc hf0 hcont)
  dsimp only [t3CheckSlotCode]
  intro code hext off ms b rem hc hrel hlen hpc ⟨hm, hp, hbm⟩ hcont
  rcases hp with ⟨c, xP, v1P, v2P, bA, ti, ui, sO, mC, tC, bp, tbl, xPt, v1, v2,
    rfl, hv, hb, hvM, haE, hti, hui, hsD, hsH, hmC, htC, htb⟩
  dsimp only [csMem, csTime, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, bodyMem, bodyTime] at hmC htC hbm hcont ⊢
  have hPre1 : MiniMachineOk cfg Mut dataBits witBits ms
      ([c, xP, v1P, v2P, bA, ti, ui, sO, mC, tC] ++ vs) (r :: cs) ∧
      T3CheckSlotPre cfg ms.mem [c, xP, v1P, v2P, bA, ti, ui, sO, mC, tC] ∧
      ms.mem.length + (20 + 4 + 14 * 10 + (mC - (20 + 4 + 14 * 10))) + 4 ≤ cfg.maxMem :=
    ⟨hm, ⟨c, xP, v1P, v2P, bA, ti, ui, sO, mC, tC, bp, tbl, xPt, v1, v2,
      rfl, hv, hb, hvM, haE, hti, hui, hsD, hsH, hmC, htC, htb⟩, by omega⟩
  exact miniHaltsWith_mono (by omega : (2 + 6 * 10 + (tC - (2 + 6 * 10))) + rem ≤ tC + rem)
    (hBase Mut [c, xP, v1P, v2P, bA, ti, ui, sO, mC, tC] vs r cs
      hext hc hrel hlen hpc hPre1
      fun ms' hpc' ⟨res, hm', hfr', hml', hmm', hp'⟩ => by
        dsimp only [bodyMem, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some] at hml'
        exact hcont ms' hpc' ⟨res, hm', hfr', by omega, hmm', hp'⟩)

theorem t3CheckSlot_spec {lib : List MiniInstr} {gfMulOff cbOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hCb : MiniSubSpec
      (checkBStarCode bstarOffs.offBStarHashCheck bstarOffs.offBStarCircuitCheck) lib cbOff
      cfg dataBits witBits (CheckBStarPre cfg) (CheckBStarPost cfg dataBits witBits)
      (fun args => cbMem (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0) (args.getD 7 0))
      (fun args => cbTime (args.getD 2 0) (args.getD 3 0) (args.getD 4 0) (args.getD 5 0)
        (args.getD 6 0) (args.getD 7 0)))
    (entryOff : ℕ)
    (hLen : entryOff + (t3CheckSlotCode gfMulOff cbOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (t3CheckSlotCode gfMulOff cbOff ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniSubSpec (t3CheckSlotCode gfMulOff cbOff) lib entryOff cfg dataBits witBits
      (T3CheckSlotPre cfg) (T3CheckSlotPost cfg dataBits witBits)
      (fun args => args.getD 8 0) (fun args => args.getD 9 0) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (t3CheckSlot_execOk hGfMul hCb)

end T3CheckSlot

/-! ### Subroutine 2: `t3ScoreRow` -/

section T3ScoreRow

/-- Locals (`K = 14`): `0: irred`, `1: m`, `2: q`, `3: cPtr`, `4: len`, `5: ti`, `6: rBase`,
`7: sStr`, `8: gT`, `9: cntAgree`, `10: ui`, `11: slotOff`, `12: prod`, `13: res`. -/
def t3ScoreRowBody (evalGFPolyOff gfMulOff : ℕ) : List MiniInstr :=
  let callG := seqMini (compileArgs 0 ([.var 0, .var 1, .var 3, .var 4, .var 5] :
    List (MiniExpr 14))) (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 8))
  let initCnt := seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 9)
  let initUi := seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10)
  let callProd := seqMini (compileArgs 0 ([.var 0, .var 1, .var 10, .var 8] :
    List (MiniExpr 14))) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 12))
  let uBitE : MiniExpr 14 := .witBit (.bin .add (.var 6) (.bin .mul (.var 10) (.var 7)))
  let matchE : MiniExpr 14 := .bin .eq uBitE (.bin .band (.var 12) (.const 1))
  let addCnt := seqMini ((MiniExpr.bin .add (.var 9) matchE : MiniExpr 14).compile 0)
    (setLocalProg 0 9)
  let incUi := seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 14).compile 0)
    (setLocalProg 0 10)
  let loop := whileMini ((MiniExpr.bin .lt (.var 10) (.var 2) : MiniExpr 14).compile 0)
    (seqMini callProd (seqMini addCnt incUi))
  let condAbs : MiniExpr 14 := .bin .lt (.bin .mul (.const 2) (.var 9)) (.var 2)
  let thenE : MiniExpr 14 := .bin .sub (.bin .mul (.const 2) (.var 9)) (.var 2)
  let elseE : MiniExpr 14 := .bin .sub (.var 2) (.bin .mul (.const 2) (.var 9))
  let setAbs := seqMini (condAbs.compile 0)
    (ifJzMini (seqMini (thenE.compile 0) (setLocalProg 0 13))
      (seqMini (elseE.compile 0) (setLocalProg 0 13)))
  let ret := seqMini ((MiniExpr.var 13 : MiniExpr 14).compile 0) freeFrameProg
  seqMini callG (seqMini initCnt (seqMini initUi (seqMini loop (seqMini setAbs ret))))

def t3ScoreRowCode (evalGFPolyOff gfMulOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 8 14) (t3ScoreRowBody evalGFPolyOff gfMulOff)

def srStepMem (m : ℕ) : ℕ :=
  (5 + 4 + 14 * 4 + (m * 370 + 360)) + 160

def srStepTime (m : ℕ) : ℕ :=
  (2 + 6 * 4 + (m * 198 + 262)) + 120

def srBodyMem (m q len : ℕ) : ℕ :=
  (7 + 4 + 14 * 5 + evalGFPolyMem m len) + (q + 1) * srStepMem m + 220

def srMem (m q len : ℕ) : ℕ :=
  14 + 4 + 14 * 8 + srBodyMem m q len

def srBodyTime (m q len : ℕ) : ℕ :=
  (2 + 6 * 5 + evalGFPolyTime m len) + (q + 1) * (srStepTime m + 20) + 180

def srTime (m q len : ℕ) : ℕ :=
  2 + 6 * 8 + srBodyTime m q len

private theorem sr_body_time_le (gTime q srTime : ℕ) :
    (gTime + 60) + (10 + (10 + ((q + 1) * (srTime + 20) + (65 + 15)))) ≤
      gTime + (q + 1) * (srTime + 20) + 180 :=
  (fun q1 : ℕ => by omega) ((q + 1) * (srTime + 20))

private theorem sr_hpre_aux (gMem gm u q1 a : ℕ) (ha : a = 32) (h : u + gm ≤ q1) :
    gMem + 90 + u + 20 + a + gm + 20 ≤ gMem + q1 + 220 := by omega

private theorem sr_hpre (gMem ui q srM a m : ℕ) (ha : a = 32)
    (hstep : ui * srM + (5 + 4 + 14 * 4 + (m * 370 + 360)) ≤ (q + 1) * srM) :
    gMem + 90 + ui * srM + 20 + a + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤
      gMem + (q + 1) * srM + 220 :=
  sr_hpre_aux gMem (5 + 4 + 14 * 4 + (m * 370 + 360)) (ui * srM) ((q + 1) * srM) a ha hstep

private theorem sr_step1_post_aux (gMem u gm : ℕ) :
    gMem + 90 + u + 20 + 32 + gm + 12 ≤ gMem + 90 + u + gm + 64 := by omega

private theorem sr_step1_post (gMem ui srM m : ℕ) :
    gMem + 90 + ui * srM + 20 + 32 + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 12 ≤
      gMem + 90 + ui * srM + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 64 :=
  sr_step1_post_aux gMem (ui * srM) (5 + 4 + 14 * 4 + (m * 370 + 360))

private theorem sr_p2_bd_aux (gMem gm u q1 mc : ℕ) (hmc : mc = 54) (h : u + gm + 160 ≤ q1) :
    gMem + 90 + u + gm + 64 + mc + 14 ≤ gMem + q1 + 220 := by omega

private theorem sr_p2_bd (gMem ui srM m q mc : ℕ) (hmc : mc = 54)
    (hstep : ui * srM + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 160 ≤ (q + 1) * srM) :
    gMem + 90 + ui * srM + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 64 + mc + 14 ≤
      gMem + (q + 1) * srM + 220 :=
  sr_p2_bd_aux gMem (5 + 4 + 14 * 4 + (m * 370 + 360)) (ui * srM) ((q + 1) * srM) mc hmc hstep

private theorem sr_p3_bd_aux (gMem gm u q1 mc : ℕ) (hmc : mc ≤ 14) (h : u + gm + 160 ≤ q1) :
    gMem + 90 + u + gm + 135 + mc + 14 ≤ gMem + q1 + 220 := by omega

private theorem sr_p3_bd (gMem ui srM m q mc : ℕ) (hmc : mc ≤ 14)
    (hstep : ui * srM + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 160 ≤ (q + 1) * srM) :
    gMem + 90 + ui * srM + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 135 + mc + 14 ≤
      gMem + (q + 1) * srM + 220 :=
  sr_p3_bd_aux gMem (5 + 4 + 14 * 4 + (m * 370 + 360)) (ui * srM) ((q + 1) * srM) mc hmc hstep

private theorem sr_while_bd (gMem ui q m mc : ℕ) (hui : ui ≤ q) (hmc : mc ≤ 20) :
    gMem + 90 + ui * srStepMem m + 20 + mc + 14 ≤
      gMem + (q + 1) * srStepMem m + 220 := by
  have h1 : ui * srStepMem m ≤ q * srStepMem m := Nat.mul_le_mul_right _ hui
  have h2 : 20 + mc + 14 ≤ srStepMem m + 130 := by
    dsimp only [srStepMem]
    exact (fun m3 : ℕ => by omega) (m * 370)
  rw [Nat.succ_mul]
  exact (fun u qs s (hA : u ≤ qs) (hB : 20 + mc + 14 ≤ s + 130) => by omega)
    (ui * srStepMem m) (q * srStepMem m) (srStepMem m) h1 h2

private theorem sr_abs_cond_pre (gMem q m len mc : ℕ) (hmc : mc ≤ 26)
    (hg : gMem = 7 + 4 + 14 * 5 + evalGFPolyMem m len) :
    gMem + 90 + (q + 1) * srStepMem m + mc + 14 ≤ srBodyMem m q len := by
  rw [hg]; dsimp only [srBodyMem]
  exact (fun ev qs : ℕ => by omega) (evalGFPolyMem m len) ((q + 1) * srStepMem m)

private theorem sr_abs_branch_pre (gMem q m mc : ℕ) (hmc : mc ≤ 30) :
    gMem + 90 + (q + 1) * srStepMem m + 30 + mc + 14 ≤
      gMem + (q + 1) * srStepMem m + 220 :=
  (fun qs : ℕ => by omega) ((q + 1) * srStepMem m)

private theorem sr_abs_branch_post (gMem q m mc : ℕ) (hmc : mc ≤ 30) :
    gMem + 90 + (q + 1) * srStepMem m + 30 + mc + 10 ≤
      gMem + 90 + (q + 1) * srStepMem m + 90 :=
  (fun qs : ℕ => by omega) ((q + 1) * srStepMem m)

private theorem sr_ret_pre (gMem q m : ℕ) :
    gMem + 90 + (q + 1) * srStepMem m + 90 + 8 + 14 ≤
      gMem + (q + 1) * srStepMem m + 220 :=
  (fun qs : ℕ => by omega) ((q + 1) * srStepMem m)

private theorem sr_ret_post (gMem q m len : ℕ)
    (hg : gMem = 7 + 4 + 14 * 5 + evalGFPolyMem m len) :
    gMem + 90 + (q + 1) * srStepMem m + 90 + 8 ≤ srBodyMem m q len := by
  rw [hg]; dsimp only [srBodyMem]
  exact (fun ev qs : ℕ => by omega) (evalGFPolyMem m len) ((q + 1) * srStepMem m)

private theorem sr_step_prod_le (ui q k1 k2 step : ℕ) (hui : ui < q) (hk : k1 + k2 = step) :
    ui * step + k1 + k2 ≤ (q + 1) * step := by
  have h1 : (ui + 1) * step ≤ q * step := Nat.mul_le_mul_right _ hui
  have h2 : q * step ≤ (q + 1) * step := Nat.mul_le_mul_right _ (Nat.le_succ q)
  rw [Nat.succ_mul] at h1
  exact (fun u qs s (ha : u + s ≤ qs) (hb : qs ≤ qs + s) => by omega)
    (ui * step) (q * step) step h1 (Nat.le_add_right _ _)

def srEnv (irred m q cPtr len ti rBase sStr gT cnt ui sOff prod res : ℕ) : Fin 14 → ℕ
  | ⟨0, _⟩ => irred
  | ⟨1, _⟩ => m
  | ⟨2, _⟩ => q
  | ⟨3, _⟩ => cPtr
  | ⟨4, _⟩ => len
  | ⟨5, _⟩ => ti
  | ⟨6, _⟩ => rBase
  | ⟨7, _⟩ => sStr
  | ⟨8, _⟩ => gT
  | ⟨9, _⟩ => cnt
  | ⟨10, _⟩ => ui
  | ⟨11, _⟩ => sOff
  | ⟨12, _⟩ => prod
  | ⟨13, _⟩ => res
  | _ => 0

private theorem srEnv_upd {irred m q cPtr len ti rBase sStr gT cnt ui sOff prod res v : ℕ} :
    (Function.update (srEnv irred m q cPtr len ti rBase sStr gT cnt ui sOff prod res)
      (8 : Fin 14) v =
      srEnv irred m q cPtr len ti rBase sStr v cnt ui sOff prod res) ∧
    (Function.update (srEnv irred m q cPtr len ti rBase sStr gT cnt ui sOff prod res)
      (9 : Fin 14) v =
      srEnv irred m q cPtr len ti rBase sStr gT v ui sOff prod res) ∧
    (Function.update (srEnv irred m q cPtr len ti rBase sStr gT cnt ui sOff prod res)
      (10 : Fin 14) v =
      srEnv irred m q cPtr len ti rBase sStr gT cnt v sOff prod res) ∧
    (Function.update (srEnv irred m q cPtr len ti rBase sStr gT cnt ui sOff prod res)
      (11 : Fin 14) v =
      srEnv irred m q cPtr len ti rBase sStr gT cnt ui v prod res) ∧
    (Function.update (srEnv irred m q cPtr len ti rBase sStr gT cnt ui sOff prod res)
      (12 : Fin 14) v =
      srEnv irred m q cPtr len ti rBase sStr gT cnt ui sOff v res) ∧
    (Function.update (srEnv irred m q cPtr len ti rBase sStr gT cnt ui sOff prod res)
      (13 : Fin 14) v =
      srEnv irred m q cPtr len ti rBase sStr gT cnt ui sOff prod v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)

def T3ScoreRowPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ irred m q cPtr len ti rBase sStr,
    args = [irred, m, q, cPtr, len, ti, rBase, sStr] ∧
    2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ ti < q ∧ q = 2 ^ m ∧
    2 * m + 1 < cfg.W ∧ len < 2 ^ cfg.W ∧ cPtr + len < 2 ^ cfg.W ∧
    2 * q < 2 ^ cfg.W ∧ rBase + q * sStr < 2 ^ cfg.W ∧
    (∀ j, j < len → cPtr + j < m0.length ∧ cPtr + j ≠ cfg.M ∧ m0.getD (cPtr + j) 0 < 2 ^ m)

def T3ScoreRowPost (cfg : MiniCfg) (witBits : ℕ → Bool) (m0 args _m1 res : List ℕ) : Prop :=
  ∃ irred m q cPtr len ti rBase sStr v,
    args = [irred, m, q, cPtr, len, ti, rBase, sStr] ∧
    res = [v] ∧ v ≤ q ∧
    ((∀ j, j < len → cPtr + j < m0.length ∧ cPtr + j ≠ cfg.M ∧ m0.getD (cPtr + j) 0 < 2 ^ m) →
      v = t3AbsInnerSpec irred m q ((List.range len).map fun j => m0.getD (cPtr + j) 0)
        witBits cfg.wLen rBase sStr ti)

theorem t3ScoreRowPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : T3ScoreRowPre cfg m0.mem args) :
    T3ScoreRowPre cfg m1.mem args := by
  rcases hpre with ⟨ir, m, q, cP, len, ti, rB, sS, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc⟩
  exact ⟨ir, m, q, cP, len, ti, rB, sS, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun j hj => by
    have hg := memFrame_false_range_getD hfr (fun u hu => ⟨(hc u hu).1, (hc u hu).2.1⟩) j hj
    exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hc j hj).2.2⟩⟩

theorem t3ScoreRowPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : T3ScoreRowPre cfg m.mem args) :
    T3ScoreRowPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨ir, m0, q, cP, len, ti, rB, sS, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc⟩
  exact ⟨ir, m0, q, cP, len, ti, rB, sS, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun j hj => by
    have hg := (miniCallPush_range_getD (M := cfg.M) (v := v) (m := m)
      (fun u hu => ⟨(hc u hu).1, (hc u hu).2.1⟩)).2 j hj
    exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hc j hj).2.2⟩⟩

theorem t3ScoreRowPost_frame {cfg : MiniCfg} {witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : T3ScoreRowPost cfg witBits m1.mem args m2.mem res) :
    T3ScoreRowPost cfg witBits m0.mem args m2.mem res := by
  rcases hpost with ⟨ir, m, q, cP, len, ti, rB, sS, v, rfl, hres, hvq, hv⟩
  refine ⟨ir, m, q, cP, len, ti, rB, sS, v, rfl, hres, hvq, fun hc0 => ?_⟩
  have hc1 : ∀ j, j < len → cP + j < m1.mem.length ∧ cP + j ≠ cfg.M ∧
      m1.mem.getD (cP + j) 0 < 2 ^ m := fun j hj => by
    have hg := memFrame_false_range_getD h01 (fun u hu => ⟨(hc0 u hu).1, (hc0 u hu).2.1⟩) j hj
    exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hc0 j hj).2.2⟩
  have hmap : ((List.range len).map fun j => m1.mem.getD (cP + j) 0) =
      ((List.range len).map fun j => m0.mem.getD (cP + j) 0) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact (memFrame_false_range_getD h01 (fun u hu => ⟨(hc0 u hu).1, (hc0 u hu).2.1⟩) j hj).2.2
  rw [hv hc1, hmap]

theorem t3ScoreRow_execOk {lib : List MiniInstr} {evalGFPolyOff gfMulOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hPoly : MiniSubSpec (evalGFPolyMemCode fieldOffs.offGfMul) lib evalGFPolyOff
      cfg dataBits witBits
      (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
        len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m))
      (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (t3ScoreRowCode evalGFPolyOff gfMulOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          T3ScoreRowPre cfg s.mem args ∧
          s.mem.length + srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          T3ScoreRowPost cfg witBits s.mem args s'.mem res)
        (fun _ => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0)) := by
  let bodyMem : List ℕ → ℕ := fun a => srBodyMem (a.getD 1 0) (a.getD 2 0) (a.getD 4 0)
  let bodyTime : List ℕ → ℕ := fun a => srBodyTime (a.getD 1 0) (a.getD 2 0) (a.getD 4 0)
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 8) (K := 14) bodyMem bodyTime
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := T3ScoreRowPre cfg) (PostMem := T3ScoreRowPost cfg witBits)
    (by decide) (fun _ _ ⟨_, _, _, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut args vs cs fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => ?_)
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨irred, m, q, cPtr, len, ti, rBase, sStr, rfl, hir0, hir1, htiq, hqPow,
    hm2W, hlenW, hcW, h2qW, hrsW, hcoeffs⟩
  have hcs0 : ∀ j, j < len → cPtr + j < s0.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s0.mem.getD (cPtr + j) 0 < 2 ^ m := fun j hj => by
    have hg := memFrame_false_range_getD hfr0 (fun u hu => ⟨(hcoeffs u hu).1, (hcoeffs u hu).2.1⟩)
      j hj
    exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hcoeffs j hj).2.2⟩
  let coeffs := (List.range len).map fun j => orig.mem.getD (cPtr + j) 0
  let gT := evalGFPoly irred m coeffs ti
  have hgTLt : gT < 2 ^ m := t3_evalGFPoly_lt hir0 hir1 fun j hj => (hcoeffs j hj).2.2
  have htiPow : ti < 2 ^ m := by rw [← hqPow]; exact htiq
  have henv0 : (fun j : Fin 14 =>
      ([irred, m, q, cPtr, len, ti, rBase, sStr] : List ℕ).getD j.1 0) =
      srEnv irred m q cPtr len ti rBase sStr 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  have hmmBud : s0.mem.length + srBodyMem m q len ≤ cfg.maxMem :=
    Nat.le_trans (Nat.add_le_add_right hf0.2.1.1 _) hmm0
  let gMem := 7 + 4 + 14 * 5 + evalGFPolyMem m len
  let gTime := 2 + 6 * 5 + evalGFPolyTime m len
  let S1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (srEnv irred m q cPtr len ti rBase sStr gT 0 0 0 0 0) vs cs (gMem + 60) s
  let S2 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (srEnv irred m q cPtr len ti rBase sStr gT 0 0 0 0 0) vs cs (gMem + 75) s
  let S3 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (srEnv irred m q cPtr len ti rBase sStr gT 0 0 0 0 0) vs cs (gMem + 90) s
  have hcFrame : ∀ {s : MiniState} {Δ : ℕ} {env : Fin 14 → ℕ},
      FrameInv cfg Mut dataBits witBits fp 14 s0 env vs cs Δ s →
      ∀ j, j < len → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = orig.mem.getD (cPtr + j) 0 := by
    intro s _ _ hf j hj
    have h1 := hcs0 j hj
    have horigJ := (hcoeffs j hj).1
    have hg := memFrame_false_range_getD hfr0
      (fun u hu => ⟨(hcoeffs u hu).1, (hcoeffs u hu).2.1⟩) j hj
    have hnot : ¬ (fp ≤ cPtr + j ∧ cPtr + j < fp + 14) := by omega
    have hget : s.mem.getD (cPtr + j) 0 = s0.mem.getD (cPtr + j) 0 := by
      rw [List.getD_eq_getElem?_getD, hf.2.1.2 _ h1.1 hnot h1.2.1, ← List.getD_eq_getElem?_getD]
    exact ⟨lt_of_lt_of_le h1.1 hf.2.1.1, h1.2.1, hget.trans hg.2.2⟩
  let aG : List (MiniExpr 14) := [.var 0, .var 1, .var 3, .var 4, .var 5]
  let S0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut dataBits witBits fp 14 s0
      (srEnv irred m q cPtr len ti rBase sStr 0 0 0 0 0 0) vs cs 0 s
  have hS1 : MiniStateOk lib
      (seqMini (compileArgs 0 aG) (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 8)))
      cfg dataBits witBits S0 S1 (gTime + 60) := by
    intro _ hext
    refine (miniStateOk_mono (lib := lib) (c' := gTime + 60) (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
      (P := S0) (Q := S1) (Δ := 0) (i := 8) (argEs := aG)
      (PreMem := fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
        len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m))
      (PostMem := fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (MemExtra := fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (TimeCost := fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0))
      (maxExtra := gMem) (maxTime := gTime) (envOf := readEnv fp 14) hPoly
      (fun m0 m1 _ hfr ⟨ir', m', p', l', t', ha, h1, h2, h3, h4, h5, h6, hc⟩ =>
        ⟨ir', m', p', l', t', ha, h1, h2, h3, h4, h5, h6, fun j hj => by
          have hg := memFrame_false_range_getD hfr (fun u hu => ⟨(hc u hu).1, (hc u hu).2.1⟩) j hj
          exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hc j hj).2.2⟩⟩)
      (fun m0 _ _ _ pc0 _ ⟨ir', m', p', l', t', ha, h1, h2, h3, h4, h5, h6, hc⟩ =>
        ⟨ir', m', p', l', t', ha, h1, h2, h3, h4, h5, h6, fun j hj => by
          have hg := (miniCallPush_range_getD (M := cfg.M) (v := pc0 + 1) (m := m0)
            (fun u hu => ⟨(hc u hu).1, (hc u hu).2.1⟩)).2 j hj
          exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hc j hj).2.2⟩⟩)
      (fun m0 m1 m2 _ res h01 _ ⟨ir', m', p', l', t', ha, hlenR, hv⟩ =>
        ⟨ir', m', p', l', t', ha, hlenR, fun hc0 => by
          have hc1 : ∀ j, j < l' → p' + j < m1.mem.length ∧ p' + j ≠ cfg.M ∧
              m1.mem.getD (p' + j) 0 < 2 ^ m' := fun j hj => by
            have hg := memFrame_false_range_getD h01 (fun u hu => ⟨(hc0 u hu).1, (hc0 u hu).2.1⟩)
              j hj
            exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hc0 j hj).2.2⟩
          rw [hv hc1]; congr 2; apply List.map_congr_left
          intro j hj; rw [List.mem_range] at hj
          exact (memFrame_false_range_getD h01 (fun u hu => ⟨(hc0 u hu).1, (hc0 u hu).2.1⟩)
            j hj).2.2⟩)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ res ⟨_, _, _, _, _, _, hlenR, _⟩ => by
        cases res with
        | nil => simp at hlenR
        | cons x xs => cases xs with | nil => rfl | cons _ _ => simp at hlenR)
      (fun s hf => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmA : argsMemCost aG ≤ 48 := by decide
        have hevA : evalArgs cfg witBits s.mem
            (srEnv irred m q cPtr len ti rBase sStr 0 0 0 0 0 0) aG =
            [irred, m, cPtr, len, ti] := rfl
        refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
          ⟨irred, m, cPtr, len, ti, rfl, hir0, hir1, htiPow, hm2W, hlenW, hcW,
            fun j hj => by
              have hF := hcFrame hf j hj
              exact ⟨hF.1, hF.2.1, by rw [hF.2.2]; exact (hcoeffs j hj).2.2⟩⟩,
          le_rfl, le_rfl, ?_⟩
        rw [hevA]
        dsimp only [gMem, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some]
        have := hf.2.2; have hmm := hmmBud; dsimp only [srBodyMem] at hmm; omega)
      (fun s s' rv hf hf' _ hpost => by
        rcases hpost with ⟨ir', m', p', l', t', ha, _, hv⟩
        rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
        dsimp only [aG, evalArgs, List.map, srEnv] at ha
        simp only [List.cons.injEq, and_true] at ha
        rcases ha with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hPreS : ∀ j, j < len → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
            s.mem.getD (cPtr + j) 0 < 2 ^ m := fun j hj => by
          have hF := hcFrame hf j hj
          exact ⟨hF.1, hF.2.1, by rw [hF.2.2]; exact (hcoeffs j hj).2.2⟩
        have hres := hv hPreS
        have h0 := congrArg List.head? hres
        simp only [List.head?_cons, Option.some.injEq] at h0
        have hv0 : srEnv irred m q cPtr len ti rBase sStr 0 0 0 0 0 0 0 = irred := rfl
        have hv1 : srEnv irred m q cPtr len ti rBase sStr 0 0 0 0 0 0 1 = m := rfl
        have hv3 : srEnv irred m q cPtr len ti rBase sStr 0 0 0 0 0 0 3 = cPtr := rfl
        have hv4 : srEnv irred m q cPtr len ti rBase sStr 0 0 0 0 0 0 4 = len := rfl
        have hv5 : srEnv irred m q cPtr len ti rBase sStr 0 0 0 0 0 0 5 = ti := rfl
        dsimp only [MiniExpr.eval] at h0
        rw [hv0, hv1, hv3, hv4, hv5] at h0
        have hmap : ((List.range len).map fun j => s.mem.getD (cPtr + j) 0) = coeffs := by
          apply List.map_congr_left
          intro j hj; rw [List.mem_range] at hj; exact (hcFrame hf j hj).2.2
        have hrv : rv = gT := by rw [h0, hmap]
        rw [hrv, srEnv_upd.1] at hf'
        have hmA : argsMemCost aG ≤ 48 := by decide
        exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))) hext
    have : argsTimeCost aG ≤ 48 := (by decide); dsimp only [gTime]; omega
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hS2 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 9))
      cfg dataBits witBits S1 S2 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 9) (e := (MiniExpr.const 0 : MiniExpr 14)) (envOf := readEnv fp 14)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm0 : (MiniExpr.const 0 : MiniExpr 14).memCost = 2 := rfl
          have hmm := hmmBud; dsimp only [srBodyMem, gMem] at hmm
          exact ⟨hf, Nat.two_pow_pos _, by have := hf.2.2; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1, srEnv_upd.2.1] at hf'
          have hm0 : (MiniExpr.const 0 : MiniExpr 14).memCost = 2 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  have hS3 : MiniStateOk lib
      (seqMini ((MiniExpr.const 0 : MiniExpr 14).compile 0) (setLocalProg 0 10))
      cfg dataBits witBits S2 S3 10 :=
    miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
      (miniStateOk_setVar (i := 10) (e := (MiniExpr.const 0 : MiniExpr 14))
        (envOf := readEnv fp 14)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hm0 : (MiniExpr.const 0 : MiniExpr 14).memCost = 2 := rfl
          have hmm := hmmBud; dsimp only [srBodyMem, gMem] at hmm
          exact ⟨hf, Nat.two_pow_pos _, by have := hf.2.2; omega⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1, srEnv_upd.2.2.1] at hf'
          have hm0 : (MiniExpr.const 0 : MiniExpr 14).memCost = 2 := rfl
          exact ⟨hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
  let Inv : MiniState → Prop := fun s =>
    ∃ ui cntAgree prod, ui ≤ q ∧ cntAgree ≤ ui ∧
      cntAgree = t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti ui ∧
      FrameInv cfg Mut dataBits witBits fp 14 s0
        (srEnv irred m q cPtr len ti rBase sStr gT cntAgree ui 0 prod 0) vs cs
        (gMem + 90 + ui * srStepMem m) s
  let BodyPreAt : ℕ → MiniState → Prop := fun ui s =>
    ∃ cntAgree prod, cntAgree ≤ ui ∧
      cntAgree = t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti ui ∧
      FrameInv cfg Mut dataBits witBits fp 14 s0
        (srEnv irred m q cPtr len ti rBase sStr gT cntAgree ui 0 prod 0) vs cs
        (gMem + 90 + ui * srStepMem m + 20) s
  let BodyPre : MiniState → Prop := fun s => ∃ ui, ui < q ∧ BodyPreAt ui s
  let PostLoop : MiniState → Prop := fun s =>
    ∃ cntAgree prod, cntAgree ≤ q ∧
      cntAgree = t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti q ∧
      FrameInv cfg Mut dataBits witBits fp 14 s0
        (srEnv irred m q cPtr len ti rBase sStr gT cntAgree q 0 prod 0) vs cs
        (gMem + 90 + (q + 1) * srStepMem m) s
  let Var : MiniState → ℕ := fun s => q - readEnv fp 14 s 10
  let Step1At : ℕ → MiniState → Prop := fun ui s =>
    ∃ cntAgree, cntAgree ≤ ui ∧
      cntAgree = t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti ui ∧
      FrameInv cfg Mut dataBits witBits fp 14 s0
        (srEnv irred m q cPtr len ti rBase sStr gT cntAgree ui 0 (gfMul irred m ui gT) 0) vs cs
        (gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 64) s
  let Step2At : ℕ → MiniState → Prop := fun ui s =>
    let cnt' := t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti (ui + 1)
    cnt' ≤ ui + 1 ∧
      FrameInv cfg Mut dataBits witBits fp 14 s0
        (srEnv irred m q cPtr len ti rBase sStr gT cnt' ui 0 (gfMul irred m ui gT) 0) vs cs
        (gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 135) s
  let NextAt : ℕ → MiniState → Prop := fun ui s =>
    let cnt' := t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti (ui + 1)
    cnt' ≤ ui + 1 ∧
      FrameInv cfg Mut dataBits witBits fp 14 s0
        (srEnv irred m q cPtr len ti rBase sStr gT cnt' (ui + 1) 0 (gfMul irred m ui gT) 0) vs cs
        (gMem + 90 + (ui + 1) * srStepMem m) s
  let aP : List (MiniExpr 14) := [.var 0, .var 1, .var 10, .var 8]
  let callProd := seqMini (compileArgs 0 aP) (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 12))
  let uBitE : MiniExpr 14 := .witBit (.bin .add (.var 6) (.bin .mul (.var 10) (.var 7)))
  let matchE : MiniExpr 14 := .bin .eq uBitE (.bin .band (.var 12) (.const 1))
  let addCnt := seqMini ((MiniExpr.bin .add (.var 9) matchE : MiniExpr 14).compile 0)
    (setLocalProg 0 9)
  let incUi := seqMini ((MiniExpr.bin .add (.var 10) (.const 1) : MiniExpr 14).compile 0)
    (setLocalProg 0 10)
  have hIter : ∀ ui, ui < q →
      MiniStateOk lib (seqMini callProd (seqMini addCnt incUi)) cfg dataBits witBits
        (BodyPreAt ui) (NextAt ui) (srStepTime m) := by
    intro ui hui
    have hP1 : MiniStateOk lib callProd cfg dataBits witBits (BodyPreAt ui) (Step1At ui)
        ((2 + 6 * 4 + (m * 198 + 262)) + 60) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib) (c' := (2 + 6 * 4 + (m * 198 + 262)) + 60)
        (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
        (i := 12) (argEs := aP)
        (PreMem := fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
          irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
        (PostMem := fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧
          res = [gfMul irred m a b])
        (MemExtra := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
        (TimeCost := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
        (maxExtra := 5 + 4 + 14 * 4 + (m * 370 + 360))
        (maxTime := 2 + 6 * 4 + (m * 198 + 262)) (envOf := readEnv fp 14) hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
        (fun s ⟨cnt, prod, hcu, hce, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmA : argsMemCost aP = 32 := rfl
          have hEvA : evalArgs cfg witBits s.mem
              (srEnv irred m q cPtr len ti rBase sStr gT cnt ui 0 prod 0) aP =
              [irred, m, ui, gT] := rfl
          have hstep : ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)) ≤
              (q + 1) * srStepMem m := by
            have h1 : (ui + 1) * srStepMem m ≤ q * srStepMem m := Nat.mul_le_mul_right _ hui
            have h2 : q * srStepMem m ≤ (q + 1) * srStepMem m :=
              Nat.mul_le_mul_right _ (Nat.le_succ q)
            have h3 : (ui + 1) * srStepMem m = ui * srStepMem m + srStepMem m := Nat.succ_mul _ _
            have h4 : 5 + 4 + 14 * 4 + (m * 370 + 360) ≤ srStepMem m := by
              dsimp only [srStepMem]; omega
            exact le_trans (Nat.add_le_add_left h4 _) (h3 ▸ le_trans h1 h2)
          have hmm := hmmBud; dsimp only [srBodyMem] at hmm
          change s0.mem.length + (gMem + (q + 1) * srStepMem m + 220) ≤ cfg.maxMem at hmm
          refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial⟩,
            ⟨irred, m, ui, gT, rfl, hir0, hir1, by rw [← hqPow]; exact hui, hgTLt, hm2W⟩,
            le_rfl, le_rfl, ?_⟩
          rw [hEvA]
          rw [show ([irred, m, ui, gT] : List ℕ).getD 1 0 = m from rfl]
          have hpre : gMem + 90 + ui * srStepMem m + 20 + argsMemCost aP +
              (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤
              gMem + (q + 1) * srStepMem m + 220 :=
            sr_hpre gMem ui q (srStepMem m) (argsMemCost aP) m hmA
              (by have ha := Nat.mul_le_mul_right (srStepMem m) hui
                  have hb := Nat.mul_le_mul_right (srStepMem m) (Nat.le_succ q)
                  have h4 : 5 + 4 + 14 * 4 + (m * 370 + 360) ≤ srStepMem m :=
                    Nat.le_add_right _ 160
                  exact le_trans (Nat.add_le_add_left h4 _)
                    (by rw [← Nat.succ_mul]; exact le_trans ha hb))
          exact bd_mem3_max (Δ := gMem + 90 + ui * srStepMem m + 20)
            (a := argsMemCost aP) (b := 5 + 4 + 14 * 4 + (m * 370 + 360)) (c := 20)
            (bud := gMem + (q + 1) * srStepMem m + 220) hf.2.2 hpre hmm)
        (fun s s' rv ⟨cnt, prod, hcu, hce, hf⟩ hf' _ hpost => by
          rcases hpost with ⟨ir', m', a', b', ha, hres⟩
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          have hEvA : evalArgs cfg witBits s.mem
              (srEnv irred m q cPtr len ti rBase sStr gT cnt ui 0 prod 0) aP =
              [irred, m, ui, gT] := rfl
          rw [hEvA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl⟩; cases hres
          rw [srEnv_upd.2.2.2.2.1] at hf'
          have hmA : argsMemCost aP = 32 := rfl
          rw [hmA] at hf'
          exact ⟨cnt, hcu, hce, hf'.1, hf'.2.1,
            bd_post3 (Δ := gMem + 90 + ui * srStepMem m + 20) (a := 32)
              (b := 5 + 4 + 14 * 4 + (m * 370 + 360)) (c := 12) hf'.2.2
              (sr_step1_post gMem ui (srStepMem m) m)⟩))) hext
      have : argsTimeCost aP ≤ 40 := by decide
      omega
    let addE : MiniExpr 14 := .bin .add (.var 9) matchE
    have hP2 : MiniStateOk lib addCnt cfg dataBits witBits (Step1At ui) (Step2At ui) 40 :=
      miniStateOk_mono (c' := 40) (fun _ h => h) (fun _ h => h)
        (by have : addE.timeCost ≤ 32 := (by decide); omega)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
          (i := 9) (e := addE) (P := Step1At ui) (Q := Step2At ui)
          (Δ := gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 64)
          (envOf := readEnv fp 14)
          (fun s ⟨cnt, hcu, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have huisW : rBase + ui * sStr < 2 ^ cfg.W :=
              lt_of_le_of_lt
                (Nat.add_le_add_left (Nat.mul_le_mul_right sStr (Nat.le_of_lt hui)) _) hrsW
            have huisMulW : ui * sStr < 2 ^ cfg.W := lt_of_le_of_lt (Nat.le_add_left _ _) huisW
            have hc1W : cnt + 1 < 2 ^ cfg.W := by omega
            let envS := srEnv irred m q cPtr len ti rBase sStr gT cnt ui 0 (gfMul irred m ui gT) 0
            have hMatchLe : matchE.eval cfg witBits s.mem envS ≤ 1 := by
              rw [show matchE.eval cfg witBits s.mem envS =
                if uBitE.eval cfg witBits s.mem envS = (envS 12 &&& 1) then 1 else 0 from rfl]
              split_ifs <;> decide
            have hsAdd : addE.safe cfg witBits s.mem envS := by
              refine ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp],
                ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], trivial, trivial,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, envS, srEnv]
                     exact huisMulW⟩,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, envS, srEnv]
                   exact huisW⟩,
                ⟨by simp [isMiniBinOp], trivial, h1W, trivial⟩, trivial⟩, ?_⟩
              dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
              exact lt_of_le_of_lt (Nat.add_le_add_left hMatchLe (envS 9)) hc1W
            have hmAdd : addE.memCost = 54 := rfl
            have hstep : ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 160 ≤
                (q + 1) * srStepMem m :=
              sr_step_prod_le ui q (5 + 4 + 14 * 4 + (m * 370 + 360)) 160 (srStepMem m) hui rfl
            have hmm := hmmBud; dsimp only [srBodyMem] at hmm
            change s0.mem.length + (gMem + (q + 1) * srStepMem m + 220) ≤ cfg.maxMem at hmm
            exact ⟨hf, hsAdd, bd_mem2_max hf.2.2
              (sr_p2_bd gMem ui (srStepMem m) m q addE.memCost hmAdd hstep) hmm⟩)
          (fun s s' ⟨cnt, hcu, hce, hf⟩ hf' _ => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            have hevAdd : addE.eval cfg witBits s.mem
                (srEnv irred m q cPtr len ti rBase sStr gT cnt ui 0 (gfMul irred m ui gT) 0) =
                t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti (ui + 1) := by
              rw [t3RowAgreePref_succ, ← hce]
              let env1 := srEnv irred m q cPtr len ti rBase sStr gT cnt ui 0
                (gfMul irred m ui gT) 0
              have h6 : env1 6 = rBase := rfl
              have h7 : env1 7 = sStr := rfl
              have h9 : env1 9 = cnt := rfl
              have h10 : env1 10 = ui := rfl
              have h12 : env1 12 = gfMul irred m ui gT := rfl
              change addE.eval cfg witBits s.mem env1 = _
              dsimp only [addE, matchE, uBitE, MiniExpr.eval, miniBinEval]
              simp only [h6, h7, h9, h10, h12]
              rw [t3_band_one_eq (gfMul irred m ui gT)]
              by_cases h1 : rBase + ui * sStr < cfg.wLen <;>
                by_cases hb : witBits (rBase + ui * sStr) <;>
                cases gfLambda (gfMul irred m ui gT) <;> simp [h1, hb]
            rw [hevAdd, srEnv_upd.2.1] at hf'
            have hle' : t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti (ui + 1) ≤
                ui + 1 :=
              t3RowAgreePref_le irred m coeffs witBits cfg.wLen rBase sStr ti (ui + 1)
            have hmAdd : addE.memCost = 54 := rfl
            have hΔ : (gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360))) + 64 +
                addE.memCost + 10 ≤
                (gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360))) + 135 :=
              add3_le_assoc (gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)))
                64 addE.memCost 10 135 (by omega)
            exact ⟨hle', hf'.1, hf'.2.1, le_trans hf'.2.2 (Nat.add_le_add_left hΔ s0.mem.length)⟩))
    let incE : MiniExpr 14 := .bin .add (.var 10) (.const 1)
    have hP3 : MiniStateOk lib incUi cfg dataBits witBits (Step2At ui) (NextAt ui) 18 :=
      miniStateOk_mono (c' := 18) (fun _ h => h) (fun _ h => h)
        (by have : incE.timeCost ≤ 12 := (by decide); omega)
        (miniStateOk_setVar (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
          (i := 10) (e := incE) (P := Step2At ui) (Q := NextAt ui)
          (Δ := gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 135)
          (envOf := readEnv fp 14)
          (fun s ⟨hle', hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hu1W : ui + 1 < 2 ^ cfg.W := by omega
            have hmI : incE.memCost ≤ 14 := by decide
            have hstep : ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 160 ≤
                (q + 1) * srStepMem m :=
              sr_step_prod_le ui q (5 + 4 + 14 * 4 + (m * 370 + 360)) 160 (srStepMem m) hui rfl
            have hmm := hmmBud; dsimp only [srBodyMem] at hmm
            change s0.mem.length + (gMem + (q + 1) * srStepMem m + 220) ≤ cfg.maxMem at hmm
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, srEnv]; exact hu1W⟩,
              bd_mem2_max hf.2.2 (sr_p3_bd gMem ui (srStepMem m) m q incE.memCost hmI hstep) hmm⟩)
          (fun s s' ⟨hle', hf⟩ hf' _ => by
            rw [miniFrameOk_readEnv_eq hf.1, srEnv_upd.2.2.1] at hf'
            have hmI : incE.memCost ≤ 14 := by decide
            have hstep : ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 160 =
                (ui + 1) * srStepMem m := by
              have h3 : (ui + 1) * srStepMem m = ui * srStepMem m + srStepMem m := Nat.succ_mul _ _
              have h4 : 5 + 4 + 14 * 4 + (m * 370 + 360) + 160 = srStepMem m := rfl
              rw [Nat.add_assoc (ui * srStepMem m), h4, ← h3]
            have hΔ1 : (gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360))) + 135 +
                incE.memCost + 10 ≤
                (gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360))) + 160 :=
              add3_le_assoc (gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)))
                135 incE.memCost 10 160 (by omega)
            have hΔ2 : gMem + 90 + ui * srStepMem m + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 160 =
                gMem + 90 + (ui + 1) * srStepMem m := by
              rw [Nat.add_assoc (gMem + 90), Nat.add_assoc (gMem + 90), hstep]
            exact ⟨hle', hf'.1, hf'.2.1,
              le_trans hf'.2.2 (Nat.add_le_add_left (le_trans hΔ1 (le_of_eq hΔ2)) s0.mem.length)⟩))
    let hAll : MiniStateOk lib (seqMini callProd (seqMini addCnt incUi)) cfg dataBits witBits
        (BodyPreAt ui) (NextAt ui) (srStepTime m) :=
      miniStateOk_mono (c' := srStepTime m) (fun _ h => h) (fun _ h => h)
        (by dsimp only [srStepTime]; omega)
        (miniStateOk_seq hP1 (miniStateOk_seq hP2 hP3))
    exact fun {_} hext => hAll hext
  let condL : MiniExpr 14 := .bin .lt (.var 10) (.var 2)
  let loopBlk := whileMini (condL.compile 0) (seqMini callProd (seqMini addCnt incUi))
  have hW : MiniExecBlockOk lib loopBlk
      cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condL.timeCost + srStepTime m + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 14) condL (srStepTime m) vs cs
      (fun s ⟨ui, cnt, prod, hui, _, _, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmc : condL.memCost ≤ 20 := by decide
        have hstep : (ui + 1) * srStepMem m ≤ (q + 1) * srStepMem m :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hstep
        have h20 : 20 + condL.memCost ≤ srStepMem m := by dsimp only [srStepMem]; omega
        have hmm := hmmBud; dsimp only [srBodyMem, gMem] at hmm
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
          by have := hf.2.2; omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW
          ⟨ui, hui, cnt, prod, hcu, hce, hf⟩ hcontW => by
        have hvar0 : Var msW = q - ui := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter ui hui hextW hcW hrelW hlenW hpcW ⟨cnt, prod, hcu, hce, hf⟩
          fun s1 hpc1 ⟨hle', hf1⟩ => by
            have hvar1 : Var s1 = q - (ui + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            exact hcontW s1 hpc1 ⟨⟨ui + 1, _, _, hui, hle', rfl, hf1⟩, by omega⟩)
      (fun s s1 ⟨ui, cnt, prod, hui, hcu, hce, hf⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hge : q ≤ ui := by
          let env := srEnv irred m q cPtr len ti rBase sStr gT cnt ui 0 prod 0
          have h10 : (MiniExpr.var 10 : MiniExpr 14).eval cfg witBits s.mem env = ui := rfl
          have h2 : (MiniExpr.var 2 : MiniExpr 14).eval cfg witBits s.mem env = q := rfl
          dsimp only [condL] at hcz; rw [MiniExpr.eval] at hcz
          dsimp only [miniBinEval] at hcz; rw [h10, h2] at hcz
          by_contra hn; simp [show ui < q by omega] at hcz
        have heq : ui = q := by omega
        subst ui
        have hmc : condL.memCost ≤ 20 := by decide
        have hstep : q * srStepMem m + condL.memCost ≤ (q + 1) * srStepMem m := by
          have h1 : (q + 1) * srStepMem m = q * srStepMem m + srStepMem m := Nat.succ_mul _ _
          have h2 : condL.memCost ≤ srStepMem m := by dsimp only [srStepMem]; omega
          omega
        exact ⟨cnt, prod, hcu, hce, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; omega⟩)
      (fun s s1 ⟨ui, cnt, prod, hui, hcu, hce, hf⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hlt : ui < q := by
          let env := srEnv irred m q cPtr len ti rBase sStr gT cnt ui 0 prod 0
          have h10 : (MiniExpr.var 10 : MiniExpr 14).eval cfg witBits s.mem env = ui := rfl
          have h2 : (MiniExpr.var 2 : MiniExpr 14).eval cfg witBits s.mem env = q := rfl
          dsimp only [condL] at hcnz; rw [MiniExpr.eval] at hcnz
          dsimp only [miniBinEval] at hcnz; rw [h10, h2] at hcnz
          by_contra hn; exact hcnz (if_neg hn)
        have hmc : condL.memCost ≤ 20 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨ui, hlt, cnt, prod, hcu, hce, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; omega⟩, le_of_eq hvarEq⟩)
      (fun _ s' _ ⟨ui, _, _, hui, _, _, hf⟩ => by
        have hstep : ui * srStepMem m ≤ (q + 1) * srStepMem m :=
          Nat.mul_le_mul_right _ (Nat.le_trans hui (Nat.le_succ q))
        have hmc : condL.memCost ≤ 20 := by decide
        have hmm := hmmBud; dsimp only [srBodyMem, gMem] at hmm
        exact ⟨hf.1.1.hLen, by have := hf.2.2; omega⟩)
      (fun _ p ⟨ui, hui, cnt, prod, hcu, hce, hf⟩ =>
        ⟨ui, hui, cnt, prod, hcu, hce, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨ui, cnt, prod, hui, hcu, hce, hf⟩ =>
        ⟨ui, cnt, prod, hui, hcu, hce, frameInv_with_pc p hf⟩)
      (fun _ p ⟨cnt, prod, hcu, hce, hf⟩ => ⟨cnt, prod, hcu, hce, frameInv_with_pc p hf⟩)
      (fun s ⟨ui, hui, _, _, _, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hui)
  have hCostMono : ∀ s, S3 s →
      (Var s + 1) * (condL.timeCost + srStepTime m + 2) ≤ (q + 1) * (srStepTime m + 20) := by
    intro s hf
    have hvar : Var s = q := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
    have hct : condL.timeCost ≤ 12 := by decide
    rw [hvar]
    exact Nat.mul_le_mul_left _ (by omega)
  have hPre4 : ∀ s, S3 s → Inv s := fun s hf =>
    ⟨0, 0, 0, Nat.zero_le _, le_rfl, rfl, by rw [Nat.zero_mul, Nat.add_zero]; exact hf⟩
  have hS4 : MiniStateOk lib loopBlk
      cfg dataBits witBits S3 PostLoop ((q + 1) * (srStepTime m + 20)) := by
    intro code hext
    exact miniExecBlockOk_mono (blk := loopBlk) hPre4 (fun _ _ _ h => h) hCostMono hW hext
  let absVal := t3AbsInnerSpec irred m q coeffs witBits cfg.wLen rBase sStr ti
  let S5 : MiniState → Prop := fun s =>
    ∃ cntAgree prod, cntAgree ≤ q ∧
      FrameInv cfg Mut dataBits witBits fp 14 s0
        (srEnv irred m q cPtr len ti rBase sStr gT cntAgree q 0 prod absVal) vs cs
        (gMem + 90 + (q + 1) * srStepMem m + 90) s
  let condAbs : MiniExpr 14 := .bin .lt (.bin .mul (.const 2) (.var 9)) (.var 2)
  let thenE : MiniExpr 14 := .bin .sub (.bin .mul (.const 2) (.var 9)) (.var 2)
  let elseE : MiniExpr 14 := .bin .sub (.var 2) (.bin .mul (.const 2) (.var 9))
  let hS5 : MiniStateOk lib
      (seqMini (condAbs.compile 0)
        (ifJzMini (seqMini (thenE.compile 0) (setLocalProg 0 13))
          (seqMini (elseE.compile 0) (setLocalProg 0 13))))
      cfg dataBits witBits PostLoop S5 65 :=
    let ThenP : MiniState → Prop := fun s =>
      ∃ cntAgree prod, cntAgree ≤ q ∧ q ≤ 2 * cntAgree ∧
        cntAgree = t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti q ∧
        FrameInv cfg Mut dataBits witBits fp 14 s0
          (srEnv irred m q cPtr len ti rBase sStr gT cntAgree q 0 prod 0) vs cs
          (gMem + 90 + (q + 1) * srStepMem m + 30) s
    let ElseP : MiniState → Prop := fun s =>
      ∃ cntAgree prod, cntAgree ≤ q ∧ 2 * cntAgree < q ∧
        cntAgree = t3RowAgreePref irred m coeffs witBits cfg.wLen rBase sStr ti q ∧
        FrameInv cfg Mut dataBits witBits fp 14 s0
          (srEnv irred m q cPtr len ti rBase sStr gT cntAgree q 0 prod 0) vs cs
          (gMem + 90 + (q + 1) * srStepMem m + 30) s
    let h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
      (Nat.pow_le_pow_right (by decide) cfg.hW5)
    let hThen : MiniStateOk lib (seqMini (thenE.compile 0) (setLocalProg 0 13))
        cfg dataBits witBits ThenP S5 35 :=
      miniStateOk_mono (c' := 35) (fun _ h => h) (fun _ h => h)
        (by have : thenE.timeCost ≤ 28 := (by decide); omega)
        (miniStateOk_setVar (i := 13) (e := thenE) (envOf := readEnv fp 14)
          (fun s ⟨cnt, prod, hcq, hle, hce, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmT : thenE.memCost ≤ 30 := by decide
            have hmm := hmmBud; dsimp only [srBodyMem, gMem] at hmm
            exact ⟨hf, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], h2W, trivial,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, srEnv]
                 exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcq) h2qW⟩,
              trivial, trivial⟩,
              bd_mem2_max hf.2.2 (sr_abs_branch_pre gMem q m thenE.memCost hmT) hmm⟩)
          (fun s s' ⟨cnt, prod, hcq, hle, hce, hf⟩ hf' _ => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            have hev : thenE.eval cfg witBits s.mem
                (srEnv irred m q cPtr len ti rBase sStr gT cnt q 0 prod 0) = absVal := by
              have hv2 : srEnv irred m q cPtr len ti rBase sStr gT cnt q 0 prod 0 2 = q := rfl
              have hv9 : srEnv irred m q cPtr len ti rBase sStr gT cnt q 0 prod 0 9 = cnt := rfl
              dsimp only [thenE, MiniExpr.eval, miniBinEval, absVal, t3AbsInnerSpec]
              rw [hv2, hv9, ← hce, if_pos hle]
            rw [hev, srEnv_upd.2.2.2.2.2] at hf'
            have hmT : thenE.memCost ≤ 30 := by decide
            exact ⟨cnt, prod, hcq, hf'.1, hf'.2.1,
              bd_post2 hf'.2.2 (sr_abs_branch_post gMem q m thenE.memCost hmT)⟩))
    let hElse : MiniStateOk lib (seqMini (elseE.compile 0) (setLocalProg 0 13))
        cfg dataBits witBits ElseP S5 35 :=
      miniStateOk_mono (c' := 35) (fun _ h => h) (fun _ h => h)
        (by have : elseE.timeCost ≤ 28 := (by decide); omega)
        (miniStateOk_setVar (i := 13) (e := elseE) (envOf := readEnv fp 14)
          (fun s ⟨cnt, prod, hcq, hlt, hce, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmE : elseE.memCost ≤ 30 := by decide
            have hmm := hmmBud; dsimp only [srBodyMem, gMem] at hmm
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], h2W, trivial,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, srEnv]
                 exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcq) h2qW⟩,
              trivial⟩,
              bd_mem2_max hf.2.2 (sr_abs_branch_pre gMem q m elseE.memCost hmE) hmm⟩)
          (fun s s' ⟨cnt, prod, hcq, hlt, hce, hf⟩ hf' _ => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            have hev : elseE.eval cfg witBits s.mem
                (srEnv irred m q cPtr len ti rBase sStr gT cnt q 0 prod 0) = absVal := by
              have hv2 : srEnv irred m q cPtr len ti rBase sStr gT cnt q 0 prod 0 2 = q := rfl
              have hv9 : srEnv irred m q cPtr len ti rBase sStr gT cnt q 0 prod 0 9 = cnt := rfl
              dsimp only [elseE, MiniExpr.eval, miniBinEval, absVal, t3AbsInnerSpec]
              rw [hv2, hv9, ← hce, if_neg (by omega)]
            rw [hev, srEnv_upd.2.2.2.2.2] at hf'
            have hmE : elseE.memCost ≤ 30 := by decide
            exact ⟨cnt, prod, hcq, hf'.1, hf'.2.1,
              bd_post2 hf'.2.2 (sr_abs_branch_post gMem q m elseE.memCost hmE)⟩))
    miniStateOk_mono (c' := 65) (fun _ h => h) (fun _ h => h)
      (by have : condAbs.timeCost ≤ 25 := (by decide); omega)
      (miniStateOk_ifExpr (Mut := Mut) (fp := fp) (K := 14) (P := PostLoop) (Q := S5)
        (readEnv fp 14) condAbs vs cs
        (fun s ⟨cnt, prod, hcq, hce, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmc : condAbs.memCost ≤ 26 := by decide
          have hmm := hmmBud
          exact ⟨hf.1, ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], h2W, trivial,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, srEnv]
               exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcq) h2qW⟩,
            trivial, trivial⟩,
            Nat.le_trans (by omega : s.mem.length + condAbs.memCost + 12 ≤
              s.mem.length + condAbs.memCost + 14)
              (bd_mem2_max hf.2.2 (sr_abs_cond_pre gMem q m len condAbs.memCost hmc rfl) hmm)⟩)
        (miniStateOk_mono (c' := 35)
          (fun s ⟨sm, ⟨cnt, prod, hcq, hce, hf⟩, hev0, hfs, hfr, hml⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1] at hev0 hfs
            have hle : q ≤ 2 * cnt := by
              have hEval : condAbs.eval cfg witBits sm.mem
                  (srEnv irred m q cPtr len ti rBase sStr gT cnt q 0 prod 0) =
                  if 2 * cnt < q then 1 else 0 := rfl
              rw [hEval] at hev0
              by_contra hn; simp [show 2 * cnt < q by omega] at hev0
            have hmc : condAbs.memCost ≤ 30 := by decide
            have hml' : s.mem.length ≤
                s0.mem.length + (gMem + 90 + (q + 1) * srStepMem m + condAbs.memCost) := by
              have := le_trans hml (Nat.add_le_add_right hf.2.2 condAbs.memCost)
              rwa [Nat.add_assoc] at this
            exact ⟨cnt, prod, hcq, hle, hce, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              bd_post1 hml' (Nat.add_le_add_left hmc _)⟩)
          (fun _ h => h) le_rfl hThen)
        (miniStateOk_mono (c' := 35)
          (fun s ⟨sm, ⟨cnt, prod, hcq, hce, hf⟩, hevnz, hfs, hfr, hml⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1] at hevnz hfs
            have hlt : 2 * cnt < q := by
              have hEval : condAbs.eval cfg witBits sm.mem
                  (srEnv irred m q cPtr len ti rBase sStr gT cnt q 0 prod 0) =
                  if 2 * cnt < q then 1 else 0 := rfl
              rw [hEval] at hevnz
              by_contra hn; exact hevnz (if_neg hn)
            have hmc : condAbs.memCost ≤ 30 := by decide
            have hml' : s.mem.length ≤
                s0.mem.length + (gMem + 90 + (q + 1) * srStepMem m + condAbs.memCost) := by
              have := le_trans hml (Nat.add_le_add_right hf.2.2 condAbs.memCost)
              rwa [Nat.add_assoc] at this
            exact ⟨cnt, prod, hcq, hlt, hce, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              bd_post1 hml' (Nat.add_le_add_left hmc _)⟩)
          (fun _ h => h) le_rfl hElse)
        (fun s ⟨_, _, _, hf⟩ => by
          have hmm := hmmBud; dsimp only [srBodyMem] at hmm
          have hsum : gMem + 90 + (q + 1) * srStepMem m + 90 + 4 ≤
              gMem + (q + 1) * srStepMem m + 220 := by
            rw [Nat.add_assoc (gMem + 90 + (q + 1) * srStepMem m) 90 4,
              Nat.add_assoc gMem 90 ((q + 1) * srStepMem m),
              Nat.add_comm 90 ((q + 1) * srStepMem m),
              ← Nat.add_assoc gMem ((q + 1) * srStepMem m) 90,
              Nat.add_assoc (gMem + (q + 1) * srStepMem m) 90 (90 + 4)]
            exact Nat.add_le_add_left (by decide) _
          exact ⟨hf.1.1.hLen, bd_mem_max hf.2.2 hsum hmm⟩)
        (fun s p ⟨cnt, prod, hcq, hf⟩ => ⟨cnt, prod, hcq, frameInv_with_pc p hf⟩))
  let retE : MiniExpr 14 := .var 13
  let PostAll : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + srBodyMem m q len ∧
      T3ScoreRowPost cfg witBits orig.mem [irred, m, q, cPtr, len, ti, rBase, sStr] s'.mem res
  have hRet : MiniStateOk lib (seqMini (retE.compile 0) freeFrameProg) cfg dataBits witBits
      S5 PostAll 15 :=
    miniStateOk_mono (c' := 15) (fun _ h => h)
      (fun _ ⟨res, hm, hf, hml, hp⟩ => ⟨res, hm, hf, by
        have hmR : retE.memCost = 8 := rfl
        rw [hmR, Nat.add_assoc s0.mem.length _ 8, Nat.add_assoc s0.mem.length _ 4] at hml
        have hsum : gMem + 90 + (q + 1) * srStepMem m + 90 + 8 + 4 ≤ srBodyMem m q len := by
          dsimp only [srBodyMem]
          rw [Nat.add_assoc (gMem + 90 + (q + 1) * srStepMem m) 90 8,
            Nat.add_assoc (gMem + 90 + (q + 1) * srStepMem m) (90 + 8) 4,
            Nat.add_assoc gMem 90 ((q + 1) * srStepMem m),
            Nat.add_comm 90 ((q + 1) * srStepMem m),
            ← Nat.add_assoc gMem ((q + 1) * srStepMem m) 90,
            Nat.add_assoc (gMem + (q + 1) * srStepMem m) 90 (90 + 8 + 4)]
          exact Nat.add_le_add_left (by decide) _
        exact le_trans hml (Nat.add_le_add_left hsum s0.mem.length),
        t3ScoreRowPost_frame hfr0 hp⟩)
      (by have : retE.timeCost = 4 := rfl; omega)
      (miniStateOk_returnExpr (Mut := Mut) (K := 14) (envOf := readEnv fp 14)
        (Δ := gMem + 90 + (q + 1) * srStepMem m + 90)
        (PostMem := T3ScoreRowPost cfg witBits)
        (args := [irred, m, q, cPtr, len, ti, rBase, sStr]) hBound
        (fun s ⟨_, _, _, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmR : retE.memCost = 8 := rfl
          have hmm := hmmBud; dsimp only [srBodyMem] at hmm
          rw [hmR]
          exact ⟨hf, trivial, Nat.le_trans
            (by omega : s.mem.length + 8 + 12 ≤ s.mem.length + 8 + 14)
            (bd_mem2_max hf.2.2 (sr_ret_pre gMem q m) hmm)⟩)
        (fun s s' ⟨cnt, prod, hcq, hf⟩ _ _ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hevR : retE.eval cfg witBits s.mem
              (srEnv irred m q cPtr len ti rBase sStr gT cnt q 0 prod absVal) = absVal := rfl
          rw [hevR]
          have hleQ : absVal ≤ q :=
            t3AbsInnerSpec_le irred m q coeffs witBits cfg.wLen rBase sStr ti
          refine ⟨irred, m, q, cPtr, len, ti, rBase, sStr, absVal, rfl, rfl, hleQ, fun hcS0 => ?_⟩
          dsimp only [absVal, coeffs]
          have hmap : ((List.range len).map fun j => orig.mem.getD (cPtr + j) 0) =
              ((List.range len).map fun j => s0.mem.getD (cPtr + j) 0) :=
            List.map_congr_left fun j hj =>
              (memFrame_false_range_getD hfr0
                (fun u hu => ⟨(hcoeffs u hu).1, (hcoeffs u hu).2.1⟩) j
                (List.mem_range.mp hj)).2.2.symm
          rw [hmap]))
  have hBody : MiniStateOk lib (t3ScoreRowBody evalGFPolyOff gfMulOff) cfg dataBits witBits
      (fun s => FrameInv cfg Mut dataBits witBits fp 14 s0
        (srEnv irred m q cPtr len ti rBase sStr 0 0 0 0 0 0) vs cs 0 s)
      PostAll (bodyTime [irred, m, q, cPtr, len, ti, rBase, sStr]) :=
    miniStateOk_mono (c' := bodyTime [irred, m, q, cPtr, len, ti, rBase, sStr])
      (fun _ h => h) (fun _ h => h)
      (by
        dsimp only [bodyTime, srBodyTime, gTime, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
        exact sr_body_time_le (2 + 6 * 5 + evalGFPolyTime m len) q (srStepTime m))
      (miniStateOk_seq hS1 (miniStateOk_seq hS2 (miniStateOk_seq hS3
        (miniStateOk_seq hS4 (miniStateOk_seq hS5 hRet)))))
  exact hBody hext hc hrel hlenC hpc hf0 hcont

theorem t3ScoreRow_spec {lib : List MiniInstr} {evalGFPolyOff gfMulOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hPoly : MiniSubSpec (evalGFPolyMemCode fieldOffs.offGfMul) lib evalGFPolyOff
      cfg dataBits witBits
      (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
        len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m))
      (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (entryOff : ℕ)
    (hLen : entryOff + (t3ScoreRowCode evalGFPolyOff gfMulOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (t3ScoreRowCode evalGFPolyOff gfMulOff ++ [⟨.ret, 0⟩])
      lib entryOff) :
    MiniSubSpec (t3ScoreRowCode evalGFPolyOff gfMulOff) lib entryOff cfg dataBits witBits
      (T3ScoreRowPre cfg) (T3ScoreRowPost cfg witBits)
      (fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
      (fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0)) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (t3ScoreRow_execOk hPoly hGfMul)

end T3ScoreRow

/-! ### Subroutine 3: `t3Trial` -/

section T3Trial

def ttLoadCfg (slotIdx : ℕ) : MiniExpr 24 :=
  .load (.bin .add (.var 0) (.const slotIdx))

def ttLoadT3 (slotIdx : ℕ) : MiniExpr 24 :=
  .load (.bin .add (.var 1) (.const slotIdx))

def ttCoeffStepMem (m : ℕ) : ℕ :=
  (m * 120 + 137) + 180

def ttCoeffStepTime (m : ℕ) : ℕ :=
  ((m + 1) * 65 + 42) + 140

def ttVecStepMem (m : ℕ) : ℕ :=
  2 * (m * 140 + 226) + 2 * (m * 370 + 425) + 420

def ttVecStepTime (m : ℕ) : ℕ :=
  2 * ((m + 1) * 80 + 46) + 2 * (m * 198 + 288) + 240

def ttSlotInnerMem (csMemCap : ℕ) : ℕ :=
  csMemCap + 360

def ttSlotInnerTime (csTimeCap : ℕ) : ℕ :=
  csTimeCap + 260

def ttSlotOuterMem (q csMemCap : ℕ) : ℕ :=
  (q + 1) * ttSlotInnerMem csMemCap + 120

def ttSlotOuterTime (q csTimeCap : ℕ) : ℕ :=
  (q + 1) * (ttSlotInnerTime csTimeCap + 20) + 80

def ttScoreStepMem (m q degBound : ℕ) : ℕ :=
  srMem m q (degBound + 1) + 260

def ttScoreStepTime (m q degBound : ℕ) : ℕ :=
  srTime m q (degBound + 1) + 180

def ttBodyMem (b degBound m q csMemCap : ℕ) : ℕ :=
  (m * 140 + 226) + (degBound + 1) + (degBound + 2) * ttCoeffStepMem m +
    2 * (81 + evalGFPolyMem m (degBound + 1)) + (m * 140 + 226) +
    (m * 370 + 425) + (50 + gfInvMem m) +
    2 * b + (b + 1) * ttVecStepMem m +
    (q + 1) * ttSlotOuterMem q csMemCap +
    (q + 1) * ttScoreStepMem m q degBound + 4000

def ttMem (b degBound m q csMemCap : ℕ) : ℕ :=
  24 + 4 + 14 * 8 + ttBodyMem b degBound m q csMemCap

def ttBodyTime (b degBound m q csTimeCap : ℕ) : ℕ :=
  ((m + 1) * 80 + 46) + (degBound + 2) * (ttCoeffStepTime m + 20) +
    2 * (32 + evalGFPolyTime m (degBound + 1)) + ((m + 1) * 80 + 46) +
    (m * 198 + 288) + (20 + gfInvTime m) +
    (b + 1) * (ttVecStepTime m + 20) +
    (q + 1) * (ttSlotOuterTime q csTimeCap + 20) +
    (q + 1) * (ttScoreStepTime m q degBound + 20) + 2500

def ttTime (b degBound m q csTimeCap : ℕ) : ℕ :=
  2 + 6 * 8 + ttBodyTime b degBound m q csTimeCap

private theorem tt_sr_pre (len am srM maxM : ℕ) (ham : am ≤ 92)
    (hb : len + srM + 120 ≤ maxM) : len + am + srM + 20 ≤ maxM := by omega

private theorem tt_vec_be_max (len am m maxM : ℕ) (ham : am ≤ 86)
    (hb : len + (m * 370 + 425) + 120 ≤ maxM) :
    len + am + (6 + 4 + 14 * 4 + (m * 140 + 160)) + 20 ≤ maxM :=
  (fun m1 m2 (h1 : m1 ≤ m2) (h2 : len + (m2 + 425) + 120 ≤ maxM) => by omega)
    (m * 140) (m * 370) (Nat.mul_le_mul_left m (by decide)) hb

private theorem tt_vec_be_post_step (am bM : ℕ) (ham : am ≤ 86) :
    (bM + 100) + am + bM + 12 ≤ 2 * bM + 200 := by omega

private theorem tt_vec_gm_max (len am m maxM : ℕ) (ham : am ≤ 64)
    (hb : len + (m * 370 + 425) + 120 ≤ maxM) :
    len + am + (5 + 4 + 14 * 4 + (m * 370 + 360)) + 20 ≤ maxM := by
  have h1 : (5 + 4 + 14 * 4 + (m * 370 + 360)) = m * 370 + 425 := by
    rw [Nat.add_comm (m * 370) 360, ← Nat.add_assoc, Nat.add_comm _ (m * 370)]
  have h2 : len + am + (m * 370 + 425) + 20 ≤ len + (m * 370 + 425) + 120 := by
    rw [Nat.add_assoc len am (m * 370 + 425),
      Nat.add_assoc len (am + (m * 370 + 425)) 20, Nat.add_assoc len (m * 370 + 425) 120]
    apply Nat.add_le_add_left
    rw [Nat.add_comm am (m * 370 + 425), Nat.add_assoc (m * 370 + 425) am 20]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right ham 20) (by decide)) _
  exact le_trans (by rw [h1]; exact h2) hb

private theorem tt_vec_gm_post1 (am bM gM : ℕ) (ham : am ≤ 50) :
    2 * bM + 228 + am + gM + 12 ≤ 2 * bM + gM + 290 := by omega

private theorem tt_vec_gm_post2 (am bM gM : ℕ) (ham : am ≤ 64) :
    2 * bM + gM + 290 + am + gM + 12 ≤ 2 * bM + 2 * gM + 366 := by omega

private theorem tt_vec_be_post_lin {l s0 base aM bM : ℕ} (ham : aM ≤ 86)
    (hs : l ≤ s0 + (base + bM + 100 + aM + bM + 12)) :
    l ≤ s0 + (base + 2 * bM + 200) := by omega

private theorem tt_vec_gm_post1_lin {l s0 base aM bM gM : ℕ} (ham : aM ≤ 32)
    (hs : l ≤ s0 + (base + 2 * bM + 228 + aM + gM + 12)) :
    l ≤ s0 + (base + 2 * bM + gM + 276) := by omega

private theorem tt_vec_gm_post2_lin {l s0 base aM bM gM : ℕ} (ham : aM ≤ 64)
    (hs : l ≤ s0 + (base + 2 * bM + gM + 276 + aM + gM + 12)) :
    l ≤ s0 + (base + 2 * bM + 2 * gM + 352) := by omega

private theorem tt_sr_post_lin {l s0 base aM srM : ℕ} (ham : aM ≤ 92)
    (hs : l ≤ s0 + (base + 104 + aM + srM + 12)) :
    l ≤ s0 + (base + srM + 208) := by omega

private theorem tt_score_step_end_le (l s0 ΔBase ti step srM mc : ℕ)
    (h1 : l ≤ s0 + (ΔBase + ti * step + srM + 236 + mc + 10))
    (h2 : srM + 236 + mc + 10 ≤ step) :
    l ≤ s0 + (ΔBase + (ti + 1) * step) := by
  rw [Nat.succ_mul]
  exact (fun d : ℕ => by omega) (ti * step)

private theorem tt_sr_post_step (am srM : ℕ) (ham : am ≤ 92) :
    104 + am + srM + 12 ≤ srM + 208 := by omega

private theorem tt_sr_add_mem (len srM maxM mc : ℕ) (hmc : mc ≤ 18)
    (hb : len + srM + 120 ≤ maxM) : len + mc + 14 ≤ maxM := by omega

private theorem tt_sr_inc_mem (len srM maxM mc : ℕ) (hmc : mc ≤ 12)
    (hb : len + srM + 120 ≤ maxM) : len + mc + 14 ≤ maxM := by omega

private theorem tt_inc_step (m q degBound mc : ℕ) (hmc : mc ≤ 12) :
    srMem m q (degBound + 1) + 236 + mc + 10 ≤ ttScoreStepMem m q degBound := by
  dsimp only [ttScoreStepMem]
  rw [Nat.add_assoc _ 236 mc, Nat.add_assoc _ (236 + mc) 10]
  exact Nat.add_le_add_left
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hmc 236) 10) (by decide)) _

private theorem tt_body_step_4000 (l s0 Δ req base maxM : ℕ)
    (hl : l ≤ s0 + Δ) (hd : Δ + req ≤ 4000)
    (hm : s0 + (base + 4000) ≤ maxM) : l + req ≤ maxM := by omega

private theorem tt_setvar_4000 (l s0 Δ mc base maxM : ℕ)
    (hl : l ≤ s0 + Δ) (hmc : mc ≤ 50) (hΔ : Δ ≤ 300)
    (hm : s0 + (base + 4000) ≤ maxM) : l + mc + 14 ≤ maxM := by omega

private theorem tt_post_be {l s0 am bm : ℕ} (ham : am ≤ 40)
    (hl : l ≤ s0 + (170 + am + bm + 12)) :
    l ≤ s0 + (bm + 230) := by omega

private theorem tt_post_g0 {l s0 dBase am evM : ℕ} (ham : am ≤ 50)
    (hl : l ≤ s0 + (dBase + am + evM + 12)) :
    l ≤ s0 + (dBase + evM + 70) := by omega

private theorem tt_slot_bud (pref slM scM q csMemCap Δ maxM s0Len lLen : ℕ)
    (hlen : lLen ≤ s0Len + Δ)
    (hΔ : Δ ≤ pref + 800 + 30 + q * ttSlotOuterMem q csMemCap)
    (hsl : slM = (q + 1) * ttSlotOuterMem q csMemCap)
    (hMax : s0Len + (pref + slM + scM + 4000) ≤ maxM) :
    lLen + csMemCap + 240 ≤ maxM := by
  have h1 : 1 ≤ q + 1 := Nat.succ_pos q
  have h2 : csMemCap + 360 ≤ (q + 1) * (csMemCap + 360) := Nat.le_mul_of_pos_left _ h1
  have hsm : csMemCap + 240 ≤ ttSlotOuterMem q csMemCap := by
    dsimp only [ttSlotOuterMem, ttSlotInnerMem]
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide) csMemCap) h2)
      (Nat.le_add_right _ 120)
  have hMul := Nat.succ_mul q (ttSlotOuterMem q csMemCap)
  calc lLen + csMemCap + 240
      = lLen + (csMemCap + 240) := Nat.add_assoc _ _ _
    _ ≤ (s0Len + Δ) + ttSlotOuterMem q csMemCap := Nat.add_le_add hlen hsm
    _ = s0Len + (Δ + ttSlotOuterMem q csMemCap) := Nat.add_assoc _ _ _
    _ ≤ s0Len + ((pref + 800 + 30 + q * ttSlotOuterMem q csMemCap) +
          ttSlotOuterMem q csMemCap) := Nat.add_le_add_left (Nat.add_le_add_right hΔ _) _
    _ = s0Len + (pref + 800 + 30 + slM) := by
        rw [Nat.add_assoc (pref + 800 + 30), ← hMul, ← hsl]
    _ ≤ s0Len + (pref + slM + scM + 4000) := by
        apply Nat.add_le_add_left
        rw [Nat.add_assoc pref 800 30, Nat.add_assoc pref (800 + 30) slM,
          Nat.add_comm (800 + 30) slM, ← Nat.add_assoc pref slM (800 + 30),
          Nat.add_assoc (pref + slM) scM 4000]
        exact Nat.add_le_add_left
          (Nat.le_trans (by decide : 800 + 30 ≤ 4000) (Nat.le_add_left _ _)) _
    _ ≤ maxM := hMax

private theorem tt_body_time_le (beT cLoopT evT gmT giT vLoopT slLoopT scLoopT cap : ℕ)
    (h : beT + cLoopT + 2 * evT + beT + gmT + giT + vLoopT + slLoopT + scLoopT + 2500 ≤ cap) :
    20 + (20 + (30 + (25 + (beT + 30 + (cLoopT + 30 + (2 * evT + beT + gmT + giT + vLoopT +
      300 + (slLoopT + scLoopT + 200))))))) ≤ cap := by
  omega

private theorem t3TrialBody_eq_grouped (sIr sM sTBase sTDOff sAVal allocC initC loopC callG0
    setOk0 callGa callPz setOkA callASq callInv allocV1 allocV2 initIdx loopV initOnes initTi
    loopSlots initScore loopScore setDens setCorr ret : List MiniInstr) :
    seqMini sIr (seqMini sM (seqMini sTBase (seqMini sTDOff (seqMini sAVal
      (seqMini allocC (seqMini initC (seqMini loopC (seqMini callG0 (seqMini setOk0
        (seqMini callGa (seqMini callPz (seqMini setOkA (seqMini callASq (seqMini callInv
          (seqMini allocV1 (seqMini allocV2 (seqMini initIdx (seqMini loopV (seqMini initOnes
            (seqMini initTi (seqMini loopSlots (seqMini initScore (seqMini initTi
              (seqMini loopScore (seqMini setDens (seqMini setCorr ret)))))))))))))))))))))))))) =
    seqMini sIr (seqMini sM (seqMini sTBase (seqMini sTDOff (seqMini sAVal
      (seqMini (seqMini allocC (seqMini initC loopC))
      (seqMini (seqMini callG0 (seqMini setOk0 (seqMini callGa (seqMini callPz
        (seqMini setOkA (seqMini callASq (seqMini callInv (seqMini allocV1
          (seqMini allocV2 (seqMini initIdx loopV))))))))))
      (seqMini initOnes (seqMini initTi (seqMini loopSlots (seqMini initScore
        (seqMini initTi (seqMini loopScore
          (seqMini setDens (seqMini setCorr ret)))))))))))))) := by
  simp only [ct3_seqMini_assoc]

private theorem tt_pre_be (bm db1 cM e2 b2 gm gi b2b vM slM scM maxM s0 l Δ am : ℕ)
    (hl : l ≤ s0 + Δ) (hΔ : Δ ≤ 170) (ham : am ≤ 40)
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + am + bm + 20 ≤ maxM := by omega

private theorem tt_pre_allocC (bm db1 cM e2 b2 gm gi b2b vM slM scM maxM s0 l Δ mc : ℕ)
    (hl : l ≤ s0 + Δ) (hΔ : Δ ≤ bm + 230) (hmc : mc ≤ 20)
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + db1 + mc + 18 ≤ maxM := by omega

private theorem tt_post_allocC {l s0 bm db1 mc : ℕ} (hmc : mc ≤ 20)
    (hl : l ≤ s0 + (bm + 230 + db1 + mc + 12)) :
    l ≤ s0 + (bm + db1 + 270) := by omega

private theorem tt_mem_le_allocC (bm db1 cM e2 b2 gm gi b2b vM slM scM maxM s0 l : ℕ)
    (hl : l ≤ s0 + (bm + db1 + 270))
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l ≤ maxM := by omega

private theorem tt_pre_initC (bm db1 cM e2 b2 gm gi b2b vM slM scM maxM s0 l Δ : ℕ)
    (hl : l ≤ s0 + Δ) (hΔ : Δ ≤ bm + db1 + 270)
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + 2 + 14 ≤ maxM := by omega

private theorem tt_pre_g0 (bm db1 cM evM b2 gm gi b2b vM slM scM maxM s0 l am : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290)) (ham : am ≤ 50)
    (hm : s0 + (bm + db1 + cM + 2 * evM + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + am + evM + 20 ≤ maxM := by omega

private theorem tt_pre_ok0 (bm db1 cM b2 gm gi b2b vM slM scM maxM s0 l evM mc : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + evM + 70)) (hmc : mc ≤ 20)
    (hm : s0 + (bm + db1 + cM + 2 * evM + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + mc + 14 ≤ maxM := by omega

private theorem tt_pre_ga (bm db1 cM evM b2 gm gi b2b vM slM scM maxM s0 l am : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + evM + 100)) (ham : am ≤ 50)
    (hm : s0 + (bm + db1 + cM + 2 * evM + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + am + evM + 20 ≤ maxM := by omega

private theorem tt_pre_pz (bm db1 cM e2 b2 gm gi b2b vM slM scM maxM s0 l am : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + 170)) (ham : am ≤ 68)
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + am + b2 + 20 ≤ maxM := by omega

private theorem tt_pre_oka (bm db1 cM e2 b2 gm gi b2b vM slM scM maxM s0 l mc : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + b2 + 250)) (hmc : mc ≤ 36)
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + mc + 14 ≤ maxM := by omega

private theorem tt_pre_asq (bm db1 cM e2 b2 gm gi b2b vM slM scM maxM s0 l am : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + b2 + 300)) (ham : am ≤ 40)
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + am + gm + 20 ≤ maxM := by omega

private theorem tt_pre_inv (bm db1 cM e2 b2 gm gi b2b vM slM scM maxM s0 l am : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + b2 + gm + 360)) (ham : am ≤ 30)
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + am + gi + 20 ≤ maxM := by omega

private theorem tt_pre_av1 (bm db1 cM e2 b2 gm gi b vM slM scM maxM s0 l mc : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + b2 + gm + gi + 410)) (hmc : mc ≤ 20)
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + 2 * b + vM + slM + scM + 4000) ≤ maxM) :
    l + b + mc + 18 ≤ maxM := by omega

private theorem tt_max_av1 (bm db1 cM e2 b2 gm gi b vM slM scM maxM s0 l : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + b2 + gm + gi + b + 445))
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + 2 * b + vM + slM + scM + 4000) ≤ maxM) :
    l ≤ maxM := by omega

private theorem tt_pre_av2 (bm db1 cM e2 b2 gm gi b vM slM scM maxM s0 l mc : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + b2 + gm + gi + b + 445)) (hmc : mc ≤ 20)
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + 2 * b + vM + slM + scM + 4000) ≤ maxM) :
    l + b + mc + 18 ≤ maxM := by omega

private theorem tt_max_av2 (bm db1 cM e2 b2 gm gi b vM slM scM maxM s0 l : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + b2 + gm + gi + 2 * b + 480))
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + 2 * b + vM + slM + scM + 4000) ≤ maxM) :
    l ≤ maxM := by omega

private theorem tt_pre_iidx (bm db1 cM e2 b2 gm gi b2b vM slM scM maxM s0 l : ℕ)
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + b2 + gm + gi + b2b + 480))
    (hm : s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + slM + scM + 4000) ≤ maxM) :
    l + 2 + 14 ≤ maxM := by omega

private theorem tt_post_ok0 {l s0 dBase evM mc : ℕ} (hmc : mc ≤ 20)
    (hl : l ≤ s0 + (dBase + evM + 70 + mc + 10)) :
    l ≤ s0 + (dBase + evM + 100) := by omega

private theorem tt_post_ga {l s0 dBase evM am : ℕ} (ham : am ≤ 50)
    (hl : l ≤ s0 + (dBase + evM + 100 + am + evM + 12)) :
    l ≤ s0 + (dBase + 2 * evM + 170) := by omega

private theorem tt_post_pz {l s0 dBase e2 bm am : ℕ} (ham : am ≤ 68)
    (hl : l ≤ s0 + (dBase + e2 + 170 + am + bm + 12)) :
    l ≤ s0 + (dBase + e2 + bm + 250) := by omega

private theorem tt_post_oka {l s0 dBase e2 bm mc : ℕ} (hmc : mc ≤ 36)
    (hl : l ≤ s0 + (dBase + e2 + bm + 250 + mc + 10)) :
    l ≤ s0 + (dBase + e2 + bm + 300) := by omega

private theorem tt_post_asq {l s0 dBase e2 bm gm am : ℕ} (ham : am ≤ 40)
    (hl : l ≤ s0 + (dBase + e2 + bm + 300 + am + gm + 12)) :
    l ≤ s0 + (dBase + e2 + bm + gm + 360) := by omega

private theorem tt_post_inv {l s0 dBase e2 bm gm gi am : ℕ} (ham : am ≤ 30)
    (hl : l ≤ s0 + (dBase + e2 + bm + gm + 360 + am + gi + 12)) :
    l ≤ s0 + (dBase + e2 + bm + gm + gi + 410) := by omega

private theorem tt_post_av1' {l s0 dBase e2 bm gm gi b mc : ℕ} (hmc : mc ≤ 20)
    (hl : l ≤ s0 + (dBase + e2 + bm + gm + gi + 410 + b + mc + 12)) :
    l ≤ s0 + (dBase + e2 + bm + gm + gi + b + 445) := by omega

private theorem tt_post_av2' {l s0 dBase e2 bm gm gi b mc : ℕ} (hmc : mc ≤ 20)
    (hl : l ≤ s0 + (dBase + e2 + bm + gm + gi + b + 445 + b + mc + 12)) :
    l ≤ s0 + (dBase + e2 + bm + gm + gi + 2 * b + 480) := by omega

private theorem tt_post_iidx' {l s0 dBase e2 bm gm gi b2b : ℕ}
    (hl : l ≤ s0 + (dBase + e2 + bm + gm + gi + b2b + 480 + 2 + 10)) :
    l ≤ s0 + (dBase + e2 + bm + gm + gi + b2b + 500) := by
  rw [Nat.add_assoc _ 480 2, Nat.add_assoc _ 480 (2 + 10)] at hl
  exact le_trans hl (Nat.add_le_add_left (Nat.add_le_add_left (by decide) _) s0)

private theorem tt_post_loopv {l s0 bm db1 cM e2 b2 gm gi b2b vM : ℕ}
    (hl : l ≤ s0 + (bm + db1 + cM + 290 + e2 + b2 + gm + gi + b2b + 500 + vM)) :
    l ≤ s0 + (bm + db1 + cM + e2 + b2 + gm + gi + b2b + vM + 800) := by omega

private theorem tt_pre_t0 (pref slM scM maxM s0 l : ℕ)
    (hl : l ≤ s0 + (pref + 800))
    (hm : s0 + (pref + slM + scM + 4000) ≤ maxM) :
    l + 2 + 14 ≤ maxM := by omega

private theorem tt_post_t0 {l s0 pref : ℕ}
    (hl : l ≤ s0 + (pref + 800 + 2 + 10)) :
    l ≤ s0 + (pref + 800 + 15) := by
  rw [Nat.add_assoc (pref + 800) 2 10, Nat.add_assoc pref 800 (2 + 10)] at hl
  rw [Nat.add_assoc pref 800 15]
  exact le_trans hl (Nat.add_le_add_left
    (Nat.add_le_add_left (by decide : 800 + (2 + 10) ≤ 800 + 15) pref) s0)

private theorem tt_pre_t1 (pref slM scM maxM s0 l : ℕ)
    (hl : l ≤ s0 + (pref + 800 + 15))
    (hm : s0 + (pref + slM + scM + 4000) ≤ maxM) :
    l + 2 + 14 ≤ maxM := by omega

private theorem tt_post_t1 {l s0 pref : ℕ}
    (hl : l ≤ s0 + (pref + 800 + 15 + 2 + 10)) :
    l ≤ s0 + (pref + 800 + 30) := by
  rw [Nat.add_assoc (pref + 800) 15 2, Nat.add_assoc (pref + 800) (15 + 2) 10,
    Nat.add_assoc pref 800 ((15 + 2) + 10)] at hl
  rw [Nat.add_assoc pref 800 30]
  exact le_trans hl (Nat.add_le_add_left (Nat.add_le_add_left (by decide) _) s0)

private theorem tt_pre_t3 (pref slM scM maxM s0 l : ℕ)
    (hl : l ≤ s0 + (pref + 800 + 30 + slM))
    (hm : s0 + (pref + slM + scM + 4000) ≤ maxM) :
    l + 2 + 14 ≤ maxM := by omega

private theorem tt_post_t3 {l s0 pref slM : ℕ}
    (hl : l ≤ s0 + (pref + 800 + 30 + slM + 2 + 10)) :
    l ≤ s0 + (pref + 800 + 45 + slM) := by omega

private theorem tt_pre_t4 (pref slM scM maxM s0 l : ℕ)
    (hl : l ≤ s0 + (pref + 800 + 45 + slM))
    (hm : s0 + (pref + slM + scM + 4000) ≤ maxM) :
    l + 2 + 14 ≤ maxM := by omega

private theorem tt_post_t4 {l s0 pref slM : ℕ}
    (hl : l ≤ s0 + (pref + 800 + 45 + slM + 2 + 10)) :
    l ≤ s0 + (pref + 800 + 60 + slM) := by omega

private theorem tt_pre_t6 (pref slM scM maxM s0 l mc : ℕ) (hmc : mc ≤ 126)
    (hl : l ≤ s0 + (pref + 800 + 60 + slM + scM))
    (hm : s0 + (pref + slM + scM + 4000) ≤ maxM) :
    l + mc + 14 ≤ maxM := by omega

private theorem tt_post_t6 {l s0 pref slM scM mc : ℕ} (hmc : mc ≤ 126)
    (hl : l ≤ s0 + (pref + 800 + 60 + slM + scM + mc + 10)) :
    l ≤ s0 + (pref + 800 + 200 + slM + scM) := by omega

private theorem tt_pre_t7 (pref slM scM maxM s0 l mc : ℕ) (hmc : mc ≤ 80)
    (hl : l ≤ s0 + (pref + 800 + 200 + slM + scM))
    (hm : s0 + (pref + slM + scM + 4000) ≤ maxM) :
    l + mc + 14 ≤ maxM := by omega

private theorem tt_post_t7 {l s0 pref slM scM mc : ℕ} (hmc : mc ≤ 80)
    (hl : l ≤ s0 + (pref + 800 + 200 + slM + scM + mc + 10)) :
    l ≤ s0 + (pref + 800 + 295 + slM + scM) := by omega

private theorem tt_pre_ret (pref slM scM maxM s0 l mc : ℕ) (hmc : mc ≤ 8)
    (hl : l ≤ s0 + (pref + 800 + 295 + slM + scM))
    (hm : s0 + (pref + slM + scM + 4000) ≤ maxM) :
    l + mc + 12 ≤ maxM := by omega

private theorem tt_post_ret {l s0 pref slM scM mc : ℕ}
    (hl : l ≤ s0 + (pref + 800 + 295 + slM + scM) + mc + 4) (hmc : mc ≤ 8) :
    l ≤ s0 + (pref + slM + scM + 4000) := by omega

private theorem tt_bud_loopc (bm db1 db m e2 b2 gm gi b2b vM slM scM Δ cap : ℕ)
    (hΔ : Δ ≤ bm + db1 + 290 + (db + 1) * ttCoeffStepMem m)
    (hcap : cap = bm + db1 + (db + 2) * ttCoeffStepMem m + e2 + b2 + gm + gi + b2b +
      vM + slM + scM + 4000) :
    Δ + (m * 120 + 137) + 120 ≤ cap := by
  have hcm : m * 120 + 257 ≤ ttCoeffStepMem m := by
    dsimp only [ttCoeffStepMem]
    exact (fun m1 : ℕ => by omega) (m * 120)
  rw [hcap, Nat.add_mul (db + 1) 1 (ttCoeffStepMem m), Nat.one_mul]
  exact (fun dt tc (h1 : Δ ≤ bm + db1 + 290 + dt) (h2 : m * 120 + 257 ≤ tc) => by omega)
    ((db + 1) * ttCoeffStepMem m) (ttCoeffStepMem m) hΔ hcm

private theorem tt_add_290_500 (a b c d e f : ℕ) :
    (a + 290) + b + c + d + e + f + 500 = a + b + c + d + e + f + 790 := by omega

private theorem tt_afterV_time (evT beT gmT giT vLoopT : ℕ) :
    evT + 40 + (25 + (evT + 40 + (beT + 45 + (25 + (gmT + 30 + (giT + 25 +
      (16 + (16 + (10 + vLoopT))))))))) ≤ 2 * evT + beT + gmT + giT + vLoopT + 300 := by
  omega

private theorem tt_bud_loopv (pref b m Δ slM scM cap : ℕ)
    (hΔ : Δ ≤ pref + 790 + b * ttVecStepMem m)
    (hcap : cap = pref + (b + 1) * ttVecStepMem m + slM + scM + 4000) :
    Δ + (m * 370 + 425) + 120 ≤ cap := by
  have hvm : m * 370 + 545 ≤ ttVecStepMem m := by
    dsimp only [ttVecStepMem]
    have h0 : m * 370 + 545 ≤ (m * 370 + 425) + (m * 370 + 425) := by
      rw [Nat.add_assoc (m * 370) 425 (m * 370 + 425)]
      exact Nat.add_le_add_left
        (Nat.le_trans (by decide : 545 ≤ 425 + 425)
          (Nat.add_le_add_left (Nat.le_add_left 425 _) _)) _
    have h1 : 2 * (m * 370 + 425) ≤ 2 * (m * 370 + 425) + 420 :=
      Nat.le_add_right (2 * (m * 370 + 425)) 420
    have h2 : 2 * (m * 370 + 425) + 420 ≤ ttVecStepMem m := by
      dsimp only [ttVecStepMem]; rw [Nat.add_assoc]; exact Nat.le_add_left _ _
    exact Nat.le_trans (Nat.le_trans h0 (le_of_eq (Nat.two_mul (m * 370 + 425)).symm))
      (Nat.le_trans h1 h2)
  rw [hcap, Nat.add_mul b 1 (ttVecStepMem m), Nat.one_mul]
  calc Δ + (m * 370 + 425) + 120
      = Δ + ((m * 370 + 425) + 120) := Nat.add_assoc _ _ _
    _ = Δ + (m * 370 + 545) := by rw [Nat.add_assoc (m * 370) 425 120]
    _ ≤ (pref + 790 + b * ttVecStepMem m) + ttVecStepMem m := Nat.add_le_add hΔ hvm
    _ = pref + (b * ttVecStepMem m + ttVecStepMem m) + 790 := by
        rw [Nat.add_assoc (pref + 790) _ (ttVecStepMem m), Nat.add_assoc pref 790 _,
          Nat.add_comm 790 _, ← Nat.add_assoc pref _ 790]
    _ ≤ pref + (b * ttVecStepMem m + ttVecStepMem m) + slM + scM + 4000 := by
        have h7 : pref + (b * ttVecStepMem m + ttVecStepMem m) + 790 ≤
            pref + (b * ttVecStepMem m + ttVecStepMem m) + 4000 :=
          Nat.add_le_add_left (by decide) _
        exact le_trans h7 (Nat.add_le_add_right
          (Nat.le_trans (Nat.le_add_right _ slM) (Nat.le_add_right _ scM)) 4000)

def t3TrialSpec (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (bp : BStarParams)
    (tp : T3Params) (storedTbl : Array (Array Bool)) (xPt : ℕ → ℕ)
    (trialIdx wOff reply : ℕ) : Bool :=
  let wfClip : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let tBase := wOff + tp.T + trialIdx * tp.trialStride
  let tDataOff := tp.t0 + trialIdx * tp.trialBits
  let coeffs := (List.range (tp.degBound + 1)).map fun c =>
    readFieldElem bp.m wfClip (tBase + c * bp.m)
  let aVal := readBigEndian bp.m dataBits tDataOff
  let pzVal := readBigEndian bp.m dataBits (tDataOff + (2 * tp.b + 1) * bp.m)
  let aSqInv := gfInv bp.irred bp.m (gfMul bp.irred bp.m aVal aVal)
  let zFn : ℕ → ℕ := fun idx => readBigEndian bp.m dataBits (tDataOff + bp.m + idx * bp.m)
  let v1Fn : ℕ → ℕ := fun idx =>
    readBigEndian bp.m dataBits (tDataOff + (tp.b + 1) * bp.m + idx * bp.m)
  let v2Fn : ℕ → ℕ := fun idx =>
    gfMul bp.irred bp.m ((zFn idx ^^^ xPt idx) ^^^ gfMul bp.irred bp.m aVal (v1Fn idx)) aSqInv
  let g0Ok := decide (evalGFPoly bp.irred bp.m coeffs 0 = reply)
  let gaOk := decide (evalGFPoly bp.irred bp.m coeffs aVal = pzVal)
  let slotsOk := t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
    tp.b tp.q tBase tp.coeffBits (1 + bp.D) tp.q
  let onesCnt := t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q tp.q
  let densOk := decide (tp.q * tp.q * tp.densInt ≤ 128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q)
  let scoreSum := t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen
    tBase tp.coeffBits (1 + bp.D) tp.q
  let corrOk := decide (tp.q * tp.q ≤ 2 * cfg.M ^ 4 * scoreSum)
  g0Ok && gaOk && slotsOk && densOk && corrOk

/-- Locals (`K = 24`): `0: cfgPtr`, `1: t3Ptr`, `2: xPtPtr`, `3: trialIdx`, `4: wOff`,
`5: reply`, `6: memCap`, `7: timeCap`, `8: irred`, `9: m`, `10: tBase`, `11: tDataOff`,
`12: aVal`, `13: coeffsPtr`, `14: v1Ptr`, `15: v2Ptr`, `16: aSqInv`, `17..23`: loop/scratch. -/
def t3TrialBody (readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff : ℕ) :
    List MiniInstr :=
  let sIr := seqMini (ttLoadCfg 0 |>.compile 0) (setLocalProg 0 8)
  let sM := seqMini (ttLoadCfg 1 |>.compile 0) (setLocalProg 0 9)
  let tBaseE : MiniExpr 24 :=
    .bin .add (.bin .add (.var 4) (ttLoadT3 2)) (.bin .mul (.var 3) (ttLoadT3 8))
  let sTBase := seqMini (tBaseE.compile 0) (setLocalProg 0 10)
  let tDOffE : MiniExpr 24 :=
    .bin .add (ttLoadT3 5) (.bin .mul (.var 3) (ttLoadT3 6))
  let sTDOff := seqMini (tDOffE.compile 0) (setLocalProg 0 11)
  let sAVal := seqMini (compileArgs 0 ([.var 9, .var 11, .const 0, .dataLen] : List (MiniExpr 24)))
    (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 12))
  let lenE : MiniExpr 24 := .bin .add (ttLoadT3 1) (.const 1)
  let allocC := seqMini (lenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 13))
  let initC := seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 17)
  let readC := seqMini
    (compileArgs 0 ([.var 9, .bin .add (.var 10) (.bin .mul (.var 17) (.var 9))] :
      List (MiniExpr 24)))
    (seqMini [⟨.call, readFEOff⟩] (setLocalProg 0 22))
  let storeC := seqMini ((MiniExpr.bin .add (.var 13) (.var 17) : MiniExpr 24).compile 0)
    (seqMini ((MiniExpr.var 22 : MiniExpr 24).compile 1) [⟨.store, 0⟩])
  let incC := seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
    (setLocalProg 0 17)
  let loopC := whileMini ((MiniExpr.bin .lt (.var 17) lenE : MiniExpr 24).compile 0)
    (seqMini readC (seqMini storeC incC))
  let callG0 := seqMini
    (compileArgs 0 ([.var 8, .var 9, .var 13, lenE, .const 0] : List (MiniExpr 24)))
    (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 22))
  let setOk0 := seqMini ((MiniExpr.bin .eq (.var 22) (.var 5) : MiniExpr 24).compile 0)
    (setLocalProg 0 19)
  let callGa := seqMini
    (compileArgs 0 ([.var 8, .var 9, .var 13, lenE, .var 12] : List (MiniExpr 24)))
    (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 22))
  let pzOffE : MiniExpr 24 :=
    .bin .add (.var 11) (.bin .mul (.bin .add (.bin .mul (.const 2) (ttLoadT3 0)) (.const 1))
      (.var 9))
  let callPz := seqMini
    (compileArgs 0 ([.var 9, pzOffE, .const 0, .dataLen] : List (MiniExpr 24)))
    (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 23))
  let setOkA := seqMini
    ((MiniExpr.bin .band (.var 19) (.bin .eq (.var 22) (.var 23)) : MiniExpr 24).compile 0)
    (setLocalProg 0 19)
  let callASq := seqMini
    (compileArgs 0 ([.var 8, .var 9, .var 12, .var 12] : List (MiniExpr 24)))
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 22))
  let callInv := seqMini
    (compileArgs 0 ([.var 8, .var 9, .var 22] : List (MiniExpr 24)))
    (seqMini [⟨.call, gfInvOff⟩] (setLocalProg 0 16))
  let allocV1 := seqMini (ttLoadT3 0 |>.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 14))
  let allocV2 := seqMini (ttLoadT3 0 |>.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 15))
  let initIdx := seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 17)
  let zOffE : MiniExpr 24 :=
    .bin .add (.bin .add (.var 11) (.var 9)) (.bin .mul (.var 17) (.var 9))
  let callZ := seqMini (compileArgs 0 ([.var 9, zOffE, .const 0, .dataLen] : List (MiniExpr 24)))
    (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 18))
  let v1OffE : MiniExpr 24 :=
    .bin .add (.bin .add (.var 11) (.bin .mul (.bin .add (ttLoadT3 0) (.const 1)) (.var 9)))
      (.bin .mul (.var 17) (.var 9))
  let callV1 := seqMini
    (compileArgs 0 ([.var 9, v1OffE, .const 0, .dataLen] : List (MiniExpr 24)))
    (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 22))
  let storeV1 := seqMini ((MiniExpr.bin .add (.var 14) (.var 17) : MiniExpr 24).compile 0)
    (seqMini ((MiniExpr.var 22 : MiniExpr 24).compile 1) [⟨.store, 0⟩])
  let callAV1 := seqMini
    (compileArgs 0 ([.var 8, .var 9, .var 12, .var 22] : List (MiniExpr 24)))
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 23))
  let diffE : MiniExpr 24 :=
    .bin .bxor (.bin .bxor (.var 18) (.load (.bin .add (.var 2) (.var 17)))) (.var 23)
  let callV2 := seqMini
    (compileArgs 0 ([.var 8, .var 9, diffE, .var 16] : List (MiniExpr 24)))
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 22))
  let storeV2 := seqMini ((MiniExpr.bin .add (.var 15) (.var 17) : MiniExpr 24).compile 0)
    (seqMini ((MiniExpr.var 22 : MiniExpr 24).compile 1) [⟨.store, 0⟩])
  let incIdx := seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
    (setLocalProg 0 17)
  let loopV := whileMini ((MiniExpr.bin .lt (.var 17) (ttLoadT3 0) : MiniExpr 24).compile 0)
    (seqMini callZ (seqMini callV1 (seqMini storeV1 (seqMini callAV1
      (seqMini callV2 (seqMini storeV2 incIdx))))))
  let initOnes := seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 20)
  let initTi := seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 17)
  let initUi := seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 18)
  let sStrideE : MiniExpr 24 := .bin .add (.const 1) (ttLoadCfg 5)
  let slotOffE : MiniExpr 24 :=
    .bin .add (.bin .add (.var 10) (ttLoadT3 7))
      (.bin .mul (.bin .add (.bin .mul (.var 17) (ttLoadT3 3)) (.var 18)) sStrideE)
  let setSOff := seqMini (slotOffE.compile 0) (setLocalProg 0 22)
  let addOnes := seqMini
    ((MiniExpr.bin .add (.var 20) (.witBit (.var 22)) : MiniExpr 24).compile 0)
    (setLocalProg 0 20)
  let callCs := seqMini
    (compileArgs 0 ([.var 0, .var 2, .var 14, .var 15, ttLoadT3 0, .var 17, .var 18, .var 22,
      ttLoadT3 9, ttLoadT3 10] : List (MiniExpr 24)))
    (seqMini [⟨.call, csOff⟩] (setLocalProg 0 23))
  let updOkS := seqMini
    ((MiniExpr.bin .band (.var 19) (.var 23) : MiniExpr 24).compile 0)
    (setLocalProg 0 19)
  let incUi := seqMini ((MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 24).compile 0)
    (setLocalProg 0 18)
  let loopUi := whileMini ((MiniExpr.bin .lt (.var 18) (ttLoadT3 3) : MiniExpr 24).compile 0)
    (seqMini setSOff (seqMini addOnes (seqMini callCs (seqMini updOkS incUi))))
  let incTi := seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
    (setLocalProg 0 17)
  let loopSlots := whileMini ((MiniExpr.bin .lt (.var 17) (ttLoadT3 3) : MiniExpr 24).compile 0)
    (seqMini initUi (seqMini loopUi incTi))
  let initScore := seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 21)
  let rowBaseE : MiniExpr 24 :=
    .bin .add (.bin .add (.var 10) (ttLoadT3 7))
      (.bin .mul (.bin .mul (.var 17) (ttLoadT3 3)) sStrideE)
  let setRBase := seqMini (rowBaseE.compile 0) (setLocalProg 0 22)
  let callSr := seqMini
    (compileArgs 0 ([.var 8, .var 9, ttLoadT3 3, .var 13, lenE, .var 17, .var 22, sStrideE] :
      List (MiniExpr 24)))
    (seqMini [⟨.call, srOff⟩] (setLocalProg 0 23))
  let addScore := seqMini ((MiniExpr.bin .add (.var 21) (.var 23) : MiniExpr 24).compile 0)
    (setLocalProg 0 21)
  let loopScore := whileMini ((MiniExpr.bin .lt (.var 17) (ttLoadT3 3) : MiniExpr 24).compile 0)
    (seqMini setRBase (seqMini callSr (seqMini addScore incTi)))
  let m4E : MiniExpr 24 :=
    .bin .mul (.bin .mul .dataLen .dataLen) (.bin .mul .dataLen .dataLen)
  let q2E : MiniExpr 24 := .bin .mul (ttLoadT3 3) (ttLoadT3 3)
  let densOkE : MiniExpr 24 :=
    .bin .eq (.bin .lt (.bin .add (.bin .mul (.const 128) (.bin .mul m4E (.var 20))) q2E)
      (.bin .mul q2E (ttLoadT3 4))) (.const 0)
  let corrOkE : MiniExpr 24 :=
    .bin .eq (.bin .lt (.bin .mul (.const 2) (.bin .mul m4E (.var 21))) q2E) (.const 0)
  let setDens := seqMini
    ((MiniExpr.bin .band (.var 19) densOkE : MiniExpr 24).compile 0) (setLocalProg 0 19)
  let setCorr := seqMini
    ((MiniExpr.bin .band (.var 19) corrOkE : MiniExpr 24).compile 0) (setLocalProg 0 19)
  let ret := seqMini ((MiniExpr.var 19 : MiniExpr 24).compile 0) freeFrameProg
  seqMini sIr (seqMini sM (seqMini sTBase (seqMini sTDOff (seqMini sAVal
    (seqMini allocC (seqMini initC (seqMini loopC (seqMini callG0 (seqMini setOk0
      (seqMini callGa (seqMini callPz (seqMini setOkA (seqMini callASq (seqMini callInv
        (seqMini allocV1 (seqMini allocV2 (seqMini initIdx (seqMini loopV (seqMini initOnes
          (seqMini initTi (seqMini loopSlots (seqMini initScore (seqMini initTi
            (seqMini loopScore (seqMini setDens (seqMini setCorr ret))))))))))))))))))))))))))

def t3TrialCode (readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff : ℕ) :
    List MiniInstr :=
  seqMini (allocFrameProg 8 24)
    (t3TrialBody readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff)

def T3Params.CapsValid (bp : BStarParams) (tp : T3Params) : Prop :=
  csMem bp.m bp.a tp.b bp.D bp.hIdx bp.logQ bp.wT ≤ tp.csMemCap ∧
  csTime bp.m bp.a tp.b bp.D bp.hIdx bp.logQ bp.wT ≤ tp.csTimeCap ∧
  ttMem tp.b tp.degBound bp.m tp.q tp.csMemCap ≤ tp.ttMemCap ∧
  ttTime tp.b tp.degBound bp.m tp.q tp.csTimeCap ≤ tp.ttTimeCap

def ttEnv (c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21
    l22 l23 : ℕ) : Fin 24 → ℕ
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => t3
  | ⟨2, _⟩ => xP
  | ⟨3, _⟩ => t
  | ⟨4, _⟩ => wO
  | ⟨5, _⟩ => rep
  | ⟨6, _⟩ => mC
  | ⟨7, _⟩ => tC
  | ⟨8, _⟩ => l8
  | ⟨9, _⟩ => l9
  | ⟨10, _⟩ => l10
  | ⟨11, _⟩ => l11
  | ⟨12, _⟩ => l12
  | ⟨13, _⟩ => l13
  | ⟨14, _⟩ => l14
  | ⟨15, _⟩ => l15
  | ⟨16, _⟩ => l16
  | ⟨17, _⟩ => l17
  | ⟨18, _⟩ => l18
  | ⟨19, _⟩ => l19
  | ⟨20, _⟩ => l20
  | ⟨21, _⟩ => l21
  | ⟨22, _⟩ => l22
  | ⟨23, _⟩ => l23
  | _ => 0

private theorem ttEnv_upd {c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
    l18 l19 l20 l21 l22 l23 v : ℕ} :
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (8 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC v l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (9 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 v l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (10 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 v l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (11 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 v l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (12 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 v l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (13 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 v l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (14 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 v l15 l16 l17
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (15 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 v l16 l17
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (16 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 v l17
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (17 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 v
        l18 l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (18 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        v l19 l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (19 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 v l20 l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (20 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 v l21 l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (21 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 v l22 l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (22 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 v l23) ∧
    (Function.update (ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23) (23 : Fin 24) v =
      ttEnv c t3 xP t wO rep mC tC l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext k; fin_cases k <;> rfl)

private theorem t3_foldl_add_shift {α : Type*} (xs : List α) (P : α → Bool) (init : ℕ) :
    xs.foldl (fun a x => if P x then a + 1 else a) init =
      init + xs.foldl (fun a x => if P x then a + 1 else a) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (if P x then 0 + 1 else 0)]
    cases P x <;> simp [Nat.add_assoc]

private theorem t3_foldl_add_shift_nat (xs : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    xs.foldl (fun a x => a + f x) init = init + xs.foldl (fun a x => a + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 + f x)]
    omega

private theorem t3_readBigEndian_congr (len : ℕ) {f g : ℕ → Bool} {off : ℕ}
    (h : ∀ i, i < len → f (off + i) = g (off + i)) :
    readBigEndian len f off = readBigEndian len g off := by
  induction len generalizing off with
  | zero => simp [readBigEndian]
  | succ k ih =>
    unfold readBigEndian
    have h0 := h 0 (Nat.zero_lt_succ k)
    rw [Nat.add_zero] at h0
    have htail : readBigEndian k f (off + 1) = readBigEndian k g (off + 1) :=
      ih fun i hi => by
        have := h (i + 1) (Nat.succ_lt_succ hi)
        rwa [show off + (i + 1) = off + 1 + i by omega] at this
    rw [h0, htail]

def T3TrialPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap bp tp storedTbl xPt,
    args = [cfgPtr, t3Ptr, xPtPtr, trialIdx, wOff, reply, memCap, timeCap] ∧
    bp.Valid cfg ∧ tp.Valid cfg bp ∧ tp.CapsValid bp ∧
    T3MemOk cfg m0 cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt ∧
    trialIdx < tp.T ∧ wOff + tp.T + tp.T * tp.trialStride + 2 * bp.hIdx < 2 ^ cfg.W ∧
    reply < 2 ^ cfg.W ∧
    ttMem tp.b tp.degBound bp.m tp.q tp.csMemCap ≤ memCap ∧
    ttTime tp.b tp.degBound bp.m tp.q tp.csTimeCap ≤ timeCap ∧
    BStarTableOk bp storedTbl

def T3TrialPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (m0 args _m1 res : List ℕ) : Prop :=
  ∃ cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap v,
    args = [cfgPtr, t3Ptr, xPtPtr, trialIdx, wOff, reply, memCap, timeCap] ∧
    res = [v] ∧ v < 2 ∧
    (∀ bp tp storedTbl xPt,
      bp.Valid cfg → tp.Valid cfg bp →
      T3MemOk cfg m0 cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt →
      trialIdx < tp.T → wOff + tp.T + tp.T * tp.trialStride + 2 * bp.hIdx < 2 ^ cfg.W →
      BStarTableOk bp storedTbl →
      v = if t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt trialIdx wOff reply
        then 1 else 0)

theorem t3TrialPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : T3TrialPre cfg m0.mem args) :
    T3TrialPre cfg m1.mem args := by
  rcases hpre with ⟨c, t3, xP, t, wO, rep, mC, tC, bp, tp, tbl, xPt, rfl,
    hv, htv, hcv, hm, ht, hw, hr, hmC, htC, htb⟩
  exact ⟨c, t3, xP, t, wO, rep, mC, tC, bp, tp, tbl, xPt, rfl, hv, htv, hcv,
    t3MemOk_frameFalse hfr hm, ht, hw, hr, hmC, htC, htb⟩

theorem t3TrialPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : T3TrialPre cfg m.mem args) :
    T3TrialPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨c, t3, xP, t, wO, rep, mC, tC, bp, tp, tbl, xPt, rfl,
    hv, htv, hcv, hm, ht, hw, hr, hmC, htC, htb⟩
  exact ⟨c, t3, xP, t, wO, rep, mC, tC, bp, tp, tbl, xPt, rfl, hv, htv, hcv,
    t3MemOk_callPush hm, ht, hw, hr, hmC, htC, htb⟩

theorem t3TrialPost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : T3TrialPost cfg dataBits witBits m1.mem args m2.mem res) :
    T3TrialPost cfg dataBits witBits m0.mem args m2.mem res := by
  rcases hpost with ⟨c, t3, xP, t, wO, rep, mC, tC, v, rfl, hres, hvlt, hv⟩
  refine ⟨c, t3, xP, t, wO, rep, mC, tC, v, rfl, hres, hvlt,
    fun bp tp tbl xPt hval htv hm0 ht hw htb => ?_⟩
  exact hv bp tp tbl xPt hval htv (t3MemOk_frameFalse h01 hm0) ht hw htb

private theorem ttLoadT3_ok {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {cfgPtr t3Ptr xPtPtr : ℕ}
    {bp : BStarParams} {tp : T3Params} {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (hm : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt)
    (horigFp : orig.mem.length ≤ fp)
    (_hFp : cfg.minAddr ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    {s : MiniState} {Δ : ℕ} {env : Fin 24 → ℕ} (hf : FrameInv cfg Mut dataBits witBits fp 24 s0
      env vs cs Δ s) (he1 : env 1 = t3Ptr) {idx : ℕ} (hidx : idx < 13) :
    (ttLoadT3 idx).safe cfg witBits s.mem env ∧
      (ttLoadT3 idx).eval cfg witBits s.mem env = tp.slot idx := by
  have htS := t3MemOk_frame_fromOrig horigFp hfr0 hf.2.1 hm
  have hi := htS.2.2.2.1 idx hidx
  have hiW : idx < 2 ^ cfg.W := lt_of_lt_of_le (by omega)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have htW : t3Ptr + idx < 2 ^ cfg.W := by have := htS.2.1; omega
  refine ⟨⟨⟨Or.inl rfl, trivial, hiW,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [he1]; exact htW⟩,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [he1]; exact hi.1,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [he1]; exact hi.2.1⟩, ?_⟩
  dsimp only [ttLoadT3, MiniExpr.eval, miniBinEval]; rw [he1]; exact hi.2.2

private theorem ttLoadCfg_ok {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {cfgPtr t3Ptr xPtPtr : ℕ}
    {bp : BStarParams} {tp : T3Params} {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (hm : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt)
    (horigFp : orig.mem.length ≤ fp)
    (_hFp : cfg.minAddr ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    {s : MiniState} {Δ : ℕ} {env : Fin 24 → ℕ} (hf : FrameInv cfg Mut dataBits witBits fp 24 s0
      env vs cs Δ s) (he0 : env 0 = cfgPtr) {idx : ℕ} (hidx : idx < 18) :
    (ttLoadCfg idx).safe cfg witBits s.mem env ∧
      (ttLoadCfg idx).eval cfg witBits s.mem env = bp.slot idx := by
  have hbS := (t3MemOk_frame_fromOrig horigFp hfr0 hf.2.1 hm).1
  have hi := hbS.2.2.2.1 idx hidx
  have hiW : idx < 2 ^ cfg.W := lt_of_lt_of_le (by omega)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hcW : cfgPtr + idx < 2 ^ cfg.W := by have := hbS.1; omega
  refine ⟨⟨⟨Or.inl rfl, trivial, hiW,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hcW⟩,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hi.1,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hi.2.1⟩, ?_⟩
  dsimp only [ttLoadCfg, MiniExpr.eval, miniBinEval]; rw [he0]; exact hi.2.2

private theorem memFrame_of_store {M addr v : ℕ} {s s' : MiniState}
    (hlen : 0 < s.mem.length) (hneM : s.mem.length - 1 ≠ M)
    (hpres : ∀ a < s.mem.length, a ≠ addr → a ≠ M → s'.mem[a]? = s.mem[a]?)
    (hset : s'.mem[addr]? = some v) :
    MemFrame M (fun x => x = addr) s s' := by
  have hsLe : s.mem.length ≤ s'.mem.length := by
    have hltA : addr < s'.mem.length := getElem?_some_lt hset
    by_cases htop : addr + 1 = s.mem.length
    · omega
    · have hltLast : s.mem.length - 1 < s.mem.length := Nat.sub_lt hlen Nat.one_pos
      have hneA : s.mem.length - 1 ≠ addr := by omega
      have hEqLast := hpres (s.mem.length - 1) hltLast hneA hneM
      have hsome : s'.mem[s.mem.length - 1]? = some (s.mem[s.mem.length - 1]'hltLast) := by
        rw [hEqLast, List.getElem?_eq_getElem hltLast]
      have hltS := getElem?_some_lt hsome
      omega
  refine ⟨hsLe, fun a ha hne hne' => hpres a ha hne hne'⟩

private theorem tt_coeff_step_bd (c d m off : ℕ) (hc : c < d + 1)
    (hoff : off ≤ ttCoeffStepMem m) :
    c * ttCoeffStepMem m + off ≤ (d + 1) * ttCoeffStepMem m := by
  have h1 : (c + 1) * ttCoeffStepMem m ≤ (d + 1) * ttCoeffStepMem m := Nat.mul_le_mul_right _ hc
  rw [Nat.succ_mul] at h1
  omega

private theorem tt_coeff_step_succ (c m off : ℕ) (hoff : off ≤ ttCoeffStepMem m) :
    c * ttCoeffStepMem m + off ≤ (c + 1) * ttCoeffStepMem m := by
  rw [Nat.succ_mul]; omega

private theorem tt_vec_step_bd (idx b m off : ℕ) (hidx : idx < b) (hoff : off ≤ ttVecStepMem m) :
    idx * ttVecStepMem m + off ≤ b * ttVecStepMem m := by
  have h1 : (idx + 1) * ttVecStepMem m ≤ b * ttVecStepMem m := Nat.mul_le_mul_right _ hidx
  rw [Nat.succ_mul] at h1
  omega

private theorem tt_vec_step_succ (idx m off : ℕ) (hoff : off ≤ ttVecStepMem m) :
    idx * ttVecStepMem m + off ≤ (idx + 1) * ttVecStepMem m := by
  rw [Nat.succ_mul]; omega

private theorem tt_slot_inner_bd (ui q cap off : ℕ) (hui : ui < q)
    (hoff : off ≤ ttSlotInnerMem cap) :
    ui * ttSlotInnerMem cap + off ≤ (q + 1) * ttSlotInnerMem cap := by
  have h1 : (ui + 1) * ttSlotInnerMem cap ≤ q * ttSlotInnerMem cap := Nat.mul_le_mul_right _ hui
  have h2 : q * ttSlotInnerMem cap ≤ (q + 1) * ttSlotInnerMem cap :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  rw [Nat.succ_mul] at h1
  omega

private theorem tt_score_step_bd (ti q m db off : ℕ) (hti : ti < q)
    (hoff : off ≤ ttScoreStepMem m q db) :
    ti * ttScoreStepMem m q db + off ≤ q * ttScoreStepMem m q db := by
  have h1 : (ti + 1) * ttScoreStepMem m q db ≤ q * ttScoreStepMem m q db :=
    Nat.mul_le_mul_right _ hti
  rw [Nat.succ_mul] at h1
  omega

private theorem tt_score_step_le (ti q m db off : ℕ) (hti : ti ≤ q)
    (_hoff : off ≤ ttScoreStepMem m q db) :
    ti * ttScoreStepMem m q db ≤ q * ttScoreStepMem m q db :=
  Nat.mul_le_mul_right _ hti

private theorem ttFillCoeffsLoop_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 sAlloc : MiniState}
    {vs cs : List ℕ} {cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap : ℕ}
    {tBase tDataOff aVal cPtr ΔBase : ℕ} {bp : BStarParams} {tp : T3Params}
    {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ} (readFEOff : ℕ)
    (hReadFE : MiniSubSpec readFEWitCode lib readFEOff cfg dataBits witBits
      (fun _ args => ∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ cfg.W ∧ off + m < 2 ^ cfg.W)
      (fun _ args _ res => ∃ m off, args = [m, off] ∧
        res = [readFieldElem m (fun i => if i < cfg.wLen then witBits i else false) off])
      (fun args => 5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100))
      (fun args => 2 + 6 * 2 + (28 + (args.getD 0 0 + 1) * 65)))
    (_hbp : bp.Valid cfg) (htv : tp.Valid cfg bp)
    (hm : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt)
    (horigFp : orig.mem.length ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hMut : ∀ x, cPtr ≤ x → x < cPtr + (tp.degBound + 1) → Mut x)
    (hcFp : fp + 24 ≤ cPtr) (hcLen : cPtr + (tp.degBound + 1) ≤ sAlloc.mem.length)
    (hFp : cfg.minAddr ≤ fp)
    (hcW : cPtr + (tp.degBound + 1) < 2 ^ cfg.W)
    (htBW : tBase + tp.coeffBits < 2 ^ cfg.W)
    (hcAlloc : s0.mem.length ≤ cPtr)
    (hBud : ∀ (s : MiniState) (Δ : ℕ), s.mem.length ≤ s0.mem.length + Δ →
      Δ ≤ ΔBase + (tp.degBound + 1) * ttCoeffStepMem bp.m →
      s.mem.length + (bp.m * 120 + 137) + 120 ≤ cfg.maxMem) :
    let wfClip : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
    let lenE : MiniExpr 24 := .bin .add (ttLoadT3 1) (.const 1)
    let readC := seqMini
      (compileArgs 0 ([.var 9, .bin .add (.var 10) (.bin .mul (.var 17) (.var 9))] :
        List (MiniExpr 24)))
      (seqMini [⟨.call, readFEOff⟩] (setLocalProg 0 22))
    let storeC := seqMini ((MiniExpr.bin .add (.var 13) (.var 17) : MiniExpr 24).compile 0)
      (seqMini ((MiniExpr.var 22 : MiniExpr 24).compile 1) [⟨.store, 0⟩])
    let incC := seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
      (setLocalProg 0 17)
    MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var 17) lenE : MiniExpr 24).compile 0)
        (seqMini readC (seqMini storeC incC)))
      cfg dataBits witBits
      (fun s => cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
        MemFrame cfg.M
          (fun x => (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)) ∨ (fp ≤ x ∧ x < fp + 24))
          sAlloc s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 0 0 0 0 0 0 0)
          vs cs ΔBase s)
      (fun s => ∃ l22, cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
        MemFrame cfg.M
          (fun x => (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)) ∨ (fp ≤ x ∧ x < fp + 24))
          sAlloc s ∧
        (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
          s.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m)) ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0 0 0 0 l22 0)
          vs cs (ΔBase + (tp.degBound + 2) * ttCoeffStepMem bp.m) s)
      ((tp.degBound + 2) * (ttCoeffStepTime bp.m + 20)) := by
  intro wfClip lenE readC storeC incC
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hmPowW : 2 ^ bp.m < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdbW : tp.degBound + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hcbEq : tp.coeffBits = (tp.degBound + 1) * bp.m := htv.2.2.2.1
  let len := tp.degBound + 1
  let Inv : MiniState → Prop := fun s =>
    ∃ c l22, c ≤ len ∧ len + cPtr ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s ∧
      (∀ j, j < c → s.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m)) ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0)
        vs cs (ΔBase + c * ttCoeffStepMem bp.m) s
  let BodyPreAt : ℕ → MiniState → Prop := fun c s =>
    ∃ l22, len + cPtr ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s ∧
      (∀ j, j < c → s.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m)) ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0)
        vs cs (ΔBase + c * ttCoeffStepMem bp.m + 28) s
  let BodyPre : MiniState → Prop := fun s => ∃ c, c < len ∧ BodyPreAt c s
  let PostLoop : MiniState → Prop := fun s =>
    ∃ l22, cPtr + len ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s ∧
      (∀ j, j < len → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m)) ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 len 0 0 0 0 l22 0)
        vs cs (ΔBase + (tp.degBound + 2) * ttCoeffStepMem bp.m) s
  let Var : MiniState → ℕ := fun s => len - readEnv fp 24 s 17
  let Step1At : ℕ → MiniState → Prop := fun c s =>
    len + cPtr ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s ∧
      (∀ j, j < c → s.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m)) ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap bp.irred bp.m tBase
          tDataOff aVal cPtr 0 0 0 c 0 0 0 0
          (readFieldElem bp.m wfClip (tBase + c * bp.m)) 0)
        vs cs (ΔBase + c * ttCoeffStepMem bp.m + (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 90) s
  let Step2At : ℕ → MiniState → Prop := fun c s =>
    len + cPtr ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s ∧
      (∀ j, j < c + 1 → s.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m)) ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap bp.irred bp.m tBase
          tDataOff aVal cPtr 0 0 0 c 0 0 0 0
          (readFieldElem bp.m wfClip (tBase + c * bp.m)) 0)
        vs cs (ΔBase + c * ttCoeffStepMem bp.m + (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 140) s
  let NextAt : ℕ → MiniState → Prop := fun c s =>
    len + cPtr ≤ s.mem.length ∧
      MemFrame cfg.M (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s ∧
      (∀ j, j < c + 1 → s.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m)) ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap bp.irred bp.m tBase
          tDataOff aVal cPtr 0 0 0 (c + 1) 0 0 0 0
          (readFieldElem bp.m wfClip (tBase + c * bp.m)) 0)
        vs cs (ΔBase + (c + 1) * ttCoeffStepMem bp.m) s
  let aFE : List (MiniExpr 24) := [.var 9, .bin .add (.var 10) (.bin .mul (.var 17) (.var 9))]
  have hIter : ∀ c, c < len →
      MiniStateOk lib (seqMini readC (seqMini storeC incC)) cfg dataBits witBits
        (BodyPreAt c) (NextAt c) (ttCoeffStepTime bp.m) := by
    intro c hc
    have hcmLt : c * bp.m + bp.m ≤ tp.coeffBits := by
      have h1 : (c + 1) * bp.m ≤ len * bp.m := Nat.mul_le_mul_right _ hc
      dsimp only [len] at h1; rw [Nat.succ_mul] at h1; omega
    have hcmW : c * bp.m < 2 ^ cfg.W := by omega
    have htcmW : tBase + c * bp.m + bp.m < 2 ^ cfg.W := by omega
    have hc1 : MiniStateOk lib readC cfg dataBits witBits (BodyPreAt c) (Step1At c)
        ((2 + 6 * 2 + (28 + (bp.m + 1) * 65)) + 50) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib)
        (c' := (2 + 6 * 2 + (28 + (bp.m + 1) * 65)) + 50) (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
        (P := BodyPreAt c) (Q := Step1At c) (Δ := ΔBase + c * ttCoeffStepMem bp.m + 28)
        (i := 22) (argEs := aFE)
        (PreMem := fun _ args => ∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ cfg.W ∧ off + m < 2 ^ cfg.W)
        (PostMem := fun _ args _ res => ∃ m off, args = [m, off] ∧
          res = [readFieldElem m wfClip off])
        (MemExtra := fun args => 5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100))
        (TimeCost := fun args => 2 + 6 * 2 + (28 + (args.getD 0 0 + 1) * 65))
        (maxExtra := 5 + 4 + 14 * 2 + (bp.m * 120 + 100))
        (maxTime := 2 + 6 * 2 + (28 + (bp.m + 1) * 65)) (envOf := readEnv fp 24) hReadFE
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, hres⟩ => by rw [hres]; rfl)
        (fun s ⟨l22, hcl, hfrA, hm, hf⟩ => by
          have hv9 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0 9 = bp.m := rfl
          have hv10 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0 10 = tBase := rfl
          have hv17 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0 17 = c := rfl
          have has : argsSafe cfg witBits s.mem (readEnv fp 24 s) aFE := by
            rw [miniFrameOk_readEnv_eq hf.1]
            exact ⟨trivial, ⟨by simp [isMiniBinOp], trivial,
              ⟨by simp [isMiniBinOp], trivial, trivial,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hv17, hv9]
                   exact hcmW⟩,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hv10, hv17, hv9]
                 omega⟩, trivial⟩
          rw [miniFrameOk_readEnv_eq hf.1] at has ⊢
          have hevA : evalArgs cfg witBits s.mem
              (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0) aFE =
              [bp.m, tBase + c * bp.m] := rfl
          have hmA : argsMemCost aFE ≤ 40 := by decide
          have hstep : c * ttCoeffStepMem bp.m + 28 +
              (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 60 ≤
              (tp.degBound + 1) * ttCoeffStepMem bp.m := by
            have h1 : (c + 1) * ttCoeffStepMem bp.m ≤
                (tp.degBound + 1) * ttCoeffStepMem bp.m :=
              Nat.mul_le_mul_right _ hc
            have hmul1 : (c + 1) * ttCoeffStepMem bp.m =
                c * ttCoeffStepMem bp.m + ttCoeffStepMem bp.m := Nat.succ_mul _ _
            have hcs : 28 + (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 60 ≤
                ttCoeffStepMem bp.m := by dsimp only [ttCoeffStepMem]; omega
            omega
          have hbd := hBud s (ΔBase + c * ttCoeffStepMem bp.m + 28) hf.2.2 (by omega)
          refine ⟨hf, has, ⟨bp.m, tBase + c * bp.m, rfl, hmPowW, htcmW⟩, le_rfl, le_rfl, ?_⟩
          rw [hevA]
          dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some]
          omega)
        (fun s s' rv ⟨l22, hcl, hfrA, hm, hf⟩ hf' hfr' hpost => by
          rcases hpost with ⟨m', off', ha, hres⟩
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          dsimp only [aFE, evalArgs, List.map, ttEnv] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl⟩; cases hres
          rw [ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
          have hfrA' := memFrame_alloc_fp_step hfrA hfr'
          have hm' : ∀ j, j < c →
              s'.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m) := by
            intro j hj
            have hlt : cPtr + j < s.mem.length := by omega
            have hnotFp : ¬ (fp ≤ cPtr + j ∧ cPtr + j < fp + 24) := by omega
            have hneM : cPtr + j ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            rw [List.getD_eq_getElem?_getD, hfr'.2 _ hlt hnotFp hneM,
              ← List.getD_eq_getElem?_getD, hm j hj]
          have hmA : argsMemCost aFE ≤ 40 := by decide
          exact ⟨le_trans hcl hfr'.1, hfrA', hm', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩)))
        hext
      have : argsTimeCost aFE ≤ 36 := (by decide); omega
    let addrC : MiniExpr 24 := .bin .add (.var 13) (.var 17)
    let valC : MiniExpr 24 := .var 22
    have hc2 : MiniStateOk lib storeC cfg dataBits witBits (Step1At c) (Step2At c) 25 :=
      miniStateOk_mono (c' := 25) (fun _ h => h) (fun _ h => h)
        (by have : addrC.timeCost ≤ 15 := (by decide); have : valC.timeCost ≤ 8 := (by decide)
            omega)
        (miniStateOk_store (addrE := addrC) (valE := valC) (envOf := readEnv fp 24)
          (fun s ⟨hcl, hfrA, hm, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hc' : c < tp.degBound + 1 := hc
            dsimp only [len] at hcl
            have hccW : cPtr + c < 2 ^ cfg.W := by omega
            have hneM : cPtr + c ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            have hmA : addrC.memCost ≤ 20 := by decide
            have hmV : valC.memCost ≤ 12 := by decide
            have hbdOff : (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 90 ≤ ttCoeffStepMem bp.m := by
              dsimp only [ttCoeffStepMem]; omega
            have hstep : c * ttCoeffStepMem bp.m +
                (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 90 ≤
                (tp.degBound + 1) * ttCoeffStepMem bp.m := by
              have := tt_coeff_step_bd c tp.degBound bp.m _ hc hbdOff; omega
            have hbd := hBud s (ΔBase + c * ttCoeffStepMem bp.m +
              (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 90) hf.2.2 (by omega)
            have hevA1 : addrC.eval cfg witBits s.mem (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff
                reply memCap timeCap bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0
                (readFieldElem bp.m wfClip (tBase + c * bp.m)) 0) = cPtr + c := rfl
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, ttEnv]; exact hccW⟩,
              trivial, by omega, hMut _ (by omega) (by omega),
              by rw [hevA1]; omega, by rw [hevA1]; omega, by rw [hevA1]; omega⟩)
          (fun s s' ⟨hcl, hfrA, hm, hf⟩ hf' hml' hpres hset => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hset
            let env1 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0
              (readFieldElem bp.m wfClip (tBase + c * bp.m)) 0
            have hevA : addrC.eval cfg witBits s.mem env1 = cPtr + c := rfl
            have hevV : valC.eval cfg witBits s.mem env1 =
                readFieldElem bp.m wfClip (tBase + c * bp.m) := rfl
            rw [hevA] at hpres hset; rw [hevV] at hset
            have hfrStore : MemFrame cfg.M (fun x => x = cPtr + c) s s' :=
              memFrame_of_store
                (by have := hf.1.2.2.1; omega)
                (by have := hf.1.2.1; have := hf.1.2.2.1; have := cfg.minAddr_ge
                    unfold MiniCfg.minAddr at *; omega)
                hpres hset
            have hfrA' : MemFrame cfg.M
                (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s' :=
              memFrame_alloc_sub_step hfrA
                (fun x (hx : x = cPtr + c) => by
                  subst hx; dsimp only [len]; exact ⟨by omega, by omega⟩)
                hfrStore
            have hc' : c < tp.degBound + 1 := hc
            dsimp only [len] at hcl
            have hm' : ∀ j, j < c + 1 →
                s'.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m) := by
              intro j hj
              by_cases hjc : j = c
              · subst hjc; rw [List.getD_eq_getElem?_getD, hset]; rfl
              · have hlt : cPtr + j < s.mem.length := by omega
                have hneM : cPtr + j ≠ cfg.M := by
                  have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                rw [List.getD_eq_getElem?_getD, hpres _ hlt (by omega) hneM,
                  ← List.getD_eq_getElem?_getD, hm j (by omega)]
            have hmA : addrC.memCost ≤ 20 := by decide
            have hmV : valC.memCost ≤ 12 := by decide
            exact ⟨le_trans (by dsimp only [len]; omega : len + cPtr ≤ sAlloc.mem.length) hfrA'.1,
              hfrA', hm', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
    let incE : MiniExpr 24 := .bin .add (.var 17) (.const 1)
    have hc3 : MiniStateOk lib incC cfg dataBits witBits (Step2At c) (NextAt c) 18 :=
      miniStateOk_mono (c' := 18) (fun _ h => h) (fun _ h => h)
        (by have : incE.timeCost ≤ 12 := (by decide); omega)
        (miniStateOk_setVar (i := 17) (e := incE) (envOf := readEnv fp 24)
          (fun s ⟨hcl, hfrA, hm, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmI : incE.memCost ≤ 14 := by decide
            have hc' : c < tp.degBound + 1 := hc
            have hc1W : c + 1 < 2 ^ cfg.W := by omega
            have hbdOff : (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 140 ≤ ttCoeffStepMem bp.m := by
              dsimp only [ttCoeffStepMem]; omega
            have hstep : c * ttCoeffStepMem bp.m +
                (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 140 ≤
                (tp.degBound + 1) * ttCoeffStepMem bp.m := by
              have := tt_coeff_step_bd c tp.degBound bp.m _ hc hbdOff; omega
            have hbd := hBud s (ΔBase + c * ttCoeffStepMem bp.m +
              (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 140) hf.2.2 (by omega)
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval, ttEnv]; exact hc1W⟩,
              by omega⟩)
          (fun s s' ⟨hcl, hfrA, hm, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1, ttEnv_upd.2.2.2.2.2.2.2.2.2.1] at hf'
            have hfrA' : MemFrame cfg.M
                (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s' :=
              memFrame_alloc_fp_step hfrA hfr'
            have hc' : c < tp.degBound + 1 := hc
            dsimp only [len] at hcl
            have hm' : ∀ j, j < c + 1 →
                s'.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m) := by
              intro j hj
              have hlt : cPtr + j < s.mem.length := by omega
              have hnotFp : ¬ (fp ≤ cPtr + j ∧ cPtr + j < fp + 24) := by omega
              have hneM : cPtr + j ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hfr'.2 _ hlt hnotFp hneM,
                ← List.getD_eq_getElem?_getD, hm j hj]
            have hmI : incE.memCost ≤ 14 := by decide
            have hbdOff : (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 140 + incE.memCost + 10 ≤
                ttCoeffStepMem bp.m := by
              dsimp only [ttCoeffStepMem]; omega
            have hstep : c * ttCoeffStepMem bp.m +
                ((5 + 4 + 14 * 2 + (bp.m * 120 + 100)) + 140 + incE.memCost + 10) ≤
                (c + 1) * ttCoeffStepMem bp.m :=
              tt_coeff_step_succ c bp.m _ hbdOff
            exact ⟨le_trans hcl hfr'.1, hfrA', hm', hf'.1, hf'.2.1,
              le_trans hf'.2.2 (Nat.add_le_add_left
                (add5_le_assoc ΔBase (c * ttCoeffStepMem bp.m)
                  (5 + 4 + 14 * 2 + (bp.m * 120 + 100)) 140 incE.memCost 10 _ hstep)
                s0.mem.length)⟩))
    let hAll : MiniStateOk lib (seqMini readC (seqMini storeC incC)) cfg dataBits witBits
        (BodyPreAt c) (NextAt c) (ttCoeffStepTime bp.m) :=
      miniStateOk_mono (c' := ttCoeffStepTime bp.m) (fun _ h => h) (fun _ h => h)
        (by dsimp only [ttCoeffStepTime]; omega) (miniStateOk_seq hc1 (miniStateOk_seq hc2 hc3))
    exact fun {_} hext => hAll hext
  let condC : MiniExpr 24 := .bin .lt (.var 17) lenE
  let hW : MiniExecBlockOk lib
      (whileMini (condC.compile 0) (seqMini readC (seqMini storeC incC)))
      cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condC.timeCost + ttCoeffStepTime bp.m + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 24) condC
      (ttCoeffStepTime bp.m) vs cs
      (fun s ⟨c, l22, hc, hcl, hfrA, hmC, hf⟩ => by
        have ⟨hs1, hev1⟩ := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 1) (by decide)
        have hcs : condC.safe cfg witBits s.mem (readEnv fp 24 s) := by
          rw [miniFrameOk_readEnv_eq hf.1]
          exact ⟨by simp [isMiniBinOp], trivial, ⟨by simp [isMiniBinOp], hs1, h1W,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hev1]; exact hdbW⟩,
            trivial⟩
        rw [miniFrameOk_readEnv_eq hf.1] at hcs ⊢
        have hmc : condC.memCost ≤ 28 := by decide
        have h1 : c * ttCoeffStepMem bp.m ≤ (tp.degBound + 1) * ttCoeffStepMem bp.m :=
          Nat.mul_le_mul_right _ hc
        have hbd := hBud s (ΔBase + c * ttCoeffStepMem bp.m) hf.2.2 (by omega)
        exact ⟨hf.1, hcs, by omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW
          ⟨c, hc, l22, hcl, hfrA, hmC, hf⟩ hcontW => by
        have hvar0 : Var msW = len - c := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter c hc hextW hcW hrelW hlenW hpcW ⟨l22, hcl, hfrA, hmC, hf⟩
          fun s1 hpc1 ⟨hcl', hfrA', hm', hf1⟩ => by
            have hvar1 : Var s1 = len - (c + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            exact hcontW s1 hpc1 ⟨⟨c + 1, _, hc, hcl', hfrA', hm', hf1⟩,
              by rw [hvar1, hvar0]; omega⟩)
      (fun s s1 ⟨c, l22, hc, hcl, hfrA, hmC, hf⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hev1 := (ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 1) (by decide)).2
        have h17 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0 17 = c := rfl
        have hEvC : condC.eval cfg witBits s.mem
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0) =
            if c < len then 1 else 0 := by
          simp only [condC, lenE, MiniExpr.eval, miniBinEval, h17, hev1]; rfl
        have hge : len ≤ c := by
          rw [hEvC] at hcz
          by_contra hn
          exact absurd ((if_pos (by omega : c < len)).symm.trans hcz) (by decide)
        have heq : c = len := by omega
        subst c
        have hfrA' : MemFrame cfg.M
            (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s1 :=
          ⟨le_trans hfrA.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrA.1) (fun f => f) hne, hfrA.2 a ha hnot hne]⟩
        have hm' : ∀ j, j < len → cPtr + j < s1.mem.length ∧ cPtr + j ≠ cfg.M ∧
            s1.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m) := by
          intro j hj
          have hlt : cPtr + j < s.mem.length := by omega
          have hneM : cPtr + j ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          refine ⟨lt_of_lt_of_le hlt hfr.1, hneM, ?_⟩
          rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt (fun f => f) hneM,
            ← List.getD_eq_getElem?_getD, hmC j hj]
        have hmc : condC.memCost ≤ 28 := by decide
        have hstep : len * ttCoeffStepMem bp.m + condC.memCost ≤
            (tp.degBound + 2) * ttCoeffStepMem bp.m := by
          have hmul : (tp.degBound + 2) * ttCoeffStepMem bp.m =
              (tp.degBound + 1) * ttCoeffStepMem bp.m + ttCoeffStepMem bp.m := Nat.succ_mul _ _
          have h28 : 28 ≤ ttCoeffStepMem bp.m := by dsimp only [ttCoeffStepMem]; omega
          dsimp only [len]; omega
        exact ⟨l22, le_trans (by omega) hfr.1, hfrA', hm', hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
      (fun s s1 ⟨c, l22, hc, hcl, hfrA, hmC, hf⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hev1 := (ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 1) (by decide)).2
        have h17 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0 17 = c := rfl
        have hEvC : condC.eval cfg witBits s.mem
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 c 0 0 0 0 l22 0) =
            if c < len then 1 else 0 := by
          simp only [condC, lenE, MiniExpr.eval, miniBinEval, h17, hev1]; rfl
        have hlt : c < len := by
          rw [hEvC] at hcnz
          by_contra hn; exact hcnz (if_neg hn)
        have hfrA' : MemFrame cfg.M
            (fun x => (cPtr ≤ x ∧ x < cPtr + len) ∨ (fp ≤ x ∧ x < fp + 24)) sAlloc s1 :=
          ⟨le_trans hfrA.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrA.1) (fun f => f) hne, hfrA.2 a ha hnot hne]⟩
        have hm' : ∀ j, j < c →
            s1.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m) := by
          intro j hj
          have hltS : cPtr + j < s.mem.length := by omega
          have hneM : cPtr + j ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          rw [List.getD_eq_getElem?_getD, hfr.2 _ hltS (fun f => f) hneM,
            ← List.getD_eq_getElem?_getD, hmC j hj]
        have hmc : condC.memCost ≤ 28 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨c, hlt, l22, le_trans hcl hfr.1, hfrA', hm', hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨c, _, hc, _, _, _, hf⟩ => by
        have hstep : c * ttCoeffStepMem bp.m ≤ (tp.degBound + 1) * ttCoeffStepMem bp.m :=
          Nat.mul_le_mul_right _ (by dsimp only [len] at hc; omega)
        have hbd := hBud s' (ΔBase + c * ttCoeffStepMem bp.m) hf.2.2 (by omega)
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p ⟨c, hc, l22, hcl, hfrA, hm, hf⟩ =>
        ⟨c, hc, l22, hcl, hfrA, hm, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨c, l22, hc, hcl, hfrA, hm, hf⟩ =>
        ⟨c, l22, hc, hcl, hfrA, hm, frameInv_with_pc p hf⟩)
      (fun _ p ⟨l22, hcl, hfrA, hm, hf⟩ => ⟨l22, hcl, hfrA, hm, frameInv_with_pc p hf⟩)
      (fun s ⟨c, hc, _, _, _, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hc)
  have hPre : ∀ s, (cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
      MemFrame cfg.M
        (fun x => (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)) ∨ (fp ≤ x ∧ x < fp + 24))
        sAlloc s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 0 0 0 0 0 0 0)
        vs cs ΔBase s) → Inv s := fun s ⟨hcl, hfrA, hf⟩ =>
    ⟨0, 0, Nat.zero_le _, by dsimp only [len]; omega, hfrA,
      fun _ hj => absurd hj (Nat.not_lt_zero _), by simpa using hf⟩
  have hCostMono : ∀ s, (cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
      MemFrame cfg.M
        (fun x => (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)) ∨ (fp ≤ x ∧ x < fp + 24))
        sAlloc s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 0 0 0 0 0 0 0)
        vs cs ΔBase s) →
      (Var s + 1) * (condC.timeCost + ttCoeffStepTime bp.m + 2) ≤
        (tp.degBound + 2) * (ttCoeffStepTime bp.m + 20) := fun s ⟨_, _, hf⟩ => by
    have hvar : Var s = len := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
    have hct : condC.timeCost ≤ 18 := by decide
    dsimp only [len] at hvar
    rw [hvar]; exact Nat.mul_le_mul_left _ (by omega)
  intro _ hext
  exact miniBlockOkFor_mono (_dataBits := dataBits) (_witBits := witBits)
    (Pre := Inv) (Post := fun _ s' => PostLoop s')
    hPre (fun _ _ _ h => h) hCostMono (hW hext)

private theorem ttFillVecsLoop_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 sAlloc : MiniState}
    {vs cs : List ℕ} {cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap : ℕ}
    {tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv l19Init l22Init l23Init ΔBase : ℕ}
    {bp : BStarParams} {tp : T3Params} {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (readBEOff gfMulOff : ℕ)
    (hReadBE : MiniSubSpec readBEDataSliceCode lib readBEOff cfg dataBits witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hbp : bp.Valid cfg) (htv : tp.Valid cfg bp)
    (hm : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt)
    (horigFp : orig.mem.length ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hMut1 : ∀ x, v1Ptr ≤ x → x < v1Ptr + tp.b → Mut x)
    (hMut2 : ∀ x, v2Ptr ≤ x → x < v2Ptr + tp.b → Mut x)
    (hFpV1 : fp + 24 ≤ v1Ptr) (hV12 : v1Ptr + tp.b ≤ v2Ptr)
    (hV2Len : v2Ptr + tp.b ≤ sAlloc.mem.length)
    (hFp : cfg.minAddr ≤ fp)
    (hv1W : v1Ptr + tp.b < 2 ^ cfg.W) (hv2W : v2Ptr + tp.b < 2 ^ cfg.W)
    (haLt : aVal < 2 ^ bp.m) (haSqLt : aSqInv < 2 ^ bp.m)
    (htD : tDataOff + tp.trialBits ≤ cfg.M)
    (hv1Alloc : s0.mem.length ≤ v1Ptr)
    (hBud : ∀ (s : MiniState) (Δ : ℕ), s.mem.length ≤ s0.mem.length + Δ →
      Δ ≤ ΔBase + tp.b * ttVecStepMem bp.m →
      s.mem.length + (bp.m * 370 + 425) + 120 ≤ cfg.maxMem) :
    let zFn : ℕ → ℕ := fun idx => readBigEndian bp.m dataBits (tDataOff + bp.m + idx * bp.m)
    let v1Fn : ℕ → ℕ := fun idx =>
      readBigEndian bp.m dataBits (tDataOff + (tp.b + 1) * bp.m + idx * bp.m)
    let v2Fn : ℕ → ℕ := fun idx =>
      gfMul bp.irred bp.m ((zFn idx ^^^ xPt idx) ^^^ gfMul bp.irred bp.m aVal (v1Fn idx)) aSqInv
    let zOffE : MiniExpr 24 :=
      .bin .add (.bin .add (.var 11) (.var 9)) (.bin .mul (.var 17) (.var 9))
    let callZ := seqMini
      (compileArgs 0 ([.var 9, zOffE, .const 0, .dataLen] : List (MiniExpr 24)))
      (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 18))
    let v1OffE : MiniExpr 24 :=
      .bin .add (.bin .add (.var 11) (.bin .mul (.bin .add (ttLoadT3 0) (.const 1)) (.var 9)))
        (.bin .mul (.var 17) (.var 9))
    let callV1 := seqMini
      (compileArgs 0 ([.var 9, v1OffE, .const 0, .dataLen] : List (MiniExpr 24)))
      (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 22))
    let storeV1 := seqMini ((MiniExpr.bin .add (.var 14) (.var 17) : MiniExpr 24).compile 0)
      (seqMini ((MiniExpr.var 22 : MiniExpr 24).compile 1) [⟨.store, 0⟩])
    let callAV1 := seqMini
      (compileArgs 0 ([.var 8, .var 9, .var 12, .var 22] : List (MiniExpr 24)))
      (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 23))
    let diffE : MiniExpr 24 :=
      .bin .bxor (.bin .bxor (.var 18) (.load (.bin .add (.var 2) (.var 17)))) (.var 23)
    let callV2 := seqMini
      (compileArgs 0 ([.var 8, .var 9, diffE, .var 16] : List (MiniExpr 24)))
      (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 22))
    let storeV2 := seqMini ((MiniExpr.bin .add (.var 15) (.var 17) : MiniExpr 24).compile 0)
      (seqMini ((MiniExpr.var 22 : MiniExpr 24).compile 1) [⟨.store, 0⟩])
    let incIdx := seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
      (setLocalProg 0 17)
    let loopV := whileMini ((MiniExpr.bin .lt (.var 17) (ttLoadT3 0) : MiniExpr 24).compile 0)
      (seqMini callZ (seqMini callV1 (seqMini storeV1 (seqMini callAV1
        (seqMini callV2 (seqMini storeV2 incIdx))))))
    MiniStateOk lib loopV cfg dataBits witBits
      (fun s => v2Ptr + tp.b ≤ s.mem.length ∧
        MemFrame cfg.M
          (fun x => (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b) ∨
            (fp ≤ x ∧ x < fp + 24))
          sAlloc s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 0 l19Init
            0 0 l22Init l23Init)
          vs cs ΔBase s)
      (fun s => ∃ l18 l22 l23, v2Ptr + tp.b ≤ s.mem.length ∧
        MemFrame cfg.M
          (fun x => (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b) ∨
            (fp ≤ x ∧ x < fp + 24))
          sAlloc s ∧
        (∀ idx, idx < tp.b →
          v1Ptr + idx < s.mem.length ∧ v1Ptr + idx ≠ cfg.M ∧
            s.mem.getD (v1Ptr + idx) 0 = v1Fn idx ∧ v1Fn idx < 2 ^ bp.m ∧
          v2Ptr + idx < s.mem.length ∧ v2Ptr + idx ≠ cfg.M ∧
            s.mem.getD (v2Ptr + idx) 0 = v2Fn idx ∧ v2Fn idx < 2 ^ bp.m) ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.b l18 l19Init
            0 0 l22 l23)
          vs cs (ΔBase + (tp.b + 1) * ttVecStepMem bp.m) s)
      ((tp.b + 1) * (ttVecStepTime bp.m + 20)) := by
  intro zFn v1Fn v2Fn zOffE callZ v1OffE callV1 storeV1 callAV1 diffE callV2 storeV2 incIdx loopV
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hbW : tp.b < 2 ^ cfg.W := by have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hmPowW : 2 ^ bp.m < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htbEq : tp.trialBits = (2 * tp.b + 2) * bp.m := htv.2.2.2.2.2.1
  let MutSub : ℕ → Prop := fun x =>
    (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b) ∨ (fp ≤ x ∧ x < fp + 24)
  let Inv : MiniState → Prop := fun s =>
    ∃ idx l18 l22 l23, idx ≤ tp.b ∧ v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
      (∀ j, j < idx → s.mem.getD (v1Ptr + j) 0 = v1Fn j ∧
        s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx l18 l19Init 0 0 l22 l23)
        vs cs (ΔBase + idx * ttVecStepMem bp.m) s
  let BodyPreAt : ℕ → MiniState → Prop := fun idx s =>
    ∃ l18 l22 l23, v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
      (∀ j, j < idx → s.mem.getD (v1Ptr + j) 0 = v1Fn j ∧
        s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx l18 l19Init 0 0 l22 l23)
        vs cs (ΔBase + idx * ttVecStepMem bp.m + 24) s
  let BodyPre : MiniState → Prop := fun s => ∃ idx, idx < tp.b ∧ BodyPreAt idx s
  let PostLoop : MiniState → Prop := fun s =>
    ∃ l18 l22 l23, v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
      (∀ idx, idx < tp.b → v1Ptr + idx < s.mem.length ∧ v1Ptr + idx ≠ cfg.M ∧
        s.mem.getD (v1Ptr + idx) 0 = v1Fn idx ∧ v1Fn idx < 2 ^ bp.m ∧
        v2Ptr + idx < s.mem.length ∧ v2Ptr + idx ≠ cfg.M ∧
        s.mem.getD (v2Ptr + idx) 0 = v2Fn idx ∧ v2Fn idx < 2 ^ bp.m) ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.b l18 l19Init 0 0 l22 l23)
        vs cs (ΔBase + (tp.b + 1) * ttVecStepMem bp.m) s
  let Var : MiniState → ℕ := fun s => tp.b - readEnv fp 24 s 17
  let beMem := 6 + 4 + 14 * 4 + (bp.m * 140 + 160)
  let beTime := 2 + 6 * 4 + (20 + (bp.m + 1) * 80)
  let gmMem := 5 + 4 + 14 * 4 + (bp.m * 370 + 360)
  let gmTime := 2 + 6 * 4 + (bp.m * 198 + 262)
  have hIter : ∀ idx, idx < tp.b →
      MiniStateOk lib (seqMini callZ (seqMini callV1 (seqMini storeV1 (seqMini callAV1
        (seqMini callV2 (seqMini storeV2 incIdx)))))) cfg dataBits witBits
        (BodyPreAt idx)
        (fun s => ∃ l18 l22 l23, v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
          (∀ j, j < idx + 1 → s.mem.getD (v1Ptr + j) 0 = v1Fn j ∧
            s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv (idx + 1) l18 l19Init
              0 0 l22 l23)
            vs cs (ΔBase + (idx + 1) * ttVecStepMem bp.m) s)
        (ttVecStepTime bp.m) := by
    intro idx hidx
    have hzOffM : tDataOff + bp.m + idx * bp.m + bp.m ≤ cfg.M := by
      have h1 : (idx + 2) * bp.m ≤ (tp.b + 1) * bp.m := Nat.mul_le_mul_right _ (by omega)
      have h2 : (tp.b + 1) * bp.m ≤ tp.trialBits := by
        rw [htbEq]; exact Nat.mul_le_mul_right _ (by omega)
      have h3 : (idx + 2) * bp.m = bp.m + idx * bp.m + bp.m := by ring
      omega
    have hv1OffM : tDataOff + (tp.b + 1) * bp.m + idx * bp.m + bp.m ≤ cfg.M := by
      have h1 : (tp.b + 1 + idx + 1) * bp.m ≤ (2 * tp.b + 2) * bp.m :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (tp.b + 1 + idx + 1) * bp.m = (tp.b + 1) * bp.m + idx * bp.m + bp.m := by ring
      omega
    have hzOffW : tDataOff + bp.m + idx * bp.m + bp.m < 2 ^ cfg.W :=
      lt_of_le_of_lt hzOffM cfg.hMW
    have hv1OffW : tDataOff + (tp.b + 1) * bp.m + idx * bp.m + bp.m < 2 ^ cfg.W :=
      lt_of_le_of_lt hv1OffM cfg.hMW
    have hzEq : readBigEndian bp.m (fun i => if i < cfg.M then dataBits (0 + i) else false)
        (tDataOff + bp.m + idx * bp.m) = zFn idx :=
      t3_readBigEndian_congr bp.m fun i hi => by simp only [Nat.zero_add]; rw [if_pos (by omega)]
    have hv1Eq : readBigEndian bp.m (fun i => if i < cfg.M then dataBits (0 + i) else false)
        (tDataOff + (tp.b + 1) * bp.m + idx * bp.m) = v1Fn idx :=
      t3_readBigEndian_congr bp.m fun i hi => by simp only [Nat.zero_add]; rw [if_pos (by omega)]
    have hV1Lt : v1Fn idx < 2 ^ bp.m := readBigEndian_lt_two_pow _ _ _
    have hV2Lt : v2Fn idx < 2 ^ bp.m := gfMul_lt hir0 hir1
    let S1 : MiniState → Prop := fun s =>
      ∃ l22 l23, v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
        (∀ j, j < idx → s.mem.getD (v1Ptr + j) 0 = v1Fn j ∧
          s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 l22 l23)
          vs cs (ΔBase + idx * ttVecStepMem bp.m + beMem + 100) s
    let S2 : MiniState → Prop := fun s =>
      ∃ l23, v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
        (∀ j, j < idx → s.mem.getD (v1Ptr + j) 0 = v1Fn j ∧
          s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 (v1Fn idx) l23)
          vs cs (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 200) s
    let S3 : MiniState → Prop := fun s =>
      ∃ l23, v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
        (∀ j, j < idx + 1 → s.mem.getD (v1Ptr + j) 0 = v1Fn j) ∧
        (∀ j, j < idx → s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 (v1Fn idx) l23)
          vs cs (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 228) s
    let av1 := gfMul bp.irred bp.m aVal (v1Fn idx)
    let S4 : MiniState → Prop := fun s =>
      v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
        (∀ j, j < idx + 1 → s.mem.getD (v1Ptr + j) 0 = v1Fn j) ∧
        (∀ j, j < idx → s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 (v1Fn idx) av1)
          vs cs (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + gmMem + 276) s
    let S5 : MiniState → Prop := fun s =>
      v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
        (∀ j, j < idx + 1 → s.mem.getD (v1Ptr + j) 0 = v1Fn j) ∧
        (∀ j, j < idx → s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 (v2Fn idx) av1)
          vs cs (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 2 * gmMem + 352) s
    let S6 : MiniState → Prop := fun s =>
      v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
        (∀ j, j < idx + 1 → s.mem.getD (v1Ptr + j) 0 = v1Fn j ∧
          s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 (v2Fn idx) av1)
          vs cs (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 2 * gmMem + 390) s
    have hMemPres : ∀ {s s' : MiniState} {n : ℕ} {f : ℕ → ℕ} {p : ℕ},
        v2Ptr + tp.b ≤ s.mem.length → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' →
        p + n ≤ s.mem.length → fp + 24 ≤ p → (∀ j, j < n → p + j ≠ cfg.M) →
        (∀ j, j < n → s.mem.getD (p + j) 0 = f j) →
        (∀ j, j < n → s'.mem.getD (p + j) 0 = f j) := by
      intro s s' n f p hlen hfr hp hfpP hne hm j hj
      have hlt : p + j < s.mem.length := by omega
      have hnot : ¬ (fp ≤ p + j ∧ p + j < fp + 24) := by omega
      rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt hnot (hne j hj),
        ← List.getD_eq_getElem?_getD, hm j hj]
    let aZ : List (MiniExpr 24) := [.var 9, zOffE, .const 0, .dataLen]
    have h1 : MiniStateOk lib callZ cfg dataBits witBits (BodyPreAt idx) S1 (beTime + 35) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib) (c' := beTime + 35) (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
        (P := BodyPreAt idx) (Q := S1) (Δ := ΔBase + idx * ttVecStepMem bp.m + 24)
        (i := 18) (argEs := aZ)
        (PreMem := fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
          2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
          off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
        (PostMem := fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
          res = [readBigEndian len
            (fun i => if i < limit then dataBits (base + i) else false) off])
        (MemExtra := fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
        (TimeCost := fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80))
        (maxExtra := beMem) (maxTime := beTime) (envOf := readEnv fp 24) hReadBE
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
        (fun s ⟨l18, l22, l23, hvl, hfrA, hmS, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          let env0 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx l18 l19Init 0 0 l22 l23
          have hv9 : env0 9 = bp.m := rfl
          have hv11 : env0 11 = tDataOff := rfl
          have hv17 : env0 17 = idx := rfl
          have hsZ : zOffE.safe cfg witBits s.mem env0 :=
            ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial, trivial,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hv11, hv9]; omega⟩,
              ⟨by simp [isMiniBinOp], trivial, trivial,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hv17, hv9]; omega⟩,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [hv11, hv9, hv17]; omega⟩
          have has : argsSafe cfg witBits s.mem env0 aZ :=
            ⟨trivial, hsZ, Nat.two_pow_pos _, trivial, trivial⟩
          have hevA : evalArgs cfg witBits s.mem env0 aZ =
              [bp.m, tDataOff + bp.m + idx * bp.m, 0, cfg.M] := by
            dsimp only [aZ, zOffE, evalArgs, List.map, MiniExpr.eval, miniBinEval]
            rw [hv11, hv9, hv17]
          have hmA : argsMemCost aZ ≤ 64 := by decide
          have hbdOff : 24 + beMem + 100 ≤ ttVecStepMem bp.m := by
            dsimp only [ttVecStepMem, beMem, gmMem]; omega
          have hstep : idx * ttVecStepMem bp.m + (24 + beMem + 100) ≤ tp.b * ttVecStepMem bp.m :=
            tt_vec_step_bd idx tp.b bp.m _ hidx hbdOff
          have hbd := hBud s (ΔBase + idx * ttVecStepMem bp.m + 24) hf.2.2 (by omega)
          refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; exact ⟨bp.m, tDataOff + bp.m + idx * bp.m, 0, cfg.M, rfl, hmPowW,
              by omega, hzOffW, by omega⟩
          · rw [hevA]; exact le_rfl
          · rw [hevA]; exact le_rfl
          · rw [hevA]
            exact tt_vec_be_max s.mem.length (argsMemCost aZ) bp.m cfg.maxMem
              (by omega) hbd)
        (fun s s' rv ⟨l18, l22, l23, hvl, hfrA, hmS, hf⟩ hf' hfr' hpost => by
          rcases hpost with ⟨len', off', base', lim', ha, hres⟩
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          let env0 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx l18 l19Init 0 0 l22 l23
          have hv9 : env0 9 = bp.m := rfl
          have hv11 : env0 11 = tDataOff := rfl
          have hv17 : env0 17 = idx := rfl
          have hevA : evalArgs cfg witBits s.mem env0 aZ =
              [bp.m, tDataOff + bp.m + idx * bp.m, 0, cfg.M] := by
            dsimp only [aZ, zOffE, evalArgs, List.map, MiniExpr.eval, miniBinEval]
            rw [hv11, hv9, hv17]
          rw [hevA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl⟩; cases hres
          rw [hzEq, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.1] at hf'
          have hfrA' := memFrame_alloc_fp_step hfrA hfr'
          have hmA : argsMemCost aZ ≤ 64 := by decide
          refine ⟨l22, l23, le_trans hvl hfr'.1, hfrA', fun j hj => ⟨?_, ?_⟩, hf'.1, hf'.2.1,
            by have := hf'.2.2; omega⟩
          · rw [List.getD_eq_getElem?_getD, hfr'.2 (v1Ptr + j) (by omega)
                (by omega) (by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega),
              ← List.getD_eq_getElem?_getD, (hmS j hj).1]
          · rw [List.getD_eq_getElem?_getD, hfr'.2 (v2Ptr + j) (by omega)
                (by omega) (by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega),
              ← List.getD_eq_getElem?_getD, (hmS j hj).2]))) hext
      have : argsTimeCost aZ ≤ 26 := (by decide); dsimp only [beTime]; omega
    let aV1 : List (MiniExpr 24) := [.var 9, v1OffE, .const 0, .dataLen]
    have h2 : MiniStateOk lib callV1 cfg dataBits witBits S1 S2 (beTime + 45) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib) (c' := beTime + 45) (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
        (i := 22) (argEs := aV1)
        (PreMem := fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
          2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
          off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
        (PostMem := fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
          res = [readBigEndian len
            (fun i => if i < limit then dataBits (base + i) else false) off])
        (MemExtra := fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
        (TimeCost := fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80))
        (maxExtra := beMem) (maxTime := beTime) (envOf := readEnv fp 24) hReadBE
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
        (fun s ⟨l22, l23, hvl, hfrA, hmS, hf⟩ => by
          let env1 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 l22 l23
          have hT0 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 0) (by decide)
          have hs0L : (ttLoadT3 0).safe cfg witBits s.mem env1 := hT0.1
          have hev0 : (ttLoadT3 0).eval cfg witBits s.mem env1 = tp.b := hT0.2
          have hbmLt : (tp.b + 1) * bp.m < 2 ^ cfg.W := by
            have := Nat.mul_le_mul_right bp.m (by omega : tp.b + 1 ≤ 2 * tp.b + 2)
            rw [← htbEq] at this; exact lt_of_le_of_lt (by omega) cfg.hMW
          have hb1W : tp.b + 1 < 2 ^ cfg.W :=
            lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hbp.1) hbmLt
          have himW : idx * bp.m < 2 ^ cfg.W :=
            lt_of_le_of_lt (Nat.mul_le_mul_right bp.m (by omega : idx ≤ tp.b + 1)) hbmLt
          have hdv1W : tDataOff + (tp.b + 1) * bp.m < 2 ^ cfg.W := by omega
          have hev9 : env1 9 = bp.m := rfl
          have hev11 : env1 11 = tDataOff := rfl
          have hev17 : env1 17 = idx := rfl
          have hsV1 : v1OffE.safe cfg witBits s.mem env1 :=
            ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial,
              ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], hs0L, h1W,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   rw [hev0]; exact hb1W⟩,
                trivial, by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                            rw [hev0, hev9]; exact hbmLt⟩,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                 rw [hev11, hev0, hev9]; exact hdv1W⟩,
              ⟨by simp [isMiniBinOp], trivial, trivial,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   rw [hev17, hev9]; exact himW⟩,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                 rw [hev11, hev0, hev9, hev17]
                 exact lt_of_le_of_lt (Nat.le_add_right _ bp.m) hv1OffW⟩
          have has : argsSafe cfg witBits s.mem env1 aV1 :=
            ⟨trivial, hsV1, Nat.two_pow_pos _, trivial, trivial⟩
          have hevV1 : v1OffE.eval cfg witBits s.mem env1 =
              tDataOff + (tp.b + 1) * bp.m + idx * bp.m := by
            dsimp only [v1OffE, MiniExpr.eval, miniBinEval]; rw [hev11, hev0, hev9, hev17]
          have hevA : evalArgs cfg witBits s.mem env1 aV1 =
              [bp.m, tDataOff + (tp.b + 1) * bp.m + idx * bp.m, 0, cfg.M] := by
            dsimp only [aV1, evalArgs, List.map, MiniExpr.eval]; rw [hev9, hevV1]
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmA : argsMemCost aV1 ≤ 86 := by decide
          have hbdOff : beMem + 100 ≤ ttVecStepMem bp.m := by
            dsimp only [ttVecStepMem, beMem, gmMem]; omega
          have hstep : idx * ttVecStepMem bp.m + (beMem + 100) ≤ tp.b * ttVecStepMem bp.m :=
            tt_vec_step_bd idx tp.b bp.m _ hidx hbdOff
          have hbd := hBud s (ΔBase + idx * ttVecStepMem bp.m + beMem + 100) hf.2.2
            (by rw [Nat.add_assoc, Nat.add_assoc]
                exact Nat.add_le_add_left hstep ΔBase)
          refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; exact ⟨bp.m, _, 0, cfg.M, rfl, hmPowW, by omega, hv1OffW, by omega⟩
          · rw [hevA]; exact le_rfl
          · rw [hevA]; exact le_rfl
          · rw [hevA]
            exact tt_vec_be_max s.mem.length (argsMemCost aV1) bp.m cfg.maxMem hmA hbd)
        (fun s s' rv ⟨l22, l23, hvl, hfrA, hmS, hf⟩ hf' hfr' hpost => by
          rcases hpost with ⟨len', off', base', lim', ha, hres⟩
          let env1 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 l22 l23
          have hT0 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 0) (by decide)
          have hev0 : (ttLoadT3 0).eval cfg witBits s.mem env1 = tp.b := hT0.2
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          have hev9 : env1 9 = bp.m := rfl
          have hev11 : env1 11 = tDataOff := rfl
          have hev17 : env1 17 = idx := rfl
          have hevV1 : v1OffE.eval cfg witBits s.mem env1 =
              tDataOff + (tp.b + 1) * bp.m + idx * bp.m := by
            dsimp only [v1OffE, MiniExpr.eval, miniBinEval]; rw [hev11, hev0, hev9, hev17]
          have hevA : evalArgs cfg witBits s.mem env1 aV1 =
              [bp.m, tDataOff + (tp.b + 1) * bp.m + idx * bp.m, 0, cfg.M] := by
            dsimp only [aV1, evalArgs, List.map, MiniExpr.eval]; rw [hev9, hevV1]
          rw [hevA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl⟩; cases hres
          rw [hv1Eq, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
          have hfrA' := memFrame_alloc_fp_step hfrA hfr'
          have hmA : argsMemCost aV1 ≤ 86 := by decide
          refine ⟨l23, le_trans hvl hfr'.1, hfrA', fun j hj => ⟨?_, ?_⟩, hf'.1, hf'.2.1,
            tt_vec_be_post_lin hmA hf'.2.2⟩
          · exact hMemPres hvl hfr' (by omega) hFpV1
              (fun u hu => by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega)
              (fun j hj => (hmS j hj).1) j hj
          · exact hMemPres hvl hfr' (by omega) (by omega)
              (fun u hu => by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega)
              (fun j hj => (hmS j hj).2) j hj))) hext
      have : argsTimeCost aV1 ≤ 36 := by decide
      omega
    let addrV1 : MiniExpr 24 := .bin .add (.var 14) (.var 17)
    let valV1 : MiniExpr 24 := .var 22
    have h3 : MiniStateOk lib storeV1 cfg dataBits witBits S2 S3 20 :=
      miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
        (by have : addrV1.timeCost ≤ 10 := (by decide); have : valV1.timeCost ≤ 5 := (by decide)
            omega)
        (miniStateOk_store (addrE := addrV1) (valE := valV1) (envOf := readEnv fp 24)
          (fun s ⟨l23, hvl, hfrA, hmS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hevA : addrV1.eval cfg witBits s.mem (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff
                reply memCap timeCap bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx
                (zFn idx) l19Init 0 0 (v1Fn idx) l23) = v1Ptr + idx := rfl
            have hneM : v1Ptr + idx ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            have hmA : addrV1.memCost ≤ 18 := by decide
            have hmV : valV1.memCost ≤ 8 := by decide
            have hbdOff : 2 * beMem + 200 ≤ ttVecStepMem bp.m := by
              dsimp only [ttVecStepMem, beMem, gmMem]; omega
            have hstep : idx * ttVecStepMem bp.m + (2 * beMem + 200) ≤ tp.b * ttVecStepMem bp.m :=
              tt_vec_step_bd idx tp.b bp.m _ hidx hbdOff
            have hbd := hBud s (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 200) hf.2.2
              (by rw [Nat.add_assoc, Nat.add_assoc]
                  exact Nat.add_le_add_left hstep ΔBase)
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                 change v1Ptr + idx < 2 ^ cfg.W; omega⟩,
              trivial, by omega, hMut1 _ (by omega) (by omega),
              by rw [hevA]; omega, by rw [hevA]; omega, by rw [hevA]; omega⟩)
          (fun s s' ⟨l23, hvl, hfrA, hmS, hf⟩ hf' hml' hpres hset => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hset
            let env2 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx)
              l19Init 0 0 (v1Fn idx) l23
            have hevA : addrV1.eval cfg witBits s.mem env2 = v1Ptr + idx := rfl
            have hevV : valV1.eval cfg witBits s.mem env2 = v1Fn idx := rfl
            rw [hevA] at hpres hset; rw [hevV] at hset
            have hfrStore : MemFrame cfg.M (fun x => x = v1Ptr + idx) s s' :=
              memFrame_of_store
                (by have := hf.1.2.2.1; omega)
                (by have := hf.1.2.1; have := hf.1.2.2.1; have := cfg.minAddr_ge
                    unfold MiniCfg.minAddr at *; omega)
                hpres hset
            have hfrA' : MemFrame cfg.M MutSub sAlloc s' :=
              memFrame_alloc_sub_step hfrA (fun x (hx : x = v1Ptr + idx) =>
                Or.inl (by subst hx; exact ⟨by omega, by omega⟩)) hfrStore
            have hm1' : ∀ j, j < idx + 1 → s'.mem.getD (v1Ptr + j) 0 = v1Fn j := by
              intro j hj
              by_cases hji : j = idx
              · subst hji; rw [List.getD_eq_getElem?_getD, hset]; rfl
              · have hlt : v1Ptr + j < s.mem.length := by omega
                have hneM : v1Ptr + j ≠ cfg.M := by
                  have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                rw [List.getD_eq_getElem?_getD, hpres _ hlt (by omega) hneM,
                  ← List.getD_eq_getElem?_getD, (hmS j (by omega)).1]
            have hm2' : ∀ j, j < idx → s'.mem.getD (v2Ptr + j) 0 = v2Fn j := by
              intro j hj
              have hlt : v2Ptr + j < s.mem.length := by omega
              have hneM : v2Ptr + j ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hpres _ hlt (by omega) hneM,
                ← List.getD_eq_getElem?_getD, (hmS j hj).2]
            have hmA : addrV1.memCost ≤ 18 := by decide
            have hmV : valV1.memCost ≤ 8 := by decide
            exact ⟨l23, le_trans hV2Len hfrA'.1, hfrA', hm1', hm2', hf'.1, hf'.2.1,
              by have := hf'.2.2; omega⟩))
    let aAV1 : List (MiniExpr 24) := [.var 8, .var 9, .var 12, .var 22]
    have h4 : MiniStateOk lib callAV1 cfg dataBits witBits S3 S4 (gmTime + 25) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib) (c' := gmTime + 25) (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
        (i := 23) (argEs := aAV1)
        (PreMem := fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
          irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
        (PostMem := fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧
          res = [gfMul irred m a b])
        (MemExtra := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
        (TimeCost := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
        (maxExtra := gmMem) (maxTime := gmTime) (envOf := readEnv fp 24) hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
        (fun s ⟨l23, hvl, hfrA, hm1, hm2, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmA : argsMemCost aAV1 ≤ 32 := by decide
          have hbdOff : 2 * beMem + 228 ≤ ttVecStepMem bp.m := by
            dsimp only [ttVecStepMem, beMem, gmMem]; omega
          have hstep : idx * ttVecStepMem bp.m + (2 * beMem + 228) ≤ tp.b * ttVecStepMem bp.m :=
            tt_vec_step_bd idx tp.b bp.m _ hidx hbdOff
          have hbd := hBud s (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 228) hf.2.2
            (by rw [Nat.add_assoc, Nat.add_assoc]
                exact Nat.add_le_add_left hstep ΔBase)
          have hEvA : evalArgs cfg witBits s.mem (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff
              reply memCap timeCap bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx
              (zFn idx) l19Init 0 0 (v1Fn idx) l23) aAV1 =
              [bp.irred, bp.m, aVal, v1Fn idx] := rfl
          refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial⟩,
            ⟨bp.irred, bp.m, aVal, v1Fn idx, rfl, hir0, hir1, haLt, hV1Lt, hm2W⟩,
            le_rfl, le_rfl, ?_⟩
          rw [hEvA]
          exact tt_vec_gm_max s.mem.length (argsMemCost aAV1) bp.m cfg.maxMem (by omega) hbd)
        (fun s s' rv ⟨l23, hvl, hfrA, hm1, hm2, hf⟩ hf' hfr' hpost => by
          rcases hpost with ⟨ir', m', a', b', ha, hres⟩
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          have hEvA : evalArgs cfg witBits s.mem (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff
              reply memCap timeCap bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx
              (zFn idx) l19Init 0 0 (v1Fn idx) l23) aAV1 =
              [bp.irred, bp.m, aVal, v1Fn idx] := rfl
          rw [hEvA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl⟩; cases hres
          rw [ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hf'
          have hfrA' := memFrame_alloc_fp_step hfrA hfr'
          have hmA : argsMemCost aAV1 ≤ 32 := by decide
          refine ⟨le_trans hvl hfr'.1, hfrA', ?_, ?_, hf'.1, hf'.2.1,
            tt_vec_gm_post1_lin hmA hf'.2.2⟩
          · exact hMemPres hvl hfr' (by omega) hFpV1
              (fun u hu => by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega)
              hm1
          · exact hMemPres hvl hfr' (by omega) (by omega)
              (fun u hu => by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega)
              hm2))) hext
      have : argsTimeCost aAV1 ≤ 16 := by decide
      omega
    let aV2 : List (MiniExpr 24) := [.var 8, .var 9, diffE, .var 16]
    have h5 : MiniStateOk lib callV2 cfg dataBits witBits S4 S5 (gmTime + 45) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib) (c' := gmTime + 45) (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
        (i := 22) (argEs := aV2)
        (PreMem := fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
          irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
        (PostMem := fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧
          res = [gfMul irred m a b])
        (MemExtra := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
        (TimeCost := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
        (maxExtra := gmMem) (maxTime := gmTime) (envOf := readEnv fp 24) hGfMul
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
        (fun s ⟨hvl, hfrA, hm1, hm2, hf⟩ => by
          have hmS := t3MemOk_frame_fromOrig horigFp hfr0 hf.2.1 hm
          have hx := hmS.2.2.2.2 idx hidx
          have hxW : xPtPtr + idx < 2 ^ cfg.W := by have := hmS.2.2.1; omega
          let env4 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 (v1Fn idx) av1
          have hev2 : env4 2 = xPtPtr := rfl
          have hev17 : env4 17 = idx := rfl
          have hsd : diffE.safe cfg witBits s.mem env4 :=
            ⟨by simp [isMiniBinOp], ⟨by simp [isMiniBinOp], trivial,
              ⟨⟨by simp [isMiniBinOp], trivial, trivial,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   rw [hev2, hev17]; exact hxW⟩,
                by dsimp only [MiniExpr.eval, miniBinEval]; rw [hev2, hev17]; exact hx.1,
                by dsimp only [MiniExpr.eval, miniBinEval]; rw [hev2, hev17]; exact hx.2.1⟩,
              trivial⟩, trivial, trivial⟩
          have hevd : diffE.eval cfg witBits s.mem env4 = (zFn idx ^^^ xPt idx) ^^^ av1 := by
            have hev18 : env4 18 = zFn idx := rfl
            have hev23 : env4 23 = av1 := rfl
            dsimp only [diffE, MiniExpr.eval, miniBinEval]
            rw [hev18, hev2, hev17, hev23, hx.2.2.1]
          have hzLt : zFn idx < 2 ^ bp.m := readBigEndian_lt_two_pow _ _ _
          have havLt : av1 < 2 ^ bp.m := gfMul_lt hir0 hir1
          have hdLt : (zFn idx ^^^ xPt idx) ^^^ av1 < 2 ^ bp.m :=
            Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hzLt hx.2.2.2) havLt
          rw [miniFrameOk_readEnv_eq hf.1]
          have has : argsSafe cfg witBits s.mem env4 aV2 :=
            ⟨trivial, trivial, hsd, trivial, trivial⟩
          have hevA : evalArgs cfg witBits s.mem env4 aV2 =
              [bp.irred, bp.m, (zFn idx ^^^ xPt idx) ^^^ av1, aSqInv] := by
            have hev8 : env4 8 = bp.irred := rfl
            have hev9 : env4 9 = bp.m := rfl
            have hev16 : env4 16 = aSqInv := rfl
            dsimp only [aV2, evalArgs, List.map, MiniExpr.eval]
            rw [hev8, hev9, hevd, hev16]
          have hmA : argsMemCost aV2 ≤ 64 := by decide
          have hbdOff : 2 * beMem + gmMem + 276 ≤ ttVecStepMem bp.m := by
            dsimp only [ttVecStepMem, beMem, gmMem]; omega
          have hstep : idx * ttVecStepMem bp.m + (2 * beMem + gmMem + 276) ≤
              tp.b * ttVecStepMem bp.m :=
            tt_vec_step_bd idx tp.b bp.m _ hidx hbdOff
          have hbd := hBud s (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + gmMem + 276)
            hf.2.2 (add4_le_assoc ΔBase (idx * ttVecStepMem bp.m) (2 * beMem) gmMem 276 _ hstep)
          refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]; exact ⟨bp.irred, bp.m, _, aSqInv, rfl, hir0, hir1, hdLt, haSqLt, hm2W⟩
          · rw [hevA]; exact le_rfl
          · rw [hevA]; exact le_rfl
          · rw [hevA]
            exact tt_vec_gm_max s.mem.length (argsMemCost aV2) bp.m cfg.maxMem hmA hbd)
        (fun s s' rv ⟨hvl, hfrA, hm1, hm2, hf⟩ hf' hfr' hpost => by
          rcases hpost with ⟨ir', m', a', b', ha, hres⟩
          have hmS := t3MemOk_frame_fromOrig horigFp hfr0 hf.2.1 hm
          let env4 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx) l19Init
            0 0 (v1Fn idx) av1
          have hev2 : env4 2 = xPtPtr := rfl
          have hev17 : env4 17 = idx := rfl
          have hev18 : env4 18 = zFn idx := rfl
          have hev23 : env4 23 = av1 := rfl
          have hevd : diffE.eval cfg witBits s.mem env4 = (zFn idx ^^^ xPt idx) ^^^ av1 := by
            dsimp only [diffE, MiniExpr.eval, miniBinEval]
            rw [hev18, hev2, hev17, hev23, (hmS.2.2.2.2 idx hidx).2.2.1]
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          have hEvA : evalArgs cfg witBits s.mem env4 aV2 =
              [bp.irred, bp.m, (zFn idx ^^^ xPt idx) ^^^ av1, aSqInv] := by
            have hev8 : env4 8 = bp.irred := rfl
            have hev9 : env4 9 = bp.m := rfl
            have hev16 : env4 16 = aSqInv := rfl
            dsimp only [aV2, evalArgs, List.map, MiniExpr.eval]
            rw [hev8, hev9, hevd, hev16]
          rw [hEvA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl⟩; cases hres
          rw [ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
          have hfrA' := memFrame_alloc_fp_step hfrA hfr'
          have hmA : argsMemCost aV2 ≤ 64 := by decide
          refine ⟨le_trans hvl hfr'.1, hfrA', ?_, ?_, hf'.1, hf'.2.1,
            tt_vec_gm_post2_lin hmA hf'.2.2⟩
          · exact hMemPres hvl hfr' (by omega) hFpV1
              (fun u hu => by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega)
              hm1
          · exact hMemPres hvl hfr' (by omega) (by omega)
              (fun u hu => by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega)
              hm2))) hext
      have : argsTimeCost aV2 ≤ 32 := by decide
      omega
    let addrV2 : MiniExpr 24 := .bin .add (.var 15) (.var 17)
    let valV2 : MiniExpr 24 := .var 22
    have h6 : MiniStateOk lib storeV2 cfg dataBits witBits S5 S6 20 :=
      miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
        (by have : addrV2.timeCost ≤ 10 := (by decide); have : valV2.timeCost ≤ 5 := (by decide)
            omega)
        (miniStateOk_store (addrE := addrV2) (valE := valV2) (envOf := readEnv fp 24)
          (fun s ⟨hvl, hfrA, hm1, hm2, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hevA : addrV2.eval cfg witBits s.mem (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff
                reply memCap timeCap bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx
                (zFn idx) l19Init 0 0 (v2Fn idx) av1) = v2Ptr + idx := rfl
            have hneM : v2Ptr + idx ≠ cfg.M := by
              have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
            have hmA : addrV2.memCost ≤ 18 := by decide
            have hmV : valV2.memCost ≤ 8 := by decide
            have hbdOff : 2 * beMem + 2 * gmMem + 352 ≤ ttVecStepMem bp.m := by
              dsimp only [ttVecStepMem, beMem, gmMem]; omega
            have hstep : idx * ttVecStepMem bp.m + (2 * beMem + 2 * gmMem + 352) ≤
                tp.b * ttVecStepMem bp.m :=
              tt_vec_step_bd idx tp.b bp.m _ hidx hbdOff
            have hbd := hBud s (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 2 * gmMem + 352)
              hf.2.2 (add4_le_assoc ΔBase (idx * ttVecStepMem bp.m)
                (2 * beMem) (2 * gmMem) 352 _ hstep)
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                 change v2Ptr + idx < 2 ^ cfg.W; omega⟩,
              trivial, by omega, hMut2 _ (by omega) (by omega),
              by rw [hevA]; omega, by rw [hevA]; omega, by rw [hevA]; omega⟩)
          (fun s s' ⟨hvl, hfrA, hm1, hm2, hf⟩ hf' hml' hpres hset => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf' hpres hset
            let env5 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx)
              l19Init 0 0 (v2Fn idx) av1
            have hevA : addrV2.eval cfg witBits s.mem env5 = v2Ptr + idx := rfl
            have hevV : valV2.eval cfg witBits s.mem env5 = v2Fn idx := rfl
            rw [hevA] at hpres hset; rw [hevV] at hset
            have hfrStore : MemFrame cfg.M (fun x => x = v2Ptr + idx) s s' :=
              memFrame_of_store
                (by have := hf.1.2.2.1; omega)
                (by have := hf.1.2.1; have := hf.1.2.2.1; have := cfg.minAddr_ge
                    unfold MiniCfg.minAddr at *; omega)
                hpres hset
            have hfrA' : MemFrame cfg.M MutSub sAlloc s' :=
              memFrame_alloc_sub_step hfrA (fun x (hx : x = v2Ptr + idx) =>
                Or.inr (by subst hx; exact ⟨by omega, by omega⟩)) hfrStore
            have hm1' : ∀ j, j < idx + 1 → s'.mem.getD (v1Ptr + j) 0 = v1Fn j := by
              intro j hj
              have hlt : v1Ptr + j < s.mem.length := by omega
              have hneM : v1Ptr + j ≠ cfg.M := by
                have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
              rw [List.getD_eq_getElem?_getD, hpres _ hlt (by omega) hneM,
                ← List.getD_eq_getElem?_getD, hm1 j hj]
            have hm2' : ∀ j, j < idx + 1 → s'.mem.getD (v2Ptr + j) 0 = v2Fn j := by
              intro j hj
              by_cases hji : j = idx
              · subst hji; rw [List.getD_eq_getElem?_getD, hset]; rfl
              · have hlt : v2Ptr + j < s.mem.length := by omega
                have hneM : v2Ptr + j ≠ cfg.M := by
                  have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
                rw [List.getD_eq_getElem?_getD, hpres _ hlt (by omega) hneM,
                  ← List.getD_eq_getElem?_getD, hm2 j (by omega)]
            have hmA : addrV2.memCost ≤ 18 := by decide
            have hmV : valV2.memCost ≤ 8 := by decide
            have hΔ := add3_le_assoc (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 2 * gmMem)
              352 addrV2.memCost valV2.memCost 390 (by omega)
            exact ⟨le_trans hV2Len hfrA'.1, hfrA', fun j hj => ⟨hm1' j hj, hm2' j hj⟩,
              hf'.1, hf'.2.1, le_trans hf'.2.2 (Nat.add_le_add_left hΔ s0.mem.length)⟩))
    let incE : MiniExpr 24 := .bin .add (.var 17) (.const 1)
    have h7 : MiniStateOk lib incIdx cfg dataBits witBits S6
        (fun s => ∃ l18 l22 l23, v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
          (∀ j, j < idx + 1 → s.mem.getD (v1Ptr + j) 0 = v1Fn j ∧
            s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv (idx + 1) l18 l19Init
              0 0 l22 l23)
            vs cs (ΔBase + (idx + 1) * ttVecStepMem bp.m) s) 15 :=
      miniStateOk_mono (c' := 15) (fun _ h => h) (fun _ h => h)
        (by have : incE.timeCost ≤ 10 := (by decide); omega)
        (miniStateOk_setVar (i := 17) (e := incE) (envOf := readEnv fp 24)
          (fun s ⟨hvl, hfrA, hmS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            let env6 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv idx (zFn idx)
              l19Init 0 0 (v2Fn idx) av1
            have hev17 : env6 17 = idx := rfl
            have hmI : incE.memCost ≤ 14 := by decide
            have hbdOff : 2 * beMem + 2 * gmMem + 390 ≤ ttVecStepMem bp.m := by
              dsimp only [ttVecStepMem, beMem, gmMem]; omega
            have hstep : idx * ttVecStepMem bp.m + (2 * beMem + 2 * gmMem + 390) ≤
                tp.b * ttVecStepMem bp.m :=
              tt_vec_step_bd idx tp.b bp.m _ hidx hbdOff
            have hbd := hBud s (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 2 * gmMem + 390)
              hf.2.2 (add4_le_assoc ΔBase (idx * ttVecStepMem bp.m)
                (2 * beMem) (2 * gmMem) 390 _ hstep)
            exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W,
              by change env6 17 + 1 < 2 ^ cfg.W; rw [hev17]; omega⟩,
              by omega⟩)
          (fun s s' ⟨hvl, hfrA, hmS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1, ttEnv_upd.2.2.2.2.2.2.2.2.2.1] at hf'
            have hfrA' := memFrame_alloc_fp_step hfrA hfr'
            have hmI : incE.memCost ≤ 14 := by decide
            have hbdOff : 2 * beMem + 2 * gmMem + 390 + (incE.memCost + 10) ≤
                ttVecStepMem bp.m := by
              dsimp only [ttVecStepMem, beMem, gmMem]; omega
            have hstep : idx * ttVecStepMem bp.m +
                (2 * beMem + 2 * gmMem + 390 + (incE.memCost + 10)) ≤
                (idx + 1) * ttVecStepMem bp.m :=
              tt_vec_step_succ idx bp.m _ hbdOff
            have hΔ1 : (ΔBase + idx * ttVecStepMem bp.m + 2 * beMem + 2 * gmMem + 390) +
                incE.memCost + 10 ≤
                ΔBase + (idx * ttVecStepMem bp.m +
                  (2 * beMem + 2 * gmMem + 390 + (incE.memCost + 10))) := by
              simp only [Nat.add_assoc]; exact le_rfl
            have hΔ := le_trans hΔ1 (Nat.add_le_add_left hstep ΔBase)
            refine ⟨zFn idx, v2Fn idx, av1, le_trans hvl hfr'.1, hfrA', fun j hj => ⟨?_, ?_⟩,
              hf'.1, hf'.2.1, le_trans hf'.2.2 (Nat.add_le_add_left hΔ s0.mem.length)⟩
            · exact hMemPres hvl hfr' (by omega) hFpV1
                (fun u hu => by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega)
                (fun j hj => (hmS j hj).1) j hj
            · exact hMemPres hvl hfr' (by omega) (by omega)
                (fun u hu => by have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega)
                (fun j hj => (hmS j hj).2) j hj))
    let hAll : MiniStateOk lib (seqMini callZ (seqMini callV1 (seqMini storeV1 (seqMini callAV1
        (seqMini callV2 (seqMini storeV2 incIdx)))))) cfg dataBits witBits
        (BodyPreAt idx)
        (fun s => ∃ l18 l22 l23, v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
          (∀ j, j < idx + 1 → s.mem.getD (v1Ptr + j) 0 = v1Fn j ∧
            s.mem.getD (v2Ptr + j) 0 = v2Fn j) ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv (idx + 1) l18 l19Init
              0 0 l22 l23)
            vs cs (ΔBase + (idx + 1) * ttVecStepMem bp.m) s)
        (ttVecStepTime bp.m) :=
      miniStateOk_mono (c' := ttVecStepTime bp.m) (fun _ h => h) (fun _ h => h)
        (by dsimp only [ttVecStepTime, beTime, gmTime]; omega)
        (miniStateOk_seq h1 (miniStateOk_seq h2 (miniStateOk_seq h3 (miniStateOk_seq h4
          (miniStateOk_seq h5 (miniStateOk_seq h6 h7))))))
    exact fun {_} hext => hAll hext
  let condV : MiniExpr 24 := .bin .lt (.var 17) (ttLoadT3 0)
  let hW : MiniExecBlockOk lib loopV cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condV.timeCost + ttVecStepTime bp.m + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 24) condV
      (ttVecStepTime bp.m) vs cs
      (fun s ⟨idx, l18, l22, l23, hidx, hvl, hfrA, hmS, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have ⟨hs0, _⟩ := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 0) (by decide)
        have hmc : condV.memCost ≤ 24 := by decide
        have h1 : idx * ttVecStepMem bp.m ≤ tp.b * ttVecStepMem bp.m :=
          Nat.mul_le_mul_right _ hidx
        have hbd := hBud s (ΔBase + idx * ttVecStepMem bp.m) hf.2.2 (by omega)
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, hs0, trivial⟩, by omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW
          ⟨idx, hidx, l18, l22, l23, hvl, hfrA, hmS, hf⟩ hcontW => by
        have hvar0 : Var msW = tp.b - idx := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter idx hidx hextW hcW hrelW hlenW hpcW ⟨l18, l22, l23, hvl, hfrA, hmS, hf⟩
          fun s1 hpc1 ⟨l18', l22', l23', hvl', hfrA', hmS', hf1⟩ => by
            have hvar1 : Var s1 = tp.b - (idx + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            exact hcontW s1 hpc1 ⟨⟨idx + 1, l18', l22', l23', hidx, hvl', hfrA', hmS', hf1⟩,
              by rw [hvar1, hvar0]; omega⟩)
      (fun s s1 ⟨idx, l18, l22, l23, hidx, hvl, hfrA, hmS, hf⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hev0 := (ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 0) (by decide)).2
        have hge : tp.b ≤ idx := by
          dsimp only [condV, MiniExpr.eval, miniBinEval] at hcz
          rw [hev0] at hcz; change (if idx < tp.b then 1 else 0) = 0 at hcz
          by_contra hn; simp [show idx < tp.b by omega] at hcz
        have heq : idx = tp.b := by omega
        subst heq
        have hfrA' : MemFrame cfg.M MutSub sAlloc s1 :=
          ⟨le_trans hfrA.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrA.1) (fun f => f) hne, hfrA.2 a ha hnot hne]⟩
        have hmS' : ∀ j, j < tp.b → v1Ptr + j < s1.mem.length ∧ v1Ptr + j ≠ cfg.M ∧
            s1.mem.getD (v1Ptr + j) 0 = v1Fn j ∧ v1Fn j < 2 ^ bp.m ∧
            v2Ptr + j < s1.mem.length ∧ v2Ptr + j ≠ cfg.M ∧
            s1.mem.getD (v2Ptr + j) 0 = v2Fn j ∧ v2Fn j < 2 ^ bp.m := by
          intro j hj
          have hlt1 : v1Ptr + j < s.mem.length := by omega
          have hlt2 : v2Ptr + j < s.mem.length := by omega
          have hne1 : v1Ptr + j ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          have hne2 : v2Ptr + j ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          refine ⟨lt_of_lt_of_le hlt1 hfr.1, hne1, ?_, readBigEndian_lt_two_pow _ _ _,
            lt_of_lt_of_le hlt2 hfr.1, hne2, ?_, gfMul_lt hir0 hir1⟩
          · rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt1 (fun f => f) hne1,
              ← List.getD_eq_getElem?_getD, (hmS j hj).1]
          · rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt2 (fun f => f) hne2,
              ← List.getD_eq_getElem?_getD, (hmS j hj).2]
        have hmc : condV.memCost ≤ 24 := by decide
        have hstep : tp.b * ttVecStepMem bp.m + condV.memCost ≤ (tp.b + 1) * ttVecStepMem bp.m := by
          have h24 : 24 ≤ ttVecStepMem bp.m := by dsimp only [ttVecStepMem]; omega
          rw [Nat.succ_mul]; exact Nat.add_le_add_left (le_trans hmc h24) _
        exact ⟨l18, l22, l23, le_trans hvl hfr.1, hfrA', hmS', hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
      (fun s s1 ⟨idx, l18, l22, l23, hidx, hvl, hfrA, hmS, hf⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hev0 := (ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 0) (by decide)).2
        have hlt : idx < tp.b := by
          dsimp only [condV, MiniExpr.eval, miniBinEval] at hcnz
          rw [hev0] at hcnz; change (if idx < tp.b then 1 else 0) ≠ 0 at hcnz
          by_contra hn; exact hcnz (if_neg hn)
        have hfrA' : MemFrame cfg.M MutSub sAlloc s1 :=
          ⟨le_trans hfrA.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrA.1) (fun f => f) hne, hfrA.2 a ha hnot hne]⟩
        have hmS' : ∀ j, j < idx → s1.mem.getD (v1Ptr + j) 0 = v1Fn j ∧
            s1.mem.getD (v2Ptr + j) 0 = v2Fn j := by
          intro j hj
          have hlt1 : v1Ptr + j < s.mem.length := by omega
          have hlt2 : v2Ptr + j < s.mem.length := by omega
          have hne1 : v1Ptr + j ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          have hne2 : v2Ptr + j ≠ cfg.M := by
            have := hf.1.2.1; unfold MiniCfg.minAddr at this; omega
          exact ⟨by rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt1 (fun f => f) hne1,
              ← List.getD_eq_getElem?_getD, (hmS j hj).1],
            by rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt2 (fun f => f) hne2,
              ← List.getD_eq_getElem?_getD, (hmS j hj).2]⟩
        have hmc : condV.memCost ≤ 24 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        exact ⟨⟨idx, hlt, l18, l22, l23, le_trans hvl hfr.1, hfrA', hmS', hfs,
          memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨idx, _, _, _, hidx, _, _, _, hf⟩ => by
        have hstep : idx * ttVecStepMem bp.m ≤ tp.b * ttVecStepMem bp.m :=
          Nat.mul_le_mul_right _ hidx
        have hmc : condV.memCost ≤ 24 := by decide
        have hbd := hBud s' (ΔBase + idx * ttVecStepMem bp.m) hf.2.2 (by omega)
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p ⟨idx, hidx, l18, l22, l23, hvl, hfrA, hmS, hf⟩ =>
        ⟨idx, hidx, l18, l22, l23, hvl, hfrA, hmS, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨idx, l18, l22, l23, hidx, hvl, hfrA, hmS, hf⟩ =>
        ⟨idx, l18, l22, l23, hidx, hvl, hfrA, hmS, frameInv_with_pc p hf⟩)
      (fun _ p ⟨l18, l22, l23, hvl, hfrA, hmS, hf⟩ =>
        ⟨l18, l22, l23, hvl, hfrA, hmS, frameInv_with_pc p hf⟩)
      (fun s ⟨idx, hidx, _, _, _, _, _, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hidx)
  have hCostMono : ∀ s, v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 0 l19Init
          0 0 l22Init l23Init)
        vs cs ΔBase s →
      (Var s + 1) * (condV.timeCost + ttVecStepTime bp.m + 2) ≤
        (tp.b + 1) * (ttVecStepTime bp.m + 20) := by
    intro s ⟨_, _, hf⟩
    have hvar : Var s = tp.b := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
    have hct : condV.timeCost ≤ 16 := by decide
    rw [hvar]; exact Nat.mul_le_mul_left _ (by omega)
  have hPre : ∀ s, (v2Ptr + tp.b ≤ s.mem.length ∧ MemFrame cfg.M MutSub sAlloc s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 0 l19Init
          0 0 l22Init l23Init)
        vs cs ΔBase s) → Inv s := fun s ⟨hvl, hfrA, hf⟩ =>
    ⟨0, 0, l22Init, l23Init, Nat.zero_le _, hvl, hfrA,
      fun _ hj => absurd hj (Nat.not_lt_zero _), by simpa using hf⟩
  intro _ hext
  exact miniBlockOkFor_mono (_dataBits := dataBits) (_witBits := witBits)
    (Pre := Inv) (Post := fun _ s' => PostLoop s')
    hPre (fun _ _ _ h => h) hCostMono (hW hext)


private theorem t3_band_ite (b1 b2 : Bool) :
    (if b1 = true then 1 else 0) &&& (if b2 = true then 1 else 0) =
      if (b1 && b2) = true then 1 else 0 := by
  cases b1 <;> cases b2 <;> rfl

private theorem t3_gfInv_lt {irred m a : ℕ} (hm : 1 ≤ m)
    (hpLo : 2 ^ m ≤ irred) (hpHi : irred < 2 ^ (m + 1)) :
    gfInv irred m a < 2 ^ m := by
  dsimp only [gfInv]
  split_ifs
  · exact Nat.two_pow_pos m
  · exact gfPowLoop_lt hpLo hpHi (Nat.one_lt_two_pow (by omega))

private theorem t3RowOnesPref_succ (witBits : ℕ → Bool) (wLen slotBase slotStride len : ℕ) :
    t3RowOnesPref witBits wLen slotBase slotStride (len + 1) =
      t3RowOnesPref witBits wLen slotBase slotStride len +
        (if slotBase + len * slotStride < wLen then
          (if witBits (slotBase + len * slotStride) then 1 else 0) else 0) := by
  simp only [t3RowOnesPref, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases h1 : slotBase + len * slotStride < wLen
  · by_cases h2 : witBits (slotBase + len * slotStride) = true <;> simp [h1, h2]
  · simp [h1]

private theorem t3RowSlotsOkPref_succ (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) (storedTbl : Array (Array Bool)) (xPt v1 v2 : ℕ → ℕ)
    (b q slotBase slotStride ti len : ℕ) :
    t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1 v2 b q slotBase slotStride
        ti (len + 1) =
      (t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1 v2 b q slotBase slotStride
        ti len &&
        t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1 v2 b ti len
          (slotBase + len * slotStride)) :=
  t3_list_range_all_succ len _

private theorem t3AllSlotsOkPref_succ (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) (storedTbl : Array (Array Bool)) (xPt v1 v2 : ℕ → ℕ)
    (b q tBase coeffBits slotStride len : ℕ) :
    t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1 v2 b q tBase coeffBits
        slotStride (len + 1) =
      (t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1 v2 b q tBase coeffBits
        slotStride len &&
        t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1 v2 b q
          (tBase + coeffBits + len * q * slotStride) slotStride len q) :=
  t3_list_range_all_succ len _

private theorem t3AllOnesPref_succ (witBits : ℕ → Bool)
    (wLen tBase coeffBits slotStride q len : ℕ) :
    t3AllOnesPref witBits wLen tBase coeffBits slotStride q (len + 1) =
      t3AllOnesPref witBits wLen tBase coeffBits slotStride q len +
        t3RowOnesPref witBits wLen (tBase + coeffBits + len * q * slotStride) slotStride q := by
  simp only [t3AllOnesPref, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem t3ScoreSumPref_succ (irred m q : ℕ) (coeffs : List ℕ) (witBits : ℕ → Bool)
    (wLen tBase coeffBits slotStride len : ℕ) :
    t3ScoreSumPref irred m q coeffs witBits wLen tBase coeffBits slotStride (len + 1) =
      t3ScoreSumPref irred m q coeffs witBits wLen tBase coeffBits slotStride len +
        t3AbsInnerSpec irred m q coeffs witBits wLen
          (tBase + coeffBits + len * q * slotStride) slotStride len := by
  simp only [t3ScoreSumPref, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem t3Params_eq_of_memOk {cfg : MiniCfg} {mem : List ℕ} {cfgPtr t3Ptr xPtPtr : ℕ}
    {bp1 bp2 : BStarParams} {tp1 tp2 : T3Params}
    {tbl1 tbl2 : Array (Array Bool)} {xPt1 xPt2 : ℕ → ℕ}
    (hm1 : T3MemOk cfg mem cfgPtr t3Ptr xPtPtr bp1 tp1 tbl1 xPt1)
    (hm2 : T3MemOk cfg mem cfgPtr t3Ptr xPtPtr bp2 tp2 tbl2 xPt2) :
    bp1 = bp2 ∧ tp1 = tp2 := by
  have hbp := bstarParams_eq_of_base hm1.1 hm2.1
  refine ⟨hbp, ?_⟩
  have hs : ∀ i, i < 13 → tp1.slot i = tp2.slot i := fun i hi => by
    rw [← (hm1.2.2.2.1 i hi).2.2, (hm2.2.2.2.1 i hi).2.2]
  cases tp1; cases tp2
  have h0 := hs 0 (by decide); have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide); have h3 := hs 3 (by decide)
  have h4 := hs 4 (by decide); have h5 := hs 5 (by decide)
  have h6 := hs 6 (by decide); have h7 := hs 7 (by decide)
  have h8 := hs 8 (by decide); have h9 := hs 9 (by decide)
  have h10 := hs 10 (by decide); have h11 := hs 11 (by decide)
  have h12 := hs 12 (by decide)
  dsimp only [T3Params.slot] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rfl

private theorem t3TrialSpec_congr {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 : List ℕ} {cfgPtr t3Ptr xPtPtr : ℕ}
    {bp : BStarParams} {tp : T3Params} {tbl1 tbl2 : Array (Array Bool)}
    {xPt1 xPt2 : ℕ → ℕ} (trialIdx wOff reply : ℕ)
    (hbp : bp.Valid cfg)
    (hm1 : T3MemOk cfg m0 cfgPtr t3Ptr xPtPtr bp tp tbl1 xPt1)
    (hm2 : T3MemOk cfg m0 cfgPtr t3Ptr xPtPtr bp tp tbl2 xPt2) :
    t3TrialSpec cfg dataBits witBits bp tp tbl1 xPt1 trialIdx wOff reply =
      t3TrialSpec cfg dataBits witBits bp tp tbl2 xPt2 trialIdx wOff reply := by
  have hxEq : ∀ idx, idx < tp.b → xPt1 idx = xPt2 idx := fun idx hidx => by
    rw [← (hm1.2.2.2.2 idx hidx).2.2.1, (hm2.2.2.2.2 idx hidx).2.2.1]
  let zFn : ℕ → ℕ := fun idx =>
    readBigEndian bp.m dataBits (tp.t0 + trialIdx * tp.trialBits + bp.m + idx * bp.m)
  let v1Fn : ℕ → ℕ := fun idx =>
    readBigEndian bp.m dataBits
      (tp.t0 + trialIdx * tp.trialBits + (tp.b + 1) * bp.m + idx * bp.m)
  let aVal := readBigEndian bp.m dataBits (tp.t0 + trialIdx * tp.trialBits)
  let aSqInv := gfInv bp.irred bp.m (gfMul bp.irred bp.m aVal aVal)
  let v2Fn1 : ℕ → ℕ := fun idx =>
    gfMul bp.irred bp.m ((zFn idx ^^^ xPt1 idx) ^^^ gfMul bp.irred bp.m aVal (v1Fn idx)) aSqInv
  let v2Fn2 : ℕ → ℕ := fun idx =>
    gfMul bp.irred bp.m ((zFn idx ^^^ xPt2 idx) ^^^ gfMul bp.irred bp.m aVal (v1Fn idx)) aSqInv
  have hv2Eq : ∀ idx, idx < tp.b → v2Fn1 idx = v2Fn2 idx := fun idx hidx => by
    dsimp only [v2Fn1, v2Fn2]; rw [hxEq idx hidx]
  have hslots :
      t3AllSlotsOkPref cfg dataBits witBits bp tbl1 xPt1 v1Fn v2Fn1 tp.b tp.q
        (wOff + tp.T + trialIdx * tp.trialStride) tp.coeffBits (1 + bp.D) tp.q =
      t3AllSlotsOkPref cfg dataBits witBits bp tbl2 xPt2 v1Fn v2Fn2 tp.b tp.q
        (wOff + tp.T + trialIdx * tp.trialStride) tp.coeffBits (1 + bp.D) tp.q := by
    rw [t3AllSlotsOkPref, t3AllSlotsOkPref, t3_list_range_all_eq_finRange,
      t3_list_range_all_eq_finRange]
    refine congrArg (fun f => (List.finRange tp.q).all f) (funext fun tiF => ?_)
    dsimp only [t3RowSlotsOkPref]
    rw [t3_list_range_all_eq_finRange, t3_list_range_all_eq_finRange]
    refine congrArg (fun f => (List.finRange tp.q).all f) (funext fun uiF => ?_)
    dsimp only [t3CheckSlotSpec]
    by_cases hw : wOff + tp.T + trialIdx * tp.trialStride + tp.coeffBits +
        tiF.1 * tp.q * (1 + bp.D) + uiF.1 * (1 + bp.D) < cfg.wLen ∧
        witBits (wOff + tp.T + trialIdx * tp.trialStride + tp.coeffBits +
          tiF.1 * tp.q * (1 + bp.D) + uiF.1 * (1 + bp.D)) = true
    · simp only [hw]
      have hyEq :
          (fun j : Fin bp.a => if j.1 / bp.m < tp.b then
            (t3SlotYSpec bp.irred bp.m xPt1 v1Fn v2Fn1 tiF.1 (j.1 / bp.m)).testBit (j.1 % bp.m)
            else uiF.1.testBit (j.1 % bp.m)) =
          (fun j : Fin bp.a => if j.1 / bp.m < tp.b then
            (t3SlotYSpec bp.irred bp.m xPt2 v1Fn v2Fn2 tiF.1 (j.1 / bp.m)).testBit (j.1 % bp.m)
            else uiF.1.testBit (j.1 % bp.m)) := by
        funext j
        by_cases hj : j.1 / bp.m < tp.b
        · simp only [hj, ↓reduceIte, t3SlotYSpec]
          rw [hxEq _ hj, hv2Eq _ hj]
        · simp only [hj, ↓reduceIte]
      rw [hyEq]
      exact checkBStarWitness_tbl_congr dataBits witBits hm1.1 hm2.1 hbp _ _
    · simp only [hw, if_false]
  have hb5 : ∀ (a b c1 c2 d e : Bool), c1 = c2 →
      (a && b && c1 && d && e) = (a && b && c2 && d && e) := fun _ _ _ _ _ _ h => by rw [h]
  exact hb5 _ _ _ _ _ _ hslots

private theorem ttSlotInnerLoop_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 sStart : MiniState}
    {vs cs : List ℕ} {cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap : ℕ}
    {tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti scoreInit l22Init l23Init : ℕ}
    {okInitB : Bool} {onesInit ΔBase : ℕ} {bp : BStarParams} {tp : T3Params}
    {storedTbl : Array (Array Bool)} {xPt v1Fn v2Fn : ℕ → ℕ} {csOff : ℕ}
    (hCs : MiniSubSpec
      (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
      lib csOff cfg dataBits witBits (T3CheckSlotPre cfg) (T3CheckSlotPost cfg dataBits witBits)
      (fun args => args.getD 8 0) (fun args => args.getD 9 0))
    (hbp : bp.Valid cfg) (htv : tp.Valid cfg bp) (hcv : tp.CapsValid bp)
    (hm : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt)
    (horigFp : orig.mem.length ≤ fp)
    (hFp : cfg.minAddr ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hti : ti < tp.q) (htr : trialIdx < tp.T)
    (htBaseEq : tBase = wOff + tp.T + trialIdx * tp.trialStride)
    (hwW : wOff + tp.T + tp.T * tp.trialStride + 2 * bp.hIdx < 2 ^ cfg.W)
    (hOnes : onesInit + tp.q ≤ tp.q * tp.q)
    (htb : BStarTableOk bp storedTbl)
    (hv1Fp : fp + 24 ≤ v1Ptr) (hv2Fp : fp + 24 ≤ v2Ptr)
    (hBud : ∀ (s : MiniState) (Δ : ℕ), s.mem.length ≤ s0.mem.length + Δ →
      Δ ≤ ΔBase + (tp.q + 1) * ttSlotInnerMem tp.csMemCap →
      s.mem.length + tp.csMemCap + 240 ≤ cfg.maxMem) :
    let sStrideE : MiniExpr 24 := .bin .add (.const 1) (ttLoadCfg 5)
    let slotOffE : MiniExpr 24 :=
      .bin .add (.bin .add (.var 10) (ttLoadT3 7))
        (.bin .mul (.bin .add (.bin .mul (.var 17) (ttLoadT3 3)) (.var 18)) sStrideE)
    let setSOff := seqMini (slotOffE.compile 0) (setLocalProg 0 22)
    let addOnes := seqMini
      ((MiniExpr.bin .add (.var 20) (.witBit (.var 22)) : MiniExpr 24).compile 0)
      (setLocalProg 0 20)
    let callCs := seqMini
      (compileArgs 0 ([.var 0, .var 2, .var 14, .var 15, ttLoadT3 0, .var 17, .var 18, .var 22,
        ttLoadT3 9, ttLoadT3 10] : List (MiniExpr 24)))
      (seqMini [⟨.call, csOff⟩] (setLocalProg 0 23))
    let updOkS := seqMini
      ((MiniExpr.bin .band (.var 19) (.var 23) : MiniExpr 24).compile 0)
      (setLocalProg 0 19)
    let incUi := seqMini ((MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 24).compile 0)
      (setLocalProg 0 18)
    let loopUi := whileMini ((MiniExpr.bin .lt (.var 18) (ttLoadT3 3) : MiniExpr 24).compile 0)
      (seqMini setSOff (seqMini addOnes (seqMini callCs (seqMini updOkS incUi))))
    let rowBase := tBase + tp.coeffBits + ti * tp.q * (1 + bp.D)
    MiniStateOk lib loopUi cfg dataBits witBits
      (fun s => T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti 0
            (if okInitB then 1 else 0) onesInit scoreInit l22Init l23Init)
          vs cs ΔBase s)
      (fun s => ∃ l22 l23,
        T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti tp.q
            (if (okInitB && t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
                tp.b tp.q rowBase (1 + bp.D) ti tp.q) then 1 else 0)
            (onesInit + t3RowOnesPref witBits cfg.wLen rowBase (1 + bp.D) tp.q)
            scoreInit l22 l23)
          vs cs (ΔBase + (tp.q + 1) * ttSlotInnerMem tp.csMemCap) s)
      ((tp.q + 1) * (ttSlotInnerTime tp.csTimeCap + 20)) := by
  intro sStrideE slotOffE setSOff addOnes callCs updOkS incUi loopUi rowBase
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have haE : bp.a = (tp.b + 1) * bp.m := htv.2.1
  have hqEq : tp.q = 2 ^ bp.m := htv.2.2.1
  have htsEq : tp.trialStride = tp.coeffBits + tp.q * tp.q * (1 + bp.D) := htv.2.2.2.2.1
  have hqW : tp.q < 2 ^ cfg.W := by have := htv.2.2.2.2.2.2.2.1; omega
  have hq2W : tp.q * tp.q < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.1
  have hqsW : tp.q * tp.q * (1 + bp.D) < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.1
  have hDW : 1 + bp.D < 2 ^ cfg.W := by have := hbp.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hcsM : csMem bp.m bp.a tp.b bp.D bp.hIdx bp.logQ bp.wT ≤ tp.csMemCap := hcv.1
  have hcsT : csTime bp.m bp.a tp.b bp.D bp.hIdx bp.logQ bp.wT ≤ tp.csTimeCap := hcv.2.1
  let Inv : MiniState → Prop := fun s =>
    ∃ ui l22 l23, ui ≤ tp.q ∧
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
          (if (okInitB && t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
              tp.b tp.q rowBase (1 + bp.D) ti ui) then 1 else 0)
          (onesInit + t3RowOnesPref witBits cfg.wLen rowBase (1 + bp.D) ui)
          scoreInit l22 l23)
        vs cs (ΔBase + ui * ttSlotInnerMem tp.csMemCap) s
  let BodyPreAt : ℕ → MiniState → Prop := fun ui s =>
    ∃ l22 l23,
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
          (if (okInitB && t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
              tp.b tp.q rowBase (1 + bp.D) ti ui) then 1 else 0)
          (onesInit + t3RowOnesPref witBits cfg.wLen rowBase (1 + bp.D) ui)
          scoreInit l22 l23)
        vs cs (ΔBase + ui * ttSlotInnerMem tp.csMemCap + 24) s
  let BodyPre : MiniState → Prop := fun s => ∃ ui, ui < tp.q ∧ BodyPreAt ui s
  let PostLoop : MiniState → Prop := fun s =>
    ∃ l22 l23,
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti tp.q
          (if (okInitB && t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
              tp.b tp.q rowBase (1 + bp.D) ti tp.q) then 1 else 0)
          (onesInit + t3RowOnesPref witBits cfg.wLen rowBase (1 + bp.D) tp.q)
          scoreInit l22 l23)
        vs cs (ΔBase + (tp.q + 1) * ttSlotInnerMem tp.csMemCap) s
  let Var : MiniState → ℕ := fun s => tp.q - readEnv fp 24 s 18
  have hIter : ∀ ui, ui < tp.q →
      MiniStateOk lib (seqMini setSOff (seqMini addOnes (seqMini callCs
          (seqMini updOkS incUi)))) cfg dataBits witBits
        (BodyPreAt ui)
        (fun s => ∃ l22 l23,
          T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
          MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti (ui + 1)
              (if (okInitB && t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
                  tp.b tp.q rowBase (1 + bp.D) ti (ui + 1)) then 1 else 0)
              (onesInit + t3RowOnesPref witBits cfg.wLen rowBase (1 + bp.D) (ui + 1))
              scoreInit l22 l23)
            vs cs (ΔBase + (ui + 1) * ttSlotInnerMem tp.csMemCap) s)
        (ttSlotInnerTime tp.csTimeCap) := by
    intro ui hui
    let okB := okInitB && t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
      tp.b tp.q rowBase (1 + bp.D) ti ui
    let onesU := onesInit + t3RowOnesPref witBits cfg.wLen rowBase (1 + bp.D) ui
    let slotOff := rowBase + ui * (1 + bp.D)
    have hSlotEq : tBase + tp.coeffBits + (ti * tp.q + ui) * (1 + bp.D) = slotOff := by
      dsimp only [slotOff, rowBase]; rw [Nat.add_mul]; omega
    have hSlotBnd : slotOff + (1 + bp.D) ≤ wOff + tp.T + (trialIdx + 1) * tp.trialStride := by
      have htu1 : ti * tp.q + ui + 1 ≤ tp.q * tp.q := by
        have h1 : (ti + 1) * tp.q ≤ tp.q * tp.q := Nat.mul_le_mul_right _ hti
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h2 : (ti * tp.q + ui + 1) * (1 + bp.D) ≤ tp.q * tp.q * (1 + bp.D) :=
        Nat.mul_le_mul_right _ htu1
      rw [Nat.add_mul, Nat.one_mul] at h2
      rw [← hSlotEq, htBaseEq, Nat.succ_mul]
      omega
    have hTrBnd : wOff + tp.T + (trialIdx + 1) * tp.trialStride ≤
        wOff + tp.T + tp.T * tp.trialStride := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ htr) _
    have hSlotD : slotOff + 1 + bp.D < 2 ^ cfg.W := by omega
    have hSlotH : slotOff + 1 + 2 * bp.hIdx < 2 ^ cfg.W := by omega
    have hOnesLe : onesU ≤ onesInit + ui := by
      have := t3RowOnesPref_le witBits cfg.wLen rowBase (1 + bp.D) ui
      dsimp only [onesU]; omega
    let S1 : MiniState → Prop := fun s =>
      ∃ l23, T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
            (if okB then 1 else 0) onesU scoreInit slotOff l23)
          vs cs (ΔBase + ui * ttSlotInnerMem tp.csMemCap + 114) s
    let onesU' := onesInit + t3RowOnesPref witBits cfg.wLen rowBase (1 + bp.D) (ui + 1)
    let S2 : MiniState → Prop := fun s =>
      ∃ l23, T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
            (if okB then 1 else 0) onesU' scoreInit slotOff l23)
          vs cs (ΔBase + ui * ttSlotInnerMem tp.csMemCap + 144) s
    let slotBitB := t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
      tp.b ti ui slotOff
    let S3 : MiniState → Prop := fun s =>
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
            (if okB then 1 else 0) onesU' scoreInit slotOff (if slotBitB then 1 else 0))
          vs cs (ΔBase + ui * ttSlotInnerMem tp.csMemCap + tp.csMemCap + 300) s
    let okB' := okInitB && t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
      tp.b tp.q rowBase (1 + bp.D) ti (ui + 1)
    let S4 : MiniState → Prop := fun s =>
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
            (if okB' then 1 else 0) onesU' scoreInit slotOff (if slotBitB then 1 else 0))
          vs cs (ΔBase + ui * ttSlotInnerMem tp.csMemCap + tp.csMemCap + 330) s
    have h1 : MiniStateOk lib setSOff cfg dataBits witBits (BodyPreAt ui) S1 45 :=
      miniStateOk_mono (c' := 45) (fun _ h => h) (fun _ h => h)
        (by have : slotOffE.timeCost ≤ 40 := (by decide); omega)
        (miniStateOk_setVar (i := (22 : Fin 24)) (e := slotOffE) (P := BodyPreAt ui)
          (Q := S1) (Δ := ΔBase + ui * ttSlotInnerMem tp.csMemCap + 24) (envOf := readEnv fp 24)
          (fun s ⟨l22, l23, hv, hfrS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            let envUi := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
              (if okB then 1 else 0) onesU scoreInit l22 l23
            have hT7 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 7) (by decide)
            have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
            have hC5 := ttLoadCfg_ok hm horigFp hFp hfr0 hf rfl (idx := 5) (by decide)
            change (ttLoadT3 7).safe cfg witBits s.mem envUi ∧
              (ttLoadT3 7).eval cfg witBits s.mem envUi = tp.coeffBits at hT7
            change (ttLoadT3 3).safe cfg witBits s.mem envUi ∧
              (ttLoadT3 3).eval cfg witBits s.mem envUi = tp.q at hT3
            change (ttLoadCfg 5).safe cfg witBits s.mem envUi ∧
              (ttLoadCfg 5).eval cfg witBits s.mem envUi = bp.D at hC5
            have h10 : (MiniExpr.var 10 : MiniExpr 24).eval cfg witBits s.mem envUi = tBase :=
              rfl
            have h17 : (MiniExpr.var 17 : MiniExpr 24).eval cfg witBits s.mem envUi = ti := rfl
            have h18 : (MiniExpr.var 18 : MiniExpr 24).eval cfg witBits s.mem envUi = ui := rfl
            have hSSafe : sStrideE.safe cfg witBits s.mem envUi :=
              ⟨by simp [isMiniBinOp], h1W, hC5.1,
                by dsimp only [MiniExpr.eval]; rw [hC5.2]; exact hDW⟩
            have hSEv : sStrideE.eval cfg witBits s.mem envUi = 1 + bp.D := by
              dsimp only [sStrideE, MiniExpr.eval, miniBinEval]; rw [hC5.2]
            have h12 : (ti * tp.q + ui) * (1 + bp.D) < 2 ^ cfg.W := by omega
            have hEvMul1 : (MiniExpr.bin .mul (.var 17) (ttLoadT3 3)).eval
                cfg witBits s.mem envUi = ti * tp.q := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [h17, hT3.2]
            have hEvAdd : (MiniExpr.bin .add (MiniExpr.bin .mul (.var 17) (ttLoadT3 3))
                (.var 18)).eval cfg witBits s.mem envUi = ti * tp.q + ui := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [hEvMul1, h18]
            have hEvAdd0 : (MiniExpr.bin .add (.var 10) (ttLoadT3 7)).eval
                cfg witBits s.mem envUi = tBase + tp.coeffBits := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [h10, hT7.2]
            have hEvMul2 : (MiniExpr.bin .mul (MiniExpr.bin .add
                (MiniExpr.bin .mul (.var 17) (ttLoadT3 3)) (.var 18)) sStrideE).eval
                cfg witBits s.mem envUi = (ti * tp.q + ui) * (1 + bp.D) := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [hEvAdd, hSEv]
            have hSafe : slotOffE.safe cfg witBits s.mem envUi :=
              ⟨by simp [isMiniBinOp],
                ⟨by simp [isMiniBinOp], trivial, hT7.1,
                  by dsimp only [MiniBinSafe]; rw [h10, hT7.2]; omega⟩,
                ⟨by simp [isMiniBinOp],
                  ⟨by simp [isMiniBinOp],
                    ⟨by simp [isMiniBinOp], trivial, hT3.1, by
                      dsimp only [MiniBinSafe]; rw [h17, hT3.2]
                      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt hti)) hq2W⟩,
                    trivial,
                    by
                      dsimp only [MiniBinSafe]; rw [hEvMul1, h18]
                      exact lt_of_le_of_lt
                        (by have := Nat.mul_le_mul_right tp.q hti; rw [Nat.succ_mul] at this; omega)
                        hq2W⟩,
                  hSSafe,
                  by dsimp only [MiniBinSafe]; rw [hEvAdd, hSEv]; exact h12⟩,
                by dsimp only [MiniBinSafe]; rw [hEvAdd0, hEvMul2]; omega⟩
            have hmC : slotOffE.memCost ≤ 80 := by decide
            have hbdOff : 114 ≤ ttSlotInnerMem tp.csMemCap := by
              dsimp only [ttSlotInnerMem]; omega
            have hstep : ui * ttSlotInnerMem tp.csMemCap + 114 ≤
                (tp.q + 1) * ttSlotInnerMem tp.csMemCap :=
              tt_slot_inner_bd ui tp.q tp.csMemCap _ hui hbdOff
            have hbd := hBud s (ΔBase + ui * ttSlotInnerMem tp.csMemCap + 24) hf.2.2 (by omega)
            refine ⟨hf, hSafe, by omega⟩)
          (fun s s' ⟨l22, l23, hv, hfrS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            let envUi := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
              (if okB then 1 else 0) onesU scoreInit l22 l23
            have hT7 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 7) (by decide)
            have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
            have hC5 := ttLoadCfg_ok hm horigFp hFp hfr0 hf rfl (idx := 5) (by decide)
            change (ttLoadT3 7).safe cfg witBits s.mem envUi ∧
              (ttLoadT3 7).eval cfg witBits s.mem envUi = tp.coeffBits at hT7
            change (ttLoadT3 3).safe cfg witBits s.mem envUi ∧
              (ttLoadT3 3).eval cfg witBits s.mem envUi = tp.q at hT3
            change (ttLoadCfg 5).safe cfg witBits s.mem envUi ∧
              (ttLoadCfg 5).eval cfg witBits s.mem envUi = bp.D at hC5
            have hEv : slotOffE.eval cfg witBits s.mem envUi = slotOff := by
              dsimp only [slotOffE, sStrideE, MiniExpr.eval, miniBinEval, envUi, ttEnv]
              rw [hT7.2, hT3.2, hC5.2]; exact hSlotEq
            rw [hEv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmC : slotOffE.memCost ≤ 80 := by decide
            have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
              ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
                rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
            exact ⟨l23, t3SlotVecMemOk_frame_fp24 hm horigFp hv1Fp hv2Fp hfr' hv,
              hfrS', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
    let addE : MiniExpr 24 := .bin .add (.var 20) (.witBit (.var 22))
    have h2 : MiniStateOk lib addOnes cfg dataBits witBits S1 S2 16 :=
      miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
        (by have : addE.timeCost ≤ 11 := (by decide); omega)
        (miniStateOk_setVar (i := (20 : Fin 24)) (e := addE) (envOf := readEnv fp 24)
          (fun s ⟨l23, hv, hfrS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmC : addE.memCost ≤ 20 := by decide
            have hbdOff : 144 ≤ ttSlotInnerMem tp.csMemCap := by
              dsimp only [ttSlotInnerMem]; omega
            have hstep : ui * ttSlotInnerMem tp.csMemCap + 144 ≤
                (tp.q + 1) * ttSlotInnerMem tp.csMemCap :=
              tt_slot_inner_bd ui tp.q tp.csMemCap _ hui hbdOff
            have hbd := hBud s (ΔBase + ui * ttSlotInnerMem tp.csMemCap + 114) hf.2.2 (by omega)
            have h20 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
                (if okB then 1 else 0) onesU scoreInit slotOff l23 20 = onesU := rfl
            have h22 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
                (if okB then 1 else 0) onesU scoreInit slotOff l23 22 = slotOff := rfl
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, by
              dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
              simp only [h20, h22]; split_ifs <;> omega⟩,
              by omega⟩)
          (fun s s' ⟨l23, hv, hfrS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            let env1 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
              (if okB then 1 else 0) onesU scoreInit slotOff l23
            have h20 : env1 20 = onesU := rfl
            have h22 : env1 22 = slotOff := rfl
            have hEv : addE.eval cfg witBits s.mem env1 = onesU' := by
              dsimp only [addE, MiniExpr.eval, miniBinEval, onesU', onesU]
              simp only [h20, h22]
              rw [t3RowOnesPref_succ]; simp only [← Nat.add_assoc]; dsimp only [slotOff]
            rw [hEv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmC : addE.memCost ≤ 20 := by decide
            have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
              ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
                rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
            exact ⟨l23, t3SlotVecMemOk_frame_fp24 hm horigFp hv1Fp hv2Fp hfr' hv,
              hfrS', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
    let aCs : List (MiniExpr 24) :=
      [.var 0, .var 2, .var 14, .var 15, ttLoadT3 0, .var 17, .var 18, .var 22,
        ttLoadT3 9, ttLoadT3 10]
    have h3 : MiniStateOk lib callCs cfg dataBits witBits S2 S3
        (tp.csTimeCap + 60) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib) (c' := tp.csTimeCap + 60) (fun _ h => h)
        (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
        (i := 23) (argEs := aCs)
        (PreMem := T3CheckSlotPre cfg) (PostMem := T3CheckSlotPost cfg dataBits witBits)
        (MemExtra := fun args => args.getD 8 0) (TimeCost := fun args => args.getD 9 0)
        (maxExtra := tp.csMemCap) (maxTime := tp.csTimeCap) (envOf := readEnv fp 24) hCs
        (fun _ _ _ hfr hp => t3CheckSlotPre_frameFalse hfr hp)
        (fun _ _ _ _ _ _ h => t3CheckSlotPre_callPush h)
        (fun _ _ _ _ _ h01 _ hp => t3CheckSlotPost_frame h01 hp)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
        (fun s ⟨l23, hv, hfrS, hf⟩ => by
          have hT0 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 0) (by decide)
          have hT9 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 9) (by decide)
          have hT10 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 10) (by decide)
          have has : argsSafe cfg witBits s.mem (readEnv fp 24 s) aCs := by
            rw [miniFrameOk_readEnv_eq hf.1]
            exact ⟨trivial, trivial, trivial, trivial, hT0.1, trivial, trivial, trivial,
              hT9.1, hT10.1, trivial⟩
          have hevA : evalArgs cfg witBits s.mem (readEnv fp 24 s) aCs =
              [cfgPtr, xPtPtr, v1Ptr, v2Ptr, tp.b, ti, ui, slotOff, tp.csMemCap, tp.csTimeCap] :=
            by
            rw [miniFrameOk_readEnv_eq hf.1]
            dsimp only [aCs, evalArgs, List.map, ttEnv]
            rw [hT0.2, hT9.2, hT10.2]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at has hevA ⊢
          have hmS0 : T3MemOk cfg s.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
            t3MemOk_frame_fromOrig horigFp hfr0 hf.2.1 hm
          have hmA : argsMemCost aCs ≤ 100 := by decide
          have hbdOff : 144 ≤ ttSlotInnerMem tp.csMemCap := by
            dsimp only [ttSlotInnerMem]; omega
          have hstep : ui * ttSlotInnerMem tp.csMemCap + 144 ≤
              (tp.q + 1) * ttSlotInnerMem tp.csMemCap :=
            tt_slot_inner_bd ui tp.q tp.csMemCap _ hui hbdOff
          have hbd := hBud s (ΔBase + ui * ttSlotInnerMem tp.csMemCap + 144) hf.2.2 (by omega)
          refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]
            exact ⟨cfgPtr, xPtPtr, v1Ptr, v2Ptr, tp.b, ti, ui, slotOff, tp.csMemCap, tp.csTimeCap,
              bp, storedTbl, xPt, v1Fn, v2Fn, rfl, hbp, hmS0.1, hv, haE,
              by rw [← hqEq]; exact hti, by rw [← hqEq]; exact hui,
              hSlotD, hSlotH, hcsM, hcsT, htb⟩
          · rw [hevA]; exact le_rfl
          · rw [hevA]; exact le_rfl
          · rw [hevA]
            rw [show ([cfgPtr, xPtPtr, v1Ptr, v2Ptr, tp.b, ti, ui, slotOff,
              tp.csMemCap, tp.csTimeCap] : List ℕ).getD 8 0 = tp.csMemCap from rfl]
            omega)
        (fun s s' rv ⟨l23, hv, hfrS, hf⟩ hf' hfr' hpost => by
          rcases hpost with ⟨c', xP', v1P', v2P', b', ti', ui', sO', mC', tC',
            v', ha, hres, _, hspec⟩
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          have hT0 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 0) (by decide)
          have hT9 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 9) (by decide)
          have hT10 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 10) (by decide)
          have hevA : evalArgs cfg witBits s.mem
              (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap bp.irred bp.m tBase
                tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui (if okB then 1 else 0) onesU'
                scoreInit slotOff l23) aCs =
              [cfgPtr, xPtPtr, v1Ptr, v2Ptr, tp.b, ti, ui, slotOff, tp.csMemCap, tp.csTimeCap] :=
            by dsimp only [aCs, evalArgs, List.map, ttEnv]; rw [hT0.2, hT9.2, hT10.2]; rfl
          rw [hevA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          cases hres
          have hmS0 : T3MemOk cfg s.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
            t3MemOk_frame_fromOrig horigFp hfr0 hf.2.1 hm
          have hrv := hspec bp storedTbl xPt v1Fn v2Fn hbp hmS0.1 hv
            haE (by rw [← hqEq]; exact hti) (by rw [← hqEq]; exact hui) hSlotD hSlotH htb
          rw [hrv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hf'
          have hmA : argsMemCost aCs ≤ 100 := by decide
          have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
            ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
              rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
          exact ⟨t3SlotVecMemOk_frame_fp24 hm horigFp hv1Fp hv2Fp hfr' hv,
            hfrS', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))) hext
      have : argsTimeCost aCs ≤ 50 := by decide
      omega
    let updE : MiniExpr 24 := .bin .band (.var 19) (.var 23)
    have h4 : MiniStateOk lib updOkS cfg dataBits witBits S3 S4 16 :=
      miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
        (by have : updE.timeCost ≤ 11 := (by decide); omega)
        (miniStateOk_setVar (i := (19 : Fin 24)) (e := updE) (envOf := readEnv fp 24)
          (fun s ⟨hv, hfrS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmC : updE.memCost ≤ 20 := by decide
            have hbdOff : tp.csMemCap + 300 ≤ ttSlotInnerMem tp.csMemCap := by
              dsimp only [ttSlotInnerMem]; omega
            have hstep : ui * ttSlotInnerMem tp.csMemCap + (tp.csMemCap + 300) ≤
                (tp.q + 1) * ttSlotInnerMem tp.csMemCap :=
              tt_slot_inner_bd ui tp.q tp.csMemCap _ hui hbdOff
            have hbd := hBud s (ΔBase + ui * ttSlotInnerMem tp.csMemCap + tp.csMemCap + 300)
              hf.2.2 (add3_le_assoc ΔBase (ui * ttSlotInnerMem tp.csMemCap) tp.csMemCap 300 _ hstep)
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, by omega⟩)
          (fun s s' ⟨hv, hfrS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            let env3 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
              (if okB then 1 else 0) onesU' scoreInit slotOff
              (if t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
                tp.b ti ui slotOff then 1 else 0)
            have h19 : env3 19 = if okB then 1 else 0 := rfl
            have h23 : env3 23 = if t3CheckSlotSpec cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
                tp.b ti ui slotOff then 1 else 0 := rfl
            have hEv : updE.eval cfg witBits s.mem env3 = if okB' then 1 else 0 := by
              dsimp only [updE, MiniExpr.eval, miniBinEval, okB', okB]
              rw [h19, h23, t3_band_ite]
              apply t3_ite_bool_congr
              rw [t3RowSlotsOkPref_succ, Bool.and_assoc]
            rw [hEv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmC : updE.memCost ≤ 20 := by decide
            have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
              ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
                rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
            exact ⟨t3SlotVecMemOk_frame_fp24 hm horigFp hv1Fp hv2Fp hfr' hv,
              hfrS', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
    let incE : MiniExpr 24 := .bin .add (.var 18) (.const 1)
    have h5 : MiniStateOk lib incUi cfg dataBits witBits S4
        (fun s => ∃ l22 l23,
          T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
          MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti (ui + 1)
              (if okB' then 1 else 0) onesU' scoreInit l22 l23)
            vs cs (ΔBase + (ui + 1) * ttSlotInnerMem tp.csMemCap) s) 16 :=
      miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
        (by have : incE.timeCost ≤ 11 := (by decide); omega)
        (miniStateOk_setVar (i := (18 : Fin 24)) (e := incE) (envOf := readEnv fp 24)
          (fun s ⟨hv, hfrS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmC : incE.memCost ≤ 20 := by decide
            have hbdOff : tp.csMemCap + 330 ≤ ttSlotInnerMem tp.csMemCap := by
              dsimp only [ttSlotInnerMem]; omega
            have hstep : ui * ttSlotInnerMem tp.csMemCap + (tp.csMemCap + 330) ≤
                (tp.q + 1) * ttSlotInnerMem tp.csMemCap :=
              tt_slot_inner_bd ui tp.q tp.csMemCap _ hui hbdOff
            have hbd := hBud s (ΔBase + ui * ttSlotInnerMem tp.csMemCap + tp.csMemCap + 330)
              hf.2.2 (add3_le_assoc ΔBase (ui * ttSlotInnerMem tp.csMemCap) tp.csMemCap 330 _ hstep)
            have h18 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
                (if okB' then 1 else 0) onesU' scoreInit slotOff (if slotBitB then 1 else 0) 18 =
                ui := rfl
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [h18]; omega⟩,
              by omega⟩)
          (fun s s' ⟨hv, hfrS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            rw [show incE.eval cfg witBits s.mem _ = ui + 1 from rfl,
              ttEnv_upd.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmC : incE.memCost ≤ 20 := by decide
            have hstep : ΔBase + ui * ttSlotInnerMem tp.csMemCap + tp.csMemCap + 330 +
                incE.memCost + 10 ≤ ΔBase + (ui + 1) * ttSlotInnerMem tp.csMemCap := by
              have hbdOff : tp.csMemCap + 330 + incE.memCost + 10 ≤
                  ttSlotInnerMem tp.csMemCap := by
                dsimp only [ttSlotInnerMem]; omega
              have hmul : (ui + 1) * ttSlotInnerMem tp.csMemCap =
                  ui * ttSlotInnerMem tp.csMemCap + ttSlotInnerMem tp.csMemCap :=
                Nat.succ_mul _ _
              exact add4_le_assoc ΔBase (ui * ttSlotInnerMem tp.csMemCap) tp.csMemCap 330
                (incE.memCost + 10) _ (by rw [hmul]; omega)
            have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
              ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
                rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
            exact ⟨slotOff, if slotBitB then 1 else 0,
              t3SlotVecMemOk_frame_fp24 hm horigFp hv1Fp hv2Fp hfr' hv,
              hfrS', hf'.1, hf'.2.1, le_trans hf'.2.2 (Nat.add_le_add_left hstep s0.mem.length)⟩))
    let hAll : MiniStateOk lib
        (seqMini setSOff (seqMini addOnes (seqMini callCs (seqMini updOkS incUi))))
        cfg dataBits witBits (BodyPreAt ui)
        (fun s => ∃ l22 l23,
          T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
          MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti (ui + 1)
              (if okB' then 1 else 0) onesU' scoreInit l22 l23)
            vs cs (ΔBase + (ui + 1) * ttSlotInnerMem tp.csMemCap) s)
        (ttSlotInnerTime tp.csTimeCap) :=
      miniStateOk_mono (c' := ttSlotInnerTime tp.csTimeCap) (fun _ h => h) (fun _ h => h)
        (by dsimp only [ttSlotInnerTime]
            have : (0 : ℕ) ≤ tp.csTimeCap := Nat.zero_le _
            omega)
        (miniStateOk_seq h1 (miniStateOk_seq h2 (miniStateOk_seq h3 (miniStateOk_seq h4 h5))))
    exact fun {_} hext => hAll hext
  let condU : MiniExpr 24 := .bin .lt (.var 18) (ttLoadT3 3)
  let hW : MiniExecBlockOk lib loopUi cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condU.timeCost + ttSlotInnerTime tp.csTimeCap + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 24) condU
      (ttSlotInnerTime tp.csTimeCap) vs cs
      (fun s ⟨ui, l22, l23, hui, hv, hfrS, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
        have hmc : condU.memCost ≤ 24 := by decide
        have h1Mem : ui * ttSlotInnerMem tp.csMemCap + 36 ≤
            ui * ttSlotInnerMem tp.csMemCap + ttSlotInnerMem tp.csMemCap := by
          dsimp only [ttSlotInnerMem]; omega
        have h2Mem : (ui + 1) * ttSlotInnerMem tp.csMemCap ≤
            (tp.q + 1) * ttSlotInnerMem tp.csMemCap :=
          Nat.mul_le_mul_right _ (by omega)
        have hstep : ui * ttSlotInnerMem tp.csMemCap + 36 ≤
            (tp.q + 1) * ttSlotInnerMem tp.csMemCap := by
          rw [Nat.succ_mul] at h2Mem; exact le_trans h1Mem h2Mem
        have hbd := hBud s (ΔBase + ui * ttSlotInnerMem tp.csMemCap) hf.2.2 (by omega)
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, hT3.1, trivial⟩, by omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW
          ⟨ui, hui, l22, l23, hv, hfrS, hf⟩ hcontW => by
        have hvar0 : Var msW = tp.q - ui := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter ui hui hextW hcW hrelW hlenW hpcW ⟨l22, l23, hv, hfrS, hf⟩
          fun s1 hpc1 ⟨l22', l23', hv', hfrS', hf1⟩ => by
            have hvar1 : Var s1 = tp.q - (ui + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            exact hcontW s1 hpc1 ⟨⟨ui + 1, l22', l23', hui, hv', hfrS', hf1⟩,
              by rw [hvar1, hvar0]; omega⟩)
      (fun s s1 ⟨ui, l22, l23, hui, hv, hfrS, hf⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
        have hge : tp.q ≤ ui := by
          dsimp only [condU, MiniExpr.eval, miniBinEval] at hcz
          rw [hT3.2] at hcz; change (if ui < tp.q then 1 else 0) = 0 at hcz
          by_contra hn; simp [show ui < tp.q by omega] at hcz
        have heq : ui = tp.q := by omega
        subst heq
        have hmc : condU.memCost ≤ 24 := by decide
        have hstep : tp.q * ttSlotInnerMem tp.csMemCap + condU.memCost ≤
            (tp.q + 1) * ttSlotInnerMem tp.csMemCap := by
          have hmul := Nat.succ_mul tp.q (ttSlotInnerMem tp.csMemCap)
          rw [hmul]; dsimp only [ttSlotInnerMem]; omega
        have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s1 :=
          ⟨le_trans hfrS.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrS.1) (fun f => f) hne, hfrS.2 a ha hnot hne]⟩
        exact ⟨l22, l23, t3SlotVecMemOk_frame hfr (fun _ _ h => h) hv,
          hfrS', hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
      (fun s s1 ⟨ui, l22, l23, hui, hv, hfrS, hf⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
        have hlt : ui < tp.q := by
          dsimp only [condU, MiniExpr.eval, miniBinEval] at hcnz
          rw [hT3.2] at hcnz; change (if ui < tp.q then 1 else 0) ≠ 0 at hcnz
          by_contra hn; exact hcnz (if_neg hn)
        have hmc : condU.memCost ≤ 24 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s1 :=
          ⟨le_trans hfrS.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrS.1) (fun f => f) hne, hfrS.2 a ha hnot hne]⟩
        exact ⟨⟨ui, hlt, l22, l23, t3SlotVecMemOk_frame hfr (fun _ _ h => h) hv,
          hfrS', hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨ui, _, _, hui, _, _, hf⟩ => by
        have hstep : ui * ttSlotInnerMem tp.csMemCap ≤ (tp.q + 1) * ttSlotInnerMem tp.csMemCap :=
          Nat.mul_le_mul_right _ (by omega)
        have hbd := hBud s' (ΔBase + ui * ttSlotInnerMem tp.csMemCap) hf.2.2 (by omega)
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p ⟨ui, hui, l22, l23, hv, hfrS, hf⟩ =>
        ⟨ui, hui, l22, l23, hv, hfrS, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨ui, l22, l23, hui, hv, hfrS, hf⟩ =>
        ⟨ui, l22, l23, hui, hv, hfrS, frameInv_with_pc p hf⟩)
      (fun _ p ⟨l22, l23, hv, hfrS, hf⟩ => ⟨l22, l23, hv, hfrS, frameInv_with_pc p hf⟩)
      (fun s ⟨ui, hui, _, _, _, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hui)
  have hPre : ∀ s, T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti 0
          (if okInitB then 1 else 0) onesInit scoreInit l22Init l23Init)
        vs cs ΔBase s → Inv s := by
    intro s ⟨hv, hfrS, hf⟩
    exact ⟨0, l22Init, l23Init, Nat.zero_le _, hv, hfrS,
      by simpa [t3RowSlotsOkPref, t3RowOnesPref] using hf⟩
  have hCostMono : ∀ s, T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti 0
          (if okInitB then 1 else 0) onesInit scoreInit l22Init l23Init)
        vs cs ΔBase s →
      (Var s + 1) * (condU.timeCost + ttSlotInnerTime tp.csTimeCap + 2) ≤
        (tp.q + 1) * (ttSlotInnerTime tp.csTimeCap + 20) := by
    intro s ⟨_, _, hf⟩
    have hvar : Var s = tp.q := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
    have hct : condU.timeCost ≤ 16 := by decide
    rw [hvar]; exact Nat.mul_le_mul_left _ (by omega)
  intro _ hext
  exact miniBlockOkFor_mono (_dataBits := dataBits) (_witBits := witBits)
    (Pre := Inv) (Post := fun _ s' => PostLoop s')
    hPre (fun _ _ _ h => h) hCostMono (hW hext)

private theorem ttSlotOuterLoop_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 sStart : MiniState}
    {vs cs : List ℕ} {cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap : ℕ}
    {tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv uiInit scoreInit l22Init l23Init : ℕ}
    {okInitB : Bool} {ΔBase : ℕ} {bp : BStarParams} {tp : T3Params}
    {storedTbl : Array (Array Bool)} {xPt v1Fn v2Fn : ℕ → ℕ} {csOff : ℕ}
    (hCs : MiniSubSpec
      (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
      lib csOff cfg dataBits witBits (T3CheckSlotPre cfg) (T3CheckSlotPost cfg dataBits witBits)
      (fun args => args.getD 8 0) (fun args => args.getD 9 0))
    (hbp : bp.Valid cfg) (htv : tp.Valid cfg bp) (hcv : tp.CapsValid bp)
    (hm : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt)
    (horigFp : orig.mem.length ≤ fp)
    (hFp : cfg.minAddr ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (htr : trialIdx < tp.T)
    (htBaseEq : tBase = wOff + tp.T + trialIdx * tp.trialStride)
    (hwW : wOff + tp.T + tp.T * tp.trialStride + 2 * bp.hIdx < 2 ^ cfg.W)
    (htb : BStarTableOk bp storedTbl)
    (hv1Fp : fp + 24 ≤ v1Ptr) (hv2Fp : fp + 24 ≤ v2Ptr)
    (hBud : ∀ (s : MiniState) (Δ : ℕ), s.mem.length ≤ s0.mem.length + Δ →
      Δ ≤ ΔBase + tp.q * ttSlotOuterMem tp.q tp.csMemCap →
      s.mem.length + tp.csMemCap + 240 ≤ cfg.maxMem) :
    let sStrideE : MiniExpr 24 := .bin .add (.const 1) (ttLoadCfg 5)
    let slotOffE : MiniExpr 24 :=
      .bin .add (.bin .add (.var 10) (ttLoadT3 7))
        (.bin .mul (.bin .add (.bin .mul (.var 17) (ttLoadT3 3)) (.var 18)) sStrideE)
    let setSOff := seqMini (slotOffE.compile 0) (setLocalProg 0 22)
    let addOnes := seqMini
      ((MiniExpr.bin .add (.var 20) (.witBit (.var 22)) : MiniExpr 24).compile 0)
      (setLocalProg 0 20)
    let callCs := seqMini
      (compileArgs 0 ([.var 0, .var 2, .var 14, .var 15, ttLoadT3 0, .var 17, .var 18, .var 22,
        ttLoadT3 9, ttLoadT3 10] : List (MiniExpr 24)))
      (seqMini [⟨.call, csOff⟩] (setLocalProg 0 23))
    let updOkS := seqMini
      ((MiniExpr.bin .band (.var 19) (.var 23) : MiniExpr 24).compile 0)
      (setLocalProg 0 19)
    let incUi := seqMini ((MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 24).compile 0)
      (setLocalProg 0 18)
    let loopUi := whileMini ((MiniExpr.bin .lt (.var 18) (ttLoadT3 3) : MiniExpr 24).compile 0)
      (seqMini setSOff (seqMini addOnes (seqMini callCs (seqMini updOkS incUi))))
    let initUi := seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 18)
    let incTi := seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
      (setLocalProg 0 17)
    let loopSlots := whileMini ((MiniExpr.bin .lt (.var 17) (ttLoadT3 3) : MiniExpr 24).compile 0)
      (seqMini initUi (seqMini loopUi incTi))
    MiniStateOk lib loopSlots cfg dataBits witBits
      (fun s => T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 uiInit
            (if okInitB then 1 else 0) 0 scoreInit l22Init l23Init)
          vs cs ΔBase s)
      (fun s => ∃ ui l22 l23,
        T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
            (if (okInitB && t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
                tp.b tp.q tBase tp.coeffBits (1 + bp.D) tp.q) then 1 else 0)
            (t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q tp.q)
            scoreInit l22 l23)
          vs cs (ΔBase + (tp.q + 1) * ttSlotOuterMem tp.q tp.csMemCap) s)
      ((tp.q + 1) * (ttSlotOuterTime tp.q tp.csTimeCap + 20)) := by
  intro sStrideE slotOffE setSOff addOnes callCs updOkS incUi loopUi initUi incTi loopSlots
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hqW : tp.q < 2 ^ cfg.W := by have := htv.2.2.2.2.2.2.2.1; omega
  let Inv : MiniState → Prop := fun s =>
    ∃ ti ui l22 l23, ti ≤ tp.q ∧
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
          (if (okInitB && t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
              tp.b tp.q tBase tp.coeffBits (1 + bp.D) ti) then 1 else 0)
          (t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q ti)
          scoreInit l22 l23)
        vs cs (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap) s
  let BodyPreAt : ℕ → MiniState → Prop := fun ti s =>
    ∃ ui l22 l23,
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti ui
          (if (okInitB && t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
              tp.b tp.q tBase tp.coeffBits (1 + bp.D) ti) then 1 else 0)
          (t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q ti)
          scoreInit l22 l23)
        vs cs (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap + 24) s
  let BodyPre : MiniState → Prop := fun s => ∃ ti, ti < tp.q ∧ BodyPreAt ti s
  let PostLoop : MiniState → Prop := fun s =>
    ∃ ui l22 l23,
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
          (if (okInitB && t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
              tp.b tp.q tBase tp.coeffBits (1 + bp.D) tp.q) then 1 else 0)
          (t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q tp.q)
          scoreInit l22 l23)
        vs cs (ΔBase + (tp.q + 1) * ttSlotOuterMem tp.q tp.csMemCap) s
  let Var : MiniState → ℕ := fun s => tp.q - readEnv fp 24 s 17
  have hIter : ∀ ti, ti < tp.q →
      MiniStateOk lib (seqMini initUi (seqMini loopUi incTi)) cfg dataBits witBits
        (BodyPreAt ti)
        (fun s => ∃ ui l22 l23,
          T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
          MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv (ti + 1) ui
              (if (okInitB && t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
                  tp.b tp.q tBase tp.coeffBits (1 + bp.D) (ti + 1)) then 1 else 0)
              (t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q (ti + 1))
              scoreInit l22 l23)
            vs cs (ΔBase + (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap) s)
        (ttSlotOuterTime tp.q tp.csTimeCap) := by
    intro ti hti
    let okT := okInitB && t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
      tp.b tp.q tBase tp.coeffBits (1 + bp.D) ti
    let onesT := t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q ti
    have hOnesBnd : onesT + tp.q ≤ tp.q * tp.q := by
      have h1 := t3AllOnesPref_le witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q ti
      have h2 : (ti + 1) * tp.q ≤ tp.q * tp.q := Nat.mul_le_mul_right _ hti
      dsimp only [onesT]; rw [Nat.succ_mul] at h2; omega
    let S1 : MiniState → Prop := fun s =>
      ∃ l22 l23,
        T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti 0
            (if okT then 1 else 0) onesT scoreInit l22 l23)
          vs cs (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap + 36) s
    let rowBase := tBase + tp.coeffBits + ti * tp.q * (1 + bp.D)
    let okT' := okInitB && t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
      tp.b tp.q tBase tp.coeffBits (1 + bp.D) (ti + 1)
    let onesT' := t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q (ti + 1)
    let S2 : MiniState → Prop := fun s =>
      ∃ l22 l23,
        T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti tp.q
            (if okT' then 1 else 0) onesT' scoreInit l22 l23)
          vs cs (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap + 36 +
            (tp.q + 1) * ttSlotInnerMem tp.csMemCap) s
    have h1 : MiniStateOk lib initUi cfg dataBits witBits (BodyPreAt ti) S1 10 :=
      miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := (18 : Fin 24)) (e := (.const 0 : MiniExpr 24))
          (envOf := readEnv fp 24)
          (fun s ⟨ui, l22, l23, hv, hfrS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hstep : ti * ttSlotOuterMem tp.q tp.csMemCap + 40 ≤
                tp.q * ttSlotOuterMem tp.q tp.csMemCap := by
              have h1 : (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap ≤
                  tp.q * ttSlotOuterMem tp.q tp.csMemCap := Nat.mul_le_mul_right _ hti
              have hmul : (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap =
                  ti * ttSlotOuterMem tp.q tp.csMemCap + ttSlotOuterMem tp.q tp.csMemCap :=
                Nat.succ_mul _ _
              have h40 : 40 ≤ ttSlotOuterMem tp.q tp.csMemCap := by
                dsimp only [ttSlotOuterMem]; omega
              omega
            have hbd := hBud s (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap + 24) hf.2.2
              (by omega)
            refine ⟨hf, Nat.two_pow_pos _, by
              change s.mem.length + 2 + 14 ≤ cfg.maxMem
              have : 16 ≤ ttSlotInnerMem tp.csMemCap := by dsimp only [ttSlotInnerMem]; omega
              omega⟩)
          (fun s s' ⟨ui, l22, l23, hv, hfrS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
              ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
                rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
            exact ⟨l22, l23, t3SlotVecMemOk_frame_fp24 hm horigFp hv1Fp hv2Fp hfr' hv,
              hfrS', hf'.1, hf'.2.1, by
                have := hf'.2.2; change _ ≤ _ + 24 + 2 + 10 at this; omega⟩))
    have h2 : MiniStateOk lib loopUi cfg dataBits witBits S1 S2
        ((tp.q + 1) * (ttSlotInnerTime tp.csTimeCap + 20)) := by
      intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc' ⟨l22, l23, hv, hfrS, hf⟩ hcont'
      have hInner : MiniStateOk lib loopUi cfg dataBits witBits
          (fun s => T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
            MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
            FrameInv cfg Mut dataBits witBits fp 24 s0
              (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti 0
                (if okT then 1 else 0) onesT scoreInit l22 l23)
              vs cs (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap + 36) s)
          (fun s => ∃ l22' l23',
            T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
            MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
            FrameInv cfg Mut dataBits witBits fp 24 s0
              (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti tp.q
                (if (okT && t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
                    tp.b tp.q rowBase (1 + bp.D) ti tp.q) then 1 else 0)
                (onesT + t3RowOnesPref witBits cfg.wLen rowBase (1 + bp.D) tp.q)
                scoreInit l22' l23')
              vs cs (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap + 36 +
                (tp.q + 1) * ttSlotInnerMem tp.csMemCap) s)
          ((tp.q + 1) * (ttSlotInnerTime tp.csTimeCap + 20)) :=
        ttSlotInnerLoop_execOk (sStart := sStart) (vs := vs) (cs := cs)
        (cfgPtr := cfgPtr) (t3Ptr := t3Ptr) (xPtPtr := xPtPtr) (trialIdx := trialIdx)
        (wOff := wOff) (reply := reply) (memCap := memCap) (timeCap := timeCap)
        (tBase := tBase) (tDataOff := tDataOff) (aVal := aVal) (cPtr := cPtr)
        (v1Ptr := v1Ptr) (v2Ptr := v2Ptr) (aSqInv := aSqInv) (ti := ti)
        (scoreInit := scoreInit) (l22Init := l22) (l23Init := l23)
        (okInitB := okT) (onesInit := onesT)
        (ΔBase := ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap + 36)
        (xPt := xPt) (v1Fn := v1Fn) (v2Fn := v2Fn) hCs hbp htv hcv hm horigFp hFp hfr0 hti htr
        htBaseEq hwW hOnesBnd htb hv1Fp hv2Fp
        (fun s Δ hlen hΔ => by
          have hstep : ti * ttSlotOuterMem tp.q tp.csMemCap + 36 +
              (tp.q + 1) * ttSlotInnerMem tp.csMemCap ≤
              tp.q * ttSlotOuterMem tp.q tp.csMemCap := by
            have h1 : (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap ≤
                tp.q * ttSlotOuterMem tp.q tp.csMemCap := Nat.mul_le_mul_right _ hti
            have hmul : (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap =
                ti * ttSlotOuterMem tp.q tp.csMemCap + ttSlotOuterMem tp.q tp.csMemCap :=
              Nat.succ_mul _ _
            have h36 : 36 + (tp.q + 1) * ttSlotInnerMem tp.csMemCap ≤
                ttSlotOuterMem tp.q tp.csMemCap := by dsimp only [ttSlotOuterMem]; omega
            omega
          exact hBud s Δ hlen (by omega))
      exact hInner he' hc' hrel' hlen' hpc' ⟨hv, hfrS, hf⟩
        fun s' hpc1 ⟨l22', l23', hv', hfrS', hf1⟩ =>
        by
          have hOkEq : (okT && t3RowSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
              tp.b tp.q rowBase (1 + bp.D) ti tp.q) = okT' := by
            dsimp only [okT', okT, rowBase]
            rw [t3AllSlotsOkPref_succ, Bool.and_assoc]
          have hOnesEq : onesT + t3RowOnesPref witBits cfg.wLen rowBase (1 + bp.D) tp.q =
              onesT' := by
            dsimp only [onesT', onesT, rowBase]; rw [t3AllOnesPref_succ]
          rw [hOkEq, hOnesEq] at hf1
          exact hcont' s' hpc1 ⟨l22', l23', hv', hfrS', hf1⟩
    let incE : MiniExpr 24 := .bin .add (.var 17) (.const 1)
    have h3 : MiniStateOk lib incTi cfg dataBits witBits S2
        (fun s => ∃ ui l22 l23,
          T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
          MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv (ti + 1) ui
              (if okT' then 1 else 0) onesT' scoreInit l22 l23)
            vs cs (ΔBase + (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap) s) 16 :=
      miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
        (by have : incE.timeCost ≤ 11 := (by decide); omega)
        (miniStateOk_setVar (i := (17 : Fin 24)) (e := incE) (envOf := readEnv fp 24)
          (fun s ⟨l22, l23, hv, hfrS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmC : incE.memCost ≤ 20 := by decide
            have hstep : ti * ttSlotOuterMem tp.q tp.csMemCap + 36 +
                (tp.q + 1) * ttSlotInnerMem tp.csMemCap + 40 ≤
                tp.q * ttSlotOuterMem tp.q tp.csMemCap := by
              have h1 : (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap ≤
                  tp.q * ttSlotOuterMem tp.q tp.csMemCap := Nat.mul_le_mul_right _ hti
              have hmul : (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap =
                  ti * ttSlotOuterMem tp.q tp.csMemCap + ttSlotOuterMem tp.q tp.csMemCap :=
                Nat.succ_mul _ _
              have h76 : 36 + (tp.q + 1) * ttSlotInnerMem tp.csMemCap + 40 ≤
                  ttSlotOuterMem tp.q tp.csMemCap := by dsimp only [ttSlotOuterMem]; omega
              omega
            have hbd := hBud s (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap + 36 +
              (tp.q + 1) * ttSlotInnerMem tp.csMemCap) hf.2.2 (by omega)
            have h17 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti tp.q
                (if okT' then 1 else 0) onesT' scoreInit l22 l23 17 = ti := rfl
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [h17]; omega⟩, by
              have : 24 ≤ tp.csMemCap + 160 := by omega
              omega⟩)
          (fun s s' ⟨l22, l23, hv, hfrS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            rw [show incE.eval cfg witBits s.mem _ = ti + 1 from rfl,
              ttEnv_upd.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmC : incE.memCost ≤ 20 := by decide
            have hstep : ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap + 36 +
                (tp.q + 1) * ttSlotInnerMem tp.csMemCap + incE.memCost + 10 ≤
                ΔBase + (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap := by
              have hmul : (ti + 1) * ttSlotOuterMem tp.q tp.csMemCap =
                  ti * ttSlotOuterMem tp.q tp.csMemCap + ttSlotOuterMem tp.q tp.csMemCap :=
                Nat.succ_mul _ _
              have h66 : 36 + (tp.q + 1) * ttSlotInnerMem tp.csMemCap + 30 ≤
                  ttSlotOuterMem tp.q tp.csMemCap := by dsimp only [ttSlotOuterMem]; omega
              omega
            have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
              ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
                rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
            exact ⟨tp.q, l22, l23, t3SlotVecMemOk_frame_fp24 hm horigFp hv1Fp hv2Fp hfr' hv,
              hfrS', hf'.1, hf'.2.1,
              Nat.le_trans hf'.2.2 (Nat.add_le_add_left hstep _)⟩))
    intro code hext
    exact (miniStateOk_mono (c' := ttSlotOuterTime tp.q tp.csTimeCap) (fun _ h => h)
      (fun _ h => by dsimp only [okT', onesT'] at h; exact h)
      (by dsimp only [ttSlotOuterTime]; omega)
      (miniStateOk_seq h1 (miniStateOk_seq h2 h3))) hext
  let condT : MiniExpr 24 := .bin .lt (.var 17) (ttLoadT3 3)
  let hW : MiniExecBlockOk lib loopSlots cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condT.timeCost + ttSlotOuterTime tp.q tp.csTimeCap + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 24) condT
      (ttSlotOuterTime tp.q tp.csTimeCap) vs cs
      (fun s ⟨ti, ui, l22, l23, hti, hv, hfrS, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
        have hmc : condT.memCost ≤ 24 := by decide
        have h1 := Nat.mul_le_mul_right (ttSlotOuterMem tp.q tp.csMemCap) hti
        have hbd := hBud s (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap) hf.2.2 (by omega)
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, hT3.1, trivial⟩, by omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW
          ⟨ti, hti, ui, l22, l23, hv, hfrS, hf⟩ hcontW => by
        have hvar0 : Var msW = tp.q - ti := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter ti hti hextW hcW hrelW hlenW hpcW ⟨ui, l22, l23, hv, hfrS, hf⟩
          fun s1 hpc1 ⟨ui', l22', l23', hv', hfrS', hf1⟩ => by
            have hvar1 : Var s1 = tp.q - (ti + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            exact hcontW s1 hpc1 ⟨⟨ti + 1, ui', l22', l23', hti, hv', hfrS', hf1⟩,
              by rw [hvar1, hvar0]; omega⟩)
      (fun s s1 ⟨ti, ui, l22, l23, hti, hv, hfrS, hf⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
        have hge : tp.q ≤ ti := by
          dsimp only [condT, MiniExpr.eval, miniBinEval] at hcz
          rw [hT3.2] at hcz; change (if ti < tp.q then 1 else 0) = 0 at hcz
          by_contra hn; simp [show ti < tp.q by omega] at hcz
        have heq : ti = tp.q := by omega
        subst heq
        have hmc : condT.memCost ≤ 24 := by decide
        have hstep : tp.q * ttSlotOuterMem tp.q tp.csMemCap + condT.memCost ≤
            (tp.q + 1) * ttSlotOuterMem tp.q tp.csMemCap := by
          have hmul : (tp.q + 1) * ttSlotOuterMem tp.q tp.csMemCap =
              tp.q * ttSlotOuterMem tp.q tp.csMemCap + ttSlotOuterMem tp.q tp.csMemCap :=
            Nat.succ_mul _ _
          rw [hmul]; dsimp only [ttSlotOuterMem]; omega
        have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s1 :=
          ⟨le_trans hfrS.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrS.1) (fun f => f) hne, hfrS.2 a ha hnot hne]⟩
        exact ⟨ui, l22, l23, t3SlotVecMemOk_frame hfr (fun _ _ h => h) hv,
          hfrS', hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩)
      (fun s s1 ⟨ti, ui, l22, l23, hti, hv, hfrS, hf⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
        have hlt : ti < tp.q := by
          dsimp only [condT, MiniExpr.eval, miniBinEval] at hcnz
          rw [hT3.2] at hcnz; change (if ti < tp.q then 1 else 0) ≠ 0 at hcnz
          by_contra hn; exact hcnz (if_neg hn)
        have hmc : condT.memCost ≤ 24 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s1 :=
          ⟨le_trans hfrS.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrS.1) (fun f => f) hne, hfrS.2 a ha hnot hne]⟩
        exact ⟨⟨ti, hlt, ui, l22, l23, t3SlotVecMemOk_frame hfr (fun _ _ h => h) hv,
          hfrS', hfs, memFrame_false_to_frameMut hf.2.1 hfr, by have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨ti, _, _, _, hti, _, _, hf⟩ => by
        have hstep : ti * ttSlotOuterMem tp.q tp.csMemCap ≤
            tp.q * ttSlotOuterMem tp.q tp.csMemCap :=
          Nat.mul_le_mul_right _ hti
        have hbd := hBud s' (ΔBase + ti * ttSlotOuterMem tp.q tp.csMemCap) hf.2.2 (by omega)
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p ⟨ti, hti, ui, l22, l23, hv, hfrS, hf⟩ =>
        ⟨ti, hti, ui, l22, l23, hv, hfrS, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨ti, ui, l22, l23, hti, hv, hfrS, hf⟩ =>
        ⟨ti, ui, l22, l23, hti, hv, hfrS, frameInv_with_pc p hf⟩)
      (fun _ p ⟨ui, l22, l23, hv, hfrS, hf⟩ => ⟨ui, l22, l23, hv, hfrS, frameInv_with_pc p hf⟩)
      (fun s ⟨ti, hti, _, _, _, _, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hti)
  have hPre : ∀ s, T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 uiInit
          (if okInitB then 1 else 0) 0 scoreInit l22Init l23Init)
        vs cs ΔBase s → Inv s := by
    intro s ⟨hv, hfrS, hf⟩
    exact ⟨0, uiInit, l22Init, l23Init, Nat.zero_le _, hv, hfrS,
      by simpa [t3AllSlotsOkPref, t3AllOnesPref] using hf⟩
  have hCostMono : ∀ s, T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 uiInit
          (if okInitB then 1 else 0) 0 scoreInit l22Init l23Init)
        vs cs ΔBase s →
      (Var s + 1) * (condT.timeCost + ttSlotOuterTime tp.q tp.csTimeCap + 2) ≤
        (tp.q + 1) * (ttSlotOuterTime tp.q tp.csTimeCap + 20) := by
    intro s ⟨_, _, hf⟩
    have hvar : Var s = tp.q := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
    have hct : condT.timeCost ≤ 16 := by decide
    rw [hvar]; exact Nat.mul_le_mul_left _ (by omega)
  intro _ hext
  exact miniBlockOkFor_mono (_dataBits := dataBits) (_witBits := witBits)
    (Pre := Inv) (Post := fun _ s' => PostLoop s')
    hPre (fun _ _ _ h => h) hCostMono (hW hext)

private theorem ttScoreLoop_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp : ℕ} {orig s0 sStart : MiniState}
    {vs cs : List ℕ} {cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap : ℕ}
    {tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv uiInit okVal onesVal l22Init l23Init : ℕ}
    {ΔBase : ℕ} {bp : BStarParams} {tp : T3Params}
    {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ} {srOff : ℕ}
    (hSr : MiniSubSpec
      (t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)
      lib srOff cfg dataBits witBits (T3ScoreRowPre cfg) (T3ScoreRowPost cfg witBits)
      (fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
      (fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0)))
    (hbp : bp.Valid cfg) (htv : tp.Valid cfg bp)
    (hm : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt)
    (horigFp : orig.mem.length ≤ fp)
    (hFp : cfg.minAddr ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    (hcFp : fp + 24 ≤ cPtr) (_hcLen : cPtr + (tp.degBound + 1) ≤ sStart.mem.length)
    (hcW : cPtr + (tp.degBound + 1) < 2 ^ cfg.W)
    (htr : trialIdx < tp.T) (htBaseEq : tBase = wOff + tp.T + trialIdx * tp.trialStride)
    (hwW : wOff + tp.T + tp.T * tp.trialStride + 2 * bp.hIdx < 2 ^ cfg.W)
    (hcVals : ∀ j, j < tp.degBound + 1 → cPtr + j < sStart.mem.length ∧ cPtr + j ≠ cfg.M ∧
      sStart.mem.getD (cPtr + j) 0 =
        readFieldElem bp.m (fun i => if i < cfg.wLen then witBits i else false)
          (tBase + j * bp.m))
    (hBud : ∀ (s : MiniState) (Δ : ℕ), s.mem.length ≤ s0.mem.length + Δ →
      Δ ≤ ΔBase + tp.q * ttScoreStepMem bp.m tp.q tp.degBound →
      s.mem.length + srMem bp.m tp.q (tp.degBound + 1) + 120 ≤ cfg.maxMem) :
    let wfClip : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
    let coeffs := (List.range (tp.degBound + 1)).map fun c =>
      readFieldElem bp.m wfClip (tBase + c * bp.m)
    let lenE : MiniExpr 24 := .bin .add (ttLoadT3 1) (.const 1)
    let sStrideE : MiniExpr 24 := .bin .add (.const 1) (ttLoadCfg 5)
    let rowBaseE : MiniExpr 24 :=
      .bin .add (.bin .add (.var 10) (ttLoadT3 7))
        (.bin .mul (.bin .mul (.var 17) (ttLoadT3 3)) sStrideE)
    let setRBase := seqMini (rowBaseE.compile 0) (setLocalProg 0 22)
    let callSr := seqMini
      (compileArgs 0 ([.var 8, .var 9, ttLoadT3 3, .var 13, lenE, .var 17, .var 22, sStrideE] :
        List (MiniExpr 24)))
      (seqMini [⟨.call, srOff⟩] (setLocalProg 0 23))
    let addScore := seqMini ((MiniExpr.bin .add (.var 21) (.var 23) : MiniExpr 24).compile 0)
      (setLocalProg 0 21)
    let incTi := seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
      (setLocalProg 0 17)
    let loopScore := whileMini ((MiniExpr.bin .lt (.var 17) (ttLoadT3 3) : MiniExpr 24).compile 0)
      (seqMini setRBase (seqMini callSr (seqMini addScore incTi)))
    MiniStateOk lib loopScore cfg dataBits witBits
      (fun s => MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 uiInit
            okVal onesVal 0 l22Init l23Init)
          vs cs ΔBase s)
      (fun s => ∃ l22 l23,
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q uiInit
            okVal onesVal
            (t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen tBase tp.coeffBits
              (1 + bp.D) tp.q)
            l22 l23)
          vs cs (ΔBase + (tp.q + 1) * ttScoreStepMem bp.m tp.q tp.degBound) s)
      ((tp.q + 1) * (ttScoreStepTime bp.m tp.q tp.degBound + 20)) := by
  intro wfClip coeffs lenE sStrideE rowBaseE setRBase callSr addScore incTi loopScore
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hqEq : tp.q = 2 ^ bp.m := htv.2.2.1
  have htsEq : tp.trialStride = tp.coeffBits + tp.q * tp.q * (1 + bp.D) := htv.2.2.2.2.1
  have h2qW : 2 * tp.q < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.1
  have hq2W : tp.q * tp.q < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.1
  have hdbW : tp.degBound + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hDW : 1 + bp.D < 2 ^ cfg.W := by have := hbp.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hcEqOf : ∀ {s : MiniState}, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s →
      ∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = readFieldElem bp.m wfClip (tBase + j * bp.m) ∧
        s.mem.getD (cPtr + j) 0 < 2 ^ bp.m := by
    intro s hfrS j hj
    have hc := hcVals j hj
    have hnot : ¬ (fp ≤ cPtr + j ∧ cPtr + j < fp + 24) := by omega
    refine ⟨lt_of_lt_of_le hc.1 hfrS.1, hc.2.1, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, hfrS.2 _ hc.1 hnot hc.2.1,
        ← List.getD_eq_getElem?_getD, hc.2.2]
    · rw [List.getD_eq_getElem?_getD, hfrS.2 _ hc.1 hnot hc.2.1,
        ← List.getD_eq_getElem?_getD, hc.2.2]
      exact readFieldElem_lt_two_pow _ _ _
  let Inv : MiniState → Prop := fun s =>
    ∃ ti l22 l23, ti ≤ tp.q ∧ MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal onesVal
          (t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen tBase tp.coeffBits
            (1 + bp.D) ti)
          l22 l23)
        vs cs (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound) s
  let BodyPreAt : ℕ → MiniState → Prop := fun ti s =>
    ∃ l22 l23, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal onesVal
          (t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen tBase tp.coeffBits
            (1 + bp.D) ti)
          l22 l23)
        vs cs (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + 24) s
  let BodyPre : MiniState → Prop := fun s => ∃ ti, ti < tp.q ∧ BodyPreAt ti s
  let PostLoop : MiniState → Prop := fun s =>
    ∃ l22 l23, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q uiInit okVal onesVal
          (t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen tBase tp.coeffBits
            (1 + bp.D) tp.q)
          l22 l23)
        vs cs (ΔBase + (tp.q + 1) * ttScoreStepMem bp.m tp.q tp.degBound) s
  let Var : MiniState → ℕ := fun s => tp.q - readEnv fp 24 s 17
  have hIter : ∀ ti, ti < tp.q →
      MiniStateOk lib (seqMini setRBase (seqMini callSr (seqMini addScore incTi)))
        cfg dataBits witBits (BodyPreAt ti)
        (fun s => ∃ l22 l23, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv (ti + 1) uiInit okVal
              onesVal (t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen tBase
                tp.coeffBits (1 + bp.D) (ti + 1))
              l22 l23)
            vs cs (ΔBase + (ti + 1) * ttScoreStepMem bp.m tp.q tp.degBound) s)
        (ttScoreStepTime bp.m tp.q tp.degBound) := by
    intro ti hti
    let rowBase := tBase + tp.coeffBits + ti * tp.q * (1 + bp.D)
    let accT := t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen tBase tp.coeffBits
      (1 + bp.D) ti
    have hAccLe : accT ≤ ti * tp.q :=
      t3ScoreSumPref_le bp.irred bp.m tp.q coeffs witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) ti
    have hRBBnd : rowBase + tp.q * (1 + bp.D) ≤ wOff + tp.T + (trialIdx + 1) * tp.trialStride :=
      by
      have h1 : (ti + 1) * tp.q ≤ tp.q * tp.q := Nat.mul_le_mul_right _ hti
      have h2 : (ti + 1) * tp.q * (1 + bp.D) ≤ tp.q * tp.q * (1 + bp.D) :=
        Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at h2
      dsimp only [rowBase]; rw [htBaseEq, Nat.succ_mul]; omega
    have hTrBnd : wOff + tp.T + (trialIdx + 1) * tp.trialStride ≤
        wOff + tp.T + tp.T * tp.trialStride :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ htr) _
    have hRBW : rowBase + tp.q * (1 + bp.D) < 2 ^ cfg.W := by omega
    let srM := srMem bp.m tp.q (tp.degBound + 1)
    let srT := srTime bp.m tp.q (tp.degBound + 1)
    let S1 : MiniState → Prop := fun s =>
      ∃ l23, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal onesVal
            accT rowBase l23)
          vs cs (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + 104) s
    let termV := t3AbsInnerSpec bp.irred bp.m tp.q coeffs witBits cfg.wLen rowBase (1 + bp.D) ti
    let S2 : MiniState → Prop := fun s =>
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal onesVal
            accT rowBase termV)
          vs cs (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + srM + 208) s
    let accT' := t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen tBase tp.coeffBits
      (1 + bp.D) (ti + 1)
    let S3 : MiniState → Prop := fun s =>
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
        FrameInv cfg Mut dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal onesVal
            accT' rowBase termV)
          vs cs (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + srM + 236) s
    have h1 : MiniStateOk lib setRBase cfg dataBits witBits (BodyPreAt ti) S1 40 :=
      miniStateOk_mono (c' := 40) (fun _ h => h) (fun _ h => h)
        (by have : rowBaseE.timeCost ≤ 35 := (by decide); omega)
        (miniStateOk_setVar (i := (22 : Fin 24)) (e := rowBaseE) (P := BodyPreAt ti)
          (Q := S1) (Δ := ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + 24)
          (envOf := readEnv fp 24)
          (fun s ⟨l22, l23, hfrS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            let envTi := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal onesVal
              accT l22 l23
            have hT7 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 7) (by decide)
            have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
            have hC5 := ttLoadCfg_ok hm horigFp hFp hfr0 hf rfl (idx := 5) (by decide)
            change (ttLoadT3 7).safe cfg witBits s.mem envTi ∧
              (ttLoadT3 7).eval cfg witBits s.mem envTi = tp.coeffBits at hT7
            change (ttLoadT3 3).safe cfg witBits s.mem envTi ∧
              (ttLoadT3 3).eval cfg witBits s.mem envTi = tp.q at hT3
            change (ttLoadCfg 5).safe cfg witBits s.mem envTi ∧
              (ttLoadCfg 5).eval cfg witBits s.mem envTi = bp.D at hC5
            have h10 : (MiniExpr.var 10 : MiniExpr 24).eval cfg witBits s.mem envTi = tBase :=
              rfl
            have h17 : (MiniExpr.var 17 : MiniExpr 24).eval cfg witBits s.mem envTi = ti := rfl
            have hSSafe : sStrideE.safe cfg witBits s.mem envTi :=
              ⟨by simp [isMiniBinOp], h1W, hC5.1,
                by dsimp only [MiniExpr.eval]; rw [hC5.2]; exact hDW⟩
            have hSEv : sStrideE.eval cfg witBits s.mem envTi = 1 + bp.D := by
              dsimp only [sStrideE, MiniExpr.eval, miniBinEval]; rw [hC5.2]
            have hEvMul1 : (MiniExpr.bin .mul (.var 17) (ttLoadT3 3)).eval
                cfg witBits s.mem envTi = ti * tp.q := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [h17, hT3.2]
            have hEvAdd0 : (MiniExpr.bin .add (.var 10) (ttLoadT3 7)).eval
                cfg witBits s.mem envTi = tBase + tp.coeffBits := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [h10, hT7.2]
            have hEvMul2 : (MiniExpr.bin .mul
                (MiniExpr.bin .mul (.var 17) (ttLoadT3 3)) sStrideE).eval
                cfg witBits s.mem envTi = ti * tp.q * (1 + bp.D) := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [hEvMul1, hSEv]
            have hSafe : rowBaseE.safe cfg witBits s.mem envTi :=
              ⟨by simp [isMiniBinOp],
                ⟨by simp [isMiniBinOp], trivial, hT7.1,
                  by
                    dsimp only [MiniBinSafe]; rw [h10, hT7.2]
                    exact lt_of_le_of_lt (by omega) hRBW⟩,
                ⟨by simp [isMiniBinOp],
                  ⟨by simp [isMiniBinOp], trivial, hT3.1, by
                    dsimp only [MiniBinSafe]; rw [h17, hT3.2]
                    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt hti)) hq2W⟩,
                  hSSafe,
                  by
                    dsimp only [MiniBinSafe]; rw [hEvMul1, hSEv]
                    exact lt_of_le_of_lt (by omega) hRBW⟩,
                by dsimp only [MiniBinSafe]; rw [hEvAdd0, hEvMul2]; omega⟩
            have hmC : rowBaseE.memCost ≤ 70 := by decide
            have hbdOff : 104 ≤ ttScoreStepMem bp.m tp.q tp.degBound := by
              dsimp only [ttScoreStepMem]; omega
            have hstep : ti * ttScoreStepMem bp.m tp.q tp.degBound + 104 ≤
                tp.q * ttScoreStepMem bp.m tp.q tp.degBound :=
              tt_score_step_bd ti tp.q bp.m tp.degBound _ hti hbdOff
            have hbd := hBud s (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + 24) hf.2.2
              (by omega)
            refine ⟨hf, hSafe, by omega⟩)
          (fun s s' ⟨l22, l23, hfrS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            let envTi := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal onesVal
              accT l22 l23
            have hT7 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 7) (by decide)
            have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
            have hC5 := ttLoadCfg_ok hm horigFp hFp hfr0 hf rfl (idx := 5) (by decide)
            change (ttLoadT3 7).safe cfg witBits s.mem envTi ∧
              (ttLoadT3 7).eval cfg witBits s.mem envTi = tp.coeffBits at hT7
            change (ttLoadT3 3).safe cfg witBits s.mem envTi ∧
              (ttLoadT3 3).eval cfg witBits s.mem envTi = tp.q at hT3
            change (ttLoadCfg 5).safe cfg witBits s.mem envTi ∧
              (ttLoadCfg 5).eval cfg witBits s.mem envTi = bp.D at hC5
            have h10 : (MiniExpr.var 10 : MiniExpr 24).eval cfg witBits s.mem envTi = tBase :=
              rfl
            have h17 : (MiniExpr.var 17 : MiniExpr 24).eval cfg witBits s.mem envTi = ti := rfl
            have hSEv : sStrideE.eval cfg witBits s.mem envTi = 1 + bp.D := by
              dsimp only [sStrideE, MiniExpr.eval, miniBinEval]; rw [hC5.2]
            have hEvMul1 : (MiniExpr.bin .mul (.var 17) (ttLoadT3 3)).eval
                cfg witBits s.mem envTi = ti * tp.q := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [h17, hT3.2]
            have hEvAdd0 : (MiniExpr.bin .add (.var 10) (ttLoadT3 7)).eval
                cfg witBits s.mem envTi = tBase + tp.coeffBits := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [h10, hT7.2]
            have hEvMul2 : (MiniExpr.bin .mul
                (MiniExpr.bin .mul (.var 17) (ttLoadT3 3)) sStrideE).eval
                cfg witBits s.mem envTi = ti * tp.q * (1 + bp.D) := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [hEvMul1, hSEv]
            have hEv : rowBaseE.eval cfg witBits s.mem envTi = rowBase := by
              rw [MiniExpr.eval]; dsimp only [miniBinEval]; rw [hEvAdd0, hEvMul2]
            rw [hEv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmC : rowBaseE.memCost ≤ 70 := by decide
            have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
              ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
                rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
            exact ⟨l23, hfrS', hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩))
    let aSr : List (MiniExpr 24) :=
      [.var 8, .var 9, ttLoadT3 3, .var 13, lenE, .var 17, .var 22, sStrideE]
    have h2 : MiniStateOk lib callSr cfg dataBits witBits S1 S2 (srT + 60) := by
      intro _ hext
      refine (miniStateOk_mono (lib := lib) (c' := srT + 60) (fun _ h => h) (fun _ h => h) ?_
        (miniStateOk_callSet (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
        (i := 23) (argEs := aSr)
        (PreMem := T3ScoreRowPre cfg) (PostMem := T3ScoreRowPost cfg witBits)
        (MemExtra := fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
        (TimeCost := fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
        (maxExtra := srM) (maxTime := srT) (envOf := readEnv fp 24) hSr
        (fun _ _ _ hfr hp => t3ScoreRowPre_frameFalse hfr hp)
        (fun _ _ _ _ _ _ h => t3ScoreRowPre_callPush h)
        (fun _ _ _ _ _ h01 _ hp => t3ScoreRowPost_frame h01 hp)
        (fun _ _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, hres, _, _⟩ => by rw [hres]; rfl)
        (fun s ⟨l23, hfrS, hf⟩ => by
          have hT1 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 1) (by decide)
          have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
          have hC5 := ttLoadCfg_ok hm horigFp hFp hfr0 hf rfl (idx := 5) (by decide)
          change (ttLoadT3 1).safe cfg witBits s.mem _ ∧
            (ttLoadT3 1).eval cfg witBits s.mem _ = tp.degBound at hT1
          change (ttLoadT3 3).safe cfg witBits s.mem _ ∧
            (ttLoadT3 3).eval cfg witBits s.mem _ = tp.q at hT3
          change (ttLoadCfg 5).safe cfg witBits s.mem _ ∧
            (ttLoadCfg 5).eval cfg witBits s.mem _ = bp.D at hC5
          have hLenS : lenE.safe cfg witBits s.mem (readEnv fp 24 s) := by
            rw [miniFrameOk_readEnv_eq hf.1]
            exact ⟨by simp [isMiniBinOp], hT1.1, h1W,
              by dsimp only [MiniExpr.eval]; rw [hT1.2]; exact hdbW⟩
          have hLenEv : lenE.eval cfg witBits s.mem (readEnv fp 24 s) = tp.degBound + 1 := by
            rw [miniFrameOk_readEnv_eq hf.1]
            dsimp only [lenE, MiniExpr.eval, miniBinEval]; rw [hT1.2]
          have hSSafe : sStrideE.safe cfg witBits s.mem (readEnv fp 24 s) := by
            rw [miniFrameOk_readEnv_eq hf.1]
            exact ⟨by simp [isMiniBinOp], h1W, hC5.1,
              by dsimp only [MiniExpr.eval]; rw [hC5.2]; exact hDW⟩
          have hSEv : sStrideE.eval cfg witBits s.mem (readEnv fp 24 s) = 1 + bp.D := by
            rw [miniFrameOk_readEnv_eq hf.1]
            dsimp only [sStrideE, MiniExpr.eval, miniBinEval]; rw [hC5.2]
          rw [miniFrameOk_readEnv_eq hf.1] at hLenS hLenEv hSSafe hSEv
          have has : argsSafe cfg witBits s.mem (readEnv fp 24 s) aSr := by
            rw [miniFrameOk_readEnv_eq hf.1]
            exact ⟨trivial, trivial, hT3.1, trivial, hLenS, trivial, trivial, hSSafe, trivial⟩
          have hevA : evalArgs cfg witBits s.mem (readEnv fp 24 s) aSr =
              [bp.irred, bp.m, tp.q, cPtr, tp.degBound + 1, ti, rowBase, 1 + bp.D] := by
            rw [miniFrameOk_readEnv_eq hf.1]
            dsimp only [aSr, evalArgs, List.map, ttEnv]
            rw [hT3.2, hLenEv, hSEv]; rfl
          rw [miniFrameOk_readEnv_eq hf.1] at has hevA ⊢
          have hmA : argsMemCost aSr ≤ 92 := by decide
          have hbdOff : 104 ≤ ttScoreStepMem bp.m tp.q tp.degBound := by
            dsimp only [ttScoreStepMem]; omega
          have hstep : ti * ttScoreStepMem bp.m tp.q tp.degBound + 104 ≤
              tp.q * ttScoreStepMem bp.m tp.q tp.degBound :=
            tt_score_step_bd ti tp.q bp.m tp.degBound _ hti hbdOff
          have hbd := hBud s (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + 104) hf.2.2
            (by omega)
          refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
          · rw [hevA]
            exact ⟨bp.irred, bp.m, tp.q, cPtr, tp.degBound + 1, ti, rowBase, 1 + bp.D, rfl,
              hir0, hir1, hti, hqEq, hm2W, hdbW, hcW, h2qW, hRBW, fun j hj => by
                have hc := hcEqOf hfrS j hj; exact ⟨hc.1, hc.2.1, hc.2.2.2⟩⟩
          · rw [hevA]; exact le_rfl
          · rw [hevA]; exact le_rfl
          · rw [hevA]
            rw [show ([bp.irred, bp.m, tp.q, cPtr, tp.degBound + 1, ti, rowBase, 1 + bp.D] :
              List ℕ).getD 1 0 = bp.m from rfl]
            rw [show ([bp.irred, bp.m, tp.q, cPtr, tp.degBound + 1, ti, rowBase, 1 + bp.D] :
              List ℕ).getD 2 0 = tp.q from rfl]
            rw [show ([bp.irred, bp.m, tp.q, cPtr, tp.degBound + 1, ti, rowBase, 1 + bp.D] :
              List ℕ).getD 4 0 = tp.degBound + 1 from rfl]
            exact tt_sr_pre s.mem.length (argsMemCost aSr) srM cfg.maxMem hmA hbd)
        (fun s s' rv ⟨l23, hfrS, hf⟩ hf' hfr' hpost => by
          rcases hpost with ⟨ir', m', q', cP', len', ti', rB', sS', v', ha, hres, _, hv⟩
          rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
          let envS := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal onesVal
            accT rowBase l23
          have hT1 : (ttLoadT3 1).safe cfg witBits s.mem envS ∧
              (ttLoadT3 1).eval cfg witBits s.mem envS = tp.degBound :=
            ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 1) (by decide)
          have hT3 : (ttLoadT3 3).safe cfg witBits s.mem envS ∧
              (ttLoadT3 3).eval cfg witBits s.mem envS = tp.q :=
            ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
          have hC5 : (ttLoadCfg 5).safe cfg witBits s.mem envS ∧
              (ttLoadCfg 5).eval cfg witBits s.mem envS = bp.D :=
            ttLoadCfg_ok hm horigFp hFp hfr0 hf rfl (idx := 5) (by decide)
          have hLenEv : lenE.eval cfg witBits s.mem envS = tp.degBound + 1 := by
            dsimp only [lenE, MiniExpr.eval, miniBinEval]; rw [hT1.2]
          have hSEv : sStrideE.eval cfg witBits s.mem envS = 1 + bp.D := by
            dsimp only [sStrideE, MiniExpr.eval, miniBinEval]; rw [hC5.2]
          have hevA : evalArgs cfg witBits s.mem envS aSr =
              [bp.irred, bp.m, tp.q, cPtr, tp.degBound + 1, ti, rowBase, 1 + bp.D] := by
            dsimp only [aSr, evalArgs, List.map, ttEnv]
            rw [hT3.2, hLenEv, hSEv]; rfl
          rw [hevA] at ha
          simp only [List.cons.injEq, and_true] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          cases hres
          have hvc : ∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
              s.mem.getD (cPtr + j) 0 < 2 ^ bp.m := fun j hj =>
            ⟨(hcEqOf hfrS j hj).1, (hcEqOf hfrS j hj).2.1, (hcEqOf hfrS j hj).2.2.2⟩
          have hrv := hv hvc
          have hmap : ((List.range (tp.degBound + 1)).map fun j => s.mem.getD (cPtr + j) 0) =
              coeffs := by
            dsimp only [coeffs]
            exact List.map_congr_left fun j hj =>
              (hcEqOf hfrS j (List.mem_range.mp hj)).2.2.1
          rw [hmap] at hrv
          change rv = termV at hrv
          rw [hrv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hf'
          have hmA : argsMemCost aSr ≤ 92 := by decide
          have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
            ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
              rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
          exact ⟨hfrS', hf'.1, hf'.2.1,
            tt_sr_post_lin hmA hf'.2.2⟩))) hext
      have : argsTimeCost aSr ≤ 50 := by decide
      omega
    let addE : MiniExpr 24 := .bin .add (.var 21) (.var 23)
    have h3 : MiniStateOk lib addScore cfg dataBits witBits S2 S3 16 :=
      miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
        (by have : addE.timeCost ≤ 11 := (by decide); omega)
        (miniStateOk_setVar (i := (21 : Fin 24)) (e := addE) (envOf := readEnv fp 24)
          (fun s ⟨hfrS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmC : addE.memCost ≤ 18 := by decide
            have hterm : termV ≤ tp.q :=
              t3AbsInnerSpec_le bp.irred bp.m tp.q coeffs witBits cfg.wLen rowBase (1 + bp.D) ti
            have hsumBnd : accT + termV < 2 ^ cfg.W := by
              have h1 : (ti + 1) * tp.q ≤ tp.q * tp.q := Nat.mul_le_mul_right _ hti
              rw [Nat.succ_mul] at h1; omega
            have hbdOff : srM + 208 ≤ ttScoreStepMem bp.m tp.q tp.degBound := by
              dsimp only [ttScoreStepMem, srM]; omega
            have hstep : ti * ttScoreStepMem bp.m tp.q tp.degBound + (srM + 208) ≤
                tp.q * ttScoreStepMem bp.m tp.q tp.degBound :=
              tt_score_step_bd ti tp.q bp.m tp.degBound _ hti hbdOff
            have hbd := hBud s (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + srM + 208)
              hf.2.2 (by rw [Nat.add_assoc]; omega)
            have h21 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal
                onesVal accT rowBase termV 21 = accT := rfl
            have h23 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal
                onesVal accT rowBase termV 23 = termV := rfl
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, by
              dsimp only [MiniBinSafe, MiniExpr.eval]; rw [h21, h23]; exact hsumBnd⟩,
              tt_sr_add_mem s.mem.length srM cfg.maxMem addE.memCost hmC hbd⟩)
          (fun s s' ⟨hfrS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            let env2 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal onesVal
              accT rowBase termV
            have hEv : addE.eval cfg witBits s.mem env2 = accT' := by
              have h21 : env2 21 = accT := rfl
              have h23 : env2 23 = termV := rfl
              change env2 21 + env2 23 = accT'
              rw [h21, h23]
              dsimp only [accT', accT, termV, rowBase]
              rw [t3ScoreSumPref_succ]
            rw [hEv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmC : addE.memCost ≤ 18 := by decide
            have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
              ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
                rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
            have hΔ := add3_le_assoc (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + srM)
              208 addE.memCost 10 236 (by omega)
            exact ⟨hfrS', hf'.1, hf'.2.1, le_trans hf'.2.2 (Nat.add_le_add_left hΔ s0.mem.length)⟩))
    let incE : MiniExpr 24 := .bin .add (.var 17) (.const 1)
    have h4 : MiniStateOk lib incTi cfg dataBits witBits S3
        (fun s => ∃ l22 l23, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv (ti + 1) uiInit okVal
              onesVal accT' l22 l23)
            vs cs (ΔBase + (ti + 1) * ttScoreStepMem bp.m tp.q tp.degBound) s) 16 :=
      miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
        (by have : incE.timeCost ≤ 11 := (by decide); omega)
        (miniStateOk_setVar (i := (17 : Fin 24)) (e := incE) (envOf := readEnv fp 24)
          (fun s ⟨hfrS, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hmC : incE.memCost ≤ 12 := by decide
            have hbdOff : srM + 236 ≤ ttScoreStepMem bp.m tp.q tp.degBound := by
              dsimp only [ttScoreStepMem, srM]; omega
            have hstep : ti * ttScoreStepMem bp.m tp.q tp.degBound + (srM + 236) ≤
                tp.q * ttScoreStepMem bp.m tp.q tp.degBound :=
              tt_score_step_bd ti tp.q bp.m tp.degBound _ hti hbdOff
            have hbd := hBud s (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound + srM + 236)
              hf.2.2 (add3_le_assoc ΔBase (ti * ttScoreStepMem bp.m tp.q tp.degBound)
                srM 236 _ hstep)
            have h17 : ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv ti uiInit okVal
                onesVal accT' rowBase termV 17 = ti := rfl
            refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W, by
              dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [h17]; omega⟩,
              tt_sr_inc_mem s.mem.length srM cfg.maxMem incE.memCost hmC hbd⟩)
          (fun s s' ⟨hfrS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf'
            rw [show incE.eval cfg witBits s.mem _ = ti + 1 from rfl,
              ttEnv_upd.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmC : incE.memCost ≤ 12 := by decide
            have hstep0 : srM + 236 + incE.memCost + 10 ≤
                ttScoreStepMem bp.m tp.q tp.degBound :=
              tt_inc_step bp.m tp.q tp.degBound incE.memCost hmC
            have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s' :=
              ⟨le_trans hfrS.1 hfr'.1, fun a ha hnot hne => by
                rw [hfr'.2 a (lt_of_lt_of_le ha hfrS.1) hnot hne, hfrS.2 a ha hnot hne]⟩
            exact ⟨rowBase, termV, hfrS', hf'.1, hf'.2.1,
              tt_score_step_end_le s'.mem.length s0.mem.length ΔBase ti
                (ttScoreStepMem bp.m tp.q tp.degBound) srM incE.memCost hf'.2.2 hstep0⟩))
    let hAll : MiniStateOk lib (seqMini setRBase (seqMini callSr (seqMini addScore incTi)))
        cfg dataBits witBits (BodyPreAt ti)
        (fun s => ∃ l22 l23, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
          FrameInv cfg Mut dataBits witBits fp 24 s0
            (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv (ti + 1) uiInit okVal
              onesVal accT' l22 l23)
            vs cs (ΔBase + (ti + 1) * ttScoreStepMem bp.m tp.q tp.degBound) s)
        (ttScoreStepTime bp.m tp.q tp.degBound) :=
      miniStateOk_mono (c' := ttScoreStepTime bp.m tp.q tp.degBound) (fun _ h => h)
        (fun _ h => h) (by dsimp only [ttScoreStepTime, srT]; omega)
        (miniStateOk_seq h1 (miniStateOk_seq h2 (miniStateOk_seq h3 h4)))
    exact fun {_} hext => hAll hext
  let condT : MiniExpr 24 := .bin .lt (.var 17) (ttLoadT3 3)
  let hW : MiniExecBlockOk lib loopScore cfg dataBits witBits Inv (fun _ s' => PostLoop s')
      (fun s => (Var s + 1) * (condT.timeCost + ttScoreStepTime bp.m tp.q tp.degBound + 2)) :=
    miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 24) condT
      (ttScoreStepTime bp.m tp.q tp.degBound) vs cs
      (fun s ⟨ti, l22, l23, hti, hfrS, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
        have hmc : condT.memCost ≤ 24 := by decide
        have hbdOff : 36 ≤ ttScoreStepMem bp.m tp.q tp.degBound := by
          dsimp only [ttScoreStepMem]; omega
        have hstep : ti * ttScoreStepMem bp.m tp.q tp.degBound ≤
            tp.q * ttScoreStepMem bp.m tp.q tp.degBound :=
          Nat.mul_le_mul_right _ hti
        have hbd := hBud s (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound) hf.2.2 (by omega)
        exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, hT3.1, trivial⟩, by omega⟩)
      (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW
          ⟨ti, hti, l22, l23, hfrS, hf⟩ hcontW => by
        have hvar0 : Var msW = tp.q - ti := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        exact hIter ti hti hextW hcW hrelW hlenW hpcW ⟨l22, l23, hfrS, hf⟩
          fun s1 hpc1 ⟨l22', l23', hfrS', hf1⟩ => by
            have hvar1 : Var s1 = tp.q - (ti + 1) := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
            exact hcontW s1 hpc1 ⟨⟨ti + 1, l22', l23', hti, hfrS', hf1⟩,
              by rw [hvar1, hvar0]; omega⟩)
      (fun s s1 ⟨ti, l22, l23, hti, hfrS, hf⟩ hfr _ hfs hcz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
        have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
        have hge : tp.q ≤ ti := by
          dsimp only [condT, MiniExpr.eval, miniBinEval] at hcz
          rw [hT3.2] at hcz; change (if ti < tp.q then 1 else 0) = 0 at hcz
          by_contra hn; simp [show ti < tp.q by omega] at hcz
        have heq : ti = tp.q := by omega
        subst heq
        have hmc : condT.memCost ≤ 24 := by decide
        have hstep : tp.q * ttScoreStepMem bp.m tp.q tp.degBound + condT.memCost ≤
            (tp.q + 1) * ttScoreStepMem bp.m tp.q tp.degBound := by
          have hmul := Nat.succ_mul tp.q (ttScoreStepMem bp.m tp.q tp.degBound)
          rw [hmul]; dsimp only [ttScoreStepMem]; omega
        have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s1 :=
          ⟨le_trans hfrS.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrS.1) (fun f => f) hne, hfrS.2 a ha hnot hne]⟩
        exact ⟨l22, l23, hfrS', hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; omega⟩)
      (fun s s1 ⟨ti, l22, l23, hti, hfrS, hf⟩ hfr _ hfs hcnz => by
        rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
        have hT3 := ttLoadT3_ok hm horigFp hFp hfr0 hf rfl (idx := 3) (by decide)
        have hlt : ti < tp.q := by
          dsimp only [condT, MiniExpr.eval, miniBinEval] at hcnz
          rw [hT3.2] at hcnz; change (if ti < tp.q then 1 else 0) ≠ 0 at hcnz
          by_contra hn; exact hcnz (if_neg hn)
        have hmc : condT.memCost ≤ 24 := by decide
        have hvarEq : Var s1 = Var s := by
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
        have hfrS' : MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s1 :=
          ⟨le_trans hfrS.1 hfr.1, fun a ha hnot hne => by
            rw [hfr.2 a (lt_of_lt_of_le ha hfrS.1) (fun f => f) hne, hfrS.2 a ha hnot hne]⟩
        exact ⟨⟨ti, hlt, l22, l23, hfrS', hfs, memFrame_false_to_frameMut hf.2.1 hfr,
          by have := hf.2.2; omega⟩, by omega⟩)
      (fun _ s' _ ⟨ti, _, _, hti, _, hf⟩ => by
        have hstep : ti * ttScoreStepMem bp.m tp.q tp.degBound ≤
            tp.q * ttScoreStepMem bp.m tp.q tp.degBound :=
          Nat.mul_le_mul_right _ hti
        have hbd := hBud s' (ΔBase + ti * ttScoreStepMem bp.m tp.q tp.degBound) hf.2.2 (by omega)
        exact ⟨hf.1.1.hLen, by omega⟩)
      (fun _ p ⟨ti, hti, l22, l23, hfrS, hf⟩ =>
        ⟨ti, hti, l22, l23, hfrS, frameInv_with_pc p hf⟩)
      (fun _ _ => rfl)
      (fun _ p ⟨ti, l22, l23, hti, hfrS, hf⟩ => ⟨ti, l22, l23, hti, hfrS, frameInv_with_pc p hf⟩)
      (fun _ p ⟨l22, l23, hfrS, hf⟩ => ⟨l22, l23, hfrS, frameInv_with_pc p hf⟩)
      (fun s ⟨ti, hti, _, _, _, hf⟩ => by
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt hti)
  have hPre : ∀ s, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 uiInit
          okVal onesVal 0 l22Init l23Init)
        vs cs ΔBase s → Inv s := by
    intro s ⟨hfrS, hf⟩
    exact ⟨0, l22Init, l23Init, Nat.zero_le _, hfrS,
      by simpa [t3ScoreSumPref] using hf⟩
  have hCostMono : ∀ s, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) sStart s ∧
      FrameInv cfg Mut dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 uiInit
          okVal onesVal 0 l22Init l23Init)
        vs cs ΔBase s →
      (Var s + 1) * (condT.timeCost + ttScoreStepTime bp.m tp.q tp.degBound + 2) ≤
        (tp.q + 1) * (ttScoreStepTime bp.m tp.q tp.degBound + 20) := by
    intro s ⟨_, hf⟩
    have hvar : Var s = tp.q := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
    have hct : condT.timeCost ≤ 16 := by decide
    rw [hvar]; exact Nat.mul_le_mul_left _ (by omega)
  intro _ hext
  exact miniBlockOkFor_mono (_dataBits := dataBits) (_witBits := witBits)
    (Pre := Inv) (Post := fun _ s' => PostLoop s')
    hPre (fun _ _ _ h => h) hCostMono (hW hext)

private def ttSIr : List MiniInstr :=
  seqMini (ttLoadCfg 0 |>.compile 0) (setLocalProg 0 8)

private def ttSM : List MiniInstr :=
  seqMini (ttLoadCfg 1 |>.compile 0) (setLocalProg 0 9)

private def ttTBaseE : MiniExpr 24 :=
  .bin .add (.bin .add (.var 4) (ttLoadT3 2)) (.bin .mul (.var 3) (ttLoadT3 8))

private def ttSTBase : List MiniInstr :=
  seqMini (ttTBaseE.compile 0) (setLocalProg 0 10)

private def ttTDOffE : MiniExpr 24 :=
  .bin .add (ttLoadT3 5) (.bin .mul (.var 3) (ttLoadT3 6))

private def ttSTDOff : List MiniInstr :=
  seqMini (ttTDOffE.compile 0) (setLocalProg 0 11)

private def ttSAVal (readBEOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 9, .var 11, .const 0, .dataLen] : List (MiniExpr 24)))
    (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 12))

private def ttLenE : MiniExpr 24 := .bin .add (ttLoadT3 1) (.const 1)

private def ttAllocC : List MiniInstr :=
  seqMini (ttLenE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 13))

private def ttInitC : List MiniInstr :=
  seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 17)

private def ttReadC (readFEOff : ℕ) : List MiniInstr :=
  seqMini
    (compileArgs 0 ([.var 9, .bin .add (.var 10) (.bin .mul (.var 17) (.var 9))] :
      List (MiniExpr 24)))
    (seqMini [⟨.call, readFEOff⟩] (setLocalProg 0 22))

private def ttStoreC : List MiniInstr :=
  seqMini ((MiniExpr.bin .add (.var 13) (.var 17) : MiniExpr 24).compile 0)
    (seqMini ((MiniExpr.var 22 : MiniExpr 24).compile 1) [⟨.store, 0⟩])

private def ttIncC : List MiniInstr :=
  seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
    (setLocalProg 0 17)

private def ttLoopC (readFEOff : ℕ) : List MiniInstr :=
  whileMini ((MiniExpr.bin .lt (.var 17) ttLenE : MiniExpr 24).compile 0)
    (seqMini (ttReadC readFEOff) (seqMini ttStoreC ttIncC))

private def ttCallG0 (evalGFPolyOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 8, .var 9, .var 13, ttLenE, .const 0] : List (MiniExpr 24)))
    (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 22))

private def ttSetOk0 : List MiniInstr :=
  seqMini ((MiniExpr.bin .eq (.var 22) (.var 5) : MiniExpr 24).compile 0) (setLocalProg 0 19)

private def ttCallGa (evalGFPolyOff : ℕ) : List MiniInstr :=
  seqMini
    (compileArgs 0 ([.var 8, .var 9, .var 13, ttLenE, .var 12] : List (MiniExpr 24)))
    (seqMini [⟨.call, evalGFPolyOff⟩] (setLocalProg 0 22))

private def ttPzOffE : MiniExpr 24 :=
  .bin .add (.var 11) (.bin .mul (.bin .add (.bin .mul (.const 2) (ttLoadT3 0)) (.const 1))
    (.var 9))

private def ttCallPz (readBEOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 9, ttPzOffE, .const 0, .dataLen] : List (MiniExpr 24)))
    (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 23))

private def ttSetOkA : List MiniInstr :=
  seqMini
    ((MiniExpr.bin .band (.var 19) (.bin .eq (.var 22) (.var 23)) : MiniExpr 24).compile 0)
    (setLocalProg 0 19)

private def ttCallASq (gfMulOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 8, .var 9, .var 12, .var 12] : List (MiniExpr 24)))
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 22))

private def ttCallInv (gfInvOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 8, .var 9, .var 22] : List (MiniExpr 24)))
    (seqMini [⟨.call, gfInvOff⟩] (setLocalProg 0 16))

private def ttAllocV1 : List MiniInstr :=
  seqMini (ttLoadT3 0 |>.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 14))

private def ttAllocV2 : List MiniInstr :=
  seqMini (ttLoadT3 0 |>.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 15))

private def ttInitIdx : List MiniInstr :=
  seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 17)

private def ttZOffE : MiniExpr 24 :=
  .bin .add (.bin .add (.var 11) (.var 9)) (.bin .mul (.var 17) (.var 9))

private def ttCallZ (readBEOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 9, ttZOffE, .const 0, .dataLen] : List (MiniExpr 24)))
    (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 18))

private def ttV1OffE : MiniExpr 24 :=
  .bin .add (.bin .add (.var 11) (.bin .mul (.bin .add (ttLoadT3 0) (.const 1)) (.var 9)))
    (.bin .mul (.var 17) (.var 9))

private def ttCallV1 (readBEOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 9, ttV1OffE, .const 0, .dataLen] : List (MiniExpr 24)))
    (seqMini [⟨.call, readBEOff⟩] (setLocalProg 0 22))

private def ttStoreV1 : List MiniInstr :=
  seqMini ((MiniExpr.bin .add (.var 14) (.var 17) : MiniExpr 24).compile 0)
    (seqMini ((MiniExpr.var 22 : MiniExpr 24).compile 1) [⟨.store, 0⟩])

private def ttCallAV1 (gfMulOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 8, .var 9, .var 12, .var 22] : List (MiniExpr 24)))
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 23))

private def ttDiffE : MiniExpr 24 :=
  .bin .bxor (.bin .bxor (.var 18) (.load (.bin .add (.var 2) (.var 17)))) (.var 23)

private def ttCallV2 (gfMulOff : ℕ) : List MiniInstr :=
  seqMini (compileArgs 0 ([.var 8, .var 9, ttDiffE, .var 16] : List (MiniExpr 24)))
    (seqMini [⟨.call, gfMulOff⟩] (setLocalProg 0 22))

private def ttStoreV2 : List MiniInstr :=
  seqMini ((MiniExpr.bin .add (.var 15) (.var 17) : MiniExpr 24).compile 0)
    (seqMini ((MiniExpr.var 22 : MiniExpr 24).compile 1) [⟨.store, 0⟩])

private def ttIncIdx : List MiniInstr :=
  seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
    (setLocalProg 0 17)

private def ttLoopV (readBEOff gfMulOff : ℕ) : List MiniInstr :=
  whileMini ((MiniExpr.bin .lt (.var 17) (ttLoadT3 0) : MiniExpr 24).compile 0)
    (seqMini (ttCallZ readBEOff) (seqMini (ttCallV1 readBEOff) (seqMini ttStoreV1
      (seqMini (ttCallAV1 gfMulOff) (seqMini (ttCallV2 gfMulOff) (seqMini ttStoreV2 ttIncIdx))))))

private def ttInitOnes : List MiniInstr :=
  seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 20)

private def ttInitTi : List MiniInstr :=
  seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 17)

private def ttInitUi : List MiniInstr :=
  seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 18)

private def ttSStrideE : MiniExpr 24 := .bin .add (.const 1) (ttLoadCfg 5)

private def ttSlotOffE : MiniExpr 24 :=
  .bin .add (.bin .add (.var 10) (ttLoadT3 7))
    (.bin .mul (.bin .add (.bin .mul (.var 17) (ttLoadT3 3)) (.var 18)) ttSStrideE)

private def ttSetSOff : List MiniInstr :=
  seqMini (ttSlotOffE.compile 0) (setLocalProg 0 22)

private def ttAddOnes : List MiniInstr :=
  seqMini ((MiniExpr.bin .add (.var 20) (.witBit (.var 22)) : MiniExpr 24).compile 0)
    (setLocalProg 0 20)

private def ttCallCs (csOff : ℕ) : List MiniInstr :=
  seqMini
    (compileArgs 0 ([.var 0, .var 2, .var 14, .var 15, ttLoadT3 0, .var 17, .var 18, .var 22,
      ttLoadT3 9, ttLoadT3 10] : List (MiniExpr 24)))
    (seqMini [⟨.call, csOff⟩] (setLocalProg 0 23))

private def ttUpdOkS : List MiniInstr :=
  seqMini ((MiniExpr.bin .band (.var 19) (.var 23) : MiniExpr 24).compile 0)
    (setLocalProg 0 19)

private def ttIncUi : List MiniInstr :=
  seqMini ((MiniExpr.bin .add (.var 18) (.const 1) : MiniExpr 24).compile 0)
    (setLocalProg 0 18)

private def ttLoopUi (csOff : ℕ) : List MiniInstr :=
  whileMini ((MiniExpr.bin .lt (.var 18) (ttLoadT3 3) : MiniExpr 24).compile 0)
    (seqMini ttSetSOff (seqMini ttAddOnes (seqMini (ttCallCs csOff) (seqMini ttUpdOkS ttIncUi))))

private def ttIncTi : List MiniInstr :=
  seqMini ((MiniExpr.bin .add (.var 17) (.const 1) : MiniExpr 24).compile 0)
    (setLocalProg 0 17)

private def ttLoopSlots (csOff : ℕ) : List MiniInstr :=
  whileMini ((MiniExpr.bin .lt (.var 17) (ttLoadT3 3) : MiniExpr 24).compile 0)
    (seqMini ttInitUi (seqMini (ttLoopUi csOff) ttIncTi))

private def ttInitScore : List MiniInstr :=
  seqMini ((MiniExpr.const 0 : MiniExpr 24).compile 0) (setLocalProg 0 21)

private def ttRowBaseE : MiniExpr 24 :=
  .bin .add (.bin .add (.var 10) (ttLoadT3 7))
    (.bin .mul (.bin .mul (.var 17) (ttLoadT3 3)) ttSStrideE)

private def ttSetRBase : List MiniInstr :=
  seqMini (ttRowBaseE.compile 0) (setLocalProg 0 22)

private def ttCallSr (srOff : ℕ) : List MiniInstr :=
  seqMini
    (compileArgs 0 ([.var 8, .var 9, ttLoadT3 3, .var 13, ttLenE, .var 17, .var 22, ttSStrideE] :
      List (MiniExpr 24)))
    (seqMini [⟨.call, srOff⟩] (setLocalProg 0 23))

private def ttAddScore : List MiniInstr :=
  seqMini ((MiniExpr.bin .add (.var 21) (.var 23) : MiniExpr 24).compile 0)
    (setLocalProg 0 21)

private def ttLoopScore (srOff : ℕ) : List MiniInstr :=
  whileMini ((MiniExpr.bin .lt (.var 17) (ttLoadT3 3) : MiniExpr 24).compile 0)
    (seqMini ttSetRBase (seqMini (ttCallSr srOff) (seqMini ttAddScore ttIncTi)))

private def ttM4E : MiniExpr 24 :=
  .bin .mul (.bin .mul .dataLen .dataLen) (.bin .mul .dataLen .dataLen)

private def ttQ2E : MiniExpr 24 := .bin .mul (ttLoadT3 3) (ttLoadT3 3)

private def ttDensOkE : MiniExpr 24 :=
  .bin .eq (.bin .lt (.bin .add (.bin .mul (.const 128) (.bin .mul ttM4E (.var 20))) ttQ2E)
    (.bin .mul ttQ2E (ttLoadT3 4))) (.const 0)

private def ttCorrOkE : MiniExpr 24 :=
  .bin .eq (.bin .lt (.bin .mul (.const 2) (.bin .mul ttM4E (.var 21))) ttQ2E) (.const 0)

private def ttSetDens : List MiniInstr :=
  seqMini ((MiniExpr.bin .band (.var 19) ttDensOkE : MiniExpr 24).compile 0) (setLocalProg 0 19)

private def ttSetCorr : List MiniInstr :=
  seqMini ((MiniExpr.bin .band (.var 19) ttCorrOkE : MiniExpr 24).compile 0) (setLocalProg 0 19)

private def ttRet : List MiniInstr :=
  seqMini ((MiniExpr.var 19 : MiniExpr 24).compile 0) freeFrameProg

private theorem tt_afterV_code_eq (readBEOff gfMulOff gfInvOff evalGFPolyOff : ℕ) :
    seqMini (ttCallG0 evalGFPolyOff) (seqMini ttSetOk0 (seqMini (ttCallGa evalGFPolyOff)
      (seqMini (ttCallPz readBEOff) (seqMini ttSetOkA (seqMini (ttCallASq gfMulOff)
        (seqMini (ttCallInv gfInvOff) (seqMini ttAllocV1 (seqMini ttAllocV2
          (seqMini ttInitIdx (ttLoopV readBEOff gfMulOff)))))))))) =
    seqMini
      (seqMini (ttCallG0 evalGFPolyOff) (seqMini ttSetOk0 (seqMini (ttCallGa evalGFPolyOff)
        (seqMini (ttCallPz readBEOff) (seqMini ttSetOkA (seqMini (ttCallASq gfMulOff)
          (ttCallInv gfInvOff)))))))
      (seqMini ttAllocV1 (seqMini ttAllocV2 (seqMini ttInitIdx (ttLoopV readBEOff gfMulOff)))) := by
  simp only [ct3_seqMini_assoc]

private structure T3TrialCtx where
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  Mut0 : ℕ → Prop
  vs0 : List ℕ
  cs0 : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  cfgPtr : ℕ
  t3Ptr : ℕ
  xPtPtr : ℕ
  trialIdx : ℕ
  wOff : ℕ
  reply : ℕ
  memCap : ℕ
  timeCap : ℕ
  bp : BStarParams
  tp : T3Params
  storedTbl : Array (Array Bool)
  xPt : ℕ → ℕ

private structure T3TrialHyps (c : T3TrialCtx) : Prop where
  hbp : c.bp.Valid c.cfg
  htv : c.tp.Valid c.cfg c.bp
  hcv : c.tp.CapsValid c.bp
  hm : T3MemOk c.cfg c.orig.mem c.cfgPtr c.t3Ptr c.xPtPtr c.bp c.tp c.storedTbl c.xPt
  htr : c.trialIdx < c.tp.T
  hwW : c.wOff + c.tp.T + c.tp.T * c.tp.trialStride + 2 * c.bp.hIdx < 2 ^ c.cfg.W
  htb : BStarTableOk c.bp c.storedTbl
  hfp : c.cfg.minAddr ≤ c.fp
  horigFp : c.orig.mem.length + 2 = c.fp
  hfps0 : c.fp + 24 ≤ c.s0.mem.length
  hBound : ∀ a, c.Mut0 a → c.cfg.minAddr ≤ a ∧ a < c.fp
  hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0
  hMax : c.s0.mem.length +
    ttBodyMem c.tp.b c.tp.degBound c.bp.m c.tp.q c.tp.csMemCap ≤ c.cfg.maxMem

private def ttTBase (c : T3TrialCtx) : ℕ := c.wOff + c.tp.T + c.trialIdx * c.tp.trialStride
private def ttTDataOff (c : T3TrialCtx) : ℕ := c.tp.t0 + c.trialIdx * c.tp.trialBits
private def ttWfClip (c : T3TrialCtx) : ℕ → Bool :=
  fun i => if i < c.cfg.wLen then c.witBits i else false
private def ttAVal (c : T3TrialCtx) : ℕ := readBigEndian c.bp.m c.dataBits (ttTDataOff c)
private def ttCoeffsFn (c : T3TrialCtx) : ℕ → ℕ :=
  fun j => readFieldElem c.bp.m (ttWfClip c) (ttTBase c + j * c.bp.m)
private def ttCoeffs (c : T3TrialCtx) : List ℕ :=
  (List.range (c.tp.degBound + 1)).map (ttCoeffsFn c)
private def ttG0Val (c : T3TrialCtx) : ℕ :=
  evalGFPoly c.bp.irred c.bp.m (ttCoeffs c) 0
private def ttOk0B (c : T3TrialCtx) : Bool := decide (ttG0Val c = c.reply)
private def ttGaVal (c : T3TrialCtx) : ℕ :=
  evalGFPoly c.bp.irred c.bp.m (ttCoeffs c) (ttAVal c)
private def ttPzVal (c : T3TrialCtx) : ℕ :=
  readBigEndian c.bp.m c.dataBits (ttTDataOff c + (2 * c.tp.b + 1) * c.bp.m)
private def ttOkAB (c : T3TrialCtx) : Bool :=
  ttOk0B c && decide (ttGaVal c = ttPzVal c)
private def ttASq (c : T3TrialCtx) : ℕ := gfMul c.bp.irred c.bp.m (ttAVal c) (ttAVal c)
private def ttASqInv (c : T3TrialCtx) : ℕ := gfInv c.bp.irred c.bp.m (ttASq c)
private def ttZFn (c : T3TrialCtx) : ℕ → ℕ :=
  fun idx => readBigEndian c.bp.m c.dataBits (ttTDataOff c + c.bp.m + idx * c.bp.m)
private def ttV1Fn (c : T3TrialCtx) : ℕ → ℕ :=
  fun idx => readBigEndian c.bp.m c.dataBits
    (ttTDataOff c + (c.tp.b + 1) * c.bp.m + idx * c.bp.m)
private def ttV2Fn (c : T3TrialCtx) : ℕ → ℕ :=
  fun idx => gfMul c.bp.irred c.bp.m
    ((ttZFn c idx ^^^ c.xPt idx) ^^^ gfMul c.bp.irred c.bp.m (ttAVal c) (ttV1Fn c idx))
    (ttASqInv c)

private def ttBeM (c : T3TrialCtx) : ℕ := c.bp.m * 140 + 226
private def ttBeT (c : T3TrialCtx) : ℕ := (c.bp.m + 1) * 80 + 46
private def ttCLoopM (c : T3TrialCtx) : ℕ := (c.tp.degBound + 2) * ttCoeffStepMem c.bp.m
private def ttCLoopT (c : T3TrialCtx) : ℕ := (c.tp.degBound + 2) * (ttCoeffStepTime c.bp.m + 20)
private def ttEvM (c : T3TrialCtx) : ℕ := 81 + evalGFPolyMem c.bp.m (c.tp.degBound + 1)
private def ttEvT (c : T3TrialCtx) : ℕ := 32 + evalGFPolyTime c.bp.m (c.tp.degBound + 1)
private def ttGmM (c : T3TrialCtx) : ℕ := c.bp.m * 370 + 425
private def ttGmT (c : T3TrialCtx) : ℕ := c.bp.m * 198 + 288
private def ttGiM (c : T3TrialCtx) : ℕ := 50 + gfInvMem c.bp.m
private def ttGiT (c : T3TrialCtx) : ℕ := 20 + gfInvTime c.bp.m
private def ttVLoopM (c : T3TrialCtx) : ℕ := (c.tp.b + 1) * ttVecStepMem c.bp.m
private def ttVLoopT (c : T3TrialCtx) : ℕ := (c.tp.b + 1) * (ttVecStepTime c.bp.m + 20)
private def ttSlLoopM (c : T3TrialCtx) : ℕ := (c.tp.q + 1) * ttSlotOuterMem c.tp.q c.tp.csMemCap
private def ttSlLoopT (c : T3TrialCtx) : ℕ :=
  (c.tp.q + 1) * (ttSlotOuterTime c.tp.q c.tp.csTimeCap + 20)
private def ttScLoopM (c : T3TrialCtx) : ℕ :=
  (c.tp.q + 1) * ttScoreStepMem c.bp.m c.tp.q c.tp.degBound
private def ttScLoopT (c : T3TrialCtx) : ℕ :=
  (c.tp.q + 1) * (ttScoreStepTime c.bp.m c.tp.q c.tp.degBound + 20)

private def ttP0 (c : T3TrialCtx) (s : MiniState) : Prop :=
  FrameInv c.cfg c.Mut0 c.dataBits c.witBits c.fp 24 c.s0
    (ttEnv c.cfgPtr c.t3Ptr c.xPtPtr c.trialIdx c.wOff c.reply c.memCap c.timeCap
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
    c.vs0 c.cs0 0 s

private def ttP5 (c : T3TrialCtx) (s : MiniState) : Prop :=
  FrameInv c.cfg c.Mut0 c.dataBits c.witBits c.fp 24 c.s0
    (ttEnv c.cfgPtr c.t3Ptr c.xPtPtr c.trialIdx c.wOff c.reply c.memCap c.timeCap
      c.bp.irred c.bp.m (ttTBase c) (ttTDataOff c) (ttAVal c) 0 0 0 0 0 0 0 0 0 0 0)
    c.vs0 c.cs0 (ttBeM c + 230) s

private def ttAfterC (c : T3TrialCtx) (cPtr : ℕ) (s : MiniState) : Prop :=
  ∃ sAllocC l22, c.s0.mem.length ≤ cPtr ∧ c.fp + 24 ≤ cPtr ∧
    cPtr + (c.tp.degBound + 1) ≤ s.mem.length ∧
    cPtr + (c.tp.degBound + 1) < 2 ^ c.cfg.W ∧
    MemFrame c.cfg.M (fun x => c.fp ≤ x ∧ x < c.fp + 24) c.s0 sAllocC ∧
    cPtr + (c.tp.degBound + 1) ≤ sAllocC.mem.length ∧
    MemFrame c.cfg.M
      (fun x => (cPtr ≤ x ∧ x < cPtr + (c.tp.degBound + 1)) ∨ (c.fp ≤ x ∧ x < c.fp + 24))
      sAllocC s ∧
    (∀ j, j < c.tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ c.cfg.M ∧
      s.mem.getD (cPtr + j) 0 = ttCoeffsFn c j) ∧
    FrameInv c.cfg (fun x => c.Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (c.tp.degBound + 1)))
      c.dataBits c.witBits c.fp 24 c.s0
      (ttEnv c.cfgPtr c.t3Ptr c.xPtPtr c.trialIdx c.wOff c.reply c.memCap c.timeCap
        c.bp.irred c.bp.m (ttTBase c) (ttTDataOff c) (ttAVal c) cPtr 0 0 0
        (c.tp.degBound + 1) 0 0 0 0 l22 0)
      c.vs0 c.cs0 (ttBeM c + (c.tp.degBound + 1) + ttCLoopM c + 290) s

private def ttInvPre (c : T3TrialCtx) (cPtr l22_0 : ℕ) (s : MiniState) : Prop :=
  let MutC := fun x => c.Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (c.tp.degBound + 1))
  let dBase := ttBeM c + (c.tp.degBound + 1) + ttCLoopM c + 290
  cPtr + (c.tp.degBound + 1) ≤ s.mem.length ∧
  (∀ j, j < c.tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ c.cfg.M ∧
    s.mem.getD (cPtr + j) 0 = ttCoeffsFn c j) ∧
  FrameInv c.cfg MutC c.dataBits c.witBits c.fp 24 c.s0
    (ttEnv c.cfgPtr c.t3Ptr c.xPtPtr c.trialIdx c.wOff c.reply c.memCap c.timeCap
      c.bp.irred c.bp.m (ttTBase c) (ttTDataOff c) (ttAVal c) cPtr 0 0 0
      (c.tp.degBound + 1) 0 0 0 0 l22_0 0)
    c.vs0 c.cs0 dBase s

private def ttSInv (c : T3TrialCtx) (cPtr : ℕ) (s : MiniState) : Prop :=
  let MutC := fun x => c.Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (c.tp.degBound + 1))
  let dBase := ttBeM c + (c.tp.degBound + 1) + ttCLoopM c + 290
  cPtr + (c.tp.degBound + 1) ≤ s.mem.length ∧
  (∀ j, j < c.tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ c.cfg.M ∧
    s.mem.getD (cPtr + j) 0 = ttCoeffsFn c j) ∧
  FrameInv c.cfg MutC c.dataBits c.witBits c.fp 24 c.s0
    (ttEnv c.cfgPtr c.t3Ptr c.xPtPtr c.trialIdx c.wOff c.reply c.memCap c.timeCap
      c.bp.irred c.bp.m (ttTBase c) (ttTDataOff c) (ttAVal c) cPtr 0 0 (ttASqInv c)
      (c.tp.degBound + 1) 0 (if ttOkAB c then 1 else 0) 0 0 (ttASq c) (ttPzVal c))
    c.vs0 c.cs0 (dBase + 2 * ttEvM c + ttBeM c + ttGmM c + ttGiM c + 410) s

private def ttAfterV (c : T3TrialCtx) (cPtr : ℕ) (s : MiniState) : Prop :=
  ∃ sAllocV v1Ptr v2Ptr l18 l22 l23, c.fp + 24 ≤ cPtr ∧ cPtr + (c.tp.degBound + 1) ≤ v1Ptr ∧
    v1Ptr + c.tp.b ≤ v2Ptr ∧ v2Ptr + c.tp.b ≤ s.mem.length ∧
    cPtr + (c.tp.degBound + 1) < 2 ^ c.cfg.W ∧ v1Ptr + c.tp.b < 2 ^ c.cfg.W ∧
    v2Ptr + c.tp.b < 2 ^ c.cfg.W ∧
    MemFrame c.cfg.M (fun x => c.fp ≤ x ∧ x < c.fp + 24) c.s0 sAllocV ∧
    (∀ j, j < c.tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ c.cfg.M ∧
      s.mem.getD (cPtr + j) 0 = ttCoeffsFn c j) ∧
    T3SlotVecMemOk c.cfg s.mem c.xPtPtr v1Ptr v2Ptr c.tp.b c.bp.m c.xPt (ttV1Fn c) (ttV2Fn c) ∧
    FrameInv c.cfg (fun x => (c.Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (c.tp.degBound + 1))) ∨
        (v1Ptr ≤ x ∧ x < v1Ptr + c.tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + c.tp.b))
      c.dataBits c.witBits c.fp 24 c.s0
      (ttEnv c.cfgPtr c.t3Ptr c.xPtPtr c.trialIdx c.wOff c.reply c.memCap c.timeCap
        c.bp.irred c.bp.m (ttTBase c) (ttTDataOff c) (ttAVal c) cPtr v1Ptr v2Ptr (ttASqInv c)
        c.tp.b l18 (if ttOkAB c then 1 else 0) 0 0 l22 l23)
      c.vs0 c.cs0
      (ttBeM c + (c.tp.degBound + 1) + ttCLoopM c + 2 * ttEvM c + ttBeM c + ttGmM c + ttGiM c +
        2 * c.tp.b + ttVLoopM c + 800) s

private def ttPostBody (c : T3TrialCtx) (s : MiniState) : Prop :=
  ∃ res, MiniMachineOk c.cfg c.Mut0 c.dataBits c.witBits s (res ++ c.vs0) c.cs0 ∧
    MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 24) c.s0 s ∧
    s.mem.length ≤ c.s0.mem.length +
      ttBodyMem c.tp.b c.tp.degBound c.bp.m c.tp.q c.tp.csMemCap ∧
    T3TrialPost c.cfg c.dataBits c.witBits c.s0.mem
      [c.cfgPtr, c.t3Ptr, c.xPtPtr, c.trialIdx, c.wOff, c.reply, c.memCap, c.timeCap]
      s.mem res

private theorem t3Trial_prefix_ok {lib : List MiniInstr} {readBEOff : ℕ}
    (c : T3TrialCtx) (hc : T3TrialHyps c)
    (hReadBE : MiniSubSpec readBEDataSliceCode lib readBEOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ c.cfg.W ∧ base + limit ≤ c.cfg.M ∧
        off + len < 2 ^ c.cfg.W ∧ base + off + len < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then c.dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80))) :
    MiniStateOk lib
      (seqMini ttSIr (seqMini ttSM (seqMini ttSTBase (seqMini ttSTDOff (ttSAVal readBEOff)))))
      c.cfg c.dataBits c.witBits (ttP0 c) (ttP5 c) (ttBeT c + 125) := by
  rcases c with ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, cfgPtr, t3Ptr, xPtPtr,
    trialIdx, wOff, reply, memCap, timeCap, bp, tp, storedTbl, xPt⟩
  rcases hc with ⟨hbp, htv, hcv, hm, htr, hwW, htb, hfp, horigFp, hfps0, hBound, hfr0, hMax⟩
  dsimp only at hbp htv hcv hm htr hwW htb hfp horigFp hfps0 hBound hfr0 hMax
  have hmS0 : T3MemOk cfg s0.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
    t3MemOk_frameFalse hfr0 hm
  have h1 : 1 ≤ bp.m := hbp.1
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hb1 : 1 ≤ tp.b := htv.1
  have hqEq : tp.q = 2 ^ bp.m := htv.2.2.1
  have hcbEq : tp.coeffBits = (tp.degBound + 1) * bp.m := htv.2.2.2.1
  have htsEq : tp.trialStride = tp.coeffBits + tp.q * tp.q * (1 + bp.D) := htv.2.2.2.2.1
  have htbEq : tp.trialBits = (2 * tp.b + 2) * bp.m := htv.2.2.2.2.2.1
  have ht0M : tp.t0 + tp.T * tp.trialBits ≤ cfg.M := htv.2.2.2.2.2.2.1
  have hmPowW : 2 ^ bp.m < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdbW : tp.degBound + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have h2bW : 2 * tp.b < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2b1W : 2 * tp.b + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hq2W : tp.q * tp.q < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.1
  have hdensW : tp.q * tp.q * tp.densInt < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.1
  have h128W : 128 * cfg.M ^ 4 * (tp.q * tp.q) + tp.q * tp.q < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.1
  have hcorrW : 2 * cfg.M ^ 4 * (tp.q * tp.q) < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqPos : 2 ≤ tp.q := by
    rw [hqEq]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
  have hq2Pos : 1 ≤ tp.q * tp.q := Nat.mul_pos (by omega) (by omega)
  have hM4W : cfg.M ^ 4 < 2 ^ cfg.W := by
    have hle1 : cfg.M ^ 4 ≤ cfg.M ^ 4 * (tp.q * tp.q) := Nat.le_mul_of_pos_right _ hq2Pos
    have hle2 : cfg.M ^ 4 * (tp.q * tp.q) ≤ 128 * cfg.M ^ 4 * (tp.q * tp.q) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    omega
  have hM2W : cfg.M * cfg.M < 2 ^ cfg.W := by
    have hle : cfg.M * cfg.M ≤ cfg.M ^ 4 := by
      rcases Nat.eq_zero_or_pos cfg.M with h0 | hpos
      · simp [h0]
      · have h1m : 1 ≤ cfg.M * cfg.M := Nat.mul_pos hpos hpos
        have h4 : cfg.M * cfg.M * (cfg.M * cfg.M) = cfg.M ^ 4 := by ring
        calc cfg.M * cfg.M = cfg.M * cfg.M * 1 := (Nat.mul_one _).symm
          _ ≤ cfg.M * cfg.M * (cfg.M * cfg.M) := Nat.mul_le_mul_left _ h1m
          _ = cfg.M ^ 4 := h4
    omega
  let tBase := wOff + tp.T + trialIdx * tp.trialStride
  let tDataOff := tp.t0 + trialIdx * tp.trialBits
  have htDataBnd : tDataOff + tp.trialBits ≤ cfg.M := by
    have h1 : (trialIdx + 1) * tp.trialBits ≤ tp.T * tp.trialBits :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tDataOff]; omega
  have htBaseBnd : tBase + tp.coeffBits ≤ wOff + tp.T + tp.T * tp.trialStride := by
    have h1 : (trialIdx + 1) * tp.trialStride ≤ tp.T * tp.trialStride :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tBase]; omega
  have htBaseW : tBase < 2 ^ cfg.W := by omega
  have htBaseCW : tBase + tp.coeffBits < 2 ^ cfg.W := by omega
  let wfClip : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let aVal := readBigEndian bp.m dataBits tDataOff
  have haValEq : readBigEndian bp.m (fun i => if i < cfg.M then dataBits (0 + i) else false)
      tDataOff = aVal :=
    t3_readBigEndian_congr bp.m fun i hi => by
      simp only [Nat.zero_add]
      have hmul : bp.m ≤ tp.trialBits := by
        rw [htbEq]; exact Nat.le_mul_of_pos_left _ (by omega)
      rw [if_pos (by omega)]
  have haLt : aVal < 2 ^ bp.m := readBigEndian_lt_two_pow _ _ _
  let coeffsFn : ℕ → ℕ := fun j => readFieldElem bp.m wfClip (tBase + j * bp.m)
  let coeffs := (List.range (tp.degBound + 1)).map coeffsFn
  let g0Val := evalGFPoly bp.irred bp.m coeffs 0
  let ok0B := decide (g0Val = reply)
  let gaVal := evalGFPoly bp.irred bp.m coeffs aVal
  let pzVal := readBigEndian bp.m dataBits (tDataOff + (2 * tp.b + 1) * bp.m)
  have hpzEq : readBigEndian bp.m (fun i => if i < cfg.M then dataBits (0 + i) else false)
      (tDataOff + (2 * tp.b + 1) * bp.m) = pzVal :=
    t3_readBigEndian_congr bp.m fun i hi => by
      simp only [Nat.zero_add]
      have hmul : (2 * tp.b + 1) * bp.m + bp.m = tp.trialBits := by rw [htbEq]; ring
      rw [if_pos (by omega)]
  let okAB := ok0B && decide (gaVal = pzVal)
  let aSq := gfMul bp.irred bp.m aVal aVal
  let aSqInv := gfInv bp.irred bp.m aSq
  have haSqLt : aSq < 2 ^ bp.m := gfMul_lt hir0 hir1
  have haSqInvLt : aSqInv < 2 ^ bp.m := t3_gfInv_lt h1 hir0 hir1
  let zFn : ℕ → ℕ := fun idx => readBigEndian bp.m dataBits (tDataOff + bp.m + idx * bp.m)
  let v1Fn : ℕ → ℕ := fun idx =>
    readBigEndian bp.m dataBits (tDataOff + (tp.b + 1) * bp.m + idx * bp.m)
  let v2Fn : ℕ → ℕ := fun idx =>
    gfMul bp.irred bp.m ((zFn idx ^^^ xPt idx) ^^^ gfMul bp.irred bp.m aVal (v1Fn idx)) aSqInv
  let slotsAllB := t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
    tp.b tp.q tBase tp.coeffBits (1 + bp.D) tp.q
  let onesCnt := t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q tp.q
  let scoreSum := t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen
    tBase tp.coeffBits (1 + bp.D) tp.q
  let okDensB := okAB && slotsAllB &&
    decide (tp.q * tp.q * tp.densInt ≤ 128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q)
  let okFinalB := okDensB && decide (tp.q * tp.q ≤ 2 * cfg.M ^ 4 * scoreSum)
  let beM := bp.m * 140 + 226
  let beT := (bp.m + 1) * 80 + 46
  let cLoopM := (tp.degBound + 2) * ttCoeffStepMem bp.m
  let cLoopT := (tp.degBound + 2) * (ttCoeffStepTime bp.m + 20)
  let evM := 81 + evalGFPolyMem bp.m (tp.degBound + 1)
  let evT := 32 + evalGFPolyTime bp.m (tp.degBound + 1)
  let gmM := bp.m * 370 + 425
  let gmT := bp.m * 198 + 288
  let giM := 50 + gfInvMem bp.m
  let giT := 20 + gfInvTime bp.m
  let vLoopM := (tp.b + 1) * ttVecStepMem bp.m
  let vLoopT := (tp.b + 1) * (ttVecStepTime bp.m + 20)
  let slLoopM := (tp.q + 1) * ttSlotOuterMem tp.q tp.csMemCap
  let slLoopT := (tp.q + 1) * (ttSlotOuterTime tp.q tp.csTimeCap + 20)
  let scLoopM := (tp.q + 1) * ttScoreStepMem bp.m tp.q tp.degBound
  let scLoopT := (tp.q + 1) * (ttScoreStepTime bp.m tp.q tp.degBound + 20)
  have hBodyMemEq : ttBodyMem tp.b tp.degBound bp.m tp.q tp.csMemCap =
      beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
        vLoopM + slLoopM + scLoopM + 4000 := rfl
  have hMaxB : s0.mem.length + (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM +
      giM + 2 * tp.b + vLoopM + slLoopM + scLoopM + 4000) ≤ cfg.maxMem := hMax
  let sIr := ttSIr
  let sM := ttSM
  let tBaseE : MiniExpr 24 :=
    .bin .add (.bin .add (.var 4) (ttLoadT3 2)) (.bin .mul (.var 3) (ttLoadT3 8))
  let sTBase := ttSTBase
  let tDOffE : MiniExpr 24 :=
    .bin .add (ttLoadT3 5) (.bin .mul (.var 3) (ttLoadT3 6))
  let sTDOff := ttSTDOff
  let sAVal := ttSAVal readBEOff
  let P0 : MiniState → Prop := fun s =>
    FrameInv cfg Mut0 dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs0 cs0 0 s
  let P1 : MiniState → Prop := fun s =>
    FrameInv cfg Mut0 dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs0 cs0 30 s
  let P2 : MiniState → Prop := fun s =>
    FrameInv cfg Mut0 dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs0 cs0 60 s
  let P3 : MiniState → Prop := fun s =>
    FrameInv cfg Mut0 dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase 0 0 0 0 0 0 0 0 0 0 0 0 0) vs0 cs0 120 s
  let P4 : MiniState → Prop := fun s =>
    FrameInv cfg Mut0 dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff 0 0 0 0 0 0 0 0 0 0 0 0) vs0 cs0 170 s
  let P5 : MiniState → Prop := fun s =>
    FrameInv cfg Mut0 dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal 0 0 0 0 0 0 0 0 0 0 0) vs0 cs0 (beM + 230) s
  let hP1 : MiniStateOk lib sIr cfg dataBits witBits P0 P1 20 :=
    miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
      (by have : (ttLoadCfg 0).timeCost ≤ 12 := (by decide); omega)
      (miniStateOk_setVar (i := (8 : Fin 24)) (e := ttLoadCfg 0) (envOf := readEnv fp 24)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hC0 := ttLoadCfg_ok hm (by omega) hfp hfr0 hf rfl (idx := 0) (by decide)
          have hmE : (ttLoadCfg 0).memCost ≤ 14 := by decide
          exact ⟨hf, hC0.1, tt_setvar_4000 s.mem.length s0.mem.length 0 (ttLoadCfg 0).memCost
            (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
              vLoopM + slLoopM + scLoopM) cfg.maxMem hf.2.2 (by omega) (by decide) hMaxB⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          have hC0 := ttLoadCfg_ok hm (by omega) hfp hfr0 hf rfl (idx := 0) (by decide)
          rw [show (ttLoadCfg 0).eval cfg witBits s.mem _ = bp.irred from hC0.2,
            ttEnv_upd.1] at hf'
          have hmE : (ttLoadCfg 0).memCost ≤ 14 := by decide
          exact ⟨hf'.1, hf'.2.1, bd_post2 hf'.2.2 (by omega)⟩))
  let hP2 : MiniStateOk lib sM cfg dataBits witBits P1 P2 20 :=
    miniStateOk_mono (c' := 20) (fun _ h => h) (fun _ h => h)
      (by have : (ttLoadCfg 1).timeCost ≤ 12 := (by decide); omega)
      (miniStateOk_setVar (i := (9 : Fin 24)) (e := ttLoadCfg 1) (envOf := readEnv fp 24)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hC1 := ttLoadCfg_ok hm (by omega) hfp hfr0 hf rfl (idx := 1) (by decide)
          have hmE : (ttLoadCfg 1).memCost ≤ 14 := by decide
          exact ⟨hf, hC1.1, tt_setvar_4000 s.mem.length s0.mem.length 30 (ttLoadCfg 1).memCost
            (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
              vLoopM + slLoopM + scLoopM) cfg.maxMem hf.2.2 (by omega) (by decide) hMaxB⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          have hC1 := ttLoadCfg_ok hm (by omega) hfp hfr0 hf rfl (idx := 1) (by decide)
          rw [show (ttLoadCfg 1).eval cfg witBits s.mem _ = bp.m from hC1.2,
            ttEnv_upd.2.1] at hf'
          have hmE : (ttLoadCfg 1).memCost ≤ 14 := by decide
          exact ⟨hf'.1, hf'.2.1, bd_post2 hf'.2.2 (by omega)⟩))
  let hP3 : MiniStateOk lib sTBase cfg dataBits witBits P2 P3 30 :=
    miniStateOk_mono (c' := 30) (fun _ h => h) (fun _ h => h)
      (by have : tBaseE.timeCost ≤ 25 := (by decide); omega)
      (miniStateOk_setVar (i := (10 : Fin 24)) (e := tBaseE) (P := P2) (Q := P3)
        (Δ := 60) (envOf := readEnv fp 24)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          let env2 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m 0 0 0 0 0 0 0 0 0 0 0 0 0 0
          have hT2 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 2) (by decide)
          have hT8 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 8) (by decide)
          change (ttLoadT3 2).safe cfg witBits s.mem env2 ∧
            (ttLoadT3 2).eval cfg witBits s.mem env2 = tp.T at hT2
          change (ttLoadT3 8).safe cfg witBits s.mem env2 ∧
            (ttLoadT3 8).eval cfg witBits s.mem env2 = tp.trialStride at hT8
          have hv3 : env2 3 = trialIdx := rfl
          have hv4 : env2 4 = wOff := rfl
          have hmE : tBaseE.memCost ≤ 50 := by decide
          have hwt1 : wOff + tp.T < 2 ^ cfg.W := by
            have := hwW; omega
          have hwt2 : tp.T * tp.trialStride < 2 ^ cfg.W := by
            have := hwW; omega
          have hSafe : tBaseE.safe cfg witBits s.mem env2 :=
            ⟨by simp [isMiniBinOp],
              ⟨by simp [isMiniBinOp], trivial, hT2.1,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   rw [hv4, hT2.2]; exact hwt1⟩,
              ⟨by simp [isMiniBinOp], trivial, hT8.1,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   rw [hv3, hT8.2]
                   exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt htr)) hwt2⟩,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                 rw [hv4, hv3, hT2.2, hT8.2]; exact htBaseW⟩
          exact ⟨hf, hSafe, tt_setvar_4000 s.mem.length s0.mem.length 60 tBaseE.memCost
            (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
              vLoopM + slLoopM + scLoopM) cfg.maxMem hf.2.2 hmE (by decide) hMaxB⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          let env2 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m 0 0 0 0 0 0 0 0 0 0 0 0 0 0
          have hT2 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 2) (by decide)
          have hT8 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 8) (by decide)
          change (ttLoadT3 2).safe cfg witBits s.mem env2 ∧
            (ttLoadT3 2).eval cfg witBits s.mem env2 = tp.T at hT2
          change (ttLoadT3 8).safe cfg witBits s.mem env2 ∧
            (ttLoadT3 8).eval cfg witBits s.mem env2 = tp.trialStride at hT8
          have hv3 : env2 3 = trialIdx := rfl
          have hv4 : env2 4 = wOff := rfl
          have hEv : tBaseE.eval cfg witBits s.mem env2 = tBase := by
            dsimp only [tBaseE, MiniExpr.eval, miniBinEval, tBase]
            rw [hv4, hv3, hT2.2, hT8.2]
          rw [hEv, ttEnv_upd.2.2.1] at hf'
          have hmE : tBaseE.memCost ≤ 50 := by decide
          exact ⟨hf'.1, hf'.2.1, bd_post2 hf'.2.2 (by omega)⟩))
  let hP4 : MiniStateOk lib sTDOff cfg dataBits witBits P3 P4 25 :=
    miniStateOk_mono (c' := 25) (fun _ h => h) (fun _ h => h)
      (by have : tDOffE.timeCost ≤ 20 := (by decide); omega)
      (miniStateOk_setVar (i := (11 : Fin 24)) (e := tDOffE) (P := P3) (Q := P4)
        (Δ := 120) (envOf := readEnv fp 24)
        (fun s hf => by
          rw [miniFrameOk_readEnv_eq hf.1]
          let env3 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase 0 0 0 0 0 0 0 0 0 0 0 0 0
          have hT5 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 5) (by decide)
          have hT6 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 6) (by decide)
          change (ttLoadT3 5).safe cfg witBits s.mem env3 ∧
            (ttLoadT3 5).eval cfg witBits s.mem env3 = tp.t0 at hT5
          change (ttLoadT3 6).safe cfg witBits s.mem env3 ∧
            (ttLoadT3 6).eval cfg witBits s.mem env3 = tp.trialBits at hT6
          have hv3 : env3 3 = trialIdx := rfl
          have hmE : tDOffE.memCost ≤ 40 := by decide
          have hmul : trialIdx * tp.trialBits ≤ tp.T * tp.trialBits :=
            Nat.mul_le_mul_right _ (le_of_lt htr)
          have hmulW : trialIdx * tp.trialBits < 2 ^ cfg.W :=
            lt_of_le_of_lt hmul (lt_of_le_of_lt (by omega) cfg.hMW)
          have htotW : tp.t0 + trialIdx * tp.trialBits < 2 ^ cfg.W :=
            lt_of_le_of_lt (by dsimp only [tDataOff] at htDataBnd; omega) cfg.hMW
          have hSafe : tDOffE.safe cfg witBits s.mem env3 :=
            ⟨by simp [isMiniBinOp], hT5.1,
              ⟨by simp [isMiniBinOp], trivial, hT6.1,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   rw [hv3, hT6.2]; exact hmulW⟩,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                 rw [hv3, hT5.2, hT6.2]; exact htotW⟩
          exact ⟨hf, hSafe, tt_setvar_4000 s.mem.length s0.mem.length 120 tDOffE.memCost
            (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
              vLoopM + slLoopM + scLoopM) cfg.maxMem hf.2.2 (by omega) (by decide) hMaxB⟩)
        (fun s s' hf hf' _ => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          let env3 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase 0 0 0 0 0 0 0 0 0 0 0 0 0
          have hT5 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 5) (by decide)
          have hT6 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 6) (by decide)
          change (ttLoadT3 5).safe cfg witBits s.mem env3 ∧
            (ttLoadT3 5).eval cfg witBits s.mem env3 = tp.t0 at hT5
          change (ttLoadT3 6).safe cfg witBits s.mem env3 ∧
            (ttLoadT3 6).eval cfg witBits s.mem env3 = tp.trialBits at hT6
          have hv3 : env3 3 = trialIdx := rfl
          have hEv : tDOffE.eval cfg witBits s.mem env3 = tDataOff := by
            dsimp only [tDOffE, MiniExpr.eval, miniBinEval, tDataOff]
            rw [hv3, hT5.2, hT6.2]
          rw [hEv, ttEnv_upd.2.2.2.1] at hf'
          have hmE : tDOffE.memCost ≤ 40 := by decide
          exact ⟨hf'.1, hf'.2.1, bd_post2 hf'.2.2 (by omega)⟩))
  let aAVal : List (MiniExpr 24) := [.var 9, .var 11, .const 0, .dataLen]
  let hP5 : MiniStateOk lib sAVal cfg dataBits witBits P4 P5 (beT + 30) := by
    intro _ hext
    refine (miniStateOk_mono (lib := lib) (c' := beT + 30) (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_callSet (cfg := cfg) (Mut := Mut0) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs0) (cs := cs0)
      (P := P4) (Q := P5) (Δ := 170) (i := 12) (argEs := aAVal)
      (PreMem := fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (PostMem := fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then dataBits (base + i) else false) off])
      (MemExtra := fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (TimeCost := fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80))
      (maxExtra := beM) (maxTime := beT) (envOf := readEnv fp 24) hReadBE
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s hf => by
        rw [miniFrameOk_readEnv_eq hf.1]
        let env4 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff 0 0 0 0 0 0 0 0 0 0 0 0
        have hv9 : env4 9 = bp.m := rfl
        have hv11 : env4 11 = tDataOff := rfl
        have hevA : evalArgs cfg witBits s.mem env4 aAVal = [bp.m, tDataOff, 0, cfg.M] := by
          dsimp only [aAVal, evalArgs, List.map, MiniExpr.eval]
          rw [hv9, hv11]
        have hmA : argsMemCost aAVal ≤ 40 := by decide
        have htbm : bp.m ≤ tp.trialBits := by
          rw [htbEq]; exact Nat.le_mul_of_pos_left bp.m (Nat.succ_pos _)
        have hdmM : tDataOff + bp.m ≤ cfg.M :=
          le_trans (Nat.add_le_add_left htbm tDataOff) htDataBnd
        refine ⟨hf, ⟨trivial, trivial, Nat.two_pow_pos _, trivial, trivial⟩,
          ⟨bp.m, tDataOff, 0, cfg.M, rfl, hmPowW, by rw [Nat.zero_add],
            lt_of_le_of_lt hdmM cfg.hMW,
            lt_of_le_of_lt (by rwa [Nat.zero_add]) cfg.hMW⟩,
          by
            rw [hevA, show ([bp.m, tDataOff, 0, cfg.M] : List ℕ).getD 0 0 = bp.m from rfl]
            change 6 + 4 + 14 * 4 + (bp.m * 140 + 160) ≤ bp.m * 140 + 226
            rw [Nat.add_comm (bp.m * 140) 160, ← Nat.add_assoc, Nat.add_comm _ (bp.m * 140)],
          by
            rw [hevA, show ([bp.m, tDataOff, 0, cfg.M] : List ℕ).getD 0 0 = bp.m from rfl]
            change 2 + 6 * 4 + (20 + (bp.m + 1) * 80) ≤ (bp.m + 1) * 80 + 46
            rw [Nat.add_comm 20 ((bp.m + 1) * 80), ← Nat.add_assoc,
              Nat.add_comm _ ((bp.m + 1) * 80)],
          by
          rw [hevA]
          have h0 : ([bp.m, tDataOff, 0, cfg.M] : List ℕ).getD 0 0 = bp.m := rfl
          have h1 : 6 + 4 + 14 * 4 + (bp.m * 140 + 160) = beM := by dsimp only [beM]; omega
          rw [h0, h1]
          exact tt_pre_be beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM (2 * tp.b)
            vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length 170
            (argsMemCost aAVal) hf.2.2 le_rfl hmA hMaxB⟩)
      (fun s s' rv hf hf' _ hpost => by
        rcases hpost with ⟨len', off', base', lim', ha, hres⟩
        rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
        let env4 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff 0 0 0 0 0 0 0 0 0 0 0 0
        have hv9 : env4 9 = bp.m := rfl
        have hv11 : env4 11 = tDataOff := rfl
        have hevA : evalArgs cfg witBits s.mem env4 aAVal = [bp.m, tDataOff, 0, cfg.M] := by
          dsimp only [aAVal, evalArgs, List.map, MiniExpr.eval]
          rw [hv9, hv11]
        rw [hevA] at ha
        simp only [List.cons.injEq, and_true] at ha
        rcases ha with ⟨rfl, rfl, rfl, rfl⟩
        simp only [List.cons.injEq, and_true] at hres
        rw [hres, haValEq, ttEnv_upd.2.2.2.2.1] at hf'
        have hmA : argsMemCost aAVal ≤ 40 := by decide
        exact ⟨hf'.1, hf'.2.1, tt_post_be hmA hf'.2.2⟩))) hext
    have : argsTimeCost aAVal ≤ 20 := by decide
    omega
  intro code hext
  exact miniStateOk_mono (c' := beT + 125) (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hP1 (miniStateOk_seq hP2 (miniStateOk_seq hP3
      (miniStateOk_seq hP4 hP5)))) hext

private theorem t3Trial_afterC_ok {lib : List MiniInstr} {readFEOff : ℕ}
    (c : T3TrialCtx) (hc : T3TrialHyps c)
    (hReadFE : MiniSubSpec readFEWitCode lib readFEOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ c.cfg.W ∧ off + m < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ m off, args = [m, off] ∧
        res = [readFieldElem m (fun i => if i < c.cfg.wLen then c.witBits i else false) off])
      (fun args => 5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100))
      (fun args => 2 + 6 * 2 + (28 + (args.getD 0 0 + 1) * 65))) :
    MiniStateOk lib (seqMini ttAllocC (seqMini ttInitC (ttLoopC readFEOff)))
      c.cfg c.dataBits c.witBits (ttP5 c) (fun s => ∃ cPtr, ttAfterC c cPtr s)
      (ttCLoopT c + 30) := by
  rcases c with ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, cfgPtr, t3Ptr, xPtPtr,
    trialIdx, wOff, reply, memCap, timeCap, bp, tp, storedTbl, xPt⟩
  rcases hc with ⟨hbp, htv, hcv, hm, htr, hwW, htb, hfp, horigFp, hfps0, hBound, hfr0, hMax⟩
  dsimp only at hbp htv hcv hm htr hwW htb hfp horigFp hfps0 hBound hfr0 hMax
  have hmS0 : T3MemOk cfg s0.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
    t3MemOk_frameFalse hfr0 hm
  have h1 : 1 ≤ bp.m := hbp.1
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hb1 : 1 ≤ tp.b := htv.1
  have hqEq : tp.q = 2 ^ bp.m := htv.2.2.1
  have hcbEq : tp.coeffBits = (tp.degBound + 1) * bp.m := htv.2.2.2.1
  have htsEq : tp.trialStride = tp.coeffBits + tp.q * tp.q * (1 + bp.D) := htv.2.2.2.2.1
  have htbEq : tp.trialBits = (2 * tp.b + 2) * bp.m := htv.2.2.2.2.2.1
  have ht0M : tp.t0 + tp.T * tp.trialBits ≤ cfg.M := htv.2.2.2.2.2.2.1
  have hmPowW : 2 ^ bp.m < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdbW : tp.degBound + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have h2bW : 2 * tp.b < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2b1W : 2 * tp.b + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hq2W : tp.q * tp.q < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.1
  have hdensW : tp.q * tp.q * tp.densInt < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.1
  have h128W : 128 * cfg.M ^ 4 * (tp.q * tp.q) + tp.q * tp.q < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.1
  have hcorrW : 2 * cfg.M ^ 4 * (tp.q * tp.q) < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqPos : 2 ≤ tp.q := by
    rw [hqEq]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
  have hq2Pos : 1 ≤ tp.q * tp.q := Nat.mul_pos (by omega) (by omega)
  have hM4W : cfg.M ^ 4 < 2 ^ cfg.W := by
    have hle1 : cfg.M ^ 4 ≤ cfg.M ^ 4 * (tp.q * tp.q) := Nat.le_mul_of_pos_right _ hq2Pos
    have hle2 : cfg.M ^ 4 * (tp.q * tp.q) ≤ 128 * cfg.M ^ 4 * (tp.q * tp.q) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    omega
  have hM2W : cfg.M * cfg.M < 2 ^ cfg.W := by
    have hle : cfg.M * cfg.M ≤ cfg.M ^ 4 := by
      rcases Nat.eq_zero_or_pos cfg.M with h0 | hpos
      · simp [h0]
      · have h1m : 1 ≤ cfg.M * cfg.M := Nat.mul_pos hpos hpos
        have h4 : cfg.M * cfg.M * (cfg.M * cfg.M) = cfg.M ^ 4 := by ring
        calc cfg.M * cfg.M = cfg.M * cfg.M * 1 := (Nat.mul_one _).symm
          _ ≤ cfg.M * cfg.M * (cfg.M * cfg.M) := Nat.mul_le_mul_left _ h1m
          _ = cfg.M ^ 4 := h4
    omega
  let tBase := wOff + tp.T + trialIdx * tp.trialStride
  let tDataOff := tp.t0 + trialIdx * tp.trialBits
  have htDataBnd : tDataOff + tp.trialBits ≤ cfg.M := by
    have h1 : (trialIdx + 1) * tp.trialBits ≤ tp.T * tp.trialBits :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tDataOff]; omega
  have htBaseBnd : tBase + tp.coeffBits ≤ wOff + tp.T + tp.T * tp.trialStride := by
    have h1 : (trialIdx + 1) * tp.trialStride ≤ tp.T * tp.trialStride :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tBase]; omega
  have htBaseW : tBase < 2 ^ cfg.W := by omega
  have htBaseCW : tBase + tp.coeffBits < 2 ^ cfg.W := by omega
  let wfClip : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let aVal := readBigEndian bp.m dataBits tDataOff
  have haLt : aVal < 2 ^ bp.m := readBigEndian_lt_two_pow _ _ _
  let coeffsFn : ℕ → ℕ := fun j => readFieldElem bp.m wfClip (tBase + j * bp.m)
  let coeffs := (List.range (tp.degBound + 1)).map coeffsFn
  let g0Val := evalGFPoly bp.irred bp.m coeffs 0
  let ok0B := decide (g0Val = reply)
  let gaVal := evalGFPoly bp.irred bp.m coeffs aVal
  let pzVal := readBigEndian bp.m dataBits (tDataOff + (2 * tp.b + 1) * bp.m)
  have hpzEq : readBigEndian bp.m (fun i => if i < cfg.M then dataBits (0 + i) else false)
      (tDataOff + (2 * tp.b + 1) * bp.m) = pzVal :=
    t3_readBigEndian_congr bp.m fun i hi => by
      simp only [Nat.zero_add]
      have hmul : (2 * tp.b + 1) * bp.m + bp.m = tp.trialBits := by rw [htbEq]; ring
      rw [if_pos (by omega)]
  let okAB := ok0B && decide (gaVal = pzVal)
  let aSq := gfMul bp.irred bp.m aVal aVal
  let aSqInv := gfInv bp.irred bp.m aSq
  have haSqLt : aSq < 2 ^ bp.m := gfMul_lt hir0 hir1
  have haSqInvLt : aSqInv < 2 ^ bp.m := t3_gfInv_lt h1 hir0 hir1
  let zFn : ℕ → ℕ := fun idx => readBigEndian bp.m dataBits (tDataOff + bp.m + idx * bp.m)
  let v1Fn : ℕ → ℕ := fun idx =>
    readBigEndian bp.m dataBits (tDataOff + (tp.b + 1) * bp.m + idx * bp.m)
  let v2Fn : ℕ → ℕ := fun idx =>
    gfMul bp.irred bp.m ((zFn idx ^^^ xPt idx) ^^^ gfMul bp.irred bp.m aVal (v1Fn idx)) aSqInv
  let slotsAllB := t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
    tp.b tp.q tBase tp.coeffBits (1 + bp.D) tp.q
  let onesCnt := t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q tp.q
  let scoreSum := t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen
    tBase tp.coeffBits (1 + bp.D) tp.q
  let okDensB := okAB && slotsAllB &&
    decide (tp.q * tp.q * tp.densInt ≤ 128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q)
  let okFinalB := okDensB && decide (tp.q * tp.q ≤ 2 * cfg.M ^ 4 * scoreSum)
  let beM := bp.m * 140 + 226
  let beT := (bp.m + 1) * 80 + 46
  let cLoopM := (tp.degBound + 2) * ttCoeffStepMem bp.m
  let cLoopT := (tp.degBound + 2) * (ttCoeffStepTime bp.m + 20)
  let evM := 81 + evalGFPolyMem bp.m (tp.degBound + 1)
  let evT := 32 + evalGFPolyTime bp.m (tp.degBound + 1)
  let gmM := bp.m * 370 + 425
  let gmT := bp.m * 198 + 288
  let giM := 50 + gfInvMem bp.m
  let giT := 20 + gfInvTime bp.m
  let vLoopM := (tp.b + 1) * ttVecStepMem bp.m
  let vLoopT := (tp.b + 1) * (ttVecStepTime bp.m + 20)
  let slLoopM := (tp.q + 1) * ttSlotOuterMem tp.q tp.csMemCap
  let slLoopT := (tp.q + 1) * (ttSlotOuterTime tp.q tp.csTimeCap + 20)
  let scLoopM := (tp.q + 1) * ttScoreStepMem bp.m tp.q tp.degBound
  let scLoopT := (tp.q + 1) * (ttScoreStepTime bp.m tp.q tp.degBound + 20)
  have hBodyMemEq : ttBodyMem tp.b tp.degBound bp.m tp.q tp.csMemCap =
      beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
        vLoopM + slLoopM + scLoopM + 4000 := rfl
  have hMaxB : s0.mem.length + (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM +
      giM + 2 * tp.b + vLoopM + slLoopM + scLoopM + 4000) ≤ cfg.maxMem := hMax
  let lenE : MiniExpr 24 := .bin .add (ttLoadT3 1) (.const 1)
  let allocC := ttAllocC
  let initC := ttInitC
  let loopC := ttLoopC readFEOff
  let P5 : MiniState → Prop := fun s =>
    FrameInv cfg Mut0 dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal 0 0 0 0 0 0 0 0 0 0 0) vs0 cs0 (beM + 230) s
  let AfterC : ℕ → MiniState → Prop := fun cPtr s =>
    ∃ sAllocC l22, s0.mem.length ≤ cPtr ∧ fp + 24 ≤ cPtr ∧
      cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
      cPtr + (tp.degBound + 1) < 2 ^ cfg.W ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) s0 sAllocC ∧
      cPtr + (tp.degBound + 1) ≤ sAllocC.mem.length ∧
      MemFrame cfg.M
        (fun x => (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)) ∨ (fp ≤ x ∧ x < fp + 24))
        sAllocC s ∧
      (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      FrameInv cfg (fun x => Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)))
        dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0 0 0 0 l22 0)
        vs0 cs0 (beM + (tp.degBound + 1) + cLoopM + 290) s
  have hAfterC : MiniStateOk lib (seqMini allocC (seqMini initC loopC)) cfg dataBits witBits
      P5 (fun s => ∃ cPtr, AfterC cPtr s) (cLoopT + 30) := by
    let S6At : ℕ → MiniState → Prop := fun cPtr s =>
      ∃ sAllocC, s0.mem.length ≤ cPtr ∧ fp + 24 ≤ cPtr ∧
        cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
        cPtr + (tp.degBound + 1) < 2 ^ cfg.W ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) s0 sAllocC ∧
        cPtr + (tp.degBound + 1) ≤ sAllocC.mem.length ∧
        MemFrame cfg.M
          (fun x => (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)) ∨ (fp ≤ x ∧ x < fp + 24))
          sAllocC s ∧
        FrameInv cfg (fun x => Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)))
          dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 0 0 0 0 0 0 0)
          vs0 cs0 (beM + (tp.degBound + 1) + 270) s
    let S7At : ℕ → MiniState → Prop := fun cPtr s =>
      ∃ sAllocC, s0.mem.length ≤ cPtr ∧ fp + 24 ≤ cPtr ∧
        cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
        cPtr + (tp.degBound + 1) < 2 ^ cfg.W ∧
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) s0 sAllocC ∧
        cPtr + (tp.degBound + 1) ≤ sAllocC.mem.length ∧
        MemFrame cfg.M
          (fun x => (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)) ∨ (fp ≤ x ∧ x < fp + 24))
          sAllocC s ∧
        FrameInv cfg (fun x => Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)))
          dataBits witBits fp 24 s0
          (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 0 0 0 0 0 0 0)
          vs0 cs0 (beM + (tp.degBound + 1) + 290) s
    have hAllocC : MiniStateOk lib allocC cfg dataBits witBits
        P5 (fun s => ∃ cPtr, S6At cPtr s) 16 :=
      let envC0 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal 0 0 0 0 0 0 0 0 0 0 0
      miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
        (by have : lenE.timeCost ≤ 10 := (by decide); omega)
        (miniStateOk_allocSet (cfg := cfg) (Mut := Mut0) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0)
          (i := 13) (lenE := lenE) (envOf := readEnv fp 24)
          (P := P5) (Q := fun s => ∃ cPtr, S6At cPtr s) (Δ := beM + 230)
          (fun s hf => by
            dsimp only [P5] at hf
            rw [miniFrameOk_readEnv_eq hf.1]
            change FrameInv cfg Mut0 dataBits witBits fp 24 s0 envC0 vs0 cs0 (beM + 230) s at hf
            have hT1 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 1) (by decide)
            have hT1d : (ttLoadT3 1).eval cfg witBits s.mem envC0 = tp.degBound := hT1.2
            have hmE : lenE.memCost ≤ 20 := by decide
            have hSafe : lenE.safe cfg witBits s.mem envC0 :=
              ⟨by simp [isMiniBinOp], hT1.1, h1W,
                by dsimp only [MiniExpr.eval]; rw [hT1d]; exact hdbW⟩
            have hEv : lenE.eval cfg witBits s.mem envC0 = tp.degBound + 1 := by
              dsimp only [lenE, MiniExpr.eval, miniBinEval]; rw [hT1d]
            change FrameInv cfg Mut0 dataBits witBits fp 24 s0 envC0 vs0 cs0 (beM + 230) s ∧
              lenE.safe cfg witBits s.mem envC0 ∧
              s.mem.length + lenE.eval cfg witBits s.mem envC0 + lenE.memCost + 18 ≤
                cfg.maxMem
            rw [hEv]
            exact ⟨hf, hSafe, tt_pre_allocC beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM
              (2 * tp.b) vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
              (beM + 230) lenE.memCost hf.2.2 le_rfl hmE hMaxB⟩)
          (fun s s' ptr hf hp1 _ hf' hfr' hz => by
            dsimp only [P5] at hf
            rw [miniFrameOk_readEnv_eq hf.1] at hf' hz
            change FrameInv cfg Mut0 dataBits witBits fp 24 s0 envC0 vs0 cs0 (beM + 230) s at hf
            have hT1 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 1) (by decide)
            have hT1d : (ttLoadT3 1).eval cfg witBits s.mem envC0 = tp.degBound := hT1.2
            have hEv : lenE.eval cfg witBits s.mem envC0 = tp.degBound + 1 := by
              dsimp only [lenE, MiniExpr.eval, miniBinEval]; rw [hT1d]
            rw [hEv] at hz
            rw [hEv, ttEnv_upd.2.2.2.2.2.1] at hf'
            have hptFp : fp + 24 ≤ ptr := le_trans hf.1.2.2.1 hp1
            have hlenS : ptr + (tp.degBound + 1) ≤ s'.mem.length := by
              have hsome := hz tp.degBound (Nat.lt_succ_self _)
              have hlt : ptr + tp.degBound < s'.mem.length := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsome; cases hsome
              omega
            have hmE : lenE.memCost ≤ 20 := by decide
            have hf'Post : s'.mem.length ≤ s0.mem.length + (beM + (tp.degBound + 1) + 270) :=
              tt_post_allocC hmE hf'.2.2
            have hMemLe : s'.mem.length ≤ cfg.maxMem :=
              tt_mem_le_allocC beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM (2 * tp.b)
                vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s'.mem.length hf'Post hMaxB
            have hptrW : ptr + (tp.degBound + 1) < 2 ^ cfg.W :=
              lt_of_le_of_lt (le_trans hlenS hMemLe) cfg.hMaxW
            exact ⟨ptr, s', le_trans hf.2.1.1 hp1, hptFp, hlenS, hptrW,
              memFrame_frameMut_trans hf.2.1 hfr', hlenS, memFrame_refl_t3 _ _ s',
              hf'.1, hf'.2.1, hf'Post⟩))
    have hInitC : MiniStateOk lib initC cfg dataBits witBits
        (fun s => ∃ cPtr, S6At cPtr s) (fun s => ∃ cPtr, S7At cPtr s) 10 :=
      fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc'
          ⟨cPtr, sAllocC, hcAlloc, hptFp, hlenS, hptrW, hfrS, hlenA, hfrA, hf⟩ hcont' =>
        let MutC := fun x => Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1))
        let hS := miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (i := (17 : Fin 24)) (e := (.const 0 : MiniExpr 24))
            (envOf := readEnv fp 24)
            (P := fun s => cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
              MemFrame cfg.M
                (fun x => (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1)) ∨ (fp ≤ x ∧ x < fp + 24))
                sAllocC s ∧
              FrameInv cfg MutC dataBits witBits fp 24 s0
                (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                  bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 0 0 0 0 0 0 0)
                vs0 cs0 (beM + (tp.degBound + 1) + 270) s)
            (Q := fun s => ∃ cP, S7At cP s)
            (fun s ⟨_, _, hf1⟩ => by
              rw [miniFrameOk_readEnv_eq hf1.1]
              exact ⟨hf1, Nat.two_pow_pos _, by
                change s.mem.length + 2 + 14 ≤ cfg.maxMem
                exact tt_pre_initC beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM
                  (2 * tp.b) vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
                  (beM + (tp.degBound + 1) + 270) hf1.2.2 le_rfl hMaxB⟩)
            (fun s s' ⟨hlenS1, hfrA1, hf1⟩ hf' hfr' => by
              rw [miniFrameOk_readEnv_eq hf1.1, ttEnv_upd.2.2.2.2.2.2.2.2.2.1] at hf'
              have hfrA' := memFrame_alloc_fp_step hfrA1 hfr'
              have hm0 : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
              have hf2 : s'.mem.length ≤
                  s0.mem.length + (beM + (tp.degBound + 1) + 270 + 2 + 10) := by
                simpa only [hm0] using hf'.2.2
              have hf'Post : s'.mem.length ≤
                  s0.mem.length + (beM + (tp.degBound + 1) + 290) := by
                rw [Nat.add_assoc (beM + (tp.degBound + 1)) 270 2,
                  Nat.add_assoc (beM + (tp.degBound + 1)) 270 (2 + 10)] at hf2
                exact le_trans hf2
                  (Nat.add_le_add_left
                    (Nat.add_le_add_left (by decide : 270 + (2 + 10) ≤ 290)
                      (beM + (tp.degBound + 1)))
                    s0.mem.length)
              exact ⟨cPtr, sAllocC, hcAlloc, hptFp, le_trans hlenS1 hfr'.1, hptrW, hfrS,
                hlenA, hfrA', hf'.1, hf'.2.1, hf'Post⟩))
        hS he' hc' hrel' hlen' hpc' ⟨hlenS, hfrA, hf⟩ hcont'
    have hLoopC : MiniStateOk lib loopC cfg dataBits witBits
        (fun s => ∃ cPtr, S7At cPtr s) (fun s => ∃ cPtr, AfterC cPtr s) cLoopT :=
      fun {c'} he' off' ms' b' rem' hc' hrel' hlen' hpc'
          ⟨cPtr, sAllocC, hcAlloc, hptFp, hlenS, hptrW, hfrS, hlenA, hfrA, hf⟩ hcont' =>
        let MutC := fun x => Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1))
        have hMutC : ∀ x, cPtr ≤ x → x < cPtr + (tp.degBound + 1) → MutC x :=
          fun _ h1 h2 => Or.inr ⟨h1, h2⟩
        ttFillCoeffsLoop_execOk (sAlloc := sAllocC)
          (vs := vs0) (cs := cs0) (cfgPtr := cfgPtr) (t3Ptr := t3Ptr) (xPtPtr := xPtPtr)
          (trialIdx := trialIdx) (wOff := wOff) (reply := reply) (memCap := memCap)
          (timeCap := timeCap) (tBase := tBase) (tDataOff := tDataOff) (aVal := aVal)
          (cPtr := cPtr) (ΔBase := beM + (tp.degBound + 1) + 290)
          (bp := bp) (tp := tp) (storedTbl := storedTbl) (xPt := xPt)
          readFEOff hReadFE hbp htv hm (by omega) hfr0 hMutC hptFp hlenA hfp hptrW
          htBaseCW hcAlloc (fun s Δ hlen hΔ =>
            bd_mem2_max hlen (tt_bud_loopc beM (tp.degBound + 1) tp.degBound bp.m
              (2 * evM) beM gmM giM (2 * tp.b) vLoopM slLoopM scLoopM Δ _ hΔ rfl) hMaxB)
          he' hc' hrel' hlen' hpc' ⟨hlenS, hfrA, hf⟩
          fun s hpc'' ⟨l22, hlenS', hfrA', hvals, hf'⟩ =>
            hcont' s hpc'' ⟨cPtr, sAllocC, l22, hcAlloc, hptFp, hlenS', hptrW, hfrS, hlenA,
              hfrA', hvals, hf'.1, hf'.2.1,
              by have := hf'.2.2; dsimp only [cLoopM]; omega⟩
    intro code hext
    exact miniStateOk_mono (c' := cLoopT + 30) (fun _ h => h) (fun _ h => h) (by omega)
      (miniStateOk_seq hAllocC (miniStateOk_seq hInitC hLoopC)) hext
  intro code hext
  exact hAfterC hext

private theorem t3Trial_afterV_poly_ok {lib : List MiniInstr}
    {readBEOff gfMulOff gfInvOff evalGFPolyOff : ℕ}
    (c : T3TrialCtx) (hc : T3TrialHyps c)
    (cPtr l22_0 : ℕ) (hptFp : c.fp + 24 ≤ cPtr)
    (hptrW : cPtr + (c.tp.degBound + 1) < 2 ^ c.cfg.W)
    (hReadBE : MiniSubSpec readBEDataSliceCode lib readBEOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ c.cfg.W ∧ base + limit ≤ c.cfg.M ∧
        off + len < 2 ^ c.cfg.W ∧ base + off + len < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then c.dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod)
      lib gfMulOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < c.cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hGfInv : MiniSubSpec (gfInvCode fieldOffs.offGfPowLoop) lib gfInvOff
      c.cfg c.dataBits c.witBits
      (fun _ args => ∃ irred m a, args = [irred, m, a] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < c.cfg.W)
      (fun _ args _ res => ∃ irred m a, args = [irred, m, a] ∧ res = [gfInv irred m a])
      (fun args => 4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0))
      (fun args => 2 + 6 * 3 + gfInvTime (args.getD 1 0)))
    (hPoly : MiniSubSpec (evalGFPolyMemCode fieldOffs.offGfMul) lib evalGFPolyOff
      c.cfg c.dataBits c.witBits
      (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < c.cfg.W ∧
        len < 2 ^ c.cfg.W ∧ ptr + len < 2 ^ c.cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ c.cfg.M ∧
          m0.getD (ptr + j) 0 < 2 ^ m))
      (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ c.cfg.M ∧
            m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m
            ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0))) :
    MiniStateOk lib
      (seqMini (ttCallG0 evalGFPolyOff) (seqMini ttSetOk0 (seqMini (ttCallGa evalGFPolyOff)
        (seqMini (ttCallPz readBEOff) (seqMini ttSetOkA (seqMini (ttCallASq gfMulOff)
          (ttCallInv gfInvOff)))))))
      c.cfg c.dataBits c.witBits (ttInvPre c cPtr l22_0) (ttSInv c cPtr)
      (2 * ttEvT c + ttBeT c + ttGmT c + ttGiT c + 220) := by
  rcases c with ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, cfgPtr, t3Ptr, xPtPtr,
    trialIdx, wOff, reply, memCap, timeCap, bp, tp, storedTbl, xPt⟩
  rcases hc with ⟨hbp, htv, hcv, hm, htr, hwW, htb, hfp, horigFp, hfps0, hBound, hfr0, hMax⟩
  dsimp only at hbp htv hcv hm htr hwW htb hfp horigFp hfps0 hBound hfr0 hMax
  have hmS0 : T3MemOk cfg s0.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
    t3MemOk_frameFalse hfr0 hm
  have h1 : 1 ≤ bp.m := hbp.1
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hb1 : 1 ≤ tp.b := htv.1
  have hqEq : tp.q = 2 ^ bp.m := htv.2.2.1
  have hcbEq : tp.coeffBits = (tp.degBound + 1) * bp.m := htv.2.2.2.1
  have htsEq : tp.trialStride = tp.coeffBits + tp.q * tp.q * (1 + bp.D) := htv.2.2.2.2.1
  have htbEq : tp.trialBits = (2 * tp.b + 2) * bp.m := htv.2.2.2.2.2.1
  have ht0M : tp.t0 + tp.T * tp.trialBits ≤ cfg.M := htv.2.2.2.2.2.2.1
  have hmPowW : 2 ^ bp.m < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdbW : tp.degBound + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have h2bW : 2 * tp.b < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2b1W : 2 * tp.b + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hq2W : tp.q * tp.q < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.1
  have hdensW : tp.q * tp.q * tp.densInt < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.1
  have h128W : 128 * cfg.M ^ 4 * (tp.q * tp.q) + tp.q * tp.q < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.1
  have hcorrW : 2 * cfg.M ^ 4 * (tp.q * tp.q) < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqPos : 2 ≤ tp.q := by
    rw [hqEq]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
  have hq2Pos : 1 ≤ tp.q * tp.q := Nat.mul_pos (by omega) (by omega)
  have hM4W : cfg.M ^ 4 < 2 ^ cfg.W := by
    have hle1 : cfg.M ^ 4 ≤ cfg.M ^ 4 * (tp.q * tp.q) := Nat.le_mul_of_pos_right _ hq2Pos
    have hle2 : cfg.M ^ 4 * (tp.q * tp.q) ≤ 128 * cfg.M ^ 4 * (tp.q * tp.q) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    omega
  have hM2W : cfg.M * cfg.M < 2 ^ cfg.W := by
    have hle : cfg.M * cfg.M ≤ cfg.M ^ 4 := by
      rcases Nat.eq_zero_or_pos cfg.M with h0 | hpos
      · simp [h0]
      · have h1m : 1 ≤ cfg.M * cfg.M := Nat.mul_pos hpos hpos
        have h4 : cfg.M * cfg.M * (cfg.M * cfg.M) = cfg.M ^ 4 := by ring
        calc cfg.M * cfg.M = cfg.M * cfg.M * 1 := (Nat.mul_one _).symm
          _ ≤ cfg.M * cfg.M * (cfg.M * cfg.M) := Nat.mul_le_mul_left _ h1m
          _ = cfg.M ^ 4 := h4
    omega
  let tBase := wOff + tp.T + trialIdx * tp.trialStride
  let tDataOff := tp.t0 + trialIdx * tp.trialBits
  have htDataBnd : tDataOff + tp.trialBits ≤ cfg.M := by
    have h1 : (trialIdx + 1) * tp.trialBits ≤ tp.T * tp.trialBits :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tDataOff]; omega
  have htBaseBnd : tBase + tp.coeffBits ≤ wOff + tp.T + tp.T * tp.trialStride := by
    have h1 : (trialIdx + 1) * tp.trialStride ≤ tp.T * tp.trialStride :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tBase]; omega
  have htBaseW : tBase < 2 ^ cfg.W := by omega
  have htBaseCW : tBase + tp.coeffBits < 2 ^ cfg.W := by omega
  let wfClip : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let aVal := readBigEndian bp.m dataBits tDataOff
  have haLt : aVal < 2 ^ bp.m := readBigEndian_lt_two_pow _ _ _
  let coeffsFn : ℕ → ℕ := fun j => readFieldElem bp.m wfClip (tBase + j * bp.m)
  let coeffs := (List.range (tp.degBound + 1)).map coeffsFn
  let g0Val := evalGFPoly bp.irred bp.m coeffs 0
  let ok0B := decide (g0Val = reply)
  let gaVal := evalGFPoly bp.irred bp.m coeffs aVal
  let pzVal := readBigEndian bp.m dataBits (tDataOff + (2 * tp.b + 1) * bp.m)
  have hpzEq : readBigEndian bp.m (fun i => if i < cfg.M then dataBits (0 + i) else false)
      (tDataOff + (2 * tp.b + 1) * bp.m) = pzVal :=
    t3_readBigEndian_congr bp.m fun i hi => by
      simp only [Nat.zero_add]
      have hmul : (2 * tp.b + 1) * bp.m + bp.m = tp.trialBits := by rw [htbEq]; ring
      rw [if_pos (by omega)]
  let okAB := ok0B && decide (gaVal = pzVal)
  let aSq := gfMul bp.irred bp.m aVal aVal
  let aSqInv := gfInv bp.irred bp.m aSq
  have haSqLt : aSq < 2 ^ bp.m := gfMul_lt hir0 hir1
  have haSqInvLt : aSqInv < 2 ^ bp.m := t3_gfInv_lt h1 hir0 hir1
  let zFn : ℕ → ℕ := fun idx => readBigEndian bp.m dataBits (tDataOff + bp.m + idx * bp.m)
  let v1Fn : ℕ → ℕ := fun idx =>
    readBigEndian bp.m dataBits (tDataOff + (tp.b + 1) * bp.m + idx * bp.m)
  let v2Fn : ℕ → ℕ := fun idx =>
    gfMul bp.irred bp.m ((zFn idx ^^^ xPt idx) ^^^ gfMul bp.irred bp.m aVal (v1Fn idx)) aSqInv
  let slotsAllB := t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
    tp.b tp.q tBase tp.coeffBits (1 + bp.D) tp.q
  let onesCnt := t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q tp.q
  let scoreSum := t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen
    tBase tp.coeffBits (1 + bp.D) tp.q
  let okDensB := okAB && slotsAllB &&
    decide (tp.q * tp.q * tp.densInt ≤ 128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q)
  let okFinalB := okDensB && decide (tp.q * tp.q ≤ 2 * cfg.M ^ 4 * scoreSum)
  let beM := bp.m * 140 + 226
  let beT := (bp.m + 1) * 80 + 46
  let cLoopM := (tp.degBound + 2) * ttCoeffStepMem bp.m
  let cLoopT := (tp.degBound + 2) * (ttCoeffStepTime bp.m + 20)
  let evM := 81 + evalGFPolyMem bp.m (tp.degBound + 1)
  let evT := 32 + evalGFPolyTime bp.m (tp.degBound + 1)
  let gmM := bp.m * 370 + 425
  let gmT := bp.m * 198 + 288
  let giM := 50 + gfInvMem bp.m
  let giT := 20 + gfInvTime bp.m
  let vLoopM := (tp.b + 1) * ttVecStepMem bp.m
  let vLoopT := (tp.b + 1) * (ttVecStepTime bp.m + 20)
  let slLoopM := (tp.q + 1) * ttSlotOuterMem tp.q tp.csMemCap
  let slLoopT := (tp.q + 1) * (ttSlotOuterTime tp.q tp.csTimeCap + 20)
  let scLoopM := (tp.q + 1) * ttScoreStepMem bp.m tp.q tp.degBound
  let scLoopT := (tp.q + 1) * (ttScoreStepTime bp.m tp.q tp.degBound + 20)
  have hBodyMemEq : ttBodyMem tp.b tp.degBound bp.m tp.q tp.csMemCap =
      beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
        vLoopM + slLoopM + scLoopM + 4000 := rfl
  have hMaxB : s0.mem.length + (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM +
      giM + 2 * tp.b + vLoopM + slLoopM + scLoopM + 4000) ≤ cfg.maxMem := hMax
  let lenE : MiniExpr 24 := .bin .add (ttLoadT3 1) (.const 1)
  let callG0 := ttCallG0 evalGFPolyOff
  let setOk0 := ttSetOk0
  let callGa := ttCallGa evalGFPolyOff
  let pzOffE : MiniExpr 24 :=
    .bin .add (.var 11) (.bin .mul (.bin .add (.bin .mul (.const 2) (ttLoadT3 0)) (.const 1))
      (.var 9))
  let callPz := ttCallPz readBEOff
  let setOkA := ttSetOkA
  let callASq := ttCallASq gfMulOff
  let callInv := ttCallInv gfInvOff
  dsimp only at hptFp hptrW
  let MutC := fun x => Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1))
  have hcPres : ∀ {s1 s2 : MiniState}, MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) s1 s2 →
      (∀ j, j < tp.degBound + 1 → cPtr + j < s1.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s1.mem.getD (cPtr + j) 0 = coeffsFn j) →
      (∀ j, j < tp.degBound + 1 → cPtr + j < s2.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s2.mem.getD (cPtr + j) 0 = coeffsFn j) := by
    intro s1 s2 hfr hc j hj
    have h := hc j hj
    have hnot : ¬ (fp ≤ cPtr + j ∧ cPtr + j < fp + 24) := by omega
    refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, ?_⟩
    rw [List.getD_eq_getElem?_getD, hfr.2 _ h.1 hnot h.2.1, ← List.getD_eq_getElem?_getD,
      h.2.2]
  have hcPresF : ∀ {s1 s2 : MiniState}, MemFrame cfg.M (fun _ => False) s1 s2 →
      (∀ j, j < tp.degBound + 1 → cPtr + j < s1.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s1.mem.getD (cPtr + j) 0 = coeffsFn j) →
      (∀ j, j < tp.degBound + 1 → cPtr + j < s2.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s2.mem.getD (cPtr + j) 0 = coeffsFn j) :=
    fun hfr => hcPres ⟨hfr.1, fun a ha _ hne => hfr.2 a ha (fun z => z) hne⟩
  let dBase := beM + (tp.degBound + 1) + cLoopM + 290
  let invPre : MiniState → Prop := fun s =>
    cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg MutC dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0 0 0 0 l22_0 0)
      vs0 cs0 dBase s
  let S_G0 : MiniState → Prop := fun s =>
    cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg MutC dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0 0 0 0 g0Val 0)
      vs0 cs0 (dBase + evM + 70) s
  let S_Ok0 : MiniState → Prop := fun s =>
    cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg MutC dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
        (if ok0B then 1 else 0) 0 0 g0Val 0)
      vs0 cs0 (dBase + evM + 100) s
  let S_Ga : MiniState → Prop := fun s =>
    cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg MutC dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
        (if ok0B then 1 else 0) 0 0 gaVal 0)
      vs0 cs0 (dBase + 2 * evM + 170) s
  let S_Pz : MiniState → Prop := fun s =>
    cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg MutC dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
        (if ok0B then 1 else 0) 0 0 gaVal pzVal)
      vs0 cs0 (dBase + 2 * evM + beM + 250) s
  let S_OkA : MiniState → Prop := fun s =>
    cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg MutC dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
        (if okAB then 1 else 0) 0 0 gaVal pzVal)
      vs0 cs0 (dBase + 2 * evM + beM + 300) s
  let S_ASq : MiniState → Prop := fun s =>
    cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg MutC dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
        (if okAB then 1 else 0) 0 0 aSq pzVal)
      vs0 cs0 (dBase + 2 * evM + beM + gmM + 360) s
  let S_Inv : MiniState → Prop := fun s =>
    cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg MutC dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr 0 0 aSqInv (tp.degBound + 1) 0
        (if okAB then 1 else 0) 0 0 aSq pzVal)
      vs0 cs0 (dBase + 2 * evM + beM + gmM + giM + 410) s
  let aG0 : List (MiniExpr 24) := [.var 8, .var 9, .var 13, lenE, .const 0]
  let hG0 : MiniStateOk lib callG0 cfg dataBits witBits invPre S_G0 (evT + 40) := by
    intro _ hext
    refine (miniStateOk_mono (lib := lib) (c' := evT + 40) (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_callSet (cfg := cfg) (Mut := MutC) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs0) (cs := cs0)
      (i := 22) (argEs := aG0) (P := invPre) (Q := S_G0) (Δ := dBase)
      (PreMem := fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
        len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧
          m0.getD (ptr + j) 0 < 2 ^ m))
      (PostMem := fun m0 args _ res => ∃ irred m ptr len t,
        args = [irred, m, ptr, len, t] ∧ res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧
            m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (MemExtra := fun args => 7 + 4 + 14 * 5 +
        evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (TimeCost := fun args => 2 + 6 * 5 +
        evalGFPolyTime (args.getD 1 0) (args.getD 3 0))
      (maxExtra := evM) (maxTime := evT) (envOf := readEnv fp 24) hPoly
      (fun m0 m1 a hfr ⟨ir', m', p', l', t', ha, h1', h2', h3', h4', h5', h6', hx⟩ =>
        ⟨ir', m', p', l', t', ha, h1', h2', h3', h4', h5', h6', fun j hj => by
          have hg := memFrame_false_range_getD hfr
            (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩) j hj
          exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx j hj).2.2⟩⟩)
      (fun m a vs1 cs1 pc1 hm1 ⟨ir', m', p', l', t', ha, h1', h2', h3', h4', h5', h6', hx⟩ =>
        ⟨ir', m', p', l', t', ha, h1', h2', h3', h4', h5', h6', fun j hj => by
          have hg := (miniCallPush_range_getD (M := cfg.M) (v := pc1 + 1) (m := m)
            (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩)).2 j hj
          exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx j hj).2.2⟩⟩)
      (fun m0 m1 m2 a res h01 _ ⟨ir', m', p', l', t', ha, hlenR, hv⟩ =>
        ⟨ir', m', p', l', t', ha, hlenR, fun hx0 => by
          have hx1 : ∀ j, j < l' → p' + j < m1.mem.length ∧ p' + j ≠ cfg.M ∧
              m1.mem.getD (p' + j) 0 < 2 ^ m' := fun j hj => by
            have hg := memFrame_false_range_getD h01
              (fun u hu => ⟨(hx0 u hu).1, (hx0 u hu).2.1⟩) j hj
            exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx0 j hj).2.2⟩
          rw [hv hx1]; congr 2; apply List.map_congr_left; intro j hj
          exact (memFrame_false_range_getD h01
            (fun u hu => ⟨(hx0 u hu).1, (hx0 u hu).2.1⟩) j (List.mem_range.mp hj)).2.2⟩)
      (fun m0 m1 m2 a res _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, _, hlenR, _⟩ => hlenR)
      (fun s ⟨_, hc, hf⟩ => by
        have hT1 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 1) (by decide)
        have hT1d : (ttLoadT3 1).eval cfg witBits s.mem _ = tp.degBound := hT1.2
        have hLenS : lenE.safe cfg witBits s.mem (readEnv fp 24 s) := by
          rw [miniFrameOk_readEnv_eq hf.1]
          exact ⟨by simp [isMiniBinOp], hT1.1, h1W,
            by dsimp only [MiniExpr.eval]; rw [hT1d]; exact hdbW⟩
        have hLenEv : lenE.eval cfg witBits s.mem (readEnv fp 24 s) = tp.degBound + 1 := by
          rw [miniFrameOk_readEnv_eq hf.1]
          dsimp only [lenE, MiniExpr.eval, miniBinEval]; rw [hT1d]
        rw [miniFrameOk_readEnv_eq hf.1] at hLenS hLenEv
        have has : argsSafe cfg witBits s.mem (readEnv fp 24 s) aG0 := by
          rw [miniFrameOk_readEnv_eq hf.1]
          exact ⟨trivial, trivial, trivial, hLenS, Nat.two_pow_pos _, trivial⟩
        have hevA : evalArgs cfg witBits s.mem (readEnv fp 24 s) aG0 =
            [bp.irred, bp.m, cPtr, tp.degBound + 1, 0] := by
          rw [miniFrameOk_readEnv_eq hf.1]
          dsimp only [aG0, evalArgs, List.map, ttEnv]; rw [hLenEv]; rfl
        rw [miniFrameOk_readEnv_eq hf.1] at has hevA ⊢
        have hmA : argsMemCost aG0 ≤ 50 := by decide
        refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
        · rw [hevA]
          exact ⟨bp.irred, bp.m, cPtr, tp.degBound + 1, 0, rfl, hir0, hir1,
            Nat.two_pow_pos _, hm2W, hdbW, hptrW, fun j hj =>
            ⟨(hc j hj).1, (hc j hj).2.1,
              by rw [(hc j hj).2.2]; exact readFieldElem_lt_two_pow _ _ _⟩⟩
        · rw [hevA]; exact le_rfl
        · rw [hevA]; exact le_rfl
        · rw [hevA]
          rw [show ([bp.irred, bp.m, cPtr, tp.degBound + 1, 0] : List ℕ).getD 1 0 =
              bp.m from rfl,
            show ([bp.irred, bp.m, cPtr, tp.degBound + 1, 0] : List ℕ).getD 3 0 =
              tp.degBound + 1 from rfl]
          rw [show 7 + 4 + 14 * 5 + evalGFPolyMem bp.m (tp.degBound + 1) = evM from rfl]
          exact tt_pre_g0 beM (tp.degBound + 1) cLoopM evM beM gmM giM (2 * tp.b)
            vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
            (argsMemCost aG0) hf.2.2 hmA hMaxB)
      (fun s s' rv ⟨hl, hc, hf⟩ hf' hfr' hpost => by
        rcases hpost with ⟨ir', m', p', l', t', ha, _, hv⟩
        rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
        let envG0 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0 0 0 0 l22_0 0
        have hT1 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 1) (by decide)
        have hT1d : (ttLoadT3 1).eval cfg witBits s.mem envG0 = tp.degBound := hT1.2
        have hLenEv : lenE.eval cfg witBits s.mem envG0 = tp.degBound + 1 := by
          dsimp only [lenE, MiniExpr.eval, miniBinEval]; rw [hT1d]
        have hevA : evalArgs cfg witBits s.mem envG0 aG0 =
            [bp.irred, bp.m, cPtr, tp.degBound + 1, 0] := by
          dsimp only [aG0, evalArgs, List.map, envG0, ttEnv]; rw [hLenEv]; rfl
        rw [hevA] at ha
        simp only [List.cons.injEq, and_true] at ha
        rcases ha with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hvc : ∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
            s.mem.getD (cPtr + j) 0 < 2 ^ bp.m := fun j hj =>
          ⟨(hc j hj).1, (hc j hj).2.1,
            by rw [(hc j hj).2.2]; exact readFieldElem_lt_two_pow _ _ _⟩
        have hres := hv hvc
        have h0 := congrArg List.head? hres
        simp only [List.head?_cons, Option.some.injEq] at h0
        have hmap : ((List.range (tp.degBound + 1)).map fun j => s.mem.getD (cPtr + j) 0) =
            coeffs := List.map_congr_left fun j hj => (hc j (List.mem_range.mp hj)).2.2
        rw [hmap] at h0
        change rv = g0Val at h0
        change FrameInv cfg MutC dataBits witBits fp 24 s0
          (Function.update envG0 22 rv) vs0 cs0 (dBase + argsMemCost aG0 + evM + 12) s' at hf'
        rw [h0] at hf'
        have hUpd : Function.update envG0 22 g0Val =
            ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1)
              0 0 0 0 g0Val 0 := ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hUpd] at hf'
        have hmA : argsMemCost aG0 ≤ 50 := by decide
        exact ⟨le_trans hl hfr'.1, hcPres hfr' hc, hf'.1, hf'.2.1,
          tt_post_g0 hmA hf'.2.2⟩))) hext
    have : argsTimeCost aG0 ≤ 30 := by decide
    omega
  let ok0E : MiniExpr 24 := .bin .eq (.var 22) (.var 5)
  let hOk0 : MiniStateOk lib setOk0 cfg dataBits witBits S_G0 S_Ok0 15 :=
    miniStateOk_mono (c' := 15) (fun _ h => h) (fun _ h => h)
      (by have : ok0E.timeCost ≤ 10 := (by decide); omega)
      (miniStateOk_setVar (i := (19 : Fin 24)) (e := ok0E)
        (P := S_G0) (Q := S_Ok0) (Δ := dBase + evM + 70) (envOf := readEnv fp 24)
        (fun s ⟨hl, hc, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmE : ok0E.memCost ≤ 20 := by decide
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩,
            tt_pre_ok0 beM (tp.degBound + 1) cLoopM beM gmM giM (2 * tp.b)
              vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
              evM ok0E.memCost hf.2.2 hmE hMaxB⟩)
        (fun s s' ⟨hl, hc, hf⟩ hf' hfr' => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          let envG0 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0 0 0 0 g0Val 0
          have h22 : envG0 22 = g0Val := rfl
          have h5 : envG0 5 = reply := rfl
          have hEv : ok0E.eval cfg witBits s.mem envG0 = if ok0B then 1 else 0 := by
            dsimp only [ok0E, MiniExpr.eval, miniBinEval, ok0B]
            simp only [h22, h5]
            by_cases h : g0Val = reply <;> simp [h]
          rw [hEv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
          have hmE : ok0E.memCost ≤ 20 := by decide
          exact ⟨le_trans hl hfr'.1, hcPres hfr' hc, hf'.1, hf'.2.1,
            tt_post_ok0 hmE hf'.2.2⟩))
  let aGa : List (MiniExpr 24) := [.var 8, .var 9, .var 13, lenE, .var 12]
  let hGa : MiniStateOk lib callGa cfg dataBits witBits S_Ok0 S_Ga (evT + 40) := by
    intro _ hext
    refine (miniStateOk_mono (lib := lib) (c' := evT + 40) (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_callSet (cfg := cfg) (Mut := MutC) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs0) (cs := cs0)
      (i := 22) (argEs := aGa) (P := S_Ok0) (Q := S_Ga) (Δ := dBase + evM + 100)
      (PreMem := fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
        len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧
          m0.getD (ptr + j) 0 < 2 ^ m))
      (PostMem := fun m0 args _ res => ∃ irred m ptr len t,
        args = [irred, m, ptr, len, t] ∧ res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧
            m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (MemExtra := fun args => 7 + 4 + 14 * 5 +
        evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (TimeCost := fun args => 2 + 6 * 5 +
        evalGFPolyTime (args.getD 1 0) (args.getD 3 0))
      (maxExtra := evM) (maxTime := evT) (envOf := readEnv fp 24) hPoly
      (fun m0 m1 a hfr ⟨ir', m', p', l', t', ha, h1', h2', h3', h4', h5', h6', hx⟩ =>
        ⟨ir', m', p', l', t', ha, h1', h2', h3', h4', h5', h6', fun j hj => by
          have hg := memFrame_false_range_getD hfr
            (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩) j hj
          exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx j hj).2.2⟩⟩)
      (fun m a vs1 cs1 pc1 hm1 ⟨ir', m', p', l', t', ha, h1', h2', h3', h4', h5', h6', hx⟩ =>
        ⟨ir', m', p', l', t', ha, h1', h2', h3', h4', h5', h6', fun j hj => by
          have hg := (miniCallPush_range_getD (M := cfg.M) (v := pc1 + 1) (m := m)
            (fun u hu => ⟨(hx u hu).1, (hx u hu).2.1⟩)).2 j hj
          exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx j hj).2.2⟩⟩)
      (fun m0 m1 m2 a res h01 _ ⟨ir', m', p', l', t', ha, hlenR, hv⟩ =>
        ⟨ir', m', p', l', t', ha, hlenR, fun hx0 => by
          have hx1 : ∀ j, j < l' → p' + j < m1.mem.length ∧ p' + j ≠ cfg.M ∧
              m1.mem.getD (p' + j) 0 < 2 ^ m' := fun j hj => by
            have hg := memFrame_false_range_getD h01
              (fun u hu => ⟨(hx0 u hu).1, (hx0 u hu).2.1⟩) j hj
            exact ⟨hg.1, hg.2.1, by rw [hg.2.2]; exact (hx0 j hj).2.2⟩
          rw [hv hx1]; congr 2; apply List.map_congr_left; intro j hj
          exact (memFrame_false_range_getD h01
            (fun u hu => ⟨(hx0 u hu).1, (hx0 u hu).2.1⟩) j (List.mem_range.mp hj)).2.2⟩)
      (fun m0 m1 m2 a res _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, _, hlenR, _⟩ => hlenR)
      (fun s ⟨_, hc, hf⟩ => by
        have hT1 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 1) (by decide)
        have hT1d : (ttLoadT3 1).eval cfg witBits s.mem _ = tp.degBound := hT1.2
        have hLenS : lenE.safe cfg witBits s.mem (readEnv fp 24 s) := by
          rw [miniFrameOk_readEnv_eq hf.1]
          exact ⟨by simp [isMiniBinOp], hT1.1, h1W,
            by dsimp only [MiniExpr.eval]; rw [hT1d]; exact hdbW⟩
        have hLenEv : lenE.eval cfg witBits s.mem (readEnv fp 24 s) = tp.degBound + 1 := by
          rw [miniFrameOk_readEnv_eq hf.1]
          dsimp only [lenE, MiniExpr.eval, miniBinEval]; rw [hT1d]
        rw [miniFrameOk_readEnv_eq hf.1] at hLenS hLenEv
        have has : argsSafe cfg witBits s.mem (readEnv fp 24 s) aGa := by
          rw [miniFrameOk_readEnv_eq hf.1]
          exact ⟨trivial, trivial, trivial, hLenS, trivial, trivial⟩
        have hevA : evalArgs cfg witBits s.mem (readEnv fp 24 s) aGa =
            [bp.irred, bp.m, cPtr, tp.degBound + 1, aVal] := by
          rw [miniFrameOk_readEnv_eq hf.1]
          dsimp only [aGa, evalArgs, List.map, ttEnv]; rw [hLenEv]; rfl
        rw [miniFrameOk_readEnv_eq hf.1] at has hevA ⊢
        have hmA : argsMemCost aGa ≤ 50 := by decide
        refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
        · rw [hevA]
          exact ⟨bp.irred, bp.m, cPtr, tp.degBound + 1, aVal, rfl, hir0, hir1, haLt,
            hm2W, hdbW, hptrW, fun j hj => ⟨(hc j hj).1, (hc j hj).2.1,
              by rw [(hc j hj).2.2]; exact readFieldElem_lt_two_pow _ _ _⟩⟩
        · rw [hevA]; exact le_rfl
        · rw [hevA]; exact le_rfl
        · rw [hevA]
          rw [show ([bp.irred, bp.m, cPtr, tp.degBound + 1, aVal] : List ℕ).getD 1 0 =
              bp.m from rfl,
            show ([bp.irred, bp.m, cPtr, tp.degBound + 1, aVal] : List ℕ).getD 3 0 =
              tp.degBound + 1 from rfl]
          rw [show 7 + 4 + 14 * 5 + evalGFPolyMem bp.m (tp.degBound + 1) = evM from rfl]
          exact tt_pre_ga beM (tp.degBound + 1) cLoopM evM beM gmM giM (2 * tp.b)
            vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
            (argsMemCost aGa) hf.2.2 hmA hMaxB)
      (fun s s' rv ⟨hl, hc, hf⟩ hf' hfr' hpost => by
        rcases hpost with ⟨ir', m', p', l', t', ha, _, hv⟩
        rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
        let envGa := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
          (if ok0B then 1 else 0) 0 0 g0Val 0
        have hT1 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 1) (by decide)
        have hT1d : (ttLoadT3 1).eval cfg witBits s.mem envGa = tp.degBound := hT1.2
        have hLenEv : lenE.eval cfg witBits s.mem envGa = tp.degBound + 1 := by
          dsimp only [lenE, MiniExpr.eval, miniBinEval]; rw [hT1d]
        have hevA : evalArgs cfg witBits s.mem envGa aGa =
            [bp.irred, bp.m, cPtr, tp.degBound + 1, aVal] := by
          dsimp only [aGa, evalArgs, List.map, envGa, ttEnv]; rw [hLenEv]; rfl
        rw [hevA] at ha
        simp only [List.cons.injEq, and_true] at ha
        rcases ha with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hvc : ∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
            s.mem.getD (cPtr + j) 0 < 2 ^ bp.m := fun j hj =>
          ⟨(hc j hj).1, (hc j hj).2.1,
            by rw [(hc j hj).2.2]; exact readFieldElem_lt_two_pow _ _ _⟩
        have hres := hv hvc
        have h0 := congrArg List.head? hres
        simp only [List.head?_cons, Option.some.injEq] at h0
        have hmap : ((List.range (tp.degBound + 1)).map fun j => s.mem.getD (cPtr + j) 0) =
            coeffs := List.map_congr_left fun j hj => (hc j (List.mem_range.mp hj)).2.2
        rw [hmap] at h0
        change rv = gaVal at h0
        change FrameInv cfg MutC dataBits witBits fp 24 s0
          (Function.update envGa 22 rv) vs0 cs0
          (dBase + evM + 100 + argsMemCost aGa + evM + 12) s' at hf'
        rw [h0] at hf'
        have hUpd : Function.update envGa 22 gaVal =
            ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
              (if ok0B then 1 else 0) 0 0 gaVal 0 :=
          ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hUpd] at hf'
        have hmA : argsMemCost aGa ≤ 50 := by decide
        exact ⟨le_trans hl hfr'.1, hcPres hfr' hc, hf'.1, hf'.2.1,
          tt_post_ga hmA hf'.2.2⟩))) hext
    have : argsTimeCost aGa ≤ 30 := by decide
    omega
  let aPz : List (MiniExpr 24) := [.var 9, pzOffE, .const 0, .dataLen]
  let hPz : MiniStateOk lib callPz cfg dataBits witBits S_Ga S_Pz (beT + 45) := by
    intro _ hext
    refine (miniStateOk_mono (lib := lib) (c' := beT + 45) (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_callSet (cfg := cfg) (Mut := MutC) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs0) (cs := cs0)
      (i := 23) (argEs := aPz)
      (PreMem := fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (PostMem := fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then dataBits (base + i) else false) off])
      (MemExtra := fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (TimeCost := fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80))
      (maxExtra := beM) (maxTime := beT) (envOf := readEnv fp 24) hReadBE
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s ⟨_, hc, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        let envGa := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
          (if ok0B then 1 else 0) 0 0 gaVal 0
        have hv9 : envGa 9 = bp.m := rfl
        have hv11 : envGa 11 = tDataOff := rfl
        have hT0 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 0) (by decide)
        have hT0b : (ttLoadT3 0).eval cfg witBits s.mem envGa = tp.b := hT0.2
        have h2bW' : 2 * tp.b < 2 ^ cfg.W := h2bW
        have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
          (Nat.pow_le_pow_right (by decide) cfg.hW5)
        have hbmM : (2 * tp.b + 1) * bp.m + bp.m ≤ tp.trialBits :=
          le_of_eq (by rw [htbEq]; ring)
        have hpzM : tDataOff + (2 * tp.b + 1) * bp.m + bp.m ≤ cfg.M := by omega
        have hpzW : tDataOff + (2 * tp.b + 1) * bp.m + bp.m < 2 ^ cfg.W :=
          lt_of_le_of_lt hpzM cfg.hMW
        have h2b1mW : (2 * tp.b + 1) * bp.m < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hpzW
        have hpzS : pzOffE.safe cfg witBits s.mem envGa :=
          ⟨by simp [isMiniBinOp], trivial,
            ⟨by simp [isMiniBinOp],
              ⟨by simp [isMiniBinOp],
                ⟨by simp [isMiniBinOp], h2W, hT0.1,
                  by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                     rw [hT0b]; exact h2bW'⟩,
                h1W, by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                        rw [hT0b]; exact h2b1W⟩,
              trivial,
              by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                 rw [hT0b, hv9]; exact h2b1mW⟩,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
               rw [hv11, hT0b, hv9]; exact lt_of_le_of_lt (by omega) hpzW⟩
        have hpzEv : pzOffE.eval cfg witBits s.mem envGa =
            tDataOff + (2 * tp.b + 1) * bp.m := by
          dsimp only [pzOffE, MiniExpr.eval, miniBinEval]; rw [hv11, hT0b, hv9]
        have has : argsSafe cfg witBits s.mem envGa aPz :=
          ⟨trivial, hpzS, Nat.two_pow_pos _, trivial, trivial⟩
        have hevA : evalArgs cfg witBits s.mem envGa aPz =
            [bp.m, tDataOff + (2 * tp.b + 1) * bp.m, 0, cfg.M] := by
          dsimp only [aPz, evalArgs, List.map, MiniExpr.eval]; rw [hv9, hpzEv]
        have hmA : argsMemCost aPz ≤ 68 := by decide
        refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
        · rw [hevA]; exact ⟨bp.m, tDataOff + (2 * tp.b + 1) * bp.m, 0, cfg.M, rfl,
            hmPowW, by omega, hpzW, by simpa only [Nat.zero_add] using hpzW⟩
        · rw [hevA]
          dsimp only [beM, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
        · rw [hevA]
          dsimp only [beT, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
        · rw [hevA]
          have h0 : ([bp.m, tDataOff + (2 * tp.b + 1) * bp.m, 0, cfg.M] :
            List ℕ).getD 0 0 = bp.m := rfl
          have h1 : 6 + 4 + 14 * 4 + (bp.m * 140 + 160) = beM := by dsimp only [beM]; omega
          rw [h0, h1]
          exact tt_pre_pz beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM (2 * tp.b)
            vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
            (argsMemCost aPz) hf.2.2 hmA hMaxB)
      (fun s s' rv ⟨hl, hc, hf⟩ hf' hfr' hpost => by
        rcases hpost with ⟨len', off', base', lim', ha, hres⟩
        let envP := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
          (if ok0B then 1 else 0) 0 0 gaVal 0
        have hT0 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 0) (by decide)
        have hT0b : (ttLoadT3 0).eval cfg witBits s.mem envP = tp.b := hT0.2
        rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
        have hev9 : envP 9 = bp.m := rfl
        have hev11 : envP 11 = tDataOff := rfl
        have hpzEv : pzOffE.eval cfg witBits s.mem envP =
            tDataOff + (2 * tp.b + 1) * bp.m := by
          dsimp only [pzOffE, MiniExpr.eval, miniBinEval]; rw [hev11, hev9, hT0b]
        have hevA : evalArgs cfg witBits s.mem envP aPz =
            [bp.m, tDataOff + (2 * tp.b + 1) * bp.m, 0, cfg.M] := by
          dsimp only [aPz, evalArgs, List.map, MiniExpr.eval]; rw [hev9, hpzEv]
        rw [hevA] at ha
        simp only [List.cons.injEq, and_true] at ha
        rcases ha with ⟨rfl, rfl, rfl, rfl⟩
        simp only [List.cons.injEq, and_true] at hres
        rw [hres, hpzEq, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hf'
        have hmA : argsMemCost aPz ≤ 68 := by decide
        exact ⟨le_trans hl hfr'.1, hcPres hfr' hc, hf'.1, hf'.2.1,
          tt_post_pz hmA hf'.2.2⟩))) hext
    have : argsTimeCost aPz ≤ 38 := by decide
    omega
  let okAE : MiniExpr 24 := .bin .band (.var 19) (.bin .eq (.var 22) (.var 23))
  let hOkA : MiniStateOk lib setOkA cfg dataBits witBits S_Pz S_OkA 25 :=
    miniStateOk_mono (c' := 25) (fun _ h => h) (fun _ h => h)
      (by have : okAE.timeCost ≤ 16 := (by decide); omega)
      (miniStateOk_setVar (i := (19 : Fin 24)) (e := okAE) (envOf := readEnv fp 24)
        (fun s ⟨hl, hc, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hmE : okAE.memCost ≤ 36 := by decide
          exact ⟨hf, ⟨by simp [isMiniBinOp], trivial,
            ⟨by simp [isMiniBinOp], trivial, trivial, trivial⟩, trivial⟩,
            tt_pre_oka beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM (2 * tp.b)
              vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
              okAE.memCost hf.2.2 hmE hMaxB⟩)
        (fun s s' ⟨hl, hc, hf⟩ hf' hfr' => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf'
          let envP := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
            bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
            (if ok0B then 1 else 0) 0 0 gaVal pzVal
          have h19 : envP 19 = if ok0B then 1 else 0 := rfl
          have h22 : envP 22 = gaVal := rfl
          have h23 : envP 23 = pzVal := rfl
          have hEv : okAE.eval cfg witBits s.mem envP = if okAB then 1 else 0 := by
            dsimp only [okAE, MiniExpr.eval, miniBinEval, okAB]
            simp only [h19, h22, h23]
            rcases Bool.dichotomy ok0B with h0 | h0 <;> by_cases h : gaVal = pzVal <;>
              simp [h, h0]
          rw [hEv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
          have hmE : okAE.memCost ≤ 36 := by decide
          exact ⟨le_trans hl hfr'.1, hcPres hfr' hc, hf'.1, hf'.2.1,
            tt_post_oka hmE hf'.2.2⟩))
  let aSqA : List (MiniExpr 24) := [.var 8, .var 9, .var 12, .var 12]
  let hASq : MiniStateOk lib callASq cfg dataBits witBits S_OkA S_ASq (gmT + 30) := by
    intro _ hext
    refine (miniStateOk_mono (lib := lib) (c' := gmT + 30) (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_callSet (cfg := cfg) (Mut := MutC) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs0) (cs := cs0)
      (i := 22) (argEs := aSqA)
      (PreMem := fun _ args => ∃ irred m a b', args = [irred, m, a, b'] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b' < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (PostMem := fun _ args _ res => ∃ irred m a b', args = [irred, m, a, b'] ∧
        res = [gfMul irred m a b'])
      (MemExtra := fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (TimeCost := fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))
      (maxExtra := gmM) (maxTime := gmT) (envOf := readEnv fp 24) hGfMul
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s ⟨_, hc, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmA : argsMemCost aSqA ≤ 40 := by decide
        let envS := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
          (if okAB then 1 else 0) 0 0 gaVal pzVal
        have hevA : evalArgs cfg witBits s.mem envS aSqA =
            [bp.irred, bp.m, aVal, aVal] := rfl
        refine ⟨hf, ⟨trivial, trivial, trivial, trivial, trivial⟩,
          ⟨bp.irred, bp.m, aVal, aVal, rfl, hir0, hir1, haLt, haLt, hm2W⟩,
          by
            rw [hevA,
              show ([bp.irred, bp.m, aVal, aVal] : List ℕ).getD 1 0 = bp.m from rfl]
            change 5 + 4 + 14 * 4 + (bp.m * 370 + 360) ≤ bp.m * 370 + 425
            rw [Nat.add_comm (bp.m * 370) 360, ← Nat.add_assoc,
              Nat.add_comm _ (bp.m * 370)],
          by
            rw [hevA,
              show ([bp.irred, bp.m, aVal, aVal] : List ℕ).getD 1 0 = bp.m from rfl]
            change 2 + 6 * 4 + (bp.m * 198 + 262) ≤ bp.m * 198 + 288
            rw [Nat.add_comm (bp.m * 198) 262, ← Nat.add_assoc,
              Nat.add_comm _ (bp.m * 198)],
          by
          rw [hevA]
          have h0 : ([bp.irred, bp.m, aVal, aVal] : List ℕ).getD 1 0 = bp.m := rfl
          have h1 : 5 + 4 + 14 * 4 + (bp.m * 370 + 360) = gmM := by dsimp only [gmM]; omega
          rw [h0, h1]
          exact tt_pre_asq beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM (2 * tp.b)
            vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
            (argsMemCost aSqA) hf.2.2 hmA hMaxB⟩)
      (fun s s' rv ⟨hl, hc, hf⟩ hf' hfr' hpost => by
        rcases hpost with ⟨ir', m', a', b', ha, hres⟩
        rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
        let envS := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
          (if okAB then 1 else 0) 0 0 gaVal pzVal
        have hv8 : envS 8 = bp.irred := rfl
        have hv9 : envS 9 = bp.m := rfl
        have hv12 : envS 12 = aVal := rfl
        have hevA : evalArgs cfg witBits s.mem envS aSqA =
            [bp.irred, bp.m, aVal, aVal] := by
          dsimp only [aSqA, evalArgs, List.map, MiniExpr.eval]
          rw [hv8, hv9, hv12]
        rw [hevA] at ha
        simp only [List.cons.injEq, and_true] at ha
        rcases ha with ⟨rfl, rfl, rfl, rfl⟩; cases hres
        rw [ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
        have hmA : argsMemCost aSqA ≤ 40 := by decide
        exact ⟨le_trans hl hfr'.1, hcPres hfr' hc, hf'.1, hf'.2.1,
          tt_post_asq hmA hf'.2.2⟩))) hext
    have hAT : argsTimeCost aSqA ≤ 20 := by decide
    rw [Nat.add_comm (argsTimeCost aSqA) gmT, Nat.add_assoc]
    exact Nat.add_le_add_left
      (Nat.le_trans (Nat.add_le_add_right hAT 7) (by decide)) gmT
  let aInv : List (MiniExpr 24) := [.var 8, .var 9, .var 22]
  let hInv : MiniStateOk lib callInv cfg dataBits witBits S_ASq S_Inv (giT + 25) := by
    intro _ hext
    refine (miniStateOk_mono (lib := lib) (c' := giT + 25) (fun _ h => h) (fun _ h => h) ?_
      (miniStateOk_callSet (cfg := cfg) (Mut := MutC) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs0) (cs := cs0)
      (i := 16) (argEs := aInv)
      (PreMem := fun _ args => ∃ irred m a, args = [irred, m, a] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (PostMem := fun _ args _ res => ∃ irred m a, args = [irred, m, a] ∧
        res = [gfInv irred m a])
      (MemExtra := fun args => 4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0))
      (TimeCost := fun args => 2 + 6 * 3 + gfInvTime (args.getD 1 0))
      (maxExtra := giM) (maxTime := giT) (envOf := readEnv fp 24) hGfInv
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, hres⟩ => by rw [hres]; rfl)
      (fun s ⟨_, hc, hf⟩ => by
        rw [miniFrameOk_readEnv_eq hf.1]
        have hmA : argsMemCost aInv ≤ 30 := by decide
        let envI := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
          (if okAB then 1 else 0) 0 0 aSq pzVal
        have hevA : evalArgs cfg witBits s.mem envI aInv = [bp.irred, bp.m, aSq] := rfl
        refine ⟨hf, ⟨trivial, trivial, trivial, trivial⟩,
          ⟨bp.irred, bp.m, aSq, rfl, hir0, hir1, haSqLt, hm2W⟩, le_rfl, le_rfl, by
          rw [hevA]
          rw [show ([bp.irred, bp.m, aSq] : List ℕ).getD 1 0 = bp.m from rfl,
            show 4 + 4 + 14 * 3 + gfInvMem bp.m = giM from rfl]
          exact tt_pre_inv beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM (2 * tp.b)
            vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
            (argsMemCost aInv) hf.2.2 hmA hMaxB⟩)
      (fun s s' rv ⟨hl, hc, hf⟩ hf' hfr' hpost => by
        rcases hpost with ⟨ir', m', a', ha, hres⟩
        rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
        let envI := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr 0 0 0 (tp.degBound + 1) 0
          (if okAB then 1 else 0) 0 0 aSq pzVal
        have hv8 : envI 8 = bp.irred := rfl
        have hv9 : envI 9 = bp.m := rfl
        have hv22 : envI 22 = aSq := rfl
        have hevA : evalArgs cfg witBits s.mem envI aInv =
            [bp.irred, bp.m, aSq] := by
          dsimp only [aInv, evalArgs, List.map, MiniExpr.eval]
          rw [hv8, hv9, hv22]
        rw [hevA] at ha
        simp only [List.cons.injEq, and_true] at ha
        rcases ha with ⟨rfl, rfl, rfl⟩; cases hres
        rw [ttEnv_upd.2.2.2.2.2.2.2.2.1] at hf'
        have hmA : argsMemCost aInv ≤ 30 := by decide
        exact ⟨le_trans hl hfr'.1, hcPres hfr' hc, hf'.1, hf'.2.1,
          tt_post_inv hmA hf'.2.2⟩))) hext
    have : argsTimeCost aInv ≤ 16 := by decide
    omega
  intro code hext
  exact miniStateOk_mono (c' := 2 * evT + beT + gmT + giT + 220) (fun _ h => h)
    (fun _ h => h) (by omega)
    (miniStateOk_seq hG0 (miniStateOk_seq hOk0 (miniStateOk_seq hGa (miniStateOk_seq hPz
      (miniStateOk_seq hOkA (miniStateOk_seq hASq hInv)))))) hext

private theorem t3Trial_afterV_vecs_ok {lib : List MiniInstr} {readBEOff gfMulOff : ℕ}
    (c : T3TrialCtx) (hc : T3TrialHyps c)
    (cPtr : ℕ) (hcAlloc : c.s0.mem.length ≤ cPtr) (hptFp : c.fp + 24 ≤ cPtr)
    (hptrW : cPtr + (c.tp.degBound + 1) < 2 ^ c.cfg.W)
    (hReadBE : MiniSubSpec readBEDataSliceCode lib readBEOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ c.cfg.W ∧ base + limit ≤ c.cfg.M ∧
        off + len < 2 ^ c.cfg.W ∧ base + off + len < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then c.dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod)
      lib gfMulOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < c.cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262))) :
    MiniStateOk lib
      (seqMini ttAllocV1 (seqMini ttAllocV2 (seqMini ttInitIdx (ttLoopV readBEOff gfMulOff))))
      c.cfg c.dataBits c.witBits (ttSInv c cPtr) (ttAfterV c cPtr)
      (ttVLoopT c + 42) := by
  rcases c with ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, cfgPtr, t3Ptr, xPtPtr,
    trialIdx, wOff, reply, memCap, timeCap, bp, tp, storedTbl, xPt⟩
  rcases hc with ⟨hbp, htv, hcv, hm, htr, hwW, htb, hfp, horigFp, hfps0, hBound, hfr0, hMax⟩
  dsimp only at hbp htv hcv hm htr hwW htb hfp horigFp hfps0 hBound hfr0 hMax
  have hmS0 : T3MemOk cfg s0.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
    t3MemOk_frameFalse hfr0 hm
  have h1 : 1 ≤ bp.m := hbp.1
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hb1 : 1 ≤ tp.b := htv.1
  have hqEq : tp.q = 2 ^ bp.m := htv.2.2.1
  have hcbEq : tp.coeffBits = (tp.degBound + 1) * bp.m := htv.2.2.2.1
  have htsEq : tp.trialStride = tp.coeffBits + tp.q * tp.q * (1 + bp.D) := htv.2.2.2.2.1
  have htbEq : tp.trialBits = (2 * tp.b + 2) * bp.m := htv.2.2.2.2.2.1
  have ht0M : tp.t0 + tp.T * tp.trialBits ≤ cfg.M := htv.2.2.2.2.2.2.1
  have hmPowW : 2 ^ bp.m < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdbW : tp.degBound + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have h2bW : 2 * tp.b < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2b1W : 2 * tp.b + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hq2W : tp.q * tp.q < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.1
  have hdensW : tp.q * tp.q * tp.densInt < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.1
  have h128W : 128 * cfg.M ^ 4 * (tp.q * tp.q) + tp.q * tp.q < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.1
  have hcorrW : 2 * cfg.M ^ 4 * (tp.q * tp.q) < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqPos : 2 ≤ tp.q := by
    rw [hqEq]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
  have hq2Pos : 1 ≤ tp.q * tp.q := Nat.mul_pos (by omega) (by omega)
  have hM4W : cfg.M ^ 4 < 2 ^ cfg.W := by
    have hle1 : cfg.M ^ 4 ≤ cfg.M ^ 4 * (tp.q * tp.q) := Nat.le_mul_of_pos_right _ hq2Pos
    have hle2 : cfg.M ^ 4 * (tp.q * tp.q) ≤ 128 * cfg.M ^ 4 * (tp.q * tp.q) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    omega
  have hM2W : cfg.M * cfg.M < 2 ^ cfg.W := by
    have hle : cfg.M * cfg.M ≤ cfg.M ^ 4 := by
      rcases Nat.eq_zero_or_pos cfg.M with h0 | hpos
      · simp [h0]
      · have h1m : 1 ≤ cfg.M * cfg.M := Nat.mul_pos hpos hpos
        have h4 : cfg.M * cfg.M * (cfg.M * cfg.M) = cfg.M ^ 4 := by ring
        calc cfg.M * cfg.M = cfg.M * cfg.M * 1 := (Nat.mul_one _).symm
          _ ≤ cfg.M * cfg.M * (cfg.M * cfg.M) := Nat.mul_le_mul_left _ h1m
          _ = cfg.M ^ 4 := h4
    omega
  let tBase := wOff + tp.T + trialIdx * tp.trialStride
  let tDataOff := tp.t0 + trialIdx * tp.trialBits
  have htDataBnd : tDataOff + tp.trialBits ≤ cfg.M := by
    have h1 : (trialIdx + 1) * tp.trialBits ≤ tp.T * tp.trialBits :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tDataOff]; omega
  have htBaseBnd : tBase + tp.coeffBits ≤ wOff + tp.T + tp.T * tp.trialStride := by
    have h1 : (trialIdx + 1) * tp.trialStride ≤ tp.T * tp.trialStride :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tBase]; omega
  have htBaseW : tBase < 2 ^ cfg.W := by omega
  have htBaseCW : tBase + tp.coeffBits < 2 ^ cfg.W := by omega
  let wfClip : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let aVal := readBigEndian bp.m dataBits tDataOff
  have haLt : aVal < 2 ^ bp.m := readBigEndian_lt_two_pow _ _ _
  let coeffsFn : ℕ → ℕ := fun j => readFieldElem bp.m wfClip (tBase + j * bp.m)
  let coeffs := (List.range (tp.degBound + 1)).map coeffsFn
  let g0Val := evalGFPoly bp.irred bp.m coeffs 0
  let ok0B := decide (g0Val = reply)
  let gaVal := evalGFPoly bp.irred bp.m coeffs aVal
  let pzVal := readBigEndian bp.m dataBits (tDataOff + (2 * tp.b + 1) * bp.m)
  have hpzEq : readBigEndian bp.m (fun i => if i < cfg.M then dataBits (0 + i) else false)
      (tDataOff + (2 * tp.b + 1) * bp.m) = pzVal :=
    t3_readBigEndian_congr bp.m fun i hi => by
      simp only [Nat.zero_add]
      have hmul : (2 * tp.b + 1) * bp.m + bp.m = tp.trialBits := by rw [htbEq]; ring
      rw [if_pos (by omega)]
  let okAB := ok0B && decide (gaVal = pzVal)
  let aSq := gfMul bp.irred bp.m aVal aVal
  let aSqInv := gfInv bp.irred bp.m aSq
  have haSqLt : aSq < 2 ^ bp.m := gfMul_lt hir0 hir1
  have haSqInvLt : aSqInv < 2 ^ bp.m := t3_gfInv_lt h1 hir0 hir1
  let zFn : ℕ → ℕ := fun idx => readBigEndian bp.m dataBits (tDataOff + bp.m + idx * bp.m)
  let v1Fn : ℕ → ℕ := fun idx =>
    readBigEndian bp.m dataBits (tDataOff + (tp.b + 1) * bp.m + idx * bp.m)
  let v2Fn : ℕ → ℕ := fun idx =>
    gfMul bp.irred bp.m ((zFn idx ^^^ xPt idx) ^^^ gfMul bp.irred bp.m aVal (v1Fn idx)) aSqInv
  let slotsAllB := t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
    tp.b tp.q tBase tp.coeffBits (1 + bp.D) tp.q
  let onesCnt := t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q tp.q
  let scoreSum := t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen
    tBase tp.coeffBits (1 + bp.D) tp.q
  let okDensB := okAB && slotsAllB &&
    decide (tp.q * tp.q * tp.densInt ≤ 128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q)
  let okFinalB := okDensB && decide (tp.q * tp.q ≤ 2 * cfg.M ^ 4 * scoreSum)
  let beM := bp.m * 140 + 226
  let beT := (bp.m + 1) * 80 + 46
  let cLoopM := (tp.degBound + 2) * ttCoeffStepMem bp.m
  let cLoopT := (tp.degBound + 2) * (ttCoeffStepTime bp.m + 20)
  let evM := 81 + evalGFPolyMem bp.m (tp.degBound + 1)
  let evT := 32 + evalGFPolyTime bp.m (tp.degBound + 1)
  let gmM := bp.m * 370 + 425
  let gmT := bp.m * 198 + 288
  let giM := 50 + gfInvMem bp.m
  let giT := 20 + gfInvTime bp.m
  let vLoopM := (tp.b + 1) * ttVecStepMem bp.m
  let vLoopT := (tp.b + 1) * (ttVecStepTime bp.m + 20)
  let slLoopM := (tp.q + 1) * ttSlotOuterMem tp.q tp.csMemCap
  let slLoopT := (tp.q + 1) * (ttSlotOuterTime tp.q tp.csTimeCap + 20)
  let scLoopM := (tp.q + 1) * ttScoreStepMem bp.m tp.q tp.degBound
  let scLoopT := (tp.q + 1) * (ttScoreStepTime bp.m tp.q tp.degBound + 20)
  have hBodyMemEq : ttBodyMem tp.b tp.degBound bp.m tp.q tp.csMemCap =
      beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
        vLoopM + slLoopM + scLoopM + 4000 := rfl
  have hMaxB : s0.mem.length + (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM +
      giM + 2 * tp.b + vLoopM + slLoopM + scLoopM + 4000) ≤ cfg.maxMem := hMax
  let allocV1 := ttAllocV1
  let allocV2 := ttAllocV2
  let initIdx := ttInitIdx
  let loopV := ttLoopV readBEOff gfMulOff
  dsimp only at hcAlloc hptFp hptrW
  let AfterV : ℕ → MiniState → Prop := fun cPtr s =>
    ∃ sAllocV v1Ptr v2Ptr l18 l22 l23, fp + 24 ≤ cPtr ∧ cPtr + (tp.degBound + 1) ≤ v1Ptr ∧
      v1Ptr + tp.b ≤ v2Ptr ∧ v2Ptr + tp.b ≤ s.mem.length ∧
      cPtr + (tp.degBound + 1) < 2 ^ cfg.W ∧ v1Ptr + tp.b < 2 ^ cfg.W ∧
      v2Ptr + tp.b < 2 ^ cfg.W ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) s0 sAllocV ∧
      (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      FrameInv cfg (fun x => (Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1))) ∨
          (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b))
        dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.b l18
          (if okAB then 1 else 0) 0 0 l22 l23)
        vs0 cs0
        (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
          vLoopM + 800) s
  let MutC := fun x => Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1))
  let dBase := beM + (tp.degBound + 1) + cLoopM + 290
  let S_Inv : MiniState → Prop := fun s =>
    cPtr + (tp.degBound + 1) ≤ s.mem.length ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg MutC dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr 0 0 aSqInv (tp.degBound + 1) 0
        (if okAB then 1 else 0) 0 0 aSq pzVal)
      vs0 cs0 (dBase + 2 * evM + beM + gmM + giM + 410) s
  let S_V1At : ℕ → MiniState → Prop := fun v1Ptr s =>
    cPtr + (tp.degBound + 1) ≤ v1Ptr ∧ v1Ptr + tp.b ≤ s.mem.length ∧
    v1Ptr + tp.b < 2 ^ cfg.W ∧
    (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
      s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
    FrameInv cfg (fun x => MutC x ∨ (v1Ptr ≤ x ∧ x < v1Ptr + tp.b))
      dataBits witBits fp 24 s0
      (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr 0 aSqInv (tp.degBound + 1) 0
        (if okAB then 1 else 0) 0 0 aSq pzVal)
      vs0 cs0 (dBase + 2 * evM + beM + gmM + giM + tp.b + 445) s
  let S_V2At : ℕ → ℕ → MiniState → Prop := fun v1Ptr v2Ptr s =>
    ∃ sAllocV, cPtr + (tp.degBound + 1) ≤ v1Ptr ∧ v1Ptr + tp.b ≤ v2Ptr ∧
      v2Ptr + tp.b ≤ s.mem.length ∧ v1Ptr + tp.b < 2 ^ cfg.W ∧ v2Ptr + tp.b < 2 ^ cfg.W ∧
      MemFrame cfg.M
        (fun x => (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b) ∨
          (fp ≤ x ∧ x < fp + 24))
        sAllocV s ∧ v2Ptr + tp.b ≤ sAllocV.mem.length ∧
      (∀ j, j < tp.degBound + 1 → cPtr + j < sAllocV.mem.length ∧ cPtr + j ≠ cfg.M ∧
        sAllocV.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      FrameInv cfg (fun x => MutC x ∨
          (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b))
        dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv (tp.degBound + 1) 0
          (if okAB then 1 else 0) 0 0 aSq pzVal)
        vs0 cs0 (dBase + 2 * evM + beM + gmM + giM + 2 * tp.b + 480) s
  let S_IdxAt : ℕ → ℕ → MiniState → Prop := fun v1Ptr v2Ptr s =>
    ∃ sAllocV, cPtr + (tp.degBound + 1) ≤ v1Ptr ∧ v1Ptr + tp.b ≤ v2Ptr ∧
      v2Ptr + tp.b ≤ s.mem.length ∧ v1Ptr + tp.b < 2 ^ cfg.W ∧ v2Ptr + tp.b < 2 ^ cfg.W ∧
      MemFrame cfg.M
        (fun x => (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b) ∨
          (fp ≤ x ∧ x < fp + 24))
        sAllocV s ∧ v2Ptr + tp.b ≤ sAllocV.mem.length ∧
      (∀ j, j < tp.degBound + 1 → cPtr + j < sAllocV.mem.length ∧ cPtr + j ≠ cfg.M ∧
        sAllocV.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      FrameInv cfg (fun x => MutC x ∨
          (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b))
        dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 0
          (if okAB then 1 else 0) 0 0 aSq pzVal)
        vs0 cs0 (dBase + 2 * evM + beM + gmM + giM + 2 * tp.b + 500) s
  let hAV1 : MiniStateOk lib allocV1 cfg dataBits witBits S_Inv
      (fun s => ∃ v1Ptr, S_V1At v1Ptr s) 16 :=
    miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
      (by have : (ttLoadT3 0).timeCost ≤ 10 := (by decide); omega)
      (miniStateOk_allocSet (i := 14) (lenE := ttLoadT3 0)
        (P := S_Inv) (Q := fun s => ∃ v1Ptr, S_V1At v1Ptr s)
        (envOf := readEnv fp 24)
        (fun s ⟨hl, hc, hf⟩ => by
          rw [miniFrameOk_readEnv_eq hf.1]
          have hT0 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 0) (by decide)
          have hmE : (ttLoadT3 0).memCost ≤ 20 := by decide
          rw [show (ttLoadT3 0).eval cfg witBits s.mem _ = tp.b from hT0.2]
          exact ⟨hf, hT0.1, tt_pre_av1 beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM
            tp.b vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
            (ttLoadT3 0).memCost hf.2.2 hmE hMaxB⟩)
        (fun s s' ptr ⟨hl, hc, hf⟩ hp1 _ hf' hfr' hz => by
          rw [miniFrameOk_readEnv_eq hf.1] at hf' hz
          have hT0 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 0) (by decide)
          rw [show (ttLoadT3 0).eval cfg witBits s.mem _ = tp.b from hT0.2] at hz
          rw [show (ttLoadT3 0).eval cfg witBits s.mem _ = tp.b from hT0.2,
            ttEnv_upd.2.2.2.2.2.2.1] at hf'
          have hv1Len : ptr + tp.b ≤ s'.mem.length := by
            have hsome := hz (tp.b - 1) (Nat.sub_lt hb1 Nat.one_pos)
            have hlt : ptr + (tp.b - 1) < s'.mem.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsome; cases hsome
            omega
          have hmE : (ttLoadT3 0).memCost ≤ 20 := by decide
          have hf'Post : s'.mem.length ≤ s0.mem.length +
              (dBase + 2 * evM + beM + gmM + giM + tp.b + 445) :=
            tt_post_av1' hmE hf'.2.2
          have hs'MemMax : s'.mem.length ≤ cfg.maxMem :=
            tt_max_av1 beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM tp.b
              vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s'.mem.length hf'Post hMaxB
          have hv1W : ptr + tp.b < 2 ^ cfg.W :=
            lt_of_le_of_lt (le_trans hv1Len hs'MemMax) cfg.hMaxW
          have hc' : ∀ j, j < tp.degBound + 1 → cPtr + j < s'.mem.length ∧ cPtr + j ≠ cfg.M ∧
              s'.mem.getD (cPtr + j) 0 = coeffsFn j := fun j hj => by
            have h := hc j hj
            have hltS : cPtr + j < s.mem.length := h.1
            have hnot : ¬ (fp ≤ cPtr + j ∧ cPtr + j < fp + 24) := by omega
            refine ⟨lt_of_lt_of_le hltS hfr'.1, h.2.1, ?_⟩
            rw [List.getD_eq_getElem?_getD, hfr'.2 _ hltS hnot h.2.1,
              ← List.getD_eq_getElem?_getD, h.2.2]
          exact ⟨ptr, by omega, hv1Len, hv1W, hc', hf'.1, hf'.2.1, hf'Post⟩))
  let hAV2 : MiniStateOk lib allocV2 cfg dataBits witBits
      (fun s => ∃ v1Ptr, S_V1At v1Ptr s)
      (fun s => ∃ v1Ptr v2Ptr, S_V2At v1Ptr v2Ptr s) 16 :=
    fun {c2} he2 off2 ms2 b2 rem2 hc2 hrel2 hlen2 hpc2
        ⟨v1Ptr, hcV1, hv1Len, hv1W, hc2Vals, hf2⟩ hcont2 =>
      let MutC1 := fun x => MutC x ∨ (v1Ptr ≤ x ∧ x < v1Ptr + tp.b)
      have hMutEq : ∀ x, MutC1 x ∨ (ms2.mem.length ≤ x ∧ x < ms2.mem.length + tp.b) →
          MutC x ∨ (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨
            ms2.mem.length ≤ x ∧ x < ms2.mem.length + tp.b) := by
        intro x h; rcases h with (h0 | h1) | h2
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      let hA := miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
        (by have : (ttLoadT3 0).timeCost ≤ 10 := (by decide); omega)
        (miniStateOk_allocSet (i := 15) (lenE := ttLoadT3 0) (envOf := readEnv fp 24)
          (P := S_V1At v1Ptr)
          (Q := fun s => ∃ v1P v2P, S_V2At v1P v2P s)
          (fun s ⟨_, _, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hT0 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 0) (by decide)
            have hmE : (ttLoadT3 0).memCost ≤ 20 := by decide
            rw [show (ttLoadT3 0).eval cfg witBits s.mem _ = tp.b from hT0.2]
            exact ⟨hf, hT0.1, tt_pre_av2 beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM
              tp.b vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
              (ttLoadT3 0).memCost hf.2.2 hmE hMaxB⟩)
          (fun s s' ptr ⟨_, hv1LenS, hv1WS, hcS, hf⟩ hp1 _ hf' hfr' hz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hf' hz
            have hT0 := ttLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 0) (by decide)
            rw [show (ttLoadT3 0).eval cfg witBits s.mem _ = tp.b from hT0.2] at hz
            rw [show (ttLoadT3 0).eval cfg witBits s.mem _ = tp.b from hT0.2,
              ttEnv_upd.2.2.2.2.2.2.2.1] at hf'
            have hv2Len : ptr + tp.b ≤ s'.mem.length := by
              have hsome := hz (tp.b - 1) (Nat.sub_lt hb1 Nat.one_pos)
              have hlt : ptr + (tp.b - 1) < s'.mem.length := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsome; cases hsome
              omega
            have hmE : (ttLoadT3 0).memCost ≤ 20 := by decide
            have hf'Post : s'.mem.length ≤ s0.mem.length +
                (dBase + 2 * evM + beM + gmM + giM + 2 * tp.b + 480) :=
              tt_post_av2' hmE hf'.2.2
            have hs'MemMax : s'.mem.length ≤ cfg.maxMem :=
              tt_max_av2 beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM tp.b
                vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s'.mem.length hf'Post hMaxB
            have hv2W : ptr + tp.b < 2 ^ cfg.W :=
              lt_of_le_of_lt (le_trans hv2Len hs'MemMax) cfg.hMaxW
            have hc' : ∀ j, j < tp.degBound + 1 → cPtr + j < s'.mem.length ∧
                cPtr + j ≠ cfg.M ∧ s'.mem.getD (cPtr + j) 0 = coeffsFn j := fun j hj => by
              have h := hcS j hj
              have hltS : cPtr + j < s.mem.length := h.1
              have hnot : ¬ (fp ≤ cPtr + j ∧ cPtr + j < fp + 24) := by omega
              refine ⟨lt_of_lt_of_le hltS hfr'.1, h.2.1, ?_⟩
              rw [List.getD_eq_getElem?_getD, hfr'.2 _ hltS hnot h.2.1,
                ← List.getD_eq_getElem?_getD, h.2.2]
            let MutV2 := fun x => MutC x ∨
              (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ ptr ≤ x ∧ x < ptr + tp.b)
            have hMutV2Eq : (fun x => MutC1 x ∨ (ptr ≤ x ∧ x < ptr + tp.b)) = MutV2 :=
              funext fun _ => propext or_assoc
            rw [hMutV2Eq] at hf'
            have hf'' : FrameInv cfg MutV2 dataBits witBits fp 24 s0
                (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                  bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr ptr aSqInv
                  (tp.degBound + 1) 0 (if okAB then 1 else 0) 0 0 aSq pzVal)
                vs0 cs0 (dBase + 2 * evM + beM + gmM + giM + 2 * tp.b + 480) s' :=
              ⟨hf'.1, hf'.2.1, hf'Post⟩
            exact ⟨v1Ptr, ptr, s', by omega, by omega, hv2Len, hv1WS, hv2W,
              memFrame_refl_t3 _ _ s', hv2Len, hc', hf''.1, hf''.2.1, hf''.2.2⟩))
      hA he2 hc2 hrel2 hlen2 hpc2 ⟨hcV1, hv1Len, hv1W, hc2Vals, hf2⟩ hcont2
  let hInitIdx : MiniStateOk lib initIdx cfg dataBits witBits
      (fun s => ∃ v1Ptr v2Ptr, S_V2At v1Ptr v2Ptr s)
      (fun s => ∃ v1Ptr v2Ptr, S_IdxAt v1Ptr v2Ptr s) 10 :=
    fun {c3} he3 off3 ms3 b3 rem3 hc3 hrel3 hlen3 hpc3
        ⟨v1Ptr, v2Ptr, sAllocV, hcV1, hv12, hv2Len, hv1W, hv2W, hfrV, hv2A, hc3Vals,
          hf3⟩ hcont3 =>
      let MutCV := fun x => MutC x ∨
        (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b)
      let hS := miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (i := (17 : Fin 24)) (e := (.const 0 : MiniExpr 24))
          (envOf := readEnv fp 24)
          (P := fun s => v2Ptr + tp.b ≤ s.mem.length ∧
            MemFrame cfg.M
              (fun x => (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b) ∨
                (fp ≤ x ∧ x < fp + 24))
              sAllocV s ∧
            (∀ j, j < tp.degBound + 1 → cPtr + j < sAllocV.mem.length ∧
              cPtr + j ≠ cfg.M ∧ sAllocV.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
            FrameInv cfg MutCV dataBits witBits fp 24 s0
              (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv
                (tp.degBound + 1) 0 (if okAB then 1 else 0) 0 0 aSq pzVal)
              vs0 cs0 (dBase + 2 * evM + beM + gmM + giM + 2 * tp.b + 480) s)
          (Q := fun s => ∃ v1P v2P, S_IdxAt v1P v2P s)
          (fun s ⟨_, _, _, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            exact ⟨hf, Nat.two_pow_pos _, by
              change s.mem.length + 2 + 14 ≤ cfg.maxMem
              exact tt_pre_iidx beM (tp.degBound + 1) cLoopM (2 * evM) beM gmM giM
                (2 * tp.b) vLoopM slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
                hf.2.2 hMaxB⟩)
          (fun s s' ⟨hlenS, hfrV1, hcS, hf⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf.1, ttEnv_upd.2.2.2.2.2.2.2.2.2.1] at hf'
            have hm0 : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
            rw [hm0] at hf'
            have hfrV' := memFrame_alloc_fp_step hfrV1 hfr'
            exact ⟨v1Ptr, v2Ptr, sAllocV, hcV1, hv12, le_trans hlenS hfr'.1, hv1W, hv2W,
              hfrV', hv2A, hcS, hf'.1, hf'.2.1, tt_post_iidx' hf'.2.2⟩))
      hS he3 hc3 hrel3 hlen3 hpc3 ⟨hv2Len, hfrV, hc3Vals, hf3⟩ hcont3
  let hLoopV : MiniStateOk lib loopV cfg dataBits witBits
      (fun s => ∃ v1Ptr v2Ptr, S_IdxAt v1Ptr v2Ptr s)
      (fun s => AfterV cPtr s) vLoopT :=
    fun {c4} he4 off4 ms4 b4 rem4 hc4 hrel4 hlen4 hpc4
        ⟨v1Ptr, v2Ptr, sAllocV, hcV1, hv12, hv2Len, hv1W, hv2W, hfrV, hv2A, hc4Vals,
          hf4⟩ hcont4 =>
      let MutCV := fun x => MutC x ∨
        (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b)
      have hMut1 : ∀ x, v1Ptr ≤ x → x < v1Ptr + tp.b → MutCV x :=
        fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)
      have hMut2 : ∀ x, v2Ptr ≤ x → x < v2Ptr + tp.b → MutCV x :=
        fun _ h1 h2 => Or.inr (Or.inr ⟨h1, h2⟩)
      ttFillVecsLoop_execOk (sAlloc := sAllocV) (vs := vs0) (cs := cs0)
        (cfgPtr := cfgPtr) (t3Ptr := t3Ptr) (xPtPtr := xPtPtr) (trialIdx := trialIdx)
        (wOff := wOff) (reply := reply) (memCap := memCap) (timeCap := timeCap)
        (tBase := tBase) (tDataOff := tDataOff) (aVal := aVal) (cPtr := cPtr)
        (v1Ptr := v1Ptr) (v2Ptr := v2Ptr) (aSqInv := aSqInv)
        (l19Init := if okAB then 1 else 0) (l22Init := aSq) (l23Init := pzVal)
        (ΔBase := dBase + 2 * evM + beM + gmM + giM + 2 * tp.b + 500)
        (bp := bp) (tp := tp) (storedTbl := storedTbl) (xPt := xPt)
        readBEOff gfMulOff hReadBE hGfMul hbp htv hm (by omega) hfr0 hMut1 hMut2
        (by omega) hv12 hv2A hfp hv1W hv2W haLt haSqInvLt htDataBnd
        (by omega : s0.mem.length ≤ v1Ptr) (fun s Δ hlen hΔ =>
          bd_mem2_max hlen (tt_bud_loopv
            (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b)
            tp.b bp.m Δ slLoopM scLoopM _ (by
              have hBase790 : dBase + 2 * evM + beM + gmM + giM + 2 * tp.b + 500 =
                  beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM +
                    2 * tp.b + 790 :=
                tt_add_290_500 _ (2 * evM) beM gmM giM (2 * tp.b)
              rw [hBase790] at hΔ; exact hΔ)
            rfl) hMaxB)
        he4 hc4 hrel4 hlen4 hpc4 ⟨hv2Len, hfrV, hf4⟩
        fun s hpc'' ⟨l18, l22, l23, hv2L', hfrV', hvecs, hf'⟩ => by
          have hmS' := t3MemOk_frame_fromOrig (by omega) hfr0 hf'.2.1 hm
          have hVecOk : T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn
              v2Fn := by
            refine ⟨hmS'.2.2.1, hv1W, hv2W, fun idx hidx => ?_⟩
            have hx := hmS'.2.2.2.2 idx hidx
            have hv := hvecs idx hidx
            exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1,
              hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩
          have hc' : ∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧
              cPtr + j ≠ cfg.M ∧ s.mem.getD (cPtr + j) 0 = coeffsFn j := fun j hj => by
            have h := hc4Vals j hj
            have hnot : ¬ ((v1Ptr ≤ cPtr + j ∧ cPtr + j < v1Ptr + tp.b ∨
                v2Ptr ≤ cPtr + j ∧ cPtr + j < v2Ptr + tp.b) ∨
                (fp ≤ cPtr + j ∧ cPtr + j < fp + 24)) := by omega
            refine ⟨lt_of_lt_of_le h.1 hfrV'.1, h.2.1, ?_⟩
            rw [List.getD_eq_getElem?_getD, hfrV'.2 _ h.1 hnot h.2.1,
              ← List.getD_eq_getElem?_getD, h.2.2]
          have hm0' := hf'.2.2
          rw [show dBase = beM + (tp.degBound + 1) + cLoopM + 290 from rfl] at hm0'
          exact hcont4 s hpc'' ⟨s, v1Ptr, v2Ptr, l18, l22, l23, hptFp, hcV1, hv12,
            hv2L', hptrW, hv1W, hv2W, hf'.2.1, hc', hVecOk, hf'.1, hf'.2.1,
            tt_post_loopv hm0'⟩
  intro code hext
  exact miniStateOk_mono (c' := vLoopT + 42) (fun _ h => h) (fun _ h => h) (by omega)
    (miniStateOk_seq hAV1 (miniStateOk_seq hAV2 (miniStateOk_seq hInitIdx hLoopV))) hext

private def ttBlkVPoly (readBEOff gfMulOff gfInvOff evalGFPolyOff : ℕ) : List MiniInstr :=
  seqMini (ttCallG0 evalGFPolyOff) (seqMini ttSetOk0 (seqMini (ttCallGa evalGFPolyOff)
    (seqMini (ttCallPz readBEOff) (seqMini ttSetOkA (seqMini (ttCallASq gfMulOff)
      (ttCallInv gfInvOff))))))

private def ttBlkVVecs (readBEOff gfMulOff : ℕ) : List MiniInstr :=
  seqMini ttAllocV1 (seqMini ttAllocV2 (seqMini ttInitIdx (ttLoopV readBEOff gfMulOff)))

private def ttBlkV (readBEOff gfMulOff gfInvOff evalGFPolyOff : ℕ) : List MiniInstr :=
  seqMini (ttBlkVPoly readBEOff gfMulOff gfInvOff evalGFPolyOff)
    (ttBlkVVecs readBEOff gfMulOff)

private theorem t3Trial_afterV_ok {lib : List MiniInstr}
    {readBEOff gfMulOff gfInvOff evalGFPolyOff : ℕ}
    (c : T3TrialCtx) (hc : T3TrialHyps c)
    (hReadBE : MiniSubSpec readBEDataSliceCode lib readBEOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ c.cfg.W ∧ base + limit ≤ c.cfg.M ∧
        off + len < 2 ^ c.cfg.W ∧ base + off + len < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then c.dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod)
      lib gfMulOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < c.cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hGfInv : MiniSubSpec (gfInvCode fieldOffs.offGfPowLoop) lib gfInvOff
      c.cfg c.dataBits c.witBits
      (fun _ args => ∃ irred m a, args = [irred, m, a] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < c.cfg.W)
      (fun _ args _ res => ∃ irred m a, args = [irred, m, a] ∧ res = [gfInv irred m a])
      (fun args => 4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0))
      (fun args => 2 + 6 * 3 + gfInvTime (args.getD 1 0)))
    (hPoly : MiniSubSpec (evalGFPolyMemCode fieldOffs.offGfMul) lib evalGFPolyOff
      c.cfg c.dataBits c.witBits
      (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < c.cfg.W ∧
        len < 2 ^ c.cfg.W ∧ ptr + len < 2 ^ c.cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ c.cfg.M ∧
          m0.getD (ptr + j) 0 < 2 ^ m))
      (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ c.cfg.M ∧
            m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m
            ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0))) :
    MiniStateOk lib (ttBlkV readBEOff gfMulOff gfInvOff evalGFPolyOff)
      c.cfg c.dataBits c.witBits (fun s => ∃ cPtr, ttAfterC c cPtr s)
      (fun s => ∃ cPtr, ttAfterV c cPtr s)
      ((2 * ttEvT c + ttBeT c + ttGmT c + ttGiT c + 220) + (ttVLoopT c + 42)) := by
  intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
    ⟨cPtr, sAllocC, l22_0, hcAlloc, hptFp, hlenS, hptrW, hfrS, hlenA, hfrA, hcVals, hf⟩ hcont'
  have hPolyV : MiniStateOk lib (ttBlkVPoly readBEOff gfMulOff gfInvOff evalGFPolyOff)
      c.cfg c.dataBits c.witBits (ttInvPre c cPtr l22_0) (ttSInv c cPtr)
      (2 * ttEvT c + ttBeT c + ttGmT c + ttGiT c + 220) :=
    t3Trial_afterV_poly_ok c hc cPtr l22_0 hptFp hptrW hReadBE hGfMul hGfInv hPoly
  have hVecsV : MiniStateOk lib (ttBlkVVecs readBEOff gfMulOff) c.cfg c.dataBits c.witBits
      (ttSInv c cPtr) (ttAfterV c cPtr) (ttVLoopT c + 42) :=
    t3Trial_afterV_vecs_ok c hc cPtr hcAlloc hptFp hptrW hReadBE hGfMul
  exact (miniStateOk_seq hPolyV hVecsV) he' hc' hrel' hlen' hpc' ⟨hlenS, hcVals, hf⟩
    fun s' hpc'' hs' => hcont' s' hpc'' ⟨cPtr, hs'⟩

private theorem t3Trial_tail_ok {lib : List MiniInstr} {csOff srOff : ℕ}
    (c : T3TrialCtx) (hc : T3TrialHyps c)
    (hCs : MiniSubSpec (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
      lib csOff c.cfg c.dataBits c.witBits (T3CheckSlotPre c.cfg)
      (T3CheckSlotPost c.cfg c.dataBits c.witBits)
      (fun args => args.getD 8 0) (fun args => args.getD 9 0))
    (hSr : MiniSubSpec (t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)
      lib srOff c.cfg c.dataBits c.witBits (T3ScoreRowPre c.cfg) (T3ScoreRowPost c.cfg c.witBits)
      (fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
      (fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))) :
    MiniStateOk lib
      (seqMini ttInitOnes (seqMini ttInitTi (seqMini (ttLoopSlots csOff)
        (seqMini ttInitScore (seqMini ttInitTi (seqMini (ttLoopScore srOff)
          (seqMini ttSetDens (seqMini ttSetCorr ttRet))))))))
      c.cfg c.dataBits c.witBits (fun s => ∃ cPtr, ttAfterV c cPtr s) (ttPostBody c)
      (ttSlLoopT c + ttScLoopT c + 200) := by
  rcases c with ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, cfgPtr, t3Ptr, xPtPtr,
    trialIdx, wOff, reply, memCap, timeCap, bp, tp, storedTbl, xPt⟩
  rcases hc with ⟨hbp, htv, hcv, hm, htr, hwW, htb, hfp, horigFp, hfps0, hBound, hfr0, hMax⟩
  dsimp only at hbp htv hcv hm htr hwW htb hfp horigFp hfps0 hBound hfr0 hMax
  have hmS0 : T3MemOk cfg s0.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
    t3MemOk_frameFalse hfr0 hm
  have h1 : 1 ≤ bp.m := hbp.1
  have hir0 : 2 ^ bp.m ≤ bp.irred := hbp.2.1
  have hir1 : bp.irred < 2 ^ (bp.m + 1) := hbp.2.2.1
  have hm2W : 2 * bp.m + 1 < cfg.W := hbp.2.2.2.1
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hb1 : 1 ≤ tp.b := htv.1
  have hqEq : tp.q = 2 ^ bp.m := htv.2.2.1
  have hcbEq : tp.coeffBits = (tp.degBound + 1) * bp.m := htv.2.2.2.1
  have htsEq : tp.trialStride = tp.coeffBits + tp.q * tp.q * (1 + bp.D) := htv.2.2.2.2.1
  have htbEq : tp.trialBits = (2 * tp.b + 2) * bp.m := htv.2.2.2.2.2.1
  have ht0M : tp.t0 + tp.T * tp.trialBits ≤ cfg.M := htv.2.2.2.2.2.2.1
  have hmPowW : 2 ^ bp.m < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdbW : tp.degBound + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have h2bW : 2 * tp.b < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2b1W : 2 * tp.b + 1 < 2 ^ cfg.W := by
    have := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hq2W : tp.q * tp.q < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.1
  have hdensW : tp.q * tp.q * tp.densInt < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.1
  have h128W : 128 * cfg.M ^ 4 * (tp.q * tp.q) + tp.q * tp.q < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.1
  have hcorrW : 2 * cfg.M ^ 4 * (tp.q * tp.q) < 2 ^ cfg.W :=
    htv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqPos : 2 ≤ tp.q := by
    rw [hqEq]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
  have hq2Pos : 1 ≤ tp.q * tp.q := Nat.mul_pos (by omega) (by omega)
  have hM4W : cfg.M ^ 4 < 2 ^ cfg.W := by
    have hle1 : cfg.M ^ 4 ≤ cfg.M ^ 4 * (tp.q * tp.q) := Nat.le_mul_of_pos_right _ hq2Pos
    have hle2 : cfg.M ^ 4 * (tp.q * tp.q) ≤ 128 * cfg.M ^ 4 * (tp.q * tp.q) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    omega
  have hM2W : cfg.M * cfg.M < 2 ^ cfg.W := by
    have hle : cfg.M * cfg.M ≤ cfg.M ^ 4 := by
      rcases Nat.eq_zero_or_pos cfg.M with h0 | hpos
      · simp [h0]
      · have h1m : 1 ≤ cfg.M * cfg.M := Nat.mul_pos hpos hpos
        have h4 : cfg.M * cfg.M * (cfg.M * cfg.M) = cfg.M ^ 4 := by ring
        calc cfg.M * cfg.M = cfg.M * cfg.M * 1 := (Nat.mul_one _).symm
          _ ≤ cfg.M * cfg.M * (cfg.M * cfg.M) := Nat.mul_le_mul_left _ h1m
          _ = cfg.M ^ 4 := h4
    omega
  let tBase := wOff + tp.T + trialIdx * tp.trialStride
  let tDataOff := tp.t0 + trialIdx * tp.trialBits
  have htDataBnd : tDataOff + tp.trialBits ≤ cfg.M := by
    have h1 : (trialIdx + 1) * tp.trialBits ≤ tp.T * tp.trialBits :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tDataOff]; omega
  have htBaseBnd : tBase + tp.coeffBits ≤ wOff + tp.T + tp.T * tp.trialStride := by
    have h1 : (trialIdx + 1) * tp.trialStride ≤ tp.T * tp.trialStride :=
      Nat.mul_le_mul_right _ htr
    rw [Nat.succ_mul] at h1; dsimp only [tBase]; omega
  have htBaseW : tBase < 2 ^ cfg.W := by omega
  have htBaseCW : tBase + tp.coeffBits < 2 ^ cfg.W := by omega
  let wfClip : ℕ → Bool := fun i => if i < cfg.wLen then witBits i else false
  let aVal := readBigEndian bp.m dataBits tDataOff
  have haLt : aVal < 2 ^ bp.m := readBigEndian_lt_two_pow _ _ _
  let coeffsFn : ℕ → ℕ := fun j => readFieldElem bp.m wfClip (tBase + j * bp.m)
  let coeffs := (List.range (tp.degBound + 1)).map coeffsFn
  let g0Val := evalGFPoly bp.irred bp.m coeffs 0
  let ok0B := decide (g0Val = reply)
  let gaVal := evalGFPoly bp.irred bp.m coeffs aVal
  let pzVal := readBigEndian bp.m dataBits (tDataOff + (2 * tp.b + 1) * bp.m)
  have hpzEq : readBigEndian bp.m (fun i => if i < cfg.M then dataBits (0 + i) else false)
      (tDataOff + (2 * tp.b + 1) * bp.m) = pzVal :=
    t3_readBigEndian_congr bp.m fun i hi => by
      simp only [Nat.zero_add]
      have hmul : (2 * tp.b + 1) * bp.m + bp.m = tp.trialBits := by rw [htbEq]; ring
      rw [if_pos (by omega)]
  let okAB := ok0B && decide (gaVal = pzVal)
  let aSq := gfMul bp.irred bp.m aVal aVal
  let aSqInv := gfInv bp.irred bp.m aSq
  have haSqLt : aSq < 2 ^ bp.m := gfMul_lt hir0 hir1
  have haSqInvLt : aSqInv < 2 ^ bp.m := t3_gfInv_lt h1 hir0 hir1
  let zFn : ℕ → ℕ := fun idx => readBigEndian bp.m dataBits (tDataOff + bp.m + idx * bp.m)
  let v1Fn : ℕ → ℕ := fun idx =>
    readBigEndian bp.m dataBits (tDataOff + (tp.b + 1) * bp.m + idx * bp.m)
  let v2Fn : ℕ → ℕ := fun idx =>
    gfMul bp.irred bp.m ((zFn idx ^^^ xPt idx) ^^^ gfMul bp.irred bp.m aVal (v1Fn idx)) aSqInv
  let slotsAllB := t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt v1Fn v2Fn
    tp.b tp.q tBase tp.coeffBits (1 + bp.D) tp.q
  let onesCnt := t3AllOnesPref witBits cfg.wLen tBase tp.coeffBits (1 + bp.D) tp.q tp.q
  let scoreSum := t3ScoreSumPref bp.irred bp.m tp.q coeffs witBits cfg.wLen
    tBase tp.coeffBits (1 + bp.D) tp.q
  let okDensB := okAB && slotsAllB &&
    decide (tp.q * tp.q * tp.densInt ≤ 128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q)
  let okFinalB := okDensB && decide (tp.q * tp.q ≤ 2 * cfg.M ^ 4 * scoreSum)
  let beM := bp.m * 140 + 226
  let beT := (bp.m + 1) * 80 + 46
  let cLoopM := (tp.degBound + 2) * ttCoeffStepMem bp.m
  let cLoopT := (tp.degBound + 2) * (ttCoeffStepTime bp.m + 20)
  let evM := 81 + evalGFPolyMem bp.m (tp.degBound + 1)
  let evT := 32 + evalGFPolyTime bp.m (tp.degBound + 1)
  let gmM := bp.m * 370 + 425
  let gmT := bp.m * 198 + 288
  let giM := 50 + gfInvMem bp.m
  let giT := 20 + gfInvTime bp.m
  let vLoopM := (tp.b + 1) * ttVecStepMem bp.m
  let vLoopT := (tp.b + 1) * (ttVecStepTime bp.m + 20)
  let slLoopM := (tp.q + 1) * ttSlotOuterMem tp.q tp.csMemCap
  let slLoopT := (tp.q + 1) * (ttSlotOuterTime tp.q tp.csTimeCap + 20)
  let scLoopM := (tp.q + 1) * ttScoreStepMem bp.m tp.q tp.degBound
  let scLoopT := (tp.q + 1) * (ttScoreStepTime bp.m tp.q tp.degBound + 20)
  have hBodyMemEq : ttBodyMem tp.b tp.degBound bp.m tp.q tp.csMemCap =
      beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
        vLoopM + slLoopM + scLoopM + 4000 := rfl
  have hMaxB : s0.mem.length + (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM +
      giM + 2 * tp.b + vLoopM + slLoopM + scLoopM + 4000) ≤ cfg.maxMem := hMax
  let initOnes := ttInitOnes
  let initTi := ttInitTi
  let loopSlots := ttLoopSlots csOff
  let initScore := ttInitScore
  let loopScore := ttLoopScore srOff
  let m4E : MiniExpr 24 :=
    .bin .mul (.bin .mul .dataLen .dataLen) (.bin .mul .dataLen .dataLen)
  let q2E : MiniExpr 24 := .bin .mul (ttLoadT3 3) (ttLoadT3 3)
  let densOkE : MiniExpr 24 :=
    .bin .eq (.bin .lt (.bin .add (.bin .mul (.const 128) (.bin .mul m4E (.var 20))) q2E)
      (.bin .mul q2E (ttLoadT3 4))) (.const 0)
  let corrOkE : MiniExpr 24 :=
    .bin .eq (.bin .lt (.bin .mul (.const 2) (.bin .mul m4E (.var 21))) q2E) (.const 0)
  let setDens := ttSetDens
  let setCorr := ttSetCorr
  let ret := ttRet
  let AfterV : ℕ → MiniState → Prop := fun cPtr s =>
    ∃ sAllocV v1Ptr v2Ptr l18 l22 l23, fp + 24 ≤ cPtr ∧ cPtr + (tp.degBound + 1) ≤ v1Ptr ∧
      v1Ptr + tp.b ≤ v2Ptr ∧ v2Ptr + tp.b ≤ s.mem.length ∧
      cPtr + (tp.degBound + 1) < 2 ^ cfg.W ∧ v1Ptr + tp.b < 2 ^ cfg.W ∧
      v2Ptr + tp.b < 2 ^ cfg.W ∧
      MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) s0 sAllocV ∧
      (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      FrameInv cfg (fun x => (Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1))) ∨
          (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b))
        dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.b l18
          (if okAB then 1 else 0) 0 0 l22 l23)
        vs0 cs0
        (beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
          vLoopM + 800) s
  let PostBody : MiniState → Prop := fun s =>
    ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s (res ++ vs0) cs0 ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s ∧
      s.mem.length ≤ s0.mem.length + ttBodyMem tp.b tp.degBound bp.m tp.q tp.csMemCap ∧
      T3TrialPost cfg dataBits witBits s0.mem
        [cfgPtr, t3Ptr, xPtPtr, trialIdx, wOff, reply, memCap, timeCap] s.mem res
  have hTail : MiniStateOk lib
      (seqMini initOnes (seqMini initTi (seqMini loopSlots (seqMini initScore
        (seqMini initTi (seqMini loopScore (seqMini setDens (seqMini setCorr ret))))))))
      cfg dataBits witBits (fun s => ∃ cPtr, AfterV cPtr s) PostBody
      (slLoopT + scLoopT + 200) := by
    intro c' he' off' ms' b' rem' hc' hrel' hlen' hpc'
      ⟨cPtr, sAllocV, v1Ptr, v2Ptr, l18, l22, l23, hptFp, hcV1, hv12, hv2L,
        hptrW, hv1W, hv2W, hfrS, hcVals, hVecOk, hf⟩ hcont'
    let MutCV := fun x => (Mut0 x ∨ (cPtr ≤ x ∧ x < cPtr + (tp.degBound + 1))) ∨
      (v1Ptr ≤ x ∧ x < v1Ptr + tp.b ∨ v2Ptr ≤ x ∧ x < v2Ptr + tp.b)
    let prefV := beM + (tp.degBound + 1) + cLoopM + 2 * evM + beM + gmM + giM + 2 * tp.b +
      vLoopM
    let dVBase := prefV + 800
    let T0 : MiniState → Prop := fun s =>
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      FrameInv cfg MutCV dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.b l18
          (if okAB then 1 else 0) 0 0 l22 l23)
        vs0 cs0 (dVBase + 15) s
    let T1 : MiniState → Prop := fun s =>
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      FrameInv cfg MutCV dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 l18
          (if okAB then 1 else 0) 0 0 l22 l23)
        vs0 cs0 (dVBase + 30) s
    let T2 : MiniState → Prop := fun s =>
      ∃ ui l22' l23',
      (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      FrameInv cfg MutCV dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
          (if (okAB && slotsAllB) then 1 else 0) onesCnt 0 l22' l23')
        vs0 cs0 (dVBase + 30 + slLoopM) s
    let T3 : MiniState → Prop := fun s =>
      ∃ ui l22' l23',
      (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      FrameInv cfg MutCV dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
          (if (okAB && slotsAllB) then 1 else 0) onesCnt 0 l22' l23')
        vs0 cs0 (dVBase + 45 + slLoopM) s
    let T4 : MiniState → Prop := fun s =>
      ∃ ui l22' l23',
      (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      FrameInv cfg MutCV dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv 0 ui
          (if (okAB && slotsAllB) then 1 else 0) onesCnt 0 l22' l23')
        vs0 cs0 (dVBase + 60 + slLoopM) s
    let T5 : MiniState → Prop := fun s =>
      ∃ ui l22' l23',
      FrameInv cfg MutCV dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
          (if (okAB && slotsAllB) then 1 else 0) onesCnt scoreSum l22' l23')
        vs0 cs0 (dVBase + 60 + slLoopM + scLoopM) s
    let T6 : MiniState → Prop := fun s =>
      ∃ ui l22' l23',
      FrameInv cfg MutCV dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
          (if okDensB then 1 else 0) onesCnt scoreSum l22' l23')
        vs0 cs0 (dVBase + 200 + slLoopM + scLoopM) s
    let T7 : MiniState → Prop := fun s =>
      ∃ ui l22' l23',
      FrameInv cfg MutCV dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
          (if okFinalB then 1 else 0) onesCnt scoreSum l22' l23')
        vs0 cs0 (dVBase + 295 + slLoopM + scLoopM) s
    have hcPresF2 : ∀ {s1 s2 : MiniState},
        MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + 24) s1 s2 →
        (∀ j, j < tp.degBound + 1 → cPtr + j < s1.mem.length ∧ cPtr + j ≠ cfg.M ∧
          s1.mem.getD (cPtr + j) 0 = coeffsFn j) →
        (∀ j, j < tp.degBound + 1 → cPtr + j < s2.mem.length ∧ cPtr + j ≠ cfg.M ∧
          s2.mem.getD (cPtr + j) 0 = coeffsFn j) := by
      intro s1 s2 hfr hc j hj
      have h := hc j hj
      have hnot : ¬ (fp ≤ cPtr + j ∧ cPtr + j < fp + 24) := by omega
      refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, ?_⟩
      rw [List.getD_eq_getElem?_getD, hfr.2 _ h.1 hnot h.2.1, ← List.getD_eq_getElem?_getD,
        h.2.2]
    let TPre : MiniState → Prop := fun s =>
      T3SlotVecMemOk cfg s.mem xPtPtr v1Ptr v2Ptr tp.b bp.m xPt v1Fn v2Fn ∧
      (∀ j, j < tp.degBound + 1 → cPtr + j < s.mem.length ∧ cPtr + j ≠ cfg.M ∧
        s.mem.getD (cPtr + j) 0 = coeffsFn j) ∧
      FrameInv cfg MutCV dataBits witBits fp 24 s0
        (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
          bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.b l18
          (if okAB then 1 else 0) 0 0 l22 l23)
        vs0 cs0 dVBase s
    have hT0 : MiniStateOk lib initOnes cfg dataBits witBits TPre T0 10 :=
      miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (Mut := MutCV) (vs := vs0) (cs := cs0) (Δ := dVBase)
          (P := TPre) (Q := T0)
          (i := (20 : Fin 24)) (e := (.const 0 : MiniExpr 24))
          (envOf := readEnv fp 24)
          (fun s ⟨_, _, hf1⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            exact ⟨hf1, Nat.two_pow_pos _, by
              change s.mem.length + 2 + 14 ≤ cfg.maxMem
              have hf1' : s.mem.length ≤ s0.mem.length + dVBase := hf1.2.2
              rw [show dVBase = prefV + 800 from rfl] at hf1'
              exact tt_pre_t0 prefV slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
                hf1' hMaxB⟩)
          (fun s s' ⟨hvS, hcS, hf1⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf1.1, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hm0 : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
            rw [hm0] at hf'
            have hfPost : s'.mem.length ≤ s0.mem.length + (dVBase + 2 + 10) := hf'.2.2
            rw [show dVBase = prefV + 800 from rfl] at hfPost
            exact ⟨t3SlotVecMemOk_frame_fp24 hm (by omega) (by omega) (by omega) hfr' hvS,
              hcPresF2 hfr' hcS, hf'.1, hf'.2.1, tt_post_t0 hfPost⟩))
    have hT1 : MiniStateOk lib initTi cfg dataBits witBits T0 T1 10 :=
      miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (Mut := MutCV) (vs := vs0) (cs := cs0) (Δ := dVBase + 15)
          (P := T0) (Q := T1)
          (i := (17 : Fin 24)) (e := (.const 0 : MiniExpr 24))
          (envOf := readEnv fp 24)
          (fun s ⟨_, _, hf1⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            exact ⟨hf1, Nat.two_pow_pos _, by
              change s.mem.length + 2 + 14 ≤ cfg.maxMem
              have hf1' : s.mem.length ≤ s0.mem.length + (dVBase + 15) := hf1.2.2
              rw [show dVBase = prefV + 800 from rfl] at hf1'
              exact tt_pre_t1 prefV slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
                hf1' hMaxB⟩)
          (fun s s' ⟨hvS, hcS, hf1⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf1.1, ttEnv_upd.2.2.2.2.2.2.2.2.2.1] at hf'
            have hm0 : (MiniExpr.const 0 : MiniExpr 24).memCost = 2 := rfl
            rw [hm0] at hf'
            have hfPost : s'.mem.length ≤ s0.mem.length + (dVBase + 15 + 2 + 10) := hf'.2.2
            rw [show dVBase = prefV + 800 from rfl] at hfPost
            exact ⟨t3SlotVecMemOk_frame_fp24 hm (by omega) (by omega) (by omega) hfr' hvS,
              hcPresF2 hfr' hcS, hf'.1, hf'.2.1, tt_post_t1 hfPost⟩))
    have hT2 : MiniStateOk lib loopSlots cfg dataBits witBits T1 T2 slLoopT := by
      intro c1 he1 off1 ms1 b1 rem1 hc1 hrel1 hlen1 hpc1 ⟨hvS, hcS, hf1⟩ hcont1
      exact ttSlotOuterLoop_execOk (sStart := ms1) (vs := vs0) (cs := cs0)
        (cfgPtr := cfgPtr) (t3Ptr := t3Ptr) (xPtPtr := xPtPtr) (trialIdx := trialIdx)
        (wOff := wOff) (reply := reply) (memCap := memCap) (timeCap := timeCap)
        (tBase := tBase) (tDataOff := tDataOff) (aVal := aVal) (cPtr := cPtr)
        (v1Ptr := v1Ptr) (v2Ptr := v2Ptr) (aSqInv := aSqInv) (uiInit := l18)
        (scoreInit := 0) (l22Init := l22) (l23Init := l23) (okInitB := okAB)
        (ΔBase := dVBase + 30) (bp := bp) (tp := tp) (storedTbl := storedTbl)
        (xPt := xPt) (v1Fn := v1Fn) (v2Fn := v2Fn) hCs hbp htv hcv hm (by omega) hfp
        hfr0 htr rfl hwW htb (by omega) (by omega)
        (fun s Δ hlen hΔ =>
          tt_slot_bud prefV slLoopM scLoopM tp.q tp.csMemCap Δ cfg.maxMem s0.mem.length
            s.mem.length hlen hΔ rfl hMaxB)
        he1 hc1 hrel1 hlen1 hpc1 ⟨hvS, memFrame_refl_t3 _ _ ms1, hf1⟩
        fun s' hpc' ⟨ui', l22', l23', _, hfrS', hf'⟩ =>
          hcont1 s' hpc' ⟨ui', l22', l23', hcPresF2 hfrS' hcS, hf'.1, hf'.2.1, hf'.2.2⟩
    have hT3 : MiniStateOk lib initScore cfg dataBits witBits T2 T3 10 :=
      miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (Mut := MutCV) (vs := vs0) (cs := cs0)
          (Δ := dVBase + 30 + slLoopM) (P := T2) (Q := T3)
          (i := (21 : Fin 24)) (e := (.const 0 : MiniExpr 24))
          (envOf := readEnv fp 24)
          (fun s ⟨_, _, _, _, hf1⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            exact ⟨hf1, Nat.two_pow_pos _, by
              change s.mem.length + 2 + 14 ≤ cfg.maxMem
              exact tt_pre_t3 prefV slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
                hf1.2.2 hMaxB⟩)
          (fun s s' ⟨ui, l22', l23', hcS, hf1⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf1.1, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
            exact ⟨ui, l22', l23', hcPresF2 hfr' hcS, hf'.1, hf'.2.1, tt_post_t3 hf'.2.2⟩))
    have hT4 : MiniStateOk lib initTi cfg dataBits witBits T3 T4 10 :=
      miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
        (miniStateOk_setVar (Mut := MutCV) (vs := vs0) (cs := cs0)
          (Δ := dVBase + 45 + slLoopM) (P := T3) (Q := T4)
          (i := (17 : Fin 24)) (e := (.const 0 : MiniExpr 24))
          (envOf := readEnv fp 24)
          (fun s ⟨_, _, _, _, hf1⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            exact ⟨hf1, Nat.two_pow_pos _, by
              change s.mem.length + 2 + 14 ≤ cfg.maxMem
              exact tt_pre_t4 prefV slLoopM scLoopM cfg.maxMem s0.mem.length s.mem.length
                hf1.2.2 hMaxB⟩)
          (fun s s' ⟨ui, l22', l23', hcS, hf1⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf1.1, ttEnv_upd.2.2.2.2.2.2.2.2.2.1] at hf'
            exact ⟨ui, l22', l23', hcPresF2 hfr' hcS, hf'.1, hf'.2.1, tt_post_t4 hf'.2.2⟩))
    have hT5 : MiniStateOk lib loopScore cfg dataBits witBits T4 T5 scLoopT := by
      intro c1 he1 off1 ms1 b1 rem1 hc1 hrel1 hlen1 hpc1 ⟨ui, l22', l23', hcS, hf1⟩ hcont1
      have hcLenS : cPtr + (tp.degBound + 1) ≤ ms1.mem.length := by
        have := hcS tp.degBound (Nat.lt_succ_self _); omega
      exact ttScoreLoop_execOk (sStart := ms1) (vs := vs0) (cs := cs0)
        (cfgPtr := cfgPtr) (t3Ptr := t3Ptr) (xPtPtr := xPtPtr) (trialIdx := trialIdx)
        (wOff := wOff) (reply := reply) (memCap := memCap) (timeCap := timeCap)
        (tBase := tBase) (tDataOff := tDataOff) (aVal := aVal) (cPtr := cPtr)
        (v1Ptr := v1Ptr) (v2Ptr := v2Ptr) (aSqInv := aSqInv) (uiInit := ui)
        (okVal := if okAB && slotsAllB then 1 else 0) (onesVal := onesCnt)
        (l22Init := l22') (l23Init := l23')
        (ΔBase := dVBase + 60 + slLoopM) (bp := bp) (tp := tp) (storedTbl := storedTbl)
        (xPt := xPt) hSr hbp htv hm (by omega) hfp hfr0 hptFp hcLenS hptrW htr rfl hwW hcS
        (fun s Δ hlen hΔ => by
          have hsm : srMem bp.m tp.q (tp.degBound + 1) + 120 ≤
              ttScoreStepMem bp.m tp.q tp.degBound := by
            dsimp only [ttScoreStepMem]; omega
          have hMul : (tp.q + 1) * ttScoreStepMem bp.m tp.q tp.degBound =
              tp.q * ttScoreStepMem bp.m tp.q tp.degBound +
                ttScoreStepMem bp.m tp.q tp.degBound :=
            Nat.succ_mul tp.q _
          have hΔ' : Δ ≤ prefV + 800 + 60 + slLoopM +
              tp.q * ttScoreStepMem bp.m tp.q tp.degBound := hΔ
          have hBudLe : Δ + srMem bp.m tp.q (tp.degBound + 1) + 120 ≤
              prefV + slLoopM + scLoopM + 4000 := by
            dsimp only [scLoopM]; rw [hMul]; omega
          have hMaxB' : s0.mem.length + (prefV + slLoopM + scLoopM + 4000) ≤ cfg.maxMem :=
            hMaxB
          exact bd_mem2_max hlen hBudLe hMaxB')
        he1 hc1 hrel1 hlen1 hpc1 ⟨memFrame_refl_t3 _ _ ms1, hf1⟩
        fun s' hpc' ⟨l22'', l23'', _, hf'⟩ => hcont1 s' hpc' ⟨ui, l22'', l23'', hf'.1,
          hf'.2.1, hf'.2.2⟩
    let densBandE : MiniExpr 24 := .bin .band (.var 19) densOkE
    have hT6 : MiniStateOk lib setDens cfg dataBits witBits T5 T6 70 :=
      miniStateOk_mono (c' := 70) (fun _ h => h) (fun _ h => h)
        (by have : densBandE.timeCost ≤ 65 := (by decide); omega)
        (miniStateOk_setVar (i := (19 : Fin 24)) (e := densBandE) (envOf := readEnv fp 24)
          (fun s ⟨ui, l22', l23', hf1⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            let envT5 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
              (if (okAB && slotsAllB) then 1 else 0) onesCnt scoreSum l22' l23'
            have h20 : envT5 20 = onesCnt := rfl
            have hT3 := ttLoadT3_ok hm (by omega) hfp hfr0 hf1 rfl (idx := 3) (by decide)
            have hT4 := ttLoadT3_ok hm (by omega) hfp hfr0 hf1 rfl (idx := 4) (by decide)
            have hM4Safe : m4E.safe cfg witBits s.mem envT5 :=
              ⟨by simp [isMiniBinOp],
                ⟨by simp [isMiniBinOp], trivial, trivial, hM2W⟩,
                ⟨by simp [isMiniBinOp], trivial, trivial, hM2W⟩,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   convert hM4W using 1; ring⟩
            have hM4Ev : m4E.eval cfg witBits s.mem envT5 = cfg.M ^ 4 := by
              dsimp only [m4E, MiniExpr.eval, miniBinEval]; ring
            have hQ2Safe : q2E.safe cfg witBits s.mem envT5 :=
              ⟨by simp [isMiniBinOp], hT3.1, hT3.1,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   rw [hT3.2]; exact hq2W⟩
            have hQ2Ev : q2E.eval cfg witBits s.mem envT5 = tp.q * tp.q := by
              rw [show q2E.eval cfg witBits s.mem envT5 =
                (ttLoadT3 3).eval cfg witBits s.mem envT5 *
                  (ttLoadT3 3).eval cfg witBits s.mem envT5 from rfl, hT3.2]
              rfl
            have hOnesLe : onesCnt ≤ tp.q * tp.q := by
              dsimp only [onesCnt]; exact t3AllOnesPref_le _ _ _ _ _ _ _
            have h128Bnd : 128 * (cfg.M ^ 4 * onesCnt) < 2 ^ cfg.W := by
              have := Nat.mul_le_mul_left (128 * cfg.M ^ 4) hOnesLe
              rw [← Nat.mul_assoc]
              exact lt_of_le_of_lt (le_trans this (Nat.le_add_right _ _)) h128W
            have hLhsBnd : 128 * (cfg.M ^ 4 * onesCnt) + tp.q * tp.q < 2 ^ cfg.W := by
              have := Nat.mul_le_mul_left (128 * cfg.M ^ 4) hOnesLe
              rw [← Nat.mul_assoc]
              exact lt_of_le_of_lt (Nat.add_le_add_right this _) h128W
            have h128W' : 128 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
              (Nat.pow_le_pow_right (by decide) (le_of_lt hbp.2.2.2.2.2.2.2.2.1))
            have hm4Ones : cfg.M ^ 4 * onesCnt < 2 ^ cfg.W := by
              have h1 := Nat.mul_le_mul_left (cfg.M ^ 4) hOnesLe
              have h2 : cfg.M ^ 4 * (tp.q * tp.q) ≤
                  128 * cfg.M ^ 4 * (tp.q * tp.q) := by
                rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
              exact lt_of_le_of_lt (le_trans (le_trans h1 h2) (Nat.le_add_right _ _)) h128W
            have hSafe : densBandE.safe cfg witBits s.mem envT5 :=
              ⟨by simp [isMiniBinOp], trivial,
                ⟨by simp [isMiniBinOp],
                  ⟨by simp [isMiniBinOp],
                    ⟨by simp [isMiniBinOp],
                      ⟨by simp [isMiniBinOp], h128W',
                        ⟨by simp [isMiniBinOp], hM4Safe, trivial,
                          by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                             rw [hM4Ev, h20]; exact hm4Ones⟩,
                        by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                           rw [hM4Ev, h20]; exact h128Bnd⟩,
                      hQ2Safe,
                      by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                         rw [hM4Ev, h20, hQ2Ev]; exact hLhsBnd⟩,
                    ⟨by simp [isMiniBinOp], hQ2Safe, hT4.1,
                      by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                         rw [hQ2Ev, hT4.2]; exact hdensW⟩,
                    trivial⟩,
                  Nat.two_pow_pos _, trivial⟩,
                trivial⟩
            have hmE : densBandE.memCost ≤ 126 := by decide
            exact ⟨hf1, hSafe, tt_pre_t6 prefV slLoopM scLoopM cfg.maxMem s0.mem.length
              s.mem.length densBandE.memCost hmE hf1.2.2 hMaxB⟩)
          (fun s s' ⟨ui, l22', l23', hf1⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf1.1] at hf'
            let envT5 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
              (if (okAB && slotsAllB) then 1 else 0) onesCnt scoreSum l22' l23'
            have h19 : envT5 19 = if (okAB && slotsAllB) then 1 else 0 := rfl
            have h20 : envT5 20 = onesCnt := rfl
            have hT3 := ttLoadT3_ok hm (by omega) hfp hfr0 hf1 rfl (idx := 3) (by decide)
            have hT4 := ttLoadT3_ok hm (by omega) hfp hfr0 hf1 rfl (idx := 4) (by decide)
            have hM4Ev : m4E.eval cfg witBits s.mem envT5 = cfg.M ^ 4 := by
              dsimp only [m4E, MiniExpr.eval, miniBinEval]; ring
            have hQ2Ev : q2E.eval cfg witBits s.mem envT5 = tp.q * tp.q := by
              rw [show q2E.eval cfg witBits s.mem envT5 =
                (ttLoadT3 3).eval cfg witBits s.mem envT5 *
                  (ttLoadT3 3).eval cfg witBits s.mem envT5 from rfl, hT3.2]
              rfl
            have hDensEv : densOkE.eval cfg witBits s.mem envT5 =
                if decide (tp.q * tp.q * tp.densInt ≤ 128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q)
                then 1 else 0 := by
              have hT4d : (ttLoadT3 4).eval cfg witBits s.mem envT5 = tp.densInt := hT4.2
              dsimp only [densOkE, MiniExpr.eval, miniBinEval]
              simp only [hM4Ev, hQ2Ev, hT4d, h20, ← Nat.mul_assoc]
              by_cases hlt : 128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q <
                  tp.q * tp.q * tp.densInt
              · have hle : ¬ (tp.q * tp.q * tp.densInt ≤
                    128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q) := by omega
                simp [hle]
              · have hle : tp.q * tp.q * tp.densInt ≤
                    128 * cfg.M ^ 4 * onesCnt + tp.q * tp.q := by omega
                simp [hle]
            have hEv : densBandE.eval cfg witBits s.mem envT5 = if okDensB then 1 else 0 := by
              dsimp only [densBandE, MiniExpr.eval, miniBinEval, okDensB]
              rw [h19, hDensEv, t3_band_ite]
            rw [hEv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmE : densBandE.memCost ≤ 126 := by decide
            exact ⟨ui, l22', l23', hf'.1, hf'.2.1, tt_post_t6 hmE hf'.2.2⟩))
    let corrBandE : MiniExpr 24 := .bin .band (.var 19) corrOkE
    have hT7 : MiniStateOk lib setCorr cfg dataBits witBits T6 T7 50 :=
      miniStateOk_mono (c' := 50) (fun _ h => h) (fun _ h => h)
        (by have : corrBandE.timeCost ≤ 40 := (by decide); omega)
        (miniStateOk_setVar (i := (19 : Fin 24)) (e := corrBandE) (envOf := readEnv fp 24)
          (fun s ⟨ui, l22', l23', hf1⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            let envT6 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
              (if okDensB then 1 else 0) onesCnt scoreSum l22' l23'
            have h21 : envT6 21 = scoreSum := rfl
            have hT3 := ttLoadT3_ok hm (by omega) hfp hfr0 hf1 rfl (idx := 3) (by decide)
            have hM4Safe : m4E.safe cfg witBits s.mem envT6 :=
              ⟨by simp [isMiniBinOp],
                ⟨by simp [isMiniBinOp], trivial, trivial, hM2W⟩,
                ⟨by simp [isMiniBinOp], trivial, trivial, hM2W⟩,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   convert hM4W using 1; ring⟩
            have hM4Ev : m4E.eval cfg witBits s.mem envT6 = cfg.M ^ 4 := by
              dsimp only [m4E, MiniExpr.eval, miniBinEval]; ring
            have hQ2Safe : q2E.safe cfg witBits s.mem envT6 :=
              ⟨by simp [isMiniBinOp], hT3.1, hT3.1,
                by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                   rw [hT3.2]; exact hq2W⟩
            have hScLe : scoreSum ≤ tp.q * tp.q := by
              dsimp only [scoreSum]; exact t3ScoreSumPref_le _ _ _ _ _ _ _ _ _ _
            have hm4Sc : cfg.M ^ 4 * scoreSum < 2 ^ cfg.W := by
              have h1 := Nat.mul_le_mul_left (cfg.M ^ 4) hScLe
              have h2 : cfg.M ^ 4 * (tp.q * tp.q) ≤
                  2 * cfg.M ^ 4 * (tp.q * tp.q) := by
                rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
              exact lt_of_le_of_lt (le_trans h1 h2) hcorrW
            have h2Sc : 2 * (cfg.M ^ 4 * scoreSum) < 2 ^ cfg.W := by
              have := Nat.mul_le_mul_left (2 * cfg.M ^ 4) hScLe
              rw [← Nat.mul_assoc]
              exact lt_of_le_of_lt this hcorrW
            have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
              (Nat.pow_le_pow_right (by decide) cfg.hW5)
            have hSafe : corrBandE.safe cfg witBits s.mem envT6 :=
              ⟨by simp [isMiniBinOp], trivial,
                ⟨by simp [isMiniBinOp],
                  ⟨by simp [isMiniBinOp],
                    ⟨by simp [isMiniBinOp], h2W,
                      ⟨by simp [isMiniBinOp], hM4Safe, trivial,
                        by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                           rw [hM4Ev, h21]; exact hm4Sc⟩,
                      by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                         rw [hM4Ev, h21]; exact h2Sc⟩,
                    hQ2Safe, trivial⟩,
                  Nat.two_pow_pos _, trivial⟩,
                trivial⟩
            have hmE : corrBandE.memCost ≤ 80 := by decide
            exact ⟨hf1, hSafe, tt_pre_t7 prefV slLoopM scLoopM cfg.maxMem s0.mem.length
              s.mem.length corrBandE.memCost hmE hf1.2.2 hMaxB⟩)
          (fun s s' ⟨ui, l22', l23', hf1⟩ hf' hfr' => by
            rw [miniFrameOk_readEnv_eq hf1.1] at hf'
            let envT6 := ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
              bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
              (if okDensB then 1 else 0) onesCnt scoreSum l22' l23'
            have h19 : envT6 19 = if okDensB then 1 else 0 := rfl
            have h21 : envT6 21 = scoreSum := rfl
            have hT3 := ttLoadT3_ok hm (by omega) hfp hfr0 hf1 rfl (idx := 3) (by decide)
            have hM4Ev : m4E.eval cfg witBits s.mem envT6 = cfg.M ^ 4 := by
              dsimp only [m4E, MiniExpr.eval, miniBinEval]; ring
            have hQ2Ev : q2E.eval cfg witBits s.mem envT6 = tp.q * tp.q := by
              rw [show q2E.eval cfg witBits s.mem envT6 =
                (ttLoadT3 3).eval cfg witBits s.mem envT6 *
                  (ttLoadT3 3).eval cfg witBits s.mem envT6 from rfl, hT3.2]
              rfl
            have hCorrEv : corrOkE.eval cfg witBits s.mem envT6 =
                if decide (tp.q * tp.q ≤ 2 * cfg.M ^ 4 * scoreSum) then 1 else 0 := by
              dsimp only [corrOkE, MiniExpr.eval, miniBinEval]
              simp only [hM4Ev, hQ2Ev, h21, ← Nat.mul_assoc]
              by_cases hlt : 2 * cfg.M ^ 4 * scoreSum < tp.q * tp.q
              · have hle : ¬ (tp.q * tp.q ≤ 2 * cfg.M ^ 4 * scoreSum) := by omega
                simp [hlt, hle]
              · have hle : tp.q * tp.q ≤ 2 * cfg.M ^ 4 * scoreSum := by omega
                simp [hlt, hle]
            have hEv : corrBandE.eval cfg witBits s.mem envT6 = if okFinalB then 1 else 0 := by
              dsimp only [corrBandE, MiniExpr.eval, miniBinEval, okFinalB]
              rw [h19, hCorrEv, t3_band_ite]
            rw [hEv, ttEnv_upd.2.2.2.2.2.2.2.2.2.2.2.1] at hf'
            have hmE : corrBandE.memCost ≤ 80 := by decide
            exact ⟨ui, l22', l23', hf'.1, hf'.2.1, tt_post_t7 hmE hf'.2.2⟩))
    let retE : MiniExpr 24 := .var 19
    have hRet : MiniStateOk lib ret cfg dataBits witBits T7 PostBody 10 :=
      miniStateOk_mono (c' := 10) (fun _ h => h)
        (fun _ ⟨res, hm', hfr', hml', hp'⟩ => ⟨res, hm', hfr', by
          have hmR : retE.memCost ≤ 8 := by decide
          rw [hBodyMemEq]
          exact tt_post_ret hml' hmR, hp'⟩)
        (by dsimp only [MiniExpr.timeCost]; omega)
        (miniStateOk_returnExpr_shrink_pres (OrigMut := Mut0) (Mut := MutCV) (K := 24)
          (envOf := readEnv fp 24) (Δ := dVBase + 295 + slLoopM + scLoopM)
          (PostMem := T3TrialPost cfg dataBits witBits)
          (args := [cfgPtr, t3Ptr, xPtPtr, trialIdx, wOff, reply, memCap, timeCap])
          (fun x hx => Or.inl (Or.inl hx)) hBound
          (fun s ⟨ui, l22', l23', hf1⟩ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hmR : retE.memCost ≤ 8 := by decide
            exact ⟨hf1, trivial, tt_pre_ret prefV slLoopM scLoopM cfg.maxMem s0.mem.length
              s.mem.length retE.memCost hmR hf1.2.2 hMaxB⟩)
          (fun s s' ⟨ui, l22', l23', hf1⟩ _ _ _ => by
            rw [miniFrameOk_readEnv_eq hf1.1]
            have hevR : retE.eval cfg witBits s.mem
                (ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
                  bp.irred bp.m tBase tDataOff aVal cPtr v1Ptr v2Ptr aSqInv tp.q ui
                  (if okFinalB then 1 else 0) onesCnt scoreSum l22' l23') =
                if t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt trialIdx wOff reply
                then 1 else 0 := by
              change (if okFinalB then 1 else 0) = _
              apply t3_ite_bool_congr
              dsimp only [okFinalB, okDensB, okAB, ok0B, slotsAllB, onesCnt, scoreSum,
                g0Val, gaVal, pzVal, aSq, aSqInv, v2Fn, v1Fn, zFn, aVal, coeffs, coeffsFn,
                wfClip, tBase, tDataOff, t3TrialSpec]
            rw [hevR]
            refine ⟨cfgPtr, t3Ptr, xPtPtr, trialIdx, wOff, reply, memCap, timeCap, _,
              rfl, rfl, by split_ifs <;> decide,
              fun bp1 tp1 tbl1 xPt1 hval1 htv1 hm1 htr1 hw1 htb1 => ?_⟩
            obtain ⟨rfl, rfl⟩ := t3Params_eq_of_memOk hmS0 hm1
            apply t3_ite_bool_congr
            exact t3TrialSpec_congr trialIdx wOff reply hval1 hmS0 hm1))
    exact (miniStateOk_mono (c' := slLoopT + scLoopT + 200) (fun _ h => h) (fun _ h => h)
        (by omega)
        (miniStateOk_seq hT0 (miniStateOk_seq hT1 (miniStateOk_seq hT2 (miniStateOk_seq hT3
          (miniStateOk_seq hT4 (miniStateOk_seq hT5 (miniStateOk_seq hT6
            (miniStateOk_seq hT7 hRet)))))))))
      he' hc' hrel' hlen' hpc' ⟨hVecOk, hcVals, hf⟩ hcont'
  intro code hext
  exact hTail hext

private def ttBlk0 (readBEOff : ℕ) : List MiniInstr :=
  seqMini ttSIr (seqMini ttSM (seqMini ttSTBase (seqMini ttSTDOff (ttSAVal readBEOff))))

private def ttBlkC (readFEOff : ℕ) : List MiniInstr :=
  seqMini ttAllocC (seqMini ttInitC (ttLoopC readFEOff))

private def ttBlkT (csOff srOff : ℕ) : List MiniInstr :=
  seqMini ttInitOnes (seqMini ttInitTi (seqMini (ttLoopSlots csOff)
    (seqMini ttInitScore (seqMini ttInitTi (seqMini (ttLoopScore srOff)
      (seqMini ttSetDens (seqMini ttSetCorr ttRet)))))))

private theorem t3TrialBody_eq_grouped_tt
    (readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff : ℕ) :
    t3TrialBody readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff =
    seqMini (ttBlk0 readBEOff) (seqMini (ttBlkC readFEOff)
      (seqMini (ttBlkV readBEOff gfMulOff gfInvOff evalGFPolyOff) (ttBlkT csOff srOff))) := by
  have h1 : t3TrialBody readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff =
      seqMini ttSIr (seqMini ttSM (seqMini ttSTBase (seqMini ttSTDOff
        (seqMini (ttSAVal readBEOff) (seqMini (ttBlkC readFEOff)
          (seqMini (seqMini (ttCallG0 evalGFPolyOff) (seqMini ttSetOk0
            (seqMini (ttCallGa evalGFPolyOff) (seqMini (ttCallPz readBEOff)
              (seqMini ttSetOkA (seqMini (ttCallASq gfMulOff) (seqMini (ttCallInv gfInvOff)
                (ttBlkVVecs readBEOff gfMulOff))))))))
            (ttBlkT csOff srOff))))))) := by
    dsimp only [t3TrialBody, ttBlkC, ttBlkVVecs, ttBlkT]
    exact t3TrialBody_eq_grouped ttSIr ttSM ttSTBase ttSTDOff (ttSAVal readBEOff)
      ttAllocC ttInitC (ttLoopC readFEOff) (ttCallG0 evalGFPolyOff) ttSetOk0
      (ttCallGa evalGFPolyOff) (ttCallPz readBEOff) ttSetOkA (ttCallASq gfMulOff)
      (ttCallInv gfInvOff) ttAllocV1 ttAllocV2 ttInitIdx (ttLoopV readBEOff gfMulOff)
      ttInitOnes ttInitTi (ttLoopSlots csOff) ttInitScore (ttLoopScore srOff)
      ttSetDens ttSetCorr ttRet
  rw [h1]
  dsimp only [ttBlk0, ttBlkV, ttBlkVPoly]
  simp only [ct3_seqMini_assoc]

private theorem t3Trial_seq_body_ok {lib : List MiniInstr}
    {readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff : ℕ}
    (c : T3TrialCtx) (hc : T3TrialHyps c)
    (hReadBE : MiniSubSpec readBEDataSliceCode lib readBEOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ c.cfg.W ∧ base + limit ≤ c.cfg.M ∧
        off + len < 2 ^ c.cfg.W ∧ base + off + len < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then c.dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    (hReadFE : MiniSubSpec readFEWitCode lib readFEOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ c.cfg.W ∧ off + m < 2 ^ c.cfg.W)
      (fun _ args _ res => ∃ m off, args = [m, off] ∧
        res = [readFieldElem m (fun i => if i < c.cfg.wLen then c.witBits i else false) off])
      (fun args => 5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100))
      (fun args => 2 + 6 * 2 + (28 + (args.getD 0 0 + 1) * 65)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      c.cfg c.dataBits c.witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < c.cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hGfInv : MiniSubSpec (gfInvCode fieldOffs.offGfPowLoop) lib gfInvOff c.cfg c.dataBits c.witBits
      (fun _ args => ∃ irred m a, args = [irred, m, a] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < c.cfg.W)
      (fun _ args _ res => ∃ irred m a, args = [irred, m, a] ∧ res = [gfInv irred m a])
      (fun args => 4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0))
      (fun args => 2 + 6 * 3 + gfInvTime (args.getD 1 0)))
    (hPoly : MiniSubSpec (evalGFPolyMemCode fieldOffs.offGfMul) lib evalGFPolyOff
      c.cfg c.dataBits c.witBits
      (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < c.cfg.W ∧
        len < 2 ^ c.cfg.W ∧ ptr + len < 2 ^ c.cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ c.cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m))
      (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ c.cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0)))
    (hCs : MiniSubSpec (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
      lib csOff c.cfg c.dataBits c.witBits (T3CheckSlotPre c.cfg)
      (T3CheckSlotPost c.cfg c.dataBits c.witBits)
      (fun args => args.getD 8 0) (fun args => args.getD 9 0))
    (hSr : MiniSubSpec (t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)
      lib srOff c.cfg c.dataBits c.witBits (T3ScoreRowPre c.cfg)
      (T3ScoreRowPost c.cfg c.witBits)
      (fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
      (fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))) :
    MiniStateOk lib
      (t3TrialBody readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff)
      c.cfg c.dataBits c.witBits (ttP0 c) (ttPostBody c)
      (ttBodyTime c.tp.b c.tp.degBound c.bp.m c.tp.q c.tp.csTimeCap) := by
  have hPrefix : MiniStateOk lib (ttBlk0 readBEOff) c.cfg c.dataBits c.witBits
      (ttP0 c) (ttP5 c) (ttBeT c + 125) :=
    t3Trial_prefix_ok c hc hReadBE
  have hAfterC : MiniStateOk lib (ttBlkC readFEOff) c.cfg c.dataBits c.witBits
      (ttP5 c) (fun s => ∃ cPtr, ttAfterC c cPtr s) (ttCLoopT c + 30) :=
    t3Trial_afterC_ok c hc hReadFE
  have hAfterV : MiniStateOk lib (ttBlkV readBEOff gfMulOff gfInvOff evalGFPolyOff)
      c.cfg c.dataBits c.witBits
      (fun s => ∃ cPtr, ttAfterC c cPtr s) (fun s => ∃ cPtr, ttAfterV c cPtr s)
      ((2 * ttEvT c + ttBeT c + ttGmT c + ttGiT c + 220) + (ttVLoopT c + 42)) :=
    t3Trial_afterV_ok c hc hReadBE hGfMul hGfInv hPoly
  have hTail : MiniStateOk lib (ttBlkT csOff srOff) c.cfg c.dataBits c.witBits
      (fun s => ∃ cPtr, ttAfterV c cPtr s) (ttPostBody c)
      (ttSlLoopT c + ttScLoopT c + 200) :=
    t3Trial_tail_ok c hc hCs hSr
  have hSeqAll : MiniStateOk lib
      (seqMini (ttBlk0 readBEOff) (seqMini (ttBlkC readFEOff)
        (seqMini (ttBlkV readBEOff gfMulOff gfInvOff evalGFPolyOff) (ttBlkT csOff srOff))))
      c.cfg c.dataBits c.witBits (ttP0 c) (ttPostBody c)
      ((ttBeT c + 125) + ((ttCLoopT c + 30) +
        (((2 * ttEvT c + ttBeT c + ttGmT c + ttGiT c + 220) + (ttVLoopT c + 42)) +
          (ttSlLoopT c + ttScLoopT c + 200)))) :=
    miniStateOk_seq hPrefix (miniStateOk_seq hAfterC (miniStateOk_seq hAfterV hTail))
  rw [t3TrialBody_eq_grouped_tt]
  intro _ hext
  exact miniStateOk_mono (P' := ttP0 c) (Q' := ttPostBody c)
    (c' := ttBodyTime c.tp.b c.tp.degBound c.bp.m c.tp.q c.tp.csTimeCap)
    (fun _ h => h) (fun _ h => h)
    (by
      dsimp only [ttBodyTime, ttBeT, ttCLoopT, ttEvT, ttGmT, ttGiT, ttVLoopT, ttSlLoopT,
        ttScLoopT]
      omega)
    hSeqAll hext

private theorem t3Trial_body_ok {lib : List MiniInstr}
    {readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hReadBE : MiniSubSpec readBEDataSliceCode lib readBEOff cfg dataBits witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    (hReadFE : MiniSubSpec readFEWitCode lib readFEOff cfg dataBits witBits
      (fun _ args => ∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ cfg.W ∧ off + m < 2 ^ cfg.W)
      (fun _ args _ res => ∃ m off, args = [m, off] ∧
        res = [readFieldElem m (fun i => if i < cfg.wLen then witBits i else false) off])
      (fun args => 5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100))
      (fun args => 2 + 6 * 2 + (28 + (args.getD 0 0 + 1) * 65)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hGfInv : MiniSubSpec (gfInvCode fieldOffs.offGfPowLoop) lib gfInvOff cfg dataBits witBits
      (fun _ args => ∃ irred m a, args = [irred, m, a] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a, args = [irred, m, a] ∧ res = [gfInv irred m a])
      (fun args => 4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0))
      (fun args => 2 + 6 * 3 + gfInvTime (args.getD 1 0)))
    (hPoly : MiniSubSpec (evalGFPolyMemCode fieldOffs.offGfMul) lib evalGFPolyOff
      cfg dataBits witBits
      (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
        len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m))
      (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0)))
    (hCs : MiniSubSpec (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
      lib csOff cfg dataBits witBits (T3CheckSlotPre cfg) (T3CheckSlotPost cfg dataBits witBits)
      (fun args => args.getD 8 0) (fun args => args.getD 9 0))
    (hSr : MiniSubSpec (t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)
      lib srOff cfg dataBits witBits (T3ScoreRowPre cfg) (T3ScoreRowPost cfg witBits)
      (fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
      (fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0)))
    (Mut0 : ℕ → Prop) (a0 vs0 cs0 : List ℕ) (fp : ℕ) (orig s0 : MiniState)
    (_hlen : a0.length = 8) (hfp : cfg.minAddr ≤ fp) (horigFp : orig.mem.length + 2 = fp)
    (hfps0 : fp + 24 ≤ s0.mem.length)
    (hBound : ∀ a, Mut0 a → cfg.minAddr ≤ a ∧ a < fp)
    (hfr0 : MemFrame cfg.M (fun _ => False) orig s0) (hpre : T3TrialPre cfg orig.mem a0) :
    MiniStateOk lib
      (t3TrialBody readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff)
      cfg dataBits witBits
      (fun s => FrameInv cfg Mut0 dataBits witBits fp 24 s0
          (fun j : Fin 24 => a0.getD j.1 0) vs0 cs0 0 s ∧
        s.mem.length + (a0.getD 6 0 - (24 + 4 + 14 * 8)) ≤ cfg.maxMem)
      (fun s' => ∃ res,
        MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs0) cs0 ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + (a0.getD 6 0 - (24 + 4 + 14 * 8)) ∧
        T3TrialPost cfg dataBits witBits orig.mem a0 s'.mem res)
      (a0.getD 7 0 - (2 + 6 * 8)) := by
  intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
  rcases hpre with ⟨cfgPtr, t3Ptr, xPtPtr, trialIdx, wOff, reply, memCap, timeCap,
    bp, tp, storedTbl, xPt, rfl, hbp, htv, hcv, hm, htr, hwW, hrepW, hmC, htC, htb⟩
  have henv0 : (fun j : Fin 24 =>
      ([cfgPtr, t3Ptr, xPtPtr, trialIdx, wOff, reply, memCap, timeCap] : List ℕ).getD
        j.1 0) =
      ttEnv cfgPtr t3Ptr xPtPtr trialIdx wOff reply memCap timeCap
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [henv0] at hf0
  dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, ttMem, ttTime] at hmC htC hmm0 hcont ⊢
  have hbdM : ttBodyMem tp.b tp.degBound bp.m tp.q tp.csMemCap ≤ memCap - (24 + 4 + 14 * 8) :=
    by omega
  have hbdT : ttBodyTime tp.b tp.degBound bp.m tp.q tp.csTimeCap ≤ timeCap - (2 + 6 * 8) := by
    omega
  have hMax : s0.mem.length + ttBodyMem tp.b tp.degBound bp.m tp.q tp.csMemCap ≤ cfg.maxMem := by
    have := hf0.2.1.1; omega
  let ctx : T3TrialCtx :=
    { cfg := cfg, dataBits := dataBits, witBits := witBits, Mut0 := Mut0,
      vs0 := vs0, cs0 := cs0, fp := fp, orig := orig, s0 := s0,
      cfgPtr := cfgPtr, t3Ptr := t3Ptr, xPtPtr := xPtPtr, trialIdx := trialIdx,
      wOff := wOff, reply := reply, memCap := memCap, timeCap := timeCap,
      bp := bp, tp := tp, storedTbl := storedTbl, xPt := xPt }
  have hctx : T3TrialHyps ctx :=
    { hbp := hbp, htv := htv, hcv := hcv, hm := hm, htr := htr,
      hwW := hwW, htb := htb, hfp := hfp, horigFp := horigFp, hfps0 := hfps0,
      hBound := hBound, hfr0 := hfr0, hMax := hMax }
  have hSeq : MiniStateOk lib
      (t3TrialBody readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff)
      cfg dataBits witBits (ttP0 ctx) (ttPostBody ctx)
      (ttBodyTime tp.b tp.degBound bp.m tp.q tp.csTimeCap) :=
    t3Trial_seq_body_ok ctx hctx hReadBE hReadFE hGfMul hGfInv hPoly hCs hSr
  refine miniStateOk_mono (P' := ttP0 ctx) (Q' := ttPostBody ctx)
      (fun _ h => h) (fun _ h => h) hbdT hSeq hext hc hrel hlenC hpc hf0
      fun ms' hpc' ⟨res, hm', hfr', hml', hp'⟩ => by
        dsimp only [ctx] at hml'
        exact hcont ms' hpc'
          ⟨res, hm', hfr', le_trans hml' (by omega), t3TrialPost_frame hfr0 hp'⟩

theorem t3Trial_execOk {lib : List MiniInstr}
    {readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hReadBE : MiniSubSpec readBEDataSliceCode lib readBEOff cfg dataBits witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    (hReadFE : MiniSubSpec readFEWitCode lib readFEOff cfg dataBits witBits
      (fun _ args => ∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ cfg.W ∧ off + m < 2 ^ cfg.W)
      (fun _ args _ res => ∃ m off, args = [m, off] ∧
        res = [readFieldElem m (fun i => if i < cfg.wLen then witBits i else false) off])
      (fun args => 5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100))
      (fun args => 2 + 6 * 2 + (28 + (args.getD 0 0 + 1) * 65)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hGfInv : MiniSubSpec (gfInvCode fieldOffs.offGfPowLoop) lib gfInvOff cfg dataBits witBits
      (fun _ args => ∃ irred m a, args = [irred, m, a] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a, args = [irred, m, a] ∧ res = [gfInv irred m a])
      (fun args => 4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0))
      (fun args => 2 + 6 * 3 + gfInvTime (args.getD 1 0)))
    (hPoly : MiniSubSpec (evalGFPolyMemCode fieldOffs.offGfMul) lib evalGFPolyOff
      cfg dataBits witBits
      (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
        len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m))
      (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0)))
    (hCs : MiniSubSpec (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
      lib csOff cfg dataBits witBits (T3CheckSlotPre cfg) (T3CheckSlotPost cfg dataBits witBits)
      (fun args => args.getD 8 0) (fun args => args.getD 9 0))
    (hSr : MiniSubSpec (t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)
      lib srOff cfg dataBits witBits (T3ScoreRowPre cfg) (T3ScoreRowPost cfg witBits)
      (fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
      (fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib
        (t3TrialCode readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff)
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          T3TrialPre cfg s.mem args ∧ s.mem.length + args.getD 6 0 + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + args.getD 6 0 ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          T3TrialPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => args.getD 7 0) := by
  let bodyMem : List ℕ → ℕ := fun a => a.getD 6 0 - (24 + 4 + 14 * 8)
  let bodyTime : List ℕ → ℕ := fun a => a.getD 7 0 - (2 + 6 * 8)
  have hBase : ∀ (Mut1 : ℕ → Prop) (args1 vs1 : List ℕ) (r1 : ℕ) (cs1 : List ℕ),
      MiniExecBlockOk lib
        (seqMini (allocFrameProg 8 24)
          (t3TrialBody readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff))
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut1 dataBits witBits s (args1 ++ vs1) (r1 :: cs1) ∧
          T3TrialPre cfg s.mem args1 ∧
          s.mem.length + (24 + 4 + 14 * 8 + bodyMem args1) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut1 dataBits witBits s' (res ++ vs1) (r1 :: cs1) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (24 + 4 + 14 * 8 + bodyMem args1) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          T3TrialPost cfg dataBits witBits s.mem args1 s'.mem res)
        (fun _ => 2 + 6 * 8 + bodyTime args1) :=
    miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 8) (K := 24)
    bodyMem bodyTime
    (body := t3TrialBody readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := T3TrialPre cfg) (PostMem := T3TrialPost cfg dataBits witBits)
    (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (t3Trial_body_ok hReadBE hReadFE hGfMul hGfInv hPoly hCs hSr)
  intro Mut args vs r cs
  dsimp only [t3TrialCode]
  intro code hext off ms b rem hc hrel hlen hpc ⟨hm, hp, hbm⟩ hcont
  rcases hp with ⟨c, t3, xP, t, wO, rep, mC, tC, bp, tp, tbl, xPt,
    rfl, hv, htv, hcv, hm0, ht, hw, hr, hmC, htC, htb⟩
  dsimp only [ttMem, ttTime, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, bodyMem, bodyTime] at hmC htC hbm hcont ⊢
  have hPre1 : MiniMachineOk cfg Mut dataBits witBits ms
      ([c, t3, xP, t, wO, rep, mC, tC] ++ vs) (r :: cs) ∧
      T3TrialPre cfg ms.mem [c, t3, xP, t, wO, rep, mC, tC] ∧
      ms.mem.length + (24 + 4 + 14 * 8 + (mC - (24 + 4 + 14 * 8))) + 4 ≤ cfg.maxMem :=
    ⟨hm, ⟨c, t3, xP, t, wO, rep, mC, tC, bp, tp, tbl, xPt,
      rfl, hv, htv, hcv, hm0, ht, hw, hr, hmC, htC, htb⟩, by omega⟩
  exact miniHaltsWith_mono (by omega : (2 + 6 * 8 + (tC - (2 + 6 * 8))) + rem ≤ tC + rem)
    (hBase Mut [c, t3, xP, t, wO, rep, mC, tC] vs r cs
      hext hc hrel hlen hpc hPre1
      fun ms' hpc' ⟨res, hm', hfr', hml', hmm', hp'⟩ => by
        dsimp only [bodyMem, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some] at hml'
        exact hcont ms' hpc' ⟨res, hm', hfr', by omega, hmm', hp'⟩)

theorem t3Trial_spec {lib : List MiniInstr}
    {readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hReadBE : MiniSubSpec readBEDataSliceCode lib readBEOff cfg dataBits witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len
          (fun i => if i < limit then dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    (hReadFE : MiniSubSpec readFEWitCode lib readFEOff cfg dataBits witBits
      (fun _ args => ∃ m off, args = [m, off] ∧ 2 ^ m < 2 ^ cfg.W ∧ off + m < 2 ^ cfg.W)
      (fun _ args _ res => ∃ m off, args = [m, off] ∧
        res = [readFieldElem m (fun i => if i < cfg.wLen then witBits i else false) off])
      (fun args => 5 + 4 + 14 * 2 + (args.getD 0 0 * 120 + 100))
      (fun args => 2 + 6 * 2 + (28 + (args.getD 0 0 + 1) * 65)))
    (hGfMul : MiniSubSpec (gfMulCode coreOffs.offF2PolyMul coreOffs.offF2PolyMod) lib gfMulOff
      cfg dataBits witBits
      (fun _ args => ∃ irred m a b, args = [irred, m, a, b] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ b < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a b, args = [irred, m, a, b] ∧ res = [gfMul irred m a b])
      (fun args => 5 + 4 + 14 * 4 + (args.getD 1 0 * 370 + 360))
      (fun args => 2 + 6 * 4 + (args.getD 1 0 * 198 + 262)))
    (hGfInv : MiniSubSpec (gfInvCode fieldOffs.offGfPowLoop) lib gfInvOff cfg dataBits witBits
      (fun _ args => ∃ irred m a, args = [irred, m, a] ∧ 2 ^ m ≤ irred ∧
        irred < 2 ^ (m + 1) ∧ a < 2 ^ m ∧ 2 * m + 1 < cfg.W)
      (fun _ args _ res => ∃ irred m a, args = [irred, m, a] ∧ res = [gfInv irred m a])
      (fun args => 4 + 4 + 14 * 3 + gfInvMem (args.getD 1 0))
      (fun args => 2 + 6 * 3 + gfInvTime (args.getD 1 0)))
    (hPoly : MiniSubSpec (evalGFPolyMemCode fieldOffs.offGfMul) lib evalGFPolyOff
      cfg dataBits witBits
      (fun m0 args => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        2 ^ m ≤ irred ∧ irred < 2 ^ (m + 1) ∧ t < 2 ^ m ∧ 2 * m + 1 < cfg.W ∧
        len < 2 ^ cfg.W ∧ ptr + len < 2 ^ cfg.W ∧
        (∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m))
      (fun m0 args _ res => ∃ irred m ptr len t, args = [irred, m, ptr, len, t] ∧
        res.length = 1 ∧
        ((∀ j, j < len → ptr + j < m0.length ∧ ptr + j ≠ cfg.M ∧ m0.getD (ptr + j) 0 < 2 ^ m) →
          res = [evalGFPoly irred m ((List.range len).map fun j => m0.getD (ptr + j) 0) t]))
      (fun args => 7 + 4 + 14 * 5 + evalGFPolyMem (args.getD 1 0) (args.getD 3 0))
      (fun args => 2 + 6 * 5 + evalGFPolyTime (args.getD 1 0) (args.getD 3 0)))
    (hCs : MiniSubSpec (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
      lib csOff cfg dataBits witBits (T3CheckSlotPre cfg) (T3CheckSlotPost cfg dataBits witBits)
      (fun args => args.getD 8 0) (fun args => args.getD 9 0))
    (hSr : MiniSubSpec (t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)
      lib srOff cfg dataBits witBits (T3ScoreRowPre cfg) (T3ScoreRowPost cfg witBits)
      (fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
      (fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0)))
    (entryOff : ℕ)
    (hLen : entryOff + (t3TrialCode readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff
        csOff srOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (t3TrialCode readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff
        csOff srOff ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniSubSpec (t3TrialCode readBEOff readFEOff gfMulOff gfInvOff evalGFPolyOff csOff srOff)
      lib entryOff cfg dataBits witBits
      (T3TrialPre cfg) (T3TrialPost cfg dataBits witBits)
      (fun args => args.getD 6 0) (fun args => args.getD 7 0) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel
    (t3Trial_execOk hReadBE hReadFE hGfMul hGfInv hPoly hCs hSr)

end T3Trial

/-! ### Subroutine 4: `checkT3Majority` -/

section T3Majority

def tmLoadT3 (slotIdx : ℕ) : MiniExpr 10 :=
  .load (.bin .add (.var 1) (.const slotIdx))

def checkT3MajorityBody (ttOff : ℕ) : List MiniInstr :=
  let initPass := seqMini ((MiniExpr.const 0 : MiniExpr 10).compile 0) (setLocalProg 0 7)
  let initT := seqMini ((MiniExpr.const 0 : MiniExpr 10).compile 0) (setLocalProg 0 8)
  let condM : MiniExpr 10 := .bin .lt (.var 8) (tmLoadT3 2)
  let witCond : MiniExpr 10 := .witBit (.bin .add (.var 3) (.var 8))
  let callTrial := seqMini
    (compileArgs 0 [.var 0, .var 1, .var 2, .var 8, .var 3, .var 4, tmLoadT3 11, tmLoadT3 12])
    (seqMini [⟨.call, ttOff⟩] (setLocalProg 0 9))
  let addPass := seqMini ((MiniExpr.bin .add (.var 7) (.var 9) : MiniExpr 10).compile 0)
    (setLocalProg 0 7)
  let doIf := seqMini (witCond.compile 0) (ifJzMini [] (seqMini callTrial addPass))
  let incT := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 10).compile 0)
    (setLocalProg 0 8)
  let loop := whileMini (condM.compile 0) (seqMini doIf incT)
  let retE : MiniExpr 10 := .bin .lt (tmLoadT3 2) (.bin .mul (.const 2) (.var 7))
  let ret := seqMini (retE.compile 0) freeFrameProg
  seqMini initPass (seqMini initT (seqMini loop ret))

def checkT3MajorityCode (ttOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 10) (checkT3MajorityBody ttOff)

def tmStepMem (ttMemCap : ℕ) : ℕ :=
  ttMemCap + 260

def tmStepTime (ttTimeCap : ℕ) : ℕ :=
  ttTimeCap + 200

def tmBodyMem (T ttMemCap : ℕ) : ℕ :=
  (T + 1) * tmStepMem ttMemCap + 200

def tmMem (T ttMemCap : ℕ) : ℕ :=
  10 + 4 + 14 * 7 + tmBodyMem T ttMemCap

def tmBodyTime (T ttTimeCap : ℕ) : ℕ :=
  (T + 1) * (tmStepTime ttTimeCap + 20) + 150

def tmTime (T ttTimeCap : ℕ) : ℕ :=
  2 + 6 * 7 + tmBodyTime T ttTimeCap

private theorem tm_if_enter_post {l1 l2 s0 base mc : ℕ} (hmc : mc ≤ 20)
    (h12 : l2 ≤ l1 + mc) (h1 : l1 ≤ s0 + (base + 24)) :
    l2 ≤ s0 + (base + 44) := by omega

private theorem tm_if_then_post {l1 l2 s0 base cap mc : ℕ} (hmc : mc ≤ 20)
    (h12 : l2 ≤ l1 + mc) (h1 : l1 ≤ s0 + (base + 24)) :
    l2 ≤ s0 + (base + cap + 220) := by omega

private theorem tm_init_bd (T cap maxM s0 l Δ mc : ℕ)
    (hmc : mc ≤ 2) (hl : l ≤ s0 + Δ) (hΔ : Δ ≤ 15)
    (hmax : s0 + tmBodyMem T cap ≤ maxM) :
    l + mc + 14 ≤ maxM := by
  dsimp only [tmBodyMem] at hmax
  exact (fun t1 (h : s0 + (t1 + 200) ≤ maxM) => by omega) ((T + 1) * tmStepMem cap) hmax

private theorem tm_call_bd (t T cap maxM s0 l Δ mc : ℕ)
    (ht : t < T) (hmc : mc ≤ 80) (hl : l ≤ s0 + Δ)
    (hd : Δ ≤ 30 + t * tmStepMem cap + 44)
    (hmax : s0 + tmBodyMem T cap ≤ maxM) :
    l + mc + cap + 20 ≤ maxM := by
  have h1 : (t + 1) * tmStepMem cap ≤ T * tmStepMem cap := Nat.mul_le_mul_right _ ht
  have h2 : T * tmStepMem cap ≤ (T + 1) * tmStepMem cap := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hts : 44 + mc + cap + 20 ≤ tmStepMem cap := by dsimp only [tmStepMem]; omega
  dsimp only [tmBodyMem] at hmax
  rw [Nat.succ_mul] at h1
  exact (fun ts tt Tt T1t (ha : tt + ts ≤ Tt) (hb : Tt ≤ T1t) (hc : Δ ≤ 30 + tt + 44)
      (hm : s0 + (T1t + 200) ≤ maxM) => by omega)
    (tmStepMem cap) (t * tmStepMem cap) (T * tmStepMem cap) ((T + 1) * tmStepMem cap)
    h1 h2 hd hmax

private theorem tm_add_bd (t T cap maxM s0 l Δ mc : ℕ)
    (ht : t < T) (hmc : mc ≤ 20) (hl : l ≤ s0 + Δ)
    (hd : Δ ≤ 30 + t * tmStepMem cap + cap + 180)
    (hmax : s0 + tmBodyMem T cap ≤ maxM) :
    l + mc + 14 ≤ maxM := by
  have h1 : (t + 1) * tmStepMem cap ≤ T * tmStepMem cap := Nat.mul_le_mul_right _ ht
  have h2 : T * tmStepMem cap ≤ (T + 1) * tmStepMem cap := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hts : cap + 180 + mc + 14 ≤ tmStepMem cap + 20 := by dsimp only [tmStepMem]; omega
  dsimp only [tmBodyMem] at hmax
  rw [Nat.succ_mul] at h1
  exact (fun ts tt Tt T1t (ha : tt + ts ≤ Tt) (hb : Tt ≤ T1t) (hc : Δ ≤ 30 + tt + cap + 180)
      (hm : s0 + (T1t + 200) ≤ maxM) => by omega)
    (tmStepMem cap) (t * tmStepMem cap) (T * tmStepMem cap) ((T + 1) * tmStepMem cap)
    h1 h2 hd hmax

private theorem tm_if_bd (t T cap maxM s0 l Δ mc : ℕ)
    (ht : t < T) (hmc : mc ≤ 20) (hl : l ≤ s0 + Δ)
    (hd : Δ ≤ 30 + t * tmStepMem cap + 24)
    (hmax : s0 + tmBodyMem T cap ≤ maxM) :
    l + mc + 12 ≤ maxM := by
  have h1 : (t + 1) * tmStepMem cap ≤ T * tmStepMem cap := Nat.mul_le_mul_right _ ht
  have h2 : T * tmStepMem cap ≤ (T + 1) * tmStepMem cap := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hts : 24 + mc + 12 ≤ tmStepMem cap := by dsimp only [tmStepMem]; omega
  dsimp only [tmBodyMem] at hmax
  rw [Nat.succ_mul] at h1
  exact (fun ts tt Tt T1t (ha : tt + ts ≤ Tt) (hb : Tt ≤ T1t) (hc : Δ ≤ 30 + tt + 24)
      (hm : s0 + (T1t + 200) ≤ maxM) => by omega)
    (tmStepMem cap) (t * tmStepMem cap) (T * tmStepMem cap) ((T + 1) * tmStepMem cap)
    h1 h2 hd hmax

private theorem tm_if_end_bd (t T cap maxM s0 l Δ : ℕ)
    (ht : t < T) (hl : l ≤ s0 + Δ)
    (hd : Δ ≤ 30 + t * tmStepMem cap + cap + 220)
    (hmax : s0 + tmBodyMem T cap ≤ maxM) :
    l + 4 ≤ maxM := by
  have h1 : (t + 1) * tmStepMem cap ≤ T * tmStepMem cap := Nat.mul_le_mul_right _ ht
  have h2 : T * tmStepMem cap ≤ (T + 1) * tmStepMem cap := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hts : cap + 220 ≤ tmStepMem cap := by dsimp only [tmStepMem]; omega
  dsimp only [tmBodyMem] at hmax
  rw [Nat.succ_mul] at h1
  exact (fun ts tt Tt T1t (ha : tt + ts ≤ Tt) (hb : Tt ≤ T1t) (hc : Δ ≤ 30 + tt + cap + 220)
      (hm : s0 + (T1t + 200) ≤ maxM) => by omega)
    (tmStepMem cap) (t * tmStepMem cap) (T * tmStepMem cap) ((T + 1) * tmStepMem cap)
    h1 h2 hd hmax

private theorem tm_inc_bd (t T cap maxM s0 l Δ mc : ℕ)
    (ht : t < T) (hmc : mc ≤ 12) (hl : l ≤ s0 + Δ)
    (hd : Δ ≤ 30 + t * tmStepMem cap + cap + 220)
    (hmax : s0 + tmBodyMem T cap ≤ maxM) :
    l + mc + 14 ≤ maxM := by
  have h1 : (t + 1) * tmStepMem cap ≤ T * tmStepMem cap := Nat.mul_le_mul_right _ ht
  have h2 : T * tmStepMem cap ≤ (T + 1) * tmStepMem cap := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hts : cap + 220 + mc + 14 ≤ tmStepMem cap := by dsimp only [tmStepMem]; omega
  dsimp only [tmBodyMem] at hmax
  rw [Nat.succ_mul] at h1
  exact (fun ts tt Tt T1t (ha : tt + ts ≤ Tt) (hb : Tt ≤ T1t) (hc : Δ ≤ 30 + tt + cap + 220)
      (hm : s0 + (T1t + 200) ≤ maxM) => by omega)
    (tmStepMem cap) (t * tmStepMem cap) (T * tmStepMem cap) ((T + 1) * tmStepMem cap)
    h1 h2 hd hmax

private theorem tm_while_bd (t T cap maxM s0 l Δ mc : ℕ)
    (ht : t ≤ T) (hmc : mc ≤ 24) (hl : l ≤ s0 + Δ)
    (hd : Δ ≤ 30 + t * tmStepMem cap)
    (hmax : s0 + tmBodyMem T cap ≤ maxM) :
    l + mc + 12 ≤ maxM := by
  have h1 : t * tmStepMem cap ≤ T * tmStepMem cap := Nat.mul_le_mul_right _ ht
  dsimp only [tmBodyMem] at hmax
  rw [Nat.succ_mul] at hmax
  have hts : 30 + mc + 12 ≤ tmStepMem cap + 200 := by dsimp only [tmStepMem]; omega
  exact (fun ts tt Tt (ha : tt ≤ Tt) (hc : Δ ≤ 30 + tt)
      (hm : s0 + (Tt + ts + 200) ≤ maxM) => by omega)
    (tmStepMem cap) (t * tmStepMem cap) (T * tmStepMem cap) h1 hd hmax

private theorem tm_ret_bd (T cap maxM s0 l Δ mc : ℕ)
    (hmc : mc ≤ 30) (hl : l ≤ s0 + Δ)
    (hd : Δ ≤ 30 + (T + 1) * tmStepMem cap)
    (hmax : s0 + tmBodyMem T cap ≤ maxM) :
    l + mc + 12 ≤ maxM := by
  dsimp only [tmBodyMem] at hmax
  exact (fun t1 (hc : Δ ≤ 30 + t1) (hm : s0 + (t1 + 200) ≤ maxM) => by omega)
    ((T + 1) * tmStepMem cap) hd hmax

private theorem tm_ret_post (T cap s0 l Δ mc : ℕ)
    (hmc : mc ≤ 30) (hl : l ≤ s0 + Δ + mc + 4)
    (hd : Δ ≤ 30 + (T + 1) * tmStepMem cap) :
    l ≤ s0 + tmBodyMem T cap := by
  dsimp only [tmBodyMem]
  exact (fun t1 (hc : Δ ≤ 30 + t1) => by omega) ((T + 1) * tmStepMem cap) hd

private theorem tm_call_post_lin {l s0 prod aM cap : ℕ} (ham : aM ≤ 80)
    (hs : l ≤ s0 + (30 + prod + 44 + aM + cap + 12)) :
    l ≤ s0 + (30 + prod + cap + 180) := by
  omega

private theorem tm_while_zero_post {l s0 l0 T cap mc : ℕ}
    (hmc : mc ≤ 24) (h1 : l ≤ l0 + mc)
    (h2 : l0 ≤ s0 + (30 + T * tmStepMem cap)) :
    l ≤ s0 + (30 + (T + 1) * tmStepMem cap) := by
  have hts : mc ≤ tmStepMem cap := by dsimp only [tmStepMem]; omega
  rw [Nat.succ_mul]
  exact (fun ts Tt (hb : l0 ≤ s0 + (30 + Tt)) (hc : mc ≤ ts) => by omega)
    (tmStepMem cap) (T * tmStepMem cap) h2 hts

private theorem tm_while_nz_post {l s0 l0 t cap mc : ℕ}
    (hmc : mc ≤ 24) (h1 : l ≤ l0 + mc)
    (h2 : l0 ≤ s0 + (30 + t * tmStepMem cap)) :
    l ≤ s0 + (30 + t * tmStepMem cap + 24) :=
  (fun tt (hb : l0 ≤ s0 + (30 + tt)) => by omega) (t * tmStepMem cap) h2

def tmEnv (c t3 xP wO rep mC tC passCnt tIdx trialRes : ℕ) : Fin 10 → ℕ
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => t3
  | ⟨2, _⟩ => xP
  | ⟨3, _⟩ => wO
  | ⟨4, _⟩ => rep
  | ⟨5, _⟩ => mC
  | ⟨6, _⟩ => tC
  | ⟨7, _⟩ => passCnt
  | ⟨8, _⟩ => tIdx
  | ⟨9, _⟩ => trialRes
  | _ => 0

private theorem tmEnv_upd {c t3 xP wO rep mC tC passCnt tIdx trialRes v : ℕ} :
    (Function.update (tmEnv c t3 xP wO rep mC tC passCnt tIdx trialRes) (7 : Fin 10) v =
      tmEnv c t3 xP wO rep mC tC v tIdx trialRes) ∧
    (Function.update (tmEnv c t3 xP wO rep mC tC passCnt tIdx trialRes) (8 : Fin 10) v =
      tmEnv c t3 xP wO rep mC tC passCnt v trialRes) ∧
    (Function.update (tmEnv c t3 xP wO rep mC tC passCnt tIdx trialRes) (9 : Fin 10) v =
      tmEnv c t3 xP wO rep mC tC passCnt tIdx v) := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)

def t3PassCountPref (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (bp : BStarParams)
    (tp : T3Params) (storedTbl : Array (Array Bool)) (xPt : ℕ → ℕ)
    (wOff reply len : ℕ) : ℕ :=
  (List.range len).foldl (fun cnt t =>
    if wOff + t < cfg.wLen ∧ witBits (wOff + t) then
      if t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt t wOff reply then cnt + 1 else cnt
    else cnt) 0

private theorem t3PassCountPref_succ (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) (tp : T3Params) (storedTbl : Array (Array Bool)) (xPt : ℕ → ℕ)
    (wOff reply len : ℕ) :
    t3PassCountPref cfg dataBits witBits bp tp storedTbl xPt wOff reply (len + 1) =
      if wOff + len < cfg.wLen ∧ witBits (wOff + len) then
        if t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt len wOff reply then
          t3PassCountPref cfg dataBits witBits bp tp storedTbl xPt wOff reply len + 1
        else t3PassCountPref cfg dataBits witBits bp tp storedTbl xPt wOff reply len
      else t3PassCountPref cfg dataBits witBits bp tp storedTbl xPt wOff reply len := by
  simp only [t3PassCountPref, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem t3PassCountPref_le (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) (tp : T3Params) (storedTbl : Array (Array Bool)) (xPt : ℕ → ℕ)
    (wOff reply len : ℕ) :
    t3PassCountPref cfg dataBits witBits bp tp storedTbl xPt wOff reply len ≤ len := by
  induction len with
  | zero => simp [t3PassCountPref]
  | succ k ih => rw [t3PassCountPref_succ]; split_ifs <;> omega

private theorem t3PassCountPref_congr {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 : List ℕ} {cfgPtr t3Ptr xPtPtr : ℕ}
    {bp : BStarParams} {tp : T3Params} {tbl1 tbl2 : Array (Array Bool)}
    {xPt1 xPt2 : ℕ → ℕ} (wOff reply len : ℕ)
    (hbp : bp.Valid cfg)
    (hm1 : T3MemOk cfg m0 cfgPtr t3Ptr xPtPtr bp tp tbl1 xPt1)
    (hm2 : T3MemOk cfg m0 cfgPtr t3Ptr xPtPtr bp tp tbl2 xPt2) :
    t3PassCountPref cfg dataBits witBits bp tp tbl1 xPt1 wOff reply len =
      t3PassCountPref cfg dataBits witBits bp tp tbl2 xPt2 wOff reply len := by
  dsimp only [t3PassCountPref]
  rw [t3_list_range_foldl_eq_finRange, t3_list_range_foldl_eq_finRange]
  refine congrArg (fun f => (List.finRange len).foldl f 0) (funext fun cnt => funext fun t => ?_)
  simp only [t3TrialSpec_congr t.1 wOff reply hbp hm1 hm2]

theorem checkT3Majority_eq_cert (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (bp : BStarParams) (tp : T3Params) (storedTbl : Array (Array Bool)) (xPt : ℕ → ℕ)
    (wOff reply : ℕ) (hbp : bp.Valid cfg) (htv : tp.Valid cfg bp) :
    let wf := fun i => if i < cfg.wLen then witBits i else false
    decide (tp.T < 2 * t3PassCountPref cfg dataBits witBits bp tp storedTbl xPt wOff reply tp.T) =
      (checkT3MajorityCert bp.irred bp.m bp.irredQ bp.logQ cfg.M tp.degBound bp.hIdx htv.2.1
        (t3StageParam dataBits bp tp) storedTbl wf wOff (fun idx => xPt idx.1) reply).1 := by
  intro wf
  have h1 : 1 ≤ bp.m := hbp.1
  have haE := htv.2.1
  have hq : tp.q = 2 ^ bp.m := htv.2.2.1
  have hcb : tp.coeffBits = (tp.degBound + 1) * bp.m := htv.2.2.2.1
  have hts : tp.trialStride = tp.coeffBits + tp.q * tp.q * (1 + bp.D) := htv.2.2.2.2.1
  have hcnt : t3PassCountPref cfg dataBits witBits bp tp storedTbl xPt wOff reply tp.T =
      (List.finRange tp.T).foldl (fun cnt (t : Fin tp.T) =>
        if wf (wOff + t.val) then
          let tBase := wOff + tp.T + t.val * tp.trialStride
          let coeffs := (List.finRange (tp.degBound + 1)).map fun c =>
            readFieldElem bp.m wf (tBase + c.val * bp.m)
          let (aVal, zVec, v1Vec, pzVal) := (t3StageParam dataBits bp tp).trials t
          let g0Ok := decide (evalGFPoly bp.irred bp.m coeffs 0 = reply)
          let gaOk := decide (evalGFPoly bp.irred bp.m coeffs aVal = pzVal)
          let aSqInv := gfInv bp.irred bp.m (gfMul bp.irred bp.m aVal aVal)
          let v2Vec : Fin tp.b → ℕ := fun idx =>
            gfMul bp.irred bp.m (zVec idx ^^^ xPt idx.1 ^^^ gfMul bp.irred bp.m aVal (v1Vec idx))
              aSqInv
          let yAt : ℕ → Fin tp.b → ℕ := fun tVal idx =>
            xPt idx.1 ^^^ gfMul bp.irred bp.m tVal (v1Vec idx) ^^^
              gfMul bp.irred bp.m (gfMul bp.irred bp.m tVal tVal) (v2Vec idx)
          let slotOff : ℕ → ℕ → ℕ := fun ti ui =>
            tBase + tp.coeffBits + (ti * 2 ^ bp.m + ui) * (1 + bp.D)
          let tildeU : ℕ → ℕ → Bool := fun ti ui => wf (slotOff ti ui)
          let slotsOk := (List.finRange (2 ^ bp.m)).all fun ti =>
            (List.finRange (2 ^ bp.m)).all fun ui =>
              let pOff := slotOff ti.val ui.val + 1
              if wf (slotOff ti.val ui.val) then
                let yQ := packFieldQuery bp.m tp.b (yAt ti.val) ui.val
                let yQCast : Fin bp.a → Bool := fun idx => yQ ⟨idx.val, by omega⟩
                checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH
                  bp.Q bp.jBlk bp.tPos (decide (bp.cBit = 1))
                  (fun pos => dataBits (bp.rp0 + pos.1))
                  (bstarArrExt dataBits bp) storedTbl yQCast (fun d => wf (pOff + d))
              else (List.range bp.D).all fun d => !wf (pOff + d)
          let onesCnt := (List.finRange (2 ^ bp.m)).foldl (fun s ti =>
            s + (List.finRange (2 ^ bp.m)).foldl (fun s2 ui =>
              if tildeU ti.val ui.val then s2 + 1 else s2) (0 : ℕ)) (0 : ℕ)
          let densOk := decide (2 ^ bp.m * 2 ^ bp.m * tp.densInt ≤
            128 * cfg.M ^ 4 * onesCnt + 2 ^ bp.m * 2 ^ bp.m)
          let scoreSum := (List.finRange (2 ^ bp.m)).foldl (fun acc ti =>
            let gT := evalGFPoly bp.irred bp.m coeffs ti.val
            let cntAgree := (List.finRange (2 ^ bp.m)).foldl (fun s2 ui =>
              let lamBit := gfLambda (gfMul bp.irred bp.m ui.val gT)
              if tildeU ti.val ui.val == lamBit then s2 + 1 else s2) (0 : ℕ)
            let absInner := if 2 ^ bp.m ≤ 2 * cntAgree then 2 * cntAgree - 2 ^ bp.m
              else 2 ^ bp.m - 2 * cntAgree
            acc + absInner) (0 : ℕ)
          let corrOk := decide (2 ^ bp.m * 2 ^ bp.m ≤ 2 * cfg.M ^ 4 * scoreSum)
          if g0Ok && gaOk && slotsOk && densOk && corrOk then cnt + 1 else cnt
        else cnt) 0 := by
    dsimp only [t3PassCountPref]
    rw [t3_list_range_foldl_eq_finRange]
    refine congrArg (fun f => (List.finRange tp.T).foldl f 0) (funext fun cnt => funext fun t => ?_)
    have hwf : wf (wOff + t.1) = true ↔ wOff + t.1 < cfg.wLen ∧ witBits (wOff + t.1) = true := by
      dsimp only [wf]; split_ifs with h
      · exact ⟨fun hb => ⟨h, hb⟩, fun hb => hb.2⟩
      · simp [h]
    by_cases hw : wOff + t.1 < cfg.wLen ∧ witBits (wOff + t.1) = true
    · have hw1 : wf (wOff + t.1) = true := hwf.mpr hw
      rw [if_pos hw, if_pos hw1]
      apply congrArg (fun (b : Bool) => if b = true then cnt + 1 else cnt)
      have hwfClip : (fun i => if i < cfg.wLen then witBits i else false) = wf := rfl
      dsimp only [t3TrialSpec, t3StageParam]
      rw [hwfClip]
      have hcoeffs :
          (List.range (tp.degBound + 1)).map
            (fun c => readFieldElem bp.m wf (wOff + tp.T + t.1 * tp.trialStride + c * bp.m)) =
          (List.finRange (tp.degBound + 1)).map
            (fun c => readFieldElem bp.m wf (wOff + tp.T + t.1 * tp.trialStride + c.1 * bp.m)) :=
        t3_list_range_map_eq_finRange _ _
      have hslots :
          t3AllSlotsOkPref cfg dataBits witBits bp storedTbl xPt
              (fun idx => readBigEndian bp.m dataBits
                (tp.t0 + t.1 * tp.trialBits + (tp.b + 1) * bp.m + idx * bp.m))
              (fun idx => gfMul bp.irred bp.m
                ((readBigEndian bp.m dataBits (tp.t0 + t.1 * tp.trialBits + bp.m + idx * bp.m) ^^^
                    xPt idx) ^^^
                  gfMul bp.irred bp.m
                    (readBigEndian bp.m dataBits (tp.t0 + t.1 * tp.trialBits))
                    (readBigEndian bp.m dataBits
                      (tp.t0 + t.1 * tp.trialBits + (tp.b + 1) * bp.m + idx * bp.m)))
                (gfInv bp.irred bp.m
                  (gfMul bp.irred bp.m (readBigEndian bp.m dataBits (tp.t0 + t.1 * tp.trialBits))
                    (readBigEndian bp.m dataBits (tp.t0 + t.1 * tp.trialBits)))))
              tp.b tp.q (wOff + tp.T + t.1 * tp.trialStride) tp.coeffBits (1 + bp.D) tp.q =
            (List.finRange (2 ^ bp.m)).all fun ti =>
              (List.finRange (2 ^ bp.m)).all fun ui =>
                let pOff := wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                  (ti.1 * 2 ^ bp.m + ui.1) * (1 + bp.D) + 1
                if wf (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                    (ti.1 * 2 ^ bp.m + ui.1) * (1 + bp.D)) then
                  checkBStarWitness bp.irred bp.m bp.irredQ bp.logQ bp.hIdx bp.D bp.a bp.wT bp.wH
                    bp.Q bp.jBlk bp.tPos (decide (bp.cBit = 1))
                    (fun pos => dataBits (bp.rp0 + pos.1)) (bstarArrExt dataBits bp) storedTbl
                    (fun idx => packFieldQuery bp.m tp.b (fun tIdx =>
                      xPt tIdx.1 ^^^ gfMul bp.irred bp.m ti.1 (readBigEndian bp.m dataBits
                        (tp.t0 + t.1 * tp.trialBits + (tp.b + 1) * bp.m + tIdx.1 * bp.m)) ^^^
                      gfMul bp.irred bp.m (gfMul bp.irred bp.m ti.1 ti.1) (gfMul bp.irred bp.m
                        ((readBigEndian bp.m dataBits
                          (tp.t0 + t.1 * tp.trialBits + bp.m + tIdx.1 * bp.m) ^^^ xPt tIdx.1) ^^^
                          gfMul bp.irred bp.m
                            (readBigEndian bp.m dataBits (tp.t0 + t.1 * tp.trialBits))
                            (readBigEndian bp.m dataBits
                              (tp.t0 + t.1 * tp.trialBits + (tp.b + 1) * bp.m +
                                tIdx.1 * bp.m)))
                        (gfInv bp.irred bp.m (gfMul bp.irred bp.m
                          (readBigEndian bp.m dataBits (tp.t0 + t.1 * tp.trialBits))
                          (readBigEndian bp.m dataBits (tp.t0 + t.1 * tp.trialBits))))))
                      ui.1 ⟨idx.1, by omega⟩)
                    (fun d => wf (pOff + d))
                else (List.range bp.D).all fun d => !wf (pOff + d) := by
        dsimp only [t3AllSlotsOkPref]
        rw [hq, t3_list_range_all_eq_finRange]
        refine congrArg (fun f => (List.finRange (2 ^ bp.m)).all f) (funext fun tiF => ?_)
        dsimp only [t3RowSlotsOkPref]
        rw [t3_list_range_all_eq_finRange]
        refine congrArg (fun f => (List.finRange (2 ^ bp.m)).all f) (funext fun uiF => ?_)
        dsimp only [t3CheckSlotSpec]
        have hAdd : (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
              tiF.1 * (2 ^ bp.m) * (1 + bp.D)) + uiF.1 * (1 + bp.D) =
            wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
              (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D) := by rw [Nat.add_mul]; omega
        rw [hAdd]
        by_cases hws : wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
            (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D) < cfg.wLen ∧
            witBits (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
              (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D)) = true
        · have hwf' : wf (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
              (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D)) = true := by
            dsimp only [wf]; simp [hws.1, hws.2]
          rw [if_pos hws, if_pos hwf']
          congr 2
        · have hwf' : wf (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
              (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D)) = false := by
            dsimp only [wf]; by_cases hlt : wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D) < cfg.wLen
            · have hwfF : witBits (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                  (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D)) = false :=
                Bool.eq_false_iff.mpr fun ht => hws ⟨hlt, ht⟩
              simp only [hlt, ↓reduceIte, hwfF]
            · simp [hlt]
          rw [if_neg hws, if_neg (Bool.eq_false_iff.mp hwf')]
          dsimp only [t3ZeroPref]
      have hones :
          t3AllOnesPref witBits cfg.wLen (wOff + tp.T + t.1 * tp.trialStride) tp.coeffBits
              (1 + bp.D) tp.q tp.q =
            (List.finRange (2 ^ bp.m)).foldl (fun s ti => s + (List.finRange (2 ^ bp.m)).foldl
              (fun s2 ui => if wf (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                  (ti.1 * 2 ^ bp.m + ui.1) * (1 + bp.D)) then s2 + 1 else s2) 0) 0 := by
        dsimp only [t3AllOnesPref]
        rw [hq, t3_list_range_foldl_eq_finRange]
        congr 1; funext s tiF
        congr 1
        dsimp only [t3RowOnesPref]
        rw [t3_list_range_foldl_eq_finRange]
        congr 1; funext s2 uiF
        have hAdd : (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
              tiF.1 * (2 ^ bp.m) * (1 + bp.D)) + uiF.1 * (1 + bp.D) =
            wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
              (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D) := by rw [Nat.add_mul]; omega
        rw [hAdd]
        dsimp only [wf]
        by_cases hlt : wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
            (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D) < cfg.wLen
        · simp [hlt]
        · simp [hlt]
      have hscore :
          t3ScoreSumPref bp.irred bp.m tp.q
              ((List.range (tp.degBound + 1)).map fun c => readFieldElem bp.m wf
                (wOff + tp.T + t.1 * tp.trialStride + c * bp.m))
              witBits cfg.wLen (wOff + tp.T + t.1 * tp.trialStride) tp.coeffBits
              (1 + bp.D) tp.q =
            (List.finRange (2 ^ bp.m)).foldl (fun (acc : ℕ) ti =>
              let gT := evalGFPoly bp.irred bp.m ((List.finRange (tp.degBound + 1)).map fun c =>
                readFieldElem bp.m wf (wOff + tp.T + t.1 * tp.trialStride + c.1 * bp.m)) ti.1
              let cntAgree : ℕ := (List.finRange (2 ^ bp.m)).foldl (fun (s2 : ℕ) ui =>
                if wf (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                    (ti.1 * 2 ^ bp.m + ui.1) * (1 + bp.D)) == gfLambda (gfMul bp.irred bp.m ui.1 gT)
                then s2 + 1 else s2) (0 : ℕ)
              acc + if 2 ^ bp.m ≤ 2 * cntAgree then 2 * cntAgree - 2 ^ bp.m
                else 2 ^ bp.m - 2 * cntAgree) (0 : ℕ) :=
        by
        dsimp only [t3ScoreSumPref]
        rw [hq, t3_list_range_foldl_eq_finRange]
        congr 1; funext acc tiF
        congr 1
        dsimp only [t3AbsInnerSpec, t3RowAgreePref]
        rw [hcoeffs]
        have hfEq :
            (List.range (2 ^ bp.m)).foldl (fun acc1 ui =>
              let uBit := if wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                  tiF.1 * (2 ^ bp.m) * (1 + bp.D) + ui * (1 + bp.D) < cfg.wLen then
                witBits (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                  tiF.1 * (2 ^ bp.m) * (1 + bp.D) + ui * (1 + bp.D)) else false
              if uBit == gfLambda (gfMul bp.irred bp.m ui (evalGFPoly bp.irred bp.m
                  ((List.finRange (tp.degBound + 1)).map fun c => readFieldElem bp.m wf
                    (wOff + tp.T + t.1 * tp.trialStride + c.1 * bp.m)) tiF.1))
              then acc1 + 1 else acc1) 0 =
            (List.finRange (2 ^ bp.m)).foldl (fun s2 ui =>
              if wf (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                  (tiF.1 * 2 ^ bp.m + ui.1) * (1 + bp.D)) ==
                  gfLambda (gfMul bp.irred bp.m ui.1 (evalGFPoly bp.irred bp.m
                    ((List.finRange (tp.degBound + 1)).map fun c => readFieldElem bp.m wf
                      (wOff + tp.T + t.1 * tp.trialStride + c.1 * bp.m)) tiF.1))
              then s2 + 1 else s2) 0 := by
          rw [t3_list_range_foldl_eq_finRange]
          congr 1; funext s2 uiF
          have hAdd : (wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
              tiF.1 * (2 ^ bp.m) * (1 + bp.D)) + uiF.1 * (1 + bp.D) =
              wOff + tp.T + t.1 * tp.trialStride + tp.coeffBits +
                (tiF.1 * 2 ^ bp.m + uiF.1) * (1 + bp.D) := by rw [Nat.add_mul]; omega
          rw [hAdd]
        exact congrArg (fun x => if 2 ^ bp.m ≤ 2 * x then 2 * x - 2 ^ bp.m
          else 2 ^ bp.m - 2 * x) hfEq
      rw [hslots, hones, hscore, hcoeffs, hq]
      simp only [Bool.and_assoc]
      rfl
    · have hw1 : wf (wOff + t.1) = false := Bool.eq_false_iff.mpr fun ht => hw (hwf.mp ht)
      rw [if_neg hw, if_neg (by simp [hw1])]
  rw [hcnt]
  dsimp only [checkT3MajorityCert, t3StageParam, bstarArrExt]
  rw [show bstarArrExt dataBits bp = fun r col => dataBits (bp.a0 + r.1 * bp.Q + col.1) from rfl]
  simp only [hts, hcb, hq]

def CheckT3MajorityPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap bp tp storedTbl xPt,
    args = [cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap] ∧
    bp.Valid cfg ∧ tp.Valid cfg bp ∧ tp.CapsValid bp ∧
    T3MemOk cfg m0 cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt ∧
    wOff + tp.T + tp.T * tp.trialStride + 2 * bp.hIdx < 2 ^ cfg.W ∧
    reply < 2 ^ cfg.W ∧
    tmMem tp.T tp.ttMemCap ≤ memCap ∧
    tmTime tp.T tp.ttTimeCap ≤ timeCap ∧
    BStarTableOk bp storedTbl

def CheckT3MajorityPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool)
    (m0 args _m1 res : List ℕ) : Prop :=
  ∃ cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap v,
    args = [cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap] ∧
    res = [v] ∧ v < 2 ∧
    (∀ bp tp storedTbl xPt (htv : tp.Valid cfg bp),
      bp.Valid cfg →
      T3MemOk cfg m0 cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt →
      wOff + tp.T + tp.T * tp.trialStride + 2 * bp.hIdx < 2 ^ cfg.W →
      BStarTableOk bp storedTbl →
      v = if (checkT3MajorityCert bp.irred bp.m bp.irredQ bp.logQ cfg.M tp.degBound bp.hIdx
          htv.2.1 (t3StageParam dataBits bp tp) storedTbl
          (fun i => if i < cfg.wLen then witBits i else false)
          wOff (fun idx => xPt idx.1) reply).1 then 1 else 0)

theorem checkT3MajorityPre_frameFalse {cfg : MiniCfg} {m0 m1 : MiniState} {args : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpre : CheckT3MajorityPre cfg m0.mem args) :
    CheckT3MajorityPre cfg m1.mem args := by
  rcases hpre with ⟨c, t3, xP, wO, rep, mC, tC, bp, tp, tbl, xPt, rfl,
    hv, htv, hcv, hm, hw, hr, hmC, htC, htb⟩
  exact ⟨c, t3, xP, wO, rep, mC, tC, bp, tp, tbl, xPt, rfl, hv, htv, hcv,
    t3MemOk_frameFalse hfr hm, hw, hr, hmC, htC, htb⟩

theorem checkT3MajorityPre_callPush {cfg : MiniCfg} {m : MiniState} {v : ℕ} {args : List ℕ}
    (hpre : CheckT3MajorityPre cfg m.mem args) :
    CheckT3MajorityPre cfg (miniCallPush cfg.M v m).mem args := by
  rcases hpre with ⟨c, t3, xP, wO, rep, mC, tC, bp, tp, tbl, xPt, rfl,
    hv, htv, hcv, hm, hw, hr, hmC, htC, htb⟩
  exact ⟨c, t3, xP, wO, rep, mC, tC, bp, tp, tbl, xPt, rfl, hv, htv, hcv,
    t3MemOk_callPush hm, hw, hr, hmC, htC, htb⟩

theorem checkT3MajorityPost_frame {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {m0 m1 m2 : MiniState} {args res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hpost : CheckT3MajorityPost cfg dataBits witBits m1.mem args m2.mem res) :
    CheckT3MajorityPost cfg dataBits witBits m0.mem args m2.mem res := by
  rcases hpost with ⟨c, t3, xP, wO, rep, mC, tC, v, rfl, hres, hvlt, hv⟩
  refine ⟨c, t3, xP, wO, rep, mC, tC, v, rfl, hres, hvlt,
    fun bp tp tbl xPt htv hval hm0 hw htb => ?_⟩
  exact hv bp tp tbl xPt htv hval (t3MemOk_frameFalse h01 hm0) hw htb

private theorem tmLoadT3_ok {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {orig s0 : MiniState} {vs cs : List ℕ} {cfgPtr t3Ptr xPtPtr : ℕ}
    {bp : BStarParams} {tp : T3Params} {storedTbl : Array (Array Bool)} {xPt : ℕ → ℕ}
    (hm : T3MemOk cfg orig.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt)
    (horigFp : orig.mem.length ≤ fp)
    (_hFp : cfg.minAddr ≤ fp) (hfr0 : MemFrame cfg.M (fun _ => False) orig s0)
    {s : MiniState} {Δ : ℕ} {env : Fin 10 → ℕ} (hf : FrameInv cfg Mut dataBits witBits fp 10 s0
      env vs cs Δ s) (he1 : env 1 = t3Ptr) {idx : ℕ} (hidx : idx < 13) :
    (tmLoadT3 idx).safe cfg witBits s.mem env ∧
      (tmLoadT3 idx).eval cfg witBits s.mem env = tp.slot idx := by
  have htS := t3MemOk_frame_fromOrig horigFp hfr0 hf.2.1 hm
  have hi := htS.2.2.2.1 idx hidx
  have hiW : idx < 2 ^ cfg.W := lt_of_lt_of_le (by omega)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have htW : t3Ptr + idx < 2 ^ cfg.W := by have := htS.2.1; omega
  refine ⟨⟨⟨Or.inl rfl, trivial, hiW,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [he1]; exact htW⟩,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [he1]; exact hi.1,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [he1]; exact hi.2.1⟩, ?_⟩
  dsimp only [tmLoadT3, MiniExpr.eval, miniBinEval]; rw [he1]; exact hi.2.2

theorem checkT3Majority_execOk {lib : List MiniInstr} {csOff srOff ttOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hTt : MiniSubSpec
      (t3TrialCode coreOffs.offReadBEData coreOffs.offReadFEWit fieldOffs.offGfMul
        fieldOffs.offGfInv fieldOffs.offEvalGFPoly csOff srOff)
      lib ttOff cfg dataBits witBits (T3TrialPre cfg) (T3TrialPost cfg dataBits witBits)
      (fun args => args.getD 6 0) (fun args => args.getD 7 0)) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (checkT3MajorityCode ttOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          CheckT3MajorityPre cfg s.mem args ∧ s.mem.length + args.getD 5 0 + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + args.getD 5 0 ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          CheckT3MajorityPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => args.getD 6 0) := by
  let bodyMem : List ℕ → ℕ := fun a => a.getD 5 0 - (10 + 4 + 14 * 7)
  let bodyTime : List ℕ → ℕ := fun a => a.getD 6 0 - (2 + 6 * 7)
  have hBase : ∀ (Mut1 : ℕ → Prop) (args1 vs1 : List ℕ) (r1 : ℕ) (cs1 : List ℕ),
      MiniExecBlockOk lib (seqMini (allocFrameProg 7 10) (checkT3MajorityBody ttOff))
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut1 dataBits witBits s (args1 ++ vs1) (r1 :: cs1) ∧
          CheckT3MajorityPre cfg s.mem args1 ∧
          s.mem.length + (10 + 4 + 14 * 7 + bodyMem args1) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut1 dataBits witBits s' (res ++ vs1) (r1 :: cs1) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + (10 + 4 + 14 * 7 + bodyMem args1) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          CheckT3MajorityPost cfg dataBits witBits s.mem args1 s'.mem res)
        (fun _ => 2 + 6 * 7 + bodyTime args1) :=
    miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 7) (K := 10)
    bodyMem bodyTime (body := checkT3MajorityBody ttOff)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (PreMem := CheckT3MajorityPre cfg) (PostMem := CheckT3MajorityPost cfg dataBits witBits)
    (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl)
    (fun Mut0 a0 vs0 cs0 fp orig s0 hlen hfp horigFp hfps0 hBound hfr0 hpre => by
      intro code hext off ms b rem hc hrel hlenC hpc ⟨hf0, hmm0⟩ hcont
      rcases hpre with ⟨cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap,
        bp, tp, storedTbl, xPt, rfl, hbp, htv, hcv, hm, hwW, hrepW, hmC, htC, htb⟩
      have hmS0 : T3MemOk cfg s0.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
        t3MemOk_frameFalse hfr0 hm
      have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
        (Nat.pow_le_pow_right (by decide) cfg.hW5)
      have h2TW : 2 * tp.T < 2 ^ cfg.W := htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hTW : tp.T < 2 ^ cfg.W := by omega
      have httM : ttMem tp.b tp.degBound bp.m tp.q tp.csMemCap ≤ tp.ttMemCap := hcv.2.2.1
      have httT : ttTime tp.b tp.degBound bp.m tp.q tp.csTimeCap ≤ tp.ttTimeCap := hcv.2.2.2
      have henv0 : (fun j : Fin 10 =>
          ([cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap] : List ℕ).getD j.1 0) =
          tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap 0 0 0 := by
        funext j; fin_cases j <;> rfl
      rw [henv0] at hf0
      have hbdM : tmBodyMem tp.T tp.ttMemCap ≤
          bodyMem [cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap] := by
        dsimp only [bodyMem, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, tmMem] at hmC ⊢
        omega
      have hbdT : tmBodyTime tp.T tp.ttTimeCap ≤
          bodyTime [cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap] := by
        dsimp only [bodyTime, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, tmTime] at htC ⊢
        omega
      have hMax : s0.mem.length + tmBodyMem tp.T tp.ttMemCap ≤ cfg.maxMem := by
        have := hf0.2.1.1; omega
      let initPass := seqMini ((MiniExpr.const 0 : MiniExpr 10).compile 0) (setLocalProg 0 7)
      let initT := seqMini ((MiniExpr.const 0 : MiniExpr 10).compile 0) (setLocalProg 0 8)
      let condM : MiniExpr 10 := .bin .lt (.var 8) (tmLoadT3 2)
      let witCond : MiniExpr 10 := .witBit (.bin .add (.var 3) (.var 8))
      let callTrial := seqMini
        (compileArgs 0 [.var 0, .var 1, .var 2, .var 8, .var 3, .var 4, tmLoadT3 11, tmLoadT3 12])
        (seqMini [⟨.call, ttOff⟩] (setLocalProg 0 9))
      let addPass := seqMini ((MiniExpr.bin .add (.var 7) (.var 9) : MiniExpr 10).compile 0)
        (setLocalProg 0 7)
      let doIf := seqMini (witCond.compile 0) (ifJzMini [] (seqMini callTrial addPass))
      let incT := seqMini ((MiniExpr.bin .add (.var 8) (.const 1) : MiniExpr 10).compile 0)
        (setLocalProg 0 8)
      let loop := whileMini (condM.compile 0) (seqMini doIf incT)
      let retE : MiniExpr 10 := .bin .lt (tmLoadT3 2) (.bin .mul (.const 2) (.var 7))
      let ret := seqMini (retE.compile 0) freeFrameProg
      let P0 : MiniState → Prop := fun s =>
        FrameInv cfg Mut0 dataBits witBits fp 10 s0
          (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap 0 0 0) vs0 cs0 0 s
      let P1 : MiniState → Prop := fun s =>
        FrameInv cfg Mut0 dataBits witBits fp 10 s0
          (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap 0 0 0) vs0 cs0 15 s
      let P2 : MiniState → Prop := fun s =>
        FrameInv cfg Mut0 dataBits witBits fp 10 s0
          (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap 0 0 0) vs0 cs0 30 s
      have hP1 : MiniStateOk lib initPass cfg dataBits witBits P0 P1 10 :=
        miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (i := (7 : Fin 10)) (e := (.const 0 : MiniExpr 10))
            (envOf := readEnv fp 10)
            (fun s hf => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hm0 : (MiniExpr.const 0 : MiniExpr 10).memCost = 2 := rfl
              exact ⟨hf, Nat.two_pow_pos _, by
                rw [hm0]; exact tm_init_bd tp.T tp.ttMemCap cfg.maxMem s0.mem.length
                  s.mem.length 0 2 le_rfl hf.2.2 (by omega) hMax⟩)
            (fun s s' hf hf' _ => by
              rw [miniFrameOk_readEnv_eq hf.1, tmEnv_upd.1] at hf'
              have hm0 : (MiniExpr.const 0 : MiniExpr 10).memCost = 2 := rfl
              exact ⟨hf'.1, hf'.2.1, by
                have h := hf'.2.2; rw [hm0] at h; exact bd_post2 h (by omega)⟩))
      have hP2 : MiniStateOk lib initT cfg dataBits witBits P1 P2 10 :=
        miniStateOk_mono (c' := 10) (fun _ h => h) (fun _ h => h) (by decide)
          (miniStateOk_setVar (i := (8 : Fin 10)) (e := (.const 0 : MiniExpr 10))
            (envOf := readEnv fp 10)
            (fun s hf => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hm0 : (MiniExpr.const 0 : MiniExpr 10).memCost = 2 := rfl
              exact ⟨hf, Nat.two_pow_pos _, by
                rw [hm0]; exact tm_init_bd tp.T tp.ttMemCap cfg.maxMem s0.mem.length
                  s.mem.length 15 2 le_rfl hf.2.2 (by omega) hMax⟩)
            (fun s s' hf hf' _ => by
              rw [miniFrameOk_readEnv_eq hf.1, tmEnv_upd.2.1] at hf'
              have hm0 : (MiniExpr.const 0 : MiniExpr 10).memCost = 2 := rfl
              exact ⟨hf'.1, hf'.2.1, by
                have h := hf'.2.2; rw [hm0] at h; exact bd_post2 h (by omega)⟩))
      let cntFn : ℕ → ℕ := t3PassCountPref cfg dataBits witBits bp tp storedTbl xPt wOff reply
      let Inv : MiniState → Prop := fun s =>
        ∃ t l9, t ≤ tp.T ∧ FrameInv cfg Mut0 dataBits witBits fp 10 s0
          (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t l9)
          vs0 cs0 (30 + t * tmStepMem tp.ttMemCap) s
      let BodyPreAt : ℕ → MiniState → Prop := fun t s =>
        ∃ l9, FrameInv cfg Mut0 dataBits witBits fp 10 s0
          (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t l9)
          vs0 cs0 (30 + t * tmStepMem tp.ttMemCap + 24) s
      let BodyPre : MiniState → Prop := fun s => ∃ t, t < tp.T ∧ BodyPreAt t s
      let PostLoop : MiniState → Prop := fun s =>
        ∃ l9, FrameInv cfg Mut0 dataBits witBits fp 10 s0
          (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn tp.T) tp.T l9)
          vs0 cs0 (30 + (tp.T + 1) * tmStepMem tp.ttMemCap) s
      let Var : MiniState → ℕ := fun s => tp.T - readEnv fp 10 s 8
      have hIter : ∀ t, t < tp.T →
          MiniStateOk lib (seqMini doIf incT) cfg dataBits witBits (BodyPreAt t)
            (fun s => ∃ l9, FrameInv cfg Mut0 dataBits witBits fp 10 s0
              (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn (t + 1)) (t + 1) l9)
              vs0 cs0 (30 + (t + 1) * tmStepMem tp.ttMemCap) s)
            (tmStepTime tp.ttTimeCap) := by
        intro t ht
        have hCntLe : cntFn t ≤ t :=
          t3PassCountPref_le cfg dataBits witBits bp tp storedTbl xPt wOff reply t
        have hwtW : wOff + t < 2 ^ cfg.W := by omega
        let S_If : MiniState → Prop := fun s =>
          ∃ l9, FrameInv cfg Mut0 dataBits witBits fp 10 s0
            (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn (t + 1)) t l9)
            vs0 cs0 (30 + t * tmStepMem tp.ttMemCap + tp.ttMemCap + 220) s
        let S_Call : MiniState → Prop := fun s =>
          wOff + t < cfg.wLen ∧ witBits (wOff + t) = true ∧
          let tb := t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt t wOff reply
          FrameInv cfg Mut0 dataBits witBits fp 10 s0
            (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t (if tb then 1 else 0))
            vs0 cs0 (30 + t * tmStepMem tp.ttMemCap + tp.ttMemCap + 180) s
        let aTt : List (MiniExpr 10) :=
          [.var 0, .var 1, .var 2, .var 8, .var 3, .var 4, tmLoadT3 11, tmLoadT3 12]
        have hElseCall : MiniStateOk lib callTrial cfg dataBits witBits
            (fun s => ∃ s0', BodyPreAt t s0' ∧
              witCond.eval cfg witBits s0'.mem (readEnv fp 10 s0') ≠ 0 ∧
              MiniFrameOk cfg Mut0 dataBits witBits s fp 10 (readEnv fp 10 s0') [] vs0 cs0 ∧
              MemFrame cfg.M (fun _ => False) s0' s ∧
              s.mem.length ≤ s0'.mem.length + witCond.memCost)
            S_Call (tp.ttTimeCap + 50) := by
          intro c1 he1 off1 ms1 b1 rem1 hc1 hrel1 hlen1 hpc1
            ⟨s0', ⟨l9, hf0'⟩, hevnz, hfs1, hfr1, hml1⟩ hcont1
          rw [miniFrameOk_readEnv_eq hf0'.1] at hevnz hfs1
          let env0 := tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t l9
          have h3 : env0 3 = wOff := rfl
          have h8 : env0 8 = t := rfl
          have hwt : wOff + t < cfg.wLen ∧ witBits (wOff + t) = true := by
            change witCond.eval cfg witBits s0'.mem env0 ≠ 0 at hevnz
            dsimp only [witCond, MiniExpr.eval, miniBinEval] at hevnz
            simp only [h3, h8] at hevnz
            by_cases hlt : wOff + t < cfg.wLen
            · by_cases hb : witBits (wOff + t) = true
              · exact ⟨hlt, hb⟩
              · exfalso; simp [hlt, hb] at hevnz
            · exfalso; simp [hlt] at hevnz
          have hmW : witCond.memCost ≤ 20 := by decide
          have hf1 : FrameInv cfg Mut0 dataBits witBits fp 10 s0
              (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t l9)
              vs0 cs0 (30 + t * tmStepMem tp.ttMemCap + 44) ms1 :=
            ⟨hfs1, memFrame_false_to_frameMut hf0'.2.1 hfr1,
              tm_if_enter_post hmW hml1 hf0'.2.2⟩
          let P_Pre : MiniState → Prop := fun s =>
            FrameInv cfg Mut0 dataBits witBits fp 10 s0
              (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t l9)
              vs0 cs0 (30 + t * tmStepMem tp.ttMemCap + 44) s
          have hC : MiniStateOk lib callTrial cfg dataBits witBits P_Pre S_Call
              (argsTimeCost aTt + tp.ttTimeCap + 7) :=
            miniStateOk_callSet (cfg := cfg) (Mut := Mut0) (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 10) (s0 := s0) (vs := vs0) (cs := cs0)
              (P := P_Pre) (Q := S_Call) (Δ := 30 + t * tmStepMem tp.ttMemCap + 44)
              (i := 9) (argEs := aTt)
              (PreMem := T3TrialPre cfg) (PostMem := T3TrialPost cfg dataBits witBits)
              (MemExtra := fun args => args.getD 6 0) (TimeCost := fun args => args.getD 7 0)
              (maxExtra := tp.ttMemCap) (maxTime := tp.ttTimeCap) (envOf := readEnv fp 10) hTt
              (fun _ _ _ hfr h => t3TrialPre_frameFalse hfr h)
              (fun _ _ _ _ _ _ h => t3TrialPre_callPush h)
              (fun _ _ _ _ _ h01 _ h => t3TrialPost_frame h01 h)
              (fun _ _ _ _ _ _ _ _ h => h)
              (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, hres, _⟩ => by rw [hres]; rfl)
              (fun s hf => by
                have hT11 := tmLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 11) (by decide)
                have hT12 := tmLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 12) (by decide)
                have has : argsSafe cfg witBits s.mem (readEnv fp 10 s) aTt := by
                  rw [miniFrameOk_readEnv_eq hf.1]
                  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hT11.1, hT12.1,
                    trivial⟩
                have hevA : evalArgs cfg witBits s.mem (readEnv fp 10 s) aTt =
                    [cfgPtr, t3Ptr, xPtPtr, t, wOff, reply, tp.ttMemCap, tp.ttTimeCap] := by
                  rw [miniFrameOk_readEnv_eq hf.1]
                  dsimp only [aTt, evalArgs, List.map, tmEnv]; rw [hT11.2, hT12.2]; rfl
                rw [miniFrameOk_readEnv_eq hf.1] at has hevA ⊢
                have hmS : T3MemOk cfg s.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
                  t3MemOk_frame_fromOrig (by omega) hfr0 hf.2.1 hm
                have hmA : argsMemCost aTt ≤ 80 := by decide
                refine ⟨hf, has, ?_, ?_, ?_, ?_⟩
                · rw [hevA]
                  exact ⟨cfgPtr, t3Ptr, xPtPtr, t, wOff, reply, tp.ttMemCap, tp.ttTimeCap,
                    bp, tp, storedTbl, xPt, rfl, hbp, htv, hcv, hmS, ht, hwW, hrepW,
                    httM, httT, htb⟩
                · rw [hevA]; exact le_rfl
                · rw [hevA]; exact le_rfl
                · rw [hevA]; dsimp only [List.getD, List.getElem?_cons_succ,
                    List.getElem?_cons_zero, Option.getD_some]
                  exact tm_call_bd t tp.T tp.ttMemCap cfg.maxMem s0.mem.length s.mem.length
                    (30 + t * tmStepMem tp.ttMemCap + 44) (argsMemCost aTt)
                    ht hmA hf.2.2 le_rfl hMax)
              (fun s s' rv hf hf' _ hpost => by
                rcases hpost with ⟨c', t3', xP', t', wO', rep', mC', tC', v', ha, hres, _, hv⟩
                have hT11 := tmLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 11) (by decide)
                have hT12 := tmLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 12) (by decide)
                rw [miniFrameOk_readEnv_eq hf.1] at ha hf'
                have hevA : evalArgs cfg witBits s.mem
                    (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t l9) aTt =
                    [cfgPtr, t3Ptr, xPtPtr, t, wOff, reply, tp.ttMemCap, tp.ttTimeCap] := by
                  dsimp only [aTt, evalArgs, List.map, tmEnv]; rw [hT11.2, hT12.2]; rfl
                rw [hevA] at ha
                simp only [List.cons.injEq, and_true] at ha
                rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                cases hres
                have hmS : T3MemOk cfg s.mem cfgPtr t3Ptr xPtPtr bp tp storedTbl xPt :=
                  t3MemOk_frame_fromOrig (by omega) hfr0 hf.2.1 hm
                have hrv := hv bp tp storedTbl xPt hbp htv hmS ht hwW htb
                rw [hrv, tmEnv_upd.2.2] at hf'
                have hmA : argsMemCost aTt ≤ 80 := by decide
                exact ⟨hwt.1, hwt.2, hf'.1, hf'.2.1, tm_call_post_lin hmA hf'.2.2⟩)
          exact (miniStateOk_mono (c' := tp.ttTimeCap + 50) (fun _ h => h) (fun _ h => h)
              (by have : argsTimeCost aTt ≤ 40 := (by decide); omega) hC)
            he1 hc1 hrel1 hlen1 hpc1 hf1 hcont1
        let addE : MiniExpr 10 := .bin .add (.var 7) (.var 9)
        have hElseAdd : MiniStateOk lib addPass cfg dataBits witBits S_Call S_If 16 :=
          miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
            (by have : addE.timeCost ≤ 11 := (by decide); omega)
            (miniStateOk_setVar (i := (7 : Fin 10)) (e := addE) (envOf := readEnv fp 10)
              (fun s ⟨h1, h2, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hmE : addE.memCost ≤ 20 := by decide
                let envC := tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t
                  (if t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt t wOff reply
                    then 1 else 0)
                have h7 : envC 7 = cntFn t := rfl
                have h9 : envC 9 = if t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt t wOff
                    reply then 1 else 0 := rfl
                refine ⟨hf, ⟨by simp [isMiniBinOp], trivial, trivial, by
                  dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                  change envC 7 + envC 9 < 2 ^ cfg.W
                  rw [h7, h9]; split_ifs <;> omega⟩,
                  tm_add_bd t tp.T tp.ttMemCap cfg.maxMem s0.mem.length s.mem.length
                    (30 + t * tmStepMem tp.ttMemCap + tp.ttMemCap + 180) addE.memCost
                    ht hmE hf.2.2 le_rfl hMax⟩)
              (fun s s' ⟨h1, h2, hf⟩ hf' hfr' => by
                rw [miniFrameOk_readEnv_eq hf.1] at hf'
                let envC := tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t
                  (if t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt t wOff reply
                    then 1 else 0)
                have h7 : envC 7 = cntFn t := rfl
                have h9 : envC 9 = if t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt t wOff
                    reply then 1 else 0 := rfl
                have hEv : addE.eval cfg witBits s.mem envC = cntFn (t + 1) := by
                  dsimp only [addE, MiniExpr.eval, miniBinEval, cntFn]
                  rw [h7, h9, t3PassCountPref_succ]
                  have hCond : wOff + t < cfg.wLen ∧ witBits (wOff + t) = true := ⟨h1, h2⟩
                  simp only [hCond]
                  by_cases ht1 : t3TrialSpec cfg dataBits witBits bp tp storedTbl xPt t wOff
                      reply = true <;>
                    simp [ht1, cntFn]
                rw [hEv, tmEnv_upd.1] at hf'
                have hmE : addE.memCost ≤ 20 := by decide
                exact ⟨_, hf'.1, hf'.2.1, bd_post2 hf'.2.2 (by omega)⟩))
        have hIf : MiniStateOk lib doIf cfg dataBits witBits (BodyPreAt t) S_If
            (tp.ttTimeCap + 80) :=
          miniStateOk_mono (c' := tp.ttTimeCap + 80) (fun _ h => h) (fun _ h => h)
            (by have : witCond.timeCost ≤ 11 := (by decide)
                have hmax : max 0 (tp.ttTimeCap + 50 + 16) = tp.ttTimeCap + 66 :=
                  Nat.max_eq_right (Nat.zero_le _)
                omega)
            (miniStateOk_ifExpr (cfg := cfg) (Mut := Mut0) (dataBits := dataBits)
              (witBits := witBits) (fp := fp) (K := 10) (P := BodyPreAt t) (Q := S_If)
              (envOf := readEnv fp 10) (condE := witCond) (vs := vs0) (cs := cs0)
              (BThen := 0) (BElse := tp.ttTimeCap + 66)
              (fun s ⟨l9, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hmW : witCond.memCost ≤ 20 := by decide
                let env0 := tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t l9
                have h3 : env0 3 = wOff := rfl
                have h8 : env0 8 = t := rfl
                have hSafe : witCond.safe cfg witBits s.mem env0 :=
                  ⟨by simp [isMiniBinOp], trivial, trivial,
                    by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                       rw [h3, h8]; exact hwtW⟩
                exact ⟨hf.1, hSafe, tm_if_bd t tp.T tp.ttMemCap cfg.maxMem s0.mem.length
                  s.mem.length (30 + t * tmStepMem tp.ttMemCap + 24) witCond.memCost
                  ht hmW hf.2.2 le_rfl hMax⟩)
              (fun {c1} he1 off1 ms1 b1 rem1 hc1 hrel1 hlen1 hpc1
                  ⟨s0', ⟨l9, hf0'⟩, hev0, hfs1, hfr1, hml1⟩ hcont1 => by
                rw [miniFrameOk_readEnv_eq hf0'.1] at hev0 hfs1
                let env0 := tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn t) t l9
                have h3 : env0 3 = wOff := rfl
                have h8 : env0 8 = t := rfl
                have hnwt : ¬ (wOff + t < cfg.wLen ∧ witBits (wOff + t) = true) := by
                  intro ⟨h1, h2⟩
                  change witCond.eval cfg witBits s0'.mem env0 = 0 at hev0
                  dsimp only [witCond, MiniExpr.eval, miniBinEval] at hev0
                  simp only [h3, h8] at hev0
                  simp [h1, h2] at hev0
                have hcntEq : cntFn t = cntFn (t + 1) := by
                  dsimp only [cntFn]; rw [t3PassCountPref_succ, if_neg hnwt]
                have hmW : witCond.memCost ≤ 20 := by decide
                have hf1 : FrameInv cfg Mut0 dataBits witBits fp 10 s0
                    (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn (t + 1)) t l9)
                    vs0 cs0 (30 + t * tmStepMem tp.ttMemCap + tp.ttMemCap + 220) ms1 := by
                  rw [← hcntEq]
                  exact ⟨hfs1, memFrame_false_to_frameMut hf0'.2.1 hfr1,
                    tm_if_then_post hmW hml1 hf0'.2.2⟩
                have hnil : MiniStateOk lib [] cfg dataBits witBits
                    (fun s => s = ms1) S_If 0 := by
                  intro code _ off ms' b rem _ _ _ hpc' hEq hct
                  subst hEq
                  exact miniHaltsWith_mono (by omega)
                    (hct ms' hpc' ⟨l9, frameInv_with_pc _ hf1⟩)
                exact hnil he1 hc1 hrel1 hlen1 hpc1 rfl hcont1)
              (miniStateOk_seq hElseCall hElseAdd)
              (fun s ⟨l9, hf⟩ =>
                ⟨hf.1.1.hLen, tm_if_end_bd t tp.T tp.ttMemCap cfg.maxMem s0.mem.length
                  s.mem.length (30 + t * tmStepMem tp.ttMemCap + tp.ttMemCap + 220)
                  ht hf.2.2 le_rfl hMax⟩)
              (fun s p ⟨l9, hf⟩ => ⟨l9, frameInv_with_pc p hf⟩))
        let incE : MiniExpr 10 := .bin .add (.var 8) (.const 1)
        have hInc : MiniStateOk lib incT cfg dataBits witBits S_If
            (fun s => ∃ l9, FrameInv cfg Mut0 dataBits witBits fp 10 s0
              (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn (t + 1)) (t + 1) l9)
              vs0 cs0 (30 + (t + 1) * tmStepMem tp.ttMemCap) s) 16 :=
          miniStateOk_mono (c' := 16) (fun _ h => h) (fun _ h => h)
            (by have : incE.timeCost ≤ 11 := (by decide); omega)
            (miniStateOk_setVar (i := (8 : Fin 10)) (e := incE) (envOf := readEnv fp 10)
              (fun s ⟨l9, hf⟩ => by
                rw [miniFrameOk_readEnv_eq hf.1]
                have hmE : incE.memCost ≤ 12 := by decide
                let envI := tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap
                  (cntFn (t + 1)) t l9
                have h8 : envI 8 = t := rfl
                exact ⟨hf, ⟨by simp [isMiniBinOp], trivial, h1W, by
                  dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                  change envI 8 + 1 < 2 ^ cfg.W; rw [h8]; omega⟩,
                  tm_inc_bd t tp.T tp.ttMemCap cfg.maxMem s0.mem.length s.mem.length
                    (30 + t * tmStepMem tp.ttMemCap + tp.ttMemCap + 220) incE.memCost
                    ht hmE hf.2.2 le_rfl hMax⟩)
              (fun s s' ⟨l9, hf⟩ hf' hfr' => by
                rw [miniFrameOk_readEnv_eq hf.1] at hf'
                rw [show incE.eval cfg witBits s.mem _ = t + 1 from rfl, tmEnv_upd.2.1] at hf'
                have hmE : incE.memCost ≤ 12 := by decide
                have hstep : 30 + t * tmStepMem tp.ttMemCap + tp.ttMemCap + 220 +
                    incE.memCost + 10 ≤ 30 + (t + 1) * tmStepMem tp.ttMemCap := by
                  dsimp only [tmStepMem]; rw [Nat.succ_mul]; omega
                exact ⟨l9, hf'.1, hf'.2.1, le_trans hf'.2.2 (Nat.add_le_add_left hstep _)⟩))
        intro _ hext
        exact (miniStateOk_mono (c' := tmStepTime tp.ttTimeCap) (fun _ h => h) (fun _ h => h)
          (by dsimp only [tmStepTime]; omega) (miniStateOk_seq hIf hInc)) hext
      let hW : MiniExecBlockOk lib loop cfg dataBits witBits Inv (fun _ s' => PostLoop s')
          (fun s => (Var s + 1) * (condM.timeCost + tmStepTime tp.ttTimeCap + 2)) :=
        miniStateOk_whileExpr Inv BodyPre PostLoop Var (readEnv fp 10) condM
          (tmStepTime tp.ttTimeCap) vs0 cs0
          (fun s ⟨t, l9, ht, hf⟩ => by
            rw [miniFrameOk_readEnv_eq hf.1]
            have hT2 := tmLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 2) (by decide)
            have hmc : condM.memCost ≤ 24 := by decide
            exact ⟨hf.1, ⟨by simp [isMiniBinOp], trivial, hT2.1, trivial⟩,
              tm_while_bd t tp.T tp.ttMemCap cfg.maxMem s0.mem.length s.mem.length
                (30 + t * tmStepMem tp.ttMemCap) condM.memCost ht hmc hf.2.2 le_rfl hMax⟩)
          (fun {codeW} hextW offW msW bW remW hcW hrelW hlenW hpcW
              ⟨t, ht, l9, hf⟩ hcontW => by
            have hvar0 : Var msW = tp.T - t := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
            exact hIter t ht hextW hcW hrelW hlenW hpcW ⟨l9, hf⟩
              fun s1 hpc1 ⟨l9', hf1⟩ => by
                have hvar1 : Var s1 = tp.T - (t + 1) := by
                  dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf1.1]; rfl
                exact hcontW s1 hpc1 ⟨⟨t + 1, l9', ht, hf1⟩, by rw [hvar1, hvar0]; omega⟩)
          (fun s s1 ⟨t, l9, ht, hf⟩ hfr hml1 hfs hcz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hcz hfs
            have hT2 := tmLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 2) (by decide)
            have hge : tp.T ≤ t := by
              dsimp only [condM, MiniExpr.eval, miniBinEval] at hcz
              rw [hT2.2] at hcz; change (if t < tp.T then 1 else 0) = 0 at hcz
              by_contra hn; simp [show t < tp.T by omega] at hcz
            have heq : t = tp.T := by omega
            subst heq
            have hmc : condM.memCost ≤ 24 := by decide
            exact ⟨l9, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              tm_while_zero_post hmc hml1 hf.2.2⟩)
          (fun s s1 ⟨t, l9, ht, hf⟩ hfr hml1 hfs hcnz => by
            rw [miniFrameOk_readEnv_eq hf.1] at hcnz hfs
            have hT2 := tmLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 2) (by decide)
            have hlt : t < tp.T := by
              dsimp only [condM, MiniExpr.eval, miniBinEval] at hcnz
              rw [hT2.2] at hcnz; change (if t < tp.T then 1 else 0) ≠ 0 at hcnz
              by_contra hn; exact hcnz (if_neg hn)
            have hmc : condM.memCost ≤ 24 := by decide
            have hvarEq : Var s1 = Var s := by
              dsimp only [Var]; rw [miniFrameOk_readEnv_eq hfs, miniFrameOk_readEnv_eq hf.1]
            exact ⟨⟨t, hlt, l9, hfs, memFrame_false_to_frameMut hf.2.1 hfr,
              tm_while_nz_post hmc hml1 hf.2.2⟩, by omega⟩)
          (fun _ s' _ ⟨t, _, ht, hf⟩ =>
            ⟨hf.1.1.hLen, by
              have hbd := tm_while_bd t tp.T tp.ttMemCap cfg.maxMem s0.mem.length s'.mem.length
                (30 + t * tmStepMem tp.ttMemCap) 0 ht (by decide) hf.2.2 le_rfl hMax
              omega⟩)
          (fun _ p ⟨t, ht, l9, hf⟩ => ⟨t, ht, l9, frameInv_with_pc p hf⟩)
          (fun _ _ => rfl)
          (fun _ p ⟨t, l9, ht, hf⟩ => ⟨t, l9, ht, frameInv_with_pc p hf⟩)
          (fun _ p ⟨l9, hf⟩ => ⟨l9, frameInv_with_pc p hf⟩)
          (fun s ⟨t, ht, _, hf⟩ => by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; exact Nat.sub_pos_of_lt ht)
      have hCostMono : ∀ s, P2 s →
          (Var s + 1) * (condM.timeCost + tmStepTime tp.ttTimeCap + 2) ≤
            (tp.T + 1) * (tmStepTime tp.ttTimeCap + 20) := by
        intro s hf
        have hvar : Var s = tp.T := by dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf.1]; rfl
        have hct : condM.timeCost ≤ 16 := by decide
        rw [hvar]
        exact Nat.mul_le_mul_left _ (by omega)
      have hLoop : MiniStateOk lib loop cfg dataBits witBits P2 PostLoop
          ((tp.T + 1) * (tmStepTime tp.ttTimeCap + 20)) := by
        intro _ hext
        exact miniBlockOkFor_mono (_dataBits := dataBits) (_witBits := witBits)
          (Pre := Inv) (Post := fun _ s' => PostLoop s')
          (fun s hf => ⟨0, 0, Nat.zero_le _, by simpa [cntFn, t3PassCountPref] using hf⟩)
          (fun _ _ _ h => h) hCostMono (hW hext)
      let PostAll := fun s' =>
        ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs0) cs0 ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 10) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + tmBodyMem tp.T tp.ttMemCap ∧
          CheckT3MajorityPost cfg dataBits witBits s0.mem
            [cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap] s'.mem res
      have hRet : MiniStateOk lib ret cfg dataBits witBits PostLoop PostAll 20 :=
        miniStateOk_mono (c' := 20) (fun _ h => h)
          (fun _ ⟨res, hm', hfr', hml', hp'⟩ => ⟨res, hm', hfr', by
            have hmR : retE.memCost ≤ 30 := by decide
            exact tm_ret_post tp.T tp.ttMemCap s0.mem.length _ _ retE.memCost hmR hml' le_rfl,
            hp'⟩)
          (by have : retE.timeCost ≤ 15 := (by decide); omega)
          (miniStateOk_returnExpr_shrink_pres (OrigMut := Mut0) (Mut := Mut0) (K := 10)
            (envOf := readEnv fp 10) (Δ := 30 + (tp.T + 1) * tmStepMem tp.ttMemCap)
            (PostMem := CheckT3MajorityPost cfg dataBits witBits)
            (args := [cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap])
            (fun _ hx => hx) hBound
            (fun s ⟨l9, hf⟩ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              let envR := tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn tp.T) tp.T l9
              have h7 : envR 7 = cntFn tp.T := rfl
              have hT2 := tmLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 2) (by decide)
              have hCntLe : cntFn tp.T ≤ tp.T :=
                t3PassCountPref_le cfg dataBits witBits bp tp storedTbl xPt wOff reply tp.T
              have h2W : 2 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
                (Nat.pow_le_pow_right (by decide) cfg.hW5)
              have hSafe : retE.safe cfg witBits s.mem envR :=
                ⟨by simp [isMiniBinOp], hT2.1,
                  ⟨by simp [isMiniBinOp], h2W, trivial,
                    by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]
                       rw [h7]
                       exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hCntLe) h2TW⟩,
                  trivial⟩
              have hmR : retE.memCost ≤ 30 := by decide
              exact ⟨hf, hSafe, tm_ret_bd tp.T tp.ttMemCap cfg.maxMem s0.mem.length s.mem.length
                (30 + (tp.T + 1) * tmStepMem tp.ttMemCap) retE.memCost hmR hf.2.2 le_rfl hMax⟩)
            (fun s s' ⟨l9, hf⟩ _ _ _ => by
              rw [miniFrameOk_readEnv_eq hf.1]
              have hT2 := tmLoadT3_ok hm (by omega) hfp hfr0 hf rfl (idx := 2) (by decide)
              have hevR : retE.eval cfg witBits s.mem
                  (tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn tp.T) tp.T l9) =
                  if decide (tp.T < 2 * cntFn tp.T) then 1 else 0 := by
                let envR := tmEnv cfgPtr t3Ptr xPtPtr wOff reply memCap timeCap (cntFn tp.T) tp.T
                  l9
                have h7 : envR 7 = cntFn tp.T := rfl
                have hL2 : (tmLoadT3 2).eval cfg witBits s.mem envR = tp.T := hT2.2
                have hR7 : (MiniExpr.bin .mul (.const 2) (.var 7) : MiniExpr 10).eval
                    cfg witBits s.mem envR = 2 * cntFn tp.T := by
                  dsimp only [MiniExpr.eval, miniBinEval]; rw [h7]
                change (if (tmLoadT3 2).eval cfg witBits s.mem envR <
                    (MiniExpr.bin .mul (.const 2) (.var 7) : MiniExpr 10).eval
                      cfg witBits s.mem envR then 1 else 0) = _
                simp only [hL2, hR7]
                by_cases hlt : tp.T < 2 * cntFn tp.T <;> simp [hlt]
              rw [hevR]
              refine ⟨cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap, _,
                rfl, rfl, by split_ifs <;> decide,
                fun bp1 tp1 tbl1 xPt1 htv1 hval1 hm1 hw1 htb1 => ?_⟩
              obtain ⟨rfl, rfl⟩ := t3Params_eq_of_memOk hmS0 hm1
              apply t3_ite_bool_congr
              dsimp only [cntFn]
              simp only [t3PassCountPref_congr wOff reply tp.T hval1 hmS0 hm1]
              exact checkT3Majority_eq_cert cfg dataBits witBits bp tp tbl1 xPt1
                wOff reply hval1 htv1))
      have hBody : MiniStateOk lib (checkT3MajorityBody ttOff) cfg dataBits witBits P0 PostAll
          (bodyTime [cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap]) :=
        miniStateOk_mono
          (c' := bodyTime [cfgPtr, t3Ptr, xPtPtr, wOff, reply, memCap, timeCap])
          (fun _ h => h) (fun _ h => h)
          (by
            dsimp only [bodyTime, tmBodyTime, List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD_some, tmTime] at htC ⊢
            omega)
          (miniStateOk_seq hP1 (miniStateOk_seq hP2 (miniStateOk_seq hLoop hRet)))
      exact hBody hext hc hrel hlenC hpc hf0 fun ms' hpc' ⟨res, hm', hfr', hml', hp'⟩ =>
        hcont ms' hpc' ⟨res, hm', hfr', le_trans hml' (by
          dsimp only [bodyMem, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, tmMem] at hmC ⊢
          omega), checkT3MajorityPost_frame hfr0 hp'⟩)
  intro Mut args vs r cs
  dsimp only [checkT3MajorityCode]
  refine miniExecBlockOk_mono ?_ ?_ ?_ (hBase Mut args vs r cs)
  · intro s ⟨hm, hp, hbm⟩
    rcases hp with ⟨c, t3, xP, wO, rep, mC, tC, bp, tp, tbl, xPt,
      rfl, hv, htv, hcv, hm0, hw, hr, hmC, htC, htb⟩
    dsimp only [tmMem, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, bodyMem] at hmC hbm ⊢
    exact ⟨hm, ⟨c, t3, xP, wO, rep, mC, tC, bp, tp, tbl, xPt,
      rfl, hv, htv, hcv, hm0, hw, hr, hmC, htC, htb⟩, by omega⟩
  · intro s s' ⟨hm, hp, _⟩ ⟨res, hm', hfr', hml', hmm', hp'⟩
    rcases hp with ⟨c, t3, xP, wO, rep, mC, tC, bp, tp, tbl, xPt,
      rfl, hv, htv, hcv, hm0, hw, hr, hmC, htC, htb⟩
    dsimp only [tmMem, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, bodyMem] at hmC hml' ⊢
    exact ⟨res, hm', hfr', by omega, hmm', hp'⟩
  · intro s ⟨_, hp, _⟩
    rcases hp with ⟨c, t3, xP, wO, rep, mC, tC, bp, tp, tbl, xPt,
      rfl, hv, htv, hcv, hm0, hw, hr, hmC, htC, htb⟩
    dsimp only [tmTime, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, bodyTime] at htC ⊢
    omega

theorem checkT3Majority_spec {lib : List MiniInstr} {csOff srOff ttOff : ℕ}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hTt : MiniSubSpec
      (t3TrialCode coreOffs.offReadBEData coreOffs.offReadFEWit fieldOffs.offGfMul
        fieldOffs.offGfInv fieldOffs.offEvalGFPoly csOff srOff)
      lib ttOff cfg dataBits witBits (T3TrialPre cfg) (T3TrialPost cfg dataBits witBits)
      (fun args => args.getD 6 0) (fun args => args.getD 7 0))
    (entryOff : ℕ)
    (hLen : entryOff + (checkT3MajorityCode ttOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (checkT3MajorityCode ttOff ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniSubSpec (checkT3MajorityCode ttOff) lib entryOff cfg dataBits witBits
      (CheckT3MajorityPre cfg) (CheckT3MajorityPost cfg dataBits witBits)
      (fun args => args.getD 5 0) (fun args => args.getD 6 0) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (checkT3Majority_execOk hTt)

end T3Majority

/-! ### `T3Offsets`, `T3Specs`, and `t3Lib` -/

section T3Lib

structure T3Offsets where
  offT3CheckSlot : ℕ
  offT3ScoreRow : ℕ
  offT3Trial : ℕ
  offCheckT3Majority : ℕ

structure T3Specs (lib : List MiniInstr) (tOffs : T3Offsets) (cfg : MiniCfg)
    (dataBits witBits : ℕ → Bool) : Prop where
  specT3CheckSlot : MiniSubSpec (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
    lib tOffs.offT3CheckSlot cfg dataBits witBits (T3CheckSlotPre cfg)
    (T3CheckSlotPost cfg dataBits witBits)
    (fun args => args.getD 8 0) (fun args => args.getD 9 0)
  specT3ScoreRow : MiniSubSpec (t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)
    lib tOffs.offT3ScoreRow cfg dataBits witBits (T3ScoreRowPre cfg)
    (T3ScoreRowPost cfg witBits)
    (fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
    (fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0))
  specT3Trial : MiniSubSpec
    (t3TrialCode coreOffs.offReadBEData coreOffs.offReadFEWit fieldOffs.offGfMul fieldOffs.offGfInv
      fieldOffs.offEvalGFPoly tOffs.offT3CheckSlot tOffs.offT3ScoreRow)
    lib tOffs.offT3Trial cfg dataBits witBits (T3TrialPre cfg) (T3TrialPost cfg dataBits witBits)
    (fun args => args.getD 6 0) (fun args => args.getD 7 0)
  specCheckT3Majority : MiniSubSpec (checkT3MajorityCode tOffs.offT3Trial)
    lib tOffs.offCheckT3Majority cfg dataBits witBits (CheckT3MajorityPre cfg)
    (CheckT3MajorityPost cfg dataBits witBits)
    (fun args => args.getD 5 0) (fun args => args.getD 6 0)

theorem t3Specs_mono_lib {lib1 lib2 : List MiniInstr} {tOffs : T3Offsets} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    (hext : CodeExtends lib1 lib2)
    (h : T3Specs lib1 tOffs cfg dataBits witBits) :
    T3Specs lib2 tOffs cfg dataBits witBits :=
  ⟨miniSubSpec_mono_lib hext h.specT3CheckSlot,
   miniSubSpec_mono_lib hext h.specT3ScoreRow,
   miniSubSpec_mono_lib hext h.specT3Trial,
   miniSubSpec_mono_lib hext h.specCheckT3Majority⟩

def t3Lib1 : List MiniInstr :=
  appendSubLib bstarLib (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)

def t3Lib2 : List MiniInstr :=
  appendSubLib t3Lib1 (t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)

def t3Lib3 : List MiniInstr :=
  appendSubLib t3Lib2
    (t3TrialCode coreOffs.offReadBEData coreOffs.offReadFEWit fieldOffs.offGfMul fieldOffs.offGfInv
      fieldOffs.offEvalGFPoly bstarLib.length t3Lib1.length)

def t3Lib : List MiniInstr :=
  appendSubLib t3Lib3 (checkT3MajorityCode t3Lib2.length)

def t3Offs : T3Offsets where
  offT3CheckSlot := bstarLib.length
  offT3ScoreRow := t3Lib1.length
  offT3Trial := t3Lib2.length
  offCheckT3Majority := t3Lib3.length

theorem codeExtends_bstarLib_t3Lib : CodeExtends bstarLib t3Lib := by
  have he1 : CodeExtends bstarLib t3Lib1 := codeExtends_appendSubLib _ _
  have he2 : CodeExtends t3Lib1 t3Lib2 := codeExtends_appendSubLib _ _
  have he3 : CodeExtends t3Lib2 t3Lib3 := codeExtends_appendSubLib _ _
  have he4 : CodeExtends t3Lib3 t3Lib := codeExtends_appendSubLib _ _
  exact codeExtends_trans he1 (codeExtends_trans he2 (codeExtends_trans he3 he4))

theorem t3Specs_t3Lib (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) :
    T3Specs t3Lib t3Offs cfg dataBits witBits := by
  have he01 : CodeExtends bstarLib t3Lib1 := codeExtends_appendSubLib _ _
  have he12 : CodeExtends t3Lib1 t3Lib2 := codeExtends_appendSubLib _ _
  have he23 : CodeExtends t3Lib2 t3Lib3 := codeExtends_appendSubLib _ _
  have he34 : CodeExtends t3Lib3 t3Lib := codeExtends_appendSubLib _ _
  have he24 : CodeExtends t3Lib2 t3Lib := codeExtends_trans he23 he34
  have he14 : CodeExtends t3Lib1 t3Lib := codeExtends_trans he12 he24
  have he02 : CodeExtends bstarLib t3Lib2 := codeExtends_trans he01 he12
  have he03 : CodeExtends bstarLib t3Lib3 := codeExtends_trans he02 he23
  have hExtFB : CodeExtends fieldLib bstarLib :=
    codeExtends_trans codeExtends_fieldLib_cmnLib codeExtends_cmnLib_bstarLib
  have hExtCB : CodeExtends coreLib bstarLib :=
    codeExtends_trans codeExtends_coreLib_fieldLib hExtFB
  have hCore0 := coreSpecs_mono_lib hExtCB (coreSpecs_coreLib cfg dataBits witBits)
  have hFld0 := fieldSpecs_mono_lib hExtFB (fieldSpecs_fieldLib cfg dataBits witBits)
  have hBst0 := bstarSpecs_bstarLib cfg dataBits witBits
  have hCore3 := coreSpecs_mono_lib he03 hCore0
  have hFld1 := fieldSpecs_mono_lib he01 hFld0
  have hFld2 := fieldSpecs_mono_lib he02 hFld0
  have hFld3 := fieldSpecs_mono_lib he03 hFld0
  have hBst1 := bstarSpecs_mono_lib he01 hBst0
  let csPre := T3CheckSlotPre cfg
  let csPost := T3CheckSlotPost cfg dataBits witBits
  let csM : List ℕ → ℕ := fun args => args.getD 8 0
  let csT : List ℕ → ℕ := fun args => args.getD 9 0
  have sCs1 : MiniSubSpec (t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
      t3Lib1 bstarLib.length cfg dataBits witBits csPre csPost csM csT :=
    miniSubSpec_appendSubLib (lib := bstarLib)
      (sub := t3CheckSlotCode fieldOffs.offGfMul bstarOffs.offCheckBStar)
      csPre csPost csM csT (t3CheckSlot_execOk hFld1.specGfMul hBst1.specCheckBStar)
  have sCs := miniSubSpec_mono_lib (codeExtends_trans he12 he24) sCs1
  let srPre := T3ScoreRowPre cfg
  let srPost := T3ScoreRowPost cfg witBits
  let srM : List ℕ → ℕ := fun args => srMem (args.getD 1 0) (args.getD 2 0) (args.getD 4 0)
  let srT : List ℕ → ℕ := fun args => srTime (args.getD 1 0) (args.getD 2 0) (args.getD 4 0)
  have sSr2 : MiniSubSpec (t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)
      t3Lib2 t3Lib1.length cfg dataBits witBits srPre srPost srM srT :=
    miniSubSpec_appendSubLib (lib := t3Lib1)
      (sub := t3ScoreRowCode fieldOffs.offEvalGFPoly fieldOffs.offGfMul)
      srPre srPost srM srT (t3ScoreRow_execOk hFld2.specEvalGFPoly hFld2.specGfMul)
  have sSr := miniSubSpec_mono_lib he24 sSr2
  let ttPre := T3TrialPre cfg
  let ttPost := T3TrialPost cfg dataBits witBits
  let ttM : List ℕ → ℕ := fun args => args.getD 6 0
  let ttT : List ℕ → ℕ := fun args => args.getD 7 0
  have sTt3 : MiniSubSpec
      (t3TrialCode coreOffs.offReadBEData coreOffs.offReadFEWit fieldOffs.offGfMul
        fieldOffs.offGfInv fieldOffs.offEvalGFPoly bstarLib.length t3Lib1.length)
      t3Lib3 t3Lib2.length cfg dataBits witBits ttPre ttPost ttM ttT :=
    miniSubSpec_appendSubLib (lib := t3Lib2)
      (sub := t3TrialCode coreOffs.offReadBEData coreOffs.offReadFEWit fieldOffs.offGfMul
        fieldOffs.offGfInv fieldOffs.offEvalGFPoly bstarLib.length t3Lib1.length)
      ttPre ttPost ttM ttT
      (t3Trial_execOk hCore3.specReadBEData hCore3.specReadFEWit hFld3.specGfMul hFld3.specGfInv
        hFld3.specEvalGFPoly (miniSubSpec_mono_lib (codeExtends_trans he12 he23) sCs1)
        (miniSubSpec_mono_lib he23 sSr2))
  have sTt := miniSubSpec_mono_lib he34 sTt3
  let tmPre := CheckT3MajorityPre cfg
  let tmPost := CheckT3MajorityPost cfg dataBits witBits
  let tmM : List ℕ → ℕ := fun args => args.getD 5 0
  let tmT : List ℕ → ℕ := fun args => args.getD 6 0
  have sTm : MiniSubSpec (checkT3MajorityCode t3Lib2.length) t3Lib t3Lib3.length
      cfg dataBits witBits tmPre tmPost tmM tmT :=
    miniSubSpec_appendSubLib (lib := t3Lib3) (sub := checkT3MajorityCode t3Lib2.length)
      tmPre tmPost tmM tmT (checkT3Majority_execOk sTt)
  exact ⟨sCs, sSr, sTt, sTm⟩

end T3Lib

end Superlinear.ComputationBridge.CheckT3Subroutines

